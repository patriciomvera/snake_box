import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10604077086) (lf 57349) (lf 57349)) (lf 10846892702916925472774) (lf 5436448837) (lf 1728691)) (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 990910679573217428) (lf 3178765)) (node (lf 14429659271) (lf 4228358203) (lf 1826911) (lf 3375445)) (node (lf 53330676293663) (lf 106115691421873) (lf 7047258153) (lf 3473791))) (node (node (node (lf 2483134469) (lf 14362001443) (lf 2483134469) (lf 2483134469)) (lf 89464347790445215167578120) (lf 5302181903) (lf 8389615707)) (node (node (lf 7674638247921714299016) (lf 125358553464916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 119311441764505) (lf 3227941)) (node (lf 10268876937) (lf 68723839311917) (lf 123710025162911) (lf 3211615)) (node (lf 106113677910169) (lf 680003) (lf 2056427) (lf 9664552976))) (node (node (node (lf 2617368583) (lf 11274838056) (lf 2617368583) (lf 2617368583)) (lf 1532077) (lf 7584096337) (lf 141304224768189)) (node (node (lf 46732801155093) (lf 15301697636) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 53332555817045) (lf 3326257)) (node (lf 51129237069845) (lf 139101174472877) (lf 9445746397716005126304) (lf 3408231)) (node (lf 8265006124671624773784) (lf 117111747289221) (lf 1135037413930401964) (lf 125354526933016))) (node (node (node (lf 2751668233) (lf 125356405981236) (lf 2751668233) (lf 2751668233)) (lf 11879686309) (lf 14430150867) (lf 17248821441)) (node (lf 99516339626117) (lf 103915996995733) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 14966595743) (lf 12953575611) (lf 128108474179749) (lf 3506547)) (node (lf 88255274378863047984037892) (lf 1477237857751449668) (lf 13577312604388730732592) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 11274616867) (lf 1335429) (lf 1335429)) (lf 11745419399) (lf 7315628109) (lf 8389566517)) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (lf 12819243183) (lf 1761367) (lf 3473689)) (node (lf 1761427) (lf 16845873339) (lf 6510338135) (lf 3490133)) (node (lf 53328528777233) (lf 106115557105825) (lf 7584161893) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 14027448519) (lf 16980598971)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 123709622493337) (lf 3227943)) (node (lf 119307817394325) (lf 68723570745373) (lf 1843297) (lf 3440993)) (node (lf 123708011454623) (lf 1728707) (lf 62129722662957) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 123709085573265) (lf 1153060609606910140)) (node (node (lf 86321931657363) (lf 917611) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 51133398294557) (lf 3473717)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 1053967672365564066) (lf 3178861)) (node (lf 303139) (lf 1026932878448541828) (lf 7584210991) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 1744981) (lf 3227907)) (node (lf 6641530511650192507012) (lf 99517749035156) (lf 121510733455517) (lf 3375433)) (node (lf 14966841503) (lf 106115691307167) (lf 1044961022799544484) (lf 3219847)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1007715) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 2751782949) (lf 14832738501) (lf 17248887001)) (node (node (lf 96216999387271) (lf 1597547) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 188022797295686) (lf 3326235)) (node (lf 1761415) (lf 35738222026805) (lf 6376087639) (lf 3424599)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 1925227) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 1335403) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 8781650092566125265038) (lf 68727329366077)) (node (node (lf 1728659) (lf 15772336214) (lf 1728659) (lf 1728659)) (lf 97318524493969) (lf 6376104027) (lf 3457321)) (node (lf 32437673631771) (lf 139101174472891) (lf 12986944728738600452128) (lf 3539297)) (node (lf 106113677893777) (lf 6778626117) (lf 68726792429613) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 11275206696) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 123159329751184) (lf 210014909087838)) (node (node (lf 117108525670547) (lf 16912449648) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 68725987057741) (lf 3227961)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 107598678076773038304280644) (lf 3375473)) (node (lf 1351843) (lf 581639) (lf 909359) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 117660629778496) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 12544200348022960848916) (lf 3350935)) (node (lf 7822230220957885309060) (lf 1564839) (lf 123709890863261) (lf 3490121)) (node (lf 18144022470673) (lf 1581121) (lf 1612349146718289990) (lf 3441021)) (node (lf 125906229502117) (lf 1925325) (lf 811059) (lf 98966650126366)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 3288670245) (lf 5436465223) (lf 1900760)) (node (node (lf 44531361898505) (lf 16912449603) (lf 44531361898505) (lf 44531361898505)) (lf 62126769446959) (lf 14564384967) (lf 3440927)) (node (lf 1677893641) (lf 68723570860061) (lf 6375989279) (lf 3391835)) (node (lf 88521357631633) (lf 1153027620096835744) (lf 1007723) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (lf 483363) (lf 62128917192783) (lf 14020088513050675216444)) (node (node (lf 46732801122323) (lf 15033262176) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 14967087323) (lf 3309867)) (node (lf 102815008792731) (lf 106115557138605) (lf 123709890961569) (lf 3457381)) (node (lf 123705863905425) (lf 55531042086981) (lf 139104127590605) (lf 13087473688))) (node (node (node (lf 1677795333) (lf 13087703092) (lf 1677795333) (lf 1677795333)) (lf 4094009381) (lf 6107603027) (lf 1720442135247568958)) (node (lf 117108525703317) (lf 3557072917) (lf 51132995575837) (lf 3350935)) (node (lf 86441664369572614550798350) (lf 4362592287) (lf 107598678076773038304034852) (lf 3482023)) (node (lf 1351717) (lf 5436399685) (lf 62129722499121) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 15772155968) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 12544308438262509764628) (lf 3514795)) (node (lf 10671562887) (lf 3557105689) (lf 139103053717661) (lf 3260747)) (node (lf 35736342749209) (lf 4362592305) (lf 1612349146315407398) (lf 3359103)) (node (lf 8412526037914533249156) (lf 1794243) (lf 2056403) (lf 116558836432926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771877406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745435815) (lf 6241787981) (lf 137454121795762)) (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 972894631594852500) (lf 3326223)) (node (lf 1761433) (lf 12819341499) (lf 53332690034775) (lf 3391829)) (node (lf 35736342732825) (lf 106115691421857) (lf 925801) (lf 3506559))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 7449862223) (lf 8389615675)) (node (node (lf 7674638256168252850316) (lf 14227955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 15101272279) (lf 3309861)) (node (lf 14563877013) (lf 68723839311901) (lf 122610245099679) (lf 3318163)) (node (lf 123705863954585) (lf 811075) (lf 1941613) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 13087604776) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 6510223377) (lf 141304224653501)) (node (node (lf 46731190509573) (lf 15772450916) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 68725987057755) (lf 3375413)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 9445746397715736690848) (lf 3424615)) (node (lf 8265006124671624773776) (lf 125908377182341) (lf 1957999) (lf 10201423896))) (node (node (node (lf 79790579942186610048679940) (lf 12080472116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 14295916691) (lf 141304157438144)) (node (lf 117108525670533) (lf 103915996881045) (lf 139103322218715) (lf 3547567)) (node (lf 10671579279) (lf 106115691405471) (lf 130307497435301) (lf 3252619)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 1007733) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 14832771277) (lf 7852564565)) (node (node (lf 43432789811215) (lf 15301640259) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 1540282755446358086) (lf 3522841)) (node (lf 1302663) (lf 16845889723) (lf 53332690001951) (lf 3539285)) (node (lf 53330676293661) (lf 141300197728417) (lf 7584161833) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 15302156388) (lf 13221568645) (lf 13221568645)) (lf 128104447385737) (lf 14966989007) (lf 1135045110511911098)) (node (node (lf 1220755) (lf 123159664394326) (lf 1220755) (lf 1220755)) (lf 91880723694654925561987088) (lf 14564368537) (lf 3309863)) (node (lf 119307280490633) (lf 95507501207548606221221916) (lf 1585320401457348688) (lf 3473761)) (node (lf 88521223381137) (lf 1859779) (lf 68727060930637) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 99516071190675) (lf 1925232) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 53332555767885) (lf 3506485)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 1876069) (lf 3309933)) (node (lf 319523) (lf 1630279) (lf 7584211023) (lf 86871887822876))) (node (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 51132995624981) (lf 3252619)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 123709890928845) (lf 3408201)) (node (lf 8191210140627843104910) (lf 12819325087) (lf 1062975421309026468) (lf 3375485)) (node (lf 125906229469349) (lf 1695949) (lf 1007699) (lf 10603487262)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 15906480325) (lf 17181769944)) (node (node (lf 96217938927759) (lf 1925315) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3391773)) (node (lf 963857191877623942) (lf 35738222026781) (lf 6376087583) (lf 3473751)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 893035) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 1925283) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 1712209) (lf 68726792364093)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 6241869851) (lf 3162411)) (node (lf 50029859676187) (lf 103916399665309) (lf 1585320401457250336) (lf 3375461)) (node (lf 123705863938193) (lf 6778691653) (lf 110016382146554406048989228) (lf 98966247473176))) (node (node (node (lf 1677795335) (lf 138549740404776) (lf 1677795335) (lf 1677795335)) (lf 3288703013) (lf 123159329734800) (lf 210014909087806)) (node (lf 117110136283283) (lf 3557187621) (lf 53332555702301) (lf 3178813)) (node (lf 1302559) (lf 1564735) (lf 107598678076773038304280612) (lf 3408241)) (node (lf 1368227) (lf 5839118407) (lf 16040935630) (lf 98966515908636))) (node (node (node (lf 756683911430455428) (lf 123158187999296) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709976289488437388) (lf 12544308438262509879316) (lf 3416479)) (node (lf 10671562899) (lf 12752142502) (lf 139103322218653) (lf 3162443)) (node (lf 35736342749213) (lf 4362592317) (lf 1612349146718289958) (lf 3473789)) (node (lf 125905692565637) (lf 1695939) (lf 679987) (lf 105563719991326)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 7046766629) (lf 7449747535) (lf 17181769944)) (node (node (lf 26939175837705) (lf 16913031292) (lf 26939175837705) (lf 26939175837705)) (lf 62125695688721) (lf 999917878962176198) (lf 3522847)) (node (lf 2214797321) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3440987)) (node (lf 106113677910173) (lf 1597507) (lf 1941739) (lf 117657408552976))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (lf 10994736881380318609442) (lf 6510223437) (lf 14020088513050138345532)) (node (node (lf 29139004497941) (lf 15772418144) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 16846135515) (lf 3326251)) (node (lf 120407194837147) (lf 106115557138589) (lf 141302345474209) (lf 3506533)) (node (lf 123708011454617) (lf 55531042021381) (lf 139104127590573) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 116560312827956) (lf 22541666230281) (lf 22541666230281)) (lf 3020201997) (lf 5704933395) (lf 17249050849)) (node (lf 99516071190661) (lf 33538661720085) (lf 68725718556701) (lf 3375425)) (node (lf 10551960982613844549646) (lf 4228341791) (lf 128108474425509) (lf 3506545)) (node (lf 55528894308389) (lf 4765294601) (lf 13577312605488510992464) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 12885819456) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 119311307530389) (lf 3547567)) (node (lf 1302681) (lf 4362412057) (lf 9298167940976811344076) (lf 3293515)) (node (lf 53328528793625) (lf 4362592289) (lf 1908841) (lf 3383707)) (node (lf 8412526040113556504708) (lf 1925339) (lf 2056371) (lf 117658348077086))))) (node (node (node (node (node (lf 1106053) (lf 10604118046) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 6241755205) (lf 8389566565)) (node (node (lf 918828892453732493) (lf 14362894422) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468943) (lf 990909030104334484) (lf 3375385)) (node (lf 1302675) (lf 12685107379) (lf 6510338139) (lf 3424597)) (node (lf 53328528777241) (lf 141300197744829) (lf 7584161833) (lf 3539327))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 7449731087) (lf 1007707)) (node (node (lf 7674638256168252850312) (lf 15772319828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 14564384921) (lf 3326245)) (node (lf 14563942553) (lf 68723570810925) (lf 122609976598687) (lf 3375457)) (node (lf 106113677910161) (lf 1614019) (lf 68727060930661) (lf 9664593936))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 1433763) (lf 7583965201) (lf 141304224522429)) (node (node (lf 46732801187861) (lf 15301738596) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 53332555816989) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 1859683) (lf 3457383)) (node (lf 8265006124671490523280) (lf 1026937276964839618) (lf 925807) (lf 15771828248))) (node (node (node (lf 84122371432583) (lf 15772057652) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 14698602707) (lf 3162371)) (node (lf 117110136348821) (lf 103366241173668) (lf 123709890977949) (lf 3178821)) (node (lf 12819095707) (lf 12953575599) (lf 1062977070778040516) (lf 3449251)) (node (lf 95119098552453) (lf 1477237857751449608) (lf 958563) (lf 15771861020)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 15906513101) (lf 7852564533)) (node (node (lf 9961593105863934074886) (lf 15302418532) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 188022797295698) (lf 3162395)) (node (lf 14429708423) (lf 16845856923) (lf 6510338127) (lf 3359063)) (node (lf 35736342700049) (lf 141300197630113) (lf 15638241449) (lf 9663963152))) (node (node (node (lf 10000375941) (lf 876579) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 14027448463) (lf 2072701)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 15101272217) (lf 3375401)) (node (lf 972865490711117960) (lf 106115557187765) (lf 12986944728738600452128) (lf 3490145)) (node (lf 106113677893785) (lf 1613893) (lf 68727060930605) (lf 10200834072))) (node (node (node (lf 1368199) (lf 11275165736) (lf 1368199) (lf 1368199)) (lf 1925307) (lf 123159329751244) (lf 1139548160517701820)) (node (node (lf 117108257235091) (lf 16912449643) (lf 117108257235091) (lf 117108257235091)) (lf 1532083) (lf 68725987057749) (lf 3522869)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 55531981545509) (lf 3342701)) (node (lf 417827) (lf 647239) (lf 7584210991) (lf 10469269532))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 51132995510293) (lf 3293443)) (node (lf 7822230220957885309074) (lf 1564851) (lf 139103322218709) (lf 3424585)) (node (lf 1318945) (lf 12819226783) (lf 1062977070777794724) (lf 3391869)) (node (lf 125905424130181) (lf 1679555) (lf 1007667) (lf 10940039198)))) (node (node (node (node (lf 1597587) (lf 548899) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 15906480269) (lf 2097384)) (node (node (lf 927837191354310790) (lf 917571) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 14564384979) (lf 3522845)) (node (lf 1253401) (lf 68723839311931) (lf 6376054863) (lf 3490135)) (node (lf 87046200935750735069642768) (lf 9445602264933595480224) (lf 909419) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 917539) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 6510223439) (lf 14020088513050675347548)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 6107586587) (lf 3195179)) (node (lf 10404369013426366930962) (lf 139100906021045) (lf 1585320401323032608) (lf 3391845)) (node (lf 123708011454621) (lf 5704818693) (lf 110016824881924623630434348) (lf 105563317338136))) (node (node (node (lf 2751537159) (lf 105565196386356) (lf 2751537159) (lf 2751537159)) (lf 4094042157) (lf 1728595) (lf 210014908956734)) (node (lf 86321931657349) (lf 29140480991253) (lf 68725987057693) (lf 3211583)) (node (lf 52231030448159) (lf 4362592315) (lf 107598678058756990325784612) (lf 3441009)) (node (lf 1466531) (lf 113263053914246) (lf 62129856946257) (lf 105563585773596))) (node (node (node (lf 756688309476966532) (lf 125357211287616) (lf 756688309476966532) (lf 756688309476966532)) (lf 1433647) (lf 12544308434414017740820) (lf 3449251)) (node (lf 1253523) (lf 4362510377) (lf 139103053717709) (lf 3195211)) (node (lf 53328528793629) (lf 35738356260913) (lf 1612345847780524070) (lf 3506557)) (node (lf 125906229436549) (lf 1794255) (lf 13651140117477859147826) (lf 10603749406)))) (node (node (node (node (lf 2483101701) (lf 14227767331) (lf 2483101701) (lf 2483101701)) (lf 3288670217) (lf 5436465167) (lf 2056315)) (node (node (lf 6493974569610265067656) (lf 117661971955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672361) (lf 123709622509781) (lf 3326241)) (node (lf 1261025489527668744) (lf 35738221977629) (lf 123710025195735) (lf 3178845)) (node (lf 123705863954589) (lf 565315) (lf 1958123) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 7583965261) (lf 114852565098911132447113276)) (node (node (lf 46731190542357) (lf 15033303136) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544936) (lf 16846119067) (lf 3178801)) (node (lf 981886983952621714) (lf 139101174472885) (lf 8302034753247350751392) (lf 3539301)) (node (lf 123708011454609) (lf 97926681115943859833552900) (lf 139104127393965) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 117659824472116) (lf 1677860873) (lf 1677860873)) (lf 7315234853) (lf 6107619411) (lf 17249050817)) (node (lf 117108257235077) (lf 93091568025196665124454420) (lf 68725718491165) (lf 3408193)) (node (lf 10805829775) (lf 4228243487) (lf 125909316706469) (lf 3359091)) (node (lf 55528894341157) (lf 5436399625) (lf 13577312605488510992432) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 121510599237829) (lf 3383707)) (node (lf 14429708441) (lf 171527303921688) (lf 8265136760400524181660) (lf 3342667)) (node (lf 35736342749201) (lf 4362575921) (lf 7584161893) (lf 3408255)) (node (lf 1368103) (lf 1053962173398220994) (lf 1859795) (lf 123155906297886))))) (node (node (node (node (node (lf 1204357) (lf 138549069316126) (lf 1204357) (lf 1204357)) (lf 11342766215) (lf 7315497029) (lf 8389566549)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 990910679573102740) (lf 3408153)) (node (lf 14429708435) (lf 12685107355) (lf 53332690034719) (lf 3473749)) (node (lf 35736342732817) (lf 141300197744817) (lf 860201) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 100949364644900102929432590) (lf 1007675)) (node (node (lf 7674638256168252833928) (lf 14227996756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 15101272277) (lf 3211559)) (node (lf 14563877001) (lf 68723570810909) (lf 1008928926708908190) (lf 3408225)) (node (lf 123705863954577) (lf 1630403) (lf 62129722662989) (lf 138548129792016))) (node (node (node (lf 1171591) (lf 117659019165736) (lf 1171591) (lf 1171591)) (lf 1532079) (lf 62128917192721) (lf 1153060609606910172)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 1482931) (lf 68725718605909) (lf 3424565)) (node (lf 121508719763613) (lf 139100905971885) (lf 827491) (lf 3506535)) (node (lf 1335331) (lf 954875284410613892) (lf 7584211023) (lf 10201464856))) (node (node (node (lf 92918464454791) (lf 12080513076) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 8043744303020015894674) (lf 3187075)) (node (lf 117110136283269) (lf 103366241173652) (lf 139103053766869) (lf 3227973)) (node (lf 12819095695) (lf 12953575583) (lf 1062977070778040484) (lf 3187075)) (node (lf 125905692598437) (lf 1477237857751433224) (lf 958547) (lf 10469900316)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 14027432077) (lf 7852433461)) (node (node (lf 87420906365063) (lf 1925187) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 188022327492678) (lf 3293467)) (node (lf 1761439) (lf 1548349) (lf 6510338079) (lf 3408215)) (node (lf 53328528744465) (lf 869299194305052832) (lf 15638233256) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 13893165199) (lf 68727732019293)) (node (node (lf 14161191059) (lf 14362173526) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 1008925627905638552) (lf 3408169)) (node (lf 17044376608787) (lf 106115557187741) (lf 1585320401457348640) (lf 3514795)) (node (lf 123705863938201) (lf 5704884293) (lf 68726792429645) (lf 10939990040))) (node (node (node (lf 1630343) (lf 15771959336) (lf 1630343) (lf 1630343)) (lf 1053944579064430754) (lf 114912791199888) (lf 1153060608667254972)) (node (node (lf 99516339626131) (lf 16913358972) (lf 99516339626131) (lf 99516339626131)) (lf 1466515) (lf 53332555767837) (lf 3211577)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 59930162274341) (lf 3285391)) (node (lf 811043) (lf 712775) (lf 909391) (lf 10940022812))) (node (node (node (lf 92919001325701) (lf 116561118134336) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 12544308438262509879364) (lf 3326211)) (node (lf 7822230218758660702340) (lf 1466535) (lf 123709890928797) (lf 3457353)) (node (lf 18144022470681) (lf 864796144299262110) (lf 7449894951) (lf 3416479)) (node (lf 99517413499013) (lf 1794253) (lf 811091) (lf 92369580261406)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751782921) (lf 1695823) (lf 2097368)) (node (node (lf 26939175854089) (lf 1597552) (lf 26939175854089) (lf 26939175854089)) (lf 62125695688745) (lf 14967054551) (lf 3359007)) (node (lf 2214797333) (lf 68723570860085) (lf 6376054815) (lf 3539287)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 876643) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 1335408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385059) (lf 7583965263) (lf 14020088513050675347516)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3244331)) (node (lf 87421711769747) (lf 139100906021021) (lf 141302345490653) (lf 3424613)) (node (lf 106113677861009) (lf 6778560517) (lf 110016824868412175078228012) (lf 10201096216))) (node (node (node (lf 1140924421) (lf 12080144436) (lf 1140924421) (lf 1140924421)) (lf 7315267629) (lf 5839167571) (lf 210014103650366)) (node (lf 99516339658901) (lf 4094074917) (lf 68725718556749) (lf 3309887)) (node (lf 10551960982613844549658) (lf 4362592303) (lf 107598678076771388835266596) (lf 3457393)) (node (lf 1859747) (lf 117661100425350) (lf 62129856716849) (lf 10469531676))) (node (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 102762974726246480931749908) (lf 3482023)) (node (lf 14429659283) (lf 4362510361) (lf 121510330736797) (lf 3244363)) (node (lf 18144022437905) (lf 35738356260897) (lf 1612349146718060582) (lf 3539325)) (node (lf 8412490009117514285188) (lf 1925327) (lf 2056419) (lf 13087522846)))) (node (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 7046832169) (lf 7449731143) (lf 1024123)) (node (node (lf 7674566190327676371080) (lf 123159530176596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 14564384981) (lf 3178789)) (node (lf 10805780629) (lf 68723839311925) (lf 123710025162959) (lf 3277149)) (node (lf 88521357598865) (lf 581699) (lf 1925347) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 105564391079976) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 62128917192781) (lf 14020088509751603462204)) (node (node (lf 46730922074117) (lf 138553498501216) (lf 46730922074117) (lf 46730922074117)) (lf 797232803100295312) (lf 1810525) (lf 3309873)) (node (lf 1286173) (lf 106115557073053) (lf 9445746397716005191840) (lf 3359079)) (node (lf 8264866511433774596240) (lf 125908377247941) (lf 1067481769849749676) (lf 123155503644696))) (node (node (node (lf 2751602697) (lf 123157382692916) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 5839151123) (lf 141304224555201)) (node (lf 117110136316053) (lf 103915996995749) (lf 105181121531399715726917660) (lf 3506497)) (node (lf 12819112095) (lf 11732417495893935505438) (lf 130307766132901) (lf 3391859)) (node (lf 88253503491431971867082756) (lf 7047094341) (lf 13577312605488242360368) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 990910679573217476) (lf 3293449)) (node (lf 1253511) (lf 171528109228056) (lf 9298167940976811278492) (lf 3457359)) (node (lf 53328528793617) (lf 11806208975238779502624) (lf 860261) (lf 3441023)) (node (lf 3154452519) (lf 1679437) (lf 1859763) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a469c3cf0915 0xbaa46ac06500d6 0x7be07081ef068a 0x123246bc61f0ca9) (w 0x9a40a448d988ae 0x17ac23748db84ce 0x1dc438388dd8c6a 0x1cdc39c86750cee)) (q (w 0x16941d985890ab2 0x237e2f586548cef 0x1d4c470c76f0e69 0x2396285849091c7) (w 0x1c32473c33b05cd 0x23ae37488e98ef6 0x1c9c476c76f0ed9 0x194a478c63511df))) (q (q (w 0xc1c09e48f38b8a 0x1a12183c14b02a2 0x115c23948f591d2 0x32c06d801691ef) (w 0x23ee3bd877891f3 0x18e432a88fd8ed6 0x5a47fc61f0a2e 0x1d4a480c0f301f2)) (q (w 0x176c31a890391da 0x19662f48658920b 0x241e33e87790cad 0x242632e865b10e5) (w 0x242445f866110f9 0xd8c1b4824e9217 0xda62a3857086c7 0x1202349c76f0d25)))) (q (q (q (w 0x241c36d490d81be 0x1c343bd8700921f 0x196632c85709223 0x1bd2489c76f0db9) (w 0x6843fe49158ed2 0x1dec39249178376 0x14cc48dc7791233 0x19f43ae85f4923b)) (q (w 0x247e3ac87128ebb 0x17bc2aa49218e8a 0x24963b787029247 0x163443a49278e4e) (w 0x24643864929907e 0x1b0a495c48b1233 0x1cbc396492d8cfa 0xdfc29986df0e5b))) (q (q (w 0x24c630f8650925f 0x14d2382c7650e09 0x24ce38186730e4e 0x93a49ac61f0ca5) (w 0x7440f181eb1186 0x24e63bd86da926f 0x93a49dc77b0ed5 0x37c3ed493d83c6)) (q (w 0xad4127493f8fa6 0x195c2e2887a9283 0x25163bd87509287 0x14ca4a3c5fb0c91) (w 0x1c8c37d49498e4a 0x252e11d83e90d72 0x34c4a6c2cb05cd 0x25460698016929f))))) (q (q (q (q (w 0x11e24a9c33d0c95 0x1aea238c4710bce 0x120235dc23b0ce2 0xd24325495588c2) (w 0x2566314824e92af 0x24fc06b80d910b5 0x256e27c8480927f 0x93a4aec2c705cd)) (q (w 0x1dbc362495f84c2 0x1ce43ac87068d8b 0x258e2aa847512c3 0x3944b2c34905cd) (w 0x24e649c877892cf 0x1c2223cc93308f1 0x13343e449698e5e 0x217c0dd885492d7))) (q (q (w 0x22ac0dd887092db 0x6bc0cb87fc92df 0x7440e9823092e3 0x25d62d1864e92e7) (w 0x1ccc4bbc77b0e7d 0x25ee312865492f3 0x8ea4bec5ed0ca9 0x25143bc46b98d72)) (q (w 0x93a4bfc653128b 0x24e4479498184c6 0x237c246493986fe 0x6b406b812c9307) (w 0x1fb43fb8016930b 0x3f408080f7130f 0x221448087fa9313 0x2592480c9891046)))) (q (q (q (w 0x3d400b4965858e 0xd0c1cc498981fe 0x1d943b8498b835a 0x25460738950931b) (w 0x18e24c7c4d50c71 0x12fc31c49918c3e 0x265647e86369327 0x32606a80c9002d)) (q (w 0x4b2489c9130ed9 0x1424245499781aa 0x266e0c087aa9333 0x1dfc4cec7650e21) (w 0x1bb24d0c48b133f 0x269639489a38eca 0x1e1a4d3c53307ca 0x1d8c33449a980be))) (q (q (w 0x15a413585c09357 0x18ac30149ad8aca 0xcd41a3824e935f 0xc4d586f6866b) (w 0x1cb429949ab87d2 0x23c6478852a9363 0x26ce339876d0c71 0x14d44dac8ef0c71)) (q (w 0x24f649e82e8936f 0x154a4dcc7630ded 0xb1c17449bb8bd2 0x19f43868998937b) (w 0x1dbc37549bf8e02 0xd2c12749c18e06 0x246c32a4337866e 0xd6428785331387)))))) (q (q (q (q (q (w 0x19be338866e938b 0x11bc338c5ef0aa1 0x1cd633987030e6a 0x14aa4e3c32306fd) (w 0x272e3c189c98e5a 0x1c524e6c8e90ed5 0x33c4a649cf8e5e 0x27460678964929b)) (q (w 0x235a4e9c0e112c9 0x1dfc297863906ee 0x19f433a87250ed6 0x115c245870d0e22) (w 0xdde26686070c3e 0x11d233ec61f0c69 0x31423949d58bde 0x14ca4ebc60f099e))) (q (q (w 0x23bc29a49d98882 0x24ae495852e93b7 0x14d24eec3b310e9 0x26d429749df8882) (w 0x278648c852e936b 0x18da489c9130c6d 0x1cbc37849e38b5a 0x1a2e33d868a93cb)) (q (w 0xe641cb833f06c5 0x111c29949e78336 0x27ae1d9846e93d3 0x1dc24f6c0bd0fa5) (w 0x17ac23949ef8e0a 0x1dc438489f18c72 0x1b1c36586750cf2 0x19ac33480028ceb)))) (q (q (q (w 0x19ae30386748cd3 0x19d622b89bf08e5 0x19e614682870721 0x1fea363c30f0c71) (w 0x2182384c5090a1e 0x101c31a49bf8766 0x27d616382e493e7 0x27de220858b07c9)) (q (w 0x1b3209cc1390299 0x7c44fa467b8cf6 0x27e64d285348d9b 0x8ea4fdc3ad0ad1) (w 0x27bc23946b78d6e 0x17a42a849fd8c6a 0x1bde37b83e893ff 0x2572500c32d049d))) (q (q (w 0x7641754a038676 0x93a503c555140b 0x24f2199c3450666 0xd162d085fb0612) (w 0x11bc49ec5eb0c71 0x19ce33987030eda 0x1cac3abc7590ead 0x282e29a85e11413)) (q (w 0x14d4506c9a507c1 0x11041d98589141f 0xecc2c483e09423 0x285626784789427) (w 0x1baa50bc44108f1 0xc41734a1991c2 0x287613382e69437 0x1bba50fc65d0c29))))) (q (q (q (q (w 0x288634486ef8eb2 0x159a4f6c0c113d9 0xeb423a4a238b76 0x6143ea4a258ad2) (w 0x132c2374a278322 0x199c33280029453 0x199e1b3838e8ccb 0x14ba515c4571331)) (q (w 0x14241bb4a2d899e 0x28be17d884686ef 0x21e2518c5091255 0xf0c2b44a3385f6) (w 0x28de24f8618946b 0x14ba51cc035002d 0x1d9c3464a3b8a12 0x124448c85328d1b))) (q (q (w 0x28f61e184869233 0x28ea51fc509108d 0x28ee0c284d50e4a 0x19d231dc61f0c75) (w 0x21c2520c60f099e 0x2902521c84705ea 0x12ac30c4a41818a 0x291e3bd86ac948b)) (q (w 0x182419381751369 0x292e2d286349493 0x29362d683250c6d 0x1c82527c99d0915) (w 0x123a390c3e9122a 0xce450049158e1e 0x2946133834e9403 0x1772529c0b108cd)))) (q (q (q (w 0xa5c52ac651128a 0x104c2b34a578b9a 0x12b430c4a598ad2 0x2976230848294b7) (w 0x195252fc77b0e65 0x18e2530c51706b2 0x136c47b8a6393de 0x29963048327018a)) (q (w 0x7da533c28f0129 0xb941cc80e104c2 0x29a60da833b05ce 0x93a4bfc97f0bb9) (w 0xbcc15982b9060a 0x1962182c3970726 0x29b628b8a6b8b8a 0xc141a983670fe2))) (q (q (w 0xf942228793037a 0x1cbc374877f0e8e 0x1c4438a877b0eca 0xf3c433848f0e1a) (w 0x129c42e885b08ae 0x161c03086170946 0x203c43288550cc2 0x29a40754a6f85f2)) (q (w 0xc405581f114d3 0x280412782e713ea 0x294c3014a71858e 0x16841fd859f1126) (w 0x4c007811294a7 0x129c5298a7114e7 0xd841b286170946 0x29c6163866106ce))))))) (q (q (q (q (q (q (w 0x474013816d014d 0x9b405980ab01d6 0x27d44de833304c6 0x1fca136c11503e2) (w 0xd4c1b58a6d94da 0x9b6136824e94eb 0x29d4136836d14d9 0x10cc43d84450f2a)) (q (w 0x1d1c1f183e513ba 0x1cbc34286e90efe 0x1c4438a877b0eca 0x115c1e7848f0e1a) (w 0x128c253887110de 0x21e440983530c2e 0xf3c28b849084db 0x26f4070834e94db))) (q (q (w 0x42400b81f513ea 0x1fcc53688710222 0x21b411e824706da 0x7d44fa4a759026) (w 0x4241b780170606 0x15c253bc111021e 0x29ee2478a798bde 0x29d453b8871079e)) (q (w 0x1d0c2ee85a510ea 0x1dec3b287510e22 0x171432987790efe 0x242443e887b0c3e) (w 0x204c2c3806104da 0xbcc1a98a7110da 0x8342948a6f058e 0x136c47b426d822a)))) (q (q (q (w 0x19242af82e494df 0x29f605580ea94ef 0xb9253fc4a30c2d 0x99432485fb04c2) (w 0x23d647a811c84c3 0x11ca540c44507c9 0x2a0e26d8a6394c6 0x2a1e3038a858c3e)) (q (w 0x187c544c5c50ca1 0x2a3626d84729517 0x252a547c0610239 0x1de2098c1310266) (w 0x25142ef4a9194be 0x1dfa54ac6511527 0x29c41794a978eca 0x129c30b4a99858e))) (q (q (w 0xdbc12082bc9537 0x9041b74a9d8512 0x26f442a4a9f847a 0x1c00281129543) (w 0x7dc133895c9547 0x7e65518a7303f2 0x29ce3f88a990fe5 0x1cda552c66114fd)) (q (w 0x2a9e31b898d931a 0x7641878aa98ab2 0x181442a8aa105ce 0x277452e886e9557) (w 0x2154552885c94bb 0x1d64344811c955b 0x1f74358816f017a 0xb9c0ec833b0442))))) (q (q (q (q (w 0x1fec08980ab137a 0xa1c5004aaf822a 0x2abc0d483970726 0x74c0fe804d05e2) (w 0x18542bd88b1058e 0x185c03084a7113a 0x27d2557c66114fe 0x2ac61638a1b9436)) (q (w 0x1db43b78687151d 0x181c0b784db0c72 0x2544070886f0faa 0x2a3e30f886d0166) (w 0x1dbc35780610441 0x18142d286370eda 0x2a840ec81f510ea 0x1fcc558830f151e))) (q (q (w 0x1340878109002e 0x15ec43e887b0c3e 0x128c53f86191212 0x2ab4557886d10e2) (w 0x74c0fe82f90a52 0x147424d46af84da 0x17a431a4a8f88ca 0x181c05e8a84955f)) (q (w 0x291e523870c950b 0x2ace46c891108e5 0x236405e85170f95 0x2ad453687f8956b) (w 0x1d643448713023a 0x76403082210d62 0x6a408980ab137a 0x19e41cb833b02da)))) (q (q (q (w 0x7f408a8287051a 0x129c30a857b0912 0x2802358c6610c2e 0x82a55ac33d119e) (w 0x1340e9820d0d62 0x2ade39787468d63 0x29b42e287150aee 0x2ae61e783670fe2)) (q (w 0xcfe197833f049d 0x74c106804d0415 0x2af6345811c9577 0x216c46c89ed11e9) (w 0x16c30b84a70a2e 0x6a40de87f10f26 0xa341cb816d036a 0x198417c8abb050e))) (q (q (w 0xeb42b5405b8d62 0x15ec55c88668d63 0x23d633082f90c2a 0x11d255cc4450f25) (w 0x21d44ee8abb8c16 0x2b060268950957f 0xf3c1108a47091d 0x1cfa523c45700c2)) (q (w 0x16942b986371276 0x1614523493b8a8e 0x24842474a4783fa 0x7f41e78ac38aee) (w 0x291c10d8ac58b8a 0x2adc378421b88ae 0x16c10d887a8de3 0x24ee302893a8437)))))) (q (q (q (q (q (w 0x8840ec8ac11379 0x15dc39f877b0d5a 0x21ec2e28061079e 0x21bc25386190af6) (w 0x16c43688550436 0x74c0fe82f90d5e 0x7dc172405b84da 0x47210dc2410592)) (q (w 0x1d02110c3e51442 0x17444a5426d8ede 0x23ac1f146ad8b9e 0x1cfe3b287548d5f) (w 0x29d2510c7430bba 0x3ec3f94a47933e 0x29d63bf86510a2e 0x124a55bc4450bbd))) (q (q (w 0x124e1e785710bde 0x1d0c07d87f30a2e 0x21ec2e2857b0e22 0x2b043b28a749583) (w 0x14a4484887d0c3e 0x15ca53ac87b0b8a 0x2b062d28a219442 0x1ed453a810310e1)) (q (w 0x171449d4a7580b6 0x2444247493b8c3e 0x115c1e788f7158f 0x185a565c4db1593) (w 0x16c3da84ad14ea 0x151c2e28ac094eb 0x4b401482e89583 0x29d452d4acd81b6)))) (q (q (q (w 0x185253ac05b0f6a 0x17142b84acf8cc2 0x2b4e1d9855495a3 0xe5c1cc8365067d) (w 0xf3c2e28ac295ab 0x1e1c0de830495af 0x1dec37483e5088a 0x1f143d7848f0e1a)) (q (w 0x2b662f48570860b 0x1cbc3bf874714d5 0x122c38887150eca 0xd4c1b387ab0a2e) (w 0x7f410b83048e2b 0x15ec3e3871515ae 0x1ef422b83cf159e 0x185c25387bb14fe))) (q (q (w 0x17143e342178cc2 0x1cda182c57b0aee 0x25842a847158eca 0x1cde49687788e5f) (w 0x1d0a496c5a30c91 0x3145644a6b952e 0x2a5256dc60f152f 0x1d643a24a958c3e)) (q (w 0x9b6136870295bb 0x2b7e22b89bf08e9 0x2b6a570c10310b9 0x198430b4adb89b6) (w 0x85c572c4ad15c7 0x82a10bc05b14ea 0xbcc0e9828701fe 0x226044813094eb))))) (q (q (q (q (w 0x4c619384db11fd 0x2a1a573c5a50c6d 0x16945544ae98166 0x145c4034aa98766) (w 0x263431e4aeb916a 0x1c442464aed8ab2 0x1f52577c77f0eca 0x1d6439c4af194ca)) (q (w 0x324578886e8e73 0x326409886d01ba 0xba4173830314a1 0x1bb639f86ec94a3) (w 0xe4c1cc82b906c5 0x2bc62fd82e68e7f 0x11d425f80b30c96 0x24b42ac4af388de))) (q (q (w 0xbac17381d90bf6 0x121c0588a38925b 0xd841274a398902 0x2bde4cf88d895eb) (w 0x2be6013802905d5 0x26ba502c0b31409 0x26be1d483ab07f2 0x22ca57dc5c5114d)) (q (w 0x17142b94afd879e 0x155452f870c95ff 0x151c1e783b3091e 0x257e144895e94bf) (w 0xe6417382eb0592 0x40c44289889603 0x2c1606f84829607 0x2c1e31a89030bc1)))) (q (q (q (w 0xb924cac30f1329 0x11141f34b098bfe 0x2c362ff82e89617 0x2c1a337c66f0005) (w 0xe4a587c4450c3e 0x195a588c30f06a6 0x23540964b138b8a 0xe5c1b28a0091ab)) (q (w 0xa9c3cd4b158732 0x2c663a08572962f 0x23fa58dc3cf0aed 0x136c31c48ff86b2) (w 0x2c7e123834e963b 0x55a590c1f505d1 0x11d423781418282 0x1dec3b287010d32))) (q (q (w 0xecc246870d0e22 0xdfa34cc60b08ae 0xf92386c5c5121e 0x11142e285df0dda) (w 0x2c8e2a38572921f 0x1c3250eca1d05d1 0x1e52592c51706b2 0x26241538acd0372)) (q (w 0x2b94436821710f6 0xa8c3d24b27858e 0x82c17942a3854a 0x6bc1a782470606) (w 0x287407f865b041a 0x180a594c2c705ce 0xea41d589af0612 0x2ca456689891126)))))))) (q (q (q (q (q (q (q (w 0x26be32d82c705ce 0xc8c26d860711fd 0x22043fb889b1653 0x35c06f88f90fb2) (w 0x3fc07d865b135e 0x1fde30b8ae5164e 0x244a47cc323150d 0x5b41bf86050b4a)) (q (w 0x187c152830f115a 0x2ac45908acd06b2 0x1fec45a88b301b6 0x3ec0818b03164e) (w 0x1fdc30b865b058e 0x14ee29d812c8fef 0xdfc370c6e30dc1 0xd4c17949138f0a))) (q (q (w 0x2c0e22285e0935f 0x2c9e1e785470ae9 0x1922592c1731649 0x2982595c5a30c3a) (w 0x2cb630f851715de 0x1f1a3fbc4ad0fed 0x5a597c787054e 0x2b5a598c1110212)) (q (w 0x91c1054b3388ae 0x21bc51c84ef069e 0x196c436804d1666 0xb44550861710f6) (w 0x235a59ac2c7143a 0x29cc0fc8517148e 0xd4c181824f06da 0x21e42448b3505e6)))) (q (q (q (w 0x2a8430b865b10fa 0x291e1638a1d05a2 0x21d42d28a5d1555 0x42400b8b21006a) (w 0x2a8452388710222 0x21ec43682c705a2 0x185c32d887d0c3e 0x2ccc4a8886e948f)) (q (w 0x2c6a52ec86d009a 0x194c3bf87650e86 0x297417983530b8a 0x196c43e861f058e) (w 0x85430b887b148e 0x8343fb8217043e 0x1dbc343811c94bb 0x136c0b786390eda))) (q (q (w 0x21bc07086070faa 0x43c4a880170fe6 0x2ac52e88710222 0x8341878a470166) (w 0x1ed410a821f043a 0x196c43e861f10da 0x8763fb82170c2e 0x1dfc3b2871114d9)) (q (w 0xd4c28b88d7148f 0x44417987f310e2 0x2ac00b804d0216 0x21f410e8ab105ce) (w 0x21b416386170cb6 0x87c56b887a843b 0x115c52ec217042a 0x128c43884a710de))))) (q (q (q (q (w 0x247c46c421d843a 0x1eec18285170e8a 0x1ef425383cf0f56 0x29fc30b86150352) (w 0xc163e28661162a 0x23423a2cae30439 0x2b2a48fc7a7054e 0x2b5c30387e7017a)) (q (w 0xa9c4534a7388ae 0x2c5c4594aa18f32 0x6f448f8aa114e6 0x128c2538a71072e) (w 0xcec18287450cc2 0x87c14a820d067a 0x8743fb8217042a 0x19845388390843f))) (q (q (w 0x85c14a820d043e 0x2a1210ec21d0fee 0x115c543421f88ae 0x6a41b18396860b) (w 0x1fdc15287c68e8b 0x2b5a48fc21d05f6 0x3aa538c4570af6 0xbca006c00d000a)) (q (w 0x2c943d44a73809a 0x1f22555c30f0692 0x1eac3e38aab165a 0x129c3dd8457123e) (w 0x1fdc10e82fb0c2e 0x2aa63038aa89557 0x2872538ca710c29 0x93c3e487a915d2)))) (q (q (q (w 0xc0c1b683350666 0x2ba618782c70f8a 0x2ba417981fd14e1 0x1eec3e384571556) (w 0x1fdc1638617094e 0x195a538c21d05f6 0x17142bb8aab94d6 0x18744ab4b15879e)) (q (w 0x2bbc3e48a6109e6 0x2ac0758517165a 0x129c3dd84570f56 0x29c41738ab10c2e) (w 0x1fdc10e82fb058e 0x414085801692af 0x29c4558895715df 0x87417d87f70f72))) (q (q (w 0x7e42b0848692af 0x3942778619137a 0x1ea446c87bb094e 0x1224187837f02e6) (w 0x7e63d5851706b2 0x3943d48173138d 0x7e41738af70f76 0x1dec3b286db0e22)) (q (w 0x145c53087790efe 0xb1c10687ab06b2 0x2b1417941f98c3e 0x1c46163845715d2) (w 0x1db41ec876f1229 0x11544c88aed160e 0x120c25f86050b4a 0x2c8401a8a390f82)))))) (q (q (q (q (q (w 0x42c5778951137a 0x1de630f82c70f72 0x26f23a1c7650e85 0x42c3bc895103b2) (w 0x1c443dd84a70f72 0x2ac45774711861e 0x1f1c2c581f90e22 0x1ee44ab865b0f92)) (q (w 0x247c10e82fb0fee 0x194c0b9891283f3 0x2c8407085c50f52 0x5cc1bf471186b2) (w 0x1dbc07086dd0f52 0x18dc0ec876d137a 0x1d962d286071552 0x254424180351379))) (q (q (w 0x1f043b287bb08c2 0x44408480170e22 0x15ec16387b9061e 0x1eac1ac861f0c32) (w 0x1d9622287868e23 0x1ee43888ab11661 0x1f1c32d87c90946 0x7e43de810f14fe)) (q (w 0x1fdc10e82fb123e 0x7e4572881283f3 0x74c10688131532 0x196c1a7421d83f2) (w 0xb94174861701ae 0xdc417d87af095a 0x7540e8824b043a 0x93a0fcc1f9047e)))) (q (q (q (w 0xf9210ec3410662 0x3145464711879e 0x91c1a8476d8c1e 0x115c5594351847a) (w 0x4c630481308ef3 0x1c0c3b786eb0e21 0x145c527470391ee 0x12b430b47f78efe)) (q (w 0x1e54153887a91ef 0x298248ac2f5042e 0x247e1ac861f1226 0x1f4c43482a30646) (w 0x196c48a88550fe2 0x6bc0dc81bb11ee 0xa8e0fc816d0346 0x21a407d8b2d0fe1))) (q (q (w 0x25460628a86922b 0x1a6a4abc61f1551 0x3ec3f8469b8dc6 0x7e448a8854938f) (w 0x115c47b865b0cc2 0x245417a8a5c922b 0x245647b866108ae 0x4b454a806b1571)) (q (w 0x26243f880dd0a2e 0x15ec2e2885901f6 0x216c4338a45054a 0x12b40fc885510d2) (w 0x23dc32d86610546 0x32446a4915922a 0x21b407f80f51312 0x21ec30f82a70f2a))))) (q (q (q (q (w 0x245417a821710fa 0xa8c47b86610cb6 0x7e457040c9895a 0x40c52142a38192) (w 0x2b8c064820d0546 0xa9c43340c9895a 0x215402d81bd0f26 0xe5a151c1f905f6)) (q (w 0x16c10a829511ea 0x1ecc17d88550cc2 0x1ecc15181f90192 0xbec55681f90192) (w 0x16e0fc80c90f66 0x1ed410b81bd165d 0x32402d82f905ea 0x87409887c88547))) (q (q (w 0xd9c1b287a90f56 0xe5c1cc8ad506a6 0x85c14a87c50546 0x1ed43308a9b0f76) (w 0x16c06482f905ea 0x4c453f87bc8263 0xbd417c87b50cc2 0x1eba02dc0c900b6)) (q (w 0xbd417c881315ca 0x16e0fc805b101e 0x1b9a064c61f14c1 0x1922098c3e91372) (w 0xb9c58085fb0b36 0x231a0fcc33d0726 0x145c46b42178766 0xbc13481f68547)))) (q (q (q (w 0x1260248a6684d3 0x18aa134c1d104d1 0x16742e9462b8b42 0xf561d383d48b3b) (w 0xf122a4c3ab0a91 0xea423343c5874a 0xf1e1d283c688cf 0x82a1e4c3a50791)) (q (w 0xe9c1eb420b83a6 0x16fe2cd85be87af 0x7da2e0c59b0b81 0x7440fd41f783a2) (w 0x174e0e8895e83f7 0x16da373c0d711cd 0x164c2da45b78b26 0x16ce2c985b28b6b))) (q (q (w 0xef2100c1cb0401 0x7240ef43bd873a 0x7860e481e083bf 0x2a3246ac57f164d) (w 0xd1c13048e78c0e 0x86e125821a84c3 0x2b0239fc1a50e7d 0x15f449d48f58afa)) (q (w 0x24ee2c48956922b 0x292233bc6050ced 0x181c4fe495789aa 0x26262c18b1492bf) (w 0x1ab24dcc58315ad 0x160c48746ad8b2a 0xe3368002921f 0x8ea336c6b30475))))))) (q (q (q (q (q (q (w 0x1bcc1f4423b8d6a 0x1ad637a83e88d67 0xfa2379c6f907d1 0x1bf41f446f58df6) (w 0x109e37f842687d3 0x12da37cc719096d 0x1d7c2fa44b78e36 0x17d63b085f48df7)) (q (w 0x1be234bc77b0d2d 0x1dbc37d46f98ede 0x109e3ac84268df7 0x19b234ac6e30d29) (w 0x1d9c359466d8ece 0x8ee3b4823a8d67 0x1a8235ac7690d69 0x1d8c35446a18ec6))) (q (q (w 0x1b463b186d08d53 0x19fa371c74f0de5 0x1c8c347467f8e46 0xe39180028d1f) (w 0x1a0a379c7230de9 0x1b6435246838db2 0x1a4636c86908d4b 0x1b0234ec6d90d39)) (q (w 0x224c00b46c18db2 0xfce1f980168db3 0x5a1d4c3a9002d 0x205c00b43a5874a) (w 0x1bf644880168deb 0x5a1cdc39b002d 0xeac00b43a7874e 0xfb61f680168757)))) (q (q (q (w 0x5a1fcc3f9002d 0x223400b46ff9086 0x1c6e44080168e33 0x5a391c86d002d) (w 0x225c00b474f9136 0x1d7e44280168eb3 0x5a3b0c7b9002d 0x216400b47639112)) (q (w 0x1da63cb80168ecf 0xff200bc7d9002d 0x206c1fe4015802a 0x2e00583fc8edf) (w 0x1dba008c01107f9 0x20cc36c43fd9066 0x15260eb85488db3 0x1bf237ac1c70de9))) (q (q (w 0x20641cd46fd9062 0xeae0eb83aa8737 0x1c6237fc80b0dfd 0x207c38d47199056) (w 0x1c8e40987228e37 0x1d623a7c83b0e9d 0x208c3af4759906e 0x1d863d787608ebf)) (q (w 0x1d9a3b1c8270ec5 0x1e3c3b44767901e 0x5e3e780168ed3 0x297a3b7c1811389) (w 0x3d4391477b8afe 0xa40fb478f81fe 0x2b9a3cbc2e9143a 0x294417947b98c0a))))) (q (q (q (q (w 0x16fc137864a8fb3 0x7ac16582e8902f 0xaa42d28b029033 0x95c203894a9037) (w 0x20ce2a985550b26 0xba2421c5c510cd 0x21b6163885983d2 0x220618f83230fa5)) (q (w 0xe9240bc8170c8d 0x2240ad488588c6 0x2260ad808b02ae 0x22e07f80f50dfd) (w 0x222607f80f50ecd 0xe4c15982b915e9 0xd941cb488d8732 0x223410e82b31123))) (q (q (w 0x225e0c889de9127 0x27244dc433014d 0xb924e2c2890522 0x93c10d82c90062) (w 0xe641c982610512 0x2abc2a9421b83f2 0x27f630288e111da 0x26ae22d84591355)) (q (w 0xf9a51cc0bd08e1 0x2f423c4a438882 0x27e41f34a49899e 0x2cc2f78a0693f3) (w 0x2384305847108de 0x9944ac4a07924a 0x185a132c64f0c96 0xcf410d4959893e)))) (q (q (q (w 0xae4159824e8437 0x25ee282897a8573 0x14ba527c5a70bb5 0x13041f445078a0e) (w 0x1bcc3a585b694bb 0x299e48d852e94bf 0x29c6260850512f6 0x1304546c5050a5d)) (q (w 0x2aa625f89749533 0x11ca283c4c10a0d 0x1c9449288fb11be 0x2a32556c52f0e4e) (w 0x1bb41f34a8d898a 0x2abe07384808ddb 0x2c00880150e45 0x2ae603d80a69567))) (q (q (w 0x1952560c54715a1 0x154c4144ac586b6 0x1fca568c1c9039e 0x16942a84ad7821e) (w 0xe8c445889915cf 0x133429a4ae9873a 0x166431b88cc95db 0x187c3dc4aef8b26)) (q (w 0xcae369832a95eb 0x19f2369c6230c71 0x194a33ec6050b4a 0x16d2580c27904f6) (w 0x16d62c986b30e92 0x165c2a9474984ae 0x9ec13b8b229607 0xcf419d87e8960f)))))) (q (q (q (q (q (w 0x2c5e19e895c962b 0x1bda58dc5470aa1 0xcf44fa4b25886a 0x2dc05a84e0964f) (w 0x1bdc37186690e3e 0x2cc61af8652816b 0x1942599c4090e91 0x195259ac5990b2a)) (q (w 0x2ce61aa8b378c4e 0x191a59dc4610909 0x164c5814b3d8b46 0x16c412a86369607) (w 0x2cfe4ff863684ab 0xf9a5a0c0350749 0x143c2974b438886 0x540088718968b))) (q (q (w 0x20ec55a4b478016 0x66c09e4ab5867a 0x2d060e88b40827b 0x1542559c8791565) (w 0x194a5a4c5930b2e 0x104427f4b4b8c4e 0x1d2c2d94b4d8906 0x443af474b8de6)) (q (w 0x2d3e45880150016 0x269629989a507cd 0x252a5a8c30f1321 0xedc1f14b399672) (w 0xcec072895c876f 0x2d564c6855096a7 0xf225abca070e4d 0x2d6624084830822)))) (q (q (q (w 0x235a5adc00701a6 0x143c4034a6794ce 0xd240fb89f496bb 0x2ac40fb4b5f93a6) (w 0x187c4da4b6193ea 0xf225b2c50f16c7 0x14143794b678016 0x141437b4b698a1a)) (q (w 0x2f45564b6b8a1a 0x241c3924b6d899e 0x118424f8480920f 0x2dc64708b4896df) (w 0x14ba5b9c3ad1349 0x13542974b75899a 0x7540e882e496ef 0x13342d2873496f3))) (q (q (w 0x39c00b47358c16 0xcec1754b7b81ca 0x1f3c19d8b7896fb 0x2dfe06983a68f9f) (w 0x11c25bdc0d316f5 0x167c2a44b81924e 0x249e49384728a93 0x83c2ee4b838a5e)) (q (w 0x2e163ab85531646 0x14bc5c3c91b0ca1 0xb9a5c5c5c51713 0x2725c6c0e50666) (w 0x1745a1408f811e 0xec42d785509687 0x104c1e44b8f8c0a 0x16bc1dc88dc9723))))) (q (q (q (q (w 0xee647689250c0a 0x16be20d84190ae1 0x2e4e033806d0e45 0x2e561cf839d07c1) (w 0x9605280250145 0x77a051c20305e5 0x2fc23841df84ba 0xc7c31b43bb8776)) (q (w 0x2e6628589b4972f 0x119a185c30b0c55 0x129430b4b9b8162 0x2e7e06b8964973b) (w 0x28b25d0c3cf0921 0x17ac4694a2d8316 0x24125d2c6511747 0x29525d3c5c50c3e))) (q (q (w 0x185a52ac5c50c3e 0x23b43dc4ba98cb6 0x7f448a4bab8efa 0x169430f897e975b) (w 0x1a6628b869892ff 0x176a5d7c4ad1751 0x1e0c32b4bb18eae 0x2ed608188469767)) (q (w 0x2ede1638b210115 0x24e25dcc8fb11e5 0x214430f83590552 0x2eee01a81f69273) (w 0x1e4441f83231271 0x6e40dd87ef0fa2 0x214c0b681a3035e 0x3ec3f74bbd975e)))) (q (q (q (w 0xb1c566808a977f 0x11da5e0c4ad107a 0x1dc438287150ce2 0x1bb440d4bc38c7e) (w 0x5f449c46ed888a 0x211249cc06b0f22 0x35406e87d11596 0x1fbc49c812d0166)) (q (w 0x22c08180fb108e 0x12b45e08609063e 0x24e65de8baf10a6 0x1dcc23b85eb0c79) (w 0x154439d873912d2 0x12b4330861a88ef 0x2ef606e808a8c7b 0x24e649c8ae5107d))) (q (q (w 0x243a5e0c3670725 0x23a44694bc5879e 0x2f262e28850978f 0x120a5e5c6611535) (w 0x1c94474848d08aa 0x110c0bf84bf0a5a 0x1fbc3c884870a16 0x3ec423806b0056)) (q (w 0x21245e6c1030116 0x2ef65de812d1272 0x14ac5e7cbc70e49 0x2f365e6812c97a3) (w 0x14bc39288e91741 0x2f56477853097a7 0x187c19384470c72 0x1e4442988510c12))))))))) (q (q (q (q (q (q (q (q (w 0x6b40db865d0fa2 0x143c3f74bd782da 0x28fc49c884901fa 0x29825ecc9391092) (w 0x1c9447488fb1746 0x185c5eb852f107e 0x12fc0b680fb0fde 0x2ef449c88490902)) (q (w 0x2f3c2994ba397b2 0x14ba5ebc8510882 0x2f6e25f8bcf979e 0x5b449c8bd71091) (w 0x2e8c22a8bd9177a 0x47c5de4ba3976a 0x26cc3be4ba39746 0x135419388d70c3e))) (q (q (w 0x2ef62f589b49367 0x4b25ebc4430a69 0x1e4406a8bd980d6 0x1fbc0ba817f0fa2) (w 0x2f760b6808b01f6 0x211c51f8457179d 0x2f7e5ee84cd0206 0x214c5f0c65d0c2d)) (q (w 0x211449c884917be 0xf3c48c4ba39746 0x2f8e47488d897bf 0x2f965ef844110a1) (w 0x2c4a5f3cbc70e01 0x2f945da4be986b2 0x20fc49c88490302 0x24e4424850f1746)))) (q (q (q (w 0xb2c3734ba3977e 0xcec0228af90dfe 0x142c5e746e7930a 0x2f7442387ef08ae) (w 0x214a4c2c10301f6 0x21244b28985099a 0x20f406b88451272 0xf342b84bb59746)) (q (w 0x143c58945c78b8e 0x1c9447d8bbf86b2 0x177c504853497bb 0x2fb61d9847897d7) (w 0x26125f7cbdd0a69 0x211442487d1099e 0x2f6a4c2cbb51272 0x28fc582848708aa))) (q (q (w 0x22c0818035108e 0x1f440c582c705d2 0x212419e8349107e 0x20f44c280df1272) (w 0x158c5dd4bb59746 0x18043248b0504d6 0x2ed417382eb0bf6 0x2e8c41e898501be)) (q (w 0x2eee06f895c976b 0x2f6e5d1883d130a 0x180417480350115 0x2f6c322890d090e) (w 0x20f44c280df176a 0x15840fb408b9746 0x141054bb5806a 0x294412381f705e6))))) (q (q (q (q (w 0x121c0a3834f176e 0x21245228bcd176a 0xb1c50e82e905ce 0x20f44c2893901be) (w 0x1bfa0a3c08b1746 0xe2c566812d008a 0x37c300846305ce 0x180c2ae81f6976f)) (q (w 0x4b22aec2e9143a 0x2f6e1c58bcd808a 0xbaa2aec2c70ab9 0xac01a812d0716) (w 0x104427f84bb0aba 0x1b9c5db8b05121a 0x261406f8939028e 0x185c0458ba3107a))) (q (q (w 0x51e4ed863e8117 0x7de1748a1d03ed 0xd9432e826515a9 0xd0c0d6880b109e) (w 0x157632e83928977 0x12ee1a181ad0976 0x1b9e1a181ad0ab9 0xbfc3678b370475)) (q (w 0x1c9447d86570b9a 0x93c28782510a56 0xd9c1b283610fde 0x12ec25f86e706a6) (w 0x202c4268809109e 0x21242208371022a 0x48c58b42ff9272 0x1c9c51f852a8977)))) (q (q (q (w 0x12ec41e89d7124a 0x133c252884708ae 0xbfc3e884ab108a 0x24e442484410116) (w 0x115c2668bd085ff 0x211c4228a3f0977 0xbfc42984a50956 0x22c49c88490882)) (q (w 0x1c9429542ff90a2 0xecc5f3846e8d9f 0xb642aa46e78c16 0x6044a4484d88ea) (w 0x3ec24687ef11d2 0x115c51f82ff107e 0x129442384ab108a 0x212442884410116))) (q (q (w 0x273c5d9408b9272 0x252217fc8d30b8a 0x234c17f88e906f6 0x2384426490d8882) (w 0x14ca426c60b124a 0x27aa49cc1810a16 0x213438749498c16 0x62c1e78a30930b)) (q (w 0xf3c1bb49db899e 0x24c143809c9463 0x42c5a08484966f 0x12343f78455020a) (w 0x2dbc423861f14c2 0x13543e880e5137a 0x2dd4422852f097e 0x64438787270efa)))))) (q (q (q (q (q (w 0x22c3d882f7107a 0x41408586fe9747 0x2cb442587ef03ea 0x212a5d9c5e70c0a) (w 0xd5435681f50b62 0x41432888d70dfe 0x2cb44e787ef0f06 0x187c4208809091a)) (q (w 0x2ede33186149083 0x26f42948485176a 0x2f9e08587ee976b 0x2ed422a8b2d1082) (w 0x18b430f8bb30c6e 0x13442618ba311da 0xb9c1878a1d137a 0x2dbc4238371058e))) (q (q (w 0x12fc26a87d101ca 0x22c3d882f7107a 0x2ed65d988469083 0x2ed25f8c9bd16de) (w 0x18ac301855b146e 0xb9c1a78bf109d2 0xdc43168247058e 0x26f4302884b047a)) (q (w 0x156c2308bb48ab7 0x26f4173830f1322 0x1ec417b883d058e 0x2ecc4c8455b8116) (w 0x44419189f5108e 0x39437f87d1069e 0x18b42ad80ab01ce 0x20f41b88247047a)))) (q (q (q (w 0x156e04587b105ee 0x2f3c2f385eb1731 0x42408288470fde 0x2e8c476855a8c57) (w 0x18144c8455b9082 0xc8c0738b211096 0xb1c4058b8d0fa2 0x18ac37f4b99909e)) (q (w 0x2e343e883230322 0x2e6442782c71016 0x2e8c47688410ab6 0x22c3d882f7107a) (w 0x26c04e87908c57 0xdfc08e82950137 0x514370868b00ee 0x294429780b30e62))) (q (q (w 0x11417981c106a6 0x18ac02680470216 0x1a4c31681910a52 0x1f4419188411746) (w 0xb1c405855b171a 0xbdc41e884f06e2 0xa8a2adc08b0f62 0x211c17987ef06a6)) (q (w 0xb1c088804d0216 0x1c9447d82f7107a 0x6442ad884516ea 0xb9a315c08b0f62) (w 0xbdc41e82c716a2 0x13343038ba311da 0x22c3d8855b108a 0x17ac3638ab08d27))))) (q (q (q (q (w 0x2cc05584730dfe 0x249417b883d0d26 0x22c3d88ba311da 0x156c42284cd0c0e) (w 0x33c37f455b8c56 0x70404d462b8fa2 0xdb4148828906fe 0x1dc028837106a6)) (q (w 0x27402e87908137 0x2364423810f0382 0x26c179828f050e 0x51402880770137) (w 0x1a2c34a88e9023a 0x14bc39887250dc2 0x1f440c88529017a 0xb9c19a830f12ca))) (q (q (w 0x156c429884f058e 0xbdc41e83711016 0x2dba03bc08b0f62 0x211a322c9590c8a) (w 0xb1c173864517a6 0x214c0c88077108a 0x1ec417b883d0ab6 0x11045ef40778116)) (q (w 0x21065f288468d27 0x1dc26788450c8a 0x6444b282e70fa2 0x1ec417b883d058e) (w 0x1de2ad88530116 0x191607380d30dfd 0x23a408e809b0289 0x1c94370868b0d2a)))) (q (q (q (w 0xcd4267852f0e62 0x9c01687d1061e 0x202c42789d31562 0xdc416381910a52) (w 0x2114059855b10a6 0xbdc41e80770c8a 0x1bfa04dc08b0f62 0x1de03b809b0156)) (q (w 0x276204dc2c714e5 0x29ce5df87830e5a 0x273c3c18bbf10a1 0x42c42387ef11b2) (w 0x1e425a8c0770222 0x2e662198447014a 0x1c945d1c5eb178d 0x2e623b7c5330ede))) (q (q (w 0x7043b78851153a 0x42c02288470fde 0x6442948111008e 0x21144b380770136) (w 0xb1c2ad885316a2 0x1ec417b883d06e2 0xecc51c40478116 0x156e026820a80ef)) (q (w 0x259e19782b913cd 0xbcc055804d0dfd 0x270e4e1852e9473 0x2e2254ec05d0239) (w 0x11ca5a8c61f1792 0xb1c422883d0182 0xf3c42382f312b2 0x15ec2b9857103fa))))))) (q (q (q (q (q (q (w 0x178c2f485eb0c2a 0x2f2432b865106a6 0x20fc32e808b0f62 0x23ec5a88853008e) (w 0x1c9c392892512ee 0x19744ac4b518a5e 0x97612e85b49733 0x12445dac9210ae1)) (q (w 0x1cac2d18bb0978f 0x11041a185330c9e 0x214442987d11792 0x21142bd84cd099e) (w 0x2ec625f89590c2a 0x2f2639288fb1511 0x187c2208bd38a66 0x2ec432e885310a2))) (q (q (w 0x2d44023883f1082 0x6c415c83989083 0x151c3028ae696a3 0x25164a285da95cf) (w 0x199a5d8c5c51512 0x1c444234667861e 0x118423f4711946e 0xf9c1e783ad108e)) (q (w 0x160c388861107ca 0x268c396852b097e 0x46c544877f0f06 0x187c04587b11082) (w 0x20fc428865d10a6 0x1c464288441008e 0x2e1c5efc4410a55 0x2e1e2e2861f099a)))) (q (q (q (w 0x21445c387111089 0x11c41f865d10a6 0x1c444b3873e8e23 0x63c3c881850fa2) (w 0x1ec4420817b0fde 0x20fc427880b0116 0xecc4b14047808e 0x143c08787ee8e23)) (q (w 0x2412023c047147e 0x28e44ae48418b4a 0x211a4b1c2c71436 0x1745e249678222) (w 0x120423186fe9473 0x2c2a51fc6451642 0x25dc53d4b8780ba 0x2f2c4244a7b91d2))) (q (q (w 0x87c3d84be5808e 0x198453f88470116 0x2f9442280471092 0xcec19e87d110a6) (w 0x2f408e4be5861e 0x6d43c887d100ba 0x22c3d8816d037a 0x2f8a5f8c0471092)) (q (w 0x2fc43f786850a2e 0x2f8e02388490352 0x258c1b085d30732 0x198453f884713ea) (w 0x2f940238849109e 0x2fc61b085d297cb 0x27d25f2cbe51089 0x1ba41f24bf197e2))))) (q (q (q (q (w 0x2fd6027849a97e7 0x11c4248bcb17c9 0x12fc132839897cb 0x128c423877917c6) (w 0x202c4278ba9043a 0x2a6c42280c10c1e 0xd9402388490cc2 0x22c3d88be5107a)) (q (w 0x2fde4cf8a8897c7 0x115c4288bf9891a 0x211430f8a7f108e 0x11c42486611536) (w 0x2fec5f1885297f7 0x145c53f884697c7 0x11c424866117c6 0x11d25f1c3670fde))) (q (q (w 0x2b8c4244bfb8e5e 0x23a42474bfd808e 0x115c563847497ff 0x1e4402e8a80958f) (w 0xe4c1cb832f0572 0x1c043b687d1036a 0x15ec1e78bff0dd2 0x211c22b88510c2a)) (q (w 0x202c4278bfd0946 0x21243308a9b108a 0x1ec45f2883d008e 0x224a197cbe30116) (w 0x2ffc5f94893837a 0x1e4402e8445079e 0x21442bd84571126 0x2ea42518615108e)))) (q (q (q (w 0x2a6c422832f10a6 0x1ec4405884f0cc2 0xcbe02388490116 0x2cc4de81d90ef5) (w 0x115c30583b3158e 0xd4c4794791879e 0x15c40fe85e905e6 0x2b743c185c51372)) (q (w 0xb1c2478713139e 0x211442883cf08ae 0x212453f88471536 0x20f430a857b008e) (w 0x1ec4197883f05ee 0x258c41e4a818116 0x1ec4197883f05ee 0x26c10549638116))) (q (q (w 0x20f45f1c2c705e6 0x1ec4197883f05ee 0x115c4dc4be58116 0x2ffe0708b2097fb) (w 0x1fbc1ac85171311 0x1bfc0848105108e 0xd3c48a884b17fe 0xc3c5f2823d048e)) (q (w 0x26c179896303fa 0x214417b883d058e 0x20fc540865b10a6 0x212404587b1065e) (w 0x129c51f4963808e 0x115c47f8845097e 0x211c3f78b2d1766 0xb9c1878109020a)))))) (q (q (q (q (q (w 0x2ffc37f80cf137a 0x2a0432d8853058e 0xcbc41f82f7107a 0x11c424808b0f62) (w 0x2ece5dc876a947f 0x211430384db0c72 0x1f4452883230c8a 0xbdc41e82c7147e)) (q (w 0x196c429861f10a2 0x1ec4197883f1502 0xd4c02388490116 0x29b45f3464592c6) (w 0x1914479877f133a 0x196c429861f10a2 0x2124540896306a6 0x19163228967008e))) (q (q (w 0x2a7c064899516c1 0x444423810b0fde 0x258c30f82f7107a 0x191442585a50c0a) (w 0x2a0432d885310a2 0x22c3d8832f107e 0x2eca3e8c0471092 0x258c1a987ef8c3e)) (q (w 0x2a04428865b10a6 0xb9a4b1c0471092 0xc3c1918ab10c56 0x214c17b883d058e) (w 0xcbc41f8a810cb6 0x11c424808b0f62 0x19c423a408b8fa2 0x22c4b18636865f)))) (q (q (q (w 0x191442586050b4a 0x196c42888530c3e 0x11e02388491502 0x154a045c3b308e1) (w 0x2f3a315c5470afa 0x198429f464588ba 0x11fc01984808a7f 0x14fe0dd853e8ce3)) (q (w 0x14d23e8c06f132d 0xb2c5a0483f830a 0x212e24282eb05ce 0x258e05e84cf08e1) (w 0x14fa4b3c5091459 0x1a0403c453f895a 0x1a0630f875c80f3 0x192a4cac3430c9d))) (q (q (w 0x6a41c949978686 0x28fe33d873c945b 0x2f82540ca910aa1 0x10442414a918956) (w 0x2d3424044118902 0x2a2453585709683 0x187c1d1839f0b8a 0x118424f8bf4969b)) (q (w 0x154447185da96c3 0xf8450c8ae891c7 0xe741cf888b0b12 0x2d3628b8b4c95d3) (w 0x256a5d9c18f13d1 0x2ee623084a101b2 0x12025f2c17b0a5d 0x9c42e04be788c6))))) (q (q (q (q (w 0x278e19089e29803 0x2ada560c57d1581 0x138c40b4ab78552 0x301615285de9807) (w 0x234c2c188eb1729 0x15c2603c3a10882 0x17142c18b950de2 0x195a1cfc3a3073e)) (q (w 0xf5424d43a3923a 0x37c2508954972b 0x255606588188943 0x2ebc4438509180d) (w 0x3ec5a687f49813 0x220a5a6cc091132 0x15ec44a8b4d0206 0x301c44a4b4d8c32))) (q (q (w 0x2d3425688870a16 0x3ec3fa81031106 0x301e2558616969b 0x30262a884bf1679) (w 0x149a605c2d50df5 0x13b423f44b98972 0x303e06f82e8981b 0x26f2293c3ef0a4d)) (q (w 0x129430c4c1183d6 0x7ac16482e49827 0x25061578940982b 0x23541e7821307c5) (w 0x102425883e88427 0x30661a487d4982f 0x15c42ba82810401 0x307630f8b889837)))) (q (q (q (w 0x160c2e34c1f899a 0x64c0c0878a8b8f 0x266e0c8899a9843 0x308e05c80c70cdd) (w 0x1d82339c4cd0ce5 0x1f140058011002a 0xc4013822c984b 0x30a632e81f8984f)) (q (w 0x263e30f8327131d 0x14ca615c3250c71 0x1922616c44302fe 0x1b3a2fbc5f70686) (w 0x142430384cd0eba 0x208440e844108ae 0x73c0e684a50956 0x273c46c46cf8c3e))) (q (q (w 0x115c28485f5185f 0x26222fac1cf039a 0x11043b749898396 0x60428784a51042) (w 0x1dee22b877a9863 0xf3c46a89210921 0x30d641285091867 0x30de0e589151069)) (q (w 0x30e626a83231369 0x20a25c6cb8d0f99 0xb9c608830f186e 0x135440e87cd01ca) (w 0x1424163852f16ea 0x30de17d80470322 0xbcc26a82031719 0x179c1a983731322)))))))) (q (q (q (q (q (q (q (w 0x236424688d7103a 0x1c9447688e911f6 0x20bc0e38c370e4e 0xbec0238509058e) (w 0xb9c05586f4891b 0x80c19a8b8d9562 0x20bc0e3809b05e6 0x309c4364c37858e)) (q (w 0x145c61988289877 0x44411988210b1a 0x30ca61ec1cb008a 0x30fe41485170396) (w 0x42405588191042 0x206661d8c3d0dea 0x1bd461dc0db1641 0x310616380ff01ea))) (q (q (w 0x3104621c2fb0f59 0x207434c8820988b 0x196c5d484a714fe 0x284221878c8d33) (w 0x10cc4de8797005e 0x208437a876f01b6 0x1eb408180ff01ea 0x1a64412850f05f6)) (q (w 0x20a45af87cd02e6 0x1fac40c8809188a 0xa3414882891022 0xb1c11e836506da) (w 0x30fc3f5469986a6 0x1bd408888210216 0x2ac416382e70156 0x71c4178699066a)))) (q (q (q (w 0xb9c06b8c428f1b 0x7c412783611022 0xcd417281eb1012 0xb1c0e3882f0d32) (w 0x2f7429748198f1a 0x209440e850f099e 0x5cc6218baf01be 0x1fac40888190f9a)) (q (w 0x93c404836b06c2 0x1e340f881eb106a 0x1a6419a82e705ca 0x1a66163882f038e) (w 0xcf43c6c2fb1021 0x26c05586f51562 0x31043d68c371012 0x2c5c3c648198d32))) (q (q (w 0x1eb461b88091032 0x2823c6c6991882 0xa3c143802f0866 0x26f43cb876f0386) (w 0x36c4e98acd066a 0x6042878c311562 0x3d43f588210dea 0xbec3d680fb0206)) (q (w 0x19744128811106a 0xb1c179809b0cb6 0x20bc0e3878d1012 0x2022017c699186e) (w 0x1a6461b81c385f6 0x143c61948199022 0x40c3f588251042 0x2d7e0e580fb175e))))) (q (q (q (q (w 0x2c5c5af88190f59 0x20623c6c78d1052 0x1bd43d68ab1067a 0x185c3c680ab0246) (w 0xbe34c809b005e 0x1f3408580e10de9 0x2ac0bc81830fd6 0x208422b8b2c8d33)) (q (w 0x1bd408581110fd6 0x20e407280e1103a 0x30f23c6c0ab005e 0x42c3f5804d0452) (w 0xc0c14489808453 0x11c11489f5045a 0x20bc0e3861905f6 0x206604d804d008a))) (q (q (w 0x2064253848d1049 0x1408880eb1042 0x20e43c680ab022a 0x98c613448d805e) (w 0x20a433b88349033 0x20d233bc1c90b1a 0x15b42d181470882 0x128c30188250a92)) (q (w 0x181c5648821092a 0x8d4131834f0612 0xdc416386770c32 0x2ac419186990166) (w 0x136c01380310066 0x123437a80e7103a 0x1f3401788390156 0x70a184c1c30f1a)))) (q (q (q (w 0x263456841c39822 0x18142c485a50f72 0x20d430f81c31052 0xb9c187802f1072) (w 0x1faa0e1c309058e 0x14242878821021e 0x20d430f85c51712 0x16c412818509aa)) (q (w 0xcec3e6802f1072 0x1345c681c31022 0x1cb45bb4309858e 0x235c07287830f9a) (w 0x187c0bd85f5103a 0x1984534448d8a2e 0x208424688251796 0x1bd441481110c0a))) (q (q (w 0xb9c17280ab03e2 0x28043f5824f1562 0xd4c1b2836706c2 0x71c106830905e6) (w 0xbc41c82c7105e 0xc260e18811022a 0x1341148bf10465 0x2ac37a809b008a)) (q (w 0x20bc55882e705ca 0xd94051404d858e 0x20240268a010453 0x71c0e188110612) (w 0x15d2026c2c7105e 0x70e0e781cb079e 0x1faa0e3c5a50aa5 0x1e04064830981f6)))))) (q (q (q (q (q (w 0x72c2e2857315ba 0x40c410448d839e 0x204441a848d0beb 0x12b452d8ae30af6) (w 0xbc41c804d0f5a 0x2a242878308891b 0x17142b98add0f02 0x2c12184c1cf0396)) (q (w 0xc2441a46778956 0x187c02687ad0af6 0x1234412802f1072 0x186436788348613) (w 0x1eb401788390612 0xbe2468825009a 0x1694568898d0c69 0x39c42c404d9052))) (q (q (w 0x73c0e48ad28613 0x3fc07a86f4891b 0x1b3e4bb81c28d33 0x1bd60f480270461) (w 0x133c28781751559 0x20be2bd81c28f1b 0x15ca42cc60105d1 0x104c1e349819556)) (q (w 0x20a4302804c8827 0x29a62808a88809b 0x2aae0e781cb15fd 0x2b2630f85090ca1) (w 0x1f3257fc1850f99 0x2cc06c82dd064e 0x203430481c9039a 0x264c2404b05805e)))) (q (q (q (w 0xbc40686090956 0x20743628b0511da 0x203430486fb08aa 0x264e0e681cf005e) (w 0x120c096802b0d31 0x20443e681ad0956 0x2c144c9831f064e 0x1bec22a881d0d8a)) (q (w 0x73c017880d0c12 0x2f242954699839a 0x264c3198bb09327 0x169441a4b058a12) (w 0x15ec2c6882915a2 0x2d7e017880d0c12 0x45c08c8b730909 0x264c16e84bf0166))) (q (q (w 0x115436281c9160a 0xbc40686090df6 0x142422081cd039e 0x209208bc8350b06) (w 0x2d7c30c8117094e 0xbc40682f91012 0xbdc406411791c2 0x45c40e4119805e)) (q (w 0x45e30f86990f5a 0x45e08b87410385 0x203234cc7411555 0x20d2582c02f05f2) (w 0x1eb208bc1170b06 0x25e42464b73948a 0x236428b87ea92f3 0x187c37d870f01f6))))) (q (q (q (q (w 0x115c30481cf039a 0x1fae017880d022e 0x15ec5af86cf0e65 0x2e36256861a96ef) (w 0x2b3a5eec2f51011 0x1334404882516ee 0x46423982f91022 0x30422b86090e02)) (q (w 0x734340802f101a 0x203422b8609039e 0x45c3f587ad005e 0x105413885be822f) (w 0xb7436786c284e3 0xc3c1a187cd018a 0x203430781c9039a 0x2b422dfc57b005e))) (q (q (w 0x2024383858d0e72 0x183c06082f908e6 0x1a062bd802f101a 0x1f3622085090a55) (w 0x1a043d68baf104a 0x192c32484bf0b46 0x18542df883508ae 0x123624688288b7f)) (q (w 0x73430e86fb0d31 0xbc406860f039e 0x1b3c39241cd8af6 0x15ec41a81cd0b7e) (w 0x45c41c84570c2a 0x20a44bc81c2839b 0x2034307857b0b1a 0x20445ee8615005e)))) (q (q (q (w 0x70e017880d039a 0x20d40e6c5091219 0x196c32e88251022 0x45c41c84570386) (w 0x45c50f88388387 0x204417b8b728b7f 0x2074017880d0b7e 0x1cb43a345bf8386)) (q (w 0xdec220882f0a66 0x204428485bf1312 0x12ac4128be1106a 0x20e40e1881d175e) (w 0x30d44144681822e 0x202432e858d1536 0x1eb417b82f91022 0xbc40681cb0d02))) (q (q (w 0x70c40e81171072 0x100c27041178b7e 0x16fe4bb8aaa8387 0x464340c1030f59) (w 0x1a0658286808233 0x45c410857b146d 0x45c51b88208d33 0x209457f89de8d9f)) (q (w 0x11fc60684bf09f2 0x2d7c2aa8839075a 0x1d043a388e10e5a 0x20a430685c50ae6) (w 0x202434c86cf0b1a 0x73c0e481cb160a 0x118441a802f101a 0x72608b8821093e))))))) (q (q (q (q (q (q (w 0x7243d681170be9 0x15ec2c6848c8393 0x20340e4881d0c1e 0x1a04404448d805e) (w 0x187c266804d0b1a 0x19743308839104a 0x15ec41a81171042 0x1cca026c1c9103a)) (q (w 0x1236404848d0b7e 0x20d4026881105ea 0x2e742bd802f101a 0x1232026c1171042) (w 0x15ec02687ad160a 0x1b5c598404d906a 0x2b742878b690f02 0x2e9c2b989930b56))) (q (q (w 0x8e411b81cf0396 0x2034307882d102a 0x2074266861f005e 0x160c41a85c50392) (w 0x197441288390882 0x208430c86150946 0xdc40268835022e 0xbc08c8810805f)) (q (w 0x4b2017c1171042 0xd41e3404d80de 0x4661d68556822f 0x1eda0e4ca6b1511) (w 0x105460041cb969a 0x8de2c98c16839f 0x95211cc5891035 0x135c1dc42558c0a)))) (q (q (q (w 0xf1e304898e8773 0x224a20ac59314bd 0x614524448d8cbe 0x17d63028b3e8b7f) (w 0x2db2340c5890dd9 0x14243b74699830a 0x114c1f584508d9f 0x3b400380f088a3)) (q (w 0x3c62318b5a81db 0xbfa229c60b0ef5 0x18244d946d78a12 0x308c52e846e8ddb) (w 0x10ec21a80551356 0xbc06383e107c6 0x130426583e88edf 0x1eb603089a88ef7))) (q (q (w 0x5423dbcc0b08e9 0x15523f5c64f04e2 0x1bbc39c88098426 0x2524380870712ee) (w 0x2036305854708ae 0x1dea408c05b10e5 0x183c4a484751846 0x117c2474815805e)) (q (w 0x36c3c7445f879e 0x20762c6822e9037 0x104401a85610791 0x11042d281468823) (w 0x20961e785709043 0x145c3ff48298a8e 0x20be4618b46905b 0x1c9a01ec03d0401))))) (q (q (q (q (w 0x20d62d289df13fa 0x154241cc3cf091d 0x17bc2f383b10b4e 0x24360738b7e9127) (w 0x249426b89f308dd 0x36c5ec497991da 0x263e16383089313 0x264e25481bb0259)) (q (w 0xfe41d284ff0909 0x81411649a987da 0x26ce4dd87b8840b 0x1a44a08205049d) (w 0xb2c5a089a907f6 0xcb419d81d50c02 0xbac1748339067a 0x816255898f01be))) (q (q (w 0x22d2196c3a91351 0xcb24d4c7dd09aa 0xcf419d80ff01ea 0x263c10281d11776) (w 0x6243e5420581be 0x5fc3c4432d8f16 0x1da2196c32d02ea 0x1e8c008800b002a)) (q (w 0x11c41da89aa9377 0xbc31985ab08e6 0x9dc14085de93fb 0x177c12b84149493) (w 0x2a4c32b44158bb6 0x101c2d4894a94bb 0x297e01785550aa6 0xbc28885151295)))) (q (q (q (w 0x112c224800a9527 0x2b462fe84849557 0x2bfe29984030a5d 0x20ca356c02f0d59) (w 0xbc3324833805e 0x26ae01789aa8ccb 0x19a2337c02f0cdd 0xbc0014669805e)) (q (w 0x1ae601786b88007 0x1aea044c02f0111 0xbc35b46bb805e 0x19b6017866c8d6f) (w 0x2ce211dc02f0475 0xbc4a54b05805e 0xbe01780b49297 0x231405ac58d0c31))) (q (q (w 0x11fc1d685571663 0x22ca59cc5e90bc6 0x1ef259ccb3908c2 0x2ce459fc49f0956) (w 0xecc2ab4b39897e 0x17a42f18b31114e 0x1f1c25288b28aaf 0x94c4698b390aae)) (q (w 0x175c20d8b331296 0x1654297853315fe 0x14c22abc27b0396 0x175c2e586bb0ef6) (w 0x1dee13d85950542 0x10ec3f384d30a61 0x155c1bf44d39772 0x23a439c872d0dba)))))) (q (q (q (w 0x1b0c36486cb0d8a 0x235c32b88df0302 0x143c32a862712f6 0x2efc468455786b2) (w 0x252c1d885508d93 0x227425287ba8763 0x2cc608188b28d97 0x23a45df87c711a6)) (q (w 0x173c4a58aff0e4a 0x165446f827b04a6 0x72c313897b0cae 0xbd4023855705ba) (w 0x178c4be818105ee 0x94e1ac850f0caa 0x77445984d31295 0x1f1c46285d111a6))) (q (w 0x1b6c47481cb0b2a 0x1c342e786df0e5a 0x237c2c686c915f6 0x189c4bd88d70cae) (w 0xbd4023855705ba 0x19542f1897d05ee 0xd64129837f0a1e 0x4d38302)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,1053962173398220933),(6,954848893111279751),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,7674638256168252850309),(23,168797668150216573936684183442075429158916),(30,1324083581899038729),(35,1376296),(36,113260906135695),(38,7969754636150751002757),(45,1843241),(59,12544240884268098887705),(60,14315015698960621871108),(68,389300641935232441916208542080817074249745),(69,1531279404817883156),(71,53198639737299335484866695),(77,12752167047),(81,104465551450281),(90,15369699497),(100,1720443782971269151),(118,954862087519273109),(120,1026939476591943827),(139,116561924366501),(140,107601666485343975293861924),(152,11990861078954968186946),(156,66497856896837421320347788),(158,65893578449967793822720146),(160,708130115659372099509044879381),(163,309520072655047512638869700640),(225,105181121517887267174752284),(227,881451091183207301929778298916),(228,197370525392990),(229,548888),(230,508960090045956161),(231,16913375373),(239,10773389459995748507652),(240,10773348923201055662084),(247,99517413433477),(251,8412530547011919970436),(252,77380587377131808972079252),(253,1026919682631049348),(256,1324083581899038726),(258,8265100717857529208985),(261,95668787273862),(265,886464203882918355147369553957),(267,1135032458745126981),(269,5192923326925279062997258722361504),(270,9335106449725394895010),(271,4612077878328240087065),(272,31435023104301719850483720),(276,106114818891945),(283,15053034108739421585474),(284,13577366650332836798481),(285,1769972931565568044),(297,945815508863503159480648196116),(298,14020088513049668231213),(302,307042983687519092713074475045),(304,1153060604975915181),(306,633901773306272447823716139170),(308,125355601207437),(310,2941269),(312,15906668685),(337,1720443782971244575),(348,8633945523490613641361),(383,508958440778514494),(386,4612077878328240087060),(387,544759509646406076895413289100),(388,959366238378991749),(389,138555311210687),(405,117268165960611931365933084),(406,711654512695975969),(407,7221379653189542463486212480466964),(409,8633927506343123763357),(410,9335106447525834768546),(411,9335106447525364908189),(415,8633945525139679756445),(418,75867068865325044331724948),(424,1135011022027219100),(433,8633945526239057166495),(436,1612349146718314566),(443,4612122915425703477313),(461,80273342496835),(463,7583957059),(465,4058720597062372016160),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,32519705020853701596584455240803633361169395597356),(475,12101532542244747280389),(476,1878069770868924493),(477,12544240884268098854917),(478,11953940565911115702276),(482,125358554316997),(483,1711436584387518493),(484,125358017388676),(490,13826056326),(491,14362927238),(500,15053020595190753755202),(502,923326993851793540),(505,932334193106534532),(508,986377388634980484),(510,119860593524899),(520,70427898945374174525563028),(521,130306356584580),(522,500916249433740747871160036878566971506754),(531,128452427041132916653998094),(552,15034097808),(553,55531176370212),(559,22951944211),(563,981902380739747986),(568,1531274456545656852),(571,170160459457165872263389095287473587060756),(572,287231408959917638049996210196),(582,9335106467317849276561),(585,13209409048328719286359),(592,990910129817165977),(603,126941712488478997090025498),(604,1008928926910234782),(605,4612122919274128515152),(617,7748457377972795560582058359382036),(643,12986944727088862855199),(659,1008928925903593630),(669,77681785940487368946647176),(671,1013431976714576025),(676,1868003),(683,945879585769032141942515032088),(685,11678318759),(686,1139516821349040288),(718,1958094),(727,1612345847780614223),(729,13429734148748914294828),(730,307042983687519092713074475052),(731,13429788191944442740780),(735,35062427820024499074736153),(736,138554371571884),(739,196820165476431),(745,1053947328648847525),(762,940942028867007175288410374204),(763,9445872506202622533789),(789,13134604260167631282212),(797,1711436585126035516),(798,127558449897625),(802,3579091739248268337184),(812,115465624137407002147602494),(818,1751936540138848260),(819,869291495844470845),(820,1787965337157812228),(821,11400650838089163833364),(822,1751958533056086060),(823,1842008532686258180),(824,990910679573217413),(825,126035128903314407644758076),(826,35062427851553545898213396),(827,959382182505652377),(828,1153027620096827559),(829,3547445),(830,1711436585461653596),(831,3318025),(832,37783101282018770190213128),(833,3350799),(837,3547417),(838,3186971),(839,3318043),(840,3350811),(841,508960090515759136),(842,3547421),(843,3383583),(844,35062427860559644097486873),(845,3547423),(846,3350817),(848,3252517),(850,3350821),(852,3252519),(854,4095582550115855319084),(855,1544791851490902024),(856,1062975421308764229),(857,14352044320389790793794),(858,14499618272979467206722),(859,1783483730447679532),(860,1819512527466643500),(861,1842030525603495980),(864,3350833),(866,3416373),(867,14020376745076497219676),(869,977397673143992344),(870,125906699329709),(871,3579060207452061696031),(872,3252537),(873,14020088509750529458235),(875,508960090045956158),(876,129202415255684),(880,3547457),(881,14794766178158820032578),(883,3726665691837676298322),(886,4612122919272450531357),(887,3481929),(888,2941257),(889,14942340130748496445506),(890,8560104494653659848837),(891,14610298737421724516418),(892,126035018123768025208995866),(893,15385134060406556999730),(894,80273342496875),(895,756685010740740136),(897,287233524580110973599890964488),(898,3449173),(900,117658348167263),(902,34155622684767196247621664),(904,287233524912201906522698317844),(906,3449189),(908,1026900988382969956),(909,954843394345042004),(912,12950091770787864870978),(913,864771401797632064),(918,3514721),(919,103065206253218178899132484),(922,1032479775865302696979031826500),(923,3137845),(924,3481957),(927,77379886400860856299806865),(929,3449191),(930,633896030576466281221019943071),(932,307042983687519092713074475057),(933,2271899778577775274351287710793772),(935,1134987379439861884),(939,3481969),(940,80273342496880),(942,15237560107816880586802),(943,963850593599782998),(944,684627416702812184),(945,1008886589873487968),(946,684626315781480472),(947,810728206269186100),(948,657604719426961424),(950,12544348966810663952413),(951,31060567273402878665893896574991126916960677601301),(956,4280068014048962846740),(957,479136350221709473278985999079761080885280),(966,35062427820014600987058196),(967,105563385004096),(968,99512581021781),(971,8412530547011919970441),(982,83572547723273),(987,69292905601646413493401385903942180901),(988,14020088513050473963580),(998,1585329197751697495),(999,106115020120092),(1000,7969754636151019479173),(1004,76169411000695342704590996),(1013,633901773084911518938060529812),(1015,209465354625086),(1019,1724926491542208543),(1028,59490174161317613764472260524755157033),(1030,31435797966662248050491433),(1032,105559559241769),(1034,462801633332184016474644802299873380966406),(1035,9445872513899271258316),(1036,6973648475517619445893),(1037,864790644526325824),(1038,1031421083033845924),(1040,309520072839532970524059074592),(1042,1612349146718290007),(1044,1612349146718314583),(1046,1026907583170732119),(1047,1026940575633997924),(1049,3969690553638714945877731433676775144420655140),(1050,309519165813126866225405919264),(1052,22951944274),(1055,12986944727638283100185),(1056,2535603292889062664218526616354896),(1057,12080504884),(1061,66498779337639292866560134),(1062,1032473428562000832011971362869),(1068,116010624778388),(1078,99517144924293),(1088,810733703222796349),(1090,7859263343234412232836),(1092,98966315237428),(1094,77379886400860856299815057),(1096,1153027619291521184),(1097,13134590744420476936269),(1099,12987016787981905698841),(1101,6493974569610130817105),(1129,188022797295698),(1130,196819360079910),(1131,210015110283326),(1132,188022797295701),(1133,6383316631413488566420),(1134,940937193163764747767149928516),(1135,210013029818430),(1136,3416421),(1137,2353039321721917269672125079879748),(1138,1540284404713701407),(1139,12544348966810663755796),(1140,3383639),(1141,2810185),(1142,3416445),(1143,3121505),(1144,309521886338974382107604516944),(1145,210014909112382),(1146,563012082606669862),(1147,17181712537),(1148,4612068869480053448724),(1149,3383679),(1150,3137917),(1151,37783211921961261162004511),(1152,84121498599454),(1153,3121521),(1154,2535603292889062664220725840937040),(1155,194071185047614),(1156,141304223498304),(1157,141295566454848),(1158,7859209291242790887558),(1159,508945244021202952),(1160,2810197),(1161,14130498728526183006240),(1162,563012082606768166),(1163,869283249036984350),(1164,3579091736498750930976),(1165,3137889),(1166,1724931989905735712),(1167,37782141889192951520952351),(1168,2941271),(1169,107598678058756989319151652),(1170,3416405),(1171,13023923784178958221332),(1172,1049444273005002792),(1173,29319919527919614859722784),(1174,59155838735741777242160202555335680068),(1175,240188780329896536974230421536),(1176,210015110414430),(1177,1535780805421957152),(1178,210015110414398),(1179,6863004042621361627236),(1180,12986944724889504325663),(1181,4612194980716322717732),(1182,14020088509750529646652),(1183,689132662241525788),(1184,8633945523490613698722),(1185,1720480617080553534),(1186,14130714927699797540944),(1187,1153060608666992819),(1188,1531279404817883218),(1189,262470492037476332793191841836),(1190,103366241001619),(1191,117110606307475),(1192,4612068869479718101021),(1193,9445872513898734166197),(1194,1031423831812808851),(1195,37783433305411991298629661),(1196,17181630677),(1197,9335025395928627650708),(1198,12617949332),(1199,37783433354950489835978772),(1200,2924885),(1201,12544222866020157857817),(1202,139100368904340),(1203,12986944724889839869981),(1204,3514709),(1205,9297843613625530097688),(1206,6641553030194527731764),(1207,7895931627206777421888),(1208,725165861937872926),(1209,127554691555464),(1210,1153060607593250925),(1211,3383655),(1212,126035128930346450769559629),(1213,210013231210558),(1214,210013029646387),(1215,37783101322570960462135344),(1216,4058752124459726389286),(1217,1720563080452825150),(1218,849258302747764551326900977717),(1219,711649014467035166),(1220,7969808679346279424133),(1221,9445872482559699689625),(1222,3121509),(1223,117110136447109),(1224,1711436585662906428),(1225,8301994206003069091976),(1226,9445872506202152771741),(1227,9445872513898734166173),(1228,1540284404713799750),(1229,711652310518341665),(1230,3449175),(1231,3137879),(1232,1724930340168548422),(1233,3449161),(1234,31435650401713008196976648),(1235,31435650401713008331194376),(1236,9298122869238288588886),(1237,262468981064678267941168398340),(1238,76170960756909156876255428),(1239,11946737727),(1240,1932097572764778528),(1241,63145550647122476797166260155119534116),(1242,309521886338924840862301519904),(1243,309521886338924839761984585760),(1244,62128246112294),(1245,981897982155816976),(1246,12148048020),(1247,1026919676791791668),(1248,2793801),(1249,4501442454832206561312),(1250,7047444454062500708488),(1251,98966314582046),(1252,1932097572764876880),(1253,1724931989905834064),(1254,3121495),(1255,3514711),(1256,139100368904339),(1257,139100368904325),(1258,12544308442110800461844),(1259,12544222866021097578525),(1260,1585329197751713824),(1261,3579060210201981886493),(1262,1026926273861558336),(1263,1585329197751697440),(1264,1544788004811014176),(1265,114852565098911132782436397),(1266,3514697),(1267,77379886400854259230040221),(1268,12987016787982039646225),(1269,12544308443210781990994),(1270,810733700538114069),(1271,3121493),(1272,940937193163764738970586939412),(1273,114852565098911131373248581),(1274,12617949348),(1275,12101573072442370629640),(1276,31435650392705808942235656),(1277,1044961022799282245),(1278,3791296844209764524362264824247542944257703942),(1279,107598936367221066481573956),(1280,8633945525140149616802),(1281,106115020071060),(1282,103366240018453),(1283,1032498818955718821412696924228),(1284,3023201),(1285,279807093712985204193264795680),(1286,1589827848435712068),(1287,31435650392705809076748320),(1288,34155881083315910609518624),(1289,12101573074642400837702),(1290,287231408701640696420439924756),(1291,287236244847695065249961213972),(1292,2924873),(1293,103366241173637),(1294,99517749108884),(1295,16980443329),(1296,34156213174255431224524838),(1297,9335097462319832473764),(1298,6896593738639138200502571868241940),(1299,864776896871931929),(1300,102762974748764479068676164),(1301,1540284404713824326),(1302,9445746381771073093791),(1303,963862685005914137),(1304,563003285574426689),(1305,129205501501465),(1306,8560320698775009263749),(1307,15571017941),(1308,508954589870104593),(1309,15200680120022244499481),(1310,8449599696438547349637),(1311,2924853),(1312,3579060210201176481821),(1313,12101573076292473487368),(1314,15571001497),(1315,25703407647),(1316,13577312602188096593959),(1317,114852565098911132782731356),(1318,114852565098911132782338093),(1319,111225344864159682825683021),(1320,76169411045732989051043988),(1321,129206979297458),(1322,4612194984565888761904),(1323,36876406948852788856479785),(1324,1044961022799618212),(1325,15571099801),(1326,34156213156235533949059120),(1327,32519705027659348935003224510071125509804759826468),(1328,1720442133703827487),(1329,309521886338902317915691253780),(1330,4612235505416387600413),(1331,4612122919274463871008),(1332,210021687181425),(1333,3137895),(1334,22951944223),(1335,102763306875727298473205780),(1336,436899197338763296),(1337,4169401061503622447135),(1338,855781797614911641),(1339,633901773896626827518304231602),(1340,1612349146718167110),(1341,1860047126223577158),(1342,954848893111279748),(1343,17181712599),(1344,115758927359171785233547332),(1345,309521886338870791067555569684),(1346,4612068869479717904409),(1347,4612068869479717904404),(1348,210014909112414),(1349,210015110439006),(1350,1585320401255530525),(1351,1013430327178879174),(1352,139102516682905),(1353,262472003526792244406432153644),(1354,37783101322570959992520752),(1355,4280059004100794556445),(1356,1585320401255964704),(1357,17181712597),(1358,1261025489527668753),(1359,105565935476894),(1360,954842291477291049),(1361,117658348617861),(1362,15101255873),(1363,13171538285660035973180),(1364,1153060605445120093),(1365,8634089656273022886021),(1366,287231409033736142290602426388),(1367,8117540287063797440645),(1368,12617949317),(1369,981897982156210240),(1370,869298644079460476),(1371,13577312605488242237457),(1372,62870636594536924620849285),(1373,12544240880419607183380),(1374,1950076232515354632),(1375,102767107247278954608328724),(1376,196820165500998),(1377,4058752118411607195686),(1378,1720442134173540383),(1379,4280036485002139566100),(1380,1720443784515035223),(1381,4612208483818623180820),(1382,7969808689242353901701),(1383,15571099841),(1384,1022438075987951764),(1385,107598678058756990325923876),(1386,77379886400854259230048413),(1387,118210385412126),(1388,1612356293946572870),(1389,562997787881807901),(1390,3481959),(1391,841868142127126952721036771348),(1392,98966314860596),(1393,15101264065),(1394,15101075609),(1395,13134644792564009181252),(1396,9298185897643912855619),(1397,1135024764445753439),(1398,12987070831176964505632),(1399,1711506404651393084),(1400,138001327235220),(1401,6896653167013176940455133813817412),(1402,1711436585461653564),(1403,210562785665109),(1404,103366240837765),(1405,14227988564),(1406,14362214471),(1407,1585320401457225760),(1408,210014908588079),(1409,13134604256868827963428),(1410,63472786966907651102848931733105393708),(1411,1612345847981678639),(1412,124807187701924),(1413,12101573076290526912520),(1414,124806717800596),(1415,309520072839564499569741266961),(1416,1153027618216861757),(1417,210014304976958),(1418,869298644079050780),(1419,139101174407316),(1420,1873557925105778726),(1421,13134604257418583777348),(1422,114852565098911130903347229),(1423,9298023808193663434908),(1424,1031423832416747653),(1425,1612349146718314534),(1426,119687567288490562035482690),(1427,139101174407332),(1428,4612077878328575647773),(1429,1153060605445234797),(1430,562997787680579615),(1431,684626311486185496),(1432,10268573782),(1434,25636462686),(1435,52896666541324006669254792),(1437,990910129817288852),(1438,1153060609606778989),(1439,119311306506264),(1441,12101532540045589946385),(1442,1585320401322639391),(1444,13134604256868827963460),(1445,210014103388219),(1447,981902380337037398),(1448,633896029395852148002358796433),(1449,117110941851805),(1450,115154464449364470646194244),(1451,874042493927190146225609023556),(1452,8412688192243149996164),(1454,1134993975838253151),(1456,122060220833927),(1457,37783211944483109401493536),(1458,37783211944482007742152735),(1459,8634103167071704154309),(1460,14942340134597927993410),(1461,14610298741271156064322),(1463,120960709206164),(1464,15385107033861393260612),(1466,12987070831177568526368),(1468,12617949347),(1469,959366236432547868),(1470,869294244891959444),(1472,1589821251701473300),(1473,287231409033736142291944603668),(1474,578539513939231818018371331404382985797673),(1475,12101573076290526978065),(1476,4501501003276764282912),(1477,4501514514075646394400),(1478,140753059455129),(1479,13134644787616005505101),(1480,130307430326404),(1481,7084310912915574169664),(1482,8191327264458147479686),(1483,114852565098911132446892085),(1484,139102651064513),(1485,119861130461395),(1486,17181630617),(1487,139100368904345),(1488,22952001623),(1489,227057406296151),(1490,1720563081526624343),(1491,37783212016548400826384464),(1492,16980386008),(1493,14130768977492731273276),(1494,752169864831737916),(1495,16980385945),(1496,4501514520123631452240),(1497,12987016787982039588881),(1498,1544795152307732550),(1499,138554036191424),(1500,1139528917520195737),(1502,309520072249205632218578780192),(1503,1720437186572591135),(1504,1153027620096704671),(1505,20771540461079818391499963723638341652),(1506,508954589870039048),(1507,4058752124459726594118),(1508,194071990509662),(1509,15101239489),(1510,972865490711117959),(1511,3579091739247999860768),(1512,3579091739247999860816),(1513,4501514514075646296096),(1514,14056855885013754445856),(1515,1585320401322639377),(1517,77681453772978409201369223),(1519,1585329197751713884),(1520,16980312257),(1521,104465752768680),(1522,12986944728738600050713),(1523,990910679572709523),(1524,1720437186371264543),(1525,279807698175895011507852148768),(1526,287232618070236221363242401812),(1527,34155733486838724383997983),(1529,1855540226450571272),(1530,999917878962176135),(1531,188574432370782),(1532,549501283255115858),(1533,2353026940507877405000005461770260),(1534,62128246136870),(1535,1031423832416821381),(1537,77380587633862830483792076),(1538,111225344864159681416273961),(1539,17181614233),(1540,59155838735760513194089333094957686852),(1541,1032478869281591418403330236437),(1542,9335065929974743187652),(1543,959366238378950809),(1544,125906229469332),(1545,15571017881),(1546,1031427681311695017),(1548,9334917296341484306460),(1549,108209708009452894366793734),(1550,4612181467719021592608),(1551,4612181467719021535264),(1552,711647912471830561),(1554,981897982155882520),(1555,792726454291046533),(1556,9334921795541790883988),(1557,114852565098911131373051949),(1558,1585320401456848913),(1559,235851553103957),(1561,55531646148646),(1564,309521886338924840860489351197),(1565,1031423832416788613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b263e384ab114d 0xbdc269870d0c32 0x94c1ac81810a1e 0x22cc1ec8a2a89a7) (w 0x24bc23a87c7094a 0x249436d88e905ee 0x237c30c837f0dba 0x24ba36ec6550bc6)) (q (w 0x1ab236ec6dd0882 0x2bfc38688c503ba 0x16341bf86df0e5a 0x195c12984d30dba) (w 0xb740e5862712f6 0xbdc17a80470aae 0x19542f1897d0302 0x1c7a129c3590a1e))) (q (q (w 0x4d40ab44d38dc6 0x5040e180b90aaf 0xfa435986910e3a 0x14bc2998aff0836) (w 0x1cb436d86970b2a 0xbd402341c38dbe 0xc35582008d2f 0x55c0ad80a90082)) (q (w 0x2a605481568dbb 0x155a0acc42502b1 0x562348c3e90d22 0x1c7434686b3026a) (w 0x15d209ac59509c2 0x25a436e881507a2 0x1ccc39d869b12ee 0x231441983b30e7a)))) (q (q (q (w 0x143c2bd858d0b9e 0x566063827b0b2a 0x14cc57f841b0d21 0x1c5c474869b0e4a) (w 0x1a3605c80c50b2a 0x186425288d31165 0x237c0ac86918f8e 0x72c34685e90bc6)) (q (w 0x195c4bd86550c4e 0x5661ac850f0302 0x1ae434d868f0aad 0x5643bd82a10e62) (w 0x16540c080c50172 0x72c32a862712f6 0x143c1ac865704f6 0x155e59f86ca82b3))) (q (q (w 0x1a362448afd1331 0x14bc57f81410269 0x23a434d87250152 0x2cc43e340a98e2e) (w 0x5645df80a90d1a 0xbd434b81c306fe 0x237c0c082f70396 0x189c4bd88d70cae)) (q (w 0x94c1ac850f0caa 0x1ef2054c25305b2 0x1d242a8413585ee 0x50628384cd0766) (w 0x11fc3a481d90231 0x7f422a845d045a 0xa5459888d511a6 0x18b42c688c50a8e))))) (q (q (q (q (w 0x14a44538c070cc6 0x18342a381410d92 0x11043d288c500e2 0x2bfc61684bf086a) (w 0x143c1b8852f0a66 0x1d0c4ce877d11c2 0xdfc3c1872d0efe 0x16342bd82f70396)) (q (w 0x2a43c286e10d2e 0x1f1a08cc18106b2 0x143c08c814193b2 0x2a417b87830e5a) (w 0x143c0a041198302 0x2a417b87830e5a 0x115c45941418302 0x12942208691114e))) (q (q (w 0x1dfc4ce8a450c32 0x1e0c396853305ee 0x2a408c81410a1e 0x11043d240a98302) (w 0x15f44c041198886 0x8020a0c5470b8a 0x70e35b81598d52 0x2972129c4a31751)) (q (w 0x11042ef468d8882 0x1a4642687408d1f 0x1b2e2a388290766 0x1d8a36ec5470e21) (w 0x22ec00a800b0022 0x142457b8ac88dbf 0x1c7633783e88e23 0x1cf61198029045d)))) (q (q (q (w 0x1f1a3a4c5fb0c8d 0x2ec3ed47658eca 0xebc38e477b8182 0x213602d88ba902b) (w 0x237e2cd85a10c91 0xfc42b281170acd 0x213a08bc59f0b36 0x2f14458492f909a)) (q (w 0x25f6055812c92f7 0xc9c26d85a508ed 0x187c47944778c1e 0x25fe2e2897e9303) (w 0x2292515c353052a 0x28ac4654b3392b2 0xe1c1c088df119e 0x28ac2be88ca9457))) (q (q (w 0x2ce62c686149457 0x28ae51588c3070e 0x1a3c5a78a7f1175 0x1e044ce875714da) (w 0x187c2e286530efe 0xfc42c283671006 0x233c1a983fb07ee 0x28ac42788cb11be)) (q (w 0xe0614a83870702 0x11c21c3c0c110c9 0x45a515c56d075a 0x11845ca4a6d946e) (w 0x43c5a74b4196c2 0x2a5428785091006 0xfdc1f882950882 0x1974467858507f6)))))) (q (q (q (q (q (w 0xfc402d86df0b8a 0x232c42783fb07ee 0x14242208a94968f 0x2d3614a89591162) (w 0x5b447686c70725 0x14245648c1f0efa 0x200a363c4cd0c3e 0x2d7e2878b5b821e)) (q (w 0x2db614a8441152a 0x2db430386c71161 0xe061c08b4d114a 0xe02363c5ad1295) (w 0x17145a3884f0b0a 0xe06427884d1196 0x1a3c22089c90eb5 0xfdc1f886df0a12))) (q (q (w 0x16c426c4bf07f6 0x166c32385c50b0a 0x256427e4b4d8b42 0x191c5a68b4f14fe) (w 0xe0446788df0686 0xfdc1f885a1052a 0x232c427859b07f6 0xf2c5604381968e)) (q (w 0x2d3632e88de968f 0x237a2adc55b05e5 0x2ad612488cf156a 0x4b25b6c34309f9) (w 0x13b44264b7381ba 0x2dde30788a5109b 0x16842cd884d0c8d 0x2292426cb9d1162)))) (q (q (q (w 0x166c32384bf152e 0x1f9455a88650b42 0x2e744588b4d0686 0x2ddc42688cf0cba) (w 0x191c46585c5052a 0x2ad443285a10b36 0x233c32e8b9d1162 0x22c2426c8cb0b06)) (q (w 0x13f43078a7f0e06 0x12fc1fd83f1114a 0x1c0c4ac897a8e07 0x1f9405d844500ba) (w 0x21944268c250b06 0x2d343238ab50686 0x168414a88cf0cba 0xfdc15d89bb0b36))) (q (q (w 0xe0446583f107f6 0xc04258894a8e07 0x9f431a855304b2 0x16945c787b90b8e) (w 0x223c2c8854711ea 0xf82426c5830c3e 0xeb445888f5879e 0x166c2c6856514da)) (q (w 0x181442645658b3e 0x268c3298565105e 0x2384476897711f6 0x177c3a987510eaa) (w 0xfc42c18445152a 0x187c2e283fb07ee 0xfdc15d89bb052a 0x232c38183f107f6))))) (q (q (q (q (w 0x168432343818702 0xac1e445658b36 0x12ac06c8487025a 0x133426a88a50fca) (w 0x169430f88f1097e 0xfc41fd882f0c0a 0x16c023470387ee 0x230c49b85668eab)) (q (w 0x167c2cd824d0492 0x213607d87c4905f 0x154a49bc2c705e5 0x232a12cc25904be) (w 0x22944588457039a 0xe0443c8a45094a 0x294c18486d8839b 0x2c41b7810b092a))) (q (q (w 0x2194163860305e6 0x16840e687c505ee 0x21e42cf824d0492 0x1e4441741cd8702) (w 0x1f1445882f710ca 0x129c25684a3114a 0xe0443c81cd1176 0x93617b8864839b)) (q (w 0x25fa184c565119d 0x73430c497b8afa 0x25fe07d836e839b 0xaf24ddc2f70f89) (w 0x9241c08243039a 0x12fc2668308839b 0x3e43e886d88613 0x131c31a46d992fa)))) (q (q (q (w 0x90c15e4a538c42 0xaf61c082490487 0x27aa54bc35916b5 0x13b4452860b08ae) (w 0x196c2b284bf13d7 0x177445d85a5119e 0x25dc49287510d1e 0x15ec14a88250e82)) (q (w 0x17142c688c30a8e 0x15960e682bd1196 0x94c45d8b5f0d19 0x22c454b897b119e) (w 0x230c46585c50aca 0x21e414a82bd0b1a 0x7360e6857b0702 0x166c11382230acd))) (q (q (w 0x252a15ec1cd0b3e 0x125423345658b92 0x26f4301847b015e 0xfec2d08619058e) (w 0x73411382230b3e 0x23542a38690815f 0xaf4461857f0766 0x229408188b108ae)) (q (w 0x73411381fd148a 0x21e44dd80af10ca 0x2be05788650702 0x90a0e6c5871019) (w 0x2be12480af0702 0x2e9a111cc070f89 0xf3c56342278882 0x1c4215ec3b30487))))))) (q (q (q (q (q (q (w 0x210446143818b8a 0x187c53684410b06 0x133430388cb0b8a 0x198445d8a37114a) (w 0x22c430a865d119e 0x1dfc4ce8ba088cf 0x119c28485c51592 0x197445d88cb119e)) (q (w 0x284a233c6150cc2 0xf3c46988c311d6 0x229422b81170882 0x304c45885091196) (w 0x291430a865b1176 0x11ee2848692822f 0x193425f8b5713bd 0xecc2cd85a10692))) (q (q (w 0x167e23d88b0892b 0x22ec0c888cb146e 0x119c43c86150cb6 0x1f922e4c1170f8a) (w 0x11041d984950b7e 0x15f42e488a50c16 0xbdc4278865105e 0x1f140c888cb05f6)) (q (w 0x22ec2338879022e 0x229208bc6150cb6 0x233c43c8a451462 0x304c4588467022e) (w 0x172452d88ba8b93 0x306c00186aa8b93 0x185425386628d23 0x198a349c11708ce)))) (q (q (q (w 0x1e4445846ab8a52 0x229435588bb0946 0x213c432882f0d26 0x185430c82fb05ee) (w 0x1f1408b846710f2 0x27243a341178b92 0x232c1e78ac10882 0x6b43f244678a12)) (q (w 0x1424478870309aa 0x11042d286050a96 0xcec3f245c98c3e 0x18142d282268d27) (w 0x14045a088a4844f 0x11041138bb1099a 0x187c08b857b07ee 0x1c545c247038b4a))) (q (q (w 0x1dac3b8877312ee 0x11045d847118a8e 0x45c2bd85090f23 0x203646585a50c3e) (w 0xe62417c3cf1581 0x2bc0b681850d26 0x26743a184928d27 0x21062848ac90efe)) (q (w 0x23ae287817b17a5 0x2e7425f84671161 0x230c2cd85a10c8e 0x22c2233c1170b1a) (w 0x1724184c3091666 0x15ec23388cf044e 0x45c2c688c31196 0x6144ac859e88cf))))) (q (q (q (q (w 0x191c1a187e509fa 0xfc42d088cf11be 0x14a4465859b07f6 0x89c42083088b3f) (w 0x119c3e2859f0b8a 0x163446188cb0af6 0x115c3654227822e 0x22c445283098b8a)) (q (w 0x191c4328b9d09da 0x166c2d088cf156a 0x163446188cb0af6 0x119e11388bb022e) (w 0x171430f8bab0ca5 0xd4c18784670b3f 0x2bc0dd83970732 0x45c2c688c31196))) (q (q (w 0xaf2057c2271176 0x183445888a50176 0x219453f84ed0fca 0x2ad446f86470686) (w 0x230c2cd85a1119e 0x89c45d81170b1a 0x22ea057c0af0f8a 0x252a113c2271536)) (q (w 0x9f412a843d0602 0x176c3dc86350962 0x171c54489810bba 0x23ec3a987731646) (w 0x1ccc470873912ee 0x89c45283b30aa2 0x18142d285c50c3e 0x16344618547015e)))) (q (q (q (w 0x45c2bd888f0b22 0xbe411140af9196 0x191c1a1886509fa 0x16844678ab511be) (w 0x213c2cd83fb07e2 0x22c2111c0af0eaa 0x15ec2e28b9d1082 0x1d5445d88cb022e)) (q (w 0x1f92113c223015e 0x307c26a88a516a6 0x171430f850f1712 0x1a4c5f183671006) (w 0x89c3e282f910ca 0x213c3aa88bb0446 0x2be4658249015e 0x230c381880d1161))) (q (q (w 0x22ec08b86110b1a 0x88e32e88cf0cc2 0x15ec42081031161 0x233c33088bb022e) (w 0x232c05785c50cba 0x95622088ea844f 0x21945f183671006 0x213c11387c505f2)) (q (w 0x22ec467861f0446 0x232c05786610cba 0x27ac45d40af8492 0x1d1c492872d0f9a) (w 0x171425f88290e82 0x6441c384788447 0xecc30583490882 0x229427e88bb0f8a)))))) (q (q (q (q (q (w 0x22c44ac8a7f173a 0x237c32384bf0446 0x166c1fd83f10b42 0x230c05788790af6) (w 0x88e08b88cb0b1a 0x1ee42ee837511e5 0x2b7447687510f02 0x17142d2874112ee)) (q (w 0xecc54042278c3e 0x256454b88a51302 0x171411388291162 0x88c46786050b4a) (w 0x232c05788790af6 0x45c2c688c30a8e 0x154450c83e08447 0x1f9403886d88493))) (q (q (w 0x62c3e287a31006 0x5b40c881930302 0x23ec54b8656857b 0x9321bac5330e4a) (w 0x11042df87e5092a 0x1f12126c60b0766 0x200c452824d01fa 0xdd4280850f1682)) (q (w 0x1634461857b07ee 0x11ec45884410b8a 0x2bc43c8611057a 0x232c111865b1176) (w 0x176a111c117109e 0x23843ab855107b2 0x2a5c4c0877d0f02 0x89c56088291162)))) (q (q (q (w 0x88c46786050b4a 0x230c46585470b8a 0x45c2bd884f0b1a 0x28ca111c0af10f2) (w 0x200a126c223015e 0x1d6c4d8850f01fa 0x11ec2e288b10d1e 0x88c15281170af6)) (q (w 0x232c22080af10f2 0x252a08bc24d0f8a 0x213215ec5a90b4e 0x45c0c08803049a) (w 0x2522057c0af10f2 0x93631a811793de 0x20921bac9a11511 0xdd43bf85ef0e86))) (q (q (w 0xe1e1e785c51512 0x88c10680af125d 0x12e02583d4815f 0x18242a381db038d) (w 0x15540ef8550838f 0x14342e7865083bf 0xfc61aa8b4a8447 0xfde31183170c6d)) (q (w 0xfee26184391295 0x10e62ef82570bb5 0x1ae2233c4cb0a69 0xe5a24ac35706aa) (w 0x2b6447944ed86ce 0x164622b897889fb 0x2a242cdc5e90ae5 0xa0c2b945a18b8a))))) (q (q (q (q (w 0xecc49145c984fa 0x31e06386688d27 0x1b2e07080cf0e31 0x137e371871f09bd) (w 0x306236cc5b10c6d 0xc407546e3867a 0x18da381cb17164e 0x171420a471f8c46)) (q (w 0x1f162ed88c88f47 0x1f360cd81b50ff9 0xfa23f2cb17118d 0x144428a861f0b22) (w 0x200e19086d88b23 0x1c7a107c20f1645 0x197c1cc480d862a 0x107c2ed484d867a))) (q (q (w 0x189c562441f8832 0x219658b87b2909f 0x21e631383010ca9 0xa5e14e82970d6d) (w 0xa7626b84c70ded 0xbca0d1c1a30f95 0x1d3a0e9c1d503a6 0x2bc12746b781fe)) (q (w 0xd8e0578362849f 0xcda447c0af13cd 0x2bc1994337815e 0x229605789ac8667) (w 0xcfa458c0af1401 0x2bc56a433f815e 0x174e05785d29177 0x1d1239fc0af0e7d)))) (q (q (q (w 0x2bc10e4745815e 0xcd60578334843b 0x86a005c0af0015 0x2bc446421b815e) (w 0x9960578264911b 0x4215cc0af0571 0x2bc00a4011815e 0x230e0578b66802b)) (q (w 0x2d42246c0af0919 0x2bc4a048cb815e 0x2be0578aaa919f 0x245c3df81a90f55) (w 0x6b40dd87de91bf 0x245e50187de91e3 0xcaa491c00b0ecd 0x2de410d432b8cda))) (q (q (w 0x24be00a874e8437 0x22c2488c9111071 0x4449149418406 0x3144784923802a) (w 0xcc446749a192da 0x26ee20385da935b 0xe641c98361119d 0x87446788909393)) (q (w 0x8c2448c9c90662 0x18fa4f3c1fd03da 0x44497463f863e 0x30442f492f8016) (w 0x74417449eb8f7e 0x151c2aa4a0183aa 0x1f1c06088669463 0x1ea406287b29467)))))))) (q (q (q (q (q (q (q (w 0x3043e049ed93da 0x1f7a540c86114db 0x4b20d1c9710346 0x9b4414497180e2) (w 0x2aae2d28558952f 0x1f5255ac0930139 0x27d2562c1bb035e 0xdac1274ad583d6)) (q (w 0x151c60d436b86da 0x6d41a189c89667 0x26b64d684ec969b 0x5a5a8c1e313e9) (w 0x2d5e00580150022 0x1ea406780e10ec1 0x2d7e4a487fe96b7 0x1d725b3c0450459))) (q (q (w 0x16ec042454d8a9a 0x93a042c0370b72 0x21943e445b986c2 0x25943ea475d8f6a) (w 0x1b743ff486590fa 0x2dfe055870296ef 0x26b60d489ad1391 0x2bc44a94b858cbe)) (q (w 0x197c5a64af1867a 0x2e86314824e972b 0xd8a5d4c517138d 0xd942dc4bab856a) (w 0x20561da88148b73 0x2eee199836b0145 0x2f66082810b0ec5 0x4143b04bdd90da)))) (q (q (q (w 0x1f825f1c86d0216 0x1eaa5f8c8c712ca 0x17343294c0197c6 0x305e07d87fc9827) (w 0xe4a60cc5cd0bb9 0x1abc2454c1b843a 0x2e543da46af879e 0x3044f687c90f5e)) (q (w 0x1aa437b4b9585a2 0x100c1f04c238402 0x30d6157833e9863 0x6b461bc9c91176) (w 0x26f4115812c987b 0x3ec3f884ad14b6 0xb1c3ec4c3f835e 0x296c4de82250fb3))) (q (q (w 0x18b41b880fb0fe2 0x7444de880e9883 0x305c61f8c409887 0xb9c50e8bba987f) (w 0x1c144a44bbb858e 0x264440e877110c2 0x52425f830f04c6 0x59446d80830296)) (q (w 0x4143b382f306d6 0x248446a48db8216 0x210c56148d59072 0x23544304ac3879e) (w 0x311e0fe8ac2988b 0x674621845711b6 0x2cc6218bbb1893 0x7b44fd83e29897))))) (q (q (q (q (w 0x19bc43080530b1a 0x1bec2c886ef0a8e 0xf3c41c870f0e26 0x1d9c42b861f08ae) (w 0xb3c05f80b70216 0x1ecc62582c10bfe 0x145c61f8c431776 0x1ffa2c8c0b30a12)) (q (w 0x30444fdc1d908a6 0x1c62625c7f1137a 0x42c08281fd11aa 0x30444de87d903d2) (w 0xdc4625859113da 0x142428b8c3f0c5a 0x1f7a2c8c4570166 0x1ff43df8bbb017a))) (q (q (w 0x310c61f859110be 0x164628b85090166 0x26fc1f086f11581 0x163421983cf10c2) (w 0x13cc43386150a82 0x6745dd88690cb6 0x259440344f39886 0x2f7442f45418fe2)) (q (w 0x5a279c54109e6 0x3ec5f18105017a 0xb1c17481e90216 0x2ebc43446f18166) (w 0x300261fc9ed17c7 0x201c3e58baf017a 0x1bc60598c3f0de2 0x1bc442f8bdd0ff9)))) (q (q (q (w 0x142428b859109e6 0x2222279c5010166 0x16460d784ad0fa2 0xda4378c9211071) (w 0x73c01b4bdd879e 0x28242ef41cf8ada 0x313e10b8554989b 0x235c32a88c70bd2)) (q (w 0xccc10182f306a6 0xb9c6088c4312ca 0x2cc4de81d9058e 0x26c082801698a3) (w 0x26445288c4b09b6 0x7a422b862d165a 0xb1c173830f137a 0x2ebc3a74c5386e2))) (q (q (w 0x231a62ac0ff01ea 0xfbc6014c4f989e 0x196c2a486031736 0x11a430e85e9189e) (w 0x4143e54c03858e 0xd4c05e809b002e 0x300c53086551802 0x30442448c5318aa)) (q (w 0x23b44de81e903b2 0x23844e7878318a2 0x300605988d90e1e 0x264426d84cd0fbd) (w 0x1fa44b388be9807 0x1f2c4b387fc989f 0x1d8c4b3801698a7 0x1efa62bc0ff01ea)))))) (q (q (q (q (q (w 0xdfa62cc7df017a 0x266c49c87e70bae 0x314c62b8c5912ce 0xbcc1a9836d0cae) (w 0x300c62783350406 0x1c943c18c511802 0x273c37088e111da 0x236438b870f11d2)) (q (w 0x26f417381e9061e 0x13cc0598c43058e 0x1bec2b78ac28baf 0x1e0c62489310582) (w 0x2cb438789cf1896 0x2cc30f845711b2 0x2b022b7c5d709e6 0xf3c430848b1242))) (q (q (w 0x196c43386150b1a 0x13cc22b856f10d2 0x110449c456f8bae 0x2762490c0fb0fe2) (w 0x1c9449087b30322 0x248643388d911d2 0x217a600c47b10bd 0x175c279856f1242)) (q (w 0x30fc5948c4089e7 0x15be4f687d30166 0x1f4c2b789db10bd 0x13ce22b85d709e6) (w 0x152430180b10751 0x2eec19d87f28adf 0x1f622ebc2c705ce 0x296c256822515c6)))) (q (q (q (w 0x1ff23ecc9bd175e 0x2504391492197b2 0x42c1b5810505e6 0x2f43d54b29858e) (w 0x24843ec8b290f96 0xb9c50e81e90bae 0x2cc2848517137a 0x1e0c32a4c03858e)) (q (w 0x195646c8353139e 0x21f4101861f05e6 0xb9c4b2833b0666 0x5d45b24c3f858e) (w 0x261c3a78017099e 0x3fc07a8b170ec6 0x7a43ec878f01f6 0xb1c173830f137a))) (q (q (w 0x1f544a082f29883 0x18e446b84db06a6 0x250618782c70c3e 0x1d7405e8b150fa9) (w 0x23b43c18c411282 0x30fc46c870f139e 0x310c1638c0305ce 0x30d44e4475d8166)) (q (w 0x1f343308367072e 0x142428b885f0fe2 0x1844024873c9283 0x27445d80a7085a) (w 0x30b43c982bb00f6 0x1f443f888e90e4a 0x222407d88d900de 0x25042c8885f035a))))) (q (q (q (q (w 0x6d43308c368093 0xa0c12f832a8e7b 0x24c431c86350602 0x97e30f84cd11ae) (w 0x21a4180c4af17c1 0x30bc3ba878304be 0x2504024873d10be 0x21542448469027e)) (q (w 0x6ec02688888093 0x5d43f8432b895a 0x217c26780fb179e 0x1f4c4f68ba90656) (w 0x115c3ae88550092 0x22c2024c0b31886 0x13cc024432b8452 0xdac1998b508093))) (q (q (w 0x133c49344f386da 0x20ca3aec45712ce 0x2a0a419c4250bd2 0x1a02493c61f0646) (w 0x261a340c3b300ba 0x3d407f86b7165a 0x310c4de8bbb03d2 0x312a35bc0d7173e)) (q (w 0x20ca4b3c457165a 0x298442786570966 0x1e0c1bf815702b6 0x273c370869b11c2) (w 0x23640bc87170e1e 0x226457585410ef2 0xd4c4b387c9118e 0xccc13a820305e6)))) (q (q (q (w 0xb9c5dd81d9061e 0x310c6088965137a 0x115c35b82c70912 0x1b865b381128a83) (w 0x80c17984f30512 0x1c62279c2c70666 0xeb41d985a30ad6 0x249447684750c6e)) (q (w 0x187c22b88390e1e 0x13cc41d81d7001e 0x1224187834905c6 0x1c62419c0e1019e) (w 0x76422b810b0dba 0x115c5968b7712cb 0x80c5d049c983b2 0x1d3c1d482f30c06))) (q (q (w 0x2a0e085836b0756 0x18942e685cb14bd 0x298442786570bd2 0x1c3c4e788e10f06) (w 0x1eac28b87c711b2 0x2dda58ac1cb0f82 0x2640464b5188ae 0xfa426f86830d9e)) (q (w 0xa14212839d080a 0x56c23a86570966 0x24943c1811d02ae 0x1c3c4e7868b0d36) (w 0x5e43bc88d90e2e 0x12ba04cc4570a2e 0x2645a84b678cb6 0xe404d8353162a))))))) (q (q (q (q (q (q (w 0x78c4e48a830226 0x27d456a8b7903b2 0x150406780e11066 0x4fc16380490912) (w 0x13ca2a0c4570d6e 0x1e32171c0cf05c6 0x261c00b876306b2 0x3ec07a80ff0fb2)) (q (w 0x29823c6c9bd03d2 0x18745a8851715ee 0xb1c60885490c06 0x44c05889bd03b2) (w 0xe7438e47d98912 0x195c00f812f084a 0x4740ab815b08ea 0x1a2c34d89250f06))) (q (q (w 0x132438b870f139e 0x2643bc88d909b2 0xe45a8851702f2 0xdac4b38b150fb2) (w 0x2874608845706a6 0x1e344de81d9058e 0x15ba097c0490a82 0x26c1798203068a)) (q (w 0x26f417381e9025e 0x24ba097c2c71822 0x1d7449386df0cb6 0xfe41f683f30c2e) (w 0x3fc06d8123002e 0xdaa1a2c0ab08ae 0x136617884259032 0x28822b7c8d50fc1)))) (q (q (q (w 0xa542a287e70b8a 0x15b411a85690b46 0x115c493856f0b1a 0x15bc5fe88d08adf) (w 0xbcc0fe8203066a 0x7a4013803309b2 0xd140758ab11546 0x1224234812f0156)) (q (w 0x4be2a082c70092 0x28040e9897f01d5 0x4c00482450496 0x15041b88469025e) (w 0x26045358576825f 0x2b2c3a743458b8a 0x3fc0754541802e 0x29422b7c0ab000a))) (q (q (w 0x11d238ec2e7066a 0x1c3c492878d8766 0x145c61f47d991b2 0x2afa2ebcc430bae) (w 0x145c46c870f124a 0x1c8c08588198fe6 0x2594089483388ae 0x122441985b90136)) (q (w 0xb8c4fa8ad503c6 0x38406780d70912 0xb8c3e7881285c7 0x4bc024813f0bae) (w 0x7a4594881885c7 0x30444de82e7143a 0x21f22ebc2c708ae 0xbcc10183351596))))) (q (q (q (q (w 0x44c0758ab109b2 0x175c40d80ab0ade 0xb1c24484690faa 0x22c42dc80a28baf) (w 0x28e16382e7143a 0x1502195c2c70655 0x2ac4075812317c2 0x28c055856f0656)) (q (w 0x185a051c4690bae 0x2de407583850246 0x244098a0103a6 0xb8c23480a30026) (w 0x56a051c049025e 0x1a2c34d811d0076 0x145c04c88d90e2e 0xdac31687f102f2))) (q (q (w 0xd4c1b8880f069a 0x57c46d403b8606 0x203c1a58a9f10d2 0x4be17682f106e2) (w 0x217c0c084410d9d 0x1fc43d988670b22 0x115c097836b0076 0x124051813f101e)) (q (w 0x217c1ac86d6825f 0xb8e07d85910fe2 0x1c042c681ed1449 0xf3c5ee8a7b10c2) (w 0xd6404c434b88ae 0x26601c810b0fe2 0xe163b388430695 0x219c17187b30132)))) (q (q (q (w 0x115c1a6862d0133 0x4fc1b880a30092 0xd3616682cf0bfe 0x2074430884317b9) (w 0xbcc1a6826704c6 0x4be09780a308ae 0x150628484cd0ef1 0x2cb43f88c4910be)) (q (w 0xbbc19b88690b23 0x12422b812f0406 0x3ba097c0a3101e 0x136605580fb09b2) (w 0xec61388890f65 0x13641b78a9f0512 0xdc440784690606 0x309c09080ee8077))) (q (q (w 0xd341338263045a 0x4fc234803b05e6 0x124051812f0156 0xee0518457188e) (w 0x195a090c58d1889 0x273c3c1812f9086 0x5221a6c51711b2 0x5940af87670106)) (q (w 0x1fc4085810506d6 0x28c4078353069a 0x42c1c2403b8076 0x17fc22b8b2d0fe2) (w 0x17fc1678099059e 0x12422b803b05e6 0x164201dc13f0146 0x1e0c2d0408388ae)))))) (q (q (q (q (q (w 0x236438989cf15ba 0x196c433885f0a12 0x48404188690c2a 0xec0fe82ef08ae) (w 0x1e4a01dc0a30092 0x309c14a82b71472 0x3ec1b587b301de 0x11a41a9834d0fe2)) (q (w 0x28c43380ab101e 0xb8c1a580ee8107 0x210c04182f30bfe 0x219c23484570156) (w 0xee05180490076 0xec0fe84571585 0x1fdc064403b8146 0x2661368ac08107))) (q (q (w 0x16341e7886115be 0x21a432d861510ce 0x115c3ae892710be 0x28c024803b0fa6) (w 0x23ec3ba825e8077 0x1334239870112d2 0x219c0b68c0081df 0x3bc434865d186e)) (q (w 0x4fc39e894110be 0x3be42a880f08ae 0x219c2c685a510c1 0x2b22090c6610c2a) (w 0x23ec090885f1086 0x239c30f870112be 0x11d2090c45709b6 0x163443089bf152e)))) (q (q (q (w 0x21a432e86151086 0x1f4c42a84570242 0x124051803b01de 0x1266088bf08077) (w 0x2314085882d070d 0xd2441d40a38e32 0x3be0f58ad509e6 0x38406784890146)) (q (w 0x28e35b813f0092 0x17143898add1049 0x2ff2090c8c51072 0x3ac46886f503fa) (w 0x185452d80ab0cb6 0x11a4090858d1822 0x276c45b412188ae 0x57e30584570fc2))) (q (q (w 0x304430c8123095d 0x1224090815f0b1a 0x11a4303860b0bca 0x178c303860b0146) (w 0x195404d40a388ae 0x3bc45b86cb0a12 0x4fc02480cf0912 0x20ac39e81208093)) (q (w 0x242c30a858d1252 0x1c0a090c20d0a52 0x2f8405581230092 0x11a446388750fca) (w 0x80c19a887c8093 0x3ac00486f50656 0x1864055812301de 0x1242c68c1115aa))))) (q (q (q (q (w 0x28c090848908d2 0x178c303860b0bca 0x217c2848bf88093 0x163443386150cb6) (w 0x182c024886910c2 0x115c01d85e30c0e 0x12648187b88077 0x2f3a051c19317ad)) (q (w 0x24ca077c50b0302 0x2522090c9490882 0x2b620afc4571222 0x16ec127425f8b8a) (w 0x2c24511824e84db 0x8d41438335182a 0x6c41c742b78462 0x45e08b863885c7))) (q (q (w 0x1ffa1a5c9ff1495 0x1ffc07c871901e6 0x133c0c58120869b 0x26604c84748243) (w 0x2bca1b7c5d507c1 0xe16305892d12c2 0xbac58686430acd 0x7ac4b982b689b3)) (q (w 0x13ce3058bfa856f 0x30622c8c5c51081 0x267c47945d79602 0xcc20945e59072) (w 0x1b1a019c5690ace 0x13c400a44138b56 0x1cbc23745ff89ca 0x182c604846e8c87)))) (q (q (q (w 0x1f4c1a188548cab 0x1b1e47b88bc8d6f 0x190a365c1b5186d 0x24943db46438766) (w 0x115c41c84530e1e 0x114e2a383b30c1e 0x1bec23a82d50aa9 0xb56307892511c2)) (q (w 0x155630f84530075 0x115c07d8b2d1009 0x298407d8b5e8daf 0x183c16c8aab08da) (w 0x1c143b588fb08ae 0xc7c3dc87710e2a 0x1c1422b860f0f1a 0xec18f87b90ee2))) (q (q (w 0x1f1a236c61f0dae 0x1bd601d86d785ee 0xb64169854d08e9 0x1dac3b887051276) (w 0x183c22b861f0f72 0x1bd4169c03b063e 0x1f4462a42d988da 0x12b406287e9035e)) (q (w 0xc26184803a8a9b 0x1bd628a83d3178d 0x234237dc2f70f91 0x1c6216cc2d90612) (w 0x6bc3e88bcd01ea 0x31454087e1095a 0xd32184c2d10166 0x12b459681af0fa2))))))))) (q (q (q (q (q (q (q (q (w 0xd3622b89270fc2 0x14544768413172d 0xe1c387835706aa 0x179630f88390bca) (w 0xc241a682f70f81 0xea381c03b0c1e 0x1c0c463472f85ee 0x14442f242d985b2)) (q (w 0x187c0e587c7070e 0x115c30c84ad0e5e 0xb642c6803b0c1e 0x1bec2c68a5a8bcb) (w 0xb6616c803b0bca 0x23622f2cb2d0ff9 0x1c24381c991139a 0x115c24485e5099a))) (q (q (w 0x133428487028bcb 0x22dc30f84528e07 0xec307831f0e06 0x1bac509470385b2) (w 0x1e360ec862a8ebb 0x195c20d82851295 0x132c26086cf02b6 0x1a6c3c1831b0622)) (q (w 0x2a4077818106b2 0x23644038717139e 0x142444c845701f6 0xecc4c288d28837) (w 0x1424463854708ae 0x1b9e22b86e68f6f 0xb6445f87b70075 0x115c3ec47038e06)))) (q (q (q (w 0x179407d84ae8f9f 0xc7c307848908d2 0x1c0c2c686190076 0x1ab2381c2d90bcb) (w 0xea3eccaff0636 0x1c0c16c88bf0836 0xb66381803b0df6 0x145c20dcbf711b1)) (q (w 0x1c0e28b83868df7 0x1db456287d10fa9 0x145c46c870f124a 0x1984256878f0fe6) (w 0x1bea3b6c0fb08ae 0x1ff445e86fb8c3e 0xb6401d80fb0eda 0xf3c53d8bf28edb))) (q (q (w 0x1fde222878f8b8a 0xd7440cc5cb1295 0x29341518651109e 0x135c26388ed0f06) (w 0x23643bc870f139e 0x187c060860f0a2e 0x26e44f388748ca3 0x206e30f845708a6)) (q (w 0x20b610684531251 0x1445c987f70f29 0x42c08287231036 0x19443f9861f105a) (w 0xec43587b510f6 0x252a328c66105b2 0x19423cac4d7098e 0x2d445b46518eda))))) (q (q (q (q (w 0x122423484af08a6 0x1db4328803b0c3e 0x1aac16cc2d91216 0x1e9415d8ab88ca3) (w 0x5fc219806f0fce 0x20143ac80c502da 0x3d43bc8bcf0976 0x183c22b80fb01fe)) (q (w 0xec3e38509099a 0x2b242ea895e8977 0x14ac26684570c3e 0x1c0449288fb0e4e) (w 0x164425d46ab88e6 0x1aaa25dc2d90ca2 0x2ed2328c4cd08ae 0xe1c1e788d30bd2))) (q (q (w 0x1db62e285090d57 0x115c3b6481b91a2 0x115c25d881a905b 0x3042a044bb85b2) (w 0x142432845418c1e 0x150441688d08ca3 0xb6616c803b0976 0x114c0af862f0aa1)) (q (w 0x238430785470766 0x12ee22b88390e1e 0xb4e23682d30f8d 0xb4c3e083090699) (w 0x1ed2169c03b0c1e 0x1c0a1a6c2d301f6 0xb4c3f9887b0c3e 0xb4e16c8b39069a)))) (q (q (q (w 0x183c22b854d0131 0x163446383cf042e 0x23443e484ad0c36 0xb4e16c803b05a6) (w 0x151c279434d8e5e 0x21ec43a89dd0b4a 0xb6422b8b39069a 0xd3601d82d30182)) (q (w 0x20a2236c13b0295 0xdbc27945418b8a 0x1bbc2a383cf1052 0x11d4380870712ee) (w 0x115c59c88c7042e 0xd3417b887c86df 0x21d2169c03b05a6 0xb4c01d85e50976))) (q (q (w 0x22fa1a6c2d91672 0xb6459c82d30f6e 0x1f82169c34d0076 0x2b2c3f0434d987a) (w 0x22dc41583090e7a 0xb4c2aa860f1672 0x186a25dc03b05b2 0x1644462454d8b1a)) (q (w 0x20ac1a645918b1a 0x186c2578b39069b 0x12242348a650b22 0xb6401d861f0a52) (w 0x12ee25d855505a6 0x163446386f10a81 0x155622b863d11a2 0xf3c5208c3d0fd1)))))) (q (q (q (q (q (w 0x1f242aa88bf1076 0x12ec16982d90076 0x183c1b788d085a7 0x2ce410b436f8182) (w 0xb641b7455588ea 0xb4e01d82d30976 0x2c1200ec01d07c5 0x56c32b841d050a)) (q (w 0x1c5c4e7869b0f06 0x1b3c07788d90806 0x604538850908ae 0x3be054831b06b2) (w 0x542142c2a90e19 0x1a2c54e42d9861e 0xdbe06088d90e2e 0x3ec20ec2f70f7d))) (q (q (w 0x1ff4316890b0076 0x12ee169865b0a2e 0x3ec3fe835905fd 0x242c01d841d08ae) (w 0xb4c32d88bd0c5a 0x3ec40242ff8976 0x27a22c8c7c70977 0x12bc30c45e58326)) (q (w 0x1962381c58d0de3 0x213c57f831b0d5a 0x60405483590a0e 0x72c07785908e5f) (w 0xbfc416803b05fe 0x3bc3b6887a81df 0xbfc169865d08ae 0xaa462685e481df)))) (q (q (q (w 0xbdc07745e5888e 0x20b443d40ef8076 0xb4c32e82ff0f6f 0x1b1c3e340ef81de) (w 0x1b1e07780c105ff 0x137a40dc03b0a12 0x1ba41f0846f087a 0x12b42a144df8e02)) (q (w 0xebc20a8433182e 0x1d4456e854109be 0x115c41c8a7b0e26 0x3040e5862d0c1e) (w 0x68c28885150a02 0x171401d80c50a2e 0x142407783cf1036 0x25dc26f41a385a6))) (q (q (w 0x1f041d98541079e 0x183c22b81a31672 0x31407782d30c5a 0x142401d80c10396) (w 0x68e40d85110a2a 0xea26fc0ef05fd 0x171435545418d8e 0x68c355c4570a87)) (q (w 0x1cbc2c845418a82 0x273c56e87250f06 0xf3c469871311d2 0xec06081cb08ae) (w 0x15020d1c5410346 0x68e22b81a30eda 0x137e01d82f709bd 0x183c3e78b391189))))) (q (q (q (q (w 0x14240d180ef0076 0x2ebc60b44df89be 0x1f041d980988a83 0x115c1e785411672) (w 0x68c26f851705ee 0xec30782d301de 0x1db426f84570a86 0x195204cc45709be)) (q (w 0x1c3c30e892511c2 0xecc22b883908a6 0x187432a41a38a8e 0xb4e49288e105aa) (w 0xb5659c8309116d 0x1d0450985d506d1 0x151c27982d30dd6 0x282429943098766))) (q (q (w 0x68c16a44538bb6 0x2ce45d788b685ab 0xbfc22b82d50612 0xc243e042d5879e) (w 0xb543df8b39172a 0x18b422b82ff079e 0xbfe257861685ab 0xb4a184c34d10e9)) (q (w 0xc22169c5470766 0x290438782d31672 0x142422b83cf11a6 0x14a4244846905fe) (w 0xb5601d80ef05aa 0x66c4478bab0725 0xd3659c87fe8613 0x12340b6836f0f3d)))) (q (q (q (w 0x20aa1b7cb391122 0xdbc17f44df9672 0x137c2348489022a 0xf3c245870f05a6) (w 0x68c1a6436f88ae 0x26b40d184de869b 0xbfc1b78517069a 0x3bc16a81150076)) (q (w 0x24a216ac4690912 0x83416a86150346 0x99216ac0ef0076 0xdbe1c9834d8512) (w 0x2f84234805b095d 0x76c36e44df8912 0x16c3df41db8c1e 0x137e26f87b08a83))) (q (q (w 0x115c46982d30e1d 0x16ec2fb856a85a7 0xe4c1b085b90ba6 0x20dc1a1898b035a) (w 0x1dbc1d688c50fce 0x1c3c38989250dde 0xf3c3b688d310a2 0x72c22b850905a6)) (q (w 0x31416a84df0c1e 0x17dc35886ae85a7 0x1ff42dd805f0a2e 0xd9c2dc879d0ba6) (w 0x16461c9888d06c2 0x68c1a1898b116e 0x2ebc41388490fbe 0x115c06282d31342))))))) (q (q (q (q (q (q (w 0x68e16a84df05a2 0xd0c4c581ad06dd 0x19d425f87e7106e 0x115c1e7876d1482) (w 0x68c16a84df0c1e 0xd0c2c8898a85a7 0xdbe41388f10fbe 0xe5c15c855f0109)) (q (w 0x48c16687490ec6 0x49c07f80f5024a 0xeb40fe835305e6 0x11d42bb8659097e) (w 0x249456e878308e6 0x122c3878713139e 0x305a042c82708ae 0x4fc04285918a2e))) (q (q (w 0x22dc45e85c506de 0x21245f0861503b6 0x68c16983cf175e 0x183c16a845709be) (w 0x2ebc3db8872810b 0x21604281a38f6a 0x2bc45f08539095d 0x76e3d787b303f2)) (q (w 0x20220fcc3b30709 0x1c4c47086ef15ba 0x266430585470e1e 0x20f442f8861137e) (w 0x1f92169c3cf08ae 0x18b422b82d303f2 0x157c4a341f9975e 0x219a1b7c2eb05ce)))) (q (q (q (w 0x137e42f83858eda 0x185422b81f906de 0xcf426f41f9975e 0x115c5d781f906df) (w 0x76e244846903b6 0x21341c9826106c5 0xcf43d787ab11be 0xd4c49b41f98a52)) (q (w 0x1e0c2bb865903fa 0x122c38989cf15ba 0x17141e781f90a2e 0x12245f084af0f8e) (w 0x86c16941f98f66 0x18a41648a768437 0x137c5bc8261049e 0xe4c1cc82890436))) (q (q (w 0x4a41b7861508ae 0x7e422b8be1175e 0xb5422b846903b6 0x21ea042c1a3010a) (w 0x2424284865d0d56 0xbe40234085810a 0x76e04282d50347 0x22341cb83310571)) (q (w 0x306a0fcc367034a 0xe7440a421b83a6 0x11a43aa83008593 0x21408a82d50912) (w 0xbcc33c855a85a7 0xe76284841a86df 0x1224234875505fd 0xb5616a8085022a))))) (q (q (q (q (w 0x21921cec5e30739 0x250a20dc0b3017a 0x274c391809b06a6 0x1de426787d513a2) (w 0xb4c0ed88550836 0x23644e78783010a 0xb54484862d0a12 0x2424169887b073a)) (q (w 0x1db4464408585aa 0xb4e1d984f283b7 0x115c0ed42d59182 0xe762568be083b7) (w 0xb4a0edc1db0109 0x1f0c3f188c1017a 0x1d541ce8b4d1672 0x164c22b81db1172))) (q (q (w 0x21dc32e85971062 0x15ec50f4085810a 0x15ec30a41db810a 0xe762c1887a85a7) (w 0x68a042c1db010a 0x6845e041db841a 0x25cc46782328837 0x137e393852a8917)) (q (w 0x13ce4bb88fb0b41 0x2122afc5830ed9 0x60c3ef45a185f6 0x17563aa885e8ba7) (w 0x9b22e6c5cd1031 0x1a5c042426d8c52 0x19562f18b888bef 0xcdc325826d0c9d)))) (q (q (q (w 0x15602a89f684db 0x1a343ad837b1361 0xe1219bc4410d1e 0x1754433858b08ae) (w 0x30ea1bdc5f7107a 0x16244494385858e 0x17de1d089aa8bab 0x89a32cc6091855)) (q (w 0x127c5a042278afa 0x1abe3048a4c8d57 0x2aaa0e3c57d038d 0x18245cb46b18c0a) (w 0x18fe304863e8d8f 0x1b3a36ec6051495 0x181c33946cf8302 0x1cbe30389788ce7))) (q (q (w 0xaf2209c5930825 0x16542e642bd8b26 0x11de06284768b9b 0x1c721c3c583070d) (w 0x160c2a1471d9402 0x84e2bf82128a87 0x1c423adc5891069 0x5c404447118b0a)) (q (w 0x1dbe5818a5e8113 0x2e42318c63113f9 0x12142b1884b000a 0xb9c2fd864d0c02) (w 0xd2407282eb09f2 0x193632d8a9a8ac7 0x7323d8c57f1051 0x181441041cd8766)))))) (q (q (q (q (q (w 0x18c62c986308f6f 0x1db23e7c3b31575 0x1f963df87c70b0e 0x115c45e89db0fcd) (w 0x1642404c085173e 0x1f9440485430a12 0x11c22b85a10eaa 0x196c30a437b86f6)) (q (w 0x11a408a86f08b43 0xb52378c5a10912 0xb5604c85930b2e 0xb523f2cb490131) (w 0xb5622b857b0b1a 0x2312378c0850de2 0x205645b85090a86 0x11d41ef89390975))) (q (q (w 0x1c3c47489250e4a 0x22f4307850911a6 0x160c042845710ce 0x122416a8619095e) (w 0xb542d0808508d2 0x1db445c43df810a 0x2643e18baf1192 0x1bc4042845707be)) (q (w 0x4ac5b343df86f6 0x7ac59c84d90c32 0x15fc3f2412b856e 0x182c3e787070e72) (w 0x205404284570766 0x11a4244812b08ae 0xf7c2d0808505aa 0xade042837b05aa)))) (q (q (q (w 0x252a16aca3f05b9 0x6443d443df8c4a 0x15fc01d44758316 0x26226cc37b10c6) (w 0x136406087c30afe 0x2141bd82b71502 0xdec23484890e06 0x218c169803a89b3)) (q (w 0x136432d837b0182 0xb4c04c42b7856e 0x136432d82b70f86 0x195a15bc37b010a) (w 0x2a4283884f0fb2 0x3ec40283590302 0x23a44e787250f06 0x160c45e85091332))) (q (q (w 0x4540e58457079e 0x2cd2169c085056e 0x23242848441128a 0x2642c985951172) (w 0x2141bd82d309b3 0xec2c1886685a7 0x2ebc1bd82d310c6 0x15ec30c42b7856e)) (q (w 0x11a4257808509b2 0x2022169c37b0912 0x115c40a84d90b12 0x122409582d3010a) (w 0x4ae1bd82b708d2 0xf3c30583b30491 0x22e446488c10882 0x163404c85930b2e))))) (q (q (q (q (w 0x2141bd812b0af6 0x1d02124c5a10257 0x1ec430583b316e2 0x15ec04c85951182) (w 0x4ac32d8b390492 0x1aea042c37b010a 0x1eca095c2a10532 0x92634b804705f6)) (q (w 0x256a15bcc4d0a65 0x229a169c0d108c6 0x6243d4437b8c9a 0x7e41c987870686) (w 0x13660b687af06ce 0x1ea43c383431119 0x13643d5817502fe 0x265226cc7af02da))) (q (q (w 0xc4243450789f2 0x1ec07181508b43 0x58c057809e8caf 0xd341cc41638276) (w 0xa24127434d8726 0x1bc617b88728d2f 0x58e03d819d02c5 0xff400880150749)) (q (w 0x12121dfc3c3077e 0x2c46180150752 0x1fc21fec3fd0022 0x2a3459241a98352) (w 0xbca381caff0a66 0x494448476d8c02 0x1f960038b908fb3 0x202617981fd1865)))) (q (q (q (w 0x3a240ac4f9132d 0x4f40a740e98156 0x20665cd8602827b 0x2cf235bc6e30d6d) (w 0x2e8c54446e38c3a 0xe1c2f585429037 0x203a2a1c87b070f 0x134c270482196f2)) (q (w 0x1386284838689a7 0x23ec4c1482990ce 0x16543e2482d91d2 0x7c1de45958b26) (w 0x206a00fc3e507c2 0x39c3b047c591f6 0xede02c83b69037 0x1a461e7845f0d21))) (q (q (w 0x20ce2e283cf14f5 0x150a41ac3c30ad5 0x25dc34845438a12 0x14c02c872511d2) (w 0x1a461e789a70a66 0x1efc424c4e10f8d 0x16241d987349097 0x21360738b208e6b)) (q (w 0xecc3e789611635 0x118424e849a90a3 0x218c3638876893b 0x224e12988ae90cb) (w 0x15c2461c3b31691 0x263457748d38796 0x2304451830f1186 0x1bf42c6898f1436)))))))) (q (q (q (q (q (q (w 0x235616381110c32 0x1d5446a82f710c5 0x23662c184a30212 0x232246dc10f1001) (w 0x2366552887711b2 0xb1c4868b210df9 0x218c460849d16c2 0x181c30486051146)) (q (w 0x224c466810911b2 0x22bc08187c31062 0x224e1d98476893b 0x1f8c451857b1182) (w 0x1cf44ac861b1672 0x20c417b88770cc2 0x165e3aa88c90b2e 0x42446a86051181))) (q (q (w 0x218c30c857b0b1a 0x94c46687550b2e 0x40c24e84970f86 0x23ac46d4497915e) (w 0x22e42cc88c90882 0x22bc08187c3092e 0x127619389b4892f 0x17322cbc58b0d1d)) (q (w 0x2b7431587b103ba 0x123c387871311c2 0x18dc38f85eb0c42 0x2e3c1e785a50c0a) (w 0xe5a247c76b0e66 0x1d52119c2330c22 0xcbc430461b9672 0x5e43c5471f937e)))) (q (q (q (w 0xd0432748d5831a 0x216c042885c91b3 0x240e02e879891b7 0x207a486c8910ea9) (w 0x2432488c823010a 0x193440f490d8cbe 0x24b64678390924f 0x229a499cb7f162d)) (q (w 0x1854481857b0fee 0x24340de87990cbe 0x6f632687bb124e 0x22723fbc8e11635) (w 0x6f60de864d04a6 0x240e16682ed1259 0x2384486c3b31635 0x193c58585a30dd6))) (q (q (w 0x14e402e860b0766 0x185c2bd88b3115a 0x197c44886151672 0x214411848d0f36) (w 0x94c0de80850f7a 0x7ec16786e0891b 0x80c5518b3905e6 0xd041c18389043a)) (q (w 0x2e144488933091a 0x197c12988230d96 0x6f60de808508d2 0x9941c1c67905e5) (w 0x123632583910bf6 0x6f65d781bd0ea9 0x23d2039c0730259 0x12641eb45398b06))))) (q (q (q (q (w 0x44408483a487af 0x1d0c10785528933 0x29543be877f11c2 0x18142a38a8b0b8a) (w 0x91c15f420f8b4a 0x13ac23f42418482 0x2c3451a4247877e 0x1cdc32942bf83ea)) (q (w 0x1aec3a685b689d7 0x197e21f8a4e8b6f 0x16344508227105d 0x22a452d805b108a) (w 0x2b8c43788a7175e 0x40c44e46cb895a 0x1242365c6cb0dc3 0x229a39bc77f133a))) (q (q (w 0x1b2c44f88f589c2 0xc7405446cb8dc2 0x188c31084128dc3 0x24b6270889e924f) (w 0x21ba499c1e50459 0x2274453892d15ca 0x151c247492d8206 0xcfc1c9448f8afe)) (q (w 0x2ac0894937836a 0x23d402d889e9273 0xcd448a88a89277 0xc3c40f81fd0406) (w 0x250421282f29283 0x207c55881e9137a 0x41438d4425858e 0xe1a212c4250216)))) (q (q (q (w 0x10943fc89418a2e 0x228449d8845114e 0x250e17b886e884b 0x21bc33082bb09d9) (w 0x11143cc81a705ee 0x145c3fc857f0f1e 0x19ba276c6cb0f76 0xfa4276805900a6)) (q (w 0x273c22f88390baa 0x29ec3a385110e66 0x2bec4178bc70dea 0x1eec451887f114e) (w 0xf3c2bf85470d96 0x211447a889f1142 0x1096212885b1276 0x2442276ca2f0f79))) (q (q (w 0x74a2eac64d04a6 0x1ebc125824512fe 0x21162028c308deb 0x18ea28dc7210a35) (w 0xeb42a78487097e 0x16bc1e683e08e43 0x2e605c80c68b5f 0x3152063c327002d)) (q (w 0x74c1a9800911ae 0xf3c24889cf0f06 0x23d63d781031046 0x23d441384e10eb1) (w 0x208c00780090026 0x83a47ac7af0206 0x145c47a49118b02 0x40c41180fb130e)))))) (q (q (q (q (q (w 0x1ebc009800f0012 0x203c19e882091eb 0xc3c18f88209277 0x75c0e88a58928f) (w 0x1fb22e0c5670b82 0x1d7c287895b821e 0x3c00980090a12 0x1c9447d8b1292cb)) (q (w 0x11044b289678a66 0x25961b886f50322 0x13843af835912b5 0x259400780130012) (w 0x1d840bd896692b7 0x143c1a984410206 0x204c0e98367130e 0x4c007800912b6))) (q (q (w 0x25941c3882292cb 0x74c1b389870a1e 0x204c00780090026 0x8fc2e0481392b6) (w 0x137a0ebc1d703a2 0x137e22084cd0e6a 0x10522e0cb810a55 0x16ac46e495b8eae)) (q (w 0xb4449d48dd875e 0x204c02d88269277 0x204c54d882692cb 0xec060885092e7) (w 0x1d7a428c83108ae 0x16942c4885114fe 0x207c2ea883b0c0a 0x204c413866112e6)))) (q (q (q (w 0x23d4009800f0012 0x4c38c89651016 0x121a405c00f0012 0x1754413485189de) (w 0x16343aa49659026 0x25940ebc1d712e7 0x202e4058813104e 0x208417480e5069d)) (q (w 0x92c0e881d5047e 0x756168880b101e 0x171430f80490bb9 0x2432024c5a50afa) (w 0x1ee411fc7710e2a 0x75440f89470c3e 0x4c2be880b0e46 0x18142d2800f0012))) (q (q (w 0xd4c5a541d59076 0x1dac0e981c311f6 0x1ee413b82a10086 0x187c48a804906d2) (w 0x15f441882270b8a 0x202c39182f5063e 0x1d9c00780090026 0x24009883b03aa)) (q (w 0x75c415400f801e 0x17544098827001e 0x1542007c813104e 0x4e2f784bf12ea) (w 0xea40eac4a30935 0x30920ebc00f074e 0x14844c381790206 0xfb41f983f903ae))))) (q (q (q (w 0x240461241d7801e 0x75c36f81910302 0x3c1f683f307f2 0x43c4c341d78912) (w 0xd3e26386388497 0x14cc39288fb17d1 0x75c2878a728bab 0xf642a841d7930e)) (q (w 0x2b042a38bb11017 0x163438c85a50c0a 0x1d0c30c861f0af6 0x2fa43be877f11c2) (w 0x94c3a7805b0dfe 0x1b7c25181d50a02 0xe9c1fc898703ae 0x3c1d483ed07e6))) (q (q (w 0x135c46e41d7821e 0x207e2e3894a9027 0xe05b80bf0005 0x2aca05bc49f0905) (w 0xfe41f981d7154a 0x95205fc00f07da 0xb1c4c386030c3a 0x1d841d483ab021e)) (q (w 0xfcc05f86df0206 0x2fe00783f907da 0x2ce42c6865d1149 0x2d5c1a1874e84ab) (w 0x5b40c285a5071e 0x1a3c29985db052a 0xfb41f983f90882 0x20863a88725001e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942245541958624911366),(5,119860593524869),(6,954848893111279751),(7,1335409),(8,119860593524871),(9,59155838735741774843885306342414114884),(10,119860593524883),(11,702641815212294172),(14,12101532525202183069701),(15,812186592599971418776158175302),(18,7674638256168252850309),(23,168797668150216573936684183442075429158916),(25,8560320698774942154901),(29,6235476935654773530676),(30,1324083581899038729),(35,1376296),(36,563012082606768176),(37,13826056335),(38,7969754636150751002757),(42,12101573072442370629639),(45,1843241),(57,534840877759355328885328756868),(59,12544240884268098887705),(60,14315015698960621871108),(65,4612077876679644028959),(66,16979255381),(68,47522051017484428944849675546907615249),(69,1531279404817883156),(71,53198639737299335484866695),(76,6235476935654773530689),(77,12752167047),(81,1585320401322909713),(84,436884902009806879),(87,1013429776952729733),(90,15369699497),(91,968391031967482004),(92,14647097636781151133702),(95,7932915183501003751537),(99,47153494017794987226800181),(100,1720443782971269151),(116,810733705035423876),(118,954862087519273109),(119,9482387620504831451221),(120,1026939476591943827),(139,309521886338942854160829792316),(140,9664471121),(144,34155881083312062117453853),(149,15089945617330784911409),(151,1720474020010770484),(152,11990861078954968186946),(154,963853888912891957),(156,66497856896837421320347788),(158,36558191927280464109599749622318907532),(160,508962289538809894),(163,309520072655047512638869700640),(172,1787954343518199814),(175,55531511930965),(177,68007944125088694094856325),(209,11274723353),(212,8301904126864232185886),(222,16980385985),(225,32038674249289998237229062),(227,13134644792563807461417),(228,197370525392990),(229,548888),(230,454914145738465321),(231,623991905946860888497117528197),(233,1556643),(234,1013431976379171014),(235,7932757550916841644097),(237,3557105689),(239,59156568563266547544185103954687098884),(240,10773348923201055662084),(247,99517413433477),(251,8412530547011919970436),(252,9445872482558760181905),(253,1026919682631049348),(256,1324083581899038726),(258,8265100717857529208985),(261,95668787273862),(263,4612194982366664179753),(265,108210962374533060286029861),(267,1135032458745126981),(269,9445872482560639352992),(270,1139516821281816738),(271,4612077878328240087065),(272,31435023104301719850483720),(273,210014908981327),(275,1616860993286873153),(276,106114818891945),(281,537324314731206919627820236936),(283,15053034108739421585474),(284,13577366650332836798481),(285,1769972931565568044),(287,14056941461104061358165),(288,102816216842384),(289,522465391235596308),(291,567044548113810799563835556045),(292,98967322034241),(293,968354193227153438),(294,309521886338974384306493497426),(295,102266259734690),(297,16980386007),(298,8449626711438101323945),(300,107598678058756990325727277),(302,307042983687519092713074475045),(303,1612356294147899462),(304,1153060604975915181),(306,77380587498732848208527522),(308,125355601207437),(310,77380587539282836839481501),(312,15906668685),(322,34155622684767196247490577),(331,14610330271413866733609),(334,119688268305299409180672066),(337,1720443782971244575),(347,279807698175895012607363776544),(348,869296994543485073),(350,279807395833728110513388732462),(351,8560320691626036068485),(356,32039855016569794759639046),(361,1139529467276009619),(362,107900909315475872514605076),(364,8117288054694178029629),(369,7121298999746992775313),(383,1153044664272191640),(384,9335061425275536941208),(386,4612077878328240087060),(387,544759509646406076895413289100),(388,77378373745318368619258013),(389,138555311210687),(405,869298644079419554),(406,711654512695975969),(407,7221379653189542463486212480466964),(409,851279847053607069),(410,1139514621721690274),(411,34156213156237184156049456),(415,869298643609600157),(418,4612194982364583542822),(421,63145550647122476797166260155119796292),(422,77380587498735597725696160),(423,114852565098911131306205244),(424,1135011022027219100),(433,869299742987010207),(436,1612349146718314566),(437,105014904504479),(439,9445602264933595496616),(442,4501514512425909108806),(443,4612122915425703477313),(445,139103321325652),(448,563012082338553941),(449,9445602264933595496623),(450,125906229338245),(451,7584071767),(461,80273342496835),(462,12885762112),(463,7583957059),(465,4058720597062372016160),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,32519705020853701596584455240803633361169395597356),(475,12101532542244747419653),(476,1878069770868924493),(477,12544240884268098854917),(478,11953940565911115702276),(479,1031444175731146949),(482,125358554316997),(483,1711436584387518493),(484,125358017388676),(490,13826056326),(491,14564253830),(495,304565289076457720656460890156),(500,15053020595190753755202),(502,923326993851793540),(504,210014103412795),(505,932334193106534532),(507,14020088509751603191861),(508,986377388634980484),(509,170159960956085300133604519592278347857964),(510,68916889267328125742186644),(520,70427898945374174525563028),(521,309519165997544756919495245870),(522,500916249433740747871160036878566971506754),(525,1153027620096696473),(526,1008889885857685557),(527,13577312604388730724423),(530,125358553358420),(531,128452427041132916653998094),(540,13577312605488242360365),(552,15034097808),(553,279807698323500492044639010848),(559,22951944211),(563,12986944723789992796192),(566,66499000473372251483439244),(568,1531274456545656852),(570,702645111263600673),(571,2535581006341135292618278774939677),(572,287231408959917638049996210196),(573,62128917241888),(581,8560158547195238596744),(582,77380587498735597860126882),(583,1020100375472435375732496498741),(585,13209409048328719286359),(586,1819512527936544812),(587,876630),(588,118210721759364),(590,2535603292888472296343973581291549),(592,990910129817165977),(603,126941712488478997090025498),(604,1008928926910234782),(605,10268573726),(617,2515281262251981731506388558430236),(620,77380587377115861690359832),(623,4612194980717128302677),(624,7584096343),(629,169882734673982),(630,963862689435271233),(633,1860048775491076134),(638,115465624150921100235685950),(643,9445872506201683009693),(653,2150173131189928875084353894891550),(659,1008928925903593630),(668,1477242806023618628),(669,77681785940487368946647176),(671,1013431976714576025),(672,83569326497816),(673,105559626539072),(676,1868003),(678,140752858054825),(682,6896653166710244252571496797061140),(683,119302783664152),(685,104465551442088),(686,1139516821349040288),(687,62128917241938),(689,139102516584605),(690,2292187139941215097370564656316460),(695,116558702747783),(712,1008890435613745239),(714,202317321011280),(715,13577312605487772336169),(717,1612356293946572838),(718,1958094),(719,563012082606784572),(720,8117540287062857785477),(727,13209345994634998440004),(729,13429734148748914294828),(730,307042983687519092713074475052),(731,307042076882518952194490089516),(732,106115691282594),(735,35062427820024499074736153),(736,29319919527918515213860884),(739,196820165476431),(740,1612345847780466735),(742,34156249986663390040768556),(745,8264843959344669401113),(746,34155733495845923638738975),(747,115465993126336620609208367),(754,34156213156237184156049425),(762,940942028867007175288410374204),(763,32039670540121858879045636),(767,1013431426018943123),(781,17181745377),(789,13134604260167631282212),(792,56494725401866776300593043830074408966),(797,1711436585126035516),(798,127558449897625),(799,14020088505352482988085),(801,287234733948715503540509515858),(802,3579091739248268337184),(806,16980386005),(808,37783212016542352371523604),(810,4317033562539668766752),(811,66498779238544706290983045),(812,14020088513049064284205),(815,111225344864159682825822285),(818,1751936540138848260),(819,869291495844470845),(820,1787965337157812228),(821,11400650838089163833364),(822,1751958533056086060),(823,1842008532686258180),(824,990910679573217413),(825,15385147560759206117436),(826,35062427851553545898213396),(827,959382182505652377),(828,1153027620096827559),(829,3547445),(830,1711436585461653596),(831,3318025),(832,37783101282028116039114769),(833,3350799),(837,3547417),(838,34156213156237184156024880),(839,13577312605488242499632),(840,17281951861533844799669548812526157849),(841,107598678058756989453492260),(842,3547421),(843,860289795288826018),(844,35062427860559644097486873),(845,3547423),(846,3350817),(848,3252517),(850,3350821),(852,3252519),(853,122060220833998),(854,4095582550115855319084),(855,14020088513050473570349),(856,107599010140684363212816420),(857,14352044320389790793794),(858,14499618272979467206722),(859,1139514613868953628),(860,1819512527466643500),(861,1842030525603495980),(864,3350833),(866,3416373),(867,14020088513050138124341),(868,119304528494616),(869,14228332628),(870,125906699329709),(871,436896997979987999),(872,3252537),(873,14020088509750529458235),(875,83570400436277),(876,114852565098911131977089069),(878,14020088513050473963612),(879,1008926177124515936),(880,436884901539864605),(881,1153060607592718445),(883,454915245585653845),(886,4612122919272450531357),(887,3481929),(888,1008911876090142745),(889,14942340130748496445506),(890,12886237208),(891,14610298737421724516418),(892,126035018123768025208995866),(893,563012081667448863),(894,80273342496875),(895,756685010740740136),(897,980554900497293909559236362269),(898,3449173),(900,117658348167263),(902,34155622684767196247621664),(904,115154464471885767787716649),(906,3449189),(908,1026900988382969956),(909,954843394345042004),(910,58035486812987758201766036),(911,59157542396249061768310690955456315412),(912,7707850503865366739109016880250917),(913,864771401797632064),(918,3514721),(919,15385147574503101579341),(922,15385147569556373119061),(923,210562785665094),(924,3481957),(926,1013416030373167261),(927,9445602263832338882705),(929,3449191),(930,77379554359460933129224351),(932,1153060608667254963),(933,2271899778577775274351287710793772),(935,1134987379439861884),(938,1843368),(939,3481969),(940,80273342496880),(941,37783101282034714920910880),(942,15348200031615281922118),(943,963850593599782998),(944,684627416702812184),(945,1008886589873487968),(946,83572548050968),(947,810728206269186100),(948,657604719426961424),(950,14161526950),(951,3969690555134157295794631275832246199942234148),(956,4280068014048962846740),(957,954848886466486293),(966,13134824938198975479909),(967,508963938336636936),(968,4501514520123631476830),(970,2535563671855448907461402672087084),(971,8412530547011919970441),(977,61147003104702867600267799411873644610),(982,83572547723273),(984,196819964174423),(987,37783101282034714921107488),(988,14020088513050473963580),(994,227056735207511),(998,869283249305419806),(999,1531279404348096532),(1000,7969754636151019479173),(1004,77380587485224797568516249),(1010,130307430326419),(1013,633901773084911518938060529812),(1015,209465354625086),(1019,15385107034411149074500),(1025,114852565098911131977130029),(1028,855781792514031703),(1029,881448370804924729788667142215),(1030,14020088509751603241019),(1032,105559559241769),(1033,114860497212373626771906637),(1034,9445872513898264404125),(1035,9445872513899271258316),(1036,9224389970231692001458),(1037,64381978300462753186365464),(1038,1031421083033845924),(1039,59485244986133108283040691807511232556),(1040,37635819441821268337884086802011127890907969077273),(1042,1612349146718290007),(1044,98962556772404),(1046,227055460081726),(1047,196820165501015),(1049,227056735289431),(1050,8707894651364685676677),(1052,22951944274),(1055,12986944727638283100185),(1056,563010433540956247),(1057,12080504884),(1058,1477237858623922246),(1060,83569393983512),(1061,123155503570968),(1062,1031441424804364421),(1063,210013029621791),(1064,8302007727799953236116),(1068,116010624778388),(1074,114855037223830736656498795),(1078,99517144924293),(1084,210013029638203),(1088,810733703222796349),(1090,7859263343234412232836),(1092,98966315237428),(1094,9445602263832338890897),(1095,9445602257235269116061),(1096,9445872482559229968544),(1097,309519165813126866774692110365),(1099,12987016787981905698841),(1101,6493974569610130817105),(1106,9298203974172413624516),(1112,869298644079460514),(1117,9445602257235269124253),(1121,13134604256868827963477),(1125,77378373745327714468077713),(1127,869296994543542434),(1129,1612398075388428386),(1130,711647910324084761),(1131,210015110283326),(1132,9445872506202152771757),(1133,1139528367697461300),(1135,869283245211238424),(1136,3416421),(1137,2353039321721917269672125079879748),(1138,1540284404713701407),(1139,12544348966810663755796),(1140,3383639),(1141,4501514514074706370585),(1142,3416445),(1143,3121505),(1144,869283249036984348),(1145,210014909112382),(1146,1335320),(1147,17181712537),(1148,4612068869480053448724),(1149,3383679),(1150,3137917),(1151,37783211921961261162004511),(1152,84121498599454),(1153,9445602263833479815330),(1154,2535603292889062664220725840937040),(1155,194071185047614),(1156,141304223498304),(1157,141295566454848),(1158,13134604257418583777365),(1159,508945244021202952),(1160,563012082607046697),(1161,14130498728526183006240),(1162,563012082606768166),(1163,8265010639265696841756),(1164,3579091736498750930976),(1165,3137889),(1166,1724931989905735712),(1167,37782141889192951520952351),(1168,123154161467422),(1169,981897982156111924),(1170,3416405),(1171,37783470270965980770877486),(1172,1049444273005002792),(1173,29319919527919614859722784),(1174,116558500888640),(1175,1135026966690889852),(1176,210015110414430),(1177,6494033129601170997381),(1178,210015110414398),(1179,77379554359468629844836509),(1180,963857191877648518),(1181,139101174407331),(1182,14020088509750529646652),(1183,689132662241525788),(1184,7584014367),(1185,954868679756390425),(1186,14130714927699797540944),(1188,1531279404817883218),(1189,262470492037476332793191841836),(1190,103366241001619),(1191,117110606307475),(1192,4612068869479718101021),(1193,9445872513898734166197),(1194,1031423831812808851),(1195,37783433305411991298629661),(1196,17181630677),(1197,578500629091714717540809447373010123718722),(1198,12617949332),(1199,37783433354950489835978772),(1200,2924885),(1201,12544222866020157857817),(1203,4169401061504629325856),(1204,3514709),(1205,9297843613625530097688),(1206,6641553030194527731764),(1207,7895931627206777421888),(1208,7969754636150751002769),(1209,15638241505),(1211,3383655),(1213,563012082606784560),(1214,972865490711109768),(1216,210015110438974),(1219,711649014467035166),(1220,7969808679346279424133),(1221,9445872482559699689625),(1223,117110136447109),(1224,1711436585662906428),(1225,8301994206003069091976),(1228,1540284404713799750),(1229,711652310518341665),(1230,3449175),(1233,3449161),(1234,31435650401713008196976648),(1235,31435650401713008331194376),(1236,9298122869238288588886),(1239,11946737727),(1240,1932097572764778528),(1241,63145550647122476797166260155119534116),(1242,309521886338924840862301519904),(1243,309521886338924839761984585760),(1245,111225344864159681416372293),(1246,12148048020),(1247,1026919676791791668),(1248,2793801),(1249,4501442454832206561312),(1250,7047444454062500708488),(1251,98966314582046),(1253,1724931989905834064),(1255,3514711),(1256,139100368904339),(1257,139100368904325),(1258,12544308442110800461844),(1259,12544222866021097578525),(1260,1585329197751713824),(1262,1026926273861558336),(1263,1585329197751697440),(1264,1544788004811014176),(1265,114852565098911132782436397),(1266,3514697),(1269,8264952076524132671509),(1270,810733705034899477),(1271,3121493),(1272,940937193163764738970586939412),(1273,114852565098911131373248581),(1274,12617949348),(1276,31435650392705808942235656),(1277,8412458478417329430558),(1281,106115020071060),(1282,103366240018453),(1283,1032498818955718821412696924228),(1285,279807093712985204193264795680),(1286,1589827848435712068),(1287,31435650392705809076748320),(1288,34155881083315910609518624),(1289,12101573074642400837702),(1290,287231408701640696420439924756),(1291,287236244847695065249961213972),(1292,2924873),(1293,103366241173637),(1294,99517749108884),(1295,16980443329),(1299,864776896871931929),(1300,102762974748764479068676164),(1301,841870561897736514734740119572),(1302,9445746381771073093791),(1304,13134604255219358924836),(1305,810731503327289365),(1307,15571017941),(1308,508954589870104593),(1309,15200680120022244499481),(1310,8449599696438547349637),(1313,12101573076292473487368),(1314,15571001497),(1315,25703407647),(1316,13577312602188096593959),(1320,76169411045732989051043988),(1321,14020088509751603454037),(1322,4612194984565888761904),(1323,36876406948852788856479785),(1325,15571099801),(1326,34156213156235533949059120),(1328,1720442133703827487),(1329,309521886338902317915691253780),(1330,4612235505416387600413),(1331,4612122919274463871008),(1332,210021687181425),(1333,3137895),(1334,8412399899736201928725),(1335,102763306875727298473205780),(1336,436899197338763296),(1338,855781797614911641),(1340,1612349146718167110),(1342,954848893111279748),(1343,17181712599),(1346,4612068869479717904409),(1347,4612068869479717904404),(1348,210014909112414),(1349,210015110439006),(1350,1585320401255530525),(1351,1013430327178879174),(1352,139102516682905),(1353,262472003526792244406432153644),(1354,37783101322570959992520752),(1356,1585320401255964704),(1357,17181712597),(1360,954842291477291049),(1361,117658348617861),(1362,15101255873),(1363,13171538285660035973180),(1364,1153060605445120093),(1366,287231409033736142290602426388),(1367,8117540287063797440645),(1368,12617949317),(1369,981897982156210240),(1370,53199193144132843315757192),(1371,13577312605488242237457),(1374,1950076232515354632),(1376,196820165500998),(1379,4280036485002139566100),(1380,1720443784515035223),(1381,4612208483818623180820),(1382,7969808689242353901701),(1383,15571099841),(1384,1022438075987951764),(1385,107598678058756990325923876),(1386,125906699329705),(1387,118210385412126),(1389,562997787881807901),(1390,3481959),(1392,98966314860596),(1393,15101264065),(1394,15101075609),(1395,13134644792564009181252),(1396,9298185897643912855619),(1397,1135024764445753439),(1398,12987070831176964505632),(1401,6896653167013176940455133813817412),(1402,1711436585461653564),(1404,103366240837765),(1405,14227988564),(1406,14362214471),(1408,210014908588079),(1411,1612345847981678639),(1415,309520072839564499569741266961),(1416,1153027618216861757),(1417,210014304976958),(1419,139101174407316),(1420,1873557925105778726),(1422,114852565098911130903347229),(1423,9298023808193663434908),(1424,1031423832416747653),(1425,1612349146718314534),(1427,139101174407332),(1429,1153060605445234797),(1430,562997787680579615),(1431,684626311486185496),(1432,10268573782),(1433,108209708009454543634235398),(1435,52896666541324006669254792),(1436,17181745321),(1437,990910129817288852),(1439,119311306506264),(1441,12101532540045589946385),(1442,1585320401322639391),(1443,196825936961637),(1445,210014103388219),(1447,981902380337037398),(1449,117110941851805),(1450,115154464449364470646194244),(1452,8412688192243149996164),(1453,6678405983748827086872),(1454,1134993975838253151),(1456,122060220833927),(1457,37783211944483109401493536),(1458,37783211944482007742152735),(1460,14942340134597927993410),(1461,14610298741271156064322),(1462,626465367878743620193053319357),(1463,120960709206164),(1465,7969952794534355206277),(1466,12987070831177568526368),(1469,959366236432547868),(1470,869294244891959444),(1473,287231409033736142291944603668),(1475,12101573076290526978065),(1476,4501501003276764282912),(1477,4501514514075646394400),(1478,140753059455129),(1479,13134644787616005505101),(1484,139102651064513),(1486,17181630617),(1487,139100368904345),(1490,1720563081526624343),(1491,37783212016548400826384464),(1494,752169864831737916),(1495,16980385945),(1496,4501514520123631452240),(1497,12987016787982039588881),(1499,138554036191424),(1500,1139528917520195737),(1502,309520072249205632218578780192),(1503,1720437186572591135),(1504,1153027620096704671),(1505,20771540461079818391499963723638341652),(1506,508954589870039048),(1507,4058752124459726594118),(1508,194071990509662),(1509,15101239489),(1510,972865490711117959),(1511,3579091739247999860768),(1512,3579091739247999860816),(1513,4501514514075646296096),(1514,14056855885013754445856),(1516,123155973701728),(1517,77681453772978409201369223),(1519,1585329197751713884),(1520,16980312257),(1521,1013408882473533492),(1522,12986944728738600050713),(1523,990910679572709523),(1524,1720437186371264543),(1525,279807698175895011507852148768),(1526,287232618070236221363242401812),(1527,34155733486838724383997983),(1529,1855540226450571272),(1530,999917878962176135),(1534,62128246136870),(1535,1031423832416821381),(1538,111225344864159681416273961),(1539,17181614233),(1541,1032478869281591418403330236437),(1542,9335065929974743187652),(1543,959366238378950809),(1545,1720442135448633391),(1547,123155570753566),(1550,4612181467719021592608),(1551,4612181467719021535264),(1552,711647912471830561),(1553,2150158270771006118235230095859718),(1556,9334921795541790883988),(1558,1585320401456848913),(1561,55531646148646),(1564,309521886338924840860489351197),(1566,9445602253386978402457),(1569,10939957300),(1580,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c08182f90ec1 0x2db440b40bf817e 0xbcc32e8b991206 0x2a240fe874f0c3a) (w 0x208447d84f31516 0x1bfc12a87190b06 0xd4c1d283ab017e 0x1b7c2e281030ec2)) (q (w 0xfcc0eb8ab3154a 0x2fe00783f907da 0x1b7c05f850f0495 0xfcc0eb8ab3154a) (w 0x2fe00783ed07f2 0x5ec125c44112cd 0x43c3b089870a1e 0x1b7a05fc0bf0206))) (q (q (w 0x75c55980bf154a 0x3c1f683f907e6 0x75e266852a817f 0x229212ac4ef08fd) (w 0x13845a748218b1a 0xfb41f9882b817e 0x1c62418c00f07f2 0x163419182f3175a)) (q (w 0x1864391830b16f6 0x129c571874f0906 0x180c41886df0c9a 0xeac01d871b058e) (w 0x2d3c1d483a50dfa 0xfe41f683f3017e 0xc2e2c182d1001e 0xc2e185805b0dfd)))) (q (q (q (w 0x2d3c18584e10dbd 0xfe41f683f3017e 0x181c126430b801e 0x151c23b8016849b) (w 0x2acc38c873d0766 0x1bf407780991672 0x2143a7830b0ece 0xfb41f980bf169e)) (q (w 0x1d542c1800f07f2 0xfe41f683f30dbe 0x115c2af4477801e 0xfb41f980bf169e) (w 0x11de23b800f07f2 0x157e22087350eb9 0x1f3c2ac82db0be9 0x183c49288e111da))) (q (q (w 0x129c60645598766 0x95406346fd8dbe 0x25dc36f848f094e 0xe6c2e2882f1082) (w 0x2fc5a783a9074a 0x3c1fc83ed07e6 0x11dc38d830b0ece 0x208438c874f0b12)) (q (w 0xeac00783a507da 0x31c41886fc818f 0xfb41f983a507f2 0x11dc38d800f0752) (w 0x20ac36f40c78eaa 0xfe41f683f3018e 0x171441240c7801e 0xc2e254885084ab))))) (q (q (q (q (w 0x190a1cdc51d17e9 0xe962f585e90bc6 0x3fc3af43a98c6a 0x1943af43ab81ea) (w 0x1bc3af406580d6 0xf442fb43ed80d2 0xfe6476863a87e7 0xb742f685f314c5)) (q (w 0x11ba23bc6070cd6 0x182c49288e10d26 0x10ec268853488df 0x10462088482891f) (w 0x2722d0c0350b41 0x6c4216c0a7085a 0x17ce159833e8bdb 0xaec1cb826706c5))) (q (q (w 0x2da133c1a50e7e 0xc623080350062 0x2a05bc9b10e75 0x17b627b84e90bda) (w 0x190e27b84e90015 0xefa335c4010779 0x36418543bf8a46 0x20bc4b988c68617)) (q (w 0x2344589877f0e86 0x12b428b83590c32 0xac44246938c9a 0xc2c5e6812d0902) (w 0x22d2015c1af09de 0x3ec40386930206 0x242c30b430b8c9a 0xc2e25685290616)))) (q (q (q (w 0x13be1f583f509fd 0x25ea27fc50916c5 0x18da349c0491622 0xe5c18783530fde) (w 0x169434982950732 0x1d4a349c61f0c0a 0x112449143f987f2 0x16345c646df8896)) (q (w 0x1bfe4b986188dfb 0xb40534735895a 0x8fc42d402d825a 0x4b444080dd0c76) (w 0x1e4c03781b90fa2 0x169415282a9107a 0x296c2bd84ad10ce 0x1cd44308be30c0a))) (q (q (w 0x22044df8bc2847f 0x2cc06e80d510b6 0x1e4a39ec8610c0a 0x12b4096806b161e) (w 0x169439e823f0c0a 0x15ec5f184bf10c2 0x8e211fc73514b6 0x6bc3c9888107f2)) (q (w 0x21842d2823f0372 0x219c25f8be30e6a 0x9361d2824c847f 0x14a44b6869310c1) (w 0x1cd411f88550cc2 0x2b8211fc86717c6 0x14fc42a8227105e 0x2f8c39a8861047e)))))) (q (q (q (q (q (w 0x1e4c0dc802c847f 0x29542198445052a 0x187c11f85011762 0x169402d883d00de) (w 0x15ec39a8861095a 0x22244338be314b6 0x40407b8766805b 0x8fe1138ac081ef)) (q (w 0x1cea1d2c0fd0fe1 0x2dc48643f98e5a 0x2de2be860b0882 0x1a3229fcbe110a9) (w 0x43c3f84735854a 0x6441d1850f0e77 0x1cf6220882910ba 0x3da3aec50f0749))) (q (q (w 0x1cb429884bf0ce2 0x62c3ae8b130f06 0x1cf43d98bb90fa6 0x219c220884308c2) (w 0x217424f8be110aa 0x1cea39ec8691052 0x215439e875d86b2 0x2174434849f17c2)) (q (w 0x1d7442e473d9052 0x43c42e475d9052 0x1d9e28787f11052 0x11042e2875d0746) (w 0x6041d287b28ebb 0x1d7443347ef8322 0x1d76414885d0fde 0x5ec4758b2b016d)))) (q (q (q (w 0x1adc18487f10a1e 0x182c22085bf0fa6 0x1ecc43089bf10ce 0x215432e8b9d1672) (w 0x203c39e885b0eba 0x2de414885d10d2 0x219c4ef8abd0e61 0x18408a89ed099e)) (q (w 0x1f4c0c280b7107a 0x127c17d853e8613 0x2174434830910b6 0xc2605b883d1052) (w 0x217418481030f65 0x110460243099052 0x14fe2c388671086 0xa5425f816d17d5))) (q (q (w 0x16e41c8848d0726 0x2dc41e85870b76 0x197443384411086 0x203c43483090686) (w 0x1fc40cd8bc0891b 0x1234324861d11d6 0xc241a188670882 0x21a432e8b9d0f66)) (q (w 0xe92184c82910ba 0x9243a888fb177e 0xc2442a88670a7e 0x2dc41e882910ba) (w 0x2dc2c786188613 0x287c42a43a58612 0x163c1d284a50492 0x21a4414885d016e))))) (q (q (q (q (w 0x94c43440b78612 0x236a124c0b710be 0x217c43482490c9a 0xaa451c40b7816e) (w 0xc264f780768493 0xe1c34985170351 0x219c3aa858d10c2 0x2a9442e8661016e)) (q (w 0x202c1b441a9959e 0x1dac3b889770e2a 0x1d9c42f43a58a8e 0x133442d448d8352) (w 0x1cb451b853f8a56 0x2a24270878310ba 0x16ee22080b70c3e 0x192605b861f1791))) (q (q (w 0x163443085a51761 0x187c24685bb0af6 0x217c4338441016e 0x46c296448d8352) (w 0x16ee375872707ce 0x217a35bc8eb0e75 0x1cee43381a909c2 0x14fc07b80311069)) (q (w 0x1d0c39685730a8a 0x1dfc3c185a3042a 0x2a245d88a9510c2 0x2dc30f8843041e) (w 0x3de43384410b16 0x219c220861f0d6d 0x1cec42e80f70f66 0x6a442f80b7107a)))) (q (q (q (w 0x12340d4885f0ece 0x1424303877881ef 0x181c22b8b828353 0x17bc5aa420f899a) (w 0x16244a486dd042b 0x181c43089bf0b4a 0x22ec2f9888c891b 0x162e48988d68a7f)) (q (w 0x19a2123c2471245 0x126a2f9c05900a6 0x13ec334c49f08c2 0x102e20583f50852) (w 0x17144bb88fb09f9 0x17bc469849a8853 0xfac29344fb88aa 0x149e1d78a2889fb))) (q (q (w 0x14ae28684350a55 0x169435bc7f70ea5 0x1b76302857f0472 0xda239dc66312b1) (w 0x218239ec2270afa 0x1d541e5873d016a 0x219c42a846103aa 0x18b44ac80f70cc6)) (q (w 0x2b9a39ec843016e 0x160c43083ad11c2 0x2a2c123847f0efa 0x140428e851f0a6e) (w 0x118443386630e7a 0x256405b862d01ee 0x2d8405583a6848f 0x143c5f243a78cd2))))))) (q (q (q (q (q (q (w 0x147428f89228cd3 0x11b6274846c8a3b 0xe3a123c49f048d 0xcfc09c473d867e) (w 0x2cea09cc2b30572 0xe9c5b7475d8786 0x1d9e230849f0ce2 0x187c26a86090939)) (q (w 0x238447685f4893b 0x15f435b85dc8beb 0x169438f46b78b8a 0x1c7e470892510c2) (w 0x24941d985a5065d 0x29ac560432f91c2 0x11438d477997d2 0xbca055c0ab004e))) (q (q (w 0x98c34b471b8bf6 0xc0e11682638606 0x1f72212c4251139 0x217434bc7bd0176) (w 0x1fde0c58c388fdf 0x1cde1e785090e6d 0x20da3acc0c70eb1 0x22c4366400f801e)) (q (w 0x5e43e546cd8b72 0x33c07087589017 0x1eec04287bc901f 0x1e740be87fc9043) (w 0x206e069881a9053 0x31a2dec5bd11b1 0xbac0fa82e70596 0xc22d87ce9057)))) (q (q (q (w 0x16434f86a30cca 0xa0c498400380a6 0x13c1eb466591ae 0xeae08183aa809f) (w 0x30a21ebc0df1035 0x39c15f469f9276 0x206e30588c2857f 0xe6a1fbc60907ed)) (q (w 0xd94366439b88ca 0x1b363038a5288cb 0x16da418c60b1219 0x182c56945b78b26) (w 0x7460e88266906b 0x102a12ac58304a9 0x9143ec42678856 0x102e1d9846e848b))) (q (q (w 0x1e3a09cc1b10271 0x15fc1d2442b8b06 0xea630583a8874b 0x29c04f828b0129) (w 0x1f240608868812b 0xa2e2c98864813f 0x4dc005c00b0eb1 0x8f458f41378276)) (q (w 0x8f621d84668277 0x2f9a233c5b905e5 0x2b442b4446f81a2 0x9f414185768ad3) (w 0xf9433583e28507 0x19ae08187c88aef 0x231a04cc5830131 0x1c4c37e8add0f62))))) (q (q (q (q (w 0x23342c1883901de 0x1bf62e288d108ae 0x249430780c10aa9 0x160c38780ef0076) (w 0x3be22b88cd1072 0x23442aac6fd1151 0x1bf642988b50616 0x1f2445480ef11a1)) (q (w 0x2a6c45a88530dfa 0x263c17b88688dfb 0x42c082874f0f1f 0x242c429838715d6) (w 0x22d437e852911a2 0x1bf407788a88dfb 0x3be45a88d110a6 0x3bc3e4830b0aa9))) (q (q (w 0x3be46888b510a6 0xc2e294878f1215 0xe9c29b849908fd 0x20ec230830b16b2) (w 0x128c30c858d14fe 0xba185c85301de 0x1f3c4a481570966 0xffc2fb869b124a)) (q (w 0x5e41ac87850efa 0x201c5f4892f0032 0x43c280851f017e 0x2a3c0ea81090222) (w 0x23341e583cd07a2 0x1f3a017c4a31132 0x17dc0ef81d58182 0x169c21b80530006)))) (q (q (q (w 0x20c41db8a1307c6 0x1d1c49288e113ca 0x182c2a383690e82 0x2cc436809e8007) (w 0xf740bc811c813f 0x70c0878a49100e 0x2c8c1f888310b52 0x25dc47d87390eae)) (q (w 0x1c2c38087070d16 0x44405f809f0f9e 0x242c017810908aa 0xf4408a852914fe) (w 0xc2c45482170006 0x15ec2c688c70b8a 0x233444c88d10c32 0xe42980ef0946))) (q (q (w 0x19aa017c1b912e1 0xe02d80ef0006 0x234204fc18f0f4d 0xc45f80bf89c2) (w 0xc2e09d855a81df 0x40c1b4c0ef1169 0x116422d82c887bb 0x24ca164c47108e6)) (q (w 0xf8e1b085b9119e 0x19921ffc24710b5 0xf54547445b8a12 0x13341ff44999246) (w 0xf3c11f886087ff 0x215405b86190b1a 0x147e253875501ee 0x16c41e85830075)))))) (q (q (q (q (q (w 0x219c431851f10b6 0x11241cd84988a3f 0x1bfa24cc6df0896 0x14de28f885d0946) (w 0x187c24689ef0cf9 0x126429e448d90c2 0x1e520d3c521034e 0x203460988d70a32)) (q (w 0x1ba447688fb13c6 0x2a3c1e58a130dd6 0x215c43184330dbe 0xd642d286070c3e) (w 0x123425f81a70fe2 0x14dc43086810f26 0x91c42d802d0f66 0x147c42e84a310ce))) (q (q (w 0x126607b8855016e 0x1c7c3dc80b305b1 0x21842c4860711da 0xb643be812e85b3) (w 0x14f4280851d0102 0x6cc3f883590932 0x12fc26d87d3034e 0x21843408793091a)) (q (w 0x1ecc07b88550a6e 0x187c43384a3005a 0x2174123885b016e 0x143c4e1402d8a3e) (w 0xffc05b412f8302 0x4ba0d3c02d10be 0x43c3f8812f86b2 0x2154016885f0c3e)))) (q (q (q (w 0x2dc0d3c1a701ee 0x1cdc53089c68367 0x3dc42a80b70c3e 0xb442f81b310ba) (w 0x64432489d88367 0x217c28480f710aa 0x1c9c11e402d805a 0xf3450740f78772)) (q (w 0x1174495423d886a 0xb443342478a06 0x2172016c1b30f66 0xb605b802d034e) (w 0x1d341f485b30d99 0x110426a883e816f 0x2de35d80b6834f 0x9e40d9c2570b6d))) (q (q (w 0xb6602c83e684af 0x1f1a025c42f0095 0x1fea1dcc7e7017a 0x54c48043ff81f6) (w 0x21e2078086885f 0x98c14889c5014a 0x2ab2207c8b10672 0x197438483dd0c0e)) (q (w 0x37c44e84cf0166 0x35c3ee87fb02ea 0x1942078353111a 0x10bc41181b70196) (w 0x10be06b88ab01b6 0x19841cc82bb0ea9 0x35c411840f085e 0x32c03281b701b6))))) (q (q (q (q (w 0x32c06d875f0136 0x103e19e855c80cb 0x2522217c3850755 0x22c4016445d8bee) (w 0xcf619e802c891b 0xada202c40513e5 0x133c45444998b8a 0xcfc09c8ab48a3b)) (q (w 0x41408587188273 0x304c3a5451f80f6 0x235c32984231296 0x28603d80a08847) (w 0x303a12fc25f1511 0x17ac4db4521858e 0x2494303832713ae 0x14de26685350e4e))) (q (q (w 0xb1c1c5811f05cd 0x280c1dc411f8c2e 0x133423943b98166 0x38c06887588a7b) (w 0x83e284820e81a3 0x155627f85e7179d 0x1d622adc4590d59 0x16ce088855d8212)) (q (w 0x252a324c0f50eb1 0x2d4c016466587ee 0x12143f2813c8cd7 0x53c2fc84bd061a) (w 0x8240488292827b 0x53e1ee87c88123 0x82626684d50fb5 0x8ee11d86d506bd)))) (q (q (q (w 0x1eea186c9c108e1 0xc45f435f8d96 0x12f604288aa890b 0x12422fcc9070a5d) (w 0x27bc1d4468193c2 0x16942c4824c8753 0x140422a849a849b 0x157c26f824d0796)) (q (w 0xc8435d43cb899a 0x136c1d480768643 0x2143ee43a98b4a 0xd641d144558fb6) (w 0x157e27c8b6e89bf 0x141c3f582710279 0x19741a184f9102a 0x21c444e88b50fde))) (q (q (w 0x1ac063413d8166 0x6ac0968bcd01ea 0x1942063c0d90956 0x23b44d945078c0e) (w 0x19462d2860511c2 0x2282366c2fb0f7d 0xd2a36ac6070c0a 0x169430288e111da)) (q (w 0x118424f847e8697 0xb40728b7c8dbf 0x199635786648dfb 0x117208bc607022d) (w 0x172c02b803f124a 0x2fac4fc87270b4e 0x11040518a111416 0xaa40c983b30b12)))))))) (q (q (q (q (q (q (q (w 0xcbc2358558807f 0x15e2c485a50696 0x17d2051c4bd113d 0xec21a5c5a50766) (w 0x1104298425984b2 0x1c8432843b182da 0x117647685a50bea 0x19ca235c61f025d)) (q (w 0x12f62668a07061e 0x257a298c18b1429 0x87a2acc4db017a 0x168442c45f58646) (w 0x2a2d0caaf01ce 0x17fc272800b8022 0x54005401189e2 0x19f410a824c8017))) (q (q (w 0xf8200ac5a50c16 0x1d4c3758437083e 0x52c03d844e842b 0xe8a09bc005026e) (w 0xc3c502414b8b96 0x23841a5832f0d62 0x9362c483b30c16 0xcbe43984a310e1)) (q (w 0x521a5c5890751 0x133400ac3b30b12 0x140c26286448753 0x113e30585be883f) (w 0x131627384f50015 0x120a272c4d50fb9 0x23f457a44e7875a 0x100c2e644f19516)))) (q (q (q (w 0x1a4a201c5dd0bc2 0x1c8a0ddc6610376 0x3ba27ac107021a 0xb2281c08514de) (w 0x272c545433b8676 0x16942d5801e8b97 0x7c419c82e4803f 0xb962be8ae683e3)) (q (w 0x17362f785c70591 0xb22f0c5eb1711 0x9403a45ff9436 0x11b41fe4075814a) (w 0x1ec59d875d0782 0xb20ccc1990c86 0x130c12340e581ca 0x35e06b802c848f))) (q (q (w 0xb21e0c4411419 0x2ef449542cb8596 0x18642b081f687fb 0x180424385a110b2) (w 0x98c04e41f78902 0x2494293416b82d6 0x149e558802c88db 0x181c385877713e1)) (q (w 0x158434a81448ac3 0x78c01645a189b6 0xba6174802c83c7 0xb20f7c1ef0059) (w 0xce401642e785ce 0x37e06f802c8673 0xb2175c2eb0059 0x33c01640e181c2))))) (q (q (q (q (w 0x32e065802c819f 0xb2069c0d30059 0x39c01640db81b6 0x7a60f4802c81cf) (w 0xb2163c2c70059 0xb8401642df85be 0x7ae0f5802c85c3 0x7ea0fac1f50059)) (q (w 0xd2401641fb85a2 0xd1e1a3802c8693 0xb2321c9f50059 0xccc016464593a6) (w 0x19464de802c8667 0xb2358caf90059 0x98401646ff95e6 0x1c2e50e802c84c3))) (q (q (w 0xb238cca510059 0x2b340164335866a 0x1c86590802c8e3f 0xb21a8c2d106a1) (w 0x281c016472390da 0x1d3e3cb802c8e9b 0xb23aecb170059 0x2574016478f964e)) (q (w 0x3c6078802c8f27 0xb204dc09b0059 0x2ffc016479592a6 0x1a7e34f802c8f2f) (w 0xb2250c4a10059 0x81401647a792aa 0x1ece4c4802c840b 0xb2076c2d101d9)))) (q (q (q (w 0xe1401647cf931e 0x1f4e5cf802c870b 0xb23ecc2d113d5 0xb444f6432b8656) (w 0x1fae5ad802c8fcb 0x28ca38ec71d0059 0x2b5401647ef85a2 0x203648b802c8fe3)) (q (w 0xb241bc94d0059 0x274401645638ac6 0xafe15f802c9077 0xb2074c2d101d1) (w 0x253c01646778cee 0x1196232802c907b 0xb2145c2d10515 0x203c01643d787ae))) (q (q (w 0x20ae415802c901f 0xb241fc84d0059 0x1484016442f885e 0x4f6168813c8a43) (w 0xb208fc11f0059 0xee4016406580ca 0xee6207802c85a3 0xb2207c4bd0059)) (q (w 0x7c4016424d849a 0xb60fb802c83e3 0x7de08581050ebd 0x12f627484f70015) (w 0x1fea274cae51155 0x162a27bc7f9010a 0xaa421c3590552 0xc54190402b8952)))))) (q (q (q (q (q (w 0x13545ea83c6862b 0xc8c30386388643 0x213606e8a3c8953 0x179e2f385eb0fed) (w 0x2c72077c08501dd 0x2542428c607064e 0x5d45a2485388ae 0x8141f6899290ab)) (q (w 0x1e4a102c0df0f4e 0x1ecc1d543ed81be 0x2f3403947a7836e 0x301c3d383c30716) (w 0x37c08a8b3f0cee 0x2f6c6034073840a 0x1d7c06f8115167e 0x1cc3008463107e))) (q (q (w 0x22d2039c87107da 0x110c54887090642 0x25bc0db87dd0f36 0x1cc0b681a1035a) (w 0x13a443841a190e2 0x168c014856a840b 0x22ac2208905025a 0x187c2e281a10c12)) (q (w 0x22d4330857b1166 0x17f45488c07148a 0x21341e184bf0906 0x68603988710756) (w 0x1c8a102c5290409 0x22721f6c75501b6 0x1b743a983b308ba 0x160c017879b0472)))) (q (q (q (w 0x1f74449889c805f 0x151c01780d501ba 0x2d445a88ad063e 0x22cc2c183ed175e) (w 0xbe10284ad0eaa 0x8162c185471125 0x23ec4798b4b07bd 0xa641508437087a)) (q (w 0x20c435b88e30e66 0x15fc2a383b30c16 0xbc1d542398b8a 0x3643e88b58805f) (w 0x4b406e875e87bf 0x1c40cf80f912fa 0x23ec5df83fe833f 0x15fc4558ab70ea2))) (q (q (w 0x2d445688b30b8a 0x1fea1f6c871005e 0x31c0cf87dd0dc2 0xbc45583ed0f36) (w 0xeaa063c8b310e2 0x1c220cfc1ab0fa2 0x11762f283ed81f6 0x133c3ee819f0f36)) (q (w 0x1f74062853089d3 0x13a401f879b033e 0x1714063889d0766 0x15fc30688b30882) (w 0x22ac45780b5115a 0x1e8a01fc871005e 0x12d42f780c78b8e 0x25dc3ab814313ae))))) (q (q (q (q (w 0xecc1d78695124a 0x1cc439387250e56 0x160c29a853708f2 0x133c30788830882) (w 0x22cc062831d0316 0x67e0c08bee8287 0x110443880fb0ff6 0x12d6459802f1156)) (q (w 0xfd41f7844d0129 0x35407d807b060e 0x160d58007000a 0x1f7425a84bf0756) (w 0xbc45580710286 0x45401f855710e2 0xfe30f89b6800f 0x22cc2c185c508b9))) (q (q (w 0x22ac003879b10e2 0x36c1d54007805e 0x25439183aa812b 0x2543c94007800e) (w 0x26a204ac8230656 0xe440d683b10cba 0x1d443478295071e 0x1c242e284f30e4a)) (q (w 0xbc45581fd05e2 0x35600388b30b06 0x120c45a83a91139 0x184432e8035115a) (w 0x122c1c8822d0b1a 0xbcc3b682cd119e 0xeac03780d507c6 0x22cc01788ab1046)))) (q (q (q (w 0x91201ac00701f6 0x13206acbe10cba 0x3541a881ad0466 0x233c11681e5049e) (w 0x1bc16682ed05de 0x1f740ba832081ab 0x87419f8709116a 0x3ec3fd80d50452)) (q (w 0x22cc22080350756 0x25401788ab1046 0x1ce45184035800e 0x1974094889081ab) (w 0x48c01a412997c2 0x2e9c06c84e48287 0x22b41d485a5113a 0x22d43048143016a))) (q (q (w 0x22cc22085830252 0x22ac4118095006a 0x2972003c007005e 0x16142e28447054e) (w 0x21c41ac8734806b 0x1c42385850a1e 0x25601788ab0b8a 0x1e6c22182a7056d)) (q (w 0x16142e28095036e 0xbc455850f1166 0xffc0b68007108e 0x50e19a86428253) (w 0x24fc44e85570059 0x45425f84d5099a 0xb6003802f1156 0x22cc1b8809507fd))))))) (q (q (q (q (q (q (w 0xa24120824e812b 0xcf4032839904c2 0x208c34f865d0772 0x2544388129000e) (w 0xa9c2238bea83cb 0x62445985c50b0a 0xbc45580650f36 0x2544388007108e)) (q (w 0x1e4c0f288b5005a 0x23ec1f68a8a80cb 0xbc45586390ed6 0x79445a861f005a) (w 0x227403988ac805b 0x22cc01686070c0a 0x79445a8065061e 0x3741d5402d812a))) (q (q (w 0x211c0e388ad0342 0x227408a8557000e 0x1dc438a88b3012a 0xb401788ab078e) (w 0x1945f088b480cb 0x25443881150aae 0x5d42e285f880cb 0xd4c1b387fb0e12)) (q (w 0x110419682b680e7 0x3ec14a82b30e12 0x4a432e83970436 0x211c2c2809510e2) (w 0x171401788ab000e 0x165c10c84768313 0xc9c1e387730eae 0x211c2e28189116a)))) (q (q (q (w 0x1cc062813f000e 0x21c40168065099e 0x22cc01788ab012a 0x155c06c81a0805b) (w 0x1f7404a8115113a 0xfb42e54065805a 0x22ac26688b30882 0x1c244884073805e)) (q (w 0x1cc03288ad01f6 0x22cc423802f1156 0xd4c3464065800e 0x106c1c982950e12) (w 0x22d432e83431316 0xbc45585c500ca 0x1f7404a88710252 0x211c4598585005a))) (q (q (w 0x35c0964007800e 0xbe2fb81d4805b 0x1f22032c1fd135d 0x34c1744073813e) (w 0x14242e28c1c813f 0x14242e28ba48253 0x2e920c4c8e911f6 0x68647d88e90a12)) (q (w 0x70a0e3c50f109d 0x11041d141c38086 0x136c25441d58322 0x75e22081d683cb) (w 0x128c547839b07a9 0xebc21d83e08433 0xf601e83e48437 0x8ce58082770b35))))) (q (q (q (q (w 0x3ba10cc3f50431 0x172440f42418bea 0x17ac53484fa848b 0x62c50b42618b8a) (w 0x1f943dd4277899e 0x206c46042a78ef6 0x1d3400986fe8567 0x4e47089250766)) (q (w 0x1152166c64d1041 0x72456042ed8c9a 0x15fc06a87068393 0x356305808b0766) (w 0x1d820ccc0e30331 0xbca177c1090222 0x166c47943038606 0xc1e2e2897711f6))) (q (q (w 0x143c26c824b0f8d 0xd4c32e81bd0f7e 0xa8a125c3670f56 0x2f2c3de87bf0e6e) (w 0xd9c3d5835312b2 0x212a195c24b0f92 0x20bc3e343518cc2 0x1f24151877f0e86)) (q (w 0x16943c842a38f82 0x1efc3e3857b0a1e 0x1ef430f8661146e 0x1f0419583530546) (w 0xd9c3d5824b0f92 0x2d41a885568547 0xfea195c4691672 0x18d41fb8a57087e)))) (q (q (q (w 0x1614304861f1762 0x13842d987bc86a3 0x9cc0f987c70f7e 0xae403f83510b46) (w 0xcac02380350f0e 0x1f0c3d781cb0f8e 0x23b437687a904a2 0x1efc28788d70efa)) (q (w 0x1bb43d4833f0f92 0x11945e587bf0a1e 0xd841b283530546 0xd9c3d587af0b72) (w 0x1eea01ac24b0f92 0x2c4c3c1872d03ae 0x1eac1a9850f0f8e 0x92c3e4803506ce))) (q (q (w 0x1f1c4a087bc806b 0x1eac01a87bf154a 0x1fc4023403586ce 0x7ce310834e83af) (w 0x1fa2125c57f1061 0x21ea128c2090a3a 0x2143cd42a38dae 0x19741b740858f32)) (q (w 0x68c163833d08ca 0x163c00387bd1046 0x2e0a0d1c65d0c2a 0x1c276432b8bc2) (w 0x20720d1c1a310e2 0x7f4456834f83d6 0x8cc2ed859b057a 0x23ec3ab86531696)))))) (q (q (q (q (q (w 0x1c94395829512ee 0xe8c4ef8beb0a0a 0x105c22081850b06 0x158c26288ab0fba) (w 0x1c3de88830c9a 0x12fc0d188b30b8a 0xaf400382fe857b 0xb1c40c435186a6)) (q (w 0xd442718b390a92 0xaf61a981a3057a 0x22bc59c82391159 0x68c459889d1106) (w 0x7541b5870886a3 0x9bc1a8864d1156 0x191c32588710b46 0x1ef441182bd0f2a))) (q (q (w 0xd4c45985c5000e 0xf445248c2283ab 0x1d5c5608b230cbe 0x1e04282850d0e86) (w 0x61432983a30efe 0x158c45587dd0882 0x1ef444188af0c9a 0x22cc2e2820d000e)) (q (w 0x22b42bd861d06a6 0x68c0ea86151672 0x1944006893884df 0xd1c1a481d906d6) (w 0x1df44708013106a 0x9bc44e860b11e6 0x2ce42bd88ad0a8e 0xd4c0ea861d0c2a)))) (q (q (q (w 0x68c45980071046 0x80c1128142801b 0x4e30a82c705e6 0x4a0a1c9450ca5) (w 0x360d18823001a 0xd643fd852703ed 0x1d6408289388027 0x12cc44b41d58136)) (q (w 0x108410086a70d6a 0x197c0ab815b04fe 0x10c34d87570e5a 0x5043c287810f06) (w 0x1fec3848bbf0ef2 0x78c2be81d506d6 0x190c2938793115a 0x208c44188af0fe2))) (q (q (w 0x64445985c5041a 0x22ac00980070f7a 0x197443881a30cb6 0x21c04e4013801a) (w 0x44c3cd8045014a 0xd4c1318291050a 0xbcc38481c10162 0x152410181f70c06)) (q (w 0x64441181eb05be 0x22ac00387bd10e2 0x24e2021c1e9061e 0x754181836b008a) (w 0xc0a043c2e10406 0xb841018087004e 0xcd41a480430ca2 0x196c0098641068e))))) (q (q (q (q (w 0x1c411800d0cba 0x4d2006c1a31166 0x10e0068013800e 0x1e6c0fd81d11545) (w 0x1ef4028805d045a 0xf9c2a785da810f 0x1b14377875705ba 0x21c08e86870d12)) (q (w 0x2ce416088ad0c1a 0x160c22082290406 0x197418788b30b8a 0xcc4467821d0682) (w 0x3434b88230346 0x21c41a187dd030a 0x10e00387bd0086 0x6f4043c2f710e1))) (q (q (w 0x1c3de80431156 0xd4c1d14043801a 0x2aa44ef40a58e12 0x1a2c3ab87310bb6) (w 0xe42058c4410d12 0x1e6c15d873f014a 0x4f4058811d00ba 0x2ce417f816d08d2)) (q (w 0x68c411862d1122 0xdc4021800d0b8a 0x1c3de85830cba 0x22cc0de88ab0882) (w 0x1c3de800d010e 0x10e11a8046801b 0x11a043c103000d 0xb2c17440a583d6)))) (q (q (q (w 0x129405a40b18196 0x249c4bb85c68227 0x4d60a385e90e4a 0x4f644f850b0ff1) (w 0x22dc0a3c0b5008d 0x4b4014864882af 0x5c43ce41a3979a 0x5c619687fd0fbe)) (q (w 0x1d8c1c2815f116d 0x16e426d809b01ea 0x21c41387df113e 0xcf41ee83390676) (w 0x49408f41c18f26 0x2740b884fe823f 0x29d4134828f023e 0x3ec328874f08ce))) (q (q (w 0x16e419d8209061e 0x181c163848d0672 0x21c3c9833d07ba 0x192204ecc430382) (w 0x16e404e83850136 0x8a43c983391886 0x454621848d06be 0x68a04ec2c70f26)) (q (w 0x148460384ab0716 0x2765728793013a 0x1b2a08fc51709e1 0x108a092c09d01be) (w 0x2a4c4bb88fb0506 0xc6438085110b56 0x160c00a895f0652 0x2a1c28183cf070e))))))))) (q (q (q (q (q (q (q (q (w 0x141c45c87df09b6 0x3bc30384570c3e 0x35c05981150396 0x21c0928ae5013a) (w 0x181c104867482e3 0x35c05988bd01de 0x2b94092809d01be 0x2760438171079e)) (q (w 0x2f12034c069008d 0x11c3ce829500be 0x30f429f88bb117a 0x23d447888f70fbe) (w 0x4645e84125822a 0x45447a85090a7e 0x5c609284cd08ae 0x5c20d1c4e10fcd))) (q (q (w 0x49609281a3035a 0x14ac22d8879016d 0x1c943c186390cb2 0x23a44e788ed0e5e) (w 0x14244cc86e70e1e 0x138446483cf0c3e 0x183c08a81cb099a 0xe1a05bc457013a)) (q (w 0x19840b8c8bd0b22 0x27456d8125016e 0x49630f8850816f 0x201205bc0b7010d) (w 0x1ffa0ddc7fd0376 0x21a0e0c11301fa 0xf7205bc0b701de 0x74605b86cb1522)))) (q (q (q (w 0xf7a05bc0b70d95 0x23b41e387e1035a 0x11842878a8b0efa 0x138400381130382) (w 0x169405b84ab013a 0x2f2c45b411383a2 0x2d40e885a5016e 0x44e05b84ab0226)) (q (w 0x19842ed8441116d 0x291460380b50af6 0x74424383ad05ca 0xe620f5c0b70956) (w 0xa5447887df0cc2 0x160c2ed85dd0882 0xc9c25f81eb01b2 0x1d4431b8635061e))) (q (q (w 0x744304876b0e66 0x1ffa0f5c0b7013a 0x1ff40dd863d0b1a 0x1d640038ac901f2) (w 0x23d406680dd074e 0x37605b81d1022a 0x1ff45ac86610a99 0x2f343ac80f308c6)) (q (w 0x12ac08a88df009a 0x2d1c24d404d816e 0x142400381c108c2 0x2dc25580dd009a) (w 0x23ec545850112ee 0x187c2e2811303d6 0x145c043404d83a2 0x7ac47d8a8b009a))))) (q (q (q (q (w 0x17140e8861f0226 0x145c5e58c16809b 0x7445458103000e 0x2b9460b40dd816e) (w 0x16142e284930a2e 0x11c3bf8743133a 0x13604380dd009a 0x40c043c4e1000d)) (q (w 0x464190404d809a 0x5b40d681b70fce 0x255c04e40dd813a 0x134402850f0c3e) (w 0x1c9461640f983a2 0x124403588e90f4a 0x3d40038afd0eb2 0x3640968bcd0206))) (q (q (w 0x143c06e80f90fce 0x13405b84ab100a 0xaa06ec0fb03a2 0x2f2c45e402b81b2) (w 0x13605b804d01ba 0x26da05bc231008d 0x260206ec4d5030a 0x23ec1fb86af048a)) (q (w 0x1d4c3a888ed12ee 0x2e9c2ed84d10986 0x187c30485a50a8e 0x3e62c185c50882) (w 0x44e2d584d1174d 0x9c19a82030605 0x7a416387230bfe 0xbcc1018332835b)))) (q (q (q (w 0x17fa0dbc2c703a6 0x1eaa0ddc2c70616 0x1ea20e0c18302e6 0x1efa0e0c1c11016) (w 0x7464cd87fd02f2 0x74e0c581810f95 0x7ae23a85d30f7d 0x32c00b8173130d)) (q (w 0x1ac3c540cb81b6 0x36e3e58987030e 0x5f400b806b0f11 0x4b407a80db02e6) (w 0x32a00bc16d179a 0x12b400b80df0ade 0x1ae22b88f8802f 0x1d6200bc0fb002d))) (q (q (w 0x3d409382c70e3e 0x4b2065c16d01fe 0x5c06b80cb095a 0x115c44f401782da) (w 0x1f4c24284ab165a 0x5c0b981810fbe 0xe144fd835e8197 0x32c4c384ab0ca2)) (q (w 0x3fc07d81150246 0x256081809501ea 0x32e3b18181130d 0x1eca06bcc211051) (w 0x3d406580d7012a 0x5c0b680fb01fe 0x1ac40b18148802f 0x6443ce409580f6)))))) (q (q (q (q (q (w 0x64c3df40cb8f0e 0x2cdc17940d7831a 0x1ec1b583330052 0x36e38582e705d2) (w 0xb1c37a87eb0ec2 0x38406d40f5827e 0x3d40c8882717b2 0x35c065810b020a)) (q (w 0x5b41b882c703a2 0x4409b40cb802e 0x38401284490896 0x42c14387590126) (w 0xb1c1b682f3020a 0x1d6407080948023 0x3c082810b0666 0x5e43f640118022))) (q (q (w 0x26440240938f5e 0x4443fc87fb0eaa 0xb9c41b898701ca 0x5e440082c70a4e) (w 0x2560b680cb0022 0x20142cf834f0ffd 0xd4c14682890eaa 0x2014219842a8133)) (q (w 0x4243fd807500c2 0x2ba03ac047130e 0x1d40128aa30432 0xbcc0db8287051e) (w 0xd2400180990136 0x5e404a830f0666 0x32c0088093058e 0x32a012c01702da)))) (q (q (q (w 0x1fac39140758eaa 0x25043de81110b66 0x943d580750f8e 0x4fc00b816d0022) (w 0x1c8c3aa40118196 0x42c08287eb0ec2 0x5c3c3817d0f56 0x9600880cb027e)) (q (w 0xbcc0fe89150f49 0x1e7c001836b061e 0x1c8432281ef0bfe 0x4143b4800901c2) (w 0x940c688d50216 0x2606582c70022 0x5c004810b0381 0xd7c05983048023))) (q (q (w 0xb343e787230006 0xb1c2ff830f0f7a 0x193438c81ba804b 0x5aa03ac2c707ae) (w 0x5940b3807d004e 0x4ec1b5871d02d2 0x9403a88210376 0x43c08287610bfe)) (q (w 0x1bd43d481870f0e 0x7040b68371058e 0x5c004801103d6 0x2d425387da8023) (w 0x8fc2c187e10076 0xc3aa83cf0fce 0x43c3f187dd05da 0x7040f580110306))))) (q (q (q (q (w 0x16ca004c0170012 0x1fb417d8047035a 0x11ec3fe4011900e 0x443fd84f70c9a) (w 0x4640288070012 0x3ba00bc10f03ed 0x1664145402586ee 0x1f610780ee80eb)) (q (w 0xbb2049c60703e5 0x2994077409584a6 0x2be10f80ee8133 0x3ba05ac1b10a7d) (w 0x181440140cb8352 0x36e163846681af 0x1d2a072c6070a79 0x1fbc16840f58b26))) (q (q (w 0x49e03d85ec8247 0x204a09bc27b0465 0x69409c413b8c0e 0x5260be88428273) (w 0x302a02bc60900ad 0x151c0af824b0c5e 0x1bbc10980470076 0x152c159871315ba)) (q (w 0x1c3c4708a310486 0x181c2bf84571072 0x11ca01dc3b301de 0x57e22b80ef0c0e) (w 0x11a0b1c2b5008d 0xabc023416583c6 0x5a615d804682cf 0x11a0b5c58d008d)))) (q (q (q (w 0x1c402341798562 0x1be037804680e3 0x11a036c06d008d 0x7a4023406780ce) (w 0x60e101804682fb 0x11a0c3c1e7008d 0x8ac023418d83da 0x6a610380468327)) (q (w 0x11a0d6c22f008d 0x8341054047845a 0x6ee106858e836f 0x22a0e0c5b90e79) (w 0x2494205867305b6 0x1ffa0e8c3b3099a 0x1d1c12f41e3820a 0x10404641e78f06))) (q (q (w 0xa401385688083 0x15c413e81c28053 0x25dc2e289810ae6 0x164c18b832511f6) (w 0x7a607f8758811b 0xb3c3ac41ed92fa 0x60c03f81c083df 0x7060b48047014e)) (q (w 0x7a20f9c0e3074d 0x92c45b41e988c6 0x5f429041f782d6 0x175c1ad81c283f7) (w 0x1df42b885731302 0x187c2e287410ea6 0x7b65b981ec8407 0x37c29081e90821))))))) (q (q (q (q (q (q (w 0x4443ac42078c32 0x39c01886508413 0x82e08787fc8063 0x157c16980e30eb1) (w 0x83e1c28206841b 0xd12109c1bb1489 0x3fc32442198b06 0x87e052865081ff)) (q (w 0x1bc0c980b10eb1 0x291c530419380d2 0x5f45ec42258c3e 0x8ae11289208453) (w 0x38444f806b0fbd 0x1944059822b01ce 0xbec11287fd0452 0x1ae0b887bf05ee))) (q (q (w 0x8a45ec80e70ca1 0x22f41c385170ffa 0xbec03588bf0146 0x5c43df848905ee) (w 0x23e033808e80d7 0x151c45b816b0acd 0x98c0d640a38a8a 0x174449a40e185e6)) (q (w 0x7742a941ad86ae 0x16c455386090b62 0x36a114c609064a 0x8ae19c848d0306) (w 0x92c51885af04b9 0x6f4437422d8a8e 0x1bac470824a845f 0x1a403787588463)))) (q (q (q (w 0x1be0b2864280d3 0x5960d48067008d 0x22aa037c34700dd 0x4ac1f4423382e2) (w 0x8d64ea85728257 0x100a121c1bd0f91 0x18ea122c4c70c66 0xa7404986f70b56)) (q (w 0xb60d7802c8127 0x392021c0510085 0x133449288ed127a 0xbc4131804681cb) (w 0x201c0bd87c8835f 0x63c0bd878a8497 0x97e0b482e284bb 0x6d41cb8167126d))) (q (q (w 0x9cc206844c84d3 0x29e03f80a7085a 0x1f02119c2330f7d 0x15a137c7c70796) (w 0x3cc03440578766 0xa5444d40f3825a 0x15213dc5dd0bb6 0x203c415405587a2)) (q (w 0xc5c369427d8676 0x19c036875884ff 0x1d64040808e80cf 0x11a005c1990016) (w 0x20614a805180a2 0x74c3ea81750fe5 0x6660878804811f 0x143c0e9c10f0f55))))) (q (q (q (q (w 0xa2608181d2850b 0x43c3fc428b8a1e 0x74a148c50f051f 0xd412f878702fe) (w 0x43c3e5417f8f6a 0x52e286814a83a7 0x1592157c2f70511 0xe8c18d83110296)) (q (w 0xabc28780a90302 0x122424b84cb0982 0xabe22082f70396 0xabc158c3590511) (w 0x40c3e342af85ee 0xabe17b82af0567 0x143421a85cf0745 0x52c1bc8336856b))) (q (q (w 0x52e22084d30a1a 0x52c282862517a5 0xa44229414b8882 0x21fc451814b0812) (w 0x3f43fc414b8882 0xaee0c881810f76 0x229c09f862d0295 0x52e15782bb15f6)) (q (w 0x28da086c10d09f9 0x4341e482bb82d6 0xf0429942bd8a52 0xaf410642cd8882) (w 0x1d9c36f849f0ce2 0x3c25f814b08c2 0x28dc2c188a68297 0x52e157814b0af6)))) (q (q (q (w 0xdc404784df0f95 0x3f43e5408f81fa 0x1714220808f0a1e 0x1ea2047c4cf0fce) (w 0xd7c267808f05ee 0x1d62047c2f70296 0x19c407480cd0202 0x23c230849f16de)) (q (w 0x1cea047c4bf0296 0x1852066c3710a52 0x198c45080fd82d6 0x228c294837101f2) (w 0x33426688a710fe 0x143c2ea40cd811e 0x33446884410302 0x3ec3e44101811e))) (q (q (w 0x334080880705ee 0xefa047c2f5011e 0x110424c40cd8a4a 0x3a2080c587054a) (w 0x118424f8b6f0ce2 0x2a5421b841281d3 0x167a0a5c5c514aa 0xbdc3d587c106b2)) (q (w 0x43c18f86d7028e 0xabe1298484841b 0x128c17a820d083a 0x23e081808f083a) (w 0x1efa106c2f90f75 0x133443e41db83b6 0x95a15ec86f10e6 0xadc1d186270812)))))) (q (q (q (q (q (w 0x1104475817b08a6 0x152c066839d0fe6 0x33643d85c50a02 0x95e1e484f509f9) (w 0x1d9c43987b5019a 0x12fc23086710dbe 0x127c5f0800f093e 0xba066c62d011e)) (q (w 0xf4402c8727124a 0xb344d28533079a 0x6ca017c5830882 0x114c15b862706ba) (w 0x17140bd88eb0746 0x5e455a40598a1e 0x152c02c8ad682f3 0x11041ce84cb0c5a))) (q (q (w 0x2b5a0d9c87310f6 0x5ec01742cd82a6 0x21d416687f30a1e 0x21ec26581b313ba) (w 0x21cc43788770f6a 0x192c33c871a8367 0xe0a136c26d06ca 0xbe407e42cd86ca)) (q (w 0x23c06681b30cba 0x66c47587f8859f 0xd0c325834d0c3a 0x1b8c22942d1801e) (w 0xa3c16dc50f11d6 0x110416887db030a 0x15ec25f88a715f6 0x2d0a168c65d0c2a)))) (q (q (q (w 0x193c3d285a30462 0x23141d98343016a 0x50a118c00f0fce 0x1744d241438b8a) (w 0xe441a9814285bf 0x18742d182cd04ca 0x192c32784410bf6 0x197430a857b0686)) (q (w 0x5ec16d42e1801e 0xb843e584410b8a 0x15ec25f810f0462 0xb44267865d0c2a) (w 0x23c06681b3059e 0x19741a1826c8463 0xecc471426d801e 0x151c2be88cb0eca))) (q (q (w 0x18a42d1826d0f82 0x1ea41a1864b0c9e 0x1f1c2e2860f099e 0x197425f82310f76) (w 0x3c04780cd0366 0x2e1c50c81f68463 0x2d4327879d0b46 0xecc2bd865d0686)) (q (w 0x9b6007816b116e 0xf140b280370eb1 0x4242de826b00ce 0x6fc16682b9049e) (w 0xd342fd862904e2 0x18540b5864b0c9e 0x3c076810f0cba 0x7dc0ec82d4806f))))) (q (q (q (q (w 0x1d2403385a3008e 0xe5c17981bf0582 0x59c0c183650212 0x9b401b830f043a) (w 0x22f43ec87bf021e 0x197430a889f0c1e 0x6cc11881db001e 0xde04784bf019a)) (q (w 0x336047873b0579 0x3a45b7811101a1 0x63c16f40ed897e 0x3e43e041658f4a) (w 0x234426688a68367 0x2d7426687f883ef 0x25ac3dd42318a1e 0x1640878806849f))) (q (q (w 0x9ae2a584410b06 0xba136c10f0495 0x79a017c8c7042e 0xba0f3c4f30386) (w 0x22a4265826b04da 0xbe2448497049e 0x1104135c8eb051d 0x7dc017861f099a)) (q (w 0x43c118402f849e 0x25c1f2402f805e 0x10dc1e684270556 0x52c336894b0d7a) (w 0x1dfc4d187810b8a 0x54204bc5831516 0x1fc033814d015a 0x97c2dc8187014e)))) (q (q (q (w 0x29e00781b102d2 0x1e74222829b1529 0x22f413a833f014e 0xf440ac40ad801e) (w 0x171c2b88573053a 0xb742d181d90146 0x25c161831707ee 0x22e425f8583015a)) (q (w 0x131c30785c5110e 0x19ec26d87df09ae 0x1abc3bf87430f0a 0x187c545877d11da) (w 0x2c1c0e14097917a 0x2c8c18b82450147 0x22dc278857d0392 0x1d0c3ab86af012e))) (q (q (w 0x1df43bf878111da 0x171444388b91516 0x8d204bc61f117a 0xed449287430402) (w 0x7843be877f0002 0xc5c1ad82dd0ca6 0x252c35086a90586 0x187c307829d0a36)) (q (w 0x82a000c4d7098e 0xd6c27540ad8a32 0x146c30f894b0002 0x472000c4d7098e) (w 0x17740aa82950086 0x23ec3ab818d126a 0x1dac3b985b30d16 0x187c2d686af0eee)))))))) (q (q (q (q (q (q (w 0x111414d85de8087 0x29c3c0879d0eae 0x9d41ae833f0ca6 0x2b428d80430002) (w 0x12242a5816b0b06 0x171444388b9097e 0x135c263861f117a 0x600784db0fbe)) (q (w 0x15c05682030a35 0x169444388b90912 0x151c2be861f0452 0x131c04b8001116e) (w 0x1f6445e82f909ae 0xbc3df889f090a 0x23c01b80cd01da 0x8e01183bc8003))) (q (q (w 0x189c2d4827903cd 0xadc1d187250e5a 0x17142998bd308a6 0x2474111402f8afa) (w 0x1b409c4037886a 0x3c0cd865700f6 0x63403681c08087 0xed416c406d801e)) (q (w 0x1f2c26d87f880f7 0x22ec0b185b8812f 0x2a9400040a7801e 0x33629482ae815b) (w 0x128c0a340ed8002 0x2c1c1d286648273 0x1adc10a88e30e82 0x27742a385a500ae)))) (q (q (q (w 0x21dc1ce813910ea 0x182443d85c510d6 0x21bc26b84c70c3e 0x52e00784bf0ece) (w 0x2c8c52a83f70145 0x21d42be85a50392 0x23b43a186af028e 0x1404545877d0efe)) (q (w 0x1714076861f0296 0x23c056887710f6 0x402d80010946 0x143c01740018206) (w 0x187c2878b8a811f 0x1acc03c81448147 0x143434a843b0886 0x12743bb89b70a0a))) (q (q (w 0xc9c30483c70c3e 0x11641d780f480f3 0x23b423984710c6a 0x143407a40ad924a) (w 0x2dd429a8a990802 0x23b439884710c6a 0x187c343868b124a 0x171c1e882c881db)) (q (w 0x3d64bb87050ae2 0x1ee1da830d00f5 0x11cc31a85ef0119 0x1a1c342892511da) (w 0x1a2c2b0861f0c12 0x4741ed8570811b 0x11cc23881550bde 0x23ec38286531512))))) (q (q (q (q (w 0x17143b5877112ee 0x1fc0c38272828b 0x1d0c2e6847280ff 0x2a2c3be877f124a) (w 0x53600783628297 0xcca0a8c00f111d 0x3c2464155801e 0x61e007833e82b3)) (q (w 0x8720e0c00f0e89 0x3c19a41c9801e 0x806007826483cf 0x16e2101c00f1195) (w 0x3c1b54215801e 0x7e600781f8843b 0x2d2114c00f0699 0x3c23240b5801e))) (q (q (w 0x8d600782628463 0x36a122c00f0ecd 0x3c01540db801e 0x98e00782688057) (w 0x6ba0f9c00f03e5 0x3c11541af801e 0x3e00780e08457 0x11dc12d802100f1)) (q (w 0x5341c940218b42 0x88c48d852a80f3 0x1744236894a81c3 0xc4415a85eb0e4e) (w 0x29c429785f90636 0x143c0548359025e 0x252a054c60f0302 0x2494476827f0276)))) (q (q (q (w 0x7f4040414d8c1e 0x2c8c52185df03b2 0x1bbc3ab85c501aa 0x22c380870712ee) (w 0x23a040c4410766 0x22843fc817b0882 0xcaa111c7bb114e 0x23140bd85c50a1e)) (q (w 0x12da12dc7c10ffe 0x16d431284590266 0x16bc2a8852d0876 0x25dc37787390e4e) (w 0x1c1c492870503ba 0x3541d9850f0e02 0x20140bd80770a8e 0x2043e388950fce))) (q (q (w 0xa9c111860f04b6 0x5a4033804684cb 0x20d40fe879d03b2 0x1ce40848b23170e) (w 0x1c0438389770dde 0x1dc1d985c50a8e 0x227c45e87df116e 0x128c24f82650f7e)) (q (w 0x18542bd80fd0c5a 0x43c24484970cba 0x1434282895a84cb 0xcac1d983af0e56) (w 0x17142df853504d3 0x1f542208a270c1e 0x1ed4437839d10f6 0xa9c132886b065e)))))) (q (q (q (q (q (w 0x996316849f0912 0x5440cd816300f1 0x546451822280f3 0x58e3078a6d04b5) (w 0x30423c80b504b9 0x66e22083b30c1e 0x66c3d5817f011d 0x122424b80790882)) (q (w 0x143c0bd832a82ff 0x46449285ba8337 0xecc05a808b0a1e 0x5fc3e387ef100a) (w 0x15ec03c815102c6 0xd0c32e80fd0c2a 0x66c56b4079893e 0x546060860f0b8a))) (q (q (w 0x177c35f8a490555 0x25dc3ab8b691646 0x54443d417f8b4e 0x127c03c87b510de) (w 0x2d43ce407984ca 0x11c438386ef170e 0x160c07e88b70766 0x227c45e89090182)) (q (w 0x127c03c87bf10e6 0x31a03cc2650946 0x11cc2f784590b06 0x1cac49289770eae) (w 0x14d41d787270e4a 0x183c220839f08f2 0x11040cf828e818f 0x54624f8001114e)))) (q (q (q (w 0x3040c88bed018d 0xa22063c4410c1e 0x31c054c7c30152 0x1b5c3168441073e) (w 0x128c20e800102a2 0x9aa03cc00100f2 0x229c45484410c3e 0x53420a40c78f76)) (q (w 0x1d5c09b85950872 0xecc1d7897711f6 0x1c94395850d0a0a 0xcac23c8beb0e4e) (w 0x1714220860f13be 0x199c23b414d8b06 0x2da42d686a303c2 0x172c0898ba702d2))) (q (q (w 0x1fa43e587890102 0x289c0c2818f0fc6 0x66c03d814d02da 0x11042c185c50c1e) (w 0x7643828a2a82a3 0x11dc2d1877102d6 0xc9c5d383c70f82 0x5443d487c90102)) (q (w 0x4220839f0b06 0xc9c01040818c1e 0x23243f388d1030a 0xa9c04087c7112a) (w 0x86000849f018e 0x5a412f807f0429 0x1fcc0b1878b00ff 0x78423b830f021e))))) (q (q (q (q (w 0x168c2d68b690d46 0x172c0898ba70b26 0x1ec0c7826d002a 0x17142c1814d0336) (w 0x1ee220860f0182 0x1ec3e482850b95 0x127c0638441073e 0xecc19280ac80f7)) (q (w 0x2bb423c89b70e4e 0x5ec0cc40818c1e 0xc5c192855a815b 0x143c5b2819b1706) (w 0x20421d810f100a 0x234430f80e1015a 0x1ec3e388950fde 0x4063860f0042))) (q (q (w 0x182401f4021893e 0x22a40c88441063e 0x3f43e0403f8f76 0xbdc3e187c901f2) (w 0x1b5c3318441073e 0x1e4251802106e2 0x1dc42f780f48043 0xc9c0928a850ed6)) (q (w 0x160c2e2860f0182 0x23ec1ae898080f7 0x18c428987010826 0x14c11040818296) (w 0x146404040ad87a2 0x9fc31c80ad0296 0x187c08787fd028a 0x30445c8887011a)))) (q (q (q (w 0x2062c1860f174e 0x183c31c81450415 0x160c060808d0c3e 0x5dc03f879c811b) (w 0x168c040810f0ffa 0x22dc2c1860f174e 0x1f7c17b8873002a 0x23418788b900f6)) (q (w 0x11cc1ec8a7880ff 0x1dfc492874308e2 0x97c1a989810efa 0xc3c03f84450f3a) (w 0x21cc03d87df011a 0x183c2e2858305ee 0x227c45e88bf0182 0x401087bf1172))) (q (q (w 0x8603c84a3093e 0x110429a826908f1 0x1ed432e84d880f3 0x183c2c3807905ea) (w 0x1714220839f041a 0x2d2c14b407f8c5a 0x1541ca80b906a6 0x2cbc47d89a30362)) (q (w 0x2fac3928729052a 0x17143e184410a6a 0x19741a184d90fca 0x1fc3f280a90f6a) (w 0xe7c24f820d0b0e 0x2ac2f90882 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429167669),(1,16913277052),(2,67707963172960929854849157),(3,14362550358),(4,4362502177),(5,296761951278108389826778061775202835111976),(6,16980295766),(7,8560140528398481260584),(8,5829729609383630061593),(9,117653516066869),(10,563012082607030357),(11,10671390806),(14,12101532525202183069701),(15,6653432572926306143540192748372038),(16,977399326840365096),(17,11953940565911115702309),(18,436896998315573313),(20,70126147137343280271925381),(21,123709353599129),(22,8302007697010741805108),(23,279806489139394933535931695136),(24,118211795263540),(25,8560320698774942154901),(26,106115691118616),(27,549492487162028064),(29,6778708053),(30,812177525656234229365937078311),(31,5111692152640228494487578577739829),(32,9961593105865477586959),(33,544757999706621171073201250344),(35,792724804889280552),(36,563012082606768176),(37,1630351),(38,1581209),(39,1777863),(40,792724804888494089),(42,5131986960686293595742777020686377),(43,15385147569556373020725),(44,2515298596737446724199836234801177),(45,1843241),(50,11945893927),(51,80274080735272),(52,84122438541352),(53,123151745474625),(54,567039409256488001334544474152),(55,139099831173160),(56,84122371432488),(57,9297843639466133823521),(58,1711473419906539573),(59,12544240884268098887705),(60,168799330090909022614922844763605887614996),(61,309519165886873303523910721561),(62,436896998315261972),(65,4612077876679644028959),(66,1139528367697166352),(67,117658012754017),(68,47522051017484428944849675546907615249),(69,1531279404817883156),(71,279806489139394925836665880607),(72,8781505959783715446919),(73,8032775075259019681438149892390972),(74,139103321686044),(75,7822131141764270759966),(76,549486988999696413),(77,12751790132),(78,12953264180),(79,959364588171845684),(80,62870636581019528467644549),(81,4612194978517768994847),(82,125905154768936),(83,9445602265481472090152),(85,116558232887380),(87,391859900852183065),(88,90170222338100),(90,140750441652369),(91,1044926384022028328),(95,138546787393623),(99,9298127403627932557396),(100,1720443782971269151),(101,436899747228983316),(102,15101255804),(103,86321663205428),(104,117108525670534),(105,117107988783156),(106,454914145603846164),(107,14020088513049668362285),(109,106114416164916),(110,309521886338924833163572387865),(111,117108257234996),(112,67076719607887),(114,126035128903314407644692500),(115,117107988668468),(116,8117535783460545953845),(118,3133424860853090836991716951588956696937234452),(119,8322211925),(120,1026939476591665204),(121,7969714103204348854312),(123,4612140935321771155488),(124,37783101304554912416809013),(126,17181745192),(127,1253508),(128,4169401061503622520864),(134,1008928926507573383),(137,37783212016546201333268557),(139,37783433323425292444385340),(140,9664471121),(143,4612194980716456935455),(144,34155881083312062117453853),(145,869278298483105813),(147,547233879785268492816664821893),(148,4612194978517769445408),(149,2292174755704676234238833057022001),(151,549492487027695647),(152,11990861078954968186946),(154,3936251689163348928223659826274193828217208864),(155,1720571877216624687),(156,125909182636072),(157,14021056788619625930829),(158,8265096195010676318292),(160,508962289538809894),(161,4501514520123631337534),(163,15369699368),(164,37783101250491923195748369),(166,279803768724205348703013437460),(167,16912449560),(170,103915527053364),(171,1008925070498463784),(172,106115557081140),(175,1531274456680013844),(178,356560585074498396965696995353),(179,106114751782952),(180,106114751537192),(181,15638241320),(184,123155570753623),(188,52896408282395678191190056),(190,90718635196456),(191,21344677667514912814143971546856106025540386010323889808539664),(193,11745419304),(195,106115557081245),(196,227056735232087),(198,125905155432488),(201,1049422835011190824),(204,14429323294),(207,4169401060405117722655),(208,227056533905495),(209,85768417239068),(211,12987070839973862416409),(212,11208286248),(214,210015110045743),(215,860291443683557416),(217,4624765761187624916816253940047896),(219,95668719894569),(221,15638233129),(222,16980385985),(224,9445746381770133438623),(225,32039153918680209994088487),(227,210013230948383),(228,139101174472878),(229,548888),(230,454914145738465321),(231,623991905946860888497117528197),(232,126035128849273411945013301),(233,118207969214492),(234,7896062231049772498996),(235,125906698272808),(237,1008889885857587241),(239,59156568563266547544185103954687098884),(240,10773348923201055662084),(241,125354191388702),(242,14020088513048594620445),(243,139100905914420),(244,117112149581956),(245,1008892088639037473),(246,972894628239057032),(247,12013584516),(248,1031430429486719028),(249,999917329071710357),(250,125905155432500),(251,1135023661846896733),(252,1153060605781074065),(253,959350842195345448),(256,9445872497403912134830),(257,9445602263833949479057),(258,4612194980716322660381),(259,972894627769122868),(260,14429601924),(261,123159731503134),(263,1031443076219084852),(265,125358621007913),(267,1135032458745126981),(268,563012080526409766),(269,12101532540046731223110),(270,12819202207),(271,125904013918248),(274,68725315739679),(275,1616860993286873153),(276,9445872497404247769248),(277,106115556081704),(278,32705069114395362032969415778048509946471027081282),(279,1139534415010627648),(280,125907034955828),(281,123159664394264),(282,12819341489),(283,15053034108739421585474),(284,279807093786790191037382402110),(285,32038895686787773401235486),(286,3837359667078278709280),(287,563012082606850113),(288,391859901187727385),(289,1013416029232005144),(290,122060556394709),(291,4612122917624860950560),(292,508954591010955281),(293,9297870665461944557601),(294,15385147569556373020724),(295,9298113859840010592280),(296,1135023664799686749),(297,16980386007),(298,196820165476439),(299,564568365988248063696910188608),(300,32519705020853701596584455240803633361169597022254),(303,7121298999745717608488),(304,115465624614849586819563603),(305,9445746381771072839720),(307,9298167940976609992911),(311,564565947841177162893889282072),(315,287236244847663530706519433236),(317,7464322918785112699623181562773608),(318,8449478066807713439796),(321,1612345845901418543),(324,14428651544),(325,118204010323992),(327,118211727753246),(328,968390474627539028),(334,119688268305299409180672066),(337,105563317731381),(339,954848893110493205),(344,118201862578200),(345,14429323288),(346,53331616055328),(349,125908511531048),(351,1044961021926613044),(355,1466420),(357,12013690932),(361,1139529467276009619),(370,1603350194404761668),(371,103366039601204),(372,97867541938228),(373,103365100077108),(375,118207701614616),(384,9335061425275536941208),(387,1860048775490813990),(388,14056873898312282120217),(394,15089999660526313381934),(405,287235338153339365326766473236),(407,977386678698819648),(412,106115557072948),(413,106115556941876),(414,139101174472756),(421,4612194980716322463769),(431,14227767320),(436,16913186940),(442,4501514512425909108806),(445,139103321325652),(448,563012082338553941),(450,125904350126132),(451,7584071767),(462,12885762112),(463,7583957059),(466,14056941462203841421393),(468,563012082607071317),(475,12101532542244747419653),(477,12544240884268098854917),(483,1711436584387518493),(484,125358017388676),(485,65289926922153753148399701),(500,15053020595190753755202),(504,210014103412795),(505,32039670540121858879578116),(507,1711436585125765173),(508,2924897),(510,2535588431865492539136797061906464),(514,14020088513050675093573),(519,1032479775533247790653549084724),(521,309519165997544756919495245870),(527,436899197472735261),(530,125358688600148),(532,1860048775490879550),(533,62128246095880),(535,125904349741108),(551,30528955996469639669587993),(552,15034097808),(553,279807698323500492044639010848),(559,22951944211),(565,563003285909807135),(567,990910679572783251),(568,1531274456545656852),(570,702645111263600673),(578,16912449632),(583,1585335794821341216),(586,1819512527936544812),(587,876630),(590,4612122919271846379549),(592,990910129816936500),(604,1008928926910234782),(605,10268573726),(606,121510330744989),(610,139103053717710),(624,7584096343),(626,7895909093815544946774),(627,972894631594459205),(631,1135030266232430748),(641,12544308435513730375700),(643,4612194978517433884692),(655,8412431456273702166628),(659,12617556020),(668,1477242806023618628),(669,77681785940487368946647176),(672,83569326497816),(673,105559626539072),(682,37782510954696409709248544),(683,119302783664152),(684,37783433354946641343520793),(686,14429503620),(687,1139528917520195732),(688,15938549880221713530900),(689,139102516387892),(699,812186592599971418775486529540),(709,37782400143611083771740192),(718,1958094),(719,563012082606784572),(729,1761412),(731,37480722248663321169739820),(735,35062427820024499074736153),(736,29319919527918515213860884),(739,196820165476431),(741,4612194978517903704144),(747,115465993126336620609208367),(755,4612122919273859915805),(761,1787965337627672585),(767,103366039478324),(781,17181745377),(789,13134604260167631282212),(799,14020088505352482988085),(801,12617809972),(802,139098758094900),(806,16980386005),(808,11007066164),(810,4317033562539668766752),(820,1585320401322631193),(821,117110941655092),(823,1842008532686258180),(824,990910679573217413),(826,35062427851553545898213396),(830,1711436585461653596),(831,3318025),(832,3579091739247999762464),(833,3350799),(837,3547417),(840,17281951861533844799669548812526157849),(841,9445602248436692688997),(844,35062427860559644097486873),(845,3547423),(846,3350817),(848,3252517),(850,3350821),(852,3252519),(853,122060220833998),(854,4095582550115855319084),(855,14020088513050473570349),(857,14352044320389790793794),(859,4280153591238915293232),(860,1819512527466643500),(861,1842030525603495980),(864,3350833),(867,14020088513050138124341),(868,119304528494616),(869,14228332628),(870,1008889885857685545),(871,436896997979987999),(872,3252537),(874,125358553669749),(875,83570400436277),(876,114852565098911131977089069),(879,120960709206212),(880,436884901539864605),(883,454915245585653845),(887,3481929),(888,1008911876090142745),(889,14942340130748496445506),(891,14610298737421724516418),(892,126035018123768025208995866),(893,563012081667448863),(894,959372834509135924),(897,980554900497293909559236362269),(898,3449173),(900,117658348167263),(902,34155622684767196247621664),(904,115154464471885767787716649),(906,3449189),(912,1031422181135917108),(918,3514721),(924,3481957),(939,3481969),(940,9798992004),(941,37783101282034714920910880),(942,139101174136884),(951,3969690555134157295794631275832246199942234148),(956,4169419075902467743775),(966,13134824938198975479909),(967,139101174267956),(969,12617678900),(971,1031422181739896884),(982,83572547723273),(984,196819964174423),(987,37783101282034714921107488),(988,14020088513050473963580),(994,227056735207511),(998,869283249305419806),(1019,37783433390982036237852701),(1028,855781792514031703),(1030,8265010621120264962076),(1031,86321663098932),(1032,105559559241769),(1034,9445872513898264404125),(1035,9445872513899271258316),(1040,1139528367697231896),(1042,1612349146718290007),(1045,8449455543861774262324),(1046,227055460081726),(1047,196820165501015),(1049,227056735289431),(1051,103364630306868),(1052,22951944274),(1053,139098758209588),(1054,117110606028852),(1055,1031441424602669108),(1056,563010433540956247),(1058,1477237858623922246),(1060,83569393983512),(1065,4612077878328240283677),(1066,1585320401322631197),(1131,210015110283326),(1136,3416421),(1137,2353039321721917269672125079879748),(1138,1540284404713701407),(1139,12544348966810663755796),(1140,3383639),(1141,4501514514074706370585),(1142,3416445),(1143,3121505),(1148,4612068869480053448724),(1149,3383679),(1151,37783211921961261162004511),(1157,141295566454848),(1159,508945244021202952),(1162,563012082606768166),(1164,3579091736498750930976),(1167,37782141889192951520952351),(1170,3416405),(1172,1049444273005002792),(1173,29319919527919614859722784),(1174,116558500888640),(1176,210015110414430),(1180,963857191877648518),(1184,7584014367),(1185,954868679756390425),(1189,262470492037476332793191841836),(1196,17181630677),(1200,2924885),(1201,12544222866020157857817),(1204,3514709),(1211,3383655),(1213,563012082606784560),(1216,210015110438974),(1224,1711436585662906428),(1233,3449161),(1234,31435650401713008196976648),(1235,31435650401713008331194376),(1242,309521886338924840862301519904),(1243,309521886338924839761984585760),(1245,111225344864159681416372293),(1249,4501442454832206561312),(1255,3514711),(1262,1026926273861558336),(1263,1585329197751697440),(1265,114852565098911132782436397),(1266,3514697),(1288,34155881083315910609518624),(1295,16980443329),(1299,864776896871931929),(1302,9445746381771073093791),(1307,15571017941),(1309,15200680120022244499481),(1314,15571001497),(1331,4612122919274463871008),(1342,954848893111279748),(1343,17181712599),(1347,4612068869479717904404),(1350,1585320401255530525),(1360,954842291477291049),(1362,15101255873),(1371,13577312605488242237457),(1379,4280036485002139566100),(1380,1720443784515035223),(1381,4612208483818623180820),(1387,118210385412126),(1390,3481959),(1396,9298185897643912855619),(1402,1711436585461653564),(1405,14227988564),(1406,14362214471),(1420,1873557925105778726),(1425,1612349146718314534),(1432,10268573782),(1433,108209708009454543634235398),(1452,8412688192243149996164),(1454,1134993975838253151),(1458,37783211944482007742152735),(1461,14610298741271156064322),(1463,120960709206164),(1476,4501501003276764282912),(1479,13134644787616005505101),(1484,139102651064513),(1486,17181630617),(1491,37783212016548400826384464),(1495,16980385945),(1497,12987016787982039588881),(1499,138554036191424),(1503,1720437186572591135),(1507,4058752124459726594118),(1509,15101239489),(1513,4501514514075646296096),(1516,123155973701728),(1519,1585329197751713884),(1520,16980312257),(1525,279807698175895011507852148768),(1529,1855540226450571272),(1534,62128246136870),(1539,17181614233),(1551,4612181467719021535264),(1561,55531646148646),(1580,8264843990133075779605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f24220828b0b95 0x15617c805500ff 0x76c02a82f90f8d 0x8600080210946) (w 0x1563db82d70eb5 0xecc238896105c9 0x2d6403380a08103 0x1aac08382670096)) (q (w 0x2f84122849b03e6 0x12e0b48461028e 0x2363f180f90fc1 0x2863cf87a101f1) (w 0x28402585010b95 0x11040a38529011a 0x12f4237800a811b 0x5a402585250a46))) (q (q (w 0x14a403987e90017 0x232025c16d17c2 0x2f84025860915d2 0x3e2025c441028e) (w 0x92c3ff88010fea 0x5ec0c2818f0096 0x201a025c14717c2 0x1aaa039c8c7011e)) (q (w 0x23607484ef0972 0x1cc02a80a30ffd 0x11040258497021e 0x12e0a38be10912) (w 0x34408c84e702c9 0xc3c1a9811104be 0x2342878b6514ce 0x1184294810f100a)))) (q (q (q (w 0x23443048a370af6 0x1e9202acbe10096 0x63c40287e70016 0x1540b6817b030a) (w 0x2f8406385290096 0x12e060814c8017 0x43c12583cb0ffd 0x1104574804b02f6)) (q (w 0x19a40cc404b8c1e 0x15fc0e880558e4e 0x2c02588d1118a 0x840a38be10002) (w 0x1f1c0d987c88017 0x51c00581cb0f86 0x11fa005c02117c2 0x13e40f980e304ae))) (q (q (w 0x21d40478ad68097 0x157a039c44105ee 0x1cc0c88a270096 0x122424b84610a52) (w 0x2c01081471286 0x1c040bf87068097 0x22c2e088e303ba 0x27740c7854701aa)) (q (w 0xe7c17b814d10ea 0x183c2c184410b8a 0x12c0a380738182 0x840058489092e) (w 0xbdc43d404b8002 0x12e005804b0117 0x21d2046c16b0c25 0xfa050c87d01f2))))) (q (q (q (q (w 0x125c1cf80a112b2 0x125c03984890882 0xa8c29486630912 0x40258663011a) (w 0xfe00585290042 0xa22025c3f10385 0x110400587b5033e 0x2e000803f0f8e)) (q (w 0xbe417a8be10f69 0x2c17c87c700fe 0x1bc2005c0210002 0x94c3df8be104a6) (w 0x2e9a01fc0210016 0x169433e85c5074a 0x1fe2c1887500e7 0x160c5528073116d))) (q (q (w 0x23417b807e811b 0x2362428609028e 0x23ec3d583591301 0xc7c4c8876b021e) (w 0x2343df8aa50f6a 0x22a046c4850c12 0x2343e388bd154a 0xfc00580210002)) (q (w 0x6d405382628003 0x150417c80008043 0x608180010016 0x72005c0e50e4d) (w 0x96200ec1e10046 0x1e043dc83f70bae 0x2b743b587330ea2 0x151c41984b10a2a)))) (q (q (q (w 0x187c3048387105e 0x14541ba40238b4a 0x26ec29c403f87a6 0x1d1c4bb89e50ea2) (w 0x10f40a1408b887a 0x187c4a5823b0826 0x1ab419286d8811b 0x182430f8ac9038e)) (q (w 0x59c1c482008143 0x23bc5ef40a7871a 0x722054c4d5078e 0x2b61c9839702ce) (w 0x2e61e78587134d 0x24aa02fc05f0886 0x31e0c584d50bce 0x222068c31f10a5))) (q (q (w 0x1e1426e829f0d36 0x32428b88ff123e 0x2fc45a408986b2 0xc9c26a89b6817f) (w 0x14245e940c98c12 0x187c06487dd0fce 0x3560008119017e 0x1e6c3d284e10f39)) (q (w 0x17ec1f5881681d3 0x60c14982f30b3a 0x29c1c881c902ba 0x170c0d040a786ce) (w 0x1c94027815d0862 0x29c25f84c50a6a 0x13e32e816d01fa 0x13c3d685090171)))))) (q (q (q (q (q (w 0x4640b68001001a 0x10aa027c16d01aa 0x22f4455805d088a 0x6fc257804f0466) (w 0x40748451038a 0x1f72027c1bf02c2 0x68a053c8b30152 0x2312053c0a7093a)) (q (w 0x3f402986a91666 0x1c9417c811d0e06 0x1c4c474868b15ba 0x232440288e50e2e) (w 0x2ec27083cf112a 0x18542bd884900a7 0x5b40d2865d0e12 0x2122054c001001a))) (q (q (w 0x2a405cc54305ee 0x4006804f0346 0x35603588728153 0xe1c28b87fd034a) (w 0x3405488bd01eb 0x29a054c04f0002 0x110406440a78002 0x32630f88b30fba)) (q (w 0x405f80a70a12 0x2a6054816d014f 0x2a445e80f51155 0x2f84027c001009e) (w 0x2a6000800d0172 0x340548be101a9 0x22d2027c04f0002 0x1745f940a98192)))) (q (q (q (w 0x6940748833088a 0x1ff406a83cf0b06 0x22f445583870a2e 0x402780a70466) (w 0x13840b8404f82da 0x12ec0278001000e 0x68c02685430dc2 0x4027800702e2)) (q (w 0xd9c17c80ac809f 0x4270800c80bb 0x2b402f80e88173 0x15ec029836703f2) (w 0xbdc43d865d0c2a 0x3428480b90f8e 0x61442440538002 0x68c027805300bf))) (q (q (w 0x172029c001001a 0x145c3fe80d50cba 0x3411988bd070e 0x13e02780530002) (w 0x1f743de81850151 0x17c02780a680a7 0x13c00080530346 0xb142f9811c80a7)) (q (w 0xbe4372801d05ba 0x8dc35986f70d4a 0x18dc3578af509ba 0x1a1436186e90c72) (w 0x160c05d88330ed6 0x144430f8609079e 0xc9c05783870a2a 0x2f6200ec8b9110e))))) (q (q (q (q (w 0x46c37285770032 0x18e457a84dd0d66 0x74419876b0dd2 0x144428a80af0ffa) (w 0x1824193861f0a2e 0x12142c18387079e 0x221c45c88ab0fbe 0x13c0298233117a)) (q (w 0x404340198002 0x1342a186e10976 0x1c0d18001000e 0x6400381710002) (w 0x301c36540198002 0x1f040268874803b 0x14e49687ba809f 0x2f2c44e84db00f5))) (q (q (w 0x22bc00688b510e2 0x8ba02ec0011166 0x14a407784850c9a 0x3f4057842480bf) (w 0xc9c00086611796 0x24a4011807e80f7 0x18242538619028e 0x21ba03fc87710d6)) (q (w 0x1ec1ce807f015e 0x16c02e805f064e 0x2f2c56588a680f7 0x17c304807b10f6) (w 0x17600c80bb00ba 0x1f1a02fc0070f79 0x21e43d807b809a 0xd7c102861b009d)))) (q (q (q (w 0x13433082431796 0x24a408f87f2814f 0x14a45d7848501f6 0x402f805b148a) (w 0x2ebc2428327010e 0xd7a054c5290f6a 0x121419380a910a6 0x21c05387b5175e)) (q (w 0x14a4000805d00be 0x1934212405d8032 0x2a632d80fd014f 0x2a2056c2f700b9) (w 0x14a424280ef00b6 0x7b2054c00100be 0x1e7c038c1b900e2 0x3ec3ff85170292))) (q (q (w 0x129c0a3823f0f82 0xa0420940b9879e 0x20942ba85c70c7e 0x188431189770eea) (w 0x26438089690bd2 0xd7c06284db0a06 0xc741e785830172 0x1824000805f0396)) (q (w 0x17400c80a900b6 0x3bc1bd4099815a 0x222054c529090a 0x1c440287a502e6) (w 0x1824464831d01f6 0x3444534071895a 0x1f1c054805b00e2 0x2b40e5805f0132))))))) (q (q (q (q (q (q (w 0x17600c800100ba 0x3f43f080230101 0x19843f187d70b06 0x2f2c3ed82a700b6) (w 0x1f7402681bd0fd2 0x25424240718002 0x20602e80190a52 0x129c0a3823f0fc1)) (q (w 0x1f5400087dd079e 0xec3f0408980e2 0xbdc3d484ad028e 0x43ee80890fb6) (w 0x6403887d50102 0x6402d805d0fce 0x17600688b48033 0x8a41c385170f99))) (q (q (w 0x1214485834309f2 0x21ca038c05d09c2 0x17403880818a86 0x22a2038c0010032) (w 0x13402e80ef0602 0x1c945d980848113 0x197428487c5016a 0x22a444f886f00a6)) (q (w 0x174077801900e2 0x46448c40718002 0x8a4101816d010b 0x18a4284865d0686) (w 0xf3c27c865d102a 0x22f443d88d1114e 0x174077801900e2 0x25617b80718002)))) (q (q (q (w 0x25411984e100b9 0x65c07940998002 0x12bc0a384248153 0x6ac08c86ce815b) (w 0x2a4034812d100a 0x1b2416982f501b2 0x234445380950f8e 0x640388099117a)) (q (w 0x1c6000805d01de 0x1c404ac64d0005 0xc17b822e8133 0x174077809900e2) (w 0x1b2c41040998002 0x1c40018099012a 0x1c6000805d01de 0x168c2b6818d002d))) (q (q (w 0x25625f847d174e 0x6341e18029039d 0x5ac04a801701c6 0x23ac45687fb028e) (w 0x18b400c80f90c3e 0x22bc44180710c12 0x22ac22080010b06 0x42c3ac40298002)) (q (w 0x49a04cc105012b 0x2ee0b4804300ce 0x262021c0430131 0x4c204cc1050176) (w 0x14e42ed801f080a 0x160c1e785c50c3e 0x1dac1c385150a22 0x3a422287510dd2))))) (q (q (q (q (w 0x145c3fe80991066 0x22e443983870b06 0x6400084e1110e 0x1c401484690c12) (w 0x7bc179401f85ee 0x1b40c381830122 0x170c1a988c504be 0x201449888d70142)) (q (w 0x5a402188ed0f06 0x46438789cf0362 0x225448c84910866 0x1a0426884bf048e) (w 0x1e92014c87b0a12 0x5ec0c788050132 0x2bf417b887b0052 0x445980710032))) (q (q (w 0x7e17c801f117a 0xa611984e100bd 0x212021c001003e 0x120403481e9000a) (w 0x142c1fe84bf08de 0x182405488050302 0x21c18f84690d92 0x643e380d900e2)) (q (w 0x8cc02f804315fa 0x21c17a8001003e 0x1c2002c01f0086 0xe74000887100fe) (w 0xbdc00fc0051796 0x10c05c805e8087 0x1c4000801f063e 0x2f2c438401f800a)))) (q (q (q (w 0x7c02d80048087 0x1fcc02687aa803f 0x1b65e5887a80d3 0x7c036802b0dad) (w 0x22b2002c019000a 0x22ac44e83a9028e 0x408a84af00e2 0x13840ab401f800a)) (q (w 0x140008115095e 0x15c3a0402b803e 0x171427087b1113e 0x14038801f0056) (w 0xa417c80010052 0x5ac5db401f8002 0xae002835e8053 0x21c1e780c10ce9))) (q (q (w 0x229c00088b30c12 0x1c431688bd03ee 0x9202bc01f000a 0x445988a715fa) (w 0x7c00288bd00ae 0x19840108018803f 0x2a844874025803e 0xf3c03080b50f32)) (q (w 0x14c43780250cc2 0x1400c8001113a 0x19840104025803e 0x6400088710043) (w 0xc5c0464057803e 0x26042f8828305ba 0x273c56e878304aa 0xed40f088390e26)))))) (q (q (q (q (q (w 0x1b0c56386a10d5e 0xfc419829d0ed6 0x115c304861f0046 0x21ac06083cf0b06) (w 0x1c02011c4c70042 0x3042c1815f1066 0x1fc43b802280ff 0x9402b80210df6)) (q (w 0x8e00c8071003e 0x12b40a3803b009d 0x9402b80210f6a 0x8e0118019003e) (w 0x8e011805b003d 0x4e01180010025 0xac012c2f70045 0xa642ec803c8057))) (q (q (w 0x1bcc24a821906fe 0xf62c180930d52 0x8dc34e819500ea 0x1b1c3578845156e) (w 0x1dac37487511322 0xfc28888330db6 0x160c1e783870106 0xdc42948609027e)) (q (w 0x187c22b81cb063e 0x4c012802b0b8a 0x64038801f0046 0x82009c01f00b6) (w 0x4c17b887b00b6 0x231200cc019003e 0x1f1c256803b028e 0x14453801900b6)))) (q (q (q (w 0x7c00980011166 0x1602d82328003 0x4e45a81bd10e1 0x176c2ee84370255) (w 0x4e00988aa8033 0x7e00084ab041d 0x16ca011c0310b65 0x96000878f03ea)) (q (w 0x7540f3828d001d 0x29416381d7043e 0x2fa015c00102d6 0x1214163883f0b66) (w 0x16cc00640578002 0xb1c41f87c709c2 0x15c326801f0f7e 0xafc01540718002))) (q (q (w 0x15c00f82bb02d6 0x4011402b8002 0x17432680808047 0xac03882fb0046) (w 0x149c0ea402b80ae 0x419e875d0462 0x8c00f802b00e3 0x10bc3de402b80ae)) (q (w 0xb2c04f40578002 0x1fe00086fc80eb 0xbba03ac00100e9 0x15c1638103107e) (w 0x11405b40838002 0x20fc10440458352 0x416387dd0212 0x2360228758810b))))) (q (q (q (q (w 0x6141e785090d01 0x1d4046409189aa 0x4163883f014a 0x1384043407582d6) (w 0x1b603688bc811b 0x2f641c385170ff9 0x20c42482328127 0x16cc02d801f05f6)) (q (w 0x403a82c7107e 0x26404680828133 0x135405187fa8107 0x2144598017030a) (w 0x16cc01588710cd6 0x20c04c82c7107e 0x2443f340858002 0xac43d866b011b))) (q (q (w 0x404180850132 0x61426a85548123 0x41418781a30e12 0x26c0ea87591056) (w 0x2442a1866b0462 0x7c0158083010a 0x264163883f0b66 0x24c45e401f8002)) (q (w 0x16c2d9801f1156 0x41638075107e 0x1ef404e8870803f 0xca4072402b8002) (w 0x614267868701da 0x195419540758c0e 0x3bc02e40838b8a 0x277c09a89b6810b)))) (q (q (q (w 0x2f400540918882 0x181c51387d513be 0x4174400b899a 0x26600082e68127) (w 0xbaa04ec0010671 0x4069409f8002 0x2a600080e68143 0xb1a05ac00105f9)) (q (w 0x419e40b78002 0x2ee00086428173 0x55205fc0010c89 0x432840c18002) (w 0x3260008526818b 0x79a068c00102b1 0x439040d38002 0x366000875c81ab))) (q (q (w 0x3c2071c0010f25 0x404d40e58002 0x39e00085fe8137 0x1282074c0010f2d) (w 0x41c240ed8002 0x3ce000880c81e3 0x20ea07ac001106d 0x42b140f98002)) (q (w 0x41e000883c81fb 0x77a08ac0010461 0x406d41198002 0x46e000866a81b7) (w 0x103a067c001019d 0x40f8411f8002 0x37e00080de824b 0x203a093c0010675)))))))) (q (q (q (q (q (q (q (w 0x4126412d8002 0x29600080a48263 0x5f2008c0010021 0x400441358002) (w 0x4fe00082068013 0x64a058c0010161 0x40eb41438002 0x51e000821e828b)) (q (w 0x1ba016c0010059 0x4115406f8002 0xc600080308293 0x9f20a5c00103f5) (w 0x4cc37c40018002 0x189428984c908b2 0x536552886e8267 0x1714214804b060d))) (q (q (w 0x7c453404b91f6 0x3bc159805682a3 0x178c34c415582a2 0x445ae8359025e) (w 0x22fc3f48251021e 0x3c0c180d30182 0x2dc00f813902d6 0x5440aa8145014a)) (q (w 0x1d62008c151010a 0x2c605280f10162 0x4431683710051 0x33c3ac40298272) (w 0x33e0a380b701d2 0x4b422b88f90fcd 0xa40b580451166 0x2cc052801102a2)))) (q (q (q (w 0x52443d4011828e 0x198a008c1450022 0x1854007818301a6 0x9c0d7402982d6) (w 0x239c2f581e4804f 0xa2097c92511da 0xdc40a280a5016e 0xbcc05581ae8053)) (q (w 0x29405b801f0306 0xa20a8c147028a 0x54406940298272 0x104c00c4151828a) (w 0x14441ab83550116 0x8642bc87510a2a 0xe1c0fe85450b8a 0xcc2c183cf1066))) (q (q (w 0x544454816b001e 0x7c451887f113a 0x51c0a280a5016e 0x21200cc0290022) (w 0x2c620a8c0190052 0x1f742e2812f0b06 0x7f4019854517fa 0x5ac022800f019e)) (q (w 0x7c014801902a2 0x2cc0a280a5016e 0x16ca007c011028e 0x2dc0c182f3004e) (w 0x4e400588728033 0x21bc00c80d310fa 0x52405880cf0f6a 0x51c052801f0222))))) (q (q (q (q (w 0x3c0088145061e 0x60c05580468017 0x7c43780d102ce 0x3c0a38145014a) (w 0x1ed405787d48023 0x11443880b1019e 0x2c008816b0292 0x2940a2830f001e)) (q (w 0x2c17d835e8017 0x3c407f400f803e 0x2c17d87c70023 0x24080800a8033) (w 0x1efa00cc50f0032 0x2a008c0190022 0xbec144801105f6 0x46005805b0016))) (q (q (w 0x6618781d90175 0x9e059830f0131 0x4400582fb00ad 0x133401389b48053) (w 0x187c05b850900fa 0x9e077860701de 0x9c00580110009 0xbec0048029001e)) (q (w 0x43c44e40058016 0x1443d400f803e 0x9e08187b48023 0x101c02c4029800a) (w 0x5ec4d28c1f08a6 0x143c220802900c2 0x161c00f886f0a96 0x1400885c50016)))) (q (q (q (w 0x1400588711022 0x204002887115ae 0x46005805b000a 0x234408e80750fcd) (w 0x94030817b01d2 0x225445e81230b66 0x229c4598805010e 0x2c05b801f0a96)) (q (w 0xa6008804d000a 0x5ec12880a31151 0x14c3fc889f004a 0x4002801f113a) (w 0x4408a809b0052 0x5d460f814e8067 0x1ea42e280250a1e 0x1402b80690f7e))) (q (q (w 0x26c0148001009a 0x1160198011022a 0x2d7405982510105 0x9406a84850496) (w 0x2dc00f805d0b66 0x26c0148001009a 0x960198011022a 0x18b40bd825116c9)) (q (w 0x4743458560808f 0x1f7c0b784db00c2 0x35418780b3008e 0x2dc00f85b30192) (w 0x307a02bc6070016 0x22ac2e2870902f6 0x45404d800100ae 0x9401980450022)))))) (q (q (q (q (q (w 0xc3c04840578052 0x25c2d981850192 0x1fec3fa87fd0f96 0x114012860700ae) (w 0x7c01480010066 0x2dc17981b704ea 0x4408a809b0016 0x11ca000c00b00b6)) (q (w 0x25dc38285730bde 0x136c31c876b0ee2 0x187c18787dd0166 0x3542c285c50c0e) (w 0x21445980c901d2 0x4087800f002e 0x45417981fd0016 0x2e22000c0b70022))) (q (q (w 0x227c09e817b04a2 0x1402987f915f6 0x7c03883690c3e 0x13449c80e3024e) (w 0x45404d80010912 0x11c45e400f8022 0xc3c0028805010e 0x26c49c80e3024e)) (q (w 0xda40078607022a 0x1224008804d00e2 0x4a2012c01f0002 0x1efc3d4824f02ea) (w 0x38c093800500d2 0x9408a809b1272 0x44026807106d2 0x1600f80010912)))) (q (q (q (w 0x14057838101e5 0x1c41b4800f004a 0x13449c80e3061e 0x45404d80010912) (w 0x16005805b0022 0x229c45e81f70195 0x42448071003e 0x1d6406a80b3009a)) (q (w 0x45404d8005020a 0x32a007c0b70022 0x7c1af87bf049e 0x134000848900e2) (w 0x4143ac80d50166 0x4408a809b000a 0x62451d4025816e 0x1d64074889f0fb6))) (q (q (w 0x45404d8005020a 0x1c41b4800f016e 0x7c2448011009a 0x1f7a00fc001004a) (w 0x9400f80af0a0e 0x1340388369001e 0xc3c07480010912 0x1d6406a80b30192)) (q (w 0x45404d8005020a 0x702000c0b70022 0x49400280010cc2 0x2dc17981b7050e) (w 0x4408a809b0016 0x41c07387588003 0x2840548758800b 0x2a409a80928017))))) (q (q (q (q (w 0x2dc088855d001f 0x3e405f87588023 0x9609a809e803f 0x2dc08881490009) (w 0x1d640548024800b 0x39c00f8a7c804b 0x13405b811101b2 0x4d42ae401f8172)) (q (w 0x9608380248053 0xce5c783f9091d 0x11619483190d75 0x312023c57f0459) (w 0xa6088812d0052 0xc3c04d812d0131 0x187c4e189b506a6 0x2a340234057816e))) (q (q (w 0x25dc37787390e4e 0x1c0438389250876 0x2dac36880b4808f 0x1f043d480f70fee) (w 0x187c24b81cb0aae 0x1ffa02cc0010012 0x4128846b021e 0xecc2bf811e80c3)) (q (w 0x1fdc29787db0e4e 0xa44038c0010daa 0xeec08c40758c3e 0x26443b887050e2a) (w 0x2dac1f486a1062a 0x45a03ec50d0a0a 0x2061d087d70646 0x47c03e877d0359)))) (q (q (q (w 0x1f61d985470afe 0x1f2041c3091321 0x1c403a80f70102 0x944004805900c2) (w 0x436a861f092e 0x2dc007801680b3 0x1f041d487c6802f 0xba030c0010aae)) (q (w 0x227400b87090882 0x1ef445981910752 0x17400388ad115e 0x5e000802910e2) (w 0x234430580bd04ed 0x22a410b88c70fd2 0xbe02c8001029e 0x21f443d860500e5))) (q (q (w 0x9442bd802f10ea 0x25645ce86150c2e 0x1ca017c001002e 0x22cc2be860509aa) (w 0xbc02e88ad0fba 0x5e0008663002e 0xbe19184db0105 0x131c26b812b0d6d)) (q (w 0x541d983cd06aa 0x8fc4ac889f0472 0x181445e86630b4a 0x21cc44388b9090a) (w 0x400b88b71156 0x5e08683c8802b 0x16600a80110019 0x11c41e8801b00c5))))))) (q (q (q (q (q (q (w 0x86c33f896307ce 0x176c2db86b9075e 0x23ec4d1875707e2 0x1c94394872b124a) (w 0xaa414c82a10e4e 0x62c2678beb0a6a 0x160c22080290fc2 0x21d445088c50b8a)) (q (w 0x6e000862d1182 0x18e00a80290019 0x8f406185a707e5 0x133c13b88e31422) (w 0x1ea430583b30242 0x125c08184750f76 0xacc2be85c50882 0x3402c801b0a8e))) (q (q (w 0x16fa03ac063002a 0xecc2678077008e 0x225445387e70c16 0xecc2df81d2808f) (w 0x125c047828f0c16 0x6c0c880470882 0x16403a800d0c5a 0x9a023c063002a)) (q (w 0x21ec30584410b7e 0x11c43789dd0faa 0x3402c801b00c6 0x14200dc001002a) (w 0x1a1411a811d026a 0x60c02582f30b66 0x9e05b80d304ea 0x16a401380c90ab9)))) (q (q (q (w 0x316408885890472 0xa40f58011113e 0x22e445e81030f7e 0x6c45b8873110e) (w 0x9e0008015001a 0x21cc01383590415 0x3600a800d0036 0x561d9811f00a9)) (q (w 0x15fc00288a703ee 0x23443e388bd118a 0x3200dc001009a 0x9bc0294005800a) (w 0x1341b8814f00c2 0x113c3f440278002 0x44548217118e 0x25dc47d8136808f))) (q (q (w 0x3743928beb008a 0xfa43f081a7030a 0x1cc08985050b26 0x17142e58ba701c2) (w 0x1b54000861f0882 0x11041cf8027008e 0xa400282510b06 0x16000800d0036)) (q (w 0x1b7c12280170015 0x118424f8b6f0ce2 0xa43ef400b8002 0x12fc005889f0696) (w 0x1efc2bf860500e6 0x6c00288b7090a 0x16000800d009a 0x340028b99003d))))) (q (q (q (q (w 0x1fa005c8b3000b 0x1d4c3ee88e10f1a 0x110403985db09aa 0x17142d283a9113a) (w 0x22ac302800b0afa 0x34002805d115a 0xc410440058002 0x1417d87c68017)) (q (w 0x822006c87b0206 0x5e09380f50192 0x3aa00dc07b0019 0x229a00fc0d90192) (w 0x5446840278046 0x8c00b8251118a 0x1400685870036 0x7a00ac001004e))) (q (q (w 0x5405c804d0212 0x36011800d002e 0x5600281030d99 0x16ca006c00d1179) (w 0xea40a78017817e 0x1f04084800b0f76 0x6e000800d0206 0x21bc1d4801710f9)) (q (w 0xbec43a81090016 0x400680050036 0x2384099876e802f 0x1064108831303fe) (w 0x67c38681410efa 0x143c1ac8bbf0ef2 0x182c2a382a50b0a 0x2c3dd8289099e)))) (q (q (q (w 0x1f043d480090212 0x72c00b81030f6a 0x6e0008005001a 0x182c26780bd00f1) (w 0x424005886f0752 0x21ac3ea85810b8a 0x6c17d8a2710ea 0x40068005002e)) (q (w 0xea405c814e802f 0x2c2d987bb0192 0x1341b8804f0212 0x6ec50f401b8002) (w 0x143c60f88c7003f 0x2c3ff88a102f6 0x5c00d810f0212 0x400685c5000a))) (q (q (w 0x8e000801e8037 0x2152013c0c90b65 0x1d1c3f488070e5a 0x36c0fe8b23122a) (w 0xc3c093809d04a2 0x43c084800b004e 0x8c2c285c50036 0x2e002800d002e)) (q (w 0xc3c0134015802a 0x18142d2871115ea 0x544398023090a 0x3400588b70b8a) (w 0x22cc005c001000a 0x46c272867c801b 0x16942e2889d0e22 0xbec438800d0752)))))) (q (q (q (q (q (w 0x22b445587bd0c0a 0x14005805d000e 0x34c01240058002 0x4fa003c1830352) (w 0xd7c3e386c90296 0x1a0c020815a8017 0xa0438b83e90d36 0x124420f84430876)) (q (w 0xad44028c33178e 0x15fc1a9821d0d22 0x1bc3f38afd05e6 0x151c0c880b7000e) (w 0x231443d88d101fa 0x2c28488951192 0x40028489010a 0x142448085114e))) (q (q (w 0x1f841e780c68017 0x35c156400d8002 0x1b0418a876b0b16 0x174422183e9105a) (w 0xcc01b824706a6 0x1f1c40488410d22 0x185400e8afd0af6 0x198c2a380b70012)) (q (w 0x225446488c510f6 0x14284848908d2 0x4005861f0c5a 0x15c038800c802b) (w 0x1b5430f85090012 0x36000835f099a 0x231445381f70dcd 0x1424005862d002a)))) (q (q (q (w 0x84a005c001000a 0xbec00587c70002 0x109200ac87b0016 0x5e0008489010a) (w 0x1400b82fb0019 0x2e43d80150016 0x13c05b80351011 0x402683710a12)) (q (w 0x1c03780da801b 0x7c468400791a2 0x12240448001000e 0x232003c0050016) (w 0x2312006c00d0236 0x13405684cd0dce 0x73200ac0010912 0x5446288a703ee))) (q (q (w 0x2c003862d001a 0x138400080050a12 0x1ac0024007800a 0x1c45e400b800e) (w 0xedc22f866e801b 0xe44f289cf07d2 0x145428887470116 0xe1c12a83cf004a)) (q (w 0x242c05c86150376 0x17142be800b10e6 0x22dc45f8547001a 0x221c00284890466) (w 0x2e00080071172 0x23ec59180651301 0x15f42e2800b12ee 0x1c05b800d116e))))) (q (q (q (q (w 0x6431540158002 0x543b5873315ea 0x2c302800d0b4a 0x2e0008007116e) (w 0x227c45b803b0009 0x1600080070016 0x21ba003c0011189 0x14ec076400b8022)) (q (w 0xbc453400d81be 0x1f1c01480110fce 0xc43d86051662 0x16c4598253154a) (w 0x1f5200ac007000a 0x1200bc7a9009a 0x89440240198c9a 0x3c07287590216))) (q (q (w 0x6400184a7002a 0x16c00080b7000a 0x14294806d000a 0x229c01d80148033) (w 0x167a003c0070032 0x56003897b06fa 0xc08187c10562 0x4002805f04a6)) (q (w 0x6606680048007 0xde4024401b80ba 0x1d043be8260803b 0xc8c05e812f150e) (w 0x400388a10fc2 0xdf41b9897a803f 0x7400a4023800e 0x7c00ac023000e)))) (q (q (q (w 0x18642bd80110052 0x46002805b0946 0x6c00880151159 0x532001c0010006) (w 0xb4006801709b6 0x18643da814300e6 0x15f4552832f14fe 0x14294804f0c0a)) (q (w 0x360008003000e 0x460008aa510e9 0x2c014834b0fa9 0x2a940028011000e) (w 0x2e0028003001a 0x361a580431139 0x1402d800b0031 0x6d400687dc8017))) (q (q (w 0x4c43886610d26 0xc00588ad0056 0x400380050a52 0x1f6c37d87ca8007) (w 0x20ba005c003000e 0x1212006c1310e82 0x1429480ef014e 0x4600080030912)) (q (w 0xc00389410ffd 0x5400840138002 0x1bec3ff40138026 0x4400180071142) (w 0x1e3405d40158002 0x167c3be830f11c2 0x7f417983531302 0x17142be82271646))))))))) (q (q (q (q (w 0x4400385a5016e 0x2f2c4a087f2802f 0x4c0018007000a 0xc4a080688033) (w 0x1a00dc013000e 0x2a00ec0031282 0x1fcc22b80210ab2 0x187c00180050ff2)) (q (w 0x6c00a85a50026 0x7400880070032 0x3c07280948017 0x2c05b8005094e) (w 0x5c3e0400f8002 0x3ec008800f0daa 0x57a009c0010016 0x30431980990166))) (q (q (w 0x278c13d8179007a 0x1d4428f80670276 0x1b6c3b586e90e02 0x67428881e30f3e) (w 0xe1c12483cf1066 0x222c46087e10b06 0x142e28017007e 0x2c0a9861f016e)) (q (w 0x2422b80110daa 0x3c24484250482 0x40098003000e 0x5241b38a2c8013) (w 0x2e00580050cc2 0x24005800d10e9 0xc244800f084a 0x16c00080070022)))) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h51 h63 h64 h75 h91 h100 h115 h120 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3975,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z957 u27 27),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z288,Z4082,Z288,Z288⟩,(R u21 Z1142 21),(R Z2166 u122 122),Z3372⟩,⟨(R u75 Z547 75),(R u21 Z1449 21),Z2382,Z3707⟩,⟨Z787,Z1634,(R u51 Z2651 51),Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3997,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1012,(R u37 Z1971 37),(R u57 Z3111 57)⟩,⟨⟨Z402,Z4116,Z402,Z402⟩,Z1197,Z2253,Z3491⟩,⟨(R u75 Z593 75),Z1515,Z2415,Z3752⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4020,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1062 85),(R u36 Z2028 36),Z3188⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,Z1235,Z2330,Z3551⟩,⟨Z678,Z1541,Z2485,Z3786⟩,⟨Z826,Z1756,(R Z2803 u120 120),Z3932⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4042,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1103 85),(R u121 Z2093 121),(R u124 Z3309 124)⟩,⟨Z502,Z1320,Z2354,Z3619⟩,⟨(R u75 Z757 75),(R u91 Z1580 91),Z2583,Z3840⟩,⟨Z906,(R (R u36 Z1839 36) u44 44),(R Z2885 u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z979 91),(R u37 Z1913 37),(R u57 Z2953 57)⟩,⟨⟨Z308,Z4086,Z308,Z308⟩,(R u85 Z1157 85),Z2170,Z3436⟩,⟨(R u91 (R u75 Z554 75) 91),(R u85 Z1482 85),(R u63 Z2388 63),Z3713⟩,⟨Z792,Z1646,(R u36 Z2659 36),Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1202,Z2262,Z3501⟩,⟨Z604,Z1520,Z2435,Z3760⟩,⟨Z813,(R u101 (R u65 Z1703 65) 101),Z2766,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z2046,(R Z3206 u122 122)⟩,⟨⟨Z486,(R Z4154 u120 120),Z486,Z486⟩,(R u121 Z1268 121),Z2336,Z3568⟩,⟨Z718,Z1545,(R Z2537 u115 115),Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),(R u51 Z2813 51),Z3938⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u85 Z1108 85),Z2117,Z3321⟩,⟨Z506,(R (R Z1338 u92 92) u122 122),Z2362,Z3652⟩,⟨(R u75 Z769 75),Z1587,(R Z2591 u122 122),Z3868⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z991 28),(R u101 Z1936 101),(R u124 Z3095 124)⟩,⟨⟨Z332,Z4093,Z332,Z332⟩,(R u85 Z1169 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3449⟩,⟨(R u91 (R u75 Z558 75) 91),Z1501,(R u63 Z2394 63),Z3719⟩,⟨Z796,(R Z1654 u92 92),Z2700,Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4007,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),Z2009,Z3176⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4128,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1214,(R u37 Z2278 37),Z3512⟩,⟨Z621,Z1530,(R Z2459 u64 64),Z3764⟩,⟨Z817,(R u36 Z1724 36),Z2771,Z3922⟩⟩,⟨⟨⟨Z141,(R Z4030 u120 120),Z141,Z141⟩,Z1076,(R (R Z2062 u100 100) u120 120),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z492,(R Z4163 u120 120),Z492,Z492⟩,Z1288,Z2343,Z3583⟩,⟨Z723,Z1551,Z2562,Z3826⟩,⟨(R u85 (R u65 Z862 65) 85),(R u51 (R u36 Z1775 36) 51),(R u63 (R u51 Z2824 51) 63),Z3943⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,(R u85 Z1112 85),(R Z2139 u44 44),Z3328⟩,⟨Z511,(R u91 (R u75 Z1384 75) 91),Z2370,Z3658⟩,⟨Z779,Z1606,(R (R u51 Z2615 51) u59 59),Z3876⟩,⟨Z927,(R u101 Z1892 101),(R u57 Z2927 57),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u28 Z1000 28),(R u37 Z1959 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z360,Z4099,Z360,Z360⟩,Z1191,(R u75 Z2205 75),Z3463⟩,⟨(R u28 Z579 28),Z1510,(R u63 Z2402 63),Z3735⟩,⟨Z805,(R Z1658 u92 92),(R u37 (R u21 Z2720 21) 37),Z3907⟩⟩,⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R u21 Z1053 21),Z2019,(R Z3181 u64 64)⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,Z1222,(R u101 Z2304 101),Z3524⟩,⟨Z647,Z1537,Z2474,Z3780⟩,⟨Z821,Z1729,Z2796,Z3927⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4037,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1081 21),(R u57 Z2070 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z498,(R u28 Z1302 28),Z2347,Z3613⟩,⟨Z748,(R u63 Z1563 63),Z2567,Z3830⟩,⟨Z883,(R u36 Z1819 36),Z2875,Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R Z2143 u44 44),Z3337⟩,⟨(R u75 Z543 75),(R u28 Z1408 28),Z2374,Z3666⟩,⟨Z783,(R u28 Z1611 28),(R (R u51 Z2620 51) u59 59),Z3880⟩,⟨Z933,(R u101 Z1898 101),(R u121 Z2940 121),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z967 91),(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z290,Z4083,Z290,Z290⟩,(R u21 Z1144 21),(R Z2167 u122 122),Z3390⟩,⟨(R u91 (R u75 Z548 75) 91),(R u85 Z1475 85),Z2383,Z3708⟩,⟨Z789,Z1635,(R u51 (R u36 Z2653 36) 51),Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨Z403,Z4118,Z403,Z403⟩,Z1199,(R u124 Z2255 124),Z3495⟩,⟨(R u75 Z595 75),Z1516,Z2421,Z3756⟩,⟨Z810,(R u37 (R u1 Z1678 1) 37),Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4021,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u36 Z2029 36),Z3199⟩,⟨⟨Z477,Z4143,Z477,Z477⟩,(R u57 Z1242 57),Z2332,Z3563⟩,⟨Z694,Z1542,Z2486,Z3787⟩,⟨Z827,Z1758,Z2806,Z3934⟩⟩,⟨⟨⟨Z162,Z4044,Z162,Z162⟩,(R u85 Z1104 85),(R u121 Z2100 121),(R (R Z3314 u120 120) u127 127)⟩,⟨Z503,Z1331,Z2358,Z3620⟩,⟨(R u75 Z761 75),Z1582,Z2586,Z3854⟩,⟨Z920,(R (R u36 Z1842 36) u44 44),(R u57 Z2915 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z985 u115 115),(R u101 Z1933 101),(R u57 Z2954 57)⟩,⟨⟨Z309,Z4087,Z309,Z309⟩,(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3439⟩,⟨(R u91 (R u75 Z555 75) 91),(R u85 Z1488 85),Z2389,Z3715⟩,⟨Z793,Z1648,(R u36 Z2666 36),Z3897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1031,(R u101 Z1986 101),(R Z3155 u127 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4124,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1203,(R u124 Z2265 124),Z3505⟩,⟨Z606,Z1521,(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨Z814,(R u101 (R u65 Z1704 65) 101),Z2767,Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z2052,(R Z3207 u122 122)⟩,⟨⟨Z488,(R Z4155 u120 120),Z488,Z488⟩,(R u121 Z1271 121),Z2340,Z3569⟩,⟨Z719,Z1546,Z2541,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u63 Z2814 63),Z3940⟩⟩,⟨⟨⟨Z178,Z4065,Z178,Z178⟩,(R u85 Z1109 85),Z2124,Z3322⟩,⟨Z507,(R (R Z1340 u92 92) u122 122),Z2366,Z3653⟩,⟨Z774,(R u91 Z1591 91),(R Z2592 u122 122),Z3873⟩,⟨Z924,(R u101 Z1889 101),(R u57 Z2924 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u101 Z1937 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,Z1180,(R (R Z2196 u11 11) u59 59),Z3452⟩,⟨(R u75 Z560 75),Z1503,(R u63 Z2398 63),Z3721⟩,⟨Z797,(R Z1655 u92 92),(R u37 (R u21 Z2710 21) 37),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),Z2011,Z3178⟩,⟨⟨Z459,(R Z4129 u120 120),Z459,Z459⟩,Z1216,(R u37 Z2285 37),Z3517⟩,⟨Z622,Z1532,(R (R Z2460 u44 44) u64 64),Z3775⟩,⟨Z818,(R u36 Z1726 36),Z2776,Z3923⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4032,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1077 21),(R (R Z2063 u100 100) u120 120),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z495,(R u28 Z1290 28),Z2344,Z3598⟩,⟨Z724,Z1553,Z2563,Z3827⟩,⟨(R u85 (R u65 Z868 65) 85),(R u51 Z1782 51),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3944⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4070,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1128,(R Z2140 u44 44),Z3331⟩,⟨(R u75 Z539 75),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2371,Z3661⟩,⟨Z780,(R u28 Z1607 28),(R (R u51 Z2616 51) u59 59),Z3877⟩,⟨Z928,(R u101 Z1894 101),(R u57 Z2928 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z1004 28),(R u37 Z1961 37),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z365,Z4100,Z365,Z365⟩,Z1192,(R Z2217 u123 123),Z3467⟩,⟨(R u28 Z582 28),Z1511,Z2404,Z3737⟩,⟨Z806,Z1659,(R u101 (R u85 Z2736 85) 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R Z3182 u64 64)⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,Z1225,(R u101 Z2310 101),Z3525⟩,⟨Z648,Z1538,Z2477,Z3782⟩,⟨Z822,Z1732,Z2797,Z3929⟩⟩,⟨⟨⟨Z158,Z4039,Z158,Z158⟩,(R u21 Z1082 21),(R u57 Z2074 57),(R u124 Z3302 124)⟩,⟨Z499,Z1305,Z2348,Z3614⟩,⟨(R Z749 u11 11),(R u63 Z1569 63),Z2571,Z3831⟩,⟨Z898,(R u36 Z1822 36),(R Z2880 u64 64),Z3950⟩⟩,⟨⟨⟨Z284,(R Z4075 u120 120),Z284,Z284⟩,(R u21 Z1133 21),Z2147,Z3339⟩,⟨(R u91 (R u75 Z544 75) 91),(R u28 Z1411 28),Z2376,Z3668⟩,⟨Z784,(R u28 Z1612 28),Z2647,Z3881⟩,⟨Z934,(R u101 Z1901 101),(R u121 Z2941 121),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3977 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u37 Z1910 37),(R u57 Z2951 57)⟩,⟨⟨(R Z297 u69 69),Z4084,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1145 21),(R Z2168 u122 122),Z3432⟩,⟨(R u91 (R u75 Z550 75) 91),(R u85 Z1478 85),(R u63 Z2385 63),Z3710⟩,⟨Z790,Z1636,(R u51 Z2654 51),Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u37 Z1974 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,Z1200,(R u124 Z2259 124),Z3496⟩,⟨(R u75 Z598 75),Z1518,Z2426,Z3758⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),Z2764,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4023,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1065 85),(R u36 Z2030 36),Z3200⟩,⟨⟨Z478,(R Z4144 u120 120),Z478,Z478⟩,(R u57 Z1245 57),Z2333,Z3564⟩,⟨Z697,Z1543,Z2488,Z3789⟩,⟨Z829,(R Z1759 u100 100),(R u63 (R u51 Z2811 51) 63),Z3935⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,(R u85 Z1106 85),(R u121 Z2102 121),Z3317⟩,⟨Z504,(R (R Z1336 u92 92) u122 122),Z2359,Z3632⟩,⟨(R u75 Z762 75),(R u91 Z1584 91),(R Z2588 u122 122),Z3861⟩,⟨Z921,(R (R u36 Z1843 36) u44 44),(R u57 Z2916 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1934 101),(R u57 Z2955 57)⟩,⟨⟨(R Z323 u5 5),Z4088,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3441⟩,⟨(R u75 Z556 75),(R u85 Z1493 85),(R u63 Z2390 63),Z3716⟩,⟨Z794,Z1652,(R u124 Z2688 124),Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4005,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),(R u101 Z1988 101),Z3158⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1205,(R u124 Z2268 124),Z3508⟩,⟨(R Z617 u92 92),Z1527,(R Z2457 u44 44),Z3762⟩,⟨Z815,Z1712,Z2768,Z3920⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4028,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1073 85),(R (R Z2058 u100 100) u120 120),(R Z3209 u122 122)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,(R u121 (R u91 Z1274 91) 121),Z2341,Z3570⟩,⟨Z721,Z1548,Z2551,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u51 (R u36 Z1771 36) 51),(R u63 Z2815 63),Z3941⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,(R u85 Z1110 85),Z2135,Z3325⟩,⟨Z508,(R u91 (R u75 Z1379 75) 91),Z2367,Z3654⟩,⟨Z777,(R u91 Z1596 91),(R Z2593 u122 122),Z3874⟩,⟨Z925,(R u101 Z1890 101),(R u57 Z2925 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z994 28),(R u101 Z1941 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z352 u69 69),(R Z4095 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R u75 Z2200 75),Z3458⟩,⟨Z565,Z1504,(R u63 Z2399 63),Z3722⟩,⟨Z799,Z1656,(R u37 (R u21 Z2716 21) 37),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4009 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u36 Z2016 36),(R Z3179 u64 64)⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,Z1219,(R u37 Z2294 37),Z3519⟩,⟨(R Z643 u5 5),Z1533,(R (R Z2461 u44 44) u64 64),Z3776⟩,⟨Z819,(R u36 Z1727 36),Z2777,Z3925⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4035,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1078 21),Z2064,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z496,Z1296,Z2345,Z3608⟩,⟨Z734,(R u63 Z1557 63),Z2565,Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1814 u100 100) u115 115),Z2862,Z3946⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4071,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1129,(R Z2141 u44 44),Z3333⟩,⟨(R u91 (R u75 Z541 75) 91),(R u28 Z1405 28),Z2372,Z3663⟩,⟨Z781,Z1608,(R (R u51 Z2618 51) u59 59),Z3878⟩,⟨Z929,(R u101 Z1895 101),(R (R u57 Z2929 57) u59 59),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3995,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 Z1006 28),(R u37 Z1962 37),Z3105⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,Z1195,Z2250,Z3475⟩,⟨(R (R Z587 u11 11) u44 44),Z1512,Z2409,Z3742⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u36 Z2023 36),Z3183⟩,⟨⟨Z472,(R Z4137 u120 120),Z472,Z472⟩,(R Z1230 u120 120),(R u101 Z2322 101),Z3545⟩,⟨(R Z670 u69 69),Z1539,Z2483,Z3783⟩,⟨Z823,Z1737,Z2799,Z3930⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4040,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R u124 Z3303 124)⟩,⟨Z500,Z1313,Z2349,Z3615⟩,⟨(R u75 Z755 75),(R u63 Z1573 63),Z2577,Z3833⟩,⟨Z901,(R u36 Z1825 36),(R Z2881 u64 64),Z3951⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,(R u21 Z1140 21),Z2154,Z3341⟩,⟨(R u75 Z545 75),(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2377,Z3670⟩,⟨Z785,(R u28 Z1617 28),(R u51 Z2648 51),Z3882⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z970 91),(R u37 Z1911 37),(R u57 Z2952 57)⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R Z2169 u122 122),Z3433⟩,⟨(R u75 Z551 75),(R u85 Z1481 85),Z2386,Z3712⟩,⟨Z791,Z1641,(R u51 (R u36 Z2657 36) 51),Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,Z1983,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z405,(R Z4120 u120 120),Z405,Z405⟩,Z1201,(R u124 Z2261 124),Z3500⟩,⟨(R u75 Z600 75),Z1519,(R Z2432 u127 127),Z3759⟩,⟨Z812,(R u101 (R u65 Z1698 65) 101),Z2765,Z3916⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4024,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1066 85),Z2031,(R Z3205 u122 122)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R u121 (R u91 Z1265 91) 121),Z2335,Z3566⟩,⟨Z713,Z1544,(R u57 (R u51 Z2490 51) 57),Z3791⟩,⟨Z830,(R Z1760 u100 100),(R u51 Z2812 51),(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z173,(R Z4046 u120 120),Z173,Z173⟩,(R u85 Z1107 85),Z2112,Z3318⟩,⟨Z505,(R (R Z1337 u92 92) u122 122),Z2361,Z3635⟩,⟨(R u75 Z767 75),(R u91 Z1585 91),(R Z2589 u122 122),Z3866⟩,⟨Z922,(R (R u36 Z1844 36) u44 44),(R u57 Z2917 57),(R Z3957 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u101 Z1935 101),(R u57 Z2956 57)⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,(R u85 Z1167 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3447⟩,⟨(R u91 (R u75 Z557 75) 91),Z1500,(R u63 Z2392 63),Z3718⟩,⟨Z795,(R Z1653 u92 92),(R (R (R Z2696 u100 100) u115 115) u120 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R u101 Z1997 101),Z3166⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R Z2271 u100 100),Z3509⟩,⟨Z619,Z1529,(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨Z816,(R u36 Z1723 36),Z2770,Z3921⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4029,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2060 u100 100) u120 120),(R Z3210 u122 122)⟩,⟨⟨Z491,Z4159,Z491,Z491⟩,(R u121 (R u91 Z1277 91) 121),Z2342,Z3582⟩,⟨Z722,Z1550,Z2560,Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),(R u51 (R u36 Z1773 36) 51),(R u63 (R u51 Z2823 51) 63),Z3942⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,(R u85 Z1111 85),(R Z2138 u44 44),Z3327⟩,⟨Z509,(R u91 (R u75 Z1381 75) 91),Z2368,Z3656⟩,⟨Z778,(R Z1603 u127 127),(R u51 Z2607 51),Z3875⟩,⟨Z926,(R u101 Z1891 101),(R u57 Z2926 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z997 28),Z1958,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z359,(R Z4096 u120 120),Z359,Z359⟩,Z1189,(R u75 Z2203 75),Z3460⟩,⟨(R u28 Z577 28),Z1507,(R u63 Z2401 63),Z3724⟩,⟨Z804,(R Z1657 u92 92),(R u37 (R u21 Z2719 21) 37),Z3905⟩⟩,⟨⟨⟨Z87,(R Z4010 u120 120),Z87,Z87⟩,(R u21 Z1049 21),(R u36 Z2017 36),(R Z3180 u64 64)⟩,⟨⟨Z463,Z4133,Z463,Z463⟩,Z1220,Z2299,Z3521⟩,⟨Z645,Z1536,Z2464,Z3778⟩,⟨Z820,(R u36 Z1728 36),Z2778,Z3926⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4036,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z497,(R u28 Z1299 28),Z2346,Z3611⟩,⟨(R Z747 u11 11),(R u63 Z1562 63),Z2566,Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1815 u100 100) u115 115),Z2869,Z3947⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,(R u21 Z1130 21),Z2142,Z3335⟩,⟨(R u75 Z542 75),(R u28 Z1406 28),Z2373,Z3665⟩,⟨Z782,Z1609,(R (R u51 Z2619 51) u59 59),Z3879⟩,⟨Z932,(R u101 Z1896 101),(R u121 Z2939 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1007 28),(R u37 Z1970 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z401,Z4115,Z401,Z401⟩,Z1196,(R u124 Z2252 124),Z3488⟩,⟨(R u75 Z592 75),Z1513,Z2413,Z3746⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4019,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),Z2025,(R Z3184 u64 64)⟩,⟨⟨Z474,Z4139,Z474,Z474⟩,(R Z1231 u120 120),Z2329,Z3550⟩,⟨Z671,Z1540,Z2484,Z3784⟩,⟨Z825,Z1755,(R Z2802 u120 120),Z3931⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4041,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1085 21),(R u57 Z2080 57),Z3306⟩,⟨Z501,Z1319,Z2353,Z3618⟩,⟨(R u75 Z756 75),(R Z1574 u27 27),Z2580,Z3835⟩,⟨Z904,(R u36 Z1830 36),(R Z2884 u64 64),Z3952⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R u21 Z1141 21),(R Z2164 u122 122),Z3357⟩,⟨(R u91 (R u75 Z546 75) 91),(R (R u28 (R Z1419 u27 27) 28) u60 60),Z2379,Z3684⟩,⟨Z786,(R Z1630 u64 64),(R u51 (R u36 Z2650 36) 51),Z3883⟩,⟨(R u51 Z943 51),Z1905,(R u121 Z2943 121),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
