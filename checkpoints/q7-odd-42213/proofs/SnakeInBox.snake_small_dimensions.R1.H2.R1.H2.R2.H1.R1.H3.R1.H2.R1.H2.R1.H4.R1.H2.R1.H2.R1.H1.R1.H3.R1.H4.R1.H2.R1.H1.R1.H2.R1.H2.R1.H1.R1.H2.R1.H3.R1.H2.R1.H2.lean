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
private def s2654837 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 139103053717661) (lf 3342701)) (node (lf 1728659) (lf 95507501207548606221221916) (lf 1941739) (lf 138548935098396)) (node (lf 121508719763613) (lf 6778560517) (lf 16980598971) (lf 12885778496)) (node (lf 8412490009117514285188) (lf 14295916691) (lf 3260715) (lf 8412490009117514285188))) (node (node (lf 10000375941) (lf 12953460905) (lf 1008928926708973726) (lf 3383707)) (node (lf 99516339658901) (lf 139100905906333) (lf 909391) (lf 11275624488)) (node (lf 53328528793617) (lf 1477237857751449668) (lf 210014909087838) (lf 117661971955796)) (node (lf 89464347790445215167578120) (lf 990909030104334484) (lf 3506497) (lf 89464347790445215167578120))) (node (node (lf 1677860873) (lf 33538661720085) (lf 107598678076773038304280612) (lf 123154966773776)) (node (lf 1302681) (lf 864796144299262110) (lf 1153051262549885104) (lf 1925155)) (node (lf 88521223381137) (lf 6241755205) (lf 3227907) (lf 15772450916)) (node (lf 1433763) (lf 14564368537) (lf 3391829) (lf 1433763))) (node (node (lf 9961593105863934074886) (lf 12819341499) (lf 7449894951) (lf 15771828248)) (node (lf 14563877001) (lf 1153027620231151776) (lf 8389566549) (lf 105565196386356)) (node (lf 1368227) (lf 6510223439) (lf 3277083) (lf 1368227)) (node (lf 11611185293) (lf 53332555767837) (lf 3473761) (lf 11611185293)))) (node (node (node (lf 1597573) (lf 1450033) (lf 53332690034775) (lf 3391859)) (node (lf 46732801122323) (lf 103916399665309) (lf 1941613) (lf 98966650126366)) (node (lf 8117414157133615890572) (lf 117111747289221) (lf 14020088513050675347548) (lf 14228676692)) (node (lf 2751782919) (lf 12544308438262509879364) (lf 3326257) (lf 2751782919))) (node (node (lf 13221666949) (lf 1466419) (lf 1585320401457348688) (lf 3539327)) (node (lf 117110136316053) (lf 4362592315) (lf 16040960233) (lf 12886237248)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 1720442135247568958) (lf 15772319828)) (node (lf 128104984289445) (lf 188022797295698) (lf 3408201) (lf 128104984289445))) (node (node (lf 84122371432581) (lf 103366241173652) (lf 128108474425509) (lf 10200834072)) (node (lf 1302675) (lf 4362592305) (lf 1007699) (lf 16912769148)) (node (lf 123708011454621) (lf 14027432133) (lf 3350935) (lf 123708011454621)) (node (lf 1925307) (lf 6241869851) (lf 3359063) (lf 1925307))) (node (node (lf 113811198713999) (lf 35738222026805) (lf 1908841) (lf 10940022812)) (node (lf 17044376608787) (lf 565315) (lf 7852433461) (lf 117659824472116)) (node (lf 55528357437477) (lf 14027448465) (lf 3522845) (lf 55528357437477)) (node (lf 8707709976289488437388) (lf 68725718556749) (lf 3375461) (lf 8707709976289488437388)))) (node (node (node (lf 1335443) (lf 106114751783057) (lf 6510338135) (lf 3187075)) (node (lf 46732801155093) (lf 106115557138589) (lf 13429788191944845393964) (lf 116558836432926)) (node (lf 12819095707) (lf 1026937276495052932) (lf 114852565098911132447113276) (lf 15033983072)) (node (lf 11745419399) (lf 12544308438262509764628) (lf 3506485) (lf 11745419399))) (node (node (lf 1171591) (lf 12550840499) (lf 1585320401457250336) (lf 9663963152)) (node (lf 117110136283269) (lf 11732417495893935505438) (lf 17248919729) (lf 14227767331)) (node (lf 53330676293657) (lf 1695939) (lf 17249050817) (lf 14362173526)) (node (lf 1044928033423917192) (lf 14564384979) (lf 3162443) (lf 1044928033423917192))) (node (node (lf 756688309476966532) (lf 12752142502) (lf 130307766132901) (lf 105563317338136)) (node (lf 1761415) (lf 106115691421857) (lf 13651140117477859147826) (lf 13087604776)) (node (lf 8264866511433774596240) (lf 5436465223) (lf 3547567) (lf 8264866511433774596240)) (node (lf 7315267629) (lf 1810525) (lf 3490135) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 35738221977645) (lf 7047258153) (lf 10469531676)) (node (lf 837756402579759250) (lf 1614019) (lf 2097368) (lf 15772057652)) (node (lf 88253503491431971867082756) (lf 1728595) (lf 3522847) (lf 88253503491431971867082756)) (node (lf 4228243495) (lf 105181121517887267174711324) (lf 3506533) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 106114751766673) (lf 6510338079) (lf 3416479)) (node (lf 99516339626131) (lf 139101174472861) (lf 16980484269) (lf 10604077086)) (node (lf 53328528793629) (lf 581639) (lf 1153060609606910140) (lf 1597547)) (node (lf 22542605918217) (lf 121510330671253) (lf 3309887) (lf 22542605918217))) (node (node (lf 1122313) (lf 1482805) (lf 827491) (lf 105562780467216)) (node (lf 7822230220957885309060) (lf 12953575583) (lf 1153052362330144944) (lf 15033172003)) (node (lf 123705863954589) (lf 1925339) (lf 17248821441) (lf 15033262176)) (node (lf 1433773) (lf 14564384981) (lf 3293515) (lf 1433773))) (node (node (lf 112710479126669) (lf 4362412057) (lf 1062977070778040484) (lf 117657945423896)) (node (lf 10805780629) (lf 141300197744801) (lf 1859763) (lf 125355600674856)) (node (lf 319523) (lf 16040730831) (lf 3375385) (lf 319523)) (node (lf 11879686309) (lf 68725718605909) (lf 3318163) (lf 11879686309))) (node (node (lf 7674638256168252833928) (lf 68723839311901) (lf 893035) (lf 123155772080156)) (node (lf 85837127537679366701088780) (lf 1613893) (lf 1024123) (lf 116561118134336)) (node (lf 125905424130181) (lf 6107619411) (lf 3457321) (lf 125905424130181)) (node (lf 11879702695) (lf 139103053766813) (lf 3457383) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 12819226767) (lf 139103053652125) (lf 3285391)) (node (lf 1220629) (lf 106115557187765) (lf 1958123) (lf 10603487262)) (node (lf 6936696433977169445004) (lf 55531042086981) (lf 1135045110511911098) (lf 15772155968)) (node (lf 8412526037914533249156) (lf 8043744303020015894674) (lf 3309867) (lf 8412526037914533249156))) (node (node (lf 11074117765) (lf 11879653521) (lf 1008928926708908190) (lf 3408255)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 909359) (lf 12080021539)) (node (lf 53330676293663) (lf 1477237857080344584) (lf 210014909087806) (lf 123159530176596)) (node (lf 97318121824421) (lf 990910679573102740) (lf 3522881) (lf 97318121824421))) (node (node (lf 2751602697) (lf 93091568025196665124454420) (lf 107598678058756990325784612) (lf 138548129792016)) (node (lf 14429708441) (lf 1581121) (lf 1007733) (lf 1335403)) (node (lf 106113677893785) (lf 7315497029) (lf 3252619) (lf 138553766936676)) (node (lf 1532079) (lf 15101272217) (lf 3424597) (lf 1532079))) (node (node (lf 96216999387271) (lf 16845873339) (lf 1612349146718289990) (lf 138548666662936)) (node (lf 119307817394325) (lf 1153027620231053472) (lf 8389566517) (lf 12080144436)) (node (lf 1466531) (lf 6510223437) (lf 3326235) (lf 1466531)) (node (lf 15906218149) (lf 68725987057741) (lf 3490145) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 35737416572945) (lf 6510338139) (lf 3506547)) (node (lf 29139004497941) (lf 139100906021045) (lf 68726792429645) (lf 105563719991326)) (node (lf 1302559) (lf 125908377182341) (lf 14020088513050675347516) (lf 14362001475)) (node (lf 10846892702916925472774) (lf 12544200348022960848916) (lf 3375413) (lf 10846892702916925472774))) (node (node (lf 13221798021) (lf 3557187603) (lf 12986944728738600452128) (lf 83572547584016)) (node (lf 99516339626117) (lf 4362592303) (lf 16040927409) (lf 1597475)) (node (lf 53330676293661) (lf 1695949) (lf 2105597) (lf 138552693194836)) (node (lf 128104447385737) (lf 188022327492678) (lf 3424585) (lf 128104447385737))) (node (node (lf 92918464454789) (lf 99517749035156) (lf 130307497681061) (lf 10939990040)) (node (lf 1761427) (lf 4362592289) (lf 1007667) (lf 98967321215016)) (node (lf 106113677861009) (lf 14832738501) (lf 3416479) (lf 106113677861009)) (node (lf 1053944579064430754) (lf 16846135515) (lf 3408215) (lf 1053944579064430754))) (node (node (lf 927837191354310790) (lf 68723839311931) (lf 860261) (lf 92369446043676)) (node (lf 50029725442067) (lf 581699) (lf 17248887001) (lf 123157382692916)) (node (lf 55528894308389) (lf 14027432081) (lf 3359007) (lf 55528894308389)) (node (lf 1433647) (lf 51132995575837) (lf 3391845) (lf 1433647)))) (node (node (node (lf 1597587) (lf 12953460911) (lf 53332690001951) (lf 3219847)) (node (lf 46732801187861) (lf 139101174472885) (lf 16980484325) (lf 117658348077086)) (node (lf 1318945) (lf 5839118407) (lf 141304224522429) (lf 15301640259)) (node (lf 783718705347707014) (lf 119311307530389) (lf 3211577) (lf 783718705347707014))) (node (node (lf 11208351879) (lf 12148170899) (lf 1585320401323032608) (lf 10939924496)) (node (lf 6641530511650192507012) (lf 12953575611) (lf 17248886993) (lf 14228414548)) (node (lf 53330676293649) (lf 1794255) (lf 141304224555201) (lf 15772336214)) (node (lf 1044931881915957384) (lf 14967054551) (lf 3195211) (lf 1044931881915957384))) (node (node (lf 1155085) (lf 4362510377) (lf 128108474179749) (lf 10201096216)) (node (lf 963857191877623942) (lf 141300197744829) (lf 2056419) (lf 116559507521576)) (node (lf 8265006124671624773784) (lf 7449747535) (lf 3383707) (lf 8265006124671624773784)) (node (lf 7315234853) (lf 53332555817045) (lf 3539287) (lf 7315234853))) (node (node (lf 7674638247921714299016) (lf 35738221977629) (lf 1908965) (lf 13087506460)) (node (lf 981886983952621714) (lf 1630403) (lf 1900760) (lf 138550545711156)) (node (lf 99517413531813) (lf 5839167571) (lf 3227941) (lf 99517413531813)) (node (lf 7449468967) (lf 123709890978005) (lf 3359079) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 12953460909) (lf 6376087639) (lf 3441021)) (node (lf 117108525670547) (lf 103915996946589) (lf 139104127590573) (lf 15771877406)) (node (lf 35736342749209) (lf 113263053914246) (lf 1153060609606779068) (lf 1925315)) (node (lf 3288670247) (lf 990910679573217476) (lf 3350935) (lf 3288670247))) (node (node (lf 1677795335) (lf 29140480991253) (lf 1053967672365564066) (lf 13087408144)) (node (lf 10671562899) (lf 106115691307167) (lf 1071986469257216176) (lf 15033720928)) (node (lf 106113677910169) (lf 1053962173398220994) (lf 17248821441) (lf 15772418144)) (node (lf 1417379) (lf 15101272279) (lf 3342667) (lf 1417379))) (node (node (lf 95118293049477) (lf 171528109326376) (lf 1044961022799544484) (lf 123155503644696)) (node (lf 14563877013) (lf 106115557105825) (lf 1728691) (lf 11275165736)) (node (lf 417827) (lf 14027448463) (lf 3408153) (lf 417827)) (node (lf 12685025453) (lf 51133398294557) (lf 3375457) (lf 12685025453))) (node (node (lf 1220755) (lf 68723570810925) (lf 909419) (lf 125354795368476)) (node (lf 85837127663781805736230924) (lf 5704884293) (lf 8389615675) (lf 117660629778496)) (node (lf 125906229502117) (lf 5839151123) (lf 3162411) (lf 125906229502117)) (node (lf 12819243183) (lf 123709890928845) (lf 3506535) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 8265136760400524181660) (lf 3482023)) (node (lf 15944596496403) (lf 106115557187741) (lf 1925347) (lf 10940039198)) (node (lf 8117288054694580748428) (lf 55531042021381) (lf 2072701) (lf 138551351017536)) (node (lf 1368103) (lf 1744981) (lf 3326251) (lf 1368103))) (node (node (lf 13221601413) (lf 12953460881) (lf 1008928926440472734) (lf 3441023)) (node (lf 99516071190661) (lf 9298023808194401632412) (lf 16040714415) (lf 12080930868)) (node (lf 35736342732825) (lf 1477237857751449608) (lf 210014908956734) (lf 125358553464916)) (node (lf 128104447402149) (lf 1761367) (lf 3547567) (lf 128104447402149))) (node (node (lf 2751668233) (lf 103915996881045) (lf 107598678076771388835266596) (lf 85772107743256)) (node (lf 1253511) (lf 4362592317) (lf 958547) (lf 1925283)) (node (lf 123705863938201) (lf 7315628109) (lf 3293443) (lf 16912449643)) (node (lf 1925295) (lf 1008925627905638552) (lf 3473749) (lf 1925295))) (node (node (lf 96217938927759) (lf 16845889723) (lf 1612349146718289958) (lf 86871887822876)) (node (lf 972865490711117960) (lf 1153027620096835744) (lf 7852564565) (lf 13087703092)) (node (lf 1859747) (lf 6510223377) (lf 3391773) (lf 1859747)) (node (lf 15906349229) (lf 53332555702301) (lf 3514795) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 11215841098488869093392) (lf 53332690034719) (lf 3252619)) (node (lf 46731190542357) (lf 139100906021021) (lf 68726792429613) (lf 10603749406)) (node (lf 10551960982613844549658) (lf 954875284410613892) (lf 14020088513050675216444) (lf 14362894422)) (node (lf 11745435815) (lf 12544308438262509879316) (lf 3391797) (lf 11745435815))) (node (node (lf 1105927) (lf 3959840787) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 117108525670533) (lf 4362592287) (lf 15906709713) (lf 1335363)) (node (lf 35736342700049) (lf 1679555) (lf 17249050849) (lf 123159664394326)) (node (lf 792726454291169416) (lf 188022797295686) (lf 3457353) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 103366241058964) (lf 125909316706469) (lf 92369177608216)) (node (lf 1302663) (lf 11806208975238779502624) (lf 811091) (lf 105564391079976)) (node (lf 123708011454617) (lf 15906480325) (lf 3449251) (lf 123708011454617)) (node (lf 3288703013) (lf 14832853147) (lf 3424599) (lf 3288703013))) (node (node (lf 44531361898505) (lf 68723570860085) (lf 7047258153) (lf 98966515908636)) (node (lf 10404369013426366930962) (lf 680003) (lf 17181769944) (lf 125356405981236)) (node (lf 55528088969221) (lf 15101206673) (lf 3408159) (lf 55528088969221)) (node (lf 3288719399) (lf 68725718556701) (lf 3424613) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 11879702673) (lf 6510338127) (lf 3375485)) (node (lf 86321931657363) (lf 106115557073053) (lf 15906676941) (lf 123155906297886)) (node (lf 18144022470681) (lf 647239) (lf 139104127525053) (lf 15302418532)) (node (lf 1384489) (lf 121510599237781) (lf 3227961) (lf 1384489))) (node (node (lf 1368199) (lf 1532083) (lf 123709890961569) (lf 92368640737296)) (node (lf 7822122132367603810436) (lf 106115691405471) (lf 17248886961) (lf 14362001443)) (node (lf 88521357631633) (lf 1925327) (lf 2105569) (lf 138552827412566)) (node (lf 1044931881915941000) (lf 999917878962176198) (lf 3244363) (lf 1044931881915941000))) (node (node (lf 9887797121270329483268) (lf 4362510361) (lf 130307497435301) (lf 13087473688)) (node (lf 1253401) (lf 106115691323553) (lf 2056403) (lf 117659019165736)) (node (lf 1335331) (lf 6375989319) (lf 3326221) (lf 1335331)) (node (lf 7315365933) (lf 68725987057755) (lf 3178845) (lf 7315365933))) (node (node (lf 7674638256168252850316) (lf 68723839311925) (lf 15638241449) (lf 116558702215196)) (node (lf 1286173) (lf 1728707) (lf 17181769944) (lf 12885450816)) (node (lf 99517145063557) (lf 6107603027) (lf 3326245) (lf 99517145063557)) (node (lf 7449600047) (lf 139103053766869) (lf 3408231) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 11879686289) (lf 6376054863) (lf 3506557)) (node (lf 117110136283283) (lf 139100905971885) (lf 139104127393965) (lf 138549069316126)) (node (lf 53328528793625) (lf 5436399685) (lf 1139548160517701820) (lf 16912449603)) (node (lf 2751782921) (lf 990910679573217428) (lf 3375425) (lf 2751782921))) (node (node (lf 1677795333) (lf 4094074901) (lf 1876069) (lf 116557896908816)) (node (lf 1253523) (lf 12819325087) (lf 1153052362329948336) (lf 15301640227)) (node (lf 106113677910161) (lf 6241787981) (lf 3162371) (lf 138553498501216)) (node (lf 1532077) (lf 14564384921) (lf 3391821) (lf 1532077))) (node (node (lf 918828892453707908) (lf 171527303921688) (lf 1062975421309026468) (lf 125354526933016)) (node (lf 10805780617) (lf 141300197728417) (lf 137454121795762) (lf 15771959336)) (node (lf 811043) (lf 16040714383) (lf 3473689) (lf 811043)) (node (lf 15906250925) (lf 53332555767885) (lf 3408225) (lf 15906250925))) (node (node (lf 14161191059) (lf 68723570810909) (lf 876643) (lf 10469859356)) (node (lf 121506840682645) (lf 6778626117) (lf 1007707) (lf 123158187999296)) (node (lf 125905692565637) (lf 14430150867) (lf 3195179) (lf 125905692565637)) (node (lf 12819226791) (lf 139103322218701) (lf 3178861) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 9298167940976811278492) (lf 3359091)) (node (lf 46730922074131) (lf 139101174472891) (lf 2056427) (lf 92369580261406)) (node (lf 8117414155484147122316) (lf 125908377247941) (lf 68727732019293) (lf 14227767363)) (node (lf 3154452519) (lf 51132995510293) (lf 3391789) (lf 3154452519))) (node (node (lf 11074183301) (lf 7084346957107568115856) (lf 1843297) (lf 3506559)) (node (lf 117108257235077) (lf 1564735) (lf 131407344681134) (lf 12885426211)) (node (lf 53328528777241) (lf 1477237857751433224) (lf 210014103650366) (lf 14227955796)) (node (lf 128104984289447) (lf 1540282755446358086) (lf 3375433) (lf 128104984289447))) (node (node (lf 92918464454791) (lf 103366241173668) (lf 107598678076773038304034852) (lf 86871619387416)) (node (lf 1761433) (lf 35738356260897) (lf 1007715) (lf 16912449571)) (node (lf 106113677893777) (lf 100344827939109294114897932) (lf 3326211) (lf 16913358972)) (node (lf 1532067) (lf 1794139) (lf 3490133) (lf 1532067))) (node (node (lf 113810124972175) (lf 1548349) (lf 1612345847780524070) (lf 10469269532)) (node (lf 1269787) (lf 1597507) (lf 7852564533) (lf 116560312827956)) (node (lf 1351717) (lf 15101206735) (lf 3440925) (lf 1351717)) (node (lf 15906218125) (lf 68725987057693) (lf 3539297) (lf 15906218125)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 53332690001999) (lf 3449251)) (node (lf 46730922074117) (lf 106115557138605) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 10551960982613844549646) (lf 1026932878448541828) (lf 14020088513050138345532) (lf 15033172035)) (node (lf 11342766215) (lf 12544308434414017740820) (lf 3424565) (lf 11342766215))) (node (node (lf 1122439) (lf 1482931) (lf 12986944728738600452128) (lf 86871082516496)) (node (lf 117110136348821) (lf 4228341791) (lf 15906709681) (lf 1597603)) (node (lf 53328528744465) (lf 1925325) (lf 17249050817) (lf 125358687682646)) (node (lf 1044931881915957412) (lf 1540282755446358086) (lf 3490121) (lf 1044931881915957412))) (node (node (lf 92919001391241) (lf 1564839) (lf 130307766132933) (lf 98966247473176)) (node (lf 1761439) (lf 106115691421873) (lf 679987) (lf 11274838056)) (node (lf 123708011454609) (lf 13758931085) (lf 3514795) (lf 123708011454609)) (node (lf 3288702989) (lf 9224371956933029675162) (lf 3473751) (lf 3288702989))) (node (node (lf 26939175837705) (lf 68723570860061) (lf 860201) (lf 105563585773596)) (node (lf 120407194837147) (lf 811075) (lf 2097384) (lf 12080472116)) (node (lf 55528894341157) (lf 1008921229322190992) (lf 3440927) (lf 55528894341157)) (node (lf 7449485359) (lf 105181121531399715726917660) (lf 3457381) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 53332689936415) (lf 3391869)) (node (lf 99516071190675) (lf 139101174472877) (lf 16980484301) (lf 125354929586206)) (node (lf 35736342749213) (lf 712775) (lf 1153060609606910172) (lf 1925187)) (node (lf 2751782949) (lf 119311307415701) (lf 3178813) (lf 2751782949))) (node (node (lf 1630343) (lf 1466515) (lf 9445746397716005191888) (lf 98965710602256)) (node (lf 7822230220957885309074) (lf 12953575599) (lf 1153052362330144976) (lf 14362632278)) (node (lf 106113677910173) (lf 1794243) (lf 2105537) (lf 125359358771296)) (node (lf 10994736881380318609442) (lf 123709622509781) (lf 3260747) (lf 10994736881380318609442))) (node (node (lf 86321394720901) (lf 3557105689) (lf 1062977070778040516) (lf 116558433779736)) (node (lf 1261025489527668744) (lf 141300197744817) (lf 2056371) (lf 123156577386536)) (node (lf 303139) (lf 7449731087) (lf 3326223) (lf 303139)) (node (lf 90673421238059478307602444) (lf 53332555816989) (lf 3277149) (lf 90673421238059478307602444))) (node (node (lf 7674638256168252850312) (lf 68723839311917) (lf 1908905) (lf 117658213859356)) (node (lf 51129237069845) (lf 1859779) (lf 2056315) (lf 13087801408)) (node (lf 125906229469349) (lf 5704933395) (lf 3309863) (lf 125906229469349)) (node (lf 7449468943) (lf 121510733455517) (lf 3424615) (lf 7449468943)))) (node (node (node (lf 13221568645) (lf 106114751733905) (lf 6376054815) (lf 3359103)) (node (lf 86321931657349) (lf 139100905971869) (lf 1957999) (lf 11274616867)) (node (lf 35736342749201) (lf 5436383241) (lf 1153060608667254972) (lf 16913031292)) (node (lf 2751766537) (lf 972894631594852500) (lf 3408193) (lf 2751766537))) (node (node (lf 22541666230281) (lf 3557072917) (lf 107598678076773038304280644) (lf 117657408552976)) (node (lf 10671562887) (lf 12819226783) (lf 1153052362061512880) (lf 15302156388)) (node (lf 123708011454623) (lf 7315529805) (lf 3187075) (lf 15301697636)) (node (lf 1925293) (lf 15101272277) (lf 3375445) (lf 1925293))) (node (node (lf 1171471) (lf 4228358203) (lf 1062977070777794724) (lf 10201423896)) (node (lf 14563942553) (lf 1153027620231151792) (lf 8389566565) (lf 138549740404776)) (node (lf 1351843) (lf 1712209) (lf 3522841) (lf 1351843)) (node (lf 12684992677) (lf 68725987057749) (lf 3440993) (lf 12684992677))) (node (node (lf 1269907) (lf 68723570745373) (lf 1007723) (lf 15771861020)) (node (lf 121506840682637) (lf 6778691653) (lf 1007675) (lf 125357211287616)) (node (lf 125906229436549) (lf 14698586323) (lf 3244331) (lf 125906229436549)) (node (lf 11745419407) (lf 139103053717709) (lf 3309933) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14923a4c317074d 0xdcc1d4474b89f2 0x77c0f081028e9b 0x142426483888e9f) (w 0x1d4e26485248ea3 0xeb23aac6190bd5 0xa4412447578826 0x1d6e31085c88eb3)) (q (w 0x1d7e1d6875d8b4e 0x1d8618b846f0646 0x17743b1c6190c2d 0x1d9e21685090ecb) (w 0x15623b4c48b07c6 0xdcc1c6476b8eb6 0x1dbe310861e8edb 0x143429287718c2a))) (q (q (w 0x149a3b9c4f9083e 0x1bb23bac5530c3e 0x1bf23bbc6f30926 0x1c123bcc52f0a5a) (w 0x1de63bc873d0a72 0xad615a82bb0395 0x159215dc43908c5 0x2a41ce45658c32)) (q (w 0x172431085be8ef7 0xdcc1d3838b0efb 0x53409d86948eff 0x1e0e31085da8f03) (w 0x1e16218861f8c3e 0x181e2a9860709a1 0x1e1e2fc86050b9d 0x14a23c4c4cd0885)))) (q (q (q (w 0x1e2e2fb854d0c4a 0x17743c6c6190b81 0xdcc215838b0f1f 0x1e0e3c185c88f23) (w 0x17942f14793874e 0xb3421885a10bc7 0x1e5e27c85208f2b 0x10ca3ccc60f0b85)) (q (w 0x1e6e2e0854b0bba 0x72a3cec4f90a45 0x57c0b981770e82 0x1e860b981ca8f3f) (w 0x1e8e33680a90ce9 0x147a3d2c2170395 0x17642dc47a78926 0x160e0db83290b06))) (q (q (w 0x2743d4c2330491 0x1eb6149851a8f57 0xe2e1c584c50721 0x3e42b3854d0b86) (w 0x15242c240f987c2 0xa7c28d4567836e 0x170e24c81ca8b0b 0x1e8c05080a30dcd)) (q (w 0x1ebe11782488f47 0x16323d8c1d90395 0x18142e2458d8c32 0x110c1c787b38bde) (w 0x1ede14f82488f6b 0x1e6c1c847b9815e 0x1e6e2f285c68723 0x1b823ddc3df0cc5))))) (q (q (q (q (w 0x147a3dec6eb029a 0x18842f947bf8912 0x14923e1c5e90f83 0x124c25b47c589fa) (w 0x1f2626585248f8f 0xea23e5c1db0395 0x28407247cd8ea6 0x1a3c00a47cf8286)) (q (w 0x8bc3db46858d0a 0x50c14c82e48d1f 0x1f46307861a8f6f 0x18fa3e9c3e70a19) (w 0x13e428647d58416 0x1f661e8850c8faf 0x3923edc7710a15 0x10441d347dd813e))) (q (q (w 0x1f8609186468fbf 0x18943f1c60f0b99 0x16ae30785aa8fcb 0x1fa619287e78bbe) (w 0x10c31547eb8862 0x1fbe30685408fdb 0x72a2bfc0010afe 0x16d23f8c28b053a)) (q (w 0x1fbe19480010fde 0x14323f9c4890a15 0x14323fac54b0c2e 0x1fe621987f78eca) (w 0x92a3d0c7a10495 0x17243ef47fb845e 0x1ffe2df87fd8aa6 0x20062e086190b51)))) (q (q (q (w 0x72a401c04b0369 0x1492146c28d0542 0x106421882a18c3e 0x15242a34805855a) (w 0x15263ad86148a8f 0x1ea22e8c5e50ba1 0x2ac34747a98132 0x1434163874a900f)) (q (w 0x176c30a8625085a 0x17242e685530a9a 0x138427c8373074e 0x24c1c642c787be) (w 0x110a2a9c4e907c2 0xb82404c16b08e2 0x1e4c216480b8566 0x203617f86fe8f27))) (q (q (w 0x10b23fbc7f70859 0xee4276480f8f06 0x15462a8855e9023 0xb9417182950569) (w 0xbfc1c4455f826e 0x2056046866c9027 0xe2c40bc7990c35 0x116c24482f90a12)) (q (w 0xe3240cc4e108b2 0x186c2e3850d0992 0x163c2c8854d0a9e 0x150c2a080008a9b) (w 0x150e270854c8a83 0x15361b987ff0719 0x153e0fe81f905bd 0xc8a2c7c36f096d)))))) (q (q (q (q (q (w 0x99c28645c788e2 0x104420c86928fff 0x171e02285c69037 0x142240ec2ff0dd9) (w 0xd7c25d481f8686 0x208e11782469043 0x6da412c3650c6d 0x5ec411457f8afe)) (q (w 0x20a63f38432904f 0xc8a415c2f908b5 0x16d4194482d808a 0x20be14181ca8b6b) (w 0x932418c2910f5d 0x72a419c44302ce 0x1e82144c29b0512 0x1e8624384d704c6))) (q (q (w 0x185c1c484c90a19 0xc822a5c54b0b82 0xe422e0c4330fce 0x1d542d4461787c2) (w 0x20de0138248906b 0x13ba41cc1df0491 0x14bc277483b8a56 0x16b630285ac907b)) (q (w 0x24440a483f8aba 0x2006400838e902b 0x210609881270cdd 0xe22421c78d0ab5) (w 0x14f4000484587ba 0x20426e453d8a7e 0x211e1b987de8a7f 0xb1a424c3e10859)))) (q (q (q (w 0x10443c942c78822 0x213612c87029097 0x18f2427c3b909e5 0x1e0c218485180ee) (w 0x104436a4853875a 0x215e1f0866a90ab 0x21661f0812b1095 0x216e27483e10a99)) (q (w 0x216a42ec3e10d01 0xf04279485b8126 0x12fe29584be90bf 0x138c13e81190fed) (w 0x218e3f183a690c3 0x20ba432c5cb0755 0x77c152482f851e 0x21a6040838290cf))) (q (q (w 0x21ae22d834d08b1 0x17a2436c3c309e5 0xab4292486f8c42 0x205c2864871883e) (w 0x1ae0ff806a90e7 0xb9405581d90301 0x5241488249048e 0x110c0cb846690eb)) (q (w 0x16bc2f285f10bf6 0x1bb4191843909ca 0xc5c239846f103a 0xefc37486e710ef) (w 0x11427884ef0776 0x21e612b86e10a72 0x5ec43ac8750169 0x924411802700f6))))) (q (q (q (q (w 0x21ee117882f0396 0x121438d886909b9 0x34a434c4870672 0x21ec43ec011001a) (w 0x13c41dd83bf10d2 0x14e415c82b3056e 0x11cc406487b845e 0x172431085a70646)) (q (w 0x1be41b983170756 0x13c41dd83bf0df6 0x107c1d6487f89de 0x14d443f4881862e) (w 0x94443d846f008a 0x3540ca8879045e 0xb84108882e90f3 0xfb43b6487f85c6))) (q (q (w 0x221603d80b49107 0x91a443c3bb09e1 0x77428c84d703b2 0x1dae3b580d69113) (w 0x1564445c08301ad 0x21ce439838c911b 0x224627c888f87da 0x19403b489389c2)) (q (w 0x225e1f6838c912b 0x942421c84301ad 0x13c244cc22f10f6 0x6f4160489b877e) (w 0xadc0e5489d8372 0x1400180d2913f 0x6040ef87ae9143 0x60e450887d0306)))) (q (q (q (w 0x17b2451c539110d 0x229628587d18fa2 0x229e37088a30dd1 0x234302855d01ad) (w 0x68433b8579022a 0x1fec12481670522 0x35434980d300f6 0xb840fc882e822b)) (q (w 0x93c08a813f05c6 0x8bc0b08185006a 0x1c8427784690e66 0x221c2788045077e) (w 0x20dc41141158a72 0x221a454c22f106f 0x45437d88ab8a6a 0x45643c8257114e))) (q (q (w 0x139417f8789071d 0x22be2638508915b 0x173430786250e95 0x138404688909163) (w 0x1d343be838c9123 0x23420f86649167 0x220434848b58e9a 0x15742e780d7116a)) (q (w 0x1140d085790c0a 0x34c03d87fb02ce 0xb8c1488113027e 0x3540fc81fd0a9e) (w 0x13bc23483a5030a 0x68629c84f1077e 0x15761498747105d 0x5840ca81a10325))))))) (q (q (q (q (q (q (w 0x17942fd41a1806a 0xa1414a81ca8af3 0x65401a81928bcb 0x20543b545fb82c2) (w 0xefc20f86e70e9a 0x1a2431b803f09e2 0x44c0a4813f029e 0x17ec0fc81fd05c6)) (q (w 0xfe0d0853904ae 0x21da0d0c2f908b9 0x13c41df86e7008a 0x17ee29c825709de) (w 0x20343b5c4e5071d 0x1e1c1d548778dfe 0x119c2bc85ae916b 0x10e402283170646))) (q (q (w 0x11a423986ff101a 0x6142bcc53509de 0x14d427845af807e 0x1be445cc3bf116f) (w 0x21e408a803f0b5e 0x8c40c08246807f 0x20fc06b4115837a 0x20fe0f081088b5f)) (q (w 0x21e625084a30b05 0x119a45dc3ed0fad 0x1d7419148bd899a 0x118c26683ae8ebb) (w 0x1df41d543af862e 0xdcc18b876d117f 0x22da460c3ed0edb 0xfc32888c38786)))) (q (q (q (w 0x39400e824a918b 0x67423348c7814a 0x18642d485f50646 0x10e417f88090bd6) (w 0x17ae29c84ee833b 0x1792404c2ff0885 0x232617182e5056e 0x84c0e585e51015)) (q (w 0x110a405c8c90436 0x169c2f48323033e 0x119c0cfc5f30c42 0x6743278899030a) (w 0x65421c84e505fe 0x11cc32e419d862e 0x19642f58469033a 0x13c41df8657110e))) (q (q (w 0x183c2f6419d8a72 0x14443e884408bdb 0x144626f848d02d2 0x118a2f9c4890a31) (w 0x24c3b6478b8f16 0x86c15a48cb89d2 0x17e2466c2e105ca 0x9fc28845f98c0a)) (q (w 0x14461f688ca84ff 0xf0c465c53909e1 0xfc462819d119f 0x1cd420f869c807f) (w 0x183c2e683a8918b 0x18142f748d18c4a 0x92413088668bdf 0x7e417146058496))))) (q (q (q (q (w 0xa3c41782b510cf 0xb9410c82b491a7 0x19410348d585c2 0x20bc46982b50422) (w 0x922469c8d5051e 0x20c28d88d789ae 0x23661c4838f07a2 0x59c26b85f3088d)) (q (w 0x72a223c24d0492 0xb9415982b70436 0xacc0e545f385c2 0x1f963f2874c91b7) (w 0x237600d801d0499 0x146245ec8bd074d 0x21bc2e448df8926 0xc5c17f83ab0886))) (q (q (w 0x7ec3d8486f8872 0x92412682310f63 0x2a41cf48e185ca 0x151e2a3800091c7) (w 0xc9a0eec1dd08b9 0x84c41748e58086 0xb8c15b882e91cf 0xab43b948e985ca)) (q (w 0x23ae0e182a48ee7 0x432476c17f0495 0xe3c1c480f781ee 0x188430785bf0ade) (w 0xbfc1d485c90b9a 0x9422b7c4e506e6 0x10e423242018402 0x20e641c824a8b93)))) (q (q (q (w 0x1dca400c8010645 0x23be13c83ed09c2 0x168a449c2791125 0x18a416685a38b4a) (w 0xc5c21c846691e3 0x107c468887091e7 0x35a47bc4f911eb 0x1734440455b8ab6)) (q (w 0x15e22e6c6250c1e 0x230c328803f0336 0xeec37d83bf0df2 0x15e6465819b916e) (w 0x1ec12584730305 0xb8c01a813f01a6 0x22641dd887b09de 0x8240ca85790a72))) (q (q (w 0x66c11788c3007e 0x60e1b98890807f 0x23cc17f84e5033d 0x11cc32e83170872) (w 0xd4128419b88d2 0x65c272886e833f 0x11a4239819b0cba 0x13c41df865706e6)) (q (w 0xfc12c88c309de 0x15e630785f68337 0x19620cdc5350335 0xfc12c819b1156) (w 0xa1c0e5403f9186 0x24c44b419b852e 0xdcc45945f789d2 0x21ee46885248c1f)))))) (q (q (q (q (q (w 0x218a448c01f073d 0x13c2431c625083e 0x23c443848978786 0x15c244cc2ad09f2) (w 0x1f6c3a545718b4a 0x22ce06086888fb7 0x193c12c85fb0dc1 0x964453803f1186)) (q (w 0xfe01f88c30c9e 0x94c12b819d0ca1 0x21c201fc8c3007e 0x239c2f9419d89f2) (w 0x86c17245fb91d2 0x134c22e48a7851e 0x135c240851891a3 0xa4c170824911c2))) (q (q (w 0x239e17f874291c3 0x602474c41f0e95 0x1aa47cc02303c2 0x57c47c40338066) (w 0x140e243850280d7 0xc6a253c483094d 0xbdc21d431b85e6 0xe0e17a83828877)) (q (w 0xc3a186c2f10619 0xbc4188430f85e2 0x64e0b081928623 0x1ec20c0c15f0301) (w 0x2843ac47b182be 0x124623c84908eb3 0x62a247c479091d 0x55c0b8418b82b2)))) (q (q (q (w 0x23ce23588f282e3 0x452444c29d1111 0x4f446a4115838e 0x1da626f876891ab) (w 0x21e2430c3e710c1 0x4f4469487988f6 0x62a2800091a7 0x6da2a2c57b036d)) (q (w 0x16040db457b8afa 0x75e2c381d6836f 0xca22bec5b10651 0x16dc19445818b66) (w 0x16c62dc83288b0f 0xd1a194c5bb0651 0x182426843478b7a 0x134630584d08b67))) (q (q (w 0x75a2b5c6210ad5 0x18641a341d78c32 0x16ce30c85b2868f 0x15122b4c5a50ad1) (w 0x18442be45458c22 0x15ee309857a8afb 0x15ca2c0c6130b01 0x18342ca45738c1a)) (q (w 0x6de30181b68b2b 0x22c3c6030b0d 0x17642d840018bb2 0x155e2cd85568b4b) (w 0x158a2bac59b0ae9 0x166c2aa45638b36 0x16262cd85888aab 0x522cdc71b0029))))) (q (q (q (q (w 0xbd400a43318662 0xbc6178801485eb 0x522d8c6ab0029 0xb9c00a45b78e32) (w 0xbce179801485cf 0x5217bc2f70029 0xcdc00a432d865a 0x16e63688014866f)) (q (w 0x522ddc7150029 0x1bdc00a45bd8e12 0x180e38f80148bb3 0x52304c70d0029) (w 0x1c4400a460b8caa 0x184637280148c1b 0x52309c63b0029 0x4c19d40158ce6))) (q (q (w 0x1866357833a8027 0xcea004c0090675 0x1b1430c400f801e 0x166e362859a8677) (w 0x16c221dc1650875 0x1b0c2db45b182aa 0xb9e35682e68b6f 0x16e217bc16505ed)) (q (w 0x1afc2dd45b98d42 0x16f635985bc8b77 0x180a2ecc6a90bb1 0x1adc30446038d92) (w 0x182e325860a8c13 0x1842306c6bb0c19 0x18cc30946118d4a 0x5633480148c27)))) (q (q (q (w 0x21ba30cc1231009 0x2f42ec462188d6 0x740c04633818a 0x94231dc24b1072) (w 0x8cc12546558c0a 0xd0c2c1467382ee 0x1104221847903a2 0x1aae0ba824a8687)) (q (w 0x2f42dc46ad845e 0x2f430846af818a 0x86446d46c5818a 0x1b4617282e10422) (w 0x1c2372c2b705c5 0x91a37bc1fb0406 0x45608a8231004e 0xb8444481fb0396))) (q (q (w 0x1102384c8e105ca 0x137c3aa8763115e 0xddc1ba87ee8e1b 0x1c46046838a86ef) (w 0x1c561f0808d0721 0x20ca38cc829064d 0xe2c1c48083099a 0x1c6e3c6875509ca)) (q (w 0x15fa38fc3b909e1 0x1c220c3c1870312 0x78c0c0457f8526 0x135c1238249004e) (w 0x922384c51f0a36 0x72a08ac231022a 0x1f1210cc2190422 0x103421642318816)))))))) (q (q (q (q (q (q (q (w 0x1fbe30f842c8f8b 0x20161e9840b0462 0x1f12414c40b0859 0x1d4c1c647c587a6) (w 0x17742ed878d0ede 0x140428d4833885a 0x20a61eb882890df 0x222631c81350cdd)) (q (w 0x1762457c0b10739 0x236e004800f0026 0x23e602282ff064d 0x1a2a157c2af0a49) (w 0xf7c21948fb819e 0x11fc285874491fb 0x165c14048ff88f2 0x13ee27d850c8503))) (q (q (w 0xba41c4426f84de 0x127c25e459785da 0x15f42fe84909203 0x24160e8890388f2) (w 0x1a02483c26b09f5 0x1eba484c2930522 0x10e421f490b8526 0x243e1498822921b)) (q (w 0x175c043808507e1 0x2162da85870a82 0x1482488c3451209 0x1492489c47f08f6) (w 0x10fa48ac2a909fe 0x122428b4345868a 0x24660228324922f 0xc9a48dc02b05e1)))) (q (q (q (w 0x2c4301491d86ca 0xa4c364855c923f 0xdf405783a08abb 0x246e0af891a9243) (w 0x10fa46dc70311b5 0x72a23ec47908fa 0xda403a4923822a 0x17fc247492580ce)) (q (w 0x3c30449278b4a 0x24a639980130012 0x1f5a3f3c7e7064d 0x1fa4219492b84ce) (w 0x245648a85828fd3 0x248a496c3750711 0x2bc3d749238fe2 0xa9c16f492f8522))) (q (q (w 0x1fdc419893184ce 0xd2c187493389f2 0x1404e839d073e 0x24de3f7874a926b) (w 0x208a49cc4190d39 0x24ee403829f0302 0x24f641188a90301 0x72c3f884990a31)) (q (w 0x250627c87f6927f 0x2418749438832 0x105420585b4928b 0xf840468832928f) (w 0x1dd63ba85da9293 0x252e1be83b90739 0x234c43f8205105d 0x10b243fc13d11aa))))) (q (q (q (q (w 0xf9c21648d387be 0x86c10981ca929b 0x58c0af8246929f 0x254e4a782de92a3) (w 0x523f3c7e70851 0xb924aac0af0162 0xa444a84957844a 0x27417946698cd2)) (q (w 0x255604e895492b3 0xe3221dc4850875 0x256e216878f8f1e 0x1fec411829f0169) (w 0x257e3b7852292bb 0x14824b0c5e30859 0x9224b1c42d0c3e 0x254a4b2c0af0512))) (q (q (w 0x10448e4953822a 0xc841aa8430923b 0x122c21f496786c2 0x1d424b4c4df05fa) (w 0x1e3426f848b0606 0xd4423147518ec6 0x105c218496b86a6 0x25b60c68250882f)) (q (w 0xe2a0b8c1d302e1 0x142a182c305011e 0x24179496f84ea 0xe7c1fd83f300f6) (w 0x3ca1fdc0370736 0x104c3fb407f80fe 0x996132850292e3 0x1a3a4b9c3bd09e1)))) (q (q (q (w 0x14dc27a49758142 0x25e618b83ac92ef 0x4bc4bdc3650861 0x1dc00c805c92fb) (w 0x4ac424401980ea 0x1d6264874880bb 0x15ba424c52d09e1 0xf0c424497f883e)) (q (w 0x66c4a786e49303 0x1b522f9c5f3050e 0x23b435746e5818e 0xac0c04983845e) (w 0x261e0608686930b 0x1d224c4c0a70d5d 0x14e444d498b8eb6 0xea41b8839e931b))) (q (q (w 0xf4421585db0eb6 0xe8c20983650242 0x12400f86870c6a 0x31c35780c10daa) (w 0x39446186d7131f 0x262c2ed49899312 0x3924c9c4291323 0x1d6c4bc498f931e)) (q (w 0x265e21685db132b 0x1b5a217c765085d 0x1d961d288c310aa 0x1b5c06184190d0d) (w 0x230c36b88551186 0x1dbc03a88709333 0x10b436685db0eb6 0x30434384f10a6e)))))) (q (q (q (q (q (w 0x1b5c1ce83d10226 0x26664cc89891186 0x1b7a4cdc9910861 0x304343852b11ee) (w 0x26464c8842c933b 0x2674366499f87a2 0x14dc4cc84f106e2 0x26224ccc6e509e2)) (q (w 0x21824c4c99901b2 0x188a4ccc41909f2 0x9f43a584f90fea 0x14c42f947f587ce) (w 0x267602480e48be7 0x4843358635013e 0x1abc06086870232 0xdcc4c849a18226))) (q (q (w 0xf7c06386d510aa 0x14bc27849a39342 0x1b5c4d186df134b 0x268e4c486d31186) (w 0x1d324d3c31710a5 0x26ae2df89a98eb6 0x1b644d6c47309e5 0x26be1b9838f05fe)) (q (w 0x20c07280490d5d 0x154c3358141135e 0x269c1b286351356 0x16fa2a9c37309d2) (w 0x14ac27849ab9316 0x1b4c2a986e4935f 0x230c36b81231312 0x1b5c20c89a30d9a)))) (q (q (q (w 0x1d622a9c9871186 0xbc46e85b90466 0x26423acc7cf0522 0x1b5434383730826) (w 0x1f3e06380c11342 0x1a3c3e783df0dbd 0x28436988c30dae 0x1f3a4c4c5530d96)) (q (w 0x1b4c36b866b07c2 0x267a3e7c9891186 0x238c1d1898986e2 0x31c01586d510aa) (w 0x4ac117824b0d5e 0xa4c14f86cd0cd6 0x1f3c05488c30dae 0x26124d0c5530d96))) (q (q (w 0x146447181e308aa 0x92412684d709b6 0x1b2c3e780a91342 0x2a43d749858aa6) (w 0x26862a986cb0f9e 0x136c125802b0d5d 0x2684289877b0746 0x1b2c3e780a9130a)) (q (w 0x114c0c046af8aa6 0xc0c949858056 0x18140e1818104a2 0xe8c08082a51306) (w 0x1b5c42f898f130a 0x8bc41c824b0492 0x1b2c3e788c30152 0x16e24c1c6af0aa6))))) (q (q (q (q (w 0xb7446380e5005e 0x2a426d83810492 0x13742268180931f 0x1136117824b1072) (w 0xac07282dd0499 0x101c1e5844d003e 0x263c471877b0696 0x2a446189830eb2)) (q (w 0x1abc2a986cb0f9e 0x20e40c043cb89e2 0xdfc1d0444d8496 0xdcc1ef899286ff) (w 0x19ac15387f48aa7 0x17ec46482e30d96 0xd9431a814b044a 0x1a8436e84e10aa6))) (q (q (w 0xbfc3c845538a6e 0xf8404983650db2 0x19ac31a84730d96 0x50c0a584ef1216) (w 0x1b7c2f9811301c6 0x1b5436988550aa6 0x1b741de83c10a6e 0x230c36b83cb0d42)) (q (w 0xdcc27b887a8aa7 0xbfc4d583888d5f 0x124c36c875989ca 0xdcc28c851b07a2) (w 0x1abc15689868ef7 0xf0436a86d30ef6 0x154c36683cb077a 0x1abc1de88548d5f)))) (q (q (q (w 0x1abe1e588c30dae 0x1dee1c7823f0885 0x1dea357c52b0d5d 0x1dee272878d0eaa) (w 0x172a3c8c4e51025 0xbfc21c87cf8ef6 0x11a423986d90e92 0xc5c42547f589de)) (q (w 0x19ac409c3e10256 0x1d943fa86cb053e 0x1b3446186d70a56 0x1b4a357c6af0aa6) (w 0xf2c35787658782 0x1abc1b987648d5f 0x110a357c6e50796 0xb1a372c5c50bde))) (q (q (w 0x11cc2774765862e 0xf043b286d28feb 0x1b7c1e583bd0daa 0x1b5c2a986cd0d5e) (w 0x7e403843cb9186 0x246c1d0406580ca 0x1a1c1b880c9019a 0x154e27c88710752)) (q (w 0x2bc3fd894b0daa 0x10b41e883e70cd6 0x177431188d30da6 0x95436581310b96) (w 0x802357c3cb0c9a 0x3342dc4201840a 0x1b64343817f0192 0x81626284df11ee))))))) (q (q (q (q (q (q (w 0x21e40bf848d0db1 0x14843a585b90552 0x174434386270192 0x1b3c34f83a911ee) (w 0x85425d417f89f2 0xe844c2897d0c6a 0x334343484b8ff6 0x212c1b888f702fe)) (q (w 0x13e4102850b0912 0xf8c1ea86af0ec6 0x92413388390ff6 0x1b7435089650402) (w 0x1b54218835f045e 0xf9c33580af1296 0x4c412a86cb07a2 0x154a0bfc3cb0c9a))) (q (q (w 0x5fc2ed875b0ede 0x2bc3fd894b0daa 0x1b2c1e883e70cd6 0x5fe1e5864d04aa) (w 0x252c2a9c2050da9 0x213c2a9484b8ff6 0xfdc28184dd0892 0x8bc12482a51096)) (q (w 0x6e416185050386 0x11263fd84df0db2 0x1f5c224837d0aa5 0x8bc3fd824904ce) (w 0xf2c32682550d96 0x1b5410287d68893 0xa9406882791046 0x2c405785b90cd6)))) (q (q (q (w 0x6e4282844900f6 0x95436582c30386 0x25c2102c3cb0c9a 0x1a1c4c884c50992) (w 0x112606580c90daa 0x5fc35787630409 0x1b6426f87d6840b 0x19ac13c80b111da)) (q (w 0x1b7411786a112ca 0x4c422485b88aa7 0x1a844b2866b04f2 0x8142a986dd045e) (w 0x1b2c357876302fe 0x11261e5864d04aa 0x1be03780710c69 0x14c16680d70412))) (q (q (w 0x179c07d85a30aa2 0xa9c302842d0106 0x334017825102a6 0x109c22480350062) (w 0x1abc2b285050262 0x2594335827902fe 0xb0c11786a1040a 0x193412a86cb0dba)) (q (w 0xa9c474417f8796 0x33436a82510d0e 0x1b2c11780d1006a 0x234c2ed876f04aa) (w 0x1934098817f0da6 0x24ac12442058796 0x1d8c12a86cb045e 0x1b4c1ef84e10d5e))))) (q (q (q (q (w 0x11261e5864d02fe 0x16e426487ff1151 0x1124041807b071a 0x1d8c3c682550d96) (w 0x13841e5864d0d5e 0x8140bf86d307be 0xb340a9806e82ff 0xa9c15f820303f6)) (q (w 0x1be02980390586 0x54c03880410c69 0x7e43a686d5019e 0x1be037825103fe) (w 0x35c07d803900a6 0x168c2a885690eb6 0x23421685e70bb6 0x1a3c3358131084e))) (q (q (w 0x8bc12487f104ce 0x1a840bf86df0dba 0x193412a86cb0586 0x144c4a542058796) (w 0x265c36a44498e3e 0x1b4c11782490892 0x5fc36f8131040a 0xf2c32682550d96)) (q (w 0x9440c288f2840b 0x173c15f86d90bf2 0x145c1d480d308a2 0xe8426a83710702) (w 0x20e43fd84ef130a 0x1b5435086dd0fe2 0x1b2c11782490892 0x14ac1e5864d04aa)))) (q (q (q (w 0x8141e883e10da6 0x954365868f0cd6 0x5fc36f83cb0c9a 0x2c404e85b88893) (w 0x35c03780fa88a3 0x168c2a885690eb6 0xf8421685e70bb6 0x8433582670fe2)) (q (w 0x1b7440388a90036 0x8bc09884270d42 0x20c0bf86df0586 0x1b2c22484510da6) (w 0x861e5864d04aa 0x1124010807b0b71 0x1be117819e8043 0xb0c49e80cd1139))) (q (q (w 0x11cc3e340fb80de 0x149c1af849f0a56 0x17442ed86270862 0x34436a874d0eb6) (w 0xa9c098824501f6 0x1b2c1c2895d00de 0x19340bf86df04aa 0x8400580030796)) (q (w 0x1a3c42b820481f7 0x193412a86cb01f6 0x3ee0bf86df0796 0x67e1b280770c69) (w 0x262a102c52b0fe9 0x10c430c85db0992 0x248c0fd819e8893 0x2274224835f040a)))))) (q (q (q (q (q (w 0xbc36a868702a6 0x1b740688031019a 0x1bc09884270d42 0x3ec36987b90042) (w 0xb0c117817f0dbe 0xf2c32682550d96 0xc63e088f28043 0x1b5207dc35f0979)) (q (w 0xbfc388417f8e3e 0x114601a8192833f 0x13843a4817f0da5 0x8642af417f898a) (w 0xd42dc4285850a 0x10b226ac25100f6 0x154e27b82a18542 0x1a1c313811d12c1))) (q (q (w 0x159615382b90e96 0x7d42bd859304b5 0x1b6c34f89630e96 0x10b42ed876f0042) (w 0x13e43fb876703aa 0x176c3b7874b04be 0x15a627c87f7085a 0x51c31a804101ad)) (q (w 0x14dc1e5864d05c2 0x19ac13385e70aa2 0xf2c3268565085a 0x1fdc2b4827d047a) (w 0x8f601086cd09f2 0x1b3411e853702fd 0x10b42ed875b0042 0x2444a986ca82ff)))) (q (q (q (w 0x1d4c1c58299054e 0x67c3c882ff0cd6 0x25e436a871f0da6 0xf2c32686a10dba) (w 0x1b3410286d90a5e 0x1dbc0bf86df0042 0x17742ed878d0eb6 0x227c16f417f885a)) (q (w 0x146c25784990a02 0x1b7c33582990a3e 0x1a8436e83df07c2 0x84366853707a2) (w 0xadc2e1851e847b 0xb7a2b2c2b305a2 0x240a257c51f095e 0x10fc22181d383a6))) (q (q (w 0x169c2ed85e912ce 0x19ac1eb83e5132a 0x17cc2b284af0532 0x1a8436786dd09ce) (w 0x1c7c36a843907a2 0x14dc0bf823d0da6 0x141401086cd08d2 0x12be149870887cb)) (q (w 0x14dc1e883e50d96 0x5fc21e80210d9a 0x18d42ed897c87cb 0x1b744058147132a) (w 0x14dc1e5864d0d42 0x19ac2b2c0210d9a 0x1b541f286df07ce 0x14dc11e86d30e3e))))) (q (q (q (q (w 0x8f60bf80210d9a 0x164c12d808b01ad 0x10c418f83610b02 0x26541eb85590bb6) (w 0x1b6c36785650cd6 0xd0401083cb0c9a 0x1b4c38f86d502fe 0x1b3429b823d05fe)) (q (w 0x14dc277408b8042 0x22c01086cd02ff 0xeb43c384628117 0x96e29b87f4847b) (w 0x84366808b0db2 0xeb43c384668117 0x3ea18fc251030a 0x237403940fb893e))) (q (q (w 0x1b321ebc2030302 0x23521f2c0210a6e 0x49c33583e5050a 0x474343812f0c6a) (w 0x1a841e5864d0116 0x8601086cd0dba 0x11ac045c2ff0f69 0x1a1a142c4e50872)) (q (w 0x8442a8419019e 0x20dc26a87ae8043 0x263436b43e5845e 0x60c32644d58042) (w 0x14e444386d50796 0x135436980210dae 0xa44149866b0dbe 0x23406b418384ce)))) (q (q (q (w 0x52431a866b0082 0xf2c3268113029e 0x26a20a7c0210dae 0x53c3438559083e) (w 0xb9401086d7027e 0x208c1f282b30f62 0x1b7429c88870daa 0x4fe0c180210dae)) (q (w 0x1b4a0a7c2b30f61 0x189c3a5413f827e 0x53e0a788228307 0x4fa01bc0370769) (w 0x4fe01086d7131a 0xf9601088cb0dad 0x10e418b877b10c9 0x11a423986d905fe))) (q (q (w 0x1b4c1dd86d506e6 0x8436b85391136 0x14e4277813f0d96 0xe3a09fc0210dae) (w 0xf9226ac373117e 0x59c310413f827e 0xbfc26a80830ff6 0xf9618b837309ca)) (q (w 0x1b6214dc29b104d 0x226c36983e508e6 0x8436b88870daa 0x1b3412a86cb09de) (w 0x4fe1e5864d027e 0x8bc128806f0325 0x159605588ec8797 0x8436b8535027d))))))))) (q (q (q (q (q (q (q (q (w 0x4fe17f838a8043 0x15a61cd80290739 0x165a2bdc04d0fb9 0xe2a2c0c3df09c2) (w 0x1722c9c08d07c2 0x13e4303405d8822 0x170e14c851e8b73 0x211a2f3c2990a35)) (q (w 0xe7a303c5bf0eb6 0x10b231ac39d0696 0xee401b46878246 0x14d4276403786fa) (w 0x1162357c3bb0d43 0x47421646cf8926 0x14d423b84f48db3 0x1ed63c285268e23))) (q (q (w 0x1661b5805900f1 0xed21b5c4130859 0x31c385431b8636 0x1604102871c8f73) (w 0xf0c1e0870f0e0e 0xbac1d585cb0f1a 0x31c38589ad05da 0x1f761e084f08f8f)) (q (w 0x212e21f83d1122d 0x13dc42ac23b0b65 0x59c3fd85170dc6 0xf44041871d0912) (w 0xe3c2c0843f0886 0x1f7438384e50b2e 0x160617782e905da 0xa9c2d98229063d)))) (q (q (q (w 0x1c7426f874b09f2 0x174431385810a56 0x17a420887df0b96 0xbbc17682eb0b7e) (w 0x11ac17682eb0ffa 0xbae3dc87c70e26 0xbae17588c30e1d 0x217a177c0a90495)) (q (w 0x14dc3ee458188ee 0x1c3e0bb87fa8b2f 0x3c00480130b79 0x2942de47b98e52) (w 0x27c2de47c7812e 0xef42794095812a 0x1e923fec473013f 0x66419147a5841e))) (q (q (w 0x13b242bc8f3062e 0x13e43b34865877e 0x19ba43dc4e107be 0x7cc0c5489d853e) (w 0x92a0c5c46308ce 0x258a0f9c22f015e 0x18ba44fc3df09f2 0x1f8245fc1330246)) (q (w 0x14c428f47e18262 0x152a48bc29911bb 0x4c305492387be 0x24ae3308009001e) (w 0x254e013801b0359 0x1f4e27c827d0fa5 0x10c24aec27b0a19 0x14624b0c3650242))))) (q (q (q (q (w 0x1d324b3c4d30532 0x104426889718ba2 0x25e60ae815b06e6 0x1ac4310c3730c41) (w 0x260e0ab85351136 0xc5c47987870759 0x262e35c8411130f 0x1fda4c1c1591306)) (q (w 0x199a4c7c3e704f2 0x137c4c1499392ca 0x2bc38789838d7a 0x234c1f386b10cce) (w 0x840988411085a 0x6344c948d384b2 0xb143eb825107ce 0x1d2c35884c5054e))) (q (q (w 0x1d6c3b7874d0752 0x234c2ee85db0ec6 0x104411786c102aa 0x16c2469c2590042) (w 0x264e454824900f6 0x1bc128818d0fe2 0x265e11786c102aa 0x1af24d0c9530d59)) (q (w 0x1ad423a841f130e 0x56401780d10366 0x107c0ac89869347 0x19cc35a89a98d7a) (w 0x268c2d880cb00f6 0x29447646739342 0x31405e85b11343 0x96432449ab845e)))) (q (q (q (w 0x25fc35a49b19356 0x21241df88870d62 0xd94318497f8a5a 0x1fec31d802300e6) (w 0x16c422480a506be 0x31c06280bd0d6a 0x1ae420c82590c92 0x24ec333811712fe)) (q (w 0x19cc34f89b10d7a 0x80c0fd86a70d06 0x6e415b82bf03fa 0x1a0a318c2a7045e) (w 0x34435a80cd1352 0x8bc124807b0b62 0x1b0431887f11152 0x1a9a318c20502aa))) (q (q (w 0x22a4149867384b2 0x1a7c037807b0b62 0x18c44d58649132e 0x24ec48586729277) (w 0x26ac32489970d3e 0x96434f46738c62 0x1a9c31889971277 0x1ad420c898692ff)) (q (w 0x260406386830d72 0x19224cbc1590182 0x1af4485899712fe 0xa4c4bf46738ce6) (w 0x36c2d886491152 0x14ac278867300f6 0x23da318c63100de 0x34434186b506e6)))))) (q (q (q (q (q (w 0x2ac35885b1019a 0x1ec31886c7015e 0xd40d489a28ce7 0x1f2a0d4c0cd0d06) (w 0x208c0d6826103f6 0x13cc12c80210352 0xd401786c102aa 0x234c35c47cb80de)) (q (w 0x2d435a87cb077e 0x1ec06a800301a2 0x1f2e31886c70ce6 0x117a4a9c1db12a5) (w 0xec426e843b0962 0x98c270876d0d6a 0x13bc0da81db054a 0xb0c117847709e6))) (q (q (w 0x9c01488a90106 0x2c435883ed0036 0x1b1c03d87cb0b62 0x24ec33986670c62) (w 0xc5c45a84668ce7 0x11a435a86b106e6 0x14d427788871136 0x24ea3b6c15d02b2)) (q (w 0x10ec29f47cb88ee 0xd40c685b10f42 0x1c3c117824902aa 0x16c229fc7fb02ea) (w 0x234c01786b50196 0x94413087b10366 0x96401081750a7e 0x1db435c86c10f96)))) (q (q (q (w 0x1b1c3fd822f0492 0x1b1a29fc6730c62 0x24ca339c6311306 0x1ac4270808d0832) (w 0x49c06783b90d06 0x11cc339476d87ce 0x13bc278876d0d6a 0x1b1c01f86b90a6e)) (q (w 0x7e414886670c62 0x14fc35386c1105e 0x8bc01a899302aa 0x199c2f1894c83f3) (w 0x1ac43a580af0c4e 0x107c27c811d12f2 0x263429c88748ce7 0x137c35a86730d72))) (q (q (w 0x5ec2d886bd01a2 0x22a4124824700f6 0xacc41786830396 0x94415382b70572) (w 0x1b040aa819503f2 0x35431886c7045e 0x6ca0bdc53f0d4e 0xbc01a81a9029e)) (q (w 0x91c03d85b100de 0x8bc36088a90492 0x6a615b896c806b 0x5ec34f8035105e) (w 0x1b040aa853f0d4e 0xc5c2334035845e 0x1ad20aac15d02b2 0x230c324417b818e))))) (q (q (q (q (w 0xf0447141f9806a 0xbe417f86b1048f 0x1d542d9844306e2 0x119e0ae815702b6) (w 0x119c2fa815502f5 0x11a423986bd09be 0x1b1c27c80350c92 0xb1c353417b8c62)) (q (w 0x1ac435a83170a6e 0x13cc277885f077a 0x192431886c702f6 0xd60fc86b9006a) (w 0x20220bdc0b10d55 0x16c20fcc15d02ae 0x6c2233c0c5017a 0x20ca29fc1750036))) (q (q (w 0x18c61f085b18232 0x16c61f084190b61 0xb82339c4db0495 0xd3418646ab8276) (w 0x13e420885208d83 0x90c13e86668edb 0x55c0ad80830146 0x55e01a86a309c6)) (q (w 0x138c1e087d90739 0x55c3b180350d46 0x16cc1b886b10b1a 0x57401a86a309c6) (w 0x7c23347cb82b6 0x50c1e0839f01ca 0x9d413e86a70cce 0x1ac42c681570f96)))) (q (q (q (w 0x1a8c27185b306e2 0x7e0ad815d006a 0x1a7c0abc47702fd 0x119e01a86a304ae) (w 0x199e01a82550d45 0x192433384670d4d 0x4741b5401f803e 0x7e27c801e86d7)) (q (w 0x7e00f85f502a9 0x55629b82550d4d 0x119e01a82570d45 0x13bc01a81550d45) (w 0x19220aac01f08d2 0x11a40aa87cb90be 0x7e200fc6b1003e 0x11cc35e88f30f86))) (q (q (w 0x1a0a0aac46902b2 0x172c060874d083e 0x5740ad84f90b66 0x1a8c00f837309c6) (w 0x11dc2f541f9806a 0x1a9c1ef869f0d72 0x16fc333838d04ae 0x1a8c048837309c6)) (q (w 0x5740ad85b9006a 0xd4351837309c6 0x7e00f81f90c92 0x1a8c274815509dd) (w 0x7c363852b006a 0x7c41e86c682ab 0x1a9c12a87ca82b7 0x1ac401a86a302b6))))))) (q (q (q (q (q (q (w 0xf044d7415b82aa 0x1b1c0aa86b102bb 0x262c35e41f9803e 0x1a7c29784751136) (w 0x192412a82570d4e 0xd4351815903f2 0x554358801f0d8e 0xcf41f8401f82b6)) (q (w 0x5560638648806b 0x56600f86b50cce 0x1a9a0adc47709dd 0x5520acc15902ae) (w 0x1a7c00f86b508ce 0x134072401f82b2 0x5661ac84a682ab 0x194a0fcc02b0619))) (q (q (w 0x2a43e342eb85d6 0xfc61f4875086b3 0x23e2233c4e30fa5 0x13842a545b988e2) (w 0x192609387148a97 0x1122329c1271291 0x1405c44498822 0xccc2124005816e)) (q (w 0xe0449a40b78842 0x108627286208173 0xca2212c173121d 0x110a310c3d307ba) (w 0x199e21c816b09ce 0x2bc14f88d70b09 0x1143f645858802 0x1a7e42a838e8d07)))) (q (q (q (w 0x1c24351c4771075 0x1a9e14f852b0f4e 0x20c0b386e50715 0x10e4272868f1046) (w 0x11a423986ff101a 0x1be429584ef053e 0x1a9e35383d10802 0xcac199803f0809)) (q (w 0xcce23b86cd0d4e 0x17bc358c8570885 0x16fc2e287c10b5a 0x139421c83730f22) (w 0x247402a80f88d6b 0xff407586fd1082 0x180446d853d0aaa 0x240c24883c70bfa))) (q (q (w 0xd4418c816d02d2 0x171c221843f067e 0x17142d685ef0b72 0x25cc328819f011a) (w 0xf4419986b50df6 0x19bc29585050dea 0x11dc36684690d4e 0x1be4272880d0872)) (q (w 0x15600f84730dfe 0x7ac2a2822d09a1 0x17f427b87f10a7a 0x12441bb85170a3e) (w 0xc640b681690912 0x110c21f833f06a2 0x16b42f785b90b8e 0x19440cf85c50f36))))) (q (q (q (q (w 0x1aa435a86fb12e6 0x141437a87010e06 0x3ae00f84e50872 0x3ac1f0803f0df9) (w 0x14ac37c880d00aa 0x1b3423486a70cde 0x15623986ff08ee 0x1bea075c34d0a3d)) (q (w 0x154444540f98e3e 0xeb40c085d30ff6 0x1fc414e82bf1142 0xe541244169874a) (w 0x104418f81690e12 0x8bc37e84f11082 0x1aa43288045007e 0x10e423486a70e06))) (q (q (w 0x15407c83170dfe 0x14ac23984770d9a 0x13bc29580550fba 0xdec1d540558a56) (w 0x29431940f9862e 0x8b623a81ae82d3 0x18d40158453061d 0x10e418b8462863f)) (q (w 0x126414e851e8667 0xcfe18b83aa853b 0xe221a8c0b112b1 0x1d8c3c683e9103e) (w 0xf1e052899c8757 0xeb21f4c3e71285 0x9dc28643fd8f06 0x10c419e842c88c7)))) (q (q (q (w 0x134629584ec8923 0x61a276c01f10f1 0x7c1a14187803e 0xdde00f83768687) (w 0x150229ec01f0a8d 0x7c0004541803e 0x151e00f85668003 0x6da2a2c01f0a89)) (q (w 0x7c48a41b7803e 0x159e00f85828aab 0x130200fc01f0109 0xd842b3408586be) (w 0x180623a84f28b07 0x196225fc477097d 0x198a31ac3b90782 0x160631a89af0b02))) (q (q (w 0x1cac1c787fd11cd 0x12fc353c6630e6a 0xd7c3a485810986 0xb34104849f0862) (w 0x1d6c3cd85e30b3e 0x48c2c585910b1a 0x14943a585270ea6 0x195a2c0c2ad0832)) (q (w 0x1c822c5c721077a 0x1884419458d8e92 0xf041de858c8b23 0x1ae6295872a8b1b) (w 0x16343a486350cad 0x176c3ad859109e6 0x48c25084ed0922 0xbac26182310ea6)))))) (q (q (q (q (q (w 0x11ec0f7854704aa 0x106429284ff0a4e 0x90c0e68477055a 0x95412980210b02) (w 0x106429284c30f92 0x11dc01041cd855a 0x198a2c6c2530b03 0x1af61e085918d46)) (q (w 0x13cc35e86b909dd 0x9543a5858d0d7b 0xab420c82530042 0x1a9c18e88468d8f) (w 0x1e5441d838f070a 0x1e342ce875b04aa 0x1d2c3a982cd0b3e 0x1b1c23b85250986))) (q (q (w 0x48c1298021039a 0x175a0e6c2ad0832 0x43218ec0350b0e 0xd4044859f81da) (w 0x15f42b185d501ee 0x10c424883530652 0x16742b5847b085a 0x8201ac5a10bc6)) (q (w 0x158c2cf40f784a6 0x10c424883530652 0x174c3ad85710bb6 0x15f6044809308f6) (w 0xd8c17d83470bb9 0x18840e881cf0922 0x15842b181b70b0e 0x1cd43fe8742836f)))) (q (q (q (w 0xd7c22284bf0cc6 0x10b421883871222 0x15b42b587550bb6 0x12840db80ed021a) (w 0x11ec24f87530e92 0x22404981ef0412 0x106429382eb0afa 0x3b641d86628113)) (q (w 0x131c261874b0111 0x48c118852509fe 0x162a044c2ad0832 0x11dc35e41b78c6a) (w 0x7be23b84f2839f 0xd41668089039d 0x48c12a82eb01ee 0x13fc118874b0a4e))) (q (q (w 0x73415684190a4a 0x1b5201ac1cd047e 0x10fa044c72f02d6 0x1f141ef82ff120a) (w 0x123c0f688f2839b 0x16242ff8659041a 0xca42d281d1109e 0xf7c1ea850b0cae)) (q (w 0xd8407684e309f2 0x1064218849112c2 0x188c3b1865f05d6 0x189c2f186250af2) (w 0x9542c68253059a 0xab401a86290b46 0x189c2f1842d0246 0x73e20c8123006a))))) (q (q (q (q (w 0x63c41d80bd0c05 0x7320f6c2090366 0x13a41b0846b0872 0x5e441d872b0e86) (w 0xbac3aa81b503da 0x217c3118255085a 0x189c2f184310922 0x3dc2c681cf0832)) (q (w 0x18a42d182cd0412 0x73609182ad006a 0x20ec0f6c3650c85 0x178c21881cd009e) (w 0x16340e784190c4e 0x736091803501ee 0x6cc03b835d0065 0x18f425d804f0282))) (q (q (w 0x142c33a848906ca 0x138c27c886107be 0x10b4218835f039a 0x178c166820901ee) (w 0x106431187630c4e 0x16340e7885f0216 0xab401a86290b46 0x129c25d40358246)) (q (w 0x73e1dd8848839b 0x22a104c77b0be9 0x3c306408b8872 0xd1e39d80130012) (w 0x24aa1aec53d0651 0xc821c3c40307f2 0x2532189c3610626 0xd2c07543f98256)))) (q (q (q (w 0x6cc00e81ae81d7 0x111626b85168697 0x7960f381e50211 0x1cea0f3c3df0d0d) (w 0x121c28c44a7807e 0x7e422c44bf8902 0x1214240832f08ae 0x129e25386dc8ac3)) (q (w 0x158e1e084210e51 0xc5c20888b1108d 0xf041e18729068e 0xa9c19c8335065e) (w 0xb5c16784bf0e8e 0x13c22b5c0c70e66 0x148a2b5c56b05ae 0x8942c7456d89da))) (q (q (w 0x120419a832f0906 0x24f412b86f08afb 0x88436e843d037e 0xcd419c856b1256) (w 0x13ba2b5c2cf065e 0xefc2b0458b88ea 0x12dc27a836f0ac3 0x15ac3a0822508e6)) (q (w 0xcd4197848305ae 0x15842be42d78902 0xdbe29b847309ea 0xc6e01b837d0635) (w 0x9421b7c36f0e81 0x31c330445188a2 0x1bc22b0c6dd04ae 0x71449485610796)))))))) (q (q (q (q (q (q (q (w 0xb5c19c8335065e 0x1d1c2ae84be8ac3 0x7141e5456b838a 0x14dc27842d785ae) (w 0x158c12b892a8afb 0x5ac19c8335065e 0xb5c37885610afa 0xb5e110836f0dba)) (q (w 0x145a1b7c0290619 0x16ca2b0c481090e 0xfc010456386f6 0x99c45d855c8b1b) (w 0x14d41b684b68abb 0x1e7c22c436d8e76 0x12040e481c50e82 0x20ec3a344b7890a))) (q (q (w 0x1ca43998317058e 0xb5c381885f077a 0x21a40bd859a8b1f 0x20416080cd0762) (w 0x1bc411784dd04a2 0x121c2c7866104aa 0x1c0c24281c9038a 0xf9425b417b85ae)) (q (w 0x198439982550de2 0xefc1e183bb0e52 0xb5c381817b0e76 0x166e117886882f7) (w 0x13ca2b0c5610e8d 0x304160417b82f6 0x167e12a86608b3b 0x163c2d0c2590cc1)))) (q (q (q (w 0x13cc16b86dd0e06 0x1204241836d02f6 0xb5c0df817b044e 0xc5c45e417b838a) (w 0xf441ef8560844f 0x19843ee859a86db 0x12d407b82590de2 0x1c0c36e817b074a)) (q (w 0x25cc330456185ae 0x1ccc2c7c6dd04b2 0xb5c38184b50ac2 0x5ee0bd847702f6) (w 0x89e3ad87c1044d 0x12040d381a308b1 0xe0a2b0c17b090a 0x13741c9807d0762))) (q (q (w 0x121c279822f0ff6 0x69c0d184850672 0x10e4104407d82f6 0x1d0423582ff11e6) (w 0x31c39983730ac2 0x69c0c2885f0e52 0x167c03e86f102f6 0x1f437882d70e06)) (q (w 0xb5c38180f700fb 0x69e23786b48347 0xe0c16b858f0e05 0x1214243822f09ba) (w 0x64c00581a30de2 0xce40bd81c500fa 0xef42d04209870a 0xe0c10484b509e6))))) (q (q (q (q (w 0x68c378822f09ba 0x121419c8487070a 0x2c16b86dd0e06 0x5ec0e2807d0326) (w 0x12d442f85a08017 0x1f436e800b0e52 0x19820bdc2d70e06 0x5ec12c81a38fba)) (q (w 0x1b74381800b0e52 0x1352005c07d05ae 0x1d94394407d862e 0x20ec3a3870310be) (w 0x5ee04f873302fe 0x1cea104c0c10d35 0x15da0bdc17b10da 0x269a000c18b0002))) (q (q (w 0x4c425d841106be 0xefc427873b0e66 0x1c0c00584810906 0xb5e0bd866102fe) (w 0x118c16288050ad9 0xfc43b789070fae 0x10cc2ee85db0ec6 0x4c41ef84bb06be)) (q (w 0x2c38b84810906 0x1d1c26f870309f2 0xeec1f28732858b 0xb5c39482c50e76) (w 0x95436e86f1096e 0x5fc38184f304b2 0x5ee0bd86611076 0x1e420d1c1a30e51)))) (q (q (q (w 0xc5c1b683730c0e 0x25cc3ee87330e52 0xb94148867e858b 0xb5e0058113024e) (w 0x18943f18579075d 0x19821c1c4110eda 0x1bc420282570b2e 0x15ac25f85170532)) (q (w 0xce419784870e8e 0x163436e85370902 0x1d021c9c17b08ee 0x1cec29b8473058a) (w 0xb160bd84770b1a 0xa4434d83e90cfd 0xf2c49e82b904ce 0x198412b86f105ae))) (q (q (w 0x1cec1c984df058a 0x11cc36e858d0e82 0x7140df84770a6e 0x30c21141c582f6) (w 0x10fc41a8320858b 0xe7c051840685af 0x11dc36e43938736 0x24640d143af82f6)) (q (w 0x177c3ad85ab108e 0xebc0bd84690bb6 0x4c41b681a28763 0x10441d884310852) (w 0x12f41af81c50e06 0xc5c00584810906 0xebc0ca84a70e66 0x6540e287030b1e)))))) (q (q (q (q (q (w 0x24f4378400b875e 0x1c0c0df826704ea 0x11cc1d78195038a 0x2c295874702f6) (w 0x30403f81068347 0xc3c0f980250546 0x19fc05183a3130a 0x7240df83d107ce)) (q (w 0x13ac0ca8339065e 0x96433082c70e52 0x1cec2958747062e 0xebc239800b0a6a) (w 0x1fe0bd81c50e06 0x198403f87730411 0x71438181a304b2 0x14ac3a384df075e))) (q (q (w 0x5ec23987410016 0xebc0e2884c80ff 0xcd4162831a820f 0x5ec29a84eb0672) (w 0x198403f87330016 0x1c6c37841a3820e 0x10b413382750bba 0x6fe1ef84df0fee)) (q (w 0x1064061c0c30d35 0x1c0c09180c28393 0x2c29a873b038a 0x41c330807f0e66) (w 0x1ca417f81be8187 0x1d0438184690346 0x14ac3a384f908e6 0x1ccc08386610392)))) (q (q (q (w 0x2c29a873b00fe 0x2e06181c502f6 0x10fa03fc8170f21 0x1482061c44302e2) (w 0x24b2083c4150942 0x17f20b8c2ff07b2 0x114193417b8a8a 0x6fe1bd85408347)) (q (w 0xb8a0e2c3dd0865 0xdcc1d541c98572 0x7c40fa84648413 0xa8e17f878883e3) (w 0xc6e05580990b75 0xc0e18183450711 0xc9e2c385d707dd 0x2272197c48d0a15))) (q (q (w 0x9c05a43358526 0x1a5219cc90b121e 0x1d0a1a2c1370292 0x824194436d9216) (w 0xdee20d841d09f2 0xcba1d7c76f1225 0x13fc157432f84ee 0x2c35f85f2855f)) (q (w 0xf2e485864e8763 0xf6627f825f0a49 0x9421d8c3b10dfd 0x180a1f2c16302c2) (w 0x2c0e543e9818a 0xad600582b48397 0xa321f7c00b0abd 0x2c144428d8016))))) (q (q (q (q (w 0x1016005882e8513 0x2322203c00b0bc9 0x2c466441b8016 0x108e00585fa883b) (w 0x2352231c00b0f61 0x2c0cd44818016 0x120e00587f08337 0x15fa004c00b0011)) (q (w 0x2c36844858016 0x8660058218890f 0x4a007c00b001d 0x2c49f40138016) (w 0x12de0058944894f 0x21fa25fc00b12c9 0x2c4a744d58016 0xfee00583fa89ff))) (q (q (w 0x202a28bc00b0be5 0x2c0a745418016 0x2e00587a4829f 0x19e205dc0bb0c05) (w 0x19e22afc143029a 0x151414045619062 0x1cf448586ea8503 0x15ae4a884848a8b)) (q (w 0x180a2b6c0c10d39 0x4dc316457f8026 0x1e422c3c889027a 0x1df419f458f8f1a) (w 0x167e0c684048b37 0x157e3de80930abd 0xb9417082b30015 0x168621c84408017)))) (q (q (q (w 0x15fe004800f0afd 0x175632d80910dd5 0x175e0b1815f0495 0x193a2f2c4390885) (w 0x17ce40a86450126 0x17ee0a681450cdd 0x72a2fec1771045 0x208a15ec2bf057a)) (q (w 0x3c00a45ff82e6 0x182a303c0090026 0x188632280990156 0x72a0d6c02f0359) (w 0xf2c331462d8566 0x122422043cb8ca2 0x198604586968c6b 0x19fe14988d70f59))) (q (q (w 0x22ca34dc5010395 0x85c15a46a7883e 0x18b210bc6ab05ca 0xaf44b6462d856e) (w 0x33430646ab8512 0x1af635686b58192 0x1ab406680c90c15 0x1d0c347867a8d8f)) (q (w 0x1b4636386468d9b 0x1d543c684390605 0x14ee29d85408607 0xe9a36ec0c10d29) (w 0xb7a1d3c3170eba 0x1192372c2210a62 0x83c2034465830a 0x1bc6005841b041f))))))) (q (q (q (q (q (w 0x21b43fd81ab01c9 0x51406086890786 0x195611786548357 0x1a2443687fb034a) (w 0x1c0e28282c30182 0x1c560af87fb0d49 0x6ae36e81ab0e05 0x8bc12488390d55)) (q (w 0x1bb43cc87908d57 0x76c3eb822d0c36 0x41408183d104ce 0xaf4088874f00b6) (w 0x334064861104a2 0xcfc3c388f28223 0x11d429a84ee845b 0x1c5c11686ec8e2f))) (q (q (w 0xdcc08881850e2f 0x1aac088c1390e2a 0xc8a09cc0830e2a 0xec23a81791056) (w 0x16b421c853d0dda 0x172c2e785b306f6 0x13e41b98317067e 0x21c06686110dc6)) (q (w 0x8a426c8237011e 0x1c54355864f0272 0x20c208841f0356 0x59c2108696810f) (w 0x1a243fd870f0273 0x61411685ba86f7 0x19540ba80cd0192 0x21c2f9870f0ff6)))) (q (q (q (w 0x6ac28282c306f6 0xdcc0418411083e 0x1aac0468678810f 0x21c37586950cb6) (w 0x104404187150356 0x1a8c3794087883e 0x136638a86ab0357 0x14f6344868f0d39)) (q (w 0x23400a44d989b2 0x33406086c70192 0x20c117824b02ea 0x17cc4c086f28d8f) (w 0x260404686d08e53 0x1ca4363869d0cca 0x1af434a46c78106 0x21c26c86c70dd6))) (q (q (w 0x21e0418411083e 0x5141e1857b0d89 0x1af6473844289b3 0x1d2c2928743098e) (w 0xa240c68251054e 0x92438787150d1e 0x20c3fd8167045e 0x1bc06480148d8f)) (q (w 0x1f5c302837b07da 0x5d41b9850511ee 0x8bc12482670ff6 0x260430147338586) (w 0x1d0a39dc0c5017a 0x1af626386a30d7a 0x1bc00a80c90cc9 0x149436882a7011a))))) (q (q (q (q (w 0x1ccc39d86bd10e2 0x1fec0ba81670e1e 0x174431386c70ec6 0x20c3a685cb0eaa) (w 0xfb41ef86788d7b 0x17439e46d18fae 0x23432d47338d02 0x1a8c39947418cf2)) (q (w 0x189c36386bd0da2 0x17443aa87630bb6 0x99c3a685cb0eb6 0x21c041822f0492) (w 0x16cc23087168d7b 0x189c08887970452 0x23dc2e585d106f6 0x20c27c83730e9a))) (q (q (w 0x1af40d586bd010e 0x1bac3b281aa810f 0x1c0a043c6bd010e 0x19b4041872911de) (w 0x204c37541118be6 0x1af4043866d0222 0x20417a408786e6 0x1a2a088c43b09ba)) (q (w 0x8bc12486ab0522 0x69446586548453 0x1fec4c0886d0786 0x118635a8694834b) (w 0x324128859f0bb1 0x195611780cd057a 0x1af6332808d0c8d 0x8a423081a50caa)))) (q (q (q (w 0x1fec124883902ea 0x8bc0418411083e 0x174431385248d8f 0x944368c74d054e) (w 0xa24382818d09f2 0x8bc124868f0522 0xf8408c89428e07 0x18343428603002a)) (q (w 0x30406280bd1216 0x1fec0ba81a50c66 0x1c5e117824904ce 0xa9c337859f04a1) (w 0x13e4286874b07da 0x19ba2cfc267045e 0x167c1e5808d1212 0x17443b186270e2e))) (q (q (w 0x924381874d0b96 0x20c38a822f0d8e 0xb8c107800a8797 0x1a241a285390572) (w 0x2e208841f0dd6 0xd6c27580330695 0x15c038841b00f2 0x176c4b08637043e)) (w 0x1342bd86890eb6 0x50c36280c10e9a 0xce00584d90dd6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7261360159256734792858595942776836),(2,954862087519273109),(4,119860593524869),(5,477899263061768610795425030196),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,515044718053547161499015979150),(15,168797668150216573936684183442075429158916),(16,1376296),(24,227055929843750),(25,3914950763002008459668007684841524),(26,436884902009806879),(27,122060220833927),(31,1843241),(42,139101107298368),(44,7563957791726800871560),(46,12986944724889839869981),(50,52896666541324006669254792),(53,125355601207437),(55,12752167047),(58,188024743510103),(62,522465391235596308),(63,1715926989540073554),(66,1153051262549622865),(67,3428014457146618044285767968522261),(68,8412679160296561352741),(69,35062686146501874765037588),(74,7822126636516986896468),(79,15571017881),(91,123160269340830),(92,1026939476591943827),(93,9297875169611999117436),(97,59156568563266547544185103954687098884),(117,1153060606586691772),(118,127553550385176),(123,11274821685),(124,22951944211),(125,1153051258790994001),(131,210014908981327),(136,9224398955437223886980),(138,1026924081684324520),(156,8412458478417329430558),(159,1531279404817883156),(167,869299744060907697),(170,7969754636150751002757),(171,1581225),(172,16040730798),(173,2097321),(174,16980287641),(180,864790644526325824),(184,12544348983854369562709),(189,1643872141999194156),(191,1900737),(192,1026915284316102788),(193,235303877722174),(195,262463237744544753136515039236),(197,108209708009452894366793734),(201,95668787273862),(205,1139516821281816738),(206,1720443782971269151),(207,12544240884268098887705),(208,1062975421308764229),(209,12101532530699741241369),(210,8301850077621055070356),(211,3726656681889508130857),(212,106114818891945),(213,98967388913716),(214,792726454291169415),(219,119302783664152),(223,14647106653327127003140),(226,12986944723789992796192),(228,1153027619291398303),(229,102266259734690),(230,8707908152267493474478),(231,16980386007),(233,37480722203628425615786021),(235,126034501461787381667758092),(238,8449626707038779580580),(242,8744747577974843482260),(243,106390084249006641368277023),(246,1134986279256858705),(247,1769641),(248,1612345847780466735),(249,117110136406173),(252,116561924366501),(256,16040476847),(258,2072805),(260,126035128930346450903801933),(263,7121294490099581730973),(267,633883637721648075729028767897),(268,869296994543485073),(275,1860043827017605158),(276,54710129066728345213337630),(278,55531176345638),(280,210013231210558),(286,4058752124459726594118),(291,959382182505652377),(301,1876161),(306,138555311210687),(311,14020088509750529450013),(319,2535603289261842429467073706270749),(320,262462633392378466706752110620),(322,454910297111822356),(324,851279847053607069),(326,1139514621251829917),(333,125906229502109),(334,1153060607593193645),(336,4501442454832206561312),(337,107598678058756989453492260),(343,210013029621791),(346,869299742987010207),(349,1612349146718314566),(350,105014904504479),(354,8265145767599980265625),(355,4612122915425703477313),(363,287234733948715503539704086596),(371,80273342496835),(373,548888),(375,959366238378950809),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(385,126034796807880084367753293),(386,12544240884268098854917),(390,116561924366468),(391,125358017388676),(392,125358554259588),(393,12101532540046865457220),(397,8412530535465772695652),(398,20605184100368234344513846969725632540),(399,70427898945374174525563028),(403,2515281263158786803703400460992540),(404,15053020595190753755202),(406,923326993851793540),(407,114852565098911131977130029),(408,932334193106534532),(409,1612349146718314583),(410,1139514621720789020),(411,986377388634980484),(412,76472380379406792505098386),(413,119860593524899),(415,22951944274),(417,3969690553638714945877731433676775144420655140),(419,1008926177124515936),(424,7859209291242790887558),(428,815235655193903188),(430,262470492037476332790507159556),(437,12986944727638752878617),(438,8412584591855373484132),(439,116561924366485),(443,262468981064678267941168398340),(445,51082945716425954160967710),(447,990912328840544404),(449,563010433540956247),(451,9335047910074916995096),(453,1531274456545656852),(456,287231408959917638049996210196),(457,5111721883152247919017177722159257),(467,3837346153530818854920),(469,126035128930346450769559629),(471,27716837470),(472,1139536060788539456),(483,7969808679346279424133),(485,448185375617222862597851086869),(491,2542568099300901199494519804879232591740412044),(492,210013029638203),(498,1556643),(500,1134991228535865468),(503,9445602257235269116061),(504,1878069770868924493),(508,12987070831177568362525),(509,557138307531939158265110757538),(510,194070111248454),(514,869298644079460514),(515,869298643609600157),(523,12986944721041146249247),(525,9445602257235269124253),(526,9445602263832338890911),(528,55531176370212),(529,1153027619626959008),(530,1139516820744937641),(535,14056855885013754445856),(541,1868003),(546,1153060608667254963),(547,59155838735741777242160202555335680068),(548,3579060207452061696031),(550,8412530547011919970436),(552,104465551442088),(560,123154161467422),(561,105015844151461),(562,1612380483202383970),(563,1711436584387518493),(574,13134604256868827963460),(576,9445602263832338882705),(577,1139514621721690274),(578,633901773084789917900367741088),(579,9445602263832338890897),(583,1639370194458083372),(584,1585320401457225760),(595,77380587633839737786450082),(599,77380587534779238487335080),(603,1026940575633998021),(607,7859128224801036189853),(616,16980443352),(618,9445602259984048185489),(630,4095582550115855319084),(637,14020088509750529458235),(639,106115355779234),(641,138555311210682),(648,562997787881807901),(651,139101174251680),(669,1013416029903388829),(670,5829878273805897859102),(671,8560104494653659848837),(672,1153027618351874205),(673,11400650838089163833364),(674,8265010621122144370740),(675,1842030525603495980),(676,3121495),(677,15385147558010427047996),(678,35062427851553545898213396),(679,1153027620096827559),(680,3547417),(681,9260702425849270878240),(682,63472786966907651102848931733105393708),(683,3350799),(685,1873515038850056200),(686,940892767501369921841075494941),(687,477899262766580139683649945621),(688,8265010639265696841756),(689,126035018222850515277332499),(690,1031423832416821381),(691,262470492037476332793191841836),(692,990910679573217413),(693,633901773084789921749530902688),(694,138548733771806),(695,250092300902524068196025360413),(696,3547423),(697,3252517),(698,3350821),(700,3449191),(701,7969754636151019479173),(702,1769665),(703,1135026966690889852),(704,1908776),(705,2150175605558518084890695901233196),(706,1153060607123431581),(707,725166955476254736),(708,3350833),(709,17181745321),(710,1843368),(711,1878056576125411410),(712,92918934110232),(713,12544222866020157857817),(714,3252537),(715,14295769241),(717,22884835410),(718,864796144299262105),(720,13134604257418583777316),(721,3547457),(722,14942340130748496445506),(725,3449161),(726,3481929),(727,1481701871268823048),(728,35062427820014600987058196),(729,15385134060406556999730),(730,14610298737421724516418),(731,80273342496875),(732,12101519022650443505689),(733,1026900988382969956),(734,954843394345042004),(736,31435650392705809076748320),(737,9445872506202152771741),(739,12101519014403300991001),(740,1612349146718314534),(742,25703407647),(744,3514711),(746,8264952076524132671509),(747,12148039828),(748,864771401797632064),(753,3514721),(754,13134604255219358924836),(755,9445872513898734166173),(757,15571099841),(758,3449189),(759,3481957),(761,810733705034899477),(763,12544348966810663952413),(764,3481959),(765,1013398437112578076),(766,125906699329705),(767,103366241132713),(768,15369699497),(769,1134987379439861884),(770,76169411045732989051043988),(771,981897982155915292),(772,963850593599782998),(773,684627416702812184),(774,1008886589873487968),(775,4280068014048962846740),(776,810728206269186100),(777,657604719426961424),(779,287231408701640696420439924756),(780,549492486222389279),(783,3137889),(784,6678405983748827086872),(790,106115691282594),(792,287231409033704604446746714132),(793,105563385004096),(794,107603142224867673034735652),(797,8412530547011919970441),(804,35062427820024499074736153),(809,35062427860559644097486873),(810,467996045089652464646249021504),(816,4624780613747681111269469789077524),(819,13134550210372348321833),(820,106115020120092),(825,116010624778388),(831,9445872497404247711892),(833,83572547723273),(834,711649014467035166),(835,12986944728738600329247),(839,139100368904340),(845,1139548706112372898),(847,69292905601646413493401385903942180901),(848,15571099864),(849,2072745),(851,810732051942268980),(853,6678482552090996744340),(854,99517144924293),(855,15571099863),(856,59490174161317613764472260524755157033),(858,123155973701728),(860,141301472264276),(862,5829873772402676318229),(864,130306356584580),(866,98966315237428),(870,8412530530516292370460),(871,1139538264443338916),(872,860254605346005077),(876,12986944728738600050713),(878,123155570753566),(882,1139516821349040297),(888,9445602253386978427037),(891,7047444454062500708488),(897,3671534610961519443883422498070592),(900,77380587534779238151790760),(902,126035128867289459990429732),(903,125906229469332),(904,15101264041),(906,10939957300),(908,31435650392705808942235656),(909,1032498818955718821412696924228),(911,17181630677),(925,123705326862460),(928,8264843990133075779605),(932,188022797295698),(933,210015110283326),(934,188022797295701),(937,210013029818430),(938,3416421),(939,1540284404713701407),(940,3726665691837676298322),(941,3383639),(943,180875971715142),(944,423386198292373512),(945,3416445),(947,309521886338974382107604516896),(948,37783433323428041827393568),(949,12544240880419607183380),(950,1720443784515035223),(951,3383679),(952,3137917),(954,194071185047614),(955,1067452076055625780),(956,141295566454848),(959,28413151353713249686683668),(960,869283249036984350),(962,1724931989905735712),(963,2941271),(965,36876296250370649554993214),(966,3416405),(967,13023923784178958221332),(968,1531279404817883218),(969,29319919527919614859722784),(971,210015110414430),(972,3449173),(973,3514709),(974,210015110414398),(976,75867068865325044331724948),(977,689132662241525788),(979,1153060608197492924),(980,103366241001619),(981,117110606307475),(983,12617949332),(985,2924885),(986,4058720597062372016160),(987,9445872482559699689625),(988,981901280825409620),(989,9297843613625530097688),(991,1153060607593250925),(992,3383655),(998,1720563080452825150),(999,849258302747764551326900977717),(1000,3121509),(1002,7895855029177391915049),(1003,1711436585662906428),(1005,37783433390988083551780924),(1006,17181614233),(1007,1540284404713799750),(1008,711652310518341665),(1009,3449175),(1010,210562785665109),(1011,31435650401719606072344584),(1012,31435650392705809076453384),(1013,31435650401713008331194376),(1015,1724931989905834016),(1017,14020592917858611003452),(1018,2097381),(1019,309521886338924840862301519904),(1020,309521886338924839761984585760),(1021,12148048020),(1022,15369691289),(1023,14020376745076497219676),(1024,287233524321834030322677874696),(1025,8560081976655388745861),(1026,436899197338763296),(1027,139100368904325),(1028,107598678058756990325923876),(1031,1544788004811014176),(1032,140753059373269),(1033,3579060210201981886493),(1035,3121493),(1036,4706086072895540145821421006397460),(1037,117658348167263),(1038,1026919676791791668),(1040,1071986469256953937),(1041,12617949348),(1042,810727104274112564),(1043,125906699329709),(1044,1585320401255530525),(1046,12101532525202183102489),(1050,2924873),(1051,103366241173637),(1052,99517749108884),(1055,66497856833789775383339156),(1056,864776896871931929),(1057,1535745066797269000),(1058,102762974748764479068676164),(1059,1540284404713824326),(1061,59155838735760513194089333094957686852),(1063,15571017941),(1064,524949447293595765234907906064),(1065,3579091736498750930976),(1066,1032478869281591418403330236437),(1067,886464203882918355147369553957),(1068,29319661241974635949989917),(1069,3579060210201176481821),(1070,9297861642867715055701),(1071,15571001497),(1072,37783433305411991298629661),(1073,1724926491542208543),(1074,140753059455189),(1075,9445602264932722991264),(1077,1044961022799618212),(1078,15571099801),(1079,1153060607593251003),(1080,1720442133703827487),(1081,309521886338902317915691253780),(1083,102767107247278954608328724),(1085,4612172460519766794272),(1086,117658684211352),(1088,22951944223),(1089,102763306875727298473205780),(1090,954848893111279748),(1094,1855564962240602120),(1095,309521886338870791067555569684),(1096,7969952822021810364549),(1097,4612068869480053448724),(1098,62870636662092569238446216),(1099,17181712537),(1100,37782141889192951520952351),(1101,17181712597),(1103,4612181467719021535264),(1104,117658348617861),(1105,15101255873),(1106,13171538285660035973180),(1107,1153027619627049120),(1108,12617949317),(1109,1843415),(1110,107606942200102011332231188),(1111,8117540287063797440645),(1113,98966314582046),(1115,1843416),(1116,1843413),(1119,711647912471830561),(1120,4612208483818623180820),(1121,1843353),(1122,1135024764445753439),(1123,7969808689242353901701),(1125,15101264065),(1127,15101075609),(1128,1130533264211607716),(1132,6896653167013176940455133813817412),(1133,981897982156210240),(1134,1139540462862344380),(1135,1153060609606852796),(1136,77380587377131808972079252),(1137,7969952822025031950489),(1138,12101532530699741241361),(1139,1135032458745126981),(1140,1720443782971244575),(1141,9298023808193663434908),(1142,1031423832416747653),(1144,14130498728526183006240),(1145,196819360079910),(1146,549486988798468127),(1147,562997787680579615),(1149,118210385412126),(1150,12987070831176964505632),(1151,1711506404651393084),(1152,1153051260939010159),(1157,139101174407316),(1158,13134604257418583777348),(1159,139101174407332),(1161,25636462686),(1163,1139540462862344349),(1164,12101532530699875459097),(1165,108312969494662),(1166,12101532540045589946385),(1167,76170185763930494244798588),(1168,8117535783463230546077),(1169,126035128903314407644758076),(1170,7637744768021773295756),(1171,269902968788186869195566759980),(1172,981902380337037398),(1173,981897982155882520),(1175,117110941851805),(1176,1153027619290603581),(1179,4612122919274463871008),(1180,1134993975838253151),(1184,37783211944483109401493536),(1185,37783211944482007742152735),(1187,14610298741271156064322),(1189,120960709206164),(1192,12617949347),(1193,6973648475517619445893),(1194,959366236432547868),(1195,1153027620096704657),(1197,287231409033736142291944603668),(1198,114852565098911131373051949),(1199,227057339318334),(1200,1585320401456848913),(1201,4501501003276764282912),(1203,9445872506202622533789),(1204,13134644787616005505101),(1205,1612345847780614223),(1206,104465551450281),(1207,114852565098911132446892085),(1208,235851553103957),(1209,17181630617),(1210,139100368904345),(1211,15571026113),(1213,1585320401456857105),(1214,1585320401456799761),(1216,16980385945),(1219,55531646148646),(1220,8154411193433619882016),(1222,15101239489),(1223,309521886338924840860489351197),(1224,3579091739247999860768),(1226,27716730967),(1228,563003283292282909),(1229,3579091736498885230624),(1231,8153897781426362400800),(1232,1031423832416788613),(1234,16980312257),(1238,1876184),(1239,2072792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2654837,get4 s2654837 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2654837 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1360a485390de1 0x97c0fa81d50501 0x1d2c3cb850d0a12 0x2692038c4f907be) (w 0x1c43798281878a 0x1bac4b8861d0c4e 0x3d40058033009a 0x2e37083a5070a)) (q (w 0xf0c0a681550d89 0x264408c86888067 0xcc37583e10182 0x2c33685f30d4e) (w 0x1c541b983cb0dc2 0x6a4202400b8106 0x2e043800a8067 0xafc15e82890bfd))) (q (q (w 0x1741f0878e809b 0x131c1a1407186e6 0x9e4447408786ae 0x23dc342414d89f2) (w 0x5d405e80c507d2 0x25d438a87fb0d56 0x23dc1bd41558142 0xf2404341a986e6)) (q (w 0x43c43882af0a4e 0x1d5431382cd021a 0x172c2e885a30ae2 0x183c3a6811b0ba6) (w 0x1d0c38e88c50a7a 0x94415381a90cc6 0x99c14481eb031a 0x1fec12486ab02ce)))) (q (q (q (w 0xe9438a870f0d1e 0x21e1b98155045e 0x1340fd81ad01a5 0x8bc144818d04a2) (w 0x122422e85ba809b 0xe3c28582f905fe 0xcfc2e5878d0ec6 0x59400684f906e6)) (q (w 0xa7c122804d0d92 0x2ac04c83a504ce 0x33404585ba835b 0x1984166c16706e6) (w 0xd0e0b3837311ee 0x94426e818d0d35 0xaf417b860305ea 0xdcc3304345819a))) (q (q (w 0x112403680608697 0xd0419483270aae 0xf240fb835705d2 0x434087838f0a4e) (w 0x15c43c6862701ae 0x174c2e585d10aa2 0x107c08d860f0e9a 0x16441a5806186e6)) (q (w 0x34c016806f054e 0x59c0b98343068a 0x6b441185fd12a2 0xe9404380990156) (w 0x55407a822f0016 0x914026406d86e6 0xab42d840878132 0x69434280150c1a))))) (q (q (q (q (w 0x5d406080bd018a 0x1f9443841a58ff6 0x137427b834b083e 0x59c117870f0876) (w 0xe9406980810ff6 0xd5c174835c8103 0xe3c293801701d2 0x189c06b810d021e)) (q (w 0x17442a885710f1a 0xfac1ed85d30b96 0x46c030860f0e9a 0x204016834b083e) (w 0xa9c15e81a90b22 0x8bc41c870f06e6 0x1b40d287fb02ce 0x1e8408840178016))) (q (q (w 0x5c0378251031a 0x1c3c3fd824902ea 0x14b42bf4017845e 0x13c4038814d068e) (w 0x5419b832d0662 0xdcc06280a501b6 0x254c15e406180f6 0x8b433d4081849e)) (q (w 0x13bc25881b481d3 0x534074847508be 0x14d40ad40e986e6 0x1a04038873d0223) (w 0x6140c6848301d2 0x6c014808104a2 0x2d445488a102ea 0xe1400b807b00c2)))) (q (q (q (w 0x1b4117800b074a 0xf942ce80b4802f 0x1c0e081c70bae 0xb0c1c280170022) (w 0x2304301401780da 0x31405a4061802a 0xe3a001c07b0006 0x1d342e5878d05fe)) (q (w 0x8a420f870280db 0x1e3443b40e98e2a 0x1a2c20f874d0b96 0xdcc2ec80cd029b) (w 0x1bc16680d2834b 0x5cc1d281a50c5a 0xe9404388230bfa 0x21e05580990142))) (q (q (w 0x3a404386690d51 0x21e00b800b01ea 0x20e40ba86550299 0xdcc38787fb0492) (w 0x230438240e9845e 0x204128818d0906 0xc06980b51152 0x19bc074816900f6)) (q (w 0x20611783a5070a 0x20e4202862d12d9 0xca074c22f0492 0x26940304033845e) (w 0xcc45480b501b6 0x204074807b0006 0x36c2784061870a 0xf944a880b505a6)))))) (q (q (q (q (q (w 0x4400386a90bae 0x5c043838500c2 0x444375400b8016 0x2c0d58317058e) (w 0x186431819c802f 0x2c00b81570dc1 0x5e38786cc8017 0x17f4026829f0d91)) (q (w 0x1a8c3a1404d82ee 0x5c04c83a5009a 0x1cda040c15501ea 0x13941b9867b1026) (w 0x13cc06d83c4810f 0x44404384750e1e 0x13940408385074a 0x1ba040c37309c2))) (q (q (w 0x1cdc18d84110da2 0x5c04c83a5009a 0x1ec06d833901ea 0x1d0c37f836d134a) (w 0x120c3824017870a 0x1c29f8033031a 0x1ec06d804d016a 0x11d438785fd09e6)) (q (w 0x4441d28385002e 0x130c27084e50102 0x2e00584e10356 0x5e20981231321) (w 0x1e42019c4a50979 0x72a026c3730b36 0x1fc28640818936 0x111c3d988d880ff)))) (q (q (q (w 0x1e1c199408789ca 0x53623b84d081d3 0x116c22c80290d81 0x104c08e899082ab) (w 0x1394425838882d3 0x19b414c86e082e7 0x39e073810c834b 0x10842e5878d0d3d)) (q (w 0xbfc2748373067e 0x8ec221410d8872 0x1e343aa85b3071e 0x2fc05d41a989d2) (w 0x2fe12a86628177 0x1d320d6c8f70d29 0x206c114c7d70a92 0xdcc1d281ad07be))) (q (q (w 0xf7c2088228835b 0x1cdc27c810c8453 0x2c27482750452 0x104c34342298a6a) (w 0xd4c0fb8566845b 0xf4c224810f0a4e 0x189c138826907ba 0x5c09182ad0ae2)) (q (w 0x1a742e985d1006a 0x1c741b980c10e9a 0x1f3c3a441f78822 0x1d0c21c837305fe) (w 0x3a43a4423b8822 0x9161b9875881d3 0x14d439e823b0015 0xdcc03642298452))))) (q (q (q (q (w 0x6b406083c480db 0x9d427483a5070a 0x8a423a84f30016 0x7dc00541ad8a6a) (w 0x2fc0d685350e7a 0x19ba05fc1ad0016 0x1e342fb85fb0af6 0x1a2c20f874d0b96)) (q (w 0xdcc29c83c30c66 0x14dc37e41ad8182 0x6b605f800b035a 0xf1408686010e6d) (w 0x2c27c83a5070a 0x2fc3bc81ad0a6a 0x5ee0bd848e835b 0x1d2c17f826d03ea))) (q (q (w 0x1434284895d0eda 0x1d8c10486270712 0x1d342e585d10f1a 0x13e41ef84e906e6) (w 0x2fc382800b0822 0x2fe0ad8537035a 0xfba077c0ef0209 0x101c17241ad841e)) (q (w 0x122404241f78286 0x57c0b081ae810b 0x83e31682de8413 0x196a114c2210932) (w 0x14ac05f423b84aa 0xb361e284f2849f 0x5ca05fc6a3017d 0x172c27b878d0eaa)))) (q (q (q (w 0xbfc1b9833f021a 0x13dc0b9410d8872 0x5ce3c687550352 0x5ca0d4c3c509e1) (w 0xf120b9c43905fe 0xe944d28385007e 0x13a40b5808a85a7 0xba601f865a8117)) (q (w 0x2392169c2d30c99 0x5cc2e5431b86ca 0xec2193c3730e92 0x13bc239867b0286) (w 0xb4c20883270667 0xe9a193c0930d46 0x10c20f89670342 0x190423186950936))) (q (q (w 0x121c15982b90c5a 0xa643db873705c2 0x1aec36b8679021a 0x24c193855f1302) (w 0x1a8c169823906e6 0x1b442d8332821b 0xb4c2748411062e 0x1cda036c10d0d46)) (q (w 0x1b5c277808b08e6 0xb4c086806d1302 0x1bfa036c6a306e6 0x1d242e5817308e6) (w 0x1bf4277841106e6 0x1b603686511302 0x19fc4d284350789 0x22e325864f11c2))))))) (q (q (q (q (q (q (w 0x1ac2043c2ff010d 0x173c3aa85ad0bf2 0x1f7c27284390b96 0x1b2c37586ed103a) (w 0xdb2086c31706e6 0x14141b9810d010e 0x432043c2051302 0x21c0b9c293040a)) (q (w 0xe941c2808b1302 0x121421a8708810f 0x26941e282050526 0x22e327864b074a) (w 0x5cc102856b0219 0x22c4d2898101c6 0x1b43518385010e 0x22e02a86e0810f))) (q (q (w 0x1b6295806d010e 0x1a8c043c2570041 0x8620b9c06d01c7 0x4f424382e3050e) (w 0x163414041a18572 0x35435183a5070a 0x153c228406d80da 0x5cc04542d384a2)) (q (w 0x11a4277406d80da 0xad2036c52b00da 0x5ce28c82df0932 0x18b2193c195010d) (w 0x8841044333884a 0xce615c83e48413 0x22521a0c4990395 0x94c0364343842a)))) (q (q (q (w 0xd1e23685a0868b 0x13b2092c1250cf1 0xaa629285210552 0x13bc23483450219) (w 0x1baa086c4270a56 0x43608683450b1a 0x115c22c80eb03f1 0x124c29588df09a6)) (q (w 0x1fd408640eb88e6 0x202086c0210a56 0xa3428d851f0a02 0x72c24e851e8103) (w 0x28c04a41f9851a 0x28e11789a0812b 0xdda146c46d0ccd 0xb3c0a7434585da))) (q (q (w 0xb3e271895c829f 0x14ea0b8c4e502e1 0x138c4b741498292 0xd4e09184488697) (w 0xeaa1abc4e11245 0x4ec10b435b89c2 0x8a62988228842f 0x226a1aec46b10ad)) (q (w 0xbfc0d3436d8a5a 0xdde17f876a834f 0x20042df81990061 0xc62728377050a) (w 0x8bc45488850491 0x1cdc42c867a8333 0xbfc018428586e6 0x11a44ba8317050a))))) (q (q (q (q (w 0xe944d784ef078a 0x814295806d06e6 0x434010858d070a 0x147c28083408063) (w 0x35416642858a36 0xc63518030859b 0x1b404682590cd5 0x26421a0c0830d1e)) (q (w 0xd04322841107c2 0xd06041868f06e6 0xdde09581310c89 0x20c34787410682) (w 0xd06018810d00da 0x176c02e84210cf5 0xdcc10283a90eb6 0x206c03687fb02ce))) (q (q (w 0x20c0608975074a 0xab42b7873680bb 0x1a5408b80a3083e 0x30402e86790c1a) (w 0x4344ba80bd018a 0xc61a0803100da 0xc202ec28b0229 0x72a018c6a30b1a)) (q (w 0x1bb2036c48310de 0x193a086c6cb08e2 0x45607b802104b2 0x18ac14c81290c89) (w 0x192c15c81a105c2 0xa64243428b8226 0x46409086450c56 0x192c089828b0c8e)))) (q (q (q (w 0xd0620085c28517 0xe8a1bdc1470835 0x7ec0e5438f804e 0xce619c887c874f) (w 0x1d6438841f00e9 0xbc204dc09b0c21 0xc1c19d800f0026 0xb6c01943078616)) (q (w 0xc92019c19b0a2a 0x145a16dc3650ebe 0x6144c3432581be 0xda4019433b84a2) (w 0xce1fa83ff1256 0xda425e849f0f15 0xfd41ff84f71256 0x18b424c851f0a32))) (q (q (w 0x81a1d4c2df054e 0x17a40348227030a 0x125c25483471256 0x11a422283cf0912) (w 0x3c401984db09ae 0x66c168833b046e 0x145c0a88225050e 0x8941d484270c96)) (q (w 0x5ac21c831702a2 0x1974234851709ce 0x206c04384ef0c96 0x8421383a5016e) (w 0x192c31682d28067 0x146c24c84d7010e 0xcc2008299122e 0xb6a019c7dd040a)))))) (q (q (q (q (q (w 0x68418b862b0d06 0x3b432584690822 0xcc2828021010e 0x3dc32840338fba) (w 0x10042f34069810e 0x3c61e0814c816f 0x126425683d702a1 0x1ac28c8173094e)) (q (w 0xb7c124824d09ae 0x1c2427784ff072a 0x1f742c2848500ba 0x5361498951134a) (w 0x110a02ac055040a 0x11c40b6c16d0602 0x89e0cd828482e7 0x13d2059c07b0165))) (q (q (w 0xa74036424d8782 0xa1611181b280db 0x191200cc4970031 0xa1e216836b0232) (w 0x18aa0e5c2150395 0x69216dc6450252 0x254435241a5866a 0xd1e08982e2866b)) (q (w 0xea63ad876f0f99 0xcce14983330dc9 0x1d21d5c3171059 0x203ac76f0eb6) (w 0x1b2000c31701f2 0x196a1d8c1c70386 0x14ac12b80690066 0x7a019c15d0042)))) (q (q (q (w 0xc0406b82871052 0x1d842a885db0312 0x1d5c2e9875b130e 0x6841bd86890cda) (w 0xd8c1b28637044a 0x44c20887eb06c2 0xc5c23780450a2e 0x1bbc35286e30dc2)) (q (w 0xcc376864f0dd6 0x574282852b0042 0x200fc15d022a 0x176c000c75b0f82) (w 0x1fac218803b007a 0x163400f4033862e 0x1dc01780508313 0x80c0fd81531142))) (q (q (w 0xa74036862b057a 0x10c41e8835f06ca 0xcec4ca85db085a 0x19140958411045e) (w 0x53432d865d0c96 0x16141d287dd00aa 0x964010414d8312 0x6240a680550343)) (q (w 0x23b202ac58d0a56 0x1ecc486414d8162 0xdf41db83b48313 0xede0e78730850f) (w 0x1a621e4c2ff08f9 0x148c15683cb819e 0xf4428486150ede 0x11e41b38535086e))))) (q (q (q (q (w 0xeec3a2847b08fe 0x16da1b3c8a30e02 0xdc117835111da 0x1c9c377873f050e) (w 0xd9c27084e309be 0x1b0c1db87450196 0xfcc25b43518e62 0x16dc2b483090616)) (q (w 0xdf4143803707f6 0x1bba143c3bb0d86 0xc2613388a904ea 0xab447f895f0c29) (w 0x1d1423d847f0612 0xc2446587008613 0x16da184c0cf0d32 0xc24185c0cb01a2))) (q (q (w 0x32c143872709c2 0xd4439887450776 0x22da143c731039e 0xa1e39882870766) (w 0x1852184c8a90615 0x1a6447f8419075e 0xc2e13380cf0526 0x188c3b186a311fd)) (q (w 0x10641e5435184ce 0x96436d83511226 0x1cc4184830b0e02 0x1e5c3b8850e8617) (w 0x19f43a2841907ce 0x33c14882930d32 0x99c23d847f08f2 0x213c270872686a3)))) (q (q (q (w 0x1b6c35184770e8a 0xc241a8870104b2 0x1ce432f87310616 0xc2e04386ee8613) (w 0x13bc29782550e01 0x213c393887b0e8a 0x1a6408e841908ee 0x1bbc23c830b019e)) (q (w 0x197c14387390612 0x1fda143c731018e 0xc2609383e704fa 0x219a141c28309fd) (w 0x30434841fd83fa 0x126414b851e8617 0x1b9c01886e8852f 0x1adc01886b286a3))) (q (q (w 0x1634299815a86cf 0xebe17f890c82b7 0xede49480310f71 0xed21e5c3d50651) (w 0x521e7c2f305ea 0xf7c1f385bd1242 0x37c42843d787a2 0x7ec101835f0c76)) (q (w 0xd4c1ac89af12c2 0xcec06285db0582 0x174391881b00ea 0x42c16183a51302) (w 0xa2203ac725045e 0x92431d806b0dee 0x19d43d181410496 0x176c4b083f90c7a)))))))) (q (q (q (q (q (q (q (w 0x1acc209833b132a 0x506392822f0472 0x5040fdc8c30e45 0x1c8203ac0750e56) (w 0x1be403a8141818e 0x28c0ba88c705ba 0x30405e86910b7a 0x8bc1258249018a)) (q (w 0xc1ac42c189e2 0x108a001c2c10142 0x1f8c1d642c18a6e 0x10440ce83db8c4a) (w 0x1a8c03a43dd862e 0x1be41ee872b040a 0x50446187230582 0xc2c359800301be))) (q (q (w 0x1d629b85408007 0x1e4a0a0c2750069 0x1d4c1b08363063a 0xab40ce83530462) (w 0xeb42e886270246 0x1c8c18b82318826 0x1a4439387070786 0xb0606387210182)) (q (w 0x18f408f820b1131 0x15ec07286d30092 0x30434880c70e42 0x19d404a80bd0b7a) (w 0x26bc3958275018a 0x12600186e70582 0x1240a280350e45 0xb044d7872b04ea)))) (q (q (q (w 0x1a4400186e70cea 0xd40fd40498182 0xc373804904e6 0x1d2024c0c10d22) (w 0x218439140758286 0x1b9c20f84f91186 0x1a4406387210006 0x1be403a86750182)) (q (w 0x13fa001c6b30092 0xc944d74095846a 0x12437c80030e56 0x96437c40038d66) (w 0xf140f786d30afa 0xc32b83a5084e 0x12401f87228093 0x1240888722828b))) (q (q (w 0x1c42024c1450da6 0xd240e641458776 0x4340d141cd8656 0x436373881d0d96) (w 0x7ee1b681cf06cd 0x71c0e0859d07c9 0x16f4078801e8417 0x1c008803103f6)) (q (w 0x82c325401f801a 0x25ac18a832081e3 0x82e1aa856683f7 0xa9c003874b0e75) (w 0xeb42e8862707ca 0x192c06386b7062e 0x1341ef86c884e7 0x1f742dd801f0d66))))) (q (q (q (q (w 0x9cc35d85370fea 0x8e400680070022 0x192c07880c70d6e 0x1adc0608685083e) (w 0x440068007018e 0xa4c19a401f8c96 0x11cc0aa42738d4a 0x186c3cc813f0d7e)) (q (w 0x7040b2815f0aba 0x20c36483ed09c2 0xbbc33483350d66 0x192c07882730496) (w 0x57c00f86a502c6 0x5940af886a803f 0x59611c827282ab 0xcd412580af0549))) (q (q (w 0x71c0af81630376 0x1efc21f41bb8d4a 0x1a120e3c4cd07a2 0xee41cf42a5819e) (w 0x8bc20282488583 0xf9c4aa83a08617 0x77c41f432187a2 0x7720f2c1e508ba)) (q (w 0xf041c941dd83b2 0x2f40628608864b 0x132c26788728657 0x90e27085430486) (w 0x1e343aa82a30711 0xec00042a389ca 0xf8c2194001807a 0xc7c1cf403d86c6)))) (q (q (q (w 0xcd6015838e863f 0xd26239849508ad 0xad2108c211080d 0x120410f82e303be) (w 0x9c16041df827a 0x3ca015c37d0056 0x31c39a40f3879a 0xd4e20889408583)) (q (w 0x1b821aac5e30be1 0x8143794367934a 0xe4e3518054871f 0x1bcc1d28351071e) (w 0xe7e0678688871f 0x13942358189033d 0x12242498777103a 0x89448041898de6))) (q (q (w 0xd7c0cb86370b92 0x139421c8809123a 0x1b84376881d021a 0x16b42f78259040a) (w 0xe142df85c50f82 0x1b2c23786f30a56 0x81440e410d8356 0x1bcc0c4810d0b26)) (q (w 0xd9a086c66d07c2 0x43437383b904b2 0x1b2c1c786e90de6 0x31c327410d8356) (w 0x4361c786e9021a 0x1bcc086829901d5 0x2044227834081d7 0xee41be84010736)))))) (q (q (q (q (q (w 0x1ba4379852f01d6 0x452075c10d071e 0x1ba40d584f1077a 0x14ac07586e1071e) (w 0x51c4ab40eb8de6 0xfbc20c86888313 0x14041e884ff0856 0xebc24485190a3e)) (q (w 0x16a42d687550bc2 0x18dc09783650636 0x1a9437081a50312 0x1b2c237810d01ea) (w 0x193c379852b0356 0x1b9c272881d077a 0x1bb41c786e90772 0x1ba41de811501d6))) (q (q (w 0x1bcc4d781ab071e 0x1bac0e786f281d7 0xdb41a8410d81d6 0x3ac37586f3021a) (w 0x43640b819e81d7 0x6262f584770b19 0xa9c2a586230a45 0x13e417282e304ce)) (q (w 0x6ae4128648834b 0x69429381130fdd 0x18b4344821b0832 0xf7c35282a70572) (w 0x4642a0866c834b 0x1a9420c889f0226 0x19b40d5864e839f 0xb8c1f7813b027a)))) (q (q (q (w 0x6940e784ab0d12 0x10f424f86a5103a 0xe0c374413b89be 0x1bac09d86e70772) (w 0x11a424f80eb0312 0x4ec3fa86ec8277 0x12f209dc4ef09e2 0xd942448637044a)) (q (w 0x4743f3887b06be 0xe7c37383df0832 0x2074063864f008a 0x1b9c0c486eb0276) (w 0x1b2c23780eb0e3e 0xf7c122413b8fea 0x44c11281c8834b 0xdac21686370d12))) (q (q (w 0xf640c341ab92fa 0x5b4286848d01f2 0x1d8c386875b0ede 0x6ac2ee85db0eaa) (w 0x1bbc3718987032e 0x137c237841109f2 0x20943f540f98872 0x19b42a08113028e)) (q (w 0x193c02280f907ce 0x1bb40d286e70fba 0x104407586a504b6 0x11bc09d86e9062e) (w 0x14dc36581890dd6 0x138430740f982ae 0xdcc4ad413b8822 0xb7a0b6c3df09c2))))) (q (q (q (q (w 0x13244ad4095812a 0x84c20341898ece 0xfbc09b8197883a 0x106c1088486834b) (w 0x726478874a8357 0x73e1dc837d0769 0x84607c82590dc1 0x20241d7830303a5)) (q (w 0xbec422421b8eaa 0x10541b084288607 0x23c1a2838886a3 0xf7c1b98168811f) (w 0x1d240df85b482d3 0x22420dfc4110942 0x10342b340a7814e 0x39e2b880e6868b))) (q (q (w 0x1b8406381ef0229 0x2b404d411581f2 0xdc03d82f28137 0x106436c4037839e) (w 0x159c13b82b080f7 0x14943cb81f507b2 0x73e2d2859909f2 0x452077c3f701dd)) (q (w 0xdc4a541158772 0xde1be83b90ad2 0xc32158c361082d 0xe9a012c025069e) (w 0x1c820edc26103b6 0x4ac4c740498092 0xc5c20883da84c3 0xa16027828485e7)))) (q (q (q (w 0x209a0cec19d0d29 0x19621a7c62d080a 0x1a521b3c6570062 0x160a08fc641023e) (w 0x1244216843107aa 0x23e047838a86d7 0xdb63a581f50f2d 0xcaa1bec52f12e5)) (q (w 0x2bc04d432b818e 0x5960b283328137 0xa12199c4e50791 0xadc1a7428588ee) (w 0x7e620181f8869f 0xeba113c531044d 0x1394404438989ca 0x77e0af81de871f))) (q (q (w 0x7321cdc46f0755 0xbfc15141cd869a 0xc7619e831c8547 0x2184c4e30611) (w 0x244c0e74001808a 0x198c04886f2839f 0x6e60dc88ea867b 0x9420e2c3630389)) (q (w 0x11cc357434d8c5a 0xe9e0638662873f 0xeae01f81110dbd 0xebe3c687551159) (w 0x1d0a1dac2ad0ad9 0xf3612d83c988d6 0xa821eec46f0dbd 0x1a04038812b0986))))))) (q (q (q (q (q (q (w 0xeac39e80830142 0x69a038c0a110ba 0x1b2403a868107c2 0x1d0c36f83ab0e7a) (w 0x198a1f2c70504b6 0xf940d443eb84ae 0xe141d287050a6e 0xf4c10d41a98756)) (q (w 0x69c27285cb0942 0x1d0c21c874901d2 0x1b7c1b9871d08e6 0xeac39e841107ba) (w 0x174c09180e681d3 0x8c3a6869d020a 0x30405e83e901be 0xf8434080a10ff6))) (q (q (w 0x6a41d5873d07a2 0x30400b869c8047 0x13cc1e283b50046 0xdcc1c283a501d2) (w 0x1cf420880eb0352 0x1b7c0d482530756 0x8e05e8662802f 0x1d1412781790791)) (q (w 0x198c0278223036a 0x180a073c01708ee 0xa1401180e7031e 0x266a011c663002e) (w 0xeac39e837303da 0xeac39e84110046 0x172c189821a8047 0x1d2423583d30b4e)))) (q (q (q (w 0x239c21c8245132a 0xdcc38e858b0e86 0x104400b83ab0e7a 0x8c27483ab0e7a) (w 0x39e23b80168047 0x39c0da853703bd 0x1a74321804f043e 0x4ac08c81290e0a)) (q (w 0x1cf400b86630046 0x6b410b40e98756 0x1d0c0bc80ba820b 0x5c05f866308d6) (w 0x8c091869d0e8a 0x88c0da83ab0e7a 0x198c0998643009e 0x8c1d5873d002e))) (q (q (w 0x4841428642809f 0x4140fb869d03fa 0x13c38285370442 0x198c1d5873d0d92) (w 0x1a040118113002e 0x8e00b847701d2 0xf1427a404f84aa 0x13c38280e70a6e)) (q (w 0x3541c283a50756 0xf3400540238046 0x13e3a280170046 0xe141d280d50789) (w 0x2c23484f30756 0x2ee00b80230e8a 0x1ab405fc0bd07d1 0x198c1da807101cf))))) (q (q (q (q (w 0x104402787050176 0x1cf4011801701d6 0x136c46340178756 0x165c3954023814e) (w 0x8c05f404f802e 0x1142011c0a901ca 0x40402786050372 0x20dc39a82ef066a)) (q (w 0x39c05f80c7045e 0x8e1e080230152 0x8c39580170581 0x13e40d842c8047) (w 0xe1406a858d0789 0x15f437d4071832a 0x1c62038c07104b2 0xd9417f804308e2))) (q (q (w 0x1b9a053c1330e5e 0x10441b640bb822a 0x39609888fc817f 0x193a05dc3df0175) (w 0x2192073c6cb0422 0x1bb2074c4770a6a 0x1b9c005858b08d6 0x3a629a86ef01d2)) (q (w 0x1632080c21d0395 0x22ac37440e981d2 0x106415040e981d2 0x2ec07541058246) (w 0x41205dc0e90dd6 0x33c3448105855a 0x1b8407486eb09f2 0x3ac094c0bb01f2)))) (q (q (q (w 0x8440f786ca8353 0xbcc43888b2835b 0x3e437080eb09f2 0x3a437581a90dd2) (w 0x6b60d6864f0373 0x3e437082c701d5 0x1ba418b80e90dd6 0xff411641a98352)) (q (w 0x137c1a941cb8826 0xfc42ee81c483bf 0x1d2c153833a838b 0x1ba420881ef85e6) (w 0x1bac0d486e7022a 0x45637680eb01d2 0x6a61b083150b81 0x137c1b1848b05ad))) (q (q (w 0x10241bc879283ef 0x1fa400085da83fb 0x10e42078361085a 0x1e34047400188d6) (w 0x39438c85dd0076 0x20d406140e58262 0xec18c85750646 0xc140b8808f0652)) (q (w 0x10e426f86e30dde 0x4c423581a9038a 0x1bac07c86e101d6 0x11940d7403b81d2) (w 0x12240b384bb093e 0x1f042f7890d0886 0x88c01d85bf0b8a 0x18dc12c86cb08ee)))))) (q (q (q (q (q (w 0x6a4072835f06ca 0x2ec373881d038a 0x4c40d686ef0772 0x3a437581b90c9e) (w 0x3ac26f80f90dc2 0xee376846b0872 0x2ee20882f3039d 0x7f427c8353020a)) (q (w 0x1b8409886e30002 0x11ac0fb84df01f2 0x3ac07486eb0872 0xcbc3e8890c81cb) (w 0x104417982a9091a 0xf5423584df09f2 0x3ac37181f701ca 0x3a437581b90c9e))) (q (q (w 0x11ac21c80f90dc2 0xec37483170dda 0x6fc2a4832e81cb 0x104417983830552) (w 0x19b404d802d09f2 0xf441ea83e70742 0x1b8437586e30dde 0x11ac07584df01f2)) (q (w 0xf14374811509b6 0x6e40d680e90076 0x39418082fd05f2 0x2ec1a9409b8dda) (w 0x7f40e584df0262 0x3ac371809b0002 0x1bac0dc864f0262 0xc5c07c86e101d2)))) (q (q (q (w 0x39417e803b0dd2 0x88c40140018dda 0x18441b281790c6e 0x104406680c910a6) (w 0xee23980e90dd6 0x1a2408283e70461 0xe1427c80e70076 0x1bbc1d28317078a)) (q (w 0x4c40d680eb0dc6 0x3a437581b90c9e 0x600080f90dc2 0x3ac00081290dd1) (w 0xee099897a8003 0x26e1b182fb0345 0xb8a05dc0c10d25 0x39629b82e10506))) (q (q (w 0xcaa073c7a70e11 0x101400040e98146 0x3e6149800081d7 0x247a038c0710e41) (w 0xf843954115813a 0x5c611782ee8253 0x5e629b80df0845 0x9220cbc19707dd)) (q (w 0x13c411782dd01b2 0x1cd400b872a8347 0x6b627c87da8353 0x158a0b6c41102d9) (w 0x25416941b98456 0x6fe2118000812b 0x39a0e5c92f0001 0x39e29881650526))))) (q (q (q (q (w 0x18e0c88063040d 0x19d2011c0230cc5 0x6a20b2c3df07ce 0x646279885f077a) (w 0x198a0e7c0030cad 0xeac39e41918322 0x81e3ba842c83ef 0x151a108c80f0759)) (q (w 0x21c32c421784ee 0x87612c865a8437 0x1912079c0f30205 0xc9c3284103864e) (w 0x138426f8724843f 0x8b612c86588457 0x16a203fc4e100fd 0x12ba118c31b0546))) (q (q (w 0x13e4082424f8a5e 0x1c6c133835684ef 0x4ac30b428387be 0x2c419a8672850b) (w 0x9e433b4293915e 0xeec37d42a98df6 0x14dc0cb42c18dfa 0x220c00b4137826e)) (q (w 0xa4400041978062 0x98e13185028523 0x2169c4c912c5 0x20dc00042d78642) (w 0x2be057800085bb 0x20fec3d503f9 0x8cc00040a18142 0x13cc229844c8467)))) (q (q (q (w 0x136c1d182930ce6 0x1e3418142ef873a 0xc06454800085fb 0x236a14bc531052d) (w 0xc0e303857f04f2 0x2125c24b0001 0xa3c00042498492 0x2a60548000851f)) (q (w 0x2055c0ab0001 0x25c00040998132 0x27604e8000812f 0x2052c0a50001) (w 0x5d400040b18162 0x8be117800082eb 0x20bbc1770001 0x1a3c000429f853e))) (q (q (w 0xc5641180008627 0x218dc8070001 0x1fec00042898512 0xcbe45380008643) (w 0x219ac8e30001 0x20e4000436d91b2 0xeae3028000873b 0x21dac4830001)) (q (w 0x1ab400043c9918e 0xf4e38d8000879b 0x21eec90b0001 0x1ebc00043e5921e) (w 0x2e605c800087d3 0x21f7c4bf0001 0x1bc00043f189aa 0xa6e14d800080df))))))))) (q (q (q (q (q (q (q (q (w 0x20a7c14f0001 0xd6400043f38aca 0x7ce0f9800086b3 0x214ec29d0001) (w 0x161400043c7878e 0x1611c800487eb 0x2051c0a30001 0x8e42ea43f792ea)) (q (w 0xfee11c85f287f3 0x21fec6210001 0x158400043ff8bfa 0x10163d480008803) (w 0x20ccc1990001 0xec4000405d80ba 0x1b603680008763 0x2ca1ebc3d70001))) (q (q (w 0x91c00040b38472 0xc2e1858000848f 0x2203c7ab0001 0x8e419e434f869e) (w 0x5360a680008473 0x2074c0e90001 0x68c000417182e2 0x8e01180008347)) (q (w 0x2072c0e50001 0x39c0004115822a 0x5e60bc800081cf 0x2127c24f0001) (w 0xa4c00042838506 0x617780008527 0xbbe06680c90c11 0x119a10bc26b042d)))) (q (q (q (w 0x982135c3e7085e 0x5a19ec4c50992 0x14d44b940178062 0x1036041824a8813) (w 0x6f414a80f30211 0x6f605483e881e7 0x230c39681410175 0x1a8c39a42958df6)) (q (w 0x2941954295852a 0x2941e6832a814b 0x1792052c157052a 0x37c4d741578bde) (w 0xd9413540df8e6a 0x50c0a586770c7e 0x44c05280f70df6 0x1cb4085881b01be))) (q (q (w 0x5e40d141439186 0x5e60f381b68297 0x1ac0e480730fa9 0xc04190805f04ce) (w 0xcac06c80dd021e 0x13cc23984b3096a 0x15c42f1817909e2 0xab43a586290c4e)) (q (w 0x35435b814b0df6 0x206c08980a50daa 0x37c461872d0216 0x29a02fc0bb0286) (w 0x3da053c1b707c2 0x26bc39a40d9814a 0x4fc0b3840c81bb 0xc5206fc78d0546))))) (q (q (q (q (w 0x1e41a1806b076a 0x10cc216835f1036 0x8bc07080df0bba 0xf84053863f0202) (w 0x1c8402f86b70256 0x1cbc36a846f0fba 0x230c39680a500ba 0x14ac06c80d5040a)) (q (w 0x1ae06c83f680bb 0x374035805d0ced 0x6dc000405d8e6a 0xf9c1ef87a30e42) (w 0x230c39680d507a2 0x9dc05d4001814a 0x230c39680d90002 0x53c172400180ba))) (q (q (w 0x437d805f05c2 0x17600086fb0a6e 0x3ac02f82b701c9 0x437d805d0d6e) (w 0x3540db857c80bb 0x222035c0010df6 0xf8413e824304b6 0x145c39a40798126)) (q (w 0x1adc02e806b00f2 0x17c05288c30e5a 0x1d202ec0010df6 0x19dc00086fb0d6e) (w 0x206c3a5405d80ba 0x92a02fc2a7057a 0x1064157406b813a 0x226199873e80f3)))) (q (q (q (w 0xbfc1e981c706d9 0x1712049c7550f1a 0x4fc17f846b02ae 0x34430540a589ca) (w 0x66c46e40a78196 0x154c46f40bb8c96 0x46405d83d10a62 0x196c20c864b0336)) (q (w 0x9408440bb82b6 0x147416c84d303ca 0x2342012c49b0a3e 0x16e0f0805b061a) (w 0x7a40be80d10661 0x32c02d80f305aa 0xd9c01283870806 0x126c29785190572))) (q (q (w 0xadc325819b0c5a 0x19141fd8630804b 0xa9c32b84e9004a 0x191c0ad865b0832) (w 0x96325834f0572 0x2ec322852f0681 0x191c15b82a7004a 0x192c316849b0572)) (q (w 0xb941b781dc804b 0x259c04081f901fa 0x66c159852f0682 0x192c316849b056e) (w 0x9c059405b804a 0x147c269839908ba 0x14bc002849b0a32 0x18b41a7802500b6)))))) (q (q (q (q (q (w 0x1615b864b0336 0x13943aa828d0125 0x3ec294402585fe 0x942ee86230856) (w 0xf4428c802109ee 0x13fc14b84990d46 0x195c14584ef08d2 0x56c32d84190c96)) (q (w 0xe4c0db40258cba 0x14bc0128385134a 0xadc153819b000a 0x191c325862d0566) (w 0xbcc47440058572 0x1c7c4c686590cb6 0x198c15c8647054e 0x1dfa012c537000a))) (q (q (w 0x51432c841f062e 0xfb417f83fb0b1a 0x3ac0cc405b8c8a 0x195c325814900b6) (w 0x1504322405b8cba 0x14dc15081130232 0x196c1ef84190c96 0x9432b825b00b6)) (q (w 0x191c002866309f2 0x1615382b70572 0xd12012c3ff0041 0xe2202dc36b0562) (w 0x4a4340408188d6 0x3f420d409382ca 0x9c0c081d90332 0x14bc07c83dd07ca)))) (q (q (q (w 0x1a8c2c64027849e 0x2ee02e822c8167 0x2ec06cc6a30041 0xa5c295820e8177) (w 0x1bec35b82270426 0x38c07c40dd8176 0x196405d86fb01ba 0x17410d40dd80ba)) (q (w 0xf141ca83dc81c3 0x2ec37d80e1134a 0x1a8c06e805d0166 0x86409e82e28167) (w 0x376169895a8177 0x172070c1b50041 0x5dc01040f3818e 0x25c119824a81ef))) (q (q (w 0x11c417f8230812f 0x3f6300802081f7 0x1c54316814b01c9 0xa084c3e9051e) (w 0x1532085c1090152 0x43e00b84e102ca 0x1e04072832f0569 0x1d6c3a4841f0d2a)) (q (w 0x43c33c81970b7e 0x42405480a10106 0x13841b980d5003e 0xc5c467810b002e) (w 0x19e2050c53701e6 0x35400f889700ea 0x35400f807481cb 0x91412d867a80eb))))) (q (q (q (q (w 0x3941ef80750822 0x1d605085110a6e 0x3ea050c25b0e6d 0x1d407940e582d6) (w 0x1d400b80f280eb 0x82001c5970006 0x18b404a40758362 0x196a04ac2970452)) (q (w 0x3ce3f086950236 0x3ee1bb81250cb5 0x1c8a084c3731125 0x7dc1e088f706e6) (w 0x45c091867907ee 0x4e40e7410b9186 0x1a141e083210146 0x30406a80db0216))) (q (q (w 0x31c00080bd018a 0x183409186848003 0x42e45f811e81b7 0x36c0858001078d) (w 0x44c06080c5017a 0x4c432040019186 0x4cc32d40bd8c56 0x19412840db825a)) (q (w 0x15c15e8289003a 0x761ce82490496 0x8bc07883fd0c16 0x2ac00e406581ea) (w 0x19409886bb0d6a 0x36c05e80cd0192 0x44c161822f01e6 0x4442c6401d8002)))) (q (q (q (w 0x3ea00ec01d00cb 0x6000801d00ca 0x7634e86a30341 0xc3205ec2090bb1) (w 0xbc445c847302aa 0x6ea06dc8b90622 0x13c423b853700d2 0x3541dc89af09e6)) (q (w 0x1a6304831105e2 0x182403480c70c95 0x7c178406985e2 0xa3419c81ba81e7) (w 0xbe41cd85a90eaa 0xe9418885bb05e2 0x15407980d500d2 0x3ee0348311032a))) (q (q (w 0x58448d80390361 0xbc407d802108ee 0x184c2f0897c8073 0x73419182230b5a) (w 0x70417c830f062e 0x3ec010847701e6 0x1834208803905e2 0x16ea01cc06901b6)) (q (w 0x92a01cc03908d6 0x7c40c80830122 0xf7c27c82f102c6 0x180c06d860d0b7a) (w 0xbdc48d80390d9e 0x21c12a80bc80d3 0xbc400f803908e6 0x14dc1cb84f4810f))))))) (q (q (q (q (q (q (w 0x246c36781bb0e2a 0xe4178847305ee 0xe42398069010e 0x3c40d086a88073) (w 0x1a4351860280d3 0x21e23b820880d3 0x9ca05ec0d5003d 0x21c01040db864e)) (q (w 0x1a405e860b01b6 0x81402a40698c06 0x1c7a02ac6030d46 0x15430486030a56) (w 0xedc295897280ab 0xcb4301833700aa 0x182a043c0690662 0x182a043c08704aa))) (q (q (w 0x21c2ec837d01c6 0x180c19b8055076e 0x21e0348331065a 0x182c12c80270bb1) (w 0x1a8c010852b12e6 0xcb419b8055076e 0x180c04380690662 0x15606782ee804f)) (q (w 0x5a034c2c7002d 0x51c0d5408782da 0x36e09d8016817b 0xd32071c169002d) (w 0x11e40bd40f1845e 0x3ee01c83d681e7 0x2152085c479124d 0x10e402680810a0e)))) (q (q (q (w 0x16b41ae80210016 0x10f404485cf0bf2 0x172c3aa85e500fa 0x13842358373067e) (w 0x82005c2ff002e 0x11d4010404d8442 0x226111802080fb 0x82025c04b0041)) (q (w 0x5d40104047808e 0x4460c68020821f 0x8208bc18f0041 0x6cc0104119835e) (w 0x46e0ca81928043 0x14208fc1950301 0x11cc22b4051832a 0xe417b80270926))) (q (q (w 0x3dc22d40278c06 0x96c2ec825504b2 0xe417b809f0c16 0x1604277412588e6) (w 0x16ec18181de8253 0x3dc11783ef05ae 0xbd401385050072 0x57c1988337065a)) (q (w 0x1764098811104aa 0x4a429a85370c1a 0x4b62c0884f0c12 0xa8c1ab8241027d) (w 0x4e617f83df0f1a 0x13ca09dc58110d9 0xc5c034413d8b02 0x4f41de860900d3))))) (q (q (q (q (w 0x4ec30683250b7a 0x176401385050072 0xcdc19682f50006 0x16f20a1c0d5003e) (w 0xf04304860d00d2 0xc2ec83bd0786 0xf3a0a2c4f300d3 0xcc419b8409058a)) (q (w 0x1a603480d5003e 0x69c46183df0c19 0x91c2de80690c12 0x7c17a8039004e) (w 0x11cc2dd814301aa 0x17640a18253028a 0x1604427401f8006 0x5fa034c2570073))) (q (q (w 0x95c2ec81438b02 0x51600f860b04aa 0x14d43fa800b0b75 0x7c1e2813c828f) (w 0x4f60a38385074a 0x4f40d389ad0b75 0xe141d2801f078a 0x9c0a3860d07be)) (q (w 0x51e2c084f4827b 0x182c27782590b01 0x97c2764149803e 0xd4c0fe8769126e) (w 0x137c18b84110706 0xf9c26e84f704fe 0xce400a82f5024e 0x10e40a485d90396)))) (q (q (q (w 0x1fd423485810b76 0xbdc01382e709de 0x22e4306822f074a 0x182c09e85bd028a) (w 0x46c0964015803e 0x98c12881c3062a 0xcdc26e82650a06 0x5429b81bb05ea)) (q (w 0xbdc09e85bd045e 0x7c30580270a0a 0x4141524015828a 0x18342ec80fb09f2) (w 0x9c2c086af02fe 0x46e00a8609028a 0x49600a81250c11 0x92c18a82910169))) (q (q (w 0x17142f7838f02ce 0xd841b18319011e 0x37c2d485b90b8e 0x16dc2de84e105fe) (w 0x8bc2dd843908da 0x9642ec802701f6 0x182c30488ab0c1a 0x46c00a8145003e)) (q (w 0x176429b871f024a 0x182400f860b04b2 0x32c00ac11b002a 0x9e0628014803f) (w 0x9a047c07d013d 0x2a40b8831f0702 0x34400a402789e6 0x2c40158320813f)))))) (q (q (q (q (q (w 0x37e05180268057 0x3ee07e800b0e6d 0x3ec391858110bd 0x189c060819c81f7) (w 0xc37e833f0ba2 0xf043918373002e 0x23dc39e40fb81f6 0xa4c18f851306e2)) (q (w 0x9c0b881bd0d2a 0x217c1e080a90182 0x46e00186fd0fba 0x5c1b980610db9) (w 0xc37e811b0e46 0x1bf407d8253062e 0x3dc19040618006 0x13e42e6887081f7))) (q (q (w 0x49608786b48237 0x19e2096c11b08c1 0x2c405587230212 0x4941908083025a) (w 0x95412c811b0d2a 0x1cf2084c0610cb6 0x196c12c810901b2 0x76c08c410980c2)) (q (w 0x128c3ce411b84a2 0x7c410541258556 0x13b429182bb0f2e 0x1102096c4f90872) (w 0x2294271848d02de 0x4f6271827b091a 0xa3c075811101e1 0x17940fd81d281e3)))) (q (q (q (w 0x117a0a2c4390102 0x520a4c07d01ee 0x26009800f0012 0x22007c0610e59) (w 0x474331401380ce 0x4e438240618d3a 0x3c32d40678dfe 0x52e13684fa801f)) (q (w 0x44003800d0029 0x31c0678646800f 0x460098076801b 0x4e20c80cf0d21) (w 0x4609a80590021 0x55634e84670cc9 0x16400883690011 0xc9c31540118112))) (q (q (w 0x4609a801080b3 0x10541b084a10f69 0x56e03e84ee82af 0x1a4412a80c10cad) (w 0x5061ef81410072 0x3640a08255074d 0x1604350414184a6 0x8ec12983bb02bf)) (q (w 0x196a0a0c0c70282 0x1a43284161864e 0x58e29b871e80d3 0x95c2c0406980d2) (w 0x1a437c865712ee 0xf7c38240698282 0x14dc0a341658dfa 0xfac1ef8160828f))))) (q (q (q (q (w 0x1a40b2814702d3 0x362034c141135e 0x95c0db416d843e 0xa6404a891682df) (w 0xf840814095800e 0xe94295809502de 0x5b406c816107a2 0x1be204ac0690282)) (q (w 0xecc034410382ca 0x5a60b4816e82c3 0x1f043b780790259 0x2f431e897d0bb6) (w 0x4f409b86910832 0x24c1f183d50872 0x1c8c39284f908d6 0x6dc39587270e0e))) (q (q (w 0x40c12d8537074a 0x24720b6c0070282 0x2f432180410b5e 0x1d0c473806108d6) (w 0xf7c09b82390cc6 0x4de00385370126 0x12e4260811102b1 0x2040b384890232)) (q (w 0x156c3aa83af02b3 0x2f408986410082 0x14dc2c0804d0a82 0x1c12d873708d6) (w 0x7dc1fc83ed0cf2 0x96c0b681370cb6 0x1a404a810302d2 0xf441d28161006e)))) (q (q (q (w 0x195a01bc0070282 0x1e1408340418f76 0x1c0d2406986c2 0x4de1dd80fc812b) (w 0xde06388ab006d 0x42a0a0c079030d 0xe2c284837505f6 0x42e3c68763071a)) (q (w 0x3aa0b0c0070511 0x1c0df40eb800e 0x5b6003819a82d3 0xfba0b7c0070769) (w 0x1c27f4175800e 0x5e6003862c82ef 0xdea0bdc0070579 0x1c036417d800e))) (q (q (w 0x2f600380bc80db 0x4020c0c0070615 0x1c1f84101800e 0x17e003805e830f) (w 0x3c205dc0070175 0x1c08d40f1800e 0x41c30f8350800f 0x128c17e8566820f)) (q (w 0x9a40ab84c90bba 0x2014216820704e2 0x106401a82ad020a 0x37201ac4e90246) (w 0x3206ec419023a 0x9ec0854035806a 0xe443fc85dd05fe 0x4fa085c4e911fa)))))))) (q (q (q (q (q (q (q (w 0x1bfa08dc72307f2 0x3ca091c743134a 0x9b413d84a306c6 0x374085887b02af) (w 0x23ec08e89430832 0x138c27c8091020e 0x36442787050df2 0x96c37a843d0b02)) (q (w 0xe7c12d86510dfa 0x204042842a831b 0x17143c685ef0bba 0x33c09f80611272) (w 0x213c3a1872b0122 0x13429b80d901da 0x36438240618b02 0x55c0c4406180c2))) (q (q (w 0x374083810b1286 0x13e4048811d0832 0x197438987250d2e 0x24c449b408189c6) (w 0x21608e84191286 0x1874317817d02a9 0x4fc2d4879b123a 0x1a4404882ff0272)) (q (w 0x3762718505010a 0x142ee83470859 0x6dc32381390832 0x33c040846b01ba) (w 0x1340a38537109e 0x23ea040c581074a 0x19c06ec5dd00f6 0x1bfc235884f0df2)))) (q (q (q (w 0x18428280810ca2 0x18601b818d0b02 0x17142f781590bc9 0x1c8c08d846b05fe) (w 0x14dc42783bb0e6e 0x19e2c0804d028e 0x19c16086a10df9 0x18406c81f709c6)) (q (w 0x160401b83a5031a 0x19e12b865c80c3 0x29402c80bd07f5 0x5ac12b865701ca) (w 0x11cc0b1805980ce 0x19e29b8061006e 0x19c408825b00b1 0x16629b8061006e))) (q (q (w 0x18402c825705d1 0x213a02cc061043e 0xd432b406188e6 0xbac32f865b00c2) (w 0x179201ac39f04aa 0x1e642f6838b047e 0x198c13a87d70c36 0xe432b82ff01b2)) (q (w 0x95432e846b09ce 0x16401b8253006a 0x11bc3f54035818e 0x10c1b28037862e) (w 0xd9409080368073 0x4cc01c40438086 0xf9c19e879280b3 0x42437e40618256))))) (q (q (q (q (w 0x197c001870080cf 0x198c00187048103 0x197400186fe81cb 0x42e02e8658820f) (w 0x1caa059c0b30e69 0xc05980170502 0x48606680148237 0x194405e80430c55)) (q (w 0x1a2c00186468087 0xd40bf86fa817b 0x1054034412b8b02 0x15c07780108267) (w 0x95409540118096 0x14dc382404b84ae 0x160427780578a56 0x334008801481df))) (q (q (w 0x19bc06486390b0e 0x4405681208023 0x214a008c66f0192 0xc5c208812f06ca) (w 0x12ec13d87f2815b 0x2fc03c849f00b6 0x1d8c2ed86270eda 0x1d6c2e8835f06c6)) (q (w 0x47444088530b96 0x18e400880890d16 0x138c2c08317015a 0x13e418487010dea) (w 0x1be437e804b0822 0x4607781290a6e 0xd40a383bf0091 0x16c43286f880b7)))) (q (q (q (w 0x462c080110a6a 0x14dc0b280db0df9 0xc404881290a6a 0x95c12a804b0022) (w 0x2418383488023 0xc64c680a08013 0x14ac2c080110321 0x16040bf86508097)) (q (w 0x440e7885f0022 0x2084429405b8b02 0x18ac165849f0112 0xec3a587970912) (w 0x1d8c2ed86270696 0xeb42e5875b0ba2 0x4408584110b02 0x13bc02584f9006a))) (q (q (w 0x4408583170b02 0x73c2c0885f006a 0x18aa01dc01100b6 0x8d405d82db0072) (w 0x1412d81070676 0x10443288537012a 0x30401a80110216 0x127c03180d28073)) (q (w 0x54421c8317047a 0x11bc213816d016e 0x104419d823709ae 0x12e00282e305be) (w 0x3944cc80430c89 0xcec11a81770096 0x14dc002825b020e 0xd408584110ca2)))))) (q (q (q (q (q (w 0x502021c011017a 0x1d540dc862702e6 0xeb44c385cb0ba2 0x42c208831705d6) (w 0x4f421c80350022 0x138c27c81070872 0x26bc42f870508e6 0x2f402180030782)) (q (w 0x73c040846f0072 0xea01cc03b0022 0x57a01cc03904a6 0xd4008800f077e) (w 0x4401c800f007e 0x230c32b403b806a 0xe4007803b0022 0x3ca01cc0350022))) (q (q (w 0x52c1678509017e 0x17443b1835b0c4e 0x13a442384f90b96 0x42c00b83df06e6) (w 0xee01c80350022 0xc5c01d84110489 0x44085801707be 0x56a01dc039006a)) (q (w 0xec00780438a6a 0x1972025c0350022 0xe409d804b0016 0x4401d800f0216) (w 0x96c3284039806a 0x3c01f80388097 0x4601a80110076 0xf2a01ac03f001d)))) (q (q (q (w 0xf0406f403987c6 0x32c04f403b8022 0x452015c02b00b7 0x9407d8007022e) (w 0x4403e80f7045e 0x96412d870480c7 0x81401d866300c6 0xae008802a80c7)) (q (w 0x1e600880e90cb1 0x1ae008823300d5 0x8bc063814d014d 0x1d2040c01100f2) (w 0x54017c117005e 0xc5c208821080eb 0x1d2048c3e7024e 0x8bc0a680f700d6))) (q (q (w 0x2492035c07d0022 0x75c004813500a6 0x15541bf86470592 0x112c22a88710e96) (w 0xf4425d86270912 0xd7c1b185cb0ba2 0x99c42983ad0422 0x5d40b38249042a)) (q (w 0x18ac32281f3015e 0x164030849f0946 0x13e420883830266 0x11bc32f82eb08e6) (w 0x3c000831703fa 0x8bc0a6805b007e 0x964040803b00c6 0x12a004c01100d6))))) (q (q (q (q (w 0x1bea025c0090076 0x8bc0a6805b04b6 0xe82029c0110012 0xe04039807701fe) (w 0x854028801503fe 0xd7c31c806f04a2 0x189c48c897d00be 0x174417c85ad0bb6)) (q (w 0xeb43b085cf0eb6 0x19bc057829b02ea 0xc5c02284110122 0xec031825b08de) (w 0x1ac117814d00b6 0x4402580530012 0xec01886fc8077 0x10f4035803f0012))) (q (q (w 0xc625880e08013 0x92a01dc0170165 0x44124404b8022 0x14e00880ae80a3) (w 0x2c202dc0110139 0x4412e405f8022 0x1ae008822e80c7 0xa7a039c01101f1)) (q (w 0x4418940758022 0x206008831480ef 0x58204ac0110635 0x44190409d8022) (w 0x29e00883008143 0xcd2056c01101d5 0x440b440af8022 0x2de008839c8163)))) (q (q (q (w 0x5ba05dc0110755 0x441e440bd8022 0x30600883dc817f 0x2e2069c01107d1) (w 0x440ba40b98022 0x1be008806e81b7 0x53a06fc01105b9 0x441f940e18022)) (q (w 0x3a600881f281cb 0xfd2075c0110539 0x4404540ef8022 0x28e00880a28117) (w 0xff207cc0110a89 0x4420040ff8022 0x45600884048217 0x1b2090c0110761))) (q (q (w 0x440c0406d8022 0x4a60088406824f 0x5c2061c0110185 0x44011412b8022) (w 0x39e00880e68047 0x262097c0110395 0x441ac40998022 0x4e60088282826b)) (q (w 0x2a209dc011030d 0x4414940a98022 0x5060088290827b 0x3da055c0110155) (w 0x4408740f78022 0x60088000821f 0x25a013c011004d 0x4401240978022))))))) (q (q (q (w 0x3ee00880fa804b 0x3c20a3c0110291 0x2ac00a40118022 0x241e280fc8157) (w 0x4dc047865a81e3 0x4d403e802e811f 0x3ec07b80090cae 0x44403e800681fb)) (q (w 0x1ac0118135817a 0x1caa0a4c02501ee 0x3dc0358009026a 0x130c329414b804a) (w 0x7449c82ad020a 0x1cf43408093019e 0x1c08880bd013a 0x1ac004813700fa))) (q (q (w 0x52c0a4802501ee 0x5205ec14b0076 0x25e07b80a3012e 0x23c082c2770019) (w 0x34404b80ff07da 0x23e05e80fd01f6 0xbc04b889301fd 0x23c03c837300fa)) (w 0x3ec04180f701fa 0x8f817a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532513),(1,1581209),(2,106115691118616),(3,8560140528398481260584),(4,1876181),(5,6778708053),(6,14428651544),(7,123159664394264),(8,12953559080),(9,968390474627539028),(10,9798992004),(11,8322211925),(12,5132036476173130536090726915252366),(14,711636915207782425),(15,14429503620),(16,1044931881714384936),(17,16912449560),(18,15369469992),(19,118761551241348),(21,1761493),(23,127554355781672),(24,9482693934552752128040),(25,17281951861533844799669548812526157849),(26,117654186958872),(27,29319919505397765680398344),(28,123315045764145496264917058),(29,14362312789),(30,1585335794821341216),(31,1843241),(32,9298113859840010592280),(33,15369773096),(35,79723788034088),(36,14363033684),(37,11946721428),(38,12953460776),(39,12987471685079710531616),(40,12617924756),(41,14295474325),(42,10671390806),(43,17247993920),(44,3579091736497744060433),(45,14295408787),(46,14362550358),(47,14295408773),(48,37782510954693659789369373),(49,20938293272),(50,225),(51,123158187999319),(52,549492487162028064),(53,179),(54,140754468700334),(55,1556615),(56,963886874261528601),(57,16980123837),(58,16980091037),(59,16979828884),(60,125908443381784),(61,1585320401322631193),(62,15638241320),(63,37783433323425292444385340),(64,1540260),(66,5192774756587340056849607729340441),(67,436896998315261972),(68,11879456808),(69,16980115520),(71,125898443784216),(72,563003285573967897),(73,1135023664799686749),(74,16979828869),(75,125904350134312),(76,10537312403),(77,99135754568062822179479577),(78,12685000861),(79,14429601924),(80,1343636),(81,15369183365),(82,454914145603846164),(83,1540229),(84,14295441557),(85,86321663197318),(86,12953559214),(87,972894631594852505),(88,17181450400),(89,14362312790),(91,11946795156),(92,125358822826131),(93,9298023809293376258196),(95,972875386785570949),(96,16980123796),(97,7221260810945623479514783197495300),(105,1540244),(108,2072616),(109,117109935161501),(110,125736218204617590220259353),(111,12617924741),(112,12953575601),(113,436896998315253785),(114,125906028044421),(115,16980345025),(116,14295531677),(117,140754468700333),(118,127553550385176),(119,140754468642973),(120,1031447474332696616),(121,4021840609816753848364),(123,15369281576),(124,1008912429336199264),(125,15369142312),(128,12483698833),(129,9298167936027263213632),(130,7932662954981017002008),(131,125351036977176),(132,123151745474625),(133,1008912429335969820),(134,14056873898312282120217),(135,11074052136),(136,11745419304),(138,12617752723),(139,11208286248),(140,1044931881714614312),(141,1008923978503823484),(143,1026915284114505769),(144,140754468700347),(145,1026939470618591296),(146,210015110045743),(147,12953436308),(148,14295728275),(149,14295531673),(150,520010942143569022337934106782374604259372),(151,14295769245),(153,67076719501344),(154,9335083929527496507432),(155,125909182636072),(156,126035128849273411945013316),(157,140750441668753),(158,120960776315013),(159,1531279404817883156),(160,12953559197),(161,1581096),(162,3992318007128340091912793924599576203434164290),(163,129757741613096),(174,16980287641),(178,9298167925025503092800),(188,12953575596),(189,12819202207),(193,235303877722174),(197,108209708009452894366793734),(207,12544240884268098887705),(212,138552828133500),(214,4612208495364099522620),(219,119302783664152),(226,4612140935321771155488),(228,37782400143611083771740192),(231,14227767320),(246,1134986279256858705),(247,6567603895725869219927),(251,16912449632),(254,4612122917624860950560),(256,16040476847),(258,2072805),(267,15089999660526313381934),(270,1008889885857685545),(277,125358553669749),(290,454915245585653845),(294,140753059356825),(301,1876161),(304,37783433390982036237852701),(311,14020088509750529450013),(315,563003285909807135),(319,2535603289261842429467073706270749),(322,287231408701640696422654517268),(323,876630),(336,4501442454832206561312),(340,7896071240446439505981),(358,1044958273215299609),(373,548888),(386,12544240884268098854917),(398,2515281262251981731508037960089628),(399,8597155632980245651604),(404,15053020595190753755202),(413,855781792514031703),(426,2924897),(443,702645111263600673),(449,563010433540956247),(463,15369773271),(468,227055460081726),(492,210013029638203),(493,210562785665094),(697,3252517),(700,3449191),(702,1769665),(704,1908776),(708,3350833),(711,1878056576125411410),(713,12544222866020157857817),(714,3252537),(722,14942340130748496445506),(725,3449161),(726,3481929),(744,3514711),(753,3514721),(758,3449189),(759,3481957),(780,549492486222389279),(793,105563385004096),(794,107603142224867673034735652),(860,141301472264276),(862,5829873772402676318229),(911,17181630677),(928,8264843990133075779605),(933,210015110283326),(941,3383639),(948,37783433323428041827393568),(951,3383679),(966,3416405),(972,3449173),(973,3514709),(992,3383655),(1003,1711436585662906428),(1018,2097381),(1019,309521886338924840862301519904),(1020,309521886338924839761984585760),(1022,15369691289),(1023,14020376745076497219676),(1037,117658348167263),(1044,1585320401255530525),(1056,864776896871931929),(1057,1535745066797269000),(1063,15571017941),(1071,15571001497),(1085,4612172460519766794272),(1088,22951944223),(1094,1855564962240602120),(1103,4612181467719021535264),(1104,117658348617861),(1139,1135032458745126981),(1145,196819360079910),(1146,549486988798468127),(1149,118210385412126),(1164,12101532530699875459097),(1165,108312969494662),(1185,37783211944482007742152735),(1187,14610298741271156064322),(1204,13134644787616005505101),(1220,8154411193433619882016),(1231,8153897781426362400800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2654837 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa400d8031028d 0x27427780cb016a 0x2403e80070222 0x3ec01280f700d6) (w 0x3c2003c08f01aa 0x1e047800701aa 0x1ac07280990029 0x10c003401b81f6)) (q (w 0x2b40888118800f 0x1be403e8029809a 0x1c01280f70012 0x4409a87048063) (w 0x1c01280f700d6 0x99c4a188fa809b 0x13433783ed09c2 0x6c37e88410062))) (q (q (w 0x25c01280110ca2 0x4609b800701a2 0x1bf43288841010d 0x25c00d80290df6) (w 0x9407b807d005e 0xc400380fb0106 0x73a003c0430022 0x46004800704b2)) (q (w 0x1ff432d83df04ed 0x3410280230022 0x1a00dc00704b2 0x14200dc01b007e) (w 0x1e2012c08304ce 0xa600d800704b2 0x21c1ef80250fed 0x5c27c806b0822)))) (q (q (q (w 0xbe00b84e1004b 0xbc003801b0069 0x96400080290022 0x28c3194011800e) (w 0x7d404d80f28037 0x1dbc2d583d903aa 0x250c44f887b0542 0x47420c85db0bbe)) (q (w 0x194427084f900f6 0x1ff438281030dfa 0x1be421e808b073e 0x44003846f0012) (w 0x1bec47d80110df6 0x6c32840078022 0x1fd429a86fd01c6 0x1a2c00486f9000e))) (q (q (w 0x4400d40298022 0x32407280148037 0x6c3288841019a 0x1fd429a86fd004a) (w 0x1c00b84e100d6 0xa400480110df2 0x37c00a400784b6 0x17c00a40098252)) (q (w 0x43c025401180b6 0x13242c7401580be 0x5e150842d0bba 0x2aa00dc10f003d) (w 0xd5401e401f8132 0x11ac0a2402592d2 0x7c00d80a08053 0x744106401b81a2))))) (q (q (q (q (w 0x7240d683650b12 0x1fdc15386190072 0x99c12886931036 0x7ac088813300aa) (w 0x14c00a80db00a2 0x196409887310e16 0x2cc26f84f900ba 0xbe003806b0e5e)) (q (w 0x99c037801f00a1 0x13e415087f7054e 0x29c02a403180d6 0x44415f8250806b) (w 0x9dc3498035013a 0x1ac017872107be 0xbe00d86fb0166 0x17bc2ee88290051))) (q (q (w 0x1e341b187c10b5a 0x139414285bf0b8a 0x1a04420808d0b26 0x15c47387430e3a) (w 0xa600380230d72 0x9844a3859500c5 0x6dc32e8645038a 0x427c828705d6)) (q (w 0x33c34b4035800e 0xe6003809304ee 0x177417f846b0271 0x8ac130842d0cea) (w 0x13e4009803d800e 0x17b418280c28027 0x85c3eb861b0f32 0x102c4a383290ae6)))) (q (q (q (w 0x9e403f403f882a 0x492021c2ed0ce2 0x11ac09c803f0c46 0x1f5a01fc2ff0872) (w 0x10c01f404b821a 0xe401e8013038a 0xa1c0498001006a 0x4e003822b09f2)) (q (w 0x59c30e87ff0101 0x67c052879b006b 0x1be4328866f011a 0x13e411580130dfe) (w 0x13bc27980930052 0xbc2c0884f018e 0x5402a4013800e 0x67c390401580d6))) (q (q (w 0x1e642f1804f002a 0xf9c3eb861b0c3a 0x19dc1bb82a909be 0x2cc02e872f0cb2) (w 0x1c01780130df6 0x5600d872c8027 0x19e413c83ed0095 0x31c391865b002a)) (q (w 0x1cdc26f8581109e 0x1bf40fb80070e5a 0xab400b40138026 0x36400940158832) (w 0x41401140138286 0xf4407540178082 0x20c0b3811f014a 0x14ac03b80950102)))))) (q (q (q (q (q (w 0x195c32e801700ea 0xac063801304b2 0x4e406e4017800e 0xbfc04581650e0a) (w 0x1bfc32886f908da 0xac00980c7002e 0x540064017800e 0x195c32e864507c2)) (q (w 0x36003825906ee 0x2943cd84f90069 0x1394046819f0e0a 0x1be4337808b02ca) (w 0x31c00686ff0ca2 0x1c0158013002e 0x454053809e801b 0x250c01140158282))) (q (q (w 0x89416f826700e6 0x2c432381510226 0x13941f080cf000a 0x195c32e86450a6e) (w 0xac00680150006 0x8ac0424017800e 0x6e00380930e56 0xa606080a70169)) (q (w 0x544112801b00e6 0x33c06580b10d22 0x3400a80030a6e 0x21200dc0170056) (w 0x54434b802f844a 0x1d0c11580cf0162 0xd600380930006 0x23401cc843033d)))) (q (q (q (w 0x1874137403f8d02 0x4fc13f812d0f36 0x1a3435e86651052 0x2142ee85f50c46) (w 0xfc27c8139004a 0x2c40a88113044a 0x10e417f84e5019e 0x1140018537006a)) (q (w 0x24c009846f050e 0x3400b802b002a 0x32c01440178036 0x5c00dc0730006) (w 0x36015800d002a 0x1bf400980c70439 0x34400f4015801a 0x3400a80f50216))) (q (q (w 0x44c1f68038802f 0x1d0400d80b103ee 0x11439180170cf2 0xc29b865b0e3e) (w 0x4c0068737002a 0xbc0a8400d800e 0x2c439784df0d26 0x4bc33b83e70a6e)) (q (w 0x196412c86fb00e2 0x2cc396801300ba 0x1fe200ac007001a 0x18fc004836504ce) (w 0x5415c813b00de 0x4bc089867707ce 0x13e429b80710162 0x1bec39780b309be))))) (q (q (q (q (w 0x17432c806b04b2 0x1c00680130e5a 0x14ac12680ec8013 0x360e780230b02) (w 0xde427e88f50039 0x3d406d831d057e 0x11c010401380d6 0x4c05d8011022e)) (q (w 0xea404485db085a 0xcc15381ed06c2 0x1ac21c846b0676 0x1d0c3a2871d0262) (w 0xe9401d84110e0a 0x2406c80070b02 0x241d2803b001a 0x3406c81a8801b))) (q (q (w 0x7ba006c009074a 0x1044009c65d00d6 0x562c0885f000e 0x9442e882a70305) (w 0xc5c06d8111075a 0x18200bc41100d6 0x6e003867b062e 0x189401685790315)) (q (w 0x16943a580110aee 0x10e40fe82a70176 0x11ac18b833b00d2 0x1da413086710cfa) (w 0x5c035801b09be 0x13e428284110262 0xf6c3a54011802a 0x1ac18b833b054e)))) (q (q (q (w 0x2420880110dfe 0x6a008c00d000e 0x10440008031007a 0x73c1ef822b09f2) (w 0x91437f4015800e 0x10440e783df002a 0xe942c082cd000e 0x3600680110012)) (q (w 0x461d18989015d 0x80c0a980190979 0x1b40bd81010402 0xf441af80eb0242) (w 0xea42ed842d0862 0x18ac035833b054e 0x14ac02c80ef0002 0x1044011815d0cba))) (q (q (w 0x964003800d0012 0x22c3824017801a 0x246c0084017802e 0x2e4000812b018a) (w 0x4c00383c10152 0x1c00b80090822 0xdc44cf813c8003 0x28405b831f023e)) (q (w 0x4600384f300d6 0x600682590001 0x9c0088113017d 0x10441e080a900d6) (w 0xafc450811e8023 0x14c07480b701b6 0x244337806b0676 0x437f80110ca2))))))) (q (q (q (q (w 0x2420883a5002e 0x122000c007001a 0x52008c3a50076 0x34004801104b2) (w 0x40c122400d8002 0x3437f808b0df2 0x1c00484110002 0x1ac002833a8003)) (q (w 0xc1618411020e 0xe540604005800e 0xb0c3a1812301ce 0x2234069400d800e) (w 0xcec15382d10752 0x44c03580450822 0x50c00685370162 0x41d2811b000a))) (q (q (w 0x24433d400d8012 0x12f2008c007025e 0x5e41af808103c6 0xdc24f80e105a2) (w 0x11c420883830676 0x14dc058811300d6 0x140a18011008a 0xc1e2857c800b)) (q (w 0x40068005074a 0x42400440018012 0xe5407340038002 0xc37e80f90afa) (w 0x19a001c0010e7a 0x942002c0090002 0x23cc34a81850572 0x1cdc3ad87c11102)))) (q (q (w 0x1c03580090002 0x59c31a84bc801b 0x49c05082130402 0x24641af80d70106) (w 0x342ac85a70bd2 0x2c40a18113008a 0x10e418b846b00d6 0xe9400780050a6e)) (q (w 0x1cdc00184df0012 0x22001c0070002 0xc39187370016 0x3280070002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2654837 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),Z2374,Z3817⟩,⟨(R u75 (R u65 Z447 65) 75),Z1521,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z713,(R u36 Z1728 36),(R u121 Z3138 121),Z4073⟩,⟨Z932,(R u121 Z2100 121),Z3522,Z932⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1226 120),(R Z2431 u127 127),Z3881⟩,⟨Z497,Z1546,(R u63 (R u51 Z2823 51) 63),Z3982⟩,⟨Z786,(R (R u36 Z1839 36) u44 44),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4114⟩,⟨Z1012,(R Z2168 u122 122),Z3618,Z1012⟩⟩,⟨⟨(R u36 Z159 36),Z1305,Z2563,Z3909⟩,⟨(R u91 (R u75 Z544 75) 91),(R Z1603 u127 127),(R u120 Z2911 120),Z4006⟩,⟨Z814,(R u37 Z1910 37),Z3321,Z4143⟩,⟨(R u85 Z1065 85),(R u124 Z2265 124),Z3708,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1475 85),(R u51 Z2607 51),Z3935⟩,⟨(R u75 Z600 75),(R Z1655 u92 92),(R u57 Z2952 57),Z4035⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2016 36),Z3446,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1108 85),Z2342,Z3761,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2383,Z3835⟩,⟨Z469,Z1532,Z2753,Z3964⟩,⟨Z723,Z1756,(R Z3179 u64 64),Z4082⟩,⟨(R u51 Z946 51),(R Z2138 u44 44),Z3551,(R u51 Z946 51)⟩⟩,⟨⟨(R u65 Z70 65),Z1235,(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨Z501,(R u63 Z1557 63),(R u120 Z2886 120),Z3988⟩,⟨Z792,(R u37 (R Z1888 u5 5) 37),(R u63 (R Z3237 u59 59) 63),Z4119⟩,⟨Z1028,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3653,Z1028⟩⟩,⟨⟨Z178,(R (R Z1337 u92 92) u122 122),Z2571,Z3920⟩,⟨(R u91 (R u75 Z550 75) 91),(R u28 Z1611 28),(R u57 Z2924 57),Z4014⟩,⟨Z819,(R u101 Z1932 101),Z3328,Z819⟩,⟨(R u85 Z1073 85),(R u37 Z2285 37),Z3716,(R u85 Z1073 85)⟩⟩,⟨⟨Z336,Z1501,Z2647,Z3942⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),(R u57 Z2956 57),Z4040⟩,⟨Z896,(R u120 Z2047 120),Z3458,Z896⟩,⟨Z1128,Z2346,Z3775,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,(R u63 Z2388 63),Z3866⟩,⟨Z475,Z1538,(R Z2777 u56 56),Z3970⟩,⟨(R u75 Z762 75),(R Z1762 u100 100),Z3183,Z4086⟩,⟨(R u91 Z979 91),(R Z2143 u44 44),Z3569,(R u91 Z979 91)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R u121 Z1268 121),(R (R Z2460 u44 44) u64 64),Z3898⟩,⟨Z505,(R Z1574 u27 27),(R u120 Z2900 120),Z3995⟩,⟨Z796,(R u101 Z1894 101),(R u120 Z3305 120),Z4127⟩,⟨(R Z1039 u92 92),(R u75 Z2200 75),Z3661,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2580,Z3925⟩,⟨(R u91 (R u75 Z558 75) 91),Z1635,(R (R u57 Z2929 57) u59 59),Z4021⟩,⟨Z825,(R u37 Z1959 37),Z3339,Z825⟩,⟨(R u21 Z1080 21),Z2329,Z3722,(R u21 Z1080 21)⟩⟩,⟨⟨Z400,Z1511,(R u36 Z2663 36),Z3947⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1692 65) 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4045⟩,⟨Z904,Z2064,Z3467,Z904⟩,⟨(R u21 Z1140 21),Z2354,Z3782,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1222,(R u63 Z2392 63),Z3875⟩,⟨Z491,Z1542,(R u120 Z2794 120),Z3975⟩,⟨Z781,(R u51 (R u36 Z1775 36) 51),(R Z3206 u122 122),Z4093⟩,⟨Z992,Z2161,Z3611,Z992⟩⟩,⟨⟨Z141,Z1288,(R u57 (R u51 Z2490 51) 57),Z3903⟩,⟨Z511,(R u91 Z1585 91),(R u120 Z2907 120),Z3999⟩,⟨Z807,(R u101 Z1901 101),(R u124 Z3309 124),Z4135⟩,⟨(R u85 Z1060 85),(R u124 Z2252 124),Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨Z288,(R u28 Z1411 28),(R Z2589 u122 122),Z3930⟩,⟨(R u75 Z592 75),Z1642,(R u121 Z2943 121),Z4026⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3432,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2335,Z3756,(R u85 Z1103 85)⟩⟩,⟨⟨Z405,Z1516,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨Z693,Z1712,(R u63 (R u57 Z3106 57) 63),Z4068⟩,⟨Z925,(R u57 Z2076 57),Z3512,Z925⟩,⟨(R u85 Z1156 85),Z2365,Z3789,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),Z2375,Z3823⟩,⟨Z459,Z1527,(R u101 (R u85 Z2742 85) 101),Z3961⟩,⟨Z718,Z1729,(R Z3155 u127 127),Z4074⟩,⟨Z933,Z2112,Z3524,Z933⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1227 120),(R Z2432 u127 127),Z3882⟩,⟨Z498,Z1548,(R u63 (R u51 Z2824 51) 63),Z3983⟩,⟨Z787,(R (R u36 Z1842 36) u44 44),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4115⟩,⟨Z1016,(R Z2169 u122 122),Z3619,Z1016⟩⟩,⟨⟨(R u36 Z160 36),Z1313,Z2565,Z3916⟩,⟨(R u75 Z545 75),Z1606,(R u57 Z2915 57),Z4007⟩,⟨Z815,(R u37 Z1911 37),Z3322,Z4146⟩,⟨(R u85 Z1066 85),(R u124 Z2268 124),Z3710,(R u85 Z1066 85)⟩⟩,⟨⟨Z332,(R u85 Z1482 85),(R (R u51 Z2615 51) u59 59),Z3938⟩,⟨Z604,(R Z1657 u92 92),(R u57 Z2953 57),Z4036⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z2022 36),Z3449,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1109 85),Z2343,Z3762,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1199,(R u63 Z2385 63),Z3840⟩,⟨Z471,Z1533,Z2770,Z3966⟩,⟨Z724,Z1758,(R Z3180 u64 64),Z4083⟩,⟨(R Z957 u27 27),(R Z2139 u44 44),Z3563,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R Z2457 u44 44),Z3895⟩,⟨Z502,(R u63 Z1562 63),(R u120 Z2892 120),Z3990⟩,⟨Z793,(R u101 Z1889 101),(R u124 (R u120 Z3301 120) 124),Z4122⟩,⟨Z1031,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3654,Z1031⟩⟩,⟨⟨Z179,(R (R Z1338 u92 92) u122 122),Z2574,Z3921⟩,⟨(R u91 (R u75 Z554 75) 91),(R u28 Z1612 28),(R u57 Z2925 57),Z4017⟩,⟨Z820,(R u101 Z1936 101),Z3331,Z820⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2310 101),Z3718,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1504,(R u51 (R u36 Z2650 36) 51),Z3943⟩,⟨Z625,(R u37 (R u1 Z1672 1) 37),(R u124 Z3095 124),Z4041⟩,⟨Z898,(R u120 Z2053 120),Z3460,Z898⟩,⟨Z1129,Z2347,Z3776,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1217 120),Z2389,Z3868⟩,⟨Z478,Z1539,(R u120 Z2790 120),Z3971⟩,⟨Z777,(R u36 Z1770 36),Z3200,Z4087⟩,⟨(R Z985 u115 115),Z2147,Z3582,(R Z985 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),(R (R Z2461 u44 44) u64 64),Z3899⟩,⟨Z506,(R u91 Z1580 91),(R u120 Z2902 120),Z3996⟩,⟨Z797,(R u101 Z1895 101),Z3306,Z4128⟩,⟨(R Z1040 u92 92),(R u75 Z2203 75),Z3663,(R Z1040 u92 92)⟩⟩,⟨⟨Z247,(R u28 Z1405 28),Z2583,Z3926⟩,⟨(R u75 Z560 75),Z1636,(R u121 Z2939 121),Z4023⟩,⟨Z826,(R u37 Z1961 37),Z3341,Z826⟩,⟨(R u21 Z1083 21),Z2330,Z3724,(R u21 Z1083 21)⟩⟩,⟨⟨Z402,Z1512,(R u124 (R u120 Z2684 120) 124),Z3948⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1698 65) 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4048⟩,⟨Z920,(R u57 Z2067 57),Z3491,Z920⟩,⟨(R u21 Z1142 21),Z2356,Z3784,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1223 120),(R u63 Z2394 63),Z3876⟩,⟨Z492,Z1543,Z2797,Z3976⟩,⟨Z783,(R (R Z1814 u100 100) u115 115),(R Z3207 u122 122),Z4094⟩,⟨(R u28 Z994 28),(R Z2164 u122 122),Z3613,(R u28 Z994 28)⟩⟩,⟨⟨(R u36 Z150 36),Z1296,(R Z2537 u115 115),Z3905⟩,⟨(R u75 Z539 75),Z1587,(R u120 Z2908 120),Z4000⟩,⟨Z809,(R u101 (R Z1904 u69 69) 101),(R u120 Z3310 120),Z4136⟩,⟨(R u85 Z1061 85),(R u124 Z2255 124),Z3670,(R u85 Z1061 85)⟩⟩,⟨⟨Z290,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R Z2591 u122 122),Z3931⟩,⟨(R u75 Z595 75),Z1646,(R u121 Z2944 121),Z4028⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),Z3433,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1104 85),Z2336,Z3758,(R u85 Z1104 85)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1518,(R u37 (R u21 Z2716 21) 37),Z3953⟩,⟨Z697,(R u36 Z1723 36),(R u57 Z3112 57),Z4069⟩,⟨Z927,(R u57 Z2080 57),Z3517,Z927⟩,⟨(R u85 Z1157 85),Z2366,Z3791,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),Z2377,Z3830⟩,⟨Z460,Z1529,(R u101 (R u85 Z2745 85) 101),Z3962⟩,⟨Z719,Z1732,Z3158,Z4077⟩,⟨Z936,Z2117,Z3525,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1228 120),(R Z2433 u127 127),Z3883⟩,⟨Z499,Z1550,(R u120 Z2842 120),Z3984⟩,⟨Z789,(R (R u36 Z1843 36) u44 44),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4116⟩,⟨Z1019,Z2170,Z3620,Z1019⟩⟩,⟨⟨(R u36 Z161 36),Z1331,Z2566,Z3918⟩,⟨(R u91 (R u75 Z546 75) 91),(R u28 Z1607 28),(R u57 Z2917 57),Z4008⟩,⟨Z816,(R u37 Z1913 37),Z3325,Z4158⟩,⟨(R u85 Z1068 85),(R Z2271 u100 100),Z3712,(R u85 Z1068 85)⟩⟩,⟨⟨Z334,(R u85 Z1488 85),(R (R u51 Z2616 51) u59 59),Z3940⟩,⟨(R Z617 u92 92),(R Z1658 u92 92),(R u57 Z2954 57),Z4037⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2029 36),Z3452,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1111 85),Z2344,Z3763,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1205 u56 56),Z2386,Z3854⟩,⟨Z472,Z1536,Z2771,Z3967⟩,⟨(R Z747 u11 11),(R Z1760 u100 100),(R Z3181 u64 64),Z4084⟩,⟨(R u91 Z967 91),(R Z2140 u44 44),Z3564,(R u91 Z967 91)⟩⟩,⟨⟨Z88,(R u57 Z1254 57),(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨Z503,(R u63 Z1563 63),(R u120 Z2897 120),Z3991⟩,⟨Z794,(R u101 Z1890 101),(R u124 Z3302 124),Z4124⟩,⟨(R Z1036 u92 92),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3656,(R Z1036 u92 92)⟩⟩,⟨⟨Z181,(R (R Z1340 u92 92) u122 122),Z2577,Z3922⟩,⟨(R u91 (R u75 Z555 75) 91),(R Z1630 u64 64),(R u57 Z2926 57),Z4019⟩,⟨Z822,(R u101 Z1937 101),Z3333,Z822⟩,⟨(R u21 Z1077 21),(R u101 Z2311 101),Z3719,(R u21 Z1077 21)⟩⟩,⟨⟨Z360,Z1507,(R u51 Z2651 51),Z3944⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1677 1) 37),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4042⟩,⟨Z899,(R u120 Z2057 120),Z3462,Z899⟩,⟨(R u21 Z1130 21),Z2348,Z3778,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1218 120),(R u63 Z2390 63),Z3873⟩,⟨Z486,Z1540,(R u120 Z2791 120),Z3972⟩,⟨Z778,(R u51 (R u36 Z1771 36) 51),Z3204,Z4088⟩,⟨Z989,Z2156,Z3583,Z989⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u121 (R u91 Z1274 91) 121),Z2474,Z3900⟩,⟨Z507,Z1582,(R u120 Z2903 120),Z3997⟩,⟨Z805,(R u101 Z1896 101),(R u124 (R u120 Z3307 120) 124),Z4131⟩,⟨(R Z1041 u92 92),(R Z2217 u123 123),Z3665,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u28 Z1406 28),Z2586,Z3927⟩,⟨Z565,Z1640,(R u121 Z2940 121),Z4024⟩,⟨Z830,(R u37 Z1969 37),Z3380,Z830⟩,⟨(R u21 Z1085 21),Z2332,Z3742,(R u21 Z1085 21)⟩⟩,⟨⟨Z403,Z1513,(R u124 Z2688 124),Z3950⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4065⟩,⟨Z923,(R u57 Z2070 57),Z3496,Z923⟩,⟨(R u21 Z1144 21),Z2361,Z3786,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1224 120),(R u63 Z2399 63),Z3878⟩,⟨Z495,Z1544,Z2799,Z3979⟩,⟨Z784,(R u36 Z1819 36),(R Z3209 u122 122),Z4099⟩,⟨(R u28 Z997 28),(R Z2166 u122 122),Z3614,(R u28 Z997 28)⟩⟩,⟨⟨(R u36 Z156 36),(R u28 Z1300 28),Z2541,Z3907⟩,⟨(R u91 (R u75 Z541 75) 91),(R u91 Z1591 91),(R u120 Z2909 120),Z4001⟩,⟨Z811,(R u37 Z1907 37),Z3317,Z4139⟩,⟨(R u85 Z1062 85),(R u124 Z2259 124),Z3672,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u28 (R Z1418 u27 27) 28) u60 60),(R Z2592 u122 122),Z3932⟩,⟨(R u75 Z596 75),Z1648,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),Z3436,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1106 85),Z2340,Z3759,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1519,(R u37 (R u21 Z2719 21) 37),Z3955⟩,⟨Z710,(R u36 Z1724 36),(R u63 (R u57 Z3117 57) 63),Z4070⟩,⟨Z928,(R u121 Z2093 121),Z3519,Z928⟩,⟨(R u85 Z1166 85),Z2369,Z3810,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1180,Z2379,Z3833⟩,⟨Z463,Z1530,(R u101 (R u85 Z2746 85) 101),Z3963⟩,⟨Z722,Z1755,Z3166,Z4081⟩,⟨(R u51 Z943 51),Z2135,Z3528,(R u51 Z943 51)⟩⟩,⟨⟨(R u65 Z69 65),Z1229,Z2435,Z3885⟩,⟨Z500,Z1553,(R (R Z2858 u115 115) u127 127),Z3987⟩,⟨Z790,(R (R u36 Z1844 36) u44 44),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4118⟩,⟨Z1022,(R (R Z2191 u44 44) u59 59),Z3652,Z1022⟩⟩,⟨⟨Z173,(R (R Z1336 u92 92) u122 122),Z2567,Z3919⟩,⟨(R u91 (R u75 Z548 75) 91),Z1609,(R u57 Z2923 57),Z4013⟩,⟨Z817,Z1931,Z3327,Z4159⟩,⟨(R u85 Z1069 85),Z2276,Z3713,(R u85 Z1069 85)⟩⟩,⟨⟨Z335,Z1500,(R (R u51 Z2618 51) u59 59),Z3941⟩,⟨Z618,Z1659,(R u57 Z2955 57),Z4039⟩,⟨Z883,(R u120 Z2045 120),Z3454,Z883⟩,⟨(R u85 Z1112 85),Z2345,Z3764,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,Z2387,Z3861⟩,⟨Z474,Z1537,(R Z2776 u56 56),Z3968⟩,⟨(R Z749 u11 11),(R Z1761 u100 100),(R Z3182 u64 64),Z4085⟩,⟨(R u91 Z970 91),(R Z2141 u44 44),Z3566,(R u91 Z970 91)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u121 (R u91 Z1265 91) 121),(R Z2459 u64 64),Z3897⟩,⟨Z504,(R u63 Z1569 63),(R u120 Z2898 120),Z3992⟩,⟨Z795,(R u101 Z1892 101),(R u124 Z3303 124),Z4125⟩,⟨(R Z1037 u92 92),(R (R Z2196 u11 11) u59 59),Z3658,(R Z1037 u92 92)⟩⟩,⟨⟨Z184,(R u91 (R u75 Z1384 75) 91),Z2579,Z3923⟩,⟨(R u91 (R u75 Z557 75) 91),Z1634,(R u57 Z2928 57),Z4020⟩,⟨Z823,(R u101 Z1938 101),Z3337,Z823⟩,⟨(R u21 Z1079 21),Z2325,Z3721,(R u21 Z1079 21)⟩⟩,⟨⟨Z365,Z1510,(R u51 (R u36 Z2657 36) 51),Z3946⟩,⟨Z648,(R u37 (R u1 Z1678 1) 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4044⟩,⟨Z901,(R Z2059 u100 100),Z3463,Z901⟩,⟨(R u21 Z1133 21),Z2353,Z3780,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,Z2391,Z3874⟩,⟨Z488,Z1541,(R u120 Z2793 120),Z3973⟩,⟨Z780,(R u51 (R u36 Z1773 36) 51),(R Z3205 u122 122),Z4092⟩,⟨(R u28 Z991 28),Z2158,Z3598,(R u28 Z991 28)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u121 (R u91 Z1277 91) 121),Z2482,Z3901⟩,⟨Z508,(R u91 Z1584 91),(R u120 Z2906 120),Z3998⟩,⟨Z806,(R u101 Z1898 101),(R u124 (R u120 Z3308 120) 124),Z4133⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2250,Z3666,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z284,(R u28 Z1408 28),(R Z2588 u122 122),Z3929⟩,⟨(R (R Z587 u11 11) u44 44),Z1641,(R u121 Z2941 121),Z4025⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1974 37),Z3390,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1102,Z2333,Z3746,Z1102⟩⟩,⟨⟨Z404,Z1515,(R u124 (R u120 Z2691 120) 124),Z3951⟩,⟨Z678,(R u101 (R u65 Z1704 65) 101),Z3105,Z4066⟩,⟨Z924,(R u57 Z2074 57),Z3505,Z924⟩,⟨(R u21 Z1145 21),Z2362,Z3787,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1225,(R u63 Z2401 63),Z3880⟩,⟨Z496,Z1545,Z2806,Z3981⟩,⟨Z785,(R u36 Z1831 36),(R Z3210 u122 122),Z4100⟩,⟨(R u28 Z1003 28),(R Z2167 u122 122),Z3615,(R u28 Z1003 28)⟩⟩,⟨⟨Z158,(R u28 Z1302 28),Z2562,Z3908⟩,⟨(R u75 Z543 75),(R u91 Z1596 91),(R u120 Z2910 120),Z4002⟩,⟨Z813,(R u37 Z1908 37),Z3318,Z4142⟩,⟨(R u85 Z1064 85),(R u124 Z2261 124),Z3707,(R u85 Z1064 85)⟩⟩,⟨⟨Z300,(R u21 Z1449 21),(R Z2593 u122 122),Z3934⟩,⟨(R u75 Z598 75),(R Z1654 u92 92),(R u57 Z2951 57),Z4032⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3439,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1107 85),Z2341,Z3760,(R u85 Z1107 85)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1520,(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨Z712,(R u36 Z1726 36),(R u63 (R u57 Z3118 57) 63),Z4071⟩,⟨Z929,(R u121 Z2096 121),Z3521,Z929⟩,⟨(R u85 Z1167 85),Z2372,Z3816,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
