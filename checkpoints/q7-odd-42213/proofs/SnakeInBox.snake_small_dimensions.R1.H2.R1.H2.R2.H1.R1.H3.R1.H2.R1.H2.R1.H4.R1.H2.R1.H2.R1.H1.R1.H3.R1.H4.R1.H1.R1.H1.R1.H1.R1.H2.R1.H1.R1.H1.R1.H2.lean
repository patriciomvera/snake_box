import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2754766 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 14027448519) (lf 16040927409)) (node (node (lf 47832446984199) (lf 139650057355316) (lf 47832446984199) (lf 47832446984199)) (lf 16711688361) (lf 136904298930377) (lf 70926620958785)) (node (node (lf 105014166282391) (lf 16643981396) (lf 105014166282391) (lf 105014166282391)) (lf 140200686117047) (lf 140202699612319) (lf 3375425))) (node (node (node (lf 10000375941) (lf 86871082516496) (lf 10000375941) (lf 10000375941)) (lf 1035923583082487942) (lf 12101532526851584983048) (lf 15638241449)) (node (node (lf 7674566190327676371080) (lf 15771877406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 123709085573321) (lf 991333)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 16846119067) (lf 3383707)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 35738356162593) (lf 123710025212121) (lf 3457353))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 13429788191944845393964)) (node (node (lf 15944596496403) (lf 16643981347) (lf 15944596496403) (lf 15944596496403)) (lf 12148170917) (lf 8265082710607389065360) (lf 17114816731)) (node (node (lf 120407194820755) (lf 14362001475) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 123709890977949) (lf 3490079)) (node (node (lf 106113677910161) (lf 17047576702) (lf 106113677910161) (lf 106113677910161)) (lf 1614019) (lf 130307497681061) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 12282290327) (lf 122610110881991) (lf 1720445434923434046)) (node (node (lf 121506840682651) (lf 13422461000) (lf 121506840682651) (lf 121506840682651)) (lf 9298023808194401697948) (lf 53332689936415) (lf 3244331)) (node (lf 29139809902597) (lf 125907840311429) (lf 131407277777095) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 118211393151111) (lf 13282196222757368004680)) (node (node (lf 1171471) (lf 92369580261406) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 16040714439) (lf 1071986469257216176)) (node (node (lf 118207768879239) (lf 109963377180726) (lf 118207768879239) (lf 118207768879239)) (lf 1116992775226982552) (lf 1008925627905540248) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 125358687682646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 140202699514015) (lf 3522881))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 57727649128487) (lf 119310502125765) (lf 16712016073)) (node (node (lf 7674638256168252833928) (lf 11274616867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 123709085573265) (lf 1024085)) (node (node (lf 1261025489527668744) (lf 123158187999296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738222026805) (lf 68725987057755) (lf 3277077)) (node (node (lf 53330676293661) (lf 136354743648356) (lf 53330676293661) (lf 53330676293661)) (lf 11806492703664705601584) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 1925325) (lf 16980484301)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 981902380672499858) (lf 2072701)) (node (node (lf 981886983952629915) (lf 15301640259) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 139103322218653) (lf 3227941)) (node (lf 123705863938201) (lf 1613893) (lf 1044961022799544484) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 13758931085) (lf 17114718415)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 12282405017) (lf 122609976533143) (lf 140204511707358)) (node (node (lf 121508719763613) (lf 126457259802696) (lf 121508719763613) (lf 121508719763613)) (lf 69823350956091) (lf 69825364418591) (lf 3178801)) (node (lf 99517413531813) (lf 47834058006599) (lf 131407143297191) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 16040714383) (lf 2056419)) (node (node (lf 100615985488007) (lf 125356540198966) (lf 100615985488007) (lf 100615985488007)) (lf 4094124059) (lf 6376104027) (lf 3293443)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 140200551833775) (lf 1843297) (lf 3162439))) (node (node (node (lf 4764803079) (lf 9664364560) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 119310502125705) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 548899) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 114912724066449) (lf 696373)) (node (node (lf 1269787) (lf 15772155968) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 53332555767837) (lf 3424537)) (node (node (lf 53330676293649) (lf 136354877866086) (lf 53330676293649) (lf 53330676293649)) (lf 12953575601) (lf 1013431976714764448) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 10201235480) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 1679437) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 109962437656616) (lf 46732801155093) (lf 46732801155093)) (lf 170428463505446) (lf 1761367) (lf 139105000063196)) (node (node (lf 33537051025429) (lf 876611) (lf 33537051025429) (lf 33537051025429)) (lf 106115557073053) (lf 1826911) (lf 3309863)) (node (lf 123705863905425) (lf 46734143692805) (lf 61029942616135) (lf 3342685))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 17044108140551) (lf 117659824472116) (lf 17044108140551) (lf 17044108140551)) (lf 16711606425) (lf 999917878962077846) (lf 1148555359906676926)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956079) (lf 123710025162959) (lf 3408183)) (node (lf 125906229502117) (lf 56629748359175) (lf 1071984270166769830) (lf 3539303)))) (node (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 57729796874309) (lf 136904835915977)) (node (node (lf 44533509398537) (lf 117658348077086) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 53331750395977) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 136351656640566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845873339) (lf 14967070931) (lf 3449251)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751548590) (lf 12986944728738600452128) (lf 3342663))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 11342766245) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (lf 837769598330101906) (lf 15101206729) (lf 16712007896)) (node (node (lf 87421711769747) (lf 13422362691) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311901) (lf 68725718556701) (lf 3244315)) (node (node (lf 106113677910173) (lf 16644923512) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 15504023779) (lf 3375445))) (node (node (node (lf 40134925950981) (lf 126454038577176) (lf 40134925950981) (lf 40134925950981)) (lf 11879686309) (lf 6241755205) (lf 1957999)) (node (node (lf 83418980840616371454885892) (lf 125355600674856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973036613654) (lf 188022327394326) (lf 139104060407996)) (node (node (lf 51131384569877) (lf 16912449603) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971885) (lf 53332690001999) (lf 3457321)) (node (lf 303139) (lf 97926681115943859833552900) (lf 1612349146718330950) (lf 3440993))) (node (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 7449747535) (lf 16040960233)) (node (node (lf 47830433718279) (lf 12080472116) (lf 47830433718279) (lf 47830433718279)) (lf 12148088985) (lf 123709622509721) (lf 70927023808577)) (node (node (lf 52231030431759) (lf 15301640276) (lf 52231030431759) (lf 52231030431759)) (lf 69823216672815) (lf 123710025097375) (lf 3522871)) (node (lf 1026915284316102788) (lf 98531217785703672605851654) (lf 57731273498665) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 118210990497927) (lf 66527500738601)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 14966989007) (lf 15906709713)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711688345) (lf 123709622395033) (lf 3162371)) (node (node (lf 105014032031887) (lf 16912449620) (lf 105014032031887) (lf 105014032031887)) (lf 106115691307167) (lf 140202699579599) (lf 3408193))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 1035927981531652230) (lf 12101532530700077023240) (lf 136904835899593)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 14027448521) (lf 991317)) (node (node (lf 1261025489527685140) (lf 109964048269376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845856923) (lf 9224371956933029675162) (lf 3178765)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 70922862583857) (lf 123710025212065) (lf 3490121))) (node (node (node (lf 13355835527) (lf 92369177608216) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 1695949) (lf 16980484325)) (node (node (lf 29138736029715) (lf 16912449571) (lf 29138736029715) (lf 29138736029715)) (lf 12685058213) (lf 14698602707) (lf 17114816699)) (node (node (lf 120409073901723) (lf 14362894422) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 139103053766813) (lf 3522847)) (node (node (lf 123705863954577) (lf 138555109113976) (lf 123705863954577) (lf 123705863954577)) (lf 1630403) (lf 125909316706469) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 15906513101) (lf 17114718439)) (node (node (lf 99516339626117) (lf 139649252048936) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 119311441649815) (lf 1720445434923302974)) (node (node (lf 103914386186381) (lf 117661166649416) (lf 103914386186381) (lf 103914386186381)) (lf 9298023808193998979228) (lf 69825498701855) (lf 3260715)) (node (lf 55528894308389) (lf 918844288368394372) (lf 131407277777063) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 127007486173319) (lf 15638257893)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622097) (lf 13893165199) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 12214501430) (lf 100615985488019) (lf 100615985488019)) (lf 1116998272919339160) (lf 1117015867454570648) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 126458199326806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551866551) (lf 9371954918371161194702) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727112241161) (lf 128106595147973) (lf 16712016041)) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 14027448465) (lf 1024053)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (lf 35738222026781) (lf 53332555816989) (lf 3277079)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 11806492703664705601568) (lf 123709622460577) (lf 3244363))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 1695939) (lf 16980484269)) (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 51132995510293) (lf 139105067180253)) (node (node (lf 981886983818403986) (lf 15302418532) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138605) (lf 139103053652125) (lf 3309861)) (node (lf 106113677893777) (lf 46734412161093) (lf 1062975421309026468) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 15906611405) (lf 17114718383)) (node (node (lf 17044108140563) (lf 13087703092) (lf 17044108140563) (lf 17044108140563)) (lf 16711606453) (lf 999917878962176198) (lf 140204511707326)) (node (node (lf 121506572181645) (lf 13422649416) (lf 121506572181645) (lf 121506572181645)) (lf 35738356211759) (lf 123710025195735) (lf 3244337)) (node (lf 125905692598437) (lf 56630151028807) (lf 1071984270166999238) (lf 3424615)))) (node (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 1646665) (lf 16712016103)) (node (node (lf 113811198713999) (lf 13087522846) (lf 113811198713999) (lf 113811198713999)) (lf 11215841098488869093392) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 118208171532423) (lf 126456051843126) (lf 118208171532423) (lf 118208171532423)) (lf 1414164371881811994) (lf 14967087323) (lf 3326211)) (node (node (lf 18144022470681) (lf 138552827412566) (lf 18144022470681) (lf 18144022470681)) (lf 140200551833759) (lf 53332690051153) (lf 3211591))) (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 10920940888539839889416) (lf 119311039013061) (lf 893035)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 15101206733) (lf 2039929)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 68725987057741) (lf 3473689)) (node (node (lf 87046200935750735069642768) (lf 138553901154406) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12953575585) (lf 1013431976714698912) (lf 3391821))) (node (node (node (lf 13745036271621) (lf 117657945423896) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 5436448837) (lf 130307497500845)) (node (node (lf 46731190509573) (lf 11274977320) (lf 46731190509573) (lf 46731190509573)) (lf 170428463505430) (lf 52232641372183) (lf 139105000063164)) (node (node (lf 33537319477269) (lf 1925187) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472877) (lf 53332690034775) (lf 3375401)) (node (lf 123708011454617) (lf 55530236715013) (lf 61029942616103) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 1695823) (lf 131407143362735)) (node (node (lf 30238650343447) (lf 123157382692916) (lf 30238650343447) (lf 30238650343447)) (lf 12953493673) (lf 999917328870719638) (lf 70927023841377)) (node (node (lf 8117414155484147122316) (lf 139651399532616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823350956063) (lf 140202833862871) (lf 3424567)) (node (lf 125906229436549) (lf 56630687948871) (lf 1908841) (lf 3178857)))) (node (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 57729796874249) (lf 136904835915945)) (node (node (lf 82209907429036952849072136) (lf 123155906297886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953460911) (lf 53331750395921) (lf 1728691)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 12819325107) (lf 16846151899) (lf 3482023)) (node (node (lf 53328528793625) (lf 15772418144) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751548574) (lf 12987084341976450695200) (lf 3375433))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 8560262138234951729288) (lf 1925347)) (node (node (lf 14161240211) (lf 15301640227) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 123709085524113) (lf 17114833147)) (node (node (lf 102815008792731) (lf 13423370312) (lf 102815008792731) (lf 102815008792731)) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3391773)) (node (node (lf 123705863954589) (lf 16912449643) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 1053968771944571074) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 10201423896) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 7315628109) (lf 69826438291535)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 12282388647) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 85837127537679366701088780) (lf 16913031292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100905971869) (lf 69825498701911) (lf 3506473)) (node (lf 319523) (lf 125907840344261) (lf 1612349146718330918) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 6375989319) (lf 16040960209)) (node (node (lf 47832447000599) (lf 15772057652) (lf 47832447000599) (lf 47832447000599)) (lf 16711590057) (lf 136903762043081) (lf 70927023611969)) (node (node (lf 86441664369572614550798358) (lf 15435874388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672799) (lf 140202833862815) (lf 3391803)) (node (lf 1026919682362613892) (lf 98531217821735768159698950) (lf 66527500755017) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 139648446742556) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 16040730831) (lf 130857723298000)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 16711491737) (lf 136904298930329) (lf 3187075)) (node (node (lf 7010483411371519295630) (lf 17046683732) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117039) (lf 122609976598687) (lf 3440961))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 12101532530700077006856) (lf 136904835899561)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 114912858284177) (lf 991285)) (node (node (lf 1261021641035644936) (lf 12885590080) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9224227824150620029082) (lf 1810525) (lf 3457297)) (node (node (lf 53328528777241) (lf 15301697636) (lf 53328528777241) (lf 53328528777241)) (lf 70922862567473) (lf 123710025179345) (lf 3539273))) (node (node (node (lf 11208417415) (lf 98966247473176) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 1679555) (lf 15906676941)) (node (node (lf 46730922074131) (lf 17046683683) (lf 46730922074131) (lf 46730922074131)) (lf 12685058197) (lf 14430134419) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 15033172035) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 139103322218701) (lf 3244321)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 1728707) (lf 1062977070778040516) (lf 3424599))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 14832738501) (lf 16040911055)) (node (node (lf 702645114753925252) (lf 100067638165556) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953510069) (lf 122609976631495) (lf 14093889002892771967038)) (node (node (lf 121506572230797) (lf 123158724870216) (lf 121506572230797) (lf 121506572230797)) (lf 1564735) (lf 69825364451415) (lf 3309867)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 128108608413863) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 136904835916005)) (node (node (lf 113809185431687) (lf 100066161770526) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605737) (lf 16040845519) (lf 130857454665904)) (node (node (lf 118208171532435) (lf 117659958689846) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 1117012018962432152) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 14362173526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551866527) (lf 8265145767599913156766) (lf 3293509))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 119311039013063) (lf 15638012073)) (node (node (lf 1543675923) (lf 12214255651) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 123709085556937) (lf 827477)) (node (node (lf 14563877001) (lf 126456722931776) (lf 14563877001) (lf 14563877001)) (lf 68723839311931) (lf 53332555767885) (lf 3375385)) (node (node (lf 53328528744465) (lf 139653278580836) (lf 53328528744465) (lf 53328528744465)) (lf 11806492703664705503264) (lf 1013431976714764496) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 13087473688) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 1794255) (lf 15906480301)) (node (node (lf 29138736029701) (lf 11274838056) (lf 29138736029701) (lf 29138736029701)) (lf 34638307581975) (lf 6241820693) (lf 139105067049149)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138589) (lf 1008927827197264028) (lf 3326245)) (node (lf 123705863938193) (lf 55530505183301) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 14832738445) (lf 16040714415)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 16711688375) (lf 999917878962176150) (lf 140204511576254)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356211743) (lf 140202833862875) (lf 3391797)) (node (lf 125906229469349) (lf 56630687899719) (lf 1071984270166999206) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 40136939708425) (lf 15638257865)) (node (node (lf 113811198828687) (lf 109961766567966) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 1712209) (lf 2056371)) (node (node (lf 118209782210711) (lf 12214689846) (lf 118209782210711) (lf 118209782210711)) (lf 12819341499) (lf 14832853203) (lf 3350935)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 140200551768223) (lf 53332689952801) (lf 3227975))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 909419)) (node (node (lf 10403094675) (lf 688163) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 123709085556881) (lf 206716776947816)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 53332555702301) (lf 3490073)) (node (node (lf 88521357631641) (lf 139653412798566) (lf 88521357631641) (lf 88521357631641)) (lf 12953559201) (lf 1013431976446263456) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 123155503644696) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 6241787981) (lf 139104127393965)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 170427993604118) (lf 188022797295686) (lf 139104999932092)) (node (node (lf 51129505521685) (lf 16643981379) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472861) (lf 69825498701915) (lf 3408169)) (node (lf 123708011454609) (lf 55531042021381) (lf 57731273252903) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 10469670940) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 5436465223) (lf 140203773255855)) (node (node (lf 47830836387863) (lf 125356405981236) (lf 47830836387863) (lf 47830836387863)) (lf 12953493657) (lf 123709622509769) (lf 70927023841345)) (node (node (lf 8117414157133615890572) (lf 14362001492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216705591) (lf 123710025162911) (lf 3473719)) (node (lf 810742502202318980) (lf 56630687883271) (lf 66527500755045) (lf 3178861)))) (node (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 12101532530700077023300) (lf 16712016101)) (node (node (lf 114908697059469) (lf 125354929586206) (lf 114908697059469) (lf 114908697059469)) (lf 11879702673) (lf 53331750363153) (lf 137454121795762)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (lf 12819325083) (lf 14967070875) (lf 3514795)) (node (node (lf 35736342749201) (lf 136354475212896) (lf 35736342749201) (lf 35736342749201)) (lf 9371810785588483047582) (lf 12987084341976450596896) (lf 3408201))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 11879653541) (lf 8560262142083443769480) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 14027399313) (lf 16980599003)) (node (node (lf 120407194837147) (lf 688195) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3440925)) (node (node (lf 88521357598865) (lf 16913358972) (lf 88521357598865) (lf 88521357598865)) (lf 565315) (lf 1876069) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 15771828248) (lf 40133852274697) (lf 40133852274697)) (lf 11879686285) (lf 100344827939109294114897932) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 15771959336) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 85837127663781805736280084) (lf 17046683715) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 53332690001951) (lf 3522857)) (node (lf 1351717) (lf 112713432342661) (lf 1612345848116068390) (lf 3490145))) (node (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 7449731143) (lf 16040960177)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 16711590041) (lf 119311441666201) (lf 70926889590881)) (node (node (lf 86441664369572614550765582) (lf 876628) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691405471) (lf 140202699612375) (lf 3277117)) (node (lf 1368103) (lf 118211393167559) (lf 66527500754985) (lf 3309935))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 127008023109831) (lf 66527500509225)) (node (node (lf 918828892453707908) (lf 10603487262) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 14966972615) (lf 130857723297968)) (node (node (lf 118208171548823) (lf 13087719478) (lf 118208171548823) (lf 118208171548823)) (lf 864791196094234776) (lf 136903761928345) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 123159664394326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117023) (lf 140202699579551) (lf 3506497))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 7674638256168252850312) (lf 139648580960286) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460905) (lf 15101206735) (lf 1024101)) (node (node (lf 1261025489527685128) (lf 117660629778496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 53332555817045) (lf 3178773)) (node (node (lf 35736342732817) (lf 15772450916) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238779502624) (lf 123709890961617) (lf 3162443))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 1794253) (lf 15906676909)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 12148056213) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 123709890863261) (lf 3178789)) (node (node (lf 88521223381137) (lf 139654889193596) (lf 88521223381137) (lf 88521223381137)) (lf 1859779) (lf 1062977070778040484) (lf 3473751))) (node (node (node (lf 110511187370119) (lf 10469269532) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 15906480325) (lf 16040911023)) (node (node (lf 810733705035423890) (lf 105565196386356) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282405033) (lf 118211661586583) (lf 140203773386943)) (node (node (lf 121506840682645) (lf 125357748158536) (lf 121506840682645) (lf 121506840682645)) (lf 35738356244535) (lf 69825364418639) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 127008828350631) (lf 3359079)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (lf 96218610196615) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605713) (lf 14966972559) (lf 129757943038128)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 4228358203) (lf 1117015867454455960) (lf 3260675)) (node (node (lf 8191210140077751713934) (lf 15772336214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015642808479) (lf 9371954918371161129118) (lf 3342661))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 1812111379) (lf 12885426211) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 14027432137) (lf 827445)) (node (node (lf 7969714099905612644488) (lf 12885778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977645) (lf 68725987057749) (lf 3408153)) (node (node (lf 53330676293657) (lf 15772467302) (lf 53330676293657) (lf 53330676293657)) (lf 11806492703664571285536) (lf 8302034753247350751392) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 109961363914776) (lf 40133852209159) (lf 40133852209159)) (lf 128655344124076) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 13087604776) (lf 46730922074117) (lf 46730922074117)) (lf 1396149973036613654) (lf 1531274456545656852) (lf 139104127525053)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 1135028616763637916) (lf 3227943)) (node (lf 123708011454621) (lf 55531042054213) (lf 1892455) (lf 3277149))) (node (node (node (lf 110511187370117) (lf 105563585773596) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 15906480269) (lf 140203773452495)) (node (node (lf 47830433718291) (lf 12080283700) (lf 47830433718291) (lf 47830433718291)) (lf 16711606441) (lf 972895731106496662) (lf 140203706269886)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956087) (lf 123710025195679) (lf 3359031)) (node (lf 125905424130181) (lf 47833655336967) (lf 1044962122311188646) (lf 3506535)))) (node (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 100617059360903) (lf 44535120453641) (lf 15638257833)) (node (node (lf 26939175854089) (lf 10603888670) (lf 26939175854089) (lf 26939175854089)) (lf 11879702697) (lf 53331750412361) (lf 1859795)) (node (node (lf 118209782145159) (lf 15772074038) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 14832853147) (lf 3416479)) (node (node (lf 53328528793629) (lf 125359358771296) (lf 53328528793629) (lf 53328528793629)) (lf 7084410014100092207262) (lf 12987084341976450695248) (lf 3293511))) (node (node (node (lf 4764917767) (lf 15771762704) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 14027432081) (lf 16712016089)) (node (node (lf 10404369013426501148690) (lf 139650862661696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 68725987057693) (lf 3522841)) (node (node (lf 88521357631633) (lf 16643981419) (lf 88521357631633) (lf 88521357631633)) (lf 12953460897) (lf 1013430876934635680) (lf 3293521))) (node (node (node (lf 40133852209157) (lf 125354526933016) (lf 40133852209157) (lf 40133852209157)) (lf 7315365933) (lf 5436448781) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973036613654) (lf 188022797295638) (lf 1139548160517701820)) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (lf 103915996946589) (lf 53332690034719) (lf 3424553)) (node (lf 7084274890716363292816) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3408225))) (node (node (node (lf 7379454317793297612932) (lf 117658213859356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702695) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 30238247673863) (lf 126455917625396) (lf 30238247673863) (lf 30238247673863)) (lf 16711688373) (lf 136904298930391) (lf 70927023808609)) (node (node (lf 1302559) (lf 15033172052) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 140202833862863) (lf 3506487)) (node (lf 1026919682631073957) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3309933)))) (node (node (node (node (lf 13221568645) (lf 85771570872336) (lf 13221568645) (lf 13221568645)) (lf 819750800968704134) (lf 12101424440460528091144) (lf 15638241481)) (node (node (lf 97317584773261) (lf 10604077086) (lf 97317584773261) (lf 97317584773261)) (lf 11879686313) (lf 12396576851988690042896) (lf 1024121)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 16845889723) (lf 14698569883) (lf 3547567)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 12987084341976316379168) (lf 3424585))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 13429788191944845590572)) (node (node (lf 1220629) (lf 1925155) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 15101206673) (lf 16980598971)) (node (node (lf 120407060603027) (lf 1597524) (lf 120407060603027) (lf 120407060603027)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3522845)) (node (node (lf 123705863954585) (lf 17046683755) (lf 123705863954585) (lf 123705863954585)) (lf 581699) (lf 13134568226422339960868) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 136349643374616) (lf 40134926016521) (lf 40134926016521)) (lf 15906250925) (lf 14027432133) (lf 69826438094895)) (node (node (lf 86321931657349) (lf 136350717116456) (lf 86321931657349) (lf 86321931657349)) (lf 12819292311) (lf 119311441748167) (lf 1720445434923434078)) (node (node (lf 85837127663781805736230924) (lf 17047249022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3162411)) (node (lf 29140078370853) (lf 125907571875973) (lf 13208364209916567142438) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 7449862223) (lf 16040927441)) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (lf 12953395353) (lf 136903762043033) (lf 70926889394241)) (node (node (lf 88521357615255) (lf 1925204) (lf 88521357615255) (lf 88521357615255)) (lf 140200686117051) (lf 122610245099679) (lf 3350935)) (node (lf 30239724216359) (lf 127007486189767) (lf 57731273269289) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27260ca836d0755 0x13524e5c3ed09a9 0x1f624e6c3f30ab2 0x166c4e7c731100e) (w 0x274e1bd86e293a3 0x5b6130826302d9 0xdfe1bf8385049d 0x136a1c2c8110fc5)) (q (w 0x49c39687210f82 0x275623480848fc7 0x13aa4ebc55d09b5 0x20543e049d98b06) (w 0x17724eec79b13b7 0x1c6e3e3871b0fda 0xfb42ff820509b6 0x278640a876e93bf))) (q (q (w 0x279616989e38e5a 0x27a606889e78246 0x274e2b186f313a5 0x27ae234846502e5) (w 0x27b602680550001 0x28a4f7c0fb0245 0x2362278087011a 0x1cb2051c6930dd1)) (q (w 0x27ce26b89f193b6 0x1b8a4fac05d024e 0x27de3e28719102e 0x1b424fcc0ff05a5) (w 0x205440949fb8d76 0x27fe07f84d893fb 0x15a4500c9f709ad 0xff42784a0381fe)))) (q (q (q (w 0x32c0904a058ae2 0x3d44eb4a078346 0x9f416e822293af 0x24cc18288ca8447) (w 0x23fc4fd89009413 0x23fc32188f49417 0x260c3218978941b 0x28461a786d2941f)) (q (w 0xdf61be8383049d 0x284e4c0850712c1 0x14144b24a1590a2 0x140c4b74a178a0e) (w 0x215250bca17133a 0x285c42f884f0a02 0x1cee408873a9433 0x24ca50dc6bb0da9))) (q (q (w 0x28764ce88a3038a 0x27ea50fc3031411 0xbfc46f4a218c86 0x16b2504ca09143e) (w 0xd3c50d4a1f8972 0x289640a87d49447 0x28a62ce8a279026 0x28ae17c82fd11bd)) (q (w 0x93a516c6f90dc5 0x140c4b04a2f872a 0xe1c3764a3192ee 0x1f1a51ac5871467) (w 0x1eea51bc7ed0ffe 0x188c42f4a399022 0x1f0251dc84f10ae 0x1f7c3ee4a25944a))))) (q (q (q (q (w 0x167451ec7870fbb 0x290620084ee947f 0x210c424830110bd 0x15d42764a099412) (w 0x231c18288fc9487 0x1aec3694a459456 0x7b44d3824e948f 0x100c27841e983d2)) (q (w 0x292e1b786e29493 0x1e02526c8150f01 0x141c47e4a4f93c2 0x6d40c34a5191da) (w 0x29563b782d094a7 0x1b6252bc4b90b6d 0x1a543694a598c86 0x1d943e987ae94b7))) (q (q (w 0x93a52ec2410882 0xd4c31c8a5f8cd6 0x298636986870686 0x1b52531c403001d) (w 0x1ef42674a65869e 0x14c40ad873d0e32 0x90438a876682b7 0x1d9e1ad86d48e7b)) (q (w 0x1ef621d845f0879 0x3a533c8110ed9 0x192436c495792ae 0x13ba535c54b14d3) (w 0xe2c1274a6d8806 0x204e526881294df 0x298a538c52f10c1 0x74c4924a638786)))) (q (q (q (w 0x201c4024a7392ee 0x15ac52448058f0a 0x29de2ba84f094eb 0x1a1253cc8150fcd) (w 0x15142d64a7b8c86 0x29fe2a1844e94fb 0x1d9a3b2c7650481 0x122433b4a818a92)) (q (w 0x144c232844e9507 0x2a162da85b7090e 0x4fe263813f0a45 0x2a1e325829f0d1d) (w 0x2a2639087c109ad 0x224c0074a8b8faa 0x87c12482b89127 0xb5a546c30105ee))) (q (q (w 0x293c1d54a8f86de 0x2a4e35789669523 0x23ba167ca4f059d 0x211a54ac85105fa) (w 0x239254bc84505d6 0x2a5e54b82f105fa 0xb4254cc36f05a1 0x1d5254dc36f1522)) (q (w 0x201c3c247559022 0x14742c54a9d8eae 0x2a7e0c68185090e 0x1de426e871f0f95) (w 0x2a8e362869c9543 0x20fa552c4af087d 0x67c41f4aa7831e 0x1c743e484d49553)))))) (q (q (q (q (q (w 0x2aae168871d8eee 0x1f12556c36f0ab6 0x2abe40b87c5900e 0x67c558c3730759) (w 0x1e7e403879e9567 0x2ade2118ab58fb2 0x1aec3744ab98b3a 0x205c40387729577)) (q (w 0x1b8c55fc2d1157b 0x2b0e02f881c9583 0x93a562c8010e15 0x201c3ab4ac786b2) (w 0x2b1e1a38ac68eaf 0x11040008ac50f55 0x2b262ad84d4958b 0x2b2e3dd88110f39))) (q (q (w 0x148a566c6a910c1 0x1712567c13d0a86 0xdbc1d64ad18c9e 0x2b5632785c695a7) (w 0x2b5e1a4835d049d 0x1b8a53fc54b14fd 0x158c2ce8ad9944e 0xc741cc4adb86e6)) (q (w 0x1c4a56ec18d030e 0xacc05e47138e2a 0x1c8c40687a68e2b 0x98412747238882) (w 0x2b8615a869c95bf 0x1c6440b86610dc1 0x2b04168855f0ee6 0x1a7429086c68e33)))) (q (q (q (w 0x63405b84e7151a 0x1f22273c0490316 0x1dce3bb86c78fbe 0x1f2616082db060d) (w 0x1a72571c36f1581 0x162c28c8ae58d7a 0x113c32a824e8b17 0x1b6436a86bd0d7e)) (q (w 0x2142573ca7f15ae 0x2ab44244ae98d62 0x2ba442282f7152e 0x2142575c1fd07ce) (w 0x145c5534aed8d52 0xafc56086d50ac6 0x1c62553c6bd0d3a 0x11043d487090ff2))) (q (q (w 0x216c56085550abe 0x1c261b786fb1096 0x1c6635e8649089d 0x2a9c3848451089d) (w 0x9fc13e8aed10c2 0x87c37d836f04da 0xbdc17582fb1092 0x173c1e18845152e)) (q (w 0x21742f3804903fa 0x138427184df080e 0x179457588530d72 0x1c2642888630d62) (w 0x103c3d4c42d0d19 0x2a9e1b28aaa8ff3 0x166c555ca3d0755 0x214c553884695d7))))) (q (q (q (q (w 0x1bac27082dd0aa2 0xf9c35d86b90dd2 0x21443848acd03fa 0x248a384c5e90bca) (w 0x1712553c92b079e 0x19342274acd8c8a 0xf0c34686870902 0x2bbe127823b0c9b)) (q (w 0x2bc6346825f0d09 0xe5a512ca250b35 0x13843744af38602 0x2bde27086b895eb) (w 0xc6c34e4af98dde 0x2bee13e8301072e 0x2bf63428af10cad 0x121c2c6851915f5))) (q (q (w 0x12413e821f0dd2 0x2bec3618af295f7 0x2bce024827d043e 0x87c31e86c115dd) (w 0x1ea435c4afb8092 0x121c207823b15ff 0x2bcc1c68afb0dd2 0x16441e1827d043e)) (q (w 0x87a579c4d10092 0x1ea457dc2770476 0x1bbc243840f0d72 0x134402483c315e6) (w 0x97c216868495e7 0x103c12786b915fe 0x1bac243863d0d86 0xb741e18aff8dde)))) (q (q (q (w 0x1242688af30432 0x2bce2f385e90bca 0x87c36086c315dd 0x9f416e897f0dd2) (w 0x2bbe0248af909c2 0x25d2580c6c3049d 0x1aa457986b915de 0x2a6a577c5e90bca)) (q (w 0xb52579c1af0666 0x3ec26d8b038ee6 0x1a32583c55b160b 0x2c2e2078b098902) (w 0x2c3e1e18b0d8f52 0x2c46024821f04ee 0x2c4e41581b710e1 0x2c563468287075d))) (q (q (w 0xbac58bc6ab11dd 0x17a435c8b111633 0x1f7c3d14b118bca 0x2c6e211875b0f47) (w 0x124588823b161d 0x2c462f286b90bd2 0x242c4778af31249 0x7f410982fb0602)) (q (w 0xce454d4af38de6 0x225c0c681b710ea 0x12542318adb0982 0x9f413b868d0d0e) (w 0x164410f890b04fe 0x1cda56dc6f303fa 0x2c7609487378e3e 0x1240d78b1915b5))))))) (q (q (q (q (q (q (w 0x2b6e57985e90bca 0x2b6c49282f7162d 0x101c27084e3130a 0x179435c8b110802) (w 0x8ca56dcaef0e12 0x21aa577c6051636 0x1c2c0004af38196 0x1c8452a4b118e1a)) (q (w 0x133c565841e94ab 0x8cc3aa87ba9597 0x248c1e78605099e 0x9dc1dc47559256) (w 0x27440944b1784fa 0x1a34231865693a3 0x181421046578d0e 0x2c6e09d81889633))) (q (q (w 0x2b6a58fc05b024d 0x117c1f14adb8d52 0x130c5514b218052 0x2c660308b189647) (w 0x2c9647683cf11e9 0x2c9e48883cf1211 0x2ca61e485c91649 0x1d72595c2870759)) (q (w 0x1c7c3bc475d8e3e 0x107a597c2d1165b 0x93a598c59f156a 0xf444b34b338422) (w 0x32c09443d587aa 0x2cde55a859e966b 0x902598c49d1661 0x18421047618ec2)))) (q (q (q (w 0x1eae3d584409673 0x93a1a0c341049d 0x26aa1a2c357068a 0x2bd435c4b3b8d5a) (w 0x2cf659d8af58d76 0x93c10f86bf15c1 0x1a3457882770476 0x2d0635689ac967f)) (q (w 0x1a541644b3d967a 0x2cf25a1c35b0ece 0x240259ec5e90bca 0x194c2e34b458d62) (w 0x1b0c11c844f049e 0xb74374821f0d82 0x1ae457c84e104fa 0x26f44e380490786))) (q (q (w 0x101c2f385e90bca 0x2d1e32185c68ca7 0x1db63b688110e5d 0x2cfc3218b210b89) (w 0x2bd426f89c1168e 0xf0c59e86530d72 0x179c2f485e50092 0x9840fa46538802)) (q (w 0xf8c23286d90586 0x1f22590c5c50052 0x193c59047c98472 0x2d262308684967b) (w 0x2d2e161826103ed 0x2cf43248b490db2 0x1a7435e863d089e 0x8e41e1839f0f92))))) (q (q (q (q (w 0x32c0308754967b 0x87a3aac86f1196 0xbdc17681f70486 0x29fc3aa4b4d8472) (w 0x1b642928b4d0c7a 0x7f45908b4b0da6 0x24aa3aac23903ba 0x2d365a68b4f8d5a)) (q (w 0x1f240fa80051519 0x1a743e4c2db0582 0x2d34327844f0d7a 0x2cf43aa863704ca) (w 0x1d5611c80490786 0x1a723e4c2390f91 0x25b413287c90e32 0x29fc5a4854c8e33))) (q (q (w 0x2d2c36986d90d7a 0x1d544b687191642 0xf0c35c84df0472 0x17a42f280490b22) (w 0x1c2420384010bce 0x1d563d1841c8e33 0x27a23e4c0cb10e5 0x1b524f4c0f306f6)) (q (w 0x2a3634a859f0a4a 0x1a1c590c6ad1419 0x17a42f286b10476 0x1e8259ec2fb0d52) (w 0x34457947a18ffe 0xae605c82b895e7 0x2a625a4c07f04d5 0x1f545a5c7210ede)))) (q (q (q (w 0x27a25a6c1af0b3a 0x1eec2674b518336 0x1e141d647178e2e 0x18402e88228f77) (w 0x23244f488889047 0x66c0c6889496a7 0x273c2cf4b558322 0x171a5acc12916af)) (q (w 0x3cc16b4b5b8ca2 0x2a3438f87e096bb 0x2a6c54c83270ef2 0x63c44a471f8df6) (w 0xbdc47682b913d2 0x1af434e871f1246 0x2d543438649089e 0x92413f827d04ee))) (q (q (w 0x12540fe821f1212 0x1b623bcc96d167e 0x2a36230864d04b6 0x1afc227824f0c92) (w 0x86416d869d0d7a 0x138c26f8b3f0ef2 0xf0c4b686b909c2 0x179c2f485e50092)) (q (w 0x2cfa3bcc4070802 0x93c32a8049151a 0x195635e86bf089e 0xf0c16d869d0c7a) (w 0x101c2f385e90bca 0x137c35c4a8d8432 0x2a362f28a8d16ab 0xf3c59489e91139)))))) (q (q (q (q (q (w 0x2ca65a988c693d3 0x18456589e9164d 0x2c5c57981911652 0x63c29286cf14fe) (w 0xf0c17b82b90a46 0x9fc125824907ce 0x1af4024821f04fa 0x27a60658aca831f)) (q (w 0x21b2553caa710de 0x2a9c38f8b2713d2 0x232c38f88c893d3 0x21ba4f4c9e900c2) (w 0x27a4553c1af034a 0xafc36a852514fe 0x1af434e818f060e 0x12543248643089e))) (q (q (w 0x13842718b3f0d0e 0x17a40fe83e70786 0x9dc12584070802 0x1de45468049043e) (w 0x1aa43298719167a 0x63e2f285e70e12 0x1ae215fc9e3024d 0x17945aa85e5031e)) (q (w 0x1c6651c872e831f 0x1c0e38287030001 0x61a382c6b111fd 0x5c404e86b909c6) (w 0x229444181b7027a 0x15442b185250a62 0x2d342cf84c1089e 0x1a1c346849508c6)))) (q (q (q (w 0xeb41d58287064e 0x16441e187810faa 0xdbc37d81af137a 0x17940fe891b1696) (w 0x194c20384010bd2 0x1de61758704813b 0xbb449a409d813a 0x70427349e9813a)) (q (w 0x139c5a888a489cf 0x1a3432b86450982 0x9fc13e82770d0e 0x87c47f82430492) (w 0x1ae4270830105ee 0x1242c889e91236 0x10042f385e90bca 0x26f432986db080e))) (q (q (w 0x2d7204ec09d126a 0x63c04e44c186f6 0x136204ec7090d52 0x139e07d818f9606) (w 0xbac0fe83e71236 0x194e04e89930e12 0x1ccc32bc7ff0eb1 0x27a6094822f0eb3)) (q (w 0x27bc53fc9f109b1 0x194c3824a8d81f6 0x2b2e298859a8ca7 0x49a580c63d1601) (w 0x27b40008b2781ee 0x194a385c70d0e16 0x201c39846538d52 0xb5a398c7850e1b))))) (q (q (q (q (w 0x289456449ed86da 0x1aec3754a258ab6 0x2cf657d868c9653 0x10b42f48b518092) (w 0x2742f286b90a12 0x275c4534b538b22 0x1ac447848a7932a 0x6244538ac916ab)) (q (w 0x3c073802b013e 0x113c0fb851f098e 0x19243218ae7167e 0x2bc434282ad0c6e) (w 0xb6c594858b0d1a 0x84c10c82eb05ba 0xf9c1e180e916a6 0x10b42f385e90092))) (q (q (w 0x14241ff84290862 0x2742f286530d72 0x1f04384839f0b22 0x27e1758b548057) (w 0x2b2404f8a8f1219 0xb5a073c1fd07ce 0x2ca448681f786ca 0x13640fe8995013e)) (q (w 0x1dbc3e0802b01ce 0x27432985e907ce 0xb745948b448057 0x14c4436409f85d6) (w 0x27e04f8b3c81cf 0x10c62f485e516a1 0x263c36885251449 0x21aa2c5c6370c7a)))) (q (q (q (w 0x156c5aa48a78d62 0x2b9c45385310b36 0x10c410c82eb0b16 0xf9c1e1809f0df6) (w 0xffc21685e90092 0x179432986b90a12 0x1c240d78591013a 0xae01587210faa)) (q (w 0x239a04fc2cb1679 0x240c17584318d62 0x194e35888e48b17 0x27c2c582f705da) (w 0x1ae4284842d0056 0x17940248591013a 0x1c7c572402b8bd2 0x1a1c3248495089e))) (q (q (w 0x137c4c2890b0d1a 0x7f41e18b0912ea 0x1ae401585e70bd2 0x27638481af0bca) (w 0x249404e84d11619 0x9f413b82191652 0x17a402483c30496 0x2762f286b90056)) (q (w 0x27e2688b0f0d71 0x10b62f485e50092 0x13442c5c5910a11 0xebc52687c08e3f) (w 0x1bec43a83311592 0x23bc4bf898515ce 0xf0c0d7871f07fe 0x1ae4015870907ce)))))))) (q (q (q (q (q (q (q (w 0x87c16e8b2905d6 0x17a42f28049013a 0xac492842d050e 0x10b411d809e885b) (w 0x27e2f285e90092 0x21d2216c40112e9 0x6bc37d8a9b0662 0x242c477898515ce)) (q (w 0x101c57a897f124a 0x84c17d823b161e 0x17a402481fd0786 0x179435c802b0e12) (w 0x195434e4213813a 0x25fc284840709be 0x17a42f285910786 0x12410f82db0bce))) (q (q (w 0x27404f842d0426 0x2762f286b90056 0x125450781e315dd 0x137c0308b3f0d0e) (w 0x2c1c216897512c2 0x234c48588ef130a 0x87c125827d1652 0xc0417b82ed15f6)) (q (w 0x7f41f386b9013a 0x179c2f485e50092 0x276364802b0e12 0x166a04fc1590b35) (w 0x18409342138faa 0x179e3538978885b 0x4a232acadb1305 0xac32a4709819a)))) (q (q (q (w 0x1dbc16a402b813a 0xa94052409d8e42 0x1c7e51e859e8cab 0x1d4a390c8150f35) (w 0x1dbe3b78815902a 0x280a453c4ff0d71 0x141c2074a4d86f6 0xc8c190869c951f)) (q (w 0x2b9e354890a95b7 0xeba577c6b11309 0x1dcc26c4af18522 0xd2c1a04af585b2) (w 0xd8412283628683 0xd86182821e8697 0xaa1b1c02b0092 0x2a3c35c4b0785e2))) (q (q (w 0xf0c57c86ef090e 0x13fc2838b0a951f 0x9dc02486b90786 0x17a40158b0706c6) (w 0x141435c402b8bca 0xbc41b043639342 0x1241b18a8f04fa 0x121c3fc86b886c3)) (q (w 0x87c13e8af90dde 0xd8e0248afb0786 0x18f4360864d1601 0xb3e16783ac8ff3) (w 0x103c547c5010d71 0x8443fc86e9090e 0x17a42f28afb06c6 0x261a583c0490786))))) (q (q (q (q (w 0x2c1c42a890f160a 0x7f43fc86e90aa2 0x8440248afb07ce 0x17942f4802b06c6) (w 0xb5c4f18122960b 0x25dc079819901a2 0x226c48788f31252 0x1ba2583c5870ae6)) (q (w 0xd940fe8b070ff2 0x13dc35c47f995f2 0x2c143fc8855160f 0xd8c17d82110602) (w 0x17a42f2804915f6 0x2be457f43638056 0xf0c1b1821905ba 0xd8e2f485e50092))) (q (q (w 0x1ae427b84e71329 0x218c4d0891d07ce 0xac1b0836303fa 0x24023fcc5e50bd2) (w 0xd8c3fc82eb15de 0xac2f485e506c2 0x32c0d18a8c86c3 0x15a41b986e286c7)) (q (w 0x17a607f8af48bcb 0x1fe634684630d0d 0x2be607982bf16b9 0x1d640944aff86de) (w 0x101c1ff8508960b 0x2c2e03082349613 0x29a586c0cb10d9 0x4d452e4b0f811e)))) (q (q (q (w 0x201c40b4b3d8266 0x18342dc85ee900f 0x2d462b884ea967f 0x2d4e261856b09d5) (w 0x1a3a5aac10f12ad 0x1f022f1c68b0bc6 0x16c41747c1902a 0x26f41a0482f80c2)) (q (w 0x3d444b4341869e 0x2d862bd86ec96bf 0x17b25b1c4b9087d 0x12b42db4b658b72) (w 0x18a44b64b678a8a 0x1fae40387ea96d3 0x1fb2403c61d1221 0x15d42da47ed8ffe))) (q (q (w 0x129c2b885b496d7 0x15ac2a085b096db 0x205640a87e696df 0xc925b8c62912c1) (w 0x2abc26b4b738276 0x2dd63518982955f 0x190c3694b778d3e 0x2dee34886ea96f3)) (q (w 0x16da5bec6630dd1 0x12e43464b7f88c6 0x1c4c0004b818c3e 0x2e0e2b984f08e27) (w 0x2e162dc860b0bdd 0x6325c3c3ed15e9 0x22c0534b89811e 0xe461c88a6e9717)))))) (q (q (q (q (q (w 0x1a72537c57309d9 0x1e2c3c44b8d8632 0x2e3e1f685dc8f13 0x17962b48aaf0bc9) (w 0x1baa557c0910925 0x1c842104b919602 0x1ab442b47218fce 0x2400180e48fcf)) (q (w 0x19141ed85c49727 0xd4c1a1824e972b 0x2e662dc85ea972f 0x1d0a5cdc9dd0845) (w 0x20141d647438f16 0x1bb43358b00973b 0x28be5178b9f8dde 0x1bb25d0c6910b95))) (q (q (w 0x2e8e580824f071a 0x2e964b883cf1355 0x8e011826303f1 0x19da4eac02513a9) (w 0xf0c20846778c72 0x16ee1e385ba8823 0x1322207c3c3081d 0xf041f244c9878a)) (q (w 0xf8e1e083e287cb 0x2a0a502c4f51409 0xc8415c4a838c72 0x190631986408573) (w 0x83231fc6330c7d 0xef41ec420d83b6 0xfde1df83f687b3 0xfe21fdc3bf07f5)))) (q (q (q (w 0xef41eb43f9877e 0x198631a866087af 0x2e3a0f3c1d903cd 0x3fc4f64b8f8bee) (w 0x2a161e08a84974f 0x2bfa326c2470c99 0x1bec5a64aff8332 0x2ea637a8a9a969b)) (q (w 0x2046c00b0119 0x1c1c00047118e22 0x638780008e0f 0x902387c75f0481) (w 0x1dec18942418ec6 0x1d7e3d384408627 0x11023b1c7ad0881 0x1ec4220477b8f5e))) (q (q (w 0x11763d9845c8883 0x1172189c8110625 0x1ffc392445d9022 0x1cd63ef87348e4b) (w 0x1cfa3a0c7df0e81 0x20343c8473f8f16 0x1c3e406870e8f17 0x1c1a3afc80d0ebd)) (q (w 0x20043a44707901e 0x1d3e400874e8e93 0x23c8c8010f29 0x1fec12040018ff6) (w 0x1d8e3fd87628483 0x1e5a3c6c7d30f19 0x1f4c3db47958fa6 0x1c463e987108f2f))))) (q (q (q (q (w 0x1d323bdc7d30ef5 0x112c007474d8efe 0xf161e2800e8897 0x3a1e0c3c1001d) (w 0xf0c00743bb8776 0xf1e1e3800e8787 0x3a222c445001d 0x252c007477f919e)) (q (w 0x1eb649d800e8f4f 0x3a3d7c93f001d 0x256c00747b19242 0x1ede4af800e8f67) (w 0x3a3e9c943001d 0x253c00747df920e 0x1ffe426800e8ff7 0x3a400c947001d))) (q (q (w 0x20b4007480d91d6 0x36006844e801f 0x113a003c007089d 0xc046400b8016) (w 0x27e452783a6811b 0x344ab444f86da 0x203e4dc80070016 0x187c25c83df087d)) (q (w 0x20b61b689f89023 0x206c426cb2d05a5 0x1afc14f835e919f 0x190c36c86d10d1e) (w 0xdec4fc48eb8c42 0x248640283aa920f 0x24ee25c862d0879 0x1a8c49fc6a112f1)))) (q (q (q (w 0x23b41f688f69287 0x1bb41418396928f 0x25ca4a5c6bb1576 0x25824a7c9ad079e) (w 0x26aa300c9790c02 0x16b24adc69f0d42 0xcc4227495f894e 0x2eae13480a8889f)) (q (w 0x133a5d6c0cb099d 0x2ebe09487198e32 0x10925d8c5310196 0x1aec3764b37966e) (w 0xa8414c824e9767 0xa860768b108533 0x1b8a5dac4950149 0x3743d74bb78aaa))) (q (q (w 0x2eee34984ee9773 0x176a5dec0c70251 0x155c2cd4bbf840a 0x2f061588b728aaf) (w 0xb3609382cd0469 0x1af42bf84c3159d 0x131408680bc959f 0x2f0e06e81390566)) (q (w 0xb363ae87370599 0x40e08180010e55 0x33c06280f70e25 0x48a395c129024e) (w 0x1c4a5e2c0ed018a 0x1cac5e3c055009a 0x289c2cd472b978a 0x149c2aa8bb7178b))))))) (q (q (q (q (q (q (w 0x2f2e07682d29793 0x8d40f282030e26 0x2f1e5e58bc7046e 0x149c5e6c5550b35) (w 0x2f462c38bb2979f 0x48a2abc5270aad 0x1b525e9c0c501d6 0x9043be4bd58d7e)) (q (w 0x43944241867e 0x5c06c80f70003 0x4a409382371796 0x1d7439b8b2d059a) (w 0xcfe2958bcc859b 0x2f1a394c2050bb9 0x1b523becb2d0eba 0x15fc4074bc788d6))) (q (q (w 0x3043884bcd8b0a 0x2c00687b097af 0x2c3db47b1800e 0x2a25ecc9c1000e) (w 0x2e2a5edc07b00da 0xe1c1dc4b8b80ca 0xdde1bb86e297bb 0x2f7e02680f1024d)) (q (w 0xb4a150c0f70541 0x44c5244be181e6 0x2f8e3a1817a9493 0x27f43714be59036) (w 0x29b60898a6c97cf 0x255a5f4c58509e1 0x255a5c5cbdb1716 0x2d525edc10d0226)))) (q (q (q (w 0x9d43704b55822e 0x9d43724beb84e2 0xabc185427184e2 0x1c3c3b44bed8592) (w 0x127c3af87b497df 0x2fc61c98bb28f6b 0x2fce1df83bd1631 0x2fd631c8281158d)) (q (w 0x2f7224fc797093d 0x406c47978382 0xde01b85dc8003 0x36602a80cf0251) (w 0x11fe23d847f0bb1 0x1e3c094806107ad 0x1c4a1ebc7130002 0x7940948127015a))) (q (q (w 0xd401b422d845a 0x2f7639b880a806f 0x22923b5cb110ed5 0x1eaa5fbc9c70b0e) (w 0x3ac3834bf9892e 0x14f2075cbdf024e 0x2c443e780c50182 0xdf2383c7ab0ec6)) (q (w 0x1a5436a4bfb8c96 0x2ffe1a78bfd8592 0x1ad2600c6350dbd 0x12f43444c0397ba) (w 0x301e20085ea980b 0x157c2ce84790dbd 0x302e01483c09813 0x2c9a606c0610251))))) (q (q (q (q (w 0x5c1194b27809a 0x3400587a6981f 0x15411b4c11800e 0x195c11a4c1383ca) (w 0x8da60bc733182b 0x202260cc1290eb2 0x198c2f84c1b8f46 0xebc40286b4983b)) (q (w 0x45417148058e02 0x1ec649887b0983f 0x2aea610c0f305a9 0x192c5234c238cd2) (w 0x292613c359184b 0x124a614c0910956 0x2442558665080e 0x341e14c2b8b0a))) (q (q (w 0x2e7c15183b8985b 0x2b12617c3870372 0x3642ab8bdf17a6 0x30c600387a6958b) (w 0x1a3a619c6bf16e5 0x1d925fdc3b917f6 0x17b261ac289051a 0x1f4a61bc6670432)) (q (w 0x263c00680070016 0x167455a84249873 0x2f9e5f38780956b 0x17aa5c5c1b71715) (w 0x8d261dc4f30d2e 0xdac54ec3ad153a 0x289c5254c3d83fe 0x309c1c886ec987f)))) (q (q (q (w 0x1e241d54c418d76 0x311635689809887 0x2adc2cf4c479352 0xdc419a8764956f) (w 0x31261d683af06d2 0xeaa623c943188d 0x14f41958be797ce 0x1d7c52e87cd06d2)) (q (w 0x8d401a87069897 0x1d5c09381291826 0x14f462487850e1a 0x18143af877b0f9a) (w 0xda4371403580c2 0x1e141d5475f94ba 0x2f2c38547cd8e1a 0xf3459687370f56))) (q (q (w 0x167c59b87e107a6 0x1caa385c0610c0a 0x1104625881b0e6e 0x304e14682890ebe) (w 0x1b92624c7310251 0x204c3724c4b93fa 0x150c4074813875a 0x1afc36b4c4d8a96)) (q (w 0x31463a0817c989f 0x2e7a629c9e105a5 0x205411a4c5586fe 0x1ccc3d08424902b) (w 0xa6c1bf8b9098af 0x2c9c1fd4b918546 0x1cdc53c8bbf0f22 0x1f843ea86dd0f56)))))) (q (q (q (q (q (w 0x2cdc2cf870b079a 0x157c0308605156e 0x81411946dd8aaa 0xafe15f82d68e17) (w 0xee255bc0cf175d 0x2fea62cc2ab0382 0x70615584bd0382 0x1b7a5fdc3fd09d5)) (q (w 0x278c2604c5b8cb2 0xa041274c5d824e 0x1a4435f85ef0bd6 0x317e36c86d50c96) (w 0x203a62ec0f318b9 0x274a630c4a3095e 0x203a4e9c4c1157a 0x1ab44b34abd94d6))) (q (q (w 0x318e030896100c2 0x1b8a632c6bf0da5 0xa0c5d14bc5978a 0x319e6138bb31576) (w 0x1cac634c9e31795 0x1cae3d584411622 0x17c2635c6a71305 0x1aa44d54c6d8cce)) (q (w 0x31c662483ac98df 0x1b4a639c7590465 0x31d61278ac70c96 0x1f641fd879f0841) (w 0x3640758ac50f26 0xa1c34640eb97be 0x1e1437283ad0cb2 0x3ac396870d13fa)))) (q (q (q (w 0x125c24a85cf0c26 0x1bec2b18ab50932 0x2f4c06c8b1081d7 0x1ab4485479397be) (w 0xbac3ecc9110f3f 0x2d3c4924ac5988e 0x302e0058c0a97bf 0x17b263bc36f05a5)) (q (w 0x184c33186e90d22 0x1bec2b186e298f3 0x25ec63c898518f7 0x27f416b81fd040a) (w 0x3cc093872d13c2 0x1a442f54c7d86da 0x31e4331802b0dd2 0x2cb43f84c798c26))) (q (q (w 0x32061ca8b9e98ff 0x31aa641c357068a 0x225c4bc897f18ce 0x15543bd4c6b98fa) (w 0x8b41194c7d8abe 0x1cdc3ae877d164e 0x1df61448c3c845b 0x1eaa61ec9e305ad)) (q (w 0x2b04642c55f0aaa 0x1bec1e983cd0542 0x1e92643c36f057e 0x181424c8425165e) (w 0x2a6a644cc8706de 0x1f942df864104ae 0x1fdc150822d03ca 0x322463e8c850882))))) (q (q (q (q (w 0x1bec302855f0aaa 0x2b04643836f057e 0x49a116c6fb06de 0x95e1508b1118d2) (w 0x2f2c094809f07ad 0x2cb439b87dd0756 0x27e40d88190f12 0x1eac23e84971571)) (q (w 0x321404f8bb70dca 0x18141e983cd04ae 0x1b8204fc36f0df6 0xfec58c879b13fa) (w 0x32143fe87910cc2 0x157c1b786fb18fa 0xe1411385be879b 0x116c3d2879d059a))) (q (q (w 0x126436e84250a6a 0x181437d877d079a 0x8b4101809f040a 0x297419f8240844f) (w 0x93c40c830d0fba 0x192c32c86670dca 0x954143868f0d1a 0xb3637d83ab075a)) (q (w 0x2edc2cd8c130069 0x1e043c389fd0fba 0x125424b8499059a 0x184c04f8227156a) (w 0x8b4102820312f6 0xdbc35389830efa 0x181463589850df6 0x22d44bf897d127a)))) (q (q (q (w 0x311c15d896112f2 0xc365628c63124a 0x1d4a1c2c525175d 0x33c39543cd94aa) (w 0x2cdc5d784970932 0x345ec43d39792 0x101c2f843d79382 0x31cc09343fb8cca)) (q (w 0x116e3a482a103ce 0x1d8422d83d1156d 0x2e7c4d582510a5e 0xdbc1b389ad1766) (w 0x252445d89a506ca 0xf361e6823288b7 0x22ec381874703ce 0x16fe07b80ed1292))) (q (q (w 0x164c6338c131359 0x14b421289ab092e 0x2ebc3d085270a5e 0xf4406c80cf0e66) (w 0x3cc146889d0b7e 0x1df422d82bf153a 0x22ec4d289a70576 0x2be444e445b9292)) (q (w 0x26b45d98c6706ca 0x269c37f86fb1356 0x2d342af872a8b27 0xdbc20c83d50796) (w 0x269c0058c308833 0x19942038c3a8b7f 0x2b3c1ad8a6b0b7e 0x21ec5e186a91356))))))))) (q (q (q (q (q (q (q (q (w 0x3a407b84191762 0x31745e482bf113a 0x268c63c89ad06de 0x164c22d85f30bfe) (w 0x259c4a488bb134a 0x116e62587d48833 0x125c55c859d08fa 0xf2c12b872b190a)) (q (w 0x16fa12bcbc907aa 0x317c35e8bc3080e 0xd6c3b3889d14d6 0x149429789ab01d6) (w 0x95c5d883d310f6 0x252445d89a5134e 0x1bec623861312ce 0xfec2df40eb86de))) (q (q (w 0x26ac1ad8acf14d6 0x227443d8bc30d52 0x49c09480f30196 0x8a41d687850e1a) (w 0x26b437d836f01d6 0x80c4d1861318f2 0x1ab420c81fd040a 0x318c1868b4f188e)) (q (w 0x161c44b4257958a 0xdbc1b6830d930a 0xf56353822c87a7 0x24f44b088b512fa) (w 0xf4c15f80f3061a 0x26b42c3889c87f7 0x25e220cc36f06da 0x2bdc60e43fb87f6)))) (q (q (q (w 0x26144bd847d8c26 0x27f432c86e48b27 0xb3427087810be2 0x125424b84990d72) (w 0x27c3098983156a 0x24f44bd86a70c0a 0xaec4b0897f12fa 0x7f40ff82030b26)) (q (w 0xfec10283d303b6 0xf4e4bc8551188e 0x8141e986fb0b25 0x249462383fb03fa) (w 0xf4e12b8ac518c6 0x166a1fdc36d15f1 0x161c4484593947a 0x12642cc45bf92ba))) (q (q (w 0x11f44d146418a5a 0x3cc15f81fd040a 0x10644d68587113a 0x166a20ccc470d5a) (w 0x1cb43ea8129099a 0x11f62a886fb1696 0x167432084970e55 0x1e1c38687dd01b2)) (q (w 0x3ac11483ad0f0a 0x26944a489671346 0x76c10282030d5a 0x1bec1b78bc908fa) (w 0x29aa06cc5510832 0x3645a740eb86b6 0x318c562825707a6 0x81440a85dc81b3))))) (q (q (q (q (w 0x1cd409042578bf2 0x1d6409343d38eee 0x167a23ec2350833 0xa6c127449b8936) (w 0x309c1bf44cd8546 0x1b760b380e48c83 0x36662382f701b1 0x2f7a395c52f1235)) (q (w 0x1ab443d4749835e 0x36417b87488eb3 0x100c61640d9988e 0xa74052474987fa) (w 0x1e7635689108f23 0x13aa3f2cc530f01 0xb223fbc3fd0b0a 0xdbc62948158562))) (q (q (w 0x17ac140821e947b 0x1c343dd4a558bde 0x2ade2dd869c8f77 0x10d2562c63b0b75) (w 0x10d200fc43d003e 0x278416b4af787ca 0x2d365e38a4695f3 0x10da5e3c0e905ad)) (q (w 0x2f6603683dd0962 0x13ec609c6290d71 0x36662380d9185b 0x30c6201811709e1) (w 0x1b7a61dc4c50789 0x1baa513c59b144e 0xa74580824f071a 0x2040ba4c4b854a)))) (q (q (q (w 0x2624353899298bb 0x46c2c54c6381b2 0x162e62386b901b2 0x29239fc73f02b9) (w 0x1baa634c29d011e 0x1baa635c66b072a 0x2b1c1c68a470cf2 0xfec44c8c6b18ea)) (q (w 0x1aec175890d040a 0x263c309898b18c6 0x258c2c58061035e 0x162e62380d9124e) (w 0x318e06c86a71311 0x1d7c2cd828d0069 0x1e1c4fe87dd176e 0x125c24c82cd0f02))) (q (q (w 0x262c04f8ab5092a 0x89c11682050406 0x26344a088b7131e 0x1bec030877d1326) (w 0xdbc0d789890c0a 0x318c175890d0d5a 0x26244b18c470576 0x364493858b132a)) (q (w 0x311c175890c806b 0x8141ea409f81b2 0xd4309898b013e 0x26344a088b7188e) (w 0x26244b18061035e 0x364493858b132a 0x158c1b98812806b 0x80e625868c813f)))))) (q (q (q (q (q (w 0x89e4c486ad12e9 0xdb4169422d81b2 0xf9c20f42cd81e6 0x11fe23f859c87ab) (w 0x5f6079836d02f9 0x8fa2c5cbef0525 0x11d42ec42238446 0x11fe23f875f88f2)) (q (w 0x1df6053801b0149 0x13aa2b0c5610b39 0x3cc4f6498d8afa 0xd861b085ec93db) (w 0x10425f7c6db0bd6 0x318e2f08c4b8912 0x21a639c7dd1011 0x6e05280a70036))) (q (q (w 0x16d2565c1a91595 0x32262bc8c878942 0xe72044c089014d 0x21a1cdc39b0492) (w 0x974010846d02d6 0x7e2010c0a1014e 0x21e36982650c86 0x1b420b5c6430da1)) (q (w 0x198c5c8439d8d06 0x322e63186e89723 0x1a3a646c03f0821 0x2a2c2cd4c8f8c8a) (w 0x324632586d89517 0x104203cc72300f1 0x131427784ed090e 0x324e03f80a88e47)))) (q (q (q (w 0x325632381f10b8d 0x17b264bc64311b1 0x1672015c5eb0056 0x1bb264cc19f0aba) (w 0x16e42e34c9b872a 0x18342dc85c4993b 0x328627d88d0993f 0x2eb2651c4950d15)) (q (w 0x16e401543cf879e 0x276c26c4bad8c1a 0x329e25c868e994b 0x2a2a654c7eb0dc1) (w 0x16d2294c5290aa6 0x32b627a8cab8972 0x1362657c1db05a1 0x1744154cb181f6))) (q (q (w 0xefc24a84bf083e 0x16e434e4cb3877a 0x32de358893c996b 0x256465cc6a91279) (w 0x24f40308bb09977 0x13ec27b8939128a 0x21c444884ed0326 0xef409f8141016e)) (q (w 0x145c28e851f0a42 0x50631186b8827f 0x2fca2ddc4010b76 0x281c4a487330f42) (w 0x24e42088061196a 0x11344a9869d0b76 0xbf442582f7123e 0x24f443882fb119a))))) (q (q (q (q (w 0x17e42e489488b77 0x1dd43f685dd0be6 0x281e1df820505aa 0x1845d885b11289) (w 0x16bc4a24cbd877a 0x281c1ef8427045a 0x32f449c8401129a 0x24f42dd86990582)) (q (w 0x5fc09e88710346 0x13b427580e90232 0x147428f8521120a 0xbdc48f84d10a2e) (w 0xbec466813f0776 0x32dc47482fd1096 0x16ee3548958827f 0x6bc5d888710ece))) (q (q (w 0x24e44a2893d00c2 0x233409f84fb09ee 0xbf417d891f1096 0xef465b88e905ee) (w 0x2ec209fc5170a42 0x1c640914a07834a 0x32c0d285310e33 0x32f63148c629763)) (q (w 0xbdc65fc6b111d1 0x330e17d88cc9983 0x331e0308cc591d2 0x6bc4f7812701a2) (w 0x1cdc07d8cc1123e 0xefc49c8cb10f96 0x4f44484cc19282 0x3326064882d10e2)))) (q (q (q (w 0x48a665c0c90245 0x1844664ccd835e 0x24f2667c2fb024e 0x125420f4cc19982) (w 0x23340c880610b66 0xef41df82fb199e 0x1cdc07d85170a3a 0x32c43e387a10f96)) (q (w 0x23a2668c945077e 0x33046688cd3996e 0x287a660c9411272 0x287e28e85170a02) (w 0x33462b489f709b9 0x33560658531099d 0x25644388767197d 0x28e449e86a919aa))) (q (q (w 0x287c4a28cb10f86 0x14841de83bf1982 0x233250fc9410a2e 0x184c315894d0e52) (w 0x33063f683bf0be6 0xd7c09e882d1121 0xc5c18182fd123e 0x1b4413387cb165a)) (q (w 0x335e29085170daa 0x3fc4ae8c9b1121 0x93c66b84d91592 0x1b4436a8267062e) (w 0x14742908953077e 0x1aac4744c9b8a2e 0x212c64d8cba99af 0x241409f8941143e))))))) (q (q (q (q (q (q (w 0x20ac148844e9937 0x7240e8889110e2 0x23a44668191037e 0xbf418285b1123e) (w 0x147464d89450606 0x287c42589410a2e 0x2eb2227c905027e 0x336637289490cb2)) (q (w 0x212c2828c9b1289 0x113c482813f143e 0x113e0df85b0827f 0x113a50fc3bf1961) (w 0x6a42cd444f8a0a 0x156c37d8aca9937 0x213642687ca9597 0x24f266dc66b0ddd))) (q (q (w 0x13d42d64cdd8d46 0x1a844a44cdf8972 0x145c29086d10c86 0x12fc2d9452192b2) (w 0x338e25c893899c3 0x148609f852112a9 0x27fa037c06f1021 0x1a7c2904811877e)) (q (w 0x31d209fc13f12aa 0x148635d895319b6 0x19bc672c3ff0bd5 0x2b242ad89f699cf) (w 0x1f2a675c3bf19d3 0x157407f8be397c6 0xefc6684ced9022 0x2f8c26e4cd181fe)))) (q (q (q (w 0x15dc3774be3877e 0x1c1dd4cef8cd2 0x33ce2538cf1801a 0x108267ac95308c2) (w 0x33de1de83bf0c0e 0x21c267cc3550db1 0xefc3944cfb8272 0x33ce2598cf299fb)) (q (w 0x181c67b8c1b0d69 0x190c5234c1b80c2 0x19a42c486ee99ef 0x2bde00f8af699ff) (w 0x329c25c84f50c92 0x1aec1a986d2994f 0x32cc6714d018ca2 0x338e35d8a809967))) (q (q (w 0x254c63a83950a41 0x3ec42645218d76 0x33ee67d88909a07 0x2e8c5a68589000d) (w 0x51c1228249062e 0x341635d89530296 0x1b5a683c9e51999 0x120400384610c9e)) (q (w 0xf7c311843f0876 0x1844a0893909f6 0x281c675822d0096 0xbf417d884b119a) (w 0xdbc37d86b111d2 0x341418b832312ba 0xef44a988710296 0x7cc116443b923e))))) (q (q (q (q (w 0x212c16488cd19d6 0xd6c17e80e305f6 0x252221fc91f06de 0xb240f98ceb8d5a) (w 0x1ac4474835b01c6 0x1aec635443b8876 0x24f421d83ba9a0b 0x241409f8cdd12aa)) (q (w 0x1aec1ca8b608877 0x15e423180069a13 0x14142278d0b8b6e 0x34361ad8cbe889f) (w 0x16c2687c3170296 0x213450f4d0b9a16 0x342c27b894101f6 0x5340dd844f1096))) (q (q (w 0x1b544ae86bf06de 0x254c2a48a1b0db2 0x32c38c444f9a1e 0x250442580fb0346) (w 0x342e1de84f70a0a 0x342c2bc8cf50b69 0x1745d74cf58a4a 0x2a344a08a051272)) (q (w 0x5fc425882b0196 0x33d40c881bf0386 0x1b542928545000e 0x21c40a581470646) (w 0x10ec4a28d0f089e 0xef44a983bf127a 0x33744aa813f120a 0x2cc221dc91f0776)))) (q (q (q (w 0x113e1de83bf00ba 0xeb42cf82871769 0x1e943d087890fb6 0x29414e8c748fb7) (w 0x330a598c953092a 0x1f6c598841f00c2 0xefc227882b0122 0x1fda227c1af077a)) (q (w 0x2504227893909f6 0xefc1b786fb144a 0x1624290444f835e 0x212a227c44f12ba) (w 0x1c227852185fa 0x14942a5816502c2 0x2a044a289530ece 0x247c34a869b0642))) (q (q (w 0xae4190814d0296 0x255409f89050876 0x334a0b0c3bb19ba 0x25540b0816585ee) (w 0x12a42da416199ba 0xc864f881228573 0xeee276848709dd 0x10ee0d7836d1789)) (q (w 0x2514448895d0df6 0x15442b885850b06 0x25142e08034889f 0x13b427b84fb0da6) (w 0x233436a8525089e 0x32dc47482c905f6 0x2d448f869d09a2 0x3405c80b70176)))))) (q (q (q (q (q (w 0x13fc1dd403592a6 0x254c00680351096 0x1b4a01ac0b70176 0xd4227c6d508d6) (w 0x22442c486ec806b 0xd941b7836d12ba 0x1ae43098ab68b83 0x1f6e4a986d30c86)) (q (w 0x1fde0cf81a919f5 0x2e605c80bb0fb5 0x1b523edc0cb1519 0x33b444881390a9a) (w 0x170409889450fee 0x113e4a9844f001a 0x14942a48d0b10e1 0x2e422786d5127a))) (q (q (w 0x59448f80351282 0xbf41b1884a806b 0x24f41df86b111d2 0x12fc28285b68173) (w 0x6740cc882b1096 0x3fc2b48be30322 0x21c409c85491122 0x2e61b781310172)) (q (w 0x15d40068a6b0291 0x250427b84ed0ae2 0x2dc05d89530172 0x13bc243858e8173) (w 0x3cc42584ff09da 0x250440d874302f6 0x22442b18cd10dc6 0x1a3a227c94512ba)))) (q (q (q (w 0x20ac327861d096e 0x2334425829101b2 0xa1c47482fb05fa 0x1e241d583ad0662) (w 0x1614371800d1036 0x250437d89530aa2 0x1ac46638a0681b3 0x13ec49e884b1272)) (q (w 0x250406c84ed09fe 0x21c4674836f077a 0x1fdc37d844f0272 0xefc1b780b9128a) (w 0x257405b80bb0262 0x36619084dc8173 0x247a190c4f71485 0x1aec05c816582ca))) (q (q (w 0x334a01ac0350d7e 0x28e466a40b985fa 0x1bec1d5844f8f06 0xc842df894506de) (w 0x21c40a481a302ee 0x13b449e8d0d077a 0xc5c19380b70176 0x14c439f87be8643)) (q (w 0x343443880cb19aa 0x13dc4a2893d0fee 0xc9c09883bd0642 0xd6c1b188708263) (w 0xc861df86b111d2 0x4c60988941127a 0x4c448f834f19a5 0x58401a80b91096))))) (q (q (q (q (w 0x33744aa813f120a 0x4c62ff8cfc806b 0xeaa09fc1af123d 0xd465d41618fca) (w 0xd8e4a98a2e806b 0xc8e191831d0dd9 0x23322dfc2910759 0x33ca39fc131060a)) (q (w 0x1bd4525478392a6 0xdb438e89f88fcb 0x1fbc3d18b188e3b 0x28be17d8cd68fef) (w 0x1c8667e80610e41 0x1ae2521c6130d71 0x3ec26e4ab78c1a 0xdec5f044dd877e))) (q (q (w 0x2cc630e86b89633 0x70c2da4bb589ee 0x20ac4f684bf1122 0x95c3f88291165a) (w 0x17cc1df8cfd040a 0x184c4a64be39292 0x13ac02384ec998f 0x331e67e8cc699a3)) (q (w 0x1e6e210879b14f2 0x335e089840909e1 0x33a649e861d19d5 0x1dda676c2fb197d) (w 0xb341b6817b0e82 0x17fc6614cf381e6 0x33d627d86b89987 0x24e2661ccc31272)))) (q (q (q (w 0xbec27d88cd0e42 0xefc6698cc30d72 0x212a390c905077a 0x1c866748721114e) (w 0x171456b8a6b07c5 0x16e432188710436 0x1844a48a07170a 0x254c67688cd0c0a)) (q (w 0x24f42068003077a 0x13fc42584f7128a 0x229e35c84fb1272 0x13c424184c30015) (w 0x13ec21e87bd09de 0x32ea3dec03d008a 0x1ab449e48a7914e 0x2562661c5b91292))) (q (q (w 0x8cc35481dd168e 0x18421087a50eba 0x13fc49e884b19d6 0x7f41de83bf0d72) (w 0x1ef446689390bde 0x229c66185ef042a 0x33a4390894d081a 0x17c2390c03512a6)) (q (w 0x7f437287bd8cb2 0x229e2ad8aad06de 0xdbc37d86af19b1 0xbf418188e9123e) (w 0x2b2428486c71032 0x25041df85910ab6 0xb4c1b7891e9987 0x2cb435888e905ee)))))))) (q (q (q (q (q (q (q (w 0x212c07d8a1f0f96 0x24f466189450a0a 0xbdc09f4cc39282 0x1bec453413f999e) (w 0x1ac447482f7123e 0x251450f86c71032 0x141c280884b127a 0xefc6618619080a)) (q (w 0x170416948a79282 0xbdc28b891f0016 0xd6c35d8b4d0daa 0x3354354887112b2) (w 0x229c4ae83bd12a6 0x28e43e58b2d01f6 0x25041df8cb10f86 0x32cc10145c1927a))) (q (q (w 0x6ac448882b0cc6 0xbdc667891f0332 0x1cdc07d89530d6e 0x32c43e387a10f96) (w 0x2d362808939077e 0x25045a685c11289 0x148629088a712ba 0x334a2e0c66317dd)) (q (w 0x1c8401a8a430a42 0x4c46624521920a 0x287c3e387ed0d62 0x140449e884b1272) (w 0x171a453c9450a0a 0x33163698b4d8586 0x229c49e8b3119d5 0x17409348a7929a)))) (q (q (q (w 0x1c844538940999f 0x139a453c521120a 0xc0442588cd040a 0x2ab266cc3bf0606) (w 0x8140c74aad840a 0x23a417d88cd19d3 0x212c49e80fb0d62 0x25041df8c130a0e)) (q (w 0x14844a689050e42 0xc8c12e836299f7 0x22c0de80a1014e 0x2244425895d1056) (w 0x125424e804b0aa2 0x272c4088a1f1592 0x1e8c363841d0842 0xefc2ff81310fde))) (q (q (w 0xc144254363877a 0xaa43464811943e 0x125424e86591056 0xef41df841d0bb2) (w 0x6bc07d812699fb 0x3364182891f1096 0x33f43e587370836 0x1f1c3d087ed1982)) (q (w 0x28bc4ac441b9022 0x212a517c68f0c86 0xaa4415805d0e7e 0x332409f88e899b3) (w 0x2c180891f199a 0x17441584b70956 0x28bc39f884b01f6 0x252420d841f19b2))))) (q (q (q (q (w 0x1fb46608cfd0bee 0x1f1c59687370f42 0xd8c46688110f96 0x254c1df8cfb1272) (w 0x1c844a08035077a 0x229c290894d120a 0x4fe3518954806b 0xd601a8cdd12a9)) (q (w 0x33421b1c67d0771 0x664679441b8d26 0x19f65bf86d88a43 0x2922390c1a30755) (w 0x12b42d7473f8aea 0x12b41ed84369023 0x1e0e0058782914f 0x36c15984c50179))) (q (q (w 0x29d40054a2f820a 0x2c6784a75940a 0x31963218c6496ff 0x1e0e25389530f05) (w 0x1a2a5bfc95316fd 0x229c53a4cc984f2 0x229e03381090806 0x2dfa53ac5b90b91)) (q (w 0xea266cc56b0ae2 0x1b042914cf186de 0x2a8448345238ada 0x151465d490781fe) (w 0x18ac35c4aa18b5a 0x137668184dc99e7 0xaec1cf8cf3060d 0xf4a679ccdd12aa)))) (q (q (q (w 0xc044668be100b6 0xed450d43d381e6 0x3241e9837b12ba 0x73c415889110e2) (w 0x33cc48f81d5038a 0x212c2a285b70322 0x241466e89550172 0xf4c355895887a7)) (q (w 0x1dd43f68cc687a7 0xbec2f982cd119a 0x25042ba86b91122 0x331e2a8836f09ba) (w 0x2504448836d09b9 0x331c4ae85730af6 0x212c2a882f7123e 0xf4c4748aa10172))) (q (q (w 0xf4e66e8955120a 0x247c26ec0fb18ed 0x2a8618283011096 0x331e4ae89071121) (w 0x15441df856d0ade 0x15e42bb8cc699e7 0x15441df8cf316fe 0x24e2663ccd91282)) (q (w 0x18a430e8be300c2 0x2334425891f0d72 0x334c17d82fd05ee 0xf4c521894d198e) (w 0xf4e4828cdd12aa 0x1e0a5f1c4c319a1 0x1af41ce4cc78a7e 0xf4c35c8cc70f06)))))) (q (q (q (q (q (w 0x33744aa8cb912b2 0x2d6a1cec3d30966 0x1b4c127869104b2 0x1a3c13d8ac718ca) (w 0x32cc321861d0d0a 0x32ec356894912a6 0x1f1c3d086b111d2 0x250449e884b1962)) (q (w 0x25541ce84f70a0a 0xe7648283bf19ba 0x1b921e9c4c51481 0x2de467547839452) (w 0x1bec4fb49538d76 0x2572514c55b06de 0x287c1908a2912a6 0x304c283884b127a))) (q (q (w 0x25144828cb912b2 0x5946168941073a 0x12dc04080a882cb 0x16242c08b7f0643) (w 0xaa411f816d173e 0x174438882b1626 0x2fc06488910096 0x6bc66682cd024e)) (q (w 0xc04550891f12ba 0x139c16981fd06ca 0xd41df82fb11d2 0x1f2c39b8b2d01f6) (w 0x212c50f87c71982 0x25140b289390172 0x257201ac905073a 0x2eb435c86631986)))) (q (q (q (w 0x4c45f9894d1292 0x1fb46608035119a 0x134450f87c70f42 0x24e405c884b120a) (w 0xd61ce894502ca 0x16ea098c35b14b1 0x10fc1f1416d86b6 0x2de434886950b8a)) (q (w 0x1aa44ac864301d6 0xbdc48f86fb02da 0x21c435888e9045a 0xef401a893d140e) (w 0x1841ce8945120a 0x59449c80b91096 0x1aec1ad8b7882db 0xd411685bb059b))) (q (q (w 0x25141de8a0710e2 0x2e44258061073a 0x257465f81651272 0x1e6a01ac93d02da) (w 0xefc03080350be6 0x2e44258905077a 0x24f201ac1651272 0x4fc01a88cd19da)) (q (w 0x2e6251868c806b 0x4fe34784850d0d 0x162a01ac0351279 0x1a1a0b2c9511162) (w 0x19a4342416d8cda 0x10fe0d483aa873b 0x13c40338483086d 0x15742cd40678212))))) (q (q (q (q (w 0x162e26184ec89cf 0x2ca22ddc4470b1d 0x15cc374479b8cb2 0x20ae2bb8c228f8f) (w 0x24f401a82e9197d 0x224632385c690e3 0x212a458c39305c5 0xf92466c8711836)) (q (w 0x241621a801f08ce 0x2c003800d0f5d 0xe345e0491f92fe 0x93c58083451283) (w 0x30ea4a2c2a5053a 0x252627884ed081a 0x2b5c33382970d0d 0x1afc56f494d8db2))) (q (q (w 0xf8c23286d114b2 0x17142e382810052 0x16e459f86430bd6 0x254630986b90a02) (w 0x9844a9c02903e9 0x1a442e3895d8b8a 0x287e3218a590da2 0x289a252c4a5155d)) (q (w 0x6bc5544a418a5e 0x93c56b8c4e9543 0x2c00687fe9553 0x52a3ffc85d000e) (w 0x12b40054aaf863a 0xe445944adf8942 0x2dfe07d82d29627 0xc541274bc193c2)))) (q (q (q (w 0x2fce36a86d104ce 0x263260dc7010b35 0x156c26b498d8986 0x30ee35688b49847) (w 0x32ce3bb86c709ad 0x32ee4fc8cb981fe 0x230e46186a91169 0x31c23e6c7cd0245)) (q (w 0x2302638c05b0522 0x32fe45a82eb0d46 0x2304660c6a31169 0x3d437c85e49987) (w 0x331e0ca83aa8bcb 0x2aea5b2c21916c9 0x2e12669c5510cb2 0x12f43464b858802))) (q (q (w 0x337625e868e99b3 0x2a62675c05b0251 0x19245234ced8ede 0x33ee17e8cc299e7) (w 0x2eca67ec6431939 0x23141b28d038ae6 0x342e0ed8a99195e 0x34363ba87ed0bb5)) (q (w 0x342c16a80fb116d 0x343e2a884d69a17 0x344666082f71181 0x17142a281f307c5) (w 0x16e452c86430b8e 0x17fc30288bd1176 0x17cc17d88a91166 0x17cc5478cc11182))))))) (q (q (q (q (q (q (w 0x2a3a689ccc11182 0x33044608d158be6 0x22f467e88ba9a2f 0x345c45985ff0c0a) (w 0xbec4548d130586 0x33f666088c10be6 0x219c45a81a31669 0x2a6446286bb1502)) (q (w 0x1d4c3ad89e10e6a 0x33f40ec81db0466 0x33ec42082fb1152 0x32fc4568d11115e) (w 0x22ca59accc11182 0x22a459a8061151e 0x230467d884105f6 0x18a44604b359982))) (q (q (w 0x342a59acb351982 0x184119875313c2 0x76c67e8b351166 0x22b467d884103b2) (w 0xbdc4574b35997e 0x2cd666088c1166a 0x230459a82fb1151 0x2c0c26b48c19982)) (q (w 0x219c16688c4966b 0x22e426b80cb0ab6 0x32fc45680fb1182 0x1cd43638123116a) (w 0x76c07d82d50eee 0x210417b88af035e 0x22e461d88bb05fa 0x330665f88ad1182)))) (q (q (q (w 0x33ee6608cf5116d 0x176c46283650f35 0x278453c8a99195e 0x17fc03082330ea6) (w 0x76c45e8cfb1166 0x22bc17e884103b2 0x22b417d88a905ee 0x1c1f141d9997e)) (q (w 0x3ac3328acf0b8a 0x4a406588670c86 0x16e445f87770e6a 0x22d446088b9175a) (w 0x2d6a45ec8b300c2 0x19c45d18caf83e2 0x22f454c88c50b0e 0x22cc03083fb110e))) (q (q (w 0x8b427d85b9175a 0x6bc45f81db116e 0xbf442082f7115e 0x230445c82fb1152) (w 0x76435c8cbf115a 0x291c3288ba29167 0x2314443835b0ce2 0x15442ad855d10ce)) (q (w 0x22d45d684d70196 0x1b1c0918c3b1176 0x3ec16a87770e6a 0x22bc0d781d91166) (w 0x76c17e82f71082 0x22e465f88ad117e 0x187411641d99182 0x76466082fd1082))))) (q (q (q (q (w 0x230445c82fb1152 0x198c59441d99986 0x21062dc8c0683b7 0xf8a433c613160d) (w 0x1a4c279488788ce 0x230a378c6f11153 0x156c57141d983b2 0x22be28386b8915b)) (q (w 0xf8a459c5251835 0x84463648b78c8a 0x22ee07484f29173 0x17b445ec489081d) (w 0x139e0cd84e6917f 0x295a05cc6690171 0x1ac445548c18a06 0x152436a41d983b2))) (q (q (w 0x7660ec88b49157 0x2e5a456c6fb1159 0x120c2db48b58cd6 0x1be41b983aa9187) (w 0x295e22a853c918b 0x2b8e2ad81af1835 0xf4a2e0c6130b81 0x121433b43d3820a)) (q (w 0xf8a603c6870d1e 0x17142a58c1b8052 0x1a3a61dc6d90b8e 0x19f265fc6490966) (w 0x12fc2da467d8a8a 0xd545354cc183a2 0x196414386869987 0x21c44254cfb875e)))) (q (q (q (w 0x1cfe27a873e9097 0xda1e9c4fd07a5 0xaac3cb40378bea 0x1be281806e8f2f) (w 0x5f2438c6171171 0x24391417d8332 0x229e27e88a68e47 0x31c204fc19f013d)) (q (w 0x185c4a648b98356 0x31c62fc8bbe929b 0x287a04fc6fb013d 0x1a44ab4a1f8c3a) (w 0x11a40b8406991be 0x2436e4cfd88ca 0x14b422046dd8006 0x31c5eb4d0b8a4e))) (q (q (w 0x15240984bd783b2 0x302e0068c0a8263 0x20be4178ac3109d 0x2b0e103804d0465) (w 0x192c688c2a50d1d 0x24dc633888e9a27 0x24c42a8855b0aba 0x346610282d49a2f)) (q (w 0x173449681ed1196 0xf244958643193e 0x1f2c59684cf0d5a 0x3ec26b87c31472) (w 0x20a23e1c9031092 0x19b40d6868d053a 0x192c251824f0246 0x1af435f86d90f62)))))) (q (q (q (q (w 0x21bc3b380eb06b6 0x24c43e185250a62 0x345c26b87cb0e6e 0x212407d85011252) (w 0x18a417589030a0e 0x346e49284fb124e 0x5d400281bb0299 0x53601181f902e6)) (q (w 0x24b43d886650055 0xb543b382050a86 0x5ce07586950d32 0x347635e85430ecd) (w 0xd6c4928a59169d 0xbac68b87c29a3f 0x24a4492852505fa 0x171a3e1cd1f0a92))) (q (q (w 0x190c690cb790d22 0xb1c3e1822d1a47 0xbec465835b017e 0x152449482fd1092) (w 0x13ec61d47c39a3e 0x190c5bc86b90d22 0x232c1ad8927045a 0x24a417e884905f6)) (q (w 0x1a12692cd1f0a92 0x30ec3368d278866 0x1a4412786b90b8a 0x190c6328b7903e2) (w 0x5cc1648b4f06b6 0x3ec26b87cb165a 0x24c43e18d251a2e 0x240c17d88cb06b6)))) (w 0x249417e884905d6 0x1ec468f85491252 0xb9cd1d01d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1703885830509216145507382959587332),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,657604719426961424),(13,515044718053547161499015979150),(15,8560262142083443769477),(16,66800826099900788803485832),(17,125355601207437),(21,9187550532977523703905),(26,1491011),(27,13208413748962577801223),(51,534855084371945943980223701127),(52,74960817064825511073480744),(55,1031448023216103557),(60,2150158270771006118234128973406212),(67,9335178504569244393604),(68,7674638256168252801039),(70,38884340957047103400135936313234882695),(78,227052842434582),(79,4685968444011913281567),(81,140203706269907),(92,1148545462221480112),(108,28412966809682178847457300),(115,6715317457704702353462),(117,139101979713693),(129,1744450650320982405170890815881220),(152,1139536614907093149),(159,129757943029936),(160,136904567357641),(166,310374907631947240924395466014091417723028),(173,240186059803931909357631078412),(176,38688024583653881769361430),(178,20251647521559262446026768),(181,139105000005852),(182,1062977069301235887),(185,76473745614114681471082560),(190,86441664383096057816621070),(199,391851654179504150),(224,626468390599044454747500437649),(236,35),(237,140204712976574),(243,10773348927599370608644),(244,6863004042621361627236),(251,1396220891536605206),(257,77077802704581565747552401),(262,10847144907794660253702),(265,15200693630821596889120),(273,574473698510493251341944684678),(275,15302574166),(278,8412530502476195242009),(288,2515281252579394438835855339831324),(299,31133566412661804285370376),(312,14093889002891697856559),(332,1053948428160475281),(336,119988322814686348131360772),(348,8302034751047723122833),(351,18740379517029239962648584),(358,1148557008569802909),(359,316932297389270077608584019990),(390,1004420922860011550),(393,1878035133500973082),(400,7563957791726800871560),(401,140202632241307),(415,106390195064580722116526109),(416,869298644079460476),(418,1053946228801650845),(421,1135012671898681500),(432,75264413966151874183225470),(433,8818611126460476784800),(443,14093889002891697938463),(446,1053948428495978655),(447,1148546560793501868),(450,66796287786463161051414536),(456,1148546560659218604),(461,1144019871287656606),(462,1148547662922514639),(477,972895731106570390),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(486,31434358953966020570939400),(487,102762421323924269040902169),(489,1040449724912705683),(490,12101960372664677203976),(491,1144034165945630846),(492,11953940565911115702276),(497,112163609419908),(498,125358017388676),(507,12027664488512367419398),(508,12027736546106405347334),(509,19647073881740212246355976),(519,963883583378350214),(520,1035941177416278150),(524,1337586683192983560),(525,1130525566757953671),(534,10330505466592283009046),(536,105565196558400),(541,2596462895357311828762590961721369),(543,96718788372538105765789725),(544,15053020595190753755202),(546,112709740839044),(549,113809252466820),(551,11843246591219194896409),(557,13023977846617617973310),(558,126034501605920164077404172),(574,257506036793998641153001570312),(575,886471458323293278057397870624),(589,106390194929469983576817681),(591,14942227534160608165904),(594,71939277553794800009076881),(608,11437553313091718209561),(612,119861130453138),(614,128655813984433),(622,11437553330685716389913),(627,106390194929469984247898137),(656,3468280650071825137689),(657,9408852908469007302810),(660,38690238350585758451236886),(683,106390194929469434357874719),(688,106390194929463386641268767),(709,999919528296767638),(713,11843386209406458495008),(733,9371954918370355814558),(735,96718788228421267012976657),(736,140204444541154),(753,1062976519612530855),(754,4686017978110256078873),(755,15301845076),(756,3210048754887929675807),(768,1026930674324283476),(799,1639378441399468076),(800,9408979016953410085045),(806,8781695134059420057773),(809,100067638419510),(810,7674624745369370738828),(811,3481897),(816,1648378493358686254),(827,1144045712428351662),(830,9335065929974206136480),(867,3514711),(878,995384038536683655),(888,77077802650529023699435670),(897,14351864145614343290884),(898,138550545711189),(899,1382790497486574173689316830798016512346079236),(900,10330415389651463372805),(901,89464348038150891455676424),(902,3449113),(903,14352044302795457003554),(904,14942159955973048942596),(905,15089733908562725355524),(906,7748447747163028619411),(907,1878051627853185044),(908,27808430103891370167156756),(909,1544791853705510950),(910,3468379737512246435871),(911,11843386209406324178976),(912,96718788228421268288020505),(913,8486475169636828758163),(914,3481873),(916,13208337187766832390185),(917,9297978721614351212598),(920,2629913),(922,3514649),(923,3547417),(925,3416349),(926,15089914065743839068194),(927,1013428127148531847),(928,3514655),(929,3547423),(932,70730204196258027646017668),(934,3350821),(935,3252519),(938,15827774833589406449732),(939,3449129),(940,125354795245596),(942,3547433),(943,1612345848116158543),(944,14610298719827390726178),(945,14794766178158820032578),(946,14905446625006743552034),(947,1139548159443640477),(949,11252811141231138619396),(950,2531609),(951,2548009),(953,2810167),(956,1135044007576961109),(957,14942340130748496445506),(958,7674638256168252850309),(959,756685010740740136),(961,316951037510550711912844738592),(964,3547457),(965,3187015),(966,3318085),(968,7674633752568625479820),(969,8052809884763821792955880461033497),(970,3318087),(971,1148524020469325969),(973,140204712640623),(974,125356540076086),(975,12214640694),(976,3481929),(977,3514697),(979,1026900988382969956),(980,8781695133509798650032),(981,14610298737421724516418),(982,900800198816596040),(983,80273342496852),(984,981897982156210240),(985,1134987379439861884),(986,262470492148165809933201719312),(987,1143994578694602878),(989,10367646665915360477216),(990,1044962120431878255),(992,2810153),(994,3449175),(995,1148555359906701527),(996,7379400237759766667285),(998,316932297389292586809755353108),(1001,963850593599782998),(1004,15302311990),(1005,26297272838392927807053849),(1006,3514721),(1007,819735405523927094),(1009,28412966809682178847457288),(1010,14093884498192558989367),(1011,125354526810136),(1013,3137895),(1014,3481959),(1019,108504818881517118028062745),(1020,130857454641328),(1021,1035908187637710950),(1023,981897982155882520),(1024,1008886589873487968),(1026,36573843402994766131363872),(1027,1121524412534521910),(1030,810728206269186100),(1031,1117012568181407864),(1032,68010268698602297154412704),(1033,316951037510537185169835950112),(1034,846779546430898324),(1041,756683907134595081),(1045,140204712927439),(1046,1396163717603188767),(1047,900803498021822473),(1056,8781695141208259223753),(1061,548888),(1062,188570405363734),(1075,136904701649111),(1080,127006881996969),(1091,130305551278212),(1096,1044961022799356068),(1097,711649014467035166),(1107,70730610069669692843434119),(1108,1130525566690705558),(1109,1139548159779242141),(1110,4685909891719199383590),(1111,136904768561305),(1112,9408663734191356371094),(1113,106393626131956834530500640),(1114,9408979019704940634301),(1115,1067479019191574660),(1116,38688024583643434395533329),(1117,999917328870719511),(1118,1076477972109123718),(1119,574474002033391393989526339718),(1120,1013430875927609497),(1121,8302039256846978113696),(1122,96718751587136349269131295),(1126,576527277656399913),(1127,210560637919254),(1141,626466878999079603339101806748),(1154,71637415128356456089854150),(1155,4685896380920652816415),(1167,119860593524820),(1168,13909421528067594485792),(1181,8302007721203017785480),(1183,15301812308),(1184,77078245219249011094184093),(1185,1867897),(1186,77077654891907955962388625),(1187,8486403092793753395252),(1188,8523395679932774531204),(1189,77078356052838589796892830),(1190,76473266007797407371567261),(1191,9371972920119111884869),(1192,76473745623143324424347846),(1193,887308094182588581),(1195,1116972980930379896),(1197,16913301625),(1198,584377824689863841435209760933),(1199,1013431976714764495),(1222,1148538315999994054),(1252,96718788228420168440864797),(1253,1540287703718486089),(1254,1540287703919812687),(1255,2892057),(1256,316941969976585239748640145416),(1257,38388006895662306659917849),(1258,108313439240333),(1259,12618009843414641926169),(1260,9408812373322977894598),(1261,3383639),(1262,2810185),(1263,31133308234815862091358230),(1264,3383607),(1265,2547993),(1266,154485544902678),(1267,2287643980713353723924),(1268,118854636663162253121731854344),(1269,7564052382712138514580),(1270,11437274089914821238809),(1271,10330568524683647590420),(1272,2810137),(1273,154487692648470),(1274,28412966823192977729568785),(1275,1544805049455853630),(1276,1396163717401862175),(1277,140204713017564),(1278,3383679),(1279,1540278906014588959),(1280,4722938491705206751254),(1281,4722938487855238275103),(1282,1013428127551529110),(1283,3579051193653321211912),(1284,65974992961560),(1285,8707854093673433104436),(1286,1067452076055625780),(1287,130300450209876),(1288,1139548160517480629),(1289,977365239832674376),(1290,977347095474798616),(1291,977365239832772680),(1292,977347096280104984),(1293,140204712886460),(1294,9150310206077084893214),(1295,9335174023513095176360),(1296,140204712960220),(1297,1148557007965921461),(1298,38690312137562603045568544),(1299,38690312196112147450396704),(1300,12655038445049581412407),(1301,99516070953000),(1302,14093884495993535733822),(1303,968373436022988947),(1304,977365238222061640),(1305,1148555358832697503),(1306,1148555358362935455),(1307,2941271),(1308,3416405),(1309,8596867351469420511256),(1310,1860056469454905366),(1311,11843386209406458396704),(1312,316951038064011582569494257696),(1313,16711999704),(1314,84120693014568),(1315,140204713017532),(1316,8191327264457543114887),(1317,14093889002891697987639),(1318,576530577130709023),(1319,2629943),(1320,8006697660043565269044),(1321,67101249760377172994998414),(1322,70126220951332925597876358),(1323,105181121517887267174752284),(1324,139103590645948),(1325,139104060145843),(1326,2150158270771006118241827568320546),(1327,1148549312323993772),(1328,77078356178963571706175664),(1329,968384434159108228),(1330,1139548159443738805),(1331,3416373),(1332,139102986543292),(1333,139101979771037),(1334,7969961829224622055559),(1335,9408852906269715611798),(1336,9297843613625530097688),(1337,725163659089313856),(1338,1044962122512498852),(1339,8302007728899599098006),(1340,3383655),(1341,1139541563179573456),(1342,9335065933273479381197),(1343,154487222747158),(1344,1139548159779184797),(1345,1144045712428294318),(1346,70730462455180858096132256),(1347,1139538263033618601),(1348,227055460081686),(1349,38689205319407381590048790),(1350,3210048751038095368212),(1351,136904768757961),(1352,11474451310337933672480),(1353,125357747929141),(1354,136894835228696),(1355,136892821962776),(1356,1396185707835744294),(1357,38690311993429820635922464),(1358,2596405940442917354560615908376584),(1359,5152286701149998147341654684778638),(1360,711652310518341665),(1361,1017933926403367090),(1362,8560262140434176311432),(1363,864776896871931929),(1364,76473266007791356970631325),(1365,13023977812529536008224),(1366,314467903397401868480129982505),(1367,981889732597473426),(1368,96718788507646093647151135),(1369,96718788507663686974177311),(1370,2596405950115504647231148992495624),(1371,136904701681880),(1372,2596405950115504647231149126713352),(1373,140204713033950),(1374,76473708657583836319948920),(1375,210560637919270),(1376,4722938491703528972326),(1377,89464348038143194538647559),(1378,15436906723),(1379,1139539361270243502),(1380,1540300898059345990),(1381,106390158035979087915786269),(1382,1044961022799618244),(1383,1139531116677685405),(1384,9335097462319832735940),(1385,96718788507646094117044256),(1386,9335097462319832735908),(1387,1139539361270186141),(1388,1589841045729558590),(1389,124258908332187),(1390,5152281742740121736583994464714894),(1391,8634089656273023344775),(1392,1126024165750956215),(1393,871548175516229443590220685337),(1394,1139534965237235890),(1395,12214837302),(1396,10200981528),(1397,316941969976585257893065359392),(1398,10201571352),(1399,17046683701),(1400,96718788228420167501348881),(1401,810733700538114069),(1402,3210048754887929675798),(1403,70126110225837986101665990),(1404,1860020734655774742),(1405,100067437764742),(1406,76171108339870595209101516),(1407,38385793097212930845515784),(1408,140204578291884),(1409,188569935462422),(1410,1337586683192967176),(1411,136904768757975),(1412,8523404687681248616600),(1413,89464347903039054343880729),(1414,6715317451105014849557),(1415,62870636662092569238446216),(1416,14647012050793696116740),(1417,9408979019155184738476),(1418,792353564789136515668166279200),(1419,869298093920936096),(1420,1396185707164459033),(1421,67102393593621030745907350),(1422,1950076232515354632),(1423,10330361346455935041553),(1424,1067452076055502900),(1425,1017933926738911410),(1426,8412616116498780954676),(1427,10330424401798990340103),(1428,140204713033918),(1429,11806713414681264373792),(1430,3547447),(1431,238048428613670),(1432,16711983320),(1433,8634116660276118233255),(1434,423386197419933718),(1435,2596405950115430860254854154289160),(1436,99135754459968184181399577),(1437,138553766936661),(1438,17613853160286055090968586459025743899),(1439,1121523316177813670),(1440,139653278580821),(1441,9335043392731864080532),(1442,139650057355349),(1443,1139538264443338916),(1444,71333560125763489279221905),(1445,1860056469454905382),(1446,8707908163813707849909),(1447,125357211164736),(1448,8302007728900404797638),(1449,1013430327178879174),(1450,9150553435095270719608),(1451,10367646683509560049696),(1452,316941969902744220258273493000),(1453,9335097462319832473764),(1454,11437260579115939127321),(1455,711616575517696023),(1456,1148555359033999519),(1457,8560302678878136598664),(1458,8781695141208258961583),(1459,9335065929974206242976),(1460,136904970149960),(1461,8302007728900270194847),(1462,1013428677844263072),(1463,8302021240249377882269),(1464,136904834711624),(1465,75564874335441879278280861),(1466,16912449657),(1467,2064505),(1468,139105000005820),(1469,140203706310846),(1470,140204511650014),(1471,1396163717401862169),(1472,1071982620496699568),(1473,9408852906269715513494),(1474,1040457422434017446),(1475,31133049917342388060471318),(1476,67102393539577835217404049),(1477,5030552625516973389041000359534712),(1478,1017928977191755954),(1479,13208332683068834390054),(1480,1148546563343655089),(1481,85772108734599),(1482,1044961022799618249),(1483,1139539361538744494),(1484,1071984270167023814),(1485,12654934852911363571720),(1486,13909421528067594387488),(1487,140202632265900),(1488,1130533264211607716),(1489,9408893441962145054879),(1490,9298185943824139460677),(1491,11437373174605322436639),(1492,38388006751549868504039456),(1493,71636529450430094686429320),(1494,1121527164602982497),(1495,27808430103891370167140360),(1496,3579051193653321211926),(1497,140204712902846),(1498,136904567431383),(1499,14093889002891899527230),(1500,6678428501746964791380),(1501,1130522268155822230),(1502,10330320812410021150725),(1503,13208364209916567019561),(1504,1860034479021023257),(1505,968373436358566035),(1506,38690312137563702892675104),(1507,1396198901773951014),(1508,38690312137562053155471392),(1509,1396149973036507155),(1510,9150589481488032718968),(1511,106390195064580722116960288),(1512,1148557007630352543),(1513,10330559504839942021139),(1514,139102986404027),(1515,14942159953224739758086),(1516,7969916788280344584325),(1517,9150553421901131186296),(1518,3088665),(1519,15302393920),(1520,1396149973036556313),(1521,999919528296767623),(1522,115758115495227372037423126),(1523,38690312124036959078678560),(1524,7969961827575153287318),(1525,1720445434922934319),(1526,614076294861681134167680811156),(1527,9408961004756541432034),(1528,1148557008100057247),(1529,9335178529861501706414),(1530,1139542110049312935),(1531,9298163434072474353694),(1532,980480551227314684194674253890),(1533,8191327264458147487945),(1534,9335043396581295685780),(1535,9335043399330074755220),(1536,1720445434923409502),(1537,154489974628456),(1538,8781713156154645151889),(1539,9372008966515296960686),(1540,115465402857555555510771744),(1541,8634058124478226407589),(1542,10330505466592283009044),(1543,89464347758918367367462917),(1544,8634103167071704154212),(1545,16711876809),(1546,15680200863405396246536),(1547,10367538570177045381128),(1548,257506036793989633953746812936),(1549,112163609419941),(1550,1148545463832068262),(1551,7932955736241568268447),(1552,1396146123605008409),(1553,1540300898059345942),(1554,140204712624301),(1555,140204712566957),(1556,7637744768021773295756),(1557,1040449725315408017),(1558,16711868617),(1559,9408839382824637423773),(1560,8191327264457543311495),(1561,76471568700152851159310493),(1562,122105418783587037975224354),(1563,1044962122311065775),(1564,981902380337037398),(1566,1265545583842869270),(1567,13023977846616543993911),(1568,9408979016955356176565),(1569,15975456864323064266784),(1570,16643981413),(1571,2031844),(1572,1445673074249859080),(1573,1076486768202145926),(1574,9335169515514481582200),(1575,1139540462862303419),(1576,129660762420795607546511374),(1577,227053312335894),(1578,1148546562739675308),(1579,10367538587771379154952),(1580,869299194304913553),(1581,1720506457886023774),(1582,66498484090639526938181777),(1583,76473192211813913278857404),(1584,1117012568382709880),(1585,1076488417469587590),(1586,139103590383803),(1587,9408979016955356160159),(1588,7674633752569565028492),(1589,140204511191199),(1590,1044962120431952038),(1591,138553766740053),(1592,13208364209366676987945),(1593,3088737),(1594,9335178529859219923118),(1595,1396185707835744278),(1596,1148554809681100897),(1597,14093884482797450018847),(1598,122408425186410819356295234),(1599,2941239),(1600,1148539962515619999),(1601,77077655076562139230757021),(1602,119688342092277903713206338),(1603,8302034751047723458720),(1604,8302007724501753921695),(1605,77078245421930237054738566),(1606,1035941177416278153),(1607,1044961021591658672),(1608,139102986404013),(1609,62870636653085369849487496),(1610,1044961022799421613),(1611,1139541009127735336),(1612,106390194929467234999345183),(1613,106390194929471084095348765),(1614,1062977070912282788),(1615,1121526065091354820),(1616,9187455948035270967336),(1617,130857722839121),(1618,227054990180374),(1619,626467785988668793329794203824),(1620,1616862643493912638),(1621,1013431976446206112),(1622,1013431976379097248),(1623,9335097462319832539309),(1624,1540278906014588953),(1625,170980367065110),(1626,1126026915805282482),(1627,548917),(1628,1400671166997651487),(1629,423386197889835039),(1630,1121527714492768390),(1631,1139538264174731440),(1632,1013431976445812881),(1633,139101979811997),(1634,76473782525639220854014133),(1635,96718788228421268288036893),(1636,1071986467646464175),(1637,10330415389651731947542),(1638,10330613566177009647636),(1639,10330505461644010897425),(1640,999917878962176135),(1641,140204711993439),(1642,12544222866020157857817),(1643,8191327264457945768071),(1644,1071984268153323665),(1645,140202632265903),(1646,1062977068898582673),(1647,1013431976714756297),(1648,1013431976714305681),(1649,1148557008301367453),(1650,8781695141208057831625),(1651,9408884439714182586569),(1652,3800421130838347161622),(1653,10330361346455935025169),(1654,1337638912679927846),(1655,140202833731774),(1656,96718788507646094452645936),(1657,140204712763580),(1658,136904768676041),(1659,140204712960188),(1660,1139540462862344349),(1661,792352960325866411037540450336),(1662,7564052382712339865754),(1663,140201625632927),(1664,1148557008569901229),(1665,1148557008301646014),(1666,140204712517791),(1667,29318849481637754872971284),(1668,1148557008301318303),(1669,123314344747336099095494722),(1670,1400679964231917606),(1671,188031454339094),(1672,1062977069368320145),(1673,1139538263033618577),(1674,136904298799209),(1675,76471642455554465012047936),(1676,1396172513025007638),(1677,626472923517465686845392683028),(1678,139102919237789),(1679,9335043398780318883904),(1680,9335115478367810846884),(1681,1139538264443027620),(1683,8781713156155719098565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754766,get4 s2754766 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754766 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c68b80fb13bd 0x1874314892d045a 0x212448181730c26 0xbec17e82eb1196) (w 0x5ce68f85491252 0x1b623e1c61d17bd 0x27c46584bdf88ce 0x3ec03083ed024a)) (q (w 0x12ee25d85b693e3 0x2eba581c0fb1605 0x149402583c90322 0x16b421e84350b6a) (w 0x154468b89290972 0x2c0c65884d707ce 0x8144f889231a36 0x232c0b9886f0196))) (q (q (w 0xbac48180fb05f6 0x2c0e42489250f86 0x2d3c65883e712a1 0x184092872d13b6) (w 0x1ae468d85091246 0x134407d8b03125a 0x249406589031262 0x232c424817310de)) (q (w 0x240e3e182eb05f6 0x173434882c316f1 0x18450383c90b8a 0x346c11689230c86) (w 0x249c58386b91252 0x32c17d88cb1206 0x5cc4378849124a 0x119460d41738f86)))) (q (q (q (w 0x5ca481c5c70f87 0x3bc26c417385fa 0x12e4286495187da 0x48a581c5b10b66) (w 0x5943b549f393e6 0xb420b2c1d90526 0xfb42ec476b861e 0x30ee07d81248bb3)) (q (w 0x1b62608c9a71821 0x304268bc64b06b2 0x2e7a68dc53f0a8a 0x2aec335826717e6) (w 0x1b443248c110ada 0x269c4158d1b1436 0x3bc26b4d1b8d76 0x34961f684d89a3f))) (q (q (w 0xb52694c9dd1961 0x13ca695cb8f18fe 0x1c9c06b4d2d8986 0x79a06bc1d90e06) (w 0x1a844dc472784a6 0x340074d2f934e 0x34c641b800b000e 0x35a461c8c30b61)) (q (w 0x34ce07d80fd0202 0x34d625985470b65 0x13c269bc38716c1 0x2d4a01fc03b007e) (w 0x3fc16b4d398802 0x70c0c34d3b86f6 0x1e663cc83f89a7b 0x34fe07a8199024d))))) (q (q (q (q (w 0x35062ce84550b35 0x1c0a59ec1d91679 0x764389470383b2 0x2c460ec8b108e27) (w 0x1d92388c1d90e21 0x76439e476583b2 0x1d860ec87608e7b 0x40a387c1d90e1d)) (q (w 0x76452e410383b2 0x30d60ec8c3494bb 0x1e4a120c1d90481 0x764383479383b2) (w 0x60ec80008e0f 0x16320ecc1d90541 0x125434742a18a26 0x13fc4284d43850e))) (q (q (w 0xdcc63d4d4592ea 0x1c443a8820c98f7 0x351e3b187ce8ea3 0x183c4204a5794ae) (w 0x352638887649083 0x31ec621cc431035 0x31ee0cf86fb06e6 0x27ca6a5c55b0dc9)) (q (w 0x353e0658d4d81f6 0x34003800b1001 0x12bc34248019336 0x1c4c2204d518c92) (w 0xebc1b38c349aa7 0x12343ff4d558756 0x11ac62a8b290a26 0x19041a78a471446)))) (q (q (q (w 0x13b26abcc2710ba 0x2f7a6acc4c5021e 0x1af42a64bdf88ca 0x1ad26adc6d30db2) (w 0x22d45944d5d8e02 0x3440648874916b 0x74c27c85b69abf 0x9a413381749ac3)) (q (w 0x252420884f09ac7 0x99c12f83b89acb 0x66407a89f284bf 0x90c124835e9acf) (w 0x35e05680d69ad3 0x272213ac2750cc1 0xf2c6a94661949e 0x18dc31e86d29393))) (q (q (w 0x171460d85c6949f 0x18ec31b84491ad7 0x35b635189b88893 0x25fa6b7c60b0bd9) (w 0x2cbc4054d718d46 0x25fa6bac6b51ae7 0x8146954d778d5a 0x35e6354897e9a57)) (q (w 0x1dbe168876f0469 0x30426bdc20505a1 0x8145ae4d7d8d5e 0x171c17b895296bb) (w 0x18dc123861d0b8a 0x284447d4d7f8c76 0x18f434f86a5137a 0x28466bf89b90c6e)))))) (q (q (q (q (q (w 0x133a6bfc0d10249 0x1cdc0924d818792 0x284650889a69b07 0x23ea6c2c2050469) (w 0x28dc4e54d878d5e 0x26f41a08a4e946f 0x28446c38d790496 0x7542db4341854e)) (q (w 0x293e1f385f09423 0x1e626bcc0fb0139 0x9c1f147998e26 0x171c4a985c49b13) (w 0x36362a686d69b17 0xac4cd84bf0d09 0x363e31d86370c72 0x3646023804315b9))) (q (q (w 0x363c6c9cd711371 0x92c1a08247055a 0xeb40cf88a09b1f 0x156c51484da9b2b) (w 0x1e044fe8a2c9b2f 0x1be46784a2d875a 0x184c3058d2e99e3 0x2e746ae4d8f9b1e)) (q (w 0x2d2e5a58780973b 0x20de0d882a9106d 0x92c4d381e90b8d 0x23ec31d8637049a) (w 0x363c0f4c6a50d42 0x200c4ed8cb09abb 0x363c30b8d5c9b33 0x186c11d85ec9abb)))) (q (q (q (w 0x18ec31c8d5d1372 0x20dc1d6423b9b1e 0x18e431e87c68c77 0xca4197873c8f8f) (w 0x357635888fa906f 0x35726c7c9db1395 0x7a44dc897f05f6 0x357635789a683d3)) (q (w 0x366e0d780611539 0x202c59682051531 0xcb419b8a5c9b3b 0xd9407482e29b3f) (w 0xd941c98d949b43 0x36561a08931050e 0x368e48b836505a1 0x36961fa810109b1))) (q (q (w 0xe5c2c389cb131d 0x15441a0824d0496 0x369e4ed823b135e 0x25fc22486ad134d) (w 0x7a41568685097a 0x18dc1258639048e 0xbf447d41e98682 0x8143a9823103c6)) (q (w 0xa1c17889171b4e 0x1bac2f9823b135e 0x1ba40f4861d134e 0x23ea123c6390c7a) (w 0x1d5c11b81e305d6 0xa1c3c087851b4e 0x26f2156c061134e 0xeb419386ff148e))))) (q (q (q (q (w 0x18dc0d782ad074e 0xd941a08931050e 0xab4123885c855b 0x18f430e86eb0dd2) (w 0x91e0f485f30c72 0x365448b82051b45 0x2cb43c4823b135e 0x24c438086b51016)) (q (w 0x18f437542ad8682 0x6bc1d644498c72 0x26e41568448937b 0x91e0f485f3048e) (w 0x25b45b4861f1a5d 0x18ea123c1e9048e 0x202c3c4844906ca 0x24c414387010d6a))) (q (q (w 0x91c46e85f30682 0x18ac4dc42ad83d2 0x7a412388dd055a 0xab61c98b60848f) (w 0x11260cc80f50fc5 0xfb4178885d00c2 0xe5c31588dd16d2 0x1ba42a8857b1142)) (q (w 0x263c6b889b90dd6 0x18f4123899b0f8e 0x24c4126824b0c72 0x7a411d89af0682) (w 0x269c1758d86848f 0x2172125c1e90c3a 0x23ec030824d85fa 0x26bc14386af04ae)))) (q (q (q (w 0x92c48b463b8476 0x18744d388dd0c76 0x26bc0f48b6907da 0x93447d463b8476) (w 0x8141b786af1b36 0x26bc143824b122e 0x2da446e85f30476 0x1bec0f4861d134e)) (q (w 0x91c4e083411262 0x269c17e8d868497 0x3572126c1e90c3a 0x29da31ec1e90c3a) (w 0x2d7416b88a101d2 0x8d41f3875313c2 0x245c102836f04ae 0x18431e88fb05d6))) (q (q (w 0x266c27b824d10ba 0x269c31d898f0496 0xa1c46e861d16d2 0x8ec4d783411262) (w 0x91c4e081e90be6 0x35ca0f4c1e90c56 0x18411b423b840a 0x13bc646812e848f)) (q (w 0x7a60f48d928497 0x1042126cd9d0d69 0x2a445bf43418092 0x18dc31c86868c77) (w 0x233c37241e983d2 0x18de2ad80fb06de 0x2b0231cc9db1a49 0x18dc2ad8d970bae))))))) (q (q (q (q (q (q (w 0x269a31bc0fb06de 0x7a60f4861d1aee 0x1c422c9c593075d 0x31241d7463d964e) (w 0x3ec46787e48f8f 0x10c20847e586de 0x2286076812290bb 0x1b7e2af865b0dbd)) (q (w 0x35b246ec7111869 0x11642cf41e983d2 0x1b4247dc499084a 0xda437049178a4a) (w 0x25b603084249263 0x263e07780f90e25 0xb524cdc52d0b3d 0x1d924d3c0fb005e))) (q (q (w 0x33e24d7c37106d2 0x940ba49b98a92 0x24ee039893a9383 0x126a23cc47914b9) (w 0x248435a449b8a66 0x29de0d885be9243 0x2fc20f4c1e912fd 0x54c1d4497f8af6)) (q (w 0x10413f822082a7 0x6ec4588393031a 0x26cc67189b49523 0x2192593c99910fa) (w 0x2da643688851162 0x2a425a1c5491685 0x1f3c29d4a918af6 0x37405e453b8ec6)))) (q (q (q (w 0x1f3e10c8c6c8ec7 0x31b62a085470f61 0x32360e785491605 0x338e0dc81cf1135) (w 0x1c9e11987270469 0x203267cc5d705ad 0xd445cf4d2f801a 0x33844124351985e)) (q (w 0x1c0058d2e985f 0x190c30f868e9a5f 0x240451088f49abb 0x79c1184d6d91fe) (w 0xf441f48d5283cf 0x28843b3887a9aa7 0x355c43147678d76 0x17ba6abc84510c2))) (q (q (w 0x4c6074d71843a 0x12e430f8434981f 0x19442e54d778a06 0xc3e18786e29b0f) (w 0x364e30586631731 0x2c4a0e4c1c91181 0x7a41c848c183d2 0x265c2a4887a8723)) (q (w 0x25942a488729627 0x190c30f85cc9b2b 0x19d633a8aba9b47 0x76a0a8c151074d) (w 0x369e47b888b070e 0x354a6d4c0410441 0x297a6a9c3cb07de 0x9845cf8abb062a))))) (q (q (q (q (w 0x7a435d8b791b46 0x7262a481c894bf 0xcee0ef833b0579 0x35be2dc86631add) (w 0x34ba6d5c2050bbd 0x35b429f85451056 0x34be0f488f31202 0x2aea6b6c6910b89)) (q (w 0x182c2e24dad8ce2 0x36c607e82d29b5f 0x23d44808d6f11ed 0x8146b789b29b67) (w 0x5541d54db583fa 0x369c473415582b2 0x369e2dc8dae82b3 0x36be47a88f7141a))) (q (q (w 0x93a1bfc1e906fd 0x7a4046424f83d2 0x2a160f48a84811b 0x2b5a1bec1e906f9) (w 0x7a41a24ad783d2 0x2bf60f48afc868b 0x2b1a5cbc1e9172d 0x7a45d14ac783d2)) (q (w 0x1e0f480069747 0x2a14cc1e90531 0x7a4006400b83d2 0x7060f481c0801b) (w 0x319a620c1e91881 0x7a462f4c6783d2 0x31d60f48c7498bf 0x320a62ac1e918a9)))) (q (q (q (w 0x7a42664c8383d2 0x80e0f48202899b 0x2e42320c1e90c81 0x7a43a44b9183d2) (w 0x229e0f488a68e93 0x25325f9c1e917e5 0x7a44a2494d83d2 0x2b7e0f48ade928b)) (q (w 0x302a554c1e91551 0x7a45994c0b83d2 0x7a60f488b49667 0x1d9245ac0071019) (w 0x343ef4db786d6 0x70c67047df800e 0x36ee00687b29b73 0x1c006800b0ff5))) (q (q (w 0x11ec23b841c8ff7 0x1cc3168b6288ef 0x3400588b480e7 0x22d61c88b9e88f7) (w 0x1dfe003800d0efd 0x336a5b1cc6b1745 0x36f65638cdb872a 0x252a6dfc395049d)) (q (w 0x3444234dc18562 0x3444454dc391ca 0x2c6dd4dc5907e 0xcbc3b24dbb800e) (w 0xce44344dc78652 0x215406888f29b93 0x24ee281893a9b97 0x207a6e6c66b158d)))))) (q (q (q (q (q (w 0x190c2e6481f8356 0x140c0394dcf8c42 0x20f406a884480e7 0x34442b40d595e6) (w 0x19643774dd191ea 0x37566de8a1a9ba7 0x93a6ebcad71435 0x223a6ecc297053e)) (q (w 0x93a6edc1bb039e 0x21226eec38f0712 0x12342c64d579aae 0x2b1a6efcbb31652) (w 0x3544369868f04f6 0x1ec26f0c649095e 0x1a2a6f1c5810b12 0xd1c5638dd90cd6))) (q (q (w 0x192436886d308c2 0x98436c4de58d76 0x2c3658688469bcf 0x319a6f4cac70da9) (w 0x18b43464deb8af6 0x15ec6ea4ded8972 0x1dfe005877e9bab 0x11023efc00b0fbd)) (q (w 0x2f3c6a0898f08ea 0x156c08e80cf0b3a 0xd940c6411d877e 0x37c635f824e9bdf) (w 0x23d450686210d0d 0x27261e889c89be7 0x37d606280cf0e25 0x11ea53ac1ed14e9)))) (q (q (q (w 0x16ca6fbc56f0af2 0x2c6c1274df9894e 0x190c6b64b1b9bba 0x37ee0b586211adb) (w 0x255a6fec4cd0771 0x17ba6ffc1110216 0x217a45fc61b117e 0x218a700c8810196)) (q (w 0x2152701c8850196 0x1352702c8790196 0x1b1c3ee84d7023a 0x2194065883e823b) (w 0x38260f58b5a9c0f 0x1a8c17782e711f9 0x383633385ec9c17 0x2502707c541101d))) (q (q (w 0x32c24a0c24f1602 0x12fc2db4b018e36 0x1af42bc8abc9c23 0x384e2bc880e957b) (w 0xd6c5408abd1605 0x37e255ec1bb1386 0x118c2d94b038af2 0x385e336868a9c2b)) (q (w 0x203a70cc5491579 0x28a426b4e1b8b02 0x18842e34a298ab6 0x19441274e1d8c86) (w 0x388613c818c9c3f 0x1c4a711c46507c5 0x27364e684411b4a 0xb4a6c1cd830f95))))) (q (q (q (q (w 0x9c4434da586ca 0x2bd2443c5c90b8e 0x246a712c3f50416 0x1aa44cf4e278d52) (w 0x38ae0cd8a8a9c53 0x265a716c0fb1451 0x1aa44e34e2f8d5a 0x15042a3800c9c63)) (q (w 0x27245968bca9c67 0x3ec6928e250f96 0x28ce519888a9c4b 0x23fa715c55d1c55) (w 0x1ab447a4e358d52 0x3ec51488e69c6f 0x19b46f64e3991ca 0x19246ec824f101e))) (q (q (w 0x1b5436c86bf0d7a 0x2a1e31684b9150e 0xbec6f6c6ad1351 0x34a423b4e3b8d46) (w 0x1eec093447787d2 0x2fc5a18e008f77 0xf8a5a1c1ed0d46 0x12d41ad88871382)) (q (w 0x220430885b914ea 0x68c4d888390b5e 0x27bc692805d0322 0x1ddc39a86c7024a) (w 0x217c07d855105a6 0x14344ce89c303da 0x16be29284d10826 0x68c50d835b1101)))) (q (q (q (w 0x16bc5008d4d138a 0x217c07d85251686 0x16be351899d1386 0x105609284151961) (w 0x28e439a86c7099e 0x2d0c16987710eee 0x270c42f80fb0b5e 0x2d822d7c6a3133a)) (q (w 0x271445189c18d76 0x29d61b2836f06da 0x1a8c4ce89c30b5e 0x5d414a89d48b5f) (w 0x1a40dd820f047e 0x93c1ef88a312ae 0x27145ad85c91406 0x286c34c82b10566))) (q (q (w 0x38041ad85490592 0x189c0f68225017e 0x22040d189e680d3 0x217c07d80690262) (w 0x16bc4b7899d1386 0x270c4ce8a750d46 0xb3470040698d46 0x217c07d8a29138a)) (q (w 0x270c03480fb1a0e 0x1d9a107c6a310be 0x8fe2de85250a62 0x8fc54585511765) (w 0x6bc4e2820f06ca 0x1aa44e180691452 0x246442f80fb1c76 0x382c17982fb1266)))))))) (q (q (q (q (q (q (q (w 0x1a611286a3148a 0x644107c1ab185d 0xa5662b8126847f 0x38da2d7c1cd19c1) (w 0x174617462780d2 0x222c0dd820f052a 0xc0447380fb1406 0x291442280d511fa)) (q (w 0x2b5a107c2250d46 0x286c5d98abb0506 0x14ec22a820f1202 0x23cc2a8851108ee) (w 0x239435488ff0a4a 0x32c06a8e0b006a 0x1a8c5228069108a 0x222a23bc4cb044a))) (q (q (w 0x286c56b882d1a12 0x28043e58901165a 0x3ec06a847709ae 0x1aa447f852511e6) (w 0x211447e830111ce 0x382c47286a3148a 0x8fa23bc069044a 0x23cc52288450a4a)) (q (w 0x3ec4f385510d46 0x132e3518a45108a 0x2ecc55d828317e5 0x15ec6848ba28a23) (w 0x2404505888b0ca2 0x11dc2658a011ace 0x1aa447f852501f6 0x211418088e70c4e)))) (q (q (q (w 0x89470588e5148a 0x1a8c03488fd11e6 0x132e54788ec88ef 0x23cc313862508ee) (w 0x11de351806911fa 0xdb448089c11115 0x23fc23b836506de 0x239c70588e50d52)) (q (w 0x1a447e88f30602 0x7bc1f144778d46 0x1a442e285c708be 0x2e6a29dc6250da2) (w 0x354c4e48cb1009e 0x6ec2d98495041e 0xd406a80c50a92 0x280c44585650ace))) (q (q (w 0x211407d8a010aa2 0x8945228e0b11ca 0x1a447986a911fe 0x8fc38c420f8d46) (w 0x1d9e07d8a010aa2 0xd41e48e251b5d 0x15942b386270b7a 0x239442280fb1402)) (q (w 0x8943518a451c16 0x21aa4eac0690d52 0x1c643b381a30a92 0x1aa447f820f13aa) (w 0x894522884501f6 0xc044738e0b11ca 0x1a447986a311fa 0x2cfc4a3420f88ee))))) (q (q (q (q (w 0xb5c65881fd07ce 0x1efc3dc8b2d13b6 0x34946d9471981f6 0xafc39681fd13b6) (w 0x2094445805d1a7e 0x3ec0c881cd0376 0x12c04488248ecf 0x34fc4fa817d050e)) (q (w 0x1cb40cc8743075a 0x2f0444587cb0f02 0x15442bd85a509ae 0xa0c6eb408981f6) (w 0x23fc5d98abb0a92 0x3543b380890d52 0x239c1128a45108a 0x240435c85bd0602))) (q (q (w 0x22635188fd0c4a 0x1ddc39a86c70829 0x1c6404484cf05a6 0x3ec47e8413041e) (w 0x8943518a45108a 0x1a44798e0b11ca 0x23cc26584770c4e 0x1a447e86270c4a)) (q (w 0x1aec71a40898d46 0xdb4480888b16c2 0x23cc044836506de 0xc044738e0b11ca) (w 0x22603486a311fa 0x32c44e680390ea1 0x1e044f089db05ae 0xeac13680c5019e)))) (q (q (q (w 0x1b541938ad70f9a 0x149c47f886b0d76 0x149429785310a5a 0x28a448081af006a) (w 0x23f418088e70112 0x1a8c522884501f6 0x1a470588e5044a 0x5f66408ba28073)) (q (w 0xe5406a8ad71849 0x2ecc1ca8ba31a0e 0x222c2a886a911fe 0x6bc01c8e2b1516) (w 0x239c0448a291202 0x291442280fb0602 0x23f470588e5044a 0x2b5a01cc0690d46))) (q (q (w 0x21ac35d86d51a0a 0x1494297853111fe 0x15445d98e34841f 0xdb4445820f1516) (w 0x6bc480803906ca 0x3ec47380891452 0x23f447288450602 0x1a8c7058a4500d2)) (q (w 0x5ac6f64039844a 0x1a8c173891880d3 0x18e4396408985f6 0xd6c2a48a86841f) (w 0x19bc55d44159386 0x16e4308888688ef 0x132e4b783ed1362 0x2e02293c5471c1d)))))) (q (q (q (q (q (w 0x1732313c66b052e 0x20e231cc64507b6 0x6440e6856913ea 0x203c55e88c31146) (w 0xd6c68e854914d6 0x14344b789c310be 0x16e470e471989a2 0xfb40f689b10e87)) (q (w 0x1ab40d18a8d1352 0x267438c88811c02 0x25bc4e1885f01f6 0xb24158824e8e33) (w 0x16e43088ac716b6 0x7b44d884cb1b5a 0x2a344d4855107da 0x380435681a31a9a))) (q (q (w 0x271435d8a811102 0x217c4ce896f0e32 0x27944f744cb9386 0x38043b3c1a30e33) (w 0x26741b784151102 0x1056265885f01f6 0x189c3e6cac716f1 0x189e35689a90d76)) (q (w 0x270c2658415138a 0x291417989330d52 0x1a8c0448225133a 0x27362a88b7c8997) (w 0x2ec24eac5891c35 0xb346e788810792 0x217c07d8ded03da 0x270c37d89c505f2)))) (q (q (q (w 0xe404484cb0d52 0x144c2a640898d46 0x22417989328997 0x3872044c2fb0d46) (w 0x1aa44b849f583da 0x15442ae8a329407 0x29d60448e349467 0x3832543c5b90b81)) (q (w 0x1a4435f824f1666 0x2cce4268d24957b 0x8f40f78cbf07c5 0x23dc6d785b91c3a) (w 0x23b471b85bd1666 0x211407d862b0d92 0x23941b78225148a 0x2a3c35188fd05de))) (q (q (w 0x29d435188fd0c56 0x16f471b41ef8112 0x1b242c881ef1a5e 0x37ca0f7c08914ea) (w 0xd2456b8dd90cd6 0x154452f4b438d92 0x21ac5d88d4f0792 0x38dc2de8b791686)) (q (w 0x240435d86b90a12 0x7bc47986fb035e 0x1344522884501f6 0x23943158039044a) (w 0x1a8c47e8a7505de 0xc0447340398112 0x22447e803903df 0x151423d40398d46))))) (q (q (q (q (w 0x1ac401c40898a7e 0x2d0e35489c294eb 0x27225c0c13912ad 0x32a42ed45678ace) (w 0x30be0fe82d49737 0x157462bc36d1975 0x24ec54280729903 0x129c40740738972)) (q (w 0x2a16259880e9277 0xeaa654c38f05c5 0x14046554c499892 0x32ee0cc81229957) (w 0x20b2670cb1d0f7d 0x359a4ffc9ff0ee6 0x14e441e4d078aba 0x1ef61f387bc9a13))) (q (q (w 0x135a694ccb31059 0x10f44b7484d909a 0x12c1f38495082e 0x1f5c0948ac90b3a) (w 0x1ee451c873713b6 0x13442c8850b0f7e 0x15144074db38236 0x14fc4074dcf8a7e)) (q (w 0x28645b385b11912 0xdac6a44dd792de 0x28645b34d4986ce 0x203a6f9c99d12de) (w 0x93a705cc890ade 0x386e36c8e0f8c96 0x2ca26dbc3671b6d 0x375a712c671072a)))) (q (q (q (w 0x375e4ce885f037e 0x38760b586911c39 0x28646eb8df31c15 0x267442f81bf12de) (w 0x37ce3288a469baf 0xd2456b8dd902d9 0x31946ec813e8693 0x4fe31086430692)) (q (w 0x93a1a4c5691acd 0x1a6415a8e0b9c1a 0x302a715cddd05c6 0x37ec35e84a70966) (w 0x38760b58e1d11d6 0x38d64388ad718bd 0x32ea71dc3050a11 0x16243ef4cbb81ea))) (q (q (w 0x316c0154e3d8b02 0x38fe1aa88aa98b7 0x63a720c5091485 0x17b42f581fd07ce) (w 0x93c33987fe831f 0x121c24085b29c87 0x22be30c88ae890f 0x19cc246849115b9)) (q (w 0x184c30e89a29c8b 0x242431189109c8f 0x392e680837e9c93 0x2e5c1bf86710dd5) (w 0x1aec1a9835510fa 0x1bac2468bb29c9b 0xbdc4224e4f8d76 0x2832728c6b10606))))))) (q (q (q (q (q (q (w 0x28dc6d54e538b7a 0x1bac5d986590aa2 0x239a51bc3ed0d76 0x1ac47288e5582e6) (w 0x22f645e8a549ca3 0x2f8258fc1ad163d 0x7041dc888b06ca 0x12f43468667172e)) (q (w 0x1cdc58f88250556 0x3ec26b87cb165a 0x2f8630c855b11ca 0x395e07a819b13e5) (w 0x10cc4a982a30d1d 0x190c2dc85c50b8e 0x1ac45f04e598c32 0x1ac44634e5b9ca2))) (q (q (w 0xbb453a8e5b1cbb 0x2c7c4124e5b85ee 0x21ac3e581cb0e6e 0x239407d8d4f09ae) (w 0x396c35881cb8322 0x29d417b82ed1cba 0x1344720855b1ca2 0x39062c88e510236)) (q (w 0x142272dc1ad19d5 0x396a66ec6b919ba 0x81459a49cf939e 0x23944638e5f81f6) (w 0xbb42ad82f711ee 0x394453a8e410d62 0x171c2a28c1a9c83 0x39863218a1f193e)))) (q (q (q (w 0x360c26b4e638b72 0xf9c0fe8b3e9ccb 0x39a630c8a8e9ccf 0x3492735c5011825) (w 0x14fc3bf4d839b06 0x3d42b48e649cdb 0x27261de89c89cdf 0x39ac738c2f711e5)) (q (w 0x2c5c7064e738d62 0x1afc6b1824f162f 0x15240e789b90d22 0x1adc57983551156) (w 0x1ade52180bf05ee 0x1140208def05ad 0xf9c59f8a5503fa 0x7144f089db09b2))) (q (q (w 0x49444585510e5a 0x18342dc8e6f1cca 0x23b447a80fb00c2 0x1adc35682f711ca) (w 0x2bcc50689b88d6f 0x358e35682f70d92 0x23dc47289f111d9 0x39c435b8d6305ee)) (q (w 0x231a6b1c6b11ce6 0xbb43588d6305ee 0x358e7288a751c82 0x37dc64480890b61) (w 0xdec4264def96ce 0x157472b4df78ad2 0x395e17b89009c83 0x12545d54e718d76))))) (q (q (q (q (w 0x16641d8837f0096 0x5dc0cd8ddf024e 0x1f5458f882502b2 0x150c3e589db0e6e) (w 0x28cc57981cb09ae 0x164426882f71202 0x149436980fb0596 0x5662e78e710daa)) (q (w 0x2eae1aa834f15e5 0x1ac4739c2f71c6d 0x150c727847a9ceb 0xbdc4808af306fe) (w 0x1b54369846b0ca2 0x11ea5d5cbab1ce2 0xdfc5d98e4f0a26 0x24046798a1b1a02))) (q (q (w 0x28cc6a64e7785ee 0x21ac4808e71034a 0x2eac73b8355069e 0x1ac46b18e511cea) (w 0xbdc17688e49757 0x2eae3588bab1ce3 0x64c73cc5511a9d 0xdfc445886b1766)) (q (w 0x1aec4798d371c7e 0x395c68082f71a6f 0x2eac6b18e511ce6 0x2eae3588e710d62) (w 0x2a3a6b1c61d0b99 0x37cc5d14e518c46 0x37ce5d98395158e 0x2eac72bc6b11ca9)))) (q (q (q (w 0x1ac417b88f89757 0x26925d5cbab125e 0x19942f849a58d5a 0xf41f284389cf7) (w 0x23da73fc0031cfb 0x156c0e585f917c2 0x1ae472c85088397 0xc0c180859109a2)) (q (w 0x7046e24be185ee 0x2f8447b82050982 0x20945968af306aa 0x135c3e58737163e) (w 0x23d473880fb0ab6 0x211418088c70396 0x164426886b90a12 0x17cc17b82ed0606))) (q (q (w 0x39941158b348383 0x231c73880fb0382 0xbdc2ad86b1108a 0x7065d583030602) (w 0x72e36486b11aad 0x562115c64b06fd 0xc0446380cb1c9a 0xbdc47b8e711202)) (q (w 0x393473b8e7282b3 0x39c40ac8d4d034a 0xbdc48086bb1466 0x28341558cdc82b3) (w 0x2c7c41281590bf2 0x28cc26b87cb0e6e 0x240473886bb01f6 0x7040e586b1118e)))))) (q (q (q (q (q (w 0x134417b83010606 0x16445d585f30d92 0x2dcc12741599cae 0x72e32583908383) (w 0x215a218c2fb0861 0x216420986051cc6 0x1acc50c88551412 0x140448444c18be6)) (q (w 0x140435b4a09921e 0x1ac447988c711ee 0xc0417b86b90982 0x17cc0ac82ed0606) (w 0x140446846b79756 0x28ce2fc85f711ae 0x1ac4479850111d9 0x1ae435b8e5d0bfe))) (q (q (w 0x17cc0ac830105ee 0x16f473a46b79756 0x23d46808d3697c3 0x2f8435889011ce2) (w 0xc0417b86b90982 0x2eac2f981590606 0x1ac469744c18d6e 0xc0435b84c11466)) (q (w 0x56435c86c905ee 0x2d3a260cbab0be6 0x5cc73046b78b7a 0x28ce2dc85f3044a) (w 0x28cc218c4311195 0x24a428086b71256 0x2eac0ac85f30d72 0x17fc21846b78982)))) (q (q (q (w 0x140449186b7125a 0x56435c84c11252 0x254a0accbab0be6 0x17142e38353069e) (w 0x130635888f48863 0x1a32115c22b148d 0x1ac447e46b78cca 0x2d3e33286849467)) (q (w 0x11ac5d5c513101d 0x19c45cb8a471436 0xdfc5d98b291c9e 0x330c6b54be19a02) (w 0x34062dc86430c16 0x2f7a69bc0ff1bed 0xa44a983e306a6 0x190c30585c50b8e))) (q (q (w 0x34dc45149538b72 0xf7c0f985c89a6f 0x35ae02285ee9aaf 0x17140f98bdf07c5) (w 0x26a42dc86430b8e 0x37de20985f30c0a 0xf6c60584a30d1d 0x171c2e286bd099a)) (q (w 0x190c5bc8c650d22 0x395e3388b289c9b 0x37b23a1c1ed0e85 0x37b272cc96f1c9a) (w 0x5644b78e590c3e 0x375c4514e598d46 0x39641a78a329cc3 0x23f272cc6a302b2))))) (q (q (q (q (w 0x56442f86b105ea 0xdfc72b4e638d46 0x70272bcb9706a6 0x28ca0e0c2e30432) (w 0x32347004e7382b2 0x393630f8e4c991b 0x2502686cd0d05a9 0x6e41dc825f0536)) (q (w 0x26742ae88a3070e 0x291c2688e01191a 0x12e46ae425f8aa2 0x35761be8dfc991b) (w 0x34003800b0f59 0x39d607d8a008f5b 0x2e5a3b6c76d0579 0x39ca73bc6870cce))) (q (q (w 0x34044d84e738d46 0x104c73289df1c02 0x340607d80610236 0x16c42da853f1275) (w 0x156c4ce8a1d0cfa 0x26a468085510ad2 0x1344209850d0d5a 0x564739834f0236)) (q (w 0x26c233ece631cb2 0x133249dc5ff1bee 0xb9448c4a1d98ca 0x19f60ac8e730cfa) (w 0x19f446f82f31ce5 0x277a33ec6a302b2 0x2f844d88d8304be 0x46c07d86ad1352)))) (q (q (q (w 0x97e519834f00c2 0x246412f82f311bd 0x5644e28a3305ca 0x1a8c33e8e591cc6) (w 0x19f6351893284bf 0x39ea0acc15904be 0xf6c568425f87fe 0x1ade25186b695a3)) (q (w 0x1b525f0c6490d1d 0x203c35f8d018a86 0x29ac3338665049e 0x3966333824e9bef) (w 0x192c34886bf0056 0x198c33283d69cc7 0x7066ee81c09ce7 0x1a4435f8c371c35))) (q (q (w 0xe341274e1b8daa 0x76c712864b1cf7 0x1ab42604e81948e 0x3a0e14e868c8983) (w 0x3a16325825b0d0d 0x103a587c29d161d 0x2c0c2f88e2b0222 0x38ae56b81bb0432)) (q (w 0x3392743c6b111d9 0x9dc3434ce58cca 0x16744e78d309d13 0x273e24a84a3097a) (w 0x2b5c1ae866b1181 0x3a2e33686849a63 0x34ea744c2811d11 0x1bb265cc5691972))))))))) (q (q (q (q (q (q (q (q (w 0x23041c886691756 0x291c36a864b0c92 0x9643474bab8d76 0x34ee6c585c70866) (w 0x240c30e85b9193e 0x18742dc8c9f0d72 0x362e32c86849207 0x34ee30e8d3b0b89)) (q (w 0x2b5a746c1a310f1 0x190c35d8a4718d6 0x88400181f49d1f 0x18e44588e9184c2) (w 0x144c4f9854d01d2 0x34c46358bf10aa2 0x1e2467d48b196f2 0x1bec2cd87e1144e))) (q (q (w 0x222c45889010ab6 0x6bc29286431c82 0x2de4193815911e6 0x2a2c6d08aea9163) (w 0x3a24480855b0df6 0x22c45798ad71a62 0x1a640d78b79064e 0x394469d88f30d22)) (q (w 0x29444768307108a 0x149448186b90d62 0x5641cf861d143e 0x22c651984c10c86) (w 0x294635e85430dad 0x1ef267dc2770d11 0xbc428447bd83fa 0xe346df4da18d72)))) (q (q (q (w 0x39061f68aac9b7f 0x93a749c5491435 0x1a4435f8e95986e 0xd743338e2a9d2f) (w 0x3e42b34e2b95ae 0x159e6a984d909aa 0x1b3c2d38b4f0111 0x171c5ef8c1a969f)) (q (w 0x190c5bc86910b8a 0x37740c64d538c3a 0x96c074888b1d33 0x1a3c6c18e6f0922) (w 0x18469780d50d0a 0x2242d385a90b42 0xbc454b85910a92 0x1b2426882cb1b42))) (q (q (w 0x1fba737c6b90826 0x36ac24a83c90eaa 0x98432c868f0b9a 0x3a3c1af8e8504b6) (w 0xc5457a80ff1116 0x39044808a3706ca 0xc1c102850511e6 0x251c2ff8e6f11ca)) (q (w 0x1ae46a986b111ee 0x190c30e8a1f1206 0x5641cf84c10b7a 0x28cc72e88b10826) (w 0x1fbe3058c9c8eab 0x22c6460867115ad 0x22c24a3c69118b5 0x1afc70f48b186ba))))) (q (q (q (q (w 0x193c2a586d098b7 0x1f063e0822e993b 0x49a70fc1af1a99 0x316c36c4e5d809a) (w 0xd7a62dcad70daa 0x864654435f862a 0x1840d187c69cdf 0x19446f38b5a8f8f)) (q (w 0x379e5e0872c96b7 0x11c262dc54918b5 0xf6c2a584b10102 0x152425d4e9b8c9e) (w 0x67450c88811072 0x25bc0c88199032a 0x147c264419d933a 0x2b8419280bb8176))) (q (q (w 0x18c4ab42b5856a 0x147e27a8d388977 0x18e2570c57d1a59 0x185412f46398c3e) (w 0x339630a8ce484bf 0x3612633c58718cd 0x1bec5594d2d8bfa 0x35e42580d69567)) (q (w 0x1e62425c6c91b5d 0xd144a04799877e 0x1ce28180729283 0x23fa69cc6131cc5) (w 0xabc6e04d2f9a5e 0x36be3378e449b0b 0x2902653cc8d194d 0x1be45164a418de6)))) (q (q (q (w 0xd461c38350945b 0x18da6e0c6171c69 0x18460c46378df6 0x391617587549c6b) (w 0x2e412f8e7f15f5 0x3a042c684a307fe 0x184c35c8b7d0a12 0x347405cccf30d76)) (q (w 0x1aec268835b1156 0x144c05c48ab85fa 0x2e635d8b7d0daa 0x9f413c87a91839) (w 0x76c28480b9158e 0xbf430986b90cc6 0x68c73c40b989a2 0x21cc484884f16fa))) (q (q (w 0xbf445580b91cd2 0x2b1a05cc6bb02b2 0x36b45f947a99c4a 0x2e45a048ab9766) (w 0x27846178b3e8173 0x27bc546872d07ce 0x268443181af01f6 0x24744b98e6905fa)) (q (w 0x16e42e080b902b2 0x18461d40b98172 0x36b617e88629877 0x2cfc2f58bf51aa5) (w 0x1cb44ed8cb107ce 0x16e430684131876 0x2e448e8b411b5a 0x3ec4e68e649cc7)))))) (q (q (q (q (q (w 0x1e743f386bb00c2 0x2e47318a8705fa 0x286c6798e6c939b 0x19bc3388509158e) (w 0x16e455b8bef05fa 0x238c35688d90c1a 0x391405c8413139a 0x10d205cc75509a2)) (q (w 0x1cb24e6c3c907ce 0x39b66668e63813a 0x3ec7368e511341 0x2d044b98159040a) (w 0x27c46d64e6d9b5a 0x26d4471891d1cda 0x378471e8b62923b 0x223435d8629184e))) (q (q (w 0x304a4f8c1591a0e 0x2a5c48489f11412 0x27846d249f18576 0x28262a8872d1766) (w 0x266470f8dad999a 0x7da71ec0fb02b2 0x15443968bb313c2 0x56470f8ccd03ef)) (q (w 0x334c6864e6d81f6 0x39e610280fb1cbe 0x154455d866b0f99 0x252a3e6c6bb1cbe) (w 0x1f344cb4e5f9be6 0x38f41028e6d0d5a 0x38f635689a28f9b 0x346a4b4c9691ca2)))) (q (q (q (w 0x353268dce790bf2 0x21cc0d189ef03ee 0x25a41028d1b1ca2 0x56407d87cd1502) (w 0x33ca0fbc9f10d76 0x16041ca87ff158e 0xb0c2e647cd8b12 0x25a632783db19e6)) (q (w 0x346e2c485810ffd 0x35360ac8c81107e 0x35346f98c81107d 0x1ab442b8a3b12d2) (w 0x304a4b4c84f02b2 0x7dc42789691432 0x1ab446c41f793e2 0x15444448df312d3))) (q (q (w 0x27c60ac8e1f1a0e 0x210c4f88e6b11ad 0x24740fb88d11192 0x7de3aa80b91c8a) (w 0x7da1c6c38d18e9 0x1ae20fbc75505fa 0x164428486ad100e 0x28ee08d841309a2)) (q (w 0x243c2bd8df30f39 0x360c07a888d1476 0xaec4898a9700c2 0x30ec5048e64911b) (w 0x244e446806101f6 0x37ca504c2fd10b1 0x1ab441f88570f9a 0x22741ca838c8f9b))))) (q (q (q (q (w 0xbf43e643958d76 0x28dc1b28af501fe 0x282410285ff07da 0x28262bd8df28f9b) (w 0x1f322f4c36d0bd1 0x1f3648e888d1226 0x235c0d18a8110d1 0x1aec0ac89f1151a)) (q (w 0x244e17e8842911b 0x236c46483ed111a 0x391448e81f70f9a 0x1e6205cc7550172) (w 0x362c51341f788ea 0x3ac68e8525139e 0x24441ad864314b2 0x1bec2ad81af0d5a))) (q (q (w 0x12f4413447582b2 0x1cdc72d86430d0a 0x2b2c51387e10cb2 0x244423a886d0a62) (w 0x24240d786ad1c92 0x2a5c0ac86fb0ab6 0x190c66244758576 0x243c728879c8f33)) (q (w 0x38ba23ac90908ea 0x56407d8a291cd2 0x1af41ed8c0a8f9b 0x1e646728c9f0fde) (w 0x18662dc86190c86 0x38ba3e6c4750f9a 0x32aa413c0fb1452 0x27bc26b81910aa2)))) (q (q (q (w 0xb5c3bb87350d8e 0x5641b78e3d040a 0x209e0ac882701f6 0x1a3c342827b049d) (w 0x344c1ad8c65111b 0x20cc43c8643097a 0x1cd44f781ab0346 0x266410282d70eee)) (q (w 0x56407d8a2906de 0x1f344138e510c46 0x2c0c3d647cd88ea 0x36540dd8d1d01d6) (w 0x25941a4889510e6 0x1d9c0ac80fb1452 0x11d41b780fb0f9a 0x186442b476782b2))) (q (q (w 0x22323d6c2fd0d5a 0x1f3634884a3195e 0x34743698c650ffe 0x18a417e835b01d6) (w 0x286435c48278c86 0xbf442c8205115a 0x1d9c3d681590c52 0x1d5405c8e4508ea)) (q (w 0x1eb60df8c8888eb 0x1d9c23a82fd109d 0x11d63aa80b91c8a 0x3ec5148a8f11ad) (w 0x56431482eb1192 0x1d5423a88d11226 0x391c35c44758172 0x1cb44ed86ad1396))))))) (q (q (q (q (q (q (w 0x1d9e2ad81af0252 0x14243b382eb121d 0x46c209815909a2 0x354c16187ee8ecf) (w 0x245c5d748338c86 0x17340d186910792 0x4c4161886d0b8e 0x1e743218d530c3a)) (q (w 0x564209876705d6 0x279461d476780c2 0x5643b3836f01f6 0x1d9c15d8a968ecf) (w 0x39045218858911b 0x104c268850910aa 0x1ab44198856912b 0x1f9a456c41305fa))) (q (q (w 0x24763b3891785fa 0x177429287170fd1 0x17fc34883c902d6 0x171c2e6820507da) (w 0x354c17e82c310b2 0x22b448e861d0c86 0x1d9e44687670826 0x1fa63b382eb1191)) (q (w 0x104c356883311b1 0x387c489488d8ece 0x1d9c3f481590ab6 0x1ab464b86d8915b) (w 0x68c434835b0a92 0xfb40ac87e9151a 0x22b446b888d11b6 0x11d43b389130ece)))) (q (q (q (w 0x194a05cc7550172 0x25ac53a447585de 0x1d9e23a80b88ca7 0x2d123f4c6b111e5) (w 0xf9c2f781fd1cda 0x6bc2608a8d0b72 0x186c3b381590fd2 0x1ac442244c18172)) (q (w 0x2e418284c1111b 0x39b42ea80388983 0x1ac448088f911ee 0x1fa40ac81af151a) (w 0xc14260888d0fd3 0x194a260c7670172 0x3a1a317c5f30c5e 0x130431786b90a02))) (q (q (w 0x1afc70744c18172 0x18be56b86d50db2 0x1732329c2ef11c9 0x175457c48ad87c6) (w 0x6444f78a8d0e5a 0x140401c88f71bde 0x23e4476888b1cd2 0x28a41a486b111e6)) (q (w 0x244e0ac836f01f6 0x1ac448ec3051089 0x13043b3891312d7 0x130605c82fb0172) (w 0x1ae23b3c9a514e9 0x164428487e90c36 0x34ba3f4c11b09a2 0x1ab43f486c90d62))))) (q (q (q (q (w 0x13044b584750826 0x17409447e98172 0xa5c34749138356 0x18943b3453b8a76) (w 0x253470e47678be6 0x2cca4a6c6b9169e 0x25346a949a581f6 0x23dc47a86c9141a)) (q (w 0xdbc71c88f3134a 0x11d416586b10d5a 0x5643b38413073e 0x2e426087e912d6) (w 0x28cc05cc0b905f6 0x130634a82e288eb 0x1b5a3b3c56f1c25 0xad412747e98d22))) (q (q (w 0x32bc5638e971bba 0x253615785b91cde 0x25ae26789cd1449 0x93c260828119f5) (w 0x1a4435f8caf1bba 0x31844b585250dae 0x11d405c835b14a2 0x187c32181590df6)) (q (w 0x1cdc72d8838934b 0x2b2c4b587e1097a 0x36cc4d288810a62 0x246435689a90c3e) (w 0x228c0d786fb0ab6 0x25ae05c81590692 0x26964d8860b1299 0x276c35689cb1352)))) (q (q (q (w 0x25bc03081290e5a 0x246423a84d112d6 0xd2445181af0ab6 0x27cc07480b902b2) (w 0x134442f850b035e 0x2e44e2899d0ab6 0xba423a450b82b2 0x237c173847492d7)) (q (w 0x2e448c896b0a16 0x22043648e188a17 0x217c0cc81a31146 0x93c3488cae92d7) (w 0x9ec5638c6516f2 0x3234321861f0d0a 0x2e425c86ad1352 0x237a4e6c50b08ea))) (q (q (w 0x273e42f896b181a 0x135c4e580e91349 0x159c21049a589a2 0x1841f685ff12a2) (w 0x182c6ff894c8acf 0x159c4d887ef03e6 0x276c3d089a50aca 0xd2439687331146)) (q (w 0x26dc26888df139e 0x271423a815912aa 0x27344b7850b1232 0x217c35689a90c86) (w 0x11d417382e90172 0x2c6a1a4c0b91232 0x1c62285cddd1712 0xdbc23a84d112d6)))))) (q (q (q (q (q (w 0x271407d8a29133a 0x2e41a4815910be 0x12b425080068acf 0x20e474d880e929b) (w 0x1e244d88a7704be 0x2b0440d81fd040a 0xdbc1ad8a511496 0x159c23a82f911be)) (q (w 0x1ab44d486430692 0x2e44e286fb0ab6 0x30fc565495182b2 0x156c37d89511102) (w 0xd2405c89c502b2 0x25446eb8d3692a3 0x159c08d8413138a 0x37da4a8c3490172))) (q (q (w 0x16e41ad85f1195e 0xf9c4d888810c16 0x1f7426a89cb1596 0x205c40c81fd0f8a) (w 0x1ab45258ac11352 0x25bc1a4836f08ea 0x156c0ac86fb12a2 0x135605c89c5133a)) (q (w 0x2b1a38cc0fb0e31 0x12cc5ef86850cce 0x1fbc2e281f307c6 0x25ae321860b0b72) (w 0xb444d2cc7f0bb9 0xfb42ff89cd840a 0xbe44b588df1362 0x11d42b386ad1352)))) (q (q (q (w 0x27140ac834906de 0x135405c895112de 0x2eac6e688c08693 0x27545b144d5984e) (w 0x17cc6f08c270acf 0x32040ac49518d76 0x11d41a484d51232 0x34a40ac49cf8172)) (q (w 0x25bc4a888a301fe 0x11d41a484d51232 0x14946c049f18172 0x1dc45108a5f1472) (w 0x8142fc8ba71352 0x27c42a88b7d1362 0x1aec0ac89511146 0x11d41a484d51232))) (q (q (w 0x336a4a8c0b912de 0x2de46f08ac713aa 0x37b44eac6bb0c3e 0x273c512c8a313e3) (w 0x2e44b784750692 0x3fc07d8e60944f 0x26a44ea88a2946f 0x1f2c59686ad105a)) (q (w 0x5645138a3709ae 0x11d41a484d51232 0x28924eac0b912de 0x11d426a891901fe) (w 0x289605c834912de 0x228c32c8dbf0ddd 0x2464613855d1a1a 0x2df44d8847509aa))))) (q (q (q (q (w 0x2e41a486bb0aa2 0x27c64f8896e944f 0xf243568d771351 0x28642d68525099e) (w 0x28e439a89ef10be 0x17a43b8877707ce 0x27c4451819d174e 0x2894513899d0972)) (q (w 0x15445be89b1040a 0x5644b7895113aa 0xd2426a89190d76 0x26c20cec0b908ea) (w 0x1ea62ff893b0f52 0x1aec712838d03b5 0x81438d89ca871b 0x1ea41c689b107da))) (q (q (w 0x11d41a484d51232 0x25ac6f6471b8172 0x273c4ef899d1362 0x246438d88a301fe) (w 0x2e423a834909aa 0x36f45bc471b8826 0x1ab42f489a91146 0x2df44d883ed040a)) (q (w 0x5640ce871b0aa2 0xd2426a89190d76 0xd220cec0b908ea 0x1c6e05c847513e2) (w 0x228c2ae86271339 0xd244b789d50e36 0x2e40ce88df08ea 0x309c35d85668c4f)))) (q (q (q (w 0x28ac42f45679bca 0x5642b388a31ace 0x11d41a4819d11be 0xfb44ff471b8172) (w 0x1c6c2a88b7d1362 0x237c31385671146 0x2e426a8919033a 0xd2435d847502b2)) (q (w 0x6760d181228173 0x97c35b8277043d 0x123c6e743498c2a 0x7446608e11014e) (w 0xa1c148883900e2 0x6bc41e44758972 0xd2400345678352 0x34cc51446278006))) (q (q (w 0xd41eb87df0e37 0x10e21ebc0cb019e 0x2c2412f8349007a 0x1ea6251862707ca) (w 0x33c01a8d330f39 0x28a45a047df8196 0x56415d87df0f3a 0x21b438d88849277)) (q (w 0x1c6e06580cf006a 0x32bc436c66d049d 0x1f324a8c6910d0a 0xf5c5bc864318ca) (w 0xd6c0758d1d1276 0x18a415d81590e36 0x11042288d5a87af 0xfcc3898bc9064e)))))))) (q (q (q (q (q (q (q (w 0x2ab406981a91536 0x209c42c883d040a 0x4043f386190c86 0x1bec514836f015a) (w 0x216c54b884310c6 0xd415d815907ae 0x2de4632895087af 0x20042518e2f0c86)) (q (w 0x38141ad80eb1a3a 0x1d54722862907ae 0x6ac3dd43d78172 0x34ac4da44a380b6) (w 0x28a44718973135a 0x354c52187df0f3a 0x56415d871b06b6 0x218c44a88468c33))) (q (q (w 0x56430c884f1086 0x1866268850905d6 0x290c4cb8d2b1331 0xd6c07d89651aa6) (w 0x215470288d7121e 0x1d5428482eb0c32 0xf5e05c84d107ae 0xf5e1eb82fd0ea9)) (q (w 0x9020a9c1530759 0xeac144828d061e 0xc3e0d786fb137a 0x1c440fe8c35045d) (w 0x3a408f80f905c6 0x2c7c0db8838845f 0x1f2c292873702ea 0x8c11784d71516)))) (q (q (q (w 0x6bc4aa89b7017e 0x1b62011c1dd11be 0x1bec2ad8a8b0a4a 0x33c1178159035e) (w 0xda41b2875b018a 0xc3c1b78919055e 0x1bec08e87871032 0x23f4364855b0196)) (q (w 0x2e40ac864301a2 0xabc01189b712aa 0xdcc1b489191146 0x774187836506de) (w 0x1d6c40c835b17da 0x31408e88fd0f0e 0x380406780d10196 0x2e405f86c910be))) (q (q (w 0xe7c2ad88df136e 0x37b2011c1590df6 0xa1c3e040c587ae 0xfe434481fd1592) (w 0x1e2c2398daf04be 0x182456887f3101e 0x190c2de85cf0b72 0x476630861f0826)) (q (w 0x2ab42e88abf0dc9 0x3a408e89b1040a 0x156c1b78a010202 0x246452688a3036a) (w 0x29440ac839f0df6 0x7f4560411d8c86 0x16e4568880f04be 0x5641b786fb0ab6))))) (q (q (q (q (w 0x8be3218a510c3e 0x8bc4d882050799 0x35c00b8013023a 0x46c05c814f06b6) (w 0xdbc50081010576 0xba437d89190ab6 0x30d40a9401782b2 0x1f8457587890656)) (q (w 0x2b2c0d485310e22 0x34e37d855b01a6 0xf8c2a5846902e9 0x26c430585b90b8a) (w 0x190c00b896f1c82 0x22040da835b017e 0x35c0088a4d1146 0x26dc4aa80ad01a6))) (q (q (w 0x2e408082bb0236 0x156c48c836f1402 0x3140ac82e90df6 0x26744e280230eaa) (w 0x1e72008c3d711be 0x2e8c449401785d6 0x19ac003800d0016 0x2d8a011cabb0cd2)) (q (w 0x3fc41f8de11a36 0x18a461386bb01f6 0x309c6828940818b 0x15442ae802281a7) (w 0x34c6ef8365109a 0x309c2688d1d01d6 0x16042a68a1a8047 0x1aec6f08b63158e)))) (q (q (q (w 0x35e6828629184e 0x8c06b8c811c0d 0x3160ac8017018a 0x377c07f86ad0729) (w 0x134468e80d30046 0x21ec695887c81af 0x1f9c06580fb10e6 0x3142848a4301ae)) (q (w 0x31c200bc4d1002e 0x19ac69340c58cb2 0x1ae463a85cd0a12 0x2de430e83470586) (w 0x134400b86bb0c86 0xbf400887550172 0x8c46440178eaa 0x232406580fb10d2))) (q (q (w 0x1d5405c82eb1086 0x1d5417e80170022 0x35ba011cded002f 0x1bba06bc1db04fa) (w 0x1a1c2a682790a26 0x5ac321861f1bc2 0x2de4563866b059a 0x3414451411d8d76)) (q (w 0x4744b783ed0bd2 0x2b1c06b89b1040a 0x1aec26a8b791232 0x1ac09740d782b2) (w 0x237c06b802282a7 0x5e0088755002e 0xd9455d85511099 0x34c4008ddf0cd2)))))) (q (q (q (q (q (w 0x381407d8d1d01d6 0xbf448784d110aa 0x5c4ce80b905d6 0x2fba008c0110eaa) (w 0x5e2dc860d0cde 0x2ff435f82650299 0x2a041ad8d1d0db2 0x1f2442740238a92)) (q (w 0x1f9c065875881a7 0x35e05f82fd0046 0x53642180cb10d1 0x1d5400880d70171) (w 0x4c41758b0c81af 0x8be0dd85b2836b 0x21f2187c205170d 0x3944069830f12d6))) (q (q (w 0x5641b780cb01f6 0xf36728884e872b 0x15142d38e8b0ffd 0x1a4435c816b0a7e) (w 0x187456382c30b8e 0xf3420986431aa6 0x4c4701814d072a 0x1d5400880b9036a)) (q (w 0x35e3aa82fd01ae 0x1b1c6388cd309ad 0x6d63ba87770fda 0x2e9c1b28b611c0d) (w 0x21f410281b505ae 0x56406580fb10f6 0x9e434641b58d76 0x290c2d085a517e6)))) (q (q (q (w 0x2df40ed86630c26 0x6d448b43958d76 0x5341758b0d072a 0x6d635d8a8105fa) (w 0x14fc34e800d0991 0x93c50d8cf30562 0x2fbc6578671158e 0x1aec2dc860d002e)) (q (w 0x2c9c0658858879b 0xdb407f830f079a 0x2c340698a091c0e 0x164436484d1029a) (w 0x1aec54086db02b2 0xbac17e81b51ca2 0x4405c875501ae 0x2b7206bcded01a7))) (q (q (w 0x5440bd414d9c42 0x1ddc4f087410f02 0x237c23a882d032a 0xdec07f856912de) (w 0x34409888fc82a3 0x4405c885f1c02 0x2a620bdc0d701a6 0xba448c8205134a)) (q (w 0x17fc1f68deb138a 0x237c3aa896b1362 0x375c0ac841301ae 0x46c06980110b22) (w 0x9e437741b582f6 0x15dc25386690d16 0x28845238dcf158e 0xba448c430f8c86))))) (q (q (q (q (w 0x22042c88a1702a2 0x54618789c50262 0xba448c82051971 0x544209896b1362) (w 0x4405c830f138a 0x228c0bd80d711be 0x5643aa80d3036a 0x34e5e087808023)) (q (w 0x1ab46e840d7937a 0x34471c41518172 0x17dc52188f682f7 0x6d600888f90072) (w 0xbbc0bd8e8f1689 0x440ac839f01aa 0xbbc6e1417b8172 0x5440bd888c861f))) (q (q (w 0xc3a0a8c0b91b96 0x15740ac801118ae 0x2e46e581511b8a 0x23e468a803882a3) (w 0x54400880b901a2 0x209439b8cce82f7 0x169425f87cb047e 0x199c1f3868d1962)) (q (w 0x23dc317829710e2 0x15246e881b50bee 0x370c07d815901aa 0x23e401c85f305de) (w 0x5ec47681510022 0x14ea0dac0b901a2 0x16f42a486c9141a 0x5ec0da80d518b6)))) (q (q (q (w 0x34447c80390be6 0x223405c81510022 0x4417d8011060a 0x37b20a8ca330073) (w 0x246471689c5059a 0x28ac173885f1c02 0x56400882250172 0xe435888fd133a)) (q (w 0x3a4c20a89c482f7 0xb9c700891906b6 0x89405c86c91456 0x16440ac80390022) (w 0x1a8c008c15102f6 0x309c1c881da8073 0x192c74286d28173 0x1aec0ed86630722))) (q (q (w 0x35cc3de86e482a3 0x27f44ed855b1592 0x117c1f141599006 0x19ac342417b884e) (w 0x4745bc84b9158e 0x1fba08ec6430d76 0x1ca0dac5b912ba 0xd94372423f837e)) (q (w 0x17c434c865905c6 0x135c1f380e90bde 0x156c4ed89fd1592 0xc3e5ee8122859b) (w 0xf365638bd5049d 0x1b521ebc00d1125 0x150c48f43f98d22 0x192c0e08896882b))))))) (q (w 0x1f3c56b41c18da6 0x3a407a83e70382 0x156c01c84d71592 0x109e35789a88383) (w 0x25e423ac6af11dd 0x14ee357899689ab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(8,139096274690133),(11,1148554809681158351),(13,515044718053547161499015979150),(15,8560262142083443769477),(16,66800826099900788803485832),(17,76472970819332340091953300),(21,9187550532977523703905),(26,1491011),(27,13208413748962577801223),(28,16979255381),(31,999917878961578119),(51,534855084371945943980223701127),(52,9335178537558082519125),(55,1031448023216103557),(57,1013420428419661977),(60,2150158270771006118234128973406212),(67,9335178504569244393604),(68,9335065932723052249140),(70,4422080338314117699579800034803847),(78,227052842434582),(79,4685968444011913281567),(81,140203706269907),(92,1148557008704037045),(93,14363025563),(98,13208945173718607781929),(105,1445703313302937625),(106,810733705034899477),(107,316941969718209242021455331353),(108,28412966809682178847457300),(115,6715317457704702353462),(117,139101979713693),(129,212945636025492529259076435972),(142,9408979015856314458293),(152,1139536614907093149),(159,1139536613699035293),(160,136904567357641),(166,5152281742740121750094793346826382),(168,1148557008771539127),(169,65287897906426778783719557),(170,96718788354523707256053781),(172,7647042894575097187513856241942583),(173,240186059803931909357631078412),(176,38688024583653881769361430),(178,1176501089039917271056484411686916),(181,139105000005852),(182,1062977069301235887),(185,1139547607808778304),(189,114912321380484),(190,140202632118431),(199,71939646596776401702412310),(206,10330469431197724491796),(218,71335183686970743228629160),(224,3813771836247141506217914049348998658746146841),(228,1139534414273028249),(229,1148557009106755767),(236,14647012062339038109700),(237,140204712976574),(243,49187358565167906820731697376048496644),(244,1148557006153957565),(247,1121495274603675700),(251,30830597097011191943839748),(257,9408911461860494270609),(262,10847144907794660253702),(263,1265568125979009046),(265,15200693630821596889120),(273,574473698510493251341944684678),(275,15302574166),(277,1148557006153965756),(278,8412530502476195242009),(279,8302034753246813479069),(285,1697913688528707625),(287,1013420428419653785),(288,307041168527758110209454997532),(291,89464347903039054343864345),(293,38219686411668413205998678092641648788),(294,316951037916410611678642102313),(295,12483674284),(299,31133566412661804285370376),(303,127007486189734),(312,14093889002891697856559),(314,1648378493358686257),(330,257515709381282286892631638024),(332,106115355779217),(336,8265145769249180598430),(342,1148555359033942175),(346,75566202618110426616389815),(348,8302034751047723122833),(351,18740379517029239962648584),(358,8377209640308586640281495921238103),(359,316932297389270077608584019990),(390,1004420922860011550),(391,1697874653382623252),(393,1878035133500973082),(400,7563957791726800871560),(401,140202632241307),(413,11363433064927097757716),(415,106390195064580722116526109),(416,1035941177416278183),(418,103915996954781),(420,8523328117689812320390),(421,1135012671898681500),(424,1148539963723473053),(431,7084410015749225414812),(432,75264413966151874183225470),(433,8818611126460476784800),(443,14093889002891697938463),(446,106115691282591),(447,140200686117036),(450,66796287786463161051414536),(454,1148557008704020639),(456,140200551833772),(458,1148557009912389857),(461,1144019871287656606),(462,1148547662922514639),(477,972895731106570390),(480,108311694327940),(481,109411205955716),(482,116008275722372),(483,124804368744580),(486,1139531664151920812),(487,102762421323924269040902169),(489,1040449724912705683),(490,12101960372664677203976),(491,65894058146376852752597022),(492,11953940565911115702276),(497,112163609419908),(498,125358017388676),(507,12027664488512367419398),(508,139103456428220),(509,19647073881740212246355976),(519,963883583378350214),(520,1035941177416278150),(522,9335047910078071152724),(524,1337586683192983560),(525,1130525566757953671),(531,136354743648309),(534,10330505466592283009046),(536,626468995062080380993931813032),(541,2596462895357311828762590961721369),(543,96718788372538105765789725),(544,15053020595190753755202),(546,112709740839044),(548,28412966809700321191993352),(549,113809252466820),(551,11843246591219194896409),(557,13023977846617617973310),(558,126034501605920164077404172),(570,12080422996),(571,1148557008704356559),(572,2251609936497483573855380341899308),(573,981897982156111924),(574,257506036793998641153001570312),(575,886471458323293278057397870624),(579,1013430876330582176),(589,106390195055573521922261009),(591,14942227534160608165904),(593,316932297389238548562029232145),(594,71939277553794800009076881),(605,74959046177398833338679416),(608,1130507972356915350),(612,119861130453138),(613,1008928926910218396),(614,12953534641),(618,15302295636),(622,11437553330685716389913),(627,106390194929469984247898137),(645,549700692145356836058130727057),(648,1148557009979424988),(655,1040455223679312073),(656,3468280650071825137689),(657,9408852908469007302810),(659,9150598491985956544632),(660,38690238350585758451236886),(669,125359358738485),(683,106390194929469434357874719),(688,106390194929463386641268767),(691,702645111263600673),(709,999919528296767638),(713,316941969976585257892931043360),(727,1013431976714281105),(733,9371954918370355814558),(735,96718788228421267012976657),(736,140204444541154),(748,13208364209916567281737),(753,1062976519612530855),(754,4686017978110256078873),(755,15301845076),(768,1026930674324283476),(787,69823509782005809321148549),(791,139102986289309),(795,38387195238940657437827097),(796,125907840344228),(797,316938946591989954306904424473),(798,8215069155850231684807248299835396),(799,1639378441399468076),(800,1148557006153965749),(806,8781695134059420057773),(809,1121495274603593780),(810,7674624745369370738828),(811,3481897),(816,93998705134287252797775901),(826,1148557008100253871),(827,1144045712428351662),(830,136352327442496),(859,1044962121036144816),(867,3514711),(878,995384038536683655),(879,14093889002892302229583),(888,77077802650529023699435670),(897,1751936540138848260),(898,138550545711189),(899,168797668150216573936684183442075429158916),(900,10330415389651463372805),(901,89464348038150891455676424),(902,3449113),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,7748447747163028619411),(907,1878051627853185044),(908,3210012722241076404244),(910,3468379737512246435871),(911,11843386209406324178976),(912,96718788228421268288020505),(913,8486475169636828758163),(914,3481873),(915,6004316231099598000573751083728900),(916,13208337187766832390185),(917,9297978721614351212598),(920,2629913),(922,3514649),(923,3547417),(925,3416349),(926,1842030525603495980),(927,1013428127148531847),(929,1139537714687156393),(932,8043748802220925706372),(934,3350821),(935,3252519),(936,252559716987521837668862312452),(939,3449129),(942,3547433),(943,1612345848116158543),(944,1783483730447679532),(945,63475284052849770200481939),(946,1819512527466643500),(947,9150598493085333971064),(949,1396149423549374502),(950,1265544484197007380),(951,31434358953969869062979592),(953,2810167),(956,1135044007576961109),(957,14942340130748496445506),(958,7674638256168252850309),(959,981897982156013608),(961,316951037510550711912844738592),(964,3547457),(966,3318085),(968,7674633752568625479820),(969,983009019136208714960300400665),(970,3318087),(971,1148524020469325969),(972,9335178528762594345141),(973,140204712640623),(975,12214640694),(976,3481929),(977,3514697),(979,1026900988382969956),(980,2587200901824128910987152821708727132416704664),(981,14610298737421724516418),(982,8302007724501753913497),(983,80273342496852),(984,981897982156210240),(985,1134987379439861884),(986,262470492148165809933201719312),(987,1143994578694602878),(993,121509458256037),(994,3449175),(995,2596329188160407874007276720431124),(1001,963850593599782998),(1004,15302311990),(1005,26297272838392927807053849),(1006,3514721),(1009,28412966809682178847457288),(1010,38388006882169101775986713),(1011,125354526810136),(1012,1139540463332327612),(1013,3137895),(1014,3481959),(1015,129757876101284),(1019,108504818881517118028062745),(1020,130857454641328),(1021,1035947774888738918),(1023,981897982155882520),(1026,36573843402994766131363872),(1027,1121524412534521910),(1030,810728206269186100),(1031,1117012568181407864),(1032,68010268698602297154412704),(1033,316951037510537185169835950112),(1034,846779546430898324),(1039,5756032705080064180249),(1041,756683907134595081),(1045,140204712927439),(1046,1396163717603188767),(1047,900803498021822473),(1049,9335174024613210947765),(1051,15089914069593136472110),(1056,1071983720276877513),(1061,9334935305786890158132),(1070,1035941177416278159),(1075,136904701649111),(1078,131405532577964),(1091,8560320698774136848533),(1096,1044961022799356068),(1104,10330424396850718212115),(1107,8449622213886123122823),(1108,1130525566690705558),(1109,9408979025752053498076),(1110,71335183677949800816607364),(1111,136904701452441),(1112,9408979015303874142365),(1113,106393626131956834530500640),(1114,140202632208556),(1115,1067479019191574660),(1116,38688024583643434395533329),(1117,999917328870719511),(1118,4848070369274782622717381442863238),(1119,616563963369094323334083297414),(1120,1148557009173799084),(1121,1013430876934627488),(1122,96718751587136349269131295),(1126,576527277656399913),(1127,210560637919254),(1134,2150098845719447346883892655210500),(1141,626466878999079603339101806748),(1149,7140220307840622786016731407319048),(1153,75264340174670879870320808),(1154,71637415128356456089854150),(1155,4685896380920652816415),(1161,10330505479785952739345),(1166,1121495274603577368),(1167,119860593524820),(1168,38690090808144070837764128),(1176,14093889002892771729467),(1183,15301812308),(1184,9408654724793481027741),(1185,1867897),(1186,9408654726441876037777),(1187,7748501989758851963508607899410526),(1188,8523395679932774531204),(1189,77078356052838589796892830),(1190,1013429776953188485),(1191,9371972920119111884869),(1193,76473081517821627897118888),(1195,1116972980930379896),(1197,16913301625),(1199,1013431976714764495),(1204,125355600551976),(1205,9335092958720138215605),(1206,99135754491495030840434713),(1215,1148557008301383839),(1222,1148538315999994054),(1223,15089828501747556081668),(1229,106390194929466135487815712),(1234,1400676665629655078),(1235,11437373169105750794247),(1239,14905541226988472623148),(1244,1139540463197888669),(1246,96718788372538105765691417),(1248,1148557008301441183),(1252,262470492295739760873408970758),(1253,1540287703718486089),(1254,3837386676580274069545),(1256,316941969976585239748640145416),(1257,38388006895662306659917849),(1259,12618009843414641926169),(1260,9408812373322977894598),(1261,3383639),(1262,2810185),(1264,3383607),(1265,2547993),(1266,154485544902678),(1267,2287643980713353723924),(1268,118854636663162253121731854344),(1269,7564052382712138514580),(1270,11437274089914821238809),(1273,3468379716618840883220),(1274,1139536614974202025),(1275,1544805049455853630),(1276,1396163717401862175),(1277,140204713017564),(1278,3383679),(1281,138551887568968),(1282,1013428127551529110),(1283,3579051193653321211912),(1285,8707854093673433104436),(1286,1067452076055625780),(1287,130300450209876),(1288,8302025743848535761041),(1289,977365239832674376),(1290,977347095474798616),(1293,140204712886460),(1294,1139536612759666865),(1295,9335174023513095176360),(1296,140204712960220),(1297,1148557007965921461),(1300,4685909891719199383574),(1302,38387859308204417270284320),(1303,968373436022988947),(1304,977365238222061640),(1305,136351522422869),(1306,1148555358362935455),(1308,3416405),(1310,1860056469454905366),(1311,11843386209406458396704),(1312,38388006954232195318456352),(1313,16711999704),(1314,84120693014568),(1315,140204713017532),(1316,8191327264457543114887),(1317,14093889002891697987639),(1318,576530577130709023),(1319,1071984270166507591),(1320,1139540462795194525),(1321,67101249760377172994998414),(1322,70126220951332925597876358),(1323,20605184100368234344513846969725632540),(1324,139103590645948),(1325,139104060145843),(1326,262470492037476332793191841836),(1328,77078356178963571706175664),(1329,968384434159108228),(1330,1139548159443738805),(1331,3416373),(1332,139102986543292),(1333,139101979771037),(1334,7969961829224622055559),(1335,9408852906269715611798),(1336,9297843613625530097688),(1337,725163659089313856),(1339,96718788372538105765634065),(1340,3383655),(1341,1139541563179573456),(1342,9335065933273479381197),(1343,154487222747158),(1344,1139548159779184797),(1345,1144045712428294318),(1346,9150598490336890830968),(1347,140204444541157),(1348,227055460081686),(1349,38689205319407381590048790),(1351,136904768757961),(1352,5172583969358076896419974768468118),(1353,125357747929141),(1354,136894835228696),(1355,136892821962776),(1357,38690311993429820635922464),(1358,2596405940442917354560615908376584),(1359,5152286701149998147341654684778638),(1360,711652310518341665),(1361,1017933926403367090),(1362,8560262140434176311432),(1363,864776896871931929),(1364,9335115471767049961629),(1365,13023977812529536008224),(1367,981889732597473426),(1368,96718788507646093647151135),(1369,11806488217657465503775),(1370,2596405950115504647231148992495624),(1371,136904701681880),(1372,2596405950115504647231149126713352),(1373,140204713033950),(1374,9335183032362355490985),(1376,4722938491703528972326),(1377,89464348038143194538647559),(1378,15436906723),(1379,139100905971886),(1380,1540300898059345990),(1382,1044961022799618244),(1383,1139531116677685405),(1385,96718788507646094117044256),(1386,9335097462319832735908),(1387,139100905914525),(1388,1589841045729558590),(1389,124258908332187),(1390,5152281742740121736583994464714894),(1391,1013429776953188487),(1392,1148538315932745878),(1393,871548175516229443590220685337),(1394,1139534965237235890),(1395,12214837302),(1396,10200981528),(1397,316941969976585257893065359392),(1398,10201571352),(1399,17046683701),(1400,96718788228420167501348881),(1401,810733700538114069),(1402,3210048754887929675798),(1403,70126110225837986101665990),(1405,100067437764742),(1406,9298230997419579539660),(1407,38385793097212930845515784),(1408,31435871731111196889497625),(1409,1013430876330262687),(1410,1337586683192967176),(1411,136904768757975),(1412,8523404687681248616600),(1413,89464347903039054343880729),(1414,6715317487940734992405),(1415,7674633752569565028488),(1416,1787965337157812228),(1417,9335079443514820132892),(1418,792353564789136515668166279200),(1419,70126220951330177221517472),(1420,1396185707164459033),(1422,1950076232515354632),(1423,10330613552982870114321),(1424,1067452076055502900),(1425,1017933926738911410),(1426,8412616116498780954676),(1428,140204713033918),(1429,11806713414681264373792),(1430,3547447),(1431,238048428613670),(1432,16711983320),(1434,423386197419933718),(1435,2596405950115430860254854154289160),(1436,99135754459968184181399577),(1437,138553766936661),(1438,2150128559605231334346751075393563),(1439,1121523316177813670),(1440,139653278580821),(1441,138555109081173),(1443,1139538264443338916),(1444,71333560125763489279221905),(1445,1445725303736819750),(1446,8707908163813707849909),(1448,8302007728900404797638),(1449,1013430327178879174),(1450,9150553435095270719608),(1451,10367646683509560049696),(1452,316941969902744220258273493000),(1453,9335097462319832858797),(1454,93695551328666361425813529),(1455,711616575517696023),(1457,1148555358832525471),(1458,8781695141208258961583),(1459,9335065929974206242976),(1460,440756830163169145189180882972),(1461,8302007728900270194847),(1462,1013428677844263072),(1463,8302021240249377882269),(1464,136904834711624),(1465,75564874335441879278280861),(1466,16912449657),(1467,2064505),(1468,139105000005820),(1469,140203706310846),(1470,140204511650014),(1471,1396163717401862169),(1472,74959267587872811111186552),(1473,9408852906269715513494),(1474,1040457422434017446),(1477,5030552625516973389041000359534712),(1478,1017928977191755954),(1479,13208332683068834390054),(1480,140203236270257),(1481,85772108734599),(1482,1044961022799618249),(1483,139101174472878),(1484,1071984270167023814),(1485,38690312196115996344827942),(1486,316949223900460345140441382944),(1487,140202632265900),(1488,1130533264211607716),(1489,1148539962448511135),(1490,9298185943824139460677),(1491,11437373174605322436639),(1492,38388006751549868504039456),(1494,1121527164602982497),(1495,27808430103891370167140360),(1496,3579051193653321211926),(1497,140204712902846),(1498,136904567431383),(1499,14093889002891899527230),(1500,6678428501746964791380),(1501,1130522268155822230),(1502,10330320812410021150725),(1503,13208364209916567019561),(1504,1860034479021023257),(1505,968373436358566035),(1506,38690312137563702892675104),(1507,1396198901773951014),(1508,38690312137562053155471392),(1509,1396149973036507155),(1510,9150589481488032718968),(1511,106390195064580722116960288),(1512,1148557007630352543),(1513,10330559504839942021139),(1515,14942159953224739758086),(1516,7969916788280344584325),(1517,9150553421901131186296),(1519,139101979844796),(1520,1139538263033880752),(1521,999919528296767623),(1522,115758115495227372037423126),(1523,38690312124036959078678560),(1524,7969961827575153287318),(1525,1720445434922934319),(1528,1148557008100057247),(1529,1139548159443722414),(1530,1139542110049312935),(1531,9298163434072474353694),(1532,980480551227314684194674253890),(1533,8191327264458147487945),(1535,9335043399330074755220),(1536,1720445434923409502),(1537,154489974628456),(1538,8781713156154645151889),(1539,9372008966515296960686),(1540,115465402857555555510771744),(1542,10330505466592283009044),(1543,10920940888539839766533),(1544,1026940575633997924),(1545,16711876809),(1546,15680200863405396246536),(1547,10367538570177045381128),(1548,257506036793989633953746812936),(1549,112163609419941),(1550,1148545463832068262),(1551,7932955736241568268447),(1552,1396146123605008409),(1553,1540300898059345942),(1554,140204712624301),(1555,140204712566957),(1556,7637744768021773295756),(1557,1040449725315408017),(1558,16711868617),(1559,170435509936150),(1560,8191327264457543311495),(1561,76471568700152851159310493),(1562,14905446628855839596585),(1563,1044962122311065775),(1564,981902380337037398),(1566,1265545583842869270),(1568,1148557008100057269),(1569,14130782456952109105184),(1570,16643981413),(1571,2031844),(1572,316932297389292586809755336712),(1573,1076486768202145926),(1574,9335169515514481582200),(1575,1139540462862303419),(1576,129660762420795607546511374),(1577,227053312335894),(1578,140202632290476),(1579,423386198091161631),(1580,869299194304913553),(1582,66498484090639526938181777),(1583,9335097463418941653180),(1584,1117012568382709880),(1585,1076488417469587590),(1586,139103590383803),(1587,1148557007630278815),(1588,7674633752569565028492),(1589,140204511191199),(1590,8302030241949530955840),(1591,138553766740053),(1592,13208364209366676987945),(1593,3088737),(1594,1139548157161939118),(1595,1396185707835744278),(1596,1148554809681100897),(1597,572010483352567839),(1598,122408425186410819356295234),(1599,2941239),(1601,9408839380625144406173),(1602,119688342092277903713206338),(1603,8302034751047723458720),(1605,77078245421930237054738566),(1606,1139536614907257008),(1607,1044961021591658672),(1608,139102986404013),(1609,62870636653085369849487496),(1610,1044961022799421613),(1612,106390194929467234999345183),(1613,106390194929471084095348765),(1614,1139548160047816861),(1615,1121526065091354820),(1616,9187455948035270967336),(1617,130857722839121),(1618,227054990180374),(1619,76473118393303623680966832),(1620,6752310067929776644246),(1622,1013431976379097248),(1623,9335097462319832539309),(1624,1540278906014588953),(1625,170980367065110),(1626,1126026915805282482),(1627,548917),(1629,10330568530181138620436),(1630,1121527714492768390),(1631,1139538264174731440),(1633,139101979811997),(1635,96718788228421268288036893),(1636,1071986467646464175),(1637,10330415389651731947542),(1638,10330613566177009647636),(1639,10330505461644010897425),(1640,999917878962176135),(1642,12544222866020157857817),(1643,8191327264457945768071),(1644,1071984268153323665),(1645,140202632143007),(1646,616565474747774814198391046289),(1647,1013431976714756297),(1648,1535745066797269000),(1649,869283249305419806),(1650,127008761307337),(1651,9408884439714182586569),(1652,3800421130838347161622),(1653,10330361346455935025169),(1654,1337638912679927846),(1655,140202833731774),(1656,96718751587136349269319728),(1657,140204712763580),(1658,136904768676041),(1659,140204712960188),(1660,93695846661227923003334678),(1662,7564052382712339865754),(1663,140201625632927),(1664,1139548159376588957),(1665,1148557008301646014),(1666,140204712517791),(1668,5756068766866458976280),(1669,123314344747336099095494722),(1671,188031454339094),(1672,1062977069368320145),(1675,139102986346669),(1676,1396172513025007638),(1678,139102919237789),(1679,1540282755445891091),(1680,9335115478367810846884),(1681,1139538264443027620),(1682,1540287703248609302),(1686,89464975227449398050234376),(1688,1148557005885464733),(1690,1013431975707672733),(1692,9335183041708607463521),(1693,616565474637103358606333870248),(1694,68010268423848631332905102),(1695,10330568530181138620424),(1696,12987084341976450572320),(1697,129757941997617),(1698,1121515609998917656),(1699,12876304794493026664514),(1700,2150098845719631841347876782391300),(1701,115457138711697588155506750),(1703,28412966877248818111553561),(1704,1139541563179376841),(1705,1139547610291962044),(1706,8194885800189954724829349793832992),(1707,8560320698774204096645),(1708,999917878961954963),(1709,9335115473968086614172),(1710,7121289991447957995679),(1711,85765463941141),(1712,8302025743298779947161),(1713,1121526064956866724),(1714,549710667369995835210221011076),(1715,3468379734761185419284),(1716,864795044384989340),(1717,8560329705973257265287),(1718,1139548710005153988),(1719,140203236565158),(1720,8560329705973257527431),(1721,207262103035942),(1722,4722911475603322888230),(1724,1860034478551121945),(1725,1396172513494884393),(1726,1026940575633997877),(1727,10330559516384411435016),(1730,77078356052838589461323934),(1731,9335083949869669654692),(1732,112163609419925),(1734,626473226450000462390274523292),(1735,1860043277261791305),(1736,5152281744856110891827563379024007),(1737,140203236565190),(1739,38386973832966430800666646),(1740,1697904892972556313),(1741,21269757543339866656112722941657268249),(1742,13909417045358889328681),(1743,2535563670948496279326200072478766),(1744,9187523506980571906231),(1745,1139536613296603300),(1746,170437120548886),(1747,129757876101316),(1748,1035923583082487951),(1749,108202919607636518030991401),(1750,5172640875911010660318624362971156),(1752,1396163717401862163),(1754,77078319190838247581622311),(1755,14905446628856175190060),(1756,1013431976714297489),(1757,1135026966690889852),(1759,140200551743647),(1760,9335092953770523697309),(1763,14905446628856040955950),(1764,6198808639032118452264),(1767,9335169517714511872120),(1769,140202632265839),(1770,9408979012007419617439),(1772,12483698857),(1773,1013398437381013534),(1774,105015642783903),(1775,77078356061860084581908638),(1776,9335178528760983527605),(1777,9408843892471847182400),(1779,1265559328208117785),(1780,1139548159443640494),(1782,136354743648341),(1784,139105066664108),(1786,15089819494548301324294),(1788,1013431976714690720),(1789,1139536614571671721),(1790,869299194305134752),(1791,9150409306713055330424),(1792,9150287705672744869909),(1793,9371648634557662142485),(1794,8264843990133075779605),(1796,9335097462319832473769),(1797,8560329705972452130982),(1798,1044962122311000230),(1800,1013430876934242449),(1802,8744770122915042140320),(1803,1062963875161702575),(1805,9335097463418941571255),(1809,121509458256004),(1810,1148557008703971487),(1811,138550679609398),(1812,138553498271829),(1813,344404307621661245545279788273211115036829),(1814,4685909891719199383577),(1815,125359358738517),(1816,139654889193557),(1817,1013431426018943123),(1818,257513592838639162615652360212),(1819,125356405858356),(1821,9187487474335262245033),(1823,1139548159779283101),(1824,314467903397401870129397424169),(1825,591805162288193768964094099480),(1829,1148557008569901247),(1830,1139536613296578748),(1831,140204712779966),(1832,136904567431369),(1833,1067479017848799284),(1834,1139547607807819828),(1835,1148557008704118973),(1836,131407143190700),(1838,10330361346455935041543),(1839,631425893043243255935704416437),(1841,154485075001366),(1843,1121523316176773159),(1844,136904701649097),(1845,16711950537),(1848,136902150111284),(1849,1076487319165960318),(1850,38690312124049053706543129),(1851,76473265998790206305050800),(1853,1148522920018280607),(1854,4706083591576771468636294841688196),(1857,1071984268623077521),(1860,129757942767783),(1861,1062977069368598703),(1862,8264843959344669401113),(1863,1148557008569622685),(1864,69520208307844641470079141),(1865,1148557008301424797),(1866,8560329705972452221100),(1867,9335183032362355581100),(1868,67102135271650004401569934),(1869,9335083938325132976273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754766 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x386a2d2c03909a9 0x225c43a85491c56 0x6640d185d192ee 0x182607789f28bd3) (w 0x18664c08e6912ed 0x16e452186431a75 0x190c4818a1e8e37 0x29622d2c5a50e83)) (q (w 0x1d563058643036a 0x16943acc0391301 0x242c17689248b4b 0x1e76357892a8f17) (w 0x286a1fcc3f9162d 0x199c34647bb9cae 0x1f0660181288f7b 0x23ba3e4c0610c0e))) (q (q (w 0x1f3e01c87cd8d4a 0xca461a47df8b4a 0x169635285a48fe7 0x632400c6af12f1) (w 0x247a2bcc5790122 0x93a413c53f0a8a 0xe4485484784f2 0xe41778980909b)) (q (w 0x1f7e3ef80391216 0x1b5458186bd123d 0x21d42a481bb14d6 0x216e2a48874909f) (w 0x18bc15484bf0f79 0x1f7e3e787de8f7b 0x21c619583350ec9 0x21f635d857b1155)))) (q (q (q (w 0x21d2446c03911dd 0x186c0ce885b0f7a 0x1744c089251062 0xe43e780fb024a) (w 0x31dc49248938fbe 0xe4449872d13c2 0x63a449c7df01f6 0x1b844bc86590b72)) (q (w 0x267440d861b0d5e 0x31dc666836f165a 0x2a220c7c0fb0072 0x10c54f489581f6) (w 0x2cfc1b288bf008e 0x24ac4fb81fd0b72 0x223c35784d7166a 0x24cc494855b0336))) (q (q (w 0x64436d84d1031e 0x10e20980fb0246 0x276c63b8c231251 0x224c021872d13c2) (w 0x10e3ef87cf01f6 0x216c4c2887d112d 0x21f601c8cbb033a 0x224e4c289c1112d)) (q (w 0x27845bf882d06ca 0x3ec492887d0e5a 0x33344bb487d8072 0x2eca455c03901f6) (w 0x240e4d088bf9a1e 0x167c1f78459083d 0x29743a78499041a 0x11662a985590ec2))))) (q (q (q (q (w 0xcbc15e8253075d 0x269c22c84d684a7 0xd43b0874f041a 0x26fa106c0fb0596) (w 0x6bc129820d03b6 0xd9407d82d50b9e 0x240c5bf836b06ce 0x1f845bf836501f6)) (q (w 0x27844ed87a10f0e 0x1ccc39a873714ce 0x894455872f0e5a 0x24943ef804310fa) (w 0x39a44b040438072 0x1f3c01c818f1302 0x22aa021c7df0086 0x10e3ef804310fa))) (q (q (w 0x31dc0c7c0391309 0x2dfc1b288bf01f6 0x10c39689e113b6 0x2252021c7df01f6) (w 0x10c492420d8ab6 0xc044c040438072 0xe43e78043057b 0xdb40cc863a8087)) (q (w 0xe402188ee88b3 0x18ee1a184cc8087 0x16923a7c7cf0eb1 0x144c48f40438086) (w 0xe402188ee8b4b 0x1d662288a5c8087 0x10c3e7c03910a1 0x1f7e6ed886e8087)))) (q (q (q (w 0x21ea43ec2190c5d 0x6bc49048ab8d5e 0xe43528980917f 0x13c1f787e29207) (w 0x245e07c8e5c87df 0x308a1f7c0f907dd 0x28f4401493b81f6 0x84e2ad821292a3)) (q (w 0x1d3c01c82ef1215 0xefe1df8ac892bb 0x15a43f18667149d 0x184317887d01ea) (w 0x17a44b0885b0ba2 0x21d426889770c32 0xb6c0e045d18072 0x276c4fe82cd128e))) (q (q (w 0x7062ad874f0c26 0x386c33383271629 0x166c24a85250c5e 0x7043c087d50b3a) (w 0x184c2e8855b035e 0x242c43a88d30f16 0x3243a786b30072 0x333a0e0c95d0086)) (q (w 0x20c439a82cd8356 0xc1c63b87bd0eee 0xfe216dc2cb124a 0x18bc16d8355039e) (w 0x25dc30c885b12c2 0x340448f42db90ea 0x337435b8d3907f3 0x234c58f88310556)))))) (q (q (q (q (q (w 0x1cb41808cc306aa 0x28a41068509124a 0x290c30982db0b22 0x1acc01c84d110ea) (w 0x3ec02180c90e9e 0xda461a41c18382 0x223216dc3af0756 0x34c453541c18382)) (q (w 0x17a635789ac8ba3 0x19bc35bc5891575 0x110c223858c8cdf 0x2b5c67983f88b1b) (w 0xfe635d8e250cde 0x377a337c39512ed 0x291c36a85430396 0x134433785911162))) (q (q (w 0x32443a83f90d76 0x240c0e089850086 0x116449241cb8072 0xe47498e3f064e) (w 0x150c3dd466f8d76 0x20b41b289251bbe 0xe444b84d116fe 0xc420b81f68f17)) (q (w 0x1f7409389d70b3a 0x1e2c3bb87350d8e 0x19bc4bb819b0aba 0x225c07a81cb1216) (w 0xe44c2887507f2 0x33406481c10b9e 0x2234021c0430186 0x167419f8bf88383)))) (q (q (q (w 0x7043e741cb9a82 0x7de1c784c08383 0x35721fcc08b0141 0x1b5436c86bf0c96) (w 0x19be2828a42882f 0x70401c89770e9e 0x1e2e73181228e9f 0x359a3ddc0fb040a)) (q (w 0x3244f947bd8192 0x6d23e7c0fb034a 0x24ca0dac6430c16 0x24da43ec9c50df6) (w 0x21f643e87010dee 0x1eee06481a50f75 0x2c7a458c6a11255 0x2784416490381f6))) (q (q (w 0xd4c1bf81e8905b 0x1a2a115c22b06ff 0x120c4a3c64b04b6 0x2bc290495d9576) (w 0x90c1228396815f 0x148633486b6848b 0x105e0dc8355082d 0x17ba35bc76d0251)) (q (w 0xfb4674476d985e 0x1ccc1d18c14934f 0x31c21d1c127057e 0x123434549ad98fe) (w 0x2e5c2668e16936b 0x133625383438686 0x2306334895d1181 0x34fa4aec56d16f9))))) (q (q (q (q (w 0x8145c749bf80c2 0x27562c48cda939f 0x93a4ebc38719fd 0x1afc7048dd902da) (w 0x277e31086430d22 0x241a4f7c1a1199d 0x12cc2d649078ad2 0x27de1028b0093e3)) (q (w 0x27fe10283ed1601 0x34fa500c4a10b59 0x184504cbc10e5a 0x28661f38cb0942f) (w 0x296450f86911699 0x289630e864302d6 0x32ea513c00b0789 0x1692514c36d1bce))) (q (q (w 0x2ecc7278a1b19e6 0x14222d2c22b06fe 0x2a52515ca430606 0x18144fb8a378d5e) (w 0x25e4350898111a6 0x11d251dc3ed0072 0x297e4858a4f85d6 0x1a844c0897b1476)) (q (w 0x28ee01c896112f2 0x290c284811b146d 0x1a844c084d11476 0x1ae251bc03912f2) (w 0x13443158a3b9c76 0xe44bc86a11302 0x15b45cf4a37946e 0x1924133891f0722)))) (q (q (q (w 0x209c35d86d50da2 0x15dc23b4a759056 0x2a264a1898088ef 0x375444b4a8d8072) (w 0x2cb43578ba711de 0x209c4e782050fe2 0x1694415897b124a 0x2a3401c88d3072a)) (q (w 0xe44b08979146e 0x169617b8474872b 0x273e01c89790072 0x18144ff82fd10a1) (w 0x25e435788ef11a6 0xdbc5044a998072 0x17c44ed8a189413 0xafc09381fd0e5a))) (q (q (w 0xd6c4274a1981f6 0x345c1e6484f90ea 0x19943338827079b 0x68c4278896953f) (w 0x18454f8a191412 0x2a644bd8613152a 0x24941b786af11de 0x25841ca8985139e)) (q (w 0xe44698a8d12f2 0x15a42244395946e 0x15a601c88008893 0x242c2b482eb11dd) (w 0xe565468039072a 0x192448f856d0a21 0x1aec41588270da2 0x15a417d88ee909f))))))) (q (q (q (q (q (q (w 0xe5654683950072 0x1aec5bc834f0f99 0x1c0437b8925130a 0x27fa2b4c039072a) (w 0x25ec42889cf8bfe 0x25842688a2b0606 0x77c6a449ff8072 0x8d411883a700b2)) (q (w 0x166424a868f050e 0x363c3c087530faa 0x35ea0efc2050bfe 0x19641b28dab18fe) (w 0x1544515cabb1766 0x3a3c43a81a903be 0x3fc08080fd112e 0x25ec1f685ff134e))) (q (q (w 0x46c17e8a95036a 0x1bec4c286b90a12 0xc9c48589ff124a 0x28946a98da10a4a) (w 0x24f426886430c3a 0x26044b0839512fa 0xe44bb88d30ad2 0x1aec3108a6081fb)) (q (w 0x24944c28a0f054e 0x16f436487010dee 0x28ea0dac2bd0203 0x3f408089810c4a) (w 0xe5401c84d112ee 0x1a9417a88ee81fb 0xfb44fb810190a2 0xe446989610c0e)))) (q (q (q (w 0xaf64b5895283bf 0x242c35282e511dd 0xe5415e897b03be 0x77e01c898101fa) (w 0xc5413c8c7506bd 0x19a4377868b128e 0x152441384a70aee 0x283c35d8a21148e)) (q (w 0x77c49286f9130a 0x16f401c86c91302 0x209a0efc0fd072a 0x190c5128d53099a) (w 0x77c01c80fd072a 0x184224889684f3 0x14142d488510316 0xfb41af83170d72))) (q (q (w 0x12344bd8ac7049e 0x96c332827b0922 0x2614253868f0d0a 0x354c4278549104e) (w 0x2584321861d144a 0x77c07e88d3072a 0x77e01c8279124a 0x209c48f86bd0da1)) (q (w 0xa9c65f868f094e 0xe413cc6430c42 0xa9e0ef80fd072a 0x188441384a70739) (w 0x1be44c28a0f1442 0xe436482a7124a 0x77c07e83950b7a 0xe442780fc854f))))) (q (q (q (q (w 0x1fbc11c8b3e81fb 0x349426c897b07ce 0x31dc50787770d8e 0xc0449280fd130a) (w 0xc14485885101f6 0x77c153898105de 0x1b244b083950b7a 0x1ea448f40fd8072)) (q (w 0x250c2d2898083bf 0x393211cc03912f2 0x1bdc4c28e4b03d2 0x1eec50a41e992ee) (w 0x242c43a88ef0d72 0x39341768355069e 0x260431188d30826 0x1c6a153c0fd0072))) (q (q (w 0x2604153897b05ee 0x25dc07e823903d2 0x19ac74141e98072 0x2b1c40a8c74854f) (w 0x10e41f28029054e 0x20c43c584bd017e 0x12c02d83e71bc2 0x3ec1d189f7060e)) (q (w 0x249407e82cb040a 0x25e446985f90d76 0xe44bc8a5f0072 0x2fcc25e82a6857b) (w 0x77c02d85131062 0xd944858d511432 0x31e40ed81510cc6 0x1aec46982bd12f6)))) (q (q (q (w 0x1ae450a81af1426 0x26045b886fb130a 0x25dc38080fd0826 0x54601c81e9124a) (w 0x3a431c8e9105c5 0xa844f9891f0726 0x77e26885510a26 0x2fc444b855d0f79)) (q (w 0x21d46b480c903be 0x34ec69888c10d32 0x2de447783070e36 0x544510811d0c86) (w 0x1ae45098a15035e 0x26044c28b710d76 0x7a449287010df6 0xe44bb80fd0826))) (q (q (w 0x5441808a8c82a3 0x54401c8977036a 0x260417d84d4836b 0x6d4492870102a2) (w 0x1f3a0efc03912ee 0x7a607d80c91b5a 0x21d409f8c9d0829 0x23bc0ef8a2103d2)) (q (w 0x1aec17d88511216 0x26044c2830505de 0x6d449287010df6 0x54601c897702a2) (w 0x32320dac649123d 0x8e40efce4d0c76 0x5420f4c15101fa 0x1a1211cc039109e)))))) (q (q (q (q (q (w 0x177432c83e7120a 0xb5c3ba87ed18e2 0x12e43578a9501f6 0x8e44c2836f16e2) (w 0x14044bd85f9040a 0x104c4a189810c32 0x544469859101fa 0xe44bc81e9124a)) (q (w 0x1be453a89848473 0x8e448581e9124a 0x260211cc03902a2 0x54407e82391cd6) (w 0x19a441342398072 0x288425c861f0d0a 0x1b2437c8985141e 0x39444c042a18b7a))) (q (q (w 0x249411c82a18542 0x54407e803903d2 0x8e60e9807283d3 0x250c4c082fb08e9) (w 0xa9e0f4803912f2 0xa9c13c82a11249 0xe407e815103d2 0x33fc4ea8e7a81fb)) (q (w 0x7a61938a1a82a3 0x167a13cc8711aa9 0xeb2150c4990a6a 0x9e41b582a78512) (w 0xaf607d84d684f3 0x10c2153c371054d 0x190c0b58a590d22 0xe5614e824e862f)))) (q (q (q (w 0x14f21cec3911c9d 0x1545de43a39a8e 0x10c602a8708882b 0xeba224c9fd1811) (w 0x2c4223ac335051a 0x350c40244cd805e 0x2de429283270b3e 0x135632186bb1442)) (q (w 0x135626a8c730d69 0x134e1f384d30ed9 0x1c4a2b4c0fb1995 0x200a2d2c0cd0186) (w 0x1c5134619912a 0x118c22f85c48c77 0x1a161a78e4c88c7 0xaf2384c0070789))) (q (q (w 0xfb459c42bd8aa2 0x1db64c7878e8e37 0x331a3d4cbd710e1 0x3fc51e47bb8662) (w 0x20560618608900b 0x136e07c83f509b5 0x1ad22ecc7eb0bb1 0x3f43a747eb9b32)) (q (w 0x213e1b78bc08e9f 0xf3244ac4670dad 0x1c3c3b442498492 0xfd43f148c18526) (w 0x2972026c0f9009a 0x20143c0490586d2 0x17ac326824e928f 0x1a4436086c3186e))))) (q (q (q (q (w 0xe043318b910dd6 0x15cc16f86ec8703 0x254e351897c8c9b 0xbac47c86b112f9) (w 0x263c4a989b6931f 0x19945cc4915922a 0x263e0e785b092a7 0x16724eac6ab1305)) (q (w 0x12410f49f38362 0x2d0a4fbc5ed0bd6 0x1a44c040118022 0x1ae2034c53f0d7a) (w 0x1af429f86d10d06 0x1a629f85ad00d2 0x1a0e35e816b1285 0x1a0c03449ff8a7e))) (q (q (w 0x3f40e040698a7e 0x1a0e42787808383 0x20821ccc2830731 0x3242410c1ab0332) (w 0xe4478484f86a6 0x1ac44ba4a1391de 0x28de1768980944f 0x28da51dca1d0771)) (q (w 0x28de17288ef0d4a 0x1b6252fc6af1311 0x15c45004a61876a 0x29d635189569403) (w 0x217a546c4890d15 0x13d45fd4a998d46 0xb945194aad8ae2 0xf12519ca3705da)))) (q (q (q (w 0x2ab46188d59003e 0x15c427a84a107fa 0x28dc3518a32957f 0x13d42b88c869467) (w 0x30e401c891e946f 0x120400584109597 0x373c352808895a3 0x13e40e9830316da)) (q (w 0xc0c3528a848113 0x16c42b588c31ac2 0x11ea542c1d309f2 0x230c2b58a850966) (w 0x74c0448d610b62 0x12d448f408989f2 0xae62b882b8896b 0x3582044c2f50111))) (q (q (w 0x15ac03448c38966 0x2be62ba8118950b 0x22451984eb09de 0x2c5627a8a850e92) (w 0xf923e6c6a30f99 0xfc21b843d0c3e 0xfe56f800b0ae2 0x13d45428749162a)) (q (w 0x2b7c01f83c495bf 0xfe27a8a850e92 0xec21b83b517bd 0x100c27a8b67095a) (w 0x2c565dd86d095bf 0x15142018adf0c92 0xfe01f844509ea 0x462222c00d000e)))))))) (q (q (q (q (q (q (q (w 0x2c5e01f8adf8006 0x13c427785190b1d 0x4a400a84ce8b1f 0x28e43f08737019e) (w 0x4c09140158fae 0xfd45804013824e 0x2642ce43f58416 0x2f0439687d5024e)) (q (w 0x1334093409981f6 0x1cdc5e582d70026 0x110424d87e1165a 0x1d8439e80990ab2) (w 0xeb419b832d0516 0x3ec37f85290756 0x18342f5409981a6 0x1246b740d38b72))) (q (q (w 0x185c55e432d9b26 0xbc01885dc866f 0xb42017c037024e 0x1a6c275403184de) (w 0xf0c1e284ea806f 0x1ae465e84ea8937 0x213448644cd89ee 0x213635189248a53)) (q (w 0x225a55ec60d0b91 0x293c4bc4b1b98f6 0x2c9e0d58af0949f 0x6722b2c5651395) (w 0x25da107c0c9041e 0x8b446a4b338072 0x271a59cc8f1166b 0x15f423d4b4598f2)))) (q (q (q (w 0x1fba5a7c583169b 0x15cc55d4b618c86 0x2e1e1b786e096ff 0x172a1f5c3eb0839) (w 0x151c408441d8c9e 0x122c24886f09023 0x10442794491831a 0x1bb437786930cd2)) (q (w 0x2e2624084108de3 0x1b823d3c6ad0f4d 0xc3c35a4b8f86ea 0x2e660e28b6a861f) (w 0x103a5d5c1ab19d5 0x4542854487890e 0x2f5627b84ea977b 0x2f525eec0611afd))) (q (q (w 0x15c46684bed8ae6 0x2fce2b58cd097df 0x28425fcc4b10871 0x119444a4a11897e) (w 0x1941fc48958d22 0x2bc60d88af080cb 0x8da5fdc52f138d 0x14cc2cf44198832)) (q (w 0x101c4a945338932 0x9641328c0697fb 0x18745664c038486 0x302e2bf858a959b) (w 0x1c7e24e871f15e1 0x3056244848d09e1 0x2952385c0610e15 0x101c5a84c2f9ad6))))) (q (q (q (q (w 0xf6622983d896a3 0x2af2618c56b0b15 0x39346a94abd8b72 0x16e41b080d2986f) (w 0x30ee6bd89b286c3 0x1ba416f85e11705 0x1bba2f0c5730dda 0x29bc5f68c6305be)) (q (w 0x39a42f086930836 0x1bba2f0c57309ee 0x106c53782df099a 0x13362b984f70d26) (w 0x151c03080d5175d 0x16b44768b250a4a 0x12cc30e862911de 0x30540cc8c3108f6))) (q (q (w 0x1bb4374888b05be 0x2a5c47384cd055a 0x13dc16582f105da 0x2c1c17788c70ae6) (w 0xa9c63e8764855b 0x1d241fe8006899b 0x120c230847a8e93 0x141459845138a26)) (q (w 0x316e35688ee987f 0x3842639ca1311fd 0x27845e34c7f83a2 0x1d4e1f3875309e2) (w 0x139a5e3c62b060d 0x2d32273cbc10faa 0x19441c88bb31c9e 0x2bcc71a4b4d8c9e)))) (q (q (q (w 0xa1c0ee85ff152e 0x30b434785cd11da 0x21ac47b81970c3a 0x11ec232854b193e) (w 0x2f442be85131116 0xab44798bb31c9e 0x23945a682ef118e 0x2bce2328d62832f)) (q (w 0xf245a6c061140d 0x23b430e85cd152e 0x239417788c711de 0x320627d81409783) (w 0xc1a5e0ca131782 0x1874643c6b909fe 0xc1114c89844a 0x119450383e30096))) (q (q (w 0x173442285b90792 0x231c31283051c12 0x23bc1af825b1912 0x2f04165814f1902) (w 0x284c52386db1416 0x2bcc23d422391fe 0x88c5d98e4f0afa 0x23fc36d8a0b1426)) (q (w 0x88e47f8a4706fe 0x150c23d85830ce9 0x88c4358c9d15ae 0x1aec36d8a0b148e) (w 0x93a111c8ff1426 0x2ecc55d83150506 0x321c11e868e8ceb 0xd7c0cb82cb0c3a)))))) (q (q (q (q (q (w 0x152c28988ef172e 0x88c1308675169e 0x282c47f8a13148e 0x35a20cbce530db6) (w 0x2d3c2a5819706fe 0x291c11182610cea 0x284c36d8e531416 0x1894183419791fe)) (q (w 0x340c58382ad1c96 0x284c0cb88f3187e 0x38dc477419791fe 0x284a0cbc1970447) (w 0x8f647688ff185a 0x194a130c88d11fd 0xab60cb890106de 0x11ea1afc1af1239))) (q (q (w 0x144e34687f90956 0x204312c4b718d1 0x194e0db866d08f6 0x19dc2c2809115b9) (w 0xaa40db85130ca6 0x2c942fb8b368ceb 0x14946a9888d91ea 0x104c477862f15ae)) (q (w 0x2232476c8ff047a 0x14942a5847b027e 0x354c71b488d8826 0x1f843c483ab064e) (w 0x1bec47784130b3e 0x127447f81971202 0x37d4489491d847a 0x1e9407b8d0b0e6e)))) (q (q (q (w 0x2ad421282950abe 0xa5624e805d0df6 0x10961e48dfb1649 0x37ec347845f08f5) (w 0x17dc47a8a0d027e 0x223448e8425052a 0x17424e88ed052e 0x23a45678675104a)) (q (w 0x104c47785cf11f2 0x240437d839f047a 0x239431582ad032e 0xd7c182884505de) (w 0x4fe13088f111fe 0x49c091804f0e0d 0x350439684970026 0x2b6451e859d0b36))) (q (q (w 0x19d637d856301e6 0x127434686531049 0x23c4567823d092a 0x144a383c8ff04c2) (w 0x1e8420f46538ca6 0xafc09385d50e66 0x194c412805d052a 0x18bc21282970e0e)) (q (w 0x3a4567862b0a4a 0x211433a888b027e 0x23fc17788e5060a 0xd7c37d88ef1792) (w 0x104c156826111e2 0x23e40cb8901047a 0xd7c48e429591d2 0x19da14ac295055a))))) (q (q (q (q (w 0x1ec28986531852 0xa5441282a9036e 0x4fc0868113101a 0x222c31585cf159e) (w 0x239418288450cea 0x23bc5e488ff05de 0x984478835f0df6 0x65c480823d055a)) (q (w 0x38da09fc8e911f2 0x110c255854d11d6 0x2f8214ac8ef0b22 0xa5423d42ad896e) (w 0x19da14ac2a9055a 0x356c343841f9ad2 0xaa41568295089a 0x244a14ac5cf0b22))) (q (q (w 0xa54412849d16ae 0x21ac06a85311642 0x18ac1828845027e 0x23fc1cf86fb06be) (w 0x8f447781971202 0x43424d413f83de 0x11ea086c9490226 0x37020f7cc2b055a)) (q (w 0x167c292842507aa 0x1e94209805d093a 0xaa40f742958fc2 0x3dc3a8876a83df) (w 0xa3c1458241019e 0xeac5e58913024e 0x1e245968737137a 0x7bc412805d052a)))) (q (q (q (w 0x23e4474814f159e 0x17647b822511fe 0x33541e783c91095 0x31f443840cf8a62) (w 0xeac150859b17d6 0x1e244fe87d7137a 0x33c3df87b91472 0x222c02e886b0a62)) (q (w 0x23bc1b78bc90cea 0xc1442282ef11ca 0x186c47386fb06be 0x23a409f88f70602) (w 0x65c48088ff11f2 0x17613088f1047a 0x18447f8ce1019d 0x69402e88c7047a))) (q (q (w 0x231c0308ce0819f 0x107a09fc23d00ba 0x1a1c3478e71090a 0x306432b82870e16) (w 0x173409481dd0e66 0xf245928d530c3a 0x17fc590813f19aa 0x65c47f80cf0b9e)) (q (w 0x231c11e80610826 0x46c06a81a500ba 0x2a6a067c8ef10d6 0x2cc471b413f840a) (w 0x23c4067884509fe 0x30da067c8ef04c2 0x7be47f80cf06aa 0x150c14e816d08f5))))))) (q (q (q (q (q (q (w 0x149438f854b104a 0x287c30e832715ae 0x13fc42281af1aa6 0x33c02e88c70826) (w 0x23fc11e826111e2 0x24040f788e70df6 0x88c5988e53032e 0x17fc3fb85dc80bb)) (q (w 0x23d45da8c72819f 0x17602e88f318b6 0x23d20b6c6a911dd 0x17435386b90c3a) (w 0x7be0cc8ab0832f 0x1a4c20d8c6317d9 0x65a111c57309ee 0x5b402e419789ee))) (q (q (w 0x8f61ed8acc82db 0x2b6a015cb7b0055 0x161c1a840bb8176 0xa2e731842c84c3) (w 0x39d2147c8cf0dc5 0x12424342958ab6 0x18342dc80d30bda 0x12457d42a99ca2)) (q (w 0x323a024c5eb0bda 0x2e5c50e42ad895e 0x19146d3429b8536 0x26345f1841086bf) (w 0xf5608a84f2879f 0x107e02b804f1621 0x10966c9832d081d 0x121424080a313b1)))) (q (q (q (w 0x2660d7809888f7 0x12162b183730dc9 0x1672243ce4b1c9d 0x16ea289c5630336) (w 0x20c23845bb8886 0x160c55d408387ba 0x182c5fe43dd8cd2 0x175603183f88b9f)) (q (w 0x165a2eec1b71779 0x22fa2cbc55f092e 0x1ad230dc6f706de 0x72a329c6f712a2) (w 0x1aec28841cb990a 0x158624b85608a23 0x382233ac36f14ed 0xf8a383c5b90c22))) (q (q (w 0x211a012c02508d2 0x19212dc31504b6 0x181c35a40658962 0x1c3c3fa863e8963) (w 0x1d462028d708c7f 0x1c523b5c4c71545 0xa0c17147a585c2 0x103a3dcc21916ca)) (q (w 0x12243dfc00d172a 0x131400485b90bde 0x339400647f5898e 0x171c23383e30fef) (w 0x16e415a82c30b92 0x131c2628693000a 0xb743fa85ec856b 0x1efa15ac5b9056a))))) (q (q (q (q (w 0x17b41718489021e 0xc7c36280090bde 0x16e415782b50d3a 0x171c23387f6821f) (w 0x1e9416388870b92 0x1a7456d86c5021e 0x43e15785b9056a 0xad6492833910e9)) (q (w 0x16e410c8c95049d 0xb1c44842dd821e 0xabc05987b9049e 0xb22263c5b9021e) (w 0x99e0f885c704ce 0x382a3d2c6a91301 0x43c16e84c704ce 0x1eca087c2af0b72))) (q (q (w 0x131e3d782dd8d52 0x2e323dfc69f0f49 0x1134164824f0992 0x171c20788870c8e) (w 0x1fd600181f31aae 0x17123fbcb751385 0x190c74b86d51c46 0x17bc02387b9158e)) (q (w 0x32bc1578751043a 0xe43e946d58b72 0x1b5608786d50f5e 0x26143e9c6a31389) (w 0x225c35188a2901b 0x156c0d78a40904b 0x2604499899d10be 0x211617482e50d3e)))) (q (q (q (w 0x2034422869f1321 0x19cc20785ee908b 0xb24563821916ca 0xc0f98d57110e) (w 0x1b5615785b90daa 0xf0a422c8450fee 0x17ac5b2821d0fea 0x43c15785b90bda)) (q (w 0xf02423c6630feb 0x172401388870ea2 0xabc2dc81f104ce 0x19ec2d64267821e) (w 0x145422383e30b8a 0xc7c34e84c90a32 0xba4171850d108a 0x8742f7804705d6))) (q (q (w 0x43c15785b90ea2 0x43c26387f50cb2 0x99c423824f0daa 0x146428a85ac843b) (w 0x199433d869d000e 0xb24422850d0632 0x171c44382eb07c2 0xba40f98d570b92)) (q (w 0x16e41278847043a 0x99c3fa8659055e 0xf0c6ab840e843b 0x19cc3dc85ef008e) (w 0xabc2dc821d0432 0x35c210ec7f5021e 0x199400344c7881a 0xb72264c3c107c2)))))) (q (q (q (q (q (w 0x17140f987af0c86 0x93c59184c90b92 0x17bc2f5821904ce 0x874263810f055e) (w 0x2c8c74a42198b72 0x7cc2e483e1000e 0x43c15782670786 0x86420385b9098e)) (q (w 0x130c572410f843a 0x1c1f0841c8433 0x182c087421d83e6 0x7c41ac82c8821f) (w 0xb760cc886484cf 0x1076428803910a5 0x131e469803911a9 0x270a264c1f11b0d))) (q (q (w 0x1a8c47e450d8d56 0x260401c89908a33 0x11bc2348c9e8bdf 0x250c646896a88d3) (w 0x19ce0d18ad3050e 0x6ec5818a6b123d 0x27fc43a885b06b6 0x179434188970ce6)) (q (w 0x46c0e0803901fa 0xd3c52c893e8bcb 0xffc73e46738072 0x1854726862704be) (w 0x25ac4a143498692 0x209c29f84a70692 0xb2c17986730a8a 0xe408d81c1069e)))) (q (q (q (w 0x15b40da86d08693 0x1aec23b86e9104e 0xd2449285e5130a 0xe408d81c1153e) (w 0xae60ea82b8836b 0xd2620a89171621 0x190c6d387c316c1 0xd86306836087ff)) (q (w 0x1796321861f0b8d 0x62a313c0fb15e9 0x1a8c00846738276 0x140e28187ac8023) (w 0x16ba2bcc1c30af1 0x13d450045af8a92 0x1a0e30589528cf7 0xab236ac4c317e5))) (q (q (w 0x160c23d42ad8c3e 0x121637d848488f7 0x1242021c0fd0085 0x12a425a44918b12) (w 0x1c6e2ff871a896b 0x142a319c6330c7d 0x187c08e450b836e 0x18fe2ff870a823b)) (q (w 0x128a385c6f9170d 0x1c0445f44a38522 0x1e2e07d878a8ea3 0x2e7222ac45514ad) (w 0xde401847ad8e02 0x92e1dd824a8063 0xba1bcc1b10e3d 0x1acc008402f8bea))))) (q (q (q (q (w 0x218406888fe8e3f 0x1f0e1ed835e8f73 0x1a242f6827713ed 0x2116360895c8feb) (w 0x8be2a0856f045d 0x15be4bd85fd11a5 0x2e642ba894d0219 0x3042086c51f09ea)) (q (w 0x25e2423c4b3094e 0x37d2425c9890072 0x21ae094812701ee 0x157c6428441083e) (w 0x223624c899a9117 0x13c3898df51141 0x2a2a027c86b00ae 0x5d2435c1af01f6))) (q (q (w 0x1da448c54906b6 0x24ca450c0050012 0xe471448bf909a 0x183c1ef85c8918f) (w 0x183e5d08b788b93 0x102c34148cf8c86 0x102e2dc8acd0016 0x2e1a032c08100c9)) (q (w 0x1a0e0d1836f1886 0x7cc0f6817b0fe9 0x369c3f785b90bd6 0x69c2df417b8c16) (w 0x1fbe01c8a028b7f 0x25ea3c8c4bf0f21 0x23964c587f58072 0x1042473c57112bd)))) (q (q (q (w 0x16b420d84eb095a 0x1082474c6930886 0x1721ecc42307b2 0x1ac44c1442185fa) (w 0x264c2ba88a48847 0xaf2475c4dd1632 0x218447587770d8e 0x23ae3148b06857b)) (q (w 0xaec1658bc7160d 0x16d2476c39f0236 0x151c0e78dbb08f6 0x15cc27b898f0a82) (w 0x2ebc5988ba491e3 0x23ce27b897100c2 0x17417d88e111d6 0x64429288f59306))) (q (q (w 0x23de4c188830196 0x93c4c7864d0489 0xc8c05b8283028a 0x148c37486ed02fe) (w 0x36ec2c584c30d82 0x13dc2b985ad08f6 0x15cc27b89f0816f 0x16b425980b6828b)) (q (w 0xb2436e857309ee 0xc5402e82fb03f2 0x9141cb84230006 0x60416f83b30232) (w 0x4ac3768b310506 0xdc34984c50146 0x15cc27b84f117da 0x23cc06588828257))))))))) (q (q (q (q (q (q (q (q (w 0x16b447085250a8e 0x2c1c4c1867f0c56 0x6442b986e909ee 0x7e6211842082ff) (w 0x304c0bf424590c2 0x23da0bfc24509ee 0x51471982450846 0x178437781810232)) (q (w 0x29bc475841118c6 0x5fc349841b160e 0x15cc27b84430256 0x2d42095c2450236) (w 0x81416489b30d36 0xa4420c82bf03ba 0x17cc17d88e100b6 0x23b41b6805d160e))) (q (q (w 0x644122891b01e6 0x13dc6dd847b0b6a 0x20ec3bc88a50ae6 0x7340dd816702d2) (w 0x36ec49a847b0b6a 0x13dc2a088f11306 0x30c42a741458ae6 0x1d245ea416789ee)) (q (w 0x1bbc34986c10446 0x15cc58382df0dda 0xbdc211819682d3 0x68c47688f482ff) (w 0x260c065817f126a 0x220c0b381691236 0x5161228525028a 0x13dc0a280b70b61)))) (q (q (q (w 0x11842da40b78ae6 0x2dc09581458b62 0x269205bc4f70ae6 0x108c47f412b840a) (w 0x5a647082fb02cf 0x22920bfc36d142d 0x6062a8857b18ae 0x10820cbca431365)) (q (w 0x7e415e41cd8d62 0x65a0c0c181138e 0x21820cbc169139e 0x65e4c18197039a) (w 0x2cfc045821b15b9 0xf9c41d8a55185e 0x49c65881910356 0xe7c16587350d8e))) (q (q (w 0x73630685b901f6 0x49c70681911b21 0x32c420787cb0e6e 0x2cfc2f683e70912) (w 0x7343bb82d703fa 0xb2c26885b90c1a 0x3ec1b786db073e 0x26cc59d8a09114a)) (q (w 0x21844c189cf00c2 0x5a411281970a0a 0x10920c0c1810826 0x5a44e789b3002e) (w 0x6044e3841309a2 0x21820c0c6ad1356 0x1ab44d58181187e 0x10d42328af68303))))) (q (q (q (q (w 0x16c0d5847c832f 0x13c407482be839b 0x22945b585750322 0x33c57f849507ce) (w 0x26ac5d2820512da 0x2c1c5da89b30be6 0x21840b480611486 0x271c1b784f703f2)) (q (w 0x25c40c08993016e 0x33e3d189831cd6 0x25c40c088671325 0x1ddc61d89831cd6) (w 0x2dc4e3836f019e 0x39ac4b881811326 0x17205bc1691306 0x24d44c186b105ee))) (q (q (w 0xbac02e40b7816e 0x1ac405b80cf9236 0x16e426940b79306 0x1fd44a181698c22) (w 0x256c0b489b28303 0x136469288d30302 0x5a607d869f09ae 0x1cb439b87e10891)) (q (w 0x2dc35189c28303 0x157410188a483f3 0x1b1c41d84d7097a 0xb5c15f877700b6) (w 0x267c17b8935035e 0x246c10280fb03f2 0x36ea10dc01105d6 0x1a4428d8cff047a)))) (q (q (q (w 0xdb437786eb114a 0x141c430821b06ca 0x246c17b89350d72 0x250210dc01105d6) (w 0x220c31c82ad04b2 0x15442c08d4f1b76 0x1bb43488c948447 0xbac48d82231746)) (q (w 0x218417b8935035e 0x267c00886b90a0e 0x32cc4f6423d83f2 0x20ea122c0fb0aba) (w 0x173402d84331a22 0xd9432381f1057e 0x2294111823d1746 0x86c334866b048a))) (q (q (w 0x246c0d780fb040a 0x267c17b82eb126a 0x1ae4283886103f2 0x103c52a421b8022) (w 0x15442ad8b448447 0x8f600881f9133e 0x91600882fd0e09 0x16e4101858d15f9)) (q (w 0x271c2e08c790cc6 0x24d42848e2d097a 0x240c41d82f71486 0x3ec26b87cb0e6e) (w 0x184c11e824510c2 0x23840fc899f09a2 0x8f600889b30e0a 0x24d2122c3db17f1)))))) (q (q (q (q (q (w 0x86c4e38e2d05ee 0x440fc899f0c46 0x23844e789710e0a 0x2a720fccb3b047a) (w 0xbf4430421b8522 0x33c382801103f2 0x198c01540cf8022 0x1b042c086ec8057)) (q (w 0x33e35880ce83f3 0x1ac406782fb00b9 0xbf44e1405d8022 0x3b418740cf96ea) (w 0x1e2413c871117ae 0x1ad44058737082a 0x14c149423d8346 0x1c445eb87690f82))) (q (q (w 0x2b4c01888710e1e 0x3dc0768789165a 0x194c405832b066a 0x8f40d786b50c36) (w 0xd432980f70e02 0x1844e840318596 0x966354805c847b 0xe52149c55b0fc9)) (q (w 0x158c5e242ad854a 0x112215ec373033e 0xc8e3c087870fba 0x11021cac36f087d) (w 0xfa455c4397809e 0x134428443b3892e 0x103e3238d1087d3 0xe0220cc07f0ca9)))) (q (q (q (w 0x5b428c43818c16 0x1086012826a82db 0x4a409380f11be9 0x2f4c22087ab083e) (w 0x10d624b859c884b 0x155c44685610849 0x37e06f8152884b 0x10920a9c16d11dd)) (q (w 0x2f2c445416d8336 0x11266bc8802884b 0x25d223dc48b10b9 0x95423c447d8d46) (w 0x2edc1bb8d410b3a 0x1f74462848504e2 0x200c404878913fa 0x67c51686f91016))) (q (q (w 0xd0c369425586e6 0x1bbc12d868a84e3 0x30e42bb8669094e 0x190c5bc853f0a8a) (w 0x1f321a1c6bb02d6 0x151461c42e585ca 0xd3c0a944798a7e 0xdbc1028b9a890b)) (q (w 0x122e37e89828913 0x2fbc005449581fa 0x23ec0e544d38daa 0x1ad440487a30fba) (w 0x182c64a44d98dee 0xdd418945198b72 0xdd637b8bc48627 0x31c39b81d90859))))) (q (q (q (q (w 0x136425887c91016 0x136603081a50dee 0x260a28dc37b16b9 0x58c63445238a62) (w 0x62e04781b70316 0x153e37d81af02c1 0x31ba2abc6ff10d5 0x54a2b0c9890072)) (q (w 0x1ac44bc45778d62 0x163635781528b17 0xfda12cc03904b1 0x1fbc4b143f78f2a) (w 0x264c02e89828b63 0x178635489848b6b 0x16d2308c2f702a5 0xd8c523464d8d56))) (q (q (w 0x8ae115837f1652 0x1f3c43a83550c99 0x20c21b1c9750ab6 0x225c3968c59163e) (w 0xa3c526820d06ca 0x194e2ad80fb0de6 0x194c2da8e4d1001 0x19321b1c97506c6)) (q (w 0x242c1b189850456 0xbb418086b111a6 0x8ae3148cf50c22 0xdf41c18647180d) (w 0x1ac44b043638762 0x195633183608ca7 0x8ae11586530c21 0x184233fcb3112f1)))) (q (q (q (w 0x285459846dd8d62 0x8ac35988570dba 0x8ae30886af0606 0x140437ec6b112ed) (w 0x13dc2d847059826 0x16c45988a928b63 0x8ac382896112ca 0x1aac05b422b8c22)) (q (w 0x1c1646389768b63 0x3932387c6b11001 0x234a3b4c70f076a 0x1aa44bb47798d62) (w 0x1ae427d864c8f2b 0x8ac32987690c52 0x1da6358890a8457 0x2a2a3e7c6a90b69))) (q (q (w 0x8ac30847e58ab6 0xdec2b1828e8457 0x16141ea428f81e6 0x62424781848fdf) (w 0x20ee2b988b4891f 0x7e30a8401003d 0x1c7e428871f10a5 0x261242ec69f0b69)) (q (w 0x1aac0a9486b8d46 0x231e3518874918b 0x54a476c56b19bd 0x33c43048ef98ea) (w 0x14bc29b8874819f 0x23c635189768a6f 0x11f2479c74909e5 0x2ccc4c348f581fa))))))) (q (q (q (q (q (q (w 0xbdc1ff875491ef 0xffc0b547558602 0x321c19bc707066e 0x1c1e29487550c1a) (w 0x1c1a3aac3ff1449 0x13ec29447079066 0x242c7138ab70e0e 0x126024868c8e0f)) (q (w 0x11c0c645ab8b56 0xa9c6e382da808f 0x25c427d85b485b7 0x59e08781669067) (w 0x32462c10f1189 0x23140b3476b8ed6 0x59c177874082cf 0x24d20b3c707021e))) (q (q (w 0x13dc54247078d56 0xf861f080068e83 0x267a462c6a911a5 0x145465a48f9816e) (w 0x1aac47c45158d8a 0xd2668f83488d8b 0x23ee43a803910ed 0x23f62b18a3f1565)) (q (w 0x10b247fc22d02a5 0x24064b888a50336 0x1a489c2eb02a5 0x179a2a0c5470a82) (w 0x198c5bd45e78d52 0xbdc2c6491d8b82 0x59c3588a4e929b 0x59c3ec82eb02a6)))) (q (q (q (w 0x150c2a5891e82cf 0x1f66354897485d7 0x254643a80e31771 0xd824a9c2591329) (w 0xf244a7835f1ce6 0xf2464f894e92b7 0x25764338952929f 0x1ac44b5c2fd02a5)) (q (w 0xd146a98e30931b 0x218c11683610cce 0x54c4a984d1131a 0x263e4ae89a10d62) (w 0x1ac44cdc2fb02a5 0x263e4c788e3133f 0x199c4ad8b23049d 0x253c55e82650582))) (q (q (w 0x238c0308a070792 0x254c2dc836105f6 0x22144b986b102a6 0x218c4ae89a1131e) (w 0x2d02132cb41131a 0x254c13284fb0282 0xb06209822a84cb 0xf12132c2651309)) (q (w 0x18e09780df00c6 0x67206fc55309ad 0xc14428412f81f6 0xd861b68160833b) (w 0x2eca1e2c9fd170d 0xc6e2be82190636 0xaa20cec99f0339 0x59c16580490b4e))))) (q (q (q (q (w 0xaa655b860d0b72 0x214226bcaed10c1 0x219c20e45a78d5a 0x225a26bc85509ae) (w 0x1aa447c48678072 0x13fc4bb89870072 0x135c33784d71486 0x19be354893489af)) (q (w 0x221649389250072 0x290a4a7c6b11249 0x2576442895b89fe 0x25724c7c10717d1) (w 0x2ba40a9495d8606 0x25764ae884905ee 0x25aa2eac1bd0ba9 0xac13249a58d56))) (q (q (w 0x26964d28aec93a3 0x2a1c4ecc84b1355 0x1ffa4f8c9a512b6 0x93c67982b10a2a) (w 0xc1c6578ac71bd2 0x2eb400b86bb0ce2 0x215c43085b90c1a 0x6740b382cb13e2)) (q (w 0x26944ae839f09ae 0x26943cc8860802f 0xb2c183860d0b72 0x25741cf819d02ce) (w 0x1af435f8e428a2b 0x32bc26b8bad0a2a 0x6740b382cb060e 0x2694430895d073e)))) (q (q (q (w 0x2f7a28ac5b90c1a 0x193c56a8c9f0586 0x59c16583070a2a 0x21844ae839f033a) (w 0x215c30685b9134a 0x290c27f884a8a2b 0x19945d689ab0ce3 0x218628a84d7134a)) (q (w 0x23f637d819f11f9 0x26944d586710a29 0x27c627f8ab68ce3 0x20c24adc95b0a29) (w 0x225c3c485d50cea 0x327c526881b08be 0x25d4263864f1a96 0x1bec1b789a50b6a))) (q (q (w 0x14544ae801704ca 0x88c26b8bad0cb2 0x21840ce85b90c1a 0x2c23481670596) (w 0x59c165895b0446 0x18342dc8861033a 0x263428a40178ce2 0x5e28a88af002e)) (q (w 0x327a234c8af0a29 0xc2da83e30c86 0x67416584690446 0x111c2268167134a) (w 0x19c430685b9002e 0x5e28a867113e2 0x67600b82fd0b19 0x5e0ce85a7002d)))))) (q (q (q (q (q (w 0x67628384fb0839 0x1a0a111c6a91249 0x372447042fd8672 0x84e1068212888f) (w 0x249a234c5890dd1 0x232a17ec87705fa 0x2cd44c34447888e 0x3ec0d787e489af)) (q (w 0x265c11688d88a0f 0x7cc1f08abc8a2b 0x110424b878287c3 0xb2c01a804f1116) (w 0xa34266458d9792 0x1e1c5c786e5137a 0xd4396873513fa 0x13360d7836f0596))) (q (q (w 0x133421680ed0b19 0x25da266c1af06de 0x23822c6c9970d5a 0x19c646985d58d52) (w 0x222444b889f0999 0xb1c44347e5911e 0xb5c7338cb090c3 0x206c40b8b2d0f8a)) (q (w 0x5c07d836f170e 0x1f7c0b742d782ce 0x293416b814f18da 0x88a3e2c7d902ce) (w 0x2ec3e282fd05ae 0x19643328667049e 0x1704132851902ce 0x5c08d850910c2)))) (q (q (q (w 0x54c2dc860d1486 0xb2c2d582a88177 0xaa630685b902ce 0xb0c2e388b71579) (w 0xaa445e80bb0006 0xb2c17d875511f2 0x18342dc815302ce 0x290c00b811b0a12)) (q (w 0x249401c89268177 0xf9c0fe86268553 0xb5c32c80d30bda 0x261c2e0826506de) (w 0x59c05d85011252 0x18342dc8a43002e 0x290c27b87948177 0x13ec17d875511f2))) (q (q (w 0x2ee52181530176 0x34e52184f70b1a 0x1a5c16bc8bb057d 0xbf62f885eb03fa) (w 0x34c05d86ad0ac1 0xdbc48e82648ac3 0x23ea2d5c16706ca 0x286434881a31502)) (q (w 0x179c47c8a9f0092 0x16ac2518831097e 0x3ec0a982cb0c26 0x2584030816712ea) (w 0x5c52189770a02 0x12417d88d28093 0x2ec0698561124a 0x5fc44b404982a6))))) (q (q (q (q (w 0x1a444698b7d0af6 0x1bd413285c105f6 0x25844ba80fd11f2 0x24944bb850109ee) (w 0x290c0a9801702ce 0x34e35480bb8092 0x261c2808755044d 0x13ec3aa8e2e82ff)) (q (w 0x23e407e817f09ee 0x290c0a982fb01a6 0x54c17b80bb0092 0x2ee08d83e88093) (w 0x1242c88a43002e 0x184c4e840d38826 0x2b6c43089ea82ff 0x173c005840b068a))) (q (q (w 0x146412782b11646 0x14245d6866702a6 0x164452180170236 0x16e430984130092) (w 0x27c4e9893485ef 0x223c37d87e48ac3 0x2dcc2f182870ac2 0x11440fe82f70d26)) (q (w 0x2c59f846708be 0x59c308840d0816 0x2c8c1a286590b9e 0x5c08d85090562) (w 0x93c20985911486 0x2eb433381530a32 0x1d8a17bc5b90092 0x137c27183c315b6)))) (q (q (q (w 0x2c8c1f082f714aa 0x59c165824f0562 0x54c28c85b90c26 0x5c08d85090b9e) (w 0x199c20985911486 0x234a17bc049175a 0xf8611688d90d5a 0x5c024815305ee)) (q (w 0x1d541f042f781a6 0x104c024815305ee 0x1240bf801701a6 0x3cc48040d39336) (w 0x3ec4f2842c82ff 0x2ee20980ba85ef 0x238414386ff059d 0x7f407587f901e6))) (q (q (w 0x161c60e877f1112 0x135c270857d0b06 0x54c46581af0176 0x34c1b285911486) (w 0x59c30880171336 0x198c36d86550c26 0x1fe205dc04918f2 0x223c6f18829128a)) (q (w 0xbdc0d7819b035a 0x195433180bb045a 0x1240a986db18f2 0x184400b80d306ca) (w 0xa5205dc61302ce 0x33f456641ad8de6 0xac418e8b230f62 0x173c3338399068a)))))))) (q (q (q (q (q (q (q (w 0x8b449385b9175a 0x232c0b98935035a 0x1240a98191035e 0x59c165801706ca) (w 0x114421241ad84ca 0x206c3d88b2d0e6e 0x290437082b11646 0x249432c83991792)) (q (w 0x173c2dc8bad0de6 0x5cc493822d126a 0x54c01a892f1196 0xb2c00b83650092) (w 0x2ec0d6816704ca 0x5ce30880d31336 0x142214ac9eb1599 0x1dac31d42cf8986))) (q (q (w 0x6dc411812885ef 0x2b3414a8cfd017e 0x16e465a82cf05ee 0x1242c88a430236) (w 0xb2c1cd80170826 0x266c05d81ad02ce 0xc540a982b10c22 0xa56069831d063e)) (q (w 0xa54167c6a70a29 0xe645c3881b0e6e 0x16440a986590cca 0x266c0b382cb002e) (w 0x5cc37d861101a6 0xa5605d82650092 0x54c14a8bad059d 0x1244cd80170b22)))) (q (q (q (w 0x114417b8cb4852b 0x1334158831f1646 0x2eb44c186590732 0x264c11685cf0b72) (w 0x34c0a988e11376 0xb2c30880171336 0x9940b986fb02ce 0x5ce14a80490176)) (q (w 0x30ac2c2882305f9 0x8b43bf8b090cca 0x3ac3aa8d1d0a12 0x290c0a9811b02e6) (w 0xd9420980490b22 0xb2c1cd8613002e 0x266c05d81ad02ce 0x46c1f4861101a6))) (q (q (w 0x1242c88a43002e 0x46c28440bb8826 0x1242c88a43002e 0x21fc26640d38826) (w 0x167c19c82b50932 0x20643c487dd0756 0x2a9c29b8b871036 0xf2c266417386de)) (q (w 0x220c4dd8983140e 0x9920b9c06102e6 0x59c0b981ad8caa 0x196400b86110176) (w 0x104c3aa8049175a 0x5c06984d1045a 0x2c8a0b9c04902a6 0x1bec0d642958562))))) (q (q (q (q (w 0x34c268822d02e6 0x5ce0248153002e 0xd7c3d88295049d 0x2af40f886650cce) (w 0x21bc4928a070792 0x8b42dc8bad02e6 0x184405d815300c2 0x34c2688049002e)) (q (w 0x111c341826482e7 0x2eb43aa85c10cb2 0x232c00b81670b72 0x1ab428a41ad90d2) (w 0x16440a981ad052b 0x134400b86110826 0x5cc46980490176 0x1d5414a40bb81a6))) (q (q (w 0x234c05d86ff11c2 0x34c26881731196 0x1844209859102a6 0x2ee4cd8049002e) (w 0x35c418828719b1 0x198c01583650132 0xb2c01a829304ca 0x184c00b81670092)) (q (w 0x258427d897512fa 0x35a015ca430176 0x59c331868d050e 0x2663098049002e) (w 0x14941f3832718bd 0x9941098d970a9e 0x128c41884bd0132 0x3ec01589830b56)))) (q (q (q (w 0x234c4b084fb12ea 0x5c02481af02ce 0x8ac492899b0c26 0x8b2015ca430176) (w 0x1954469898301fa 0xac37f86fb04ca 0x54c00b89251336 0xae05d822b0092)) (q (w 0x5c59a822d1941 0x2ec0248a4302a6 0x1e643338df08133 0x2642dc8bad0a32) (w 0x54c01c861305f6 0x20ca024c02b0092 0x290c05d80490d52 0x13ec4ba402b8056))) (q (q (w 0x116c2cd404992c2 0x10c35880488133 0xac00b811b0576 0x104c19b8754802f) (w 0x1ac40158801002e 0x1cd409240178056 0x2b6428940438eee 0x12d441385b68177)) (q (w 0x2f72069c1d50572 0x59e0798b1913c6 0x1daa00bc0171485 0x5c2114173856e) (w 0x5e01586ab0056 0x3232015ca8f12c1 0x207a0d6c0fd1656 0xab43be42138346)))))) (q (q (q (q (q (w 0x9961a68152845b 0x54a14ac6dd11a5 0x1a8c46942b78ef2 0xb3e35188de8573) (w 0xa5417dc2b911bd 0xc561fe898e85fb 0x1da033c3fd00cd 0x95218ec0a70efa)) (q (w 0x2ed44b442558ac6 0x3f4338431f91a6 0x29f218fc31f11aa 0x27944f7434d8966) (w 0xbf4465435f86f6 0xc7e18f82fa85fb 0xc7c46b870105f9 0x19ac66486ea85fb))) (q (q (w 0xe6456385768733 0x234c67986bb08c2 0x1bec471864913f6 0xc7c46b82951196) (w 0xada1cdc2fd11be 0x2aec5d98283158e 0x23541ee877f0afa 0x232c37d88e301fa)) (q (w 0x235c17e88df052a 0xc6c12742b7863e 0xadc6a98c25158a 0x15f45d98abb0506) (w 0x238c1ee80170efe 0xa544658c2d0df6 0xbf446f831f11ae 0xade1cd80fd11aa)))) (q (q (q (w 0x232c15b86ff11c1 0x235c17e88df052a 0x161c0be42b7863e 0x386070815282fb) (w 0x18e39180630495 0x92e226857d079d 0x7e2159c2b302a5 0x3f435a42fd8726)) (q (w 0xc7e17a87cc8637 0x3ec61181b511ed 0x134418f841d0737 0xc6e18d880313b6) (w 0x193c17588270995 0x288c5238e4f1766 0xd3c18d89851c96 0xc6e35187cd1286))) (q (q (w 0x250a1e7c34f0f99 0xfa64b083e19c9a 0x40601c81930201 0xd943708cf90fd5) (w 0x316459689fd130a 0x20c440588030f2e 0x107407d81a10d6a 0x225c07e84d1063e)) (q (w 0x2392080c0390202 0xf3c26881010636 0xd5452c89428203 0xe426888fb10b6) (w 0x103607f89a68817 0x15bc10284490d69 0x234c07e81b512f6 0x1f3401c82f5083a))))) (q (q (q (q (w 0x36941dc442589a2 0x23dc48188310556 0xbd420e80fb084a 0x2cb439b87cd069e) (w 0x109601c88d309a2 0x12c40a9868512c1 0xe407e86a51286 0xe446984251016)) (q (w 0x111e1798152884b 0x814224445b8d4a 0x15a40a982f311a6 0x202c39b840b0202) (w 0x1ad4401820d11ee 0x25ec01c80fd09a2 0x175c22441018072 0x27f408082a90e16))) (q (q (w 0x134435a87eb1006 0x40601c897b01fa 0x376463283470f99 0x134431b88f7191a) (w 0x83422d82a8841b 0x4042b785f51096 0x40601c84d112f6 0x4040e0834f07c1)) (q (w 0x1b1c1cd41c18236 0xaa41b782d30eee 0x40407d84d10382 0xe453984248203) (w 0xbd40a941c1873e 0xb4e1e783e0841b 0x3674472861502b1 0xdbc07e84d10d6a)))) (q (q (q (w 0x225c4a385be85e7 0x16dc63f81bf1062 0x6b449f41bf86de 0x6540d6c8050f02) (w 0x6fc4138503112e 0x28c425c81c910ea 0xaa41b782f311ee 0x3f426888d305a6)) (q (w 0xe408088510826 0x225c0c881ac837f 0x404428823f00e6 0x1ce1b781bf0072) (w 0x25ec6a585d71591 0x5646b989db13fa 0x1cc47b86b51006 0xe407e84d106de))) (q (q (w 0x2132039c1bf0c5a 0x21440df807305fe 0x247a039c0390202 0x31a456b41ad9a6a) (w 0x8bc48f8a6b0102 0x216c0e184bf1606 0xd5c0a941bf829e 0x8fe16481528393)) (q (w 0x54a071c0e302a5 0x36c0a940dd81ba 0xb16162815281b7 0x54a163c2c702a5) (w 0xb9c0a942c985f2 0xb9e174815285a7 0x54a157c2af02a5 0xd1c0a942b18562))))))) (q (q (q (q (w 0x7b60f6815285d3 0x54a0f8c1f102a5 0xaec18441f383e6 0xbd615d830685e7) (w 0x7ea0fac2bb03e9 0xaec1a541fb8576 0xb0e161815285f3 0x54a17fc35b02a5)) (q (w 0xd140a9430786b2 0xd1656381528613 0x54a1a3cbc302a5 0x309c0a9434b9882) (w 0xd5e6338152869f 0x54a075c0eb02a5 0x320c0a943599446 0xe6e5ff815286b7))) (q (q (w 0x54a1e7cbf502a5 0x2a040a943e18c82 0x109653281528817 0x54a224ca2f02a5) (w 0x25140a944678e2a 0x4c609881528947 0x54a261c2bb1ad1 0xaec06a44cd9b0a)) (q (w 0x135e4a0815281ab 0x54a011c02302a5 0x397c0a944df9baa 0xe361c6815289c3) (w 0x54a271cd5702a5 0x2e40a944fb93ea 0x47608e81528173 0x54a281c2bb0e9d)))) (q (w 0x9240a945138e86 0xf361e681528493 0x1ee2087c10f02a5 0x8740a942bb8576) (w 0x145664a8152843b 0x54a133c26702a5 0x5ec0a944c98992 0x153e448815282f7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(8,16643711061),(9,1261025489527685125),(10,13023815693936053395461),(11,2040039),(13,515044718053547161499015979150),(15,8523368657784785150085),(16,66800826099900788803485832),(17,76472970819325192528101428),(18,13423386765),(21,1121523865664258120),(23,886449697400281292996817920007),(24,2576165633193640785307732891901977),(26,1491011),(27,999917878962077875),(28,16979255381),(31,76472860093842898354847876),(33,1400633229484130312),(35,67102725648525156399825031),(36,1121515609998917704),(38,31133308234798268361678855),(39,1012719580079089380500709834777),(46,138546787311701),(49,38219686411665389194155528105957163153),(50,61964864567030738534408327),(51,65289927291497307480203399),(52,1139534415682822360),(55,1031448023216103557),(57,76471974253766606649483319),(60,2150158270771006118234128973406212),(65,71334740861516989435453573),(67,9335178504569244393604),(68,1139534415212847257),(70,4422080338314117699579800034803847),(76,316951037510550711913650044960),(78,227052842434582),(79,4685968444011913281567),(81,140203706269907),(87,28412155085388391460806675),(91,138555177050236),(92,1148557008704036916),(93,316951037030921847499724677145),(98,13208945173718607781929),(103,138550612819992),(105,626465669999509053857363796052),(106,702645110458195989),(107,316941969718209242021455331353),(108,28412966809682178847457300),(109,84122639949876),(110,86321663205428),(111,1540284404982276118),(112,86321931657268),(113,86321663090740),(115,6715317457704702353462),(117,139101979516980),(126,16979599447),(128,76471974253766605508370457),(129,212945636025492529259076435972),(134,8523409190180961656991),(135,127008962437172),(142,1148557008569966644),(149,11474343244838134538281),(151,84628017399257081986621460),(152,1139536614906896436),(159,316951037252152160999459594272),(160,136904567357641),(162,1013431976446238880),(166,5152281742740121750094793346826382),(168,140201625485471),(169,1474612),(170,96718788354523707256053781),(172,7647042894575097187513856241942583),(173,240186059803931909357631078412),(176,38688024583653881769361430),(178,1176501089039917271056484411686916),(179,314462462345625762575249825817),(180,6937351643846444375914259958530073),(181,139105000005852),(182,58491711206170011045814550334584119321),(185,1017926779175133331),(189,8781713155606768435252),(190,140202162356383),(191,46528091514915948631836379312331939865),(192,10367646700002570002464),(197,549708248595942827329437540497),(199,139654956302423),(203,70126110248360382553465030),(206,1139547609486663704),(214,68010268689589597321273428),(218,76473081499763791563776025),(223,9335065898634903167060),(224,626455996747993950992930103351),(228,103915459944500),(229,539065757831043960501898676989326791016477),(230,257511174986999934456344789009),(236,14647012062339038109700),(237,140204712976574),(239,1139536614907257025),(243,49187358565167906820731697376048496644),(244,140204712886333),(246,125905424130100),(247,96718788507646093647142937),(248,125905692565556),(249,125905155432500),(250,774711505958502453),(251,9261089779952412516502),(252,140202430939295),(253,1026913085091250229),(257,9408911461860494270609),(262,12953264180),(263,255041944922882352690147565590),(265,702640711069343769),(268,1139534965237276850),(269,2596405940442917323033768846565384),(270,76473007717344430653481012),(273,12885925952),(275,15302574166),(277,16711688264),(278,7674683292164526555269),(279,1013430326641549469),(284,1013420430030348441),(285,1697913688528707625),(286,2596388618048186468677241691906068),(287,846774597487591476),(288,307041168527758110209454997532),(290,70126147069782688925884552),(291,89464347903039054343864345),(292,139102986395700),(293,9408875425917187055816),(294,316951037916410611678642102313),(295,12483674284),(297,792374717153412948367394471956),(298,933445177480538992479193014303),(299,31133566412661804285370376),(300,712789),(301,12819341489),(303,127007486189734),(304,1148536115432775837),(306,106115556941876),(307,9335083923479846879284),(312,9335178530960208158913),(314,1648378493358686257),(316,8194885800189954724826600075165725),(325,22064925534483568079872022),(327,4722938493352326455321),(329,38388006895679900658098201),(330,136902151045160),(332,106115355779217),(333,139103590424753),(336,106390194929461736971173917),(339,96718788507646093580116000),(340,139102583783488),(342,12483698833),(343,12282388532),(344,12550823988),(345,12013690932),(346,864776898751397949),(347,11275345960),(348,11275280424),(349,9297843628468399939605),(350,4722938493354809761823),(351,18740379517029239962648584),(352,16711753921),(353,12684927028),(354,12684795956),(355,11074183220),(356,11342651444),(358,10330505479785952755729),(359,136350716829736),(361,12282306612),(363,36890438121090861197796418195944579080),(365,8194885800190729672730778962042912),(366,5829873724570430832665),(370,12953510009),(371,12282175540),(372,139100906020916),(373,1139532215585316948),(377,1116992774421545013),(378,864791195288797237),(379,68312352539015470499979442),(380,1135012671898484789),(381,16644374568),(382,140202430881951),(383,139100905775156),(387,139100905906228),(388,103915527053364),(390,1004420922860011550),(391,38690090808125926412566548),(393,15385156547615750807578),(394,7969961827575354613913),(395,9335097462319429984424),(397,76473081355648604629033015),(398,4219236426774196490002951008534662),(399,12953264249),(400,7563957791726800871560),(401,11843386225899334131744),(406,140203236565127),(411,1139537714687312041),(413,11363433064927097757716),(415,106390195064580722116526109),(416,1035941177416278183),(417,9408979014206778687574),(418,139100905914420),(419,968361341596360756),(420,65969876568185734030741041998471602201),(421,1148557008100057140),(422,1139534415682797773),(423,140204712501300),(424,1148539963723473053),(427,1148557007630098484),(428,1148557007965921332),(429,9408839380623667994676),(431,314458834903976032447911608337),(432,38688024574643932192038934),(433,76775349870732975155962015),(442,38387859321731161084379168),(443,14093889002891697938463),(444,316941969902712713205172740113),(446,106115691282591),(447,140204712665277),(448,1148544913941995703),(450,66796287786463161051414536),(454,1148557008703840308),(456,140200551833772),(458,792320315454780923693266034717),(459,381133865048022566926482104952647709884441),(460,1148555359772344495),(461,9335043399328933773364),(462,1148557007093424300),(465,2515281262251981731506388558430236),(473,2596405950115504678759645254516744),(477,972895731106570390),(479,1540300898059345987),(480,108311694327940),(481,109411205955716),(482,15237587135462763929655),(483,124804368744580),(486,139102986289204),(487,1139542110049198132),(489,1040449724912705683),(490,8191322758108935544991),(491,65894058146376852752597022),(492,6653432566578965862610439078215684),(494,140204712845519),(496,1148557006153965620),(497,112163609419908),(498,125358017388676),(500,9334921799387329495112),(501,99135754595081671299113028),(503,3468379739159299039239),(506,3837386685925652897799),(507,14942250052158476574726),(508,62870046294216368882516103),(509,19647073881740212246355976),(511,1139537714687484104),(517,1139548159778988084),(518,3800421132487614603295),(519,1044961021591396497),(520,1035941177416278150),(522,10330361346456203501573),(523,1139531664957104285),(524,7674624745370176069774),(525,1130525566757953671),(526,139102583455768),(527,14647043593583743614985),(528,71334002942205097625886884),(529,16912449589),(530,1139548159443738676),(531,136354743648309),(534,10330505466592283009046),(536,10330415394599735599109),(538,106390194929471083222999072),(541,2596462895357311828762590961721369),(543,96718788372538105765789725),(544,15053020595190753755202),(546,626465669999504545310672756929),(547,12953395252),(548,968358592548855860),(549,113809252466820),(551,11843246591219194896409),(554,2515281262251981731508037960089628),(556,38688836253903923871735833),(557,12953395321),(558,126034501605920164077404172),(561,1044961022799651021),(563,7748326147773932134452),(564,1148555359906554015),(570,96718788228411921164140573),(571,1148557008704381135),(572,9335065932723589333078),(573,126457260597391),(574,14362288214),(575,886471458323293278057397870624),(578,139101174472756),(579,1148557008570015937),(580,316951037510582242057031966761),(581,1134978032718323796),(583,7637807818416556556438),(584,77076954032733892203765910),(586,581030878894547028),(589,8191327264453851922564),(591,14942227534160608165904),(593,9408636702147627589684),(594,71939277553794800009076881),(600,1693423836756254761),(602,1013429776952729684),(605,74959046177398833338679416),(608,1130507972356915350),(609,864795044049289269),(611,139102583586856),(612,9335083949869669654580),(613,1008928926910218396),(614,77078356052838589326934068),(617,8302007728900404772999),(618,42374274389747311275926969380128694304),(619,9408623198495705374772),(620,172883549119465925126365042250046454865945),(621,12618036868861837647879),(622,11437553330685716389913),(623,9408979012007419437108),(624,631425893043243255935704416308),(625,8560320698774203703348),(627,316941969902775761950352859161),(637,1139536614974103604),(641,1139537705760907317),(643,316951037030912844148962156569),(645,67102135271649454511538321),(646,138555109081141),(648,140204712902876),(649,1139537714687057972),(650,1044961022799355956),(652,127008962420909),(653,93696436957029484206481433),(655,1040455223679312073),(656,140204712779935),(657,1134975282328608797),(659,9150598491985956544632),(660,139102583701558),(665,106390195055573521922596896),(667,85770296369245),(669,125359358738485),(672,1013431426018943109),(679,76472859846120726573711412),(683,309514329740872988338499805209),(690,12618144960200965808201),(691,702645111263600673),(700,8301967182756440096913),(709,15301640245),(710,15302656096),(711,628941247772833425907936116886),(713,316941969976585257892931043360),(715,106390195064580722184020041),(722,15089733919008555704326),(723,10201374744),(727,1139534415682314385),(728,138555177050165),(730,16913186940),(733,1144037465621373086),(740,8523427210626784854149),(743,127008962699471),(744,1148557006959206557),(746,138549740085288),(748,14130701413602044862537),(750,67103315912816914783772817),(752,17046683773),(754,1139536614974365860),(755,1867901),(756,139653278580789),(759,139104865665144),(768,1026930674324283476),(772,3468379716618840866835),(775,9335115476716328812708),(776,16711688244),(780,1697908742404104217),(781,314473343821889584590508974105),(786,7563953288127307718796),(791,139102986289309),(793,4575283477618826264620),(795,38387195238940657437827097),(796,125907840344228),(798,8215069155850231684807248299835396),(799,89464311009554755215458329),(806,16913186869),(809,13422362677),(811,3481897),(816,93998705134287252797775901),(823,138551350698048),(824,16912810024),(825,67102393593621030745907342),(826,792320315454780923692930375697),(827,1144045712428351662),(829,1013430876867518665),(830,136352327442496),(831,136903693992020),(833,316951037510406578031393218585),(859,18135842811238431282331656),(866,138555175993397),(867,3514711),(874,1013430327178879111),(879,14093889002892302229583),(888,631418941461494533986939224198),(894,15033172021),(897,1751936540138848260),(898,15033172055),(899,138551350526005),(900,8043730788922128744582),(902,3449113),(903,1867829),(904,1823994134176776196),(905,1842008532686258180),(907,1878051627853185044),(908,3210012722241076404244),(909,99135717629532080812924953),(910,3468379737512246435871),(911,117657945710616),(912,96718788228421268288020505),(914,3481873),(915,6004316231099598000573751083728900),(916,13208337187766832390185),(917,9297978721614351212598),(920,2629913),(922,3514649),(923,3547417),(925,3416349),(926,1842030525603495980),(927,1013428127148531847),(928,1139547610023682263),(932,981902929958609095),(934,3350821),(936,36573843402994766265679897),(937,735403486688466248008510922790),(939,3449129),(940,507587455961990950708201242668),(942,3547433),(943,1612345848116158543),(944,1783483730447679532),(946,1819512527466643500),(947,9150598493085333971064),(948,12214255669),(950,11990775497364351410180),(951,31434358953969869062979592),(953,2810167),(956,11274723368),(957,14942340130748496445506),(961,316951037510550711912844738592),(964,3547457),(965,3209981187697835974676),(966,3318085),(968,8301823051074750234764),(969,983009019136208714960300400665),(970,15033409632),(973,140204712640623),(974,125357210992693),(975,12214640694),(976,3481929),(977,3514697),(978,16644022392),(979,1026900988382969941),(980,2150098845719558013830939430526982),(981,14610298737421724516418),(982,36573843402994766265581600),(983,80273342496852),(984,981897982156210240),(985,1134987379439861884),(986,262470492148165809933201719312),(987,1143994578694602878),(989,96718788228421267818274845),(990,28412966787175725985407001),(991,2031741),(992,38690090808125926412550152),(993,127008962617545),(995,2596329188160407874007276720431124),(996,38690090668519286236192788),(999,16913186901),(1001,139654620758101),(1005,26297272838392927807053849),(1006,3514721),(1009,28412966809682178847457288),(1011,125354526810136),(1012,1139540463332327612),(1013,38690090808156166002499609),(1014,3481959),(1015,7933045821429597528223),(1017,122105418783588687511167017),(1018,139103656788055),(1019,16913465468),(1021,1035947774888738918),(1023,981897982155882520),(1024,15301509173),(1026,15237582609869884022815),(1027,1121524412534521910),(1030,17047683198),(1031,1117012568181407864),(1032,68010268680581851062206621),(1033,316951037510537185169835950112),(1034,3468379728164182761491),(1040,711647910324084761),(1042,16644292638),(1043,1139534415615606868),(1045,140204712927439),(1046,1860034479222349855),(1047,900803498021822473),(1051,15089914069593136472110),(1053,1148541614467506348),(1056,1071983720276877513),(1058,140203236532443),(1059,1026944424730042468),(1061,139103523487844),(1062,12885893184),(1063,139102986444973),(1069,1139534415614607388),(1070,16913186937),(1075,139098824826910),(1077,17046683769),(1078,131405532577964),(1080,14905446628856040898589),(1086,1144050657679908961),(1090,14362869824),(1094,106390194929466135286456352),(1097,9335065915675252523038),(1098,1139535514053419196),(1104,900812294652584073),(1107,8449622213886123122823),(1108,1130525566690705558),(1109,125354794983452),(1110,71335183677949800816607364),(1112,125357211459648),(1113,106393626131956834530500640),(1114,140202632208556),(1116,38688024583643434395533329),(1119,16644571200),(1120,32038674262801896899411984),(1121,8302025743298578620569),(1122,11275313192),(1123,10469974044),(1126,576527277656399913),(1127,1139536612960993444),(1134,2150098845719447346883892655210500),(1138,139103657705574),(1139,1013430876934693071),(1140,621515421257923492424256774349),(1141,136904298913993),(1142,1013430877136019657),(1143,1139548157161881652),(1144,15033376864),(1145,67103426737417438858125462),(1146,139102583267449),(1147,139103255052384),(1148,138555176222816),(1149,139102583488540),(1150,4685909887870908629023),(1151,8412152194057900466201),(1154,21103644591356310488466182758950354988),(1155,572004986129932319),(1161,16711606324),(1162,876598),(1163,10330568516987066195975),(1167,119860593524820),(1168,38690090808144070837764128),(1176,14093889002892771729467),(1181,12618144956902162227225),(1183,15301812308),(1185,1867897),(1188,8523395679932774531204),(1189,77078356052838589796892830),(1190,16711688293),(1191,12885426229),(1192,815233455163605020),(1193,139652339056725),(1195,1116972980930379896),(1199,1013431976714764495),(1204,125355600551976),(1205,16711360564),(1206,99135754491495030840434713),(1215,1148557008301383839),(1229,16711491636),(1231,16711491669),(1238,11474370266437979136041),(1239,14905541226988472623148),(1242,1062972121566273712),(1244,1139540463197888669),(1247,84628017435291377369079833),(1248,1148557008301441183),(1252,262470492295739760873408970758),(1253,1540287703718486089),(1254,3837386676580274069545),(1255,3800421132487614603289),(1257,38388006895662306659917849),(1258,16912121909),(1259,140201625657503),(1260,125358687879268),(1261,3383639),(1262,2810185),(1263,1139548709803647145),(1264,3383607),(1265,2547993),(1266,154485544902678),(1267,2287643980713353723924),(1268,118854636663162253121731854344),(1270,11437274089914821238809),(1271,10330505459994743455761),(1273,106390194929471083290042385),(1276,1396163717401862175),(1277,140204713017564),(1278,3383679),(1279,139103322202233),(1282,1013428127551529110),(1283,3579051193653321211912),(1287,130300450209876),(1288,1013430876934512785),(1290,977347095474798616),(1293,140204712886460),(1296,140204712960220),(1298,1139547610292125864),(1299,14362001461),(1300,3210026233039891406868),(1301,631425892784457365211687870505),(1302,38387859308204417270284320),(1305,1581239),(1306,1148555358362935455),(1307,1013428127551529120),(1308,3416405),(1309,9335083931727325266080),(1314,84120693014568),(1315,140204713017532),(1316,8191327264457543114887),(1317,14093889002891697987639),(1319,136904499978324),(1320,1139540462795194525),(1321,67101249760377172994998414),(1324,139103590645948),(1325,139104060145843),(1326,262470492037476332793191841836),(1327,125358687567925),(1328,1139540462862344353),(1329,968384434159108228),(1331,3416373),(1332,139102986543292),(1333,139101979771037),(1334,7969961829224622055559),(1335,9408852906269715611798),(1336,9297843613625530097688),(1338,1116972980930379861),(1339,96718788372538105765634065),(1340,3383655),(1341,1139541563179573456),(1342,9335065933273479381197),(1343,154487222747158),(1345,1144045712428294318),(1346,1139534415481471191),(1348,16644866132),(1350,1062963875161890992),(1351,136904768757961),(1352,5172583969358076896419974768468118),(1353,125357747929141),(1354,136894835228696),(1355,136892821962776),(1356,136349643087896),(1357,38690311993429820635922464),(1358,2596405940442917354560615908376584),(1359,9335128988616668651604),(1360,711652310518341665),(1362,8560262140434176311432),(1363,864776896871931929),(1364,9335115471767049961629),(1365,13023977812529536008224),(1366,1013428127752904905),(1367,981889732597473426),(1372,2596405950115504647231149126713352),(1373,140204713033950),(1375,8560302678328783478967),(1376,4722938491703528972326),(1377,89464348038143194538647559),(1378,15436906723),(1381,1139530566855147724),(1383,1139531116677685405),(1384,8486484173537817460935),(1385,96718788507646094117044256),(1387,139100905914525),(1390,5152281742740121736583994464714894),(1391,6715326495144419672197),(1392,1148538315932745878),(1393,871548175516229443590220685337),(1395,12214837302),(1396,10200981528),(1397,316941969976585257893065359392),(1398,10201571352),(1399,17046683701),(1400,96718788372538105631416337),(1404,557140423225784329681402740870),(1407,38385793097212930845515784),(1408,31435871731111196889497625),(1409,1013430876330262687),(1410,1337586683192967176),(1411,136904768757975),(1413,89464347903039054343880729),(1414,6715317487940734992405),(1415,7674633752569565028488),(1416,1787965337157812228),(1417,9335079443514820132892),(1418,76473265944738765915865238),(1419,42041399441233758642840394191246385298),(1421,5829743137776845987900),(1422,1950076232515354632),(1423,10330613552982870114321),(1425,1017933926738911410),(1427,96718788228420167501291537),(1428,140204713033918),(1430,3547447),(1431,238048428613670),(1432,16711983320),(1436,68916667681155480130322457),(1438,2150128559605231334346751075393563),(1440,139653278580821),(1441,138555109081173),(1443,1139538264443338916),(1444,71333560125763489279221905),(1445,1445725303736819750),(1446,29319587400947447055491097),(1448,8523409190731657134287),(1449,1013430327178879174),(1450,9150553435095270719608),(1452,316941969902744220258273493000),(1453,9335097462319832858797),(1454,93695551328666361425813529),(1455,711616575517696023),(1456,139103724937380),(1457,1148555358832525471),(1459,9335065929974206242976),(1460,440756830163169145189180882972),(1461,8302007728900270194847),(1462,1013428677844263072),(1463,8302021240249377882269),(1464,136904834711624),(1467,2064505),(1468,139105000005820),(1471,1148557009174143191),(1472,74959267587872811111186552),(1473,9408852906269715513494),(1474,1040457422434017446),(1475,14093889002892771729463),(1476,1035942826683719814),(1477,5030552625516973389041000359534712),(1479,14093889002892771680311),(1480,140203236270257),(1481,85772108734599),(1483,139101174472878),(1484,8302007728900270465183),(1487,140202632265900),(1488,1130533264211607716),(1491,11437373174605322436639),(1492,38388006751549868504039456),(1493,10330469437794794242065),(1495,27808430103891370167140360),(1496,3579051193653321211926),(1497,140204712902846),(1498,136904567431383),(1499,14093889002891899527230),(1501,1130522268155822230),(1503,13208364209916567019561),(1506,38690312137563702892675104),(1508,38690312137562053155471392),(1509,1396149973036507155),(1510,9150589481488032718968),(1511,106390195064580722116960288),(1512,1148557007630352543),(1515,14942159953224739758086),(1516,7969916788280344584325),(1517,9150553421901131186296),(1519,139101979844796),(1522,115758115495227372037423126),(1523,38690312124036959078678560),(1525,1720445434922934319),(1528,1148557008100057247),(1531,9298163434072474353694),(1533,9372080965826292457557),(1536,1720445434923409502),(1537,1144041864137384101),(1538,8781713156154645151889),(1540,115465402857555555510771744),(1541,986407080079646870),(1542,10330505466592283009044),(1543,10920940888539839766533),(1545,16711876809),(1546,1076479072627450006),(1547,10367538570177045381128),(1548,257506036793989633953746812936),(1549,112163609419941),(1551,7932955736241568268447),(1552,1396146123605008409),(1554,140204712624301),(1556,7637744768021773295756),(1558,16711868617),(1560,1013430327178879126),(1561,76471568700152851159310493),(1562,14905446628855839596585),(1566,1265545583842869270),(1567,136904567431321),(1570,16643981413),(1571,2031844),(1572,316932297389292586809755336712),(1573,1076486768202145926),(1574,9335169515514481582200),(1575,1139540462862303419),(1576,129660762420795607546511374),(1577,227053312335894),(1578,140202632290476),(1582,66498484090639526938181777),(1584,1117012568382709880),(1586,139103590383803),(1588,7674633752569565028492),(1589,140204511191199),(1592,13208364209366676987945),(1595,1396185707835744278),(1597,572010483352567839),(1598,122408425186410819356295234),(1600,136904567349449),(1602,119688342092277903713206338),(1605,77078245421930237054738566),(1606,1139536614907257008),(1608,139102986404013),(1609,62870636653085369849487496),(1612,106390194929467234999345183),(1613,106390194929471084095348765),(1617,130857722839121),(1618,227054990180374),(1619,76473118393303623680966832),(1620,6752310067929776644246),(1622,1013431976379097248),(1627,548917),(1631,1139538264174731440),(1633,139101979811997),(1638,10330613566177009647636),(1643,8191327264457945768071),(1645,140202632143007),(1647,1013431976714756297),(1649,869283249305419806),(1651,9408884439714182586569),(1654,1337638912679927846),(1655,140202833731774),(1656,96718751587136349269319728),(1657,140204712763580),(1659,140204712960188),(1663,140201625632927),(1665,1148557008301646014),(1666,140204712517791),(1668,5756068766866458976280),(1669,123314344747336099095494722),(1676,1396172513025007638),(1680,9335115478367810846884),(1681,1139538264443027620),(1686,89464975227449398050234376),(1688,1148557005885464733),(1690,1013431975707672733),(1694,68010268423848631332905102),(1695,10330568530181138620424),(1696,12987084341976450572320),(1698,1121515609998917656),(1705,1139547610291962044),(1711,85765463941141),(1714,549710667369995835210221011076),(1718,1139548710005153988),(1719,140203236565158),(1722,4722911475603322888230),(1724,1860034478551121945),(1725,1396172513494884393),(1726,1026940575633997877),(1732,112163609419925),(1734,626473226450000462390274523292),(1735,1860043277261791305),(1740,1697904892972556313),(1741,21269757543339866656112722941657268249),(1742,13909417045358889328681),(1743,2535563670948496279326200072478766),(1745,1139536613296603300),(1748,1035923583082487951),(1749,108202919607636518030991401),(1752,1396163717401862163),(1754,77078319190838247581622311),(1755,14905446628856175190060),(1756,1013431976714297489),(1759,140200551743647),(1767,9335169517714511872120),(1769,140202632265839),(1774,105015642783903),(1782,136354743648341),(1786,15089819494548301324294),(1788,1013431976714690720),(1790,869299194305134752),(1791,9150409306713055330424),(1792,9150287705672744869909),(1793,9371648634557662142485),(1794,8264843990133075779605),(1798,1044962122311000230),(1802,8744770122915042140320),(1803,1062963875161702575),(1811,138550679609398),(1812,138553498271829),(1814,4685909891719199383577),(1815,125359358738517),(1824,314467903397401870129397424169),(1830,1139536613296578748),(1834,1139547607807819828),(1836,131407143190700),(1845,16711950537),(1851,76473265998790206305050800),(1860,129757942767783),(1861,1062977069368598703),(1862,8264843959344669401113),(1868,67102135271650004401569934),(1869,9335083938325132976273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754766 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54a067c0cf02a5 0x14640a9456192a2 0x54e54f81528a33 0x26042b4c01712f5) (w 0x98c159823e8adf 0xec41be8aaf014a 0x2962bc80911a7a 0xf62131c5b90b91)) (q (w 0x289c30843b18bae 0x16ae0ee88ce8aef 0x16fe30e8d6d16f1 0x1914347845f0b99) (w 0x10e02182d488bf 0xf5e005800707ad 0x170644b80391131 0x171e2b780391315))) (q (q (w 0x172636182b10d39 0x2ea22ebcc0d12dd 0x1c341a445e3840a 0xd263c0878513b6) (w 0xd2421f8475135d 0x1bec0d4877b0f56 0xd2629a852b0ab6 0x245c5888bd70c11)) (q (w 0x10541b489af0ec2 0x60421f8475054e 0x1bec0d483490646 0x15143a441818ab6) (w 0x12e45cc43238a7e 0x6ec69a434989ea 0x144c2fd88e4882b 0x250c35a86a50b6a)))) (q (q (q (w 0x276c0b445138d3e 0x144c4058803165a 0x5a64698975092a 0x404289c69f1305) (w 0x25d40b4852b92c2 0x25d42ad861882d3 0x17b608089608a6b 0x14d434f84b10b6a)) (q (w 0x5a64ba849502d2 0x273c4bd81b50a25 0x14ac0b4897712ea 0x2cc4400416992ea) (w 0x26044b589810a0a 0x8142fe8d74892b 0xdbc1b688928a0b 0xc6c492452b86ca))) (q (q (w 0x8e40e0452b8a56 0x15bc2c881b510a2 0xcdc46941b592f6 0x6d44b086010c0e) (w 0x286a0dac97b0ade 0xc6a23bc477104e 0x15bc4bd8975036a 0x28142628b16836b)) (q (w 0xc6e27a808916a2 0x7e27a84ad003d 0x2f7c2238075086d 0xfc00486a5090a) (w 0xc6c48f84ad003e 0x434200851f01a6 0x2244bd82cb09ea 0x6b2004c56f036a))))) (q (q (q (q (w 0x260200fc22f0af6 0x250a03ac61108b6 0x12c446940d396f2 0x1a44350897909f6) (w 0x34e24283e901a6 0xd24004851b112d 0x1cc0b488ff12ee 0x121472689790c06)) (q (w 0x25ec3cd8c708013 0x244c283e103b6 0x29e42428e4d12f2 0x2410688508013) (w 0x202c40188d3165a 0x1ba2004c0d3088e 0xa2a039c6c10afa 0x35144bb80f30336))) (q (q (w 0x25344bc867f176a 0x8ac18088d3040a 0x34e00b897b09a2 0x225c4c2830d06a1) (w 0x1a546c4823e821b 0x2de472688cf08ca 0x1ad20b4c48514b2 0x35043d5419b8bf6)) (q (w 0x17601c805c835b 0x29e41b28dd31b55 0x2202117c8030476 0x1aac02e428b918e) (w 0x2db46e785b68637 0x191430f85c48693 0x30fc113435187b6 0x1ac46a243e99322)))) (q (q (q (w 0x2ca412d868688b7 0x187422d86b884b7 0x264408d86af1312 0xa9c23a890488b7) (w 0x10fe0d486fb087e 0x116e4c8845b12d5 0x12b623e85771321 0x11f44c844fb924e)) (q (w 0x136630384d88a37 0x147e32381f10b99 0x8229ace8b0689 0x8fa00ec091003a) (w 0x12744f9402183e2 0xdde2b183768beb 0xbec4698a250ba9 0x1ec07181748c03))) (q (q (w 0x38e087817a80f7 0x10420bac1f30735 0xe6e27b8b530daa 0x13ac2d688e915a1) (w 0xd4447946098d26 0x183634886930d7a 0x10be21784710e91 0x2ed446a831b12d5)) (q (w 0x11341cd431b91a6 0x244c464439b802e 0x1741f686ab0fb6 0x210c0d18bb511aa) (w 0x21a446888d30636 0xa54465801711b6 0x8fa18dc8d3059e 0x15242ea447183e6)))))) (q (q (q (q (q (w 0xc6e30088d30636 0x190c1a2866b04b5 0x238435d861d16f2 0x1de446982cf118a) (w 0x1acc3bc8a44859f 0x113c1ca45d585f6 0x113c17f8868889f 0xb0c46485cd0792)) (q (w 0x18746a98913064e 0x232c2ea88430c86 0x238c3bc82fb052a 0x235c46288e1059e) (w 0xa5646982b70636 0xa543388c2d098d 0x1b6214ac2b911be 0xa544b442b785fe))) (q (q (w 0x151417b429591a6 0x144456285c91646 0xd5c26686631296 0x15cc4158b7f0696) (w 0x19440f8860e8573 0xa6c1dc848506fa 0x151453442cf890a 0xbee616880c85ef)) (q (w 0x3400580070935 0xbec2b983dd14fa 0xbee27a8a850972 0x17ba0c7c18f1329) (w 0xe423e42c18582 0x23d435280088637 0xb0617d82c10636 0xbee01c831b07d1)))) (q (q (q (w 0x164411c81c10929 0x70620e82fb12ea 0x1b6434985a309d5 0x77c3f342398da6) (w 0x7060e0808910a2 0x77e27a8a850889 0x2ab2002c00515bd 0x2e64002803f098a)) (q (w 0x19240ef84a1140a 0x13d40e0811b0596 0x11163588980807f 0x19ec11c86cd04e1) (w 0x13d41fe84a1146e 0x29845b34239807e 0xfc11c81df0a8a 0x40423e403f89ea))) (q (q (w 0x40601f81c10582 0xfc080822b0bdd 0xbec24a403f8826 0x4063528ae90112) (w 0xa540e0c9cf12c1 0x17bc2bb83010072 0x9c20efc101007e 0xbcc253864313be)) (q (w 0x40408d82cb176a 0x15ba080c58b03be 0x1a9435781010d62 0x203c00b87fa8203) (w 0x8e658389a883bf 0x17fc2a2853f03bd 0x77e2f98295062e 0x15bc24a89cf0839))))) (q (q (q (q (w 0xa54138c03912c2 0x17ba160c03f095a 0x203a160c2c10602 0x1abc42342f38ad6) (w 0x4060808d7c85f7 0x15143248a610b6d 0x1d045da82fb0202 0x406160844509ee)) (q (w 0x3566af80d510a1 0x1b62080c6a50201 0x832160c5451c2a 0x1d414a42fb8202) (w 0x4044ba81b5139e 0xfc4b082fb10a2 0xdec681898480eb 0x190c01141b586ca))) (q (q (w 0x64c42d88750db2 0x2fc0938485112e 0x258414a8061024a 0x2c0c48f402390a2) (w 0xc5e4ff84850582 0x29408982ab0639 0x27bc41884b50122 0x247c18b854910b6)) (q (w 0x8c2ba89ff0582 0x49c0928191017e 0x21444b0829500c2 0x111c24286111302) (w 0x250c0e28a3a8047 0x27941b281b5112e 0x18444c082fb0046 0xfc080848500ea)))) (q (q (q (w 0xb3c0f983e28047 0xb0401f894302d2 0x225c24281c50aea 0xbec428802301e6) (w 0x40403a86111302 0x15c45a886088047 0x2be45dd40758d26 0x1c00683c30936)) (q (w 0x1a4c03a864909a6 0xfc16584250db2 0x2a1408082fb090a 0x44e3518dce80eb) (w 0x8c08086110ae2 0x4646b241b580ea 0x4660058007001a 0x21c3658a8d09d5))) (q (q (w 0x121411f8447076e 0x13b2155c2b3098a 0x40426282ab0166 0x6d408c8b6d094e) (w 0xbec54280750a8a 0x21a059c2cb007e 0x102401b823f088e 0x2cc072844b0836)) (q (w 0x4642a48101090a 0x2a1403a8545036a 0xde165803f05f6 0x1a2c32184470c61) (w 0x305420383b70d1a 0x2db401b800509e2 0xb2c0da8119094e 0x40430882fb007e))))))) (q (q (q (q (q (q (w 0x1603a8545150a 0x140e28b6d0225 0x1d401181010c22 0x27141af8838800b) (w 0x217c44088a312de 0x1d60808446806f 0x4c2043c6111bd9 0x121452c40b38202)) (q (w 0x2f6c01b41138202 0x13cc2e580e903e6 0x2de434886930d96 0x26c42d5863e806f) (w 0x121c1e48037080e 0x14942d08dcf099e 0x1ccc51c86570226 0x22040d081290e5e))) (q (q (w 0x18400284850166 0x21c14a896f10be 0x8c03a86111072 0xde01f810105f6) (w 0x11bc13481750109 0x38042a785491372 0x18440438037017e 0xde08082fb0046)) (q (w 0x21c01b85a914b1 0x4040028023090a 0x26c42e781de800b 0x17cc2ff86050472) (w 0x93a01bc96f052a 0x6e221801b0126 0x6c0f884210991 0x1b4c34886bf0532)))) (q (q (q (w 0x2794092401b890a 0xd941be88a301e6 0x39400e8146810b 0x29200ec44d016a) (w 0x30640c988a317b6 0x7411f81dd03e6 0xa1c14c82b1064a 0x1b2c32880850772)) (q (w 0x15244408e010036 0x11342b884a90b66 0x217c0308023090a 0x75414a896f05f6) (w 0x184403a8037000a 0x2962002c03f0202 0x184424280051b9e 0x4043088ded0202))) (q (q (w 0x52c69e40058046 0x29c18e88a10076 0x8c35180048037 0xc6c30885ee800b) (w 0x1600280230202 0x21d409787a90e41 0x1cb41668831037e 0xb2c01a8c530f02)) (q (w 0xe44be80fb01fa 0xdbc4e08984803b 0xfd4104801d06ca 0x7601c83ed1602) (w 0x266c42586a10bdd 0xde350884a8047 0x241c22c81e91309 0x74107889710b6))))) (q (q (q (q (w 0x3f401c83ed01f6 0x17dc182841d144e 0x212c2f780170b8e 0x1a9401180050552) (w 0x273c2e3401d8046 0x17bc20e8227002e 0xfa2011c01d052a 0xa54209802304e2)) (q (w 0x8e01b801d803a 0x20c40d181bf11f5 0x34fc16681270b82 0x202c39b80fb00c2) (w 0x1401c89250962 0x54c472403781fa 0x283c28284bf0d16 0x3f436482870742))) (q (q (w 0xee0028039124a 0xfe0d3813111f5 0x34b40ee8b6111c9 0x1d743038023046e) (w 0x1d607e84b11016 0x16f403a86a50075 0x1a9401f403b8046 0x2494011803b1062)) (q (w 0x36aa01dc0050072 0x196430588e507da 0x20c425f868b0d1e 0x1b241438291141e) (w 0x29e430380230b7a 0xe449284b11006 0x8ba01fc0fd000a 0x1704472857b07da)))) (q (q (q (w 0xdbc1b6852b10d6 0xe449284b10c0e 0x79a03ac0fd000a 0x6cc438833503fe) (w 0x140c3a58745100a 0x11dc3888b11130a 0x239402f805900a2 0xea4282803b064e)) (q (w 0xfc03a8db1075a 0x1e24596875d006e 0x181c258880b1006 0x16f42c882cb006a) (w 0x24944be80fd0046 0x239201bc0050072 0xee20985fb066e 0x366420e86a50591))) (q (q (w 0x104c19b88e507da 0xdc14a803b0d6a 0x1b5a01bc0fd0046 0x1c4416d403b8d7a) (w 0x1a8c428403f8862 0x45c10b8ca880a3 0x1d624189b480b3 0x217a042c5a710ad)) (q (w 0xb4c14a408780a2 0x2ce02f821a814b 0x2d607680f70e05 0x220a080c72b1215) (w 0x242a089c5370a46 0x1a8c48540e781ce 0x4661938a9a822f 0x124a092c6fb035e)))))) (q (q (q (q (q (w 0x10cc2a8866d012a 0x2f1456585c10852 0x93c1ed82bd0282 0x31942df85250d7a) (w 0x7c46a98a2516f2 0x1acc22d841d035e 0x25611286fb06de 0x4be321861d1a41)) (q (w 0xbd20a3cb39024a 0x52e112839f0596 0x289423c84a70a69 0x54e321812f0c3a) (w 0x5d600e8e6b12c5 0x1acc22d814b02a6 0x744b14153844a 0x76359861d0c52))) (q (q (w 0x21b20bac6b302e9 0x14d46018a7b18ca 0x11e40a58153094e 0x1b6c0ba8643144a) (w 0x249c00e86b308b6 0x7600b8225000a 0x744ca834302e9 0xa544cf8974803b)) (q (w 0x244a00ec01d0297 0x7600e890d144e 0x261c30e8a5f11fd 0x1acc22d8853003a) (w 0x33402a86b682a7 0x51c08e899482eb 0x214c47f86b90a12 0x744c386b308b6)))) (q (q (q (w 0x244c4868205044a 0x5c4c58153144e 0x184582863e828f 0x2654092809482a7) (w 0x116c42988ff023a 0x81400e89870d66 0x262c5138913121a 0x354a04ac147002e)) (q (w 0x51c04a81258586 0x116c4298a2711fe 0x7600e89870d66 0xa8402b81d90395) (w 0x1cd43ee81290246 0x51e4cd8294812b 0x113a0c9c6fb0729 0x740a541a18792))) (q (q (w 0x110c226854c803b 0x7600e84fa8297 0x146a0d9cbe50dc5 0x1a8c4ce41b5803a) (w 0x71634f8980837f 0x291a0e5c8f11339 0x756242835908d6 0x21ca0efc1ed0529)) (q (w 0xb620f3c9610a62 0x4ae07483e70256 0x416082810912ad 0x135a0f4c4ab101d) (w 0x7b658784a31926 0x225a0ffc2591301 0xa52104c9770aba 0x151c46142178c56))))) (q (q (q (q (w 0x89e230868a8437 0xebc1b4828d0e79 0x8de15388370756 0x6340c4808b1701) (w 0x3fc62887768313 0x21a07fc55d13f2 0x225a11cc2e71226 0x244c14542698d5a)) (q (w 0xb4c0478da884e3 0x2da42bd8393031a 0xabc165821310ca 0x68c0cc86db0322) (w 0x244c41242138472 0xabc1098a910517 0x84e16982390332 0x84c14cc9130395))) (q (q (w 0x2e2a109c239035e 0x128c03b86a31226 0x33bc25f81ed003e 0x3e1698393001e) (w 0x33bc20a81f9000d 0x444085800f0af6 0x6bc10982990726 0x64411c811b0356)) (q (w 0x9c411c81990516 0x20fa007c2390346 0x20f200fc1a3032a 0x215200fc01f05ba) (w 0x42e550889b0332 0x4462b38e8d10a9 0x65641c86a31061 0x217a0f6c03d07f1)))) (q (q (q (w 0x217a109c8a30332 0x36e2138c8810346 0x2284050428b8aea 0x6c0c3825d155e) (w 0x12a42ba8091140a 0x9c40d188c68037 0x1ffa050c2e71226 0x15e414585450a7e)) (q (w 0x244c138871f022a 0x20f40d3881d0222 0x1ffa0c3c0a105ce 0x36e42a2853f0036) (w 0x6440c38ddd0712 0x20742ba811505a6 0x44438f883d034e 0xb9c48982710142))) (q (q (w 0x6c34f80ce8037 0x244c17382710142 0xf0c2ba83d48037 0x1c565800d0016) (w 0x2c0c34986bd0c92 0x15240c8840b056e 0x1c2427640a18036 0x281427a88111816)) (q (w 0x1ea0c3c5750e7e 0x30a404580770a82 0xa940e484190152 0x15d42ee807f097e) (w 0x65408a8347030e 0xb4c48982e70322 0x1de11c81ab0036 0x62428581c900f5)))))))) (q (q (q (q (q (q (q (w 0x1ec0f689568153 0x1d9c0408c690612 0xb8c2bc85270152 0x5c2054c4bf055e) (w 0x106461481830a4e 0x3774184807f054a 0x2a203fc4bf071e 0x1ee03f807b1bfe)) (q (w 0x23c3c880810ecd 0x2a625f83090316 0x2446ff86730459 0x151c29387670af2) (w 0x3740b74183897e 0x2a40c1807b0272 0x217203dc83900fe 0x8e40d5807b0142))) (q (q (w 0x1dc0c889130036 0x8e40d789130396 0x6c34f82128037 0xf5a03bc2e71226) (w 0x16bc2b5857114d6 0x229417f88671132 0x8e40cc882100ee 0xb9c00d810b003e)) (q (w 0x7e3368aa88037 0x1de25c861f14f5 0x1d8203dc8cd1271 0x1e9c3d7407f8f26) (w 0x2a631682948143 0x7206ec3010529 0x13f418a410b81fa 0x60e2c28cd682df)))) (q (q (q (w 0xa3a032c1b700c9 0x13f403341878dee 0x62637d867480cf 0xaf20c5c6fb0a0d) (w 0x15641d941a78df6 0x72e48984e08357 0x10ba0f6c5fd0911 0x1b3c29a42138856)) (q (w 0x8e61828294845b 0xa5212ec29f0529 0x185c14a42718c42 0xa3e17782948517) (w 0xa5214cc4470529 0x84414a4297852e 0x85610a82948423 0xa520f5c1eb0529))) (q (q (w 0x89410f42958592 0x8861128220843f 0x7ea0fac22503e9 0x89418541fb844a) (w 0x89611282f4853f 0x190c2e2861d14e9 0x1ebc1e083c70142 0x2863d786a90f66)) (q (w 0x17aa10fc27d043d 0x1edc1e386630786 0x10a4276427d8516 0xf6c5e682a589e6) (w 0x17341ef8bdb0b9a 0x249c61689228557 0x158c21d42bd8456 0x97414b824e8583))))) (q (q (q (q (w 0xb362b882f28593 0x3400580070141 0x2db4656839b059f 0x239a0a2c4f7028a) (w 0x15d444b42d389ee 0x22c11042d992ea 0x101410a85f085b7 0x1a2c06280a8842b)) (q (w 0x187c55240c58d1e 0x36dc16842dd87b6 0x197437042ef851a 0x120454642f386e2) (w 0xbee4da84f285eb 0x1b441a284610731 0xc0635d864919e6 0xc162be85430a21))) (q (q (w 0xd143d8866b00e5 0x1a941bf83dd0602 0xc2e458830999ee 0xc2c18ac37f19e5) (w 0x2ecc35283e0862f 0xc5c006831b8afa 0x361ee80a10616 0x15f410c8c550999)) (q (w 0xd5c1a78301000e 0xc241ee8ac50d4a 0x1c0407e847d001a 0x89c36c431791e2) (w 0x1924458837f1722 0xc5c3318073000e 0x11f418483dd001a 0x1e478870101fa)))) (q (q (q (w 0xf7418a831b0015 0xc2c07e847d000e 0x23c438080fd08fa 0x2a43318214800f) (w 0x1c351848a801b 0x5dc0bf400791e2 0x5de4528c2113c6 0x39dc52c8e4d07fd)) (q (w 0x5fe14d860b0c86 0x261210ac2f505f5 0x1e47886f7000e 0x84614582111c19) (w 0xa62003c6a3000d 0x2efa113c48711fe 0xb3a17dc80314f2 0x1444184c5450a7e))) (q (q (w 0x1c185c57307ba 0x306a07ec0fd08fa 0xb242e28b47197e 0x29640b583190d22) (w 0x21aa18ac2710c86 0x242a07ec6f901fa 0xc5e49280051466 0xc5a18ccc911169)) (q (w 0x1e00380fd0d46 0x9c40ef822d1a45 0xc6e01481f481fb 0x1732071c64301c5) (w 0x28218ec27103be 0x246a037c06f114e 0x2dda19bc9b3139e 0x23c16d4007800e)))))) (q (q (q (q (q (w 0x2dbc10d82ce85b7 0x261a0e9c1d316da 0x312c275421b8e0a 0x1bb437786930836) (w 0x1c13884d48687 0xd7e18082ce86b3 0x250a1b8c6a50529 0x6bc5bb85fb06b2)) (q (w 0x25844bd837110a2 0x9aa1acc84d0d46 0xd6447842f985f2 0xdee1a682ce86b3) (w 0xc141bec649059d 0xf741848314860b 0x7e416742b98572 0x2ddc35282b88713))) (q (q (w 0x2d7c65242b986b2 0x200c4858b7712fe 0xdc4428819b1b32 0x25ec15c897507da) (w 0xd6400386a312c2 0x75411382ce8573 0x191c45641d589a2 0x92c0ea8b76844f)) (q (w 0x1a94106850f10a2 0x1a8c15c86b312ee 0x75418b8b7683ab 0x75615c839f0d46) (w 0x17ec05287eb1215 0x25ec4ba885107da 0x75400386a312c2 0x75615c86a5041a)))) (q (q (q (w 0xb3c2be85430631 0x92e1ee85d11a62 0x1a944a1811d16ed 0x15f416741d583aa) (w 0xc661ff8a208573 0xb3a1acc4b3059d 0x1ce1ee830100e6 0x339c127817304f9)) (q (w 0x77c3e182630422 0xa2c36d85b90a32 0x20ac1af400d801a 0x8460398b7682e7) (w 0x2ddc0ea83191285 0x225c1c68b7684c7 0x344a1427d905a 0x360ea86a504c6))) (q (q (w 0x1c3d687f31241 0xf9c45486ec83ab 0x3464117836501d2 0x8be4058b2d1af6) (w 0x882131c4e917b1 0x71c62e427f84fe 0x860e480208517 0x2d220e4c2b11645)) (q (w 0xc6617f81f10ca2 0x2d408f87470e4d 0x10413f40b5981e 0xf7418082b88083) (w 0x2b416a427f9766 0x35bc196821e815b 0x20ac034837a843f 0x19ac1a240698ae6))))) (q (q (q (q (w 0x1eea15cccf700e6 0x2ecc44b887506ca 0xb565f8824b0696 0x2dda196caf11061) (w 0x1e24351890b05aa 0xb5600386b51016 0x1a8c4c186a50601 0x160c2be82cf0d3e)) (q (w 0x196417d42d585aa 0x3435a8b771576 0xdb411d42fb800e 0x1c35a82fb061a) (w 0xb5400686a30db6 0x127a11dc6a312f6 0x29dc6a081d50ebe 0xd940cf8c991396))) (q (q (w 0xd2c5d988970412 0x25ec4bb897d17e2 0x202c3c486a312ea 0x1f744018a7913b6) (w 0x3411d86b51012 0x1a8c4858b77000e 0x32641568ca2833f 0x29dc32588971062)) (q (w 0xe2c37383910726 0x22cc1e641d586ca 0x2ca4352866b001e 0x1e24351898303aa) (w 0x1ad440487dd1016 0x1a7c2a88007001a 0x25d44bb890b033e 0xb3a007c23b0d46)))) (q (q (q (w 0xac41928cf30286 0x23bc1a28dbf02a2 0x1aec66d86a5069e 0x200c007882d112e) (w 0x8ec4ba80070d6a 0xcb20a1cb770d46 0x31419382e9055a 0x1a9408e897919e6)) (q (w 0x25dc00680070c92 0x29e440587890d46 0x25845bb84af1006 0x16042c48d8f059e) (w 0x20b444b81430aa2 0x25d435a8803001e 0x1a8c003897b0476 0x1eec1258874801f))) (q (q (w 0xe4c0ea889712ea 0x2e40ed8abb06ca 0x1e243ee8b770cc6 0x1c35a880b1012) (w 0x242c0078977001a 0x8444ba40b98d46 0x1a9400786630d46 0x1ad440186a504fa)) (q (w 0x2e400786a3000e 0x5cc2b6834a801f 0x242c00786a516ee 0x54441340b98d46) (w 0x25d45d3889709be 0x814352834f0616 0x260c4058b2d001a 0x1a940b940c58d46))))))) (q (q (q (q (q (q (w 0x260c062897b108a 0x1c35a800f0d46 0x43a007c69f0172 0x25ec30189790d4a) (w 0x1a8c006800f0bfa 0x3160ed8b768173 0x180c4bc80b9043e 0x3400785fd12f6)) (q (w 0xb94492400f8d46 0x249205cc6a3001e 0x50e351800f063e 0x1b6c1178c210619) (w 0x2144102880b165a 0x1a8c2fe86b50286 0x21420b9c00d000e 0x5cc4ba81431af2))) (q (q (w 0x200c05c890b040a 0x1c4bd85fd0d6a 0x24fa05cc6a3001a 0x1a8c05c800d043e) (w 0x250a006c0b9018a 0x249405c800d0702 0x13ca006c6a3001e 0x1042007c341008a)) (q (w 0xc82022c47b008e 0x2e1c48a4047838e 0x1fa45a340b98c6a 0x58c31282ce818b) (w 0x23c2ee81850b0a 0x45456b835d071e 0x3a62047cacf036e 0x12ac04884190b0a)))) (q (q (q (w 0x1102048c1b7022a 0x155424c8595046e 0xb3c09d848e8287 0xd545678cc31bfa) (w 0x1f740b6413b8372 0x58e3c287870e1a 0x5b61ee830513f5 0x204c40d826f165d)) (q (w 0xdbc2af865f0dca 0x125c32d878282e7 0x1fc423f41858abe 0x30f4666419f8fc2) (w 0x76e23182ce83ab 0x1f442ce88371555 0x14f42af849702e6 0x23020b9c36f0746))) (q (q (w 0xeb42fa832f0652 0x20643c487dd0756 0x8462aa8bb71036 0x16743ea89fd0dbd) (w 0x2ea10fc4970abe 0x1abc50740bb8ac6 0x2b3c167866d0d0e 0x115422880bb112e)) (q (w 0x1bec0c2821102e6 0x26144be81af06de 0xd4485816d0ade 0x1246a2826d052e) (w 0x85c35c862f051e 0x53c364852509a2 0x1e1a05dc4450d62 0x5b60d48193012a))))) (q (q (q (q (w 0x5ce44085311301 0x15f41be42118176 0x8be1ee89fb0a22 0x8bc4c286fb02d9) (w 0x25f442883311abe 0xd407386b110ea 0x30b40f3828f0472 0x2ee10880bb0a4a)) (q (w 0x108a073c0f306c1 0x2ee05d81e78d56 0x1bc4349800f0981 0xe4c08a8cff0dda) (w 0x15fc167400f802e 0x1e2439b803e8423 0x5c409c80a0807f 0x192404080650106))) (q (q (w 0x12f456781b7101e 0x2d1c18d85c480cb 0x20e321816b0d22 0x4e64c1822f1309) (w 0xc9c58d811503ed 0x354c30e816b1d12 0x18bc1128979141e 0x111409c8983185a)) (q (w 0x14941cf80bb0d56 0x13fc33f40bb8d5e 0x2ee22286af0176 0x1a4435f8b5b049d) (w 0x354c30e816b0986 0xe7c4c18c2d12f2 0x2ec29281398d5e 0x20a05dc4450d56)))) (q (q (q (w 0x161c00740838c3a 0x2ee35880ba801f 0x18bc12180831001 0x85c583897682e3) (w 0x5c605d852502e2 0xd640fbc8ed0735 0x2ec0b886c4846f 0x5c6041853a8177)) (q (w 0x4e205dc6b10175 0x1a445ad41398d56 0x192c4cb86d10c3a 0x8da0b8c1710d5e) (w 0x13dc2b985ad12be 0x14943588138846f 0xb3a05dc9810176 0x15d40dd84151bf2))) (q (q (w 0xeb439885d68273 0x2ee35880ba8377 0x215c48881671139 0x14c445541678d5e) (w 0xbb420b81668477 0x59e06e884f0106 0x20040b3823b02e1 0x253c42780dd0106)) (q (w 0x149405d84d1057a 0x14bc4bd416783ce 0x29c442841719366 0x213c04185e88477) (w 0x2ec292822f126e 0x8bc06e893684db 0x9b605d852504da 0x432137cbfb1309)))))) (q (q (q (q (q (w 0x14bc0bb410d81a6 0x4041028261021a 0x44c115841305da 0x374137801702e2) (w 0x2ec136823b0e0e 0x114279410182ce 0x161c1c384910d26 0x3cc44d8ce3146a)) (q (w 0x2594030804301d2 0x81435789971902 0x5c4cc82ed121e 0x21e406e885501a2) (w 0x8bc47c89770a72 0x59c08089291342 0xee2022c0bb0a4a 0x1112080c1b90706))) (q (q (w 0x28cc48c4045808a 0x24cc286810d800a 0x2142089c0450176 0x253440341679a12) (w 0x13dc0028a330d72 0xcf40f186b682e3 0x6445da887512f2 0x3741158413105e)) (q (w 0x2dc0b38d5f1422 0x12cc2db81cf02e2 0x13dc16981f7059e 0x59e2928113008a) (w 0x2dc0b385391155 0x16dc5da81cf02e2 0xb4c0fb82cf0966 0x11408984f70a4a)))) (q (q (q (w 0x1140898bb50f3a 0xd540b940458176 0x44e499852514b2 0xeec276851d101d) (w 0x270c089842682cf 0x2602089c99d0176 0x44e4ce81130a5e 0x2244e185391301)) (q (w 0x44c05d8933008a 0x220427c81d28113 0x2ec49981130112 0x18743ce4089808a) (w 0x22418184ff0d72 0x279a022c0bb008a 0x15c503408981e6 0x5e42cc40bb87a2))) (q (q (w 0x12642cf409b8136 0x7643c38c850fba 0x6bc0b083ab15d6 0x302c167411386de) (w 0x1920b9c09102c3 0x1960478091189a 0x57c0f0813500f1 0xcec39d86b702ba)) (q (w 0x324094872f14ce 0xbd403a84ea80f3 0x29645bc8c4d0d26 0x1d61aa86430536) (w 0xf5434d804105c5 0x30c4167404188f6 0x329a048c4f5140a 0x13d45428cbf0e92))))) (q (q (q (q (w 0x57e1918196826b 0x1b5a020c0410319 0xfaa0bbc6bd0a2e 0x26c1d34179892e) (w 0x26e148849d00be 0x6464d4864314a1 0x8d2020c1150081 0x50a0cbc20117d6)) (q (w 0x3cc02141438e62 0x73e178890a8373 0x246a0e9c5e1138d 0x253a0f1c93505da) (w 0x225a06ec44501ba 0x187438740d381a6 0x25ea100c44503ef 0x63211ac0170d62))) (q (q (w 0x20c14284610996 0x1a1c1a98b97076a 0xa6c6a9813b0d1e 0x34c507898306c6) (w 0x164435885bd002e 0x8ac030804301d2 0x10e3558235040a 0x357c4ea83551aa5)) (q (w 0x1c3c574804301a2 0x10c17687688087 0x10e22280dd0402 0x34e29d81710b61) (w 0x34c09dcbb50df9 0x354a021c4450086 0x10c4a7408f811e 0x34e1bf8d528087)))) (q (q (q (w 0x1a4436081db0d1d 0x275c51a82a30c8e 0x6e20b8c61d02fa 0x78c15d88a51b6a) (w 0x34c0b886ab1306 0x2ba4387822b00c2 0x253c222804301ba 0x44c02b8c488087)) (q (w 0x25f44c286fb06de 0x1ac41658035035e 0x261437d811280af 0x15c06880cd12fa) (w 0x108a02bc2cb006a 0x15c1938d530666 0x15c147876880af 0x2ba45da86fd0ca6))) (q (q (w 0x8f40a1812881a7 0x2d6424b8061035e 0x44e37d8061035e 0x357c44b808f1061) (w 0x32dc089408f81a2 0x1bec63d8379011e 0x8945778d53064e 0x15c48a80d3073e)) (q (w 0x260c0688112811f 0x23c0e986ab12b2 0x194c0698057122a 0x11143878ae90276) (w 0x104202bc043008a 0xf8c0748ae10006 0x117c2e689e70a9a 0x2f4412e81eb06ca))))))))) (q (q (q (q (q (q (q (q (w 0x23e32183dd02fa 0x23c44b836d0111 0x2b5c06a86b11216 0x354c321825b0cd6) (w 0x6bc2c88017045e 0x26ca044c28f042e 0x79a047c97b0d52 0x1e2044c70f0112)) (q (w 0xf244b681790932 0x1e1c3f085cd0136 0x1cdc0ee87250f42 0x4a435b87330e6a) (w 0x225c43a80610bfe 0x6bc4b0897b127a 0x92c19380d50d62 0x187400b8d530c86))) (q (q (w 0x8941658915001e 0x1c3c0f3839f0112 0x1114022804300ae 0x85c583858c801f) (w 0x11b417c40458276 0xc00581fb0a8e 0x322c33c86690d02 0x29bc5c186930146)) (q (w 0x1a4112883b05be 0x8dc2b98b070686 0x11429d84f70736 0xe7c00b800f0276) (w 0x2ba422280570086 0x1ae2005c445185a 0x111400584ff03ee 0xb8416d818c8017)))) (q (q (q (w 0x10e0ff8990801f 0x115422085a50479 0xfc3e540458932 0x2ae407780450aca) (w 0x1742ad83ef0fc6 0x1842ff81ab07da 0xda446e403f835e 0x14e0298710808b)) (q (w 0x15e5938731163d 0x23f2034c06b0975 0x89a035c49d0522 0x7840ba407988be) (w 0x214418189248113 0x34622d88528137 0x2142069c01d1325 0x5044bc40d5839e))) (q (q (w 0x1aac069413b8a02 0x25da0a0c4450016 0x13743bb86c71276 0x26ca0a1c14101ba) (w 0x111400b800b11ca 0x1b043ac82ce82e3 0x1bb433482511376 0x15643778b9f1766)) (q (w 0xd9c1b585510aa6 0x6bc38c80d906ca 0x3660a080fb006a 0x5d60b58691168d) (w 0x29720bcc5090d71 0x37c12985511a82 0x276c3c387e11766 0xd941b3836b14ce))))) (q (q (q (q (w 0x1cb439a873707e6 0x333406c87190e5e 0x42c0a080fb006a 0x36622281af0016) (w 0x148468282eb0c5d 0x59404b812681bf 0xca438e803304e6 0x3fc06b872d065e)) (q (w 0x8241b6882d01ce 0x30c6af80df112e 0x42c0d780d9019a 0x260c4be8977130a) (w 0x3ec06e800b02e2 0x1aac22281410286 0x83c42d40339216 0x2c01188e5062a))) (q (q (w 0x3ec06e8445002e 0x111436284130282 0xaa04bc0330b22 0x25c0198445042e) (w 0xae222828f1216 0xaa019c2590281 0x273c294402b8d62 0x1aac19b409791ca)) (q (w 0x111400b800b012e 0x253a04bc1410056 0x8ac11240c38456 0x46c0158445012e) (w 0xcc40c08112812f 0xd7404140cd8192 0x1bec066803e81af 0xefc4ee871a807f)))) (q (q (q (w 0x176460040cd877a 0x1aac01f40d98c6a 0x156c37d80cd01b2 0x114624403f8bfe) (w 0x32419887c70112 0xbb4154404580c2 0x2c04b84450c9a 0xfc472808e8193)) (q (w 0x111400b800b0192 0x30c01fc02b0282 0x1494041408f888a 0x26bc61a82510b26) (w 0x11144be86ab1306 0x1bec2ad81af0d62 0x23c1b481410056 0x24f4044871117ce))) (q (q (w 0x1ac44bd804d102a 0x6bc22280170df6 0x504015855b011e 0xf7c60181f48107) (w 0x20c19385bf025e 0x260c5b889610db6 0x1ac400b803f0d56 0x212a01fc4450056)) (q (w 0x1aac4c1803f0d5e 0x23da01fc00b0d62 0xfc3268039062e 0x35a041c00b0282) (w 0x226222887510b6 0x3bc07c81a30089 0x42c6a98089041e 0x25ec0a080830056)))))) (q (q (q (q (q (w 0x293c49e897d002e 0x111420980970016 0x2c326803f12ee 0x2a3c4bb40458d62) (w 0x1114041c96116e2 0x50412c8045007e 0x1162b48444807f 0x2c527861d02f1)) (q (w 0x104c04b811b088a 0x25fc32640898b22 0x25c005803f130a 0x26fa044c08912ee) (w 0x22444b80f514fe 0x1141f6802b0192 0x2612015c6b10282 0xa1c2c9403f807e))) (q (q (w 0xcc44fd868f0a4a 0x154443a84af0c92 0x2fc406f8521059e 0x3240d7809705fa) (w 0xac4b08b71007e 0x226222800b0216 0x286c612839d05d5 0x8243de88751a62)) (q (w 0x25c0648089112e 0x193401f85910282 0xac22280830016 0x26c222402b8066) (w 0x8e4428403f8056 0x352041c4450056 0x111400b897b1c82 0xac068803f0106)))) (q (q (q (w 0x1932044c9850016 0x17fc04485511456 0x354022808307da 0x2c01580d1088a) (w 0x149464d8874811f 0x19340858a2101be 0x225c0478d8f0faa 0x354357840d12f2)) (q (w 0x224041803f008a 0x2c01580d1088a 0x2cc46098a92807f 0xac01f8a15088a) (w 0x86c24a8850807f 0xcc005802b007e 0x76439c400b8d4a 0xce18b89828057))) (q (q (w 0xfe08f876d07b1 0x348a022cacf0271 0xbc1ec408384e2 0x1e34388841f07e2) (w 0x1cdc2fd87650ec2 0x1e8c4018a791016 0xbe003819b1012 0x1dea020c5750081)) (q (w 0xa8419f8c7d086a 0xb43e040898352 0x1ad440587370246 0xcc4bb402d800e) (w 0x23e6ee8c1e8067 0x1fe0cc82a700fd 0x1a5c16787490fdd 0x258204bcb470c72))))) (q (q (q (q (w 0xca04dc96300ba 0x3bc02940338d46 0x14e0918129005a 0x242061c00d1309) (w 0x9ec33b40c9822a 0x6d44c940cd957e 0x344a9898481ab 0x41c0b7816081af)) (q (w 0x62441840d989fa 0xf9206ec90b124a 0x16ec24680671082 0xc08489490b1e) (w 0x10fa033c40109fa 0x25aa06fc08910e2 0x181c12640e78016 0x2c0e440ef800e))) (q (q (w 0x6401f40f5849e 0x1c6c3e483ed024e 0x1e8c405873700c2 0x6600386b51012) (w 0x1ec3e480b50859 0x202c3ae87370826 0x2c00386070d6a 0x21c44d78750807f)) (q (w 0x104c03d808908ea 0x6bc15388090fba 0x181c35a880b0f12 0x2c15b407b800e) (w 0xcfc15080de81f3 0x1e1c3f0819f032e 0x1cd439b89fd0cae 0x37e2ff872d0e66)))) (q (q (q (w 0x2c0ef827102e9 0x426005814681ff 0x44e00582e918c9 0x47e19c81a90bc5) (w 0x4f4587804703d1 0x6f45298add029a 0xeac2998d9e808f 0x1e1c3f082f3176e)) (q (w 0x1cb439a873713fa 0x27b2091c6f3043e 0x33b405a41278cc2 0x17fc09182bf0252) (w 0x1841658035040a 0x48e005836f035e 0x1222094c6590789 0x1bd42ff81230c6a))) (q (q (w 0x2c14a80868247 0x36403380a0825f 0x16e43e183d309c6 0x25ea033c00b0c3e) (w 0x3664c2896101de 0x2c0678b770f49 0x13c4083889681df 0xf9c56085510ac6)) (q (w 0xdbc2fe8205139a 0x13f4351898512f6 0x41e08b859100ce 0x12c407181291005) (w 0x2c4c2896101b2 0x6a4044827881b3 0xb0c627824e8253 0x38c5b085190cce))))))) (q (q (q (q (q (q (w 0x4e6005864307fe 0x41c08b86a301b1 0x13bc2248a6281b3 0x1a5c1ef810502ce) (w 0x13f42f286391b46 0x2d2c0c441078016 0x5dc233413d9072 0x10f45318749098a)) (q (w 0x190c03884bd05ba 0x4f4005861f09fa 0x7cc16382c3020a 0x19c4d88205020e) (w 0x19e00589c50b22 0x38417f8a5b047d 0x296a038c00b0c86 0xf2c38b40e18c86))) (q (q (w 0x9e4094877b0fae 0xdbc0d48bc90a62 0x4f605f8b4b020f 0x46400580e1047d) (w 0x22040d48185027a 0x26041b789b700e2 0x29a038c96f040a 0x24c2558063025a)) (q (w 0xa2c55482cf053a 0x14940d34063838e 0x25bc035883900c6 0x24e0d880b280d7) (w 0x22c2a58bcd008d 0xd1c050806300d2 0x16f40c8806b1146 0xb0c16381f10c86)))) (q (q (q (w 0xd403881f3020a 0x8142ff80931072 0xdbc4b781391362 0xe7c43e8919138a) (w 0x126422e40478016 0x18cc3eb81570796 0xa9c083832b0ef6 0x64c13c84750252)) (q (w 0xdbc0d48bc90a62 0x8c404482ee80c7 0x1e1c4f087570fba 0x61403187810f0a) (w 0x77402388810352 0x26c410285ff00e2 0xdbc033813912de 0x26044db8919138a))) (q (q (w 0x21f407786c901b2 0xe7c09780350b7a 0x260435480ce808f 0x2c023800d0572) (w 0x2132023c0870a36 0x3932031c00b041a 0x18c0284067890a 0x24ca031c04700a3)) (q (w 0x18c034c85f041a 0x1fd2023c00b008e 0x1c35a8d9d02b2 0xc9c528406386de) (w 0x2b2c0d48cf111f6 0x206c12f8a2d0f12 0x2b0452581fd0452 0x18c2fe87f50f86))))) (q (q (q (q (w 0xdbc2ad80070c3e 0x134434f85b50c86 0x1fd4305806280d7 0x1ac04d8e410c0e) (w 0x45c268869f0b6a 0x11c268812f01ae 0x145434c802080c7 0x7fc02340218016)) (q (w 0x1a4028804780c6 0x1a0a023c00b008e 0x1e044f082d10ba6 0xbfc30d83ab10ea) (w 0xdbc0d78007064e 0x344c2869f1306 0xa946c440518016 0x15444f3889501d2))) (q (q (w 0x1b5c05f852506ea 0x1a6434b8051047e 0x2d1c18e897b0d22 0xdbc4c18a0f16c2) (w 0x16f44ba89850d3e 0x9c40ef81af001a 0x11c08b86a30016 0x34716898480a3)) (q (w 0xb3a031c1170d46 0x21043e183cf0076 0x17f44bd85cf170a 0x21d426c803112c2) (w 0x283c4c1897d01f2 0x344c285bd0d3e 0x129406e403b8016 0x202c1f389610f12)))) (q (q (q (w 0x1ad44e6803f0cb2 0x25ec2fe820503da 0x225c00385bd0b9e 0x14941ba8551030e) (w 0x1441cf89750076 0xdbc0d7803500c6 0xfe023800d130a 0x1f0c33380f5059d)) (q (w 0x25ec2dc85191082 0x136401889610bfa 0xec01f82eb10ea 0x26144be869f1306) (w 0x144006803512ea 0xc6005804700c6 0x2e3c1028c0904e9 0x2e45698c3505de))) (q (q (w 0xc201dc7fd035e 0x144a018c1170d46 0xfe00581df02d2 0x258408084d910e9) (w 0x44c00481f1049e 0x1c24281690536 0x26140c3889712fa 0x144c005803f001a)) (q (w 0x11c01a86a3124a 0x282004c1170062 0x2f3c1cb403188e2 0x190c17f80c4807f) (w 0x2604292852f1386 0x146005827103be 0x3622031c00b0531 0xb0411f88a30556)))))) (q (q (q (q (q (w 0xc7434c8697112a 0xbfc5a3887d138a 0x270c4c882b90c86 0x18c49987a500ba) (w 0x26040ef827100a2 0x1e1c01d40518016 0x1cb439a89e113fa 0x165c446803f18fa)) (q (w 0xa7a01dc1af0b36 0x46c48c8051073e 0x260201fc009008e 0x18e00480519686) (w 0x17bc726850f00e9 0x24cc031800b04ca 0x11c08d8591007e 0x1a5c155403f8012))) (q (q (w 0x270c031c6430bca 0x26444c081df0d52 0x1a6005861f0316 0x2c409b80550055) (w 0x281c5d8844f0622 0x1ed422b845302b6 0xb042cd859f0abe 0x22e40d28bc90a62)) (q (w 0x2f2c31e402b86de 0x1e24596873704f2 0x1a401587e1002a 0xdbc0d289b70826) (w 0x260429882c11146 0x1d840ec8c76802b 0xcd41958ad317d6 0x5b43c387771032)))) (q (q (q (w 0x544b780bb012a 0x560d28981136e 0x1744e182b91321 0x1aa4015c00b1302) (w 0x564c08015138a 0x5437f802b10f9 0x2c0334015873e 0x246400a893300a2)) (q (w 0xfc7008881006a 0x244c080470236 0x77c0a989b08057 0x2c0b4817f03ba) (w 0x694015896f1686 0x260470080151266 0x246401f88810236 0x260048035008e))) (q (q (w 0x1ae200ac00b1529 0x2c0678623033a 0x218c2b3813e8057 0xc9c17f88591092) (w 0x354c15c80e70c22 0x424067800b002e 0x5402e80d10056 0xae00580090d66)) (q (w 0x184443186fb1ca9 0x344067896b0572 0x2c359801500ba 0xfc0158a96807f) (w 0x842015c00b0012 0x138c0508a490306 0xe2201fc00b06a2 0xd4428a8dbf02a2))))) (q (q (q (q (w 0x39c00440478016 0x63a015c02b15da 0x320408e80d30c6e 0x1acc2b789251306) (w 0x14600584130456 0x14402e8c8101a5 0x246c616852880a3 0x146015800900a2)) (q (w 0x2614208836f05ad 0x25d41f181cb0006 0x1a5c0a584650996 0x2a9c10289cf00c2) (w 0x2d1c0ba85cd124a 0x49424282ff028e 0x25844c18d530226 0x16442de856f141e))) (q (q (w 0x2c30e86b3002e 0x25cc0d0887280cf 0xae419382ff0b9a 0x25c46a98643024a) (w 0x2c02e80d30c3a 0x13c4f182ee80d3 0x6bc2968d0b0ef6 0x1f843ae80b4809f)) (q (w 0x2724027803b175e 0xafc6cd80ed01ee 0x26ec10285ff030a 0x6bc5e480611366) (w 0xea027c00b06de 0x32c3c3887f0fba 0xc9c2928c490756 0x354c092817505fe)))) (q (q (q (w 0x5c2de836f009e 0x1a403081af0c3a 0xf245d7403b8016 0x17342928e03009f) (w 0x190c092817505fe 0x187408d89c71aa6 0xa1c135406b8016 0x220c1b2835b1b36)) (q (w 0x943488b4d0dda 0x191c28f85150792 0x22945fb817d03e2 0x26cc6da85ff07f6) (w 0x18401d806b0572 0x34c30e801700d2 0x4240d7806700ba 0xae44b940258016))) (q (q (w 0x1fc201dc00b12e2 0x842ed80bf163a 0x2d3437488830cb2 0x147c28a83c90d22) (w 0xfec4528bf702fa 0xae44d98db50bfe 0x1bec01d806100d6 0x5c0d78109004a)) (q (w 0x19c02e80d30c3a 0x395449a40258016 0x960058611004a 0x2c345538061009d) (w 0x12140a385cd0a4a 0x190c092817505fe 0x242c484891b1aa6 0x46c01a8051004a)))))))) (q (q (q (q (q (q (w 0x2c004861d0056 0x29b42b08030804b 0xfc19386990d2e 0x21d444b83470bc6) (w 0x47c4e989750092 0x6bc209861d0526 0x1acc2b78109040a 0x15400040318016)) (q (w 0x1e2c02683fb015e 0x2c1028209112e 0xfe33484688077 0xd940fc83db059d) (w 0x8405f803f03aa 0x1a4463584d70a3e 0x16440a7803b008e 0x2c07d8205035e))) (q (q (w 0x2d8c2a885568043 0x11c25e8691081e 0x49c02b88971062 0x8443a8537056a) (w 0x2614598804901f6 0x1bfc08482050062 0x1874359856f124a 0x104c11586a90826)) (q (w 0x24015803515ce 0xc5c44021804a 0x3a403c868f09e6 0xd946cd82bf050e) (w 0x145434886970dda 0xc340be81f10c8e 0x25d41fd8985112e 0x17fc03082050246)))) (q (q (q (w 0x15bc4b08109139e 0x187435980170b7a 0x1aa400586ff035e 0xc600586108007) (w 0x9400180090446 0x2b9c004802b0042 0x1740694003804a 0x2c14a88508013)) (q (w 0x842fe824c8043 0x83449280070186 0x38a010c00b10a2 0x33c089824f0cce) (w 0x25ec34f800b0a32 0x8600a89810042 0x3f2012c00b0529 0x215407f8309094e))) (q (q (w 0x960058003004a 0x36a015c00b047d 0x2c162403b8016 0x11e00582b2807f) (w 0x7c2026c00b055d 0x2c0f9404f8016 0x15e00582c280a3 0xc1a033c00b05fd)) (q (w 0x2c48940698016 0x1c6005834480d7 0xd5a03ac00b068d 0x2c47740798016) (w 0x22600580ea810f 0x2045c00b0481 0x2c1e740018016 0x25600588fe8127))))) (q (q (q (q (w 0x3952053c00b0261 0x2c17340b18016 0x2d600587268167 0x92205cc00b0999) (w 0x2c1e640bb8016 0x346005821c818b 0x43a06bc00b04cd 0x2c0bd40d98016)) (q (w 0x33e00580ce81b7 0x8b206ec00b0a31 0x2c09240e18016 0x3a600581de81c7) (w 0x6a075c00b0419 0x2c052401b8016 0x3b60058300814b 0x9fa077c00b01f9))) (q (q (w 0x2c15c40f58016 0x1ce005807281ef 0x33a005c00b0631 0x35c1274025804a) (w 0x44c13d80470076 0x6fc646807700de 0x12fc1a4403b81ce 0x11e27c80e703a2)) (q (w 0x20e4148805f0edd 0x1a8c4b785ff008e 0x8141b7803b037e 0x8402e80d501ce) (w 0x19f401280cf0006 0x9601080eb01ce 0x215420e8bb51531 0x840678003004a)))) (q (q (q (w 0x39c07b87d2804b 0x218a01dc05d01aa 0xec42a841d0616 0x9401080cf0006) (w 0x6fa012c0210d52 0x840018999002e 0x396406d403b804a 0x1a8c4d8404781ba)) (q (w 0x6d40898bb5008e 0x1aa4067805d0c86 0x8601d80250042 0xe12012c00311e1) (w 0x5d470281110792 0x38c03080670b9a 0x30b408489651aa6 0x24a44bb811b0c86))) (q (q (w 0x25dc714861d0062 0x84012899d0006 0xc3ca403b8006 0x944ce803b0012) (w 0x3ba012c00312ee 0x260c07f8827094e 0xc2425380e08077 0x9c407480ff0106)) (q (w 0x11e0128bb50fee 0x11c0128bb50f7d 0xe7c5da829e808f 0x8401280470236) (w 0xdc35185ec808f 0x2ddc006886b036a 0x11c0108025001b 0x273c09d8960806f)))))) (q (q (q (q (w 0x17bc01c803b0ade 0xe62de85b5036a 0xee01c81090f49 0x1aa402fc1c112e9) (w 0x20e354856e80df 0x4ea067c7a50071 0xe42de80cf0d52 0x33c0378082819f)) (q (w 0x11c01b80390076 0xca01bc0250042 0xce01b869f0006 0xdc49980051685) (w 0x945da80331302 0xe608480428067 0x34209822b0085 0x26444e7896e8077))) (q (q (w 0x221401c803b0062 0x9401b8033001a 0x5c45f40398042 0x143e7403b925a) (w 0x3401c856f0076 0x8401280370066 0x1c4c10380b4801b 0x1a8c48c40218e9a)) (q (w 0x34487890b176a 0x14a471340038006 0xe006890b0006 0xc4a006c8f91385) (w 0xc44c040258266 0x30c4c04033924a 0xe60528002806f 0xa01dc06b1301)))) (q (q (q (w 0x2ac07240438166 0x25c081802714a2 0x258402a861f1b46 0x1f243e0830f005a) (w 0x134165802b017e 0x17f4003893d09a2 0xc06c897b0072 0x30d2016c89710a2)) (q (w 0x24c42ef86df07ee 0x12f430f86890cb2 0xa44030883112c2 0x7f41188233050e) (w 0x7740278ac3011e 0xb2c2688915009a 0x25ec01c85fd000e 0x3012023c00301b2))) (q (q (w 0x20c403d89610c3e 0x21d404782770502 0x19c0348071164e 0x225c023802d064e) (w 0x1e243ae8a7913fa 0x1ad4405880304aa 0x1344bb804310a2 0x24f416589150036)) (w 0x17f400380f7130a 0xc06c897b0072 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,25389877308237277976117252),(1,1876150),(2,139103321989175),(3,1056889),(4,136903559970901),(5,9335083922380335325329),(6,138546787582048),(7,4665503911648055598564895873966121),(8,16643711061),(9,1261025489527685125),(10,16710795288),(11,2040039),(12,164713947643015223703836147631933354147865),(13,12281454625),(14,139104932773974),(15,76473376697263000697274525),(16,67962785135269166597512873081992970244),(17,9335079445721493610551),(18,126035202438068230615719965),(21,103366039732372),(22,626468994951377392501390999617),(23,11053788212020768988103583186940463122647062036484),(24,2040001),(25,8053751872),(26,1491011),(27,16644030548),(28,1876008),(29,12281905236),(31,1548437),(32,4665511346844704976331919615844393),(33,1876121),(34,9335065932173900243101),(36,1121515609998917704),(38,1499315),(39,15369347237),(40,15369281669),(41,67297846660913313321876668535915315217),(43,1548453),(44,7932924208295196221575),(46,8322211925),(47,64684910510929089466277913),(49,5132063718109505280693687458979960),(50,5132063712970537385525107441672312),(51,16980091037),(52,16980091053),(53,2039991),(56,16980091054),(57,140204713033943),(58,118208171581587),(59,1139541562978214089),(60,140204712845471),(63,29233155025191528159412978231043919294952269668377),(66,15302066200),(67,139104999653550),(68,16980222109),(69,37480611392548597035008028),(70,4422080338314117699579800034803847),(71,7932924208294994952351),(72,1013428127350202518),(73,139104261480615),(74,1026874047126118425),(76,316951037510550711913650044960),(77,117661166960712),(78,227052842434582),(79,4685968444011913281567),(80,9798992004),(81,140203706269907),(82,1499176),(83,139103590686877),(84,15638011944),(86,1396146123604926483),(87,28412155085388391460806675),(88,139104932593728),(89,1499289),(91,138555177050236),(92,9408979010356273111198),(93,16980345019),(97,8456708180),(98,16980345006),(100,8302003219252859297951),(102,5152323844792486752804529283457201),(104,9335083949871146320005),(105,136903559970902),(107,1139536611752910996),(108,15504023735),(111,25669049926197745216942534344334334427857990950920),(115,2039961),(118,17114833101),(122,140204712845502),(123,140204712960215),(132,2039848),(133,139104932774017),(134,1139547060267655288),(137,16980418747),(149,492745776422658473842954280998),(154,9335097460120071250096),(162,1121520017173307552),(170,96718788354523707256053781),(175,5132024102819174781987519360270537),(177,6510970427462356534421519551684633),(181,139105000005852),(185,534855084261184393301579710609),(192,172881056634404904272801227475779668123673),(194,316951037252296286634104045600),(200,76473708662077538261991524),(202,16644177936),(211,572010485164548127),(214,65803925516478511267096555111519371296),(217,316951036920097241479032029206),(221,337593341281911133176664692478233352019988),(226,16644022356),(230,257511174986999934456344789009),(247,96718788507646093647142937),(255,16643981399),(257,9408911461860494270609),(265,584378126589241337263773245580),(266,71334556403085101264928918),(268,1139534965237276850),(272,1035923583015108649),(277,16711688264),(290,70126147069782688925884552),(291,89464347903039054343864345),(295,12483674284),(299,31133566412661804285370376),(305,552186547448562092710214901893),(308,10604027934),(316,8194885800189954724826600075165725),(335,1116998272919207977),(339,96718788507646093580116000),(342,12483698833),(356,12483698728),(358,9150598493086072537208),(359,14631420108),(361,1121520017039089871),(364,1013432517476909086),(379,139103322087612),(388,139103322218702),(417,77077507502624395243356350),(420,626472621581226255008058835064),(422,1139534415682797773),(443,14093889002891899265055),(461,1121520016971981000),(472,446504301385705541823836447525691807825924),(494,140204712845519),(506,3837386685925652897799),(570,96718788228411921164140573),(600,1693423836756254761),(621,12618036868861837647879),(627,316941969902775761950352859161),(653,16644751446),(660,139102583701558),(695,8053899348),(710,15302656096),(723,10201374744),(730,16913186940),(747,693321382779867144933582512148),(755,1867901),(774,76473819387596672383656086),(795,38387195238940657437827097),(799,89464311009554755215458329),(811,3481897),(823,138551350698048),(827,1144045712428351662),(902,3449113),(904,1823994134176776196),(916,13208337187766832390185),(922,3514649),(923,3547417),(925,3416349),(928,1139547610023682263),(932,981902929958609095),(937,735403486688466248008510922790),(942,3547433),(946,1819512527466643500),(953,2810167),(964,3547457),(969,983009019136208714960300400665),(975,12214640694),(977,3514697),(980,2150098845719558013830939430526982),(991,2031741),(996,38690090668519286236192788),(1006,3514721),(1014,3481959),(1046,1860034479222349855),(1059,1026944424730042468),(1086,1144050657679908961),(1141,136904298913993),(1162,876598),(1163,10330568516987066195975),(1168,38690090808144070837764128),(1176,14093889002892771729467),(1185,1867897),(1238,11474370266437979136041),(1255,3800421132487614603289),(1260,125358687879268),(1268,118854636663162253121731854344),(1270,11437274089914821238809),(1278,3383679),(1282,1013428127551529110),(1287,130300450209876),(1300,3210026233039891406868),(1305,1581239),(1308,3416405),(1319,136904499978324),(1324,139103590645948),(1329,968384434159108228),(1333,139101979771037),(1345,1144045712428294318),(1346,1139534415481471191),(1348,16644866132),(1358,2596405940442917354560615908376584),(1364,9335115471767049961629),(1366,1013428127752904905),(1378,15436906723),(1393,871548175516229443590220685337),(1407,38385793097212930845515784),(1411,136904768757975),(1413,89464347903039054343880729),(1417,9335079443514820132892),(1418,76473265944738765915865238),(1427,96718788228420167501291537),(1430,3547447),(1438,2150128559605231334346751075393563),(1440,139653278580821),(1450,9150553435095270719608),(1454,93695551328666361425813529),(1461,8302007728900270194847),(1464,136904834711624),(1467,2064505),(1468,139105000005820),(1481,85772108734599),(1488,1130533264211607716),(1491,11437373174605322436639),(1493,10330469437794794242065),(1508,38690312137562053155471392),(1510,9150589481488032718968),(1545,16711876809),(1547,10367538570177045381128),(1551,7932955736241568268447),(1558,16711868617),(1561,76471568700152851159310493),(1562,14905446628855839596585),(1570,16643981413),(1571,2031844),(1584,1117012568382709880),(1588,7674633752569565028492),(1592,13208364209366676987945),(1606,1139536614907257008),(1638,10330613566177009647636),(1647,1013431976714756297),(1669,123314344747336099095494722),(1732,112163609419925),(1734,626473226450000462390274523292),(1774,105015642783903),(1786,15089819494548301324294),(1792,9150287705672744869909),(1803,1062963875161702575),(1815,125359358738517),(1845,16711950537),(1869,9335083938325132976273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754766 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e3c11983b11261 0x11d401081dd005e 0x27f43d1802b054e 0x31c06087890eba) (w 0x202c4018809017e 0x258403084b10f92 0x1b4c1848693155a 0x6c02685bd14b2)) (q (w 0x261449e82cb122a 0xe42fe800701ee 0x21d400180d912f6 0xb40218851014e) (w 0x20c40e1800e8043 0x225c16c8b27011e 0x202c1b283730f12 0xc9c03486b51242))) (q (q (w 0xb402188510042 0xe402680070bfa 0x3644bd84d10036 0x26142de8a0f0006) (w 0xc01d898301ee 0x3c3648b76801f 0x3e001806b1302 0x149400f40218d46)) (q (w 0x3a6c0058099059e 0xa4434488390cb2 0xc00d8039050e 0xe7c36d887d0c86) (w 0x31842b183730c3e 0x7e2de80670322 0x1c343ee87930359 0x27c3c287870cb6)))) (q (q (q (w 0xdcc5e4856303de 0x220429881a6805b 0x6c01c802d003e 0x255400782cb122a) (w 0x21f400180d91362 0x23200fc39f0db6 0xf4122844d01ae 0x88454186771726)) (q (w 0x12f403286890502 0x13414382911072 0x190c01c800301b2 0x305c5d5402f8c3e) (w 0x187c031403b80b6 0x164619824e807b 0x11e02680750142 0x2f3410c860d1b19))) (q (q (w 0x190c21c82450b86 0x13402b80470c3e 0x13c0288ddd022a 0x15625e8003007a) (w 0x88414e82810d11 0x20e425e80550806 0xe406c804b00b6 0x13c047861f0c86)) (q (w 0x27a4001804d007a 0xbc02b80471c02 0x1440478ddd03fa 0x228c01e81dd009e) (w 0x6c01c804d003e 0x217c4ce86db0006 0x175a00fc00f0086 0x342c39b80f11bea))))) (q (q (q (q (w 0xc440d3881b0366 0x58c1d5856306ee 0x1b6c43e895512de 0x22a017c373073e) (w 0xa34017807f01be 0xb40c282a70756 0x21f44aa837302c6 0x25bc030839f0db6)) (q (w 0x2046348aa8805b 0x6dc00584b70a96 0xc08a864302e6 0x220406f85d68017) (w 0x1b6c43e89551c02 0x217c4b78061073e 0xa440058838805f 0x23a005c039050e))) (q (q (w 0x6ec0fe80bf01ae 0x18400d804d153a 0x3644d8896f0bfe 0x11a01ec0390006) (w 0x2fc06b802b00a2 0x2c2c3ad87350bae 0xf41b28c1f03fa 0x228c01780670016)) (q (w 0x25bc28785ff005a 0x6c01c804d003e 0x3644d882cb122a 0x1b6c4ce887d0006) (w 0x270c021885f073e 0x2712005c021001e 0x7e01089c301ee 0x3774020400b8016)))) (q (q (q (w 0x323430f80cc805b 0xbe00180d900ee 0xc2434984a70429 0xf63218a5916f2) (w 0xb8a020c3730dc1 0xa0c33680d116aa 0x31434886bd0126 0xc026816b14b2)) (q (w 0x11cc1e58b3c808f 0x149418484cf02ba 0x196402083a5008e 0xa4441c84bf0d16) (w 0x24541438289051a 0x220432189550596 0x1cbc51c873b12de 0x38042eb872d13fa))) (q (q (w 0x3c021885f014e 0xc00d86db005e 0x36245d040418072 0xbdc5bc802b008f) (w 0xe9c123832703ba 0x190c02683730082 0x3644d8896f0bfe 0x1cd43c387330cae)) (q (w 0x217c0538e010bae 0x1b6c017800f0086 0x10601c80030036 0x20e403481c30059) (w 0x3641438291007a 0xb600181150072 0x35c04382f7008d 0x774047824300d2)))))) (q (q (q (q (q (w 0xb4585824703fa 0x1ccc32b80411146 0x217c4b785d70bfe 0x10c0178e010226) (w 0x26c44e180a70c86 0x36402686db0042 0x2c00780030036 0x3a005c01f0072)) (q (w 0xa005c00b0d52 0x2142005c00b00d6 0x146a007c0030166 0x1aa4069401f8016) (w 0x7e0058975003e 0x3e00f8011001d 0xc9c033818110e9 0x25f457185250db2))) (q (q (w 0x1ad440487dd127a 0xc06c897b0bfa 0x14a010c039000e 0xebc0ca87650f52) (w 0xa1c15684751262 0x323443a81130cb2 0x844bb80a700ee 0x25844be85b5141e)) (q (w 0x27f42de893d0032 0xdc3c482a71006 0x1ad44058737122e 0x1c06c897b0bfa) (w 0x6c00f800b1302 0x71401c800f0006 0xc035801f0022 0xc5198924800f)))) (q (q (q (w 0x28cc499400b800e 0x2c00380030d46 0x2494058866e800f 0xc03580068017) (w 0x250a003ca890007 0xc623400f8006 0x13aa00cc1090023 0x6e10284ed0256)) (q (w 0x39c00180950109 0xc2c680110032 0x7c02e8006803f 0xc2f340078f7e) (w 0x1ac31b890a8043 0x1344004856f002a 0x7c00380210d66 0x1a005c0070016))) (q (q (w 0x2762003c00b0062 0x1c2c6400b8006 0x57c66f40078006 0xc27a84b90152) (w 0x2c4c022887a803f 0x2ea010c0030b22 0x7c16485710612 0xa4401d401f826a)) (q (w 0x2dac0e180cb106a 0x25e457f889d0042 0x211c42b85f300c2 0x39c583820512ce) (w 0x424475874109ee 0x24ac4c4800f1352 0x860018007000a 0x268c00b89431351))))) (q (q (q (q (w 0x26a2010c0030042 0x84488800f00d6 0x2a007c0031356 0x25e2005c00f09a2) (w 0x2e001800b0d52 0x129c70b400f8d42 0x8603883090d9e 0xb600580e71889)) (q (w 0x152404482d3059d 0x82017c8eb0736 0x95a010c071053a 0xb42d340398ea6) (w 0x322016c00b001e 0x2a400f403b869a 0xf60848c44803f 0x19c53582cd19bd))) (q (q (w 0x23ac14f40418a92 0x164400680050596 0xa7a022c0070087 0xbe00282cb005e) (w 0x1c443d480251869 0x79414483f10182 0x18fc58587290242 0x1ddc32b87ed0e6a)) (q (w 0x81403087710eea 0x25f44b0887516ba 0xdbc16580350ade 0x11435680f30332) (w 0x1644006803d005e 0x2c2a012c0070236 0x70c41882910072 0x13dc0a2820500c2)))) (q (q (q (w 0x15d44c0856f12c2 0x10c13486ad005f 0x2c1b7803d004a 0x1c007802d0236) (w 0x940588932804b 0x1644007800d000a 0x1f45314005800e 0xfc09a80bd0426)) (q (w 0x2c5414e814909ca 0xd3432480c50176 0x2814048830905ee 0x9602684f5150a) (w 0x10dc01480270055 0x2a1425c82f70e92 0x98c166402789ea 0x1b4013802119be))) (q (q (w 0x1040eb802516aa 0x23ac27a84b90692 0x860268591001a 0x246401085750075) (w 0x164400688eb09ea 0x96622800a8043 0x2c012806b0f3d 0x23ac0868020804b)) (q (w 0x92010c591001a 0x2642002c00f000a 0x10c00f401d803a 0xf200fc591001a) (w 0x46c00f896f0c0a 0x7e00385f3160e 0x24644b786050149 0x17cc583801f0042))))))) (q (q (q (q (w 0x1644006801d000a 0xb408d800b000e 0x1600586a7001e 0x36002800f03fd) (w 0x3e00180230a51 0x760068e6b000d 0x1a9c05b800f0135 0x13440058007003a)) (q (w 0x32002c00d000a 0x862002c00500d6 0x3b437382cf0172 0x1e403980f507ba) (w 0x28a43c08154800f 0x2e1b684e7105a 0x1cb405780130001 0x1574005882d1452))) (q (q (w 0x2e9a005c1af01f6 0x157410584db0ee6 0x145a0400b8016 0x1400a8036801b) (w 0x6414881cc801f 0x9e404e8780802b 0x260a00ec019040a 0x1401b810b0dfe)) (q (w 0x4388801c803f 0x33340098b2d015a 0x274638872d0fe2 0x2c44b82030cb2) (w 0x5441884bd003e 0x25dc07d8205035e 0x1404024890b07ea 0x30b42fc806b124a)))) (q (q (q (w 0x25845b8822b1826 0x15bc4be8979127a 0x3c01b80c3130a 0x600c8003000a) (w 0xc00c89cf0129 0x14061856f001e 0x2c527890a8017 0xc000803712ee)) (q (w 0x144c2400b800a 0x27b432c89ac8027 0xbc00d88970146 0x13dc2b9834306ca) (w 0x17c00b85f7040a 0x30c2b789791216 0x3c0008413006e 0xc00c800b0026))) (q (q (w 0x293c01b4001800a 0x600280030002 0x1400080c30065 0x16001800d0003) (w 0x38ba005c0030109 0x1344073800b012a 0x4400180190002 0x1c2f380b68017)) (q (w 0x140058017158a 0x22002c0030022 0x400880050bce 0xc400840018006) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h92 h106 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754766 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1799,Z2661⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u120 Z2892 120)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R u92 Z1438 92),Z2266,Z3283⟩,⟨⟨Z756,(R Z4121 u106 106),Z756,Z756⟩,Z1586,Z2424,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3897,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z985 u81 81),(R Z1842 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,Z1222,Z2042,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z586 u28 28),Z4066,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1490 85),(R u101 Z2322 101),Z3341⟩,⟨⟨Z788,Z4140,Z788,Z788⟩,Z1614,Z2462,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R Z2777 u56 56)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,(R u92 Z1316 92),Z2059,(R u121 Z3143 121)⟩,⟨⟨Z657,Z4083,Z657,Z657⟩,Z1527,Z2359,Z3465⟩,⟨⟨Z811,Z4161,Z811,Z811⟩,(R u101 (R u65 Z1692 65) 101),Z2574,Z3716⟩⟩,⟨⟨⟨Z161,Z3938,Z161,Z161⟩,(R u85 Z1107 85),(R u101 Z1933 101),(R Z2829 u56 56)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,(R u92 Z1375 92),Z2201,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z701,(R Z4103 u106 106),Z701,Z701⟩,Z1549,Z2391,Z3521⟩,⟨Z897,Z1757,Z2626,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,Z1809,(R Z2668 u56 56)⟩,⟨⟨Z300,Z3963,Z300,Z300⟩,Z1187,(R u101 Z1996 101),(R u120 Z2908 120)⟩,⟨⟨Z547,Z4053,Z547,Z547⟩,(R u92 Z1444 92),(R Z2271 u106 106),Z3320⟩,⟨⟨Z773,Z4125,Z773,Z773⟩,Z1591,Z2428,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,Z996,Z1846,(R u120 Z2690 120)⟩,⟨⟨Z405,Z3981,Z405,Z405⟩,(R u120 Z1227 120),Z2046,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4070,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1501,Z2332,Z3417⟩,⟨⟨Z793,Z4145,Z793,Z793⟩,(R Z1628 u28 28),Z2474,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨⟨Z471,Z4018,Z471,Z471⟩,(R Z1339 u122 122),(R Z2112 u106 106),Z3158⟩,⟨⟨(R Z668 u69 69),Z4087,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1536,Z2371,Z3491⟩,⟨Z816,Z1712,(R Z2591 u122 122),Z3722⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u120 Z2840 120)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u92 Z1423 92),Z2214,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z713,Z4107,Z713,Z713⟩,Z1557,Z2401,Z3545⟩,⟨Z920,Z1770,Z2639,Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z969,Z1814,Z2677⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,Z1199,(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R u21 Z1455 21),(R u37 Z2278 37),Z3325⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1597,Z2435,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3907 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),Z1853,Z2697⟩,⟨⟨(R u1 Z417 1),Z3989,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),Z2050,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z618,Z4074,Z618,Z618⟩,Z1512,Z2342,Z3434⟩,⟨⟨Z797,Z4151,Z797,Z797⟩,(R u92 Z1637 92),(R Z2484 u128 128),Z3670⟩⟩,⟨⟨⟨Z151,(R Z3929 u106 106),Z151,Z151⟩,Z1076,Z1905,Z2797⟩,⟨⟨Z475,Z4022,Z475,Z475⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2170,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z677,Z4091,Z677,Z677⟩,Z1540,Z2382,Z3505⟩,⟨Z821,Z1727,Z2600,Z3749⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,(R u21 Z1131 21),Z1957,Z2850⟩,⟨⟨Z517,Z4040,Z517,Z517⟩,(R u92 Z1430 92),(R Z2221 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,Z1562,Z2413,Z3574⟩,⟨Z927,Z1775,(R Z2645 u123 123),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,Z1830,Z2681⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,Z1216,Z2022,(R u121 Z2943 121)⟩,⟨⟨Z559,Z4062,Z559,Z559⟩,(R u85 Z1482 85),(R u101 Z2313 101),Z3333⟩,⟨⟨Z783,Z4134,Z783,Z783⟩,Z1601,(R Z2457 u44 44),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1017 92),Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3999,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1282 u81 81),(R u120 Z2054 120),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z645,Z4079,Z645,Z645⟩,Z1516,Z2348,Z3445⟩,⟨⟨Z806,Z4157,Z806,Z806⟩,(R Z1656 u128 128),(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨Z157,Z3933,Z157,Z157⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z2806⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,(R (R Z1367 u25 25) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,Z1544,Z2387,Z3512⟩,⟨(R u21 (R u1 Z836 1) 21),Z1737,(R (R Z2615 u49 49) u59 59),Z3760⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u120 Z2886 120)⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R u92 Z1434 92),Z2256,Z3271⟩,⟨⟨Z744,(R Z4116 u106 106),Z744,Z744⟩,Z1571,Z2417,Z3579⟩,⟨(R Z932 u81 81),Z1788,Z2651,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1800,Z2662⟩,⟨⟨Z291,Z3959,Z291,Z291⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R u120 Z2897 120)⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,(R u92 Z1439 92),Z2267,Z3317⟩,⟨⟨Z764,(R Z4122 u106 106),Z764,Z764⟩,Z1587,Z2425,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z988 u81 81),(R Z1843 u44 44),Z2687⟩,⟨⟨Z402,Z3978,Z402,Z402⟩,(R u120 Z1223 120),(R u120 Z2043 120),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4067,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2325,Z3372⟩,⟨⟨Z789,Z4141,Z789,Z789⟩,Z1615,Z2465,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u120 Z2790 120)⟩,⟨⟨Z462,Z4013,Z462,Z462⟩,(R u92 Z1325 92),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨⟨Z660,Z4084,Z660,Z660⟩,Z1530,Z2365,Z3467⟩,⟨⟨Z812,Z4165,Z812,Z812⟩,(R u101 (R u65 Z1698 65) 101),Z2577,Z3718⟩⟩,⟨⟨⟨Z172,Z3939,Z172,Z172⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u120 Z2837 120)⟩,⟨⟨Z502,Z4033,Z502,Z502⟩,(R Z1393 u123 123),Z2205,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z705,Z4104,Z705,Z705⟩,Z1552,Z2392,Z3522⟩,⟨Z898,(R Z1760 u106 106),Z2627,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,Z1810,(R u120 Z2674 120)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,Z1190,(R u101 Z1997 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z550,(R Z4054 u106 106),Z550,Z550⟩,(R u92 Z1445 92),(R Z2272 u106 106),Z3321⟩,⟨⟨Z774,Z4126,Z774,Z774⟩,Z1592,Z2429,Z3620⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,Z999,Z1847,(R u120 Z2691 120)⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u92 Z597 92),Z4071,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1503,Z2333,Z3427⟩,⟨⟨Z794,Z4146,Z794,Z794⟩,(R Z1629 u28 28),Z2479,Z3665⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u120 Z2794 120)⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,Z1341,Z2135,Z3192⟩,⟨⟨(R Z669 u69 69),Z4088,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1537,Z2375,Z3495⟩,⟨Z817,Z1723,(R Z2592 u122 122),Z3724⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,Z1128,(R u101 Z1939 101),(R u120 Z2841 120)⟩,⟨⟨Z513,Z4037,Z513,Z513⟩,(R u92 Z1424 92),(R Z2217 u123 123),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z715,Z4108,Z715,Z715⟩,Z1558,Z2409,Z3547⟩,⟨Z922,Z1771,(R Z2641 u123 123),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z1818,(R u120 Z2678 120)⟩,⟨⟨Z336,Z3968,Z336,Z336⟩,(R Z1205 u56 56),Z2009,(R u121 Z2940 121)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2304 101),Z3327⟩,⟨⟨Z778,Z4131,Z778,Z778⟩,Z1598,Z2437,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1013 u28 28),Z1855,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u120 Z2051 120),Z3052⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,Z1513,Z2343,Z3436⟩,⟨⟨Z799,Z4152,Z799,Z799⟩,(R u92 Z1638 92),(R Z2485 u128 128),Z3672⟩⟩,⟨⟨⟨Z152,Z3930,Z152,Z152⟩,(R u21 Z1077 21),(R u37 Z1906 37),Z2798⟩,⟨⟨Z477,(R Z4023 u106 106),Z477,Z477⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2188,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z683,Z4092,Z683,Z683⟩,Z1541,Z2383,Z3508⟩,⟨Z822,Z1728,Z2601,Z3756⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u21 Z1132 21),Z1958,Z2851⟩,⟨⟨Z518,Z4041,Z518,Z518⟩,(R u92 Z1431 92),(R Z2222 u123 123),Z3267⟩,⟨⟨Z722,Z4113,Z722,Z722⟩,Z1563,Z2414,Z3575⟩,⟨Z929,Z1782,Z2647,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,Z1837,Z2682⟩,⟨⟨Z378,Z3972,Z378,Z378⟩,(R u120 Z1217 120),Z2026,(R u121 Z2944 121)⟩,⟨⟨Z565,Z4063,Z565,Z565⟩,(R u85 Z1484 85),(R u101 Z2316 101),Z3335⟩,⟨⟨Z784,Z4136,Z784,Z784⟩,Z1602,(R Z2458 u44 44),Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1020 92),Z1868,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4001,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2055,(R u121 Z3132 121)⟩,⟨⟨Z647,Z4080,Z647,Z647⟩,Z1517,Z2353,Z3452⟩,⟨⟨Z807,Z4158,Z807,Z807⟩,Z1659,(R Z2537 u81 81),Z3708⟩⟩,⟨⟨⟨Z158,Z3934,Z158,Z158⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2823⟩,⟨⟨Z488,Z4027,Z488,Z488⟩,(R u92 Z1369 92),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z693,Z4100,Z693,Z693⟩,Z1545,Z2388,Z3514⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R (R Z2616 u49 49) u59 59),Z3761⟩⟩,⟨⟨⟨Z284,Z3953,Z284,Z284⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u120 Z2888 120)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,(R u92 Z1435 92),Z2257,Z3274⟩,⟨⟨Z747,(R Z4117 u106 106),Z747,Z747⟩,Z1572,Z2418,Z3591⟩,⟨(R Z933 u81 81),Z1791,Z2655,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1801,Z2663⟩,⟨⟨(R Z296 u69 69),Z3960,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,(R u92 Z1440 92),Z2268,Z3318⟩,⟨⟨Z771,(R Z4123 u106 106),Z771,Z771⟩,Z1588,Z2426,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R Z1844 u44 44),Z2688⟩,⟨⟨Z403,Z3979,Z403,Z403⟩,(R u120 Z1224 120),Z2044,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4068 u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1496,Z2329,Z3395⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,Z1621,Z2466,Z3660⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z463,Z4015,Z463,Z463⟩,(R u92 Z1326 92),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R Z665 u69 69),Z4085,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1532,Z2369,Z3471⟩,⟨⟨Z813,Z4166,Z813,Z813⟩,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3719⟩⟩,⟨⟨⟨Z174,Z3940,Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u120 Z2838 120)⟩,⟨⟨(R Z507 u106 106),Z4034,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u92 Z1421 92),Z2207,(R Z3236 u59 59)⟩,⟨⟨Z706,Z4105,Z706,Z706⟩,Z1553,Z2394,Z3524⟩,⟨Z899,(R Z1763 u106 106),Z2630,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,Z1811,Z2675⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,Z1193,(R u101 Z1998 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z551,Z4055,Z551,Z551⟩,Z1447,(R Z2273 u106 106),Z3322⟩,⟨⟨Z775,Z4127,Z775,Z775⟩,Z1595,Z2430,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3905,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,Z1849,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z408 1),Z3985,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1229,Z2048,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u92 Z611 92),Z4072,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1504,Z2340,Z3432⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,(R Z1631 u28 28),(R Z2482 u128 128),Z3666⟩⟩,⟨⟨⟨Z149,Z3927,Z149,Z149⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u120 Z2795 120)⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,Z1358,(R u58 Z2136 58),Z3194⟩,⟨⟨(R Z670 u69 69),Z4089,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1538,(R Z2377 u106 106),Z3496⟩,⟨Z818,Z1724,(R Z2593 u122 122),Z3742⟩⟩,⟨⟨⟨Z180,Z3945,Z180,Z180⟩,Z1129,(R u101 Z1940 101),(R u120 Z2842 120)⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,(R u92 Z1427 92),(R Z2219 u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,Z1559,Z2411,Z3564⟩,⟨Z924,Z1773,(R Z2642 u123 123),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1822,(R u120 Z2679 120)⟩,⟨⟨Z346,Z3969,Z346,Z346⟩,Z1214,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z557,Z4059,Z557,Z557⟩,(R u85 Z1475 85),(R u101 Z2307 101),Z3328⟩,⟨⟨Z780,Z4132,Z780,Z780⟩,Z1599,Z2444,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1014 u28 28),Z1865,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),(R Z3995 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),Z2052,(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,Z1514,Z2344,Z3437⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,(R u92 Z1644 92),(R Z2486 u128 128),Z3689⟩⟩,⟨⟨⟨Z155,Z3931,Z155,Z155⟩,(R u21 Z1078 21),(R u37 Z1907 37),Z2799⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z684,Z4097,Z684,Z684⟩,Z1542,Z2385,Z3509⟩,⟨Z823,Z1732,Z2604,Z3758⟩⟩,⟨⟨⟨Z188,(R Z3950 u106 106),Z188,Z188⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z2852⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,(R u92 Z1432 92),Z2254,Z3268⟩,⟨⟨Z723,(R Z4114 u106 106),Z723,Z723⟩,Z1566,Z2415,Z3577⟩,⟨(R Z930 u81 81),Z1785,Z2649,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R Z1839 u44 44),(R u120 Z2684 120)⟩,⟨⟨Z383,Z3973,Z383,Z383⟩,(R u120 Z1218 120),Z2029,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z566,Z4064,Z566,Z566⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3337⟩,⟨⟨Z785,Z4138,Z785,Z785⟩,Z1604,(R Z2460 u44 44),Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1026 92),Z1869,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R (R Z1309 u25 25) u28 28),(R u120 Z2056 120),(R u121 Z3137 121)⟩,⟨⟨Z648,(R Z4081 u106 106),Z648,Z648⟩,Z1519,Z2354,Z3454⟩,⟨⟨Z808,Z4159,Z808,Z808⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3710⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,(R u85 Z1105 85),Z1931,Z2824⟩,⟨⟨Z491,Z4029,Z491,Z491⟩,(R u92 Z1372 92),(R (R Z2196 u41 41) u59 59),Z3231⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,Z1546,Z2389,Z3515⟩,⟨Z883,Z1751,(R (R Z2618 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨Z286,Z3954,Z286,Z286⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u120 Z2889 120)⟩,⟨⟨Z528,Z4047,Z528,Z528⟩,(R u92 Z1436 92),Z2258,Z3276⟩,⟨⟨Z749,(R Z4118 u106 106),Z749,Z749⟩,Z1582,Z2420,Z3602⟩,⟨Z936,Z1796,Z2656,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1808,Z2667⟩,⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R u101 Z1995 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z545,Z4052,Z545,Z545⟩,(R u92 Z1441 92),Z2269,Z3319⟩,⟨⟨Z772,Z4124,Z772,Z772⟩,Z1589,Z2427,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,Z1845,Z2689⟩,⟨⟨Z404,Z3980,Z404,Z404⟩,(R u120 Z1226 120),(R u120 Z2045 120),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4069,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1500,Z2330,Z3412⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,(R Z1627 u28 28),Z2472,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z470,Z4017,Z470,Z470⟩,(R u92 Z1328 92),(R u121 Z2109 121),Z3155⟩,⟨⟨(R Z666 u69 69),Z4086,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1533,Z2370,Z3488⟩,⟨⟨Z814,Z4167,Z814,Z814⟩,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3721⟩⟩,⟨⟨⟨Z176,Z3941,Z176,Z176⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨⟨(R Z508 u106 106),Z4035,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u92 Z1422 92),Z2211,Z3257⟩,⟨⟨Z710,Z4106,Z710,Z710⟩,Z1554,Z2399,Z3525⟩,⟨Z908,Z1765,Z2636,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3868,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z968,Z1813,Z2676⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z1196,(R u101 Z1999 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R u21 Z1449 21),(R Z2275 u106 106),Z3323⟩,⟨⟨Z776,Z4128,Z776,Z776⟩,Z1596,Z2432,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),Z1850,Z2693⟩,⟨⟨(R u1 Z411 1),Z3987,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1265 121),(R u120 Z2049 120),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z613,Z4073,Z613,Z613⟩,Z1511,Z2341,Z3433⟩,⟨⟨Z796,Z4149,Z796,Z796⟩,(R Z1632 u28 28),Z2483,Z3668⟩⟩,⟨⟨⟨Z150,Z3928,Z150,Z150⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2139 u41 41) u44 44),Z3204⟩,⟨⟨Z671,Z4090,Z671,Z671⟩,Z1539,(R Z2380 u106 106),Z3501⟩,⟨Z819,Z1726,Z2594,Z3746⟩⟩,⟨⟨⟨Z182,Z3946,Z182,Z182⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2849⟩,⟨⟨Z516,(R Z4039 u106 106),Z516,Z516⟩,(R u92 Z1429 92),(R Z2220 u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z720,Z4111,Z720,Z720⟩,Z1560,Z2412,Z3572⟩,⟨Z925,Z1774,(R Z2644 u123 123),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,Z979,Z1825,(R u120 Z2680 120)⟩,⟨⟨Z359,(R Z3970 u106 106),Z359,Z359⟩,(R u120 Z1215 120),Z2016,(R u121 Z2942 121)⟩,⟨⟨Z558,Z4060,Z558,Z558⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3331⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,Z1600,(R Z2456 u44 44),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1015 u28 28),Z1866,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),(R u120 Z2053 120),(R u92 Z3098 92)⟩,⟨⟨(R Z644 u5 5),Z4078,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1515,Z2345,Z3439⟩,⟨⟨Z805,Z4156,Z805,Z805⟩,(R u92 Z1649 92),(R Z2487 u128 128),Z3694⟩⟩,⟨⟨⟨Z156,Z3932,Z156,Z156⟩,(R u21 Z1085 21),(R u37 Z1909 37),Z2804⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z688,Z4098,Z688,Z688⟩,Z1543,Z2386,Z3510⟩,⟨Z824,Z1734,Z2613,Z3759⟩⟩,⟨⟨⟨Z191,Z3951,Z191,Z191⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2858⟩,⟨⟨Z520,Z4043,Z520,Z520⟩,(R u92 Z1433 92),Z2255,Z3270⟩,⟨⟨Z724,(R Z4115 u106 106),Z724,Z724⟩,Z1569,Z2416,Z3578⟩,⟨(R Z931 u81 81),Z1787,Z2650,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z983 u81 81),(R Z1840 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z393,Z3975,Z393,Z393⟩,(R u120 Z1221 120),(R Z2034 u56 56),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z567,Z4065,Z567,Z567⟩,(R u85 Z1488 85),(R u101 Z2320 101),Z3339⟩,⟨⟨Z787,Z4139,Z787,Z787⟩,Z1606,(R Z2461 u44 44),Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,Z1870,(R Z2775 u56 56)⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,(R u92 Z1315 92),(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨⟨Z651,(R Z4082 u106 106),Z651,Z651⟩,Z1525,Z2358,Z3458⟩,⟨⟨Z810,Z4160,Z810,Z810⟩,(R u37 (R u1 Z1672 1) 37),(R Z2564 u49 49),Z3715⟩⟩,⟨⟨⟨Z160,Z3937,Z160,Z160⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2826⟩,⟨⟨Z496,Z4031,Z496,Z496⟩,(R u92 Z1373 92),Z2198,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z697,Z4102,Z697,Z697⟩,Z1547,Z2390,Z3517⟩,⟨Z894,Z1754,(R Z2619 u59 59),Z3763⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u120 Z2891 120)⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,(R u92 Z1437 92),Z2259,Z3280⟩,⟨⟨Z751,(R Z4119 u106 106),Z751,Z751⟩,Z1583,Z2421,Z3613⟩,⟨Z941,Z1797,Z2657,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
