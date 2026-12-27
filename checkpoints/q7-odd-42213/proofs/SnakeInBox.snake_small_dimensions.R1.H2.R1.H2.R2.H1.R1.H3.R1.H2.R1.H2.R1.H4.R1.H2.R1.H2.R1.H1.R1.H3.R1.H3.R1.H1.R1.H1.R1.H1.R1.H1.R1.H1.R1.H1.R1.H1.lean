import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 11879686309) (lf 1008921229322158224) (lf 16980549845)) (node (lf 918828892453707908) (lf 1098981675319459988) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 14429642887) (lf 17114325179) (lf 9371954918371161194654) (lf 3440955)) (node (lf 10773132750418941878276) (lf 57729796874311) (lf 57731139051561) (lf 3506547))) (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 51132995510293) (lf 8121024568)) (node (lf 936845489248239752) (lf 1107989974220062870) (lf 68725718556749) (lf 3227907)) (node (lf 17044376608787) (lf 17248526513) (lf 1153045214564909264) (lf 3244363)) (node (lf 30239321546759) (lf 8560262138234951729288) (lf 68726792429645) (lf 3539327))) (node (node (node (lf 13355786375) (lf 1753174) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 1540282755446358038) (lf 8523833403)) (node (lf 46732801122309) (lf 12550824091) (lf 9298167940976811344076) (lf 3440925)) (node (lf 85837127537679366701088780) (lf 117111747322053) (lf 9003074085041039229124) (lf 3391835)) (node (lf 1035923583082487942) (lf 15906480325) (lf 131407143362735) (lf 125354795368476))) (node (node (node (lf 13490004101) (lf 136354877866086) (lf 13490004101) (lf 13490004101)) (lf 29140480991253) (lf 15101272279) (lf 139104127525053)) (node (lf 117110136283269) (lf 12685058205) (lf 52232909938719) (lf 3244331)) (node (lf 999886538786652302) (lf 56630687948871) (lf 131407143297191) (lf 3539301)) (node (lf 792726454291169416) (lf 13893165199) (lf 2056439) (lf 139648580960286)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 6107603027) (lf 16443416757)) (node (lf 96216999387271) (lf 34638307680279) (lf 14698569883) (lf 141304359002361)) (node (lf 118208171532423) (lf 12819226783) (lf 1843297) (lf 3547567)) (node (lf 125905692598437) (lf 12101532526851584983048) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 12544200348022960848916) (lf 141303956185305)) (node (lf 10134659219) (lf 66524279119913) (lf 123709890977949) (lf 3350935)) (node (lf 102815008792731) (lf 17181425840) (lf 194620404039779) (lf 3391829)) (node (lf 10846928735012546469894) (lf 1695949) (lf 139104127590605) (lf 109960827043856))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 122610110881991) (lf 16980598971)) (node (lf 14295408787) (lf 68723570860085) (lf 9298154428528259072156) (lf 3473695)) (node (lf 103914386186389) (lf 125907571875973) (lf 9003074083391570215076) (lf 3375457)) (node (lf 89464347826477860678582308) (lf 15906480269) (lf 1007715) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 2064508) (lf 110512261177481) (lf 110512261177481)) (lf 11363464596172608782356) (lf 123709622493385) (lf 9445872513899808129212)) (node (lf 47830836371475) (lf 16980091037) (lf 140202833862875) (lf 3375413)) (node (lf 18144022470673) (lf 127007486189767) (lf 9076843046387410583718) (lf 3457383)) (node (lf 1044931881915941000) (lf 1712209) (lf 2056419) (lf 123156577386536)))) (node (node (node (node (lf 2483101701) (lf 1490998) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 6107586579) (lf 16712130743)) (node (lf 783713206245908614) (lf 11437260579666835849238) (lf 68725718605909) (lf 17249067233)) (node (lf 14563860617) (lf 140200551866551) (lf 12986944728738600452128) (lf 3227975)) (node (lf 99517413499013) (lf 119310502125705) (lf 136904835899593) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 9003002018649834406084) (lf 1121531563521933528)) (node (lf 14161207443) (lf 94905178124558541550665754) (lf 139103322218709) (lf 3547567)) (node (lf 837756402579759250) (lf 55530505183301) (lf 13134568226422340206660) (lf 3539285)) (node (lf 100616656707719) (lf 1679437) (lf 130307430383788) (lf 138548129792016))) (node (node (node (lf 40134925950983) (lf 138553498501216) (lf 40134925950983) (lf 40134925950983)) (lf 12282405043) (lf 8191327264458147414166) (lf 2072701)) (node (lf 10537312389) (lf 11658617006051033448476) (lf 69825498701915) (lf 3227943)) (node (lf 990895282651873428) (lf 125908377182341) (lf 61029808365607) (lf 3514795)) (node (lf 89464347826477860678565896) (lf 6376005711) (lf 811059) (lf 116558836432926))) (node (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 103915996995749) (lf 16711885013) (lf 69826438225983)) (node (lf 47832446984199) (lf 9298010295745849426076) (lf 123710025162911) (lf 3506485)) (node (lf 1351717) (lf 127007083520135) (lf 66527500755045) (lf 3342701)) (node (lf 1532079) (lf 53331750363153) (lf 1859763) (lf 139649252048936)))) (node (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 14698602707) (lf 16577781943)) (node (lf 792713258540826760) (lf 855784546461073558) (lf 68725987057749) (lf 17249018081)) (node (lf 118757323341960) (lf 9371806279240076607646) (lf 141302345474265) (lf 3457353)) (node (lf 1026915284316102788) (lf 128107668906121) (lf 1117020816129425608) (lf 3383707))) (node (node (node (lf 4764917767) (lf 139652204838996) (lf 4764917767) (lf 4764917767)) (lf 11879702697) (lf 9003002017000365523092) (lf 8523849851)) (node (lf 1220629) (lf 16845873339) (lf 139103322218653) (lf 3178773)) (node (lf 981886983952621714) (lf 55531042086981) (lf 130307766132933) (lf 3473751)) (node (lf 127005875364007) (lf 14027432133) (lf 69826438291503) (lf 100066027552796))) (node (node (node (lf 13490004103) (lf 136354743648356) (lf 13490004103) (lf 13490004103)) (lf 12282388627) (lf 9076798001593970114710) (lf 14020088513050138345532)) (node (lf 14295408773) (lf 16980091067) (lf 53332690001951) (lf 3457321)) (node (lf 86441664234464075638292494) (lf 1630279) (lf 13208364209916567142438) (lf 3391845)) (node (lf 128104447402121) (lf 14966989007) (lf 2056437) (lf 126454441230366))) (node (node (lf 112710479126669) (lf 1098981675319574692) (lf 16711885001) (lf 14093884496544365527102)) (node (lf 10671546503) (lf 69823216672799) (lf 122609976598687) (lf 3424567)) (node (lf 55528894308389) (lf 1035941177416278150) (lf 66527500754985) (lf 3482023)) (node (lf 4094042157) (lf 123709085556881) (lf 16712114405) (lf 125356405981236))))) (node (node (node (node (node (lf 141838207991812) (lf 139650057355316) (lf 141838207991812) (lf 141838207991812)) (lf 12685025453) (lf 1008921229187940496) (lf 16980549813)) (node (lf 17043571204103) (lf 1499191) (lf 14832853203) (lf 9445881521099197104318)) (node (lf 14429905047) (lf 12819292335) (lf 9371954918371161129118) (lf 3178813)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 66527500509225) (lf 3539315))) (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 1531274456545771588) (lf 991288)) (node (lf 1543675923) (lf 31339772813353) (lf 68725718556701) (lf 3252619)) (node (lf 32437673631771) (lf 12752224432) (lf 1153045214430691536) (lf 3293515)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 68726792429613) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 797232803100295312) (lf 1540278906820018198) (lf 8255135803)) (node (lf 10182836931262867980292) (lf 16845856923) (lf 8265136760400524181660) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 9003074085041039229092) (lf 3440987)) (node (lf 1035927981531652230) (lf 13758931085) (lf 139654017630382) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (lf 33538930286613) (lf 136903762043081) (lf 9445872513900345131228)) (node (lf 7822230220957683957892) (lf 16980091061) (lf 69825364418639) (lf 3260715)) (node (lf 999903581552459926) (lf 56630687883271) (lf 9076870068535266394310) (lf 3359079)) (node (lf 1044931881915957412) (lf 16040845519) (lf 2023651) (lf 98967321215016)))) (node (node (node (node (lf 9798992004) (lf 123157516910646) (lf 9798992004) (lf 9798992004)) (lf 11611185293) (lf 5704933395) (lf 17114800375)) (node (lf 96217938927759) (lf 11437260579666835947558) (lf 9224371956933029675162) (lf 17249067261)) (node (lf 118209782145159) (lf 17114325167) (lf 1585320401457348688) (lf 3178821)) (node (lf 99517145063557) (lf 12101532530700077023240) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 1531274456545656852) (lf 9445854497302812360920)) (node (lf 10403094675) (lf 1531963) (lf 139103053766869) (lf 3416479)) (node (lf 120409073885339) (lf 17181409456) (lf 15504023779) (lf 3424597)) (node (lf 100617059377319) (lf 1794253) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 119311441649815) (lf 17114816731)) (node (lf 99516339626131) (lf 68723570810925) (lf 9298167940976408625308) (lf 3522847)) (node (lf 121508719730837) (lf 125908377247941) (lf 9003074085041038983332) (lf 3408225)) (node (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 1007699) (lf 139648446742556))) (node (node (node (lf 13490266249) (lf 2080894) (lf 13490266249) (lf 13490266249)) (lf 11363446580124630417428) (lf 136904298930389) (lf 9335178535360133824700)) (node (lf 47832446984211) (lf 103915996946589) (lf 123710025195679) (lf 3391797)) (node (lf 53328528793629) (lf 113812943986823) (lf 9076870068535266164902) (lf 3506535)) (node (lf 163831125229612) (lf 53331750412361) (lf 2056403) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14430150867) (lf 17114783975)) (node (lf 927837190414786694) (lf 11437260579116744491030) (lf 51133398294557) (lf 141304224751841)) (node (lf 14563844233) (lf 105015642808479) (lf 1585320401457250336) (lf 3375433)) (node (lf 125906229502117) (lf 128106595147913) (lf 136904835899561) (lf 3506557))) (node (node (node (lf 1105927) (lf 1736788) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 8117540287063797563540) (lf 1153058410315186392)) (node (lf 12013756563) (lf 12819341499) (lf 123709890928797) (lf 3383707)) (node (lf 981871590655615122) (lf 55531042054213) (lf 13134568226422340206628) (lf 3359063)) (node (lf 127005875314855) (lf 6241787981) (lf 138554371571884) (lf 86871887822876))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 12147990677) (lf 11658900734477227884572) (lf 53332690034719) (lf 3375401)) (node (lf 990895282651873420) (lf 954875284611965060) (lf 13208364209916567371846) (lf 3228003)) (node (lf 92919941079177) (lf 7449747535) (lf 679987) (lf 117658348077086))) (node (node (lf 9887797121270329483268) (lf 103915996881045) (lf 136904298930377) (lf 1720444884832075870)) (node (lf 10671546515) (lf 1564735) (lf 140202833862863) (lf 3522869)) (node (lf 29140078370853) (lf 127008023109831) (lf 57731273498697) (lf 3244399)) (node (lf 12483674284) (lf 123709085573321) (lf 1728691) (lf 109963242962996)))) (node (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 14430134419) (lf 16577650871)) (node (lf 936828446616682632) (lf 1107989974220161190) (lf 53332555767837) (lf 1157564759124410592)) (node (lf 14496743560) (lf 12819341489) (lf 141302345474257) (lf 3490121)) (node (lf 1026919682631049348) (lf 8560262142083443769540) (lf 1049465172316979368) (lf 3408255))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 9003002018649834291348) (lf 8389615707)) (node (lf 29139004465171) (lf 12819325107) (lf 139103053717709) (lf 3227925)) (node (lf 1286173) (lf 55531042021381) (lf 130307766132901) (lf 3490135)) (node (lf 127005338427527) (lf 14832771277) (lf 1648378493358686254) (lf 109961632350236))) (node (node (node (lf 110512261111943) (lf 138553766936676) (lf 110512261111943) (lf 110512261111943)) (lf 837769598330101906) (lf 136903762043093) (lf 1711436585126035516)) (node (lf 14295670933) (lf 103916399665309) (lf 69825498701903) (lf 3506473)) (node (lf 86441664369572614550798358) (lf 47834058006599) (lf 131407277777063) (lf 3424613)) (node (lf 97318121808009) (lf 16040730831) (lf 2007267) (lf 1294366))) (node (node (lf 112710479093893) (lf 1098981675319574676) (lf 9150593986187843240136) (lf 141304358887615)) (node (lf 12282224791) (lf 69823216607263) (lf 140202699579551) (lf 3473719)) (node (lf 55528088969221) (lf 1035945575865442438) (lf 57731273269289) (lf 3359091)) (node (lf 7315267629) (lf 123709085524113) (lf 16712114389) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 109963377180726) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 1728595) (lf 16443547861)) (node (lf 25840603766799) (lf 34638441930775) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 118209782145171) (lf 12819292319) (lf 9371954918370892693662) (lf 3277117)) (node (lf 99517413531813) (lf 12101532530700077023300) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 10000375941) (lf 136352864600136) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 1531274456545771540) (lf 8121024568)) (node (lf 1812111379) (lf 66524279136309) (lf 123709890978005) (lf 3293443)) (node (lf 50029859676187) (lf 140750240579760) (lf 1859683) (lf 3342667)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 1639370194458083372) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 1540282755446259734) (lf 17114833147)) (node (lf 10537312403) (lf 9224227824150620029082) (lf 9298167940976811344028) (lf 3408159)) (node (lf 85837127663780156267462668) (lf 125908377215173) (lf 8707908163813707907236) (lf 3490139)) (node (lf 1384489) (lf 15906611405) (lf 131407076245678) (lf 1277980))) (node (node (node (lf 11342585993) (lf 139653412798566) (lf 11342585993) (lf 11342585993)) (lf 33538661720085) (lf 14564384969) (lf 9445872513900345131196)) (node (lf 1237015) (lf 12684992669) (lf 69825364418591) (lf 3309867)) (node (lf 999903581552459918) (lf 12027736546106405347334) (lf 9076870068535266394278) (lf 3408231)) (node (lf 1044928033423917192) (lf 14966972559) (lf 2023635) (lf 109962437656616)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 6107619411) (lf 16712130791)) (node (lf 113811198713999) (lf 11437260579666835947542) (lf 1810525) (lf 141304358969569)) (node (lf 7896026205551422750854) (lf 17114325151) (lf 12986944728738600452128) (lf 3227973)) (node (lf 125906229469349) (lf 12101532530700077006856) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 121510330785941) (lf 1153058410315284712)) (node (lf 14161191059) (lf 4228358203) (lf 139103053766813) (lf 3449251)) (node (lf 102815008776339) (lf 1613893) (lf 1876069) (lf 3473749)) (node (lf 96218610196615) (lf 1794255) (lf 130307497500845) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 1835104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959873587) (lf 122609976533143) (lf 17114816699)) (node (lf 117108525670547) (lf 68723570810909) (lf 1826911) (lf 3178789)) (node (lf 846763051944411276) (lf 117111747289221) (lf 1892455) (lf 3440993)) (node (lf 89464347826474012186542088) (lf 1695823) (lf 1007667) (lf 100066161770526))) (node (node (node (lf 7379454313395251101828) (lf 138555109113976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464594523139899412) (lf 15101272277) (lf 9445872510601273245884)) (node (lf 47830836371463) (lf 139100905971885) (lf 123710025162959) (lf 3424565)) (node (lf 53328528793617) (lf 127008023060679) (lf 9076870067985174806694) (lf 3539303)) (node (lf 1433773) (lf 53331750395977) (lf 2056371) (lf 126455112319016)))) (node (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 14698586323) (lf 17114783927)) (node (lf 927837191354310790) (lf 100617327796375) (lf 68725718605853) (lf 17249050873)) (node (lf 10067542152) (lf 140200551833775) (lf 1585320401323032608) (lf 3408201)) (node (lf 125906229436549) (lf 128106595131529) (lf 128108474212521) (lf 3539325))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 9003002018649834406036) (lf 1153058410180968664)) (node (lf 14161240211) (lf 12685107379) (lf 139103322218701) (lf 3178765)) (node (lf 981886983952629915) (lf 46734143692805) (lf 13134550210374361710628) (lf 3408215)) (node (lf 127004935774343) (lf 6241755205) (lf 1957999) (lf 92369446043676))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 9076770979996205891734) (lf 1711436586065690716)) (node (lf 14295474325) (lf 12685107381) (lf 53332690001999) (lf 3408169)) (node (lf 990895282651824268) (lf 1026932878649892996) (lf 13208364209916567371814) (lf 3342691)) (node (lf 97318121824393) (lf 7449731143) (lf 1666398938913718322) (lf 123155906297886))) (node (node (lf 86321394720901) (lf 134702859460773) (lf 15101272265) (lf 1720444884832075838)) (node (lf 12282159251) (lf 69823216705591) (lf 122610245099679) (lf 3359031)) (node (lf 55528357437477) (lf 127008023044231) (lf 57731273498665) (lf 3285391)) (node (lf 1417261) (lf 123709085573265) (lf 9224480056518695862450) (lf 116560312827956)))) (node (node (node (node (lf 9463472261) (lf 123158724870216) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 981902380739747986) (lf 2039929)) (node (lf 936845489248256140) (lf 1107989974220161174) (lf 68725987057741) (lf 3162371)) (node (lf 14496727176) (lf 17248542909) (lf 141302345441489) (lf 3539273)) (node (lf 1368103) (lf 7969930299079227113608) (lf 1117020816129196200) (lf 3441023))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 11879686313) (lf 1761367) (lf 8389615675)) (node (lf 46732801122323) (lf 12819325083) (lf 139103053717661) (lf 3375389)) (node (lf 33537051025429) (lf 11953868503918762827780) (lf 128108474179749) (lf 3539287)) (node (lf 127005875298439) (lf 15906513101) (lf 140203773452495) (lf 116558702215196))) (node (node (node (lf 9731907717) (lf 139653278580836) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 14564384981) (lf 141304224653533)) (node (lf 99516339626117) (lf 139100906021045) (lf 69825498701855) (lf 3522857)) (node (lf 86441664369572614550765582) (lf 56630687899719) (lf 128108608413863) (lf 3457381)) (node (lf 128104447385737) (lf 14966972615) (lf 2007251) (lf 136350046027806))) (node (node (lf 774704907479523460) (lf 1098977826827436180) (lf 1794139) (lf 9445881521099734106334)) (node (lf 14429708439) (lf 12819325111) (lf 140202699514015) (lf 3506487)) (node (lf 55528894341157) (lf 1646665) (lf 66527500738633) (lf 3391859)) (node (lf 4094009381) (lf 941365585509941392) (lf 16712114357) (lf 1474612))))) (node (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 5839167571) (lf 16443547829)) (node (lf 43432789811215) (lf 31339772698647) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 100615985488007) (lf 17114325175) (lf 9371950412022486253726) (lf 3350935)) (node (lf 95119098552453) (lf 99135754491495030974873608) (lf 128108608659657) (lf 3449251))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 1531270608053633044) (lf 141303956283609)) (node (lf 82814444134824463330082835) (lf 66524279136297) (lf 139103322218715) (lf 3326211)) (node (lf 87421711769747) (lf 17181425852) (lf 6913040483) (lf 3375445)) (node (lf 56628540137479) (lf 181425459019852) (lf 1639378441399271468) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 12617996332616565440534) (lf 16980599003)) (node (lf 12147925139) (lf 1548349) (lf 9298167940976811278492) (lf 3440927)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 9003056068993060733092) (lf 3318163)) (node (lf 22542605918217) (lf 14832738445) (lf 139654017433774) (lf 136349911810076))) (node (node (node (lf 13490069641) (lf 2031736) (lf 13490069641) (lf 13490069641)) (lf 11363464596172608782372) (lf 16711885015) (lf 9445872513900345000124)) (node (lf 30238650327059) (lf 16980091053) (lf 123710025195735) (lf 3326251)) (node (lf 999903581552427150) (lf 118211393167559) (lf 8781695141208057757862) (lf 3424615)) (node (lf 1044931881915957384) (lf 8781650092566125265038) (lf 2023603) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 5839151123) (lf 16712130775)) (node (lf 96217938911367) (lf 11437233557518980268054) (lf 53332555817045) (lf 17249067257)) (node (lf 14563860629) (lf 105015911309471) (lf 1585320401457348640) (lf 3293509)) (node (lf 125905424130181) (lf 128107132035271) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 121510330671253) (lf 1153058410315284696)) (node (lf 10403111059) (lf 8254890043) (lf 123709890928845) (lf 3514795)) (node (lf 120407194820755) (lf 46734412161093) (lf 59930162520101) (lf 3490133)) (node (lf 127005338443943) (lf 14631420108) (lf 138554371768492) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 9076798002144061571270) (lf 1144052860663316666)) (node (lf 117110136283283) (lf 68723570745373) (lf 53332690034775) (lf 3326245)) (node (lf 990878240020267148) (lf 125907840311429) (lf 57731273482279) (lf 3490145)) (node (lf 89464347826477860678582280) (lf 5436465223) (lf 811091) (lf 109961766567966))) (node (node (node (lf 15944059559941) (lf 139654620758136) (lf 15944059559941) (lf 15944059559941)) (lf 11363464596172608667668) (lf 14564368585) (lf 2089087)) (node (lf 47832447049751) (lf 139100905971869) (lf 140202833862871) (lf 3473717)) (node (lf 53328528777233) (lf 118210990497927) (lf 1908841) (lf 3178861)) (node (lf 1532077) (lf 53331750395921) (lf 1859795) (lf 1376296)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 14295916691) (lf 16577781975)) (node (lf 114910844559497) (lf 105015642742935) (lf 53332555767885) (lf 17249050849)) (node (lf 14496743572) (lf 140200551833759) (lf 141302345490649) (lf 3424585)) (node (lf 810742502202318980) (lf 128107132035209) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 9002984002601856041108) (lf 2056315)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 123709890863261) (lf 3522835)) (node (lf 981886983818403986) (lf 55530236715013) (lf 13134568226422339960868) (lf 3424599)) (node (lf 100617059360903) (lf 7315497029) (lf 69826438291535) (lf 98966515908636))) (node (node (node (lf 11342520455) (lf 1867876) (lf 11342520455) (lf 11342520455)) (lf 12550856883) (lf 9076798002144061472918) (lf 1711436586065559612)) (node (lf 12147925125) (lf 12685107357) (lf 69825498701911) (lf 3424553)) (node (lf 34636831121431) (lf 1026937276964839556) (lf 13208337187768711561254) (lf 3375461)) (node (lf 128104984289447) (lf 14027448519) (lf 2023669) (lf 125354929586206))) (node (node (lf 95118293082253) (lf 846776247694688404) (lf 16711950553) (lf 1720444884831944766)) (node (lf 14429642899) (lf 69823216672815) (lf 140202699612319) (lf 3408183)) (node (lf 29139809902597) (lf 963883583378350214) (lf 66527500755017) (lf 3342703)) (node (lf 3288703013) (lf 123709085556937) (lf 16980582645) (lf 117659824472116)))) (node (node (node (node (lf 10000343173) (lf 125357748158536) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 1744981) (lf 991336)) (node (lf 936845489248256136) (lf 1107986125593821334) (lf 68725987057693) (lf 3187075)) (node (lf 1269787) (lf 17248542897) (lf 1153045214564942040) (lf 3162443)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 1941613) (lf 3506559))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 11879686289) (lf 1540282755446358086) (lf 8523833435)) (node (lf 46732801187861) (lf 16845889723) (lf 139103053652125) (lf 3391773)) (node (lf 33537319477269) (lf 11953940561512800755716) (lf 130307497435301) (lf 3359067)) (node (lf 819750800968704134) (lf 14832738501) (lf 140203773452463) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 1884262) (lf 11342520453) (lf 11342520453)) (lf 33538661834773) (lf 136904298930391) (lf 141304224653501)) (node (lf 117110136348821) (lf 12685058221) (lf 69825364451415) (lf 3162411)) (node (lf 855771350710796430) (lf 47833655336967) (lf 127008828350631) (lf 3506533)) (node (lf 128104984289417) (lf 16040714439) (lf 2007219) (lf 138549069316126))) (node (node (lf 918828891648401540) (lf 9002857884217955877012) (lf 104576584825608357357961242) (lf 9445881521099734106302)) (node (lf 12282159239) (lf 12819325087) (lf 9371954918371161194702) (lf 3522871)) (node (lf 55528894275589) (lf 40136939708425) (lf 66527500738601) (lf 3424627)) (node (lf 7315365933) (lf 1008921229322190992) (lf 16980549861) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a439c35d087d 0x21de02a887580ba 0xa6614c85e70541 0xa02150c7870e99) (w 0xa7213bc2770bbe 0x62c13b487984a2 0x18e433b487b81ba 0x110243fc2f910fb)) (q (w 0xc2c0f94881880e 0x172c33b43018602 0xe7e2c7839e9107 0x221602c80610015) (w 0x19a23acc78f0eb1 0x9ea334c66d0bb2 0x1e64399466d85c2 0x1bd2444c713110f))) (q (q (w 0x137443f488b8f32 0x223e3c7878c911b 0x224e32a88918e96 0x15162a285db0a95) (w 0x7ac17b819f0515 0x1a8c36686e10306 0xc34e86a10d3e 0x179c2f885648307)) (q (w 0x55415b81388a97 0x173414646cd829e 0x1abc3ce86fd0cee 0x225639b873b0d5a) (w 0xeba44bc5d30881 0x10ca274c4f309d2 0xa32219c43b0bba 0x109221dc0ef048e)))) (q (q (q (w 0x35c0054899880e 0x1e5a44ec0c71137 0x19dc3c5889f8f32 0x18e427288a18cae) (w 0x229607c800a9147 0x3bc22148a781e6 0x179422b48a9880e 0x175c13d445188a2)) (q (w 0x3841a3843688af 0x17f4301886c9157 0x1a5434c8850915b 0xbfc18481f2915f) (w 0x22c631b867885ff 0x22ce23884791031 0x22cc412846f1069 0x11e423b881c9167))) (q (q (w 0x213c23a8824916b 0x1e3c35f48b5916a 0x191434586668d7f 0x22e606d8434916f) (w 0x1ccc45dc7990e4d 0x182c3328870917b 0x21aa45fc62f0bc2 0x230e31788c18c16)) (q (w 0x18d631a85d70c65 0x1d22462c30d02bd 0x23263cb88c78f32 0x1752465c8bd084d) (w 0x1bb2466c6b30ef6 0x1de439c48cf8f0e 0x165c31a48d18ed2 0x23562e7853491a7))))) (q (q (q (q (w 0xc5e30a83170539 0x1d2c46bc78f0e51 0x236e2ca854091b3 0x1ba2463c8c70e65) (w 0xdb42b448dd8d66 0x1d3e3a8874e91bf 0x18ba470c36d08a9 0x1e1c39548e38bee)) (q (w 0x23962e586728e57 0x239e21588d90a19 0x19921a0c3410861 0x182445c48e98c8a) (w 0x23b62b8884891d7 0x7ca477c18503e5 0xf2433548f1847a 0x23d637a828a91e7))) (q (q (w 0x20062fe85f71001 0x165c47bc6110c61 0x1ffc06d883491f3 0x23ee2f686648fff) (w 0x23f62fb86011069 0x23fe3fe80db1065 0xe9c37287470e45 0x183c317490183d6)) (q (w 0x24160d8829e9207 0x9ea483c6110c5d 0x242e067890984aa 0x9da486c5970c61) (w 0xc34194490f830a 0x7ac35486e69223 0x244e20984348dcf 0xa6248ac6150539)))) (q (q (q (w 0x246618289178362 0x7ca48dc2a50c45 0x232443f491d8c92 0x177c14f491f8a22) (w 0x248e128827a9243 0x24961d083b90745 0x1baa493c20103e5 0x1d4437849298f1e)) (q (w 0x24b6135892b8e5e 0x1de4396492f884e 0x14d421389318eba 0x24d60d582989267) (w 0x10a2188c31103e5 0x1cba49bc26d0ba6 0x1e643b149398ea2 0x24ee31f86768ec7))) (q (q (w 0x24f62f285f3053d 0x18ba372c6e503d5 0x6d40f3493f8c16 0x8c42e249418b1e) (w 0x7a24a1c67d0d02 0x11024a2c23d030a 0x3dc00549479106 0x34c08e49498202)) (q (w 0x253607a800a9297 0xba4195494f81fe 0x254e467879092a3 0x195a4aac7870f21) (w 0x127c32b495392a6 0x2566033811a92af 0x1e2a4adc5fb0c61 0x18e4450495d9116)))))) (q (q (q (q (q (w 0x195c24c88329143 0x8a4110832292bf 0x344062800a92c3 0x1b524b2c11712c7) (w 0x472375c6eb0f1e 0x253c442896781a2 0x314442496981ea 0x25ae4b4811b022e)) (q (w 0x13fa4b6c3c10b65 0x59c0af83dd090e 0x25be1a28546890f 0xb3424f895304cd) (w 0x25c63c3873692a7 0x1e1c38b49738f3a 0x191433e47178e9a 0x25d63c386f88e9b))) (q (q (w 0x19dc14589778f3a 0x25ee3c286a092f3 0x16ca4bec0030dc2 0x25fe2a08547041a) (w 0x16cc103820d03d1 0x260e32785f49303 0xb7616e82ed03e5 0xe9c001897b0e41)) (q (w 0x224e449850a92f7 0x9f2448c8910cad 0xd444bf49858322 0x26261238266930f) (w 0x9f24c5c7850e41 0x135c21f498d84a2 0x1ca43c78714931f 0x264e2d485409323)))) (q (q (q (w 0x14d24cac2470515 0x232433b499782f2 0x1a9e35486a69333 0x25b2354c255016d) (w 0x150c0f48547040e 0x95c2fa499b831a 0x108c1968540933b 0x26863a8873a933f)) (q (w 0x32c48446fd8dfa 0x268e12b81f29213 0x269624d80bf0849 0x13744d3c2f912f1) (w 0x160429a49a98c72 0x236428749ab82f2 0x26be203843e935b 0x143a4d8c8910a1d))) (q (q (w 0x112433e49b3918e 0x112631686350bb2 0xa3a4dac64d03e5 0x1d4438d49b78dfa) (w 0xca417282fe8e37 0xccc21149b98656 0x26f62fe862c9377 0x10ac4dfc72b0f21)) (q (w 0x151c2cf832d0caa 0x172c21249c18a86 0x1abc3c8872f0cae 0x1ab637686f10d5a) (w 0x1a8e35186a10005 0x1502357c6b311e9 0x22f44c746b38bf2 0x1fe2376c407084a))))) (q (q (q (q (w 0x1dda3f9c7f30666 0xccc40248f58dce 0xedc32a49c3901a 0x6e44d1829c938b) (w 0x27261288278938f 0x17d2150c2a10dad 0x1ac436e46d7857e 0x272e35886fe8dbb)) (q (w 0x7ca4e6c2550015 0x26ac3f749cf835e 0x1ac437949d19046 0x1bce12080a08d63) (w 0x7aa4e9c2410645 0x64c4e4497d92fa 0x1ab6356826893ab 0x7aa4ebc68f10d5))) (q (q (w 0x26fc21246e18dc2 0x276e2c0885693b3 0x7ca4eec721074d 0xb6c0f949df85aa) (w 0x62c4e642db85d6 0x195a175c28104f6 0x1ca43c684230b96 0xac13d46ab8d56)) (q (w 0x826104827a939b 0x96a38cc7790e31 0x264421340b38166 0x278e2d5854293c3) (w 0x1a7634f869d0005 0x1ba234fc961037d 0x1de436c49e5910e 0x279e4db84428db3)))) (q (q (q (w 0x263a4f4c3070cfd 0x19fa4d9c4d71366 0x101c4c749eb8c8a 0x1ee24f7c86b13db) (w 0xd442a349f18936 0x27d62ef829c93e7 0x121a4fbc3731081 0x9642fa49f9860a)) (q (w 0x49c05b49fb882e 0x18b434a8868824f 0x27fe05a841c93fb 0x1bb2500c6950c59) (w 0x17dc4344a038936 0x27f6306855d13fa 0x256a501c0bf1405 0x119c318495b88e2))) (q (q (w 0x281e3cc86d2940b 0x11e431846f58dea 0x1fbc03588289413 0x98c19986570c72) (w 0x1e2c39384250846 0x283605c81169417 0x282c3cc873313dd 0x27be15184070932)) (q (w 0x101c22180e50235 0x283e31c886a9417 0x1c9c21282630cae 0x282c39987990f16) (w 0x101c24c862713de 0xb3405f86ac93df 0x282e4b287ca8d5b 0x1ab45058a0d0dd9))))))) (q (q (q (q (q (q (w 0xd640ce89e701ca 0x101c24c82470096 0x1e643c5895e9417 0x27b4376873304c6) (w 0x282c4f7885d0c72 0x189c2fd85f906b2 0x20cc4fe88410932 0x17ec41949ef8bf6)) (q (w 0x24c03281be9417 0x19dc179815f0456 0x1e34055878f0f36 0x7c4af89d70016) (w 0x46c3e28117059a 0x12c31389650bf6 0x1e3431c89d68f1b 0x177407e8453099a))) (q (q (w 0x258c3d1478d8c4e 0x39408d811700ca 0xa4c16687ef02da 0x1d2437f895f0a1e) (w 0xa8c3cc87090f16 0xbe44d487970f42 0x12c0ce84dd111a 0x1f6c12386270bf6)) (q (w 0x1e34507849913ae 0x18344f783731416 0x27d237fc81113fa 0x1e3630680fb060a) (w 0xf4c47ac8f50b75 0x19cc0ff82c905f6 0x195432b850b0cee 0x1e1c3c587490f3a)))) (q (q (q (w 0x111439987370f32 0xd6442084dd0c72 0x55217dc10301ca 0x257c163811d003a) (w 0x111439987990f16 0x127c3de882b12c6 0x253c17d848d0932 0x18e41ac80e50206)) (q (w 0x25943de42fb89ba 0x26c2415c499093e 0x1f124afc2cd02d6 0x17ec415895f12ca) (w 0xbec26e86390c4e 0x275c31385fb0a9a 0x12c37f878d0fb6 0xf844fc42fb93fa))) (q (q (w 0x11e43e9862786ee 0x12c306863108ce 0x1bfe17d85090aba 0x2cc32789ff0be9) (w 0xf842438161057a 0x119c23c8377075a 0x1944284804b0167 0x586318841f04ba)) (q (w 0x1bfc0b08a050fa5 0x157430684cd09ae 0x121e4fe82fb0abe 0xf743c6ca0906ed) (w 0x28143e981611057 0x87c47a41618096 0x21f40ff82c907a6 0x195432b850b0ce6))))) (q (q (q (q (w 0x1e1c3c587490f3a 0x27b439987370f32 0x5821e9c4990c72 0x153424383d30dfe) (w 0x157c2ae83590c1a 0x189a0b0c9fd05f6 0x18c43e8846708f2 0x1574025860d12b6)) (q (w 0x1f42243c2fb0a12 0x12c4ad86310166 0x1e32059c25d0a12 0x2cc1ee804b140a) (w 0x157c2ae860d090e 0x5844fe82fb0ca2 0x586306895a8167 0x96c4c144878aba))) (q (q (w 0xb0c16085f484b7 0x59415d86d68583 0x3cc20e825b0582 0xaee26b83d284b7) (w 0xaec3e980fb04b5 0x11e41bb83ad07c2 0x121c419863108ce 0x12c1ac860d0a9a)) (q (w 0x27f4328855f0aba 0x96e05982fb04ba 0x96c025844d1055 0xbec2ae860d0166) (w 0x15341e988328167 0x2cc26e89fd06b2 0x21042ae860d12b6 0xbec2ae860d140a)))) (q (q (q (w 0x39402781148167 0x2cc435425b8172 0xb06035811c8167 0x11e44b542c388f2) (w 0xa4c37e844285f7 0xf86389838487a7 0x18c2059c68f0165 0x119c3fe84878bfa)) (q (w 0x157e059855d0c1a 0x1a7a059c0b30ff9 0xb1c175827b04a2 0x1ccc3cc878b0cae) (w 0x101c4358639131e 0x17f4025889d06b2 0xb7c4ef42eb8932 0xddc17589f68c4f))) (q (q (w 0x1574059848708f2 0x27f4025855f0c1a 0x15744ad88330d1e 0xaec3fe40b38c1a) (w 0x119c1ac854d1082 0xf7433e883310d6 0x17f4233847906ee 0x256c31686330bb2)) (q (w 0x15842ae804b0c1a 0x18d2059c0b313fa 0x157e42982eb88ee 0x11e433e83dd06ed) (w 0x18b431984490bb2 0x1574306804b0abe 0x121a224c0b30ac2 0x1a64429455f88ee)))))) (q (q (q (q (q (w 0x108a319c4490166 0xccc32dc65b137e 0x1ab625186ac8d3f 0x18ca36bc7990ead) (w 0xa72224c4490d1e 0x1744299463381f6 0x26fc32b46fd84d6 0xb3405f84a31132)) (q (w 0xbe407783d28dff 0x17ec22d86308f1b 0x9ec4c289de8fa7 0x259610081989057) (w 0x9ec13c832b01ba 0x80419540dd85c2 0x260e13d802b0332 0x26162a985c90cf1))) (q (q (w 0xca4193823b0c4d 0x27b6251889893bf 0x27be332853b04f1 0x18d431785e10bce) (w 0x16ac18049f78bfa 0x8fc18049f9864e 0x240a4fec3270656 0x80413c490388be)) (q (w 0x27fe10386650bda 0xc9c4c1819305fd 0x22c04f4a0584f2 0x283e25184249417) (w 0x284609181251201 0x284e2fd846b0c5d 0x18342c2852b0ad1 0xbf418181f2942b)))) (q (q (q (w 0x28662df81f2942f 0x89c50dc2030485 0xe3250ec329064e 0x1a6448149919322) (w 0x1d6a50fc5fd1207 0x13b4227475b92aa 0x80c16b81f289db 0x27224aac329064e)) (q (w 0x113a4e6c251139a 0x9da510c41909ce 0x1cca511c32b0402 0x10920e5c1cb140e) (w 0x7ca503c881117a 0x1522512c2d705ca 0x12a409c4a27865a 0xcac102814d02aa))) (q (q (w 0x128c4ec8656840b 0x66413c49d98c72 0x9e2514c1ef04a6 0x12c14f49839306) (w 0xac0054a2b8092 0x94413d89c90152 0x28be1ef85c6945b 0x28c62db85b91201)) (q (w 0xe22519c5cf0aad 0x14ac2b24a359112 0x28e62c58630946f 0x46a51dc2290381) (w 0x28ac51d4a3d807e 0x40c22a829f053a 0x8a451e81c09477 0x110a51fc29f053a))))) (q (q (q (q (w 0x101c1ae8899117a 0x474010827c9483 0x139443f4a4381ae 0x291e52188a6948b) (w 0x1ce414985d3088d 0x17341494a498df6 0x1de43ce86fb0cf2 0x19e63b387690f0e)) (q (w 0x17443a8876b0aad 0x1a641754a4b8e76 0xb34251893685d7 0xc0c5124937817e) (w 0xf4a526c3290656 0x28121e9c4431496 0x2922525c2ff05be 0x292617c80ef09ca))) (q (q (w 0x59c0af84eb026d 0x13ae19480c7044a 0x293e25a83f70a45 0x11fa33cc6790aa9) (w 0x26fc32c4a51824a 0xce42d08a538852 0x19643ad85328673 0x1ca0bac5a302ea)) (q (w 0x50c214801502d2 0x1ad435e8727028a 0x1b7c39f87890f32 0x28c40f5812514a2) (w 0x1be43c38700802b 0x93409182930562 0x139433c8175002a 0x39452387db05f2)))) (q (q (q (w 0x101c251811b0672 0x2e406388ff110a 0x189c0cc821504fa 0x18e43e282c705be) (w 0x21a429380dd1306 0x714411859110ae 0x290c0d1856f0d32 0x5623b85d70bce)) (q (w 0x1ce17189f71305 0x11dc34c81c5002a 0xd743fe85e70bae 0xa8c461860f1082) (w 0x175c23b82eb0d32 0x1af200ac6111022 0x29440a1873f0f32 0x204206ec40d024a))) (q (q (w 0x22ec3cb41258c22 0x175c34c8072828b 0x1de43b440738bce 0x17442e7878c8563) (w 0x29243bc87690aae 0x182c2b7884110d6 0x189a33cc1a30c1e 0x45c17082d509d6)) (q (w 0x13ae5238a051496 0x1a640e286790fb6 0x1ff423b85d70bce 0xbac00a81250546) (w 0x4961678174802b 0x139c0bac4a90a3d 0x111c4f2826c8953 0x2ee207824b0176)))))))) (q (q (q (q (q (q (q (w 0x17542d082491461 0x1e0432c8a51130a 0x1e2c3a1879d0ed6 0x1cec3cc87870ea2) (w 0x149c22387330e6e 0x1dea33cc4e50c72 0x92c2ea826d11ba 0x1c843c286a10006)) (q (w 0xfdc1d7847d074e 0xd841b1839d07e6 0x7d419c867906b2 0xc0c43581f30c72) (w 0x149c179830705fa 0x2fc25182cd080e 0xa6c11081c088fb 0x474016847d0652))) (q (q (w 0x1f143ed8885001a 0x3ec07a894f01fe 0x28fc4b5884101ca 0xa8c0bc88111476) (w 0x1ff443488570b36 0x17742b781c51066 0x17ec2fc85f70bbe 0x11dc34c862f0bfa)) (q (w 0x88407f81c088fb 0x259a33cc29b053a 0xa8c40146a180c2 0xa8c3fc46b5902e) (w 0x1cdc22046bd901a 0x128c45146f98f0e 0x2144be4701859a 0x57409181210106)))) (q (q (q (w 0x11f2390c16902b6 0xd5200ac2eb002a 0x10dc257853d072a 0x36c45c811d04fa) (w 0x203c15187fb1486 0x18bc2f285e70c22 0xe5623b86350bf6 0x3bc52286f90f39)) (q (w 0x1fec27587d909ca 0x20fc40784070546 0x182c307861110ca 0x11dc0e285d70bce) (w 0x11f634c83951062 0x1f6443287010f85 0xc1418382fb107e 0x1fec151880f1476))) (q (q (w 0x177c2fc85fd0b36 0x71423e862f0bba 0xe5441884770c6a 0x108a17dc2f30d32) (w 0x128c4408395917a 0x1fec151880e89d7 0x177c2fe86790df3 0xbec194847d0c5e)) (q (w 0xbee23b8699038a 0x18bc30880730df1 0x11dc17d88630bee 0x560e28699002a) (w 0x17f43fe82a31021 0x183423b86990c5e 0x19fc2ad829a80e7 0x2e44ec42fb860e))))) (q (q (q (q (w 0x2894203811d0f6e 0x1fd43fb880310ee 0xb1c2fe85fb1002 0x101c27587c488fb) (w 0x215c4208a250666 0x232a275c8331046 0x101c3e48441017e 0x209c4228a250666)) (q (w 0x13ae275883710b6 0x211443884e50fbd 0x1f4437f87b28ab7 0x21ac420863909ca) (w 0x25c08e814b0ab6 0x13ac26685210a3e 0x3d4081824308fa 0xa7410181b901ca))) (q (q (w 0xca419386330536 0x17dc2c58585038a 0x177c03982fb0bf6 0x11dc31a862f0bb2) (w 0x293204bc60d0d32 0x24da0a5c1f3047e 0x10a223ec72d0dde 0x17442e7826d1256)) (q (w 0x11f43bc875d13a2 0xccc3e284a3017e 0xa7a275c1c502f2 0x1be608184550aba) (w 0x52c380c6ff0f81 0x13aa39dc639107a 0x52c275c7c5059a 0x128c451881a8e7f)))) (q (q (q (w 0x1f3c0a587bb059a 0x52e419873b0e7e 0x1cee0ce80e5053d 0xa7c01f801f00d9) (w 0x208a39fc11b022e 0x812275c83309d6 0x20f23a1c1f3144a 0x18e4275882f0e02)) (q (w 0x13ac4b1874289d7 0x52c39f80f501fe 0xc1417981c510d6 0x1c820a5c30305fa) (w 0x1ec43e487870d8e 0x21dc3a1800d0e6e 0x39407a894f1102 0x7d43ef811d022e))) (q (q (w 0x172433b41f583e6 0x1d443cd875f1356 0x109c394872f0f1e 0xccc20381f50172) (w 0x209c42288710ab6 0x16140a5883710b6 0xbec2fd85f70b16 0xbf418282f30bb2)) (q (w 0x1cc37c80970606 0x18d431785dd0bbe 0x1ff430684770d32 0x183434c862f0bfa) (w 0x1de43ae407388ee 0x46c00f8116812f 0x7d62fc86308297 0x15b2275c60d0b0a)))))) (q (q (q (q (q (w 0x31c43b455b8092 0x52380c11b022e 0x884194401580e6 0xb7c31382ff00e7) (w 0xcac11f82fe8e53 0x22c11a4737864e 0x189c39482ff0476 0xcaa11ac73705be)) (q (w 0xc2c1808627047e 0x17b413d472993be 0x1bc4136473f8cce 0x1cbc4d587510ba2) (w 0x2fc3bc84230eba 0x5e4199847d0946 0x1d0e0dc829a8e5f 0x22023aec2fd03e5))) (q (q (w 0xc1c14d476992e6 0x28ac005476b8c2a 0x7c01082768ef3 0xf0c1e48540803f) (w 0x11d404d859d0102 0xfc2f187010a3a 0x70433c80ff008a 0x22722cec24304a2)) (q (w 0x35c0cc859d037a 0x272413d820101a6 0x10922cec1c504a2 0x128c2038a45028a) (w 0x1f1c40988430fba 0x2e4436886f0ffe 0x1c061538810828b 0x145c0698167028a)))) (q (q (q (w 0xfc08d811508c2 0x16740df8047008a 0xc8c19386970d22 0x167612e81c512c2) (w 0x204444e81b70c4d 0x59c0a2477b854e 0x6dc08d84610a2e 0x2c3138045007e)) (q (w 0xb8c12e86910ef6 0x11606380d705c2 0x11419482210c4d 0x114023889c808b) (w 0x15e441040458b3a 0x1dee30f81458b06 0x253c521879788ea 0x1e6631382510372))) (q (q (w 0x21e423a86190ef5 0xa9c4088799022e 0x1162ce804510ce 0x454128803f037d) (w 0x11c0df459d84f6 0xcaa14bc229052e 0x1e6631389c9124e 0x1ec6420835d1045)) (q (w 0xfc0de87970235 0x1e6418e859d113a 0x219c153881105fa 0x7140228229052e) (w 0x253c087882a808b 0x43e14d829f0606 0x219a14bc5830c3d 0x1cca2cec4750ef6))))) (q (q (q (q (w 0xccc22185350dae 0x43a36bc52706ba 0x114128859d0c32 0x16761118926821f) (w 0x3bc27287691489 0x1da602085688e67 0x9ec14082530b39 0x13340b342818656)) (q (w 0x43c38088668f2f 0x31c442877a821f 0xa7c08b811b0c32 0x944521894f04a2) (w 0x1e6606d84368ef7 0x219a3dbc3211415 0x1c0638087f5802a 0x9e23fbc8bd1101))) (q (q (w 0x9f23ffc5db0be2 0xca2400c5db0be2 0x104c3cc481b844e 0x89c33f482b8c12) (w 0x148a418c3010652 0x1a9c001483d877a 0x51c0388a108d4f 0x1fda038c1690286)) (q (w 0x51e44c84e501de 0x21450882cf00e1 0x1b1c0ae815b010e 0xe32038c1690d82) (w 0xbcc193408580a6 0xc0c039829a810f 0x54022877a82b7 0x175c4f440458e02)))) (q (q (q (w 0x15fc42b415d8bb2 0x181c360c61f059f 0x1163fa80450d8f 0x1fd402286c7021d) (w 0x6f414f4045802a 0x1b1e34c8866821f 0x662380c35d07a5 0x3bc3ed477b8a7a)) (q (w 0x1ccc3ee47f59022 0xc4618a83108fef 0x20fe303819504f9 0xa7a422c22d0535) (w 0x21de12888790452 0x1d0a2aac5270aa9 0x186443c47438c32 0x826104827c9173))) (q (q (w 0x22ee00380050219 0xa62461c9e10711 0xc4443c48cb8442 0xd74293855691bb) (w 0x237630a88dc924f 0x24de183861510f1 0x10dc4b5c3450331 0x1a64483497384fa)) (q (w 0xca24e8c5fd1307 0x11c14d49d985fe 0x1d9e3c3876693c3 0x1ff24e8c47713a1) (w 0x26d2022c0450552 0x133428f49e5844e 0xb9c16c81f293d3 0x1160228866940b))))))) (q (q (q (q (q (q (w 0xbc2505c0bf141d 0x27aa178c1ed03e2 0x19fa508ca05044e 0x56c1138a3f8bda) (w 0xca2522c3070652 0xc1c52283271436 0xc0c46583289437 0x281e2038a069197)) (q (w 0x10da444c8890715 0x291e08e8a458046 0x292e2f285d701b2 0x1bfa528c3050531) (w 0x540224a558c72 0x11638486ca802b 0x27a2365c0fb022d 0x262c38649e9891a))) (q (q (w 0x208a4c5c33f074e 0x3ec18b4a578b06 0x3bc40a4a5984a2 0xa041934a5b8fbe) (w 0x1784342428185c6 0x3bc40746838d06 0xccc42d46858fb2 0x9540864a5d904e)) (q (w 0x139443e4a5f84a2 0x9c105819894c3 0x298e2fe89c88417 0x2632532c61110f1) (w 0x183c3e9498d8bfa 0x20ae22e882a8fa7 0x115a336c0d30cd9 0x41c48c44578bce)))) (q (q (q (w 0x246602d8940820f 0x278a4a0c60512dd 0x1844319496f8bfe 0x278e30289f28c67) (w 0x249a3ccc6090f31 0xbb44ff49278ae6 0x271e30c89c685db 0x261a19cc4a10671)) (q (w 0x127c4af49878c0a 0x1be630b86f892bf 0x3724f9c3211421 0x185417d40dd89c2) (w 0x13862fe899a85f7 0xa102c1ef0409 0x1adc05340038d4a 0x1a9636f81ea814f))) (q (q (w 0xe9a0f5c6e303d5 0x1c8c1d346b78e3e 0xe9e39283a68dbf 0x11fa371c74108fd) (w 0x1d4c294447f8e8a 0x14a63aa85288e3f 0x1752391c77d0ba9 0x1e0c2ea47258efe)) (q (w 0x17563c085d48e83 0x1c8a371c78f0dc5 0x1e1c39247238f1e 0x11fe3a8847e8e4b) (w 0x29a361c7090d85 0x1e2435240a78e12 0x1ade3c486b68d4b 0x1b4235dc7850d75))))) (q (q (q (q (w 0x1e1438646d18f0a 0x1c363c287108e13 0x7aa388c7850e3d 0x1d1c38741eb8eea) (w 0xe3a380028e1f 0x1b3a36fc7470dbd 0x17f44e646cf8e0e 0xbb630182ec8e0f)) (q (w 0x187a38fc9c70531 0xc6c4f947458aee 0x13862c984e08e8f 0x1cba102c2e50409) (w 0x186c51d472f859a 0x1b5e2b986d68ea3 0x14da37ec1790df9 0x15fc40f453782f2))) (q (q (w 0x840cc47538b06 0x15a23aac27d0412 0x1df60d987758c32 0x1e843bfc9cb0519) (w 0x16c410886668f03 0x794100819a8f07 0x6d42c789190f0b 0x1e2615286208f0f)) (q (w 0x1e3e0c6825504f9 0x266e06480d90015 0x14d40fd83b71201 0xd7c35149c78a66) (w 0x103e2208445081e 0x9444e6c18b04f9 0x20bc2be881893e7 0x27fe2b8885e905f)))) (q (q (q (w 0x2a3c1c7830cc5 0x28ee4758a11882e 0x299e21883c10f05 0xca24f2c20313c9) (w 0xc2e50287470616 0xc9c11d823f0eb9 0xc0c19447478656 0x29a618583268ebb)) (q (w 0x94c535c02b04f1 0x88c0f98a299452 0xa04195832705da 0x29be385833c94db) (w 0x29c613b820b02a9 0x29ce205840912f5 0x173c13b81710a69 0x29d621584230172))) (q (q (w 0x29d253bc20d0b61 0x29da53cc8d70eb2 0x199c13c8a77878a 0x29ee2f085e70cca) (w 0x19a433382071239 0x17ec22d862e923b 0x19143404a7d8c1e 0xb8c3018a6c94ff)) (q (w 0x94c514827a94db 0x8fc11d81f29453 0x24ee268893a847f 0x143a540c1a30aa9) (w 0x123c1d344d389a6 0x1e9e11f87a69507 0x1f32542c3050539 0x1f82543c817061a)))))) (q (q (q (q (q (w 0x2a1e5438305060e 0x202269c48f09a5 0x68c2ab4a898786 0x2a361e286669517) (w 0x10d21a0c4bb0681 0x1d40504a8f81c2 0x2a4e3458a7e9523 0xb4254ac3050645)) (q (w 0x1142168c6a50e06 0x18244554a9789f2 0x1adc3b785a69157 0x169e0fd85a68d6f) (w 0xa2a54cc5d10aad 0xe42ab4a9b8432 0x86c10b8554953b 0x180c1718922842f))) (q (q (w 0xde01b8a9c8437 0x21aa2aac5270a61 0x198a54ec8690d16 0xbc0054a9f8b3e) (w 0x5e00b81cc9543 0x19da551c61b10f1 0x1dcc2dd4aa585e6 0x1c5e38b838c954f)) (q (w 0x954067820912e5 0x155a4b9c8ab0c12 0x149c2ba8a8107aa 0xbdc3724aa98346) (w 0x10dc1df83549557 0x1c0678aad886a 0x2ac631c89b0955f 0x272c3b64ab389ba)))) (q (q (q (w 0x136c26886de8edb 0x1abe35786d289a3 0x10d236fc8cd0e4d 0x23a255ac41308b6) (w 0xf7c3434ab78d12 0x277c11886269573 0x145211ac737046a 0x17b413e43ef87de)) (q (w 0x205624c88148a2b 0x29de2f68a770cc9 0x1aaa38bc7170a15 0x9da55dca79058e) (w 0xd9c1d74abd85c2 0x24941ab83a0957f 0x158c11681be9583 0x236421541bf8ad2))) (q (q (w 0xe8c011839a9587 0xe6e1ab839a958b 0x2b1e28788d90849 0x2ada535ca6b04f5) (w 0x106c0054a8d951a 0x143c46486729593 0x2b2e31c86729193 0x14c2566c3db0b8d)) (q (w 0x108a198c3310b42 0xa6a567c75f1272 0x11242b24ad18356 0x1126305866f0ac6) (w 0x2b4e30784670c5d 0x131626583ab0989 0x202265c0db04f5 0x20604e809f003a))))) (q (q (q (q (w 0x24fa04fc69311c5 0x17ec21b468d8d1a 0x18406b811c91c7 0xc0416f8a2295ab) (w 0x180c1404a238d22 0x27a56bc6970503 0x1b204fc4770c22 0xc9a56cc0e30012)) (q (w 0x2b6e18288cb140a 0x29a6183861514d1 0x43a29cc5390f05 0x173c529410f8c32) (w 0x24e42144a538b92 0x14c42e5875f15bb 0x45a32cca530cb2 0x1041bc475f8206))) (q (q (w 0x1da601f876895bf 0x2b8623b85f90d19 0x256a49fc68f127d 0x231c2204ae38c22) (w 0x1a543174ae58a1e 0x137431c895e95cf 0x127c16688a095d3 0x2bae2e589b09143)) (q (w 0x1d2c46b8a0b059a 0x29a2576c4990a1e 0x15840e04a698d16 0x27aa577c04b045a) (w 0x17408e49eb8d16 0x3fc11681c095e3 0x18d414e829b05f6 0x1a3c0ae85d90bbe)))) (q (q (q (w 0x2b9a579c611127e 0x24f422a4ae78bee 0xa1433b4af58206 0xa16443889f0882) (w 0x1c9c32b82630849 0x126431c82850f16 0x16440fa4285880e 0x114c1ee837895ef)) (q (w 0x2be6307841b08aa 0x15457dc0f90235 0x2bfe063800a95fb 0x154580c1010235) (w 0x1f942bb87ec9607 0x2c1e0638116960b 0x2c26202848d15c9 0x4723bdc02f0ef5))) (q (q (w 0x2c585c117007a 0x2c3e07e8116961b 0xcfa4b5c34712d5 0x66219fc69d0e16) (w 0x2c4613e870b8412 0xe56199839510e5 0xc8a589c60904f5 0x28cc4394b1585ca)) (q (w 0x2c5e306862c9467 0x159258cc0ef140d 0x1aca58dc5630166 0x2112359c5850a56) (w 0x104c22a48458462 0x2c7e0de8a14963b 0x94430889e114c9 0x2c861f185c493c3))))))))) (q (q (q (q (q (q (q (q (w 0x6e42df8a3f0ed5 0x2c8e02381c0947f 0x2c9616b823f1371 0x18b24ccc9990a1d) (w 0x18c2593c60d0b0a 0x1cda594c59108c6 0x118c51c4b25964a 0x2cae104877a9473)) (q (w 0xc8a596c3331265 0x1a3c3404b2f847e 0x11a41a284309663 0x2cce2728a0688d3) (w 0x167259ac3330855 0xaf61958327057a 0x10d259bc6990a3d 0x17ec59cc431005a))) (q (q (w 0x2cf602f89669677 0x9dc13d82551541 0x2cde23b8b369543 0x2b9259fc92b04d1) (w 0x3bc5a0c4d902d6 0x23ae23688ea9687 0x1b325a2c18d04ed 0x2fc134407b80f6)) (q (w 0x1e3e303878e8d9b 0x2d1e15b82e1026d 0x65a5a4c61708a9 0x185c4704b4b841a) (w 0x2d36174866691c3 0x10da15ec2bd04ed 0x2b141cd4b4f868a 0x191417386648737)))) (q (q (q (w 0xbcc1464ac58bfe 0x2b162d58ac496a3 0x1d823bfc77f0e79 0xf7422a4b538d62) (w 0x11dc08b4b5588a6 0x2334374826896af 0x1a542fb8ad296b3 0x2d762388ae696b7)) (q (w 0x18aa5afc0650229 0xefc21b4b618c1a 0x17c08e4b63886a 0x2d9e2fe827a96cb) (w 0x10ca5b0c58516c1 0x1242294b69895e 0xf042d84b6b889e 0xf6420c83ae96db))) (q (q (w 0xe8c492845508a2 0xfc023860f08c6 0x16b62d6819696df 0x250a5b8c0570235) (w 0x16457d49438c16 0x243623c890c96e7 0x2d3a5bac05703cd 0x18041a04b4f8c0a)) (q (w 0x2dde02c811a8683 0xbfc1914b7988ca 0x2df606d811496f7 0xb025bfc0570229) (w 0xdc41d04b8188de 0x2e1612387229707 0x2d125c3c24704d1 0xd142194b8985c2))))) (q (q (q (q (w 0x106c05b4b8b81b6 0x2e3607b80c704aa 0xca25c7c4170869 0x2d3a5c8c1e30452) (w 0x14ac2a34b93882e 0x2e5e120832a972b 0x109a5ccc04f0235 0x17ac3314b9b967e)) (q (w 0x18041dc83bd0862 0x17ae2cb82ea8773 0x18ba5cec0150fde 0x16343184b9f8bfa) (w 0x2e8e100896e9743 0x15a25d2c41b11c1 0xdb430781bf16de 0x34c0a84b6f8b16))) (q (q (w 0x2ea60da81e4974f 0x244a5c5c46f1715 0x46a489c0db08ba 0x10642294bab8206) (w 0x151c5a58540975b 0x7925a5c5dd0bde 0x3245c94baf8366 0x2dde07f8b769727)) (q (w 0x18ba5d8c0b90229 0x18ba5d9c5f70d12 0x2a7a5dac5fb08e2 0x1c8a54fc531091a) (w 0xc1c14c4bb784c2 0x2eee035811a9773 0xa7a5dec6990c5d 0x182413e4bbf8366)))) (q (q (q (w 0x17744704bc181b6 0x8c01681189787 0xfc0208af4978b 0xeac2814af58c36) (w 0x2bd657a811a8a07 0x4725e3c58b05d5 0x2ed25e4c023005a 0x36c10d4bcb8c22)) (q (w 0x11e43088af6979b 0x944303827c979f 0x634063827c97a3 0x6345e84bd38c0e) (w 0x114c1ba8ac897a3 0x53a229c61708a2 0x171a0a7c4b700f2 0x94c13c4ac9844e))) (q (q (w 0x8e44784bd5831a 0x2f5e30c829a91e3 0x183423c85f70c61 0xb4217835697b3) (w 0x26940b589ac885f 0x71c1c449ad8936 0x26720e3c92706ba 0xbc0cb499d8c32)) (q (w 0x155c10e81a897b7 0x14ac3be41a98aa6 0x126431c88c8843b 0x2f406086a697bb) (w 0x2f8624c86aa97bf 0x33e20b80cf0d51 0xfce1f983f7075d 0xa02354c57710bd)))))) (q (q (q (q (q (w 0xb344ab4be38d2a 0xb2c32b49578c72 0x2f9e237811c97cb 0x2fa61f8816d0a25) (w 0x199210ec5890439 0x2fae2ed85e905d2 0x1b5a1e7c3cf06c9 0x123450346d7880e)) (q (w 0x2fbe06b883e97db 0x143a568c30315a1 0xd742ab4bf189ba 0x1a3623b868c97e7) (w 0x1d425fac4710f31 0x3844e646f98df2 0x42c48249cd8c12 0x241619985348217))) (q (q (w 0x28da5fbc46f1155 0xc0c14d4a378372 0x1dca5fcc6190372 0x239422047738e1a) (w 0x2fee2f9827c91cb 0x19925ccc0e51731 0x25ba25ac4b50b62 0x6140f14bfd8326)) (q (w 0x30062fe8ad297ff 0xd4a33ac9770ce9 0xb7c18049778782 0x18e426b86729807) (w 0x182c34789bc980b 0x302624c8898980f 0x25ca605c0db1701 0xb545ea4973882e)))) (q (q (q (w 0x1ac0f44c0d8c0e 0x15941ef8376981f 0x304e07f8b7e9823 0xa6a60acc110ef9) (w 0x11cc31a4c1784ae 0x306e17483269833 0x84e1e482130b61 0x11ea160c4750581)) (q (w 0xf2608b811500d6 0x199a498c9311375 0x11c431a4c1d8972 0x30861ec8522983f) (w 0x28da611c63f0e45 0x177c3a84a378c32 0x3dc5d24c258bba 0x309e11b8950974b))) (q (q (w 0x99a470c46511c1 0xb1c1954c29858e 0x245618389149857 0x2ada1dfc3bf085d) (w 0x17ec55a442f8bee 0x2ade3458ac4956b 0x2e4a562c60b1765 0x18244894b9388de)) (q (w 0x2e962328ba49227 0x28e258dc60d1635 0x18142344a398c1a 0xee61dd83b888d3) (w 0x29aa598c60b1661 0x18245474bb38bfa 0x42e30d810a951f 0x2f625d3c2e1174d))))) (q (q (q (q (w 0x181c5ea4bd98b16 0x2abe3048aae97ab 0x2a3257cc00915f1 0x143c34a8d8c8a) (w 0x29ee2eb8a7a8f0f 0x2e42142c4d70509 0x186451f4b918472 0x100c1d48400947f)) (q (w 0x14041d685048803 0x159c2f1856a8807 0x141612a8bd28a03 0x2aba2b3c5751501) (w 0x1a24546456b882e 0x1e1e02d87869503 0x2b0218ac315147d 0x215251fc3a1005a))) (q (q (w 0x108a2bfc5790afe 0x1445398bdf1506 0xe141c483ed07d6 0x125c1d340518182) (w 0x149c4cb4a83891e 0x5160a28b04932f 0x552546cbb7084d 0x19f2109c6690426)) (q (w 0x17642eb85bd09e6 0x28c01b897c8cd3 0x9ac1338219055a 0x1ac44ca828f0392) (w 0x68c12389cb0dba 0x7240fc82668433 0x91c36e86b10432 0x1abc0e441f98346)))) (q (q (q (w 0x68c2ba8217043e 0x28c00142178ace 0x14d41478019006e 0x24a43ac888b04d6) (w 0x149c12386d50da6 0x660d1857502f2 0x1ac40fc800f04d5 0x102c3a040a3848e)) (q (w 0x169c001833d0c76 0x271c009837f076e 0x28c3b085350a66 0x640e681c9006a) (w 0x1b94352870f0ede 0x68c2ba85571552 0x5e412382170a4e 0x190c20887408033))) (q (q (w 0xcf4539874083f3 0x277435b87090c7a 0x10245374217876e 0x190c0fc87410d3a) (w 0xedc0fd8019042e 0x1d8429a853306fe 0xd40e48aa90146 0x68c2ba8557039a)) (q (w 0x19b440140358a4e 0x28e2f3860b0f96 0xab43708a310e21 0x21f433981ff043e) (w 0x1c8c371879f0caa 0x220439a89a1111e 0x101c12780eb014a 0x87c15686e0814b))))))) (q (q (q (q (q (q (w 0x195443e867303fe 0x1cd44d0888f0f3e 0x1a741af80f10886 0x2aaa0fcc6b90d76) (w 0x195443e81ff055a 0x1cd44d0888f0f3e 0x19540ff86e0842f 0xab417b88cd0f16)) (q (w 0x4f423f42198512 0x1c8c12f83a70186 0x86433b879b0f3e 0x10fc1ad835d0a52) (w 0x1a8c00186a7042e 0x1692001c1f901e2 0xbdc061c6a50ede 0x195443e81ff055a))) (q (q (w 0x1cd44d0888f0f3e 0x101c05280031102 0xe19783350666 0xa2435385291199) (w 0x21f41af835d01d6 0x221c44f843f0882 0x195c0018424814b 0xcd4052878b0e4e)) (q (w 0x23d2001c4070666 0xd7415682f703fe 0x19cc32a865706b6 0x227c3c9843f10fa) (w 0x108c3938939110e 0x108a001c4070006 0x29620383331322 0x9ba09ec6110c59)))) (q (q (q (w 0x123416384251256 0x14d20fcc6630cca 0x1d8c38c8097038e 0x101c4dd87270e5a) (w 0x2cac5e041c78a4e 0x18bc2f285e70f32 0x2a0a10bc47101b6 0x8664dd842717be)) (q (w 0x97e1358b530a69 0x174c32b89bf141d 0x14f41aa42898b9a 0x15c005433d805e) (w 0x10261ae8552876f 0x6c40f244118a4e 0x14071447f80ae 0xd7422145538012))) (q (q (w 0x3ac127828e8acf 0x12844e284228b4f 0xe2a2e6c88f11ae 0xf461ad89af07a2) (w 0x2c1a321c0d715e1 0x1c2c5e046a581ee 0x472357c0db0c12 0x36c5b246b788da)) (q (w 0x1aee47883288d73 0x1a1c27e84f7075d 0x22ec17186bb0d36 0x23c411681e089ef) (w 0xd3427b46878c4e 0x1a1c2f685e70062 0x94445d82ff04a6 0x62c13b82df139a))))) (q (q (q (q (w 0x189c1158164869b 0xf1c2638481090a 0x7841a680290872 0x17cc30486bb0642) (w 0x94445d82ff04a6 0xb7c17182e1139a 0x11c408a818b04ee 0x36c02f86b908ba)) (q (w 0x13de2638438869b 0x219a343c3550871 0x15f441146b98c3e 0x1c2630f86e390ae) (w 0x1c2e237847110ce 0x2c02388f103c1 0x4443858505031a 0x2a385c2d5069a))) (q (q (w 0x36c282870f96fe 0x1c3a388c70b069a 0x36c304827d04aa 0x1214343470f869a) (w 0x105c06781350756 0x1d063858b7c8d0f 0x13da343c6090d0d 0x16fc28044f786aa)) (q (w 0x208c354861e8edf 0x1a6c3b7886711eb 0x13dc1d4837705c6 0x1a1c09782ff0652) (w 0x15c0058417019e 0x23c43a081dd03a6 0x1c2c388870f0c4e 0xb7c17182d505c2)))) (q (q (q (w 0x11bc1a680db0c12 0x2a067c47108ba 0x9ec12a812f96ea 0x13de11c80db0c12) (w 0xc8c08682310ab5 0x7742cc8b7b022a 0xd3411c896109ee 0x2d14238845d08de)) (q (w 0x9542f885e71246 0x9dc0c2860904f6 0x94c0f980db019e 0x33c13b818504f6) (w 0x251a067c60901b6 0x13de07784e505f2 0x2a2adc1ad03c1 0x14142b5468781e6))) (q (q (w 0x10dc5c083548e17 0x2d1413d85f316c6 0x472387c0db0c12 0x33c06d871183ba) (w 0x4be1a6812e8e83 0x15aa3b7c1db0239 0x6340f3812f00d6 0x4be06d80cf0ede)) (q (w 0x1d0409781d30239 0x7ca097c0cf01b6 0x2c02b88f10ab6 0xb54097827d04aa) (w 0x36c304870f05be 0x1eca067c0cf069a 0x1e8a097c7a502de 0x4be097816b02da)))))) (q (q (q (q (q (w 0x74e3098a190ad9 0x147a1a6c3f11045 0x1a243a6451f9842 0x142c46388808ab7) (w 0x6cc3b5456b8932 0xf402084508d13 0xbe40778290807b 0x545dd87ee88a3)) (q (w 0xfd41d7470f88ea 0x16ac331474187f2 0xecc287474d8f06 0x164c47b43b38a26) (w 0x15c0d881e68a27 0x1e8e23888328edf 0x16342cb87b110bd 0x26462a5829e9257))) (q (q (w 0x14ac0d985890ac9 0x271e2cb8c0e938b 0x4f4316860b102d 0x133c2478ac6939b) (w 0x29be2938b2c9433 0x29ce305860d10c9 0x2aa61f5835b0709 0x14be136852f14a5)) (q (w 0x1cc439386b1119a 0x174429744298852 0xbdc33a89948a5f 0x9aa33ac1a50b72) (w 0xeec1ce4a5382f2 0x79c01081e29557 0x2bc62308522955f 0x2d605a8489026d)))) (q (q (q (w 0xd741af8bdf0a51 0x135426789dc826f 0xa740d589a28913 0x25ea4d1c6110532) (w 0x18645df4b05865e 0x2cae30c89c4960f 0x742596c04106ed 0x17cc3cc4b5382f2)) (q (w 0x2c2c13d8aa116fb 0x46a5bfc60901b6 0x1c341b24b818092 0x135c001436593ba) (w 0x2a408e40038c72 0x1234520470d8236 0x2efe0d18994976f 0x2ca630785f91651))) (q (q (w 0x18ba5e9c5911831 0x30663088c0f88ee 0x3086347860b0cfd 0x99c17a81ff0031) (w 0x222c4948247177e 0x1d6429986d30ec6 0x15d429381790daa 0xa6c591829c8033)) (q (w 0x30be0818298985b 0x94443c8b230535 0x2fde5fb86ae9647 0x30c603080d90d6d) (w 0x99a619c0190391 0x5e412381d10dd6 0x30d601683528dd7 0x150261bc47715cd))))) (q (q (q (q (w 0x4525edc54317b6 0x184c4f54c3981a2 0x30ee00a87ee93d7 0x28f20b0c58b02c1) (w 0x2ac0054047808e 0x28f607d82988157 0x10aa61ec04906f5 0x94414d442b84ca)) (q (w 0x31062ef829a987f 0x15d40d181791865 0x265e19989969867 0x1952519c35d1465) (w 0xa2a621c63b0922 0x272c3b1828b9532 0x175c2f382789533 0xfc0ea81c0988b))) (q (q (w 0x221c3b18a3283ab 0x311e2bd81c69467 0x1d9c43985cf0811 0x135c602879d12e2) (w 0xbcc26889788813 0xb1c16483230dca 0x1b9626b850a89a3 0x1e023b3c0d5022d)) (q (w 0x26fc4dd4781912e 0x3f40a584528f3b 0x25c602a811a912f 0x14d2124c24904cd) (w 0x109a0bdc17b0676 0x1a8a4bccbdf1316 0x10ca4dfc6e10342 0x6745f94c498046)))) (q (q (q (w 0x312e029838a97e7 0xfba626c05f1871 0x3c435143ef893a 0x313e06c8118893b) (w 0x142a628c4651775 0xe0e02884210706 0x1a8a210c33311a9 0xf5456548d58182)) (q (w 0xcfa629c4e3087e 0x1c121bfc01306fe 0x29c20f5c2d303d6 0x732382c0d305c2) (w 0xd740d1833f0036 0xd6c4bd437f86fe 0x1a5c1954c55866a 0x300c1944c5785c6))) (q (q (w 0xabc4664c598656 0x316e0de8568855f 0x178431b8aa50539 0x317650b829c954b) (w 0xe9a00bc00f002d 0x18fc4664c5f8c7e 0xccc1978c55026e 0x60a09bc0bd080e)) (q (w 0x31860bc824702e6 0x318e32082ad0ced 0x2772632c2e90f71 0x1eea248c4a10922) (w 0x922250c81d0972 0xed419f42498592 0x315219fc425084e 0x2a4a25cc32f06be)))))))) (q (q (q (q (q (q (q (w 0x2a4e4068615060e 0x156262ac04f039d 0x319e0d18bbf0ce2 0x31a630a83070d01) (w 0x23722acc1a30ab1 0x94441f8209129e 0x93415748dd8c0e 0x31ae4a78c5c855f)) (q (w 0x181c30c8bef0412 0x1a1c08b4c6d84a2 0x31c6303866c98df 0x29a639c6911099) (w 0xc0419340a78242 0x8e411e86270243 0xb941804c5998b2 0x159a63ac3290656))) (q (q (w 0x6ac3134c77917a 0xcac11e830098f3 0x17c0054c7b864e 0x6345c8862698fb) (w 0xbfc478832298ff 0x1aee18086ba9903 0x1a2c63d82e705b2 0x1a2c1718c7a9907)) (q (w 0x2dec0c481e8990b 0x303432484b4990f 0x8e417688f1123a 0x12d630182e318ae) (w 0xcac19382fd11e1 0x2814478875c9913 0x14ca3aecc8905b2 0xdc0d44c8b8a4e)))) (q (q (q (w 0x6a62c48b94806f 0x14d25cac35f0885 0x1e42d84c8d8a4e 0x1de0aa866b00ee) (w 0x47203cc0f11729 0x1a4462c4b9580ca 0x181c0c681a8991f 0xb5c17286ba9923)) (q (w 0x3fc48b42d798f6 0x181c0c689c885cb 0x115c0c28c5c8d77 0xc3c0f9491784ee) (w 0x63403b430f8626 0xbbc13d82770bda 0x8f458a40778c06 0x19f61ef867c8627))) (q (q (w 0x1360d6808f0099 0x2c1a047c24b014d 0x17c43be40a784b2 0x23ca125c58f160e) (w 0x1dc0c2807f0bda 0x180c13b815504f6 0x10c0b1407790f6 0x4a4640404382ca)) (q (w 0x4a417f80428253 0x1df42f8829a8087 0x58e18286190366 0x1fa0b2c12902a1) (w 0x53419183c70482 0x59609482ff02ca 0x7ca25ac6970969 0xbfc52882c50356))))) (q (q (q (q (w 0x180c171873e91e7 0x29464a68c5c8e7f 0x30342ca88f103d1 0x3e408a4b15831a) (w 0x6cc0ea4c8180ae 0x28f419181150356 0xbfa0eac30501f6 0x28f6193832b047a)) (q (w 0xb64649c8f113b1 0x1a5c64aca3d05ce 0x29466098a50992f 0x6b60d6805703c1) (w 0x11d45bb4c1391e2 0x2c1619a8b049933 0x326e0da858903c9 0x2712611c5291845))) (q (q (w 0x271630c821d145e 0x28d61ae8a35087d 0x3276557819b03c5 0x308a64fc6d113b9) (w 0xcd41998b050d4e 0x328606982c09847 0x2934651c2391449 0x23444934ca59912)) (q (w 0x30442b448d18ace 0x28bc2b24c118b1a 0x32a61188a2e994f 0x826128820918b9) (w 0x8244c6818b129d 0x219c655c6110bfa 0x7fc1684cad8172 0x195c32a82ad043e)))) (q (q (q (w 0x18e424c887d1596 0xb4665687fc855b 0xb4232acad10c4d 0x2c1421342d18c3e) (w 0xb8443d894e995b 0x245e1288916995f 0xa646228185142d 0x32c00581b1053e)) (q (w 0xb8443d8caf122e 0x1dac43740cb84a2 0x189c32b81ab0c72 0x245a657c251058e) (w 0x7cc00582c5015e 0x285c14d81ab0362 0x115c2ec81850316 0x1e4c657892304ee))) (q (q (w 0x21b42518a0f1272 0x226a48bc2510436 0x1f1c48b80a901fe 0x24d244dc4070c3e) (w 0x32be16f8627142e 0x1c9c3ee889f14c1 0x21e450782f3060a 0x21bc20385d7115a)) (q (w 0x2ac16248ad926e 0x24d414c81f30362 0x61462e8a170bc2 0x32bc4568a6b1392) (w 0x101c3e389171136 0x1952055c2510c3e 0x1c1c005465584a2 0x32ac05480ff0caa)))))) (q (q (q (q (q (w 0x298a383c0ab0c22 0x1c1c32a8c5d030a 0x94406580ab0c22 0x1a4c60e40ab85a2) (w 0x152c654877c8197 0xa7c2f882990b1a 0x235c65642d18c22 0x226e23c8bba8e0f)) (q (w 0x22b62e485251381 0x2ac3fe49178aae 0x29862c68b168157 0xab2531c18912dd) (w 0x223c3cf8657027e 0x220457287351342 0x101c26b8499140e 0x243c0b2413f8c72))) (q (q (w 0x59606982e110f6 0x229a156c04f0711 0x21ee1e482770316 0x243e2038c771375) (w 0x28fa4b7c96f03e5 0x25ba5ddc58f06e2 0x88416e8bd50ffe 0x165416ec1e503d2)) (q (w 0x1a1a4b7c18d00d6 0x2f560698b571902 0x2f523cec79d0cad 0x297a5eac477167a) (w 0x2f545ab827d1616 0x2f5623b85fd01a6 0x1a641638c450c5d 0x2af260ec4a30f3a)))) (q (q (q (w 0x95463e4abd81a6 0x9f408e8b0b18ef 0x32ae02b8afa9953 0x32a406380d70016) (w 0x18e43998c1d0f66 0x21ac23b85fd080e 0x307641185fd0d1a 0x227c27b8afb0fbd)) (q (w 0x2c3938057110e 0x2e406380d7084e 0x22bc31747df880e 0x21c43ef827d0bce) (w 0x14b455e8c1d14ba 0x11dc2fe868d0a12 0x32a636b885e983b 0x32a400580f30f9d))) (q (q (w 0x183405180e50e66 0x209c36b88628147 0x774318860d0146 0x45c08e8b0b01ca) (w 0x11dc2fe813b01a6 0xc9a051c18b02e2 0xb1c34c81dd85fe 0x18e4251879d0fb6)) (q (w 0x101c39988230f8a 0x32046374ca990d6 0x16344578b16995b 0x32b452d86d710c6) (w 0x209c52e88710fbe 0x6140c580a31952 0x1a344088c1d02e2 0x17f4055850908ee))))) (q (q (q (q (w 0x2042051c52d0d72 0x126400147df8156 0x1122438c84d0007 0x45252dc58d0b7e) (w 0x297613e8c8118ee 0x7a2438c8711045 0x441c4892b076e 0x7cc0c08203001a)) (q (w 0x24041d382150d9e 0x18f42d185a10a6a 0x1e7434f85c90c76 0x9f4163825304aa) (w 0x17f40e2843d04ee 0x26ec39680970d72 0x2aec38a8aa9080e 0x2ea210ac3330932))) (q (q (w 0x2c42f80570b1a 0x9e412288cd0a4e 0x1c9c2fe879d058e 0x6d442f463d9376) (w 0x121c08981e50016 0xe241ae892b14e6 0x168c36781810022 0x14c41988535074e)) (q (w 0x35c31e85c90c76 0x71421e8215018e 0x26ec39680970d72 0x2aec38a8aa9080e) (w 0x301a008c3330932 0x149c435885f0b1a 0x25c00881710a6a 0x213424c89bb0e5a)))) (q (q (q (w 0x4635c84070666 0x208a089c68f18b1 0x1f7c05188710022 0x28e02f83b68023) (w 0x196a008c01110d1 0x150c24c832d0b3e 0x2004163880b0a8e 0x164c0c68b4517aa)) (q (w 0x17f4203843d101a 0x3cc3eb418181a6 0x34c3998b890016 0x2174282800a842b) (w 0x2d5c5858b3d042a 0x34c2fe84770d1a 0x2c02f84e0842b 0x6342828c811002))) (q (q (w 0x18f606988490faa 0x1f3c072818d14b9 0x18f4001813f103e 0x18f606985fd0e66) (w 0x2af40c6811310b9 0x2ac0c082150c7a 0x25b2089c0110d72 0x20042a385430422)) (q (w 0x6342c985fd168a 0x6741ae89168303 0x1d8c64d81e5101e 0x283c005872700ae) (w 0x128c0c080b901ae 0x1ee42c9818d0a0a 0x17f42038805101a 0x18f60c08856842b))))))) (q (q (q (q (q (q (w 0x15c3998afb0fad 0x150a32dc00b10ba 0x178c2a3869f92ee 0x1a3432d85930abe) (w 0x196e2fe841f08ee 0x7a43ff832118fd 0x2c25180571382 0x189a367c6390f7e)) (q (w 0xd643ff8057009a 0x270400587cf01ca 0x1264001813f0dda 0x13631c87330d9e) (w 0x13841ae85250aad 0x7943b1884b033a 0x283c02b87271936 0x101c40e87bf0016))) (q (q (w 0x2fcc432413f8b26 0x2c02b8c9b03ca 0x1e762c98c068d9f 0x22b43ce86cf1051) (w 0x126421287270ec6 0x215c2c9804d027e 0x2e406380d70cb6 0x8542fe84070c7a)) (q (w 0x2ac35c80110226 0x1340c68856809b 0xb6c13b404d8022 0x178c270411381a6) (w 0x138209fc5930abe 0x1c9c3b185570a4a 0x4fc428849b084a 0x2c64d886306ba)))) (q (q (q (w 0x1f240c080b901ae 0x7940ce82210226 0x63428280a303d2 0x134413885b0b26) (w 0x4635c84070022 0x70a026c3570749 0x9f41108a3f0096 0x1ac2cb89c703ca)) (q (w 0x243430685e708f2 0xf5c026404b8bfa 0xdea026cac10752 0x2b0402681139702) (w 0x1384025c04b0316 0x1ac23c85e30c1a 0x107c0088597121a 0x1ae42fe80ab087a))) (q (q (w 0x1e0c41e86628023 0x2c65587d8809b 0x159c5cc8388827f 0x606203833306ba) (w 0x6040058cab0f9d 0x21ac40884f7027e 0x1cb4443889f0e32 0x13424684250e4e)) (q (w 0x1a3461b85e10c1a 0x4fe203869308ee 0x9e412988f10655 0x6062fe82e30d2a) (w 0x10ba10ac58d1401 0x14d216dca810b62 0x2f8c008442f959e 0x85442f44e18d72))))) (q (q (q (q (w 0x77210ac40714de 0x126c5a187cf0d2a 0x85427bc7bb103a 0x17f409f84071022) (w 0x19dc34a8086842b 0x172439384d7113e 0x24cc2138a731096 0x1834203833314de)) (q (w 0x21c27b8804810f 0x31c139813f042a 0x101c27080b901a6 0x62c0c281710bfa) (w 0x2ac35c80110302 0x63416e408790ae 0x164c28280a3027f 0x21e00886b9010e))) (q (q (w 0x11e45ec813f0095 0x44043859700d6 0x1ae4055843d083e 0x12e4e58b508023) (w 0x25da043c60d1741 0x2ae2a38543005a 0x4fe2f185e704fa 0x6061b181a707a5)) (q (w 0x2b341d48357073d 0xdc428082271592 0x85602d81b51232 0x9ec13b825311dd) (w 0xb762c682ea84e7 0x66a008c0110ff9 0x79c1008c11000a 0xd5e2ed85d703ca)))) (q (q (q (w 0x2cc21cfc78503cd 0x1a5453044e1861a 0x140654f842289ef 0x101c4dd88bd00f1) (w 0x14961a9897e80f3 0x2684158879f1309 0x138c2db843f0e72 0x303c42644e386c2)) (q (w 0x4fc4de455f8c22 0x2f1209fc593031a 0x1234599463d9176 0x2d143ff80aa8cb7) (w 0x2134346886a8157 0x4fe2fe813e8d9f 0xeba3c2c47911a5 0x16ac17f479d86d6))) (q (q (w 0x2a323efc665064e 0x159c36b873511ae 0x1b5e2938333080e 0x1c8c21382610a69) (w 0xdea130c8d70eb2 0x14d61d083a507ae 0xdda3ffc1b305a1 0xd242a248278b7a)) (q (w 0x30422a2c595031e 0xc3c4d1483d8366 0x1e5e3cb843e861f 0xd242eb85e30a8d) (w 0x19ec2a54851831e 0x216e0d98b070532 0xe52431c8bd10e5 0x163442d4395880e)))))) (q (q (q (q (q (w 0xf0402f898090e3 0x79411081c2915b 0x2a0c211422183d2 0x23be34c884c917b) (w 0xc8402149018d72 0x4a40a94043847a 0x7d20a9c23d0642 0xc4c18741f58b26)) (q (w 0x964005430f860a 0x2acc0ab88a28627 0x245e1208a90921b 0xfa402f87c50f5a) (w 0x1f6c00580bf02da 0x3d45038ae50ad6 0x101c07280fb01fe 0x1943d649198932))) (q (q (w 0x2e41618115069a 0x15ae24c8a070ad6 0x18e418786ff0f89 0x1022187c68f10d6) (w 0x1a8c41186e10b72 0x4405c80c10586 0x1bb444d87b08813 0x243416482cb0812)) (q (w 0xc3c3ed80e901da 0x24643ff885f0ad6 0x4421e886b09ae 0x245a074c4990d1e) (w 0x3a435c40ed80be 0x229408d40e99202 0x1ac16180d1018a 0x1f6c41187c508f2)))) (q (q (q (w 0xa1439980030d5a 0xa16408886b048e 0x1a3c480801101d2 0x305a074c8690d72) (w 0x14c2187c8f1063e 0xccc36b890f0ca6 0x159c39a87590a4e 0x1fdc4094409880e)) (q (w 0xc6c4da86808a63 0x2364285431b847a 0x184441e456b884a 0x164c2fc813c8ca7) (w 0x1ffe2c686348fef 0xd5a41ec0f5053d 0x18440d986530ed2 0x1fdc2c68a610bb6))) (q (q (w 0xdc1988c9e86af 0x18b2267c4d5099e 0x1a8a452c5930bf2 0x10bc075848902fe) (w 0x149c20483950662 0x1cb404b80790666 0x10be20384991376 0x26e21abc35710bd)) (q (w 0x31ea46cca3d1946 0xb744264901944a 0x230a486c85f05bb 0x2d5c08d80b9009e) (w 0xccc20388c388ee 0x243420480e506ba 0x234c411490d909a 0x243445a86b901d2))))) (q (q (q (q (w 0x243635c80110c3e 0xc6a1abc43d06ad 0x24444408c7b099a 0x2d0c35187db01d6) (w 0xcc431d817f13ba 0xb34297842904da 0x296c48087c5017e 0xc03c85db10d6)) (q (w 0x20443068a61048e 0x4412e835710be 0x1ac41be86b901d2 0x25c39388870e62) (w 0x26ec39687191552 0x101c48683330932 0xc6e368848880f3 0xd7420484cf0729))) (q (q (w 0x440e28527085e 0x1cb404b87270ec6 0x1e424c84071376 0x1e144114079921a) (w 0x5740d58b2086af 0x177c2ec876b18d2 0x30845908b3082bb 0x102611e82390602)) (q (w 0x1ae4074807906ad 0x10a63068c1080f3 0x6cc3be839103cd 0x177c344815c885f) (w 0x32943e0415d827a 0x14be3c2881e899f 0x213231dc59310ad 0x1e431d868985d6)))) (q (q (q (w 0x164c31a463b8d72 0x240645a852f0da3 0x2042267c4cf1019 0x1bfc486c4cf0fee) (w 0xa1248bc6390006 0x19bc48b852f0fee 0x1e435c80e90022 0x1e442b42858c76)) (q (w 0x17e4460862c80f3 0x3a403c852f8b26 0x1e643482850d72 0x9ac19f801b084d) (w 0x1dba074c92911ae 0x54a142c2e5063e 0x13fc1d584ad00fe 0x10c094815f07ca))) (q (q (w 0x321c11e8241063e 0x12e2021cc4d05d2 0x1dfc4404153891e 0x24cc2e8826c863f) (w 0x13fe1f4838487cb 0xd8e0d3836313cd 0x254417482391239 0x1dbe2ca88508c77)) (q (w 0x7aa3bfc4d91631 0x18fc58241eb83fa 0x1e434a86b88fef 0x157e2fb855e80f3) (w 0x298431a84771095 0x203c04f884a9183 0x246623b8520922f 0x128429685e10099)))))))))) (q (q (q (q (w 0x1e14480862f103a 0x14a2250c8b50bee 0xcd4199892b8d4e 0x20124b6cb9b16b2) (w 0x157c40849778f0a 0x235c3ac85008abf 0x159c36b87350c6e 0x159e2938333080e)) (q (w 0x1d6413086370a01 0x17dc367426191ae 0x13342da855a8a03 0x1cd43b289af0822) (w 0x101c293833304c2 0x156e1ae860b0bee 0x4522dac8b50c5d 0x9840728715055a))) (q (q (w 0x101c29383330ace 0x30dc42442ad86ba 0xccc13046d7914a 0x1cd448682618a4e) (w 0x101c1ae88731406 0x203a486c4d70bee 0x17dc530890d0eba 0xdc1f6831a921b)) (q (w 0x1cd43b2838510e6 0x159c19982610e2a 0x440e284070a4e 0x218a01bc35d00f2) (w 0x133c54989a5099a 0x44203803710ba 0x29a4432403780f2 0x27342c98037101e)))) (q (q (q (w 0x157c2fb8a61121a 0x25da01bc01100f2 0xde03c80370eba 0x2a0c39187f70845) (w 0x26142718bdf0aa2 0x91c3c682f9034e 0xac439a88d709ae 0x263c4d0879f0e72)) (q (w 0xc6e05e835d080e 0xc6c503848d0c75 0x135c64a87db01de 0x17dc03c80370022) (w 0xd740088a030f8a 0xe1616b885c8637 0x156c0778c950fc1 0x1dfa267c5f70ace))) (q (w 0x1f043eb849b017e 0x14bc2678385192a 0xdc00880790636 0x17dc03c8a6110be) (w 0x18dc07906ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,38388006895679902000422967),(8,761165517469425716),(10,15099961385),(11,89464347826474012186419205),(12,735374770530772821302925762601),(15,103366240837765),(26,487333532955966191557898434356806246760452),(27,76473745330339520126296118),(30,999917878961578119),(33,23478202588672149093879611304574677956144745480327),(34,3547423),(35,14496882823),(37,15975740586151316439062),(38,633901773896676366566932840664),(40,462838519469914276700740816795513250979861),(56,571695147521385064611347100862937682837521),(57,140750240473255),(59,76472675504793974593527956),(60,1157518019946799189),(61,544759511306613043529272934533),(64,62871669684270893469147278),(66,99135754491495030840434705),(67,1121530463137759401),(71,1072080858955935917306779172883),(75,3481957),(79,139104932864183),(81,11342594185),(82,257522056942897136030431387656),(83,1040432130579153043),(85,4949482416688061493138747324440740),(89,1121523314164293729),(90,116010960257179),(93,1906761925468508367274303178326035),(97,4021840609816753848364),(101,76473782584192612810850461),(103,123159597981865),(110,2474681780119004701627357191184404),(116,567607605098280528744885958302892694847494),(118,936841641762889861),(131,100616656642183),(133,968374537145360519),(135,1040432131183132807),(137,8486475169087475998856),(144,140754602655916),(146,2535603289261842429467073706270749),(147,63475173286816934754680979),(148,6936750483770103275675),(151,711654512695975969),(155,562167573412603534570866997347470645829638),(158,1153058410180968631),(159,77380439965325850861543593),(162,1035937876733272169),(163,38386789365533939371073556),(165,14496743557),(167,8301958157414907936913),(169,240188478356786128389470199826),(173,1153056756819443887),(174,9445881520549038317737),(176,136904701550793),(177,8560329690579087990943),(178,99517145014429),(186,9445746397715938082973),(189,107598235323386772274356229),(192,257522661221316971963724513287),(193,3456788385831168889411844909598126602343989252),(212,9003051565391419875492),(214,792729753027379335),(223,609136625549358428175966994566),(227,2109625644956638050465994297081897),(229,103669226170917107970375688),(233,77077544414117043620905126),(234,846777346602295444),(238,140750106230943),(245,4575067281746162917404),(250,1121531562515169449),(252,348491185633614271532824725550986867015700),(258,77379554269379043970416786),(260,9076897063191639670932),(261,125355601207437),(265,77380587534779238151594132),(266,5152306513329631457046234678747268),(267,77380440032891391016607912),(268,56494238584414953737772551930726752262),(269,139100503318676),(270,1040457421293019305),(272,70126183859670450447646854),(282,140749636362385),(287,12483698833),(292,11363757331797856657444),(293,8523301094442847772822),(301,1543675913),(303,2109620692288900960889202582781972),(304,567633528452044250263757444024763517837365),(313,9002857884217687482516),(315,103366241058964),(320,140754468380820),(322,1157552659865346183),(324,37782326446705681365180436),(325,7261870192367526602089158662348838),(331,8120770601),(332,104465886920854),(336,2892073),(342,348491185511682089529484031083851004059701),(343,15237452002731642806327),(344,3481959),(349,314474552673922235021151223861),(350,1153024870847832212),(352,123708548391060),(353,136902687924372),(359,125352446599209),(360,76775977064509790529831062),(363,140754602500253),(365,77078356174464369856839852),(366,136904701190240),(370,104465886945415),(373,16712007905),(374,1153060604975915181),(376,1135011022027219100),(381,77380661420841874503426226),(383,12819202207),(384,17114325164),(389,1153061709319946429),(391,9482734440012236267686),(392,140200551833772),(393,100617327526020),(394,1153061707843035311),(395,1148518522240098454),(397,76473745330339520797401173),(399,232759024658453856363122933782),(408,107599010100150317097787465),(412,309521885785468468857410125844),(414,1049450876786745509),(415,6896266878942124277306173086023684),(416,9335025395928628043977),(422,109957673000977),(427,140754199846984),(433,255041945254883214721194049543),(434,30830929165428868883472390),(447,27038940069584979865303311522568955187428822499334),(449,32156827594431361738258085336124700437459763372041),(458,31133566520768538924982345),(461,574473094970082798742581878982),(463,70126110063686956488917124),(467,224306412503116),(473,1585320401457225760),(475,92918531563652),(476,9445872495206566863053),(479,125359158239381),(484,74961665921338910543364244),(487,12027736547755672788998),(488,846850122625723134857041223688),(489,2109625640725028670359478737354774),(496,15200585535083281694788),(498,51177387458407621515406594586446168084),(503,12987070831176427241489),(505,123709689569481),(512,123159329702032),(513,1144037465621446814),(516,9408965514403348095145),(519,119998505593084561550655492),(520,108202919607636520111628361),(528,107598235323379625314820132),(532,616563963369094323334083297414),(533,102762089250996398223433765),(535,574474002033404905337090605225),(537,990910679573102740),(541,93694961032856553415680031),(548,9408961004756541432034),(552,93696436884972440863948831),(553,8523395679932774531204),(555,135802303979668),(564,8449622216635707965641),(574,128150748948012475185659933),(575,1044935730206638215),(579,1121531562716496053),(580,1783478785128718412),(584,1783494178157273166),(590,14647106637931078631428),(592,633901773859445049065174794268),(596,9445746396066469306525),(602,139103321890985),(604,27204041057644087159070738),(610,1135030266232471708),(613,1098995419684708530),(616,131710437606371286628736116777836169395098531603513382),(617,12986944727088862855199),(624,1148555360644874399),(625,38387232159450403762200638),(628,140202833862860),(629,136904701681880),(630,74357239914028594649227462),(635,1139547611298848937),(639,12102005421855090458692),(640,139104932053088),(641,9371954918370355814558),(642,125906229469331),(649,9187577552925013500073),(650,1130537659036631188),(655,1153045214430691535),(658,5111771404985539376773186914418820),(660,224307217989731),(664,614073271440084235149839622229),(666,574473699433001609407595872390),(667,107598382910851808959569961),(668,5192923331761572835453108523466949),(674,1062975419631083653),(677,1071984270166614182),(681,954862087519248519),(682,13134568226422474448964),(684,108202919607636518030991401),(691,348491185511573150503721612688212648960022),(693,29319919527918515348176916),(703,1035953266741813289),(718,105015844151461),(723,11437373169657520111635),(726,71637304344289428509073540),(730,77380440041904631343480904),(742,15385147574503101579341),(746,1927607717301207090),(757,136904298799273),(787,12685058222),(793,1121500773102272671),(794,140754200363224),(797,9445872510600199086237),(798,7969957318476894027909),(801,118759403692165),(809,616563963369094323335022846086),(810,1107989424464371881),(812,63140865368410444705342629295335899156),(813,66797837398562883034595348),(820,9445881518349948297423),(822,134152566751389),(826,38387896242220013063675951),(828,74357424264358147099336872),(830,77380661420849020725223623),(833,1153061708313116862),(834,8486322015906839584791),(835,87421308944516),(836,16712007776),(838,140204444647649),(846,213856219611140),(847,4949482416688578056022604863799428),(848,118760745967749),(849,218254266122244),(850,118761685688467),(851,224851335888900),(852,126451958227017),(853,15385147558010427047996),(854,4612068855185597153309),(855,8412674663849934520452),(856,3547445),(857,1121526065091354820),(858,9371765743541136334889),(859,123709353525384),(860,2031720),(861,1031427681043259561),(862,8412535051706494820393),(863,3416349),(864,15301812265),(865,3547421),(867,17248821368),(869,118759538024596),(870,93090424327065744601137181),(871,136905573253216),(872,1153058409174204585),(875,77380587629369122702000224),(876,3481897),(878,3547433),(879,1535794549719973938),(880,217707194990636),(881,125357748330601),(882,12987079838376689066064),(883,224854020571180),(885,2109620680803662948188856632287240),(886,38386973855493776128655380),(889,936841640957542536),(890,2548009),(892,70427898954381372840886440),(894,7221300422609028972431230869250068),(895,4612235505416387600413),(896,2109625640725028683870277619466262),(898,1026941673467609245),(899,8457987659622517219395348409237510),(900,15302459513),(901,7969952816526467080339),(902,14496718984),(903,123708548235321),(904,1049457471775875220),(907,257520848090887012944982867976),(908,3481929),(909,3514697),(911,1040435979809554582),(912,5801001898111737049873366395265028),(914,1896082519909613618),(916,140754602598545),(917,3449173),(919,309515538334606165947242061853),(921,4686035992510107934751),(923,140750106124433),(925,1107986125592780823),(927,1153060607593193620),(928,123709689569425),(929,1040435979809603759),(930,8121016393),(931,140750106321041),(934,77380587633871626241147053),(935,3514721),(936,69521204589670400959856808),(937,1026930674324283433),(938,73752887527039391577047177),(940,3416421),(941,3121509),(942,140754468397225),(943,118761685704852),(945,3383655),(947,118761551274134),(948,9076843046387410083975),(949,140200014921894),(950,2941239),(951,1112515015532159109),(953,3006791),(954,8560329705973257527462),(956,9076694401208206639236),(957,1049447026616762533),(958,8560329705973257527465),(960,948365436718558074480762478614),(961,77380587633871626778149068),(962,140754200109225),(963,8523422693281852891271),(964,66527433252917),(966,314463067140644518311135330335),(967,1031423831812767891),(971,846808416714372036371707215942),(972,972894631594852533),(974,981896882443313287),(977,16711884884),(979,837769598127751184),(984,117661166788679),(987,77681158607051135160295560),(1001,136904768676053),(1007,77380587633871626844995743),(1017,8412616116498780954676),(1018,100066162040855),(1019,314473947583737553109863514118),(1023,1153058409308422313),(1024,124806717800596),(1034,9297978721614351212598),(1037,140753528930479),(1043,77077839584549018143350918),(1045,118211795779765),(1047,8412670170691841892436),(1048,9445881521099733590188),(1054,1107986125593821331),(1055,1031423832416747653),(1058,1108016912255041711),(1064,9113736533433640099973),(1069,77682892794679635771465878),(1080,77682892871240829436764310),(1081,12618036868861838114889),(1082,80274080735366),(1083,1107986125795221654),(1084,1107989974220185750),(1085,5030592243528567731148233913917588),(1086,1720444885033271358),(1087,14093884498192558907423),(1088,1540282755446382614),(1089,1720444882952806462),(1090,13490077833),(1091,3383639),(1092,12654934852911363571720),(1093,3383607),(1094,14093884498192760234015),(1095,3416445),(1096,1589839396126556220),(1097,37783433354953239219109968),(1098,103670074928321627548999702),(1099,1040453574210543775),(1100,1531274456680013844),(1101,136902687924374),(1102,12147925126),(1103,3383679),(1104,38388006895683748747452445),(1105,38388006873161902319960095),(1106,1153058410315161769),(1107,10671546500),(1108,12617964806318856790047),(1109,7969952822025367494789),(1110,9298226493817871474821),(1111,141303955292256),(1112,14094442945646938538046),(1113,119305065365576),(1114,119305065463880),(1115,1148557009576755388),(1116,1040435979809628310),(1117,963870386419851397),(1118,123322977823558196917813316),(1119,633900564749459787656670986364),(1120,77380440032890838307356768),(1121,5050877109665499897853549017088068),(1122,1148505326489878670),(1123,2892119),(1124,38387896273767753061204000),(1125,140749770711190),(1126,1860053722890649650),(1127,3449141),(1128,31133566489237843035340822),(1129,1153058408301666473),(1130,14647097629632178044934),(1131,3416405),(1132,140748831056029),(1133,73753182891143743537709225),(1134,1148543811343261844),(1135,74357498236005668642955430),(1136,1040449725517078678),(1137,9187451443338951557268),(1138,115465033918161135642271766),(1139,240188780772708476631948460052),(1140,9445881522748867313852),(1141,1013430876733325493),(1142,8412724170455587283040),(1143,17249017952),(1144,12483698857),(1145,5071067921682612971941755547238550),(1146,15436677241),(1147,1121530463204868279),(1148,9187577545777181286569),(1149,9445872510601272983731),(1150,139104663568468),(1151,9999908916),(1152,77380439695059288972853320),(1153,136905574064343),(1154,107598235323386772274618404),(1155,1153058410180837559),(1156,1098981675319402643),(1157,1098995419684708499),(1159,31133566511758590756855830),(1160,140754602557599),(1161,120960709206197),(1162,140200014921878),(1163,9335174024054931456054),(1164,1153058408905818320),(1165,8120623157),(1166,77380587606836832189685934),(1167,2576175533993503016825790451154975),(1168,1108020210789826710),(1169,1098981675453816980),(1170,8560262140434176327816),(1171,13208332683068834390054),(1172,3416373),(1173,3763586205426519162884),(1174,12580931688989460824084),(1175,210474592166826171374978236436),(1176,13171430182774224076873),(1177,257522057164249056065618214932),(1178,855784546259771542),(1179,140200014946454),(1180,3514709),(1181,1720444883154198590),(1182,116010759012502),(1183,140204444647640),(1184,8560320698775009566884),(1185,77380661420850670529659086),(1186,1044934630963486856),(1187,115465033918152339079282710),(1188,14429642884),(1189,118759403790472),(1190,100615448477828),(1191,12282159236),(1192,140754468339869),(1193,309521885637763895933809229853),(1194,140750240465053),(1195,14020097521897922011165),(1196,118760745910417),(1197,136905708339413),(1198,3121463),(1199,37783433305411991298629661),(1200,12617900199),(1201,10537312390),(1202,1026918033095172228),(1203,118757793005701),(1204,972888032712827031),(1205,7859218307238809895077),(1206,1360484306440782548086384147282890001125359622),(1207,1139536613296480425),(1208,118757323317383),(1209,7969952817076222886035),(1210,3449143),(1212,4560965193735700483404734173709575926138847236),(1213,3320765255821304053764),(1214,2140029502323630850052),(1215,76171329691790631067287748),(1216,9298226493818341236872),(1217,1121530462735106231),(1219,76170886956420413016080517),(1220,11363464596172743024676),(1221,30226466255621554296102916),(1222,1121496924677243028),(1223,12618144956902162448454),(1224,74357719601440899416244374),(1225,76473561146694288360972484),(1226,11437260579666835972134),(1227,881444743842984925567394422825),(1228,38387896215219308503482400),(1229,14295408774),(1230,75566866777478066511241399),(1231,6896623451315922887678104405975122),(1232,3514711),(1234,12544222866021097578525),(1235,314473645684224953690660061215),(1236,314474552489270129104798400543),(1237,107598124629397786098835497),(1238,29319919496391666742583325),(1239,1540282755446382662),(1240,37783433305411993916112928),(1241,38386973855493775927328800),(1242,140204578291884),(1243,12654718666383810674710),(1244,140749300818077),(1245,12544240884268099321929),(1246,1153058410315186357),(1247,143617668984422448746939432964),(1249,8412616117598292582454),(1250,9371986446864738533545),(1252,1098981675453816996),(1253,3547447),(1254,9445854496202494558262),(1255,1040433780048076967),(1256,136904298651829),(1257,104466222489745),(1258,9003042535651304448173),(1259,17249017982),(1260,140749300924575),(1261,125351372595241),(1263,140750240522385),(1264,1121500773102297223),(1265,8560320698775009263749),(1266,1148555909729329329),(1267,215426352397754669868924583958),(1268,1153045214161264733),(1269,1148557009174192318),(1270,12544348967910376710164),(1271,5192923331761572817436508843057330),(1272,6715317457704702353462),(1273,9002835366219214913669),(1274,1108020211259728022),(1275,77380587629359780008001717),(1276,9445881522748397494460),(1277,75566940623001156706558099),(1278,140754602655889),(1279,126451958227045),(1280,1139547611433173224),(1281,38386973832974677473402909),(1282,16980091054),(1283,3468402264857574031380),(1284,1121531563521933513),(1285,12544348966810663952413),(1286,14496743445),(1287,12544348966810663755796),(1288,117112149426308),(1289,1153058410315129045),(1290,1121523316177813670),(1291,12819292332),(1292,29319808824936074953621524),(1293,9445881518896482418832),(1294,1153052908998426768),(1295,136904298913973),(1296,9076811514592278274246),(1297,1148541612856877204),(1298,12685000861),(1299,9003074083391569952837),(1300,9003038032051945513128),(1301,1107994922022486151),(1302,9002857885317668724870),(1303,139654017376430),(1304,38387490413869084560539692),(1305,124825428261900238379884582),(1306,257522661479593917990119702536),(1307,8781695141208258961583),(1308,1121530463137751241),(1309,8117540287061850898564),(1310,140750106206367),(1311,574473094970082794893888102536),(1312,31133234447846165530722324),(1313,1098997068482363525),(1314,73752444949314401467441285),(1315,9002984002601855647877),(1316,128150822743997068924469279),(1317,135804183289989),(1318,140749770719389),(1319,9445872500154570481865),(1320,74355690216365974954868868),(1321,93091014604860055328464916),(1322,4686035992510107918365),(1323,109959283810345),(1324,140200014946463),(1325,9408961000907847622825),(1327,7896021713497137275014),(1328,1153058410180960425),(1329,9335097462319832473769),(1330,1121500773102297238),(1331,42540427933790804668009347026909831378),(1333,1098981675319574661),(1334,1153060608130064552),(1335,257522661737839327822798422036),(1336,68916889132202542184505492),(1337,136905774579814),(1338,7221379674952900441184299689615428),(1339,633901773675243376237606232229),(1340,1032498818955718821412696924228),(1341,9445872512250003554485),(1342,140754200223957),(1343,9445881522749001416894),(1344,9408979025203169960124),(1345,1837521980522930254),(1346,1107986125593763990),(1347,105011816611870),(1348,887303695062114436),(1349,108202698242201285109932073),(1351,8117540287063797440645),(1353,9408979013656820613174),(1354,103366375375007),(1355,7969961827575153287318),(1356,8783305928289494672221831728390182),(1357,93693817303195487094300710),(1358,17248010364),(1360,9002898420463094104198),(1361,968378385771700374),(1362,115461676862978686790393950),(1363,1783486482179801134),(1364,99135754568063921825587268),(1365,66801121450496542247518344),(1366,604183655912936430039030988932),(1367,1044931881915957381),(1368,38388006895683750760775712),(1369,38388006895682649101434911),(1370,1121517267924459668),(1371,140204712960173),(1372,77078245480477032680317118),(1375,981902929958609095),(1376,574473094970082794893887996036),(1377,1589821251701473300),(1378,140204713124056),(1379,29319919527918515347783700),(1380,139654017433777),(1381,1720444885033402462),(1384,1107986125593895081),(1385,140754200461527),(1386,118760746164357),(1387,139103321890964),(1388,4300366066397728973297321344311428),(1389,1153060605109985430),(1390,15827720793143261036564),(1391,1035941177416278153),(1392,140204444524769),(1393,136904768659639),(1394,29319919527919614859411478),(1395,139104933036248),(1396,4686035998005518393373),(1397,37782510954696409440813088),(1398,37782510954692559136620573),(1399,131404995559591),(1400,1153045214430683344),(1401,9408960992659094560936),(1402,972895729294164103),(1403,1121531562515169481),(1404,75264118746180302954217619),(1406,118757927297159),(1407,99515802632324),(1408,118761685319815),(1409,118761685393543),(1410,27203967239142594794635270),(1411,1040432131183288470),(1412,66800936496608214073475094),(1413,14496727175),(1414,118757189107844),(1415,118761685508244),(1416,73752887527039391577047172),(1417,959370086871089300),(1418,1031434827734524040),(1419,1153058410180968679),(1421,9187550532977523703905),(1422,9076770979996407218326),(1423,9187519006128649724039),(1425,74357424264358147300638888),(1426,140748159950993),(1427,1153058410180960485),(1428,136904567349449),(1429,1071983720276615337),(1430,963883583378350217),(1431,104466222629009),(1432,1148555360644874430),(1434,12544240884268099248148),(1435,136904298971356),(1436,9003002018649834406021),(1437,9187469459386929922181),(1438,118758598484101),(1439,12580949705037439189012),(1440,29319845718422569682706454),(1441,29319845718422571293335581),(1442,1031427680908943508),(1443,981888634763567250),(1444,8523368657784919343254),(1445,70126147096801536703266948),(1446,9445872513900345000093),(1447,8449581680390569533588),(1449,732891939054749636707565772808),(1450,9076770979996205965462),(1451,136904298381460),(1453,16980582615),(1454,139104933036245),(1455,92918800089233),(1456,9445854496202428293336),(1457,9002984002601856114836),(1458,118758598410373),(1459,1121499673456427156),(1460,8302007727800557535380),(1461,9076798002144061571207),(1462,130307430326444),(1463,75264155684704446714396840),(1464,118758598426759),(1465,118760745984135),(1466,1044931881915957383),(1467,118760746180743),(1468,118210990096519),(1469,103365905580191),(1470,972894630655205555),(1471,118761551528117),(1473,70126220906298579530875015),(1474,15385134050509878386741),(1475,11363464596172743024660),(1477,1031445275242733749),(1478,118209647952019),(1479,9003002018649833898131),(1480,1153049059701104804),(1481,125908377215123),(1482,118758598410385),(1483,140750106206353),(1485,210474592166844187422956601364),(1486,136904298799161),(1487,1153058410315055285),(1489,9335097462319832506541),(1490,127008023060627),(1491,120958427046042),(1493,118761685704840),(1494,9076798003793396162710),(1495,8560329682331811217544),(1496,10067443733),(1497,1121499673456427141),(1498,140754200477909),(1499,66796951954847347794690068),(1500,140200014823574),(1501,4685801184391266585330841166086279),(1502,1121531563521876184),(1503,93695551328666912121331753),(1504,117110136520868),(1505,9039945046393288728726),(1506,118760477474949),(1507,136904701649097),(1508,14497128581),(1509,140754200207543),(1510,139102516601013),(1511,136904567234743),(1512,1031424932129874068),(1513,1153058409174278345),(1515,1040435979809603750),(1516,139104932913353),(1517,604186074354943536044875022504),(1518,38388006954232195318456352),(1519,1842018980395655174),(1520,15385147560759206117436),(1522,14020088513049064284205),(1523,117111478452360),(1524,12986944728737324982289),(1525,1153060608667312285),(1526,8153884266779054882836),(1527,125906229543045),(1528,12987079838376688615455),(1530,1121513419298078901),(1531,68916630976875698041798824),(1532,127005875388591),(1533,1098994319703179412),(1534,9335097462319832539309),(1535,8560104498502420471974),(1536,140754200223925),(1537,140200551882933),(1538,14093884498193632993367),(1539,140204444549301),(1540,12544348973408069525524),(1541,117111478722729),(1542,125906632220841),(1545,837765749301084295),(1546,40878466961410820634091620507504132230),(1548,1153058410180911287),(1549,140754468454557),(1551,140754200363221),(1552,1148555360645005502),(1553,567612091587574696761397413998729885794310),(1554,9039940542793661210792),(1555,140754468184113),(1556,11364045560524539576356),(1557,17181311037),(1558,74357424264358147099312296),(1559,118210252169382),(1560,123709353959557),(1561,314467903544836201234215338025),(1562,954875284611965077),(1563,139104933036257),(1564,86321730224261),(1565,15100870713),(1566,1035945575865442455),(1567,1107989974220185766),(1568,1108020211259728038),(1569,1711436585126027349),(1570,135802303979684),(1571,255046176864326375480163336233),(1572,8117540287059636330629),(1573,99135754491495030974652433),(1574,92919269867653),(1575,972894627567829125),(1576,118210990252182),(1577,115465033918169381509677135),(1578,89465565527763906139070502),(1579,139103321890992),(1580,140754602598569),(1581,74357498236005667501957255),(1582,1107986125593870486),(1583,1837538475210555468),(1584,421971237652915203154949267573095069171716),(1585,1720444882952626235),(1586,1139514621787815964),(1587,487335859591744087494906015037827869745193),(1588,1153061709118423223),(1589,1107986125593870468),(1590,1040457420286369940),(1591,972864940619645060),(1592,125906229543069),(1593,17249067104),(1594,140754602557597),(1596,851280947035054247),(1598,92918531563654),(1600,92919404068999),(1601,17114833065),(1602,140204712566953),(1603,70126146993207749419196552),(1604,140750106321065),(1605,13134568226422474448932),(1606,13134550211474074664996),(1607,140202833518761),(1608,1040457421158785193),(1609,1153023770732339359),(1610,140754468282527),(1611,139103321792671),(1612,123708548505735),(1614,70126110063690805182537894),(1616,1013420429225042077),(1618,140749770662045),(1619,628947897455209185316324098214),(1621,118758598500487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc24681470f9d 0x20a4250804d192a 0x2b1429685e1103a 0x22d448085b511a6) (w 0x1c1a0a3c61d0bee 0x1cf439a8493011e 0x22a4520818109c6 0x23c2047c0ef05f2)) (q (w 0xba4065832b0c92 0x230c3ea41818bee 0x159c19980e501de 0xe161ae85f7080e) (w 0x2fc0778bb70099 0x1f043eb84770bc2 0x17dc1c288490dae 0x23c3ea4385992a))) (q (q (w 0xbac3df8c95017e 0x1e420383850b26 0xc6c0a3835d0022 0x23e0088079006e) (w 0xc6c04781811099 0x2fc5f6408f80f2 0x1f643e1804d09ca 0x6042c985e10d0a)) (q (w 0x230461b8477192e 0x2984008808f1096 0xdc14185f700f2 0xde18d85010636) (w 0xcec03cc7630069 0x64135825f0dd2 0xa8c12381790a4e 0x24e424b8424811f)))) (q (q (q (w 0x9a45cd86f106fe 0x51e1518247080e 0x7240c0c17718c1 0xb1c192831b846e) (w 0x263c17982f5028e 0x1bdc36a8735177e 0x101c07580f101d2 0x23c15181a3048e)) (q (w 0xdfe4db8440828f 0x2e43dd8479022d 0x73c37a8bbe870b 0x8dc193804f05e6) (w 0xe141748951022a 0x3940a380b9017e 0x1fbc0d182a306fe 0x51e123840709ae))) (q (q (w 0xbd40fb81770305 0x13c5df81cf039a 0x3a408d86f70daa 0x101c07280eb01e2) (w 0x23c15181a3048e 0x41da898a8307 0x235c0748425084e 0xdfc37b836109be)) (q (w 0x60c1b1828f13ce 0x22d41238407011e 0xd8a000c2a30346 0xb9c4ec418381e2) (w 0x8dc4a8832b0f66 0x1bec27286d9039e 0x394027828f06fe 0x2e405f8117023a))))) (q (q (q (q (w 0x1fbc0d182a30002 0x18742038147116a 0x732000c247006e 0xbd40c0826b0706) (w 0xa8c5df85a70306 0x1c643a487ef0346 0x272c36e86b111ae 0x1cf439a8739110e)) (q (w 0x91c20384d7131e 0x8fc56c414786ba 0xb9c16c82e913b2 0x1d8c633843e8307) (w 0x7de151888b110e 0xcac19382231239 0x9a421282c7091a 0x309c0e743618bee))) (q (q (w 0x2ec45ab804f0f7e 0x1c9c1b080bf0172 0x3940fb86d30dd2 0x1fbc0d182a313ce) (w 0x101c000835d028e 0x30da000c247006e 0x51e3f687e90c1a 0x60c065873715b1)) (q (w 0x183408d814b0d0a 0x30dc23b8b570bc2 0x24ba0c1c0e50bee 0x21220fbc1790666) (w 0x10921b1c84b164e 0x221c49c844113d2 0xe0e20386e90de2 0xb1c398804b064d)))) (q (q (q (w 0x60c1c1826906c2 0x974203841f08ee 0x51c15182470506 0x17dc20381f706c6) (w 0x51c151837d048e 0x1f0c17480ca8097 0x17dc61b85e10c1a 0xa3412d81d08307)) (q (w 0x108c39889cb0dba 0xc9c11b848d05e6 0xccc17489510426 0xd8c3df852d02f2) (w 0x91c2fb84070306 0x12c05f80b90546 0x12e44c7404b828e 0x25b4374863f110e))) (q (q (w 0x96e20382691736 0x263c2128153084d 0x1ba437888871272 0xabc0c04153880e) (w 0xa8c39887271396 0x17544d0843e855f 0xb4c24786410972 0xabc4d28425084e)) (q (w 0x1a9c34e85290e06 0x54c13581fd02ee 0x135c07580f104b6 0x101c12382a303ee) (w 0x9a40f5826a82a7 0xbd417b873d0d62 0x281c18f88810936 0xa8c26b824702a6)))))) (q (q (q (q (q (w 0xf4409b88bc82a7 0x221c38c8939131e 0x101c37486ef0de2 0xe320f5cbdf048e) (w 0x18fc09b83a707da 0x233438c898f07a2 0x101c393872d110e 0x1f0209bcbdf048e)) (q (w 0x24ea0fbc7c3164e 0x108c6118b050f36 0x222421f41fd9506 0xbcc0fe835b07d6) (w 0x4540278137064e 0x2e426b8247080e 0x3c45ef80e5017a 0x17dc29481f705d2))) (q (q (w 0x4de0788bdf017e 0x221c38d83d10431 0x1b5436986db11ae 0xb1c195823703a2) (w 0x45402781eb04ce 0x2e41518247080e 0x3c409b833302f2 0x604614413781ca)) (q (w 0x6844e586b1064e 0xdfc17982f50e7a 0x2f409b831f1102 0x135c3f782a302a6) (w 0xdc32884070096 0x1092025c001048e 0x21542468179125a 0x60c5e98783017e)))) (q (q (q (w 0x18344258821149e 0x51c31782a30bc2 0x91c2fb861d116a 0x1fb45ec87e4826f) (w 0x1bc449c89a4828f 0xb1c174826903ee 0x24ac15741538bee 0x1ac4134826b02ee)) (q (w 0x7ae15182470e62 0x6c195823703a1 0x7ac19f84270026 0x91c07486d502a6) (w 0x2f643e1401b8546 0xbcc45840e98f76 0x3a417483270cce 0x123c24b836507aa))) (q (q (w 0x263c4d28425091a 0x1bc4443889f1272 0x6c0bc826b0dd2 0x135c12385f7080e) (w 0x6e07880eb0546 0x126c1798c1b01d1 0x91c00d8a07063e 0x74200dc2a309ae)) (q (w 0xd340bc850b0542 0x12342c287a9103e 0x1f3c48e8b170e6e 0x45423c804f1042) (w 0xc7c07280ef022e 0xc9c11b82f30446 0x2fc07482e912a2 0x51c151801b0172))))) (q (q (q (q (w 0x4025813709ae 0x91c01b85f7080e 0x6841af89e68003 0x162c23c862a8037) (w 0x5e4537404b8c1a 0x2c5c308880e826f 0x12c40241478c5a 0x11e4411404b901e)) (q (w 0x18440d0cae702a7 0x7ae2fb804b03a3 0x1eb41f880530149 0xba41098747091a) (w 0x2e429688110f8a 0x217a052c0bf03d6 0x2940f5c8570b0a 0x1fbc00085f7028e))) (q (q (w 0x2fc0c1884d006e 0x5b42468ac6814b 0xc143d4891d0f9e 0x254419387470446) (w 0x39456d418385d2 0x126c4d68a070f9e 0x2b9c23c81830f76 0x17dc203804b0c22)) (q (w 0xfc4042418389ae 0x2a943d3832a810b 0x19942f68649010a 0x14dc1f2859f058e) (w 0x1cc435885f702f2 0x25c38c8727113e 0x39419984270e5a 0x1c9c44384410fde)))) (q (q (q (w 0x135c2038333084e 0x7ac0a341838306 0x21320a3c1830bee 0x245c3068183986e) (w 0xdc00080a5028e 0x11e43088804814b 0xeba0a3c6350c5a 0x12fc2e1840307ce)) (q (w 0xe5c0338091095a 0x84c11188a70726 0x45c350811d1616 0x20144a88479064e) (w 0x17dc0a387b918ca 0x7ae23c859a8123 0x2440fec61115ce 0x1cd2048c5f7028e))) (q (q (w 0x14b4048887304c2 0x15342fb8407087a 0x84e28480bf0172 0x51c04885911045) (w 0x153433785f7087a 0x2fac2a440918a12 0xbf450b859d0b56 0x1f141748951064e)) (q (w 0x144196881110ae 0x1cd439c88d70e32 0x2441ae88730fde 0x17dc20384d70426) (w 0x29401b80010cde 0x32a028c0bf0172 0x184440587b918ca 0x28d2048c5f70bc2))))))) (q (q (q (q (q (q (w 0x14c2728beb144e 0x1eac2ce87d50b56 0x1d1c17e8305142e 0xba44a88849064e) (w 0x202c3f487bf055a 0x2445738c37116a 0x101c05c80bf00a2 0xdc00085f70c3a)) (q (w 0x7f44084051814a 0x51c2a680370a5a 0x164440640918bee 0x51c04881d1100a) (w 0xc0c19340918bee 0x1f141748951123a 0x280c376848d1022 0x42fb809106ba))) (q (q (w 0x2132028c051014a 0x40288811013e 0x1d5c36e80788003 0x149c0bc85330ec2) (w 0x2adc1804051848e 0xc0410388e880f3 0x254423c83271052 0x29cc0748ae705d2)) (q (w 0x7ac31640918bee 0x2442a685f715ce 0x2adc17481208123 0x24423c88290f76) (w 0x12fc2d8409195ce 0x18d433382070b22 0x11e41748951117e 0x178430588290f96)))) (q (q (q (w 0x2462fb86510122 0x167c24689310a6d 0x29619988e9116e 0x281418085bf0cfd) (w 0xb9c17487c30197 0x81c16d40e98c8a 0x23a43da814792a2 0x51c0fb41d18bee)) (q (w 0x17dc47481d1014a 0x17dc07488e913f2 0x166c55b812081d3 0x2812090c5f70c5a) (w 0x4840a3c2e71062 0x21ac32280e90a9a 0x2fc048837d080e 0x3bc3f041d1806e))) (q (q (w 0x81c19389e705fe 0x254412381a30cca 0x205c35a835d05d2 0x184453987f10f96) (w 0x2440e885e10c16 0xdc2fb8407017e 0x31a402541d184ba 0x130c37e84810546)) (q (w 0x23a454088b70b3e 0x32a025c6450bee 0x161440f804b05ce 0x30dc2fb862d1042) (w 0x12e3228ae708f2 0x130c1d684811285 0x19142fb8a81116e 0x12c2a681470197))))) (q (q (q (q (w 0x1cc439686b1012e 0x1f9441489a50c8a 0x2b9c61b8479116a 0x4ec30e8407083e) (w 0x167c028404b8122 0x5e449981f90676 0x18d42c8885d0a4e 0x20a440b86b508f2)) (q (w 0x182c3088a730fe2 0x17dc203804b0bc2 0x10ec3eb404b84ba 0x101c05286bd1526) (w 0x1fbc3228c6904ba 0x1cc4179830d1396 0x161424084250d02 0x22dc06584c3091a))) (q (q (w 0x17dc203841f1502 0x3a409d830b0c8a 0x30dc2fb862d080e 0x153418581208123) (w 0x12c435809106fa 0x1e5a048c03703a2 0x1ba41948887044a 0xb9c502826905fe)) (q (w 0x3bc3f087df058e 0x68c42e89e701ca 0x1ad41ae8137048e 0x184453987f1102e) (w 0x12c04885e10c16 0xdc2fb840703a2 0x29fa000c00104ba 0x12e322867f07c6)))) (q (q (q (w 0x1ff2048c2e30ff9 0x164431a40a594f6 0x29441180cb88f2 0x29600080910342) (w 0x1cfc13b8a7716cd 0x23ea074c5f70ffa 0x17dc13b8b670a76 0x17dc31680e90ffa)) (q (w 0x115c3fe40e98122 0x3a604880e90243 0x27ba09bca6d0ff9 0xbb40f9864904a6) (w 0xcac11181370ffa 0x2442fb862d064e 0x1f8c0e387fa826f 0xdf453d87f90fe6))) (q (q (w 0x203c5a187d8828f 0xf4a0d0c3630f86 0x1fbc40887f50346 0xc9c17981a106ba) (w 0x34c4fb84770fbe 0x12340a3852d0ffa 0x17842fb84070cce 0x24409b86110c1a)) (q (w 0x401b80a501d2 0x174449940018d2a 0x139417c831e806f 0x3a611685c4814b) (w 0x42b785f71401 0x51e306885e826f 0x18d41ab84790fc9 0x51c2b985750ade)))))) (q (q (q (q (q (w 0x68609b86950002 0x1a5431a857b02a5 0x2f43fb41c78ade 0x1bb421183cd170a) (w 0x12341d781a70a9e 0x18ec25f84ad0f1a 0x1cd43e287db11ae 0x263c1238a03192a)) (q (w 0xd743fe886b1022 0x11e442b813f06ae 0x51c31a81c70fde 0x15bc2fb8407083e) (w 0x4dc308860b0002 0x213209bc1a10d2a 0x15bc09b863508ee 0xeba000c6950002))) (q (q (w 0x3bc05241378902 0x4fe0008866814b 0x285a0a3c0010d71 0x34c14041a19746) (w 0x74612380a4838f 0x68619381a10655 0x281450b881b146d 0x68629581a105ce)) (q (w 0x4520f5c0611871 0x6ec2b441f780b2 0x151a0ddc1f306e2 0x2a0fcc349032a) (w 0x7420fec0c7042a 0x8e41924207854a 0x1fba109c9c5142e 0xb3c3f742158552)))) (q (q (q (w 0x96e52b87e48433 0x4fc130c2150c45 0xab612b8bd68543 0x2042157cc950fb5) (w 0xa8464482af040e 0x23c40f342af827e 0x81c0d08804859f 0x1ac3718c950f9e)) (q (w 0xb9c16c89cf059e 0x51c2b782a1055e 0x4da150c85f027e 0xf1403c8a7f0096) (w 0x21ac30988b711d2 0x27aa025c2190bfe 0x21ac03c8a050b7e 0x92a025c04b0432))) (q (q (w 0x3943fa843f06b2 0x13643938a07110e 0x1f6c05f849b134a 0x21aa03cc4070f8a) (w 0x16fc2b241379906 0x217c09b804a8497 0xa8609f81470542 0x2e417f87f5140d)) (q (w 0x2ff414083270342 0x2e410d42818a56 0x126c26b82808437 0x71c3e282190ade) (w 0x1fd432d891c8503 0x68411187db0172 0x315c0ee8ad7064e 0x14ac5fe85ff109a))))) (q (q (q (q (w 0x1ff410c856f0502 0x244150813f028e 0x273c0f141a18542 0x30340c68a6311e2) (w 0x86c40841dd8a56 0x126c0b58b43158e 0x86e20387db0f8a 0x32540e3884d09ae)) (q (w 0x68415087fd096a 0x12c42f41a190be 0x71e64188028097 0x12c0e38c8510d5) (w 0x4fc0a382a10342 0x81c10988108097 0x14ac64a8a630fb6 0x686337856f0dc6))) (q (q (w 0x6843fe81dd0dc5 0x1fbc35481370ade 0x1c7a0d0c37d0b06 0x4da0e3ca1701ea) (w 0x2c0e38811040e 0x23c455787db16ea 0xb9c4e787fd192a 0x68435482e305b2)) (q (w 0x15bc02585830fde 0x2a025c13f028e 0x24242f382530376 0x3ec45c41a18cda) (w 0xbfc31182a71022 0x213426b81a10436 0x1a2c43586970fde 0x14ac12d81f917fa)))) (q (q (q (w 0x1ff42b782190bfe 0x197c5ed41a184c2 0x14ac0d082e705c6 0x15bc10c85ff10be) (w 0x686025813f028e 0x6a61a4818f0351 0x3cc40882070fb5 0x107c06283c901ea)) (q (w 0xc3c55741bb887a 0xa9440886190366 0x15bc0dd800b0c46 0xa940b188108377) (w 0x1e4501862306b2 0x15bc42681bb0f8a 0x1e637187870dc6 0x58e14281c70015))) (q (q (w 0x58c0ddc91b1021 0x10a0e3c8230352 0x235c4cf404381f2 0x54439a848d0cba) (w 0xf2407280af1102 0x101c21e841f018a 0x298c0e341f98bfe 0x403c85ff0a56)) (q (w 0x21ac3fe86970ade 0x7f413d40798d16 0x71e371856f14d6 0x94c0fec9cf059d) (w 0x1b8c0358945038e 0x107c03c860303ba 0x684025868b027e 0xf2203cc1470ade)))))))) (q (q (q (q (q (q (q (w 0x208a0e3c0c501ea 0x273c0f3821380d6 0x1e4173832105b2 0x51c2b781a110be) (w 0x10c3ed40798096 0x2c4088057040e 0x10f459e81f902c6 0x213426b868b0002)) (q (w 0x298c3288a9d0d2e 0x10e0ee87fd0a56 0xe040b1c74b0a15 0x2694501849b11ae) (w 0x10a0d0c4d7080e 0x1ff40d087c505d2 0x2a743f7884d03ba 0x160c35486e308f6))) (q (q (w 0x12c34b807906fa 0x107c0a3856f027e 0x10e0008651087a 0xd2025c06b03f9) (w 0x1d6436c82b102f6 0x5e429386f70df6 0x1d744084079848e 0x1f6c4b787fd040e)) (q (w 0x4dc64a882310ae 0x214407141378fde 0x23cc14e8129025a 0x23c411e864904ae) (w 0x75407d8305190e 0x25e2071c96f00d6 0x5641e68a830106 0x1d24269850f0766)))) (q (q (q (w 0x5b41d7804511ae 0x4ac39e8735110e 0x54444087ad023e 0x16a4072807511e2) (w 0x34401881e90cba 0xd240c78545189a 0x1f140e3800b001a 0xa1407187db135a)) (q (w 0x135c3fe891b1022 0x215c426806b12de 0x1a5c54e88230fde 0x15bc2bc8571026e) (w 0x10f420f813f0c3e 0x10c0008651080e 0xa940d588108003 0x1ac5028623059e))) (q (q (w 0x15e441187ef0ffa 0xb8c09f861f0ade 0x6021800105b2 0x10c0008745027d) (w 0xc665385688003 0x92a021c18d0155 0x11630981f3139e 0x2eea03ac3431325)) (q (w 0x18644c8405b80b6 0x2ae03c8bbe8107 0x241a071c5751915 0x4a6411881108f2) (w 0x99a047c575011d 0x3c400d412b82e6 0x3c623d81168037 0x2fba09bc0291511))))) (q (q (q (q (w 0x17e45b0413f84a2 0x5462fd8216828f 0x30ca0acc581132d 0x1a3c0ae41738546) (w 0x12e2c7804a82bb 0x620bdc4a30511 0x13c444b40198546 0x6ae2c7842e8343)) (q (w 0x10a03cc2a300f1 0x103450c40438c0e 0x1de1778076838f 0xd2028c57500a1) (w 0xa8c0c0403582f2 0x14fc1068b6c8303 0x17b433585f30872 0x9dc30184bd04f6))) (q (q (w 0x18d206fc2ef01be 0x179421883c10a72 0x1784258866308d6 0x75634985f71426) (w 0x2efa0eec5730821 0xccc62341f98546 0x68623081a083fb 0xd203cc57500f1)) (q (w 0xf5c2b140358546 0x85e2bd885e840f 0x13632384a70099 0x86e3b186d90069) (w 0x88e1e787730b75 0x92e3988a990e4d 0xe7212dc76d0aad 0x2b9a130c11d077e)))) (q (q (q (w 0x16f422442818c22 0x1c02142c52b0b0a 0x1ee2144c1a30af6 0xac414542a1817e) (w 0xa2e39e87391396 0x1fb2157c7530fc9 0xb4e2bf87eb0ae2 0xb6e3f485791095)) (q (w 0x1faa174c5790fdd 0xabe3a982af0afa 0xa72176ca570fdd 0x2a177c5e30be2) (w 0x23b442542f786e2 0xc3e4ff88568617 0x2f5c2f882570089 0x271218fc1b30622))) (q (q (w 0xac219433b8462 0xd0e0dc81f2867f 0xb460d9887105a1 0x163432980490ef9) (w 0x6cc30c8c1486af 0x14ac0c789e286b7 0xcee19d8b2a86bf 0x2a9a1b0c34b075d)) (q (w 0x1114472840f07aa 0xe0e024829886ff 0x2394220821f1105 0xb4409e437f86fe) (w 0x276c41142d18b1a 0x221c44f837e870b 0x29e07a80a686ff 0x2621c6c053039d)))))) (q (q (q (q (q (w 0x183457340898112 0x4419439788e2 0x17942f38bf68767 0x5460a88634876b) (w 0x180425584150861 0xf06064800a877f 0x9e21e2c509019d 0x7bc18c43cd830a)) (q (w 0xa8c3f7431983da 0x1ac400b8a52879f 0x14407187610dba 0x68c123857502f2) (w 0x180425e8b4c802f 0xa3c2e7825a80a3 0x11c40a840e393ce 0x48e09186e082a3))) (q (q (w 0x1d8c222873b124d 0xd0212dc35d110e 0xee41d7434188de 0x18042368523009a) (w 0x154044404d8962 0xff4064823f0016 0x10d409b82d9140a 0x1443a684691672)) (q (w 0x191c20a83bf0cce 0x148c1dc8601075e 0x147a028c46d0962 0x4de258808988da) (w 0x208a1dcc40d12f5 0x22402643d18d52 0xc6c194404d8962 0x3152044c2f305ea)))) (q (q (q (w 0x85c411431b846e 0x1e044a343d38fde 0xf5617c80ef112a 0x83e04e820f0101) (w 0x2a1f2c46f0861 0x11bc5be43e796ee 0xd141f243ed8996 0x1ff45e6881087cb)) (q (w 0x6f45eb43fd854e 0x8541fe87ee8807 0x11bc5a743fd8c46 0x19cc10f85ba881b) (w 0x10463ce839c881f 0x11bc03585950749 0x33c3fe4425868a 0x109e075849c819f))) (q (q (w 0x2502217c5ef00e9 0x6ec3fe44398b2a 0x10fe18687da8877 0x2e4c1a282f70741) (w 0xbde1af846f00d6 0xd7e21d83c507f9 0xf5c1d7842f0681 0x1ac21283bf0742)) (q (w 0xd061a2860108de 0x15bc1fe830f07a2 0xbf415643bf8c3e 0x15bc03582ad859e) (w 0xd7c1fe86e30366 0xcea1e2c61f077e 0xbdc1bb82e50622 0x87429583df14c6))))) (q (q (q (q (w 0xd7c1df83c51656 0x10f41fe861f0ade 0x3645a542e5909a 0xb9434b804c85ef) (w 0x1a5c09b8050809b 0x30fa026c2e5009a 0x219a028c1b30c32 0x307c43341378d2a)) (q (w 0x4de2cd804d026e 0x1a1a172c04d10cd 0x47408b831180ba 0xb921afcafd1336) (w 0xf5209bc137072e 0x40c47042e589ca 0x21c449089cc872f 0x24ca1dfc1b30b1a))) (q (q (w 0x1604199825f0ba6 0x18462743c582f2 0xff62ee844e87ab 0x26c2217c58b0ac5) (w 0x67c4df443b859a 0x10cc17b84308883 0x4298886c85ef 0x2fc59f8a0a8863)) (q (w 0x5dc19a892e8893 0x1ce114807282ef 0x3102114cb6b06f1 0x447e43358bae) (w 0xd0c2b644579086 0x442043438a56 0x124e2f7856c891f 0xff224bc7891021)))) (q (q (q (w 0x95c47843fd8bae 0x120c263449d853e 0x120e3048433086e 0x19c03086870f49) (w 0x1f3c18887a88943 0x47408b8b0b0942 0x7bc0f882428623 0x4ae165812a8943)) (q (w 0x129e2f385f3089d 0x12ae4048001100d 0x151a256c6111509 0xad417d44b18b0a) (w 0xc9c10181f3136a 0x80e18383150652 0x20a15aca2502a9 0x7b40dc871f0462))) (q (q (w 0x30841f180e885f7 0x245414c85ed1662 0x95c11f40e9860e 0x12d62c68bae862b) (w 0x6cc0f2847f18f9 0xf3450b40a7814e 0xf3655182510caa 0x7944788c0d0b31)) (q (w 0x2d8c1aa447f83c2 0x12f605e88d48973 0x1bba25fcac30a15 0x86e12386e90436) (w 0x171a261c4b30865 0x8b62b48563045a 0xcaa265c45b11c5 0x29f2267c3270b3a))))))) (q (q (q (q (q (q (w 0x17b414e44d38d1e 0x13c6305830718d2 0xca4280c9e5064d 0xc344e9450f8d06) (w 0x130e23684c28a53 0x10da273c4e716d5 0x36c589452f81b2 0x162c1b4839a8a63)) (q (w 0x2d8c19e88e286d3 0x112219ec5fd04ee 0x1084211439b859a 0x2fd2210c8d70eb2) (w 0x112623885fb0972 0x2d2a19fc02f067d 0x8ec51244b9868a 0x12e625c8b4e8477))) (q (q (w 0x38a299c4f51759 0x132a071c1a306ba 0xf8c22744cb8826 0x13b2227c6170ac6) (w 0xf32276c61706e6 0x14ac3ba43cd8c36 0x2a4057814c8a73 0x153e24281388a7f)) (q (w 0x12c22a8c02b16c9 0x121a258c5f90a56 0xd1c297455788ce 0x130e06a84c2868f) (w 0x15141d283f71301 0x75443443f78692 0x10d40118a1083ab 0x12cc2618b0b023a)))) (q (q (q (w 0x130e07b84548967 0x14be1d483ad098d 0xffa2a2c4d71561 0xf6c1b443d987b2) (w 0xda6217822d0752 0x1ea217c34b16d1 0x19fa03dc3ab096e 0x354560455b943a)) (q (w 0xdee1bd8aaa8abf 0x20a043c467010d 0x159e22582fb145e 0x63c2a188ad0a8d) (w 0x15f65e18a388af3 0x2b1a2bfc4d7140d 0x142a2ccc499080e 0x11022cfc4991122))) (q (q (w 0x176c318424d849a 0x32722d4c60d1636 0xb1c2a245ab83da 0x16ee2fc8b268b6b) (w 0x8ee526823b0e8d 0x11ce239858b0c69 0x247a2e1c3490a69 0x3f45d645c589ba)) (q (w 0xc7a2e9c60f08ce 0x3f408d45d58402 0x17cc14a84588bc7 0x140e1d4850288b3) (w 0x142a207c40f0ced 0x2d221f5c4db07d6 0x41414f44db86ea 0x79a082c61b04b2))))) (q (q (q (q (w 0x8743b48049093a 0x291224ec6190a56 0x364624460181b2 0x28f4294869a8c07) (w 0x18e424f843a8a53 0x18ae11885c68877 0x1ee00380d100f5 0xa601483c306a5)) (q (w 0x2d5422a839315bd 0x1402b839e81a3 0x2c5c4de85db0852 0x163423c84670c1a) (w 0xddc1ee8ab886a7 0x18641b88c5a8727 0x150c10889c886e3 0xacc491439f8326))) (q (q (w 0xacc05888b88567 0x22e2056c607015a 0xae415f89230152 0x14ac30c80ad0bea) (w 0x7ca056c60704a2 0x181c29581b9073e 0x2a414f42b3815a 0xae630c82b304a2)) (q (w 0x64c2a1821104fd 0x21140f942118c0e 0xacc2b282b90422 0x9442958619015a) (w 0x6f45158774815b 0x2c128852b0c32 0x316a056c13f015a 0x1de2108c61906ea)))) (q (q (q (w 0x1574128813f107a 0xd0a056c619015a 0xeb42e3427f908a 0x189c4ea42b38c9e) (w 0x43a15cc607142e 0x211415c410f81fe 0x6f42b682510806 0xafe056852b0c32)) (q (w 0x186445c88770571 0x189c16f827e8687 0x2a40058a6b05aa 0x186463682bf0686) (w 0x2a6056860704a2 0x2b635680bf02f5 0xe6a0bdc3610a81 0x21a43e28841080e))) (q (q (w 0xbb4433427f9066 0x5ee302817a857f 0xd840bd85ad0961 0x16720bdc5850a56) (w 0xa640f382ed84ae 0x163c053806b160e 0xe7e23783d48687 0x1121a1c1b30685)) (q (w 0x2b2a022c5e90c9a 0x269a1e1c87d043e 0x17dc22b43d5848e 0xba6174885e8807) (w 0x155a214c5f709ed 0x182448544578c1e 0x13d627a85d289ef 0x1d22a0c3031269)))))) (q (q (q (q (q (w 0xa8c00b40758bfe 0xf9630283e4802f 0x130a273c41909cd 0x1a3c27844c38836) (w 0x118e231857c89e3 0xfb215cc3030571 0xdcc22743ed8c12 0x155e080800a889f)) (q (w 0x2b22aec0ff15e9 0x91c01a40ad859a 0x15b615186ea806b 0x11221dfc60d077d) (w 0xccc210444981b6 0xbde30282f68843 0x5da071c57b01c5 0x18c1fb41778182))) (q (q (w 0xda6306836887ef 0x28404d82250129 0x2860d4800a8137 0xbf450b88f117fd) (w 0x2042028c1b300a2 0x1ff405381a9854a 0x16c0058ad50aa2 0x11d4160830f0e1a)) (q (w 0x1b8c61d856f00d6 0x6cc24e835a80b7 0x14ac3fe82a51022 0x16c61d856f07a2) (w 0x78c0d783d0844b 0x303402188f10c4e 0x30ec2b78225031a 0x6a43fe41af80b6)))) (q (q (q (w 0x1c3c1fb8b15129e 0x16c0d7806b08ea 0x420f843d1876 0x16e311861f0ade) (w 0x2820d4c7330fb5 0xea426440a184b2 0x32440c6869e835f 0x103a112c52b0c0e)) (q (w 0x317c3bb83a709be 0xd6e24f88a285fb 0xa6a1fbc5df0959 0x2a6c0e4440f942e) (w 0x127606b8b648393 0x237a056c2150159 0x12b630b852b0b0e 0x97a26fc0d704ed))) (q (q (w 0x73410d8013001e 0x91c0d180191312 0x2e3a007c1790a4e 0x2ac42f4013819a) (w 0x2ae40888570fde 0xff2066c61b101d 0x16045a941cd8452 0x56c0e0876a8437)) (q (w 0xeba101c0ff0406 0xfdc60c422987ae 0x2b54005425f81f6 0x8d43fe43f78ffa) (w 0x11341ee8c3c846b 0x2464291811b04c2 0x32c23b83fb00ce 0x6bc283406788e6))))) (q (q (q (q (w 0x11dc48c85230902 0x9862e78adc835f 0x24ba1eec3770459 0x12942344037806e) (w 0x23c40f143fb882a 0x2cb20f1c18d181a 0xb3c1ef81ab0ace 0x152c47b877d11e2)) (q (w 0x5742ef85f104ae 0x28a4597415d8366 0x18342c58a08859f 0x1206182863288d3) (w 0x141e30085f31485 0x13ac22485f30d5d 0x1294475444982c2 0x18242834523882a))) (q (q (w 0x14562ec85148a97 0x7822a8c5dd17f5 0x4045bc41c38386 0x16b6010800a8afb) (w 0x2b542be86a50015 0x80a2f4c4650ba7 0x3a41948a1b062a 0x17e445285bb0c5a)) (q (w 0x3a634783070c2a 0x18b419481d70405 0x1dac34783070c2a 0x173c4dd41d7922a) (w 0xab60d982ac8407 0xf0a18ac0d50239 0x12400545f789ae 0x17fe08d86a10e1a)))) (q (q (q (w 0x144a0e6c5dd0399 0xf1c0a645138bf2 0xea41d684c08c2b 0x804015819a8c5b) (w 0x28fc05981e703ca 0x112c10e40b38b2e 0xefe3378283077e 0x1dc41d385a51885)) (q (w 0x16240c480a6874f 0x2672053c589063e 0xe9a18fc1f3136a 0x8ec50d43a78dce) (w 0x18ce3db86268b4b 0x18ee12a80c716cd 0x18fe09f894f10f1 0x722320c63912a5))) (q (q (w 0x67e0cf89cb0dba 0x1ff20e4c6270ff9 0x64c13b4645981a 0xc2618482ff0c4e) (w 0x862323c49b106d 0xcea1a1c30f0686 0x29e0d98bd7014e 0xcee30481110a0d)) (q (w 0x2f02126c24f0499 0xc1c579424f84a2 0x8dc615800e8a0f 0x25642ad464982e6) (w 0x2ac14782f301ca 0x91c1e781a300f2 0x141c3fe885f1022 0x215c2b7858b0fde))))))))) (q (q (q (q (q (q (q (q (w 0x1e142ec85fd1066 0x24fc5da8af70c6a 0x208c0a9860b0d1e 0xf3c324885e80f3) (w 0x15bc2c588570fde 0x2ae31a80cb0f0a 0x8dc0fd85a109a1 0x68c00b800f0cea)) (q (w 0x18e412381730aea 0xd6415d400f8546 0x176c5b783691082 0x5842c584691066) (w 0x21340e2800f10be 0x2ac34a88690d32 0x472007c52d1022 0x88200bc1610166))) (q (q (w 0x22340b887db01f2 0x1e2c358889f04da 0x91c16689570f2a 0x17fc2af40b39022) (w 0x2e405987c50d42 0x84c00b82c31136 0x14b400787ef0b2e 0x21a434c884d04ba)) (q (w 0x1e443580ab0d2a 0x3e411881102a6 0x39441984990afd 0xb0c44d80b901aa) (w 0x3140798126802f 0x26a43ed8b730016 0x5c3f783cf0346 0x9a200bc2470d42)))) (q (q (q (w 0x45c44d80b9079e 0x1842e140b3848e 0x2dcc05980f30016 0x1e5417c86b10fb6) (w 0x1f1416689571142 0x217c42084d7002e 0x164459485e50bce 0x3c42b8af709d6)) (q (w 0x1a6434a884d10d2 0x208c40881530156 0x1a1a007c07910d6 0x23bc065401796e6) (w 0xb0c4208b1106b6 0x17f406380f704aa 0xce44ba80708157 0x1eb40d1885708a2))) (q (q (w 0x1a6403387ef0196 0x101c4268b9d0bd6 0x23fc272835b0946 0x15f458588410172) (w 0x11a442f80ab0016 0x3943fe8ad50bfa 0x3112055c63905f2 0xcac1938a290b3a)) (q (w 0x17ac34c80cb0c5e 0x210405c857f109a 0x2c251857d1616 0x17f45bf863b1066) (w 0x2ac3e240b395aa 0x2ae3fe82c705c2 0x2c3e280d31615 0x2044055863b0166))))) (q (q (q (q (w 0x2ae07287fd15aa 0xb8c34a89f714f5 0x2ac3ed40b395ce 0x1645b9811b0157) (w 0x2cc434807910d6 0x208c0a9800f0ffa 0x45c00b80aa8197 0x2b54065800b018e)) (q (w 0x2cc434807910d6 0x208c0a9800f0ffa 0x21041ad884c801f 0x7042c5846305d6) (w 0x1f6c1798303059a 0x120414e829f0f8a 0x52c0058259018a 0x1e443581171136))) (q (q (w 0x2ddc14088690c22 0x2ae0a9800f1046 0x233c61682f300e1 0x5e42ef826f02b6) (w 0x1fbc09484730f5a 0x2e742f5869900ce 0x101c251884d0672 0x2e44cd883315d2)) (q (w 0x1843e2811d059a 0x210400584e50d42 0x3ec08180f50fb6 0x184414180ab01ca) (w 0x21a431c8bcf10ae 0x2ddc03c886b0502 0x19e0a9800f1046 0x23e403ccaff1621)))) (q (q (q (w 0x1ff42fe825115aa 0x3c5e78b7700ce 0x21aa007c1531046 0x1382033c7c512ae) (w 0x135c2cc40ab89f6 0x87c01c897c8167 0x3044cc82cb0592 0x15145ee8ae5017a)) (q (w 0x135c05989b30c72 0xeca059c499080e 0x246c43340bd809a 0x25cc58640cb801e) (w 0x16c41988ff1816 0x11d456a85d31082 0x219c41180cb0ffa 0x188c4334127801e))) (q (q (w 0x274c3d64129801e 0x2b94435816d0602 0x1f6c3fa84d90e66 0x2f443484990506) (w 0x109c2214153880e 0xfbc037848906ca 0x1b0c443874b0282 0x1c9c46b84d50066)) (q (w 0x2b1c0e3800b0e62 0x21ec05c80d71812 0x5bc162811f025a 0x1f1434d87ad008a) (w 0x59451e82ff0a52 0x15c416a825302a6 0x251442b830f0096 0xa9c3f78213162a)))))) (q (q (q (q (q (w 0x32c3fe88230252 0x49c4268499083e 0x15bc20380bd10d2 0x3c43388410c3e) (w 0x12e1538622808b 0x1144198c0b0fde 0x1ff4411800f10ce 0x17a441140458196)) (q (w 0x11602280cb0ffa 0x1d42037cc7903c5 0x2c12c8ba50836 0x11942be8c510296) (w 0x25a43b340cb8206 0x5b4059883308de 0x2ba43e2823b0f5a 0x21a4426866f0d36))) (q (q (w 0x219c0658841017a 0x5ac5768832823f 0x1a8408e87c51336 0x3b410a412980c2) (w 0x142c31187ad07d2 0x2b943e2874902da 0x220424c8b41110e 0x4a42378833080e)) (q (w 0x39407f80f50016 0x210405e84d910d2 0x6f417440ed8196 0x1f140f5800b0362) (w 0x136430f8407135a 0xf9a094c0cb1082 0x4a4419846f073e 0x3b448a8bb904b2)))) (q (q (q (w 0x3c433811f10d6 0x213402288111046 0x1fbc15c86c081db 0x232c3138c89064e) (w 0x17a442080bd0d36 0xc3a08fc93710ce 0x1462b7821900a2 0x3d4005813f0c3e)) (q (w 0x3b43fe811f01fe 0x2044411800f10ce 0x266c08b40ed808a 0x4b62378b770253) (w 0x964062831700cd 0x27d42bc406781f6 0x1e4c033800b0ede 0x41c05c8c091272))) (q (q (w 0x213418282ef0792 0x47c3fe80bd10d2 0x20cc30f83430ade 0x3ec0658841025a) (w 0xc4c14e406790ce 0x1f1430c81bd03d6 0x187c03380ad05d2 0x1ff4434812d1066)) (q (w 0x210408f8299017a 0xc1443380cb01f6 0x3c07687db1022 0x2532033c0451046) (w 0x16c419812d1862 0x19c64c80cb1082 0x219c41180451022 0x16c41c4045801e))))) (q (q (q (q (w 0x1bc35d40ad908e 0x3160c884de80df 0x32e24c849f0f79 0x3b65a0816b15d5) (w 0x16ca083c68f0b8d 0x17e425885430696 0x47e0cb85850a56 0x4b60de8383163d)) (q (w 0xeba0a0c35705a1 0xacc325828502f6 0x14ac2fc860d13f6 0x2a408f81ef03da) (w 0x54e2d98bda823f 0x8740a083bf0acd 0x14ac2fc81b30a26 0x2bbc2b3415b8b0a))) (q (q (w 0x5ce23388f682cb 0x2c7c4c3811f0015 0x14ac0838a2f0752 0x16ec34786950b0a) (w 0x4b60968376823f 0x6e42e08231142a 0x13ac22d8161023e 0x16140ae80a6823f)) (q (w 0x16142fc817282bb 0x1c5e7852482e7 0xacc2fa8173083a 0xea41d6815303de) (w 0x2a43068845020e 0x2c6c0ae811f0d1e 0x16142dd86950a56 0x141ee41738bf2)))) (q (q (q (w 0x25fc10681970752 0x17e430686b30962 0x4520bdc5850a56 0x7b45178569052a) (w 0xd3c016802302a6 0x2c6c05485f90c1a 0x1a3c34a85850a56 0x171a016c15d0b76)) (q (w 0x14944a783a905f6 0x2a45e7817b005a 0x2c6c0ae811f0d1e 0x16142dd86950a56) (w 0x1162016c1730bf2 0x5942b4822d07c6 0x1a3c0ae8173005a 0x183458d84eb0b76))) (q (q (w 0xb640885850a56 0x170461a84c10569 0x47e01483a9075a 0x47c315812d0459) (w 0x1a542c2852b0c1a 0x47e2dd868f0d32 0x258c1bb862d02a9 0x15942b18a25037a)) (q (w 0x1bfc3df811f146e 0x20cc0bd883b0052 0x22d41be8ae308ce 0x1614295860d0c3a) (w 0x1a5427580a90ffa 0x1a3c34c88530c72 0xb440885bb115e 0x29c1b880a08053))))))) (q (q (q (q (q (q (w 0x1614408802902b6 0x12d2014c5f90a56 0xf7c1c88ac90baa 0x18343be85650356) (w 0x18aa016c1b30b1a 0xb41ef88d30cf6 0x176c19a877d0aca 0x6cc2c6860d08d2)) (q (w 0x112c33d8634805b 0x2c1c1ef83570c56 0x177c19a877d0aca 0x6cc2c6860d0bb6) (w 0x1df422581408143 0x19ec14d80a78be2 0x23dc0d9860d10b6 0xa62054c58d027a))) (q (q (w 0x6cc306829b014e 0xab2053c58d11ee 0x17c4583811f8222 0x2a41188a2f0efa) (w 0x284053858d11ee 0x47c47b40a7805a 0x20c016858d0142 0xb62c681b3014e)) (q (w 0x2042041c68f14c1 0x287c3fe402d805a 0x104c1e08aac8143 0x2f1406c84ca814f) (w 0x17ec01484db014e 0x29e209847102c2 0x136a054ca471559 0x13843e641098212)))) (q (q (q (w 0x133426b84d9102e 0x29341028242823f 0x285c2ef8742825b 0x1a64102862f025a) (w 0x17ec4c1412d8c1a 0x177c37c413d88d6 0x11dc34c89070bba 0x174096414185d6)) (q (w 0x2c2c08e80f50016 0x1f1405c86cb16ae 0x2104203872f006e 0xe1419984770282) (w 0x1ff40bc8c3b1046 0x1fbc04f886910ae 0x274409e8833178e 0x27e408802d0052))) (q (q (w 0xb1c1718ab310d1 0x1d543d1811c825b 0x944087807901ae 0x126421041418bfa) (w 0x444088690e6a 0x1fbc1c288570282 0x208c072898d02e2 0x40c42084d908d2)) (q (w 0x82407d87db109a 0x944087807901ae 0x4da03cc60d0bfa 0x4de000883302c2) (w 0x2c3008b090c05 0x1d9c07280f5023a 0x75c4358ae90f8a 0x13642fd84711336))))) (q (q (q (q (w 0x25520a0c4810fb6 0x21ac3e2868f060e 0x20cc20380b30e5e 0x1143f788570282) (w 0x55c43e40b3909a 0x108439a879b1102 0x21d20a0c4d90932 0x258c3b3811d01ea)) (q (w 0x21ac0a088330f46 0x1f143d6823b0d1e 0x1f6c059816b02da 0x1142408bf90b02) (w 0x1e43fe8179109a 0x4dc43487ef10ae 0xb4408809f021e 0x11c41af40b38052))) (q (q (w 0x21ac27087da821f 0x50626684d709b2 0x17cc2ef80d50151 0x5bc08787ac82a7) (w 0x1f14574843b0fb6 0x1e8c283886b02a6 0x21a420f81610282 0xbf2087c5ed026e)) (q (w 0x21ac16483c30dce 0x168c2d0868f0cae 0x241429b823b0b92 0x2aa404b87930f5a) (w 0x1e6c3968939010a 0x10844dd87c50e2a 0x5042c083330e5e 0x12642038179008a)))) (q (q (q (w 0x2cc2f6810f1066 0x215c2a6813710d2 0x1e43fe87ef109a 0xa40168811013e) (w 0x126410189048167 0x1bc449c86ef012e 0x204408180a6821f 0x130a053c0b31082)) (q (w 0x13c005838906b2 0x52c08d855d0e2a 0x2d6c43484990842 0x20cc19984670206) (w 0x21040228581014e 0x5e4426860d0166 0x204404f80790ffa 0xb43f7802910ae))) (q (q (w 0xb634785a48053 0xde1e285cf006d 0x10ea03cc42102c5 0x9844d5409f82de) (w 0x11f413780970de2 0x128c0bc82cd017e 0x16040bc8036814f 0x1a643ff40378666)) (q (w 0x460488688167 0x4ac0cf86e0826f 0x26ec08782490e62 0x54e123858102f2) (w 0x2ca0abc37d0089 0x136c00540b388be 0xadc462415b9292 0x244412088f10126)))))) (q (q (q (q (q (w 0x281c07287f5147a 0x12640da87c5017e 0x504419835305ae 0x1ff458d8a5b0b7a) (w 0x176c2fd85f90ffe 0x20c3478c070bb2 0x20e014858d0506 0x1634306895b1065)) (q (w 0x21a404188408127 0xc42040838852 0xa4007808310d6 0xb74049842910d2) (w 0x2b242b085aa8107 0x16a4347822d145e 0x13ac31a84570c1a 0x176c23385dd089e))) (q (q (w 0x21e041858d010e 0x20c04380b31099 0x39c06084408107 0xa34529812b0492) (w 0x91c4e586b1132a 0x155c22a408782f2 0x1c741c383590986 0x1eb417c8053010e)) (q (w 0x13bc1f483f910d6 0x12dc03d8b3715e2 0x1f143ed84a9075e 0x1a643068333014e) (w 0xa450f87fd0342 0x49c48185dd09da 0x1fbc01484eb10ae 0x1a242b7884d1876)))) (q (q (q (w 0x108203dc4670106 0x1b541638155091a 0x1b410d856d003a 0xdf44dc8b25046e) (w 0x13c01b80b902f2 0x19a40ba83ae803b 0x7440a7886b09d2 0x4343ed806d015e)) (q (w 0x2c2c08e801d1176 0xdc13f80b916ae 0x18bc42087ef13b6 0xa4141860d048e) (w 0x30ec34c841f0ca2 0x3c1be852d0106 0x24e5cf87fc803b 0x1a6403d860d003a))) (q (q (w 0x764268477109a 0x7442b8477028d 0x2ef200ec84d0d32 0x20cc42687a30bf6) (w 0x36c2a5811c80f7 0x7403d40a78892 0x60c434401d8c1a 0xa4200ec60d003a)) (q (w 0x2a059c28d049a 0x155c22940e79606 0x2cec064815a824f 0x114a064c413156a) (w 0x54a093c12701ee 0x91c01b801b097a 0x294a095c499080e 0xa3407286b1141a))))) (q (q (q (q (w 0x1fbc0a0c2471396 0x223417c87a110ae 0x52408b414788ce 0x2dec07e815f05e2) (w 0x8cc0a387db03da 0x113c083862b1592 0x16a43fe85db0bba 0x183431a84570c62)) (q (w 0x20c0148b5b003a 0x41e337846709d6 0x2d1c005803b02bd 0x3f40a585e30d4a) (w 0x91c52987ee828f 0x52643e87a10d62 0x4240a7c03f0925 0x1ff4352800b06ea))) (q (q (w 0x49c05c84cd0292 0x3f42f1814b022e 0x1834179862b0fb6 0xa433784670106) (w 0x51c16787ac8293 0x1c5c3fe83f10bfa 0x13d424c8333006e 0x45c05c85e3009e)) (q (w 0x1fbc007846701fa 0x104c084899a806f 0x49c26680371066 0x1f6c07e814b022e) (w 0x119c27580830292 0xde083856f003a 0x1f6c084c0fd152d 0xde233803706e6)))) (q (q (q (w 0x1f9c38281410ff9 0x127c24c80c90f7a 0x119c2758083091a 0xdc44687a105f2) (w 0x20aa064c029003a 0x50623384491792 0xa343e280e50ecd 0x5043fe82471142)) (q (w 0x272c17c84670106 0x7426e888d0f42 0x1ff20a4c0370052 0x20cc199808714ea) (w 0x3c3f782c70292 0x1d6444780c90cae 0xbe43d0879b11ae 0xa40418037111a))) (q (q (w 0x41c2b78639003a 0xde23384eb10ae 0x21e24687050195 0xb84352801f1619) (w 0x136a064c94b01a6 0x46c0058375029e 0x51c19141078d4a 0x41c27c862b1592)) (q (w 0x183427a814b024e 0x5ac4cc410788ce 0x41a093c4dd05f2 0x1f1409387db01fa) (w 0x1ff40a080870192 0x19bc31c8037079e 0x13ac0418029003a 0x27f43d6403788ce)))))))) (q (q (q (q (q (q (w 0x10841638715010a 0x1264199810f04ce 0x1fbc42b883302f2 0x91c1e7868f001e) (w 0x2e7c31a87fd0ade 0x21ac34784d3010f 0xa400e860d006e 0x21a423384eb0106)) (q (w 0x2b9c434403796b6 0x21a2083c7a30c1a 0x41e01b8107091e 0x4aa087c0371081) (w 0x300c4ef412b879e 0x1eb44fe812b0ffa 0x1a3c3968719010a 0xe14199886b0846))) (q (q (w 0x215c24c8003080e 0x20c01487a30fde 0x41c0878479003a 0x21ac00187a2810b) (w 0x43c04285bb0d1e 0x3c083801d0052 0x21ac3478086810b 0x183420f88410006)) (q (w 0xdc00e80830052 0x20ca043c00f09d6 0x21c306868f176a 0x1b92087c107010a) (w 0x180c1bf848d0e92 0x4741f8806d001a 0x3543d680e501f2 0x1f6c3e2835f0ece)))) (q (q (q (w 0xf3c0bc82e50c82 0x135c05387fd048e 0x210442b88330fde 0xdf4043810f10d6) (w 0x41c04284eb001e 0x20c014854d006e 0x2d9c3fe401d803a 0x2bf43218c6e8053)) (q (w 0x29e41638be0806f 0x17cc58840838932 0xcfc5fd4085955a 0x1eb2043ca8f01c2) (w 0x19f40e640a7869a 0x13bc070c5d907fa 0x18bc2fc859a820f 0x12e2087c01d0c6a))) (q (q (w 0x22142438535000a 0x11e400e88e30bca 0x4ae5c983450b22 0x50600089ed10d1) (w 0x1ff20a4c60f1441 0x11dc087414f85c2 0x24420a9c60b0d32 0x556186868f0a02)) (q (w 0x56e0c982df04f1 0x57626684050ad5 0x1ff20b0c68f13f9 0x2dfc3fe415182a2) (w 0x59639487fc82c7 0xbda084c3670211 0x1ff20b9c46f068a 0x29943fe40d381a6))))) (q (q (q (q (w 0x5e612a87fc82eb 0x1544318853d1621 0x17cc2f28433010e 0x1ff2043c5fb086a) (w 0x9f43fe417b830a 0x61613d87fc8307 0x1ff20c8c2d50ff9 0x36c3fe419785be)) (q (w 0x67e13b87fc81b7 0x1ff2063c0c70ff9 0x17f43fe40d781ae 0x6ae30487fc8343) (w 0x1ff20dcc6070ff9 0x9443fe418b8316 0x71e13887fc837b 0x1ff20e8c2530ff9))) (q (q (w 0x64c3fe418d831a 0x6560ca87fc8327 0x1ff20cdc25d0335 0x252c3fe41eb84ea) (w 0x80e4a287fc83f7 0x1ff2102c98d0ff9 0x7c3fe4209926e 0x83652c87fc803f)) (q (w 0x1ff2109c7990ff9 0x28b43fe42199056 0x87652187fc8437 0x1ff210fc83f0ff9) (w 0x20043fe422193be 0x8ce12e82f0845b 0x1ff2124ca3b0ff9 0x1e3c3fe424d94be)))) (q (q (q (w 0x94e3aa87fc84a3 0x1ff212ac9230ff9 0x22ac3fe426192e6 0x9a651187fc84cf) (w 0x1ff2137c9e10ff9 0x2b543fe427194e2 0x9de5c587fc84eb 0x1ff213ccb450ff9)) (q (w 0x2a843fe427b9766 0x9fe15e87fc84fb 0x1ff2140cb8d0ff9 0x22743fe42839802) (w 0xa3e5e087fc850b 0x1ff2148cba70ff9 0x244c3fe429597a2 0xa7628287fc8537))) (q (q (w 0x1ff2151c6a50ff9 0x1c2c3fe42ad8c86 0xad660387fc8567 0x1ff215bc25d0aa5) (w 0x2c8c3fe42bd9816 0xb3e43b87fc8597 0x1ff209fc13f0ff9 0x19543fe42d18e0a)) (q (w 0xb7663887fc85ab 0x1ff216fcca10ff9 0x31643fe42e1991e 0xbbe56b87fc85c7) (w 0x1ff203bc0770ff9 0x9cc3fe40df81be 0x10e02187fc84e7 0x1ff2178c8dd0ff9)))))) (q (q (q (q (q (w 0xed43fe42f78a62 0xbf61f687fc85f7 0x1ff2182c47f0ff9 0x120c3fe430f879a) (w 0xcd622b87fc862f 0x1ff219cc33d0ff9 0x13dc3fe433d9622 0xae615c87fc867f)) (q (w 0x1ff2112c2250ff9 0x148c3fe434393a2 0xd3624e87fc8697 0x1ff20f1c1e30ff9) (w 0x15443fe434f8a2a 0xd5e26f87fc86a7 0x1ff21acc9f30ff9 0x18fc3fe435b8a96))) (q (q (w 0x93e12787fc86cb 0x1ff21b3c87b0ff9 0x1bc3fe43698bd2 0x14602887fc80df) (w 0x1ff21b9c6330ff9 0x3143fe43098612 0xcee19d87fc818b 0x1ff21bac63b0ff9)) (q (w 0x51c3fe412d825a 0x32606487fc828f 0x1ff201bc0370ff9 0x2143fe40838106) (w 0x56e0ad87fc810b 0x1ff20b9c25d02e5 0x1943794087810e 0xdfe34c891884bb)))) (q (q (q (w 0xe0e421843110dd 0x2c2a1c2c2470d99 0x9fc14842b7856e 0xca418d8114870f) (w 0x60617a81808637 0xa7c02381d90381 0x121409a41c18236 0xbd623684b283b3)) (q (w 0xe262aa875b0cb1 0x45a1cfc95d0cad 0x9d45b98017050a 0xa160008868802f) (w 0x60e2eb85e70305 0x21bc3e3816b0259 0x6e417882dd04aa 0xae41b2412d837a))) (q (q (w 0x86c18742b98c36 0x186c16a81bd0216 0x5ae0b58bf08217 0xea41d684c90a3d) (w 0xb560c180928437 0x1b2187c8d71669 0xb5412980210b22 0x18d40d0811d1616)) (q (w 0xb2049c0930bce 0x60c2ad402d8c22 0x5e40c24365869e 0xefe06a840c876b) (w 0xe741b5899b17cd 0xd145c9888508de 0xe941ce85870226 0x2214209846f068a))))) (q (q (q (q (w 0xeec26341139726 0xf062c8886686d7 0x44c1f9836b02e6 0xef42d943c5882a) (w 0x181421c88db0312 0x62608985ef068a 0x221423783150789 0x2f9a0c4c1891726)) (q (w 0xf165c9842d110a 0x15bc10ac2150c41 0x5ce0c483c502e6 0x236c1d083bd0451) (w 0x11bc1a286050b2a 0x2e4c44284150bde 0x1d411441898226 0x210203ac5ef0742))) (q (q (w 0x16442098867009a 0x11bc1a2817300ea 0x2e4c20a8113110a 0xb741b540758312) (w 0x4ac4338841009a 0x62403a827701b6 0x1054209811307e6 0xfcc20840758be6)) (q (w 0xf941a283fb095e 0xd1c5c9800b00b2 0x44e302846f00ea 0x852095c5871705) (w 0x25641ff417385d2 0x14bc1dd81898092 0x16541a084250742 0x164095821302e6)))) (q (q (w 0xd1c5c9800b0226 0xefc1f2860508de 0x622095c34500ea 0x2e4c005811307ae) (w 0xeec302846f068e 0xe82089c07507ca 0x4ac02c81130782 0x11bc1a38b930016)) (q (w 0x44e1a280750c0a 0x4ac08983c10749 0xd145c9800b00b2 0x1d42378605068e) (w 0xb2c0db840e80b3 0x1640a24075837a 0x11385a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,38388006895679902000422967),(7,2039880),(8,761165517469425716),(9,9003002018649833971859),(10,15099961385),(11,118760745984052),(12,89767428043307229095829545),(13,215426352508435134311181918215),(14,2040039),(15,103363288014900),(20,1121499673254854708),(22,1148554806459433117),(24,76775866388575340004229286),(26,886454532439467932373360123908),(27,972864940619735092),(30,999917878961578119),(33,70126147101307335890772020),(34,72),(35,14496882823),(37,8120623145),(38,139102516093015),(40,1026921328475447348),(44,15369674953),(45,123703179010133),(51,1835080),(55,1044961019913642036),(56,571695147521385064611347100862937682837521),(57,17181302951),(58,609136019573621937738628522036),(59,9335043386134324478004),(60,2109620691987628898824558970740772),(61,136905707225172),(64,62871669684270893469147278),(65,1032479775533247790653549084724),(66,4949472509238775189826153401581620),(67,75263749811297727104057396),(68,28319895082045873903422009197874818581939886374918),(71,314467903544966805623409025044),(72,16980090932),(73,77380439906754862959951924),(75,3481957),(77,62871743390167550533894278),(79,38388006895683748143276049),(80,136904298913844),(81,11342594185),(82,38386604889070060102369311),(83,109960827248721),(84,73752887684684622807498900),(85,1148555360644817055),(86,9371959417022582866041),(89,767541564773422855616647577604),(90,116010960257179),(93,1906761925468508367274303178326035),(94,16979533911),(97,4021840609816753848364),(98,103365703934004),(99,10000425012),(100,118761685491764),(101,954848891298914397),(102,1112515566226948150),(103,123159597883444),(104,609136927743874817037295599753),(105,10537312308),(107,10000310324),(109,14295408692),(110,2474681780119004701627357191184404),(111,139102516387892),(112,5192928282312841019316481390469320),(113,255041944922841821394422276118),(115,972895726811095172),(116,140204444524727),(118,2535541389237231520466240014622742),(120,74961665921338912623739028),(130,118209782268051),(131,5192928282312841019318130657910984),(132,972895730905194655),(133,1098996518860693556),(135,9445854497300933050536),(137,1035945023558852713),(143,75567051024171495647273014),(144,135802303709236),(145,14610028496152160346139),(146,2535603289261842429467073706270749),(147,38387896215218206508572701),(148,118761551216774),(150,5030604613557423993405212660760607),(151,711654512695975969),(155,1531277205459083284),(158,136904298897591),(159,125906363392052),(160,1531271707766267924),(163,65894427130815518721957940),(164,9187491979034535583942),(165,14496743557),(167,12684861492),(168,1153058408100069428),(169,1148554809278267560),(170,1148555910400827551),(171,201),(172,107598198429891477224464425),(173,1099004215106576436),(174,67405399406414429015375892),(176,140204444188817),(177,118761551527988),(178,140754602303540),(181,12987079838376688607261),(186,1121500773102043188),(187,210474592351293612112073793541),(188,12013690932),(189,95119098552372),(192,6287861432944607357505312550699014),(193,135800693096500),(194,1098981675118002228),(197,92919806599220),(198,125905424130100),(200,12685107252),(201,125905692565556),(202,125905155432500),(203,12684992564),(205,1026915284114505781),(207,103365100077108),(208,16712114228),(212,5829743153170210267191),(213,16443416628),(214,792729753027379335),(215,42540448221153679191310897797829738652),(220,16443547700),(221,12214804533),(222,12282388532),(223,609136625549358428175966994566),(224,609136927743874799442962268310),(225,569507430690105025281710424198),(227,103915862663220),(228,12685000756),(229,103669226170917107970375688),(230,609140554521360683072675758280),(232,12550823988),(233,77077544414117043620905126),(234,136904298897532),(235,1148554810553196722),(236,995397782834741403),(238,13208364209366677250121),(241,1044961018974093364),(245,134702859329588),(250,1121531562515169449),(251,110510986133639),(252,11437445230550093045801),(253,118757793005620),(254,31133566511758590756855849),(257,1044930232648269876),(258,1121496923536261172),(259,74357719601440902302277839),(260,140200014692404),(261,125355601207437),(262,140200014766132),(263,62871669742819887648219278),(264,8560329705974398378119),(267,126450884223017),(268,118211795779636),(269,77380550627778094438146204),(270,1098997068280668212),(271,1031422181135917108),(272,140750240227380),(273,274853519318478454370626551814),(274,574474002144062851230515363892),(278,124805576818740),(281,1135011021691519029),(282,140748159852596),(285,140749770563729),(287,12483698833),(292,8117540287058696765492),(293,844306542664283893086447656998),(294,7896012694752540540980),(295,117110270623796),(296,1031417233333706804),(297,73752887513523093794529332),(298,1098981675453546548),(301,8377244288122392044371283758735433),(302,114360551874700),(303,1153058408905498783),(304,7969952817075350298676),(307,7969952822025367101492),(308,1148541612856606772),(311,1121500773101920308),(312,68916889132195394620653620),(313,9002857880369061068852),(314,118760745771060),(316,1031427680103465012),(317,1121499673254731828),(318,9002898420460879396916),(319,1153024869102944308),(320,118207835955252),(321,140754200223796),(322,8322211925),(324,255041945254959779763485745174),(325,849258302821425414186044153894),(327,117109935079476),(328,120956816408628),(330,1031424931324395572),(331,8120770601),(332,104465886920854),(333,120960709206068),(334,125905423982644),(336,6715317451105015078933),(337,118761685409844),(342,118756987674676),(343,1026930677478531177),(344,3481959),(345,7969952816525661593652),(346,140204444549172),(347,972894078214660149),(348,125908511285300),(349,314474552673922235021151223861),(350,117111478624308),(351,136352864993385),(352,123708548391060),(353,136902687924372),(359,1107986125392363572),(360,1026941672595103796),(361,1035953269896061033),(362,9445854480804768546868),(363,140754602500253),(365,8486511172590022500448),(366,125906028044340),(367,1013420428419637300),(368,140202833420340),(369,140754602500148),(370,572004985190408223),(373,16712007905),(374,860288146155643045),(375,139103321620532),(376,1148543811342991412),(378,1099002018432000148),(379,117110606282804),(381,9113718510239037587508),(382,959377234703384628),(383,12819202207),(384,17114325164),(386,614087780099635286618829553716),(388,1031429328699818036),(389,8486529217774857560160),(391,15385039471619370197012),(392,972858888204566544),(393,100617327526020),(394,118761551274120),(395,5111721882547674288205324428148788),(396,1144019320927789214),(397,6004227125410519681696056610201638),(399,631423173033954123608812273836),(408,107599010100150317097787465),(410,136904768675892),(412,5050896936657426440802229793488948),(413,959349742952816692),(414,73752887513523093794488372),(415,117110606028852),(417,136904298651700),(421,123709756710964),(422,118758598287412),(423,137999716352052),(425,116009483796532),(427,103365099954228),(428,9002835359620735737908),(429,972894626695389236),(431,118761551290513),(432,1031444175731146949),(433,77380440032886435764535392),(434,633902376145634576275153748020),(435,5030592243528567731141636172972084),(436,14430052404),(440,8560329705973458854023),(441,77681158607042338127675444),(442,136901815328820),(445,38219787826193520468763713548881821830),(447,136904298971344),(449,76775940094459898951041109),(450,93090424327065744735379485),(451,9445723861021942251572),(452,20771378191899166632398626289141383188),(454,732891938021731965830582026257),(457,631424986976031819071848169606),(458,31133566520768538924982345),(459,1040449725517078711),(461,37782068178775651660480541),(463,1400688211776995388),(467,7707625164623737894349496530616364),(473,16980279383),(474,1098981673104728116),(475,92918531563652),(476,26297199087456973920190468),(481,1720444885033271343),(484,74961665921338910543364244),(487,92362802389045),(488,126457259958377),(489,126457260343401),(490,314473645684224953690861387807),(492,1008928926104912016),(496,15200585535083281694788),(501,12987079838376689000521),(507,972888030229610548),(512,123159329702032),(513,139104664338552),(516,9408965514403348095145),(519,1107986125593870502),(528,126034354072506568654004260),(531,1787976884513071108),(533,102762089250996398223433765),(535,8449622214436684669076),(537,990910679573102740),(543,17114325022),(576,136901480038559),(584,1783494178157273166),(587,100063679152181),(592,102816216842384),(595,999917878962077875),(597,1139528367697477686),(598,1040457422434017446),(607,29319919527918515213860884),(610,1135030266232471708),(615,140750106345637),(625,38387232159450403762200638),(627,9076811514592278274183),(632,1148554809076801686),(639,12102005421855090458692),(641,1144037465621373086),(647,1153061709185532094),(658,5111771404985539376773186914418820),(663,1135030266232430748),(665,9076784491345179041942),(668,8560329707622524969126),(671,846763051743076492),(672,100617059377302),(674,38388006895682650913603616),(679,995397782834733202),(684,108202919607636518030991401),(685,77380661420849018577420432),(686,118761685704839),(702,14430052487),(718,105015844151461),(719,37783433305411993446514748),(723,11437373169657520111635),(726,90719508308102),(730,57126431012789236640964640),(738,314474552489432272435614580767),(742,15385147574503101579341),(753,118761685508232),(763,14093884498192760496175),(778,8154384221867863130260),(798,7969957318476894027909),(802,125906632122420),(803,9298113844446847803421),(828,74357424264358147099336872),(833,1153061708313116862),(835,87421308944516),(838,140204444647649),(849,218254266122244),(853,15385147558010427047996),(856,3547445),(859,123709353525384),(860,2031720),(863,3416349),(867,17248821368),(871,136905573253216),(872,1153058409174204585),(876,3481897),(878,3547433),(879,1535794549719973938),(881,125357748330601),(882,12987079838376689066064),(886,38386973855493776128655380),(900,15302459513),(904,1049457471775875220),(907,257520848090887012944982867976),(908,3481929),(911,1040435979809554582),(912,5801001898111737049873366395265028),(914,1896082519909613618),(917,3449173),(928,123709689569425),(929,1040435979809603759),(930,8121016393),(935,3514721),(943,118761685704852),(945,3383655),(947,118761551274134),(949,140200014921894),(957,1049447026616762533),(984,117661166788679),(1001,136904768676053),(1018,100066162040855),(1034,9297978721614351212598),(1043,77077839584549018143350918),(1047,8412670170691841892436),(1081,12618036868861838114889),(1086,1720444885033271358),(1087,14093884498192558907423),(1088,1540282755446382614),(1091,3383639),(1093,3383607),(1094,14093884498192760234015),(1095,3416445),(1097,37783433354953239219109968),(1100,1531274456680013844),(1103,3383679),(1106,1153058410315161769),(1107,10671546500),(1113,119305065365576),(1123,2892119),(1124,38387896273767753061204000),(1126,1860053722890649650),(1128,31133566489237843035340822),(1131,3416405),(1132,140748831056029),(1139,240188780772708476631948460052),(1144,12483698857),(1146,15436677241),(1151,9999908916),(1153,136905574064343),(1159,31133566511758590756855830),(1165,8120623157),(1170,8560262140434176327816),(1171,13208332683068834390054),(1172,3416373),(1182,116010759012502),(1183,140204444647640),(1188,14429642884),(1190,100615448477828),(1191,12282159236),(1197,136905708339413),(1199,37783433305411991298629661),(1200,12617900199),(1202,1026918033095172228),(1203,118757793005701),(1205,7859218307238809895077),(1208,118757323317383),(1210,3449143),(1223,12618144956902162448454),(1229,14295408774),(1232,3514711),(1239,1540282755446382662),(1244,140749300818077),(1249,8412616117598292582454),(1253,3547447),(1255,1040433780048076967),(1259,17249017982),(1260,140749300924575),(1265,8560320698775009263749),(1272,6715317457704702353462),(1282,16980091054),(1287,12544348966810663755796),(1291,12819292332),(1304,38387490413869084560539692),(1305,124825428261900238379884582),(1310,140750106206367),(1312,31133234447846165530722324),(1316,128150822743997068924469279),(1317,135804183289989),(1320,74355690216365974954868868),(1322,4686035992510107918365),(1323,109959283810345),(1331,42540427933790804668009347026909831378),(1347,105011816611870),(1349,108202698242201285109932073),(1354,103366375375007),(1366,604183655912936430039030988932),(1375,981902929958609095),(1376,574473094970082794893887996036),(1379,29319919527918515347783700),(1384,1107986125593895081),(1385,140754200461527),(1392,140204444524769),(1396,4686035998005518393373),(1404,75264118746180302954217619),(1408,118761685319815),(1413,14496727175),(1415,118761685508244),(1422,9076770979996407218326),(1426,140748159950993),(1432,1148555360644874430),(1434,12544240884268099248148),(1435,136904298971356),(1438,118758598484101),(1440,29319845718422569682706454),(1441,29319845718422571293335581),(1451,136904298381460),(1453,16980582615),(1454,139104933036245),(1455,92918800089233),(1457,9002984002601856114836),(1458,118758598410373),(1464,118758598426759),(1465,118760745984135),(1466,1044931881915957383),(1469,103365905580191),(1475,11363464596172743024660),(1480,1153049059701104804),(1482,118758598410385),(1483,140750106206353),(1490,127008023060627),(1493,118761685704840),(1500,140200014823574),(1508,14497128581),(1509,140754200207543),(1515,1040435979809603750),(1522,14020088513049064284205),(1524,12986944728737324982289),(1532,127005875388591),(1538,14093884498193632993367),(1545,837765749301084295),(1548,1153058410180911287),(1551,140754200363221),(1554,9039940542793661210792),(1559,118210252169382),(1565,15100870713),(1573,99135754491495030974652433),(1577,115465033918169381509677135),(1582,1107986125593870486),(1585,1720444882952626235),(1589,1107986125593870468),(1593,17249067104),(1594,140754602557597),(1600,92919404068999),(1606,13134550211474074664996),(1609,1153023770732339359),(1610,140754468282527),(1618,140749770662045),(1621,118758598500487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xde2095c19506ad 0x183c22f814909ce 0xe3c1e58abe828b 0x741d681448293) (w 0x235c2158420828b 0x62618c832482e7 0x1fbc2b78043105d 0x81a0dbc8190b06)) (q (w 0x62c0cf420787b6 0x20404681f28427 0xc14240818752 0x19144e781e28007) (w 0x1624101808d8b12 0x80e40a880683c7 0x85606586470f91 0x15a2114c9f1100d))) (q (q (w 0x2d9213bc565104e 0x21fc41c42cb88c2 0xba641b88070fa2 0x2c4a4836f1639) (w 0x16417d826104ce 0x986209845d057a 0x117406d81ab0151 0x2a642082610826)) (q (w 0x53c0c881d90501 0xa6c0d5827d0016 0x36c22e8b0f0432 0x117406d8b0a83b3) (w 0x7641a880a884c3 0x2a6420821904c2 0x1fba133c68f0505 0x9a4340427d83d2)))) (q (q (q (w 0x1892134c4ef0d22 0x87c42c42818b06 0x2cc12285d1024a 0x151a059c00d051a) (w 0x15bc2c088590372 0x4941cf80b2824b 0x204c31c82f90946 0xa0443787dd0f8e)) (q (w 0x8c3f78c3b0142 0x7c0a782c7045a 0x841a7818304d2 0x91410f82ae8047) (w 0x1e544e5828d0c42 0xbe425186390cae 0x20943e787bb1052 0x30ec0508023100a))) (q (q (w 0x9a400f814f058e 0x8e010834f0306 0x8c41a82811031 0x4744348b0f01ca) (w 0x30ec3f7875f022e 0xb2c177846104ea 0x210406b884d0142 0xa8c00540238152)) (q (w 0x53c0cf40a988c2 0x49663988528167 0x210401180a91099 0x176c2f881848047) (w 0x60e05088668153 0x30ec0c182bf0c41 0x11842be811b00ae 0x8c080884d0142))))) (q (q (q (q (w 0x34c05940239082 0x2ce2c180448143 0x187a062c1970189 0x295c30f40b38166) (w 0x21aa0c1c1570fde 0x20443e287db024e 0x37e06f8832843f 0x1b8a0dbc1b70c3d)) (q (w 0x10e30f856f0086 0x187c1e8808d0dc5 0xe1a021c043032e 0x1a6c10a80d3029e) (w 0x1da046c48d0a12 0x126c3dd407781a6 0x33c021422d9032 0x21040c183690a12))) (q (q (w 0x52c1db40438046 0x3f42f182a3048b 0x1f143a5816b0fb6 0xccc064856f0106) (w 0x215c4358467066a 0x2104433800f1066 0x8c28480cf0086 0x119c30781f48107)) (q (w 0x28f403981c883eb 0x78c18281270fba 0x28c3e386391026 0x7d4437869b0216) (w 0x6e414e818d0142 0xda428486510106 0x1ce42080230086 0x1cc4348b5b10cd)))) (q (q (q (w 0x1f1a039c8410086 0x2d6c41a849b00ee 0x1de2468509019e 0x23410a84670191) (w 0x10c420807300ee 0x1ce0118509019e 0x167203bc04310cd 0x20e195832703a2)) (q (w 0xed2046c0a105ba 0x9840ec40a1818e 0xa8c15680e68147 0x2b1c17440c788ce) (w 0x4bc2888749113e 0x2d2073c0a7042a 0x51c0af8b7b0942 0x13340ad80e705fe))) (q (q (w 0xf42f984050832 0x46c05c803b01a2 0x2c15c81011616 0x3241b482a30b36) (w 0x17cc068403b8146 0x119c00e80290232 0xea051c3350c1e 0xcd45ad860f08ce)) (q (w 0xee063801d0342 0x113428183d90739 0x129c2458148816b 0x16bc1058131016a) (w 0x17b42f981d10b36 0x4ac1ab801f0146 0x31c00e833504f6 0x35c58780c5000e)))))) (q (q (q (q (q (w 0x2d6c5e48219098a 0x129a003c4670192 0x16cc1d4850306f2 0x166c2f881c70a92) (w 0x2c3c0038369043a 0x1406b80c51792 0x2d6c19a81a10076 0x1cc03b801d08ce)) (q (w 0x1601185091082 0x2104002826710cd 0x1a6c11040058086 0x127c2da40078122) (w 0x53c00287c702de 0x8e437809110da 0xbfc01180070f5d 0x7da003c509032e))) (q (q (w 0x2c2c23d802381f2 0x187a01dc43d0016 0xec0b1846f055e 0x314002817910ce) (w 0x67c5bd817b0326 0x144b2803b05ee 0x33c1b3403b833e 0x2c2a021c005087a)) (q (w 0x1a6c005804d08f6 0x10f401d8309064e 0x3c201dc043000a 0x2a039c33f01e6) (w 0x187a01dc03b0046 0xe6454a81bf05a6 0x45408b89650722 0x28407980730372)))) (q (q (q (w 0x1421e803b0012 0x10c0548121033e 0xbf41d9869a8013 0x1a6a01dc327000a) (w 0xc9c01d847b009a 0x7c01782ff023a 0x1421e8009018a 0x612004c867033e)) (q (w 0x1b8a00fc5d90bda 0x6e401dc61f02ae 0x153c1684043830a 0xa44334073829a) (w 0x219c34784ce80ef 0x2860cf807703a2 0x12e3f7804b1021 0x12c05082790075))) (q (q (w 0x10e0508043037a 0x20ca050c0bd0009 0xa14050886716ba 0x286090800510d2) (w 0x1f1431c849f043d 0xce2051c86b109a 0x17cc090895b08e2 0x10c05140b585ee)) (q (w 0x6f403b40bd8142 0x2f601d8077817a 0x2f40dc80830309 0x194403b861d0d36) (w 0x1de021819f0142 0x82c1e38b9700fd 0x7bc148814d004e 0x67c04684cf04fe))))) (q (q (q (q (w 0x2c2c3148b74804f 0x9cc478800b12c2 0xdd40d080270426 0x1ca041c02903a2) (w 0xa42039c19f0416 0x14941d581390c2a 0x2c2c23c84710c52 0x20c039812b0016)) (q (w 0x684014837503a2 0x9c02180a90d36 0x406f407380ee 0x1ce002807700e6) (w 0x14fc14884b700fd 0x45c5ca800b015e 0x84c0cf817b1616 0x1fe02d81b680ef))) (q (q (w 0x10f403f83831069 0x6f4528407f800a 0x1dc236807f0107 0x48416f817b0426) (w 0x9c34c819f0086 0x6f416e407780e6 0x11b423a827100fe 0x9c34c80430a32)) (q (w 0x14fc16e820a804f 0x45c010800b049a 0x1dc01381fb1616 0x1cc0cf8005087a) (w 0x66418c8322804f 0x61407a81b912ca 0x45c010824d0016 0x1421e8b0b023a)))) (q (q (q (w 0x4ca03bc043033e 0x90c162809b075a 0xc8c4b0851d03e6 0x31450b840f064e) (w 0x3fc08880f50016 0xeb404a408d837a 0x2dc28e809d026a 0xfc00584cf00da)) (q (w 0xa7c01081ef0402 0x23408a8c5d059e 0x9542ee81b90416 0x11d423b807f037a) (w 0x7c090807708da 0x9c039819f0086 0xa417b807e803f 0x1adc03f40278086))) (q (q (w 0x133c005869900ae 0x20c01381d102f2 0x7c0bd82130582 0x10c0cf812100e6) (w 0x219c02d8832803f 0x2400282f7004f 0xa600f80430052 0x133c34c80270009)) (q (w 0xfe0cf802903a2 0xfe01f846d02c5 0x8e011847907ed 0x1ce58585ad0239) (w 0x19c001c0031021 0x20cc0de886b109a 0xa40bc8023016a 0x10c01f801f0012))))))) (q (q (q (q (q (q (w 0xa9c1724009800a 0x7e41a87d1100e 0x101c408828910bd 0x8841798833003a) (w 0x1a640a880e50126 0x1423b8b571046 0x83a011c7ef02ae 0x10dc5b1836107ea)) (q (w 0xd2c14781eb0332 0x7c4354029855a 0xe0a021c005007f 0xa4021807780b6) (w 0x59411f8221045e 0x43412680b10392 0x65c0a78005087a 0x8c3f780090322))) (q (q (w 0xa601b81171616 0x10f402d81650705 0x5940564043800a 0x8d40218835003e) (w 0x1421e802908da 0x1b200fc0230fde 0x1adc236835b1616 0x55c00f8029804e)) (q (w 0x1200fc0050046 0xa60ab80230052 0x145c0b3811106e5 0xc7401b808b0a3a) (w 0x1da021c0090392 0x2041d74077887a 0x214124842f0a36 0x11b41a5805d00aa)))) (q (q (q (w 0x1dc01f81ab0d6e 0x1a4419080290086 0x143f78023003e 0x240c88197029e) (w 0xd6c1db401f82ae 0x8e35b846d0566 0x9a014c0771065 0x55c00286990046)) (q (w 0x324c03b4023803e 0x9e0028191032e 0xbac23b871105a9 0x4341598832807f) (w 0x65c21e81db13b2 0x1565c881c88087 0x10f408682b30051 0x77c19482ff000a))) (q (q (w 0x47408b804300aa 0x9c0cb80051616 0x55c00f8023007e 0x276401440278012) (w 0x14013846d11e2 0xfc0048191032e 0x7c170801f0046 0xd94010806c803f)) (q (w 0xca411f8b0b023a 0x240c881970602 0x1421e801f08f6 0x2d0a010c2e3083e) (w 0x20143dd87cf045a 0x8e203841f103a 0x2202013c0a70b3d 0x3bc02981a30396))))) (q (q (q (q (w 0x1f5440587ab06c6 0xebc27e8023004e 0x14ec266807d0796 0x1dec31b864b0a5a) (w 0x166c3418171032a 0x89c1b2855b0802 0x6441638237047e 0x53c048841f098a)) (q (w 0x15bc30581a1003a 0x65c18081c9056a 0x21a400283290fde 0x84180801f0122) (w 0x15bc0088009032e 0x55c0028021056a 0x10d44b583528043 0xca2011c1ab0866))) (q (q (w 0x9e00481970602 0x1f543df81690f55 0xa5c0334029825e 0x544433803f803e) (w 0x9c0c888f10fde 0x8601088330012 0x2132003c007109d 0xe007886b0006)) (q (w 0x1c0598c930fdd 0x6440cb80050006 0x9e010801f0012 0x54415f861f000d) (w 0x23c4033883306fa 0x65c01382ff0652 0x8400f80090322 0x21a40a780210146)))) (q (q (q (w 0x8600f80090122 0x244434814f0145 0x7c004866f004f 0x10e010801f024a) (w 0x63412881ad0219 0x10f406783c90076 0x1a3c190801f000a 0x12c00480210392)) (q (w 0x3bc24f80ec8097 0x1f7440987c709b2 0xb1c002868f0096 0x840488869029e) (w 0x22021c0430012 0x9e021801f004e 0x7c048861d0d35 0x10e33780090042))) (q (q (w 0x12340658471010d 0x4741ad806c8097 0x11c400b80371616 0xc4194017804e) (w 0x10c0038017000a 0x2400f866f004e 0x45c1a686868007 0x7a200bc0271902)) (q (w 0x3cc088800b0316 0x29c2cf8832806f 0x5c314803716be 0xc0678c810586) (w 0x18e426b8043000e 0x21a416380050cde 0x84190801f0122 0x20ca001c0270012)))))) (q (q (q (q (q (w 0x5c01b856f0022 0x320400480210642 0x10f406780270792 0x844eb801f000a) (w 0x5c01f87ee802f 0xc4eb88670006 0xe00f884d0042 0x15bc16d806f0615)) (q (w 0x243c00740178c3e 0x3d4005813f1092 0x213c0ba826f01ca 0x128c5fc884b002e) (w 0x1efc41681c9142e 0x21a40cb814f000a 0xc0de80090122 0xa42a2886a802f))) (q (q (w 0x19e4105822b0132 0x18441028253081e 0xb1c0d081d70902 0x65c50b814f0196) (w 0xc0de81c917f2 0x14004809110d2 0x2d043ee401f802e 0x101c08a80e501f6)) (q (w 0x53c3e380050006 0x7f441280610012 0x1400f886110b2 0x24443480170196) (w 0x240e48bf9029e 0x7e3f78003037a 0x7c19e85d718d5 0xc0de8009032e)))) (q (q (q (w 0x4b400387dc803f 0x5c065800305e2 0x240a7809110d2 0x5d4137894c802f) (w 0x285c00f813f002e 0x5e0018009032e 0x15042eb8359129d 0x724419801715a2)) (q (w 0x5e00181bd0012 0xc14a80510c3d 0x187a00bc0170306 0x7245fc80cf0226) (w 0xc0de8009002e 0x1f7426c8444803f 0x75c104820d01ca 0x1f1a010c1bd000a))) (q (q (w 0x2162013c49f0096 0xbc4072819d11a2 0x18e443782090ed6 0x24443480050b96) (w 0xa600181bd0012 0x21ac003816b0fb9 0x1e4c443874f0042 0x1f1c01486570f16)) (q (w 0x9c00181ab058e 0x21a400b80cf003e 0xd74004814f0122 0x3d40394007800a) (w 0x285c127817508e2 0xc0048197002e 0x1d4297837a8043 0x8c4b5831704a6))))) (q (q (q (q (w 0x2094459805905f6 0x53c0488005087a 0x93c06781ab083e 0x7245fc8197142e) (w 0xc0de8009002e 0x218200bc021003e 0x7245fc8021000e 0x7c00181bd0012)) (q (w 0x7c010884f002e 0x1c1a18866800f 0xcec35b40098006 0xc07a80ff0016) (w 0x1c2368117000e 0x1c004805b1066 0x16c47f4003800a 0x1b3a003c003000a))) (q (q (w 0x142443380098342 0x19c41254017800e 0x1d8c0d189af0ab2 0x1c9c3f78c3b110e) (w 0x20cc3e281410022 0x3c2b7835d1022 0x2e4002834305d6 0x5c00180db01a6)) (q (w 0xa003c00710ce 0x32c376401191fe 0x2e44268285002f 0x4400180db01a6) (w 0x14007835d000e 0x1eb40538c4a803f 0xb8c0b2856f0fde 0x1cb438c835d056a)))) (q (q (q (w 0x3c00180b9026e 0x2400281570022 0x2600f886b003e 0x1a3c426801710d5) (w 0x2e4007835d0012 0x1c00180db01a6 0x1e0028011050a 0x55c2a688f51049)) (q (w 0x15dc4334009800e 0x1c35c8009000e 0xf4411286e2800f 0x35c1be85830fde) (w 0x262b7800301b6 0x24002805b00cd 0x2602b87ee800b 0x23fc35c800510cd))) (q (q (w 0xdf400740038006 0x4600e885e800b 0x1a0a001c0070006 0x47c3e68a8702aa) (w 0x1a3c2878b30800f 0x221c43984cd002f 0x101c05f8a0f0e4e 0x7e001800f0022)) (q (w 0x182c34788a510ad 0xc6c07280e28043 0x1fbc1e7857b0346 0x235c09b80b90042) (w 0xe5439e87350dba 0x10fc00b84cd10e6 0x3c008868f080e 0x8600182470932)))))))) (q (q (q (q (q (q (q (w 0x91c3f783cf01c5 0x229416b87c08047 0x290405f8023004f 0x8426c80ef072a) (w 0x44305868f0006 0x9a010c499001e 0x2042013c60b0d1e 0x13c43dc402981d2)) (q (w 0x1fbc26680e505ae 0x215c0fe8395121e 0x1a014c0290d1e 0x21cc26684d909e2) (w 0x290439380e5110e 0x8401480bf141e 0x19bc20380030932 0x1e00780110d1e))) (q (q (w 0xdfc2b789c309fd 0xdf440582eb15c2 0x229449387d68043 0x7c1e78287061a) (w 0x13c401080ef070a 0x1d8c38c8873099a 0x1cb407286b1110e 0x283c52087310e4e)) (q (w 0xc16680bf0946 0xd74305868f080e 0x7e003800f0022 0x1f5c16b81fd0fdd) (w 0x9c01140218f66 0xc01080ef121e 0xb5c01140218d1e 0xc3ea87bf01de)))) (q (q (q (w 0x2cdc2468020804f 0x5c186802715c2 0xb5c3e240178d1e 0xbcc0fc87ef0043) (w 0x1cf44e5868f0006 0x7c00b84cd10e6 0x3c2038011000e 0x54c2ec84088053)) (q (w 0xe3201bc01d0d1a 0xf3c3d582170346 0x9c16b8b250fde 0xca411b80370f7e) (w 0x21cc39e86dd0052 0x740018017099a 0xdf4008868f080e 0x5e003801f001e))) (q (q (w 0x202c3df8ca50059 0xc1c3dc40278d1e 0x9c01b8c750652 0xdf4003801f002e) (w 0xf82003c68f001e 0x13943e0833304b6 0x1ecc2ef85f907d2 0x97c3088c19035e)) (q (w 0x1eec3dc87cb06ba 0x10f420f801d0f86 0x43a00bc2eb0ade 0x5c4088611194a) (w 0x1423b80070ca2 0x231c3724017909a 0x8ec42f80a710e6 0x7443584d71022))))) (q (q (q (q (w 0x5c24c8007080e 0x5e00287c5001e 0xfac2fb8c63074d 0x1d243cf865717ca) (w 0x221c4d0888f0b9a 0x135c4c783950e6a 0x21ac42f835d0c72 0xc00e8499001e)) (q (w 0x213400fc007080e 0x5e00b8699004f 0xc0038a5510d5 0x1c4354017802e) (w 0x1c0d48016800f 0x50429386de8053 0x101c3e28857017e 0xc123802911b2))) (q (q (w 0x1a6400b80070c72 0x7442f82eb0b26 0x7e200fc01f109a 0x24a4445826b0302) (w 0x13c0e786d50da6 0x3ac5ab811b0172 0x11dc0d1802301ca 0x101c00d82eb0ade)) (q (w 0x1fbc0018247079e 0x26e411b885f0037 0x9c34c8007003a 0x2262014c01f002e) (w 0xbcc271824b0922 0x8dc5ab83290172 0xd7400d80e5084e 0x1f0c00dc1a30046)))) (q (q (q (w 0x1a641cd8007003a 0x5dc01382eb0ade 0x7c1e782470fde 0xb60018407002e) (w 0xb4014801b0fb1 0x1fbc203801d02ee 0x91c00f83cf014a 0x1a6400b80070006)) (q (w 0x3c01382eb0ade 0x1d2c05f830e800f 0x5b416b850d0f8a 0x13343ed810f10ae) (w 0x17642fc80e10156 0xfc4435868f127e 0x183c233801d0006 0x3c1be80071082))) (q (q (w 0x43a00bc7ad0932 0x183c233868f0042 0x3c1be80071082 0x25c4005401b90d6) (w 0x119c00e8af90296 0x8cc20481c2803f 0x24fc0b0810f0bb2 0x474015886b0d1e)) (q (w 0x40c07b800b00ba 0x183c328801d003e 0x4ec15b800f06fa 0x119c00b841f0036) (w 0x5e00180071082 0x6e34c868f10a5 0x7443581071099 0x3c1be860f08ce)))))) (q (q (q (q (q (w 0x210400b801b15a6 0x1d8c01a4017800e 0x23c00c87570182 0x3094408885f02b2) (w 0xc0e2859b0c62 0x21043078467003a 0x5c007837d000e 0x2e458740198a5a)) (q (w 0x1cac4468b350fb6 0x195c35587910f36 0x6e24c83330c72 0x3f42f18af9076d) (w 0x1e6c44687db167a 0x6c16681730f8a 0xc24c885f0ae6 0x1c4208467003a))) (q (q (w 0x3c199801706fa 0x91200dc0190fde 0x7407e85e315f2 0x3dc57c402188ce) (w 0x2dc2013c467003a 0x1d0412e40298202 0x1a8c09181428057 0x102c35f81a5034e)) (q (w 0x25d439286c50526 0x1eb403881690e42 0x13341d885a30056 0x128c0e683af0712) (w 0x86c05c8025059a 0x2cf45b280e50f8a 0xa4005800d0296 0x1a640a285270ae6)))) (q (q (q (w 0x74426885f1206 0x183c2338651083e 0x91c19980270c72 0x6c3ed82f90006) (w 0xdf400c87ef0042 0x5c0038841001e 0x1e4132859e801b 0x126426e80a7097e)) (q (w 0x6e199863906fa 0x240c17585df0381 0x150400f801b109a 0x20443ed85730206) (w 0x1fbc010800d10be 0x119c00e80030032 0xdf400388410c1e 0x30a006c017001e))) (q (q (w 0x7fc164832f0b72 0x224c2cf87171192 0x1eb4053805302da 0x137424c863906fa) (w 0xf3c0d183d48033 0x6400f81031022 0x5c31c800309ba 0x741e987ef10be)) (q (w 0x2134007837d03ea 0x3442b85f91206 0xf200bc0071082 0x34405c80a702ba) (w 0x2c3c00f814b00da 0x5c3ed80fd0bc6 0x240c318884d0932 0x7442b81f50bf2))))) (q (q (q (q (w 0x1c420860f08ce 0x1e006800f06fa 0x2104006cb5b10d1 0x178a003c007050a) (w 0x119c00e80fd01a2 0x29c1c540178c1e 0x46c1af8713009e 0x135c07287f51466)) (q (w 0x213443580e30346 0x74007885f0f62 0xc12384711082 0x3400187ef079e) (w 0x2d743058bcb03aa 0x21a434a8c1f0ade 0x6e53386628033 0x62200ec63d06a9))) (q (q (w 0x7e33085b1047a 0xb64502819b1825 0x266c00f866505ce 0x12ec00e843701b2) (w 0xc64a86d10036 0x11c4006861d0806 0x17942f086951796 0x364348b5d0c16)) (q (w 0x2f2c00680191021 0x20cc00288690d2a 0x1c4194005800e 0x104c00b87d2801b) (w 0x18e44af8002802f 0x6600287db09ba 0x221c3d6874917d1 0x1ec4005844500ba)))) (q (q (q (w 0xdf408180f51082 0x12342e2401b81ca 0x1eb4053801302da 0xf3c59e80650016) (w 0x22343d089cb051a 0x6c408824705f2 0x354072811d1616 0x137400c87c50ece)) (q (w 0x11c42fd80030fb6 0x44007837d001a 0x2d940114013800a 0x3f4408800b1082) (w 0x39407d80f301f2 0x11c4001876701aa 0x4c008800f001a 0x5e00b800c8033))) (q (q (w 0x643d6809f0f89 0x11c4002800306be 0x5c42084d7001a 0x35417a40138026) (w 0x111c2e78a8a802f 0xbe4524828b0562 0x30ec3ed81a309ca 0x39436880f30fde)) (q (w 0x2c2c08b8aad0016 0x1ec442085e50d32 0xdf400885fb1206 0x1ec2388a4b001e) (w 0x2044175856f000e 0x34009884d027a 0x7e42d38088800f 0x1ba4377888b0db2))))))) (q (q (q (q (q (q (w 0x4400a81a3170e 0x15bc48188410d32 0xb3409e881105d6 0x4c42680170f8a) (w 0x2e400180050bf6 0x34003899b0066 0xcdc1dc88cc802b 0x9b464680bb0dd2)) (q (w 0x125406e40198a4e 0x1eb415581691462 0x5f40f0824111e2 0x7742db801902e2) (w 0x18e404b82b10662 0x15bc007837d0f62 0x1f141668811048e 0x2e40018005002e))) (q (q (w 0x1fd402b80470066 0x32ac3ed84e5027a 0x210423880071336 0x149c00685fb1206) (w 0x543f7859310ae 0x44009884d05d6 0x1c8412087ac801f 0x5c40bf817d03c2)) (q (w 0x3c36486ef04da 0x1fd442b84e505f2 0x32ac2c980570fb6 0x266c02380150fde) (w 0x1f1416680070172 0x21044088247002e 0x213448182eb027a 0x17ec00180050026)))) (q (q (q (w 0x24fc435800d08e2 0x1600685fb08e2 0x2a003c1e50fdd 0x1194084400d974a) (w 0x4615d8284801f 0x1fba009c61304ed 0x61c3f74015847a 0x6611c87ee802f)) (q (w 0x1fba00dc2410fdd 0x16543f7401d8b12 0x862c787ee803f 0x1fba011c0690fdd) (w 0x17c3f7402580d6 0xa60da87ee804f 0x1fba015c1b30fdd 0x18c3f7402d831e))) (q (q (w 0xd60d887ee8067 0x1fba01bc1e10fdd 0xac2b4403d83ce 0x119401283a0807f) (w 0xfe30c803e8087 0x2a023c02b0531 0x285a025c027020a 0x13e0038bd7002e)) (q (w 0x1c7a028c02b0ed5 0xfc50b83770092 0x14e1528002807f 0x210443582e50fb5) (w 0x204434886c700a6 0x156004811a80a7 0xc42b28231185d 0xda02bc02b0a56))))) (q (q (q (q (w 0x245804017802e 0x3fc01a8bb8806f 0x14ac01689e2806b 0x95c027405d803a) (w 0x5400c819b03e6 0x84015803d000e 0xe5c015893c809f 0xac025405f8206)) (q (w 0xa7c176803c8097 0x9c00b403d8532 0x96418f800b002a 0xac2ef85f10be6) (w 0xe4a00ac051006a 0x17c40e985650042 0x7b40f885bf0bda 0x5402880350056))) (q (q (w 0x1a00ac3070c26 0x11b42904007807a 0x24013800a802f 0x2e13181368013) (w 0x9f2013c15711e9 0x1a00dc01b0046 0x84401581030096 0x32011c01d0a56)) (q (w 0xdb401080430692 0x30ba006c4ad0052 0x9c40883070056 0x5440840359236) (w 0xc48d8035004e 0x1040248006802b 0x14ac00e85390026 0x52003c02b0c26)))) (q (q (q (w 0xb413e40138166 0x21aa00ac033003e 0x8c371401f8026 0x187c408861b07a2) (w 0x186c02b40279236 0x14cc1d7402d803a 0x1600288668067 0x15940f685c1007d)) (q (w 0x7430c802b0062 0x5418940358a56 0xc418180190e86 0xac010852b06e2) (w 0x11bc18a40158c32 0xae02a81288033 0x332016c02d0069 0x4c40b40318c2e))) (q (q (w 0xfe48d8004807b 0x2102020c6e30009 0x10642f804100be 0x217c30c80231081) (w 0x6ec00240238082 0x2eaa011c0230083 0x1424b855d0096 0x217c42084610046)) (q (w 0xec0024023909a 0x19bc01a80408077 0x8c01d8059087a 0x1e00380348083) (w 0xa601480490ad1 0x266c014861310d5 0x13cc10380168053 0x12941d7886b0c26)))))) (q (q (q (q (w 0x1adc0048417086a 0x229c0298029085e 0x11b402080070056 0x10f402c860500ba) (w 0x14ac00e8023109a 0x213402d88330076 0x1e42f80050046 0x26081804b0231)) (q (w 0x1c2200bc01f0009 0x143378811005a 0xc4200ec03f002e 0x27c3e68b731336) (w 0x13c00c87b915d2 0xdf42378059004a 0x1c00b84d7003a 0x134434803f0a9a))) (q (q (w 0x204200cc841000a 0x117401b899b0012 0x195a004c03f0032 0x54027400b8016) (w 0x663118004802b 0x2a00ec0091065 0x2e24c88d7111e 0xe0417980471009)) (q (w 0x2204372887d01ca 0x2c39a874b0f36 0x21a431c80190932 0x5c00884d7007e) (w 0x7430f854d000e 0x600e8001000a 0x9400280130029 0x314c01c82228027)))) (q (q (q (w 0x22043728c050786 0x2c39a874b0f36 0x21a431c82030032 0x201c008840709ae) (w 0x41be80130956 0xfc004854d000e 0xca000c841002e 0x2e23280fd001e)) (q (w 0x4bc11482a111cd 0x1f3426e801b12ce 0xcb401783e90016 0xf402189250746) (w 0x17c1b68ac1100e 0x119400680250042 0xfc0008031004e 0x142a680070012))) (q (w 0x1d14022400190be 0x188a000c0050002 0xc00280010552 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h56 h58 h59 h64 h76 h80 h92 h96 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R Z2062 u120 120),(R u121 Z2978 121)⟩,⟨(R Z298 u69 69),(R Z1340 u92 92),(R u101 Z2304 101),Z3260⟩,⟨(R u76 Z547 76),(R u96 Z1583 96),Z2431,Z3593⟩,⟨(R Z904 u17 17),Z1824,Z2663,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2135,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨(R Z405 u80 80),(R Z1392 u92 92),Z2346,Z3321⟩,⟨Z619,(R u96 Z1647 96),(R Z2486 u80 80),Z3665⟩,⟨Z944,Z1868,Z2770,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4129 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1225 96),(R (R Z2193 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨Z479,(R u85 Z1490 85),Z2376,Z3454⟩,⟨Z693,Z1749,Z2588,Z3735⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),Z2851,Z3953⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4151,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1296,(R u76 Z2256 76),Z3204⟩,⟨Z505,(R u96 Z1538 96),Z2395,Z3521⟩,⟨(R Z772 u80 80),Z1782,Z2639,Z3783⟩,⟨(R Z1036 u92 92),(R u101 Z1997 101),(R u121 Z2935 121),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2982 121)⟩,⟨Z332,Z1353,(R u101 Z2320 101),Z3291⟩,⟨Z556,(R u96 Z1587 96),Z2435,Z3620⟩,⟨Z922,(R Z1842 u44 44),Z2677,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R Z2142 u58 58),Z3095⟩,⟨(R u65 Z434 65),Z1409,Z2359,Z3328⟩,⟨Z647,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3708⟩,⟨(R Z957 u17 17),(R u101 Z1889 101),Z2796,Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),Z2201,(R u121 Z3138 121)⟩,⟨(R u76 Z489 76),Z1507,Z2380,Z3464⟩,⟨Z703,Z1754,Z2592,Z3758⟩,⟨Z1011,(R u101 Z1941 101),(R u57 Z2923 57),Z3959⟩⟩,⟨⟨⟨Z186,(R (R Z4163 u56 56) u120 120),Z186,Z186⟩,(R Z1311 u58 58),Z2260,Z3208⟩,⟨Z525,(R u96 Z1542 96),Z2411,Z3563⟩,⟨Z779,Z1797,Z2644,Z3789⟩,⟨(R Z1041 u92 92),Z2011,(R u121 Z2939 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4061 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u57 Z2083 57),(R u121 Z3029 121)⟩,⟨(R Z347 u69 69),(R Z1366 u59 59),Z2335,(R u96 Z3300 96)⟩,⟨(R u76 Z600 76),Z1592,(R Z2459 u64 64),Z3645⟩,⟨Z926,Z1853,Z2687,Z3876⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,(R u85 Z1170 85),Z2164,(R Z3102 u92 92)⟩,⟨(R u65 Z447 65),Z1470,Z2367,Z3339⟩,⟨(R Z665 u69 69),Z1724,(R Z2562 u58 58),Z3715⟩,⟨Z970,Z1905,(R (R Z2802 u117 117) u120 120),Z3916⟩⟩,⟨⟨⟨Z151,Z4139,Z151,Z151⟩,(R u121 Z1265 121),Z2218,Z3158⟩,⟨(R u76 Z496 76),(R Z1521 u32 32),Z2385,Z3501⟩,⟨(R Z720 u80 80),Z1758,Z2607,Z3763⟩,⟨Z1015,(R u37 Z1960 37),(R u57 Z2927 57),Z3970⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,Z1319,(R u76 Z2265 76),Z3231⟩,⟨Z532,Z1551,Z2415,Z3569⟩,⟨Z883,Z1801,Z2649,Z3817⟩,⟨(R u85 Z1066 85),Z2029,(R u121 Z2943 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨(R Z400 u80 80),(R Z1388 u92 92),Z2341,(R u96 Z3309 96)⟩,⟨(R (R u76 Z615 76) u92 92),Z1605,Z2473,Z3656⟩,⟨(R Z932 u81 81),Z1864,(R Z2694 u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1213 96),Z2168,(R u57 Z3106 57)⟩,⟨Z459,(R u85 Z1482 85),Z2371,Z3412⟩,⟨(R Z670 u69 69),Z1729,Z2579,Z3721⟩,⟨Z980,(R u101 Z1932 101),Z2824,Z3945⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4145,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1277 121),Z2222,(R Z3183 u58 58)⟩,⟨(R u76 Z500 76),(R u96 Z1530 96),Z2389,Z3512⟩,⟨Z746,Z1765,(R Z2619 u59 59),Z3776⟩,⟨Z1025,(R u101 Z1986 101),(R u121 Z2931 121),Z3974⟩⟩,⟨⟨Z288,(R Z1336 u92 92),(R u76 Z2269 76),(R Z3237 u59 59)⟩,⟨(R u76 Z543 76),Z1572,Z2426,Z3575⟩,⟨Z898,(R Z1814 u97 97),Z2656,Z3830⟩,⟨(R u21 Z1078 21),Z2052,(R u121 Z2974 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4049,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1104 85),(R Z2063 u120 120),(R u121 Z2979 121)⟩,⟨Z305,Z1341,(R u101 Z2307 101),Z3261⟩,⟨(R u76 Z548 76),(R u96 Z1584 96),Z2432,Z3598⟩,⟨(R Z906 u17 17),Z1831,Z2667,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4110 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u1 Z408 1),Z1396,Z2348,Z3322⟩,⟨Z621,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2487 u80 80),Z3668⟩,⟨Z945,Z1869,Z2771,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1231 u120 120),(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨(R Z480 u12 12),(R u85 Z1493 85),Z2377,Z3458⟩,⟨Z694,Z1750,Z2589,Z3737⟩,⟨(R Z988 u81 81),(R u101 Z1938 101),(R (R Z2854 u117 117) u120 120),Z3954⟩⟩,⟨⟨⟨Z183,Z4152,Z183,Z183⟩,Z1300,Z2257,Z3205⟩,⟨Z510,(R u96 Z1539 96),Z2399,Z3522⟩,⟨(R Z773 u80 80),Z1785,Z2641,Z3784⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),(R u121 Z2936 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z3026 121)⟩,⟨Z334,(R Z1363 u59 59),Z2325,(R u96 Z3294 96)⟩,⟨Z558,(R u96 Z1588 96),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨Z923,(R Z1843 u44 44),Z2681,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),Z3099⟩,⟨(R u65 Z437 65),Z1447,Z2361,Z3331⟩,⟨Z654,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u121 Z2516 121),Z3710⟩,⟨Z967,(R u101 Z1891 101),Z2797,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),Z2205,(R u121 Z3143 121)⟩,⟨Z491,Z1518,Z2381,Z3467⟩,⟨Z716,Z1755,Z2593,Z3759⟩,⟨Z1012,Z1957,(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4164 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1312 u58 58),Z2261,Z3209⟩,⟨Z528,Z1543,Z2412,Z3564⟩,⟨Z781,Z1798,Z2645,Z3791⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2016,(R u121 Z2940 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨(R Z349 u69 69),(R Z1367 u59 59),Z2336,Z3302⟩,⟨(R u76 Z606 76),Z1596,(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨Z927,Z1854,Z2688,Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z4120 u56 56) u120 120),Z88,Z88⟩,(R u85 Z1171 85),Z2165,(R Z3103 u92 92)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2368,Z3341⟩,⟨(R Z666 u69 69),Z1726,(R Z2563 u58 58),Z3716⟩,⟨Z971,(R u37 Z1907 37),(R (R Z2803 u117 117) u120 120),Z3940⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,(R u121 Z1268 121),Z2219,Z3166⟩,⟨(R u76 Z497 76),(R Z1524 u32 32),Z2386,Z3508⟩,⟨(R Z721 u80 80),(R Z1760 u97 97),(R Z2615 u59 59),Z3769⟩,⟨Z1018,(R u37 Z1961 37),(R u57 Z2928 57),Z3971⟩⟩,⟨⟨(R Z270 u5 5),Z1331,Z2266,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u76 Z539 76),Z1553,Z2416,Z3570⟩,⟨Z894,Z1808,Z2650,Z3821⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2042,(R u121 Z2944 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨(R Z401 u80 80),(R Z1389 u92 92),Z2342,(R Z3311 u120 120)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u96 Z1634 96),Z2475,Z3658⟩,⟨(R Z934 u81 81),Z1865,(R Z2696 u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1216 96),Z2169,(R u57 Z3111 57)⟩,⟨Z465,(R u85 Z1484 85),Z2372,Z3415⟩,⟨Z671,Z1732,Z2580,Z3722⟩,⟨Z981,(R u101 Z1933 101),(R (R Z2829 u53 53) u56 56),Z3949⟩⟩,⟨⟨⟨Z177,Z4146,Z177,Z177⟩,(R Z1282 u81 81),Z2252,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u76 Z501 76),Z1532,Z2390,Z3514⟩,⟨Z747,Z1770,Z2627,Z3778⟩,⟨Z1027,(R u101 Z1987 101),(R u121 Z2932 121),(R (R Z3977 u56 56) u120 120)⟩⟩,⟨⟨Z291,(R Z1337 u92 92),Z2270,Z3246⟩,⟨(R u76 Z544 76),Z1573,Z2427,Z3577⟩,⟨Z899,(R Z1817 u97 97),Z2657,Z3833⟩,⟨(R u21 Z1080 21),Z2055,(R u121 Z2975 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4053,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),Z2064,(R u121 Z2980 121)⟩,⟨Z308,Z1347,(R u101 Z2311 101),Z3262⟩,⟨Z554,(R u96 Z1585 96),Z2433,Z3602⟩,⟨Z920,(R Z1839 u44 44),Z2675,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4111,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨(R u1 Z411 1),Z1398,Z2356,Z3325⟩,⟨Z622,(R u96 (R Z1654 u92 92) 96),Z2488,Z3670⟩,⟨Z954,Z1870,(R (R Z2776 u53 53) u56 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R (R Z2195 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨(R u76 Z486 76),Z1496,Z2378,Z3462⟩,⟨Z696,Z1752,Z2590,Z3739⟩,⟨Z989,(R u101 Z1939 101),(R (R Z2855 u117 117) u120 120),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4153,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1305,(R u76 Z2258 76),Z3206⟩,⟨Z512,(R u96 Z1540 96),Z2401,Z3524⟩,⟨(R Z774 u80 80),(R Z1788 u33 33),Z2642,Z3786⟩,⟨(R Z1039 u92 92),(R u101 Z1999 101),(R u121 Z2937 121),Z4022⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨Z336,(R Z1364 u59 59),Z2329,Z3296⟩,⟨Z564,(R u96 Z1589 96),(R Z2457 u44 44),Z3635⟩,⟨Z924,(R Z1844 u44 44),Z2682,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2150,(R Z3100 u92 92)⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),Z2365,Z3333⟩,⟨Z656,Z1712,Z2541,Z3712⟩,⟨Z968,(R u101 Z1895 101),Z2798,(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z4137 u56 56) u120 120),Z139,Z139⟩,(R u57 Z1248 57),Z2214,(R u121 Z3144 121)⟩,⟨Z492,Z1519,Z2382,Z3488⟩,⟨(R Z718 u80 80),Z1756,Z2594,Z3760⟩,⟨Z1013,Z1958,(R u57 Z2925 57),Z3965⟩⟩,⟨⟨⟨Z190,Z4165,Z190,Z190⟩,(R Z1313 u58 58),(R u76 Z2262 76),Z3210⟩,⟨Z530,Z1544,Z2413,Z3566⟩,⟨Z786,Z1799,Z2646,Z3792⟩,⟨(R u85 Z1060 85),Z2022,(R u121 Z2941 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u121 Z2096 121),(R u121 Z3038 121)⟩,⟨(R Z352 u69 69),Z1381,Z2339,(R u96 Z3303 96)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1597,(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨Z929,Z1860,Z2689,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,Z2166,(R Z3104 u92 92)⟩,⟨(R u65 Z450 65),(R u85 Z1478 85),Z2369,Z3372⟩,⟨(R Z668 u69 69),Z1727,(R Z2565 u58 58),Z3718⟩,⟨Z972,(R u37 Z1910 37),Z2806,Z3943⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4141,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1271 121),Z2220,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u76 Z498 76),(R u96 Z1527 96),Z2387,Z3509⟩,⟨(R Z723 u80 80),(R Z1761 u97 97),(R Z2616 u59 59),Z3774⟩,⟨Z1021,(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3972⟩⟩,⟨⟨Z284,Z1332,(R u76 Z2267 76),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u76 Z541 76),Z1566,Z2421,Z3572⟩,⟨Z896,Z1811,Z2651,Z3823⟩,⟨Z1076,Z2046,(R u121 Z2945 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4105,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R Z2112 u97 97),Z3052⟩,⟨(R Z403 u80 80),(R Z1390 u92 92),Z2343,Z3317⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u96 Z1636 96),Z2478,Z3660⟩,⟨Z936,Z1866,(R Z2698 u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1219 96),Z2170,(R u57 Z3112 57)⟩,⟨Z469,(R u85 Z1487 85),Z2374,Z3451⟩,⟨Z677,(R Z1734 u33 33),Z2583,Z3724⟩,⟨Z982,(R u101 Z1934 101),Z2849,Z3950⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4147,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1288,(R u76 Z2253 76),Z3198⟩,⟨Z502,Z1533,Z2392,Z3515⟩,⟨Z749,Z1773,Z2630,Z3780⟩,⟨Z1031,(R u101 Z1995 101),(R u121 Z2933 121),Z3978⟩⟩,⟨⟨(R Z294 u69 69),(R Z1338 u92 92),Z2276,Z3258⟩,⟨(R u76 Z545 76),(R u96 Z1580 96),Z2428,Z3578⟩,⟨Z901,Z1818,Z2661,Z3835⟩,⟨(R u21 Z1081 21),(R Z2060 u120 120),(R u121 Z2976 121),(R (R Z4046 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z2981 121)⟩,⟨Z309,Z1349,(R u101 Z2317 101),Z3263⟩,⟨Z555,(R u96 Z1586 96),Z2434,Z3613⟩,⟨Z921,Z1841,Z2676,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3090⟩,⟨Z429,Z1403,Z2358,Z3327⟩,⟨Z645,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u57 Z2490 57),Z3707⟩,⟨Z956,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R Z2196 u59 59),(R u121 Z3137 121)⟩,⟨(R u76 Z488 76),Z1500,Z2379,Z3463⟩,⟨Z697,Z1753,Z2591,Z3756⟩,⟨Z992,(R u101 Z1940 101),(R (R Z2856 u117 117) u120 120),Z3958⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4162 u56 56) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1310 u58 58),(R u76 Z2259 76),Z3207⟩,⟨Z524,(R u96 Z1541 96),Z2409,Z3525⟩,⟨(R Z775 u80 80),Z1796,Z2643,Z3787⟩,⟨(R Z1040 u92 92),Z2009,(R u121 Z2938 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨Z343,(R Z1365 u59 59),Z2330,(R u96 Z3297 96)⟩,⟨(R u76 Z595 76),Z1591,(R (R Z2458 u44 44) u64 64),Z3639⟩,⟨Z925,Z1850,Z2683,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2161,(R Z3101 u92 92)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2366,Z3337⟩,⟨Z657,Z1723,Z2548,Z3713⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2801 u117 117) u120 120),Z3915⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R u57 Z1251 57),Z2217,(R Z3155 u117 117)⟩,⟨Z495,Z1520,Z2383,Z3496⟩,⟨(R Z719 u80 80),Z1757,Z2598,Z3762⟩,⟨Z1014,(R u37 Z1959 37),(R u57 Z2926 57),Z3969⟩⟩,⟨⟨⟨Z258,Z4166,Z258,Z258⟩,(R Z1314 u58 58),(R u76 Z2264 76),Z3211⟩,⟨Z531,Z1545,Z2414,Z3568⟩,⟨Z792,Z1800,Z2647,Z3810⟩,⟨(R u85 Z1062 85),Z2026,(R u121 Z2942 121),(R (R Z4030 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z398,Z1384,Z2340,(R u96 Z3306 96)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1598,Z2467,Z3654⟩,⟨(R Z930 u81 81),Z1863,Z2693,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z2167,Z3105⟩,⟨Z455,(R u85 Z1481 85),Z2370,Z3410⟩,⟨(R Z669 u69 69),Z1728,(R Z2567 u58 58),Z3719⟩,⟨Z979,(R u37 Z1911 37),Z2823,Z3944⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4144 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1274 121),Z2221,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u76 Z499 76),(R u96 Z1529 96),Z2388,Z3510⟩,⟨Z730,(R Z1763 u97 97),(R Z2618 u59 59),Z3775⟩,⟨Z1022,(R u101 Z1985 101),(R u121 Z2930 121),Z3973⟩⟩,⟨⟨Z287,(R Z1335 u92 92),(R u76 Z2268 76),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z542 76),Z1571,Z2424,Z3574⟩,⟨Z897,(R Z1813 u97 97),Z2655,Z3825⟩,⟨(R u21 Z1077 21),Z2048,(R u121 Z2973 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2117,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R Z404 u80 80),(R Z1391 u92 92),Z2345,Z3318⟩,⟨Z618,(R u96 Z1641 96),(R Z2484 u80 80),Z3661⟩,⟨Z941,Z1867,Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1222 96),(R (R Z2191 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨Z478,(R u85 Z1488 85),Z2375,Z3452⟩,⟨Z683,(R Z1735 u33 33),Z2586,Z3733⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),Z2850,Z3952⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4150 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1294,Z2255,Z3199⟩,⟨Z504,(R u96 Z1537 96),Z2394,Z3517⟩,⟨(R Z771 u80 80),Z1774,Z2636,Z3782⟩,⟨Z1034,(R u101 Z1996 101),(R u121 Z2934 121),Z3979⟩⟩,⟨⟨(R Z296 u69 69),Z1339,Z2299,Z3259⟩,⟨(R u76 Z546 76),(R u96 Z1582 96),Z2429,Z3579⟩,⟨Z903,Z1822,Z2662,Z3837⟩,⟨(R u21 Z1085 21),(R Z2061 u120 120),(R u121 Z2977 121),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
