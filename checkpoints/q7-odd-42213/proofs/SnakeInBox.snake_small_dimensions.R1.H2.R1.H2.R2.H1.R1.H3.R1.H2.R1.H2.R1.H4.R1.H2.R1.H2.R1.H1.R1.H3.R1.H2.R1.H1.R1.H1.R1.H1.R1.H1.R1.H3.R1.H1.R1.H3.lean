import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115288719513) (lf 132506789159081) (lf 13087604776)) (node (lf 87421443301523) (lf 35738356162593) (lf 14093889002893577273406) (lf 87421443301523)) (node (lf 106113677893785) (lf 15906611405) (lf 3309867) (lf 106113677893785)) (node (lf 1417261) (lf 105785658228184424664121374) (lf 3457393) (lf 1417261))) (node (node (lf 882795696314450053) (lf 35738222026781) (lf 8855504637150434525356) (lf 1925300)) (node (lf 7969822190145161576584) (lf 1630403) (lf 141304359002305) (lf 7969822190145161576584)) (node (lf 99517413531813) (lf 101553901350691461298487368) (lf 3547567) (lf 99517413531813)) (node (lf 7449485359) (lf 12987084341976450695200) (lf 3359103) (lf 7449485359))) (node (node (lf 79791760605864921497911300) (lf 9298010295745849426076) (lf 8855513644349823500462) (lf 139650862661696)) (node (lf 52231030448159) (lf 12027736546106405347334) (lf 3350935) (lf 52231030448159)) (node (lf 88859811084653856798556166) (lf 2801734) (lf 3359063) (lf 88859811084653856798556166)) (node (lf 62126769446957) (lf 1062977070777794724) (lf 12080873500) (lf 62126769446957))) (node (node (lf 25840603750407) (lf 140200686117051) (lf 2039989) (lf 16913301604)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 3440927) (lf 35736342732817)) (node (lf 10920940892388331929608) (lf 12839366271999406604316) (lf 3391845) (lf 10920940892388331929608)) (node (lf 103366442524836) (lf 66528037642343) (lf 1474595) (lf 103366442524836)))) (node (node (node (lf 1597573) (lf 101716973658265) (lf 1007723) (lf 126455112319016)) (node (lf 100615582834823) (lf 11806492703664705601584) (lf 140754602934462) (lf 100615582834823)) (node (lf 123705863905425) (lf 6376005711) (lf 3309875) (lf 123705863905425)) (node (lf 7315365933) (lf 123710025097375) (lf 3252619) (lf 7315365933))) (node (node (lf 4765048839) (lf 106115557187741) (lf 69826572574823) (lf 17047126142)) (node (lf 102815008792731) (lf 4899512325) (lf 141304224686305) (lf 102815008792731)) (node (lf 125906229469349) (lf 132505178595529) (lf 3293511) (lf 125906229469349)) (node (lf 12819243183) (lf 9445746397716005191840) (lf 16912613392) (lf 12819243183))) (node (node (lf 92919001325701) (lf 69823350956091) (lf 111225898279995991730552880) (lf 16107724912)) (node (lf 105014032031887) (lf 57729259987013) (lf 3547567) (lf 105014032031887)) (node (lf 100616656707719) (lf 136354006106264) (lf 3539287) (lf 100616656707719)) (node (lf 62126769446929) (lf 13208364209916567371846) (lf 125354795368476) (lf 62126769446929))) (node (node (lf 82209907429036952849072140) (lf 106115691307167) (lf 2039929) (lf 16108052592)) (node (lf 53330676293657) (lf 1486246157188972620) (lf 3227941) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 123709890863261) (lf 3408231) (lf 8560081976655523119240)) (node (lf 170427993702438) (lf 66527500738633) (lf 13423108168) (lf 170427993702438)))) (node (node (node (lf 1597587) (lf 4094124083) (lf 62129722662957) (lf 12215287862)) (node (lf 1253401) (lf 11806492703664571285536) (lf 70927023808625) (lf 1253401)) (node (lf 417827) (lf 14027448519) (lf 3391803) (lf 417827)) (node (lf 15906250925) (lf 1144036915530023070) (lf 3449251) (lf 15906250925))) (node (node (lf 11208417415) (lf 106115557138605) (lf 110621361574202983892762670) (lf 139650191573046)) (node (lf 4093911069) (lf 11953940561512800755716) (lf 3162371) (lf 4093911069)) (node (lf 8412526040113556504708) (lf 132506252353737) (lf 3195211) (lf 8412526040113556504708)) (node (lf 16040452263) (lf 6913040483) (lf 12080840728) (lf 16040452263))) (node (node (lf 110511187435657) (lf 69823350956079) (lf 9445818464107210014896) (lf 139651399532616)) (node (lf 8191210140627843072142) (lf 12101532526851584983048) (lf 3326223) (lf 8191210140627843072142)) (node (lf 8486285992611741450374) (lf 14967087323) (lf 3277151) (lf 8486285992611741450374)) (node (lf 132503030833321) (lf 130857454854310) (lf 12080889886) (lf 132503030833321))) (node (node (lf 10403111059) (lf 140200551866551) (lf 25233924200) (lf 16913399920)) (node (lf 88521357631633) (lf 5436448837) (lf 3227943) (lf 88521357631633)) (node (lf 385069) (lf 6510338127) (lf 3309933) (lf 385069)) (node (lf 104465954168998) (lf 66528037642281) (lf 1925283) (lf 104465954168998)))) (node (node (node (lf 4630585349) (lf 94905178124558541550665754) (lf 132507057823917) (lf 15033860192)) (node (lf 828750302635278472) (lf 9445602264933595480224) (lf 70926621089857) (lf 828750302635278472)) (node (lf 55528357437477) (lf 1712209) (lf 3326271) (lf 55528357437477)) (node (lf 15906349229) (lf 53332690051105) (lf 3187075) (lf 15906349229))) (node (node (lf 40134925950983) (lf 139101174472877) (lf 140203907735759) (lf 125357211287616)) (node (lf 990879889489084556) (lf 6912811079) (lf 3252619) (lf 990879889489084556)) (node (lf 30239321546759) (lf 22817767492) (lf 3178833) (lf 30239321546759)) (node (lf 1450033) (lf 13134568226422340206660) (lf 125354526933016) (lf 1450033))) (node (node (lf 95118293082253) (lf 69823216672799) (lf 1007667) (lf 16913268832)) (node (lf 53328528793629) (lf 8560262142083443769540) (lf 3227925) (lf 53328528793629)) (node (lf 22542605918217) (lf 6241869853) (lf 3375457) (lf 22542605918217)) (node (lf 132504104607889) (lf 1908841) (lf 125354929586206) (lf 132504104607889))) (node (node (lf 237593) (lf 140200551833759) (lf 2089087) (lf 237593)) (node (lf 106113677910169) (lf 7315628109) (lf 3522857) (lf 106113677910169)) (node (lf 1532077) (lf 6376087583) (lf 3260783) (lf 1532077)) (node (lf 106115288719541) (lf 132506789404841) (lf 17046986878) (lf 106115288719541))))) (node (node (node (node (lf 155655) (lf 101717107875993) (lf 893035) (lf 109962437656616)) (node (lf 100615582834835) (lf 35738221944865) (lf 14093889002892771967038) (lf 100615582834835)) (node (lf 123705863938201) (lf 14832738445) (lf 3326251) (lf 123705863938201)) (node (lf 3288703013) (lf 140202833862875) (lf 3482023) (lf 3288703013))) (node (node (lf 1105927) (lf 35738221912093) (lf 9298240007368015970476) (lf 16107602032)) (node (lf 972878685320454280) (lf 1613893) (lf 141304358904033) (lf 972878685320454280)) (node (lf 95119098552453) (lf 101553310987325458780586000) (lf 3178821) (lf 95119098552453)) (node (lf 7449468967) (lf 12987084341976316379168) (lf 3383707) (lf 7449468967))) (node (node (lf 92919001325703) (lf 1564735) (lf 1974385) (lf 13423370312)) (node (lf 10551816850933027127310) (lf 127007486189767) (lf 3416479) (lf 10551816850933027127310)) (node (lf 88859811120685952352403462) (lf 123709622395033) (lf 3408215) (lf 88859811120685952352403462)) (node (lf 35737416572945) (lf 1892455) (lf 100066027552796) (lf 35737416572945))) (node (node (lf 9961593105864873598982) (lf 106115691372719) (lf 2072805) (lf 139653278580836)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 3522847) (lf 53330676293661)) (node (lf 10920940892388331913224) (lf 139103322218715) (lf 3424613) (lf 10920940892388331913224)) (node (lf 1499191) (lf 66527500755017) (lf 1474723) (lf 1499191)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 1941739) (lf 131952670539816)) (node (lf 100615985488019) (lf 11806492703664705601568) (lf 1153061708313116862) (lf 100615985488019)) (node (lf 123708011454617) (lf 6375989319) (lf 3359031) (lf 123708011454617)) (node (lf 7315234829) (lf 140202833862815) (lf 3375481) (lf 7315234829))) (node (node (lf 10134560903) (lf 139101174472891) (lf 69826438291535) (lf 105565330604086)) (node (lf 120407194837147) (lf 6778626117) (lf 141304224686273) (lf 120407194837147)) (node (lf 125905424130181) (lf 132506252353743) (lf 3342663) (lf 125905424130181)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 86871619387416) (lf 16040468655))) (node (node (lf 110511187370117) (lf 35738356211759) (lf 111225898279994892218925104) (lf 2064579)) (node (lf 105014031999119) (lf 40136939708425) (lf 3383707) (lf 105014031999119)) (node (lf 127005875314855) (lf 1794139) (lf 3178845) (lf 127005875314855)) (node (lf 106114751783081) (lf 13208364209916567371814) (lf 16912711708) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 140200686117039) (lf 206716776947816) (lf 2064491)) (node (lf 53330676293649) (lf 1695949) (lf 3309861) (lf 53330676293649)) (node (lf 8560118005452542083208) (lf 139103322218653) (lf 3457383) (lf 8560118005452542083208)) (node (lf 170428463505446) (lf 66527500738601) (lf 15033720928) (lf 170428463505446)))) (node (node (node (lf 873787397950718084) (lf 8254890043) (lf 13429734148749316948012) (lf 12886376512)) (node (lf 2214797321) (lf 7121298999747529801888) (lf 70927023808609) (lf 2214797321)) (node (lf 1351843) (lf 14966972615) (lf 3326269) (lf 1351843)) (node (lf 11611185293) (lf 1843297) (lf 3473785) (lf 11611185293))) (node (node (lf 13356032135) (lf 106115557138589) (lf 140203907735783) (lf 13087801408)) (node (lf 6241394717) (lf 125907571875973) (lf 3187075) (lf 6241394717)) (node (lf 1368103) (lf 123709085524113) (lf 3244363) (lf 1368103)) (node (lf 12819226767) (lf 1876069) (lf 100065759117336) (lf 12819226767))) (node (node (lf 110512261177481) (lf 34638576148511) (lf 9445818464106941382832) (lf 125359358771296)) (node (lf 1318945) (lf 12101532530700077006856) (lf 3522833) (lf 1318945)) (node (lf 8486322024707295297670) (lf 122060556427418) (lf 3293535) (lf 8486322024707295297670)) (node (lf 132504104607917) (lf 1071984270166769830) (lf 100066161770526) (lf 132504104607917))) (node (node (lf 10335994003) (lf 140200551866527) (lf 8523833403) (lf 139654083887216)) (node (lf 106113677910173) (lf 6241787981) (lf 3260711) (lf 106113677910173)) (node (lf 876603) (lf 8523620447) (lf 3342701) (lf 876603)) (node (lf 104465954168982) (lf 132506789404901) (lf 16107462768) (lf 104465954168982)))) (node (node (node (lf 303109) (lf 12819341499) (lf 139104396091597) (lf 15302295652)) (node (lf 972865490711134344) (lf 9445602264933327044768) (lf 70926620958785) (lf 972865490711134344)) (node (lf 55528088969221) (lf 62128917192777) (lf 3350935) (lf 55528088969221)) (node (lf 15906218125) (lf 53332689952801) (lf 3219847) (lf 15906218125))) (node (node (lf 40134926016521) (lf 139101174472861) (lf 140203907735727) (lf 15772155968)) (node (lf 990895282853224602) (lf 4899528711) (lf 3260675) (lf 990895282853224602)) (node (lf 56628540153895) (lf 22952001606) (lf 3342673) (lf 56628540153895)) (node (lf 35737416622121) (lf 13134568226422340206628) (lf 16912678936) (lf 35737416622121))) (node (node (lf 918828891648401540) (lf 96114251527134608856825886) (lf 811059) (lf 139653010145376)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 3326229) (lf 35736342749209)) (node (lf 26940786647049) (lf 6510321741) (lf 3490145) (lf 26940786647049)) (node (lf 3959873587) (lf 66527500755045) (lf 16912728094) (lf 3959873587))) (node (node (lf 204805) (lf 140200551768223) (lf 69827243663455) (lf 204805)) (node (lf 123705863954585) (lf 15906513101) (lf 3195179) (lf 123705863954585)) (node (lf 1925293) (lf 8523604047) (lf 3285391) (lf 1925293)) (node (lf 101717107974313) (lf 128108608430249) (lf 12080971816) (lf 101717107974313))))) (node (node (node (node (lf 1161947396767268868) (lf 106115288703145) (lf 909419) (lf 123156577386536)) (node (lf 87421443301511) (lf 70922862469153) (lf 140754603065566) (lf 87421443301511)) (node (lf 123705863938193) (lf 15906480269) (lf 3227955) (lf 123705863938193)) (node (lf 7315267629) (lf 123710025195679) (lf 3359091) (lf 7315267629))) (node (node (lf 4764803079) (lf 1423171021246398492) (lf 9298226494919463764140) (lf 16644472952)) (node (lf 10404368998033204142098) (lf 5167980613) (lf 141304358904001) (lf 10404368998033204142098)) (node (lf 125905692598437) (lf 101553901350691461298487312) (lf 3227973) (lf 125905692598437)) (node (lf 7449600047) (lf 9445746397716005191888) (lf 3441023) (lf 7449600047))) (node (node (lf 110511187370119) (lf 35738356244535) (lf 111225898279995991999184976) (lf 15033983072)) (node (lf 10551960982613844549658) (lf 127007083520135) (lf 3449251) (lf 10551960982613844549658)) (node (lf 100617059377319) (lf 136354476007624) (lf 3424599) (lf 100617059377319)) (node (lf 62126769446953) (lf 56631493189671) (lf 105563585773596) (lf 62126769446953))) (node (node (lf 87420906365063) (lf 106115691372703) (lf 2072757) (lf 16913317990)) (node (lf 35736342700049) (lf 647245) (lf 3326241) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 3457381) (lf 6789194545579406164104)) (node (lf 1396149973036711974) (lf 66527500754985) (lf 12886237248) (lf 1396149973036711974)))) (node (node (node (lf 1597575) (lf 9150449853405433594024) (lf 1958123) (lf 16912810024)) (node (lf 100615985488007) (lf 96718788228421268288176160) (lf 140203706269886) (lf 100615985488007)) (node (lf 303139) (lf 7449731143) (lf 3506487) (lf 303139)) (node (lf 11879686309) (lf 140202699612319) (lf 3408249) (lf 11879686309))) (node (node (lf 11208302727) (lf 103916399665309) (lf 110620845065368920025317422) (lf 123157516910646)) (node (lf 4093878299) (lf 5167947781) (lf 141304224555201) (lf 4093878299)) (node (lf 99517413499013) (lf 123709085556937) (lf 3490121) (lf 99517413499013)) (node (lf 12819226791) (lf 9445746397715736690848) (lf 10939990040) (lf 12819226791))) (node (node (lf 110512261111941) (lf 35738356211743) (lf 132507192107217) (lf 17047249022)) (node (lf 8191075032088930599054) (lf 57729259986953) (lf 3178761) (lf 8191075032088930599054)) (node (lf 127005875364007) (lf 6376104027) (lf 3342685) (lf 127005875364007)) (node (lf 132503030849705) (lf 13208337187768711561254) (lf 139648446742556) (lf 132503030849705))) (node (node (lf 1204243) (lf 140200686117023) (lf 206716776947816) (lf 2064619)) (node (lf 87046201075363972919820312) (lf 1794253) (lf 3326245) (lf 87046201075363972919820312)) (node (lf 8560118009301034123400) (lf 1826911) (lf 3506535) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 57731139051561) (lf 15302156388) (lf 105015642742935)))) (node (node (node (lf 1089541) (lf 4228341811) (lf 13429720636300764741676) (lf 1597620)) (node (lf 153933775577096) (lf 9445602264933595545776) (lf 70927023808577) (lf 153933775577096)) (node (lf 1368227) (lf 16040714383) (lf 3211583) (lf 1368227)) (node (lf 15906218149) (lf 53332690051153) (lf 3506553) (lf 15906218149))) (node (node (lf 1122313) (lf 139101174472885) (lf 132507192058063) (lf 109964048269376)) (node (lf 51131384602653) (lf 1630279) (lf 3195139) (lf 51131384602653)) (node (lf 30239724216359) (lf 132506252353681) (lf 3293515) (lf 30239724216359)) (node (lf 16040583343) (lf 59930162520133) (lf 105563317338136) (lf 16040583343))) (node (node (lf 110512261243017) (lf 69823216705591) (lf 9445818463007429755056) (lf 126458870415456)) (node (lf 18144022470673) (lf 114912455614601) (lf 3178773) (lf 18144022470673)) (node (lf 1384489) (lf 1810525) (lf 3318163) (lf 1384489)) (node (lf 106114751733905) (lf 127558852591782) (lf 105563719991326) (lf 106114751733905))) (node (node (lf 204819) (lf 105015642808479) (lf 13946306040904549089338) (lf 16913465464)) (node (lf 123705863954589) (lf 6241755205) (lf 3309863) (lf 123705863954589)) (node (lf 10994736881380318609442) (lf 6510338079) (lf 3211631) (lf 10994736881380318609442)) (node (lf 101167352037526) (lf 128108608659625) (lf 2064419) (lf 101167352037526)))) (node (node (node (lf 565253) (lf 12819325083) (lf 139104396091565) (lf 15436513382)) (node (lf 972878685320454294) (lf 9445602263833815416992) (lf 141304359002353) (lf 972878685320454294)) (node (lf 10773096719422698307588) (lf 62127843385361) (lf 3440961) (lf 10773096719422698307588)) (node (lf 3288719399) (lf 70925010329633) (lf 3309947) (lf 3288719399))) (node (node (lf 40134926082057) (lf 103915996946589) (lf 140203773452495) (lf 131954281152576)) (node (lf 990895282651873420) (lf 6912860231) (lf 3293443) (lf 990895282651873420)) (node (lf 56627600613383) (lf 22952001606) (lf 3375445) (lf 56627600613383)) (node (lf 62126769446959) (lf 13134550210374361710628) (lf 139648178307096) (lf 62126769446959))) (node (node (lf 918828892453732493) (lf 106115691405495) (lf 203417839222834) (lf 126459138850916)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 3522841) (lf 53328528793625)) (node (lf 10920940892388331929636) (lf 6510321693) (lf 3514795) (lf 10920940892388331929636)) (node (lf 3691405331) (lf 57731273498697) (lf 139648580960286) (lf 3691405331))) (node (node (lf 237573) (lf 9371806279240076607646) (lf 69826438225983) (lf 237573)) (node (lf 106113677910161) (lf 14832738501) (lf 3244331) (lf 106113677910161)) (node (lf 1532079) (lf 6375989279) (lf 3309935) (lf 1532079)) (node (lf 101717107974297) (lf 132506789388457) (lf 100066832859176) (lf 101717107974297))))) (node (node (node (node (lf 1335429) (lf 106115288703129) (lf 876643) (lf 125355600674856)) (node (lf 100615985504407) (lf 11806208975238779502624) (lf 140754603065534) (lf 100615985504407)) (node (lf 123708011454621) (lf 1695823) (lf 3277107) (lf 123708011454621)) (node (lf 4094009381) (lf 140202833862863) (lf 3391859) (lf 4094009381))) (node (node (lf 4764852231) (lf 106115557187765) (lf 1957999) (lf 2064564)) (node (lf 87421711769747) (lf 6778593349) (lf 141304358772929) (lf 87421711769747)) (node (lf 99517145063557) (lf 123709085573321) (lf 3227975) (lf 99517145063557)) (node (lf 11879702695) (lf 8302034753247350751392) (lf 12080775184) (lf 11879702695))) (node (node (lf 110510650499205) (lf 35738356244511) (lf 111225898279995991999184944) (lf 15436636262)) (node (lf 88521357615255) (lf 1646665) (lf 3514795) (lf 88521357615255)) (node (lf 127005338443943) (lf 136354476007576) (lf 3490135) (lf 127005338443943)) (node (lf 62125695639569) (lf 61029808136231) (lf 123155772080156) (lf 62125695639569))) (node (node (lf 113810124955783) (lf 140200686117047) (lf 1876149) (lf 139653412798566)) (node (lf 53328528744465) (lf 745551) (lf 3178789) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 139103322218701) (lf 3359079) (lf 8560118009301034123428)) (node (lf 170428463505458) (lf 66528037642341) (lf 1597603) (lf 170428463505458)))) (node (node (node (lf 1335443) (lf 9150418326558640242840) (lf 62129722662989) (lf 139649252048936)) (node (lf 711652314142883974) (lf 11806492703664705503264) (lf 2105473) (lf 711652314142883974)) (node (lf 319523) (lf 7449862223) (lf 3522871) (lf 319523)) (node (lf 12685025453) (lf 140202699514015) (lf 3424633) (lf 12685025453))) (node (node (lf 11208351879) (lf 139100906021021) (lf 110621361578709332567638062) (lf 16912924726)) (node (lf 6241361947) (lf 6778560517) (lf 141303419248833) (lf 6241361947)) (node (lf 8412490009117514285188) (lf 132506252353741) (lf 3162443) (lf 8412490009117514285188)) (node (lf 11745419407) (lf 9445746396616225063072) (lf 92369177608216) (lf 11745419407))) (node (node (lf 92919001391241) (lf 69823350956087) (lf 9445818464107210014928) (lf 16913072200)) (node (lf 8191210140627843104918) (lf 12101532530700077023300) (lf 3227913) (lf 8191210140627843104918)) (node (lf 6715398561535624495238) (lf 8255168603) (lf 3211615) (lf 6715398561535624495238)) (node (lf 106114751766697) (lf 130857454854342) (lf 92369580261406) (lf 106114751766697))) (node (node (lf 417811) (lf 105015911309471) (lf 25233981561) (lf 17047576702)) (node (lf 88521357631641) (lf 1053962173398220994) (lf 3211559) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 6510338139) (lf 3178861) (lf 8560118009301034107016)) (node (lf 855785096552431766) (lf 66528037642313) (lf 15436374118) (lf 855785096552431766)))) (node (node (node (lf 73733) (lf 8254906427) (lf 139104396091621) (lf 13423247432)) (node (lf 88520954929289) (lf 9445602264933595545760) (lf 70926621089889) (lf 88520954929289)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3244351) (lf 1351717)) (node (lf 12684992653) (lf 70925010329693) (lf 3539321) (lf 12684992653))) (node (node (lf 22541666164743) (lf 106115557073053) (lf 132507192058031) (lf 123158187999296)) (node (lf 846764701413228684) (lf 5302198343) (lf 3227907) (lf 846764701413228684)) (node (lf 56628003282983) (lf 761925) (lf 3342667) (lf 56628003282983)) (node (lf 16040452239) (lf 55531981545509) (lf 123155503644696) (lf 16040452239))) (node (node (lf 86321394720901) (lf 69823216672815) (lf 1007715) (lf 131956428636256)) (node (lf 35736342749213) (lf 128107132035209) (lf 3195157) (lf 35736342749213)) (node (lf 26940786663461) (lf 6510321755) (lf 3342687) (lf 26940786663461)) (node (lf 132504104607913) (lf 1071984270166769830) (lf 123155906297886) (lf 132504104607913))) (node (node (lf 237587) (lf 140200551833775) (lf 1153060608667254972) (lf 17047715966)) (node (lf 88521357598865) (lf 7315497029) (lf 3326247) (lf 88521357598865)) (node (lf 1433773) (lf 8523604059) (lf 3244399) (lf 1433773)) (node (lf 104465886920854) (lf 132506789404873) (lf 2064547) (lf 104465886920854)))) (node (node (node (lf 11074117765) (lf 104466222637210) (lf 132507057627309) (lf 1474667)) (node (lf 972878684850667656) (lf 1614019) (lf 141304359002337) (lf 972878684850667656)) (node (lf 10773348923200854310916) (lf 62128917192721) (lf 3522881) (lf 10773348923200854310916)) (node (lf 4228259887) (lf 12986944728738600452128) (lf 3416479) (lf 4228259887))) (node (node (lf 79791760533807327459983364) (lf 139100905906333) (lf 140203773452463) (lf 16913006656)) (node (lf 990895282853224588) (lf 6912794631) (lf 3326211) (lf 990895282853224588)) (node (lf 56628540203047) (lf 2801758) (lf 3391829) (lf 56628540203047)) (node (lf 35737416605737) (lf 13134568226422339960868) (lf 86871887822876) (lf 35737416605737))) (node (node (lf 17043571204103) (lf 106115691405471) (lf 2072825) (lf 131956697071716)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 3326235) (lf 53328528777241)) (node (lf 10920940888539839889416) (lf 6241755165) (lf 3375461) (lf 10920940888539839889416)) (node (lf 11289668611578869858322) (lf 57731273498665) (lf 11275624488) (lf 11289668611578869858322))) (node (node (lf 1243008891927805956) (lf 1581121) (lf 14093889002893577404478) (lf 1243008891927805956)) (node (lf 123708011454623) (lf 15906480325) (lf 3260715) (lf 123708011454623)) (node (lf 1053944579064430754) (lf 8523603999) (lf 3342703) (lf 1053944579064430754)) (node (lf 106115288719529) (lf 128108474212521) (lf 105564391079976) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78223ac40908e9 0x782096c12d047a 0x9ac0bf4679824e 0xfec16e426184c2) (w 0x15862cf85608cf7 0x142a33ec5a30a81 0x11640f3450b8b46 0x131c2d2850d0902)) (q (w 0x13162a28547098a 0xcfa263c5a30b41 0x13ca262c37f098a 0x105c30d44f38af6) (w 0x19d220bc6230c4e 0x176a286c46108ca 0x151e32c863f01fe 0x17fa2d0c0fb0141))) (q (q (w 0x5fa2d2c209040e 0x189a12fc25f04d2 0x3e42eb426988be 0x161422e45ff8216) (w 0x125424045858996 0x1a0621984868cff 0x14fa341c27903e5 0x52c1ea46858b3e)) (q (w 0x156e2ae855a8d0f 0x16942d782050b69 0x18d41a186368d13 0x19441a1865a8d17) (w 0x1a3e0e7817e8d1b 0x332348c1d70539 0xcc41d740cd81de 0x9a623082688d27)))) (q (q (q (w 0x1694309820b0bf5 0x14042aa853488c3 0x189234ac17505d2 0x1a5e232862588be) (w 0xa6a34cc12103c1 0x140a34dc0f904da 0x172a281c1750982 0x80c308469d88ca)) (q (w 0x7f42fe469f8bf6 0x5fa2fec69f0412 0x9c40bf469f831a 0x1864085861284e3) (w 0x40c07785d68d43 0x44c08a816a8d47 0x14742c8858e8d4b 0xa3c236c46d0a3b))) (q (q (w 0x159e2d185668b1f 0xeb2280c50102e9 0x113a353c0fb0716 0x52c0fa42ff85fe) (w 0xd4417e82ee8d53 0xbf61d683af0626 0x5ba189c1d102dd 0x11521a8c1cf0242)) (q (w 0xcfa355c41d03a2 0x1564265c4cb0a82 0x5bc0ca84508d5b 0x75c0b641958802) (w 0x8ec14e46af8802 0x14404d46b18202 0x13f42c484b68d67 0x162429946b5800a))))) (q (q (q (q (w 0x1ae61b9833a8d6f 0x8be117823f02fd 0xce211fc4c1097d 0x18d225fc4c30a7e) (w 0xbba260c639054e 0x114c2288311083e 0x64422743118542 0x130e227842508a6)) (q (w 0x1372296c55d0a59 0x8dc12f44dd8992 0x1576079829d0536 0x170231ac2a70671) (w 0x12dc002463980f2 0x69c14a44b78972 0xbec21244b9835a 0xb4235dc45108a6))) (q (q (w 0x186a35ec03d07da 0x13e235fc617054e 0x132428744f98992 0x143e0a3817e8993) (w 0x5d235ac6b502e9 0x14cc17444fd89fa 0x1b06113817e8a67 0x8b611e822d02fd)) (q (w 0xd4a2c0c5830b01 0x1202055c38d0156 0xd6c19c435388b2 0x12cc25880048903) (w 0x12ce12681ea8963 0x1232361c2790919 0x96426246c584e6 0x131601a809884b3)))) (q (q (q (w 0x1a0a363c0550145 0x8c436046c9810e 0x57627c815c8d83 0x11422afc5a30abd) (w 0x23a17dc45305f6 0x2fa365c00f0016 0x6340f0405980b2 0x19b436046cd853a)) (q (w 0x8dc0bf46c1846a 0x10cc31142298452 0x1b461c584888d9f 0x8a2369c59f0ad1) (w 0x1b5614d829d04c6 0xebe1b3832d075d 0x15aa2b1c5910ac5 0x1b4c29f456b8b06))) (q (q (w 0x1b4e02580a28a7f 0x1b5e33b837f0bb5 0xf522b2c5830ac9 0x19f42c54583856a) (w 0x11ac36dc33f0db3 0x1b7e054821e8dbb 0x1502370c26703e1 0xa9c1a083bd0abe)) (q (w 0x1a7a2afc3b10572 0x6ac243469f8352 0x12371c2610536 0xec169423f847e) (w 0xfc41f5865e8077 0x21c36b86dc8cbf 0x9c613b82708dcb 0x138419c80af0189)))))) (q (q (q (q (q (w 0x15142d185910a7a 0x316153833f0a82 0xf2a2a0c1b103e1 0x148428f43cb8762) (w 0x15160d381ee8a3f 0xf322c8c27103e5 0x1b9e15c85a38762 0x71e2d481c70ce1)) (q (w 0x1ba607f825f0535 0x1bae11c822b02fd 0x5de0bb817d0481 0x5f613185450535) (w 0xa3a120c52109c5 0x1492131c46f0a3a 0xa3e15882e90d6e 0xa72271c4990ce1))) (q (q (w 0x19da28ec23103a6 0xa9c33045258922 0x64c09745458c9e 0x110200fc113003e) (w 0x4540a7412f881a 0x54e08a8152829f 0x10820a8c11502a1 0x102c211440d8816)) (q (w 0x102e20584248843 0x1b22098c1130261 0x44c34f442383fa 0x10562018414884b) (w 0x50a209c4030825 0x43c0a04143821e 0x44608881de821f 0x10ba08ec10d0239)))) (q (q (q (w 0x10142184141880a 0x10b6202842c83bf 0xd42086c10d023d 0xf74373411f840a) (w 0x6560e8819486a3 0xc4214fc29f05f9 0x12f4002417b82f6 0xc4625a800485fb)) (q (w 0x5d2002c4bb0009 0x13fc0ba442f89f6 0x10c6282811082eb 0x442220c5070221) (w 0x144410c41118a12 0x12d629782e88433 0xba225dc53105d1 0x14dc17444bd8a6a))) (q (q (w 0x11762c3845c85d3 0x86223ac59d08e9 0x167c22e42198b3e 0x134e29084d288bb) (w 0x135a25ac5990969 0x166c18844d78b36 0x10be2cd842e8623 0x133a25dc59b0975)) (q (w 0x162426c44cf8b12 0x13a62c484e889b3 0x149a278c58909e1 0x162421844fb8b12) (w 0x13fe2bd85788863 0x5d2002c57b0009 0x155429441758af6 0x141e2aa85528a0b))))) (q (q (q (q (w 0x12f217ec55505f9 0x146c28c44bd8aaa 0x134628d84d08a13 0x137a276c51b09d9) (w 0x146c27b44df8a36 0x136e28d84da89ef 0x1392288c51b0a25 0xa8400944e58a36)) (q (w 0x144e30080128543 0x4a28cc6430025 0x192c009451b8c66 0x149e32680128a43) (w 0x4a294c6490025 0x1914009452f8c8e 0x4e30a80128a63 0xbba008c01105dd))) (q (q (w 0x2417745358bce 0x3600682ee8013 0x144a177c5f10a69 0x17a428c45138bbe) (w 0x146e2f2851a8a33 0x149a290c5f70a41 0x17cc29445278bf2 0x14be2f7852e8a53)) (q (w 0x4a298c5eb0a61 0xf742af40138bc6 0x11b6236829087bb 0x3229ac24d03cd) (w 0xb8229bc383070e 0x1a52170c3310802 0xef4201818505ee 0xae430e45538776)))) (q (q (q (w 0x10cc22845558c2e 0xde425e455f87f2 0x10a430e457986fa 0x7242c744298c46) (w 0xf9c30d457b8932 0xf9c33945878c46 0x125433b45898cc6 0x19841f386708b1f)) (q (w 0x185c1f4861a8b33 0x19841f4864e8b37 0x167e135829a8b3b 0x7e0f0801f017d) (w 0x1ad22f2c13b0795 0x101422345e783b6 0x15c420a45ef8806 0x7740f34415897a))) (q (q (w 0x18c413685d28be3 0x99413385dc8ba7 0x4428d45d38ba6 0xb4a28dc009001a) (w 0x149a2fcc03d054e 0x149e3378009001a 0x11e02b804700d5 0xa62300c4a10911)) (q (w 0x7e40f9461584da 0x18ce01b80948c63 0x190e204840508fd 0x100c25a856f0825) (w 0x1852322c1850adf 0x741df4615894a 0x6160c284128c8f 0x1212324c2790911))))))) (q (q (q (q (q (q (w 0x3cc30a464b8866 0x6840ce83ca8c2b 0xeec2b285928c9b 0xf222b2c3b108e2) (w 0x172a34fc30b061e 0x165a35ac2350466 0x10cc22946b789ba 0x191e08d86468dcf)) (q (w 0x1bb617a82f9077d 0x1bbe2998075096d 0x19fe12484730cfd 0x18f2378c4650cd5) (w 0x19ca31ec49d0942 0x18f631e86410956 0x19c431f84a50ced 0x1ad40f0463d8c7a))) (q (q (w 0xbe41dc46f383f2 0x17d623285f48deb 0xce237bc01b02bd 0x17dc36046f985e2) (w 0x126c23646fb846a 0x146e31d851a8dfb 0x18fa31dc2f1097d 0x101c1dc46ff8936)) (q (w 0x11cc23f44078806 0x1c0e21c84848e03 0x12222b5c56b0b25 0x6fc280470584da) (w 0x9c424447078376 0x74c13084868e13 0x3f414c470b894a 0xc341e640fd83b2)))) (q (q (q (w 0x4ec1d883df0bca 0x19bc0088526879b 0x4400685288a4f 0x6c40a745298cd2) (w 0x7c20d8c3d5079e 0x156c2ca43d5828a 0xe2419383ac8cdf 0x98411886cc8713)) (q (w 0x119430646cd894e 0x1c2e219870a8e1b 0xb60fa802d013d 0x182a1d0c6ad0741) (w 0x8a2305c60707ce 0x28a356c2370dc6 0xac2015c09d0056 0xb4a158c4b10a46))) (q (q (w 0x6d42a044c5898a 0x5360a686e08a47 0xa5c24581ab0451 0x15062ae80f304da) (w 0x11522aec67d0681 0x4fc2f346e38662 0x4fe0f581e70be2 0x11ba2f3c3310759)) (q (w 0x1c3e1a086d98db2 0x1092348c2050d21 0x109614e8297043a 0x79c237850b0b15) (w 0x1c4e21d848a8e23 0x3661ba80d90741 0x1b421d0c58b08dd 0x162c23846d184da))))) (q (q (q (q (w 0xcd41d547158cfa 0x1c1238bc4a9066b 0x75c34d47058942 0x109621281e08e33) (w 0x1c6e094820503c1 0x162a38ec7150681 0xe3c245471f8aba 0x10e4004438f8872)) (q (w 0x1ace07b86b28e43 0x3de07b804f0131 0xb42391c1070755 0x116438847258a5a) (w 0x1c4612f829288b3 0x1c9e256810b0751 0x1ca608382330175 0x1082395c3eb08e1))) (q (q (w 0x163423844218336 0x714224472d8d0a 0x1cc608080ba8e5f 0xb2171c33105c5) (w 0x15ac235402d8112 0xd0c02a80a08ad7 0xe1e1c387028143 0xa2a381c2170511)) (q (w 0x9e40fb4733842e 0x1b7e13986de83ef 0x5b2347c1cb0d1d 0xba239ac147039a) (w 0xf5a39bc2f9069a 0x95c34a43d78866 0xcb4006425584aa 0x86c0bf4739864e)))) (q (q (q (w 0x19a400485288e77 0x19a636c833e8a53 0x4ba36cc3f50d0d 0xa5a0dbc1b7062a) (w 0x80413384a70d5a 0x7a40148340862b 0x165c2c584c90cfa 0x1cf61bf86688d5b)) (q (w 0x1cf239fc18f02c9 0x1c4047473d892a 0xdfc19f47418292 0x123c1b686dc8e87) (w 0xa5a3a2c487091a 0x126c237474781f2 0x1d2e10480f68e93 0x1d3625284330d75))) (q (q (w 0x262388c0f90e21 0x1b623a7c0890086 0xd0c3494751856a 0xc140cd840c8d27) (w 0x10361a186c68337 0x27404c80550689 0x17862fa85e0868b 0xea22fac20b0e8d)) (q (w 0x26a363c0fb0716 0xc14210474780aa 0x1d4e24e86808843 0xf2a2d1c3db0b45) (w 0xfe439a475587b6 0x1cc611987308e6b 0x1d3a39bc4030e6d 0xf6c2b2474f8406)))))) (q (q (q (q (q (w 0xfb61f685f88acb 0xc52201c4030829 0xf7c2f243158202 0x1056179863a87bf) (w 0x17961f283eb0cb9 0xd5e1ab835b05d1 0x2fe23b819b017d 0x101427e84110281)) (q (w 0xac20cdc5e10aee 0x127c24242b18bc2 0xcd625183348aef 0xea41d583310691) (w 0xec415c83c88bf3 0x149629286708793 0x176a31dc2bb0681 0x16ec31786770846))) (q (q (w 0x5240b5465d8c4e 0xfac30747578086 0x19be33783a28c1f 0x153c1c0475988d6) (w 0xae41a0475b8976 0x1d7e0ee81e88ebb 0x1fa3b0c1a303bd 0x13562f084b109aa)) (q (w 0x4323b1c2090689 0x1c5419f410d8306 0xdd41b985dc8e2b 0x1d9e21f848c8ecb) (w 0x14c604280810a61 0xeaa3b4c4970ce1 0x1b821b4c32f06d2 0x1cea370c1ff0296)))) (q (q (q (w 0x2e405d81b3032e 0x1a5205cc0cf019a 0xef41dd82f70822 0xde419f40cd8bc2) (w 0x6ce22c847e819f 0x8fc22cc52b0581 0x254012873b80f6 0x1cea3b5c5e100ea)) (q (w 0x3040f585f10052 0x137433e83410ed6 0x1c542cb858b0992 0x1a52060c5e108e2) (w 0x1cee2f0837706f6 0x2523b5c49f0c91 0x17842a9476d81b6 0x12c62f084b08aa7))) (q (q (w 0xc42002c5e10009 0x178411f43118bc2 0x12de2f084b6847f 0x140217ec5e105f9) (w 0x178428145018bc2 0x13f62f084fc8a07 0x5d2217c5e1085d 0x178434a41758bc2)) (q (w 0x1c1e2f087068d2b 0x4fa377c5e10ddd 0x178412a413f8bc2 0x10c0a4816c84ab) (w 0x52c1fa83d08bc3 0x1dbe11f82e887eb 0xa2c14882450e0d 0x143e08a850e8523))))) (q (q (q (q (w 0x6460cc81910531 0x1dc61b8836f0a65 0x12320d0c1a10859 0x126431f477384e2) (w 0x1dde1f983d08eeb 0x188631084650cd9 0x19b629984fb0581 0x576395815d0b2d)) (q (w 0x5823bcc13b03d5 0xad41e9477b8276 0x1dfe1b984ca8efb 0x1b7222cc23f08b1) (w 0xcf23c0c49306e6 0x124c36e433d856a 0x1e1615a870e8f07 0xcf61e7836d0679))) (q (q (w 0x7aa3c3c2b50681 0x7923c4c5970992 0x162c26484c706a6 0x21c2d043538b2e) (w 0x7ba3c5c0550686 0xeea3c6c203010e 0x14aa3c7c1870312 0xafc1a04791847e)) (q (w 0x165c26487788f27 0x1e561b6833e8ef3 0x1e2609d824f0f11 0x1e5e08c81bf02c5) (w 0x1e6608d82af0779 0x4f609e82bf0b45 0x112a3bfc77f0b15 0x12da207c40f082a)))) (q (q (q (w 0x122a3cdc4fd0272 0x7ec0f9479d8486 0x1e7e012834083e7 0x112a3d0c029047d) (w 0x92428047a385e6 0x4cc0f547a584a2 0x1ea61ba84ca8f4f 0x152e25a854b06c1)) (q (w 0x5823d5c1190a01 0xb0401287ad8052 0xc3c18484488f5f 0x1ece072857a8f63) (w 0x1ed623682230f49 0x111c20a84110e75 0x924128847d0892 0x46c0b142498bde))) (q (q (w 0xe2c3b5411b802e 0x98c058828884a3 0x1ede23286708bdf 0x16ea3dcc46509c5) (w 0x119431747bb88ca 0x1efe3c9823e8f7b 0x54215fc2bf0e1d 0x9e4068802f035e)) (q (w 0xa22017c0f503ee 0x54608882150422 0xaac19c87370771 0xd04185834f0a66) (w 0x16342b08685067e 0x1024238858b0cfa 0xbf425b81510b0a 0x19f42cb851f0f7e)))))))) (q (q (q (q (q (q (q (w 0x1d403d84710b16 0x19920a8c3b1057e 0x1bd419c41af88ca 0xbc2ed46f58556) (w 0xbe2e5862f0b1e 0x170c2e681f70b7d 0x584099802f06d6 0x34c06d80930756)) (q (w 0x44410a8211050e 0x125424784f90a3e 0x14cc15e855c805f 0xcc401740db869e) (w 0x7de2328658805f 0xdb406d8585005e 0xec437a85970996 0xbf42c686850ac2))) (q (q (w 0x159c09e807b096e 0x1e40d784710b16 0x11042c2402f80ea 0xbc06dc40902e6) (w 0xec403a807b000a 0x11c42c58567027a 0x1194330402f835e 0x168c186814082e7)) (q (w 0x6142b281570796 0xc3632685730afe 0x140417483770cfd 0x55c1e584050856) (w 0x15cc18681850aca 0x6ec0df87bf05fa 0x159c33e830d827a 0x1d403d858b098e)))) (q (q (q (w 0x1a142b083b10dea 0xcfa204c4710b1a 0x12dc06d85330d3e 0x162b3867d000a) (w 0xb7c16e8331068d 0xbc232854481b7 0x1c84290402f8766 0x22c04682790916)) (q (w 0xda4232862f0b1e 0x173216fc621091e 0xb7c2e185cb0ed6 0x11942ed42df892a) (w 0xbc0fb82df068f 0x854108828701a6 0xd3c19c85850222 0x147c265836d069a))) (q (q (w 0xd2c17e83c30b2e 0x1e40a88005019e 0x1ec2b3813d00ea 0x163434285610dea) (w 0x11c42c5867d0762 0xc32017c4430812 0x1ee40a88211838a 0x1a141d886f5005e)) (q (w 0x159c33e858d0ac2 0x1ec238858b098e 0xdc3d6402f80ea 0xb0216fc23f0682) (w 0x1eba186c3410616 0x14ac19f83410616 0x19f42cb84f905be 0x1d403d84710b16))))) (q (q (q (q (w 0xba41a6833e8813 0x105420386bd056e 0x10241f682a70c6a 0x1a142cb84f905be) (w 0x162c33e858d0ac2 0x1ec23885950a5a 0x128c245442b80ea 0x19dc219838b04f2)) (q (w 0x1d4a1c5c62f0bb6 0x11941c5444184f2 0x110432a438b835e 0x18b42eb86590cb6) (w 0x684380438b8716 0x110624a87a506f6 0x8fc295830d0e29 0x1ec238858b0cfa))) (q (q (w 0x115c23f430d80ea 0x15fc17481a10dea 0x131c2c685610d0a 0x1bd425d41a18b16) (w 0x10b410c857508b6 0x140c052870108e6 0x158434281a109be 0x190c2c584c70b1a)) (q (w 0xa04141838b06ee 0x1db404a830b050a 0xc3401b833f0682 0x131c33e859709ba) (w 0x1d403c84710b16 0x10ac0dd81bf0886 0x8fc29d8324814b 0x105435e82bb056e)))) (q (q (q (w 0x163405283ed054e 0x1ec23885950a5a 0x10ac0e1844300ea 0x101c1a686ee814b) (w 0xa9c31a82bb082a 0x16342b0868507da 0xc2c03d85950a5a 0x10240e287b68343)) (q (w 0x162c33e83410342 0xbc052871508e2 0x54437a8210805f 0x16342b086850762) (w 0x162c26385670cfa 0x126c03a807b08e2 0xdc01e8458814b 0xcfc1a0809506e2))) (q (q (w 0x162c33e859709ba 0xbc05280e908e2 0xbe386807500f6 0xf7c3af84050edd) (w 0x4642b2403d8276 0x93c202819b09fa 0xf7c25b82450496 0x162c2b3813d0ef2)) (q (w 0xc2c0d08458814b 0x5820a8c07500f6 0x4e401b81eb0502 0x1d405281510c66) (w 0x13e426e84c900f6 0xcfc1a0830b0b2e 0x296238858b0cfa 0x1c3209fc24b027d)))))) (q (q (q (q (q (w 0x442017c02f014a 0x994318419b842a 0x846317863f0bb6 0x57c0b1819d0285) (w 0x19dc25382968287 0x67632c86b50a8e 0x18fc2e9862f03f2 0xdbc067837708ca)) (q (w 0x1bd403c8075000a 0xbc1d8813d0f32 0x19f42c685610d0a 0x1c54238858b0ace) (w 0x8561858340800b 0xd040afc02902bd 0x5441a04219806e 0x19f42cb84f90432))) (q (q (w 0x119431f42818b16 0x18ba142c02f0507 0x45c14284650de6 0x1c5400280790502) (w 0x33c12d400588e2 0x11f417481db0a2a 0x1bd40f48311034a 0x4f43bc83df0f7e)) (q (w 0x165c26483b10276 0x159c2c685610d0a 0x19f419f83410616 0x1d403d84710b16) (w 0x1cec28a825a8503 0x3040cf86f5085e 0x116c0ed81610232 0xdc10c82bb03d6)))) (q (q (q (w 0xa040a881390d5a 0x1a142cb84f90992 0xd04185858d0ac2 0x11c42c5867d067e) (w 0xbc00286f10503 0x17e405f40058e1a 0xbe08384ad06d6 0x175a142c7050b9d)) (q (w 0x862186c0f3020e 0x13b416f823f021a 0x86623a8584821b 0x4e417482a508b1) (w 0x1e240d981eb080a 0x13241bb8495049e 0xd0418584c70b2e 0xc96238858b0cfa))) (q (q (w 0x11941c5c4670a89 0x119432743ed858e 0x194c0178660880f 0x119c0b9442b8b92) (w 0x11f60d2825a88af 0xac2002c00508ad 0xe8a00cc0190596 0x1ed413142b18df2)) (q (w 0x1864128862888af 0x94630885d10c4e 0x186c23fc4630c4d 0x33c1bb825089bf) (w 0x1db42208250819f 0xdc0df81c50e0e 0x8fc3df82df0aea 0x187c17484bb097a))))) (q (q (q (q (w 0x34c38b40cf819e 0x71404a85a70c46 0x54420480370386 0x68406786f50762) (w 0x189c1b583410616 0x1a142cb84f909ba 0x131c33e858d0ac2 0x18e41b684710b16)) (q (w 0x296052861900ea 0x189c017c23b005d 0x11a41d980a50c26 0x186431c836d0122) (w 0x1ec002871509be 0x33e231861a814b 0x189a0a8c2ab0901 0xa0430985d30c02))) (q (q (w 0x12dc01b809501d2 0x11c42cb84dd0ee2 0xdcc314837506da 0x1c5430f807500f6) (w 0x11c42c6868502a2 0x3a424d8758806f 0xa5c324820e82a3 0x9b4079823b0942)) (q (w 0xbc40a886130c4e 0x43417483570672 0x18e403d8075006e 0x13e430f85d10c52) (w 0x19f42c686850b2e 0xdd41b684710b16 0x1c541b7837306e2 0x29400284690122)))) (q (q (q (w 0x2962538488806f 0x1601b80050bf5 0x16c2079c4630c0d 0xa0c309410d8f76) (w 0x83e25185f88343 0x5042b281570795 0xb620a0c1c50c8a 0x1b1a0abc3f70662)) (q (w 0x1a2c32085d5093e 0xb6624c872e8503 0xd0c04e42df8c46 0x81c119801e8813) (w 0x11060fe81f4803f 0x120632e846504a1 0xaa615482b70edd 0x13b611a84ad0539))) (q (q (w 0x19dc2ed84a70d35 0x13b6103810b09da 0xaf615e81370d29 0x12f4336857d0281) (w 0x119432e41418376 0x11d410987028377 0x7e080801e8427 0x140e08684650b96)) (q (w 0xd7c3b745478506 0x1bda1acc07d06b2 0x6c0b1455d802e 0x7f43174573802e) (w 0x1a401f45a38b76 0x1a615282e8807f 0x18fa2dcc4630b71 0x11942d845c3892a))))))) (q (q (q (q (q (q (w 0xfcc21983ce8b9f 0x181e081869287e7 0xa2a316c2010139 0xa0431f428b8442) (w 0xdac140c6370b6a 0x171631b85c50c7e 0x1862034c0690671 0x85c2c2463383ee)) (q (w 0x119406741e583ca 0x190e2328628842f 0x191631484650ced 0x193610386fb03c1) (w 0x195624f849d0cad 0xaa615282bb0551 0x181a2f3c3430bcd 0x3ec2df460786d6))) (q (q (w 0xd04012815e8cff 0x152c17c87a282bf 0x196a34fc7b1069a 0xdac1d446bd895a) (w 0x1bce08a81f08d8f 0x172c1338201062a 0x18fc2dd862f0cb2 0x18da18ac6210cee)) (q (w 0x190237bc4a1093e 0xd0235ec6f70d7a 0xd341b046f78582 0x10cc3bb43618dda) (w 0x1c0613384888df3 0xe615d803905a1 0x188a168c4650c31 0x115a381c6190952)))) (q (q (q (w 0x38624a81c301c2 0x189c22bc4670cc1 0x18c2397c2170e43 0x176c31f8265010e) (w 0x1482318c5bb0c5e 0x1c0430940898112 0x169a39bc6290c22 0x3ec204476b8076)) (q (w 0x1dbe03b83588813 0x16d432084230ba9 0x184c25087368847 0x2d413147778c52) (w 0x98e25686d0816b 0x1d6a368c43f0aed 0x19ac2c5867d042a 0x15cc2f784d48ef3))) (q (q (w 0xb4a3d1c1c50932 0x1b3414b47a5802e 0x1eb631082070216 0xc940f58139047d) (w 0x165c264824f0be2 0x6fc217432588e2 0x10b426a85750ae6 0x4d420287a30ede)) (q (w 0x7ac0d981db0272 0x4d624a824f03ce 0x15dc219843d0a51 0x17441318612837f) (w 0x986310826084c7 0xa7a0bfc62102fd 0x188412f429f8c42 0x101631086ba84bf))))) (q (q (q (q (w 0x8b2117c621045d 0x1884114422d8c42 0x10f631084c28453 0x9c2261c6210da9) (w 0x188437442718c42 0x15ce31086ea8a53 0x222bac6210b21 0x188400640098c42)) (q (w 0x463108010801b 0x1b3229bc6210a6d 0x188438545918c42 0x1b3631087088d77) (w 0x1502212c6210849 0x188434745418c42 0x1b5631087388d1f 0x1c4205cc6210171))) (q (q (w 0x18843a646e98c42 0x1c2631087728dd7 0x1e92287c6210a1d 0x1dbc2a584d505e6) (w 0x119430f46218072 0x7960ed81e48e17 0x174430987050c51 0x1d7c2ae807e8e23)) (q (w 0xba417883a28abb 0x7426a823f01c6 0x2b405880c28747 0x7e410385b2815b) (w 0x7e619a85a68163 0x122c14b843f0df5 0x14822d9c4a704da 0x6ac36047398102)))) (q (q (q (w 0x81c08587ad0536 0x119c31341ab894e 0x743ae828e8e9b 0x108e211862a8ee7) (w 0x17fc2db80ff0b55 0x6ae0d5848a8c57 0x112a3d1c0090025 0x67c3d747a5838a)) (q (w 0x18409e80ad0682 0x1d6c34a84fb096e 0xec40a140618a66 0x400b801b0f32) (w 0x1a840fc400180fe 0x8cc14b40ad8b62 0x1eb629187088287 0x626c84f10001))) (q (q (w 0x95434a82530eb5 0x174c300865c84a7 0xdd41b986450342 0x11943bb425586da) (w 0xfc0b14315862a 0x3342a9818b0642 0xaf403181190aca 0x11ec23983cb026e)) (q (w 0x14e41d880ed08ba 0x19b426784d109ca 0xddc29982e9096a 0xc2c12a831506fe) (w 0x159c03b806f0682 0x13e426985610cfa 0x11c42cb858d0b16 0x1c541b680370006)))))) (q (q (q (q (q (w 0xaac15382af02aa 0x8d40f0403f8e5e 0x57c21180b1022e 0x1dc432e84b70eee) (w 0x18e1b6837506e6 0x1934317814d0cc9 0x129c39b84650b46 0x684319810d0c8a)) (q (w 0x12dc0af813d022e 0x12041be83790a66 0x842058c06306da 0x16ec31786d7010e) (w 0x21c31640cd88ca 0x184435f85d10686 0x68431580cd0b62 0x2c423c837f0c66))) (q (q (w 0xabc155803f00c6 0xecc0aa80370e2a 0x19f42cb84f90e5e 0xce4238858b0ace) (w 0xfe238858d0d0a 0x18e001803d0ded 0x4643d7819f0a01 0x4f41a081db03d6)) (q (w 0x12dc356813902be 0x1dc425e84fb00c6 0x13e4264837106de 0x162c2b3867d0b2e) (w 0x1af40ce40638e56 0x33635a8207052e 0x334076c7110c4d 0xddc2e2810d0c56)))) (q (q (q (w 0x90c185866d06f2 0x17c403b83410276 0x3361b680030ebe 0x4ec0f2847d03d5) (w 0x4de2b383b107be 0x176c33b85b30cc9 0x18ac10384650cb2 0x146a0a6c0ed021a)) (q (w 0xd8c1b380fb0712 0x18dc2ea868b0d7a 0x16d431f82810982 0xecc1b68137029a) (w 0x1cac2cb84c90b16 0xdf41bc8532826f 0x5361558517026e 0x10bc1bc8515026d))) (q (q (w 0xc2c3d7819f04a6 0xd040ed81eb0232 0x1ab409c815f027a 0x13e40a684fb096e) (w 0xabc03180cd0ace 0x1a1431a83390556 0x13242c5867d0b1a 0xfc397872b0b2e)) (q (w 0x4de0aa80370e2a 0x7ac08c82570e75 0x1ab409c815f03b6 0xdec29984b7029b) (w 0x18c066813706ee 0x18d419c82af0556 0x132427c86850cfa 0x1cac2cb858d0b16))))) (q (q (q (q (w 0x55401b8715007e 0x151c3bb403f8e5e 0xdd41b9835d0cba 0x189a066c35506da) (w 0x1f405841378eee 0x4dc2a3835f00ee 0x162c27c867d0ace 0xd541b684710b2e)) (q (w 0x1c5439783b3007e 0x18c2058c155006e 0x4542b9416388ca 0x9940be829703de) (w 0x17442568201010e 0x18642d886270c22 0xdfc0d0862b02c6 0x1c5401b80cd0162))) (q (q (w 0xfc39783b302aa 0xd742a380ec8163 0xdb401b837506e6 0x1c5401f83550766) (w 0x1dba066c72f02aa 0xd0c32781638576 0x129c1be83a90682 0xd7c23286770ef2)) (q (w 0xd341d9836d0a06 0x1cac2c5867d0e2a 0xdc086810b0e5e 0xfc1aa80cd0c66) (w 0x8ec05f417d82aa 0xdf4056876f0b82 0x98c35f80390076 0xeac1a183190c2e)))) (q (q (q (w 0x189c31486bd0e4e 0xdc086810b02fa 0x14b41d9871506da 0x18cc397872b0b2a) (w 0x55401f8355019a 0x1bd43cc803c815b 0x13241d883cd027a 0x16342b086850b2e)) (q (w 0x1cbc395858b0ace 0x2b605681a0807b 0x172c1af814d0edd 0xd541d985bb003e) (w 0x165c27c84c9007e 0x2c4395858b0cfa 0x1c54056837b0e5e 0x7e2328155006e))) (q (q (w 0x1d7c2a581590dd9 0xe416986210ede 0xd0c18c86170d7e 0x189c25687270756) (w 0x18ac00f86190b62 0xd541d9836d006e 0x165c264803f069a 0x1654296858d0ac2)) (q (w 0x33439780b10e56 0x1c54056837b06fe 0x117200fc1a102aa 0x50433683b10426) (w 0x126c1d1834100de 0x884399403f897a 0x66c14540ad88ea 0x38c05685850862))))))))) (q (q (q (q (q (q (q (q (w 0xc0af807f076e 0x1dc425e84d9007e 0x18d419c82af0556 0x13e428f872f006e) (w 0x19f42c686850b2e 0x16542ad858b0ace 0xdbc1b9837108e2 0x7c24d81550e2a)) (q (w 0x127421382de807f 0x174413c8649091a 0xe5423286110c52 0xdb401b865d007e) (w 0x7c23885930b02 0x55438a837306ea 0xabc1558062807f 0x1cbc38a86350672))) (q (q (w 0xfc238858d0d0a 0xabc1538062815b 0xd6c01f872f0e2a 0x61432340b1815a) (w 0x62411240cd8236 0x56412283bf0237 0x18c03f82d30be2 0x15743b082d9019a)) (q (w 0x15c42be82910162 0xd5c25e84db0a22 0xd741ca839906b6 0x126c01f803d015a) (w 0x1c541b8837306de 0x132428f872f006e 0x16342b0859709f2 0x164c2c085950a5a)))) (q (q (q (w 0xfe0aa801f08e2 0x1b408186d30a41 0x189c2d180010b96 0x19c2031c5bb0686) (w 0xad43d78157038a 0x8fc09e86650682 0xb427d806300ee 0xde41a1853305d2)) (q (w 0x19642d1864f06fa 0x189c2dd865d0c5e 0x165c27c80370e2a 0x162c2b3867d0ac2) (w 0xabc1518635007e 0x163434283390556 0x1cbc0aa801f08e2 0xb7a056c46500c7))) (q (q (w 0x182058c3190662 0x1dc14382230442 0x40c2d385c10386 0x2c41d680d30212) (w 0x15dc24484270486 0x127c1be83790686 0x16c431482510c2e 0xdc03180ad0c32)) (q (w 0x13e428f871506da 0x159c33e85970482 0xfc2c985810b16 0xce415582af0c6a) (w 0x7c238858d0d0a 0x1022030c72f02aa 0x168c36b864f0dca 0x189c2dd862f0cb2))))) (q (q (q (q (w 0x11e424a85cf00c7 0x1634342863500c2 0xfc397801f08e2 0x2b60aa80370e2a) (w 0x1254066c46500c5 0x1a1431a806108f2 0x1cbc00f84710b1a 0x55401b8715007e)) (q (w 0x4c03680008283 0x169c022804b01c2 0x3ec1a186b30136 0x18442e88617010e) (w 0x12f405681410c32 0xdfc1bb837b0a66 0x18d419c82ab00c2 0x13e439780370e2a))) (q (q (w 0x16342b086850b2e 0xfc0aa801f08e2 0x27404185208003 0x1861a181030da6) (w 0x1ebc06182470e0d 0x4f427d8341004e 0x2bc05985790a66 0x1842e5835f0ede)) (q (w 0x1cbc3278343005a 0x19f42cb824109f2 0x7c238858b0ace 0xdf401f8659069a) (w 0x138c20740278e2a 0x56c2d483350ce2 0x105408182d30076 0x1dbc2a585cb0dda)))) (q (q (q (w 0xdb419b80270072 0x14b42c685610e5e 0x11c42c985810b2a 0x19641a68355003e) (w 0x168c38a837d007e 0x43432e862f0cee 0x11940aa80370002 0xb64367861c804f)) (q (w 0x1a1437a84150762 0xe9201dc4270ac2 0x1dba030c3430162 0x185c35f80398072) (w 0x109c01d854b00c2 0x94424f837d0aee 0x9c30c86270c52 0xecc1b68037021a))) (q (q (w 0x1654296858d0e5e 0x7c23885930b02 0x41a68355007e 0x18a013c1550e2a) (w 0x152c1558415098a 0x1b9431385a3069a 0x16ec36b80fb0c5e 0x1442d0403b8cb2)) (q (w 0x151401c40638686 0x3842d480630c9e 0x1b9401d835f097a 0x18bc32c85a30dae) (w 0xecc01b86270b76 0x1654296858d0e5e 0x41a6803f08e2 0x55438a837b08f2)))))) (q (q (q (q (q (w 0xe600f8027092a 0x71412480b50511 0x147c2c6872f0e2a 0x11c42c985810b2e) (w 0x119401c403b892a 0x1c5c3b5861680c7 0x1e9438186230c0e 0x1704155841505f2)) (q (w 0x26e30c83550a96 0x188c07087170b4d 0x26c1af803b097a 0x18642d885d101f6) (w 0xdec24a803900c6 0xd541a6802706fe 0x1c541b680370002 0x1654296858d0e5e))) (q (q (w 0x7c23885930b02 0x12ca000c03f02aa 0xf43ad866d0272 0x401f85970992) (w 0x1a1419c82ab0c6a 0x1cbc00f84710b1a 0x1482013c7150616 0x1b5400480398022)) (q (w 0x1e4201dc32d064e 0x14843d7813900da 0x1440e3877b02c2 0x128c01a80450096) (w 0x176c01d86a705b6 0xc2c013834b06f2 0x165c27c8715056a 0xabc15186770002)))) (q (q (q (w 0x18d432783430672 0x1cbc238858d0d0a 0x19640aa80370b76 0x162c33e8341007e) (w 0x5d42a8404588e2 0x79c1c0824b048a 0x1bd408c845b0a6a 0x1324397854b0dda)) (q (w 0x16342b086850b2e 0x401f801f08e2 0x1de2025c715069a 0x12da028c2e506fa) (w 0x17c409c845b0f32 0x14cc12684b30a6a 0x144025835f0ef2 0x1cbc38a8045069a))) (q (q (w 0x16342b085970992 0x401f801f08e2 0x11401b85ce808b 0xbf43d5405182aa) (w 0x18e09d813d02ba 0x1b6022803f05a1 0x26e19683270a4d 0x173407d836b074e)) (q (w 0x2762ee868d0ca2 0x170407d83430d8d 0x127c23285d10c2e 0x9c1a58379013a) (w 0x19f438a836d0682 0x18d4022803f0b16 0x1cbc238858d0d0a 0x11204ec06d00a2))))) (q (q (q (q (w 0x3429740ad88ca 0xd9c0df80090022 0x12a42f340b186c6 0x1774328867301f6) (w 0x2b40308616816b 0xb6405a849f0162 0x1d6c1838309061e 0x160438a836d007a)) (q (w 0x114000803f0b26 0x1a1419c82ab0c6a 0x1cbc00f84710b1a 0x7aa030c06d00a2) (w 0xf7c09d84270f3a 0x1e6c0b040b186da 0xb0c16d80350f2e 0x26c1d383670a4e))) (q (q (w 0x92c12280630cce 0x3ec0e284990bde 0x17743468651016a 0xb5c16a81b080c7) (w 0xd0c1d680a30056 0x174430b861d01f6 0x127c23280b1041a 0x11a4030834b00c6)) (q (w 0x147c13f871506da 0x159c2cb84f90992 0x40f1803f0b16 0xabc1518635008a) (w 0x1b4028872f0672 0x1634342809d00ee 0xae0aa801f08e2 0xac1bc80270681)))) (q (q (q (w 0x11c42c5867d0e2a 0x17c409c8358804f 0xdf412684b30096 0x7c23885970992) (w 0xae38a80270002 0xc64213843305bd 0x127c07d83ab0aee 0x2b431485d10c3a)) (q (w 0xf401582d10b9e 0x1140138355069a 0x160438a836d006e 0x55400f84710b26) (w 0xc92013c001007e 0x9c38a872f055e 0xce2015c001003e 0x1e242f8802b026a))) (q (q (w 0x4013837b049e 0x132427c8685098e 0x165c2c6858b0a3e 0xdc38a801f08e2) (w 0x1c2c335400182aa 0x142d740018002 0x1efc17440058002 0x1ec19c80750556)) (q (w 0x18bc3708664803f 0x1a1433e801f0c7e 0xdc4238858d0b16 0x19dc00285bb06de) (w 0x11242b783ba804f 0x5c40cf81a5023a 0x76c12d839d0736 0x254274850908b6))))))) (q (q (q (q (q (q (w 0x14cc17486ad03d6 0xaac3368029004a 0x18d419c801f0682 0x1a142b0867d0b02) (w 0x164c03d84c909ba 0x11c42cb858d0b16 0xdc41b780270b76 0x9b40a140278002)) (q (w 0xae07a8205094e 0xde14b81cb0df5 0xa6c14b82270d1d 0x16dc315826d094e) (w 0x16b42da85bd0b56 0xac2e5403d8d12 0x18fc015c5db0cb2 0xf433b8079007f))) (q (q (w 0x9e0028001004e 0x196425387010c5d 0x18d400f80c0807b 0x16342c586850cfa) (w 0xfe41eb404588e2 0xf431f404b8296 0xdd41b685bb008a 0x19dc013837906fa)) (q (w 0x99c05240278c4e 0x183201ec6110c32 0x1c6433840518002 0x42d285db0c7a) (w 0x12dc3c9866480c3 0x1ad40b28077028e 0x49c32681e10396 0x1d8c04080850a42)))) (q (q (q (w 0x176c32780f900aa 0xce415782ab0ee2 0x162c342867d0c6a 0x18424b846b0b1a) (w 0x1694028839308d2 0x6aa030c0270002 0x177c3028591094e 0x9b4253803680c7)) (q (w 0x18c2ed865909da 0x169403080910c56 0x189c013836d0002 0x1964206864e806f) (w 0x11c42c686850c6a 0xc2c18482ce80c3 0xde01b863e80c7 0x12bc0eb851d0a51))) (q (q (w 0xde01b867680db 0xa6c14e823104c1 0x1b0413082968137 0x26e04d81cb039e) (w 0x27628c872d0c69 0x14432c810b00c1 0x82c013803706ea 0xb8a013c02700a2)) (q (w 0xb8201bc0550802 0x1861a180550f0e 0x16fa013c0270c7d 0x28e18685c701fe) (w 0x1e438d82330b99 0x1e8a052c5bd0cc6 0x982056c011001a 0x2c614b829d039e))))) (q (q (q (q (w 0x1c8205ac4670bd9 0x11943884027804e 0x3061b6802706ea 0x174201ec4650079) (w 0x11942f186390a82 0xde402240e18942 0x18640178638808b 0x3841be804481ff)) (q (w 0x43401e80ff040a 0xecc002836d08d2 0xa4a01ec0270182 0x190a022c25f0d1e) (w 0x16aa01ec027007a 0x3061ba836d0e0a 0x1c6c2ec85410b91 0x12841028235016a))) (q (q (w 0xdb40608079019e 0x9c01e8375000a 0x8d438d842a816b 0x2d42dc8079019e) (w 0x14013836d08d2 0x29431440b5807a 0xf6002803d016a 0xdd41b680010509)) (q (w 0x2c4115868e814b 0x178c2e880f90d36 0x119405ac20b0942 0xdd4013803d014a) (w 0x240088512814b 0xeb41b183270daa 0x180c1a18727075e 0x42c2c686850c6a)))) (q (q (q (w 0x306000860508e2 0x984070c68f0535 0x128405882390456 0x17ac206809c8163) (w 0x2c400780070016 0x30410584650d42 0x9c250803d014a 0x4079400b86da)) (q (w 0x27623185ec801f 0x119410586a10162 0x9c00580a5001e 0x974347400b807a) (w 0x190a007c29d052e 0x184a005c0270016 0x2e013800b08ca 0x2fa013c27b0e25))) (q (q (w 0x11dc2318577089a 0x31c3a0403d8756 0x15d40bf821f03e2 0x16c400f861c814b) (w 0x2543cf84b68163 0x5442dd40c180ea 0x1dc406085ba818f 0xce400e82f10736)) (q (w 0x19f42cb84dd018e 0x11ac2c686850b16 0x1e1c16e40c18936 0x119c2a280550802) (w 0x1172063c2a30c1a 0x43c1e2811988ea 0x17c43af824b048a 0x13c403f800303ba)))))) (q (q (q (q (q (w 0xdc43b884bd09b2 0xd04071801d06de 0x4e63cf823e826b 0x4ee0748075012a) (w 0x8fa060c0c10015 0x15c15f85cb00ee 0x49c33d80210cca 0x2141a08521056a)) (q (w 0x193c027874b0102 0x19c418f831b0b52 0x1d6418c85db018e 0xa8c2c5867d0002) (w 0x16343428339003a 0x18bc09a849b08d6 0xdc41ba800105d2 0x19f42cb84c906de))) (q (q (w 0x163434283390b16 0x144005849b08d6 0x115a028c0c10122 0xce402880578556) (w 0x126c235858d0d0a 0x78c32e40518016 0xdd4060809100a2 0x7ec00240518c4e)) (q (w 0xbc417440c183fa 0x165c26e81510276 0xce400e858b0cfa 0x126c235858d0d0a) (w 0x1d409c876c818f 0x1d6c17485bb026b 0x14400582150273 0x162c33e859709ba)))) (q (q (q (w 0x16343428339003a 0x1e3c280413d88d6 0x1ecc0e4824b08da 0x161420081db0ce2) (w 0xec1d8804105ba 0x643278459099a 0x1e7c16584b105fa 0x165c26e8095006a)) (q (w 0xad4151858d0ac2 0x11ac2c5867d0682 0x10609f84fc8033 0x1040e084110895) (w 0x161425b832303b6 0x1efc1d882bf0a76 0x19ec20086650ce2 0x151401d805305ba))) (q (q (w 0x165c26483b30c6a 0xad415185930b02 0x16a42c5867d0682 0x196403a801901ca) (w 0x16343428339003a 0x6622b800108d6 0xd2c1a785bb0c5e 0x2c002813d05ce)) (q (w 0x1e841a0403b80a2 0xba412684b30be2 0x10341c540418eb6 0x1041bc85db01f6) (w 0x18343178659042a 0x14400580010076 0x162c33e85970992 0x16343428339003a))))) (q (q (q (q (w 0x15c19c403b88d6 0x11ac2c6803b0d0a 0x4f602982dc8077 0x4e41a5834f0031) (w 0x742cb84dd0016 0x1442c686850672 0x8242dd83410616 0x18bc01d80010c1a)) (q (w 0x15c235858b0cfa 0x11ac2c686850672 0x2400680388033 0x148402680da801b) (w 0x3241a480730802 0x122c1d680670196 0x3421c832b062e 0xde42ed80f506d2))) (q (q (w 0xad418580410696 0x16ec03c83410b96 0xe632c836d08d2 0xee23380610a89) (w 0x7401d80570071 0x1a1433e83390546 0x165c2c6858b0992 0x1834317865908e2)) (q (w 0x64247858f09c6 0x66028800b0002 0x43a01cc3430e8d 0x79c0f4824b078a) (w 0x6600c86268077 0x15e3ad813505d1 0x1dcc1a087510c39 0x8b433c40618c36)))) (q (q (q (w 0x23404581450a42 0x9e434186f303e2 0xdf41bc805680cf 0xaac2e580670bb6) (w 0x19f419c807b00f2 0x16342c584dd0d0a 0x14400584710b2e 0x30433b80010c1a)) (q (w 0x52c09740578032 0x7c4251852305d6 0x9c4366870900ba 0x49c01081e1032e) (w 0x40c0418521000e 0x1034016809f0212 0xa8c2a280550686 0xb606080010c1a))) (q (q (w 0xad415c804b0cc9 0xd0c02a82e08097 0xad4025864f00bb 0x163423584e30682) (w 0xce429e86850cfa 0xecc02b85bb005a 0x4306800b06da 0x6402886590cee)) (q (w 0x31a00cc62708ae 0x462016c37106de 0x17c41a0803b048a 0xe03f800300de) (w 0xee1be83790081 0xef201bc343006d 0x119400c40418762 0x14601685b08097)))))))) (q (q (q (q (q (q (q (w 0xbba02bc6390b61 0xd241178327065a 0x2ac1d480bf0756 0x6d41b5849f01ea) (w 0x3d42fc85770912 0xecc155803b0ba2 0x127c00e836d08d2 0x33c30c805706d6)) (q (w 0x162c33e85970992 0x18a402886110672 0x12c238858d0d0a 0x1d9a028c0190016) (w 0x13c4001406f84f6 0x16343b884bd09b2 0x162c33e85970992 0x19ea039c36f06e2))) (q (q (w 0xc641a0861d056a 0xe8c3ac8055057e 0x38c03b85fb0d7e 0x19f400082ab00e6) (w 0xa8c2ca855b0b16 0x16343428339003a 0x144048804b08e2 0x2c24d836f06e2)) (q (w 0x1fe02586110c36 0x1fc046c4630031 0x2ae025861080ff 0xd8c04080850f45) (w 0xe241d48039075e 0xaac01d85d101f6 0x1afc30d849f0686 0x41b685fb0c32)))) (q (q (q (w 0x19f42cb84c90032 0x1a1419c801d0b16 0x2c02584710b1a 0xe6055807f00a2) (w 0x14622281bd03bd 0x171a01cc08d0071 0x18a203fc6a30cfe 0x174201cc04b0072)) (q (w 0x40f185fd0d92 0xb601685b106ea 0x11da046c27103e1 0x107402b836b045e) (w 0x18642f1862304e2 0x195424482770caa 0xf408285a68157 0x178c2d8822f0f66))) (q (q (w 0x90c13b849f06d6 0x15c30c849f0912 0x14fc1e440ab8156 0xecc35f86170672) (w 0x2fc20086e2817f 0x10cc20e81d10c3a 0x178c26f862304e2 0x195400085fb0c32)) (q (w 0x19542428489084e 0x640258039005a 0x86205fc36d0016 0xed411085790222) (w 0x111c14682f10806 0x169c03b81c90892 0x34c08181090b82 0x165c28f858b0156))))) (q (q (q (q (w 0x1a1419c85930b02 0x2fc24c846b0b1a 0x78c128837906fa 0x6041218577084e) (w 0x186424f848904e2 0xdb400c800b005a 0x31e01c804b0bc6 0x185c1d982a500c1)) (q (w 0xde4063840d0d7e 0x186412885fd06fa 0x2ac0f180010bf6 0x640258039005a) (w 0xce42c5867d06da 0x1264235858d0d0a 0x12c314800b017e 0x2543cf86ee8017))) (q (q (w 0xb62dd801980f6 0xb201cc07b0275 0xd6c1cc834d08ca 0x162c33e859709ba) (w 0x2c1b8839708d6 0x8cc001863e805b 0x21429080150cf2 0x3bc10487630102)) (q (w 0x176c30685cb0c5e 0xb4232809108d2 0xd741ba83930002 0x19f42cb84c90b1a) (w 0x12f41cb846b0b16 0x136c27b835b069a 0xb61b8800b06ae 0x11942ed80670b95)))) (q (q (q (w 0x2c1ae8375000a 0x2440dd404b8182 0xb40f1804b00c3 0x14434f402d86ea) (w 0x13fc3df84e30ce2 0x18fc2a88557041e 0x176c015838101ea 0x19641aa836d08d2)) (q (w 0x152c17982f90b96 0x1bd422b402b869a 0x41c31f853508b6 0x158434285970992) (w 0x1ca2025c4710b1a 0x81435a84a7084a 0x15fc1e3876080a3 0x1dd42598135088a))) (q (q (w 0x83c33880510c7e 0x1ec03a802b0096 0x132426e867d0b02 0x162c2c982f905e6) (w 0xc2c238854b0b2e 0x16ec32c85cb0e3a 0xd541b684690c5e 0x16002800b069a)) (q (w 0x14015c0790b75 0x184002c02d08ca 0x119401f860c8097 0x193c104840c807f) (w 0x1194028c60d0cb2 0xc00b82d300c3 0x1654264867d0a5a 0x11c42cb858d0b16)))))) (q (q (q (q (q (w 0x141c26b84f3007e 0xbcc17a854f0aa2 0xd34000875b0702 0x1fc02580910016) (w 0x1092001c005005a 0xfe3988233094e 0x1c72025c7630c09 0xe00180bf8616)) (q (w 0xc1af80bf0eb5 0xe016800b069a 0x26a05fc02d03ed 0x4386409b894e) (w 0x3260858282818f 0x132433e807d0075 0xee23885970b16 0x40c34e835f0192))) (q (q (w 0xfc14140c98016 0x101a01fc69d0412 0x135400b840d05a6 0x12cc2f883410052) (w 0x1654264867d0a5a 0x93423885970b16 0x152c17982f5007e 0x5e104809106aa)) (q (w 0xa0c23285f70135 0x5c1af803b0412 0x2fc3de80c70192 0xd34002800306fa) (w 0x292001c02d0016 0x78409082710f5a 0x8b413883d4800b 0x7d2002c005047a)))) (q (q (q (w 0x1a6200bc1150d96 0xee13b8271045a 0x23c11680710175 0x7cc0f88149028a) (w 0x78201dc0170076 0x9c4090803f8e7e 0x1c622081f1012e 0xfe0908049007d)) (q (w 0x19c00b80050075 0x1e434e400588ca 0x31c060810d000a 0x123c2b58754800b) (w 0x7b43a28489084e 0xd0c04f40178266 0x1f408e403b80aa 0xd442b48561077a))) (q (q (w 0x60401d864f0a8a 0x19941d880170aea 0x403881330296 0x17dc39080c108ce) (w 0x1a741af857909d6 0x119432e80c70206 0xd5405f80050122 0xc0f1836d0016)) (q (w 0x9c401f85208077 0x17dc22081f10106 0x15b401a8724807f 0x5c1a882b90132) (w 0xfc099814b0cca 0x1c843a78051054e 0x119401d80c10002 0xb400180c7000a))))) (q (q (q (q (w 0xe005835506da 0xd341cc835b0031 0x165c26e871d0616 0x16238858b0cfa) (w 0x14d422d86f509bd 0x3d408385d10c26 0xd3403c80570a96 0x165c264871d0616)) (q (w 0x11c42c685610d0a 0x2c2d880050c32 0x72403c869e802f 0x11c42c985810932) (w 0x8ec01e4019800a 0x184c31c849f06aa 0xd2419985a70032 0x83c1d483ab0c46))) (q (q (w 0x1430c849f002e 0xdb423485b10c4e 0x16001800b06aa 0x1bf422582450235) (w 0x164c2c081c90af6 0x54039401788d6 0x2040428013002b 0xd6c1ae85d10122)) (q (w 0x17ec1ba80b50c26 0x11ac00286270002 0x2c0018619072e 0xd6c04880148033) (w 0xdd405a861306ba 0x1431380010bf6 0x1864005839708d6 0x10430e40158006)))) (q (q (q (w 0x192c19b80730036 0x24431184df093a 0x17ec05a861306b6 0x16342b086270002) (w 0x141b6839708d6 0x18641ba800b06ba 0x1640bf401b8006 0x194068827b045e)) (q (w 0x4c00d80170b4e 0x2e405480a7002a 0x144407786130032 0xd5c2e880b50b82) (w 0xe5c1ae83950732 0xdb430c837506e2 0x42fd800b06aa 0xc31380050bc6))) (q (q (w 0x155415a805c802b 0x188c33e864b0682 0x934238857b0b16 0x42435085d10b4e) (w 0x42fd80d301f6 0x1d7430e40178726 0xf200cc6170da2 0x1dba00dc49f045e)) (q (w 0xa9c067402d8c76 0x14b42e0802d00c6 0x11c42c5867d0b2a 0x5c1d483430c2e) (w 0xd541b68627093e 0xc00a80050016 0x162c33e80190036 0x5c1d4834308e2))))))) (q (q (q (w 0x143138015093e 0x178c005835506da 0x52c0db40058006 0x16c4043878d01a2) (w 0x7242d380f10072 0x160431184270892 0x127424684dd0cfa 0x9e42cb858b0b26)) (q (w 0x4dc23585c10c92 0xe541ab85d10c4e 0xdd41b8839706ba 0x42fd800b06da) (w 0x5600180050c22 0x5e15a86d90aa9 0x1dbc057805f0185 0x34c2cb82410033))) (q (w 0x4242d381030b82 0xee42b184e0805b 0x18741d883370032 0x127c31184130c96) (w 0x189c231861b0302 0x1986be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8121024553),(1,77075699289307373361758303),(2,77073670124933020702728247),(4,119860593524869),(5,4649124500410815209564),(6,138553096519884),(7,633883637721715641268915421344),(8,119860593524883),(9,98965845491844),(10,77073670124933020702744671),(11,8449509606301843660871),(12,18280483567282966553965888646410492856406264580831199675785233),(13,5172640914601323059104852559003805),(15,6937425915715920047557894581370905),(19,9445881516150320652447),(21,16912678941),(22,62644433289232061188594802883366993951),(23,626472621691947255694246518936),(27,8892344063958235553945),(34,3914970575181383483416618820960415),(35,62871559003799854209179781),(37,614085966009889050329692766248),(40,76169005077736380326019112),(43,12080873624),(46,8892344063958369771673),(48,6678442014742319530024),(52,123322977864094442391715913),(54,4888617845835191006764427119952031),(55,1148544913472086175),(63,725163659088871452),(68,9297983256004196974724),(70,9408668240540165521570),(78,16979877988),(80,68009493773195773224362134),(81,869283245211238428),(85,42374274364974609761894800247197794369),(86,119860593524916),(88,56831393408577220476027114158597816398),(92,4503239674595355770091976782979222),(96,833266548525178984),(98,30528845261952103863279645),(99,99517077594216),(102,42206660299258563817498466650543276056),(103,16980017252),(108,576514084791640093),(112,633883637795511625312764182688),(118,999898081778991134),(121,139099496022056),(123,6789163014883583901841),(126,77380144655278989489987729),(127,5132063716900321107571288870486041),(135,10847144907794660253702),(142,1315075283132653572),(143,8560158544446727987336),(150,828761848849604741),(152,1026919682631049348),(155,999898081778991158),(158,70125372288515545213771921),(167,819750800968704134),(169,1035927981531652230),(177,3911128621277623410717),(185,15302303844),(187,1135011022027219100),(189,633898146676441616215547707565),(191,102266259734690),(200,9445800424966601416864),(202,633898146676301985933656662152),(215,15436521574),(217,115457138711703636341669943),(251,15033868384),(252,631422266118210474851263840272),(267,2072676),(276,869298643609600157),(278,851279847053607069),(287,224851335888900),(296,810717208602132510),(300,70377267453983),(303,869299742987010207),(304,1148524020670759074),(308,249),(312,1148522920622260386),(321,12886384704),(327,262473514794756239832910438404),(335,77379554463061318557016224),(336,896305396087570564),(340,3911115107729827995666),(344,106398016488571574661259296),(372,1837526928123871308),(381,9445818464106941358256),(383,77380144857964063808397509),(392,216055242866692),(393,72846340749789059542712456),(414,1540361930015563999),(418,74961665786207281618296982),(419,12147998750),(425,113945981437170503245029414),(427,1837526928593756238),(432,7221399456603135280277596391374876),(451,1153061708514468047),(452,77379554463060768935116959),(455,9445881516149314142367),(464,27649900665),(490,855785096552505513),(494,56631627423780),(502,12147302469),(505,1148550411634647238),(506,1071983720276615337),(514,633901471333153050184327233708),(517,1135037413527748780),(518,8301940157860812161177),(523,130304208404580),(528,138554573168781),(532,1080990366486749295),(534,13503521126143398363182),(535,1769972931565568044),(542,633901471333153050184327495884),(555,16912916580),(556,30830486416546749686530052),(560,101715093749800),(566,38690090808144070703448096),(575,1876148),(600,213856219611140),(604,9445602263833815408807),(605,1769972933713313868),(607,27985150020),(609,633883637574137181230851162269),(611,3383679),(612,3547447),(613,3383390),(622,3547417),(635,3350823),(642,3318087),(645,3383607),(646,1482872),(647,1040433780048076967),(652,900800198816596040),(656,138548264091780),(658,1144052859924390009),(660,633893309312739995191319216287),(662,3514697),(663,1035908187637710950),(664,8264857501485405077600),(667,1148541615004549255),(674,138553767559237),(677,32040076413534073967443996),(682,126457260441671),(685,3514721),(687,77380661380311127124476073),(688,3416421),(697,1139516821281816738),(698,9408668240540165488790),(700,1824016129577287711),(704,3481969),(705,127558852329543),(707,1080989266975072361),(708,9372026978707803414633),(711,1144052852475240513),(716,1135039062794510441),(717,1026930678283837545),(718,1135032463845695593),(719,77380661164109754017374368),(737,1135012667871715449),(752,70124486763723117422649479),(754,1035953266741813289),(760,170428463505427),(762,77378373754336013704224921),(764,633900262407274883261901570200),(766,101715093667880),(767,869283249036984350),(773,8855464068462723014696),(775,9371702663459204046949),(778,77077913200374231879377053),(786,16980017272),(794,186923755470921),(796,12080873497),(797,22951829511),(801,17047724158),(802,2080894),(805,1153061708514517214),(815,1080989263015518249),(820,8590925918),(822,262474119257666047147497807878),(823,13909421545661793959968),(828,846777897163497605),(830,3383639),(832,1153061708514517182),(834,3416405),(835,1044962120432017577),(839,869296994543542434),(840,77380144655277889508679840),(841,77380144799410671112683673),(843,2072696),(846,12147982364),(847,61147084234341886817460284950250389532),(848,810736453881167936),(850,1044936279962443912),(852,1040432681274646678),(853,77380587593332631719485609),(855,72845197092194933510815880),(856,77380587377133459179020441),(858,106115557138460),(859,3088665),(860,188025011970118),(861,9408924972108614082722),(863,125357748813893),(865,1148548761762848927),(866,1148548761762881695),(868,1148519072331456665),(875,139654889455711),(876,1040457421293019305),(877,3088478),(878,70376865202270),(879,1148521271623147677),(882,628949709035806366029163995240),(883,77380661380308928101482672),(884,477901681466873220910678270105),(885,5172638443557316751253578446143660),(886,13134550210374026240036),(888,1482859),(890,13135613061535890161741),(892,1148550411634647206),(893,106115557138606),(895,1135012667871666273),(897,1157564204535644256),(902,12148080680),(903,8590925894),(906,8121024606),(909,1031430430157873321),(911,3088454),(913,77379554490089513994952861),(922,8892371076208741654664),(924,9297875169613139984516),(926,69827109068831),(929,22952271903),(932,206716306989121),(934,2064613),(937,1148557009375518910),(939,70124486763719268796407943),(946,139648580722783),(948,1135039056150732897),(951,477432693026693126),(958,1071984270166507591),(959,25301082209),(960,69827109388385),(961,572023680109650014),(962,13355712633),(965,68009493773203470409785497),(970,2801887),(979,170435509993527),(980,27716755487),(989,12147949592),(990,12215296054),(991,1842160270995243012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6424c802d08d5 0x169c1af85790ae2 0x34c08181090b82 0x6a016c37d06da) (w 0x6e24f848904ee 0x16542968163059d 0x188c00c81f88073 0x15c401c846b0932)) (q (w 0x17041af80d70af2 0xc6430b86bf0036 0xb41d483ab0686 0x90c13884630156) (w 0x94424f837d0912 0x5430c8627026e 0xc2f180050c22 0xe005835506da))) (q (q (w 0x160e681d102fd 0x2e13a826f02fd 0xe38a80030c89 0x4f200ac0790f75) (w 0x29c00940198666 0x26405c80490086 0x1004229401b8bc6 0x224317402d8662)) (q (w 0xf615b876e8077 0xfe000870d0bf5 0x1a1a020c7810005 0x11202cc52f07f6) (w 0x17e05d80458152 0xa4c18181d500b5 0x11412f805f016e 0x175c01786d6808b)))) (q (q (q (w 0x49c34e836d008a 0x1c6c0f081130242 0xa0c00a86b50146 0x11e401f804106fe) (w 0x3fa00ac4690006 0x189c017c5b108c6 0x11a400a805b8c26 0xa0a00ac36d0082)) (q (w 0xdb400a805b040a 0x1c54020803f08d2 0x12c29885d6802b 0xc7401c84be8083) (w 0x172c23585a90b1a 0x114338852503aa 0x1b5c2a2806d0dd2 0x10420684650c9e))) (q (q (w 0x1c6c0898121024e 0x11e4000846903c2 0xdcc1bf85ff06f6 0x8fc03440398006) (w 0x19f431d80418ede 0x11ac2c6858b0d0a 0x1f403b806d0a4a 0x19642fb80510dae)) (q (w 0x401c82350d6a 0x17fc1bd837708f2 0xfc001837306fe 0xe6000801508c2) (w 0x10603e80770081 0x97a01cc0390505 0x1162fa829d039e 0x8e4115868f0a51))))) (q (q (q (q (w 0x189c025c4ad008a 0x186435086130ba2 0xdcc1bf80390bc6 0x4230803f0006) (w 0x1e0c0fb4039802a 0xe400a80030216 0x17e3c1800280b7 0x1b7424786910a49)) (q (w 0xf74330406388ca 0x1cd408b81290cca 0x31422b406582ca 0x19402785a901aa) (w 0x14a412181ad0bb6 0x1b7424785250536 0x19642fb80510d1e 0x1ad411882270df6))) (q (q (w 0xc23c8063046a 0x118401c805b00be 0xa0c01f80150002 0x1463c186a0809f) (w 0x1b7202dc7830c31 0xff4228405f8072 0x18e311861b082e 0x18c31a80b30189)) (q (w 0x6d419f85430d0a 0xa6c2e085730486 0x75c2e886b1053a 0x124431386230096) (w 0x103430b805f091e 0x178c000846100b6 0xe402780510c26 0x56001803f002a)))) (q (q (q (w 0xce401e81c10d3d 0x15fc15682c1085a 0x12ec188842f0a0a 0x43c27784f509ee) (w 0xf1c0d181db0052 0xd040d981e703d6 0xc24a86dc8073 0x8b400583d4807b)) (q (w 0x8fa005c679025a 0x146201fc07500f6 0x2c2e5404b80b2 0x6ba003c00708ca) (w 0x8c025808b0d52 0x1c03a803f0f7e 0x22c354400b80f2 0x119401185210cca))) (q (q (w 0xba437a83b10582 0x5cc03d800b0a56 0x1a143dd8079000e 0x162c33e858d0ac2) (w 0xad4001837b06ee 0xdfc1a384670182 0x60c236400b8006 0xb4c08e8093030e)) (q (w 0xba427382f30dda 0x5cc01f84b10672 0x1d403d82bb0552 0x158434280010016) (w 0x11ac2ca852d0b1a 0x119c1bd8377092a 0x5406380030f76 0x162c33e83410f7a)))))) (q (q (q (q (q (w 0xc00a849508d6 0x1a1400080388017 0x162c263867d0b1a 0xddc1b985930b02) (w 0x132412785f106f6 0xc24a846b0b2e 0x2e00a800b0047 0x2643de84650dc9)) (q (w 0x165429682d3006a 0xbcc030820908d6 0x11e4000807f0a96 0x19f431d40398006) (w 0x1dbc066804b8b16 0x11ac23c83370072 0xdfc1b98015092a 0x31c001837b06ee))) (q (q (w 0xce201cc00b0122 0x1634342803907da 0xc00a849508d6 0x5424a8479019a) (w 0x2c048800306e6 0x125436e80150046 0x6a005c003002a 0x18442fd85fd010e)) (q (w 0x186c08e83608037 0x155434f86d90382 0x189c1678703056a 0x12c42a6831909ce) (w 0x1ec01f83a70752 0x6c2d8834900ea 0x12c02085c101ea 0x14b42b08469058e)))) (q (q (q (w 0x17ec2c985810b2a 0xddc1b686110002 0x17441b9861906f6 0xce41aa800b06fe) (w 0x1254235858d0d0a 0x1e2a00dc003002a 0x17e431140398bfa 0x4c201fc6190e06)) (q (w 0x5a4023806b0326 0xfec029833307ea 0x109c21485a70296 0x1a7c22281b90392) (w 0xbe4179803f0886 0x1e407a86270a96 0x185c01c85b100ae 0x11a419c83550036))) (q (q (w 0x164c2c0858d0d0a 0x17ec00a849508d6 0xddc1b686110002 0x17441b9861906f6) (w 0x6e005800306fe 0x3ec050847f0d7d 0x21c2fe83730c32 0xc1bf85d10c22)) (q (w 0x6c00580010bf6 0x1afc00b83408073 0x642d34017858e 0xfec012809501ca) (w 0xaac00f80b10cda 0xad430b85b10546 0xbdc21484448033 0x186c14786d905e2))))) (q (q (q (q (w 0x165c26e82b50032 0x164c2c0858d0d0a 0xdec00b83730c32 0x2c00085fb06ee) (w 0x1254235858b0cfa 0xd042218003002a 0x15c1b580f5007e 0x19f4234801d066e)) (q (w 0x5424a846b0b16 0xdcc30c836d0c22 0x6c001837f0ba2 0x1b7400586270072) (w 0x60018015092a 0x5400080230079 0x430f86f10003 0x130c0e582288003))) (q (q (w 0x10840104003801e 0x5636f817e8017 0x5e02480430a41 0xa00cc02908b1) (w 0xd9c0564003820e 0x21439c401b86c6 0x7e21383d2803b 0xffc09582b30781)) (q (w 0x2e09582b30016 0x5bc0b581a702a5 0x17414f80368043 0x7fc00140238662) (w 0x404114829c8007 0x44c08a81668053 0x7e15a801e8073 0xd1201ec0830d51)))) (q (q (q (w 0x97c070403f81f2 0x3e402282390456 0x10e232861c8083 0x114a022c41d04c1) (w 0x434b4047886a 0x1d4c02284508097 0x19a2022c6bb0866 0x272027c3730926)) (q (w 0x182a028c5df07d6 0x5b2029c4630cbe 0x179202bc6a50d1e 0x198a02cc60908c6) (w 0x16e23180450c1e 0x14602983d900a2 0x14e2f480550d49 0x17ea02fc43f07a1))) (q (q (w 0x1194030c61b07d6 0x18e34b804b08c6 0x1a84249835d01b1 0x1ac414e85d10b82) (w 0x75c2d8820b0082 0x106031869708ca 0x1042d6820b0071 0x18c02583d903ae)) (q (w 0x119423185868083 0x16b4105805280cb 0x1a5c020806480a7 0x15402b40418096) (w 0x143c2d886170416 0x10411c822b046a 0x10c02583d900c6 0x15e1ec805a8083))))))) (q (q (q (q (q (q (w 0x190a028c05100b1 0x10c1ec8065008a 0xf64020805100a6 0x85a020c6970096) (w 0x1a5c025804107d2 0x10e3bf846e8083 0x195c1b9848f0cd1 0xf9c021865280a3)) (q (w 0x12ac231848f00a2 0x118c2c44051895a 0x1284255805100a7 0x10602580410d2e) (w 0x1a5c00083db042d 0x8ec31c40418082 0x118c030404b846a 0x146000846502aa))) (q (q (w 0x41c14c821d0175 0x10d40bf801b0c72 0x1aac1ed861d086e 0x118c198802d0c36) (w 0x185c311861903ae 0x41ec804f0bf6 0x178a02dc46500a2 0x75c01cc039040a)) (q (w 0xf6402d85df0be6 0x19a202dc0510002 0x16202dc05b0922 0x177c079805707b6) (w 0x1874022862880af 0x33c00083d907b6 0x15c0eb803908ca 0x188a01cc00107b2)))) (q (q (q (w 0x33a01cc03908ca 0x1194000803907ce 0xba01cc05100b6 0xdb41b9802f8122) (w 0x3b2022c4650072 0xdb4017836d06ea 0x117c02080450072 0x14c000402f8d2e)) (q (w 0x12c232802e8073 0x10c32b402f8082 0x33c247800107ce 0xbc25684ab0d2e) (w 0xe434b404188ca 0x10401784a10956 0x4231859a805f 0x119401782c70c4a))) (q (q (w 0x143c02f402f8c26 0xca4023403982fe 0xbe232802e8083 0x3ec34983890035) (w 0x7e099801e8037 0x1d5a021c1fb0d51 0x127c1c340458406 0x12e10185e0808f)) (q (w 0x3a00ac22d0029 0x134005400f83fe 0x8e1a180228017 0x6a003c1fb000d) (w 0xeaa00dc4a90686 0x640f5404d81ea 0x662f8807b0682 0x1ae41a9801f0905))))) (q (q (q (q (w 0x162c263867d06e6 0xdec00c401f849e 0xf643c286868033 0x1d9419f40518002) (w 0x14e32d858b0cfa 0xe34002817b0071 0x10cc3258273079e 0xf4201cc49d0ea6)) (q (w 0x18a42198039022a 0x18c34b800107b2 0x10cc19e864a8073 0xe4029849d00af) (w 0x162c33e800107b2 0x18a201cc69708de 0x19f401c84a900ae 0x41ec846f0b16))) (q (q (w 0x126c30c40398d2e 0x14e34b802f0072 0x14dc00480110025 0x106c22740098706) (w 0x192c0238009065e 0x123c02986290866 0x1a5c00083d90072 0x186c1ed861c8013)) (q (w 0x4e10185748023 0x1a5c00080090021 0x19f42c186b88013 0x41ec86190742) (w 0x186201cc14b092a 0xf642378611003e 0x18c01c84950002 0x7e34b802f0012)))) (q (q (q (w 0x24031849500a1 0x132a01cc697005e 0x6c12785b10032 0x132433e859b0c22) (w 0xe423785970b16 0x2424a800107d2 0x7c1e18697005e 0x9642e840198c36)) (q (w 0x2424a80390c22 0x4400c8697005e 0x2623186970002 0x22008c0550625) (w 0x11942c3400988ca 0x2634b80010012 0x2200cc14b0119 0x6a40bf400988c6))) (q (q (w 0x7e15086868037 0x11bc213877d0e3d 0x142c3d384c70366 0xe6045801e805f) (w 0xd041b8802508b1 0x80c01e4025867e 0x82c02a86ae807b 0x75c1028294808f)) (q (w 0x14e136838e80a3 0x102011c10b0045 0x93c017404187ee 0x66101801880af) (w 0x16613384a50d01 0x53a02dc4af0e45 0x17e1e883cf0066 0x1be2030c6b708dd)))))) (q (q (q (q (q (w 0x7a019c3f30066 0x52c0b580450092 0x17da00fc03d0406 0x128c37340638012) (w 0x19e004862680cb 0x114c0cc81b502fd 0xa2034c21b08aa 0x1012014c1010b3e)) (q (w 0x1ae1148237086e 0x1d22036c26b090d 0x252038c0eb0cde 0x82c01f406180c2) (w 0x86c0c7801a807f 0xbe01783a08037 0x14a039c06304c1 0x12bc0114053894a))) (q (q (w 0x6e00d80688047 0x199202bc49500ad 0x1982034c64f07c6 0x19c203bc66507b6) (w 0x166203fc60d07e2 0x1992040c0010012 0x202043c67107c2 0x1d32033c06708ce)) (q (w 0x42cc80818012 0xd941c2804c8113 0x22e03c85ca809b 0x2015c0090055) (w 0x236040800900ee 0x16ec033878500b9 0xfac306405d8012 0x2402e808f8cc2)))) (q (q (q (w 0x10f202ec0810002 0x163c320409385fe 0xdc0498433012f 0xcc41ec808f0046) (w 0x8c0474037891e 0x1742dd80370b86 0x20403380010012 0x9f40c84023811a)) (q (w 0x5e402681070006 0x75c03286768007 0xcc400083d90012 0x172a01bc08d00ce) (w 0x6c10e8079017a 0x141828301090e 0x10cc032843d089e 0x18c0478037012e))) (q (q (w 0xcc400083d90012 0x8c046808100ce 0x97c1c8401b891e 0x41c035805b0532) (w 0x1154180841f05da 0x17dc23c808b006f 0x75c020833107b2 0x8c046848f0b86)) (q (w 0x19c0008081011e 0x22a026c0090036 0x134006840b0006 0x11540168041086e) (w 0x170c2fb808f03ae 0x24247801b08f2 0x19c198800107b2 0xe011808d0102))))) (q (q (q (q (w 0x6e01180910055 0x644121802f0c5d 0x172a007c199001e 0x24007840b006e) (w 0xf6422a84790102 0x23402083310002 0x75c3a1801b0146 0x162c33e8067095e)) (q (w 0x17dc1c9800308de 0x24000808f0012 0x24047400f8102 0xe200dc0810002) (w 0x1a1c0038043058a 0x18bc2ed80790c4e 0x17dc31f80570e7a 0x23400083d90012))) (q (q (w 0xc237858b0046 0x192a003c01b001e 0x19f403384a30f2a 0x234001846f0b16) (w 0xe00380090cee 0x1e32783ef0ce1 0x400480810b39 0x143431340038006)) (q (w 0xc33a400f88d2 0x13c33a4003801e 0x92007c0030cb2 0x1efc030870f059a) (w 0x11bc2c5867d0002 0xd5c15882e88037 0xcfc1b8836f0036 0x19f42ad807b00ea)))) (q (q (q (w 0x16342c585950d0a 0xc32c866b08de 0x74c00a401b8cea 0xdd42ed80270c2a) (w 0x1ca00ac5f706da 0x23a011c051023e 0x25401a802308ce 0x5419f854909ba)) (q (w 0x1e431385cb0d6a 0x19dc1ec80030cb2 0x123c37f87690002 0xc32c800f0036) (w 0xe3400640158cea 0x8a421d802705f6 0x17dc07e81d900a6 0x16a41ec808904da))) (q (q (w 0x172c074863f01ce 0x5406e85db01be 0x19d400080030cb2 0x342528088801b) (w 0x54074863f0cea 0x19da006c0030cb2 0x36006800f801e 0x114025818d0ae9)) (q (w 0x78c2fb85210076 0x19d436d8748802b 0x6e31f80030cb2 0x342dd82090c4d) (w 0x5bc09086268047 0xdb4362817f000a 0x1ea42ed83d90bee 0xc32c87490b16)))))))) (q (q (q (q (q (w 0x1dc39a800f0866 0x16ec2ce80550046 0x19d40008599001a 0xb24178828e800b) (w 0xd7419c807100fa 0x3dc07785a90b96 0x16ec000866b068a 0x16343428023001a)) (q (w 0x1d242c587a90bb6 0xdc400283b306de 0x196437f870f0036 0x9633a863f0006) (w 0x841f9800b000d 0x7404280490256 0x1438782b5004a 0x162c3d485db0036))) (q (q (w 0x41ec81e30e92 0x8c007800d0b76 0x196433a86ff0c7e 0x4404340058006) (w 0xf642fb801f00d2 0x5401e80768023 0xf640088123024a 0x176c1ba86688023)) (q (w 0x1431786c90037 0x19d400186590dfe 0x8c007800d0b76 0x75c095816e800b) (w 0x21c03b8017002a 0x4400980190106 0x12e2008c3d90bee 0xc40a9802902ee)))) (q (q (q (w 0x11c23381d7094a 0x17dc034808700ee 0x106403940118022 0x75c252855f0d02) (w 0x2c00e801a8027 0x19640098769000e 0x8c00280110006 0x400685bb001e)) (q (w 0x65437540078cea 0x75c252843300aa 0x4400385990b3a 0x16ec33a800107b2) (w 0x14011800f001a 0x114c2198076800f 0x189c1cf831908ce 0x123c3b4855903ae))) (q (q (w 0xd7419f80d90cfa 0x4042ed85cb06ea 0x1c1a2803f01a6 0xc32c8023000a) (w 0x16ec33a800107b2 0x53a002c00f001a 0x10cc252805900da 0x1bc361805e800f)) (q (w 0xcec1b683750bb6 0x1bfc237858b0cfa 0xcc37c82b5000e 0xf94332843307e6) (w 0x14306807f011e 0x19d400083d9001e 0x2413480030cb2 0x0))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h26 h28 h33 h42 h43 h44 h58 h59 h62 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1426,Z2692,Z4021⟩,⟨Z539,Z1614,(R Z3234 u59 59),Z539⟩,⟨Z815,(R u101 Z1939 101),Z3524,Z815⟩,⟨Z1076,Z2406,Z3829,Z1076⟩⟩,⟨⟨(R Z87 u74 74),Z1503,Z2802,(R Z4045 u26 26)⟩,⟨Z616,(R u101 (R u65 Z1698 65) 101),Z3294,Z616⟩,⟨Z920,Z2032,Z3620,Z920⟩,⟨(R u21 Z1133 21),(R Z2458 u44 44),Z3880,(R u21 Z1133 21)⟩⟩,⟨⟨Z164,Z1551,Z2855,Z4078⟩,⟨Z734,(R Z1788 u33 33),Z3328,Z734⟩,⟨Z959,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3716,Z959⟩,⟨Z1197,(R Z2590 u113 113),(R Z3944 u26 26),Z1197⟩⟩,⟨⟨Z317,Z1583,(R u122 (R u121 Z2976 121) 122),(R Z4146 u62 62)⟩,⟨Z791,Z1869,Z3463,Z791⟩,⟨(R Z1014 u28 28),(R Z2353 u62 62),Z3776,(R Z1014 u28 28)⟩,⟨(R (R Z1335 u74 74) u89 89),Z2652,(R Z3983 u26 26),(R (R Z1335 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1434,(R u37 (R u21 Z2720 21) 37),Z4027⟩,⟨Z546,(R Z1628 u28 28),(R (R Z3260 u123 123) u125 125),Z546⟩,⟨Z821,(R u37 Z1960 37),Z3560,Z821⟩,⟨(R u21 Z1085 21),Z2417,Z3854,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1529,Z2811,(R Z4049 u26 26)⟩,⟨Z647,(R u42 Z1727 42),Z3304,Z647⟩,⟨Z924,Z2043,Z3649,Z924⟩,⟨(R u85 Z1157 85),Z2484,(R Z3916 u62 62),(R u85 Z1157 85)⟩⟩,⟨⟨Z181,Z1557,Z2884,Z4096⟩,⟨Z764,Z1821,Z3339,Z764⟩,⟨Z970,(R (R Z2273 u106 106) u107 107),Z3724,Z970⟩,⟨Z1202,(R Z2615 u59 59),Z3953,Z1202⟩⟩,⟨⟨Z377,Z1587,Z3052,Z4155⟩,⟨Z796,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3491,Z796⟩,⟨Z1038,Z2370,Z3786,Z1038⟩,⟨(R (R (R Z1365 u11 11) u28 28) u59 59),Z2661,Z3994,(R (R (R Z1365 u11 11) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1452 21),Z2766,(R Z4034 u26 26)⟩,⟨Z565,(R Z1632 u28 28),Z3269,Z565⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z3591,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1106 85),(R Z2434 u107 107),Z3861,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1537,Z2832,Z4064⟩,⟨(R u10 Z683 10),(R Z1735 u33 33),Z3317,(R u10 Z683 10)⟩,⟨Z934,Z2054,Z3663,Z934⟩,⟨(R u85 Z1168 85),(R u57 Z2490 57),(R Z3923 u26 26),(R u85 Z1168 85)⟩⟩,⟨⟨Z185,Z1562,Z2907,Z4113⟩,⟨Z775,(R Z1842 u44 44),Z3390,Z775⟩,⟨Z985,(R u101 Z2304 101),Z3754,Z985⟩,⟨Z1221,(R (R Z2642 u113 113) u123 123),(R Z3964 u26 26),Z1221⟩⟩,⟨⟨(R u65 Z443 65),Z1592,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4163 u62 62)⟩,⟨Z805,(R u37 Z1906 37),Z3501,Z805⟩,⟨(R u21 Z1044 21),(R u43 Z2387 43),Z3816,(R u21 Z1044 21)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2665,Z4008,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1470,Z2792,(R Z4041 u26 26)⟩,⟨(R Z612 u74 74),Z1656,Z3282,(R Z612 u74 74)⟩,⟨Z896,Z2011,Z3612,Z896⟩,⟨(R u85 Z1111 85),Z2439,Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨Z151,Z1541,Z2840,Z4071⟩,⟨(R Z719 u74 74),(R u43 Z1773 43),Z3322,(R Z719 u74 74)⟩,⟨Z944,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3689,Z944⟩,⟨Z1182,(R Z2562 u58 58),Z3932,Z1182⟩⟩,⟨⟨Z287,Z1572,(R u57 Z2925 57),(R Z4139 u62 62)⟩,⟨Z781,Z1865,Z3415,Z781⟩,⟨Z992,(R u42 Z2336 42),Z3758,Z992⟩,⟨Z1228,Z2647,Z3973,Z1228⟩⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z1598,Z3211,(R u42 (R u10 Z472 10) 42)⟩,⟨Z809,(R u37 Z1913 37),Z3515,Z809⟩,⟨(R u85 Z1062 85),(R u43 Z2395 43),Z3822,(R u85 Z1062 85)⟩,⟨Z1421,Z2680,Z4016,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1428,(R u37 (R u21 Z2710 21) 37),Z4022⟩,⟨Z541,Z1620,(R Z3236 u59 59),Z541⟩,⟨Z816,(R u101 Z1940 101),Z3525,Z816⟩,⟨(R u21 Z1077 21),Z2411,Z3830,(R u21 Z1077 21)⟩⟩,⟨⟨Z88,Z1514,Z2803,(R Z4046 u26 26)⟩,⟨(R Z617 u74 74),Z1712,Z3298,(R Z617 u74 74)⟩,⟨Z921,Z2033,Z3632,Z921⟩,⟨(R u21 Z1142 21),(R Z2461 u44 44),Z3881,(R u21 Z1142 21)⟩⟩,⟨⟨Z175,Z1553,Z2859,Z4080⟩,⟨(R Z745 u11 11),Z1797,Z3331,(R Z745 u11 11)⟩,⟨Z962,Z2267,Z3718,Z962⟩,⟨Z1199,Z2594,Z3945,Z1199⟩⟩,⟨⟨(R Z326 u5 5),Z1584,(R u122 (R u121 Z2977 121) 122),Z4147⟩,⟨Z793,Z1870,Z3467,Z793⟩,⟨(R Z1015 u28 28),Z2358,Z3778,(R Z1015 u28 28)⟩,⟨Z1341,Z2655,(R Z3984 u26 26),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1437,(R u101 (R u85 Z2736 85) 101),Z4030⟩,⟨Z550,(R Z1629 u28 28),(R Z3261 u125 125),Z550⟩,⟨Z822,(R u37 Z1969 37),Z3572,Z822⟩,⟨(R u21 Z1086 21),Z2418,Z3858,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1530,Z2823,Z4050⟩,⟨Z648,(R u42 Z1729 42),Z3305,Z648⟩,⟨Z925,Z2045,Z3651,Z925⟩,⟨(R u85 Z1159 85),Z2485,Z3919,(R u85 Z1159 85)⟩⟩,⟨⟨Z182,Z1558,Z2885,(R Z4100 u62 62)⟩,⟨Z767,Z1822,Z3341,Z767⟩,⟨Z971,Z2276,Z3742,Z971⟩,⟨Z1213,(R Z2616 u59 59),(R Z3959 u62 62),Z1213⟩⟩,⟨⟨Z405,Z1588,(R (R (R Z3073 u44 44) u58 58) u59 59),(R Z4158 u62 62)⟩,⟨Z797,(R u101 Z1889 101),Z3495,Z797⟩,⟨Z1039,Z2371,Z3789,Z1039⟩,⟨(R (R (R Z1366 u11 11) u28 28) u59 59),Z2662,Z4000,(R (R (R Z1366 u11 11) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1456 21),(R Z2777 u62 62),(R Z4035 u26 26)⟩,⟨(R u10 Z576 10),Z1653,Z3270,(R u10 Z576 10)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),Z3604,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1108 85),Z2435,Z3862,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1538,Z2837,Z4066⟩,⟨(R u10 Z684 10),Z1754,Z3318,(R u10 Z684 10)⟩,⟨Z936,Z2055,Z3665,Z936⟩,⟨(R u85 Z1169 85),Z2541,Z3924,(R u85 Z1169 85)⟩⟩,⟨⟨Z186,Z1565,Z2910,Z4133⟩,⟨Z777,(R Z1844 u44 44),Z3399,Z777⟩,⟨Z988,(R (R Z2325 u105 105) u125 125),Z3755,Z988⟩,⟨Z1223,(R Z2643 u113 113),Z3965,Z1223⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1595,(R u57 Z3118 57),Z4164⟩,⟨Z806,(R u37 Z1907 37),Z3503,Z806⟩,⟨(R u21 Z1057 21),(R u43 Z2388 43),Z3817,(R u21 Z1057 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2674,Z4010,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1475 85),Z2793,(R Z4042 u26 26)⟩,⟨(R Z613 u74 74),Z1657,Z3283,(R Z613 u74 74)⟩,⟨Z899,Z2028,Z3613,Z899⟩,⟨(R u85 Z1112 85),Z2444,Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨Z160,Z1542,Z2841,Z4074⟩,⟨(R Z720 u74 74),(R u43 Z1774 43),Z3323,(R Z720 u74 74)⟩,⟨Z945,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3696,Z945⟩,⟨Z1187,(R Z2563 u58 58),(R Z3938 u62 62),Z1187⟩⟩,⟨⟨(R Z296 u69 69),Z1577,(R u57 Z2927 57),Z4140⟩,⟨Z783,Z1866,Z3420,Z783⟩,⟨Z1001,(R u42 Z2340 42),Z3762,Z1001⟩,⟨(R u57 Z1248 57),Z2649,(R Z3979 u62 62),(R u57 Z1248 57)⟩⟩,⟨⟨(R u42 (R u10 Z474 10) 42),Z1599,Z3225,(R u42 (R u10 Z474 10) 42)⟩,⟨Z810,(R u101 Z1934 101),Z3519,Z810⟩,⟨(R u85 Z1064 85),(R u43 Z2399 43),Z3823,(R u85 Z1064 85)⟩,⟨Z1422,Z2683,(R Z4017 u26 26),Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1431,(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨Z543,Z1626,(R (R Z3258 u123 123) u125 125),Z543⟩,⟨Z818,(R u101 Z1941 101),Z3557,Z818⟩,⟨(R u21 Z1080 21),Z2412,Z3833,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1525 u26 26) u62 62),Z2804,(R Z4047 u26 26)⟩,⟨(R Z640 u5 5),(R u42 Z1723 42),Z3299,(R Z640 u5 5)⟩,⟨Z922,Z2035,Z3635,Z922⟩,⟨(R u21 Z1144 21),Z2482,Z3883,(R u21 Z1144 21)⟩⟩,⟨⟨Z176,Z1554,Z2880,Z4086⟩,⟨(R Z747 u11 11),Z1801,Z3333,(R Z747 u11 11)⟩,⟨Z967,(R (R Z2270 u106 106) u107 107),Z3719,Z967⟩,⟨Z1200,Z2610,Z3946,Z1200⟩⟩,⟨⟨Z331,Z1585,(R u122 (R u121 Z2979 121) 122),(R Z4152 u62 62)⟩,⟨Z794,(R u37 Z1873 37),Z3475,Z794⟩,⟨Z1036,Z2359,Z3780,Z1036⟩,⟨(R (R Z1363 u28 28) u59 59),Z2656,Z3988,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1442,(R u101 (R u85 Z2742 85) 101),(R Z4032 u62 62)⟩,⟨Z555,Z1630,(R (R Z3263 u123 123) u125 125),Z555⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z3578,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),Z2424,Z3859,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1532,Z2829,Z4056⟩,⟨(R u10 Z677 10),(R u42 Z1730 42),Z3306,(R u10 Z677 10)⟩,⟨Z926,Z2048,Z3658,Z926⟩,⟨(R u85 Z1166 85),Z2486,Z3921,(R u85 Z1166 85)⟩⟩,⟨⟨Z183,Z1559,Z2888,Z4102⟩,⟨Z772,Z1828,Z3351,Z772⟩,⟨Z980,(R u37 Z2278 37),Z3749,Z980⟩,⟨Z1215,(R Z2618 u59 59),Z3960,Z1215⟩⟩,⟨⟨Z406,Z1589,(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z4159 u62 62)⟩,⟨Z800,(R u101 Z1891 101),Z3496,Z800⟩,⟨Z1040,Z2382,Z3791,Z1040⟩,⟨Z1384,Z2663,Z4002,Z1384⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1458 21),(R Z2778 u62 62),(R Z4037 u26 26)⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1654,Z3271,(R (R (R Z590 u11 11) u28 28) u44 44)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),Z3608,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1109 85),Z2437,Z3863,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,Z1539,Z2838,Z4067⟩,⟨Z687,Z1765,Z3319,Z687⟩,⟨Z941,Z2057,Z3668,Z941⟩,⟨(R u85 Z1170 85),Z2547,Z3925,(R u85 Z1170 85)⟩⟩,⟨⟨Z187,Z1566,Z2911,Z4134⟩,⟨Z779,Z1851,Z3412,Z779⟩,⟨Z989,Z2329,Z3756,Z989⟩,⟨Z1225,(R (R Z2644 u113 113) u123 123),Z3966,Z1225⟩⟩,⟨⟨(R u42 (R u10 Z463 10) 42),Z1596,(R Z3129 u62 62),(R Z4165 u62 62)⟩,⟨Z807,(R u37 Z1910 37),Z3505,Z807⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u43 Z2389 43),Z3820,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2677,(R Z4013 u62 62),(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1487 85),Z2794,(R Z4043 u26 26)⟩,⟨(R Z614 u74 74),Z1658,Z3292,(R Z614 u74 74)⟩,⟨(R Z904 u26 26),Z2030,Z3616,(R Z904 u26 26)⟩,⟨(R u21 Z1130 21),Z2445,Z3871,(R u21 Z1130 21)⟩⟩,⟨⟨Z161,Z1543,Z2849,Z4075⟩,⟨(R Z722 u74 74),(R u43 Z1782 43),Z3325,(R Z722 u74 74)⟩,⟨Z946,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3707,Z946⟩,⟨Z1191,(R Z2565 u58 58),Z3939,Z1191⟩⟩,⟨⟨(R Z297 u69 69),Z1580,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4141⟩,⟨Z784,Z1867,Z3439,Z784⟩,⟨(R Z1011 u28 28),(R u42 Z2342 42),Z3763,(R Z1011 u28 28)⟩,⟨(R u57 Z1251 57),Z2650,Z3980,(R u57 Z1251 57)⟩⟩,⟨⟨(R u42 (R u10 Z477 10) 42),Z1605,Z3231,(R u42 (R u10 Z477 10) 42)⟩,⟨Z811,(R u101 Z1936 101),Z3521,Z811⟩,⟨(R u85 Z1066 85),(R u43 Z2400 43),Z3824,(R u85 Z1066 85)⟩,⟨Z1423,Z2686,Z4018,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1432,(R u37 (R u21 Z2719 21) 37),Z4026⟩,⟨Z544,(R Z1627 u28 28),(R (R Z3259 u123 123) u125 125),Z544⟩,⟨Z819,Z1958,Z3559,Z819⟩,⟨(R u21 Z1081 21),Z2416,Z3835,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1527,Z2806,(R (R Z4048 u26 26) u62 62)⟩,⟨Z645,(R u42 Z1726 42),Z3300,Z645⟩,⟨Z923,Z2042,Z3645,Z923⟩,⟨(R u85 Z1156 85),Z2483,(R Z3901 u26 26),(R u85 Z1156 85)⟩⟩,⟨⟨Z180,Z1556,Z2881,Z4090⟩,⟨Z751,Z1818,Z3337,Z751⟩,⟨Z969,(R (R Z2272 u106 106) u107 107),Z3722,Z969⟩,⟨Z1201,Z2613,Z3952,Z1201⟩⟩,⟨⟨Z344,Z1586,(R u122 (R u121 Z2981 121) 122),Z4153⟩,⟨Z795,(R u37 Z1879 37),Z3488,Z795⟩,⟨Z1037,Z2369,Z3784,Z1037⟩,⟨(R (R (R Z1364 u11 11) u28 28) u59 59),Z2658,Z3992,(R (R (R Z1364 u11 11) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1444,Z2765,Z4033⟩,⟨(R Z560 u107 107),(R Z1631 u28 28),Z3264,(R Z560 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),Z3579,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),Z2428,Z3860,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1536,Z2830,(R Z4063 u62 62)⟩,⟨(R u10 Z678 10),(R u42 Z1732 42),Z3310,(R u10 Z678 10)⟩,⟨Z932,Z2051,Z3661,Z932⟩,⟨(R u85 Z1167 85),Z2487,Z3922,(R u85 Z1167 85)⟩⟩,⟨⟨Z184,Z1560,Z2906,(R Z4112 u62 62)⟩,⟨Z773,(R Z1839 u44 44),Z3353,Z773⟩,⟨Z983,(R u37 Z2290 37),Z3752,Z983⟩,⟨Z1219,(R (R Z2641 u113 113) u123 123),Z3963,Z1219⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z1591,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z4161⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),Z3500,Z804⟩,⟨Z1041,(R u43 Z2383 43),Z3810,Z1041⟩,⟨(R Z1388 u89 89),Z2664,Z4004,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1462 21),Z2790,(R Z4038 u26 26)⟩,⟨Z596,Z1655,Z3281,Z596⟩,⟨Z883,Z2009,Z3609,Z883⟩,⟨(R u85 Z1110 85),Z2438,Z3864,(R u85 Z1110 85)⟩⟩,⟨⟨Z149,Z1540,Z2839,Z4070⟩,⟨(R Z718 u74 74),(R u43 Z1770 43),Z3321,(R Z718 u74 74)⟩,⟨Z943,(R u42 (R u10 Z2135 10) 42),Z3670,Z943⟩,⟨(R u85 Z1171 85),Z2551,Z3931,(R u85 Z1171 85)⟩⟩,⟨⟨Z284,Z1571,(R u57 Z2923 57),Z4137⟩,⟨Z780,Z1863,Z3413,Z780⟩,⟨Z990,(R u42 Z2330 42),Z3757,Z990⟩,⟨Z1226,(R Z2645 u123 123),Z3972,Z1226⟩⟩,⟨⟨(R u42 (R u10 Z466 10) 42),Z1597,(R Z3208 u125 125),(R Z4167 u62 62)⟩,⟨Z808,(R u37 Z1911 37),Z3506,Z808⟩,⟨(R u85 Z1060 85),(R u43 Z2394 43),Z3821,(R u85 Z1060 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2679,(R Z4014 u62 62),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1496 u89 89) u125 125),Z2795,(R Z4044 u26 26)⟩,⟨(R Z615 u74 74),(R u101 (R u65 Z1692 65) 101),Z3293,(R Z615 u74 74)⟩,⟨(R Z908 u26 26),Z2031,Z3619,(R Z908 u26 26)⟩,⟨(R u21 Z1131 21),(R Z2457 u44 44),Z3875,(R u21 Z1131 21)⟩⟩,⟨⟨Z163,Z1546,Z2850,(R Z4077 u62 62)⟩,⟨(R Z723 u74 74),(R u43 Z1785 43),Z3327,(R Z723 u74 74)⟩,⟨Z954,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3708,Z954⟩,⟨Z1193,(R Z2567 u58 58),Z3940,Z1193⟩⟩,⟨⟨Z305,Z1582,(R u122 (R u121 Z2973 121) 122),Z4144⟩,⟨Z790,Z1868,Z3449,Z790⟩,⟨(R Z1013 u28 28),(R u42 Z2347 42),Z3775,(R Z1013 u28 28)⟩,⟨(R Z1256 u26 26),Z2651,Z3982,(R Z1256 u26 26)⟩⟩,⟨⟨(R (R u10 Z480 10) u26 26),Z1606,(R Z3233 u59 59),(R (R u10 Z480 10) u26 26)⟩,⟨Z813,(R u101 Z1937 101),Z3522,Z813⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u43 Z2401 43),Z3825,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1425,Z2689,Z4019,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
