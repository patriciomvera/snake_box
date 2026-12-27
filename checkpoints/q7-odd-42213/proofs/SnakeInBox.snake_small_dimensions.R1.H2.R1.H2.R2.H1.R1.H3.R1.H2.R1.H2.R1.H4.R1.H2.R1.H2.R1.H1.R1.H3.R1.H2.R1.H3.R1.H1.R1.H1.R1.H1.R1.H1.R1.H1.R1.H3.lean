import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1557972 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 114912455614661) (lf 3514795) (lf 141838207991812)) (node (lf 117110136316053) (lf 118211594469526) (lf 117110136316053) (lf 117110136316053)) (node (lf 1026915284316102788) (lf 15839568068) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 11437260579116744491030) (lf 14020088513050675347548) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 10134560903) (lf 15906480325) (lf 3441021) (lf 10134560903)) (node (lf 118207768879239) (lf 14967070875) (lf 118207768879239) (lf 118207768879239)) (node (lf 10920940888539839889416) (lf 132507057823949) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12685107355) (lf 17114718431) (lf 12685107355) (lf 12685107355))) (node (node (lf 110511187435657) (lf 62128917192777) (lf 116558836432926) (lf 110511187435657)) (node (lf 51131384569883) (lf 139103053717661) (lf 51131384569883) (lf 51131384569883)) (node (lf 3288719399) (lf 1974385) (lf 3288719399) (lf 3288719399)) (node (lf 34638307647519) (lf 3178761) (lf 34638307647519) (lf 34638307647519))) (node (node (lf 7748434236364146507923) (lf 14430134419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 53328528744465) (lf 140202699579599) (lf 53328528744465) (lf 53328528744465)) (node (lf 12148170899) (lf 16778936498) (lf 12148170899) (lf 12148170899)) (node (lf 125907840311429) (lf 3473717) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 9798992004) (lf 110514207752328) (lf 3424613) (lf 9798992004)) (node (lf 117110136283269) (lf 5839167513) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239724216359) (lf 16040648871) (lf 30239724216359) (lf 30239724216359)) (node (lf 11437512784544503480342) (lf 16980599021) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 13355901063) (lf 5436465167) (lf 3383707) (lf 13355901063)) (node (lf 118209782210711) (lf 68725987057749) (lf 118209782210711) (lf 118209782210711)) (node (lf 11342749833) (lf 130307497500845) (lf 11342749833) (lf 11342749833)) (node (lf 68723570860085) (lf 2089185) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 112710479126669) (lf 132505178595529) (lf 1490998) (lf 112710479126669)) (node (lf 86441664369572614550798358) (lf 69825498701911) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226791) (lf 16175194349) (lf 12819226791) (lf 12819226791)) (node (lf 1613893) (lf 3522841) (lf 1613893) (lf 1613893))) (node (node (lf 29139004497941) (lf 51132995510293) (lf 29139004497941) (lf 29139004497941)) (node (lf 123705863938193) (lf 1843297) (lf 123705863938193) (lf 123705863938193)) (node (lf 837769598330101906) (lf 7852564533) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1026937276964839556) (lf 3506487) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 13221568645) (lf 1695949) (lf 3408241) (lf 13221568645)) (node (lf 47832447000599) (lf 6510256201) (lf 47832447000599) (lf 47832447000599)) (node (lf 11342766215) (lf 15973531814) (lf 11342766215) (lf 11342766215)) (node (lf 12282290327) (lf 1139548160517701820) (lf 12282290327) (lf 12282290327))) (node (node (lf 22541666230281) (lf 14966972615) (lf 3539327) (lf 22541666230281)) (node (lf 10268893333) (lf 139103053766869) (lf 10268893333) (lf 10268893333)) (node (lf 1532077) (lf 1957999) (lf 1532077) (lf 1532077)) (node (lf 103916399665309) (lf 139654890127584) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1187857) (lf 123709085524113) (lf 1835104) (lf 1187857)) (node (lf 8191210140077751713934) (lf 69825364418591) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 62125695672361) (lf 1007735) (lf 62125695672361) (lf 62125695672361)) (node (lf 117111747322053) (lf 3408169) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 46732801187861) (lf 120960574963908) (lf 46732801187861) (lf 46732801187861)) (node (lf 55528357437477) (lf 15101304993) (lf 55528357437477) (lf 55528357437477)) (node (lf 11363716799950764785684) (lf 8523849851) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430052551) (lf 3342667) (lf 14430052551) (lf 14430052551)))) (node (node (node (lf 13221666949) (lf 14027432133) (lf 3449251) (lf 13221666949)) (node (lf 87421443301523) (lf 1794139) (lf 87421443301523) (lf 87421443301523)) (node (lf 819750800968704134) (lf 1941613) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1482921) (lf 14093884496544902398014) (lf 1482921) (lf 1482921))) (node (node (lf 110511187370119) (lf 16040714383) (lf 1277980) (lf 110511187370119)) (node (lf 87421711769747) (lf 139103322218709) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992677) (lf 17114718415) (lf 12684992677) (lf 12684992677)) (node (lf 1135011022429913260) (lf 3252619) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 10134659219) (lf 14430150867) (lf 2080894) (lf 10134659219)) (node (lf 53328528793625) (lf 123710025162911) (lf 53328528793625) (lf 53328528793625)) (node (lf 3959857203) (lf 811059) (lf 3959857203) (lf 3959857203)) (node (lf 117111478853765) (lf 3326251) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 117108525670547) (lf 103367511432038389123694614) (lf 117108525670547) (lf 117108525670547)) (node (lf 125905424130181) (lf 107598678076773038304280612) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058197) (lf 17114816699) (lf 12685058197) (lf 12685058197)) (node (lf 13893165191) (lf 3375457) (lf 13893165191) (lf 13893165191))))) (node (node (node (node (lf 1106053) (lf 110514274869385) (lf 3539297) (lf 1106053)) (node (lf 99516339626117) (lf 122060220711062) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026919682362613892) (lf 15839568036) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11437512784544503578662) (lf 14020088513050675347516) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 11208302727) (lf 13758931085) (lf 3473789) (lf 11208302727)) (node (lf 118208171532435) (lf 14698569883) (lf 118208171532435) (lf 118208171532435)) (node (lf 10920940892388331913224) (lf 132507057823917) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12819325083) (lf 1148555359906676926) (lf 12819325083) (lf 12819325083))) (node (node (lf 6198790635083801870468) (lf 62128917192721) (lf 1376296) (lf 6198790635083801870468)) (node (lf 51131384602653) (lf 139103053652125) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228259887) (lf 13577312605488510992464) (lf 4228259887) (lf 4228259887)) (node (lf 69823216672815) (lf 3408153) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1220629) (lf 14698569875) (lf 1220629) (lf 1220629)) (node (lf 88521357631633) (lf 122609976598687) (lf 88521357631633) (lf 88521357631633)) (node (lf 12550856883) (lf 8389566565) (lf 12550856883) (lf 12550856883)) (node (lf 125908377182341) (lf 3522869) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1409359877) (lf 114362699792520) (lf 3457381) (lf 1409359877)) (node (lf 1237015) (lf 6510272585) (lf 1237015) (lf 1237015)) (node (lf 30239321546759) (lf 1949894) (lf 30239321546759) (lf 30239321546759)) (node (lf 12282388647) (lf 16980599005) (lf 12282388647) (lf 12282388647))) (node (node (lf 13356032135) (lf 14966989007) (lf 3408255) (lf 13356032135)) (node (lf 118209782145159) (lf 68725987057693) (lf 118209782145159) (lf 118209782145159)) (node (lf 792726454291169416) (lf 1080994217999302828) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 33538661785629) (lf 2072817) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 87420906365063) (lf 114912858284177) (lf 1638472) (lf 87420906365063)) (node (lf 86441664369572614550765582) (lf 69825498701855) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16040452263) (lf 16175194321) (lf 16040452263) (lf 16040452263)) (node (lf 55531042054213) (lf 3490079) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 46731190542357) (lf 121510330785989) (lf 46731190542357) (lf 46731190542357)) (node (lf 1008894837821505688) (lf 12986944728738600452128) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1482805) (lf 8523800663) (lf 1482805) (lf 1482805)) (node (lf 1630279) (lf 3522871) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074117765) (lf 1794253) (lf 3457393) (lf 11074117765)) (node (lf 47832446984211) (lf 6510256153) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282355879) (lf 62129454227497) (lf 12282355879) (lf 12282355879)) (node (lf 1499317) (lf 2089087) (lf 1499317) (lf 1499317))) (node (node (lf 40134926082057) (lf 16040714439) (lf 1179664) (lf 40134926082057)) (node (lf 10268893321) (lf 121510733455517) (lf 10268893321) (lf 10268893321)) (node (lf 1532079) (lf 69826572574767) (lf 1532079) (lf 1532079)) (node (lf 139100906021045) (lf 3162371) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674566190327676371080) (lf 132505178546321) (lf 1867876) (lf 7674566190327676371080)) (node (lf 1318945) (lf 123710025195735) (lf 1318945) (lf 1318945)) (node (lf 62125695639569) (lf 974899) (lf 62125695639569) (lf 62125695639569)) (node (lf 125907840344261) (lf 3522857) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 46732801122309) (lf 120960574963860) (lf 46732801122309) (lf 46732801122309)) (node (lf 55528894308389) (lf 1013431976714698912) (lf 55528894308389) (lf 55528894308389)) (node (lf 11363716796102272647188) (lf 16980599003) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118210990497927) (lf 3293521) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13221798021) (lf 14832771277) (lf 3375485) (lf 13221798021)) (node (lf 118207768879251) (lf 14967087323) (lf 118207768879251) (lf 118207768879251)) (node (lf 1384489) (lf 68727060930661) (lf 1384489) (lf 1384489)) (node (lf 1482905) (lf 14093884496544365527102) (lf 1482905) (lf 1482905))) (node (node (lf 110512261111943) (lf 1712209) (lf 116558702215196) (lf 110512261111943)) (node (lf 120407194837147) (lf 123709890928797) (lf 120407194837147) (lf 120407194837147)) (node (lf 11611185293) (lf 17114718383) (lf 11611185293) (lf 11611185293)) (node (lf 1564735) (lf 3293443) (lf 1564735) (lf 1564735))) (node (node (lf 12013707411) (lf 14698586323) (lf 123158724870216) (lf 12013707411)) (node (lf 18143888220177) (lf 123710025097375) (lf 18143888220177) (lf 18143888220177)) (node (lf 3959873587) (lf 2056403) (lf 3959873587) (lf 3959873587)) (node (lf 125907571875973) (lf 3375413) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 117110136283283) (lf 118211661586583) (lf 117110136283283) (lf 117110136283283)) (node (lf 125906229502117) (lf 107598678058756990325784612) (lf 125906229502117) (lf 125906229502117)) (node (lf 12148056213) (lf 1144052860663316666) (lf 12148056213) (lf 12148056213)) (node (lf 14430036103) (lf 3408225) (lf 14430036103) (lf 14430036103))))) (node (node (node (node (lf 1204357) (lf 114362699792580) (lf 3375461) (lf 1204357)) (node (lf 117108525670533) (lf 6510272597) (lf 117108525670533) (lf 117108525670533)) (node (lf 1026919682631049348) (lf 15369535652) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11437512784544503578646) (lf 14020088513050675216444) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 13355786375) (lf 15906611405) (lf 3539325) (lf 13355786375)) (node (lf 118209782145171) (lf 9224371956933029675162) (lf 118209782145171) (lf 118209782145171)) (node (lf 11342766245) (lf 139104127590605) (lf 11342766245) (lf 11342766245)) (node (lf 1548349) (lf 2089213) (lf 1548349) (lf 1548349))) (node (node (lf 86321394720901) (lf 101553901283135817486237712) (lf 117659019165736) (lf 86321394720901)) (node (lf 8117288054694580748428) (lf 9298167940976811278492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11879702695) (lf 13577312605488510992432) (lf 11879702695) (lf 11879702695)) (node (lf 69823216672799) (lf 3473689) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 29139004465171) (lf 981902380739747986) (lf 29139004465171) (lf 29139004465171)) (node (lf 123705863954585) (lf 140202699579551) (lf 123705863954585) (lf 123705863954585)) (node (lf 12282388627) (lf 8389566549) (lf 12282388627) (lf 12282388627)) (node (lf 954875284611965060) (lf 3408183) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 2483200005) (lf 114362699776136) (lf 3539301) (lf 2483200005)) (node (lf 30238650343447) (lf 6510272537) (lf 30238650343447) (lf 30238650343447)) (node (lf 1324087980348203014) (lf 1949862) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12282388631) (lf 16980484317) (lf 12282388631) (lf 12282388631))) (node (node (lf 1122313) (lf 16040730831) (lf 3441023) (lf 1122313)) (node (lf 1253401) (lf 68725718556701) (lf 1253401) (lf 1253401)) (node (lf 163831125229612) (lf 1135039063399170220) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723570810925) (lf 2072801) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 96217938927759) (lf 123709085556937) (lf 1736788) (lf 96217938927759)) (node (lf 8191075032088930599054) (lf 69825364451415) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16040452239) (lf 1085498367919390896) (lf 16040452239) (lf 16040452239)) (node (lf 55531042086981) (lf 3522847) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 46732801155093) (lf 117112149942421) (lf 46732801155093) (lf 46732801155093)) (node (lf 1351717) (lf 15101321437) (lf 1351717) (lf 1351717)) (node (lf 11363464594523139899412) (lf 8523800631) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211393167559) (lf 3547567) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13221601413) (lf 1794255) (lf 3482023) (lf 13221601413)) (node (lf 47832447049751) (lf 5704851481) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745419399) (lf 57731139051561) (lf 11745419399) (lf 11745419399)) (node (lf 1499305) (lf 14093884496544902529118) (lf 1499305) (lf 1499305))) (node (node (lf 79791760605864921497911300) (lf 16040845519) (lf 1245208) (lf 79791760605864921497911300)) (node (lf 720660063086346376) (lf 139103053766813) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12483674284) (lf 1648386740299874350) (lf 12483674284) (lf 12483674284)) (node (lf 103915996946589) (lf 3187075) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 7674638256168252850316) (lf 8855446076609906966672) (lf 1966192) (lf 7674638256168252850316)) (node (lf 18144022470681) (lf 123710025162959) (lf 18144022470681) (lf 18144022470681)) (node (lf 132503030833297) (lf 1007715) (lf 132503030833297) (lf 132503030833297)) (node (lf 112713432342661) (lf 3244331) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 117108257235091) (lf 117112082825364) (lf 117108257235091) (lf 117108257235091)) (node (lf 55528894275589) (lf 1876069) (lf 55528894275589) (lf 55528894275589)) (node (lf 11363716799950764670996) (lf 16980598971) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 13490512007) (lf 3359063) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 1105927) (lf 15906513101) (lf 3391869) (lf 1105927)) (node (lf 87421443301511) (lf 16846135515) (lf 87421443301511) (lf 87421443301511)) (node (lf 26940786663461) (lf 68726792429645) (lf 26940786663461) (lf 26940786663461)) (node (lf 1384601) (lf 14093884494345342271550) (lf 1384601) (lf 1384601))) (node (node (lf 110510650499205) (lf 62128917192783) (lf 139648446742556) (lf 110510650499205)) (node (lf 981886983818403986) (lf 139103053717709) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15906218149) (lf 16040714415) (lf 15906218149) (lf 15906218149)) (node (lf 34638576148511) (lf 3350935) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 12013723795) (lf 14295916691) (lf 123159664394326) (lf 12013723795)) (node (lf 53328528777241) (lf 140202699612375) (lf 53328528777241) (lf 53328528777241)) (node (lf 3691405331) (lf 2056371) (lf 3691405331) (lf 3691405331)) (node (lf 125908377247941) (lf 3391797) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 117108525703317) (lf 122060220809414) (lf 117108525703317) (lf 117108525703317)) (node (lf 125906229436549) (lf 107598678076773038304034852) (lf 125906229436549) (lf 125906229436549)) (node (lf 846776247694688404) (lf 2072701) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 963883583378350214) (lf 3473761) (lf 963883583378350214) (lf 963883583378350214))))) (node (node (node (node (lf 1204359) (lf 936859236700815496) (lf 3391845) (lf 1204359)) (node (lf 117110136348821) (lf 5839167561) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368103) (lf 129757741613220) (lf 1368103) (lf 1368103)) (node (lf 11437512780695877238806) (lf 114852565098911132447113276) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 11208417415) (lf 1695823) (lf 3359103) (lf 11208417415)) (node (lf 118208171532423) (lf 1810525) (lf 118208171532423) (lf 118208171532423)) (node (lf 11342766217) (lf 139104127590573) (lf 11342766217) (lf 11342766217)) (node (lf 33539064504349) (lf 2089201) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 95118293082253) (lf 123709085573321) (lf 1474612) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 1826911) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16040468655) (lf 13577312604388730732592) (lf 16040468655) (lf 16040468655)) (node (lf 1144019321196298414) (lf 3490073) (lf 1144019321196298414) (lf 1144019321196298414))) (node (node (lf 46732801122323) (lf 1744981) (lf 46732801122323) (lf 46732801122323)) (node (lf 123705863938201) (lf 9371954918371161129118) (lf 123705863938201) (lf 123705863938201)) (node (lf 12550824083) (lf 8389566517) (lf 12550824083) (lf 12550824083)) (node (lf 1026932878649892996) (lf 3424567) (lf 1026932878649892996) (lf 1026932878649892996)))) (node (node (node (lf 11074084997) (lf 181425459019852) (lf 3342703) (lf 11074084997)) (node (lf 47830836387863) (lf 5839069209) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745435815) (lf 1622182) (lf 11745435815) (lf 11745435815)) (node (lf 12819292327) (lf 16980353213) (lf 12819292327) (lf 12819292327))) (node (node (lf 40134925950983) (lf 14027448463) (lf 3506559) (lf 40134925950983)) (node (lf 10330320810210796666888) (lf 123709890978005) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1433773) (lf 1135037413527748780) (lf 1433773) (lf 1433773)) (node (lf 68723570810909) (lf 1974497) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 113810124955783) (lf 114912724066449) (lf 1753174) (lf 113810124955783)) (node (lf 8191210140627843072142) (lf 69825364418639) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 62125695688745) (lf 958515) (lf 62125695688745) (lf 62125695688745)) (node (lf 55531042021381) (lf 3227943) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 29139004465157) (lf 121510330671253) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140078370853) (lf 15101321377) (lf 29140078370853) (lf 29140078370853)) (node (lf 11363716799950764785700) (lf 7986667575) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 13893181639) (lf 3293515) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 11074183301) (lf 14631420108) (lf 3252619) (lf 11074183301)) (node (lf 47832446984199) (lf 6510157849) (lf 47832446984199) (lf 47832446984199)) (node (lf 12282290311) (lf 62129453998121) (lf 12282290311) (lf 12282290311)) (node (lf 1499289) (lf 14093884496544902529086) (lf 1499289) (lf 1499289))) (node (node (lf 110510650499207) (lf 14966972559) (lf 98966515908636) (lf 110510650499207)) (node (lf 17044376608787) (lf 123709890928845) (lf 17044376608787) (lf 17044376608787)) (node (lf 11879686309) (lf 16175194319) (lf 11879686309) (lf 11879686309)) (node (lf 139100905971869) (lf 3227907) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7674638256168252833928) (lf 5839167571) (lf 2064508) (lf 7674638256168252833928)) (node (lf 53328528793629) (lf 140202833862871) (lf 53328528793629) (lf 53328528793629)) (node (lf 3691421747) (lf 1007667) (lf 3691421747) (lf 3691421747)) (node (lf 125908377215173) (lf 3309867) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 99516339626131) (lf 120960574849172) (lf 99516339626131) (lf 99516339626131)) (node (lf 125905692598437) (lf 107598678076773038304280644) (lf 125905692598437) (lf 125905692598437)) (node (lf 12148170901) (lf 17114816731) (lf 12148170901) (lf 12148170901)) (node (lf 14430101703) (lf 3318163) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 1006706695) (lf 14832738501) (lf 3416479) (lf 1006706695)) (node (lf 118208171548823) (lf 16846151899) (lf 118208171548823) (lf 118208171548823)) (node (lf 10920940892388331929636) (lf 68726792429613) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100067639099544) (lf 17114816751) (lf 100067639099544) (lf 100067639099544))) (node (node (lf 110511187370117) (lf 62128917192781) (lf 1294366) (lf 110511187370117)) (node (lf 1286173) (lf 121510330736797) (lf 1286173) (lf 1286173)) (node (lf 15906349229) (lf 1144046262788145326) (lf 15906349229) (lf 15906349229)) (node (lf 69823216705591) (lf 3547567) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 14161240211) (lf 14698602707) (lf 125359358771296) (lf 14161240211)) (node (lf 53328528777233) (lf 122610245099679) (lf 53328528777233) (lf 53328528777233)) (node (lf 12550840499) (lf 1728691) (lf 12550840499) (lf 12550840499)) (node (lf 117111747289221) (lf 3424565) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 117108257235077) (lf 122060220809366) (lf 117108257235077) (lf 117108257235077)) (node (lf 810742502202318980) (lf 130307497435301) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1499191) (lf 68726792364093) (lf 1499191) (lf 1499191)) (node (lf 1646665) (lf 3490145) (lf 1646665) (lf 1646665))))))
set_option maxRecDepth 65536 in
private def p1557972 : Prog := (q (q (q (q (q (q (q (q (q (w 0x714230c3710731 0xfc004446386da 0x107c20344658072 0xb86170827c880f) (w 0x118a1fac42907e9 0x107c20e44678596 0xe641ab8184883b 0x6403c80088733)) (q (w 0x612234c27104e6 0x10a4213446b82ae 0x22214c41b084f 0x9d204cc099013a) (w 0x5c2236c08903b2 0x674221446f80d2 0x11ce1d6845088e3 0xe9422b447588ae))) (q (q (w 0x10641ef447788b2 0x11e60f8830e87bf 0xa021ffc40107fd 0x11c421a447b83e2) (w 0x11f616c827e88e3 0xa0a23fc1d104e1 0x9da240c2e503e6 0xd3c0b6448383a2)) (q (w 0xfdc1f7416d82ea 0x5d6096820f07ae 0xf621a7c07b0011 0x9ca1dec12d077a) (w 0xb0413943d984b2 0xacc15f821687df 0x82410c820a890b 0xf7620f83dc890f)))) (q (q (q (w 0xa0a20fc1f30501 0xf5c096448985b2 0x122e10f821687af 0x26c004448d8536) (w 0xf7c210448f8142 0x11a6242846887bf 0xe12242c3df0709 0xa741b043858556)) (q (w 0x124e0f8844e8923 0x120a24ac2970896 0x86c13b4483857e 0x85c23281d1041a) (w 0xec2232c25b04ba 0xa741d1832f069a 0x80410b829b0562 0x9d413981d103ae))) (q (q (w 0x1d4004420188ca 0x806100832f80fe 0xb1206fc0df05d5 0x9cc23481df053a) (w 0x123413941df84ea 0x96413f832f04ea 0x2c40ef848e858b 0xe2c1b041df84b2)) (q (w 0x2c404d827302d2 0x1132058c259058a 0xd36225832f8522 0x2c40b481df06c1) (w 0x66c04d81190266 0x96421a82c5032e 0xac174811b069a 0x1254249844f03ee))))) (q (q (q (q (w 0x2c424a84708163 0x77e142844c8163 0x7bc10042c58162 0x51422583090056) (w 0x67408c812f0292 0xa2c01582e9032e 0xc120a2c2c50162 0x214004414983ae)) (q (w 0xaac242816e8403 0x10d2162c367035e 0x2c6058828d028a 0xf9a0a2c0590011) (w 0xeda1a6c42d0832 0xe2e00083d5082e 0xc04182813d0659 0xa921f3c1e30747))) (q (q (w 0xc0205dc0bb056a 0xc9418142a5864a 0x59c1ba8360856b 0xdd60ab818282cf) (w 0x33c06681a3038d 0x58e0b18360838f 0xd82216c0f3023d 0xde409a446586e6)) (q (w 0xf261df83c886f3 0x2035c06b086d 0xc021dbc3b9076e 0x6c07f43b9844a) (w 0x103e1de840e886f 0xfaa1e9c3bf07a5 0xefc1f143eb877e 0xe2e1c5812c877f)))) (q (q (q (w 0x4b21f1c3a708b1 0x6c409a412d87aa 0x104a0d8c439036a 0xf561fe81b5882a) (w 0xc0a035c06d00d5 0x2340c443fd864e 0x37421c441386da 0xed41d9800088d3)) (q (w 0xed60e284128767 0xd82209c3d1023d 0xd4c0c0447184c6 0x74c18041818312) (w 0xaf415882168313 0x121612c827e86a7 0xc12246c25d0011 0xc54090448f83c6))) (q (q (w 0xc8c180449381e6 0x9740b283608647 0x125e0cd8446892b 0xad421bc4370601) (w 0x79418242b5864a 0xd840b4800501fe 0x126615a821706e6 0x126424dc25f042d)) (q (w 0x9741f742b5856a 0x127618d83808933 0x9da0d0c1a10371 0xfc10641b98392) (w 0xea40588450807f 0xd6417c449f88b2 0x5ca251c1730943 0xbe417e835904d2)))))) (q (q (q (q (q (w 0x106c1ed84050702 0xc6c18980f306ce 0xd6616a827c84d3 0x101612f82d304f9) (w 0x106e05282610501 0xcfa047c08f0881 0xb4423144418466 0x102620c8408894b)) (q (w 0x102a20cc31b0705 0x10c105440b882a 0x129e012830e882b 0x82a254c2d70505) (w 0xc840c444ab83ea 0xf361f683cc8313 0xfb6009813b0201 0x2240c0a70901))) (q (q (w 0xfc410740018776 0xeee20083c6841f 0xf3a1e3c4010795 0xfdc1f943cb882e) (w 0x61fb8000879f 0xbf21f8c0f30945 0x76400443f381e6 0x1024250816e87ef)) (q (w 0xe0c2128421077e 0xd9c07983130636 0x10261b184188803 0x32420480c10701) (w 0x10c421583cd083a 0xdc416881c5094a 0xbe220bc3630636 0x5bc1aa83e10816)))) (q (q (q (w 0x3cc1b483130802 0xf8620083570636 0x107417c83550701 0x83a17cc363080e) (w 0xe42107c23d047e 0x1240be832b06ba 0x11e06383ed008e 0x2ea024c35b0501)) (q (w 0x2ee1b982df04be 0x58413080a300c1 0x10e203bc0770172 0x2205cc43301c6) (w 0x21c13940e38112 0xb8211fc2c1047b 0xaf423f435d83da 0x1006044827286e7))) (q (q (w 0x9f220cc10b030d 0x612210c25903e2 0x109c1cc44a1811a 0xe6620183f907d6) (w 0x10e21fcc3710811 0x107a11ec259047a 0x8fc21e441f814e 0x50e0a18182887b)) (q (w 0xc2a0c1c23d0899 0x6c00444a383e2 0x12b612c823e894b 0x11ea006c00d0241) (w 0x38c22644af84b2 0x12ce04681868963 0xacc15f835d042d 0x44c18644b584b2))))) (q (q (q (q (w 0x7cc05582808227 0xe741a8839a896f 0xed41a684668737 0x9d410f81e6873b) (w 0x1403d821f84e6 0x9cc2458274876b 0xb7c17182168917 0x12ee14b844a8973)) (q (w 0x29c25ec1fb0501 0x12fe0f68216814f 0x8a412283cf07ad 0xbac0ad831d063e) (w 0xffc0c280cb0702 0x10bc1f583cd083a 0x118c08484310856 0xb2c1b18371073a))) (q (q (w 0x56e1b681c5011a 0x56c15382a90305 0x114c1a0845703fe 0x64c1d583e30892) (w 0x8f20c1c4bb087e 0xec2114c439096a 0x9641748229087a 0xec411f84388453)) (q (w 0xba412c82290726 0x8f6149844c8453 0x60e25d81830452 0x114c22b82ab02b5) (w 0xd041d583e30892 0x10841d0831082b7 0x8fe083822983e2 0xd3a122c2c70841)))) (q (q (q (w 0x7441068275006e 0x8ec1078299042e 0xd44259420f88da 0xbe41c0811d06ae) (w 0x100c1fd83eb083a 0xef4122820f05d6 0xd8c189825902a2 0x7040de84530636)) (q (w 0xd1c1ea82ea823b 0x3c417c84128533 0x91414c820f077a 0x9640de81c1023a) (w 0x3c6229831b0626 0x12c40f980370411 0xbdc0e4827500f6 0x101c20e838106aa))) (q (q (w 0x8fc078818107ca 0xc4c15583630636 0x114c219845708aa 0xe941ae8449011a) (w 0x64c12c815b04ce 0xdb41cc40f183fe 0xcfc097832a823b 0x85c14f83110722)) (q (w 0xa0410580270496 0x240f9803704fa 0x11b41ec807b02f2 0x1520bcc25906e6) (w 0x5f41f68101026e 0x9bc01b800902c2 0x9f4102820b046e 0xbac10b84bf0476))))))) (q (q (q (q (q (q (w 0x5e415382b1071e 0x116416581c5023a 0xdcc224808d0866 0x11b40ad80f10762) (w 0x64c0ff811b04b2 0xba405f80eb087e 0x12ec0c1823d015a 0x3ae12c846c817f)) (q (w 0x3c612781d50419 0xa0415081d1097d 0x28c0308275090a 0x18612c816100f6) (w 0x82a0adc15f02f9 0x92c105415f806e 0xb0c10b81ed02f3 0x6dc01e8083008e))) (q (q (w 0x121c0f48208808f 0x11220c1c0370303 0x3ac00441b78326 0x18612c841f00c2) (w 0x6f6129803d0415 0xc3c185814b0231 0x6c40ad81348383 0x83402681550036)) (q (w 0x20c022805300ae 0x10e405c8253007a 0x2ec023404d8866 0x11e21984390172) (w 0x82a01ec03d01e1 0x10ca02bc03704a6 0xc0f98181006e 0x7c408d81c0806f)))) (q (q (q (w 0x12ec05f8061006e 0x8402140378326 0x82c24382548107 0x7c414080830173) (w 0xba405683a706ba 0x3ac12c80510236 0xa6c12482e68107 0xf640f8827d0416)) (q (w 0xba4021800900f6 0xc4205dc0eb04b2 0x84013820b0696 0x2b405d81f30502) (w 0x20c12c80510236 0x2e4115820a8107 0x10c0f880b984fa 0x2e2021c25901d6))) (q (q (w 0x10c0f982810042 0xba405682590106 0x812021c0510236 0x812028c20b0022) (w 0x10c11e408383d2 0x8f201bc0370976 0xde25d803700c2 0x22021c07b04e9)) (q (w 0x92c24d406184c2 0x7c4028803d04fa 0x1dc17284810012 0x6f402b8008807b) (w 0x11c0c1800880af 0x10cc02b83b1095a 0x11c1d8405780ee 0x15c0f98009009a))))) (q (q (q (q (w 0x10fc219803d00ee 0x37408d82e908d2 0x12ec01b80e101b2 0x8b419f4037889e) (w 0x11e16e827c807b 0xe4c185849f0619 0x15e1578216809b 0x75c0804077856e)) (q (w 0x25604a84168173 0x129a05dc09f08f9 0xe400440bf8046 0x2e60ec80b881b3) (w 0x37618580b10619 0x2e413b40e18662 0x3ae08b830e8173 0x812070c0e10729))) (q (q (w 0x75c13840f183e2 0x30606080c88203 0x66138801904e5 0x55604281d904ed) (w 0xce40adc1ef0615 0x60e11780ce8303 0x8220d8c13d01fd 0x14404141bd83e2)) (q (w 0x7a61df840c8107 0x7b613f82310501 0xf620f9c1570941 0x7dc17041ff8582) (w 0x8be0f88486841f 0x9fa0f9c1c503e5 0x96411bc27d0052 0x8fe1e383e88477)))) (q (q (q (w 0xc2c08a8235067d 0x8ac24d4245861e 0x82c24382810506 0x912124c023004e) (w 0x9c2548283075e 0xa02122c1fb061e 0x9641b9424b804e 0x96403e83ee849f)) (q (w 0x32411f818484a7 0x8fe0eb82768193 0x97413940818102 0x9be130847a84ab) (w 0x7c40e08249061d 0xa6612f827e8493 0x6c618281b10601 0x3fa150c21305cd))) (q (q (w 0x7ec03042a98276 0xcfa030c28304fe 0x68c05e4147828e 0x91c1268216817b) (w 0x11e12f80468347 0xe1205ec0bd0199 0x11fa066c371035e 0xd341cb42ab856e)) (q (w 0xdc416483948587 0xb7611981fc8597 0x9ba0dcc0630371 0x88c0f3426f8136) (w 0xb961b483f285c3 0xfc2066c3670199 0x9741da42e786d2 0xb2e1b582ca85ef)))))) (q (q (q (q (q (w 0xbea07ac0f502e5 0xbee1b4817303d2 0x576049815d030d 0xb9a0c3c39f06c1) (w 0x28c03042e7880e 0x1012051c00505b2 0xb3c0ba431d83e2 0x6441884175859a)) (q (w 0xf02166c4af03e2 0xdd201ac0350766 0x3cc0b942c38586 0xb3e034843a82e7) (w 0xc7e08881fb061d 0xcae112821d05e5 0xd3e0ec807f04ed 0xc2a012c02503f9))) (q (q (w 0xc0a1a8c30d0056 0xac1254357886e 0x3cc1b4816e8497 0x5660ac816e86bb) (w 0x42e096810b076d 0x4aa1b5c097076d 0x1cc1db4105820a 0x48c0a0810c8257)) (q (w 0xc4091410d8242 0x2e005800c8063 0x360a8814f0259 0xaa2090c1a902b1) (w 0xc9c07f40138026 0x13c05e80ce8283 0xc6c17e404f813a 0x2f60738438813b)))) (q (q (q (w 0xe2a067c333072d 0xc32073c06700e6 0x3dc1fe41518882 0x5660f5827881ef) (w 0x3020f5c1e50745 0x8e40e340c18186 0x702061c33d046a 0x52c18741c785ba)) (q (w 0x48c1e5800c84f3 0x504182410d821a 0x3f418241238602 0x9c187414183b6) (w 0x5460a8830e804f 0x56a152c1d30549 0xc07f415b866e 0xd5c09b83028553))) (q (q (w 0xc0f28122826f 0x44e19d811285bb 0x992077c0ef02dd 0x57202fc05f0546) (w 0xda407a415d86de 0x2761b1809c81eb 0x13a0b7c3630939 0xce4061404f800e)) (q (w 0x13e10a804e8187 0x82a151c28508e5 0x103c19a40398072 0xcce19c804c864f) (w 0x2e2173c3dd05cd 0x48c09e838d002e 0x2e60eb81490602 0x126219ac1d1042d))))) (q (q (q (q (w 0xa34239436380f2 0x5c13b4375886a 0x31a1c0c1e3091e 0x412022c045010a) (w 0x123a042c147025e 0x6ac1eb40f981f2 0x8640f34105834e 0x5ce1b48172834f)) (q (w 0x85a0d5c17f033d 0x764246438583ba 0x82c106827303ea 0x97405f80088717) (w 0xe2c13982770022 0xe2e11682168023 0xe2a025c04b00a5 0x25c20c40538432))) (q (q (w 0x1940378000812f 0x1bc07a4065820a 0xac412d827080df 0x41612d836081eb) (w 0x36210cc1c905c9 0xd3c13980b504ba 0x48a05ac34f0132 0x2060eb8081069e)) (q (w 0x6c2049c09306d5 0x54c018407f80fe 0x36617f817c8063 0x1960b9806506b9) (w 0x1144091c28b0895 0xe8416642ff875a 0xcdc18542cd8842 0xdae0eb830086bb)))) (q (q (q (w 0x9da085c1090215 0x60c179407f80fe 0xc4c1a2418385b6 0xac08c43458636) (w 0xe1a015c30d0616 0x1c4156817107be 0x7ca038c1af06ce 0xc4c17e41f386da)) (q (w 0xbf60c8830c855b 0x4ee181813b06ad 0x29605580a50011 0xf62055c1ad01dd) (w 0xdc2224087810e 0x4ae033812a81df 0x11021c3c2bb04ed 0xe2e187830d0752))) (q (q (w 0x1222043c2bb010d 0x52c19f438d813e 0x13a1c7c30f0616 0x8da027c2db01ca) (w 0xb4c11b42d585aa 0x4161bb8104846f 0x87407f800f040d 0x81e1d18301027a)) (q (w 0x40a041c1ef0105 0x8fe13b823f0036 0x5c08181d70361 0xc841804103847e) (w 0x6c00b82748363 0x4bc19f423f84b2 0xa6c11883848643 0x8c612c80610502)))))))) (q (q (q (q (q (q (q (w 0xe56185823504f9 0xa0e11982350505 0xd62013c0270381 0x6bc0b6435983ee) (w 0x974021416d80d2 0x3140d080c68087 0x6861698298818b 0x9ca169c07d070d)) (q (w 0x20a03dc25d00f6 0xc2c1c78211045a 0xe1e097802a8107 0xdc4231842902dd) (w 0xbae08e82ea82df 0x2a604f80a9033d 0x20a1ccc063015d 0xa7c1b0439d83e2))) (q (q (w 0x16602c805b04fe 0xa74118805d06c1 0x96402c827304ea 0x16e04f829880b3) (w 0x37a02ec25904f9 0x7c413c40df8486 0x8441504231867e 0x5be168816e8487)) (q (w 0x51611d81450909 0x9e612c801907b2 0xa660ec80a5095d 0x4a418782030609) (w 0x98c2484203824e 0xc0c09f817c84c7 0x6c410b40fb81f6 0x123c004413f870a)))) (q (q (q (w 0x3aa07ec00901fa 0x97c232417d83f6 0xdec10a833e853b 0xce40828216853f) (w 0xa861c28300820b 0x3fa168c1d70645 0x75c168803f807e 0xb7c02d42d18292)) (q (w 0x8de12f823680b7 0x2aa04bc36f012d 0x7dc1ca40ab86ce 0x31409c80c685bf) (w 0xf410240138026 0x31606e81ef067a 0x11ba08fc143023d 0xd7209cc367035e))) (q (q (w 0x85c1d1814383f2 0x10c112825b0012 0x85a191c27704ea 0x9520a1c1b10286) (w 0xb6413c407980f2 0x9560fe838e8363 0x4021aec2bb02a9 0x7aa080c25b055e)) (q (w 0xe3c0e082110006 0x5240eb8206872b 0x57e0fa815e840f 0x814094821d060d) (w 0x87a094c1d3090e 0xfa0a2c259028a 0xc041d1813d043a 0xde40b14205860a))))) (q (q (q (q (w 0xca41504163826a 0xb161b882c4843f 0x4241f583d3023d 0x8dc16a82168213) (w 0x8de05084bc823f 0x9cc13b825b0669 0x7cc1a6846285ab 0xdfc10c8276860f)) (q (w 0x1ac1674219854e 0xc2420a406b888e 0x77419642cf822e 0xc2607f83050606) (w 0xf408c80390729 0xebc015838b0882 0xc8c18043358752 0x5240eb814102f6))) (q (q (w 0xf9c0f183b88283 0x125400481e38702 0xd361bb84708647 0xc14194819501fd) (w 0xd3410b81d30602 0xca60b281930666 0x58a196c32d06ad 0x9841b041138226)) (q (w 0x58e0be84a502ca 0x112c0cb82970869 0x64414041658892 0x11e40f8825f0503) (w 0xd36146844e8667 0x62421a82170666 0x112419b8165032e 0x87c10b416581ba)))) (q (q (q (w 0x10d20c4c37906ee 0xcce146821f832e 0xcec19e82310975 0x65c11e84348463) (w 0xe94191433b8892 0xb7c118833f0312 0x65c21a833b04b2 0x1124199844f02fa)) (q (w 0x9520b2c16501ba 0x4f407f82110006 0x62618083050746 0x112c118c2950899) (w 0x8fc00781bd086a 0xc04182813d01fe 0xcb20dec193032e 0xa74220823f825e))) (q (q (w 0x7dc13d8217030e 0x64c0c68191061e 0x6f405281e105fa 0xa740d083b0831b) (w 0x7860f082168343 0xd5c098847306f5 0x794130822106c2 0x6841c281e10012)) (q (w 0x6f40c9817d0316 0x13418684a3031a 0x11020d0c30b03ee 0x58c0978049073e) (w 0x1260c9830306ae 0xeb41d483210659 0xa0c024822108a2 0x64c0de818d0342)))))) (q (q (q (q (q (w 0x1132024c44902ca 0x63621a81638512 0xa7c0758323089e 0xcb409781310882) (w 0x6860c98197075a 0x6f622e83750761 0x23a0d0c2210341 0x10e2047c0af0512)) (q (w 0x23c1e183dd02da 0x113c21a844700d6 0xb402a80d301d2 0x17c10582cf01a2) (w 0x8e4191836103d6 0x62c0c78211046a 0xcfc01e829f01d6 0x4bc09884410716))) (q (q (w 0xd5c09d80ed0036 0x115c0d081370606 0x64c0cb81bd075a 0x17e1d484508037) (w 0xeb411f401b8036 0x2419481bd0882 0xa40fe81d303b6 0x6c0c8830f0466)) (q (w 0x62200dc1970326 0x874132820d0226 0x141d181e30426 0xc0409e80ff001e) (w 0x1172007c3050326 0x632014c375075a 0x140f5406b83ae 0xdec1b0832304ca)))) (q (q (q (w 0x84410a832d0262 0x62c227806b03fa 0xc34185804d022e 0x65c014800f0036) (w 0x11240b280490326 0x141d78450800b 0x16224819502ca 0x862007c1950891)) (q (w 0x101c17c82e700c6 0x1e4004401b81e6 0xfdc104404982aa 0x7c413780a10166) (w 0x87c224404d895e 0x23e128815e80d7 0x57c028841b0011 0x113a059c25103e2))) (q (q (w 0x112c21980b30512 0xa5417383d10062 0x1b4224831301e6 0x3c229831b0886) (w 0x112a036c06b000a 0x740868033011e 0xc421980450012 0x6940d4801b07a2)) (q (w 0x3cc189831b07c2 0x113415d807908a6 0x76002806b00da 0x101c17381b905c9) (w 0x3a4219803107a2 0xc6c22682bb003a 0x114c079831300da 0x3c221800500d6))))) (q (q (q (q (w 0x740c98446803b 0xf84229401d8892 0x11621c81af0063 0x7400780050886) (w 0x115a007c1b7088e 0x1154007801d875a 0x112c145844e801f 0x11241a6821e80db)) (q (w 0x112c1d2839c80f3 0x1e4002844d052a 0x12bc25d400580d6 0x112c14c80c4811f) (w 0xac415e8297042e 0x96404780a50032 0x1ac2248079000a 0xb3425d4005874a))) (q (q (w 0x8f4224807900d6 0x1400783b100d6 0x69421183f8800b 0x5404e80c70816) (w 0x3c22840158392 0x11441d78005800a 0x3c0588280801f 0xa5c007406b8892)) (q (w 0x240ea80f080f3 0x5f40ad82170696 0x14007825f01ba 0x23e22481f10836) (w 0x1441a5806b0621 0x106c04784b70012 0xd34002844903e2 0x87c00780790896)))) (q (q (q (w 0xd2c01e40058892 0x7040a580230416 0x3e002817f061e 0x4bc099833d0569) (w 0x70410882dc80a3 0x67a035c441067e 0x1e61a782770112 0x3cc0b981e90139)) (q (w 0xabc1ac848a811f 0x2c612c8270814b 0x82418880530415 0x1240fa803b0222) (w 0x7fc1b1820080a7 0x3160ce84348167 0x32050c0a10011 0x124c216802f0256))) (q (q (w 0xefc05581210216 0x19c039840d07a6 0xd9418d808f055a 0xc5407981cb02ae) (w 0x2ac09080e6801b 0xfac1df8109012e 0xd94172808f081a 0xdbc07981570636)) (q (w 0x31c00a82e0805f 0x6bc21c82d300fa 0xbd407983e1034a 0x4bc19f802a802b) (w 0x78c04c83090306 0x140bf801508a6 0xc5c0b580e508b2 0xebc22a84430896))))))) (q (q (q (q (q (q (w 0xcb40e3838680cf 0x13c0d783e108a6 0xaec15b82170872 0x140bf8067055e) (w 0x5ac1d784550886 0x6bc1038030809f 0xadc10b843903de 0x115422182af0576)) (q (w 0x1f4022403182d6 0xc408180b50292 0x110c24b816b009e 0xc61d7845501ca) (w 0x24c0ba81590105 0xfd40e781cd025a 0xf84134802f035a 0xdc41b682f50626))) (q (q (w 0xbe002825708b2 0x9340e9803f0609 0x114c19a812f065a 0x5fc0cd8447005e) (w 0x11542278443000a 0xa1c225402f889a 0xebc018844d005e 0x7841804031889e)) (q (w 0x1154006832b08a6 0xebc226844b042e 0x7c40fd81f70012 0x28c16c849704b2) (w 0xc405d805b071a 0x10fc072847308ae 0x70c0e2844308a2 0x6ec0028459037e)))) (q (q (q (w 0xc621a80c500be 0x18201fc3a908b1 0xdb401f40458142 0x9a4226404f800a) (w 0xc6c21584270036 0xba033c3e10626 0x1134006844b0946 0x6a41a0837d000a)) (q (w 0xb52017c44307c2 0x1f400a82f3048e 0xb1c198802f0576 0x19c2308397019e) (w 0xf840d78439017a 0xc4189805f08b2 0x11440628443009e 0xebc22a4015886a))) (q (q (w 0x4a00ac451002a 0x10e405e80ff002e 0x8841128071060a 0x4bc1ab832d0632) (w 0xdf40bf8267066a 0xebc002815702d6 0x41c19882c28027 0xc24097838b0056)) (q (w 0x1164009844d03c6 0x5422983af0752 0xdf4018800502fe 0x1144062804f02d6) (w 0xdc401f4013886a 0x10d424b84510026 0xbaa009c451003a 0xb1c21f80d7038a))))) (q (q (q (q (w 0x116404580a9002b 0x7dc10781ed00ba 0xa9c15882bd042e 0x96400980c5000a) (w 0x1d411b8008802f 0x7612c83d90032 0xf6c1aa842701c1 0x724031817305f6)) (q (w 0x55c1b6827104e6 0xe2015c0f3000a 0x240fa838f045a 0x125a017c25d01ba) (w 0xb241a7802f0056 0x4c00e844f05fe 0x110c22a84530626 0x924225402b818a))) (q (q (w 0x140bf8291005f 0x113c00980c50063 0xac22680398546 0xae22b8477074a) (w 0x11341518249089d 0x314002817f0582 0x42404b8064807f 0x3cc0ab83eb077e)) (q (w 0x10cc0208178809f 0xb24027840301be 0x13410b844f03de 0xe422682b1057a) (w 0x66c223803f0872 0x115422983130026 0x141b680c50886 0x27c00a403f854e)))) (q (q (q (w 0x7dc0f6827d0116 0xbfc10b844f04b2 0xe422682b1057a 0x112c12082a7000a) (w 0x5622a8013007e 0x5421c82c1065d 0x11dc015803f0896 0x1aa00ac4570026)) (q (w 0x5fc124825300a2 0x204091402b800a 0x113c151844d0582 0x4c06e80c50056) (w 0x540cd8457074a 0x113405c81228057 0x4c062844f0546 0x113400b801c8073))) (q (q (w 0x92422582410522 0x66c01584390072 0x140bf8457002a 0x5622a8013018a) (w 0xba41be83930761 0x81200bc013002a 0x77c009402b8336 0x75c0154039889e)) (q (w 0x96c0c082168057 0x5740058000807f 0xc44084810707ae 0x23c0f78339081a) (w 0xacc0e48217013a 0x120c01f827304ea 0xf941e8807d012e 0x6bc0d4801b0872)))))) (q (q (q (q (q (w 0xc6c07983e1035a 0xe401584530626 0x110c0cd844702ae 0x115400a837d018a) (w 0x113c1b7801708b2 0x113c0098123000a 0xc9c11382168003 0x9dc0a7825b057e)) (q (w 0x1f41a3834304ea 0x6a400d84390822 0xf8422681ad035e 0x110c18b8005001a) (w 0x4c06282410636 0x6e0bf82488017 0xe6062802b800a 0xe8c112807f065d))) (q (q (w 0x66c00584530602 0x5c00a837d092e 0x401c844b0026 0x122a005c455018a) (w 0x96421c82b3041e 0x113403181af003a 0x55c006808f07c2 0x114c2218317000a)) (q (w 0x11404d8060801b 0xe40f1832e8073 0x125c00680dd0742 0x115400a837d018a) (w 0x400b84590026 0x4017800b0392 0x6062800502fe 0x1f4241801d00d9)))) (q (q (q (w 0x3cc1628439057e 0x114c22b845902ae 0x4fc1d583a7092e 0x2e1098211000a) (w 0x113a006c2850025 0x2c226800d0062 0x31422180130002 0x113c09180128017)) (q (w 0x10e41598010801b 0x10740b980cd00c6 0x10c42158453077e 0xd2c10b82cb05a2) (w 0x4c06e815b0662 0x115c227800b0886 0x55c1d384590756 0x314006819b088e))) (q (q (w 0x113c0ef8001000a 0x31400d800d8026 0x741974015800a 0x614045827f0536) (w 0x119c0e2843107d6 0x85c02d825f087e 0x5422580dd066e 0x115c22c815706da)) (q (w 0x66c1d583a7088e 0x14000800b001a 0xb8c02e40018026 0x421a400b83ee) (w 0x3605f84aa8003 0xc42009c28d0001 0x4c22740158046 0x3e007830a802f))))) (q (q (q (q (w 0x6e22781630001 0x51c19f814d00a9 0x5fc124801a803b 0xbe2238199000a) (w 0x114c21981530689 0xf140da844308aa 0x2bc048844e8063 0xea40fa838e8073)) (q (w 0x15c03d403f875e 0x11b4155803f0012 0x70201fc447005e 0x1060cc800502fe) (w 0x5bc229404583de 0x30c21f8455089e 0x1360bf82a705e2 0xbcc03180d30071))) (q (q (w 0x8d4018804d04e6 0x8401183110662 0x82c016804502be 0x401f824703de) (w 0xebc1d6814108ae 0xac00283a908b2 0x862238199005e 0x97400680e30021)) (q (w 0xadc0f782168023 0x68c00680110382 0x140bf802104b6 0x4601784470332) (w 0x4010c34d08a1 0x22015c2590047 0x98c10b402d8086 0xb40e8800902c2)))) (q (q (q (w 0xac23681ef03ea 0x5fc00381c0805b 0xc60168199000a 0xdc222824b0451) (w 0x41d280090282 0x664007846d0332 0xc4016802b0026 0x1144223802f0022)) (q (w 0x76403c400f8022 0xae11680dc8027 0x5ec0a4828d006d 0x4221802b05aa) (w 0x24228800d0332 0x5fc0cc801300f6 0xbc008800f000a 0xa3c22e400d888e))) (q (q (w 0x8cc06e800f88b6 0x24200825903fa 0x46020807b0002 0x4e0f383a10485) (w 0x3ba015c4bb0001 0x6640008451051a 0x2c40098310805b 0x96402e824b014e)) (q (w 0x4e0088003005a 0xc0c1c483490761 0x5dc0bd818706c2 0xe140a1402d84e6) (w 0x9b406c402f866e 0x5ec182403186be 0xc41c8403784ee 0x41409a83b10366))))))))) (q (q (q (q (q (q (w 0xdc13681dd01f6 0xd6c1af825b005e 0xc2c1878115005a 0x3a009c0110026) (w 0x4c0fd80010056 0xa3c225400f8022 0x3f41228011889e 0x4e007807b0002)) (q (w 0x21c015c0110001 0x7ec188402d801e 0x9400a402f8662 0x40d88010802b) (w 0xf641e48398804b 0x254231844f0862 0x14012843f011a 0xb1c22c83ad08ae))) (q (q (w 0x112c019843908aa 0x52012c0010886 0x6c416d804b003a 0x35406d843f0866) (w 0x42298439004a 0x514008401585de 0x400983af002a 0xb4001800f0332)) (q (w 0x47a00ac447001a 0xac12c80b10446 0x111c0068015001e 0x69c0588010802b) (w 0x40098003002a 0x42001c447001a 0xc004840104b2 0x111c006800100f6)))) (q (q (q (w 0xc1d4800e8007 0x292001c447001a 0x9c026400f84b2 0x115c002817f06a2) (w 0x8ec1d484590572 0xadc10b81f905da 0x461d78199055e 0x24044800f0055)) (q (w 0xaa007c2f70022 0xe8c135838506b2 0xadc15783af001e 0x12ec228400f8572) (w 0x34001800f0002 0x8c40004003888e 0xe00680030896 0xc3c09282a90231))) (q (q (w 0x140bf8233067a 0x1192006c00302d6 0xc9410b400f84b6 0x3e0b4800f0542) (w 0xba008c25d02cd 0xb1c004839b0496 0x116412c82790032 0x7cc0e283eb0862)) (q (w 0x96405980a7087e 0x141d28459089e 0x4056800306ea 0x4e22682c106c6) (w 0xd200ac4690001 0x32c060801f01be 0x2dc0b8806f015e 0x3241ee83bb078e))))) (q (q (q (q (w 0x47421f83e507d2 0xb1c25c811b08d6 0x12bc210819f0116 0x2b40bf844b049e) (w 0xdb41b4815702d6 0x115400283a508b2 0xc00080690756 0x12ea00cc001052e)) (q (w 0xd4c13c84b906e6 0x640e2843f0016 0x116422782590872 0xdd40028015074a) (w 0x11340098001015a 0xe12005c37d08ea 0x4e058800900b2 0x67c1a9831f01f2))) (q (q (w 0xa422f825905be 0x2b4002817f075a 0x56001816b0002 0xa9400680f5042d) (w 0x3607b814903ae 0x7f40998007001d 0x22003c38f067e 0x54409a81110022)) (q (w 0x140bf8007067a 0x3dc1d5800302d6 0x4a003c00d01f2 0x96416f831f06a6) (w 0x3740cf80f9000e 0x5fc00a83a508a6 0x5ac00080ad000a 0xa4c005844d0006)))) (q (q (q (w 0x85a003c4730002 0xd2c116803d008e 0x4a4101810f0416 0x7c412484a308f2) (w 0x8a004c00502fe 0xd2c105400b83e2 0x2c185830f024e 0x2b4002817f033e)) (q (w 0x36001816b0002 0x41c780470041 0x2e10b800b001a 0x2c0ad81810761) (w 0x49c0cf400b800e 0x8d411583110416 0xc0b580ad02fe 0x7c413e8001000a))) (q (q (w 0x1164183843e801b 0x2c410d80f0801f 0x49c117401183a2 0x1144005801708f2) (w 0x5ac0d580048017 0x4056800b0006 0xc44042833e8017 0x44401d82150202)) (q (w 0xd74024805303ea 0xc641b540138576 0x1094204838308a6 0x10e409c81af077e) (w 0xd9c0ab84550026 0x140bf819f075e 0x4056800302d6 0x115c1d4845906e2)))))) (q (q (w 0x4e00d80070016 0x4412c800d042d 0x20a006c00b063a 0x2400683af0752) (w 0x2600981f10016 0x400482950895 0x1dc13c400b889a 0x12ea006c25906b2)) (q (w 0x3a008c0010012 0x3416382d905ae 0x400280030016 0x44228800708ae) (w 0x6000828f089e 0x80090895 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1557972 : (runProg 5 (evenMask 217) (s1557972,get4 s1557972 0) p1557972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  intro h28 h32 h44 h64 h96 h113 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s1557972 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1845,Z3763,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z501,(R (R Z2220 u108 108) u123 123),Z501,Z501⟩,⟨(R Z932 u81 81),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1362 u28 28),(R Z3179 u64 64),(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1937 101),Z3876,(R u65 Z116 65)⟩,⟨Z547,(R u101 Z2317 101),Z547,Z547⟩,⟨(R Z1013 u28 28),Z2791,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u85 Z1481 85),(R u128 Z3245 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z185,Z2028,Z3970,Z185⟩,⟨Z681,Z2374,Z681,Z681⟩,⟨(R u21 Z1130 21),Z2859,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1570,Z3351,Z1570,Z1570⟩⟩,⟨⟨Z455,(R u121 Z2106 121),Z455,Z455⟩,⟨Z795,Z2425,Z795,Z795⟩,⟨(R u121 Z1271 121),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1757,Z3568,Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1868 u108 108) u116 116),Z3778,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z505,(R u44 Z2227 44),Z505,Z505⟩,⟨Z941,(R u115 Z2639 115),Z941,Z941⟩,⟨(R Z1366 u28 28),(R u128 Z3186 128),(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1962 37),Z3881,(R u65 Z129 65)⟩,⟨Z557,Z2341,Z557,Z557⟩,⟨(R u92 Z1029 92),Z2798,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1507,(R u128 (R u124 Z3296 124) 128),Z1507,Z1507⟩⟩,⟨⟨Z288,Z2043,(R (R Z4050 u32 32) u96 96),Z288⟩,⟨Z747,Z2388,Z747,Z747⟩,⟨(R u85 Z1166 85),(R u128 Z2887 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1712,Z3439,Z1712,Z1712⟩⟩,⟨⟨Z471,Z2135,Z471,Z471⟩,⟨Z818,Z2435,Z818,Z818⟩,⟨(R Z1282 u81 81),(R u57 Z2955 57),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z1763 u97 97),Z3578,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1889 101),Z3827,(R u65 Z65 65)⟩,⟨Z522,(R u44 Z2234 44),Z522,Z522⟩,⟨(R u115 Z972 115),(R (R (R u115 Z2645 115) u116 116) u123 123),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R u92 Z1375 92),(R Z3209 u122 122),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨Z158,(R u101 Z1995 101),Z3886,Z158⟩,⟨(R u92 Z594 92),Z2361,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u85 Z1062 85),Z2806,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1532,(R u128 (R Z3314 u96 96) 128),Z1532,Z1532⟩⟩,⟨⟨Z353,Z2055,(R (R Z4070 u32 32) u96 96),Z353⟩,⟨Z776,Z2401,Z776,Z776⟩,⟨Z1195,(R u57 Z2919 57),Z1195,Z1195⟩,⟨Z1749,Z3509,Z1749,Z1749⟩⟩,⟨⟨Z478,(R (R Z2164 u108 108) u122 122),Z478,Z478⟩,⟨Z896,(R u128 Z2477 128),Z896,Z896⟩,⟨(R Z1311 u28 28),(R u57 Z3106 57),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u115 Z1799 115),Z3670,(R u115 Z1799 115),(R u115 Z1799 115)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1932 101),Z3861,(R u65 Z70 65)⟩,⟨Z539,Z2276,Z539,Z539⟩,⟨(R Z983 u81 81),Z2753,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u124 (R u92 Z1435 92) 124),(R Z3234 u64 64),(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z176,(R u101 Z2000 101),(R (R Z3946 u32 32) u96 96),Z176⟩,⟨Z645,Z2367,Z645,Z645⟩,⟨(R u85 Z1107 85),(R u115 Z2849 115),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1548 u96 96),Z3322,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u121 Z2093 121),(R (R Z4078 u32 32) u96 96),(R u65 Z434 65)⟩,⟨Z784,Z2415,Z784,Z784⟩,⟨(R u57 Z1242 57),(R u57 Z2927 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1753,Z3525,Z1753,Z1753⟩⟩,⟨⟨Z492,Z2196,Z492,Z492⟩,⟨Z925,Z2563,Z925,Z925⟩,⟨(R u92 Z1326 92),(R u121 Z3144 121),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u115 Z1810 115),Z3758,(R u115 Z1810 115),(R u115 Z1810 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1848,Z3764,(R u65 Z19 65)⟩,⟨Z502,(R (R Z2221 u108 108) u123 123),Z502,Z502⟩,⟨(R Z933 u81 81),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1363 u28 28),(R Z3180 u64 64),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1938 101),Z3877,(R u65 Z117 65)⟩,⟨Z551,(R u101 Z2320 101),Z551,Z551⟩,⟨(R Z1015 u28 28),Z2792,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u85 Z1487 85),(R Z3263 u123 123),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z188,Z2031,(R (R Z4019 u32 32) u96 96),Z188⟩,⟨Z687,Z2375,Z687,Z687⟩,⟨(R u21 Z1131 21),(R Z2880 u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1571,Z3433,Z1571,Z1571⟩⟩,⟨⟨Z459,(R u121 Z2109 121),Z459,Z459⟩,⟨Z805,Z2426,Z805,Z805⟩,⟨(R u121 Z1274 121),(R u57 Z2951 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1758,Z3570,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1869 u108 108) u116 116),Z3780,(R u1 Z37 1)⟩,⟨Z512,(R u44 Z2228 44),Z512,Z512⟩,⟨Z944,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z944,Z944⟩,⟨(R u92 Z1369 92),(R u128 Z3187 128),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1986 101),Z3882,(R u65 Z130 65)⟩,⟨Z558,Z2345,Z558,Z558⟩,⟨(R Z1038 u116 116),(R Z2802 u117 117),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1517,(R u128 (R u124 Z3301 124) 128),Z1517,Z1517⟩⟩,⟨⟨Z331,Z2044,(R (R Z4067 u32 32) u96 96),Z331⟩,⟨Z749,Z2392,Z749,Z749⟩,⟨(R u85 Z1168 85),(R u128 Z2893 128),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1726,Z3465,Z1726,Z1726⟩⟩,⟨⟨Z472,Z2148,Z472,Z472⟩,⟨(R Z826 u96 96),(R Z2459 u64 64),(R Z826 u96 96),(R Z826 u96 96)⟩,⟨Z1288,(R u57 Z3011 57),Z1288,Z1288⟩,⟨Z1765,Z3579,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1891 101),Z3829,(R u65 Z67 65)⟩,⟨Z528,(R u44 Z2236 44),Z528,Z528⟩,⟨(R u115 Z980 115),Z2660,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z3211,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨Z161,(R u101 Z1996 101),(R (R Z3903 u32 32) u96 96),Z161⟩,⟨(R u92 Z599 92),Z2362,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u85 Z1066 85),Z2815,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1533,Z3317,Z1533,Z1533⟩⟩,⟨⟨Z401,Z2056,(R (R Z4071 u32 32) u96 96),Z401⟩,⟨Z777,Z2409,Z777,Z777⟩,⟨Z1201,(R u57 Z2922 57),Z1201,Z1201⟩,⟨Z1750,Z3515,Z1750,Z1750⟩⟩,⟨⟨Z479,(R (R Z2166 u108 108) u122 122),Z479,Z479⟩,⟨Z898,(R Z2483 u108 108),Z898,Z898⟩,⟨(R Z1312 u28 28),(R u121 Z3137 121),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z1800,Z3694,Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1933 101),Z3873,(R u65 Z71 65)⟩,⟨Z542,(R u101 Z2304 101),Z542,Z542⟩,⟨Z989,Z2764,Z989,Z989⟩,⟨(R u124 (R u92 Z1436 92) 124),(R Z3235 u64 64),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z177,Z2011,Z3950,Z177⟩,⟨Z648,Z2368,Z648,Z648⟩,⟨(R u85 Z1108 85),(R u115 Z2850 115),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1553,Z3325,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z440 65),(R u121 Z2096 121),Z4105,(R u65 Z440 65)⟩,⟨Z788,Z2417,Z788,Z788⟩,⟨(R u57 Z1248 57),(R u121 Z2940 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1754,Z3563,Z1754,Z1754⟩⟩,⟨⟨Z495,Z2211,Z495,Z495⟩,⟨Z927,Z2565,Z927,Z927⟩,⟨(R u92 Z1328 92),(R Z3155 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u115 Z1811 115),Z3759,(R u115 Z1811 115),(R u115 Z1811 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1865 u108 108) u116 116),Z3775,(R u65 Z21 65)⟩,⟨Z503,(R u44 Z2224 44),Z503,Z503⟩,⟨(R Z934 u81 81),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1364 u28 28),(R Z3181 u64 64),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1939 101),Z3879,(R u65 Z118 65)⟩,⟨Z554,Z2325,Z554,Z554⟩,⟨(R u92 Z1017 92),Z2796,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1500,(R u128 (R u124 Z3291 124) 128),Z1500,Z1500⟩⟩,⟨⟨Z284,Z2034,Z4024,Z284⟩,⟨Z719,Z2379,Z719,Z719⟩,⟨(R u85 Z1156 85),(R Z2881 u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1572,Z3436,Z1572,Z1572⟩⟩,⟨⟨Z465,(R Z2112 u97 97),Z465,Z465⟩,⟨Z810,Z2427,Z810,Z810⟩,⟨(R u121 Z1277 121),(R u57 Z2952 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1760 u97 97),Z3574,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1870 u108 108) u116 116),Z3783,(R u1 Z43 1)⟩,⟨Z518,(R u44 Z2230 44),Z518,Z518⟩,⟨(R (R Z962 u17 17) u51 51),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u92 Z1370 92),(R u128 Z3198 128),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨Z141,(R u101 Z1987 101),Z3883,Z141⟩,⟨Z565,Z2348,Z565,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2803 u117 117),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1518,(R u128 (R u124 Z3302 124) 128),Z1518,Z1518⟩⟩,⟨⟨Z334,Z2048,(R (R Z4068 u32 32) u96 96),Z334⟩,⟨Z772,Z2394,Z772,Z772⟩,⟨(R u85 Z1171 85),(R Z2908 u116 116),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1729,Z3467,Z1729,Z1729⟩⟩,⟨⟨Z475,Z2152,Z475,Z475⟩,⟨Z883,(R u128 Z2464 128),Z883,Z883⟩,⟨(R Z1309 u28 28),(R u57 Z3012 57),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z1796,Z3620,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1895 101),Z3830,(R u65 Z68 65)⟩,⟨Z531,(R u44 Z2238 44),Z531,Z531⟩,⟨(R u115 Z981 115),Z2663,(R u115 Z981 115),(R u115 Z981 115)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R Z3232 u64 64),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩⟩,⟨⟨Z164,(R u101 Z1998 101),(R (R Z3925 u32 32) u96 96),Z164⟩,⟨(R Z613 u108 108),Z2365,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2832 u51 51) u53 53),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1543,Z3318,Z1543,Z1543⟩⟩,⟨⟨Z403,Z2061,(R (R Z4075 u32 32) u96 96),Z403⟩,⟨Z778,Z2413,Z778,Z778⟩,⟨Z1224,(R u57 Z2923 57),Z1224,Z1224⟩,⟨Z1751,Z3521,Z1751,Z1751⟩⟩,⟨⟨Z489,(R (R Z2167 u108 108) u122 122),Z489,Z489⟩,⟨Z903,Z2541,Z903,Z903⟩,⟨(R Z1314 u28 28),(R u121 Z3138 121),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u115 Z1801 115),Z3716,(R u115 Z1801 115),(R u115 Z1801 115)⟩⟩⟩,⟨⟨⟨Z88,(R u101 Z1934 101),Z3874,Z88⟩,⟨Z543,(R u101 Z2310 101),Z543,Z543⟩,⟨Z990,Z2770,Z990,Z990⟩,⟨(R u124 (R u92 Z1440 92) 124),(R Z3236 u64 64),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z180,Z2019,Z3960,Z180⟩,⟨(R Z669 u69 69),Z2372,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1109 85),(R u115 Z2851 115),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1565,Z3328,Z1565,Z1565⟩⟩,⟨⟨(R u65 Z446 65),(R u121 Z2100 121),Z4124,(R u65 Z446 65)⟩,⟨Z790,Z2420,Z790,Z790⟩,⟨(R u57 Z1251 57),(R u121 Z2941 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1755,Z3564,Z1755,Z1755⟩⟩,⟨⟨Z498,(R (R Z2217 u108 108) u123 123),Z498,Z498⟩,⟨Z929,Z2567,Z929,Z929⟩,⟨(R Z1339 u122 122),Z3158,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z1813 u97 97),Z3761,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1867 u116 116),Z3776,(R u65 Z25 65)⟩,⟨Z504,(R u44 Z2225 44),Z504,Z504⟩,⟨Z936,(R (R Z2593 u116 116) u122 122),Z936,Z936⟩,⟨(R Z1365 u28 28),Z3183,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),Z1958,Z3880,(R u65 Z128 65)⟩,⟨Z556,Z2329,Z556,Z556⟩,⟨(R u92 Z1023 92),Z2797,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1506,(R u128 (R u124 Z3295 124) 128),Z1506,Z1506⟩⟩,⟨⟨Z287,Z2042,(R (R Z4035 u32 32) u96 96),Z287⟩,⟨Z723,Z2382,Z723,Z723⟩,⟨(R u85 Z1159 85),(R Z2885 u64 64),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1601 u96 96),Z3437,(R Z1601 u96 96),(R Z1601 u96 96)⟩⟩,⟨⟨Z469,Z2117,Z469,Z469⟩,⟨Z816,Z2432,Z816,Z816⟩,⟨(R u121 Z1280 121),(R u57 Z2953 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1761 u97 97),Z3575,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3825,(R u65 Z64 65)⟩,⟨Z519,(R u44 Z2232 44),Z519,Z519⟩,⟨(R u115 Z969 115),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u92 Z1372 92),(R u128 Z3200 128),(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨Z151,(R u101 Z1988 101),Z3885,Z151⟩,⟨(R Z586 u28 28),Z2356,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u85 Z1060 85),(R Z2804 u117 117),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1519,(R u128 (R u124 Z3307 124) 128),Z1519,Z1519⟩⟩,⟨⟨Z344,Z2050,(R (R Z4069 u32 32) u96 96),Z344⟩,⟨Z775,Z2399,Z775,Z775⟩,⟨Z1189,(R u57 Z2918 57),Z1189,Z1189⟩,⟨Z1732,Z3501,Z1732,Z1732⟩⟩,⟨⟨Z476,Z2161,Z476,Z476⟩,⟨Z894,(R u128 Z2471 128),Z894,Z894⟩,⟨(R Z1310 u28 28),(R u57 Z3015 57),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u115 Z1797 115),Z3668,(R u115 Z1797 115),(R u115 Z1797 115)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3854,(R u65 Z69 65)⟩,⟨Z532,(R u44 Z2241 44),Z532,Z532⟩,⟨(R u115 Z982 115),Z2666,(R u115 Z982 115),(R u115 Z982 115)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R Z3233 u64 64),(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩⟩,⟨⟨Z174,(R u101 Z1999 101),Z3944,Z174⟩,⟨Z619,Z2366,Z619,Z619⟩,⟨(R u85 Z1103 85),(R u115 Z2838 115),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1545,Z3321,Z1545,Z1545⟩⟩,⟨⟨Z405,(R u57 Z2067 57),(R (R Z4077 u32 32) u96 96),Z405⟩,⟨Z781,Z2414,Z781,Z781⟩,⟨(R u57 Z1239 57),(R u57 Z2925 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1752,Z3524,Z1752,Z1752⟩⟩,⟨⟨Z491,(R (R Z2169 u108 108) u122 122),Z491,Z491⟩,⟨Z922,Z2562,Z922,Z922⟩,⟨(R u92 Z1317 92),(R u121 Z3143 121),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u115 Z1808 115),Z3756,(R u115 Z1808 115),(R u115 Z1808 115)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u101 Z1936 101),Z3875,(R u1 Z89 1)⟩,⟨Z545,(R u101 Z2316 101),Z545,Z545⟩,⟨(R Z1011 u28 28),Z2771,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R u92 Z1441 92) u96 96),(R u128 Z3239 128),(R (R u92 Z1441 92) u96 96),(R (R u92 Z1441 92) u96 96)⟩⟩,⟨⟨Z182,Z2025,(R (R Z3966 u32 32) u96 96),Z182⟩,⟨Z671,Z2373,Z671,Z671⟩,⟨(R u85 Z1111 85),(R Z2856 u117 117),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1566,Z3339,Z1566,Z1566⟩⟩,⟨⟨(R u65 Z450 65),(R u121 Z2102 121),Z4133,(R u65 Z450 65)⟩,⟨Z792,Z2421,Z792,Z792⟩,⟨(R u121 Z1268 121),(R u121 Z2944 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1756,Z3566,Z1756,Z1756⟩⟩,⟨⟨Z500,(R (R Z2219 u108 108) u123 123),Z500,Z500⟩,⟨(R Z930 u81 81),Z2586,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1341,Z3178,Z1341,Z1341⟩,⟨Z1818,Z3762,Z1818,Z1818⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1557972 ok1557972)
