import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2080894) (lf 57349) (lf 57349)) (lf 12282405043) (lf 119311441649815) (lf 8523833435)) (node (lf 1204243) (lf 139100906021045) (lf 6913040483) (lf 3350935)) (node (lf 1279072875734843404) (lf 127007486189767) (lf 9150666052579047833768) (lf 3244363)) (node (lf 1044928033423917192) (lf 7449862223) (lf 9445818464107210014928) (lf 3277179))) (node (node (lf 11074084997) (lf 1098981675319574692) (lf 16711885015) (lf 14020088513050138345532)) (node (lf 46732801122323) (lf 12819292335) (lf 128108474179749) (lf 3326245)) (node (lf 95119098552453) (lf 1477220814650114056) (lf 132507057823917) (lf 3473751)) (node (lf 11879686309) (lf 5436448841) (lf 2007219) (lf 98967321215016))) (node (node (lf 11208302727) (lf 105015642742935) (lf 14967070875) (lf 1720444884832075870)) (node (lf 47832446984211) (lf 55531042054213) (lf 131407277777095) (lf 3457327)) (node (lf 30239321546759) (lf 745551) (lf 69826438291535) (lf 3408231)) (node (lf 7449600047) (lf 14698586323) (lf 16980549861) (lf 139650057355316))) (node (node (lf 110512261111943) (lf 94905178124558541550665754) (lf 138553297895628) (lf 17249067261)) (node (lf 14563860617) (lf 125908377182341) (lf 136904835915945) (lf 3350935)) (node (lf 127005338427527) (lf 14832771277) (lf 1080995317645164718) (lf 3457393)) (node (lf 7583703085) (lf 9003002018649834406084) (lf 2039929) (lf 1736788)))) (node (node (node (node (lf 1106053) (lf 131956831289446) (lf 1106053) (lf 1106053)) (lf 12282388627) (lf 122609976533143) (lf 17114833147)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 1876069) (lf 3547567)) (node (lf 1288081174635429902) (lf 127007083520135) (lf 62129722662989) (lf 3359055)) (node (lf 163831125229612) (lf 14027448519) (lf 9445818463007429755056) (lf 3416479))) (node (node (lf 11074183301) (lf 1098981675319459988) (lf 16711885001) (lf 141304224653501)) (node (lf 46732801122309) (lf 140200551833775) (lf 8707908163813707907236) (lf 3309863)) (node (lf 125905424130181) (lf 128106595147973) (lf 139104127590605) (lf 3514795)) (node (lf 15906218149) (lf 132505178579145) (lf 2023603) (lf 1376296))) (node (node (lf 11208417415) (lf 1107986125593821334) (lf 68725718605909) (lf 14093884496544365527102)) (node (lf 47832446984199) (lf 55531042021381) (lf 9076870068535266394310) (lf 3391797)) (node (lf 56628540137479) (lf 1794255) (lf 13503584176538181550126) (lf 3539303)) (node (lf 16040468655) (lf 14698569875) (lf 16443547829) (lf 125356540198966))) (node (node (lf 900812293645844612) (lf 16845889723) (lf 8523604059) (lf 141304224751857)) (node (lf 118757323341960) (lf 1026937276696404100) (lf 132506789388457) (lf 3293509)) (node (lf 1035927981531652230) (lf 15906480325) (lf 62129856946257) (lf 3539315)) (node (lf 16174686383) (lf 9003002017000365523092) (lf 25233924152) (lf 1753174)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 11363464596172608782372) (lf 9076770979996205891734) (lf 17114816699)) (node (lf 14161191059) (lf 69823216705591) (lf 59930162274341) (lf 3522835)) (node (lf 55528357437477) (lf 127008023044231) (lf 62129722466349) (lf 3391829)) (node (lf 12483674284) (lf 14966972615) (lf 811091) (lf 3539325))) (node (node (lf 1105927) (lf 30239992635415) (lf 6241869907) (lf 9445872513900345131228)) (node (lf 12147925125) (lf 2105535) (lf 1892455) (lf 3457321)) (node (lf 125906229436549) (lf 128107132035269) (lf 1135039063399170220) (lf 3342691)) (node (lf 1433647) (lf 5839167571) (lf 1859795) (lf 139649252048936))) (node (node (lf 1122313) (lf 66524279136309) (lf 6241820749) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 117111747322053) (lf 132506789404901) (lf 3522869)) (node (lf 100617059377319) (lf 6241787981) (lf 140203907735759) (lf 3342701)) (node (lf 16040583343) (lf 1531274456545771588) (lf 16712130775) (lf 138550679928886))) (node (node (lf 112711552835717) (lf 68723570860085) (lf 8523604047) (lf 3162371)) (node (lf 745499) (lf 56630151028807) (lf 136905372803273) (lf 3293511)) (node (lf 10920724719606218145828) (lf 8707854109071898083468) (lf 1657386792661942320) (lf 3424633)) (node (lf 16174686377) (lf 52232641372183) (lf 1153058410315284696) (lf 136353804124246)))) (node (node (node (lf 2483200005) (lf 11363464596172608667668) (lf 136903762043093) (lf 68726792364093)) (node (lf 7748434236364146507923) (lf 8523341879) (lf 13134568224772871192612) (lf 3178789)) (node (lf 55528894275589) (lf 1035945575865442438) (lf 13429788193594314162220) (lf 3539285)) (node (lf 7315267629) (lf 16040714383) (lf 2023669) (lf 3441023))) (node (node (lf 2617434119) (lf 11437233557518980268054) (lf 16846135515) (lf 9335178535360133824700)) (node (lf 954862087049461892) (lf 140750240579760) (lf 1612349146651181126) (lf 3244331)) (node (lf 1026919682631049348) (lf 8560262138234951729288) (lf 62129856897103) (lf 3457381)) (node (lf 4228243495) (lf 5839151123) (lf 16980582645) (lf 125356405981236))) (node (node (lf 40134925950981) (lf 4094124083) (lf 139103053717709) (lf 9445881518900173848766)) (node (lf 963870385950048390) (lf 117111478853765) (lf 136905372803303) (lf 3506487)) (node (lf 127005875314855) (lf 5167947789) (lf 140203773452463) (lf 3342703)) (node (lf 3288719401) (lf 1531274456545656852) (lf 17114783927) (lf 125357748158536))) (node (node (lf 647183) (lf 8389107765) (lf 139652943790294) (lf 3252619)) (node (lf 4093861909) (lf 56630687948871) (lf 9150666052579048063176) (lf 3457353)) (node (lf 10920724719606218129416) (lf 7449747535) (lf 132507192074449) (lf 3539321)) (node (lf 3557187603) (lf 1540282755446259734) (lf 2056315) (lf 1884262))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 12550840499) (lf 122609976631495) (lf 8523833403)) (node (lf 1543675923) (lf 12685058221) (lf 194620404039779) (lf 3416479)) (node (lf 1279072875734794252) (lf 113812943986823) (lf 9150666052578913616040) (lf 3293515)) (node (lf 1044931881915957384) (lf 6375989263) (lf 9445818464107210014896) (lf 3309947))) (node (node (lf 13221568645) (lf 1098981675319574676) (lf 136903762026697) (lf 1711436585126035516)) (node (lf 3556941829) (lf 17114325175) (lf 130307497435301) (lf 3162407)) (node (lf 125905692598437) (lf 1477224663142154248) (lf 139104396091597) (lf 3490135)) (node (lf 15906250925) (lf 7583965261) (lf 2056439) (lf 109962437656616))) (node (node (lf 13355786375) (lf 855784546461073558) (lf 14698569883) (lf 1720444884832075838)) (node (lf 3691175943) (lf 46734143692805) (lf 131407277777063) (lf 3309875)) (node (lf 56628540153895) (lf 181425459019852) (lf 69826438291503) (lf 3424615)) (node (lf 91277957943850287122137102) (lf 14295916691) (lf 16980549845) (lf 109963377180726))) (node (node (lf 11342520453) (lf 12819341499) (lf 1826911) (lf 141304358969585)) (node (lf 1220745) (lf 1026937276964864197) (lf 128108608430249) (lf 3547567)) (node (lf 127005875298439) (lf 15906513101) (lf 1144046262788145326) (lf 3482023)) (node (lf 7583703081) (lf 8117540287063797563540) (lf 3080313) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 9076798002144061571270) (lf 16980599003)) (node (lf 10134659219) (lf 1135011022429913260) (lf 59930162520133) (lf 3383707)) (node (lf 1288081174635397134) (lf 127008023109831) (lf 62129722662957) (lf 3227987)) (node (lf 1433773) (lf 14966989007) (lf 1007715) (lf 3441021))) (node (node (lf 13221666949) (lf 1499191) (lf 1117012018962530504) (lf 141304224522429)) (node (lf 12147925139) (lf 1144019321196298414) (lf 9003056068993060733092) (lf 3326247)) (node (lf 99517413499013) (lf 110514274869385) (lf 139104127590573) (lf 3162467)) (node (lf 15906349229) (lf 114912791199944) (lf 2056419) (lf 125355600674856))) (node (node (lf 13355901063) (lf 1107989974220062870) (lf 6241869909) (lf 141304358887615)) (node (lf 12282159251) (lf 11953868503918762827780) (lf 9076870068535266394278) (lf 3424565)) (node (lf 10846928735012546469894) (lf 14631420108) (lf 140203907735783) (lf 3178861)) (node (lf 12819226791) (lf 1744981) (lf 16443416757) (lf 126456051843126))) (node (node (lf 1155085) (lf 9224227824150620029082) (lf 69825364418639) (lf 17249050873)) (node (lf 1269787) (lf 1026937276964839556) (lf 136904835899593) (lf 3342661)) (node (lf 1384489) (lf 15906611405) (lf 62129856946225) (lf 3252619)) (node (lf 11879686313) (lf 9003002018649834291348) (lf 25233924152) (lf 125358687682646)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 11363464596172608782356) (lf 9076798002144061472918) (lf 16846119099)) (node (lf 10403111059) (lf 8523341883) (lf 1603340847750594628) (lf 3522845)) (node (lf 29139809902597) (lf 1035945575865450695) (lf 68726792429645) (lf 3424597)) (node (lf 1417261) (lf 16040714439) (lf 811059) (lf 3359103))) (node (node (lf 1543577607) (lf 34638307581975) (lf 8255152219) (lf 9445872513900345131196)) (node (lf 14295408773) (lf 1548465) (lf 61029808365639) (lf 3522857)) (node (lf 810742502202318980) (lf 8560262142083443769540) (lf 1135037413527748780) (lf 3375461)) (node (lf 3288719399) (lf 6107603027) (lf 1859763) (lf 100067638165556))) (node (node (lf 4899020807) (lf 66524279136297) (lf 8389369941) (lf 9445881521099734106302)) (node (lf 14429905047) (lf 125907840344261) (lf 136904835916005) (lf 3359031)) (node (lf 96218610196615) (lf 7315529805) (lf 140203907735727) (lf 3211631)) (node (lf 16040452239) (lf 1531274456545771540) (lf 16712130743) (lf 139650191573046))) (node (node (lf 13691363460) (lf 8389107771) (lf 140202699612375) (lf 3187075)) (node (lf 12483518610) (lf 56630687899719) (lf 136905372803241) (lf 3342663)) (node (lf 10920688686960707141640) (lf 1695823) (lf 1657386792527724592) (lf 3449251)) (node (lf 1466419) (lf 1540282755446358086) (lf 1121531563521933528) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 103915996995749) (lf 14564384981) (lf 1711436586065690716)) (node (lf 1220629) (lf 8523341871) (lf 1603340847750348836) (lf 3195173)) (node (lf 10773348923201055662084) (lf 1646665) (lf 13429788191944442740780) (lf 3359063)) (node (lf 4094009381) (lf 1712209) (lf 2056437) (lf 3473791))) (node (node (lf 4764917767) (lf 11437260579666835849238) (lf 14832853147) (lf 9445872510601273245884)) (node (lf 1237015) (lf 1613893) (lf 1612349146651181094) (lf 3309867)) (node (lf 1368103) (lf 8560262142083443769480) (lf 62129856897071) (lf 3506533)) (node (lf 3154436111) (lf 6107586579) (lf 16712114405) (lf 126455917625396))) (node (node (lf 4899282953) (lf 8254890043) (lf 121510666338508) (lf 9408965512754617893054)) (node (lf 1237141) (lf 125907571875973) (lf 132506789404873) (lf 3522871)) (node (lf 127004935774343) (lf 7315628109) (lf 131407143362735) (lf 3375473)) (node (lf 62125695688745) (lf 121510330785941) (lf 16577781975) (lf 126457259802696))) (node (node (lf 13825597574) (lf 8389107757) (lf 139652943790286) (lf 3260675)) (node (lf 6241624091) (lf 56630687883271) (lf 9150666052579048063144) (lf 3490121)) (node (lf 128104447402149) (lf 6375989319) (lf 132507192074417) (lf 3162491)) (node (lf 3959873587) (lf 12617996332616565440534) (lf 8523849851) (lf 1966192))))) (node (node (node (node (node (lf 155655) (lf 138553766936676) (lf 155655) (lf 155655)) (lf 12148170899) (lf 122609976631447) (lf 8255135803)) (node (lf 3422724115) (lf 16980091061) (lf 15504023779) (lf 3449251)) (node (lf 6375858191) (lf 127008023060679) (lf 1941613) (lf 3342667)) (node (lf 1044931881915941000) (lf 7449731087) (lf 9445818464107209818288) (lf 3375485))) (node (node (lf 10000375941) (lf 1098977826827436180) (lf 14564368585) (lf 141304224768221)) (node (lf 5704425477) (lf 17114325167) (lf 9003074085041039229124) (lf 3211559)) (node (lf 99517145063557) (lf 1477224663142137864) (lf 139104396091565) (lf 3539287)) (node (lf 12684992677) (lf 7583965257) (lf 2023651) (lf 116559507521576))) (node (node (lf 10134610055) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (lf 5838659591) (lf 55530236715013) (lf 128108608413863) (lf 3326259)) (node (lf 56627600613383) (lf 1695949) (lf 13503521126143398363182) (lf 3457383)) (node (lf 11879702695) (lf 14698602707) (lf 16980549813) (lf 116560447045686))) (node (node (lf 13490004101) (lf 12685107379) (lf 69825364451415) (lf 17249067257)) (node (lf 1777813) (lf 954875284611965060) (lf 136905372803301) (lf 3178821)) (node (lf 819750800968704134) (lf 14027432077) (lf 1144045712428351662) (lf 3359091)) (node (lf 11879702697) (lf 9003002018649834406036) (lf 25233924152) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 29140480991253) (lf 8191327264458147414166) (lf 16980598971)) (node (lf 10403094675) (lf 1564735) (lf 59930162520101) (lf 3522833)) (node (lf 1351717) (lf 118211393151111) (lf 68727060930637) (lf 3293523)) (node (lf 1532077) (lf 16040730831) (lf 1007699) (lf 3473789))) (node (node (lf 13221798021) (lf 34638441930791) (lf 1794139) (lf 139104664527037)) (node (lf 14295408787) (lf 1564861) (lf 9003074083391570215076) (lf 3375401)) (node (lf 125906229502117) (lf 128107132035271) (lf 139104127393965) (lf 3228003)) (node (lf 15906218125) (lf 131955422773452) (lf 2056403) (lf 126455112319016))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 8389369947) (lf 140204578824383)) (node (lf 14429642899) (lf 11953940561512800755716) (lf 9076843046387410583718) (lf 3473717)) (node (lf 10847144907794660253702) (lf 1679437) (lf 132507192058063) (lf 3195245)) (node (lf 16040452263) (lf 51132995624981) (lf 17114800375) (lf 131953610063926))) (node (node (lf 368653) (lf 1548349) (lf 6376054863) (lf 17249050865)) (node (lf 221203) (lf 1630279) (lf 136904835899561) (lf 3211591)) (node (lf 26940786663461) (lf 14832738445) (lf 1657386792662171728) (lf 3375481)) (node (lf 132503030833321) (lf 1761367) (lf 9445854497302812360920) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 11363446580124630417428) (lf 9076798001593970114710) (lf 2072701)) (node (lf 12013723795) (lf 4228309039) (lf 1603340847750594596) (lf 3490079)) (node (lf 55528894308389) (lf 963883583378350214) (lf 68726792429613) (lf 3473749)) (node (lf 3288703013) (lf 16040845519) (lf 679987) (lf 3383707))) (node (node (lf 2617319431) (lf 11437260579666835947558) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 14295670933) (lf 2105533) (lf 61029808365607) (lf 3162411)) (node (lf 1026915284316102788) (lf 7969930299079227113608) (lf 1957999) (lf 3391845)) (node (lf 4228259887) (lf 5704933395) (lf 1728691) (lf 109963242962996))) (node (node (lf 40134925950983) (lf 66524279119913) (lf 8389369933) (lf 9445881521099733975230)) (node (lf 118209782145171) (lf 112713432342661) (lf 128108608659657) (lf 3408183)) (node (lf 127005338443943) (lf 6241755205) (lf 132507191861423) (lf 3244399)) (node (lf 8781505959783715618958) (lf 1531270608053633044) (lf 17114783975) (lf 116561655005256))) (node (node (lf 13691617421) (lf 4094074925) (lf 140202699579599) (lf 3195139)) (node (lf 14631002258) (lf 47833655336967) (lf 132506789159081) (lf 3375433)) (node (lf 10920724715757726105608) (lf 5436465223) (lf 132507192107241) (lf 3473785)) (node (lf 3691421747) (lf 1540282755446358038) (lf 1153058410315186392) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 103915996881045) (lf 136903762043081) (lf 1711436586065690684)) (node (lf 3556941843) (lf 12819325111) (lf 130307766132933) (lf 3227941)) (node (lf 10773348927599370608644) (lf 40136939708425) (lf 139104396091621) (lf 3408215)) (node (lf 7315234853) (lf 62127843434569) (lf 2007267) (lf 3506559))) (node (node (lf 4765048839) (lf 11437260579116744491030) (lf 14967070931) (lf 2089087)) (node (lf 3691175955) (lf 46734412161093) (lf 1612345298024710182) (lf 3326251)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 69826572574799) (lf 3539301)) (node (lf 7449468967) (lf 12470404365078758055954) (lf 16712114389) (lf 131953475846196))) (node (node (lf 11342520455) (lf 4228341811) (lf 138553297944788) (lf 141304359002361)) (node (lf 1237129) (lf 125908377247941) (lf 132506789404841) (lf 3359035)) (node (lf 100617059360903) (lf 100344827939109294114897932) (lf 140203773255855) (lf 3408241)) (node (lf 3288703017) (lf 117112149942421) (lf 16577781943) (lf 138551887888456))) (node (node (lf 13825851535) (lf 12685107381) (lf 139652943757518) (lf 3293443)) (node (lf 4093812749) (lf 12027736546106405347334) (lf 8855486620552901755048) (lf 3162443)) (node (lf 792726454291169416) (lf 7449731143) (lf 132507057856689) (lf 3187075)) (node (lf 3691405331) (lf 122610110882003) (lf 8389615707) (lf 2031736))))) (node (node (node (node (node (lf 141838207991812) (lf 139653278580836) (lf 141838207991812) (lf 141838207991812)) (lf 12550856883) (lf 118211661586583) (lf 13946306041455445753914)) (node (lf 3422740499) (lf 16980091053) (lf 15436906723) (lf 3514795)) (node (lf 1288081174635429910) (lf 118210990497927) (lf 68727060930661) (lf 3457357)) (node (lf 385069) (lf 100949364644900102929432590) (lf 9445818464106941382832) (lf 3391869))) (node (node (lf 11074117765) (lf 9002857884217955877012) (lf 16711885013) (lf 139105067180221)) (node (lf 5704687637) (lf 140200551866551) (lf 9003074085041039229092) (lf 3227943)) (node (lf 125906229469349) (lf 119310502125765) (lf 132507057627309) (lf 3318163)) (node (lf 11611185293) (lf 132505178595529) (lf 2023635) (lf 117659019165736))) (node (node (lf 13355835527) (lf 1107989974220161174) (lf 1810525) (lf 1720444884026638398)) (node (lf 5838921751) (lf 55531042086981) (lf 131407143297191) (lf 3375413)) (node (lf 56628540203047) (lf 1794253) (lf 13503584177088541343790) (lf 3506535)) (node (lf 12819243183) (lf 14430134419) (lf 16443547861) (lf 1490998))) (node (node (lf 13490266249) (lf 16845873339) (lf 6376087639) (lf 17249067249)) (node (lf 1777801) (lf 1026932878649892996) (lf 132506789388489) (lf 3227973)) (node (lf 1035923583082487942) (lf 14832738501) (lf 1974385) (lf 3391859)) (node (lf 132503030849705) (lf 9002984002601856041108) (lf 25233924152) (lf 136353669906516)))) (node (node (node (node (lf 9798992004) (lf 139653412798566) (lf 9798992004) (lf 9798992004)) (lf 33538661720085) (lf 9076798002144061571222) (lf 17114816731)) (node (lf 12013707411) (lf 4228341815) (lf 55531981545509) (lf 3490067)) (node (lf 29140078370853) (lf 127007486173319) (lf 68727060930605) (lf 3375445)) (node (lf 1532079) (lf 14027448463) (lf 1007667) (lf 3506557))) (node (node (lf 7231862348606289805445) (lf 34638307680279) (lf 6376104027) (lf 139104127525053)) (node (lf 117110136283283) (lf 1564849) (lf 9003074085041038983332) (lf 3408169)) (node (lf 125905692565637) (lf 119310502125705) (lf 1080994217999302828) (lf 3309923)) (node (lf 8707709976289488437388) (lf 1728595) (lf 2056371) (lf 138549740404776))) (node (node (lf 7305658333200028598407) (lf 31339772813353) (lf 68725718556749) (lf 140203773386943)) (node (lf 12282159239) (lf 11953940565911115702276) (lf 9076870067985174806694) (lf 3506485)) (node (lf 10847144912193109417990) (lf 5436448837) (lf 132507192058031) (lf 3309933)) (node (lf 12819226767) (lf 51132995510293) (lf 16712130791) (lf 136351656640566))) (node (node (lf 630797) (lf 4094124085) (lf 8523604055) (lf 17249018097)) (node (lf 483355) (lf 47834058006599) (lf 128108474212521) (lf 3227975)) (node (lf 22542605918217) (lf 15906480269) (lf 1657386792662171696) (lf 3408249)) (node (lf 16174686381) (lf 52232641470487) (lf 1153058410315284712) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 11363464594523139899412) (lf 119311441764553) (lf 68727731888189)) (node (lf 14161207443) (lf 69823216672815) (lf 1603336999258325028) (lf 3522847)) (node (lf 55528894341157) (lf 1035941177416278150) (lf 13429734148748914294828) (lf 3490133)) (node (lf 4094042157) (lf 14966972559) (lf 1666398938913718322) (lf 3408255))) (node (node (lf 4764803079) (lf 11437260579666835947542) (lf 14967087323) (lf 9445872513899808129212)) (node (lf 117110136283269) (lf 2105521) (lf 56631493189671) (lf 3195179)) (node (lf 1026919682362613892) (lf 8560226109437932765320) (lf 69826572574823) (lf 3424613)) (node (lf 7449485359) (lf 6107619411) (lf 9224480056518695862450) (lf 1474612))) (node (node (lf 2751537157) (lf 4228358203) (lf 139103053766869) (lf 9445881521099197104318)) (node (lf 118209782145159) (lf 125908377215173) (lf 128108608659625) (lf 3473719)) (node (lf 100616656707719) (lf 7315497029) (lf 140203773452495) (lf 3285391)) (node (lf 1450033) (lf 12544200348022960848916) (lf 17114783959) (lf 1638472))) (node (node (lf 1171471) (lf 68723570810925) (lf 122610177982670) (lf 3227907)) (node (lf 14631256219) (lf 56629748359175) (lf 136904835670185) (lf 3408201)) (node (lf 10920724719606218145800) (lf 6376005711) (lf 132507192107185) (lf 3506553)) (node (lf 3959857203) (lf 1540278906820018198) (lf 1153058410180968664) (lf 1867876)))) (node (node (node (lf 10000343173) (lf 846776247694688404) (lf 14564384969) (lf 1711436586065559612)) (node (lf 5704425491) (lf 17114325179) (lf 130307766132901) (lf 3309861)) (node (lf 99517413531813) (lf 1477224663142154308) (lf 132507057823949) (lf 3424599)) (node (lf 7315365933) (lf 62127843418185) (lf 2007251) (lf 3539327))) (node (node (lf 10134560903) (lf 100617327796375) (lf 16846151899) (lf 69827243532351)) (node (lf 5838659603) (lf 55530505183301) (lf 1612349146650951718) (lf 3440943)) (node (lf 56628003282983) (lf 647245) (lf 69826572574767) (lf 3359079)) (node (lf 4228243471) (lf 14430150867) (lf 16712114357) (lf 136351522422836))) (node (node (lf 13490004103) (lf 4228341787) (lf 138553297944780) (lf 141304359002353)) (node (lf 1777815) (lf 125907840311429) (lf 136904835915977) (lf 3391803)) (node (lf 127005875364007) (lf 14027432133) (lf 1144046262788341966) (lf 3441009)) (node (lf 62125695672361) (lf 121510330671253) (lf 16577650871) (lf 139651399532616))) (node (node (lf 1225023082331226124) (lf 16980091067) (lf 1859683) (lf 3326211)) (node (lf 1279072875734843412) (lf 118211393167559) (lf 9150634525732254580904) (lf 3195211)) (node (lf 1044931881915957412) (lf 5302181903) (lf 141303419347121) (lf 3219847)) (node (lf 11289668611578937106450) (lf 122610110881991) (lf 8389615675) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92a40ac2f307e5 0x8a2121c2430b52 0x91a10fc21f0b42 0x17ec322424b8402) (w 0xfd240cc299102f 0x16341e8481b8762 0xa940c8481d8c36 0x1634322429f853e)) (q (w 0x20863c48734903f 0x166c31b48238eba 0x11d420546378c76 0x1e5438d463b8bae) (w 0x12f42c98238904b 0x20a63ca86d2904f 0x12ba415c7890f0d 0x8d2254c4a90b3a))) (q (q (w 0x46c0c48297027a 0x19cc33c86990d72 0x12be00386710cee 0x20b62d485b30995) (w 0x1942417c5370c85 0xb9a418c5a70b5a 0xf841f2851d0056 0xf042e1860b0c62)) (q (w 0x20d604680f29067 0x20de322858f046d 0x1a1434387990db2 0xfd241cc71f0e46) (w 0x167c1f1483b8b2a 0x16b41f243e387d6 0x8da1f5c5c30c62 0x20fe063883d83ea)))) (q (q (q (w 0x21062e186090c61 0x103a421c3b107a5 0x1e543c948458bae 0x187c3228785108f) (w 0x212e2fd846f1093 0x21361d880c707ed 0x103620685a70825 0xf9a209c5990445)) (q (w 0x214605b884f85b2 0x214e2df85c51021 0x12e242ac66b0ffd 0x10a43eb48578902) (w 0x1db242dc7fd10b3 0x179c42ec7930f2a 0x1824330863490bf 0x218e05a83e490c3))) (q (q (w 0x219638d87950e1d 0x17de2fb85990be9 0x2182433c77f0dfd 0x165a434c2850b8a) (w 0x1f823b2c68b0eca 0x1fa2435c7d7084a 0x13a436c7d7083e 0x1d8c390486f860e)) (q (w 0x20a436348718e8a 0x21d627b85f690e7 0x1c4243bc591092d 0x13bc25248798f12) (w 0x21f6128821490f7 0x104243fc3050999 0x1dcc3894881860a 0x220e2c686408e27))))) (q (q (q (q (w 0xb441f0488587e6 0x22263048632910f 0x1e12431c5cb10c5 0x7ac0c8488b8f2a) (w 0x1ed421487be911b 0x6fc0dd8234911f 0x1b4e3698234837f 0x18e243ec1f510f9)) (q (w 0x1d6a448c4470a0a 0x174c2f948938f2a 0x225e28e8636912b 0x168444cc5af0c65) (w 0x16e42e187e69137 0x1aec3938702913b 0x92244fc1890686 0x174c2f848a182ae))) (q (q (w 0xdfc1c288849147 0xe1627b85f286ff 0x3a442c1f10571 0xa3412348a5860e) (w 0x17141428634914f 0x62434086bc9153 0x1b243c4876e8d7b 0x22b643e85e71157)) (q (w 0x91a457c3bf07c9 0x55c12148b18bb2 0x22b612888ac9167 0x47c45ac29f0571) (w 0x164c24b48b7850a 0x22ee10082229173 0xd7e19c835f0675 0x1b2245ec1a10321)))) (q (q (q (w 0x1ca436748bf8f12 0xf5410a88c18e2e 0x1ce43b187149187 0x231e24b83d5118b) (w 0x90a464c44108f5 0xa9c0c848cb82a2 0x85c2ca83d6854f 0x233e3948716919b)) (q (w 0x23462e6865d0bdd 0x1dc2469c5050c6d 0x21e43b748d58ee6 0x23663ca873e91af) (w 0x180432248db8e66 0x169c2da824891bb 0x236e46d84bc91bf 0x17c235dc6bb0311))) (q (q (w 0x224c3c948e18b9a 0x138c0ad81829127 0x23961c9856491c7 0x178a473c5a10c61) (w 0x47c0c248e991ae 0x207c1fa48eb83d6 0x1240f2818291db 0x25410180d90322)) (q (w 0x177c12448ef91d6 0x6140d4858291e3 0x7c40c148f389ea 0x1dcc3c548f589ea) (w 0x23e621c85b691ef 0x3a247dc5bd0be5 0xfea47ec0bb0136 0xda429848ff8176)))))) (q (q (q (q (q (w 0x240e16b84aa9203 0x84a309c6130b6d 0x219c3a949058b2a 0x1c7a3a9c5450686) (w 0x219e3cc871f8ee6 0x1824328490787e6 0x242e3b586769213 0x642486c0070d72)) (q (w 0x1c02487c2810512 0x242e1a180071216 0x1c02488c1f50421 0x162c24a49138ed6) (w 0x245e1008224922b 0x129a48cc5290949 0x7d411a491b8a52 0x247e08a8496923b))) (q (q (w 0x26233fc6810cfd 0x15fc4804681840a 0x129c0c284ab0346 0x1644249457f824e) (w 0x1a0c388873507a2 0x240610385b68e6b 0x1b64490c7290e45 0x249608a81709247)) (q (w 0x186a493c2070321 0xec41f949298bf6 0xe24293834a9257 0x1942496c5870b06) (w 0x17bc2fb859b07fe 0x24be308819087ff 0x1bea498c9230471 0xb041e846fb8e52)))) (q (q (q (w 0x24d62df85ee9267 0xf6449bc7130f15 0x12ac28282bb0c36 0x16341e94939894e) (w 0x1a1c3c587170c3e 0x1a1636586cf0d0a 0x19de33c8677000d 0xae233cc68b0da5)) (q (w 0xf4a343c1cb038a 0x1602345c2150b2a 0xd8c29945818736 0x184a365c5830b0e) (w 0xb043dc4613878a 0xd5c30d46d38f6a 0x57c49382468e2f 0xba601682e89277))) (q (q (w 0x1aca49ec2010441 0x1a2436d46b38d12 0x25060aa8190927f 0x622344c6890da1) (w 0x4b449e46d1921a 0x1a163428212921b 0x8d235cc6b90311 0x24dc1e949438b26)) (q (w 0x124a4a3c61b128b 0x1c041a149498b16 0x252e13e81908e03 0x1e1c1e8858d0c3d) (w 0x1d824a6c6830e22 0xb0418f47618ec6 0x25460148222929f 0x1be24a9c1a50445))))) (q (q (q (q (w 0x1c441ec46f98ec6 0x14ac25347118d06 0x255e2c7864492ab 0x19c63398671000d) (w 0xfda339c7630d61 0xa8c32946b19262 0x256e05d83f892b3 0x194a4aec20704d5)) (q (w 0x7d411c495f8c12 0x26c22383e492c3 0x259617084aa92c7 0x91a4b3c2991095) (w 0x4540ba49698b42 0x2ec231840e92d7 0x25be2c7861e92db 0x1b243c389718426))) (q (q (w 0x19ac2f746838d06 0x1e1e21388fa8d93 0x17da47dc4290be5 0x29c34249738852) (w 0x141c30d468584f2 0x25de1df840e92eb 0x18724bcc5cf0f0d 0xfda4bdc50f04ee)) (q (w 0x17ca491c23d1246 0x1e3c4ba497d8b7e 0x252e141894a92ff 0x260632088930add) (w 0x10a432883910629 0x17bc2fa83ff0b36 0x13142e7804d1002 0xaec1f143ff898e)))) (q (q (q (w 0x260e35981708beb 0x1a124c2c3bf07cd 0x1e54399468588a6 0x26263328800930f) (w 0x164c24a43ff87fe 0x187a4c6c2151317 0x29c2298843126e 0x31c491498f84f2)) (q (w 0xd8c2c149918532 0x10642f949938b0e 0x162c32449958b7a 0x164425c49978972) (w 0x114c421499987ee 0x18cc24f82209337 0x17dc2f885a30b52 0xe94191499d8b7e))) (q (q (w 0x268629b8640933f 0x227a4d1c45307a5 0x1e4a4d2c0ef01e2 0x1dcc3cc4793930e) (w 0x26a62ac8190934f 0x24f24d5c8f70e6d 0x10424a8c20112a2 0x26b62ef80d5078e)) (q (w 0x187439fc88b0e7d 0x222e24085070976 0x114c4a2c9450c3d 0x4d411049af8bf6) (w 0x9224d8c18d0406 0x87a4d9c04b009a 0xe4c2b149b5821a 0x15042a1889e936f))))))) (q (q (q (q (q (q (w 0x26ee2c884bc9373 0x17ca4dec4850995 0x1dcc3af49bf89be 0x27063a1856f0ebf) (w 0x91c4e1c1cb02cd 0x12ea4e2c5b511be 0x26cc4e149c19382 0x34c2088249048e)) (q (w 0x17ec29b888a9387 0x210c43283f69117 0x2702421c3b105e6 0x270624085370a0e) (w 0xfea4e3c46f1031 0x1b5c390823d0b2a 0x19242c7823c9393 0x1dcc3b187990dae))) (q (q (w 0x15ba4e5c7430e8a 0x1d1c25e48239046 0x1c8e39185930e52 0x29c13c84531199) (w 0xfdc3918922919b 0x31c23789c88e47 0x1b6c11e49238532 0x1e7c25d86e30b26)) (q (w 0x31c23789c71396 0x24dc31046db8532 0x1cda4e4c3d7126f 0x231424947378ee6) (w 0x273628286329397 0x19244d3c9a70e85 0x1d163b18744939f 0x27463e9824f0f81)))) (q (q (q (w 0x274e3e4824f0f71 0x212e13c84531095 0x133a4eac5070c39 0x9124ebc53505da) (w 0x276615186530986 0x233638a86cd1199 0x276e09d80bb0491 0x17ca39cc7630e71)) (q (w 0x173c26989dd8b76 0x18d42d7822293bf 0xf54223809b13c3 0x273424d49e387a2) (w 0x8a4111810d0b5e 0x27960af82448453 0x187c47bc8f70ee1 0x17ec4f4c5e313cf))) (q (q (w 0x27b64dd83f693d7 0xfe44f7c8250ed9 0x27ce17985e313e3 0x178a4fac45313d5) (w 0x27bc1fa485d90ba 0x206a4fbc3b10bc6 0xa8c122486790ce 0x217440b49f98bb2)) (q (w 0x7c010821e93f7 0x178c46b83d2803f 0x904024816491af 0x1dbc2f142418396) (w 0x27fe28e863293fb 0xfdc24b89870e35 0x1c6e24082f30582 0x271a45ec1c71179))))) (q (q (q (q (w 0x219e063846f10ce 0x268a4c3c0430999 0x2d41f349c791d2 0x280e26785009403) (w 0x194a502c46f13ed 0x281e2ea84cf0b56 0x28262ce85b30441 0xc92505c559140d)) (q (w 0x16cc1124a0d874a 0xefc5004a0f8b3a 0x7243294a118b96 0x19fe33f80069427) (w 0x3fc081806d1349 0x269602d832481ff 0x25662cd859912b1 0x228a50ac1630491))) (q (q (w 0x14dc36d4a178b7e 0x286617987228db7 0x12fa3e6c0c70f99 0x152c0b34a1b85e6) (w 0x176432982450aa6 0xa9e15482a6943b 0x89250fc4530c3d 0x194a510c5c90262)) (q (w 0x7341224a238a6a 0x92c0e58248944b 0x120425d4a278402 0x27962ee89e49453) (w 0x271a515c5dd0495 0xc2419d49c78762 0x254e4a98224945b 0x3623afc75f0ee1)))) (q (q (q (w 0x90a06cc00b0012 0x191c3b8c13b051a 0x28c629b856e945f 0x9124dac26d1369) (w 0x120425e4a33851a 0x18da51bc2f3146b 0x17641254a398352 0x24bc3294a3b8546)) (q (w 0x28fe16b8134947b 0x912520c22507ce 0x269c3234a438092 0x1d0e3b98742948b) (w 0x6423b9c44713d5 0x268a523c28704fe 0x63c1454a49814e 0x16bc3294a4b8316))) (q (q (w 0x293e24284c8949b 0x263a528c02307cd 0x1b8c34b4a538bf6 0x1efc12987b28d2f) (w 0x95412787ce8f7f 0x154c49747bf8f7e 0x1b9a52ac6590caa 0x244e16683431226)) (q (w 0x12b252bc0c70fa1 0x168c32c4a598b56 0x11bc40b46578cae 0x296e2df893c8cb3) (w 0x245a52ec5d30495 0x174c49a49178b7e 0x26562e8899494bf 0x104a508c41b1421)))))) (q (q (q (q (q (w 0x18447144138b52 0x246e2e0891a91c7 0x2552481c5c71205 0x171c4b249558b82) (w 0x25a62e9896892cb 0x23ca500c5cb1401 0x177449d48f383da 0x27162d389c49277)) (q (w 0x27621bfc46b06fd 0x16fc2bf49d98bb2 0x278e2e289e28aff 0x1a114c5c50451) (w 0x19d4003467d8cfa 0x1e33d80068ceb 0x22233dc68f0111 0x1ad40c440898d22))) (q (q (w 0x62635b81888d1f 0x70a348c6c10385 0x1b0c0ff41c38d7e 0x7fe36281fe8d6b) (w 0x98235bc6dd04c1 0x1bf41a142618dbe 0x1b0637f83428d7f 0xd0a361c7030685)) (q (w 0x1c1c1ae43438e0a 0xe1e384838686bb 0xef2362c70d0779 0x1cb424143bd8e16) (w 0x1b7e39884828dbb 0x120a37ec72f0905 0x1d9c2cb44838e56 0x165e3b485968dff)))) (q (q (q (w 0x181a381c7810c0d 0x1dec30347058f06 0x1ade3ca86b68c0f 0x9821c3c795070d) (w 0x1e2437f42618f12 0x1a463b186908dff 0x1a521aec76306b9 0x1ca433d46958e52)) (q (w 0x1a4e37186928cf7 0x222346c6e30d19 0x1df435140898dc6 0x1a3e3be868e8d47) (w 0x120a35fc77d0d7d 0x1df430344838efa 0x1a6e3bf869a8c0f 0x19d2371c77f0e99))) (q (q (w 0x1dfc0c446758efe 0x1b063bf86c08313 0x1a9a34ec76b0d39 0x1dac37346a78ed6) (w 0x1bbe3b586ee8dcf 0x1b721dec76b0779 0x1d5c00346dd8ed6 0x1ba639386e8800f)) (q (w 0x19f2378c7270de1 0x1c9c361467d8e4e 0x1b1639386c48d87 0x1aaa350c6e10d41) (w 0x1b840ff46ab8dc2 0x1b862df895083ff 0x20ca383c93b0485 0x13b42bf4709868e))))) (q (q (q (q (w 0x1c2e2ef89c28aff 0x2632386c20111dd 0x14142564727822a 0x45424d47298c46) (w 0x45445c82108e57 0x7e40fb86d08e5b 0x86410981130e5f 0x254c01081348e63)) (q (w 0x2084396474d844a 0x32c007472d917e 0x262c1084757819e 0x1e443c586890e6e) (w 0x1d8e08a85070c3a 0x5643b3c5dd0999 0x1e7c49f82368ed3 0x1dee06c80e88ed7))) (q (q (w 0x1df629b8a2f1451 0x14bc3bfc1ab0c69 0xa64128883e8f03 0x179445582128f07) (w 0x1e5612881f50f13 0x227a419c2a71161 0x125424b819906ae 0x1ed417987ba9157)) (q (w 0x13742a585829173 0xee417a867691df 0x1b0a49dc3f507f2 0x8924a8c46d08ce) (w 0x1e04318498d824a 0x218c1e1800e8f03 0xf841b487809387 0x1d7e3af8572945f)))) (q (q (q (w 0x1252530c3a50bc6 0x8442c586cd0e72 0x298e28381150ec6 0x298a532c2bb07d1) (w 0x8823b1c7630b1e 0x26c41018a638052 0x299e37282ca9363 0x20ac24a858b0c35)) (q (w 0xecc4854a699042 0x43424b4a6b876a 0xf4404d8591043e 0x6a42974a6d87b2) (w 0x21e44108a6c94df 0x29c61b58a6e94db 0x16a431986350442 0x10642f84a738b46))) (q (q (w 0x1b4253ac5d10b7a 0x195253bc13f028a 0x6a409a4a798c12 0x16bc11082230052) (w 0x88a53dc6370c6a 0x12ea4d8c2031362 0x29f624085370286 0x28a253fc5ad0821)) (q (w 0x1d3c28d4a818286 0xd5c1ec4a838d86 0x2a1e0fe8236950b 0x29e2544c6730ee9) (w 0x111c4694a8b8bae 0x2a3e2458764951b 0x18d2548c1430979 0xbfc31d4a9386d6)))))))) (q (q (q (q (q (q (q (w 0x221e22c8886952b 0x29e254bc1410471 0x14dc25c4a998cc2 0xa4c3224a9b8902) (w 0x2a7e06b800e953b 0x187a550c5fb13a9 0x196a551c2730bfe 0x172c4284aa58bae)) (q (w 0x6d40db864290a3 0x6d40db8646954f 0x2aae33088889553 0x2ab635f874b0a31) (w 0x2abe2ed83050815 0x1baa558c1990a31 0x2ace00d82cb0cfe 0x2ad61df8417081d))) (q (q (w 0x2a2a55bc65f1211 0xa0c52a4a8b8cbe 0x2ae633382a30572 0x188a55dc1b50469) (w 0xb1c39a4abd832e 0xec25e47358a26 0x6dc0d98a28957f 0x125439c87749583)) (q (w 0x12e2561c4810bd2 0xa1445d4ac58702 0xe455f4ac78b8a 0x2b262a58586957f) (w 0x24f2565c4810925 0x195a566c5c5050a 0xc142644acf8a96 0x2b4e282863095a3)))) (q (q (q (w 0x3a56ac9490c39 0x149409a4ad7805a 0x2b6e00c817495b3 0x220255ec1991579) (w 0x92a56ec3bf082e 0x1bec3bb4adf8bbe 0x2b8e146864495c3 0x190a572c7550a89)) (q (w 0xd9c22f4ae78c06 0x1d143ba4ae987ce 0xa24292888895d7 0xd4c40e42898b8a) (w 0x1d3c28b481d869e 0x1d642a2474f8d86 0x153c0af84ca8a8b 0x2ae40f78a5495db))) (q (q (w 0x2ae633385d90546 0x81405789531481 0x1042520c8510b96 0x2bbe2ef830701ae) (w 0x2952578c3b307a1 0x28f2579c667053e 0x199c0f781e9053e 0x2a041be84bc947b)) (q (w 0x2aba57ac1430902 0x1902557c417077e 0xbb42064af78a6a 0x2bee29a864895f3) (w 0x2bf61d383a90695 0xf941f3836705cd 0x2c0600580af15ff 0xd2a581c60d0c65))))) (q (q (q (q (w 0x2c161f283e706ce 0x2c1e32885ab0991 0x8d4584c93f0e91 0x19e633c86ac9617) (w 0x15ba586c65d1111 0xe4c32d45498a92 0x7bc0f48190961f 0xa26144829e9623)) (q (w 0x195a589c5af0449 0xa0c4a5829f0ab2 0x2c5e1178764962b 0x2c662d78a710c65) (w 0x2536536826d1299 0x3a58dc2ff0695 0xefc4284b1d815e 0x2c86182840c963f))) (q (q (w 0x2c8e1af82eb0671 0x133426481cd02c9 0xcec011833282cb 0xcce1758332964b) (w 0x2712593c0af07cd 0x298c11149c5880e 0x2ca60e8856094c7 0x2732595ca931619)) (q (w 0x35c20649cd84da 0xf1c00740d7860e 0x2cbe2fd8640965b 0x2102598c5530ca5) (w 0x882599c52308b2 0x16a43198a6315b2 0xbc45624b358b46 0x2cde1b482e6958b)))) (q (q (q (w 0x12e259cc1490471 0x91259dc37906ea 0x11cc2054b3d82a2 0x27a62c689e8967f) (w 0x18f426483ff0995 0xe4c18b43ff8b9a 0x174421085f09683 0x11841a3845c9687)) (q (w 0x118605a822288bb 0x13c45a2c66f0bed 0x2d2605d8242968f 0x17ec4c04b4b8276) (w 0x16f41f349818a6e 0x2d3e1d888d6969b 0x28525a8c51d0c61 0x1d842b84a158bba))) (q (q (w 0x162c2c889c896a7 0xf5c2c686209393 0x1cec39c88cf0f1a 0x233c1eb4b558926) (w 0x2d6641089fc96af 0x2d6e2ea854b1479 0x23824c3c041130d 0x174c3c348e18cca)) (q (w 0x92402080e896bb 0x2d8633585f096bf 0x2aaa5b1c0d3081d 0x154c52382b90aee) (w 0x574121457792be 0x2d96330895e82bb 0x276406781cd02cd 0x16842fb8247048a)))))) (q (q (q (q (q (w 0x238433289590b36 0x16e45b049d98ba6 0x34c46f841096c3 0x1306260856096cf) (w 0x27725b4c05f001d 0xe4418b4b6b89d6 0x10445b7c40f16db 0x2dce29b864696e3)) (q (w 0x178a5bac0c71035 0x2cd45394b778eda 0xb42508134966b 0x2dee4d5862296f3) (w 0xb45bec2b5043d 0x28fe16c8a3e96ff 0x2e0633886e50599 0x8945c1c9530269))) (q (q (w 0x14fc301889e970b 0xfcc323864506fa 0x19125c3c825108e 0x172c1114b898c06) (w 0x2e364dd88149717 0x2e3e290812d094d 0x17ba5c8c5cf0bdd 0x129a5c9c5cf09b2)) (q (w 0x13942f74b95890a 0x7445124b978cc6 0x2e661df8410944b 0x8042e98a4314b9) (w 0x2e6e14485769487 0x59a526ca4d13f1 0x134c2f74b9d8092 0x14f43204b9f8b9e)))) (q (q (q (w 0xdfe1bf83869743 0x211c412853d05de 0x2e8e43884b8870f 0x14dc4d088930ad9) (w 0x2e9617983229127 0x17ca5d3c3bf07c1 0x24ba5d4c4eb083a 0xa9c32b8655144a)) (q (w 0x26fe20e89be9757 0x231a5bcc95316f1 0x23644cc4bad8582 0xe6c2b84999904a) (w 0x2ec60e28166975f 0x9e44244bb38486 0x190a424c5fb08a6 0x272c1ea49a7934e))) (q (q (w 0x2ede2408494976b 0x17ec5dcc85f0c85 0x10bc21a83d29777 0x2ef64f785e6886b) (w 0xf925dfc8290ed9 0x2b5a5e0c3e10056 0x2f0e10f8223040a 0x154c32b4bc587d2)) (q (w 0x2f2618084c8978f 0x87a5e5c5d50aae 0x152c3284bcd824e 0x29c1094bcf8baa) (w 0x2f4e12885e697a3 0x10425eacbbd07ed 0x1dbc2f24bd78bb6 0x4ca5edc82117b3))))) (q (q (q (q (w 0x24c07a4bdd8352 0x19c0744bdf81d2 0x2f7e0338bde97c3 0xfa2440c5db1101) (w 0xb5c1f34be38946 0xcce592833297cb 0x170430482870c65 0x1a2439e4be78a56)) (q (w 0x103c1c8841097d3 0x19ac2dc8b4297d7 0x2fbe2138b6097db 0x2fc61f2836707cd) (w 0x18ea574cae907c9 0x16fc1114bf38616 0x2e5e2dd8b9697eb 0x2fde205804b081d))) (q (q (w 0x1b625fcc30d0819 0xf141a546958d2a 0xd7c208840d0716 0x1242e8841d0676) (w 0x147425346d98082 0x2ff6024841097f7 0x2ca63288b290ca9 0x10a41c24bff8b9a)) (q (w 0x300602e8182870b 0xf8c2da862b0445 0x300e21280b51402 0x221a5f2c5c717c9) (w 0xefc20b88878b86 0x301e5df85e6980b 0x9e41094c09846e 0x110c21d83e49817)))) (q (q (q (w 0xce2221c42517be 0x17045a84bdf8612 0x168c2d68bf696a3 0x41c34a8236981b) (w 0x303e0fa86fe8d2b 0x302a608c1f50425 0x1622605c1f504a2 0xb5c1f14c1383e2)) (q (w 0xf1c04c4c15816a 0x26606680ab040a 0x2c0a60bc2530bd1 0x71c2c24b038a3a) (w 0x2fe60688bf8838f 0x2f9260cc1ad0a61 0x17044ff4c1b8786 0xe2c1c6865693ff))) (q (q (w 0x307e14c8236983b 0x14c2610c0650669 0xf145fb4c238356 0x309e27085f2984b) (w 0x1332614c3c71101 0xc142e881650db2 0x19c3a6416589be 0x13c433789728db3)) (q (w 0x25ce1d385868e9b 0x160a58fc425163d 0x5ac27f4c2b8aaa 0x17c1c58334985b) (w 0x102a617c0d1081a 0x117c1a48437062e 0x30742c24c3197e2 0x30562128c149867))))))) (q (q (q (q (q (q (w 0x22be05a841b115d 0x103a5d3c2d7174d 0x2f742524c35878a 0x2f762cf85b10956) (w 0x306a61bc1590301 0x33c5af4c1b815a 0x30e6158824296bf 0x182428e865f0c61)) (q (w 0x19742f84c3b8b82 0x19c47a4c3d8b72 0x16f421385f0987f 0x124c2238ad29883) (w 0x310e10686fe95a7 0x17ba622c4d91689 0x90a623c5b90cd2 0x2bac2f14c498546))) (q (q (w 0x2f6a625ca3515d7 0x5641244c4d84aa 0x2d42e58224989f 0x8c01580e898a3) (w 0x1040218b6698a7 0xd1c23d4b678bbe 0x25de2ef897698ab 0x2b1a62bc5d31881)) (q (w 0x13646234c59816a 0x10a42e98b6a988f 0x49c055822498b7 0x1b640744c5d8b92) (w 0x317e0d381328db3 0x3a630c83b0471 0x31960558c638162 0x103420783111659)))) (q (q (q (w 0x7242b14b2d8bb6 0x49c101822098cf 0x22360f2888c98d3 0x31ae0aa81e70305) (w 0x17ca636c5dd0489 0x31be2e784290b72 0x13225eac3b117a9 0x5bc1904c718baa)) (q (w 0xd0a639ca3705e6 0x2b7263ac35b085e 0x17744804add8bb6 0xa4414b889e9203) (w 0x31e6016813298ef 0x12e425e81bd0295 0x31f6242876898f7 0x31fe2838b590925))) (q (q (w 0x320605080a90cfd 0x2be1e180af0d01 0x642340c83b046d 0x18d431881ab04c6) (w 0x6433f8c749907 0x84430f82130c3a 0x1ee022807a990b 0x2e9a397c72f0425)) (q (w 0xf1459f4ba78b8e 0x2c44a94b3f8bae 0x31f626b8c7c990f 0x1a740648a970235) (w 0x322635d86b90cfa 0x209411c803d07ed 0x3243bc876d127e 0x32361ba82fc9917))))) (q (q (q (q (w 0xfe238dc3b10e35 0x21c61798a3710e2 0x2d82647c0b11441 0xa8459e4c9181ca) (w 0x325628384949927 0xfa264bc4271401 0x2d4111826d0ee6 0x2dc4c647738b96)) (q (w 0x1dd42f2498d8b96 0x29a43b74c998ce6 0x327621288509937 0x9124dec15f1379) (w 0x327e2ee815f0542 0x892441c88307e9 0x17544af4ca18b6a 0x12145684ca38a96))) (q (q (w 0x32961ab831e95a3 0x2d0a522ca450975 0x118c32b4ca78b7e 0x198c2f74ca98a6a) (w 0xda41724cab89e6 0x32be21488e0995b 0x32c62e686651269 0x27f2659ca8902e9)) (q (w 0x17924a6c2c1129a 0x290264dc5071936 0x152c3654a418786 0x9f46344cb58cce) (w 0x19c0c24cb78b92 0x132c1c983149973 0x25ce2a889729977 0x32f63bc86890421)))) (q (q (q (w 0x24ca65fc26d11a5 0x109c2fb4cc1918a 0x17d604d85f49987 0x26f2662c553148d) (w 0xa8c5b249bd8bba 0x16741ff4cc78bb2 0x198c26c854b0bde 0x167c2d0870a87ff)) (q (w 0x2a361368a8c8cc7 0x1592614c0cd1851 0x33262c18589071a 0xb92603cc071239) (w 0x107c4404ccb805a 0x333665e85e69103 0x3062667c2a31161 0x16e45864c1986de))) (q (q (w 0x2f9e3308be6961b 0x30f2651c65f1945 0x105c5d34c3d8b9a 0x306e2128c1a974f) (w 0xffa457c5cb115d 0x107c61443ff8baa 0x26fe2e789be9853 0x31aa581c5c11605)) (q (w 0x137c6374c6b89ba 0x31a62e48c6898df 0x2c02384c4570e11 0x113c39a4b018b96) (w 0x2cae3048b2a8e6b 0x29ca45bc661116d 0x166459a4a738b32 0x29ee2e28a7a966b)))))) (q (q (q (q (q (w 0xa225bfc02b16fd 0x172c5e242898cce 0x300e2e58c02978b 0x2eaa1c3c46b070d) (w 0x199c5cd4bab8bb2 0x15de33085769737 0x11e623c834908f9 0x317223ec5cd172d)) (q (w 0xf0c5804b97840a 0x197632e8b2a9603 0xe1a40ec44f1039 0x17145cd4387873a) (w 0xce40158b22873b 0x2e6e08a88ac9657 0x247a62ec11f1599 0x31366268cd18902))) (q (q (w 0x1caa621cc4307a9 0x20843968933151a 0x9542f4876f10f2 0x20c55f86d0951b) (w 0x85410881b504ae 0x1a2448e823902e2 0x50c0fa893f0d66 0x5c40cb82108da3)) (q (w 0x7d435986890da2 0x19e40b846d18286 0x2a040a18ac10382 0x2afc041867c8cf3) (w 0x85424b82390036 0x1ab445f88211052 0x45424081f50d5e 0x4c10a4cd38286)))) (q (q (q (w 0x1b460fa86890da2 0xb2c2fe83b50b2d 0xd5c2b58ab10cfa 0x12544558017063a) (w 0xdc368873d092e 0x1d2c669817502e2 0x2bd435d868f0dd2 0x19e42408143097a)) (q (w 0x19e6540811503ea 0xeee30283bb0b2d 0x17fc1658a6b0b2d 0xd5c3808aad0dce) (w 0x19c41d98a668597 0xb2c30283bb0b2e 0xd5c2b581990cf2 0x1cf424b8495063a))) (q (q (w 0x5c45408af50da2 0x50c25e8175006e 0x142c2a342cb8902 0x8521d9c7550d72) (w 0x174c2f743bb8232 0xf4c46082188a8f 0x18c4319844704da 0x1ce463984968ad7)) (q (w 0x1c3c38a88d90df2 0x165e24083b11266 0x3142302c3690c6d 0x169c2d48a0116f2) (w 0x1a3e21380b50be2 0x1b9e414882518c1 0x151a3a5c3671995 0x2fa424b475589e6))))) (q (q (q (q (w 0x16544a248ab842a 0x96411a49458b1e 0x250c25d425984ae 0x299e0db81b51287) (w 0x128601684a105cd 0x2d42e58a0117e2 0x2ac617984b894d7 0x1f1c3fc8a810f51)) (q (w 0x2de62408ab095eb 0xfcc18f83af14c9 0x1ddc37d876d104a 0x344066800e98c3) (w 0x332e15582b898e7 0x104420783911191 0x334e17983f69193 0x164415f85090925))) (q (q (w 0x2de05b8b1c99ab 0x2dc1f4832707c9 0x3040fe8238864f 0x113c38b83d0963b) (w 0x47266bc82b10f2 0xa7c5e34195832a 0x206a66cc2831296 0x2e0c6284bbd977a)) (q (w 0x336e05a8b838b96 0x337615a865308f1 0x172c457841b1861 0x248c4004c31816a) (w 0xbcc51b865b0e8a 0x1fe461887e919ba 0x4ec0aa81cd0396 0x1f5c4a5888d02fa)))) (q (q (q (w 0x16a403187f70f8e 0xa1410182010b5e 0x327405a8125043e 0x30624c6c98d0b6a) (w 0x2594256802f09d2 0x283c142898d05c2 0x240318125043e 0xfa24c6c0b50b96)) (q (w 0xb9c1f44c3188be 0x5f40a9894a99bb 0x814007805d0566 0x263405a85cb044a) (w 0x338615a865299bf 0x74c2aa8313009d 0xd1c21b8cdc8627 0x10ec66e4ce388ee))) (q (q (w 0xf0c05780f7068e 0xb9c61840af8b96 0x1fe2618c3450692 0x208463584950902) (w 0x116438e85050a5e 0x1ffc1fc88a90c66 0x13c23789fb05da 0xac414f81cf1002)) (q (w 0x54c3fb85cb051a 0x11bc14c88ec98d7 0x11c2674cdd818e 0x199c27c855903aa) (w 0x20944238cdd1002 0x1ff415c85e30eda 0x11c06f8c6a808f 0x1740a98c01018e))))))))) (q (q (q (q (q (q (q (q (w 0x47c007888d0322 0x81410187c7021a 0x87c2d485af0b66 0x172c5e682231176) (w 0x1fa4212898d016a 0x11e21387fd0836 0x11bc635c29913f5 0xf042ae847699bb)) (q (w 0x33962db86530caa 0xa0c58a8a5509f1 0x2c566188ce294ab 0x2c542d685b119c9) (w 0x252c14285cb14aa 0x13e4189865694ab 0x29542d385d5162a 0x54c6008cdd1002))) (q (q (w 0x337c057821b001e 0x10944c680b50b96 0x109c3fe841b0fd2 0x223414287ff1296) (w 0x37c02382ad04fa 0x54c0be40af81ce 0x2bc5cb8127001e 0x22344a5898d01ce)) (q (w 0x90a057c04704fa 0xa840a8821b81be 0x252c05787c70627 0x24544ea40af808e) (w 0x11c15a80ae922b 0x141c5bd849a808f 0x259c4008cd90ff6 0x32c21b87e90f8e)))) (q (q (q (w 0x1b643ff8ae90132 0xa1415a82bb0886 0x2c04223810d04da 0x314411183e70fee) (w 0x8141e18b971386 0x11c05a85cb001a 0x2d645db40af931a 0x1fec3fc87f70a0e)) (q (w 0x154c2ac810d024e 0xacc3ff81d502fa 0x270e142894b055a 0xbe41d181e1113d) (w 0x12e42b6856f1546 0x1ce43a0875d0f1a 0x141c216849914d2 0x14d43ff8ae90902))) (q (q (w 0x22dc0d887f90ff6 0x111c47188f503aa 0x22340c8829f0576 0x47c1f3886314d6) (w 0x16d4101870d021a 0x2f34111821f0fee 0x12402285cb1386 0x17407480d10fd2)) (q (w 0x2bc0078047016a 0x1e4c3234045931a 0x1fec2408537092e 0xaec47188f50ff2) (w 0x4341f38a6b111a 0x1fdc2da82030e1a 0x172c5e68223043e 0x3443f4846f0092))))) (q (q (q (q (w 0x1f1c02288010532 0x2d402e80e9019e 0x2634057800f008e 0xa1466e87fe8747) (w 0x1fa402288010746 0x3a406787c701a2 0x3c02380b500ba 0x29aa022c98d015e)) (q (w 0x5f462088750b4e 0xe8e15982b50306 0x16d4386838514d5 0xe8c5fa821f0b52) (w 0x34402480450ffa 0x2bc007805d01d2 0x11c4c680b50b96 0x17544d484ce808b))) (q (q (w 0x16842cc8c4e808f 0x6cc0de8570815f 0x12662c68ba08747 0x2a0a386c8210e4d) (w 0x1d762b685710332 0x10323c9c9e70bcd 0x1032471c049009a 0x20624c6c03f0086)) (q (w 0x270e12889a990be 0x12541ab850b113d 0x119432049e7892e 0x1bcc17e4a558c02) (w 0x1194235889e94d7 0x2c5621b84769603 0x124a5bdc4ed1129 0x5325d0c89f057e)))) (q (q (q (w 0x11ea600c67d0d52 0x13545684c31886e 0x19f4354814a95a3 0x92266cc083157e) (w 0x4543d34cdf905a 0x13dc65c4ce38fd6 0x120429b8a449973 0x46c33e869e948b)) (q (w 0x1ae4353814a99cb 0x339e23586468297 0x203a5d6c4811759 0x17a2674c5cd0b9e) (w 0x164c25d4ceb84aa 0x1db449f88d90472 0x3542074ced8ef2 0x1812677c3c70bbe))) (q (q (w 0x182c22d460586ce 0x852678c6330c6e 0x33145b24cf3822a 0x60c010817e998b) (w 0x239e2d788e699eb 0x169c67bc0d3048d 0x34c4bb4cf98b6a 0x84c00c8ce492ef)) (q (w 0xddc2b640198422 0x1db4423853d0c82 0x126a672c7750ec2 0x21e441083d5041e) (w 0x83e16085e30ede 0x249a666c1171999 0x33ee121883302a2 0x22fc22980a712e1)))))) (q (q (q (q (q (w 0xa9c32d49719056 0x33fe0d6807499fb 0x313a680c2bd1215 0x10941f14c4f8bba) (w 0x341616c80b31a07 0x1dbc34488790d15 0x10c18a468b8ef2 0x342626884ca9a0f)) (q (w 0xbf2685c5b51401 0x27da686c7010dde 0x260c3bc4d0f818e 0x9224c1cc1704a6) (w 0x2a240bb4d1181a6 0x141c5aa4a898bd2 0x24725aac27908a6 0x167c20a4d138286))) (q (q (w 0x20be2fd882e9a2b 0x190c40b84691371 0x326664c81789373 0x16ec5d44d1780b6) (w 0x2be425f4ba98ba2 0x3466287889e95f3 0x844148819f0cf1 0x20a445f81f51a26)) (q (w 0x208424a86ad11b2 0x19e624081150d5e 0x1ab61228b9d048d 0x336a357c0d30485) (w 0x19e40b84b9d993a 0x34762ea86529a37 0x256a535c67f14d5 0x1774267824d05da)))) (q (q (q (w 0x129c63c84a492b7 0x347e06083f498f3 0x25e2690c5d516c9 0x2b4074497989be) (w 0x2340074d23819a 0x336a692c02b011b 0x255c11a4d278402 0x1de43b6893f108e)) (q (w 0x34ae46f840e9a53 0x67e0cd819f0929 0x346a696c5a10489 0x2e3268dc143022a) (w 0x3244f64b8d85e6 0x1a7435c49ed85f6 0x17f4224861a9a5f 0x16642d482209a63))) (q (q (w 0x2d261468b489a67 0xc5a5fec04d17f9 0x17ec30e4d35809a 0x2edc0b684ba9a6f) (w 0x2ac269cc8210e86 0x29f269dc8150b22 0x20ec3b54d3d91b2 0x241e48389a08ed7)) (q (w 0x1e642c887431561 0xbcc29b89a1120e 0x350608a82109a7f 0x325624081151929) (w 0x84a6a1c0290265 0x2b841914d4584da 0x7dc1084d478bce 0xb042248af09a93))))) (q (q (q (q (w 0x51417d8a3495e3 0x1ae40a086769a97 0x17f4217861a9a9b 0x17fc138861c9a9f) (w 0x354e29f86b89aa3 0x205a6aac5fb1341 0xb0463f4d5790be 0x6243524c7f8902)) (q (w 0x186c1a8856c9ab3 0x1d843b7882b0a1a 0x176432d4d5b8eea 0x35666ac814c9abb) (w 0xf8a6afc3b119ad 0x162c25d40238046 0x358e29b89a11ac3 0x35960dc81c10975))) (q (q (w 0x2f826b3c0b301d1 0x1b440ba4be1883e 0x21da368c1150902 0x2a433b48778582) (w 0x35ae1be85709ad3 0xbf401b803d02ed 0xe041bb85709adb 0x35b46468d6a9adf)) (q (w 0xfcc01d867f0de6 0x1de435983b1177a 0x1dd43b0876d104a 0x2ef406086f38bd2) (w 0x207428685729ad7 0x35c62198764903b 0x53a12ec25d0d69 0x1ad60ba81790366)))) (q (q (q (w 0x53a6b9c03d02e9 0x65408e8177030e 0x1c143b2414f8d6a 0x1a9434f814e830f) (w 0x5da382c6750cfa 0x20120cac175032a 0x2e02402c7c9158e 0xd0a6bac017063a)) (q (w 0x119423585fb1abe 0x35e60b68a289aef 0x58c6bdc0ab001d 0x1df429b8af49afb) (w 0x298c6be477d8962 0x80445d85dd0492 0xd041488b869afb 0x29ac55481df0d76))) (q (q (w 0x1f1c0608d6b0cfa 0x1fec3be87f91afa 0x21a453d88010cda 0x2ec3ff85c5050a) (w 0xfcc01d884711b2 0xec42f4876d104a 0xb041648489177a 0xd54223899b0f6e)) (q (w 0x1dbc43c83d507a6 0x53a3bec3b10bd2 0x1afc38086990d4e 0x1d9411881948d7f) (w 0x1a64355814e9ad7 0x1afa241c4830dbe 0x21c24187650866 0x10cc6b544838e0a))))))) (q (q (q (q (q (q (w 0x1bf234cc6df0d3e 0x10cc17e87650de2 0x740ba43418682 0x35d417981431702) (w 0xb0c177890a8d7f 0x1a8425b81948e0b 0x21c21986eb0eca 0xd545c08913059a)) (q (w 0x19b444b4d6b8076 0x1fdc3ff87fb050a 0x36060f181789aff 0x36046bfcd7f0f6d) (w 0x1de43598d6b003a 0xbe41798bbd088e 0x17a43b6882507e6 0x12cc52a4d6b8762))) (q (q (w 0x244c04384330eca 0xbe46b580171aea 0xec1aa884705e6 0x17a43b6882507e6) (w 0x53a043cbbd0762 0x1b9437586a30d42 0x146c2b64433859a 0x32341be8d7f03be)) (q (w 0x1aa437186f105fa 0x740bc86b50d4a 0xbbc24144338866 0x1db41d884330586) (w 0x1dd43b087790d66 0xec1aa84470bd2 0x10cc05f8d748867 0xfcc01d8355010e)))) (q (q (q (w 0xec42f4876d104a 0xdf46734087977a 0x8cc11883411a1a 0x211c5c0801d02ea) (w 0xec06086bf1aea 0x19f434c434186aa 0xec416187050cfe 0xec06086bf1aea)) (q (w 0x1acc043834106aa 0x1db441283f30ef2 0x21e5de83b10bd2 0x1ffc1a0c8691001) (w 0x111c04384338f6e 0x21e41e983d51336 0x1df41d885e90ede 0xbe409f889e810f))) (q (q (w 0x96e12d87648907 0x1ab228dc2a3048d 0x18e46be828d0b46 0x6a4067876d170e) (w 0x178c3fd818b0326 0x2ac3368135001e 0x2b1c53d8a631002 0x17141428869159a)) (q (w 0x112c22884530ffe 0x1a6610083b1088e 0x2682350c489169e 0x225c45487fb0bf2) (w 0x1a8e4348801050a 0x1afe6b1877116e5 0x211c351866d0ff6 0x1fe42f1876d11b2))))) (q (q (q (q (w 0x2ac00780cf1afa 0xa144348ac71002 0x323c22384530ffe 0x2d3c351c2010b92) (w 0x1edc3e386a10fee 0x1b8e0b184cc8d43 0x168c2fc8ae3048d 0xa7415081908dd7)) (q (w 0x1a8253dc2470efb 0x242a043c08704a6 0x1a86052844b08a2 0x15b256dc01315b5) (w 0x1a84282837506fa 0x16bc33686390ff6 0x1714142822313c6 0xfcc1e784470136))) (q (q (w 0x114c3ff83b1104a 0x20943b083f30076 0x1db43ba808310f2 0xec42f48bbd0ede) (w 0x1a62350c20b010e 0x1a8412987c70d46 0x9ec0e086b88d33 0x27d459789fb1546)) (q (w 0x1a8e56387c68d43 0x1a8a0ecc1d90d71 0x82c043809b16ea 0x2dd62f4876d104a) (w 0x19dc5ba86a10ffd 0xf441f9801b0076 0x21e44158825108e 0x2ef43b7876d0106)))) (q (q (q (w 0x82c04383b10bd2 0x166412546a18d32 0xa345bac0bb1176 0x27ac4fd89f704da) (w 0x94c3e386a30ffe 0x21c04d86990d42 0x65c10c46998416 0x180c54e4197821e)) (q (w 0x65c55486b88d43 0xdf43008342953b 0x35d2554c6470c8a 0x8640bc8593033e) (w 0xa6c35c810f042a 0x2a763508a9d1552 0x12bc382829111b9 0x21f408a810f1702))) (q (q (w 0x1a2449f81f50182 0xfcc01d88470ef2 0xd545de876d104a 0x21e41d883d307aa) (w 0x1eda5c3c5e90ede 0x44c5c34c8d8d32 0x1acc54e4b8790fa 0x211c41087790d12)) (q (w 0x21e41e983d506aa 0xec33f86770ede 0x17a43b6882507e6 0x1ad254ecbbd0762) (w 0x2a32673c31d05e6 0xa445c44a8d8582 0x7d408784ae9713 0x8540fc8a9c895f)))))) (q (q (q (q (q (w 0x1de434481150592 0x1dbc43c83b107aa 0x2fc54e4d6b8bd2 0x255a54ecbbd0226) (w 0x7e46ba81750ee2 0x1f1c6b58a9d042a 0x1de434486b30176 0x20941f9803b108e)) (q (w 0xf541aa8bbd0eda 0x1dbc43c83b107a6 0x1de43448b870bd2 0x45425747718bd2) (w 0x32340538770895f 0x1dc412a87b68ee3 0xdf436146998d32 0x163c4ab864104ba))) (q (q (w 0x120c35386b484bb 0x19123b8c1750d72 0x31c254ec60304ae 0x2e1e268854b090a) (w 0x4545c0844b0e09 0x1bca646c3550226 0x76c22581710906 0x67c30c85190d72)) (q (w 0x1a946738b810e4e 0x19fc33b86750ea2 0xf541aa88210d66 0xec3b7887907a6) (w 0xec43b6882507e6 0x7dc2c98219177a 0x17a43bc8689042a 0x112c3b8451984aa)))) (q (q (q (w 0x5d40bc81970366 0x8540fb8519002e 0x1de434486b3191a 0x21e41e983d506aa) (w 0x20941f9803b0ede 0x2ef41d885e90eda 0x1b0c37e419784aa 0x61a28cc2ef05e6)) (q (w 0x61e17785190d86 0xbe430386fd0ec9 0xb3448986e50dd2 0x2924225826f030e) (w 0x7e410a8213022a 0x1de434481970006 0x21e41e983d506aa 0x1db441283f30ede))) (q (q (w 0x21c12a83b10bd2 0xa8c4af40878d32 0x76c35c41978bb2 0x7740ec460783be) (w 0x3522379c67703b3 0x9cc310477184e2 0x28ec3e34c8d8bfe 0x6ec0844ce78f6e)) (q (w 0x29c04341bb8372 0x2ec6738800810f 0x21e043869913ee 0xd5438286fd1ae1) (w 0x21f41e983d5022a 0x1a6617983b103ea 0xf4c1ea83551701 0x2a4089887c99cf))))) (q (q (q (q (w 0x94c0638bbc9a93 0x8d412f81009ad7 0x50c0ec81fb04b2 0x2e0419f835914d6) (w 0x96633b8253079e 0x186a043cd6b010d 0xcfe11a825f8b1e 0x7e40c3825b0425)) (q (w 0x61e1d885190e0a 0x61a12dc94b043d 0xbd4382418785ea 0xdc6b94519857a) (w 0x317a382c0c507ee 0x2a62013c4ad004e 0x1f245c0c5d90546 0x61c06283f698bf))) (q (q (w 0x44c0fc89130cfe 0x20941d882190426 0x170431a41878686 0x1ffc400860918be) (w 0x118c236818704da 0x146a0c3c355088e 0x1984400451b8b5e 0x10d40c387ff1ad7)) (q (w 0x29c1d883d307aa 0x146e28d865a830f 0x1a243b68187010d 0x17a43b788790ef2) (w 0x9d410c418784aa 0x11bc0434d71821e 0x7e433f4187830e 0x8541648c751ae7)))) (q (q (q (w 0x4541e983d50e4e 0x1c1405383b108da 0x21c1d88187022a 0x21e43bc86890d66) (w 0x1db4412876f1042 0x19ea0c3c2550bd2 0x12fc37e467b8182 0xd0c09e87650702)) (q (w 0x12bc64487030d32 0x1c33e8ce70cfe 0x1ddc13780fb0cf6 0x1db46a488d9127e) (w 0x7d410984351916 0xec41e983d506aa 0x21f4087876f10f2 0x9542f487790d12))) (q (q (w 0x1e0c38087014e 0x1c08a80a710f9 0x17a43bc8689030e 0x152c684400784aa) (w 0x19520c3c5d5090a 0x1a34cc5d90546 0x17a43b788791492 0x12fa003c3b104aa)) (q (w 0xc740a747038286 0x20020a7c3f719a6 0x1ffc3db886908de 0x2d3c0038087088e) (w 0xb34374869e863b 0xcc01c8323032a 0x41bd837707ee 0x65401c83f68067)))))))) (q (q (q (q (q (q (q (w 0x244c34f82f500aa 0xce00080330d86 0x242a166c66d0ff5 0x1ba6233846d0066) (w 0x20c34f86a9029d 0x1ba44a880331226 0x20e233846d0036 0x1eda0a7c5ab0949)) (q (w 0x1ffc04d869f8d46 0x254634f87fe8d47 0xc7618e80070d45 0x1292684c63f0ec9) (w 0x3045434d4989a2 0xfda0fec1fd1a12 0x5c0ba82fd0462 0x1d9433f801d0586))) (q (q (w 0x20941d886fd03fa 0x5c0ba423188d6 0x2a1e58e867f003a 0x5e40ef82cd1151) (w 0x19fc580801d002e 0x8c40fe85f90c06 0x2a1c09e81430dfa 0x1b0c36083430dda)) (q (w 0x11ac41283b10066 0x1acc49f87b70682 0x1ddc37d876d0ef2 0xf541aa8447086a) (w 0x1dbc43c83b107a6 0x5e3ff82530bd2 0xce00d851914d5 0xa7c11185a91531)))) (q (q (q (w 0x17143fb8be7050a 0x26c23787b71002 0x77e3ff8463002e 0x50401bc0370329) (w 0x50401b83f6832b 0xde34d86750192 0x7620fec4851a91 0x6546b681fb0d3a)) (q (w 0x1bb401985191916 0x1de435983b1006e 0x76600d876d104a 0x35b40fd869d0c0d) (w 0x14643768c8b032a 0x1acc1d880370066 0x6c3b688250ef2 0x21c00381de8067))) (q (q (w 0xde0b58615063a 0x29ea0cac1fb0ec9 0x177464789530eae 0x1fe4118c2010b92) (w 0x26c3e387f70f6e 0x1fea166c16b000e 0x20043fb87f9030e 0x24fc0ec8b1d0276)) (q (w 0x119c236846f0ef2 0x209406383f7010e 0xb3412985e90eda 0x7660b580070762) (w 0x119c236809f0065 0x1db441280c707ee 0xb3412985e9010e 0x7641d8816b000e))))) (q (q (q (q (w 0x6562ff81948067 0xf44003845303bd 0x17a43b788790066 0x21c1d882cd04a6) (w 0x1d5c51d403382d6 0x323c13689f51002 0x1f1c2e482011176 0x1c12987f70f6e)) (q (w 0x1fea0ecc09b02d6 0x1c120efc7c71572 0x181c34e8677023a 0x1c1d8881d157a) (w 0x21e43bc86b302d6 0x1db4412876f1056 0x4762f487750ec2 0xb363db81df1001))) (q (q (w 0x20c1ab8c8d023a 0x5ac0438463000e 0x209441587790d66 0x27c3bb86fb0eda) (w 0x21e422983d1014a 0xec40ec85e90ede 0x20e0b5808708de 0xd64082825900fd)) (q (w 0x8ec66983f7069e 0x21c1d880c70dd2 0x1ddc37d868d0d26 0x5ac00386b315b6) (w 0x1db441288d913da 0x1de449f8143163a 0x20c22983d10bd2 0x1dbc43c80330762)))) (q (q (q (w 0xdc3ff81d90bd2 0xc7201bc9c70067 0x1c0438037002e 0x188a00bc03302d6) (w 0x141c019ca69136a 0x20ac3db880103be 0x5ac0438463000e 0x178c3b780170136)) (q (w 0x24a40ff8a8e806f 0x2a8c01b85fb1aee 0x1db443c882b07a2 0x21c1d885e30ede) (w 0x27c00b816b000e 0x227a01bc453169e 0x163c30e4083851e 0x1ae409e8982820b))) (q (q (w 0x14540ca811d8de6 0x19dc60b876d0916 0x47633b811c83b3 0x4742c5827b0c41) (w 0x1c140ec8c8d092a 0x20843bc86b304a6 0x1db4412876f1056 0x353c380411d982e)) (q (w 0x21c39a882b0922 0x27c052811d0cee 0x1dbc43c83d11346 0xec40b58453182e) (w 0x188a0ecc037002e 0x6d419f41df88a6 0xe0c0ef80fd00fe 0x1ae409e81d906ee)))))) (q (q (q (q (q (w 0x24fc12980870cee 0x65408887790d1a 0x474248876d091e 0x5ac4d1809f014a) (w 0x114c1d8887907a2 0xdc60b876f1056 0x97c645407f802e 0x29408e849100fe)) (q (w 0x114c4d183d1013e 0x20ac43c82530762 0x5c01b8c170ede 0x1c3518b4e806f) (w 0x87a03fc03702d6 0x119c68640fd850a 0x2c741fb814306f6 0x94c1d880050182))) (q (q (w 0x11b42338700800b 0x119c041411d858e 0x4441bd8d6d036a 0x1c146a583f70476) (w 0x1bbc33b80c90282 0x23643598253023a 0xf4416382c9000a 0xec43b788791266)) (q (w 0x1de449f876d104a 0x21c03f8017182e 0x111c219400582d6 0x5ac0038037000a) (w 0x160b5808708de 0x1fea003c5531295 0x166c49e40178cce 0x2eac34c811f0506)))) (q (q (q (w 0x3b404440378402 0xce415803280ff 0x1dba043c13b1451 0xce28385e30066) (w 0x2260fa82511915 0x5a2088c0050f51 0x23d43658cb50aa6 0x19c27a803111d6)) (q (w 0x24cc1a187d70cfe 0x7c424488790e6a 0x1b2c00382b8823b 0x19c27a88eb053e) (w 0x1374583400783e2 0x334c3fc85d50a96 0xfdc17680070fae 0xdc063811d0e3a))) (q (q (w 0xb343fd80a5013e 0x44410584890762 0x1ffc04d8033002e 0x29c4e34007969e) (w 0x334a08ec7b7006f 0x4743ff41d990ca 0x11b42338463000e 0xaec39440079002)) (q (w 0x23a43b783d11056 0x2f34507826d0bc6 0x1fdc3ff81270b92 0x1eda08ec09b0762) (w 0x44408e81df814e 0x24fc41f4007800e 0x1c5a7411d8ef2 0x7fe037835c800f))))) (q (q (q (q (w 0x88c45b82031119 0x9662e28285043e 0xa1433082891109 0x1584261817c84bf) (w 0x62c0f5811f11d6 0x97c539852f0ca2 0xdac071845b0692 0xa1443482591556)) (q (w 0x96633086090b8a 0x22d212fcbd30f8d 0x96465b8be7111a 0x97a12cc661050a) (w 0xf4c43c825f8ede 0x44412c87b703be 0xf2c30486610d32 0x200400384630762))) (q (q (w 0x96655f8c7a800f 0x532163c58f0421 0x120424b414d896e 0x111c2298432859b) (w 0x141c24d431d800e 0xd0606788b2867f 0x6421acc453000d 0x1f1a1aec1e703da)) (q (w 0x1ffc231837b9702 0x11b4380435986b2 0x7407d867b0cee 0x114443e821307aa) (w 0x1ddc3448879014e 0x2240fa87790ede 0xec41ac8bd304a2 0x1e18e8007085e)))) (q (q (q (w 0x29ea07dc14d0ec9 0x53610f8413023e 0x28ea003c0071001 0xe5423b431d8176) (w 0x33ea1acca7912be 0x2ec4fb4383854e 0x1edc18e89f6886b 0xc760038d0f0f8e)) (q (w 0x119e3fc8c7d0fed 0xce419a84f50759 0x1fe0fc807e8917 0x1ffc33082870571) (w 0xa8c1c181eb006e 0xe0e21a80050f52 0xe0c21ac0c70f8d 0x200418e800713ee))) (q (q (w 0x313c2d98768800f 0x1ffa1c1c4e3063b 0x3ea247c7c7158e 0x8dc11c863f052e) (w 0x1d942598d0c81f7 0x2fc12e84b38a32 0x211c320837d0076 0x9761d8882507e6)) (q (w 0x974060822f0965 0xfcc320803b06fa 0x21e4412884707aa 0x1dbc3b6844f0892) (w 0x27ec2f18b4f13ee 0x8be00383b10bf6 0x9762e2828513c1 0x612224c35d0305))))))) (q (q (q (q (q (q (w 0x49c65b84ef111a 0x130e23780068967 0xa343e3826d16e9 0x27ec4fa8cdd140a) (w 0x123c0638a048a2b 0x1df41a045158a2a 0x343c3e3451998ba 0x8bc00787ff0a32)) (q (w 0x145404d80ab0162 0x4462618111000e 0x8be0a9805d02f9 0x4443db4515911a) (w 0xf5400983208223 0xb0c68040138586 0x146629f86428587 0x18860ad84d70301))) (q (q (w 0x1bec3b788790025 0x81c22440138eee 0x5641c18c4f065e 0x674108444989ea) (w 0x19d629f856e8c83 0xc7201bc0370221 0x29c1ea431d89ba 0xec42f1876f10f2)) (q (w 0x17040a7467b8222 0x53e5a884e90a3a 0x1a3667a813902fd 0x19ec16082f308cd) (w 0x1db441283f305da 0x119e26183b10bc6 0x23cc44b80110271 0xd0c2b28a470cfe)))) (q (q (q (w 0x60c17c83a702a2 0x19c0c287f9066e 0x2fc0f8831d09ea 0x1ffc3fd866d0fae) (w 0x111c105863d0896 0xbb405d83550576 0xe0c3fc403b8076 0x119c01d86bf0fae)) (q (w 0x236442383f305da 0x27dc3b680bb104a 0x44400383b10bc6 0x1f1c33d80370986) (w 0x4440538b4e806f 0xcde1d385648077 0x143d480370075 0x1b7c1078ccc806f))) (q (q (w 0xa440c48c750dfe 0x1a9435581b90c7e 0xbcc07d8239046e 0x7d412883b107e2) (w 0xd4418f403b88d6 0x19fc16183430313 0xec1fb80130182 0x1dbc1d88089000a)) (q (w 0x1db44128779127e 0xdc5e987770df6 0x1c23584650222 0x1bfc25b82fc8027) (w 0x8dc354863f0de2 0x11ac1f880fb0472 0xd5400e890a8077 0x2aa207dc3d5042a))))) (q (q (q (q (w 0x19fc33b86b9052e 0x83e54e801d0336 0xfdc06080a701f5 0x119423580130076) (w 0x2240fa8251000a 0x1dbc43c86890762 0x1de449f876d104a 0xdc088800717a6)) (q (w 0x84c1aa820e800b 0x29c0fa83d5042a 0x144958bbd0182 0x1a241d8808904a2) (w 0x211c412876f10f2 0x1c5e987790eda 0xf4a002c0370222 0x21e41d88005014e))) (q (q (w 0x444002cbd30ede 0x9e449b4007806e 0x1332009ca4908a6 0xba01bc4e11976) (w 0x29ea01dc4a91832 0x1d5a07dc20112a6 0x3ec48b8111824a 0x1ff4107c5d30b7e)) (q (w 0x252a17ec7b70136 0x1c17e43519926 0xe0e16183d485fb 0x204a0a6c2010299) (w 0x187c0a885fb13f2 0xfc6100826d1296 0x3c13580930299 0x9140a881570322)))) (q (q (q (w 0x166c08f81250efa 0xfc445d821f0826 0x114c4d188cf0f1e 0x24e1008ac71022) (w 0x24c04580cf18c5 0x232a0a6c3b1000e 0xfc6141894b0efa 0x1c3c233c8470cb1)) (q (w 0x214c12589a3051a 0x28ec40983b10b32 0x55c046826a896f 0x168c46582430322) (w 0x24f408f8a7b0efa 0x5341f884b714c6 0x80400383b10126 0x24e1008350811b))) (q (q (w 0x33c04986e1001d 0x2342e9820f0116 0x29ec08f8a5a829b 0x2342e9814d0126) (w 0x358a046c2fd0402 0x1c8449087450f3a 0x83e6838182829b 0xe4c0c881ed0892)) (q (w 0x1da42f981d1136e 0x16cc12184e1105a 0xbf62e98249040e 0x19f21a8c8790705) (w 0x11fc49c43838022 0x1eda1f8c4bd0b16 0x1c3fe408d811a 0x12de2708b908893)))))) (q (q (q (q (q (w 0x132a261c12312a9 0x79c0c245f38a9e 0x15542c2463f89ea 0x1a6e02e800e8cf7) (w 0x7661d881d91265 0x31a450489550321 0x6040c281c5121e 0x1a8e4a489748d3b)) (q (w 0x1a8a352c08d0f8d 0x1c5446787390f1e 0x114c3fd89330a0e 0xb0440085cd1956) (w 0x1a8e22485bf0762 0x1f5a354c0e511c1 0x1a8e35288670d46 0x1ffa34dc0630d35))) (q (q (w 0x19bc29846a38d46 0x16a40d583690bde 0x283c11284ab094e 0x49c27685bf179a) (w 0x4ec17983f08d4b 0x236431081810f96 0x268c007870f00ba 0x114c352809b0162)) (q (w 0x1f242768127172e 0xfc62df83b10f86 0x12f2352c6a50fed 0x4ec2bf82f308fe) (w 0x6042f788d90ff2 0x1742e6870f0c42 0x1f5c00788011346 0x219c27685bf0762)))) (q (q (q (w 0x26c05580b10fee 0x112435183f10d4a 0x49c3fb43f1811a 0xfc63ff86a307e2) (w 0x5a2310c2eb0679 0x8940e28b2b009a 0x19c27b8cb90302 0xe142e785a90852)) (q (w 0xe2431041c58b7e 0x60a310cb23068a 0x188418c804d056e 0x15fc0e281251646) (w 0x10a42d285cf0bee 0xfc427b838500ce 0x16fc04683ed0796 0xa1469943f18892))) (q (q (w 0x1b2207ec0fd1922 0x23144f1457f89c2 0xa1433582298452 0xfc422483b10582) (w 0x19742978b0c8d47 0x1a8e35187d68d4b 0xec45d6857f0ff1 0x1fe22bfc5bf0fae)) (q (w 0x1f5c2e783b1175a 0x434351809b0afe 0x1fdc22483f101fa 0x15fe093869c81fb) (w 0x3f42768b970d36 0xcf207ec3f10892 0x236415d875b175e 0x120454d8537118e))))) (q (q (q (q (w 0xec43fc88010ff6 0x75c04d87f70cd2 0x13402581830db2 0x2c8c31082ed0632) (w 0x17dc0e2810d024a 0x31bc2d485cd0afe 0x13dc1c280670852 0xfb41e583f101fa)) (q (w 0x23622485bf011a 0x2de418f85350b01 0x2a9c33a40fd85e6 0x13cc33485f6838b) (w 0xfc62e78c26870b 0x12ac253802b1959 0x16942d482250b03 0xbec0a487228c43))) (q (q (w 0x1a762868d188ceb 0x68401b80090271 0x16742cc81810306 0x1b064e583d08d47) (w 0x1b04467858b12fd 0x12da364c50707a2 0x162c4f346cb8cd6 0x1ba659580e88db3)) (q (w 0x1eda376c5b911a1 0x2b4c1e8408d811a 0x1bc60de86428ddf 0x24843a2879d132d) (w 0x11ac2a083f30e42 0x1d543fd46f385f2 0x49c31089348dfb 0x1414360462189da)))) (q (q (q (w 0x2364160848101fa 0x24cc38a86f90e1e 0x36462940fd8762 0x1c8e21b845a8e0b) (w 0x1b02310c5bf0c41 0x10a443a46c18582 0x1c7443c8c428e53 0xb041d88cd30e36)) (q (w 0x83424b471b8902 0x21e441086ff07aa 0xe4c1ae820e841b 0x313c18e8207105a) (w 0xe2418c420f82b2 0xbf218ec339067a 0xbcc54d435d82b2 0x2be057835c892f))) (q (q (w 0x12aa01bc159006d 0x1f6a1aec5990b4a 0x20b239ac4e109ee 0x56462782430c96) (w 0x1d6e4d38a288eab 0x1d523b2c9b3001d 0x20b4636478f89c2 0xa3429a84e102b2)) (q (w 0x268432c8b2f0ff2 0x11bc40d89210f3a 0x19bc40087fb0bf6 0x1ba240ec0bb0cca) (w 0xbb427b806718b6 0x34fc48387d710b6 0x1fec2fd87f908de 0x19943378801015e)))))))))) (q (q (q (q (w 0xfb41e58449103a 0x190a057c0070762 0x357c3ce897b18ee 0x248423584650f0a) (w 0x34fc17989990e3a 0x17ec1d8853719a6 0x12fc11986428dd3 0xf5438788d9108e)) (q (w 0x11ac23280c10586 0x14dc69f82f30dd2 0x2002060c5fb0762 0x2bc3e3866510ce) (w 0x29c06040af8892 0x2772060c6e90192 0x215440842c389da 0x1b22057c007015e))) (q (q (w 0x162c5d146c98582 0x1ba669f82f3102a 0x20763e382991095 0xda416c3a90b11) (w 0x16ec2a340378ba6 0x13842fb484b89da 0x2196065824890a7 0x56401b89870d45)) (q (w 0x138425b859d0ba6 0x16ec2f746a39096 0x1fec27980fc9167 0xb04053845316aa) (w 0x21d43eb40fd8902 0x1a8c3fc48b590b6 0xfb445a831b01fa 0x2d52351c20b000e)))) (q (q (w 0x29c22982791392 0xffc3fd8507116f 0x1a8c3e388671002 0x17da351c7f90582) (w 0x1c351885b0e6a 0x23400388b501fa 0x60a07ec449015e 0x1a8e0ac8769065e)) (q (w 0x1a24253810d042d 0x9e400987190a0a 0x1f1c0fa80a71492 0x17bc2d2884b0762) (w 0x39ac4f30b76 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544983389372342325),(3,8120885333),(9,4612235516961259929653),(11,17249067120),(12,51177306227249357905139280328783970310),(15,103366240837765),(17,8117540287059636330629),(19,604186074244249544311061151885),(25,54709354136824269641654364),(27,616563963369094323335022846086),(29,5111761501465224958596606862622853),(34,14295670953),(35,77077544414117043620905126),(61,13825663119),(63,15975249692140450775059),(65,27203708975712865108738092),(67,1612380483202375781),(68,113945723002602888676941831),(70,92914571714612),(73,1107989424464371881),(76,118209647952019),(87,1157563654041428053),(91,117110136283270),(96,2576175538829538314162385772273717),(107,8191327264457543311495),(108,117659959222405),(125,9076897063191639670932),(126,9297920190212895072341),(127,85837127744870790365298708),(130,1711436585125773363),(136,824258248953864343),(142,13909236878833202159669),(165,17531416839961858464342022),(166,12655038453846748413990),(167,77380587593330983257538729),(174,855784546259615879),(178,75264155684704446714396840),(195,1148550411634647206),(196,12101482989454908506180),(202,15237573608719084118071),(203,1153061709319880887),(207,1603336999258267693),(221,1288081173628903450),(223,11437233557518980341775),(225,126941269622481847775969294),(226,115465993148859566883962927),(227,77380144857966262831538351),(236,31133566511758590756855830),(239,12080291861),(254,9003096605238333579460),(255,15680218901995779104836),(262,1032478868728189097843257540661),(263,596757225156450583331026051222),(269,119309763797158),(271,103366241058964),(276,5192923313020897940780125247914052),(279,792729753027379335),(280,1040457420286369940),(288,105014636109975),(289,104465886920854),(293,1107989974220185750),(300,886453927976544622506294968343),(301,99517480599700),(302,1153060607593193620),(303,228710633381941),(304,126035017979635242799349786),(324,1148557009375191221),(335,17114325164),(339,140200551833772),(353,1121531562515169449),(355,11363748325148357730340),(357,487333532955966191557898434356806246760452),(358,1603338098971279396),(372,1026937276696404133),(382,5152348607220086763184871974420630),(393,119309293969577),(398,574473699433001609407595872390),(403,604181237950603220591672991878),(409,574473094970082798742581878982),(411,76775681952659249403863214),(415,13134644792563807584292),(416,104465886945415),(417,224306412503116),(424,8457987659622517219395348409237510),(428,77380661434359819338956990),(430,1112516666678870180),(431,8560262140434176327816),(445,140204712902710),(447,68629144009654251201440942259461283910),(449,222660030251014),(450,1139547611097399465),(451,15237582624165011775561),(462,1148557009711145141),(465,1657386790648406055),(473,980486596373007170792585642030),(477,93091014604860055328292869),(478,14647120165776485146642),(497,990910679573102740),(501,77380587570808037050065044),(504,1121530463137759401),(511,140204444623079),(518,999917878962077846),(521,135802303979668),(537,120954735788084),(538,12214525975),(545,9002970485203152363668),(548,16643711061),(558,16913244372),(560,1098995419684708530),(563,1860056473481699390),(572,17047478486),(574,140204444623077),(577,2089311044680134223620899460161575),(581,534852364178171346622323433608),(583,99515735441462),(587,108203546837467422882717769),(588,14093884491595489370191),(592,1049450876786745509),(596,1062977070777794724),(599,421971237652915203154949267573095069171716),(601,1031434827734524040),(603,1153058410180960425),(608,8855513643798457016494),(609,9335097462319832473769),(650,837765749301084295),(652,14093884496544566591535),(653,77078097870495644843958422),(674,15053047628335000698926),(675,1153058410180968631),(676,7464832944337904382840132078010414),(693,348491185633614271532824725550986867015700),(699,9408979023553902813374),(703,9335097462316812542088),(704,604184865318429938479321612437),(715,255046176864326375480163336233),(761,74357830281905344559308966),(762,990910679572062229),(763,140754200363224),(770,1153060606586691772),(771,1783487578738401321),(777,74357940935341591244529842),(784,77380439965325850861543593),(795,1153060608667254972),(797,9408812373322977894598),(799,8892235963271715520648),(800,93091309770781282659614765),(811,1153061708313116862),(812,1720444885033214014),(814,9408979025203169960124),(817,9039940542793661210792),(824,213856219611140),(825,3481897),(826,31133049957874784706674695),(827,218254266122244),(828,735374770530772821302925762601),(829,77380144848943670346776751),(830,222652312633348),(831,224851335888900),(832,846844682090599974905636642838),(833,126035128795207673676472340),(834,562996686424023090),(835,140750106255527),(836,3547445),(837,113944653082425120482689044),(838,70126110063690805182537894),(839,77380440032891391016607912),(840,128452426897000134244352014),(841,3547421),(842,28412044409440744648163350),(843,3547423),(844,1153061709118423223),(845,11342594185),(846,37783101318059662709833774),(847,139098153467956),(848,210015244501051),(849,574474002033404905337090605225),(850,631425893781212124466986320044),(851,3252519),(852,140204444647573),(853,3350823),(854,74357424264358147099312296),(855,118210252169382),(856,215426352397754669868924583958),(857,3547433),(858,6004321182253668927816248772853766),(859,124826092160020613624643610),(860,217707194990636),(861,222105241501740),(862,224854020571180),(863,945894395627069980082441085022),(864,32644723813301223768604745),(865,222657145061452),(866,14942268070955837972498),(868,37783101282031965672456265),(869,1139547611298848937),(872,71951727107388315742225064403753312294),(873,8412616116498780954676),(876,7220842386305539926255861466775588),(877,38388006967746292265443366),(878,218259904036963),(879,224307217989731),(880,1121499673590669445),(881,74357498236005667501957255),(883,124825059254940277282226198),(884,314470926191638321759169167433),(885,115461676862978686790393950),(886,140204713124072),(887,484618587878160562658016075672232953266244),(888,14093884496541143916583),(889,4685936913318104653886),(892,3481929),(893,3514697),(894,9445854496199206576240),(895,1878068121400131634),(896,217709342736460),(897,13208364209364596613161),(898,972895180478136453),(899,1040435979809554582),(900,77380587593325485431103688),(901,69521204589670400959856808),(902,1032535084037069089985832230932),(904,1878051627853185044),(905,3449173),(907,14020088513049064480837),(909,302088503152122026567689216022),(911,3449175),(913,122610379292876),(915,881506399244252696448139075604),(916,140754200109225),(917,13134568224770857803817),(918,126034243243405744561102889),(919,6247130727656345772875136406437892),(920,6247130727656345772875137815838726),(922,42540346781864933373146132759469269045),(923,3449189),(924,3481957),(927,3121511),(929,3449191),(930,3481959),(933,995412079304810661),(934,16712081609),(935,33853944789827131569438764),(937,33854018585810625662386222),(938,77682892794679635771465878),(939,12282159236),(941,38387896273771052065603622),(942,7464233777429770628539699872514124),(943,1697919189174059056),(944,3481969),(945,37783101282014371540017193),(946,9076694401208206639236),(947,8560329705973257527462),(948,8560329705973257527465),(949,948365436718558074480762478614),(952,11363757331797856657444),(953,527425932573040691430456008825),(957,7969957310228274937989),(958,12819292332),(959,77380587633871627382128813),(960,633901773896676373164203933900),(961,11437553349378890457141),(963,136905708339413),(964,4464382312605236477972),(967,77682892871240829436764310),(969,4612235524108555092024),(970,544968543952085012),(991,1116992775226073129),(998,1080963973643952151),(1026,8412530530516292370486),(1034,12618036868861838114889),(1035,1720444885033271358),(1036,1720444885033271351),(1037,1540282755446382614),(1038,6715186868708268744757),(1039,1720444882952806462),(1040,3416421),(1041,1607847196761096240),(1042,3383639),(1043,886458763679696972536913117206),(1044,3383607),(1045,3416445),(1046,77380144848956864352297136),(1047,14093884498193834369086),(1048,1153061708313116883),(1049,1148518522240204950),(1050,12483518613),(1051,945879886450947030959788580886),(1052,103670074928321627548999702),(1053,1540282755446104086),(1054,11437260579666835972118),(1055,11437373172956122243125),(1056,9445881522748330311893),(1057,31133234447846165530722324),(1058,9408839395470833500310),(1059,3383679),(1060,4686035996358398689333),(1061,1153058409173934249),(1062,1540278907021344823),(1063,73752444949314405024301189),(1064,7969952822025367494789),(1065,1153058409308422313),(1066,17249017980),(1067,1612349146651205702),(1068,16711884872),(1069,14563606600),(1070,3137657),(1071,25703686200),(1072,1148557009576755388),(1073,990910679573217461),(1074,1107986125593821331),(1075,572025877991956535),(1076,140204712886453),(1077,14563311688),(1078,14563328072),(1079,64987179143083960426365063),(1080,31133566520765789206003734),(1081,2548021),(1082,1153058408301666473),(1083,13134536690778379984932),(1084,3416405),(1085,73753182891143743537709225),(1086,11363739315200122454036),(1087,74357498236005668642955430),(1088,1040449725517078678),(1089,115465033918161135642271766),(1090,1153054008510218409),(1091,9335025395928628043977),(1092,9445881522748867313852),(1093,38388006967746293205008422),(1094,12483698857),(1095,977380083239551028),(1096,9335178535356911689821),(1097,38387896287284599861264464),(1098,1121530463204868279),(1099,9445872508951536042172),(1100,9445872510601272983731),(1101,1153060608666992819),(1102,139104663568468),(1103,3320765255823988736044),(1104,9076622340864785694855),(1105,1153058410180837559),(1106,968384434159108228),(1107,1107986125593690175),(1108,1153060609606779061),(1109,250093509127236798688449036308),(1110,544965795038658580),(1111,120960709206197),(1112,1148522370866495638),(1113,1153058410315186405),(1115,37783101313562110866260021),(1116,8486403092793753395252),(1117,1098981675453816980),(1118,105015844151461),(1119,3416373),(1120,2793781),(1121,210474592166826171374978236436),(1123,30528992889958886600376340),(1124,76775866316508948799381654),(1126,15643401971192929099812),(1127,3514709),(1129,1153060607593250925),(1130,3449209),(1131,544986138151632916),(1132,3383655),(1133,1607841698397339686),(1134,1720444882952871998),(1135,116010759012502),(1136,140204444647640),(1137,999917878961823879),(1138,1144045712428294318),(1139,1153060608667254963),(1140,2793593),(1141,1044934630963486856),(1142,115465033918152339079282710),(1143,77380661380311127124476073),(1144,968374537145335958),(1146,1085478022457639048),(1147,3121529),(1148,74357940935342691024781490),(1149,1121531563521933513),(1150,118756382793749),(1151,12618253041643951898694),(1152,75566866777478066511241399),(1153,8560320698775009566884),(1154,11363568181163262910484),(1156,9445881522749001547998),(1157,3320765255821304053764),(1158,9003042535651304448173),(1159,139100905971886),(1160,11363464596172743024676),(1161,30226466255621554296102916),(1162,940942028867029695485570416676),(1163,1121496924677243028),(1164,76473561146694288360972484),(1165,9335097462319832735908),(1166,11437260579666835972134),(1167,13134536697924198768681),(1168,3514711),(1169,15643410979491829702694),(1170,89464237146016167670128678),(1171,100617327853740),(1172,1711437685778645084),(1174,633898146676441616215547707565),(1175,140204578291884),(1176,12654718666383810674710),(1181,119998505593084561550655492),(1182,1098981675453816996),(1183,3547447),(1184,1040433780048076967),(1185,886458763938100011655152197670),(1186,4612100396326377119764),(1187,37783433354950489835978772),(1189,12685058222),(1190,54708505568571483967103049),(1191,12101519022650443767878),(1192,81372182396980),(1193,1098977826827509908),(1195,1720444882952634419),(1196,1153061708783009975),(1197,56829324605287432133439569433671221335),(1198,9224227824150620070042),(1199,9445881522749001547966),(1200,11437233557519181594646),(1201,9002984002601855197205),(1202,8560320698775009263749),(1203,4686035995259021262903),(1204,1121531010141839510),(1205,89464237146016167200342024),(1206,9076770979996205047831),(1207,1711436584052031539),(1208,15385147554160458530869),(1209,77380661380308926490812592),(1210,14020088513050473963612),(1211,999917878962200759),(1212,136904701550793),(1213,14020088513050473570349),(1214,1121531562716496053),(1216,38388006967749042118574128),(1218,9002984003701568995476),(1219,9076843046387410083975),(1220,17249017982),(1221,1603340847750209572),(1222,999917878961578119),(1223,563017029469773877),(1224,38386604875566957801652262),(1225,9445818464106941358256),(1226,136904768676053),(1227,945894393560854486646461612094),(1228,15237506057473788264470),(1229,1531292598621872148),(1230,77380587629359780008001717),(1231,1477242805084012552),(1232,14093884496544566927454),(1233,1531292598487629844),(1234,1477224663142137897),(1235,1616862093402554430),(1236,4686036011202409594935),(1237,3121509),(1238,972895730301067411),(1239,4686035991410395021332),(1240,9003038032051945513128),(1243,1144046262788087982),(1244,7748194943148349920961368431214636),(1245,1612345297018077222),(1246,8781695141208258961583),(1247,1121530463137751241),(1248,38388006967746293204910118),(1249,4686036011202409586741),(1250,69521167678161807717236870),(1254,9445872513900344090685),(1255,13245334269153726152766),(1256,9371765743541136334889),(1257,8412535051706494820393),(1258,14020088513050473963580),(1259,9076838540034976899143),(1260,9408960992659094560936),(1261,1107986125592780823),(1263,136904701681880),(1265,841876607301413200737071677508),(1266,1040435979809603759),(1267,7220817623877866079342033702862884),(1268,563016480049487932),(1269,572025880273715260),(1271,3088727),(1272,1697908742404227094),(1273,4464575988282216226838),(1274,572025880273657916),(1276,140200014921894),(1277,572025880273731646),(1278,3407993),(1279,9445872513900143747260),(1280,972894631594852533),(1281,41211057936378048911392574108870181030),(1283,77380661366797577248817318),(1285,77380661335254237378371750),(1286,1477242805083996168),(1287,124806717800596),(1288,118211795779765),(1289,77380661420849018577494191),(1290,1040432131183132807),(1291,1153058408301519029),(1292,255041945254959779763485720598),(1293,13208364209365737611302),(1294,5192928283521619084813092766679174),(1295,1711436586065502268),(1296,1031423832416747653),(1297,9445881521099733713007),(1298,1108016912255041711),(1299,1107986125795221654),(1300,1612349146651205670),(1301,1040435979809628310),(1302,70126220906302428157116551),(1303,348491185633614272747359012979740235178194),(1304,13577375657532561612848),(1305,1107986125593821247),(1306,1612345298226036774),(1307,13208332683068834390054),(1308,9445872497403912102053),(1309,140200014946454),(1310,1148553161084879025),(1311,7859218307238809895077),(1312,7969952817076222886035),(1313,1121500773102297223),(1314,38387564200851427920691238),(1315,16980091054),(1317,138551150149807),(1318,77380661402830222021550246),(1319,9076870068535266418886),(1320,73752444949314401467441285),(1321,572025877991956533),(1322,1720444884026613847),(1323,1135007169977704471),(1324,9261364533069014925476),(1326,1121500773102297238),(1327,1153058409375260853),(1328,544997684567154736),(1329,1098981675319574661),(1330,9003002017000365129797),(1331,886458763679633921591971536934),(1332,15385147566807594008612),(1334,126037453485803870320500804),(1335,1080994217999302821),(1336,1080994217999442085),(1337,77380587620358628872519861),(1338,140754200223957),(1339,31131979875570177766735876),(1340,9445881522749001416894),(1341,1107986125593870486),(1342,108203546837467422882455593),(1343,9261373529272213880982),(1344,13208364209366676987945),(1345,37480722248671019093557292),(1346,12544276913065118244884),(1348,4464364293807875080200),(1349,9408979020803647135934),(1350,5192923292768438699446070352977961),(1352,13208332681418425950249),(1353,77380587633871627382005948),(1354,9408812373322977894601),(1355,93693817303195486557224967),(1356,1148557009710989502),(1357,13208440776058035019846),(1359,968374535333232772),(1360,14020097521898996146236),(1361,208915598639163),(1362,9408965508355497582782),(1363,1720444884831576111),(1365,1148557009576886460),(1366,37480832969667857997201452),(1367,1040453574143418569),(1368,13208364209366475923529),(1369,25390246441303524251942918),(1370,9076798001594171465878),(1371,9408979023553701462238),(1372,1148550411030290613),(1373,93693817303195487094300710),(1375,1612345298024325127),(1376,1612345298225864751),(1377,4464598511229094789156),(1378,13208332681420103868489),(1379,139100503318676),(1380,77380661380308928101482672),(1381,1603340847884836932),(1382,139100503318692),(1383,9445881516150925017278),(1384,9076870067985376272585),(1386,114861087508179586625601596),(1387,108312969494662),(1388,76473450488747290592059524),(1389,10920724715757725982725),(1390,1040449725718405270),(1391,968378385771700374),(1392,3088713),(1393,1720480069539807326),(1394,14610325770565971460142),(1395,1720444884026376251),(1396,76171329628733088586154132),(1397,2941049),(1398,74357830281905344559374511),(1399,7969961829224622252167),(1400,12544348975607361216585),(1401,1148553161084747948),(1402,13208904684757167489125),(1403,1720506457818873950),(1404,886432171481282684980134993958),(1405,14094388902452215398462),(1406,132505782591689),(1407,604183655912936430039030988932),(1408,38386900045993434027507756),(1409,9445872508951535780027),(1410,73752518749803148616515732),(1412,2941239),(1413,13245041498890372005926),(1415,77078245480477032680317118),(1416,16174760113),(1417,1130537659036631188),(1418,122610379309262),(1419,124826092322162295106363415),(1420,5192923329948036491539579221205157),(1421,981902929958609095),(1422,11437373169657520111635),(1423,968391031363379333),(1424,8523395679932774949014),(1425,574473094970082794893887996036),(1426,8560262142083443769477),(1427,73752444949314404689027219),(1428,633902378359595187678180262094),(1430,8523395679932774531204),(1431,1720444885033402462),(1432,77380661420849022000152751),(1433,9445881522748665798861),(1434,77380587620352029118341288),(1435,1067478469435760772),(1436,93695551301644764265496583),(1437,1612345298024800335),(1438,9076653868811560542377),(1439,1148538315999994054),(1440,1076486768202145926),(1441,140754200461527),(1442,136905372795096),(1443,136905372664009),(1444,100616454529047),(1445,104465885880343),(1446,9187451443338951557268),(1448,9445872513900143747292),(1449,1914091971422060592),(1450,309519165702432884385586257940),(1451,15827720793143261036564),(1452,2924665),(1453,140203907670193),(1454,136904768659639),(1455,9076770962401871954055),(1456,139104933036248),(1457,9076798002144061571255),(1458,1148557009711120574),(1459,972895729294057607),(1460,110510717608068),(1461,1121531562515169481),(1462,1035950523265114246),(1463,4990042280206309504225034221305990),(1464,609136020532996765652469596294),(1465,14093884491596093440062),(1467,3375225),(1468,13208364209366677250121),(1469,9187577552925013500073),(1470,141299392217236),(1471,141300466098309),(1472,140204712902839),(1473,68916630846258663591673988),(1474,73752887527039391577047172),(1475,1148550411634647238),(1476,1720444882952609847),(1477,959370086871089300),(1478,108211478892378172974243878),(1479,73753367372096930460377261),(1480,1153058410180968679),(1481,1153058410181042407),(1482,9003074085041173471396),(1484,9076770979996407218326),(1485,4464566959640202780692),(1486,68916630976875698041798824),(1487,1153058410180960485),(1488,59152836562759460663617828604738912300),(1490,12101528030949210136584),(1491,1031445275377049801),(1492,136904567349449),(1494,31133566480230643780583444),(1496,1035925232349929606),(1497,69520245214845237038596230),(1498,32644723813297375276466196),(1499,1603340847884836900),(1500,4686022500404601274424),(1501,4686036011203483385912),(1503,3088695),(1504,9003002018649834406021),(1505,9002898420463094104198),(1506,66498779337639292866560134),(1507,9445881516150320775343),(1508,74357719601440902302261449),(1509,9408884439714182586569),(1510,1031427680908943508),(1511,9445881521099398504670),(1512,11363577188362517651506),(1513,206716306645045),(1514,4464503925739234983958),(1515,8523368657784919343254),(1516,27918278712),(1517,23958855736),(1518,70126147096801536703266948),(1519,70126220906298579530875015),(1520,968384432145875092),(1521,604186376475677435718452682900),(1522,8449581680390569533588),(1523,140204712960173),(1524,2924853),(1525,9076770979996205965462),(1526,16980582615),(1527,139104933036245),(1528,9002984002601856114836),(1529,9408879927867479834831),(1530,1121499673456427156),(1531,9076798002144061571207),(1532,999917878962151559),(1533,76473561187228334476247204),(1534,9076770979996205637767),(1535,633902378359608698477062373582),(1536,30829305680793252013326340),(1537,9482765981703913111733),(1538,1139528917520589001),(1539,4464391319804625461286),(1540,4464391319804625436694),(1541,11363757365882650009620),(1542,1130525566757953671),(1543,15385134050509878386741),(1544,11363464596172743024660),(1545,9445818463007429755049),(1546,1031445275242733749),(1547,206716306645033),(1549,125908377215123),(1550,1153061706366836926),(1551,11437553313642615029782),(1552,7969930299079227113605),(1553,1135039063399170237),(1554,9076798003793396162695),(1556,127008023060627),(1557,77380144848956864486310063),(1558,9150634525732254580777),(1559,65289927291497307614773383),(1560,139652943814862),(1561,633902378027517763353822347440),(1562,9076798003793396162710),(1563,8560329682331811217544),(1564,141299526451350),(1565,1148557009375502556),(1566,140204713124056),(1567,132504641413286),(1568,140754200477909),(1570,136905372786904),(1571,1139547611433148647),(1572,140200014823574),(1573,544992186539229222),(1574,4464575992129231691817),(1575,1040432131183288470),(1576,117110136520868),(1577,118760477474949),(1578,139652943691981),(1579,140754200207543),(1580,139102516601013),(1582,1139511323186798761),(1583,9408979013656820613174),(1584,62644818754065449564296782821318008902),(1586,12147925126),(1587,1144046262788145329),(1589,572025880273731639),(1590,1040435979809603750),(1592,9408911461862038323398),(1593,14429642884),(1595,38386715538020300621275180),(1596,604186074354943536044875022504),(1599,37783396483986388941447241),(1600,1842018980395655174),(1601,77380587633871626241040558),(1602,4237560836368527116421913098799508570543112198),(1603,1098977826827509893),(1604,3456751633175545934907302571680848547242196996),(1607,125906229543045),(1608,139104933036181),(1610,107599010140683813456879657),(1611,1121513419298078901),(1612,4464364293807875063816),(1613,37783396483985288825602084),(1614,959382182841196677),(1615,127005875388591),(1616,1098994319703179412),(1617,1148557009375518910),(1618,12101555048698482335814),(1619,140754200223925),(1620,1153061705090981983),(1623,140204444647625),(1624,140204444549301),(1625,13909097255698673467400),(1627,125906632220841),(1628,1121506819946389668),(1630,13909115278344526905380),(1631,1153060607592603709),(1632,13171430182774224076873),(1633,140754200363221),(1634,9408979023553701068989),(1635,140204713033911),(1636,633902075796053850299794063534),(1637,77380624248104708375707822),(1639,140200014921878),(1640,13134545706772720951337),(1641,12618036865013211799574),(1642,13134590742770001485897),(1643,15385147574503101579341),(1644,59485042142216731330278984096908746756),(1645,8412674663849934520452),(1646,572025880273674295),(1647,74357719601440899416244374),(1648,9408965512754617630909),(1649,8412679160296561352741),(1650,13909417055807471452239),(1651,6896266878942124277306173086023684),(1652,136905774579814),(1653,206716306628649),(1654,113945317246276567453450262),(1655,999917878961954963),(1656,77380587606845629893542076),(1657,93091014604860055328464916),(1658,1044931881915957381),(1659,1108003718585311410),(1660,118211661512887),(1662,77078245480485829779841196),(1663,15906472077),(1665,990909029500354708),(1666,120960574890117),(1669,972894630655205555),(1672,1108003718115508390),(1673,93695551328666912121331753),(1674,9076901588234025877654),(1675,4464440859400056676388),(1677,314467903544836201234215338025),(1678,9445881521099197178046),(1679,12617996332616565317651),(1680,1148557009174192318),(1681,972895731307405448),(1682,108312298430598),(1683,8412674664949647474820),(1684,113945944395045975534002214),(1685,74357129233564150579642518),(1686,1108020211259728038),(1687,161082346160172),(1688,1711436585126027349),(1689,135802303979684),(1690,1035941177416278183),(1691,1711437685778645052),(1692,8539926918379562255679575762018345),(1693,108211478923908318638039113),(1694,124826276857168574034665513),(1695,38387896287281850478157897),(1696,93091014622876103306788905),(1697,810742502202318997),(1698,11364045560524539576340),(1699,4464472393944773623816),(1701,13208332683068834127879),(1702,143617668984422448746939432964),(1704,1711436585125765173),(1705,14610393325660497461292),(1706,14093884498193834369118),(1707,4686036011202409644088),(1708,30829748429675369062522886),(1709,13909408048608216727629),(1710,9408965508355497377975),(1712,1612356293946564646),(1713,115465624213973144219402278),(1714,1612345298024652847),(1715,972894627567829125),(1716,14647097629632178044934),(1717,17249050750),(1719,1657386791655301168),(1720,11363446580124294914068),(1721,1842001388075270148),(1724,108202919603131817482592293),(1725,99515802632324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f439a85fb1001 0x1ca43ec47358fee 0x2bc39a808c916b 0x1fda39ac0fd0892) (w 0x3043fc484b9096 0x16ec25b87fb0f8e 0x3f442587350fee 0x30604680af0892)) (q (w 0x22d439ac4ed0bed 0x13b43fb48b590b6 0x17bc2e68800918b 0x231646287f70b76) (w 0x2bc00388b50182 0x2be3ff80fd0892 0x854673801d07a9 0x1afa060c8bf10f2))) (q (q (w 0x46a07ec8d9108e 0x164c10b411b9a5e 0x22d61ea88c1118e 0x23060a482fb0d61) (w 0x7c4292877d0571 0x2bc33584489197 0x1bf62dc86fc815f 0x1fe2374c5370dd1)) (q (w 0x23ce2dc88d1896e 0x1f0a483c7290fad 0x1f0e42d88a30e52 0x1bba37ec6fd0f8d) (w 0x1c742fc88791042 0xb041d88cd30e36 0x17e4377471b8902 0x83643c8821041a)))) (q (q (q (w 0x28dc42b853b19b1 0x120438d820d0e82 0x2a417983b10582 0x253c2b488568ddf) (w 0x2ed410686f70e82 0x1f1a106c2c10902 0x5ac37785699096 0x174c3e346ef8b72)) (q (w 0x1bbc10685689097 0x23cc17986fd0762 0x23400385b90f86 0x31c38d420d815e) (w 0x1fc1a845698b72 0x1bcc392871d0896 0xa6442688430cea 0x2341d880a7018e))) (q (q (w 0x2bc106890705e6 0x16e405784b70ff2 0x241c2b488c486a3 0x16e4106835111a2) (w 0xb2a057c0af011a 0x1b1c164820d91b2 0x120433c82151156 0xd4612781f5022a)) (q (w 0xfd2257c113095d 0xd5448945699262 0x3041e983d50006 0x1b5417c846510f2) (w 0x230411c86b10ad2 0x7d41d88351018e 0x1ea40ef824f0286 0x2642001c20b015e))))) (q (q (q (q (w 0xc17987a90286 0xe0fa80af0762 0x30608a82c11185 0xd463fc8b9f0fed) (w 0x7d42dc83b10182 0x2bc05387a9049e 0x173c3fc40c18006 0x16e42f0885b0be2)) (q (w 0x17b2001c0030182 0x3062e784df0852 0x1f2a2b4c1151759 0x19d62f78b910ba6) (w 0x200a377c05b1419 0x1bba379c4d909ca 0xb041ea87150df2 0x13643eb87f70ff6))) (q (q (w 0x1ea43fc80c109a6 0x16e41d88675014e 0x77a060c0af0006 0x212c5b041df8416) (w 0x86a33ac5e110b6 0x12fc4cb813b051a 0x1c8449087450f3a 0x14dc23783b107e6)) (q (w 0x15a43fb84e50ff6 0x174c3d48b610bde 0x77c33a82f30f8e 0x2bc2dc83b10182) (w 0x1acc10640038006 0x45424a873d0e66 0xa7a060c1f50902 0x83632a81df97ce)))) (q (q (q (w 0x1caa10dc57b1479 0x218428284471982 0x194a2b4c2c11112 0x15ee523829f0ab2) (w 0x10dc328857517fd 0x1974430845b0692 0x15d630485b91112 0x19d62f0885b16c1)) (q (w 0x15ac16485050181 0x201c2408115118e 0x274421485f709d6 0x33a43d887df0fa6) (w 0x19d42d185cd0ba6 0x15ae10585b90762 0x15a44e9883f18bd 0x182434c820b0762))) (q (q (w 0x1c64146893f0f52 0x134c21b83d30caa 0x21842ba845b088e 0x16e41d883cb0cba) (w 0x45445a45698c12 0x16e41a8465d8582 0x19742bd87ac86a3 0x15a4136828706a2)) (q (w 0x18242dc85ef0762 0x16e42ba85ee86a3 0x1d1438187c68ad3 0xfcc06f87210486) (w 0x29e429a81cd08c6 0xec4523829f0ca6 0xbcc5b082870c12 0x1ea41e584b10ad2)))))) (q (q (q (q (q (w 0x29c2b5880106a2 0x31c3584351815e 0x274417981f50286 0x174c67487b10fa6) (w 0x29c2b583510b9a 0xc10580af0762 0x194c1ca8a788007 0x68c66543518c12)) (q (w 0x13c4297818b031a 0x223c1b585f709d6 0x2fd431a86330f6a 0x1eda0d1c5b90bc2) (w 0x174c0d1856b850a 0x26c33a85a30b52 0x34f43de45758006 0x17dc1e984f10e1e))) (q (q (w 0x1ecc3dd87b5111e 0x178459a87b90f42 0x18d422385d30b9e 0x26722bdc5a30b72) (w 0x13ac2fb465d8852 0x3944ce46ef8852 0x15ec37787b50dfb 0x197459a457b8762)) (q (w 0x68c2bd87c10fbe 0x19d42e985a90b46 0xc05785750ad6 0x87c58c8bf48347) (w 0x9762dc87b704ba 0x1eec114c2c10451 0x1eaa2bac4d90de6 0x8a440289910286)))) (q (q (q (w 0xbcc3db8bf503e6 0x18541d8825d0aea 0x226212ec5b90bde 0x16e410f8bf5093e) (w 0x17bc12e87b7093f 0x127c403425d8b72 0xec412e87c10452 0x8a62b585b90bde)) (q (w 0x8a412ec4130f6d 0x165c3dd42298ad6 0x2cd43dc86d30f42 0x1bf43db449f8636) (w 0x16e431a8447093e 0x15ac64885cf0b46 0xc05781a30452 0x68e10f87b6815f))) (q (q (w 0xffc35281a901ca 0x16e4444856909a6 0xf2c37685cd16c2 0x19ac00180af0ad6) (w 0x2be2c988c68007 0x8a612286870d59 0x1cc224fc1cd0485 0x32fc39345699ae2)) (q (w 0x7342b045758432 0x17be292829e8af7 0x19760f98a3312ad 0x4ca33ac2870271) (w 0x17bc4444133834a 0x15342c346a59946 0xe00184488da7 0x191429f853d0db1))))) (q (q (q (q (w 0x23aa36cc6a10c8e 0x4c425546ed80ce 0xe9c2c446ef85b6 0x2c4416986f38696) (w 0x1ea237ec4a50c16 0x17045fd471584aa 0x19c06e820e8e33 0x31b2107c1590306)) (q (w 0x22340c1471b840e 0x2c0c2d586fc8e4f 0x1bf628e85c113fe 0x132a3cec5591a41) (w 0x25040bf47ab8ab2 0x32dc09384c3111a 0x31c11c44c3890a 0x7260e485608f5b))) (q (q (w 0x1ec646c88471ac5 0x3fe081806f01fd 0x291c143829f0f39 0x1bf627386fc8207) (w 0x1fda3cecc5d0ef9 0x1ef63fd87d70dfa 0x291a346c1510d19 0x2c423e1c5830a9e)) (q (w 0x94460847d39606 0x6444a087aa9007 0xb4c48c47ab8baa 0x1b4e1d386d2900b) (w 0x18dc425c5250321 0x18d42d5860d15da 0x223e2ee8cde909b 0x2e5244cc54d1791)))) (q (q (q (w 0x15844af48b589a2 0x208e4118bb69183 0x231631885ab18f1 0x842460c3511181) (w 0xdbc67f48d1821e 0x23ae2ed8ad086df 0x323a479c41b12ed 0x106c69149138402)) (q (w 0x1bbe2e486ee9233 0x2262495c5dd15d9 0x16f4347489989b6 0x24c62ec8cfc8d1f) (w 0x346a499c5df1a55 0x27403f4935849e 0xc9e2e5832680ff 0x19e249bc4531289))) (q (q (w 0x138c3514679849e 0x232e33688ca8d47 0x299a261c4d70985 0x29c5aa4939828e) (w 0x1bae2d786ea928b 0x12ba165c1150595 0x93c68944af849e 0x165e16085969293)) (q (w 0xb2a4aac27912e1 0x173c62342cb849e 0x25c616083d492bf 0x242a4bbc1a90c65) (w 0x1d024bfc39f00b2 0x183442547118e22 0xb2a425c6350c6e 0x18c24c1c8d90ce6))))))) (q (q (q (q (q (q (w 0x2c2425e499186ce 0xc7c4bf8320932f 0x26ce549888892ff 0x28624dac1eb0a5d) (w 0x64c35c49c78286 0x16942d982469393 0x22d40d28c789397 0x81c3d549d1890a)) (q (w 0x5641538c6d0b66 0x22fc41085748f57 0x22fc3864575822a 0x115c22c834a8e1b) (w 0x2776151835093a7 0x21024f0c10310c1 0x1dfe2e186090efe 0x20024f6c15f0321))) (q (q (w 0x44c35a49f78cbe 0x5643c782fc8d6b 0xdc025876885fb 0x6a409c403789c2) (w 0x16223c7c17f19ea 0xf82502c1f11196 0x9d435d4a0986d2 0x33543804a1984de)) (q (w 0x28ce1fa893b076e 0xa3426785b318d9 0x220c40f82ed0a6a 0x209442383f507f2) (w 0x2bdc4ad4a3d8bba 0x2b8c2d585af0bf2 0x256e2fc8825108e 0x57c524c0bb1479)))) (q (q (q (w 0xb7616e834a94b7 0x220c49d837d15c9 0x70440f4a6787f2 0x299e533888307ea) (w 0x29ae08a810f1911 0xbf627082fd0a8d 0x299e412884714cd 0x20fa535c1f514d5)) (q (w 0xd1c23b4a79851a 0xedc1fa4a87868a 0x14446a94a8f88ca 0x181c1cf85730ae2) (w 0x31449d439f8e02 0xee468f45118cee 0xa5c09e891c9527 0x275e4eb83f2953b))) (q (q (w 0xc3c2678399009d 0x207c4eb86468733 0x16cc146846f103f 0x275e2ee82490486) (w 0x2aa605680b3001d 0x2af602881e302ed 0x78c568c05b02ed 0x275c0ac87a90276)) (q (w 0x3a2569c825108e 0x2aa4569886b157a 0x4ec0ac81630f52 0x1de435987fb13ae) (w 0x179c3b68847104a 0xedc49d839e957b 0x213c3eb4ad387ea 0x12643d48ad310d6))))) (q (q (q (q (w 0x28f41fa8159075e 0x3c23786a10022 0x2ec06780cb1552 0x20944238761157a) (w 0x1fec2f3876d0eea 0x170c00187fd1002 0x209442389d68933 0x56440085e30eda)) (q (w 0x11bc51e8b76909f 0x1c540ac884f0176 0x1edc24c87fd1002 0x3260648a968933) (w 0x179c3bc893f0f05 0x1edc3fe88010f8e 0x9443e3484f8932 0x213c3db87fd13af))) (q (q (w 0x262c6a044998932 0x1fdc282884f822a 0x29924c5cb510c62 0x15d43968a978136) (w 0x45424a4abd8b86 0x2b4e282851d0fee 0x17d639685f50431 0xae22a2c6bd0a89)) (q (w 0x1bac26e857d0482 0x18d4426863712b6 0x83a2bec5dd108e 0x1c1a426c4dd03e2) (w 0x18cc292895b8efa 0xa6c2a24ae38dd6 0x2b8c05d88ed1106 0x115c22c834b06e6)))) (q (q (q (w 0x12c413682750afa 0x1a8441285670b86 0x1c1a2bec84708de 0xab41438a4714b6) (w 0x4453387bc9107 0x32c41d800f1a82 0x220c57180bb019e 0x11bc42687a90afa)) (q (w 0x170c25883ed0cda 0x20943bc86890ace 0x15f62f3876d108e 0x220e04e80a30cf9) (w 0x15f452dc7830f8d 0x1ff42f38779127e 0x7c410787c68afb 0x15f438a825109ba))) (q (q (w 0x12641f687fd1002 0x173c5b0420f8f6e 0x83e1078a67884e 0x22d2441c8831431) (w 0x83c3f048b58b82 0x7d46a04ae38006 0x3e445f8cf295cb 0x1efc41f86950daa)) (q (w 0x1a5606381f50416 0x15de2ec82a30aed 0x57652382ad02b9 0x291c31782b30cf5) (w 0x27762ec89dc8f7f 0x2bb62d385a91739 0xeea347c68f0bed 0x115c3c043bb8146)))))) (q (q (q (q (q (w 0x2e041518a8706b2 0x2bde30485c30bb2 0x2c0e10c81f91565 0x170c22b83c107c1) (w 0x27c64f88bd2960f 0xb2a584c1430dcd 0x19cc3a28cf30146 0x7d436a86d7117e)) (q (w 0x40c35242cb849e 0x2aac2f782b88ce7 0x1a9615d8aca8bdf 0x115c3178c3308ed) (w 0x38c31f4b0d8cae 0x2f041f28b370272 0x2c3461d884107c2 0x291c66285530b4e))) (q (q (w 0x7c42f782ad050e 0x4545614b0d8b86 0x111441a83e49633 0x20d62e1860b0782) (w 0x274628e84d113a1 0x2cae2d385b50489 0x476128811d17a5 0x281627a83a71409)) (q (w 0x1e3a584c0c71611 0x13744a085830a3a 0x2c2417987a29283 0x2d3e41280c707f2) (w 0x27c25a5c2a31695 0x2a5c39549f1818e 0x17a4116810a952f 0x75434b876d00ee)))) (q (q (q (w 0xfe409d8725104a 0x1de06382f310e2 0x1db449f88250d01 0x17a2085c5e90ef2) (w 0x2cd41a8422d99da 0x62c0c682aa8d03 0xa1c14f8cc48e4b 0x2d5612787a8966b)) (q (w 0x1acc3448adb19e5 0x4540608bb70e7a 0x27fa060c14303ea 0x15c33b4b758b56) (w 0x2a740cc82910d72 0x24740ba8b1d0192 0x19e449a82cb0182 0x15e08a81f50286))) (q (q (w 0x7d406089cd1a81 0x33d433a86328597 0xe1233ac78f02fe 0x182c16e4385884e) (w 0x265a0a7cb51029e 0x19e635882390b22 0x1a3a211c42310e9 0x2459b468f884e)) (q (w 0x16bc53786328d63 0x2c643fc478f843e 0x1edc3fe87a90fee 0x265e4ee87c6926b) (w 0xd2c0ef8c1d0f7d 0x2ccc61d8aab08ae 0x262a4e6c51d0b86 0x1a242e18abd0b5a))))) (q (q (q (q (w 0x262e3b788210ef2 0xfa4537c2bb0e55 0x18d431b85ad0a0a 0x15d404d898b04da) (w 0x262e2e1876f1042 0x7d410888730f05 0x1ff43e382990d2a 0x33ca34ac46f022a)) (q (w 0x20ec083821101f2 0x168c2d782490176 0xa343be85250c66 0x5e409d81d70572) (w 0x1acc08a805b12d6 0x20943bc86890d2e 0x177444c41078eda 0x1414569893508fe))) (q (q (w 0x1ff43db87150f52 0x16141468afa88ff 0x183444c8b110452 0x168c2d585af0bf2) (w 0x1f5c1d3847f0c66 0x1c5434a846f020e 0x1edc3d487f70ffa 0x1db4423876f1042)) (q (w 0x1edc3fe87150bd2 0xbcc02d8d46820f 0x16141cd83a70fae 0x115c22c834b0aaa) (w 0x1f1c05d8a7a88ff 0xbcc2378b4f07f2 0x17a43b688250fae 0x239c46285a309ce)))) (q (q (q (w 0x1edc38a851d16a2 0x11fc4e887f9050e 0x27445238b110ff2 0x14743d485c304fe) (w 0x1fe223fc7b70e2a 0xe6c268805b174a 0x192429a85850b06 0x1ddc42386fb08de)) (q (w 0xae42f4828d0eda 0x1ef44ff87d30bf2 0x1ff43d4871508fe 0x147424485670f6e) (w 0x18361ca858488ff 0x19262568d4307d1 0x9fc5238b110cf5 0x115c340834a8cf7))) (q (q (w 0x2ccc14288690512 0x1a560a18a368d03 0x11bc06382990215 0x185405a89510217) (w 0x16bc23047bd8416 0x21ce2e1828513fe 0x195c435846300ed 0xa7c58687f90f8e)) (q (w 0xfb433985770aa6 0x7c43fb85c30006 0xa6408e40778316 0xc4c54ec7c70aef) (w 0x5443be824c8627 0x1e0c1fa87c70176 0x1cf4399893f104a 0x25043fc84810926)))))))) (q (q (q (q (q (q (q (w 0x148c15d834b0aaa 0x169c2da83af0a0a 0xf941f583e3106a 0x1edc0f887f70626) (w 0x11e40c7818b0b86 0x1dc400846f07da 0xfae523884a8627 0x2aa40598139045d)) (q (w 0xfac0c581f10626 0xc4e02287fd0b86 0x22140ea838f0f7d 0x62c0f881510efa) (w 0x1dc4008a9d0aaa 0x1edc22c84570696 0xfe44ed8a3680ef 0x11e6179882511b2))) (q (q (w 0x24841a183b71029 0x28d405f87470cfe 0x37c124813b10e2 0xb1415f805307ce) (w 0xbcc18f83230576 0x2de2029c4790dea 0xe6c2c28535139e 0x2282029c46f00a6)) (q (w 0x1f5c0298aa901b6 0x16b42d785f9140a 0x213431987f90b46 0xfb42bb87c71196) (w 0x2004442828d06e6 0x291c0f885c30bde 0x115c1a587f700ee 0x53a029c7b708b2)))) (q (q (q (w 0x30ac523407793a6 0x141449a447983e2 0x278442088690e2a 0x1ff42e186150866) (w 0x169c5b245559002 0x215c04d853507d2 0x1db434488d90426 0x9440fa8bd30ef2)) (q (w 0x13e4179868d0f8e 0x21a43fe87f70fae 0x9b414f89e10ff2 0x170c4308a4703ca) (w 0x17be21288868aef 0x15542bb83590b4e 0x1dfc1a38369053e 0x18543c084331082))) (q (q (w 0x200430485c307da 0x96e05a825a868f 0x155655589b50571 0x25fa2bbc0450f6d) (w 0x2c7404d853914ca 0x50c06488030e06 0x1de4344893f03ea 0x1ddc37d876d11b2)) (q (w 0x34ea346c2f30bd2 0x2e040cb84630a6a 0x27843fc868d0f8e 0x20942e1886104da) (w 0x65e2f4876d11b2 0x1f5c16b886b160d 0xf042168003032e 0x210438a85290696))))) (q (q (q (q (w 0x200430a89d30866 0x24fc3d641978f52 0x94c0fa8bd30ef2 0xa1423044338286) (w 0x16a42e184330f6e 0x1ea41a885d50ff2 0x1fec0cb89dd0f8e 0xfa20cbc80103be)) (q (w 0xf042e18b0701ca 0x2aa407383e48867 0x1274251822f030a 0xd2c0f283c10866) (w 0x21044308529148e 0x65c40085c313a6 0x195c1cb81d48867 0x1a3652382b30aba))) (q (q (w 0xbcc4f88ca91331 0x9ac07a8c1b0fae 0x4ec34682b9111a 0xd2430480c70472) (w 0xd442ea87f90b52 0x1db40fa825103be 0x1f1c5e98779127e 0x133a37ac80113ba)) (q (w 0xc3e2ad8161061e 0x16122adc5a317dd 0x1a2416545658aca 0x67c55642cb8e92) (w 0x33446a08ac3057e 0x1b4215fc481022a 0x1aea368c6b30286 0x19cc3fc42918522)))) (q (q (q (w 0x2b141d946738b86 0x2de451b8815037a 0x7dc00d8ab30cee 0x350410c8595010a) (w 0xd5c2828aab04da 0x4546a58cd1092a 0x1a2431e80030902 0x20943b788210ef2)) (q (w 0x2162f2876d11b2 0x1c543d486730fee 0x1a043db43b38b86 0x150415f43b38766) (w 0x20545bc8595076e 0xd0c6b982be8ce7 0x19cc1ab82c508ca 0x1fe449a8c4d1a96))) (q (q (w 0x274c4008ae306e6 0x18543d487d71316 0x82c1d985670bc2 0x1dbc41087790d12) (w 0x179c3b688d9104a 0x1ef215fc7f70e2a 0xecc40087a904a6 0x1f1a339c2bf0f6e)) (q (w 0x1edc339868198b2 0x94c08542bf857e 0x19ce6828d268217 0x31c41c876b11d9) (w 0x1c5404247038532 0x19ec08340858ff2 0x274c49a83a70a0a 0x170c105898b0afa)))))) (q (q (q (q (q (w 0x178c3d482bf0bc2 0x41e1d988010fee 0x200408387bd0f6d 0x1a043db41078766) (w 0x41c15fc71504a6 0x35e45db41078f52 0x15f626d86d28767 0x21cc23f89cd1001)) (q (w 0xeca083c1070bc2 0x1dbc4108a310a6e 0x1dd43b0876d11b2 0x1c5454b85748767) (w 0xf8223fc8210b86 0x16343744575884a 0x1094685467b9a7e 0xb5c2ba468188c2))) (q (q (w 0x1b4e0b18c6c8aeb 0x1eda116c1430459 0x1ea41428103010a 0x20040cb85c30fee) (w 0x27943fc4085820e 0x1f1c580877d1342 0x163c0fa81f70a16 0x3504427835703e6)) (q (w 0xd5e41081b10e5a 0x16b428082d70c91 0x141431888c50b56 0x17842e184b11462) (w 0x163e10787f903c6 0x1fdc3ba87610c7a 0x1a243b6884706ae 0x1c542f2876f0ef2)))) (q (q (q (w 0xa1c52382850f6e 0x41c3fd826d010a 0x51433f46498f52 0x35c40b8809d0146) (w 0xd4c1a18a83021e 0x14dc5188a550ae2 0x211c3bc86890d66 0x17943ba87610eda)) (q (w 0x5163fc81e30147 0x19244e98373041e 0x1db4344884706ae 0x1c542f287790ede) (w 0xa1c1428a470f6e 0x41c3fd87a90c2a 0x216042863d04da 0x17543e38a7906a1))) (q (q (w 0x4545db87f913ba 0x20840cb85050fee 0x17943bc876f127e 0x274c44481070f52) (w 0x170c40086090c6a 0x96c3db4357810a 0x41c297818b0352 0x182431a888906d6)) (q (w 0xd5c0cb80850b86 0x265a0cbc801020e 0x18d44e9819704a6 0x1ea42e188010c12) (w 0x11843db4197810a 0x14142d685af08fe 0x1ea42e186370c6a 0x1fdc2f2876f010a))))) (q (q (q (q (w 0xd5e10787f884b7 0x7dc0fc801b14ee 0x350439682190a16 0x1dbc4108689109e) (w 0x1de435989250416 0x279a0fcc1150bca 0x14dc240813f14aa 0x24940fc826f06ae)) (q (w 0x20843bc86b30c7a 0x17943b688470ede 0x78c08a820b06e6 0x2d43c7846086af) (w 0x274c1ab87b70b86 0x1ea43fb825b08b2 0x65c04281070ff6 0x18dc295858e84b7))) (q (q (w 0x21408387fb0f52 0x83a042c1970c7a 0xdcc0a281970c7a 0x1dd43b0808513a6) (w 0x1ea430a820b0bca 0x12240cb81070ff6 0x41e2378702810b 0x1edc30a80b5091e)) (q (w 0xafc0cb825b010a 0x2fc28840858f52 0x19b404241459276 0x3504581872c832f) (w 0xbe442b425b822a 0x121428042bf8a72 0x141408684ad0952 0x26942b981790576)))) (q (q (q (w 0xd5e18d81e300b6 0x30fa23fc2d71a05 0x2b4007451182a2 0x14e63ab80e88a57) (w 0x304a2b9c2ef1465 0x13bc19e458f8cda 0x18d616b842500ce 0x15fa324c5b11009)) (q (w 0x19b4442457f89de 0x240a33fc2850f3a 0x19242f746e989de 0x2c1c19c83890696) (w 0x170c21280670c6a 0x11641d545ef85ae 0x163c2c1838d029e 0x53e28e81f10cda))) (q (q (w 0x163e393829d0e35 0x1eec3dc86950f69 0x28fa324c7a10f66 0x2d46288c0312a6) (w 0x19ea381c2010b86 0x35ac3eb871b88de 0x65c3fc87fb010a 0x1cb60598bdc8e4f)) (q (w 0x94c3db87030f8d 0x95c12d47038e2a 0x316424187b715ce 0x28a452a850b0a12) (w 0x14dc1d98a9b15ea 0x1fec18d80031ad6 0x211c3bc86890ede 0x17943b688d91a96))))))) (q (q (q (q (q (q (w 0x65c39380850e06 0x268212bc7f70f52 0x15c42358b3b0b16 0x1db442388d90146) (w 0x14dc2f287750ec2 0x122430a80a383c6 0x96e60a87b71ad6 0x35ac34080a30f6d)) (q (w 0x96c31585c30c2a 0x1c0c12b848905ae 0x1fec04287a90e4e 0xc4a051c7f9032e) (w 0x1142f0866d00a6 0xacc297888880a7 0x182422c867503d6 0x4ec6b58801068e))) (q (q (w 0x1db446c8a37092e 0x170c27c87d70bc6 0x1fec3fb80a30bc2 0xa341a08aa8832f) (w 0x11bc3e38b730a72 0x17841a382578f06 0x14c3fd80450f6e 0x1db44238779127e)) (q (w 0x96c12b8d6a84b7 0x1de43b6893f108e 0x14c3fd80450f6e 0xac451c817c84af) (w 0xd043be82af055a 0x1f1c29c8aa902ae 0x341412b85e504a2 0x109403380450f6e)))) (q (q (q (w 0x4ec346855484af 0x7d411b8239051a 0x279a12dc9dd0f8e 0xbec0dc814b022e) (w 0x28a452a8b730d42 0x14dc23787831536 0x20843bc893f0902 0x1db442388d90ede)) (q (w 0x277421a825a8297 0x1de449f814b1002 0x1fec3fb816b0bca 0xab459e425b86e6) (w 0xc4e2da85a7148e 0x14bc1b781a9005d 0xf9c2d683130c66 0x33c065800f05b2))) (q (q (w 0x109403385c301d2 0x13c1c783348627 0x2aa406d81570606 0x9443e3831307be) (w 0x1143db85c304b6 0x274c22c842500ce 0x1aec17d867c84b7 0xa6c1fd819300fe)) (q (w 0x5340c887490526 0x4ec0a88a29148a 0x16d41d7824504d6 0x4416c83e70b4e) (w 0x33c06582b1001e 0x1edc22180e90176 0x14dc2128067008a 0xac41a0407f88de))))) (q (q (q (q (w 0x9443e3807f1552 0x18ac312814b0bca 0x274c1b9825b1ad6 0x14c3fd819704ae) (w 0x170c3fb80450f6e 0x2aaa03fc0a302d6 0x170c400807708f2 0x1de4fb851d09d2)) (q (w 0x35ac03b86f50865 0x52e27785ee80ef 0x65e051807700fd 0x8ce4cc8233097d) (w 0x1fea0a7c4e9029d 0x52c3eb814f0e36 0x1fe0cb807f0146 0x15da0a5c8d90465))) (q (q (w 0x1fe3fc80a300fe 0x1fc2f0820b0931 0x1ac2051c0850cda 0x218c5e283e9084a) (w 0x11842d785b50c72 0x28c3db80b5050a 0x6ec44140a38b86 0xd432e8cf301f2)) (q (w 0x24940fc81790276 0x1e0c3e385dd03c6 0x24fc08a807f08de 0x1de434486970d66) (w 0x1c542f2876d108e 0x21433687fb0f52 0x24fc0638c1e806b 0x7cc12985e50ef2)))) (q (q (q (w 0x1edc05a8461091e 0x1854051862b006a 0x2143d487f70b86 0xd60428d6b0cc2) (w 0xd643e3828d0239 0xd1c2ea845715ee 0x17841f688011ad6 0x1143db805300fe)) (q (w 0xa744ae40a3806a 0x28c31e849881f3 0x1fc2f08053008a 0x15cc1fc4035806a) (w 0x1fc330820e80a7 0x2f8c31c4085810a 0x118410f85af0b6a 0x3a051c2850b86))) (q (q (w 0x4b40988191061e 0x104c10f82050406 0x28c4e9848508c2 0xa1401a807f0b86) (w 0x21604280b5010a 0x1edc107863d00ed 0x21401a807f0986 0x19dc1a68700806b)) (q (w 0x1fe165869480ef 0x3502042c66b0ff9 0x1ff2051ccf31106 0x53e01a80851986) (w 0x1fe43fb855b00fd 0x13fc27e86690f52 0x1f7a03fc5c3029e 0x1f6c3ec87a300ae)))))) (q (q (q (q (q (w 0x13fc2138c3d00fe 0x1d144914057829e 0x22e432487c10286 0x30f402b87bb0f42) (w 0x19a42e184271146 0x15e0a784ff09fa 0x170c21388a30f8d 0x2d543db407f8cd2)) (q (w 0x13fc27e807f00ae 0xd43fe4057829e 0x21402b868f00ff 0x237436c4057806a) (w 0x15c533807e810b 0x1fe1c9856080af 0x6420a7c0d31101 0x184449584c9125a))) (q (q (w 0x2d6c68e85ab0c1e 0x65e15186670a96 0x6ee66785a111c1 0xb044558595118d) (w 0x34d412141f9822a 0x8ce0328d66841f 0x191a12bc8f70bc9 0x90c499828d08c6)) (q (w 0xa4e2a68a4e84b7 0x2512165c59f0815 0xebc20a42fb8582 0xc4e48283d2861f) (w 0x2c421a0c4df0991 0x35321a3c2b904d6 0x11343804359827a 0x3bc130438f8cee)))) (q (q (q (w 0xf8c39683e081df 0xece283856e84c3 0xf7e14b81470eb5 0xc40888670f9d) (w 0x10ce14386368827 0x166469644438a4a 0x1fc4001889c88c3 0x120e1608aca88f3)) (q (w 0x123e17685351405 0x125e24289ed099d 0x176c20585b1099d 0x130e1c4834a8933) (w 0x13fe0f18b530ee9 0x29fa165c5990595 0x10f423d45098b46 0x31c221ec40d0822))) (q (q (w 0x62285c5570616 0x1f200cc50f0a0e 0x34e43cc4539872e 0x355429b89810f2e) (w 0x61a2aac5070902 0x23420c3cb87009a 0x2c5c1fa455b84ee 0x1a7435c84310dba)) (q (w 0x26845c4853d0382 0x20942fd8b2f102e 0x8da1fac50f108e 0x1aec0fd819507de) (w 0x1b0c28c882f0dba 0x11ac2178c770e02 0x1de449f85fb07ea 0xd6c2f3876d108e))))) (q (q (q (q (w 0x16d4205435b8a1e 0x23542f243ef8b52 0x1e2c5ed8ad487eb 0xe941ab43f587ea) (w 0x80415a8bf486af 0xac4521442f942e 0x10be50b842f18ca 0x3ee06f80e501f5)) (q (w 0x333a218c2790ec5 0x81c588457381be 0x13ce2798b448b2b 0x17f62ff85fd0d39) (w 0x2052308c66f1145 0x30da312c3b708ca 0xd43f0462b89c2 0x32dc27c46378006))) (q (q (w 0x5f40c081f1111a 0x1976239834a8c93 0x1394459466988ea 0x1a3628e88b48ceb) (w 0x188a0c4c3550311 0x104234ac3e3088e 0x177c06988f316da 0x1a5234ec41b077e)) (q (w 0xc7a248c2bb0922 0xb9a178cb3b05e2 0x29c2b4431f97e2 0x182432f89fe8ad3) (w 0x1ac60508d688d2b 0x28436cc3b507a5 0x20bc5a489988deb 0xf4a381c8470a6e)))) (q (q (q (w 0x217459743d393d2 0x1c9e20d840a8e37 0x1b32396c2511079 0x1b360fa86c71306) (w 0xfd628382c107e9 0x164422388d30925 0x158a3adc3d90e8f 0x1d8e26684c9039a)) (q (w 0xf8220cc4191699 0x37c205476b8b96 0x16bc123477f882a 0x1e0e2e682a30d32) (w 0x25ec13b8117058d 0x9ec0e2889e858f 0x71622a844d04e6 0x133c26481590a05))) (q (q (w 0xfde2c683f68a07 0x1b062c6858b0d81 0x27e23c7c0b307cd 0x1e761008a3b0092) (w 0x24a467281c513a9 0x1dbc41585070bf6 0x1dd43b0876d108e 0x1e86360861a838b)) (q (w 0x25323d1c0b51715 0x1d0c0e147ad88a6 0xc0419941c38976 0x12845a6430189be) (w 0x12862df821f17e2 0x22fc415896f1a81 0x208443b83d08f67 0xc7c64b43d190f2))))))))) (q (q (q (q (q (q (q (q (w 0x227a18fc4270b7a 0x9cc13d844d08aa 0x1ed6185829288ab 0x62c0d081a91991) (w 0x1eee0a189608f73 0x19d23dec2d717b9 0x147c25246758cde 0x1ef63de8be48f7f)) (q (w 0x19e23e0c3610759 0x106233cc14305e6 0x249c53d4419877e 0x10dc1c882dc8f9f) (w 0x176c1df8b2d0822 0xe4c1ca840c8fb3 0x204606a8a9e8fb7 0xf0e1e185cb164d))) (q (q (w 0x25f2167c34f059d 0xb643c7434f8842 0x33440a188da8f1f 0xb1436648358902) (w 0x1b360fa8d41106a 0x20d6014808f001d 0x117a416c5271059 0xc0241cc3450692)) (q (w 0xd043b18345071a 0xd064d38a808603 0xfc21a8c1df06a1 0x1d0c4a143f18842) (w 0x4ec3814763927e 0x72415c4703897e 0x165415c41c98ca6 0x19bc27285ec8b2b)))) (q (q (q (w 0x1e7c3b187988bdb 0x16ec5cf47638c86 0x7a452387d2907b 0x103c21f85b68fa7) (w 0x16da047c08b011e 0xf9c21c87d9012a 0x171c1df808f07ca 0x1ed2047c4850bb6)) (q (w 0x2c04740958bb6 0x2cfc6128316811f 0x1ed62e382e68873 0x2d8a393c3bf0e4d) (w 0x212e20f87d98bbe 0xc52426c667179d 0x117a0c3cb87030e 0x20c431d484f86c2))) (q (q (w 0x21761c683891063 0xf923d5c1a10f55 0xf4a3dac3e30f6a 0x2afc59c43d391d2) (w 0x19b452386fc90c7 0x1f4e33687d290e3 0x21ce31c82b50c61 0x8321a8c5d706a1)) (q (w 0xd42106c6610bae 0x8fc20a43518cc2 0xbb425c423f8b6a 0x13540e684cc8973) (w 0x158c2ed8305090a 0x17c19a455f8abe 0xcd41b48990910f 0x2da2444c59f0806))))) (q (q (q (q (w 0x7ec35b488d80ca 0x1ade1a28c5483f7 0x154423a85d7156d 0x2562688094913b) (w 0x2f5a450c5d715e5 0x35412448b38622 0x294245ac5df0412 0x2cc01148b98166)) (q (w 0xf8469284448047 0x231e3078b28918b 0x2cca465c667159d 0x74448448d18cbe) (w 0x197c30486551906 0x20ac56a48d38b86 0x7442b148db9042 0x196c2d782448ac7))) (q (q (w 0x218c00c48dd8bb2 0x236430f86230b16 0x27449f86891056 0x1e543bc876f0eda) (w 0x9e412881f50bca 0x9e01383708033 0xfe41f9859104b1 0x2c3a12cc8d9104a)) (q (w 0x22aa1f9c3150722 0xc2437148e98b22 0xf2447c43098bba 0x129c0d5893c8793) (w 0x74412648ed825a 0x23de2ee815f137a 0x28aa131c2631175 0x17240488263012e)))) (q (q (q (w 0x22ec0458a2a8123 0x2442db826704d2 0x172410084850bba 0x57c47681908123) (w 0x25e04885c9090a 0x25c100808b0491 0x6ac11342638bba 0x99e2e4812d094e)) (q (w 0x98c1338a250321 0x177404880970996 0x2882048c201090a 0x172409886ef0b02) (w 0x13340b1800e812f 0x12142ee80970eca 0x3a04bc0910402 0x12ac01585810612))) (q (q (w 0x804242812d04ce 0x2e3a131c0910b92 0x1efc1a548bb8b92 0x9a42db83c105ba) (w 0x131c18a804b049a 0x22ec0c885c90402 0x177404b84851256 0x259400742698a9a)) (q (w 0x131e098800e862b 0x22ee0b187bf862a 0x12140488269099a 0x132a134c5dd012e) (w 0x25c04884851176 0xf7425548bb8bba 0xa9c2db812d04ce 0x23dc12689b70c9a)))))) (q (q (q (q (q (w 0x1efc0b187670096 0x2442e48201090a 0x25e45d85dd012e 0x9a418486ef001d) (w 0x24424288bb012e 0xc5456b8a10812f 0x99e24280970122 0x9a62ee83110dc5)) (q (w 0xd2c140854d0a61 0x2b5c16f8227094e 0x1724242800f0056 0xac26384aa8057) (w 0x57c13181910c26 0x8042ee84cd0992 0x9a413380910b92 0x14c2015c485012e))) (q (q (w 0x16dc0af85f30c4e 0xd2c30983c50322 0x129c2c082df044e 0x98c00781310956) (w 0x2442e482010bba 0xc14242826904ce 0xae04b802b0616 0x172409882df0959)) (q (w 0x244c43287648123 0x177401584c50402 0x25e51284968057 0x2432113c4590c71) (w 0x98e2e4877d1296 0x98a133c0cf1429 0x133c10086d3144a 0xac24285dd02c6)))) (q (q (q (w 0x28ac51382628503 0xa0c04b43098bba 0x3c531827d1296 0x8c414083090116) (w 0xac2e482010bba 0x1e9400187a68057 0x1a1405389368117 0x8c610388bc812f)) (q (w 0xcf2119c4250465 0x10ca140c2d10752 0x1d2c34643098a5a 0x8ea0fec51d03fa) (w 0x8ee14c85e5177e 0x62449483531949 0x1ddc37d876f1056 0x70459743158bc6))) (q (q (w 0x73c29c4353902e 0x10ce2dc847887bb 0x277223cc5b90d95 0x17441a744978cc2) (w 0x13162e08804869f 0x15d2060c24f0181 0x134414944c78b8e 0x13262dd85ec8527)) (q (w 0x21722a6c6650f05 0x170c113457588ea 0x98e1508262844f 0x27422c0c66d0df9) (w 0x19b41f545ed8b82 0x17ce60a867287d7 0x65a309c5cb0d01 0x11d441841978bb2))))) (q (q (q (q (w 0x25e13c80968c9b 0x1b3218fc0b5063d 0xb041e84673849e 0x9862e3826087a3) (w 0x2222281c5dd0a05 0x93c53546818b5a 0xc062e783008d1b 0x24421abc16b06ad)) (q (w 0x1a2413b8d37033a 0x6763b7882b0ef2 0x25d2365c0030fc5 0x2aec0b846cd8bf6) (w 0xc43387fe8da7 0x1bbe068800e8dc7 0x176c24284d510fd 0x1d2e058821e8dfb))) (q (q (w 0x19b428e8a5913fd 0xd43f247678b82 0xddc59747838006 0x6742f3437786f2) (w 0x70425f419d84a2 0xb3c19043798372 0x16445ab42cf8646 0x2be05788c28f4b)) (q (w 0x1db449f88d9104d 0x50c2f487bf8ef2 0x1f9620f8b208fc7 0x20160658209199d) (w 0x209e2e784df11f5 0x21f2418c0df11c1 0x217612889111106 0x336a432c6671591)))) (q (q (q (w 0x25e44ef831f0b6a 0x22e40108ca0863f 0x2c4a43fc5cb016a 0x167c65048898b36) (w 0x22ee10088f09173 0x333a41bc299106d 0x5642c748319062 0x22f615d833e8b1f)) (q (w 0x12ee29d813f0975 0x1942356ca250d59 0x16ec5bd48ed8b36 0x1e844d5848291e3) (w 0xd0c28b8d308907 0x24bc48045178ea2 0x27bc66947518322 0x33e442547a18bc6))) (q (q (w 0x23de1518a4c9097 0xc3a28bc6bd0a2d 0x21e44a7897105da 0xc3e3bb86fb0ede) (w 0x21960f884dd10c9 0x2fd2463c349118d 0x2c4247cc2050156 0xa142e287d31362)) (q (w 0xd8c26148fb83e2 0x2406277887b0672 0x4f449f86b30da5 0x240e0538c0a8da7) (w 0x1c5a482c94b0f6d 0x183c32a435586aa 0xd436547178baa 0x227c28c874e8d97))))))) (q (q (q (q (q (q (w 0x205e40b86430702 0x22ca486c8b3001d 0x804628491181a2 0x248e15189d89243) (w 0x3ee2e985bf01f5 0x249e3eb874d0ff5 0xa14335899d14e5 0x35ec5c2492d96c2)) (q (w 0x24de23988c6926b 0x160a0b2c59d02c9 0x1e5219bc589066e 0x24e4348458984f2) (w 0xa5c0df8543028e 0x9c42ff87928a87 0x186453783e28bff 0x221c0074619888e))) (q (q (w 0x221e20f8c29060a 0x24e62eb84731869 0x64414f892f04d5 0x21a4538821e84d7) (w 0x12ca10fc2851556 0x82400744b380ce 0x2b74119870b15de 0x24be20f80d3077e)) (q (w 0x10602680410669 0x34da114c5950451 0xdac299459584ae 0x95e12b89289277) (w 0x20b2494c2790b29 0xabc5d9493d83de 0x250e1008b829283 0xa8458885270ac9)))) (q (q (q (w 0x149e1a2829d0efa 0x27922b2c27907a5 0x59a4a2c94b055a 0x4ac3a549539852) (w 0x19c08881848e97 0x1612088c1f109ea 0x8cc4a1495d95fa 0x250e00387e1016a)) (q (w 0x1f8443580b517c9 0x98c12580070b4e 0x1c3f049439286 0x1164a1804512c3) (w 0x3a376c4f50dd9 0xbac020494392a6 0x35c21e86b7074e 0x1e8c3768943060e))) (q (q (w 0x1f3c131894b0e96 0x177c56f88bb144e 0x80402287e910da 0x24ec512895c808b) (w 0xad4159894b0782 0x17cc5768c9d190e 0x1c3f085cb0f46 0x4443f4800f1226)) (q (w 0x11406980cf0196 0x1f5c3fd863d0402 0x2d6c5d840458f6e 0x1fa206bc2b9110a) (w 0x37c0698ae912c2 0x25642d6843f01b6 0x252c0498553143a 0x28ec3ce89f901ae))))) (q (q (q (q (w 0x176415180171572 0x1143fd82011002 0x136c29340458f6e 0x35e15183a9105a) (w 0x149406b8c5919e1 0x298c2c082b9026a 0x19fc1428acd11f6 0x804022866d0b8a)) (q (w 0x1163eb87fb0f6e 0xa4016842507cd 0x37c1244111826e 0xb64012816707ce) (w 0x4440d780730012 0x1df406b82a109b6 0x16b42d1829d1622 0xa8443886f30b5e))) (q (q (w 0x182c14e8b1101ae 0x19b43be85250c66 0x11ec1d3860c804b 0x35c0128cf080e7) (w 0x1df4292829d1622 0x53c38540258cda 0x1f5c31b87e9083e 0x82c012859f0b42)) (q (w 0x963fd87d7008a 0x13d419b80670b1d 0x1df45888525004a 0xa743fd866d0fae) (w 0x961508a470542 0x1fa206bc7830fd9 0x32c4a041118c6e 0xfac21d80f5001a)))) (q (q (q (w 0x2c442cc85a301f2 0x9444282b90452 0x44207cc7fb0cda 0xae40f7870701a6) (w 0x1fec01280f90cda 0x75403d824c81f3 0x153c0af857d0b66 0x1ee26d85dd1256)) (q (w 0x19b407c81e90571 0x1ea07cc0250ff6 0x2eda03dc1e90cda 0x22a09bc7eb19c6) (w 0xd43658ac3022a 0x17943b78821026e 0x1e22045c71501ae 0x3c03280e90136))) (q (q (w 0x18b42db81f30412 0x121c38a826d0c4e 0x4de20f85df01a6 0x1cc123843711cd) (w 0x34c0ae813700e7 0x22c2ef884b19f2 0x291c03d81e90cda 0x212c069807280f7)) (q (w 0x4442ef81e90cda 0x943eb807b0a0a 0x1143fd80f9148e 0x16942d986ac80e7) (w 0x14742f68c790b06 0x1f5c03984e70b82 0x9433680450416 0x3e452381e9050e)))))) (q (q (q (q (q (w 0x3e452385110ff6 0xbf2012c7fb0fae 0x263c3f44073806e 0x2d7403dc4210fc2) (w 0x277c01587b709a6 0x215433288010bf6 0xb7c1a5402b907a 0x3e600187e88117)) (q (w 0x18aa015c02b0f8d 0xe4c1978c670f56 0x173c3b484cb0d46 0x158a09bc15909c2) (w 0x4dc1c988750c96 0x167423087690996 0x56427085cf104e 0x100432585f6826f))) (q (q (w 0x313c1c980370ac6 0x168423087690996 0x56427085cf0b3a 0x1da42008072806f) (w 0x192c12280738b66 0x22540ac85cf0eaa 0x90a0aec4e10a8e 0x5642e7824500e6)) (q (w 0x163a039c4e1112a 0x16cc62780e181c2 0x5740e889b70ed2 0xdc03984e1112a) (w 0x38444a4073826e 0x223c09b84e1006e 0xde270815900e6 0x1f1a039c665096d)))) (q (q (q (w 0x26c30c4037806e 0x4544108a690e1a 0x155c185864c81c3 0x5760b289be826f) (w 0x57e1df852b15fd 0x57c62980b30831 0x25e42de802b1166 0x23320afc3bf084e)) (q (w 0x59608a872b0e72 0x74608a88bf0be9 0x7460e884470f65 0x57a0eac8111219) (w 0xc020afc7c701a6 0x7a626f841d060a 0x754007816311bd 0x8044a286e083ab))) (q (q (w 0x7e42c880ae849b 0x99c1268934815f 0x24520fcc2010b7e 0x93628388211056) (w 0x1ea428382c102c9 0x1c7447f42678fee 0x9e4146824d12d2 0xbb41d8846f1092)) (q (w 0x20040f483010fd2 0x137c41389230b3a 0x45413387d710b2 0x7e43db87a90796) (w 0x2fb43f442678fee 0x99c142c7ff0006 0x91c05d805284cf 0x16d42378659051a))))) (q (q (q (q (w 0x164c10b809b07ce 0xcfc24a82bb058a 0x1e443c586890e6e 0x934550871d0f2e) (w 0x141c332880104f2 0x109c3f480570ffe 0x4542e7815f18ae 0x1fdc0fc87b70f52)) (q (w 0x1f844bc87d70b7a 0xdc3e387fb04ce 0x17ec03d402b8056 0x2e4c40087ff0b7a) (w 0x3114337819712be 0xde3e3802b09b2 0xdc3db866f14bd 0xae01584d90f8e))) (q (q (w 0x1ce436787a5123d 0x9e405388cd0432 0x2ba01bc453022a 0x14ca029c2c1022a) (w 0x2fa419f407b8356 0x1eda057c11519e6 0x1e1c3f0415f96fe 0x7e627085cf032f)) (q (w 0x7e410cc6e30055 0x4a133c7e91002 0x1fec28384530d82 0x214c3db87f710b6) (w 0xffc3328cb10b76 0x1fa41d8826700e6 0x13842f084790ffe 0x25b440c401383f2)))) (q (q (q (w 0xa6436a8797047a 0x1f5c16088b680e7 0x1fdc3fd81e90a0e 0x1edc3ff8c450cca) (w 0x17dc4ef859d0b72 0x4c21083f1069e 0x4e27081f90796 0x16441eb809b16f9)) (q (w 0x1cac249810d0f6e 0x1e2c38987370936 0x141c33288010d9a 0x277c3fb8c450ff6) (w 0x329c0b287b683d3 0x1fec160850703d2 0x5743fb87a90fae 0x31144ef802b0456))) (q (q (w 0x181a0aec4530026 0x25ac49280550d62 0x1a242ad877106b2 0x284054873d0d66) (w 0x7d428380af0936 0x57202ac1150582 0x1b8c40040a18842 0x57601583ff015f)) (q (w 0x1b2202acb5500a9 0xec40ae87fb08a6 0x178442d80a10fd2 0x20f433280ae82bb) (w 0x1fa4015815d0fee 0x8643f440af8142 0x28633288010142 0x137c3db80550fad)))))))) (q (q (q (q (q (q (q (w 0x2842f885f70b7e 0x277c62287f70ff6 0xac2e787a9015e 0x2d5421840558026) (w 0x106406c40a18f52 0x2d443f8b7f01d2 0x310405087b7063e 0x1fec3f087f7084e)) (q (w 0x1540cb84d909a6 0x4c015822b0b9e 0x2fb407c87e08027 0x173c00987ff17de) (w 0xae0cf8ba08027 0x28a02ac6ef1659 0x24fc34486d30192 0x2cb2050c11503ea))) (q (q (w 0x28202ac055019a 0x124412640a196aa 0x28e415850711b6 0x1eda057c9871459) (w 0x16d45c240f997ea 0x11d4484415d95fe 0x115436641658aae 0x230a0cbc5fb13aa)) (q (w 0x27820cfc11911d2 0x187209bc13713a6 0x65a0f4c2770c82 0x17ec29b82bf07be) (w 0x18a45a38c22832f 0xd742538d3305a6 0x21d42dd84f7024e 0x20720fccb6b0b4a)))) (q (q (q (w 0x2ea43f487b711e2 0x7e433587ff0fc2 0x1a9419e41f990ea 0x224c3cb839b1042) (w 0x86628385fb1aaa 0x6040eb813b1381 0x99e03384f71972 0x75c46c80870305)) (q (w 0x4345db88230e66 0x14dc283806704ce 0x4c3fc88550fee 0x7e4493887509ee) (w 0xc7400487bc810f 0x2d342d3888d12fa 0xb5c27584290026 0x266c3ff41f99836))) (q (q (w 0xb6418e42678006 0x170c46283e4853b 0x1eda15fc60b08ae 0x46445542c58d1e) (w 0xe4c48441198592 0xb7e2eb84750c76 0x220217ec28d0e59 0xbfc61743018176)) (q (w 0x9661798258863f 0x98621282d704c1 0x71e2a981c70ca5 0x24cc206804d1389) (w 0x1eda197c0d30fb2 0x11cc21c433794ba 0x8143db43598692 0x14fc5538570840b))))) (q (q (q (q (w 0xea6336844286bb 0x1f841ebc8f30f8d 0x2b721efc2530fd2 0x6fc34843eb81a2) (w 0x4ae09587b687e3 0x1eda08fc11f0f6d 0x8943db42218442 0x92e12587b6844b)) (q (w 0x1eda111c2230f6d 0xa0c3db427d84fa 0x2d605a87b68507 0x1eda05cc20b0171) (w 0x2c43db40ab8156 0xffe2df87b68163 0x1eda200c5c50f6d 0x17243db44198b96))) (q (q (w 0x49609287b6883b 0xa2a100c2010f6d 0x80c3db428b8416 0x49e09387b68407) (w 0x1eda096c12d0f6d 0x82c09c41318262 0x87610e87b68273 0x1eda218c9170f6d)) (q (w 0x7c3db44399476 0x110e50087b6803f 0x1eda22aca110f6d 0x243c3db447993c6) (w 0x124e51087b68923 0x292a24aca0f0f6d 0x29b43db44b78416 0x136656f87b689a7)))) (q (q (q (w 0x1eda26fcac70f6d 0x21443db44e19482 0x149e43487b68a23 0x1eda1cec39d0f6d) (w 0xa243db452b9486 0x14ce60a87b68513 0x1eda2a3cbcd0f6d 0x22a43db454f9786)) (q (w 0x26604c87b68afb 0x1eda2c7cca70f6d 0x2c7c3db45b98ee6 0x171664e87b68b7f) (w 0x1eda2e4c8af0f6d 0x25343db4327864e 0x2de05b87b68b97 0x1eda2e7ccb10f6d))) (q (q (w 0x244c3db45ed9a4e 0xce01987b68be3 0x1eda049c0930f6d 0x1e8c3db45f38c42) (w 0x17de57687b68beb 0x1eda2bfc57f0f6d 0x19243db46078c26 0xd3e1a787b68c17)) (q (w 0x1eda306c76b0f6d 0x82c09944a18942 0xf0e1e187b68267 0x1eda131c2630f6d) (w 0x82c01340918122 0x184e45d87b6804f 0x1eda30cc8890f6d 0x1eb43db46219172)))))) (q (q (q (q (q (w 0x18a649087b68c4f 0x1eda217c42f0f6d 0x23ec3db462b8e96 0x190647c87b68c5b) (w 0x1eda259c4b30f6d 0x87c3db40fb81f6 0x192649687b6843f 0x9820aec15d0f6d)) (q (w 0x104c409420b8416 0x7d45e842618fe2 0x192e0f18c988827 0x1cb22b2c4530ac9) (w 0xa5435d464d8532 0x22b233fc67d051e 0x12a2347c0a90226 0xc8c2ce813b091e))) (q (q (w 0xaec08685050ae2 0x29841d2835702ee 0x78c02d8a0d0c96 0x1acc18d85670bc2) (w 0x1d843bb86fb0ef2 0x123e0b585eb0eea 0x2a021e9c45307a5 0x3da254c1431616)) (q (w 0x3084443443b8876 0x90432d4691860a 0x2f2c2ab84e30932 0x102c2d885ad081a) (w 0x2a52120c3050bb6 0x12b224cc3bf082e 0xf8c2d880b30266 0x1a0c3b7413387c2)))) (q (q (q (w 0x17ec4dc43e38bca 0x1a0e42f8b728aaf 0x236411a85931521 0x8d63bc876d127e) (w 0x1a8e32882b10cb5 0xa0c1b7809100e9 0xb6c0d1802f092a 0x1942048c13100ca)) (q (w 0xdbe2eb860f08e6 0x9dc0b881991a6d 0x8e2087c255021e 0x1ffa24ac1f504a2) (w 0xfbc11240038006 0x16a411242cb8596 0x9e450f43ef8b32 0x8d60a182348ca3))) (q (q (w 0xc4e45f88790625 0x5060a080c30471 0xb4c28f84e70949 0x10e63ab843885a7) (w 0xbea252c2530c95 0x1d146b042fb8902 0x120a28fc6d70ec6 0x3ec21744838a0e)) (q (w 0x50c28f894881f7 0x6f40e08c068a3f 0x221411446a584a2 0x1ab605e867e8453) (w 0x4bc25681ad005d 0x6b6498877a825f 0x1dea0a6c14d07f5 0x2aa400783bf084a))))) (q (q (q (q (w 0x223421283350606 0x532360c2d71836 0xd4405881308de 0x91405d813b1072) (w 0x1fec3be87e90466 0x16b42d381ad0d82 0x13ac1df83af0b6a 0xbb419e84d509ce)) (q (w 0x4bc23f83910726 0xcd41818aa9001e 0x16c460d888d084a 0x3a2097c5c705ae) (w 0x4bc18c804b016a 0xcd419e84d5077e 0x306c446842505ae 0x10941ed80e8829b))) (q (q (w 0x13541df83190096 0x109416b8335067a 0x6b660d812f111a 0x1e5410981050fa1) (w 0x91613c87d0820b 0x20340a18a570929 0x91413c87f30f5e 0x24fc04d8249020a)) (q (w 0x1dbc41587790d12 0x16d42d387150bca 0x141429487fd077e 0x5340d6847f004e) (w 0xd2c18c80410096 0xcd427584d5025e 0xb5c2e38635067a 0xefc1e085b1084a)))) (q (q (q (w 0x1ff2013cc1b111a 0x213c105804189d6 0x14c2025c3c1004e 0x21ec0918afd06c6) (w 0x16c416b85c70dd2 0x12e02580270782 0x41601383c1109d 0x84c39885930975)) (q (w 0x1a2446c812f9ae2 0x179413c87790eda 0x1c543d487f90ff6 0x1354018814d8ffe) (w 0x82c007809b09ce 0x306c0828d0508fe 0x171c480404b8096 0xf042d8842505ae))) (q (q (w 0x4160138c1b111a 0x16c419c84c50985 0xd8c0998226835b 0x16b42e3834b13a6) (w 0x14dc40041338782 0x1dd43b085710cc2 0x1e9c3f785e503c6 0x1ff401a871501ae)) (q (w 0x13fc2f2420b877e 0x35c3d387ef0a6e 0x20043fe80350e2a 0xefc2d3820b1212) (w 0x17940f1875e8417 0xd438a87a70fde 0xe341c5820a848b 0x13ac27384d50266))))))) (q (q (q (q (q (w 0x109416b804b035a 0xf04013839b111a 0x213a025c1051836 0x7e43fe87e9006a) (w 0x4140258533016a 0x9e1e083bf004e 0x15c455585370fe9 0x141409781e304da)) (q (w 0x35c12287a70fde 0xd841d68839006a 0x23643bc86890736 0x17943ba87610eda) (w 0x274c0a6404b8e2a 0xc402583350606 0x12e02f809b084a 0x213a06bc4d517bd))) (q (q (w 0x103419a89d3086e 0x10940688307063e 0x1f02025c04b00be 0x13bc2f786351072) (w 0x35c5f284430096 0x1e3c60d800f00be 0x9c26385c7084a 0xe241d6404b85ae)) (q (w 0x35e01384c706c2 0x17c06b80410671 0x1e3c60d800f0096 0xb5c01385c7084a) (w 0x35c020833c81af 0x306c007805f0096 0x10942e3878f05ae 0x2da419e4041804e)))) (q (q (q (w 0x1ff43a680408097 0xce40268c3e81af 0x109402f804109ce 0x9e41f1410585ae) (w 0x115c08287150ffe 0x111c5f2809b0696 0x12c1d384c706c2 0x306c2e3878f09ce)) (q (w 0x9c22180d70082 0x1e3c00782d7084a 0x171c60d8425004e 0x183c169834a804f) (w 0x8142db40418b56 0x35e3338b308097 0x2e52082c81109b1 0x1084197412f8b8e))) (q (q (w 0xd741d18d608267 0x1db442388d90a6e 0xd0a0d6c7750ec2 0x35820fcc46908e2) (w 0x2c6a0d9caa70366 0x1cb2105c32d06e2 0xae201cc91d0072 0x2b6431942458e4a)) (q (w 0x4940d142d393fe 0xc0e086876685af 0x11e2196c5290695 0x21e416084d30e8e) (w 0xa3c41f43939042 0x211c378891c851f 0xdfa1cdc2971052 0x20941bb854108d6))))) (w 0x674148437f908e 0x22c01d4291852e 0x22e33d885a8077 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8322211925),(2,544983389372342325),(3,8120885333),(9,2040039),(11,17249067120),(12,309521583996816493258520043560),(15,103363288014900),(17,990910679572619397),(18,9372085500763611988040),(19,15369674953),(21,59152836562759460663617828604940337198),(25,44734867556757390949580852),(26,139102516093015),(27,37782658488103406519361577),(28,93696215411453565665189895),(29,41875550220003123672669302643074596997),(32,77078282364968427681595593),(34,824225259779063860),(35,77077544414117043620905126),(37,75566940623001156504936500),(41,30528513220555479965835284),(42,1040453574210543748),(43,9335079439123485098071),(57,69124845788433208184215360066812264486),(59,7563570437069540999172),(61,1135037413527748797),(63,1080995317645107374),(65,27203708975712865108738092),(66,945893789097958189031244677156),(67,75263602219324141915332680),(68,113945723002602888676941831),(69,65588911727582439558332503),(70,92914571714612),(71,69823915677937673894011027),(72,1031434825519636532),(73,1107989424464273460),(74,1085494519158989007),(75,68725181448245),(76,118207835955252),(80,130872418534203769382936617),(81,1032507282617245916113484423228),(85,10000425012),(87,609136625549358438073316745351),(88,10000310324),(90,14295408692),(91,117107988676660),(92,954845044417790005),(96,3984960646211910934569),(100,93694961005834405560000519),(107,9408965512754818957487),(108,117659959222405),(112,69290390808163368288309086914617974825),(119,15385134030717192724530),(124,1121499673254854708),(125,16711606324),(126,124828343059151210662387806),(127,10478165007917723795476),(129,140204712976573),(130,968378385771298868),(131,69824827293751),(133,572023678968455209),(135,7708048548278898709970294445252646),(136,16980295801),(140,250093509754426097194573660165),(141,30225285519868054475153412),(142,544983387828838453),(143,95119098552372),(146,92919806599220),(147,125905424130100),(149,95118829854772),(150,125905692565556),(151,8707908164913421000868),(152,125905155432500),(153,9187514498681872507048),(155,633902378470266639972440924373),(156,1026915284114505781),(160,11437233557518980292615),(162,14648255077280830267396),(165,124825649622825273462874167),(166,623994323835267481467443380230),(167,1040449725517078711),(174,4949472509238775189826153401581620),(175,141300465705012),(178,77380661434359820211380431),(195,77077913371533560258347208),(196,1477231810236194886),(202,15237573608719084118071),(203,7708202052843770061123076466860087),(206,4686036011199792324653),(207,250089580118323051143631110149),(209,103365100077108),(214,13909417050858997809199),(217,115465624213971494951591983),(221,1148554808674148502),(223,11437233557518980341775),(225,272377942098479825194458595342),(226,1697926886896574565),(227,633902378359595188228338614447),(228,5192928283521803777459651633201340),(232,8458299659199629886458742620725289),(234,69823436044559212631703684),(236,31133566511758590756855830),(239,140204712960191),(244,940927521757234823741596647469),(252,224308895670348),(253,124826092160020613624684570),(254,626471413245770012429454573768),(255,15680218901995779104836),(256,12282388532),(257,12550823988),(258,12013690932),(261,4787225613019065034864830428250252),(262,9408979025751919280343),(263,69520835587228885514117270),(268,38551993375929953031647752060763152478),(269,1148553161084838065),(270,103914923008052),(271,77078356151944172696404020),(272,1098981675118133300),(273,1098981675118002228),(274,1098976176620339252),(275,9335178530960543686844),(276,77380329338914499066298551),(278,36574064790940300272279574),(279,792729753027379335),(280,860288146155643045),(281,117111478468741),(282,113945058843244046418632745),(285,4686017961067154817046),(287,74357129229051205103542439),(288,77077544396112542662516937),(289,104465886920854),(290,9445876983410950799533),(293,1107989974219931700),(294,15385147569556372815908),(299,4686036011203349413944),(300,1022627332297918447693813170216),(301,945851479941213921694813511790),(302,135802303709236),(303,228710633381941),(304,9372062999811999072341),(305,125906900672564),(307,186922815889428),(308,8560329705974398378119),(309,9408686252190030200986),(318,12685107252),(320,72846340893926240267346056),(321,12684992564),(322,16711123029),(324,1148557009375191092),(325,1135011022429847605),(327,11437373171306854801461),(328,122106193817088746974535733),(329,9076883578784258318534),(334,4706088545755149238312969694134405),(335,17114325164),(339,140200551833772),(351,76472749431401102286930054),(353,1121531562515169449),(354,1153058408100069428),(355,940927521757194316084163289133),(357,67103352950434544265363508),(358,1603338098971279396),(359,812186592452325402544458235908),(361,5192923331761572853442764531343492),(363,846769648611401780),(366,1031444175731146949),(367,77380661434343326463181007),(372,1026937276696404133),(376,108210962383546307593183300),(381,37783101291044112729448501),(382,11437841579752894668822),(384,1040449725517078551),(385,9335137994714465665061),(388,1153060607593390253),(391,62644859323837021561507459522722603028),(393,126033911278573611454472212),(394,4686036011201268883526),(398,574473699433001609407595872390),(399,7969961827575354916999),(403,66498779337646440899985460),(406,1139541013222342862),(407,8486502191785355698344),(409,574473094970082798742581878982),(411,1121500773102043188),(415,13134644792563807584292),(416,314473646274732458521425010729),(417,224306412503116),(419,77380476912845098375856282),(423,136904768675892),(424,1148557008570081487),(425,1720444885033271343),(426,1711436586065436741),(427,500950148459655934462586937367972863737897),(428,77078097834465200302645448),(429,21104030033901641624457689452683657271),(430,115465993148859566883733551),(431,8560262140434176327816),(439,1153061708313092311),(443,1720444885033164879),(444,1612345296145604655),(445,140204712902710),(447,124826276911211768623784006),(449,222660030251014),(450,1139547611097374889),(451,15237582624165011775561),(455,37782363308677425270931460),(457,1032519373351361719091071623220),(460,609136323133350497794323972231),(461,124826276897675129070723119),(462,1148557009711145012),(463,8032745365302539670057424236527657),(468,139104395952301),(473,13577366650333441073200),(477,11363649243757330972677),(478,14647120165776485146642),(481,972894630654926900),(484,74357940935342691024519315),(488,15385039471619370197028),(489,563016479579537428),(491,122060220833846),(494,14966841487),(495,8190899351566590353449),(501,1040449725718405255),(503,135800693096500),(504,70621525095416336825116922681294708774),(505,631424986976031819071848169606),(506,309521583996807482212182622264),(507,1540298698364862486),(511,16712114228),(512,16980549684),(518,999917878962077846),(521,11363577188362517667893),(524,16443416628),(526,16443547700),(529,1153058408100339881),(535,136903694671924),(536,1121496923536261172),(537,139104664338552),(538,12214525975),(540,140200014544948),(541,14832582811),(542,76775866316508948531298454),(548,16643711061),(554,118211795779636),(558,16913244372),(560,134702926586022),(563,1860056473481699390),(574,140204444623077),(577,37783101291044113199308873),(581,534852364178171346622323433608),(583,74357387060083135437275177),(584,139100905914420),(585,1031422181135917108),(586,11437526291494960676886),(587,140204712779959),(588,1148536116775346377),(591,1076464776828543126),(592,5050896936657426440802229793488948),(594,4464621002834925879304),(596,272377942209160294035299385385),(599,6287861431433450082987026082316294),(601,125907571646516),(603,138551150108725),(604,1612398075388420194),(608,8855513643798457016494),(612,1121531563320582360),(617,126037453125510951858634804),(620,968378385771446324),(623,139100503048244),(624,7969952817075350298676),(633,136905372663977),(641,5030631864864080937448332884230327),(644,1130522268155822230),(645,9408884439714182652111),(648,7969952822025367101492),(650,837765749301084295),(651,63140865378312755503447191163391819820),(652,14093884496544566591535),(653,77078097870495644843958422),(655,314470019238834525277763575849),(659,140204712886324),(661,1121500773101920308),(668,14966702223),(673,8620910540316525219484444471476271),(674,33854018585804027250196524),(675,1031427680103465012),(676,7464832944337904382840132078010414),(678,1148554809076801686),(679,9002898420460879396916),(682,38388006967746293205286953),(683,945824578020953225473837973548),(685,93091900048575593386975273),(687,76775645059170552631640265),(689,1144046262788145343),(690,563016479579480084),(692,762596756087322579772247449606),(693,16980090932),(697,140202296664242),(698,9445881502405955821775),(699,14295572532),(701,1080995317645164711),(702,1153060609606778932),(703,9335083936123962064948),(704,1139543212245459132),(708,563016477566214164),(711,140754200223796),(714,4686036011203349151800),(715,31133566511758590756855849),(732,527425932573027152593893138484),(735,968391031362986036),(738,959382182840803380),(740,120960709206068),(741,37783396429937145025208372),(743,140204444549172),(758,8412674664948774764596),(760,125906363392052),(761,77380439965325850861445172),(762,117110606282804),(763,9113718510239037587508),(766,4612240023311276949550),(767,4612231004563794493493),(770,1153060606586691772),(771,959377234703384628),(773,614087780099635286618829553716),(774,8117540287063797563444),(776,1121530463808848055),(777,968374536339898420),(780,137999716352052),(784,116009483796532),(786,12618144960200965808201),(787,4612231009513341788212),(788,117110270623796),(789,103365703934004),(790,139104395599924),(795,16979533911),(797,9408812373322977894598),(799,8892235963271715520648),(800,136901815328820),(804,1139547611030290484),(805,4464621003384681693192),(806,11437553349376742957078),(808,1711436586065502261),(811,1153061708313116862),(812,1720444885033214014),(814,1148540514956067020),(817,9039940542793661210792),(820,140202699579596),(824,213856219611140),(825,255046176163273525740431646761),(826,136905708413157),(827,218254266122244),(828,255041944922841821394422276118),(829,4685981958111276752969),(830,222652312633348),(831,2324537475457372700676),(832,42540427866933579254128202743440547976),(833,38387859393793703058849848),(834,562996686424023090),(835,140750106255527),(836,3547445),(837,113944653082425120482689044),(838,51509349549918677013035279974718914564),(839,4464494902046164852741),(840,8523368657784785150148),(841,3547421),(842,1148557009375502524),(843,3547423),(844,1153061709118423223),(845,11342594185),(846,8486470664937690030214),(847,139098153467956),(848,210015244501051),(849,1148555360443678942),(850,544996581498593327),(851,3252519),(852,140204444647573),(853,3350823),(854,2324537475457708244996),(855,118210252169382),(856,1787975784867209222),(857,3547433),(858,49187399125022055856724755891525566469),(859,17047478477),(860,217707194990636),(861,222105241501740),(862,224854020571180),(863,945894395627069980082441085022),(865,222657145061452),(866,14942268070955837972498),(870,14020097521898996146268),(872,1072164276682479000910326833193),(873,130868286256345334082248740),(876,1531274456545263635),(877,38388006967746292265443366),(878,218259904036963),(879,224307217989731),(881,69824827531319),(883,124825059254940277282226198),(885,14094442976435948740702),(890,1531274456545533971),(892,3481929),(893,3514697),(894,1040457422434017446),(895,1878068121400131634),(896,217709342736460),(897,68628656838158831622087743357642793030),(898,972895180478136453),(900,77380587593325485431103688),(904,1616842849465696276),(907,9445881510652762874046),(908,9335137996365948010660),(909,572025880273862750),(911,3449175),(913,122610379292876),(915,1108007568553976006),(916,140754200109225),(918,11437526295343385714710),(919,6247130727656345772875136406437892),(922,1153058409174204585),(927,3121511),(929,3449191),(934,16712081609),(935,33853944789827131569438764),(936,631423173033954123608812273836),(937,33854018585810625662386222),(939,12282159236),(941,59157542465595769520799564303534948372),(942,7464233777429770628539699872514124),(944,3481969),(946,9076694401208206639236),(952,11363757331797856657444),(958,12819292332),(959,1108007568553951430),(960,633901773896676373164203933900),(963,136905708339413),(967,9002984002601856082053),(969,4612235524108555092024),(970,544968543952085012),(976,4464575984433589985302),(984,15237582624166085640230),(986,544758907139085354416674603140),(988,77380624486820780614983845),(989,93695551301644764466978838),(991,113945058843240747816501270),(992,131956228104398),(993,633901773564598946642567602352),(998,1080963973643952151),(999,1107986125325435030),(1001,139104396026033),(1004,999917878962176183),(1005,1076479072627450006),(1009,36573806387904480635330582),(1010,1040453574143320214),(1025,11363739317949035880468),(1026,17114259603),(1032,118209782145156),(1034,12618036868861838114889),(1035,519972560685230348484481522552444562128940),(1036,1720444885033271351),(1037,1540282755446382614),(1039,63477573991950504935607605853692813374),(1040,3416421),(1042,3383639),(1045,3416445),(1047,14093884498193834369086),(1048,1148554810553196722),(1049,1148518522240204950),(1050,98417364869254),(1051,115463853326531619587547158),(1052,16913244367),(1053,1540282755446104086),(1056,9445881522748330311893),(1057,31133234447846165530722324),(1058,9408839395470833500310),(1059,3383679),(1062,1148555360108077278),(1063,138553297944785),(1067,1612349146651205702),(1068,16711884872),(1070,93091752470119403814682630),(1072,1148557009576755388),(1073,886458763679823073326479589383),(1074,1148550411634475177),(1075,572025877991956535),(1077,14563311688),(1078,14563328072),(1079,64987179143083960426365063),(1081,1139548161054703836),(1083,13134536690778379984932),(1084,3416405),(1086,11363739315200122454036),(1089,274748717414916102),(1093,38388006967746293205008422),(1096,9335178535356911689821),(1099,9445872508951536042172),(1100,9076883578784056991945),(1101,1153060608666992819),(1102,1148557009375387855),(1103,3320765255823988736044),(1104,1148550411030552748),(1105,1153058410180837559),(1106,968384434159108228),(1107,1107986125593690175),(1110,544965795038658580),(1112,1148522370866495638),(1113,8523368657784918950023),(1114,118209782268051),(1118,13134969058334853603364),(1120,633902378470275652120437309614),(1123,77380661402831324217852123),(1124,76775866316508948799381654),(1125,1148550411634589886),(1127,3514709),(1128,1148557009375371469),(1129,77078356160951921304895701),(1130,3449209),(1131,544986138151632916),(1132,3383655),(1134,9408911456361728368806),(1135,116010759012502),(1136,140204444647640),(1137,999917878961823879),(1138,1144045712428294318),(1141,1071983720276877513),(1142,9445881518900643741918),(1143,77380661380311127124476073),(1144,1121522215793647785),(1145,122060220833975),(1146,1085478022457639048),(1147,9445881518900173529254),(1150,118756382793749),(1153,11363757365884663291957),(1154,12685000756),(1155,140754199846984),(1157,3320765255821304053764),(1160,1040450275608510599),(1164,118211795378312),(1165,9335097462319832735908),(1166,11437260579666835972134),(1169,1148554808674148520),(1170,89464237146016167670128678),(1171,16711024712),(1172,4686036011203349119029),(1175,968391031363395752),(1176,9408965508355497320620),(1179,77380661402831324217827543),(1180,1148538315999994006),(1182,9445818460806594502829),(1183,3547447),(1187,37783433354950489835978772),(1188,11437445230550093045801),(1191,12101519022650443767878),(1192,81372182396980),(1194,1878069769794945077),(1195,1720444882952634419),(1197,127005875339414),(1200,14228070487),(1201,9002984002601855197205),(1202,8560320698775009263749),(1203,4686035995259021262903),(1208,12544240880419607224340),(1209,77380661380308926490812592),(1211,77380587633871624093409445),(1218,9002984003701568995476),(1220,17249017982),(1222,999917878961578119),(1225,9445818464106941358256),(1226,136904768676053),(1228,15237506057473788264470),(1231,1477242805084012552),(1233,1531292598487629844),(1234,1477224663142137897),(1236,4686036011202409594935),(1238,972895730301067411),(1239,4686035991410395021332),(1241,77380661434362020106969276),(1245,1612345297018077222),(1249,4686036011202409586741),(1251,255041945254959779763485745174),(1252,217714912608302),(1253,124807321936022),(1257,139103053717710),(1258,14020088513050473963580),(1259,100063678767157),(1269,572025880273715260),(1273,4464575988282216226838),(1274,572025880273657916),(1276,140200014921894),(1277,572025880273731646),(1278,3407993),(1279,9445872513900143747260),(1283,77380661366797577248817318),(1284,73753219744093997557760205),(1285,77380661335254237378371750),(1286,1477242805083996168),(1289,77380661420849018577494191),(1292,222105442885678),(1293,13208364209365737611302),(1297,9445881521099733713007),(1300,1612349146651205670),(1303,348491185633614272747359012979740235178194),(1306,1612345298226036774),(1310,1022608294668062850242652594198),(1311,7859218307238809895077),(1315,16980091054),(1316,1022608294668062863439006777431),(1321,572025877991956533),(1322,1720444884026613847),(1325,11437801050659212681269),(1328,544997684567154736),(1338,140754200223957),(1341,1107986125593870486),(1342,108203546837467422882455593),(1346,12544276913065118244884),(1347,14967029965),(1348,4464364293807875080200),(1349,9408979020803647135934),(1350,5192923292768438699446070352977961),(1351,1540300897656692758),(1353,1540282755446136851),(1354,9408812373322977894601),(1356,1148557009710989502),(1361,208915598639163),(1362,9408965508355497582782),(1364,14295408774),(1365,1148557009576886460),(1367,1040453574143418569),(1368,13208364209366475923529),(1370,9076798001594171465878),(1376,1612345298225864751),(1384,10920801285198399741990),(1387,108312969494662),(1389,10920724715757725982725),(1392,3088713),(1394,93091014622876103441031209),(1396,76171329628733088586154132),(1397,2941049),(1400,12544348975607361216585),(1401,1148553161084747948),(1404,886432171481282684980134993958),(1406,132505782591689),(1407,604183655912936430039030988932),(1408,38386900045993434027507756),(1410,73752518749803148616515732),(1412,124825391327875843943227433),(1416,16174760113),(1418,122610379309262),(1421,981902929958609095),(1422,11437373169657520111635),(1425,574473094970082794893887996036),(1426,8560262142083443769477),(1428,633902378359595187678180262094),(1429,116011228913830),(1430,8523395679932774531204),(1431,1720444885033402462),(1434,1148557009711145149),(1435,1067478469435760772),(1439,1148538315999994054),(1440,1076486768202145926),(1441,140754200461527),(1445,140200013783063),(1450,92362802389045),(1452,2924665),(1453,140203907670193),(1455,9076770962401871954055),(1458,1148557009711120574),(1459,972895729294057607),(1463,4990042280206309504225034221305990),(1464,609136020532996765652469596294),(1465,14093884491596093440062),(1466,9445872508951536099516),(1467,3375225),(1472,140204712902839),(1475,1148550411634647238),(1478,108211478892378172974243878),(1484,9076770979996407218326),(1485,4464566959640202780692),(1491,1031445275377049801),(1492,136904567349449),(1500,4686022500404601274424),(1501,4686036011203483385912),(1504,9003002018649834406021),(1507,9445881516150320775343),(1509,9408884439714182586569),(1513,206716306645045),(1514,4464503925739234983958),(1516,27918278712),(1520,968384432145875092),(1525,9076770979996205965462),(1526,16980582615),(1527,139104933036245),(1528,9002984002601856114836),(1529,9408879927867479834831),(1531,9076798002144061571207),(1532,999917878962151559),(1534,9076770979996205637767),(1536,30829305680793252013326340),(1538,1139528917520589001),(1539,4464391319804625461286),(1540,4464391319804625436694),(1542,1130525566757953671),(1543,15385134050509878386741),(1544,11363464596172743024660),(1547,206716306645033),(1556,127008023060627),(1558,9150634525732254580777),(1560,139652943814862),(1564,141299526451350),(1567,132504641413286),(1568,140754200477909),(1572,140200014823574),(1573,544992186539229222),(1577,118760477474949),(1579,140754200207543),(1584,62644818754065449564296782821318008902),(1589,572025880273731639),(1593,14429642884),(1599,37783396483986388941447241),(1600,1842018980395655174),(1601,77380587633871626241040558),(1602,4237560836368527116421913098799508570543112198),(1610,107599010140683813456879657),(1613,37783396483985288825602084),(1615,127005875388591),(1617,1148557009375518910),(1623,140204444647625),(1625,13909097255698673467400),(1630,13909115278344526905380),(1633,140754200363221),(1635,140204713033911),(1639,140200014921878),(1641,12618036865013211799574),(1643,15385147574503101579341),(1646,572025880273674295),(1648,9408965512754617630909),(1653,206716306628649),(1655,999917878961954963),(1656,77380587606845629893542076),(1657,93091014604860055328464916),(1659,1108003718585311410),(1660,118211661512887),(1666,120960574890117),(1672,1108003718115508390),(1674,9076901588234025877654),(1675,4464440859400056676388),(1684,113945944395045975534002214),(1690,1035941177416278183),(1691,1711437685778645052),(1698,11364045560524539576340),(1704,1711436585125765173),(1706,14093884498193834369118),(1707,4686036011202409644088),(1708,30829748429675369062522886),(1709,13909408048608216727629),(1710,9408965508355497377975),(1714,1612345298024652847),(1715,972894627567829125),(1717,17249050750),(1719,1657386791655301168),(1720,11363446580124294914068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5e1a2834908b5 0x4221d1c4ed094d 0x2ee203cc47100f2 0x2e62084c5850a6a) (w 0x14440078c73060e 0x15dc01385f709c2 0x1fea1e0c3bf0836 0x17ec12b81090a0e)) (q (w 0xf7c32a88010532 0x1ff43ff84370756 0x1f1c3fb845f1072 0x15ac03d82b3055a) (w 0x34c30c83ef1882 0x314c016815f0a9e 0x10641e58aff0012 0x111c1df841b016a))) (q (q (w 0xf042e4845506ce 0x10ec04c41098fd2 0x10642a7800f04fa 0xf0605a84550b92) (w 0x10dc12e856b08bd 0x3a4021898d1732 0xd9c20d80b501a2 0x1ea21b3c5c908aa)) (q (w 0xf0417081090aee 0x4263f4845506ce 0xb8e1718a950695 0xb543fd83f50fad) (w 0x194c23982e30aa6 0x1f8423189a91002 0xb563d482530fee 0x144c23884690ea5)))) (q (q (q (w 0x2eec11a82e38a0e 0xa6412b89a90bca 0xb2c32a82ed1002 0x2c43d4825305aa) (w 0x6c43ff802d0fee 0x1f5a16ac58f0ffa 0x222c31387fb0c7e 0x7343fc86531002)) (q (w 0xb540be813b02aa 0xab43fe87ff08a6 0x9b42b589050566 0x188430c83ef0b1e) (w 0x1f84016815f0346 0x2c407480d30f8e 0x52448541558fee 0x28d407680f108e2))) (q (q (w 0x211c3fc81011032 0x1e14182869311b2 0x189c30f87d70f22 0x1adc3fe82cb05da) (w 0x163c22985fb069a 0xad403587ff00ea 0xbc136856b0506 0x1f1c31e80110346)) (q (w 0x1ae05880e901a6 0x2eec0a1813d05c5 0x94c11d82571352 0x3b63d482990fee) (w 0x19bc1a085370ff5 0x1ff4009858f0ff2 0x1fdc22985fb01da 0x3022076c7a90532))))) (q (q (q (q (w 0x88c3fe81f304a6 0x1ffc200856b17da 0x1ac09287a901da 0x34c3e380bb0532) (w 0x1f843fb80b101d2 0xe7410f406b82aa 0x2bf419a40ed8802 0x17a41e8876e81e3)) (q (w 0x11cc07887d702bf 0x326c3fd88a10812 0x3c63d487f704a6 0x3c210fc6650b1d) (w 0x3c6086812b024a 0x1fe419a8c7f0fad 0x19542ac87fb0812 0xad42eb86530aa6))) (q (q (w 0x2414156807506ca 0x68c30c802f0506 0x114c10f87fd01e2 0x20042eb80ed0ffe) (w 0x1f843fb815500d6 0x2c407480d30f8e 0x5f4280803a80d7 0x7342ac855308e6)) (q (w 0xee32986550aba 0x2002078c1850f51 0x114c3fe803b13d6 0xab415a87ff0b1e) (w 0x9b42b589050566 0x4c42d485af0346 0x2c403580910926 0x20ac039406b8fc2)))) (q (q (q (w 0x1f1c0a1861f03e6 0xffc21887f9044a 0x17ec4f587fd0026 0x1042039c3ef0c42) (w 0x15742ac831701ba 0x200414f82b50ca6 0x24143ff845300e6 0xfbc136856b0506)) (q (w 0x1943d486210c32 0x1ac34d8021003e 0x2e3f080b10016 0x1fdc2fc81310075) (w 0x175c3fe86270f26 0x92c3e3825308a6 0x39c15982b501be 0x1ff420f80b10f52))) (q (q (w 0x241413685d70842 0x7e3ff8283053e 0x5f430c81cd19c1 0x7c092806303ca) (w 0x2c41418905053e 0x1dbc60b401f8bae 0x114c12583d10f8e 0xa7c3d487f701be)) (q (w 0x18ac16b810d0262 0x2c43ff801f0346 0x7e2eb84210ffa 0x15ac07681310345) (w 0x7e05885d7003e 0x208426988910935 0x1fdc1608c170ede 0x16bc08681310f52)))))) (q (q (q (q (q (w 0x1a7c11181a305ae 0xee05884010ad6 0x4c4035c6270fed 0x27d2039c0b10346) (w 0xec3ff807304da 0x10843fe801f1002 0x1fa43f0800b10da 0x15ac111400b8212)) (q (w 0x1c5c463401f8802 0x227a01dc5d71142 0x404037806d03f6 0x1e1434b869300f2) (w 0x17ec14c861f0f22 0x11043e3803b1002 0x3dc0d884d9085a 0x9f448282ad056a))) (q (q (w 0xee075826d0506 0x18f4313886d1191 0x10743fb825d078e 0x1f84229803b0446) (w 0x31cc04c801f0ffe 0x2c00780ab040a 0x1f5a036c7e90212 0x31cc09a8be10b96)) (q (w 0x21b2037c7f70346 0x1ea449c825302be 0x1bc0c6811f01ee 0x1b440084390f8e) (w 0x88c086841d0fee 0x31cc229803b0346 0x7c3ff80990fc2 0x42400780ab040a)))) (q (q (q (w 0x190201dc00b0fd2 0xec3fe858f056a 0x2e3f4800b001e 0x1ea41d281e30ae1) (w 0x1fdc5d484ed0fae 0x1e6c41587610d9a 0x1f1c14c882f0f2e 0x1fec29b8453085e)) (q (w 0x87c3fc866f1002 0x2fb42c7834f0ffe 0x227a01dc0130842 0x9cc13d847108d2) (w 0x27ac38d8d5b035a 0x17ec22985e3074a 0x98c082406d8a6e 0x12cc3d482530f8e))) (q (q (w 0x235436685e50fee 0x35543cb87991056 0x1f5c183840d08c6 0x114c068800900da) (w 0x1ea2036c03b0ffa 0x133c6ab815b04a6 0x16c43e387db0532 0xc440ea843d08c6)) (q (w 0x1fe42ed8b2d1166 0x344004800d00da 0x1b631e803b0ffa 0x2543eb85cb0fed) (w 0xc4421e85b11132 0x1be31e85db1166 0x7044158cd70a2d 0x27ec3b7827304f6))))) (q (q (q (q (w 0x172c2f189eb0e36 0xbaa039c5fb08a6 0x17c18f833b09ce 0xdcc1c580730fae) (w 0x24208843d075e 0x1adc23187e10ff6 0x1ce31e80d1081a 0x1cc2ef8c6b0f8d)) (q (w 0x1ff4036840d08c6 0x1ce06887e10076 0x9cc13d88470aad 0x27ac18a876d0532) (w 0x1f5c30985e30f8e 0x1cc1768307009a 0x1b43fd806f0ff2 0xec3fe80d108a6))) (q (q (w 0x30c4606406d8fc2 0x27f2037c89713fe 0xc3403787f70726 0x1c8c2be406f8c7a) (w 0x1ce20685090d6e 0x18f43f0866d00de 0x49c305406f8ad6 0xc8c3fb805b0f52)) (q (w 0xc44021804d129e 0x1e63eb83a505da 0x227c22882bd03fd 0x14f429f81e10c02) (w 0xa642b68a610c8a 0x136431c87c70a0a 0x1adc15886a10e46 0x1034284807308c6)))) (q (q (q (w 0x211c37d876100f2 0x178c3b687770eea 0x1f5c03787fb074a 0x10043fe863d0fc2) (w 0xbac18f406f8ad6 0x14d42ed88eb087a 0x245b986470ff2 0xc1c20686b708c6)) (q (w 0x122a048c63d01a2 0x242bf82eb063e 0x1ea204cc05f060e 0x1e6446a8099182e) (w 0x13643e382990122 0x1adc33682b10ff6 0x1bc183840d00e6 0x34431e806d0ffe))) (q (q (w 0x1b63f0803b0ffa 0x15ac293836b1555 0xda41b1833480df 0x7340e9804e80e7) (w 0x241415a82ad0ca6 0x167c310822101c6 0x12943d440918b6a 0x154c028805d0ff6)) (q (w 0xab410e865301d2 0x2660868905056a 0x264111809b11ad 0x1bc3ff84530122) (w 0x167c2da83af0696 0x1034284841108ea 0x1b440089390bae 0x1f8401d87fd01a2))))))) (q (q (q (q (q (q (w 0x1ea41298d168123 0x75c0d0826b03ca 0x2b8403c4099821a 0xc1c3fe80170bc6) (w 0x16bc04c822080f3 0x80c58840998b36 0xae404c81c9068e 0x15ac1e987fe8133)) (q (w 0x100403740b184da 0x94c11a85e880df 0x1ea408f817c81d7 0xa3414f82af01d6) (w 0x26c03c80b10132 0x1343eb87f901d2 0xc1c18683110086 0x1f1c07a809105da))) (q (q (w 0x200421c85d71272 0x344004800d00da 0x1fa4005803b0ffa 0xb32006c1090fc2) (w 0x1fdc021c2c116b2 0x68c08687e10a8e 0x32cc2f4404d855a 0x94c02d814300db)) (q (w 0x43402680798f52 0xe62026c2ad0346 0x73c3bf807d0b62 0xc44068804f07ba) (w 0x94c02d806c8123 0x1b609d815b0f52 0x97402687f90122 0x1ff415681a3021a)))) (q (q (q (w 0x1aa026c7e10076 0x1343e3895104c6 0x4243f0803b0ffa 0x39443687e90016) (w 0x10a026c00d01ce 0x1e2021c1a3021a 0x43402187f7024e 0x186432940438346)) (q (w 0x1fec0ba8553021a 0x2a243bc81e30d66 0x94c02d81430bd2 0x29404f807680d7) (w 0x233c07f834b15e2 0xbc423984750d26 0x1d045e3873d0e76 0xf4427c82cd0dee))) (q (q (w 0x1fdc0c182c10902 0x8bc0938153021a 0x20042eb806b0f52 0x1ffc0d8845313d6) (w 0x15ac48282b50566 0xc43fc804304da 0x1ff406884d90f8e 0x281c40040438076)) (q (w 0x114c02789eb03a6 0x241415a87ff02c2 0x88a035c26d0ad6 0x1f203bc59d0b66) (w 0x13c1cc84cf03a6 0x68c086807700da 0x10c2ed831100d6 0x39c02684d90f8e))))) (q (q (q (q (w 0x3420f886d01ca 0x1f8401d87fd01a2 0x2e3f4800b0212 0x360558205003d) (w 0xee21085d10585 0x8ba021cb410cb5 0x16bc111404d83ca 0x2584005406b8b36)) (q (w 0x1ff203bc5f500db 0x284c15c407981f2 0x13f203ec29f0322 0x10a403e812d023e) (w 0x4c2e788e10cca 0xeaa048c2030b42 0x1a8c2c28a870716 0x11141b8834a8133))) (q (q (w 0x26432785510af2 0x11740d481a701e6 0x19d41ce82e90572 0x13c410d842700fa) (w 0x173c47086650122 0x16d410182050ffa 0x2c1f680790b42 0x2460d1806b04ba)) (q (w 0x1f1c3fc82530951 0xa340f985350a96 0x1ea43fb8b110572 0x199c03e812d023e) (w 0x80412e806b0406 0x27e0d1809100ee 0x161404c83310c0d 0x6a4036809f0b06)))) (q (q (q (w 0xfb43338b1100fa 0x68c035825d0016 0x1b604880770406 0x111c41088bd07d1) (w 0xce2f180330ede 0x4b43fb87fb12c2 0x28fc3034099821a 0x192c3f0805b0fae)) (q (w 0x4340b58253000e 0x15dc4b0409f8016 0x1f1a052c0910016 0x1b404c809f813e) (w 0x2c2d085b50402 0x1ea40d1809100ee 0x19843ff87fb014a 0x80c035825d00fa))) (q (q (w 0x1f6036809100ee 0x4b407680990ffd 0x68c12e800b00fa 0x24403b85b50b42) (w 0x18dc005406d80da 0x1f845f787fc80ef 0x2c001807704ba 0x109c25040778ffe)) (q (w 0x17d42da825d0f0e 0x2460a186da80fb 0x50c3fb82c30f51 0x20ac3a1823d032e) (w 0x1e5c3cc808b127e 0xa643fc81f30f3e 0x3e4063846f1032 0x2c3fe87c70026)))))) (q (q (q (q (q (w 0x1b43fd880104ba 0x80403c408b80ee 0x17d44b040798116 0x22e03c800b0402) (w 0x17d42da80330fed 0x68c08689610832 0x2c03b87fb00f2 0x1de66e87c68067)) (q (w 0x151c096809f0f51 0x1e404587fb0066 0x42c3fe40338346 0x33743e240798f8e) (w 0x1ea2045c0071002 0x2c2a3809980f2 0x27e03688010402 0x27c57f808b0fcd))) (q (q (w 0x1b41f680df01b2 0x8042da85a10016 0x10ac2bb8098814b 0xfb440080a501d2) (w 0x266100800b00da 0xfb404c800704c1 0x266100806d0016 0x2643ff86370ff9)) (q (w 0x25843fe40998016 0x2c04c85f5014b 0x10642bb815c8133 0x29ec08f80688157) (w 0x8412e820116be 0x27c11140698346 0x2ac045409f883a 0x84005806d013e)))) (q (q (q (w 0x39c06e80690346 0xb4a034c7fd0132 0x1004006866d0d36 0x26401080690ffe) (w 0x36019806b0346 0x20043f086e30f8d 0x2c00680fb00fa 0x15dc3f0400d80da)) (q (w 0x1f1c03c88670f52 0x1d34010c00b1002 0x1a60368033001a 0x159c03480450ff9) (w 0xcc006874d0636 0xb4c2e287e080d3 0x80c1558687187e 0x137c00f82b90b6a))) (q (q (w 0xc200866d0c5a 0x2c00680690ffe 0xcc03681a300d6 0x1ff4003800a801b) (w 0x1be44cf87fa803f 0x334c3fb872108fa 0x114c02d859705e6 0xec43e387f9018e)) (q (w 0x15ac3ff80130016 0x3400f87a90fae 0x32ba019c00b011a 0xcc00f806987fe) (w 0x4ec1768a0a803f 0x2c2437383f90ff2 0x17943b68825018e 0x8b2019c7c704a6))))) (q (q (q (q (w 0x1f1c3fc80c704a6 0x118c32b85350ab2 0x15dc3d489050066 0x7c141829f0fc2) (w 0xb143fe800b001a 0x7e00f87e10aee 0x1dbc415835b0c3d 0x94c2ca85e50a0e)) (q (w 0x15dc16287a90ffa 0x20043e387e10bf6 0x15ac3ff826d0016 0x1f1c22989668067) (w 0xcc136800b1002 0x342b587ff003e 0x1ae01387d68067 0x7c2b580210ffd))) (q (q (w 0x15dc1624021801a 0x1fdc2f987a880db 0xa6406381d9138e 0x1f843fc84530762) (w 0x1d3403688010f8e 0x1fec0108013124e 0x1ffc005801f0066 0x3415a800d0ad6)) (q (w 0x11ac1bb8c60803f 0x1fda010c76d108e 0x123c53080338a0e 0x764493407983c6) (w 0x3c2f887f70aaa 0x2ec065846f0f52 0xcdc29588010126 0x1ff41ff88310ba6)))) (q (q (q (w 0x114c64f87f9000e 0x2c3f089050efa 0x342b587ff0506 0x1c0a03ec01f0402) (w 0xbcc21c88010a6e 0x1fdc2f880270fae 0x1dbc3b6824d11b2 0x18a4086826d0bc6)) (q (w 0x241464f87f90016 0x1fec00f820100fa 0x22e006856b0ffe 0x27e459585b91001) (w 0xa0c3be856b0ffe 0x7c100800d00fa 0x24c09d8c4a8127 0x18a42f687f7005a))) (q (q (w 0x327c3fc82f30aee 0x804006807d120a 0x7c0458567008a 0x4ec049402d8016) (w 0xc840cc82bb02e6 0x1bec69b805b0e9e 0x1ddc01086b31056 0x111c22687790ede)) (q (w 0x20044f583150bc6 0xb424485f10872 0x106413687f905e6 0x1ffc314810d0f52) (w 0x241464f85770ad6 0x114100800d00fa 0x2c00f808b0ace 0x1f415a806c803f)))))))) (q (q (q (q (q (q (q (w 0x3600f87fd001a 0x1f1a00fc429085d 0x1ffc00f88010122 0x2c03484290c92) (w 0x2d4052401f8ace 0x3400f80218016 0x249c3fe401f8f52 0x7c00580070636)) (q (w 0x7e00680b50fc2 0xb600680b50fc1 0x7e00f800b011a 0x23644238379102d) (w 0x1c3c232850d1602 0x120c4a3827b04e6 0x26bc13382f30cf6 0xec42fd87d708a6))) (q (q (w 0x39447088010006 0xb400f800d0136 0x205200fc3ff0016 0x99c387882508de) (w 0xb41d8800d0136 0x7e005801f124e 0xffc00686a91001 0x2c0168449003e)) (q (w 0xb602e87a8803f 0x1fe2006c0210019 0x360068013003e 0x1f1a00fc0130ff1) (w 0x7c00685070182 0x16ec3d489230fee 0x199442c890711c2 0x2d5433c4021924e)))) (q (q (q (w 0x10d2022c1f50f52 0x209440a84630a9a 0x268c421870f0176 0xec400680a708a6) (w 0x2002010c021003e 0x86006802114a6 0x1761e580870fad 0x1743eb89890e51)) (q (w 0x1fa4210800d16aa 0x7d4342405d8042 0x194202ec05d001a 0x1ec43fc40698bf6) (w 0x90c09d80690f0a 0x4cc45184630562 0x4c00680870cc6 0x1f5c49384210796))) (q (q (w 0x200401087e901a6 0x1fa421080d30376 0x17602e87c70042 0x1fe43fb82fb0ff5) (w 0x16ec02e8013001a 0x843f489891686 0x2d54160803680db 0x17400687c70fee)) (q (w 0x13cc33187a90b76 0x26245a1801300da 0x1b601087e90842 0x1ea40068b55006d) (w 0x843f4842109e6 0x198c3e3805d0582 0x19bc5a1801309e6 0x1fdc01087e90842))))) (q (q (q (q (w 0x1fa421085d10992 0x1a2010c7fb0042 0x35543cb80379056 0x7c010806d001a) (w 0x1d841ae80fe80fb 0x1e143c68693108e 0x114c03483a50f22 0x1f423880a704f2)) (q (w 0x17401085fb001a 0x2fb43ff402180da 0x86010828480bb 0x34c34e8bfd1871) (w 0x1f3433c4069877e 0x1fa400989271012 0x147a036c00d03ea 0x1b429b807d8532))) (q (q (w 0x2d543f4805709ca 0x315c66187a9001a 0x15e02e87ff0cd6 0x15c3ef80c70089) (w 0x1fa45f785cd001a 0x203a022c7ff00ba 0x345aa8045020e 0x173402e87e90026)) (q (w 0x18c2022c7ff17de 0x1c141734057945e 0x14bc0f5824480db 0x4e428a40878c5e) (w 0x18cc143827f148e 0xf9c0598aa9010e 0x1cd402b845900da 0x1784219800d070a)))) (q (q (q (w 0x19ac62b842700ba 0x2fbc2e685a70b46 0x1143e3406d8ffe 0x1ffc3358c5700da) (w 0x19ac62b87c6808b 0x2843a4406d8ffe 0x3440087f714fa 0x2fbc2e6805d0fd2)) (q (w 0x1ea418d8927004e 0x1ffc33580450846 0x1f8400987f900da 0x843f040458042) (w 0x11423782188043 0x13dc21389950fd2 0x9c3fb802100ce 0xec3fb405d8042))) (q (q (w 0xce01980448077 0x29540a3846b0105 0x211c25f882f1aaa 0x85a036c53711b2) (w 0x1b1c13c861f12c6 0x7d4086806d0f0a 0x1f5c3e383a305e6 0x23c416185a50b4e)) (q (w 0x143c01d87e90066 0x3428285070a1a 0x17ec01084270b7a 0x1872019c05d008a) (w 0x34022878504f2 0xa641eb87e88077 0x20bc6aa846308de 0x84019803b108e)))))) (q (q (q (q (q (w 0x1f1a019c0450bf6 0x842138013065e 0xec23787e88077 0xcc0228d5508c6) (w 0xfec05d8c388077 0x2ac425f85910276 0x315c01387d705e6 0x11bc01087c70fee)) (q (w 0x1e643a1871f0a6e 0xcc3d48821192a 0x34022803b0f2e 0x1f1c49780688077) (w 0xec3f485d11686 0x8421385bd0026 0x2d5403e403b8066 0x1ea429b800d0076))) (q (q (w 0xce00987f90066 0x343e386730fed 0x13cc3d485bd0c22 0xbcc66184e5084e) (w 0x843378a750fd2 0x9e40198927003e 0xcc3fd8045001a 0x16f421388e11002)) (q (w 0x31243e3401f8042 0x3c06885d717fa 0xce29085848043 0xcc0a6812302f9) (w 0xa841578c8311ca 0x1f1c61c82430efa 0x3a404d8031001a 0x10fc1f082e70ffa)))) (q (q (q (w 0x229423d8c310756 0x2ff45cc8beb0d6e 0x344010801f17ee 0x132010c919001e) (w 0xce006818b0272 0x8601085df0f8d 0x16845cc87650f8d 0x34448880210b32)) (q (w 0x5f2010c919001e 0x1ffa01dc7a903e2 0x1ff400680458b12 0x26c010801f0b86) (w 0x1ea2026c0d101d2 0x7c3fe405d8302 0x1ea429b851e80d3 0x128c28e81810ff6))) (q (q (w 0x1144398b37093a 0x94404d88010532 0x303447187f9001a 0x3440748911108a) (w 0x1341f0802100d2 0x3a404d804480db 0x210203ec0d1001a 0x19841a589d31412)) (q (w 0x301a043c93908ea 0xc341cb804f0276 0x1fec336870908f6 0x21c40082990d06) (w 0x34448887f900fa 0x134231800d04a2 0xd2a026c02100d2 0x274c022407d88ae))))) (q (q (q (q (w 0x1a40268bf900da 0x3a404d8021001a 0xcc29c404d81a2 0x4ec257804f0f52) (w 0xa6441b8d29017a 0x24fc2318031001a 0x21f43b688470ef2 0x179413787790d12)) (q (w 0x944013809b0f2a 0x2464452840d001a 0x1ab2027c0d101d2 0x1a2448e84950776) (w 0x4ec13a8779127e 0x14e443787950bca 0x26c01881f50066 0x2294206802701d2))) (q (q (w 0x3412880d11232 0xc45cd87a88063 0x9c04d804f100e 0x22945cc85d7001a) (w 0xc606880e91232 0x21f2019c8f50f51 0xc4034404f8d12 0x3c018c021009a)) (q (w 0x3a026c41f1232 0xa64400406d9852 0x17ec2fe8548810f 0x1b743ac816d0dfe) (w 0x1a3435c86bd163a 0x22e08a811303ea 0x61c5ad83890b0d 0x13443338b870a96)))) (q (q (q (w 0x13444c9834a811b 0x9e45724091812a 0xea41b085848127 0x227414f834b0a5a) (w 0xdbc5ad85d716ca 0x24a04ac54b0cce 0x94467587790d12 0x2132049c0130ffa)) (q (w 0xd2c23a850b0b56 0x23bc43284dd06c6 0x152c333836f16b6 0x1f1c049800a8133) (w 0x1ea2049c2a30017 0x16bc67b400b8016 0xfb42ea86530016 0x2443fb80950ffe))) (q (q (w 0x199c1b7809916b6 0x2443fb80930a96 0x2641b787ff0f52 0x199c2a583ed012a) (w 0x474006400b96b6 0x1fa414680130ffa 0x24615187c70016 0x13440468bcb0081)) (q (w 0x194c2d5859b0016 0x199c2a585d50122 0x161403d82b88083 0x4445ad83450716) (w 0x199c2a580911196 0x4c3fe80410016 0x194c30788cb08ee 0x199c2a585d50122))))))) (q (q (q (q (q (q (w 0xafc58d40418016 0x1ee18383bf180a 0x1462046c1ef035d 0x18244d940918536) (w 0x25627a87a88127 0x8fa04cc0a70019 0x175c49b409f8b52 0x2962ea81648143)) (q (w 0xd62055c41f063d 0x93c57240b18bae 0x36623a82408183 0x35a06ec4250f1d) (w 0x17040fe40d7854a 0x3ae304820c81cb 0x140a076c41f0d21 0x2a408c40138026))) (q (q (w 0x3d60db81b281e7 0x1a0207bc24f0da1 0x20440ea40f987fa 0x3fe2e1813681f7) (w 0xdfa080c3290415 0x170c02b410585f2 0x41e089868c80af 0x1ea2070c0e103a1)) (q (w 0x7b43d4410983d6 0x46609087a88217 0x1ea208fc1e50f51 0x13a43d4412183e2) (w 0x49626b87a88247 0x1ea2093c4ef0f51 0x138c3d4412b89ba 0x4c60f387a8825b)))) (q (q (q (w 0x1ea2033c0670f51 0x1843d4406380c6 0x4ce0a887a880c3 0x1ea209ac15b0f51) (w 0x4a43d4413782b2 0x5360bd87a88253 0x1ea20a8c1570f51 0x5f43d4415382fe)) (q (w 0x55e0c187a882ab 0x13ea0acc16b02cd 0x159c1ab415b82d6 0x57e090815682bb) (w 0x58620f80670671 0x59603380950671 0x8a2071c0e301e1 0x199c47b41678546))) (q (q (w 0x4dc121416b8bb2 0x5ee2e384ac82e7 0x5f603188b5001d 0x3a0bfc5df1a21) (w 0x4c40c8418182a2 0x109414e410b8216 0x4dc4fc41318012 0x616128800c8307)) (q (w 0x61e17989bb0f41 0x92414685b3103d 0x4dc51e80bb0486 0x63642388250bba) (w 0x9542f1876d13ae 0x6345bb419788de 0x16435a418d88de 0x635381450002))))) (q (q (q (q (w 0x2ec4ad853f1391 0x41cf8a55151e 0x634115846f0d42 0x211c41287790d66) (w 0x1dd43b0876d070e 0x1de449f8a5b0bc6 0x1fe43eb81970bc6 0x1f7401a87d4832f)) (q (w 0x1c29b871b0cf6 0x2dc201ac19708de 0x177c1218cf917fa 0x4640aa419781a6) (w 0x3a405987e08333 0x3820d0c0d300c6 0x12e420640e18a0e 0x190c05d84630b16))) (q (q (w 0x24fc14c872d0d06 0x1db442388d90ef2 0xc20d1c5370bca 0x2fac10741a7805a) (w 0x6a62ef83bf1732 0xe340578b25001d 0x23ac26a84850abe 0x3b2057c3050bb6)) (q (w 0x1f1a076c38b18a6 0x6b605d80d30c9a 0x3a0d7cb3f0695 0x2f620d9c5bf0786) (w 0x5620dbc25501c2 0x82445a88b10552 0x19c02f800f1852 0x17e06980e900ca)))) (q (q (q (w 0xbb405d87e30f8d 0x18ec5f587d907be 0x1fe4058834b08ea 0x1fa42eb87e1077e) (w 0x6ee0db87f68163 0x2c6c1a584750819 0xb7c4e941cf9272 0x1ffc2e1866110c2)) (q (w 0x74e1df826d04f2 0x24444e98aa907c9 0x7562e183bf17e6 0x4ec2d78a231451) (w 0xa8c2ec8c49199e 0x333c06d8ae883b3 0x166c2d685af0c1e 0x6a606981a881b7))) (q (q (w 0x1fda0f0c0631acd 0x2b5c18e41e38b8e 0x60c024814d0196 0x19c2d08461199e) (w 0x53409840498546 0x3742da8b2b0306 0x31220f2c2a300ce 0x3a20f3c0cf02a2)) (q (w 0x79c554800f0196 0x9443e3804903ca 0x434126876f0bca 0x9c3fb8067001a) (w 0x1ff408887ff0ff6 0x32c12f4049803e 0x2b605680e90146 0x179404d80a30edd)))))) (q (q (q (q (q (w 0x3572051c2510f2a 0x62c19e83350982 0xdb458a8075075a 0xb6401780db1072) (w 0x79c554800f1a0a 0x2b405187c70546 0x9e403387fb0092 0x7c3fe81110ffe)) (q (w 0xbe01387f7001a 0x5a449e80d1039d 0x104151829f054a 0xc1c0b440498cce) (w 0x9941a58cf706be 0x12dc450828b08e6 0x12415c8b35034a 0x2544b9815701e2))) (q (q (w 0x1042eb800d00ce 0x2e62024c6670242 0x4a44b2407596de 0x1fda056c125090a) (w 0x34c3e380ad0146 0x754074800f0ffe 0x1fec0e98aa91232 0x10141c686a28253)) (q (w 0xd7c19d81cf0696 0x5a61e285ad0bae 0x2ca401482b701c5 0xbfc452840301d2) (w 0x16b42eb8169080e 0x15ec0aa40e3878e 0x2ca401486a3056e 0xbfc452840301d2)))) (q (q (q (w 0xf1c2d685d7080e 0x1ffc22980188053 0x333c43987c702d3 0x16b400f87fd001a) (w 0x1120eac5b50b3e 0x10143e38b290cc2 0x1ff42eb800d01a6 0x3e20f2c5ad003e)) (q (w 0x75422e83610cc2 0xd2c03981e5081a 0x1f8405387f90ff6 0xa601483c5001a) (w 0x1f1c0b486610f01 0xd1414b81cf01a6 0x167c07181270052 0x7c3fe800d0b5a))) (q (q (w 0xa63f087f90ff6 0x141451a873f0c45 0x3c409381010fee 0x1f3c05c810900e2) (w 0x4cc1768209106a 0x73c2088ccf0276 0x17c0f38c491272 0x114c3ca87c701a6)) (q (w 0x175c3ff845d04f2 0x1f84053801f0ffa 0x684010405f801a 0x1c61df83cb0f8e) (w 0xb44306884f0669 0xefc59f834b180a 0x121c1e440738932 0x274c1028ae9060a))))) (q (q (q (q (w 0xc9c45280b7004e 0x10642888073060e 0x1ce24c83bf0bae 0x1264168832b035d) (w 0x111c5d387f6816f 0xc1c01f8b988173 0x175c03980b70366 0x1ce1708984807f)) (q (w 0x96c231813b15f1 0x14dc46c88470d7e 0x245b38030816f 0xefc0d34031877e) (w 0x9e40e840f98012 0x17408481388203 0x9c006813102ae 0x54455480e882d3))) (q (q (w 0x254098815f0eae 0x4dc46f41a18ff6 0x42a0a7c0d3029e 0x42e0bf8157040e) (w 0x34d2057cc29015d 0xefc03a41a78722 0x6be09b817c80eb 0x22d412381cb02b1)) (q (w 0x55a06ac20901aa 0x6ce12182490462 0x81c12181330321 0x1ffa0e5c833054e) (w 0x1de1f6811100ee 0x9620e7c01f0ffa 0xc541a186ab08de 0x41441282f30c4a)))) (q (q (q (w 0x4443ff85e30eda 0x8ac00f87fd07da 0x35540d041d1839e 0x1f5c435806708de) (w 0x1f8425881cf03a2 0x178c3b68847000e 0x1ff41f681110ffe 0x4043fb41a1803e)) (q (w 0x1dbc3eb886b004e 0x1ffc2f180070fc2 0x68412a83ed0222 0x73e006801f0ffa) (w 0x1894380846f0289 0x73c1798315104a 0x1ffc2f1876d020a 0xfb400f87fd0222))) (q (q (w 0x4fc0ee889e828b 0x1643b8817502f2 0x189418a81450226 0x1a2435981cf05e6) (w 0x1db408288250ef2 0xfb408887ff0bc6 0x7c3fe81a104aa 0x5440af4059801a)) (q (w 0x7c0c687fc820b 0x1db20a2c0590ff2 0x80412a85e708ce 0x1ffc1218249051a) (w 0x1fe42ee83ed0222 0x4435810082bf 0x8ac09d810f0d72 0x20943b7882b0d66))))))))) (q (q (q (q (q (q (q (q (w 0x1de434481150ee2 0x1c3f0800d04aa 0x1db4423846f06a6 0x1ffc02c81450bc6) (w 0xfb400f87fd0222 0x406524815e8003 0x178c3b6846f0002 0x1ff402c87f9028a)) (q (w 0x4043b64001803e 0xd2080c7f90bc6 0xdf43f08545004e 0x20ec1fc881b0ab6) (w 0x95441287790d12 0x1a841a98b2f001a 0x178c3b6884708de 0x4443ff8059028a))) (q (q (w 0xd600f87fd07da 0x82435d8383001d 0x2fc4ad82470326 0x58c01a80bb018a) (w 0xd4c350828d0202 0x211c2ee846f0cb2 0x1fe40a285e30eda 0xfb408887ff00b2)) (q (w 0x43fb801f0ffa 0x600f87fd00ee 0x4943eb825515a1 0x15bc28387f7004e) (w 0x1de43ba86b30ec2 0x1ffc02087fb0bc6 0x440083ed0222 0x7040dc81b5001a)))) (q (q (q (w 0x7c3fe80070fc2 0x286c03587f6806b 0x1ff400387e11452 0x1fe45758059803e) (w 0x7c3fe803500d7 0x1ff201ac1c10372 0x7040dc801f00d6 0x1de00f844880d7)) (q (w 0x15c2017c425005d 0x178c3ba8761074a 0x1043fd802f0fae 0x434282812e817f) (w 0x24940b8856f0fee 0x1de43ba86b30ec2 0x1f8405f82550bce 0x1ac02087fb00ee))) (q (q (w 0x6d40dc81c1006a 0x200400f87fd07da 0x249201ac00d0002 0x1ae0ed83b3037a) (w 0x175401380790fad 0x1dd43b0806b0fee 0x1ffc2f387790d66 0x3412a80410ff6)) (q (w 0xfb408880070fc2 0x7c3fe80011002 0x16bc0678cce80d7 0x5c0b5865302b2) (w 0x16429a853b0ff6 0x1f1c46c85d90546 0x4fc2f48c070eda 0x1ff412a806b0ff2))))) (q (q (q (q (w 0x6c40008801003e 0x36a035c035001a 0x5c32985af0ae6 0x1de2ec85350a76) (w 0x3c17980dd0fad 0x118405d80cb1332 0x16409d8c491656 0x1f843b688d900ee)) (q (w 0xfb408880070bd2 0x20040f3801f0ffa 0x3163fc806b0002 0x1fe40068147180d) (w 0x1f1c15180c48203 0x200400f87fd0202 0x1d5a062c0350002 0xbc07480950262))) (q (q (w 0x79c5548067084a 0x26645a580588203 0xbcc2f1876d11b2 0x1f8403b81010fae) (w 0x9443e382a3000e 0x1ff408887f9018a 0x440083ed003e 0x66203bc06b001a)) (q (w 0x1d44007810900c6 0x16842d985b50412 0x3160c181e7026e 0x1dc062811d0f8d) (w 0x6c4006803500d6 0x4400801f0ffa 0x7400d887c806b 0x7606384948037)))) (q (q (q (w 0xc8c17a801b1802 0x3c1d28a0d0102 0xb403380630fae 0x1fec258803500a2) (w 0x1de4344893f0082 0x20045e987770df6 0x7c3fe800d0002 0x2fc5ea87e080a3)) (q (w 0x13340eb853505da 0x49424281570996 0x440083ed0baa 0xaa035c01f0ffa) (w 0xfe43eb89d508da 0xbc2c68591076e 0x35643f08089007a 0x1fdc28382c7000e))) (q (q (w 0x31c24a828f00d6 0x1043fd84b1006a 0x1de4344893f030a 0x20943b7882b1042) (w 0x4443ff8bd30eda 0x34000880107da 0xae028801f0ffa 0x24fc015813b0039)) (q (w 0x1ff40068bd30ef2 0x9c4083401d803e 0x1a2449f88ad1822 0x2172015cbd30ef2) (w 0x6140648689006a 0x7c3fe81f5127e 0x1f5c17782ce807b 0x9c372850d071e)))))) (q (q (q (q (q (w 0x1fdc3388d511546 0x454089810702de 0xfb408887ff007a 0x1bec3b7882b006a) (w 0x7d40c280c90eee 0x24fc24a80070fc2 0x7c3fe8bd30ef2 0x35bc045403d813a)) (q (w 0x5b41388a930772 0xf44568c110056 0x742ad80c7092a 0x24fc34488250ec2) (w 0x1de43b7876d0eea 0xd40c281f517a6 0x4443ff84b1001a 0x1fec00f87fd07da))) (q (q (w 0x7600088010082 0x1f5c43580270375 0x4b41f9402b8fc2 0x16bc2d980470996) (w 0x4dc0c5818f0ab2 0x1754062818303ce 0x1e4015403d8546 0x1f1c01e8255000e)) (q (w 0x175402087fb003a 0x7c3fe81110ffe 0x34000880107da 0x5c5c6802a803b) (w 0x14d432d865308c6 0x31242d7813b00b2 0x20042ec82a3199e 0x236441280070002)))) (q (q (q (w 0x3412a85e90eda 0x4443ff801d0ff2 0xf600f87fd07da 0xaa023c0bb086a) (w 0x1db446c8007030e 0x1fe400682550bd2 0xfb408887ff003a 0xae023801f0ffa)) (q (w 0x5c32980df01b5 0x1f8402c85350056 0x17643b688d9000e 0xf400088010546) (w 0x24fc02387bb0f8e 0xfb408885e90ef2 0x3400e87f904aa 0x2372015c01f0ffa))) (q (q (w 0xfe44cc84630a6a 0x118406e87d705e6 0x3c015813b1656 0xa8c01e80cf0196) (w 0x209402387bb0f8e 0x1de43b687e1127e 0x1ff412a85e9000e 0x340008801003e)) (q (w 0x27ca015c01d0ff2 0x2dda01ec8dd08c6 0xbcc01e85351332 0x312408080bb0fae) (w 0x440083ed0546 0x1f84015801d0ff2 0xf600f87fd000e 0x19c017809502d1))))) (q (q (q (q (w 0x14340c4861a808f 0x195c00b81e90106 0xedc29a84630702 0x334c0a583f907ee) (w 0x4443ff8237051a 0xd4000880107da 0x1a2449f81f5030a 0x20943b7882b0ef2)) (q (w 0x2f4c3bb86fb0eda 0xbcc006801f0ffa 0x1f5c063801d0ff2 0x1f8401e87c7008e) (w 0x7c3fe83ed000e 0xac00e80011002 0x43465e40178276 0x6140fa8bd304f2))) (q (q (w 0x48404a87c701e2 0x1c3f0802f0202 0x4443ff87d700ce 0x200400f87fd07da) (w 0xac00e800d0002 0x16440638cd28057 0x5c17988d9097a 0xac2f1876d104a)) (q (w 0x743fc801f0ffa 0x1764151851a805f 0x118c05d802f0f8e 0x14d42c8881519a6) (w 0x209446c8059097a 0x440085e30eda 0xbcc00f87fd002e 0x600e87f90056)))) (q (q (q (w 0x1fe200bc1b300b9 0x763fd88010016 0x197200fc0010fd1 0x2942e080eb0126) (w 0x21b459f402b8206 0x33ca017c1110c6e 0x4ec266812d0132 0xac3fb85d7092a)) (q (w 0x7d41288111060a 0x1de449f86890602 0x167c2ce806f17a6 0xc14017834b0126) (w 0x40c08880a50636 0x95404c8052805f 0x16842e181830fc2 0x11cc1a5806f0126))) (q (q (w 0x1fdc08180a51702 0x25c201ac1110056 0x1fdc16080990eb6 0x1f8420d80fe807b) (w 0x20840158103007a 0x4445e9876f10f2 0x1ee2015c0350f8e 0xc5c68a4047829a)) (q (w 0x1a7414b8cf10e46 0xdb41248151026e 0xea4292808d1136 0x177c09082b90efa) (w 0x1814181405181a6 0x1f8467880a70d16 0x225c22385c10a3a 0x1762eb8b3480b3))))))) (q (q (q (q (q (q (w 0x1eec031813b0075 0x7d405d8c730472 0x3e403a403b801a 0x1fdc06080498092) (w 0x2fac1a58bf10b8e 0x1041df841b1272 0x1ae006826d0bae 0xec03580990fc1)) (q (w 0x200c108809b021a 0x2f4c3bc893f0d12 0x1043fc818503ea 0x5ea01dc00d04da) (w 0x2643fb87e105ba 0x1a2446c821303b2 0x342f487790eda 0x333c0f982a31396))) (q (q (w 0x114c160871080d7 0x1fdc3f081d9014e 0x25409187d70d3a 0x79c007806301e2) (w 0x6940d5806b04aa 0x2c440c8847308ea 0x16bc10380d70d32 0x1f1c40280d3199e)) (q (w 0x1043fc800d0076 0xee3ff826d0bae 0x19fc0898adb1159 0x7d40a189490ab6) (w 0x1a24359893f04a2 0x2f40618bd30ef2 0x240c3f0841b0092 0x175c02087f90176)))) (q (q (q (w 0x1265e987790d12 0x1eec14681210571 0x1de449f80490e5a 0x1043fc8bd304a2) (w 0x59c3e34049801a 0x1ffc2eb803b0092 0xd840e3403b8082 0x148c04986310922)) (q (w 0x59a020c4010c12 0x236407b404980ba 0x70a02ec7790eda 0x1a9456081471aca) (w 0x9bc33b86b9037e 0x21e418988d90db2 0x1dbc3b68117127e 0x2f4c45680f30ef2))) (q (q (w 0x29c24081f504a2 0x18404a810480d7 0x15442ba858680df 0x1e606f81ca80ef) (w 0x4e2040c2870489 0x4ec0ab815300c6 0x225c2c080e48107 0x33ba044c51d0f86)) (q (w 0x3c045c9ad034e 0xb403180e702fa 0x1f3c0238050811b 0x177c0698133148e) (w 0x1df41568976808f 0x1abc0aa85af0b42 0xc6c04680470492 0x48401280d30bbe))))) (q (q (q (q (w 0x19c06e804c808f 0x21dc546404d877e 0x13440444051822a 0x4340a940898fa6) (w 0x11cc1968840811b 0x2961a880eb13a6 0x23b205fcb750e31 0xa644a440c18b32)) (q (w 0xb4031800e818b 0x6cc08c8180805b 0x15840e686ae818f 0x1f1c24b8cc70546) (w 0x4ec0a940c98ffe 0xa7c27c8c070212 0x178454c80eb051a 0x32e00682510bae))) (q (q (w 0x11d40e481df0079 0x22b4136810d0196 0x9442eb80a70826 0x208443c87790d12) (w 0x19840068bd30ede 0x1ffc06487d70c12 0x3260538564807b 0x5243df40cb801a)) (q (w 0xf2067c2f70186 0x1243e3403d8196 0x12633385d70ffe 0x9b420940cb807a) (w 0x1fdc223806a81af 0x1fe43ff80590752 0xae4146829f0072 0x1de449f868901ae)))) (q (q (q (w 0x340658bd304a2 0x16601e86670242 0x31e0e580c701e1 0x199c02c86150075) (w 0x1fa201ec7e1007a 0x1f8401e8059800e 0x32e1da8c0e807b 0x194c08f81cd02ad)) (q (w 0x198430481df1182 0x19c071805e81af 0x19c2eb80d7083e 0x1fe400f803d024e) (w 0xd2c223830881af 0x218c050829f00d6 0x9b433086090392 0x104c02f8a950902))) (q (q (w 0x9440fa80290fee 0x24fc34488d90f8e 0x35c2f187790eda 0xf4033841f0bae) (w 0xd2a014c01f0ff2 0xd442e080a10126 0x17c3fc406b8cc2 0x2fac0998561198e)) (q (w 0x107c67c86af01a6 0xa8c2ec803d00ce 0x1f8400680590052 0x21f447e82388053) (w 0x3c40ab810d0276 0x7d41288067083e 0x1a2449f8121012a 0xf43e38bd30ef2)))))) (q (q (q (q (q (w 0x143f4405f8052 0x31a002c05f0f8e 0x1764033880501a6 0x59202fc121012a) (w 0x3c456b81a500f2 0x1bc04a8067100a 0x25cc02f83190242 0x59c01e806f012a)) (q (w 0xa409086670bb2 0x1600687e1000a 0x4dc06981af002d 0x5e092848504d2) (w 0x4b40b082db00d9 0xa637e8135060a 0x2cfc06c835f0695 0xc140968067083e))) (q (q (w 0x1ffc3308034807b 0x32400287d70f8e 0xae330802a806b 0xac02fc0970ffd) (w 0x1401a82510fae 0x3400f8005007a 0x127c49840058fc2 0x27a01ac18b0552)) (q (w 0x90c4588aa500fe 0x15ec6244035806a 0xd423a805f198e 0x1640698ccf0b5e) (w 0xd6151800504aa 0x50414a826d0ad1 0x25240fa87ff00d6 0x1b443fb80970ff2)))) (q (q (q (w 0x1a2446c80350f8e 0x1643bc876d127e 0x1412a87f90bd2 0x333c2d08092806b) (w 0x11cc1a581030cc2 0x34c01a837b08ea 0x1cba01ec7ff0f8e 0x25c01e40598d62)) (q (w 0x1f5a01ec00504aa 0x18f46b5802b005e 0x1ae436f81948057 0x200c02c8c81079a) (w 0x1b740658676805f 0xbc13886170d72 0x76c14a83f0805f 0x24fc3ba813d0d4a))) (q (q (w 0x7d412a85eb0ef2 0x19dc2ff86b880b3 0xf3c19f405f8dea 0x17c0178b9b022a) (w 0x24fc3b6814100b2 0x1a3c3b788791042 0x17ac3bc86890ab6 0xac3ff81f504aa)) (q (w 0x1401a84b1007a 0x3400387e90ff6 0x1b4c42e402b8fc2 0x17943bc868903ea) (w 0x328c3fc402f84a6 0x2c02440358ffe 0x2e01580030fd2 0x2a2c44e80410cb9))))) (q (q (q (q (w 0x1a5201ec5d70cbe 0x1742eb87f7166a 0x1ffc01a87e9007a 0x94c2f3802b0006) (w 0x199c01d4003800a 0xa2201dc7e9006b 0x185401a403d9292 0x1c3f4802b0016)) (q (w 0x1ffc146803c8017 0x24fc01587f90006 0x2c12985e70ef2 0x185401d4003800a) (w 0xe01580070006 0x18f4003801d0fd1 0xac00184b10ace 0x2fdc02140038fc2))) (q (q (w 0x106c1df85d70e4e 0x200c1368226800b 0x2fc41f0809b06d2 0xbf2003c5c308b2) (w 0x19a420780050176 0x106c1df85d7000e 0x102a003c6090006 0x175c602866900f6)) (q (w 0xcd2005c417077e 0x213c452800f00c2 0xefc2df860d0786 0x761a582d1082e) (w 0x2292015c41b0351 0x19c11984111232 0xee20b83bf01a6 0x234444e807d11a5)))) (q (q (q (w 0x3e418b403d8bae 0x175c020c41b0e4e 0x106c33082de8087 0x1a024c3bf0fa2) (w 0x1ffc3bc8689127e 0x178c00180430092 0x175c0208002800f 0x142cd8ae88083)) (q (w 0x2aa405d872d051a 0x175c20d80f9081e 0x1f1c1a48003077e 0x24fc00386150082) (w 0xc47985e30ef2 0x28c05c4005801a 0x1f1c3ff82790032 0x1fec20b800b0ff2))) (q (q (w 0xc47980050006 0x183c243804a800f 0x16fc00e8027114a 0x2c20580070832) (w 0x175c00284170932 0x2f02002c003077e 0x106c02a8bf313a6 0x4a2003c5c3077e)) (q (w 0x106c488805500c6 0x340028003077e 0x1401e8034800b 0xd1405840058006) (w 0x141e583ed062e 0x175c20d8bf70e4e 0xcf2005c003077e 0xb64032815b0f82)))))))) (q (q (q (w 0x2c24c80271a0a 0x103c5fb80cd001e 0xefc2eb85e10836 0x1ca005c0050006) (w 0x6dc3ff40198b8e 0x2cc00c87f70ff6 0xc20d800700aa 0x1da003c00b000a)) (q (w 0x2c12005c317185a 0x152c5f980c106de 0x199c57981ef0016 0x33400780b30032) (w 0x106c393840f17ee 0xc1df85d70bc2 0x1f22005c007000a 0xa3439687cb10ae))) (q (q (w 0x166c06086550a6a 0x334007866701ba 0x1de43b6893f11b2 0x102c05d82ed0bca) (w 0x2abc0138ab517ee 0xefc2eb800b082e 0xc003800504aa 0x16006800311e6)) (q (w 0xa003c0a500ad 0x1984003400b8836 0xefc30488d108b2 0xc00587ff000f) (w 0x1423a84730696 0x34c0b9802a8017 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,87),(1,17114497145),(2,140202632470649),(3,9408979007059282010317),(5,140202161963129),(6,52),(9,594283158466672309414565298359),(11,9076838541687533264936),(12,7933059328379652071464),(13,11363739322896838205445),(15,214),(16,65289927318523849020047414),(17,990910679572619397),(18,9372085500763611988040),(19,15369674953),(20,1040457422434017320),(22,9799016488),(23,4464359792957026762758),(24,972895731307700359),(25,1085478022256066600),(26,1148556459619573881),(27,1878070871991164981),(28,93696215411453565665189895),(29,9076766475296462790696),(31,9408812373323179171892),(34,1134973630242267156),(35,42540448223627141602714357477244010536),(38,1098996520874221608),(39,15975425333627510358036),(40,7221171720669131443227399329062953),(41,30528513220555479965835284),(42,1040453574210543748),(51,13490004008),(52,120),(54,1040449724912550020),(55,1085478023396909096),(56,7969961830869526560808),(58,609136020532996767301737037958),(64,9445877019145078702253),(65,70126110045674199662788647),(66,945893789097958189031244677156),(67,17046167607),(68,9445872508951670333652),(69,69521204589664903401627795),(70,1044931881713598501),(71,69823915677937673894011027),(72,1720444884832100399),(74,132506789158952),(75,68725181448245),(76,696341),(81,4381527874628892867554999982809141),(85,968387732828618887),(86,1040457422299242536),(87,76775645023141755679858889),(90,14295408692),(91,1022603762376907489940922572903),(95,77380587593332633128894628),(98,11437553339481138307113),(100,68727597604917),(103,13909308942474554040327),(106,74357424376948135702872105),(112,8458299659199629940524478137540649),(118,571995703734251030155239800965),(119,15385134030717192724530),(120,1044931881580167208),(122,14094924830806597050415),(124,972895731307307048),(125,8523368657783106977924),(126,124828343059151210662387806),(132,11879686184),(133,72846340889406145347780648),(140,95118829854760),(141,30225285519868054475153412),(144,16174686248),(145,132506789388328),(146,128108608659496),(149,132506789404712),(150,128108608430120),(153,100617059360808),(155,127005875298344),(160,11437233557518980292615),(167,1040449724912951336),(170,792724804889280552),(174,61151141169391593562277903632666394665),(176,8560257634635324358696),(190,7932924201695576113192),(191,118209782366374),(203,8486475169636829085879),(206,4686036011199792324653),(207,250089580118323051143631110149),(209,4381532826993512918884513409851445),(214,11437949682641458372661),(226,1697926886896574565),(233,9408812373323178025013),(240,972894627567804456),(241,16443416676),(252,224308895670348),(281,117111478468741),(320,72846340893926240267346056),(328,122106193817088746974535733),(329,9076883578784258318534),(391,62644859323837021561507459522722603028),(409,574473094970082798742581878982),(426,1711436586065436741),(461,124826276897675129070723119),(477,11363649243757330972677),(478,14647120165776485146642),(501,1040449725718405255),(521,11363577188362517667893),(524,16443416628),(542,76775866316508948531298454),(583,74357387060083135437275177),(599,6287861431433450082987026082316294),(673,8620910540316525219484444471476271),(683,945824578020953225473837973548),(689,1144046262788145343),(806,11437553349376742957078),(827,218254266122244),(830,222652312633348),(836,3547445),(855,118210252169382),(857,3547433),(859,17047478477),(860,217707194990636),(862,224854020571180),(865,222657145061452),(866,14942268070955837972498),(885,14094442976435948740702),(893,3514697),(895,1878068121400131634),(942,7464233777429770628539699872514124),(944,3481969),(970,544968543952085012),(986,544758907139085354416674603140),(988,77380624486820780614983845),(999,1107986125325435030),(1010,1040453574143320214),(1040,3416421),(1045,3416445),(1050,98417364869254),(1059,3383679),(1070,93091752470119403814682630),(1078,14563328072),(1084,3416405),(1089,274748717414916102),(1107,1107986125593690175),(1110,544965795038658580),(1114,118209782268051),(1132,3383655),(1135,116010759012502),(1141,1071983720276877513),(1145,122060220833975),(1165,9335097462319832735908),(1166,11437260579666835972134),(1172,4686036011203349119029),(1183,3547447),(1194,1878069769794945077),(1195,1720444882952634419),(1197,127005875339414),(1208,12544240880419607224340),(1234,1477224663142137897),(1249,4686036011202409586741),(1269,572025880273715260),(1279,9445872513900143747260),(1292,222105442885678),(1346,12544276913065118244884),(1364,14295408774),(1367,1040453574143418569),(1407,604183655912936430039030988932),(1425,574473094970082794893887996036),(1430,8523395679932774531204),(1459,972895729294057607),(1501,4686036011203483385912),(1525,9076770979996205965462),(1528,9002984002601856114836),(1536,30829305680793252013326340),(1538,1139528917520589001),(1539,4464391319804625461286),(1556,127008023060627),(1560,139652943814862),(1577,118760477474949),(1602,4237560836368527116421913098799508570543112198),(1666,120960574890117),(1698,11364045560524539576340),(1708,30829748429675369062522886),(1720,11363446580124294914068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x9e45f880a303c5 0x106c07c87fb1552 0x11cc1a58003077e 0x1f1c005800508ea) (w 0x2e0058615006a 0xc6c00182a30031 0x2d45f8400b8016 0x6620c83bf0836)) (q (w 0x1423a84730696 0x572005c00b0006 0x1fec07087f70b8e 0x178400387ff006a) (w 0x1de4359876f0836 0x1dd43b087770df6 0xd2c00c82550bd6 0x2c001847508e6))) (q (q (w 0x19c1404007800a 0x74c051400b812a 0x9c01d87f70f8e 0x30143ff84170bae) (w 0xd2c00180070fae 0x143fd847508e6 0x1f5c20b800a8033 0x11d4239834b000e)) (q (w 0x2e00c8003000a 0x1fdc07080350ff5 0x105c2f5876f004e 0x1c3eb8c050ffe) (w 0x11d4239834b0006 0xfc0058255000a 0xc00387d7082e 0x10541ca84ce800b)))) (q (q (q (w 0x4dc0bf88df0b66 0x1e18585db01a6 0x4dc08588b50059 0xb240cf400b8256) (w 0x9c413b86b88033 0x9d4137811a803b 0x29c20982150736 0x3b421e402783ea)) (q (w 0x107c06980fb0fca 0xae61483050bb6 0xd60f988a712ad 0xee06180bd0ced) (w 0xd1414983a70665 0x3d40bb403d89b6 0x220c10a403f827e 0xc40040418422))) (q (q (w 0x14400400380d2 0x48c05f40438fd2 0x1de40cd804e8093 0x12e03485e50f2a) (w 0x3002027c19d00d1 0x1de449f8c070072 0x1bfa02bc0690bd6 0x9bc1094059891a)) (q (w 0x164108405d83ee 0x1663bc86890ede 0x15c22686c50521 0x24a404e89eb00b2) (w 0x11413c80970776 0x18540fa87790d12 0x1db412885fb0736 0x1f1c03480430bc6))))) (q (q (q (q (w 0x1163fd87f90016 0x20414c80831239 0x48402287ff0cda 0x1de43e3893f04a2) (w 0x1fdc2f1800b0256 0x1402187f90ff6 0x3a005c069003e 0x4c0aa83110232)) (q (w 0x16cc2b1802d0212 0x5fc35788b512b6 0x4dc069814f000e 0x782003c069000a) (w 0x2aa40268aff035a 0x106c1df80f90b86 0x6b4629401380d2 0x4b420f81611646))) (q (q (w 0x1160348067060a 0x25c46ac858d0121 0xe448e804b00ba 0x1a2449f80870132) (w 0x211c3b788790ef2 0x12e03485e30eda 0x12a026c1ad00d1 0x1f8402287d704a2)) (q (w 0x1ffc00387c70026 0x178c3bc893f038a 0x1402187f90fee 0x1a40058567003e) (w 0x2fac047847a800f 0xefc07c8055001e 0x2e2ed80ad0836 0x1a42f180370edd)))) (q (q (q (w 0x442c680268027 0x12ac15d82e507aa 0x29c456810d1236 0x170403482510912) (w 0x2c3f080130ffe 0x1a2443c87c7009a 0x1dbc3b68017127e 0x176c01484850ef2)) (q (w 0x1fe400285e3024a 0x1a4003801f0086 0x222000c001000f 0x12c4000400b8cda) (w 0x1fec09d80328003 0x24fc14c81a3123a 0x1a412885e50ef2 0x1c033801f083e))) (q (q (w 0x232008c01f07da 0x2bfc42e81210246 0x2aa403a85990ff6 0x1a41df80f903c2) (w 0x1fda009c01f0002 0x19b433e80490032 0x4343ff87fb1432 0x104c053826d042a)) (q (w 0x2ec05e80130fc2 0x247411b80390276 0x150c34482990346 0x1c0fa876d11b2) (w 0x1dd43bc893f07da 0x4403482510bca 0xdd43614011803e 0xc94190844b08a2)))))) (q (q (q (q (q (w 0x19f400d801507b2 0x10420980a71432 0xa640678237017a 0x1bec3b788790d12) (w 0x1db446c85430eee 0x1de449f800703ea 0x1a412885e50eea 0x4420d87e110da)) (q (w 0xf62008c01f07da 0xef422783550152 0x9c400e85570076 0x12d405e86ff190a) (w 0x8dc01c847108d2 0xa644e18bbb123a 0x20ac43c868907da 0x23642a188470ede))) (q (q (w 0x1de449f81f50eda 0x17ec12885e50eea 0x44034801f009e 0x10c00f83ed000e) (w 0x1f1c034801f07da 0x91c15887b88023 0x3c409988350f9e 0x177c09080950216)) (q (w 0x1bc069806701d2 0x5606487fe8027 0x1c415887e1008e 0x1fec00981970456) (w 0x7c0008069000a 0x22c0be40178022 0x4c00b8b67005a 0x178c3b680b70ff6)))) (q (q (q (w 0x400283ed000e 0x7c00880d300d2 0x1a400f80051002 0x43368046800f) (w 0x44034801f000a 0x106c3f080150ace 0x4e034801f000e 0x15b43ae84511509)) (q (w 0x29c06483a5061e 0x21e43f087d70bbe 0x14dc3ba87610ede 0x3f4234847108c6) (w 0xc00987fb01a6 0x42f1876d0ff2 0x1a420d841f0022 0x30c2000c01f000e))) (q (q (w 0xb6468283350716 0x3ba001c305155e 0x2f4257860304de 0xa640a08237005e) (w 0x1de449f876f03ea 0x1a400082550bca 0x3c61480d4800f 0x462ef800100ca)) (q (w 0x1f1a009c06500d9 0x1a402187f9018a 0x1de449f83ed0002 0x1a400082550bca) (w 0x2ac47582ea802b 0x2cb421e86b7072a 0x107c00480d107d6 0x1932004c3050bb6))))) (q (q (q (q (w 0x24fc01e843d0176 0xc18285db0ef2 0x240098c29001e 0xe0348005083e) (w 0xa643f284630109 0x2bc3fb804d022a 0x1de449f80030ff6 0x1db4423876f1042)) (q (w 0x107c00082550bca 0x543e38069000a 0xe03480051002 0x9543ff89550fc1) (w 0x263b780690002 0xc411980110041 0x34c115841f077e 0x9405b87f8801f))) (q (q (w 0x34c20f831b0012 0x17943b68003001e 0x1a40008255000a 0xac03480051002) (w 0xe03480050006 0xfb403480070085 0x1fec00587f6800f 0x1e00387c68013)) (q (w 0x2aa43da802301d1 0xc45f586b71862 0x177c20d83bf11e6 0x35144ff400b81a6) (w 0x412a86eb006a 0xaf44d2400f80d2 0x1af400781f90742 0x1fdc02d87f9007e)))) (q (q (w 0x1446b8805d0012 0x177c3fd866d0132 0x1a24359800701a6 0x23643b788210ef2) (w 0x1ddc37d876d108e 0x1a400082550bca 0x1fda004c0030fae 0x240538053091e)) (q (w 0x1f5c3ff800b0fc2 0x1c2ef8003000a 0x412a83ed0086 0x1f8403480c900d2) (w 0xc03480050016 0x6801f000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h52 h58 h59 h64 h76 h80 h92 h96
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4140 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u121 Z1265 121),Z2205,(R u57 Z3117 57)⟩,⟨Z406,Z1533,(R u57 Z2490 57),Z3328⟩,⟨(R (R u14 Z695 14) u16 16),Z1797,Z2698,Z3665⟩,⟨(R Z1039 u92 92),(R u37 Z1972 37),Z2906,Z3870⟩⟩,⟨⟨(R u65 Z64 65),(R Z1336 u92 92),(R u76 Z2259 76),(R Z3183 u58 58)⟩,⟨Z469,(R u96 Z1584 96),Z2583,Z3496⟩,⟨Z921,(R (R Z1842 u44 44) u52 52),Z2792,Z3721⟩,⟨(R u85 Z1103 85),(R u8 Z2024 8),(R u121 Z2934 121),Z4017⟩⟩,⟨⟨(R u65 Z117 65),Z1384,(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z528,Z1726,Z2626,Z3540⟩,⟨Z944,(R u37 Z1879 37),Z2823,Z3786⟩,⟨(R u21 Z1144 21),(R u121 Z2096 121),(R u121 Z2977 121),Z4049⟩⟩,⟨⟨Z177,Z1470,(R (R Z2381 u78 78) u112 112),(R u96 Z3294 96)⟩,⟨(R u76 Z600 76),Z1758,Z2682,Z3613⟩,⟨Z981,(R u101 Z1933 101),(R Z2855 u117 117),Z3829⟩,⟨(R u8 Z1198 8),Z2164,Z3052,(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1277 121),Z2214,(R u121 Z3132 121)⟩,⟨Z429,Z1544,Z2541,Z3339⟩,⟨(R (R u15 Z748 15) u16 16),Z1801,Z2765,Z3680⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),Z2911,Z3875⟩⟩,⟨⟨(R u65 Z69 65),(R Z1340 u92 92),(R u76 Z2269 76),Z3199⟩,⟨Z479,Z1597,Z2590,Z3505⟩,⟨Z925,Z1847,Z2796,Z3763⟩,⟨(R u85 Z1109 85),Z2049,(R u121 Z2938 121),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1391 u92 92),Z2335,(R Z3237 u59 59)⟩,⟨Z532,Z1732,Z2641,Z3564⟩,⟨Z956,(R u101 Z1895 101),(R Z2832 u53 53),Z3792⟩,⟨(R u85 Z1159 85),(R u121 Z2109 121),(R u121 Z2981 121),Z4057⟩⟩,⟨⟨(R Z190 u72 72),(R u85 Z1488 85),(R u15 Z2398 15),Z3301⟩,⟨(R (R u76 Z615 76) u92 92),(R Z1762 u97 97),Z2686,Z3639⟩,⟨(R Z988 u81 81),(R u101 Z1937 101),Z2862,Z3841⟩,⟨(R u96 Z1217 96),Z2168,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4124 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R Z1310 u58 58),Z2220,(R u121 Z3144 121)⟩,⟨(R u65 Z441 65),Z1566,Z2560,Z3410⟩,⟨Z896,Z1811,Z2769,Z3708⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u57 Z2926 57),Z3879⟩⟩,⟨⟨Z88,Z1355,(R u37 Z2281 37),Z3205⟩,⟨(R u76 Z499 76),(R u96 (R u80 Z1642 80) 96),Z2594,Z3512⟩,⟨Z929,Z1856,(R Z2803 u117 117),Z3774⟩,⟨Z1129,(R u57 Z2067 57),(R u121 Z2942 121),Z4033⟩⟩,⟨⟨Z141,Z1398,(R u14 Z2347 14),Z3258⟩,⟨(R u76 Z547 76),Z1749,Z2674,Z3570⟩,⟨Z967,(R u37 Z1907 37),Z2840,Z3817⟩,⟨(R u85 Z1170 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3028 121),Z4063⟩⟩,⟨⟨Z292,Z1507,(R u15 Z2402 15),Z3317⟩,⟨(R u15 (R u14 Z622 14) 15),Z1771,Z2690,Z3649⟩,⟨(R Z1011 u52 52),Z1957,(R (R Z2884 u52 52) u64 64),Z3860⟩,⟨(R u96 Z1226 96),Z2188,(R Z3101 u92 92),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1314 u58 58),Z2252,Z3178⟩,⟨Z455,(R u15 Z1572 15),(R Z2566 u58 58),Z3488⟩,⟨Z903,(R Z1817 u97 97),(R Z2777 u53 53),Z3715⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z2930 121),Z3883⟩⟩,⟨⟨(R u1 Z102 1),(R Z1365 u59 59),(R u101 Z2310 101),Z3209⟩,⟨(R Z510 u78 78),(R u96 (R Z1654 u92 92) 96),(R (R Z2615 u52 52) u59 59),Z3521⟩,⟨(R Z934 u81 81),Z1868,Z2812,Z3780⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),(R u121 Z2973 121),Z4042⟩⟩,⟨⟨Z157,(R u21 Z1452 21),Z2372,Z3262⟩,⟨(R Z564 u79 79),Z1753,Z2678,Z3578⟩,⟨Z971,(R u37 Z1912 37),Z2850,Z3825⟩,⟨(R u8 Z1188 8),(R (R Z2143 u44 44) u58 58),(R u121 Z3038 121),Z4106⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R u14 Z1519 14),(R (R Z2431 u79 79) u112 112),Z3322⟩,⟨(R u14 Z677 14),Z1782,Z2694,Z3656⟩,⟨(R Z1015 u52 52),(R u37 Z1961 37),Z2891,Z3864⟩,⟨(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3105,(R (R Z4134 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1268 121),Z2207,(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),(R u96 Z1537 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3331⟩,⟨(R (R u14 Z697 14) u16 16),Z1798,Z2699,Z3668⟩,⟨(R Z1040 u92 92),(R u37 Z1973 37),Z2907,Z3871⟩⟩,⟨⟨(R u65 Z65 65),(R Z1337 u92 92),Z2263,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u14 Z476 14),(R u96 Z1586 96),Z2586,Z3498⟩,⟨Z922,(R (R Z1843 u44 44) u52 52),Z2793,Z3722⟩,⟨(R u85 Z1106 85),(R u8 Z2027 8),(R u121 Z2935 121),Z4022⟩⟩,⟨⟨(R u65 Z118 65),(R Z1388 u92 92),(R u101 Z2320 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z529 15),Z1727,Z2627,Z3560⟩,⟨Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z3787⟩,⟨Z1154,(R u121 Z2100 121),(R u121 Z2978 121),Z4053⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1475 85),Z2382,Z3295⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1759 u97 97),Z2683,Z3620⟩,⟨Z982,(R u101 Z1934 101),(R Z2856 u117 117),Z3830⟩,⟨(R u8 Z1201 8),Z2165,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1288,Z2217,(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),(R Z1551 u78 78),Z2547,Z3341⟩,⟨(R (R u15 Z749 15) u16 16),Z1808,Z2766,Z3701⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2923 57),Z3876⟩⟩,⟨⟨(R u65 Z70 65),Z1341,(R Z2270 u112 112),Z3200⟩,⟨(R u76 Z488 76),(R Z1605 u79 79),Z2591,Z3506⟩,⟨Z926,Z1848,Z2797,Z3765⟩,⟨(R u85 Z1111 85),(R (R Z2059 u72 72) u112 112),(R u121 Z2939 121),Z4026⟩⟩,⟨⟨(R u65 Z129 65),(R Z1392 u92 92),(R u14 Z2336 14),Z3246⟩,⟨(R u76 Z541 76),(R Z1734 u33 33),Z2642,Z3566⟩,⟨(R Z957 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837,Z3810⟩,⟨(R u85 Z1166 85),Z2117,(R u121 Z2982 121),Z4058⟩⟩,⟨⟨Z247,Z1496,Z2399,(R u96 Z3303 96)⟩,⟨Z618,(R Z1763 u97 97),Z2687,Z3641⟩,⟨Z989,(R u101 Z1939 101),Z2863,Z3854⟩,⟨(R u96 Z1219 96),Z2169,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1311 u58 58),Z2221,(R u121 Z3150 121)⟩,⟨(R u65 Z443 65),(R u15 Z1569 15),(R (R Z2562 u52 52) u58 58),Z3458⟩,⟨Z897,(R Z1812 u97 97),Z2770,Z3710⟩,⟨Z1076,(R u101 Z1996 101),(R u57 Z2927 57),Z3880⟩⟩,⟨⟨(R u1 Z90 1),Z1358,(R u37 Z2284 37),Z3206⟩,⟨(R u76 Z500 76),(R u96 (R u80 Z1646 80) 96),Z2606,Z3515⟩,⟨(R Z930 u81 81),Z1865,(R Z2804 u117 117),Z3775⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),(R u121 Z2943 121),Z4034⟩⟩,⟨⟨(R u8 Z148 8),Z1403,(R u14 Z2348 14),Z3259⟩,⟨(R u76 Z548 76),Z1750,Z2675,Z3572⟩,⟨Z968,(R u37 Z1908 37),Z2841,Z3820⟩,⟨(R u85 Z1171 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3029 121),Z4064⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R u14 Z1510 14),Z2420,Z3318⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1773,Z2691,Z3651⟩,⟨(R Z1012 u52 52),Z1958,(R (R Z2885 u52 52) u64 64),Z3861⟩,⟨Z1235,(R (R Z2191 u44 44) u59 59),(R Z3102 u92 92),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1319,(R u76 Z2253 76),(R (R Z3179 u58 58) u64 64)⟩,⟨Z459,(R u15 Z1573 15),(R (R Z2567 u52 52) u58 58),Z3489⟩,⟨(R Z906 u17 17),Z1818,(R Z2778 u53 53),Z3716⟩,⟨(R u21 Z1081 21),Z2011,(R u121 Z2931 121),Z3884⟩⟩,⟨⟨(R u1 Z103 1),(R Z1366 u59 59),(R u101 Z2311 101),Z3210⟩,⟨Z512,Z1712,(R (R Z2616 u52 52) u59 59),Z3524⟩,⟨Z936,Z1869,Z2813,Z3782⟩,⟨(R u21 Z1141 21),(R u57 Z2083 57),(R u121 Z2974 121),Z4043⟩⟩,⟨⟨(R u8 Z160 8),(R u21 Z1456 21),(R (R Z2377 u78 78) u112 112),Z3263⟩,⟨(R u80 (R u76 Z592 76) 80),Z1754,Z2679,Z3579⟩,⟨Z972,(R u37 Z1913 37),Z2851,Z3826⟩,⟨Z1189,Z2150,(R u121 Z3039 121),Z4107⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R u14 Z1520 14),(R (R Z2432 u79 79) u112 112),Z3323⟩,⟨(R u14 Z681 14),Z1785,Z2695,Z3658⟩,⟨Z1019,(R u37 Z1969 37),Z2892,Z3865⟩,⟨(R u57 Z1248 57),(R Z2196 u59 59),(R u57 Z3106 57),(R (R Z4137 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 Z1271 121),Z2209,(R u57 Z3124 57)⟩,⟨(R u1 Z414 1),(R u96 Z1539 96),(R u121 Z2516 121),Z3333⟩,⟨(R u15 Z744 15),Z1799,Z2753,Z3670⟩,⟨(R Z1041 u92 92),(R u37 Z1974 37),Z2909,Z3873⟩⟩,⟨⟨(R u65 Z66 65),(R Z1338 u92 92),(R u76 Z2264 76),Z3187⟩,⟨(R u14 Z477 14),(R u96 Z1588 96),Z2588,Z3500⟩,⟨Z923,(R (R Z1844 u44 44) u52 52),Z2794,Z3724⟩,⟨(R u85 Z1107 85),(R u8 Z2030 8),(R u121 Z2936 121),Z4023⟩⟩,⟨⟨(R u65 Z125 65),(R Z1389 u92 92),Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z530 15),Z1728,Z2630,Z3561⟩,⟨Z946,(R u101 Z1889 101),(R Z2829 u53 53),Z3789⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R u121 Z2979 121),Z4054⟩⟩,⟨⟨(R u76 Z182 76),(R u85 Z1478 85),Z2394,(R u96 Z3297 96)⟩,⟨(R u80 (R u76 Z604 76) 80),(R Z1760 u97 97),Z2684,Z3632⟩,⟨(R Z983 u81 81),(R u101 Z1935 101),(R Z2858 u117 117),Z3833⟩,⟨(R u96 Z1213 96),Z2166,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1296,Z2218,(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),Z1553,Z2548,Z3399⟩,⟨Z883,Z1809,Z2767,Z3704⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R u57 Z2924 57),Z3877⟩⟩,⟨⟨(R u65 Z71 65),Z1346,Z2276,Z3202⟩,⟨(R u76 Z489 76),(R u96 (R u80 Z1635 80) 96),Z2592,Z3508⟩,⟨Z927,Z1850,Z2799,Z3769⟩,⟨(R u85 Z1112 85),(R (R Z2061 u72 72) u112 112),(R u121 Z2940 121),Z4027⟩⟩,⟨⟨(R u65 Z130 65),Z1393,(R u14 Z2339 14),Z3252⟩,⟨(R u76 Z542 76),(R Z1735 u33 33),Z2644,Z3568⟩,⟨(R Z959 u17 17),Z1905,Z2838,Z3811⟩,⟨(R u85 Z1168 85),Z2124,(R u121 Z3026 121),Z4061⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1500,(R u15 Z2400 15),(R u96 Z3305 96)⟩,⟨(R u15 (R u14 Z619 14) 15),Z1765,Z2688,Z3644⟩,⟨Z990,(R u101 Z1940 101),(R (R Z2880 u52 52) u64 64),Z3858⟩,⟨Z1221,Z2170,Z3099,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1312 u58 58),Z2222,Z3158⟩,⟨(R u65 Z446 65),(R u15 Z1570 15),(R (R Z2563 u52 52) u58 58),Z3465⟩,⟨Z898,(R Z1813 u97 97),Z2771,Z3712⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),(R u57 Z2928 57),Z3881⟩⟩,⟨⟨(R u1 Z91 1),(R Z1363 u59 59),(R u37 Z2287 37),Z3207⟩,⟨(R u76 Z501 76),(R u96 (R u80 Z1648 80) 96),Z2607,Z3517⟩,⟨(R Z932 u81 81),Z1866,Z2806,Z3776⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),(R u121 Z2944 121),Z4038⟩⟩,⟨⟨Z151,Z1409,(R u14 Z2349 14),Z3260⟩,⟨Z554,Z1751,Z2676,Z3574⟩,⟨Z969,(R u37 Z1910 37),Z2842,Z3821⟩,⟨Z1180,(R (R Z2141 u44 44) u58 58),(R u121 Z3036 121),Z4103⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u14 Z1517 14),Z2425,Z3319⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1774,Z2692,Z3652⟩,⟨(R Z1013 u52 52),(R u37 Z1959 37),Z2886,Z3862⟩,⟨(R u57 Z1239 57),(R (R Z2193 u44 44) u59 59),(R Z3103 u92 92),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1331,Z2257,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u14 Z465 14),(R u96 Z1580 96),Z2579,Z3491⟩,⟨(R Z908 u17 17),Z1822,Z2790,Z3718⟩,⟨(R u21 Z1083 21),Z2017,(R u121 Z2932 121),Z3885⟩⟩,⟨⟨(R u1 Z104 1),(R Z1367 u59 59),(R u101 Z2313 101),Z3211⟩,⟨(R u15 Z524 15),Z1723,(R (R Z2618 u52 52) u59 59),Z3525⟩,⟨Z941,Z1870,Z2814,Z3783⟩,⟨(R u21 Z1142 21),(R Z2086 u33 33),(R u121 Z2975 121),Z4046⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1458 21),(R (R Z2378 u78 78) u112 112),Z3291⟩,⟨(R u80 (R u76 Z596 76) 80),Z1755,Z2680,Z3589⟩,⟨Z979,Z1931,Z2852,Z3827⟩,⟨(R u8 Z1194 8),Z2152,(R u121 Z3040 121),Z4112⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),(R u96 Z1527 96),(R (R Z2433 u79 79) u112 112),Z3325⟩,⟨(R u14 Z688 14),(R Z1788 u33 33),Z2696,Z3661⟩,⟨(R Z1036 u92 92),(R u37 Z1970 37),Z2898,Z3866⟩,⟨(R u57 Z1251 57),Z2197,(R u57 Z3111 57),(R (R Z4138 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4147,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u121 Z1274 121),Z2211,(R Z3129 u53 53)⟩,⟨(R u1 Z420 1),(R u96 Z1541 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3337⟩,⟨(R (R u15 Z747 15) u16 16),Z1800,Z2764,Z3675⟩,⟨(R u21 Z1044 21),Z1983,Z2910,Z3874⟩⟩,⟨⟨(R u65 Z67 65),Z1339,(R u76 Z2265 76),Z3193⟩,⟨(R u14 Z478 14),Z1592,Z2589,Z3501⟩,⟨Z924,Z1846,Z2795,Z3756⟩,⟨(R u85 Z1108 85),Z2043,(R u121 Z2937 121),Z4024⟩⟩,⟨⟨(R u65 Z127 65),(R Z1390 u92 92),Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z531 15),Z1729,Z2639,Z3563⟩,⟨Z954,(R u101 Z1891 101),(R Z2830 u53 53),Z3791⟩,⟨(R u85 Z1157 85),(R u121 Z2106 121),(R u121 Z2980 121),(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨(R u76 Z187 76),(R u85 Z1482 85),(R u15 Z2395 15),(R u96 Z3299 96)⟩,⟨(R u80 (R u76 Z609 76) 80),(R Z1761 u97 97),Z2685,Z3635⟩,⟨(R Z985 u81 81),(R u101 Z1936 101),Z2859,Z3835⟩,⟨Z1215,Z2167,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1305,Z2219,(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),(R u15 Z1565 15),Z2551,Z3408⟩,⟨Z894,Z1810,Z2768,Z3707⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R u57 Z2925 57),Z3878⟩⟩,⟨⟨Z87,Z1353,(R u37 Z2278 37),Z3204⟩,⟨Z495,(R u96 (R u80 Z1640 80) 96),Z2593,Z3509⟩,⟨Z928,Z1853,(R Z2802 u117 117),Z3773⟩,⟨Z1128,Z2064,(R u121 Z2941 121),Z4032⟩⟩,⟨⟨Z139,Z1396,Z2346,Z3257⟩,⟨(R u76 Z546 76),(R Z1737 u33 33),Z2646,Z3569⟩,⟨(R Z962 u17 17),(R u37 Z1906 37),Z2839,Z3816⟩,⟨(R u85 Z1169 85),Z2135,(R u121 Z3027 121),Z4062⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R u14 Z1506 14),(R u15 Z2401 15),(R u96 Z3308 96)⟩,⟨(R u15 (R u14 Z621 14) 15),Z1770,Z2689,Z3645⟩,⟨Z992,(R u101 Z1941 101),(R (R Z2881 u52 52) u64 64),Z3859⟩,⟨(R u96 Z1223 96),Z2183,(R Z3100 u92 92),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1313 u58 58),Z2251,Z3168⟩,⟨(R u65 Z447 65),Z1571,(R (R Z2565 u52 52) u58 58),Z3467⟩,⟨Z901,(R Z1814 u97 97),(R Z2776 u53 53),Z3713⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3882⟩⟩,⟨⟨(R u1 Z92 1),(R Z1364 u59 59),(R u101 Z2304 101),Z3208⟩,⟨Z505,(R u96 (R u80 Z1652 80) 96),Z2610,Z3519⟩,⟨(R Z933 u81 81),Z1867,Z2811,Z3778⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R u121 Z2945 121),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u8 Z153 8),(R u21 Z1449 21),Z2361,Z3261⟩,⟨Z558,Z1752,Z2677,Z3577⟩,⟨Z970,(R u37 Z1911 37),Z2849,Z3823⟩,⟨Z1182,(R Z2142 u58 58),(R u121 Z3037 121),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z300,Z1518,(R (R Z2430 u79 79) u112 112),Z3321⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1775,Z2693,Z3653⟩,⟨(R Z1014 u52 52),(R u37 Z1960 37),Z2889,Z3863⟩,⟨(R u57 Z1242 57),(R (R Z2194 u44 44) u59 59),(R Z3104 u92 92),(R (R Z4133 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1335 u92 92),(R u76 Z2258 76),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u14 Z466 14),(R u96 Z1583 96),Z2580,Z3495⟩,⟨Z920,(R (R Z1839 u44 44) u52 52),Z2791,Z3719⟩,⟨(R u21 Z1085 21),Z2023,(R u121 Z2933 121),Z3886⟩⟩,⟨⟨(R u65 Z116 65),Z1381,(R u101 Z2316 101),Z3227⟩,⟨(R u15 Z525 15),Z1724,(R (R Z2619 u52 52) u59 59),Z3539⟩,⟨Z943,(R u37 Z1873 37),Z2815,Z3784⟩,⟨(R u21 Z1143 21),(R u121 Z2093 121),(R u121 Z2976 121),Z4047⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1461 21),(R (R Z2379 u78 78) u112 112),Z3292⟩,⟨(R u80 (R u76 Z598 76) 80),Z1757,Z2681,Z3591⟩,⟨Z980,(R u101 Z1932 101),(R Z2853 u117 117),Z3828⟩,⟨Z1195,Z2161,(R u121 Z3041 121),Z4113⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u96 Z1530 96),Z2488,Z3327⟩,⟨(R (R u14 Z694 14) u16 16),Z1796,Z2697,Z3663⟩,⟨(R Z1037 u92 92),(R u37 Z1971 37),Z2900,Z3868⟩,⟨(R Z1256 u17 17),Z2201,(R u57 Z3112 57),(R (R Z4139 u48 48) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
