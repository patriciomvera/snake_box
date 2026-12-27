import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (lf 87045020344130017658339344) (lf 35738356244511) (lf 140202699612375)) (node (node (lf 110512261111941) (lf 3482023) (lf 110512261111941) (lf 110512261111941)) (lf 3288670217) (lf 1613893) (lf 68726792429645)) (node (node (lf 12147925139) (lf 98966650126366) (lf 12147925139) (lf 12147925139)) (lf 97318390276241) (lf 6375989319) (lf 17249018041)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703145) (lf 2040023) (lf 1157563659344150720))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 106115691405495) (lf 15101321437)) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532079) (lf 56630687948871) (lf 140203773452463)) (node (node (lf 47830433718279) (lf 117659019165736) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 8781650092566125265038) (lf 68726792364093)) (node (node (lf 6936696433977169445004) (lf 138553901154406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819341499) (lf 14967087323) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3293523) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 7084410014100092207262) (lf 130307497435301)) (node (node (lf 97317584773257) (lf 126453501706256) (lf 97317584773257) (lf 97317584773257)) (lf 15906218149) (lf 5436416009) (lf 2056439)) (node (node (lf 100615985488007) (lf 139650057355316) (lf 100615985488007) (lf 100615985488007)) (lf 9002839869819446395028) (lf 1008921229322158224) (lf 9445872510601273245884)) (node (lf 122606352326807) (lf 35738221977629) (lf 123709890977949) (lf 3293467))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 106115691323553) (lf 1108016365720846502)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 6241755205) (lf 2072821)) (node (node (lf 10805780617) (lf 1572928) (lf 10805780617) (lf 10805780617)) (lf 135802505322663) (lf 1810581) (lf 9445881521099197104318)) (node (lf 18144022437905) (lf 139100906021021) (lf 69825498701915) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 69823350956087) (lf 122609976598687)) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 15369576645) (lf 139104127590605)) (node (node (lf 12147957909) (lf 117658348077086) (lf 12147957909) (lf 12147957909)) (lf 864788446912544912) (lf 7449731087) (lf 8389615707)) (node (node (lf 51129505521685) (lf 126458870415456) (lf 51129505521685) (lf 51129505521685)) (lf 136901614280873) (lf 2040033) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (lf 8265006124671490523280) (lf 106115691372703) (lf 15101206689)) (node (node (lf 96217938927759) (lf 3506559) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 113812943986823) (lf 139654017433774)) (node (node (lf 47832447049751) (lf 1376296) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 2080894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325083) (lf 14967070875) (lf 3227925))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 9371810785588483047582) (lf 1099004218327990436)) (node (node (lf 7674638256168252850316) (lf 85772107743256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 13490512009) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036711974) (lf 5839151123) (lf 1720444884832075838)) (node (lf 122606218076311) (lf 68723839311901) (lf 15101305037) (lf 3293473))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 141300197728441) (lf 9076870067985174806694)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 15906513101) (lf 2007221)) (node (node (lf 10404369013426501156891) (lf 117661166649416) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9076626847213796245654) (lf 52232641372183) (lf 141304359002337)) (node (lf 53328528793617) (lf 106115557073053) (lf 69825498701903) (lf 3211569)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (lf 106113677910161) (lf 69823216705591) (lf 8265145767599913156766)) (node (node (lf 7379454317793767399556) (lf 3506553) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 792726454291169416) (lf 13758931077) (lf 138554371768492)) (node (node (lf 12147925125) (lf 1294366) (lf 12147925125) (lf 12147925125)) (lf 3691421747) (lf 16040730831) (lf 17114833147)) (node (node (lf 88521223397525) (lf 139653010145376) (lf 88521223397525) (lf 88521223397525)) (lf 9150449853405433594008) (lf 2039961) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894308389) (lf 140200686117023) (lf 194620404039779)) (node (node (lf 113810124955783) (lf 86871082516496) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 127007486173319) (lf 811091)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 1387141674136010772) (lf 12396576851988690042896) (lf 141304224653533)) (node (lf 52231030448159) (lf 9224227824150620029082) (lf 68725987057755) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (lf 1026919682631049348) (lf 35738356260897) (lf 6912794663)) (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 181425459019852) (lf 1859763)) (node (node (lf 18143619768341) (lf 136351656640566) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 1728659) (lf 141304358985919)) (node (lf 8191210140627843104918) (lf 68723570745373) (lf 139103322218653) (lf 3309861))) (node (node (node (lf 92918464454791) (lf 3457383) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 141300197695665) (lf 8121016393)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605737) (lf 15906611405) (lf 17114783975)) (node (node (lf 120407194837147) (lf 1638472) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 1540282755446259734) (lf 141304224751841)) (node (lf 53328528777241) (lf 139100905971885) (lf 69825364418639) (lf 3506485)))) (node (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 69823216672799) (lf 1585320401457348688)) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (lf 483373) (lf 1630279) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 98967321215016) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 13893165199) (lf 17114816699)) (node (node (lf 103914386186389) (lf 138553766936676) (lf 103914386186389) (lf 103914386186389)) (lf 4228358203) (lf 6376087635) (lf 3514795))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (lf 99517413531813) (lf 105015642808479) (lf 59930162520101)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (lf 11879686285) (lf 1646665) (lf 2056437)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 123709085556881) (lf 9445872513900345131196)) (node (lf 88521357615247) (lf 68723839311931) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 22541666164743) (lf 22541666164743)) (lf 56628540153895) (lf 1441187618913386528) (lf 131407143526599)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 14631420108) (lf 16712114405)) (node (node (lf 1261025489527685128) (lf 117660629778496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107859607) (lf 1810643) (lf 140204578824383)) (node (lf 1318945) (lf 106115557187741) (lf 139103053652125) (lf 3424553))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 9445602264933595545760) (lf 8120999977)) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 1695823) (lf 16577781943)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 122609976533143) (lf 1157564759124410592)) (node (lf 35736342700049) (lf 9298023808194401697964) (lf 140202833862871) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 155655) (lf 155655)) (lf 87046201075363972919820304) (lf 69823350956091) (lf 122610245099679)) (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 1459208065542299652) (lf 68726792429613)) (node (node (lf 99516339658901) (lf 100066161770526) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 7449731143) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 1761433) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 106115691405471) (lf 15101321377)) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12483674284) (lf 56630687883271) (lf 131407143362735)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 1712209) (lf 1711436586065690716)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107355) (lf 16846135515) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3342675) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 9371810785588751548590) (lf 1099008066820260036)) (node (node (lf 6493974569610265067656) (lf 1179664) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 12101424440460528091144) (lf 2023651)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (lf 9002857884217955877012) (lf 1008921229187940496) (lf 2089087)) (node (lf 122606352326799) (lf 68723839311925) (lf 16980353243) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (lf 96218610196615) (lf 141300197744817) (lf 1071983720075411622)) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 7315497029) (lf 16980549813)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 1613973) (lf 9445881518900173848766)) (node (lf 35736342749209) (lf 106115557138605) (lf 53332690001999) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 35738356146207) (lf 140202699579551)) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121808009) (lf 13490495621) (lf 139104127590573)) (node (node (lf 99516339626117) (lf 123155906297886) (lf 99516339626117) (lf 99516339626117)) (lf 864788446912512144) (lf 100949364644900102929432590) (lf 8389615675)) (node (node (lf 51131384569877) (lf 1835104) (lf 51131384569877) (lf 51131384569877)) (lf 106115288604825) (lf 1843353) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 140200686117047) (lf 17248821409)) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (lf 3288702989) (lf 127008023060679) (lf 1007715)) (node (node (lf 47832446984199) (lf 136350717116456) (lf 47832446984199) (lf 47832446984199)) (lf 1387141674136125476) (lf 44535388905489) (lf 141304224768237)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16845889723) (lf 16846119067) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 9371806279240076607646) (lf 9003074083391570215076)) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 13490495625) (lf 2056403)) (node (node (lf 7896026202252887867526) (lf 125356540198966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036711958) (lf 1522266157846519826) (lf 1720444884831944766)) (node (lf 122608365592731) (lf 33538661785629) (lf 16980386013) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774343) (lf 106115557105825) (lf 8121016421)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715618958) (lf 14832738501) (lf 17114800375)) (node (node (lf 10404369013426501148690) (lf 123158724870216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653869361651826838) (lf 1540282755446358086) (lf 141304359002305)) (node (lf 53330676293663) (lf 139101174472877) (lf 69825498701855) (lf 3375413)))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (lf 123705863954577) (lf 69823216705567) (lf 9371950412022486253726)) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (lf 828755251310133384) (lf 125907840311429) (lf 130307430383788)) (node (node (lf 6641530511650192507012) (lf 136350046027806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 14027448463) (lf 16980599003)) (node (node (lf 103914654638235) (lf 126459138850916) (lf 103914654638235) (lf 103914654638235)) (lf 9150418326558640242840) (lf 16711950537) (lf 3350935))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 105015911309471) (lf 15504023779)) (node (node (lf 113811198828687) (lf 92368640737296) (lf 113811198828687) (lf 113811198828687)) (lf 7315365933) (lf 127008023044231) (lf 679987)) (node (node (lf 87421443301511) (lf 105565196386356) (lf 87421443301511) (lf 87421443301511)) (lf 103915996995749) (lf 114912858284177) (lf 141304224653501)) (node (lf 86441664369572614550798358) (lf 1548349) (lf 53332555816989) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 1441187619047702576) (lf 56631493189671)) (node (node (lf 82814444134824463330082835) (lf 109961363914776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 1695949) (lf 1728691)) (node (node (lf 13745439023113) (lf 138550679928886) (lf 13745439023113) (lf 13745439023113)) (lf 101717107957927) (lf 14698602707) (lf 141304358887647)) (node (lf 8191210140627843104910) (lf 95507501207548606221221916) (lf 16980353229) (lf 3211559))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (lf 819750800968704134) (lf 141300197630113) (lf 8121016361)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 14832738445) (lf 17114783959)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 14967038151) (lf 141304224751809)) (node (lf 35736342732817) (lf 139100905971869) (lf 69825364418591) (lf 3522869)))) (node (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (lf 106113677893777) (lf 96111964126363120197550110) (lf 1585320401457348640)) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (lf 163831125229612) (lf 47834058006599) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 100066832859176) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 16040845519) (lf 1144052860663316666)) (node (node (lf 103914386186381) (lf 139653278580836) (lf 103914386186381) (lf 103914386186381)) (lf 4094124083) (lf 6376087579) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (lf 95119098552453) (lf 140200551833775) (lf 13134568224772871192612)) (node (node (lf 82209907356971112272592904) (lf 109960827043856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 15906250925) (lf 5436416071) (lf 2007267)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 6936804533563976614036) (lf 123709085524113) (lf 9445872513900345000124)) (node (lf 105014166282395) (lf 33539064504349) (lf 68725718491165) (lf 3522841))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 106115691421873) (lf 127008828350631)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 11879702671) (lf 1679437) (lf 2040053)) (node (node (lf 1261025489527668744) (lf 123158187999296) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642841255) (lf 1728709) (lf 9445881521099734106334)) (node (lf 18144022470681) (lf 139101174472891) (lf 9298167940976811278492) (lf 3162411))) (node (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 9445602264933595480224) (lf 6778593321)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 5436465223) (lf 16577650871)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 9076798001593970114710) (lf 1157564759124410560)) (node (lf 53328528744465) (lf 9298023808194401632412) (lf 140202833862863) (lf 3473719))))) (node (node (node (node (node (lf 141838207991812) (lf 3211583) (lf 141838207991812) (lf 141838207991812)) (lf 88521357631641) (lf 35738356211759) (lf 140202699612319)) (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 13758963909) (lf 68726792233005)) (node (node (lf 10537345173) (lf 105563719991326) (lf 10537345173) (lf 10537345173)) (lf 106114751733905) (lf 5302181903) (lf 2056315)) (node (node (lf 33537319477275) (lf 139652339056726) (lf 33537319477275) (lf 33537319477275)) (lf 136902151184565) (lf 15101255881) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (lf 8264866511433774596240) (lf 140200686117051) (lf 17248821469)) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 12027736546106405347334) (lf 140203773255855)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 53331750412361) (lf 1711436586065690684)) (node (node (lf 8117414157133615939732) (lf 2031736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845873339) (lf 14832853147) (lf 3490067))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 9371810785588751548574) (lf 1099008066820260004)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 13490512069) (lf 2023635)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424645268) (lf 1728595) (lf 69827243532351)) (node (lf 87421577519247) (lf 35738221912093) (lf 14832853149) (lf 3490077))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 141300197744801) (lf 1108012517094375590)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 7315628109) (lf 2007269)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 1098999269451923604) (lf 9408965512754617893054)) (node (lf 53328528793625) (lf 106115557138589) (lf 69825498701911) (lf 3326251)))) (node (node (node (node (lf 9798992004) (lf 3326271) (lf 9798992004) (lf 9798992004)) (lf 88521357598865) (lf 69823350956079) (lf 140202699514015)) (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6789194545579406164104) (lf 125907571875973) (lf 130307497500845)) (node (node (lf 10537312389) (lf 125354929586206) (lf 10537312389) (lf 10537312389)) (lf 864788446778294416) (lf 14027448519) (lf 8523833435)) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184553) (lf 2040009) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 106115691307167) (lf 9445746397716005126304)) (node (node (lf 113811198713999) (lf 83572547584016) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 127007083520135) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 138549740404776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136125460) (lf 53331750395921) (lf 141304224768221)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 12550824091) (lf 9224371956933029675162) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 1581121) (lf 1099008066820014244)) (node (node (lf 7674638256168252833928) (lf 92369177608216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 936859236700815496) (lf 2056371)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 1761491) (lf 1720444884026638398)) (node (lf 7010483411371519295630) (lf 68723570810925) (lf 15101304989) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059360903) (lf 141300197728433) (lf 6913040457)) (node (node (lf 15944596496389) (lf 109961632350236) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 15906480325) (lf 16712130791)) (node (node (lf 87421711769747) (lf 125357748158536) (lf 87421711769747) (lf 87421711769747)) (lf 9076653868811560468630) (lf 1540282755446358038) (lf 141304358969537)) (node (lf 18143888220177) (lf 139101174472861) (lf 69825364451415) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (lf 123708011454623) (lf 34638307647519) (lf 1843297)) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802173576) (lf 15369543813) (lf 138554371571884)) (node (node (lf 1237015) (lf 138549069316126) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 14966972615) (lf 16980598971)) (node (node (lf 121506840682651) (lf 1867876) (lf 121506840682651) (lf 121506840682651)) (lf 9150449853405299277976) (lf 1117015867253129368) (lf 3416479))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1006706695) (lf 1006706695)) (lf 55528894275589) (lf 140200551866551) (lf 15436906723)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 963883583378350214) (lf 1666398938913718322)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 99517816152213) (lf 123709085573265) (lf 139104127525053)) (node (lf 86441664369572614550765582) (lf 35738222026805) (lf 68725987057741) (lf 3424537))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1441187619047702560) (lf 61029808136231)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 1794253) (lf 9224480056518695862450)) (node (node (lf 1261025489527685140) (lf 139650191573046) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091751) (lf 14430134419) (lf 141304358887615)) (node (lf 8191210140627843072142) (lf 95509714816837451367415836) (lf 14832738461) (lf 3227943))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (lf 1035923583082487942) (lf 7121298999747529801888) (lf 6912811049)) (node (node (lf 10182728842672787832836) (lf 126454307012636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416572945) (lf 15906480269) (lf 17114783927)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 14967038103) (lf 141304224555201)) (node (lf 53328528777233) (lf 139100905906333) (lf 140202833862875) (lf 3359031)))) (node (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 123705863938193) (lf 96114251527134608856825886) (lf 1585320401457250336)) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 56630687899719) (lf 1648378493358686254)) (node (node (lf 47830836387863) (lf 105564391079976) (lf 47830836387863) (lf 47830836387863)) (lf 12550840499) (lf 14966972559) (lf 2072701)) (node (node (lf 121506572230797) (lf 1884262) (lf 121506572230797) (lf 121506572230797)) (lf 8254890043) (lf 8255135771) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3162451) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 140200551833759) (lf 130307497681093)) (node (node (lf 97316510998665) (lf 117657408552976) (lf 97316510998665) (lf 97316510998665)) (lf 12684992677) (lf 44535120453641) (lf 2007251)) (node (node (lf 118208171532435) (lf 1474612) (lf 118208171532435) (lf 118208171532435)) (lf 9002857885867424759972) (lf 1008921229322191048) (lf 9445872513899808129212)) (node (lf 88521357582479) (lf 68723570860085) (lf 12839366271999406604316) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137479) (lf 106115691421857) (lf 131407143297191)) (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 6241787981) (lf 16712114357)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (lf 100617327796375) (lf 14161584277) (lf 9445881521099734106302)) (node (lf 35736342749213) (lf 103916399665309) (lf 1826911) (lf 3195179))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663433) (lf 9445602264933327044768) (lf 8120770601)) (node (node (lf 99516339626131) (lf 139648446742556) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 6376005711) (lf 2039929)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 1843415) (lf 1157564759124213952)) (node (lf 53330676293657) (lf 1564735) (lf 123710025097375) (lf 3506487))))) (node (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (lf 88521357631633) (lf 35738356211743) (lf 140202699579599)) (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 101716168335525) (lf 125907840344261) (lf 1639370194458083372)) (node (node (lf 99516071190661) (lf 109961766567966) (lf 99516071190661) (lf 99516071190661)) (lf 864788446912544936) (lf 7449862223) (lf 8523849851)) (node (node (lf 33537319477269) (lf 125359358771296) (lf 33537319477269) (lf 33537319477269)) (lf 101716973658265) (lf 1843401) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773784) (lf 106115691372719) (lf 17248821457)) (node (node (lf 96216999387271) (lf 3441023) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 127007486189767) (lf 131407076245678)) (node (node (lf 47830836371463) (lf 126455112319016) (lf 47830836371463) (lf 47830836371463)) (lf 837769598330101906) (lf 53331750412305) (lf 1711436586065559612)) (node (node (lf 8117414157133615939724) (lf 2064508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325107) (lf 14967070931) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 9371810785588751483038) (lf 1062975421309026468)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 110514274869385) (lf 2023603)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 6107619411) (lf 1720444884832075870)) (node (lf 105014032031895) (lf 68723839311917) (lf 139103053766813) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707719) (lf 106115557171377) (lf 1108016365720617126)) (node (node (lf 15944596496403) (lf 98966515908636) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 14027432133) (lf 16443547829)) (node (node (lf 10404224882845128286226) (lf 139650862661696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925142) (lf 1761367) (lf 141304359002361)) (node (lf 35736342749201) (lf 139101174472885) (lf 53332690001951) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 106113677910169) (lf 69823350956063) (lf 9371954918371161194702)) (node (node (lf 7379454317793767399558) (lf 3449251) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 828759099802173604) (lf 15369609413) (lf 139104127393965)) (node (node (lf 12147990677) (lf 126454441230366) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 14966989007) (lf 8523833403)) (node (node (lf 85837127663781805736230924) (lf 138553498501216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084382990303170461848) (lf 1646745) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 140200686117039) (lf 6913040483)) (node (node (lf 96217938911367) (lf 85771570872336) (lf 96217938911367) (lf 96217938911367)) (lf 4094009381) (lf 127008023109831) (lf 1007667)) (node (node (lf 87421443301523) (lf 139649252048936) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 53331750363153) (lf 139105067180221)) (node (node (lf 34636831121435) (lf 139654889193596) (lf 34636831121435) (lf 34636831121435)) (lf 16845856923) (lf 1810525) (lf 3211543))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 35738356260913) (lf 1892455)) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 745551) (lf 1859795)) (node (node (lf 1253401) (lf 1490998) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 1794259) (lf 141304358985967)) (node (lf 8191075032088930599054) (lf 68723570810909) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3359079) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 141300197728417) (lf 6913040425)) (node (node (lf 29139004497941) (lf 117658213859356) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 13758931085) (lf 16712130743)) (node (node (lf 102815008792731) (lf 126457259802696) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 1540278906820018198) (lf 141304358772929)) (node (lf 35736342732825) (lf 103915996946589) (lf 52232909938719) (lf 3424565)))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (lf 88521223381137) (lf 69823216672815) (lf 53332690051105)) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 828759099802157192) (lf 1026932878649892996) (lf 1957999)) (node (node (lf 30238247673875) (lf 139648580960286) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 16040714439) (lf 17114816731)) (node (node (lf 86322065875085) (lf 136354743648356) (lf 86322065875085) (lf 86322065875085)) (lf 1531963) (lf 6376104027) (lf 3449251))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (lf 10773348923201055662084) (lf 140200551866527) (lf 1876069)) (node (node (lf 927837191354310790) (lf 100065222246416) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685025453) (lf 1035945575462789254) (lf 2023669)) (node (node (lf 100615582834823) (lf 117659824472116) (lf 100615582834823) (lf 100615582834823)) (lf 103916265447589) (lf 114912724066449) (lf 9445872513900345131228)) (node (lf 88521357615255) (lf 35738222026781) (lf 53332555702301) (lf 3473689))) (node (node (node (lf 13745036271623) (lf 3293533) (lf 13745036271623) (lf 13745036271623)) (lf 30239321546759) (lf 1441187619047604256) (lf 13208364209366475784230)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 1794255) (lf 16980582645)) (node (node (lf 1261021641035644936) (lf 109964048269376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015777091735) (lf 14698569875) (lf 141304358756543)) (node (lf 8191210140077751713934) (lf 106115557187765) (lf 16980353181) (lf 3309863))) (node (node (node (lf 110512261111943) (lf 3342701) (lf 110512261111943) (lf 110512261111943)) (lf 1035927981531652230) (lf 9445602264933595545776) (lf 8121000009)) (node (node (lf 10182836931262867980292) (lf 1277980) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11215841098488869093392) (lf 8707854109071898083468) (lf 16577781975)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 14430036119) (lf 141303956119745)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 123710025195679) (lf 3408183)))) (node (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 96114251522628260181950494) (lf 1585320401323032608)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 47833655336967) (lf 140203773452495)) (node (node (lf 30238247673863) (lf 109962437656616) (lf 30238247673863) (lf 30238247673863)) (lf 12148170899) (lf 16040714383) (lf 68727732019293)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 8254873627) (lf 104576584825608357357961242) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3277139) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 140200551768223) (lf 130307497681061)) (node (node (lf 114910844559501) (lf 123154966773776) (lf 114910844559501) (lf 114910844559501)) (lf 11611185293) (lf 4899528713) (lf 2007219)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (lf 9002857885867424759956) (lf 941365585509941392) (lf 9335178535360133824700)) (node (lf 105014166282391) (lf 35738221977645) (lf 12839492372788972978204) (lf 3277083))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (lf 10847144907794660253702) (lf 106115691389105) (lf 1108016365720846534)) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 7315529805) (lf 16980549861)) (node (node (lf 10268893321) (lf 126456722931776) (lf 10268893321) (lf 10268893321)) (lf 105015642742935) (lf 1810629) (lf 9445881521099733975230)) (node (lf 53328528793629) (lf 139100906021045) (lf 53332690034775) (lf 3244331))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 9445602263833815416992) (lf 1941613)) (node (node (lf 10537312403) (lf 92369580261406) (lf 10537312403) (lf 10537312403)) (lf 106114751766697) (lf 7449747535) (lf 3080313)) (node (node (lf 981886983818403986) (lf 1753174) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297257) (lf 1761481) (lf 1157564758855778496)) (node (lf 53330676293649) (lf 35738356244535) (lf 140202833862815) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa4d8c49d0ad5 0x23e24d9c4a10bc6 0xecc1e0873f0bae 0xd8c363836a936b) (w 0x1ed4447886086c7 0xcec35f834486d7 0x42c12283ef0677 0x26e618d8366936f)) (q (w 0x26ee085823f0675 0x10644dec7070e95 0xaf415f81a0937f 0x109421782a29383) (w 0x270e356874a884b 0x15c2436c89d10d9 0x27163d8879d108a 0x27262f389c782b2))) (q (q (w 0x1cf63a086b90e79 0x21123a0c5e70ae1 0x228c3fa49cb9146 0xd2c4e7c7b1139b) (w 0x226a4e8c31102aa 0x275642f89d3913a 0x1a042da861b0e46 0x191c35d864c93af)) (q (w 0x105c12a83488c8f 0x1f2c3ef82370536 0x1e0c3c487850f16 0x1b44330464d800a) (w 0x1a4a4ecc6c70f97 0x13b41a182410472 0x6024edc6d30aba 0x27760d181ab0746)))) (q (q (q (w 0x15b44efc9cb0f61 0x1d2c357834a93c3 0x1e6445387fd13c7 0x2796424884b0f2e) (w 0x279e2fe85f709b1 0xd2a4f4c6b30ad9 0x27b609489eb8622 0x1b844f7c7110e6d)) (q (w 0x27ce45188a093e3 0x17cc393874b1132 0x3f40d049f58e0e 0x3bc19649f782da) (w 0x27ee35983c113f3 0x27f6191832102fd 0x27ba3a0c11d0e81 0x256a4f7c6d70ece))) (q (q (w 0x25923b8c7730ee2 0x1dc63b8898f0eee 0xa8a3bbc6c10e6d 0x255a4ffc423085a) (w 0x280e4b18a018b1a 0x28162c8858f12e5 0x281446f858d11a5 0x1f0e44e87c2940b)) (q (w 0x1bfc45088a31111 0x1c443b5873a940f 0x282e44e88129413 0x28363b6876712c9) (w 0x28344d7877312cd 0x20b644b882c941b 0x2822507c7110e75 0x2172508c6e907ce))))) (q (q (q (q (w 0x28564508a139146 0x220c35a4a178c3a 0x223c3f748838f3a 0x26b43b589628fdf) (w 0xd8a506ca0d1356 0x10f41b34a19887a 0x163c4ab4a1b8dea 0x24741be8942943b)) (q (w 0xde41c5891a943f 0xddc4684a1f943e 0x287e50f88cf119a 0x15ac509ca131089) (w 0x288e43288629443 0x289e30e8a25902e 0x5aa514ca0b0fd9 0xd9a0b5c59d073e))) (q (q (w 0x1ab43a3439f8df6 0x1ce2515c56b0b3b 0x163c4a24a2d8e22 0x28c6204874a945f) (w 0x283a519c8a31021 0x19ac4c34a358ed2 0x1ef644b87bc946f 0x4b210cc21911c5)) (q (w 0x2734408412d8f5e 0x28e610281cc8f5f 0x239a51dc2390545 0x1b1c19f4a3d8212) (w 0x290617f82a2947f 0xcba521c205039d 0x1ebc22b4a458622 0x1f163cc87c4948f)))) (q (q (q (w 0x2242524c6e10e75 0x218e43186ff0f32 0x13443f1885b1065 0xc7c19f4a4b8536) (w 0x32527c101149b 0x14245154a518202 0x8e419d45058a0a 0x294e1fe83668a13)) (q (w 0x1f9614d87930fc9 0x29563f6889d1115 0x29665228a578dfe 0x15aa52dc6f506cd) (w 0x99c1b14a5d9386 0x11da530c42914bf 0x298e1f38239084a 0x29961f986e30e75))) (q (q (w 0x28f2533c7150545 0xad41514a3d820a 0x29ae44e87ec94d3 0x32536c8650fe1) (w 0x1be43334a6f82da 0x9841b14a7184d2 0x29d621a82a294e7 0x1c0a519ca331141)) (q (w 0x1c0a53bc6eb0ece 0x223c4464a798712 0x21ba53ec81514f7 0x1c343a5486f9146) (w 0x1b14369836894ff 0x2a0e38985ac9503 0xa6a542c6f506d1 0x9ac14a47e38fc6)))))) (q (q (q (q (q (w 0x2a2635f8736950f 0x5d62ab81750b59 0x155e17f8239052d 0x63a545c9c30ad9) (w 0x1bec1b4418f8b72 0x4dc098800c951b 0x12bc2538968951f 0x2a4e3d784549523)) (q (w 0x2a563ce87f50699 0x1c9c19687ef113d 0x1fbe07785b9079e 0x294244fc88f113d) (w 0x16e43934a518222 0x2a662048348952f 0x2a6e16f82d708e9 0x2052505ca0b1135))) (q (q (w 0x183a54ec7d9111e 0x7540e685150b52 0x2a7e24486488b53 0x21e2550c1eb1195) (w 0x20b634e84d1105a 0x212c52e4879881a 0x1ff43cb8799114e 0x10242f283490ff2)) (q (w 0x212644788488f33 0x1acc518856b114e 0x1e662f287990d5e 0x1fe252ec7110eb5) (w 0xd243fcc8a7111e 0x1a44564aa38e96 0x1f7c443878880d3 0xb0434a4aa5800a)))) (q (q (q (w 0xa8a553c6430c92 0x16bc2b24aa987e2 0x2aa61ef8aa89557 0x81c4fe4aad867e) (w 0x2abe1b381d503ae 0x1c9a558c3af0e35 0x2ad630f8ab393aa 0x2a9a55bca3b0681)) (q (w 0xc441954aa7892a 0x2aee18d83409573 0x16b255ec5e50ad5 0xa8a55fc1710b8e) (w 0x1a243214ac1863a 0x2b1620484569587 0xa8a563c3110691 0x5d2564c3e107ea))) (q (q (w 0x28543a541758e26 0x1e463c987909597 0xa8a3c9c31f01c5 0xd0419f8433057a) (w 0x1b52566c31b1372 0x9243244acf8642 0x212e432884a95a3 0x3f45264ad38ffa)) (q (w 0x2b5619082a2949b 0x1c9a56bc409158d 0x10645514ad98e0e 0x187a56dc7070bd6) (w 0x289422a4add93aa 0x288430d4a258c36 0xcb451484549443 0x2ace559861a9453))))) (q (q (q (q (w 0x2b7e488874112fd 0x1d04570ca130c35 0xe342204ae383ca 0x1fd4563894e95cb) (w 0xf0c22a88110f3a 0xe9c36d86d495cf 0xe9e16f838d0882 0xe9c574c6db0e05)) (q (w 0x1d6c28a86110b4e 0xe9e02882df04e6 0x1ae438c8ae50e05 0x14416f8273074e) (w 0x24f40fe8ae6874f 0x1ae4381838912c2 0x169e028827304a6 0x1454572c58d0969))) (q (q (w 0x10c42d3875b15cf 0x18541fe82df074e 0x1d8a1d3c56700a2 0x1441d385a795ce) (w 0xd5457443a78ace 0x1bb42b383a70b4e 0x237432d865d00a2 0x169e38c82a2874f)) (q (w 0xe9c573c58112fd 0x15c4569834c874f 0x1794575c1230622 0x26a44a7893d15db) (w 0x94c24c837b070a 0x253c3cc896095df 0x94c579c49915e3 0x2bde2c6891e95eb)))) (q (q (q (w 0x230a4e4c11d1391 0xbb422c4af9840e 0x2be657c88f695f7 0x187430d852f0b72) (w 0x2ac436a4afd90ba 0x1e74422856b0a8a 0x135c28a81d715fa 0x1c7424c84b9096a)) (q (w 0x25c2558c6150b52 0x2bf60288ae5094e 0x24a4488806b1391 0x14645584aff83fa) (w 0x2bf425c84b515fe 0xd641a9896103fa 0x12642f28af506aa 0x25fc577865b00a2))) (q (q (w 0x21944144ab18dda 0x2ac655889a89053 0xe34577caf31351 0x94c4bf8ab104d2) (w 0x1eee3cd87ba9563 0x237436d85811561 0xfa44ff43a7874e 0x82423f847d1563)) (q (w 0x1bb41d38ae895e7 0x29e636e8a78874f 0x1e263c587890009 0x56a3c5c6d90c85) (w 0xb5c23b4af58f66 0x5bc0e84afd85be 0x2c06032815895ff 0x1e5c2ee88610c35))))))) (q (q (q (q (q (q (w 0x21863f2887e8f2f 0x1c8a581c11502a9 0x2b541b344e389c6 0xcf2583c26f160b) (w 0xeac36a4b098636 0x9bc1518b070642 0x1ffe3cd87fe8757 0x26ec585c31f0019)) (q (w 0x9941514b0d867e 0x2c460b781a6961f 0xa6a3cdc79b0fe5 0x91c58447f3954a) (w 0x2aee1ba8aba954b 0x26523efc7df0535 0x20bc2684b138cf6 0x2c561eb82a2905f))) (q (q (w 0x2c5e4a28adb120d 0xf761f783dd0545 0x2c2a586c389161a 0x2c2e1a2833f047e) (w 0x2ade36683a5156d 0x269a58cc06b1251 0x2c764d48b1b8ece 0x1c5c30281710b59)) (q (w 0x2c863468644963f 0x2c8e3f6889d0f65 0xcfa046c0230119 0x291c54c4b25857a) (w 0x22044134a478812 0x3860708326904f 0x2c22593c6af1461 0x19c4594b2986ea)))) (q (q (q (w 0xdd44dc4b2b80d6 0x2cbe3458644965b 0x2cc60fe81f111d5 0x562599c6af0e95) (w 0x1e0c00249cf939e 0x10a423a47838f0a 0x2cd60f8861a8f0b 0x15c259bc42b0eb9)) (q (w 0x179c5714b39822a 0x2cee142847495c7 0x1d92586cb0d04e5 0xa0c4c287d90f2e) (w 0x1940fd82f5148e 0x82456d89088f2f 0x25643b68a9b130a 0x9c06388bd0f2e))) (q (q (w 0x1b3418f822b001a 0x94c19f833b061e 0x1e5e16b82df05c2 0x27223ecc21108e9) (w 0x5c426c4a4783ca 0x1ed644787b495b7 0x2cf60aa888f902a 0xd3a59fc0e502a9)) (q (w 0x2b8455e4b41880e 0x1c443ae4b438bca 0x2d1e08e8902968b 0x2b925a4c4af12fd) (w 0x1445a48b4b8b02 0xb7c1378b4515de 0x2bbe376865d04a6 0x2b241d182c507ed))))) (q (q (q (q (w 0x1b542ac873b0e6e 0x1a7420188609693 0x21863a3874b05aa 0x1874077852f15f1) (w 0x1e743d8885d02b6 0xa8c15288611142 0x75c5a487050e2a 0x1ac4e4891103aa)) (q (w 0x26a449e89290bca 0x13e428c851512e2 0x193c24c858d096a 0xd641ba85670cb6) (w 0x9cc1aa8b4506a6 0x1b5c381805115de 0x23740fe86ed0cba 0x2bbe031815a86ab))) (q (q (w 0x26a21aac35512c1 0x2bac52e8af98bca 0x253c49e84b50a2a 0x2d262b384990b1a) (w 0x94c1aa82690712 0x1c0c46e865d00a2 0xd5657386d70dda 0xd325a4cb4912fd)) (q (w 0x16045a44b4d8622 0x1c0c1aa838506f6 0x197402882530dda 0x25fa1aac6d711ba) (w 0x2d3e2c08b498bca 0x5625a8c77312c1 0x151408a8abd13be 0xc8421986d5160e)))) (q (q (q (w 0x277e13782a30e2a 0x2b2404a82070355 0x14bc2d788f71186 0x187430d80e501de) (w 0x2d4e3d8885d02b6 0x228455e86ad10c1 0xa945a9879d108a 0x1ac4e4891113be)) (q (w 0x7f44948971127a 0x12d427c897f16a2 0x126438085810b1a 0x196c02886ed0c9e) (w 0x23741aa8b4f0dae 0x24a2152c26f04d2 0x1e644bf48a19626 0x25623ccc499129e))) (q (q (w 0x1e644a1893315da 0x94c24c82a50b02 0x2c741aa877311ba 0x2c2a152c3550e3a) (w 0x1b5c13283891552 0x277e38e8b1c8f33 0x2bc25a7c5810969 0x2bc6129849904de)) (q (w 0x2bc4139831b1559 0x2d3c257897f0e02 0x29443b986d70b1a 0xd5415289df00a2) (w 0x1e64494435584f2 0x1441528a5106aa 0x1594012800c854b 0xd0414b86d3063e)))))) (q (q (q (q (q (w 0x29445858239056e 0x8fc2a8800c86ab 0x2b0452883410daa 0x135c58685db06aa) (w 0x16042c684b509a6 0x9941c48b0b156e 0x1b7432d86ed04d2 0x186a1aac05114a2)) (q (w 0xd54494479990ba 0xd32556c2a50c2a 0x1d8a55bc56f0d66 0x1974376871b0e02) (w 0x12d428a84d7054a 0x12543244ac180a2 0xe9e1d389a695e3 0xe1456087650efa))) (q (q (w 0x1854152865d0dda 0x12d428a82df0542 0x25da560c0510b1a 0x74c4d38b13162e) (w 0x1df41f2846f02fe 0xc7c3b2800d15e2 0x18541a0830f0d9a 0x12d428a84d714a2)) (q (w 0x2442585c6dd0e06 0x179455e89e50832 0x2c364bf84990246 0x23f448b81f11391) (w 0x12640358b0d130a 0x16e420c89f4961b 0x25dc54888ed120e 0x5fc0e989a7161a)))) (q (q (q (w 0x15443be83e508de 0xecc36a87650a8a 0x1c0c25a851509ae 0x2b0458583330dba) (w 0xb8416f826f0b1a 0xa9430a8aad0542 0x14432e865b11ba 0x2ada199c6ed04a6)) (q (w 0x25c23fac7f5108a 0x1e743d8815900d6 0x25fc0fe81230fea 0xccc38d876d12c2) (w 0x1bb424c8ac10e06 0xa9436e88dd04a6 0x12d426b82a1155a 0x75a199c0510b1a))) (q (q (w 0xccc4a741938326 0xe9a199c58104de 0x1df24fac2a50e02 0xcfc3668a918eca) (w 0x1bb44fa86dd0e06 0x18541528a510cba 0x12d428a833305be 0x27d6028858d0b02)) (q (w 0x2b0624c8ae31221 0x8245608797128d 0xbc2b285af0bb6 0xc7c04689a7001a) (w 0x2bf419f833b0da6 0x14344fa838508ea 0x160425a84d309ae 0xb5c137858d0666))))) (q (q (q (q (w 0x237432e86ed05be 0xd540288a510dba 0x2365568615054a 0xcce22c888f02b1) (w 0x562141ca9d0505 0xe84548479780d6 0x145415183d7074a 0xaf42c0858d096a)) (q (w 0xc6c55d8703067e 0xd54046827306ea 0x14430a86ed14a2 0x23636e82a50cba) (w 0xd560f885b90f31 0x56a4fac43d0ec9 0x1445724a9181e2 0x2ab60b681a4953b))) (q (q (w 0x23742c08aed12fd 0x2b064a7849904a6 0x226c19686af0e4d 0x2a72571c7950fda) (w 0xa5c4944aed8b02 0x8ac13f82ed15fb 0x564195845900aa 0x1e743d887eb1022)) (q (w 0x7f418881230fea 0x1264380897f0786 0x2bb425788dd04a6 0x29b419647f5929e) (w 0x1fd458e4a6d8f72 0x24c53747f59582 0x158c2af81ab034a 0x2bb62c0895894df)))) (q (q (q (w 0x26a23fac7f512c1 0x1fd656087f50eda 0xa8c1f480990355 0x74c006816f021a) (w 0x10a42d44ac18276 0x1c6c2ac86d49617 0x2c2c0b7835d1582 0x23dc488842903a6)) (q (w 0x18540ec81f103ca 0x12d428a851909ae 0x1ac4e3435d80a2 0x26a449489710bca) (w 0x284c30e4ac192fe 0x4545604b0d8ae2 0x9a430a84991616 0x2c2e02884b50a32))) (q (q (w 0x25fc488811d1581 0x1acc5a14ac18932 0x23dc38385b90fde 0xd9a58bc97f1352) (w 0x82458b4b4f861e 0x16341ae8ac11616 0x1bb424c876d0b02 0x1b6c15288dd0cb6)) (q (w 0x25843fa826f04d2 0x26621aec2a5134e 0x6442b2867b092a 0xc8c4fe800d032a) (w 0xd9c2d481d70da6 0x2b444cc4ac18c2a 0x15442ad800d0cf6 0x10cc38d82a30daa)))))))) (q (q (q (q (q (q (q (w 0x1b6c0288ac106b6 0x24544e381150e02 0x2c6c58e89c90bca 0x129c28a897500d6) (w 0x1bb424c84d70a32 0xd740fe826f0cb6 0x1fd4134892d11ba 0x14457282a51306)) (q (w 0x1d4438d435b8b02 0x1b2c1d58367053e 0x15bc4bf455b8d9a 0x21143f6832d0d66) (w 0x1ec43d9879d0f2a 0x1c042ad811502aa 0x1b6c32d86ed0932 0x2a7426b83c303fa))) (q (q (w 0x1fd41ae835b0b02 0x25c23a8c8dd054a 0x6a447147ed9142 0xafc15e813b01ba) (w 0x1fb424a8645001a 0x1df44bf85a70e82 0x12643d8879d108a 0x16bc2b2844d0c2a)) (q (w 0x2c644b8492d8d96 0x19fc49689c982b2 0x7f436d87270e4a 0x2722496c1150e0a) (w 0x24b444d87950f66 0x1e561e181fd022a 0x6560eb819503a9 0x3943ca87010ab5)))) (q (q (q (w 0x2a7426b84a70ea2 0xa9432d80510dda 0x1fd413782690db6 0x16041ae835b11ba) (w 0x1e744228ade8ea3 0xff421e84551022 0x113430a877d0eca 0x19ec4bd479583fa)) (q (w 0x1ecc581479d92d2 0x226c380889d0ab6 0x1d4407785b90e4e 0x126437687950e0a) (w 0x1b6c152865d0cb6 0x7f4257851509ae 0xd6c1e187f511ba 0x154419186d486b7))) (q (q (w 0x196e0b680e28ab7 0x1544191865d81fe 0x2341ad893c8ea3 0xd6c1ae893c86b7) (w 0x9a448e408d811a 0x2341d3435b9286 0x16440288b4b054a 0xa9603c80c4811b)) (q (w 0x2aca1aec1710349 0x1b521d3c3cf03be 0x30a3cac3af075a 0x24c15247f585c2) (w 0xe8e1d183f8908b 0x15ba1fcc2e10169 0xbd422c489b822a 0xd44569856e925b))))) (q (q (q (q (w 0x2726356856a86a3 0x262a54ec3e31629 0x16244c74ac18b12 0x2b7e0468ac095a3) (w 0x7540e8851915b5 0xf0c22c4ae593ce 0x2c2e59e84589607 0x2c562f9840f0e95)) (q (w 0x2a7205bc2e1016d 0x2c5e23e847905fa 0x11e423f83030849 0x2d2e05981d29637) (w 0x111a5a8c0a90195 0x19925a9c29d053e 0x5225aac6ed0c66 0x6aa5abc009000e))) (q (q (w 0x1a841514b59812a 0x2d7609f800c96b7 0x2d7e03580651175 0xfa61ec83e90545) (w 0xda25b0c5ff0ebd 0x1aa25b1c04f00a2 0x1a6c5254b658a2e 0x18cc330469b8d32)) (q (w 0x21c6440887096cf 0xd9c16b813704e9 0x10c4480488186ca 0x2dae24c866896d3) (w 0x4541b44b6d8d2e 0x27fc16b847c96df 0x27fa5b8c3e3153a 0x2dce23c847f0606)))) (q (q (q (w 0x27fc17e80a905d5 0x2dcc1f18a9d16e2 0x2dd6137836496e3 0x1c9c446c89f1119) (w 0x2dde4e58888913f 0xec25bcc4210545 0x172c39e4b7b82de 0x1bd4215836496fb)) (q (w 0x2e060b781a496ff 0x2e0e4bf849d12e1 0x1992534c2d914d1 0xc745344b85808e) (w 0xd1623f833f068a 0xcf25c3c6c90eb9 0xd025c4c6bb0da2 0x2825c5c6bb0da2))) (q (q (w 0x1e440024b8d89ea 0x2e3e37b86648f23 0x2cde35c86b7166d 0xda25c8c6791329) (w 0x2a40ea4b9384e2 0x111e1d08446972b 0xfea53ac43b14e9 0x1ba41a04b978542)) (q (w 0x1b9c12583409733 0x2e7617183649737 0x1bd4388843b0eba 0x26e416f8368973f) (w 0x1ba419f4ba18636 0x2e9637c8b749747 0x111a5d3c6f91371 0xd02223c9b91742)))))) (q (q (q (q (q (w 0xbd44614b25964a 0x206640d88189753 0x10e41b182e103a9 0x2eb616b83629757) (w 0x6aa5d7ca751371 0xad41834bb1804e 0x2e8456684469767 0x2eba223c31b067e)) (q (w 0x1bd44dc4acd8dea 0x2ac2904baf8856 0xc6c5cf8aa8976b 0x11402580c2976f) (w 0x8544ff847c9773 0x2ef602683649777 0x2efe1f583db0545 0x2f065df82dd1689))) (q (q (w 0x11f25e1c6cd0eb9 0x115a5d6c427175a 0x1d7a5e2c6ff14fa 0x1abc382834b07fa) (w 0x2f2633e8970978f 0x2f2e18d81351435 0x169c15184370ebd 0xf9c1a28478979b)) (q (w 0x1d843608762868b 0x9c15f824e8ec3 0x2de02580b68ec7 0x2ca21fcc04b07f1) (w 0x1bbc5964b298dba 0x2aee36e8aba965b 0x2eba070c3ad01c1 0xdcc5e543ad86de)))) (q (q (q (w 0x29860a08a60975f 0x155a543c077150d 0x1b9454f45578702 0x2cbe36f8b2e953f) (w 0x2bc2422c2171089 0x4a45a04af18dca 0x2c1e37c8b069683 0x2dca572c20b15c9)) (q (w 0x1b844da4b738422 0x14162f88504936b 0xe9a553c6e5154d 0x11b45e043a78b72) (w 0x2dc61088b709783 0x121d5c6f90755 0x1e1c002478f8f1e 0x163c680048f0f))) (q (q (w 0xa6a069c7a501a5 0x1f7414d478d8fb6 0xa6e3f0829a8f4b 0x13423edc82b09a1) (w 0x20cc26847dd9062 0x134641a84d08fc3 0x152a285c8370a15 0x20fc2a5482b9082)) (q (w 0x20ce421854a9063 0x167a2a5c83d0a95 0x21442cf4835909e 0x20de43486308b3f) (w 0x1ad2318c86b0c61 0x228c28546b5910a 0x20d645188348a17 0x1ee235ac89d0d69))))) (q (q (q (q (w 0x21943e347b990ca 0x34e43280d28f8f 0x1e323d1c81b0f45 0x22543ed478d912a) (w 0x152e44a854a8fb7 0x1e1a3e6c8970f99 0x225c3d24787912e 0x1ea644387a88f4b)) (q (w 0x1f523e7c8870f9d 0x221c40f47d5910e 0x207e44388369037 0x12410c87d1041) (w 0x21f414d400590fa 0x1f7643e87dc8537 0x1f023d6c85b0f59 0x216c3e447c190b6))) (q (q (w 0x208e42d88228f93 0x215a41bc85b1075 0x216c3c7483b90b6 0x1f8642d87e08f1f) (w 0x2032415c85b1055 0x203c3d0480d901e 0x203e1bb8a608f43 0x276a41ecb0706c5)) (q (w 0x116c5e0483f8d7a 0x210e1c08a629083 0x25b2427c20714dd 0x1fca428c67d0cf2) (w 0x8bc42bc3150626 0x93a42dc331065a 0xd0459288658046 0x101c094834a90d3)))) (q (q (q (w 0x21f637c866490d7 0x1ffc1a5488584d2 0x17ec26c48879156 0xb1439d48958bea) (w 0xc2244ec693112f 0xad4128430985b2 0x228e1358a870526 0xcfa4edc41913d9)) (q (w 0x1b3438c8b2507f6 0x90418f834087f7 0x298e53a8a5a94c3 0x29743af82e70881) (w 0x127c3c44a6f8e22 0x2a1e2b685710a92 0x24f44a7831110d5 0x2f0611f8340960f))) (q (q (w 0x2f2e4868677120d 0x2f3e4a586771289 0x26721fdc6b907f5 0x227439b4bd18cd6) (w 0x266433b8974913b 0x29f653e86fe97a7 0x11f25eac2690cc1 0x10be5df8841085e)) (q (w 0x11e417e830316f1 0x109c23e484188fe 0x2f5e35f873a96f3 0xcf2217c42f08f1) (w 0x1d8c0d54bd98056 0xaec5334bdb8676 0x1d7a533c73d0e76 0xbf41514bdd8e22))))))) (q (q (q (q (q (q (w 0x45c3c44bdf8606 0x2f8e1fe847497c3 0x2dea53fc5e114fd 0x154c55f4be5863a) (w 0x38a2a9c7130c06 0x5b418f8555027a 0x285430d455581fa 0x2f9e18c834a957f)) (q (w 0x178430d4be9822e 0x2fb6359834a97d7 0x200a5f7c7150e75 0x1eaa1eac3d50536) (w 0x16cc5f547ab800a 0x93e15a824e9007 0x2fae45c820711d5 0x1e3a5f8c4f10e75))) (q (q (w 0x1abc1a44bf381ce 0x2fde12b834c97eb 0x2fe6049807d0199 0x30a5fdc76b17b9) (w 0xd9a5fec0a5012a 0x104c3a54bff86de 0x2f8608f8be08827 0x22c2555c0e51555)) (q (w 0xd2a600c21b0412 0x9f40ac4c038236 0x1ffc4f989e284fb 0xf4a4f1c86710ba) (w 0x10ac3bc43d39002 0x2022400c47f08ea 0x30161cc841d0536 0x2d72603c70b0e4d)))) (q (q (q (w 0xb3c3a44b5d828e 0xb3c3a64c09859a 0x1dac5164c0b859a 0xb2c5fa8c08981b) (w 0x1f6c41c4bf5859a 0x1e4440e48398a62 0xcfa241c01b0906 0x2f7240ec31b06de)) (q (w 0xb2c1a74c0f887a 0xaa43944c11859a 0x30561dc8c069827 0x3da31cc6391105) (w 0xf9c40e40f78f56 0x1eec44947ab8dc6 0x12ae2558b8e982f 0x2c225c7c525105d))) (q (q (w 0x30661b786e307ce 0x1e2442a80e70b7d 0x1cea60dc82f0fba 0x1d2a60ec3430d9a) (w 0x30862018c1f8e1e 0x308e4d4876b12c1 0x1b8c60e4c25934e 0x309e2a68564983b)) (q (w 0x1cec1fe83b308a9 0x187427f87469853 0x100c22a4c2b8bd2 0x18e638f8638985b) (w 0x3238fc31b17fd 0x100422a402f805e 0x9bc1b64bff8772 0x304e1568c12985f))))) (q (q (q (q (w 0xd32618c7810ebd 0x1bec38f427b84f6 0x30ce10481808e3f 0x30d62a6810f0ac9) (w 0xdb261bc3fd0e95 0x21ec34e4c39828a 0x30f62f4874a9877 0xd3261fc70f0e91)) (q (w 0x21fc34e4c418236 0x21462bf88509887 0x1f8a616c3b91859 0x115a622c2ef05e2) (w 0x19e44bd4c47881a 0x27cc3a5485190a2 0x107a625c8111893 0x1b243b2441f9012))) (q (q (w 0x19ec2bf89729013 0x21464288981132e 0x292a625cc4b08a9 0x19ec4b94c4d9842) (w 0x56a628c997189f 0x1c5439f4c53911e 0x27cc593834a98ab 0x43c40e4b27939a)) (q (w 0x136262bc6e907ca 0x273c1a74c598ba6 0x316e34b8746939f 0x214255fcabf1379) (w 0x1c146244c5d8b02 0x31863838ab298bf 0x318e2f485e1105d 0x2a72632c7671459)))) (q (q (q (w 0x2dcc5b88b1705ce 0x14b430f4b718422 0x31a62dc861a98cf 0x1872635c6cd0681) (w 0x19921b5c15b06d6 0xcea636c57b0d9e 0x2dc44614c6f87ca 0xd0c3b181a096e3)) (q (w 0x20444e6834a98e3 0x282e505845898e7 0x9ca593c409164d 0x31d6332865f05c6) (w 0x1a9a5eccbd9067d 0x2fc46324c7785ce 0x168e2d1871a97e3 0x285630d8a150e8d))) (q (q (w 0x6aa632c7070e8d 0x10e45ba4c79812e 0x43c1ee833e96eb 0x163462e879c98f7) (w 0x294061479d90a2 0x317628886a890a3 0x31f608d84070695 0x6d263fc4ed092d)) (q (w 0xa420dac11b080e 0x96c1a44c8180aa 0x9741a64c83880a 0x1f8c3ef878f17c2) (w 0x1c403d800c990b 0x218e431861a990f 0x322493c66b124d 0x1162644c0cb003e)))))) (q (q (q (q (q (w 0x19dc47942f385e6 0x19dc4ab4c8b91da 0x323e2bf8c8d92ba 0x1bac32f8adf0cc1) (w 0x32461e1872495bf 0x13c28a85790969 0x324e06e81808af3 0x7ec64ac52f0c39)) (q (w 0x32663208564992f 0x324065801f0141 0x111415084489937 0xd163718344888b) (w 0x15aa224c6f51689 0x1bd42174c9d8bba 0x1be45c9442f8856 0x2e160228b849727))) (q (q (w 0x15b264fc6ad0ad9 0xe9a650c61b1426 0xd8a1d3c5eb0e0e 0x1ab45594ca384da) (w 0x10be3b5842e994b 0x1922653c76b1689 0x2b743944ca99716 0x32ae181847495bb)) (q (w 0x1982656c6ed0e05 0x1872046c65f011a 0x1912657c1eb0bce 0x272c2b64cb18c66) (w 0x32d6319878a9967 0x32de05482d70185 0x325cec2e71739 0x32ee09d8cb98282)))) (q (q (q (w 0x2cb265ec27116a9 0x2ef618d86ef177a 0x31a65fc51b0d4d 0x2f0c5bf4cc18086) (w 0x9d25e1c26f0d42 0x2f7c5794cc3809a 0x175c50443d987b2 0x2b2c30d4cc587da)) (q (w 0x1bb4319808c9597 0x4640908790998f 0x1416282850a9993 0x142e10d8bdf08fd) (w 0x2f721ecc3d916e5 0x2f7c23a4ccb8dd6 0x9c0614ccd8422 0x33463b6875e999f))) (q (q (w 0x9d2669c76d0e05 0xfbc5524cd585ae 0x335e0858b9a954b 0x7260e081c90345) (w 0x16c42ef85471941 0x304e609845899b3 0x48c2b74cdb878e 0x2dde5bb86fe99bb)) (q (w 0x1bfc66fc9cd1111 0x338e1888ce18696 0x1b64672c6330da9 0xcfc18f802e99cf) (w 0x3bc0aa4ce98676 0x552676c1f119d7 0x33a42b24cef83fa 0x2792674c10f07ca))))) (q (q (q (q (w 0x752678c5e50812 0x222437f4cf385d2 0x1a7c253865e99eb 0x33de31984a78de2) (w 0x298267cc8930dfd 0x224437f4a618dce 0x33f6160824c99f7 0x1cea67fc3ed0e79)) (q (w 0x17fc3b04d0187da 0x1b842eb873e9a07 0x1c441f587389a0b 0x2a7a683c68b0dbe) (w 0x278c30d4d098c66 0x342e0fe84070236 0x300a686c385067d 0x20c0b14c038622))) (q (q (w 0x1d9c665420d841a 0x1bac3b68ae89997 0x31ce63984549a1f 0x34461d783a90ebd) (w 0x300a689c7071461 0x13b43494c038832 0x1f1e3e387fc9a2b 0x46c63e84070366)) (q (w 0x345e0a1857a8367 0x2b7a68cc68d0499 0x19c0ac4d1b8d92 0x1d6c63b875e9a3b) (w 0x31de36e8d0c8eb7 0xa52686c3110659 0xcb268fc0750716 0x3382690c3110782)))) (q (q (q (w 0x16ac0bf4ce18d5e 0x27fc23a417f8e2a 0x13062608b0c9a47 0x33ea692c6e11411) (w 0x349e0ac8cfb8f72 0x34a620381e308a9 0x28c2695c0450115 0x1162518c707140e)) (q (w 0xb1c34a4a7d94fa 0x34be31986489a5b 0x3312698c40908a5 0x1c5c2d64cc58dc2) (w 0x14443b04d338bea 0x25c0d34d358a1e 0xc44204834a9a6f 0x34ee16286949a73))) (q (q (w 0x34f636e83850e05 0x115269fc31113f1 0x179c30d4d4183ee 0x351613582929a87) (w 0xa4a6a3c3c108a9 0x1bec1b64d4984d2 0x353621583629a97 0x2e626a7c26906d1)) (q (w 0xc3c1964b998212 0xc6c37383409aa3 0x90407d83409aa7 0x2d943324d558dce) (w 0x1bd44fa4d578cc2 0x1bd421e836c93eb 0x5de0bb83b09ab3 0x354a6adc371067d))))))))) (q (q (q (q (q (q (q (q (w 0x19226aec3710482 0xf0c22a4d5f8ac6 0x358e4f4834c9ac3 0x68a5f2c43717c9) (w 0x1aa26b2c5cf012e 0xc7419e4d6785ba 0xbe45204d698482 0x35ae37c83649483)) (q (w 0x13426b6c6f10cbd 0x2b3a6b7c4e50b2e 0xfcc4754acf8df2 0x35ce31988849ae3) (w 0x22c25dac5331769 0x2a826bac1ff03d6 0x2b2462a4aa183fa 0x4043c94c558546))) (q (q (w 0x19c44ce4d778aa2 0x112653a84489af3 0x273409189e90695 0xe841514d7b9396) (w 0x1cec39b82c51afb 0x36062eb88f69aff 0x76c6754d8381de 0x361e54f8b909b0b)) (q (w 0x36262ea85c509b1 0x2a5a42bc8570659 0xa4254bc707079e 0x362e03d823b0602) (w 0x82423d8b7b1481 0x8da6c6c6d10d92 0x1e3c3e7812b17ee 0x1ca26c7c7e30fbe)))) (q (q (q (w 0x147c3534d918562 0x36441954d9385d2 0x36464e98a6b079a 0x272c1a6803f0add) (w 0x4ac44988890ffe 0x365e27d84a49b2b 0x366620485e51515 0x2ddc2b68a071385)) (q (w 0x2aca5bbc5f3081e 0x31a6cdc5b90792 0x4445e04d9d8a46 0x1af40714d9f8dd2) (w 0x368660b815a81c7 0x2dda6d1c2d9051d 0x3740a44b77823a 0xc6c6cf4da584ce))) (q (q (w 0x2d9a6d4c3711b4f 0x206c43d4b6784de 0x16762ce856c9b57 0xd126d6c06502b5) (w 0x91c59743458212 0x36c610784789b5f 0x196636a86590af5 0x32c26d9c239051d)) (q (w 0x17943a34db58cfe 0x1db469e4db78e0e 0x36ee378875e9b73 0x35a2691c20f1a45) (w 0x36f61c086e707ae 0x12d26dfc1ed02b5 0x186a6e0c6610a2e 0x5442b84dc383f6))))) (q (q (q (q (w 0x1b9424485649b8b 0x37266e088849b8f 0xa5a6e5c1e51a85 0x126444d4dcd8476) (w 0x373e19083649137 0x13d46e8c2c70d25 0x375636585649ba7 0xcaa6d8c38b1b61)) (q (w 0xbec5a84dd794ae 0x376e20784549bb3 0x186a6eec4dd0b7d 0x2af26efc5e503fa) (w 0x378661584fb0d5a 0x2dea5b3c6f916cd 0x10ac6534de38642 0x2db42ce4de58dea))) (q (q (w 0x4543688b6d8ae2 0x179437c836306ca 0x34b627a8d2c9bcf 0x341a5dec3751779) (w 0x1bac6dc4d078ed6 0x30d63748c349b73 0x2dd2046c6ed0119 0x1b9c5524b758df2)) (q (w 0x33463758cd0954b 0x3592673c6ed19cd 0x1b9c6b44d65843a 0x35561c38d549ad3) (w 0x6d21fdc71107f5 0x1c445f841b583c6 0x361e6c38bc897e3 0x228a421c76b1085)))) (q (q (q (w 0x1ba463d48a3800e 0x2f0e37c8bc298f7 0x33a20d9c1e30365 0x1bdc32c4ce98dd2) (w 0x30c63788c308cb3 0x23e04780070121 0x246185829d0619 0xc2e2a184d30a81)) (q (w 0xc3633186c30ccd 0x2fc22a0c31f1aa9 0x1dc45145438ece 0x199e21d8bc28cc7) (w 0x228e33986791325 0x69a5e1c23114b1 0x30625f8c4eb09de 0x3b45f94c198472))) (q (q (w 0x30743658c9897e7 0xfcc2eb873b0e7a 0x34542b24d55821e 0x307439e86cb0582) (w 0x175c08783f314ca 0x1a44694a658dc2 0x374c0d5406996be 0x220a6f4c73d183b)) (q (w 0x1da452e46318c62 0x1bbc1bf87029bd7 0x37be276873c9bdb 0x358e4e689cb1ac5) (w 0x37c62a481190add 0xd22607c6f5181d 0x321cdc3990736 0x48c0ab4df380ea)))))) (q (q (q (q (q (w 0x1c443b58dba9beb 0x56406784829b77 0x4642b6448382b6 0x1d413382929bef) (w 0x37ee24e856e9bf3 0x29446fec4c50ac9 0x49418c834c9bff 0x380e23582969c03)) (q (w 0x42411f833b00fe 0x290423e4e058706 0x381c23682969c0f 0x116c14b4e09847e) (w 0x116c18e8e0888b7 0x381411f833b1b3e 0x116e1c1810900fe 0x15926cfc5db0ac9))) (q (q (w 0x179c4c24e05892e 0x179448b4e098bd6 0x25c2704ce091212 0x2694705c9950cee) (w 0xa32706c58f0b22 0x904006804d1482 0xe0c0af8e0d0a82 0x58a706c3d708b6)) (q (w 0x380e00680751c06 0xe0c08485410482 0x380a707ce0d08b6 0x4243748341063e) (w 0x347a701c45b0706 0x290454e800d04c6 0x3812708c3d708b6 0x35dc0be84d50b4a)))) (q (q (q (w 0x83c708817d8aa2 0xe0c08486e902c6 0xf941eb858f08b6 0x5f2702ce0f1c1a) (w 0x125c6cf417d8dd2 0x3846350830c9b3f 0x2694709cd7912e1 0x12d41f387791c22)) (q (w 0x27fc23e8d9f09a6 0x15446bb817d02f2 0x5841448075001a 0x380c54e8a411c0a) (w 0xf5c1f28e0d1c1e 0x42437483e307ce 0x160c2c7845b0706 0x347c00641798b22))) (q (q (w 0x424374833f063e 0x320bec2f90706 0xe0c19f831f04c6 0x1d9268fc6e90212) (w 0x347c0be4d778d42 0xc74151817908b6 0xe0c19d8239067e 0x5e6374810902f2)) (q (w 0x2a2a0beca130ae1 0x116e09485f30832 0x284e45881f511c5 0x284c0ef81e9115d) (w 0x1bc45ad866883d3 0x2d6e29789709427 0x2dfa68fc5d10e7d 0x20c26cfc37704d2))))) (q (q (q (q (w 0xc6c6ad45998b32 0x227e44f86fe9063 0x2d2a179c1f905e5 0xb0c6be4b4b887e) (w 0x290c0d181a505ca 0x17b43a342c383a2 0x84c0e742e58e1a 0x4742f9859c9487)) (q (w 0x4742f7856c9ab7 0x35f667087488bdf 0x292a701c8250949 0x1362702c5ed0be2) (w 0x303a706c5390a6a 0x1b3c2b24e0f8ed2 0x78c0ac4e158d76 0x186a70cc11d1c2f))) (q (q (w 0x292a26ec61d09ba 0x164446a4e1b8a4a 0x2d4c1284e1d8b02 0x38862c888dc9c3f) (w 0x388e3c787d704bd 0xda2093c1270ad9 0x18cc5ea4e2593b2 0xda413082a297ab)) (q (w 0x389e36086cd0e2a 0x38a611b878f0fa1 0x3112715c79109a1 0x38b622a845907fe) (w 0x37ba634c1f718d1 0x8c14744eb89d6 0x1b345444def852a 0xb1c16281aa9513)))) (q (q (q (w 0x38c61b98ba09c5f 0x1f6e3ed88530b79 0xcac19680191c51 0xb1415d847a90a7) (w 0x92612486469c67 0xfda096c7870259 0x2c2271ac29d0542 0x12cc3324e3786e2)) (q (w 0x178c2ef882e9c73 0x38f6167869c9c77 0xd8c531826115a9 0x41c1b98b9a9c7f) (w 0x390e53a87649c83 0x15926a7c6f91a9d 0xd2a722c6e90222 0x2f52723c3110246))) (q (q (w 0x11c25a4e498df2 0x39360728a449c97 0x345a727c4990619 0x4e41b44d178966) (w 0xd9466183669ca3 0x394e3dc8d849987 0x15c272ac1231ac5 0x1e447014e578246)) (q (w 0x396638387229c07 0x2ce61b684991671 0x337272dc6f90cd2 0xc272ec34d0d66) (w 0x15b272fc093092a 0x1bc46534e61824a 0x17946788570994f 0xc6c1b98b989cc7))))))) (q (q (q (q (q (q (w 0x27cc59983489ccb 0x399e44988890ffe 0x1ffc0918bed19b9 0x2fb644489cb1126) (w 0x39a63e982af0f49 0x26c2735c31b06c9 0x39b64e589f31386 0xdb2737c6bf06c9)) (q (w 0x115a738c3fd022a 0x4e41b14e7383fa 0x39de1768bc49ceb 0x39e635b86c70679) (w 0x1c92549ca931c8d 0x221c3a64e7b8e0e 0x48c2048cf113d2 0x16243be4e7d8bca))) (q (q (w 0x27a432a8aa29cff 0x39f42f28cf11cc6 0x1a6a551c1230812 0x8ac1984e638b62) (w 0x3a062f286189cfb 0x221a629cc5308b1 0x3a0e4f2888793d2 0x344e20481231a26)) (q (w 0x3a1607880e91909 0xcb2743c02b0499 0x179472b4e898766 0x3a2e189832a9caf) (w 0x3a362f486990e8d 0x1972439c78d10e5 0x19762a883230276 0x3a3e3ef82570f11)))) (q (q (q (w 0x3a4638583bd0e49 0x3582749c3711371 0x16e459a4d6183fa 0xec01c8e5c966b) (w 0x1e943e94e5d8246 0x100c3f14e9584be 0x174467f4e97881a 0x131c3234e998eea)) (q (w 0x3a6e129834e898f 0x292a74ec2a70655 0x27a44354e9f89fe 0x319a750c5e70252) (w 0xffc3ef4c678b6a 0x1e0c3d380f49d47 0x196e191865a8f07 0x3a9602c812102ad))) (q (q (w 0x1e42707c5ff1c1d 0xb8413a4ea78256 0x356421e81d50096 0x35644714ea98416) (w 0x3aa2755c8e911fa 0x140c6324ea98bfe 0x3abe34187249d5b 0x36ea6b8c3e71ae1)) (q (w 0x87c4854dbb8862 0x19541a74eb18412 0x1bd44d14eb39afa 0xcc275ac3690df2) (w 0x3aba75bc3bf0466 0x2ebc4854eb9878e 0xdcc5424ebb9292 0x35361bc8d4c950b))))) (q (q (q (q (w 0x19921cec39d1105 0x30dc1b3488384e2 0xa8a75ec6c10e0a 0xd9c75fc421084e) (w 0x3b0e18d8a849d83 0x3b1611683bf0661 0x1342209c70f0825 0x10a423c4ec78e1a)) (q (w 0xc44116864c9d93 0x294029464d8462 0x1c3c1cc874a9d97 0x3b3e37a836c9d9b) (w 0x3b4647483ed1285 0x1f7a745c3bd1d15 0x1c8a200c4010816 0x12c13a440b8d5e))) (q (q (w 0x75428f87649da7 0x3b5e60789109dab 0x3b6637a842b17f5 0x256a76dc7751321) (w 0x259a76ec76b0ed2 0xcc276dcedd1db6 0x34a76ec22d0796 0x1d1431840d3824a)) (q (w 0x18c61a6834b04b2 0x1d1637a842b0ebd 0x37aa75dcebb11ad 0x2f9a6f5c6f10d42) (w 0x1a2c1264be7824a 0x96612c84a49dbf 0x6260c5818908a9 0x24cc4a08dbb1275)))) (q (q (q (w 0xc5c1ce4dbb9202 0x4b6067812c873b 0x3aee49c8ebb1321 0x23f2770c14106c5) (w 0x3b8e47488e3175e 0xf4a772c4050fc5 0x38bc34943d38f1a 0x1b8c0d5873f09ea)) (q (w 0x23da773c3f30e22 0x22ba774c9610412 0x2fae5f582110412 0x15ba775c76f1315) (w 0xc446ca4eed8932 0x3bc61f184249ddf 0x32a612086e71951 0x3ac4478821511c5))) (q (q (w 0x27fc52084749d63 0x210c18e8a409de7 0x1b8c1f3833b067e 0x86610782189087) (w 0xe2c691823d052d 0x11e42108a409a47 0x29045bc4ef588fe 0x2de677a83db177e)) (q (w 0x28fa77ac43f0545 0x6dc6d24a3f8d6e 0xa8c19083b106ca 0xc26d2c6f51c7e) (w 0x1abc1954ef78126 0xed41df87e29df3 0x3bf677c87269df7 0x1d8277fc1f9115d)))))) (q (q (q (q (q (w 0x10fc6bb4f01887e 0x14cc0654d778de2 0x1b9c1208d2e9e07 0x29d41ee85089e0b) (w 0x79c4564f078876 0x2a161338a849e13 0x71456482fb0185 0x3c2e04981a30356)) (q (w 0x562786c0a90185 0x4dc52f4f0f80ae 0x361608e8d8494bf 0x69404a816f0545) (w 0x240a788cac90356 0x90471b4f13842a 0x10cc1514f158dce 0xbfc6d24f178872))) (q (q (w 0x3696215847705f2 0x2f745a2851b0c21 0x38fe53a8e3e9e33 0xb0a78dc2bd0e79) (w 0x42c00642c382da 0x3c7e4648f1d81fa 0xcaa542c31b1509 0x353a790c3bf0466)) (q (w 0xc6c6a74f238646 0x2b245c082a29e4b 0x3c9e168825e9703 0x35aa794ce0117ce) (w 0x5bc7794f2b84d2 0xbfc796c1a51de7 0xc1404f4f2f88ea 0x3cb40d0847509e6)))) (q (q (q (w 0x2522279cef313fe 0x99c7704ef39e26 0x4be09782c29e27 0x11fc161c2ff13fd) (w 0x29045dd4db19b62 0x38c25ddc3eb07b6 0x10e45394f2d8df2 0x35cc5b28bd49e63)) (q (w 0xac41954bd58df2 0x3c5c57f82a29e67 0x3cd6604845295ff 0x19845b2843919e5) (w 0x37043324cf3910a 0x3cde5b286609b83 0xc279cc43b1afd 0x111a79dc6471a5a))) (q (q (w 0x3cf618d8b251d82 0x74a1e9c2b307a5 0x1d9c5074f3f9b26 0x3d0e72582949e83) (w 0x276444282e716c9 0x1bbc1b486d106c6 0x3d1e11e8b2e9e8b 0x13ca7a4c0671189)) (q (w 0x13ce1f289bb0a12 0x142615185a717c9 0x3f40b680e3067d 0x48c0aa40e3863e) (w 0x3d2e30284d897cb 0xa8a5fec07117f9 0x2cbc1514f4d8d16 0x3d4626a86129e9f))))) (q (q (q (q (w 0x2aa46b48b891e9d 0x35a6149829705ae 0x11d27a7c2410112 0x1a8456f4f538436) (w 0x191427686949eab 0x40c1ee833a9eaf 0x3d663c48e3a8207 0x29e26b4c2411ad1)) (q (w 0x28ea7adc6eb0ece 0x28ee19f833b063a 0xc045fe4f5d87ba 0x257c3b689a297fb) (w 0x17042e784d89ebf 0x3d862188cd08b9f 0x24ca53bc6d714ed 0x1d227b1c8e707da))) (q (q (w 0x1a943b24f6585a6 0x3da634f84d89ecf 0x3cd27a5c60d1e95 0x16c0ab4f35881a) (w 0x3db624c856a9ed7 0x13427b7c6970619 0x1a7c25a4f719992 0x7546c987649ee7)) (q (w 0x90c24686469eeb 0x3de61348dc09eef 0x3dee35b86c30c91 0x27627bec243091a) (w 0x9a46a783630eaa 0x3e065b1800c9eff 0x3cbe79781c70349 0xd347c1c2d11809)))) (q (q (q (w 0x3e1e191800c9f0b 0x32439c8730d0d 0x118c6e741338266 0x10e41b644639482) (w 0x3e261348bd51b9f 0x32727bcc6ef1ef1 0x78c0aa4c9d8932 0x3e3636c87029f17)) (q (w 0x1d1459b8261197d 0x2cde35f86b916fe 0xa5265fc6ed1b81 0x132613488850992) (w 0x37b435f8d9f166d 0x3ac423c4b37871a 0x37061578c049b3f 0x3e3e25184a11c55))) (q (q (w 0x8da7b7c4991edd 0x3e46196832f077e 0x1e127c4c6f91f11 0x12d43344785860a) (w 0x3b961ff8ee49f27 0x1bc4350843f1689 0xf6c4ff8e069f2b 0x36c61078db107d6)) (q (w 0x381e2e88ac91469 0x28b27cbc2f914cd 0x541984f998d16 0x179460789ac9f37) (w 0x3e762f389130bba 0xddc5bc87111b49 0x3e2e08e8f8a9b4b 0x11e27cfcac90e75)))))))) (q (q (q (q (q (q (q (w 0x316c04642c38586 0x2eec161847e9f43 0x39a412f42c3842a 0x1936117864c9777) (w 0x1092734c2d914cd 0x3e963af8fa39a0e 0x1d747d3c51b17b9 0x7ec5804fa98e22)) (q (w 0x36b60fd8dac9603 0x216a7d5c3b30661 0x168426c4fad9dba 0x3ebe3cd83308b43) (w 0x10fc5548f991799 0xb8c3534bcd97ba 0x3ec6326832e9f33 0x28b450484f10b41))) (q (q (w 0x329c7d486a1177e 0xba42d44fb397ba 0x3b261078ec88b53 0x1b7c3218edf0c91) (w 0x123412586489dbf 0x1360268664891b 0x3ed64918679130d 0x35aa7dbcb911251)) (q (w 0x290414a4fb98642 0x329e3508ca69f77 0x23627dec6a10cc1 0x2c3c1474fbf8cf2) (w 0x36f41208f471482 0x4d45d64dbd8c66 0xb745b34fc1841e 0x3f165ef809e9f87)))) (q (q (q (w 0x9a460c8ebf1ad5 0x27f260cc3810636 0x3f1e0ea81cd0bee 0x2efc1f58425194d) (w 0xa8c2d48664884b 0xd4e190835313b2 0x11ea2d4c6930e7d 0x4747794ca79f2e)) (q (w 0x36944d44ef38246 0xb247d64f97929e 0xa8c5878fbc9f5b 0x121c5614fbd8de2) (w 0x1b247a38e26890f 0x389e2e3873a9587 0xa8a712c6f91c49 0x28cc5994de39bc6))) (q (q (w 0x3f2e0f788f09f93 0x3bd27e6c2531edd 0xb1c0d04437886e 0x3f3e29980c49deb) (w 0x3f4622486a11591 0x3e827e9cf17185d 0x11227d0c6c90e0a 0x1a9c5a24fd58d42)) (q (w 0x2d1678b883c8d4f 0x2d1478b86d106a5 0x3f5e293861c86a7 0x3b5e2ee85e71dad) (w 0x3d327eccf4b181d 0x3c5c6f14f4d8e2a 0x1cda6f1c73f0d16 0x3a5a7edc6890bb2))))) (q (q (q (q (w 0x19341954fdd8fc2 0x150c2d0873a9fbf 0x16602c81588b43 0x3f860fe806b06d5) (w 0x3f8e39d8f951591 0x32a7f2c4e91139 0x3d3439e4fe7843a 0x1a9a7a6cac90e76)) (q (w 0x3f9439b46a79f52 0x373e1378dce9fcb 0x314e03581ef18a5 0x3c6e3458f1b165d) (w 0x1ec27f4c2bd0c95 0x17447a64feb9af6 0x3fb63508b668ba3 0xcaa7f7c09709ed))) (q (q (w 0xd4c7e94ff1845a 0x1b7c78d8f4d06a7 0x31527e9c6f90c66 0x30be37c8f17185e) (w 0x373a7e4cfc91451 0xba47c94dcf8df2 0x150a057c0b3015e 0xc6c72045438dae)) (q (w 0x297e1be8a5e9c83 0x37e2792c3711e49 0x18345a54df986fa 0x35563738d549697) (w 0x1232421c3811085 0x1b7c7ed448d8dce 0x17be2a385ee9f27 0x31b2721c6f51c85)))) (q (q (q (w 0xc640694c6d8dee 0x14261ee850881a7 0x3d3a7edc37f1efd 0x1db459b4f4f870e) (w 0x36c61c58db0966f 0x3d325bcc37716f1 0x1b7c2e84f4d8dbe 0x37fe3748dfe8ba3)) (q (w 0x13ca783c3711e0d 0x11c423144f38702 0x2be17080ae88c7 0x3ca2238c6cd1d79) (w 0x1dac6d24ebd8006 0x3ca61048f2e9b4b 0x29326f1c6df1bc5 0x3452797c6e307e6))) (q (q (w 0x1b4c2b286410582 0x175c19f86cd0e7e 0xfcc087833b0dc6 0x29966aa8a649fe7) (w 0x2ff2069c54901a5 0x3e40974bfd840e 0x4be10484f281f3 0x36f2161c7750585)) (q (w 0x2b246f144f38702 0x36f61038f0a9aab 0x2f765ee8deb1afd 0xa8a6f1c06b1be9) (w 0x19d44ce4deb85ba 0x1c547a382a29e17 0x33ca7facd550d92 0xdb2679c2690df2)))))) (q (q (q (q (q (w 0x2bfa7fbc6c10d9a 0x1a725cacf17172a 0x95c7014dab9b56 0x3fee0f781549ff3) (w 0x74254aca950f61 0x3f2422a4ffd82e2 0x7dc0fe88c89f93 0x56402a84cc9fff)) (q (w 0x183421f8f66899b 0x3f3e0558fce9ecf 0x2b7e319869f15bd 0x562800c5350c59) (w 0x27344e587b51cba 0x28ea801c811102a 0x19e448650059552 0x2492804c8ff200f))) (q (q (w 0x2622451c8a3124e 0x2332492c9230ce6 0x19cc49449279f7e 0x402e5e489289f7f) (w 0x2af47338fcd0e99 0x22244f989cb0bca 0x3db67b686649ccf 0x403648d86791295)) (q (w 0xd9a807c4091ccd 0x2622808c6c30da2 0xff43a64a37946e 0xc34368869706da) (w 0x15b424c81150cca 0x1be44e589f3157a 0x305c0aa50138bca 0x1b8c8024c178dfe)))) (q (q (q (w 0x2aa45f782a2a00b 0x19ac4b74bef8dc6 0x19c44c950158cee 0x26524c9d01512da) (w 0x1aec39d501597a2 0x17c470150178d92 0x1b441908fbca033 0x406e1348a751ad6)) (q (w 0x3fd280ec2e717a9 0xff473b4ff59fda 0xa641da88529cef 0x9846d18364a03f) (w 0x3dec399873517de 0xdc418d82410c8e 0x26b21f8cf1507e2 0x4744f04da38b1a))) (q (q (w 0x13ec41c50219f16 0x137430e88032047 0x1d1c6158878a04b 0x219c45584dd1386) (w 0x409e25e861c90f3 0x24aa43cc6ad10f1 0x16244b54c5198a2 0x16344d2502992e6)) (q (w 0x27864f08154a057 0x4644f0502d822a 0x27140aa49e18a92 0x40be090803b138b) (w 0x3adc198823510ad 0x3ade090856c846b 0x1fb2818ce9708a9 0x2b044d25033a056))))) (q (q (q (q (w 0x1c443b38fe2a06b 0x13742928fdc9fc7 0x17941728fe10e9a 0x1eec43387b113e6) (w 0xb960fe806b02b6 0x314c1cb82ef1495 0x23dc1d982a30b66 0x16bc7a68a491e36)) (q (w 0x3f8430d84dd0a4a 0x26a43888fed1dae 0x219c76282e5163a 0x56c3d987bb14d6) (w 0x1c744b8894f00d6 0x331c34b81fd0c66 0xb9681990350b1a 0x2e041cbc6d316e9))) (q (q (w 0x32ec24a810d0aca 0xb944d24a49968a 0x314e2e18c5885cb 0x237449e82e51251) (w 0x31661bd8cac85cb 0x12b40a080731d95 0x1dcc3814fdd84e2 0x3ea2819c37b1fc3)) (q (w 0x179c6dd50378856 0x256a6ddc5dd0bca 0x1c0c2c4894906f6 0x1dc638e87710dda) (w 0x253a81cc7731959 0x25843b9870306f6 0xb9637682e50dc2 0x282267fc5d719fd)))) (q (q (q (w 0xb944d24a09884a 0x3b7c0158bb085cb 0x18cc2eb8489153e 0x3b7e2c389729763) (w 0x40ee23d82fd14cd 0x186c76bced71351 0xcc281ec5af1bbe 0x224c3cd8a7d04fe)) (q (w 0x1794238427f8dfe 0x1cec38889a908e3 0x40f4370827f0766 0x288c0ad8155022a) (w 0x222444887bb13e6 0x40f649e86ff1126 0x255281fc11d182d 0x2f1420685d7141e))) (q (q (w 0xf046228efb11d2 0x4643c783b3076a 0x56c0aa806104fe 0x1b8444987bb1d4a) (w 0x283e81e89310dfe 0x186c49785dd181d 0x225c4f84efb9bbe 0x1cda44bc6e10e22)) (q (w 0x24bc238873b058a 0x2d1477d85af112e 0x3e2c0aa88ff022a 0x22443dd89f31446) (w 0x1b8437f88931112 0x11341ca8a0f1236 0x3b5a507c2e50dfa 0x2244511861b0bca))))))) (q (q (q (q (q (q (w 0x28244d44ed78dfe 0x2d445df4efb8dc2 0x1b84108903b08ce 0x2f5a5a8c4291186) (w 0x20f41b3847107d6 0x244437c842916a2 0x3bec2f2861d0a46 0x56c0aa8055022a)) (q (w 0x1eec4f98a231b5a 0x1bfc44988891122 0x245c2128d2488e3 0x16bc238896096a3) (w 0xb9481f8a0f1dae 0x2f5e2a38abc88e3 0x2efa238c4711251 0x34961d98ed11f5a))) (q (q (w 0x36b475288b716e6 0x1bfc44987bb0f36 0x250c48d89310726 0x283c81f84711206) (w 0x2582238c2e50dfa 0xfb481d4a0f83fa 0x1b8421488c311ee 0x22241fe8c5e9daf)) (q (w 0xfb437f903b0e76 0x22c447186e10bca 0x283c6c08ed716a2 0x7c40fd81e503b2) (w 0x22dc7688b7296a3 0x2d444a183931206 0x7f40f281fb03e2 0x11c617286fd08e2)))) (q (q (q (w 0x10f45a8c69f0ec9 0x186c47e85dd18bf 0x1bfc4488a231bbe 0x360637c88eb09b2) (w 0x17741b389fd03a1 0x288c0aa861b022a 0x27f644988910f76 0x8a455780ab09b1)) (q (w 0x45437c861513fa 0x177444987bb02aa 0x27f64488a230c36 0x10f44b38d471281) (w 0x27f64fe8aaf87fa 0x175c2e185e51b02 0x16bc396861b0ba6 0x22445118819072a))) (q (q (w 0x351e37e86ff1126 0xa743668d551f6d 0x1be441e83671daf 0x3eda77dc6fd072a) (w 0xaf46c34fad8d16 0xd9c3668fad0e7e 0xaf637086f92022 0xaf481ec43d0efd)) (q (w 0x11c430a8d47168a 0x224c3dd8155022a 0xb9437e83950dfe 0xaf6172903f1222) (w 0x170c6ef89fd11c9 0x20642d785d30bae 0x1bfc44988911446 0xe5481f88ff123a))))) (q (q (q (q (w 0x3b5c5a249fd8dfa 0x351c50d877e9a8f 0x2d3a6a3c6150dfa 0xf0422a832d07fa) (w 0x4544fe8d4711ca 0x20643dd879b02aa 0x247447f86ff1126 0x11c41ca82bd1232)) (q (w 0x1be417286fd207e 0x186c2f28c24857b 0x25c45d88fb693fb 0x30061f68c01169f) (w 0x13446a3cde10c39 0x16cc2db87910bca 0x27f460088f7184a 0x56c0aa80610232))) (q (q (w 0x27cc5118dad1d4a 0x222444887bb1396 0x1c7433e86ff1126 0xaf4494844d207e) (w 0x403215ec2e508e2 0xf0447482071762 0x24c448d827f0766 0xaf615e894e9803)) (q (w 0x185476bd03d1df5 0x1592806c6fd0bae 0x6ac2458ac9072e 0x1ac049810d12ae) (w 0x50409d8157001a 0x224c3dd900d022a 0x24142eb86e10dfe 0x1bf41ca8b311172)))) (q (q (q (w 0x7ec0f281fd03b2 0x40360ec8b4e872f 0x403281ec30f06d9 0xaf41cb83ed0cfa) (w 0x23da1cbc2e508e2 0x24a415e839703e2 0x9bc81e42bd929e 0xfac5df832d1d7e)) (q (w 0x23721cbc6f90766 0x161c4bb42bd857a 0x9fa806c99108e3 0x175c4ad88f10782) (w 0xa0422b50418b96 0x1cec366836707fa 0x258413f83b30df2 0x4541ca86e12082))) (q (q (w 0x224c3dd815b1032 0x2df2140c6fd0dfe 0x2a2452950439f5a 0x410c1d982c508aa) (w 0x23fc4918b450b96 0x45408e8281123a 0x224c40c86f9072a 0x1dfa140c6fd0dfe)) (q (w 0x10f477d447188e2 0x11c451a890b11e2 0x1b8476d827f0782 0x2d3a238c6fd2082) (w 0xf0447b89110416 0x1d0c3bf896104fe 0x255a238c6fd08e2 0x9fc529c95b0b0e)))))) (q (q (q (q (q (w 0x45433e84710766 0x224c3dd815b023a 0x247a13fc2810dfe 0x9fc49442818b0e) (w 0x24d213fc2e5057a 0x24e433e84718b0e 0xb9415e827f1232 0x251460088b684ff)) (q (w 0x240c4a1867d00ca 0x55408e827f1236 0x1bfc44987bb02b6 0x3eb41d5427f85ca) (w 0x1cec36586cd06d2 0x1b8437c8b7d202e 0xbbc42b43ab8b96 0x8bc1b383fd08a6))) (q (q (w 0xecc1968331061e 0x2064762898b0756 0x258437c88930f36 0x3b5a1b3c6fd072a) (w 0x1bf448588f10bae 0x355411889948757 0xda418786cd065e 0x6ac086800d04e2)) (q (w 0x2d1414e88c3012a 0x22de3cd87510df2 0x23da48fc8f71126 0x24445a2891f07ea) (w 0x7e40f783ab0b96 0x258437e839503b2 0x1eec75282bd06ce 0x9fc08e86ff1126)))) (q (q (q (w 0x30a48fc2e5022a 0x1b4439f82bb170a 0x9c405283690d9a 0x2540d5810d001a) (w 0x239c5a7c75107ea 0x7bc2e58b45116a 0x24cc49c890103f2 0x45408e891f0dc2)) (q (w 0xb9437e8395057a 0x247e37c827f03b2 0x2b22600cf8b14a5 0x15940d586d316ea) (w 0x175c2458093021a 0x22fc478896b1976 0x361a762c6e11216 0x1c545ba82a30582))) (q (q (w 0x2df480b873b0d9a 0x15ba6c3c5cb0dc2 0x1acc18a89e92032 0x40346c383b3065a) (w 0x224c3cd864f1c1e 0x361e76288891396 0x361c76bc587120d 0x7bc4b04d879d8a)) (q (w 0xaf460083671b0e 0x3a9413f81d9072a 0x55c030806500d6 0x1bfc44987bb123e) (w 0x22da1b3c2e50dfa 0x23b245bc5cb00ca 0xfd445b4c018b0e 0xeac6008ed7168a))))) (q (q (q (q (w 0x1bf41ca889303de 0x6aa1d5c06b03b2 0x3445bc093021a 0x172c2c38b5f1b0f) (w 0x3bee2808e029db7 0x1acc18a89e90ade 0x50409d8eda9f5b 0xcb41d98c011dae)) (q (w 0x7bc1d58ec51f5a 0xaf41b38a531f16 0xe5444489cb0f36 0x1ac752827f03b2) (w 0x247c0ab806100ca 0x193c37f88930f76 0x24e21b3c2e50dfa 0x55c035836708e2))) (q (q (w 0x224c3dd82bd123e 0x2d121b3c2e50dfe 0x172c37086f9169e 0x71470680c48757) (w 0x1540d1891f82e2 0x32ec0ab8093021a 0x22cc47283ab022a 0x7e40f785cb11fe)) (q (w 0xd9c48e89231f16 0x1bfc44987bb057a 0x76417286fd072a 0x19f44a2427f84fe) (w 0x9fc4a4891b0b0e 0x75213fc2e5057a 0xeae2fe83678156 0x3fda529c7511b0d)))) (q (q (q (w 0x11ec39d8a6704de 0x2d3e15e898a968b 0x401a600c3971689 0x2efc1518b7d0d16) (w 0x300421484270842 0x172c3708115023a 0x1b8481d4d878eea 0x1a2762c7750b96)) (q (w 0x1a2c75f4ed78b0e 0x3b5c2c38ec512da 0xcb411883b316fa 0x1ac0308fad065e) (w 0x1dd43278d8702ae 0x161c0574b7d9d4a 0x2efc6e786d11f8e 0x24042148b4507da))) (q (q (w 0x1be42b38115023a 0x2be3ba85cb0dc2 0x2bc0ab806b08e1 0x10a447f40af96fa) (w 0x11c608a811d1802 0x40ec45980670501 0xa063ba85cb0dc2 0x140401d84bf1c05)) (q (w 0x1acc18a89e90ade 0xa0425fc3b3065a 0x10a46008cbb001e 0x172c3ba84710c9e) (w 0xff481d42818dc2 0x23942b683ed1386 0x7840ed85f31166 0x5540ab828111fe)))))))))) (q (q (q (q (q (q (w 0x2464504892f08e2 0x224c3cd87bb015e 0x1bfc44489f31396 0x2be3ba85cb0dc2) (w 0x47447f80651161 0x854111815b02aa 0x1eec5a780af03b2 0x9fc17286ff1126)) (q (w 0x76e2268d24815f 0x85623c8e6908fd 0x8540ec8ef302a9 0x1b842e5877503b6) (w 0x24c41c989491d4a 0x1e6c13f80af1236 0x1bf437f88930f76 0x2be46e82bd05ca))) (q (q (w 0x76e58a85f3193d 0xcb413fc3fd2079 0x23e47ce83c1144a 0x1be43708ded12c6) (w 0x3f6c7a2428184d2 0x115215ec26906fe 0x258c4da832d04fe 0x9a437c8819057a)) (q (w 0x244c62f89ac84ff 0x17742f282bd09b2 0x1cc413f88670c36 0x45408e82810e5a) (w 0x174c2e185af0df2 0x3e7213fc5d71662 0x2d42140c6e11bda 0x136448989ad155e)))) (q (q (q (w 0xa0439689df11f2 0x186c6e585dd0bca 0x1ee43dd881710ce 0x174c598827f02aa) (w 0x1be42d785d70b86 0x353c1bf89a484ff 0x2db2172c6cd022a 0x5543d889cb13e6)) (q (w 0x37b44b189ad03fa 0x1cec140871105ca 0x9a437c86e1202e 0x3de4027888485cb) (w 0x37bc160825088e3 0x39cc4b0447f851e 0x1cb60aa87b9102e 0x1cb455081e51209))) (q (q (w 0x11fc17682bb1e2e 0x18cc39f836507fa 0x45423886c90da2 0x159c1bf82bd0b1a) (w 0x11fe13486f90dc2 0x3d2c3b28b1f1ed1 0x107a396c68f0efe 0x11fc4d2441f8536)) (q (w 0x9fe057827f05ca 0x35641fe8fc91359 0x4084489902d06da 0x11fe196830f0d66) (w 0x11fa48dcd670521 0xa046f6896303fa 0x11fe13486f90dc2 0xe84497c2d90545))))) (q (q (q (q (w 0x11c415b86d11ad6 0xdfc15e858d051e 0x8ac23f89a504d2 0x159c13f83b30662) (w 0x81c6ec427f815e 0x2a2416282a307ee 0xff4462836d0642 0xecc22c84550172)) (q (w 0x4542d7852305ca 0x186c30e891300aa 0x7f47c5815b02aa 0x1b841408ded12c6) (w 0x404a05cc2690df2 0x28341fe85e51386 0x55436881fd06ca 0xaf42c6811508e2))) (q (q (w 0x9a437c856706fe 0xaec148428193e6 0xa044d242e58582 0x1ee451188130172) (w 0x9fc3f587f114d6 0x24f481a80af0e3a 0x15b42a388788173 0x2e44a7427f8bca)) (q (w 0x22146e78b648173 0x1cec80b86cd0cc2 0x3722140c2690df2 0xc3223fc2690df2) (w 0x31743304813896a 0x1cfc0148dd490f3 0x82c0868c1d0356 0x1dcc6f649318b96)))) (q (q (q (w 0x1ce4160828e93bf 0xd8c36684611d7e 0x2de413483771a9e 0x1b844ef89a488c3) (w 0x277e1c690388e73 0x1b8405c873912a2 0x377c47e40b9815e 0x1ce62d785d711e2)) (q (w 0x1794506c5af10c5 0x39c422a4aaf83fa 0x32025a2c1ef1ff6 0x2d3e22c815b05da) (w 0x7f422887491321 0xb9c7fb811502aa 0x1984442869716ca 0x1ce439d90170e0a))) (q (q (w 0x224c3dd82690df2 0x2244511888913e6 0x2cc46c088e28e73 0x16bc2eb85c311e2) (w 0x1c44516873b09e2 0x1eec7c583c10e72 0xa0239cc6ff1126 0x405c38888851136)) (q (w 0x23c448585d70e76 0x8ac5a28b4f03fa 0xcb4198830f0d66 0x206413486f90e72) (w 0x3e2c44489cb0f36 0x1ce637f88930f76 0x373c148807b1975 0x242c45f8ac905f6)))))) (q (q (q (w 0x2d3c0fe81f911e2 0xcc4187822b168a 0x3e2c39c83b3065a 0x224c40c87bb0f36) (w 0x24f413486f90dfe 0x39f45a7473992c2 0xf046a88b44969f 0xaec629873e968b)) (q (w 0x3ef434f822b0522 0x1b4419089d9065e 0x2d463888269061e 0x3aac53a82e51a09) (w 0x9a437c8b5106da 0x2d3a5a8c7110e86 0x45402a8b510766 0x2d140fe815502b6))) (q (w 0x2d425b6c6f904d2 0x5540ad811500aa 0x294c3688b8496fb 0x9a437c8d5916a2) (w 0x294e47885d71216 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(23,108312969494662),(38,9076838540037124710535),(44,10330361346455935041543),(52,900803498021822473),(70,1121527164602957921),(71,900812294652559497),(72,105564995911824),(87,626467481986069718775355588628),(91,113260906135695),(92,5132021612429292696282166200573972),(105,15827698258648691277843),(112,100067639189659),(113,56826302738945650591973523),(123,1918587496001439842308),(124,67103500276667713489936531),(129,6789217066326187810969),(147,12617996332616565121031),(150,16321605477540953281576964),(151,7121258456903845126292),(153,716156463526068356),(181,1270082716897075218),(186,9335052421375286550675),(187,75564874335441879278280851),(188,1008912431551160473),(190,1589822351347335190),(191,1139548704904274066),(196,11806335077677747380245),(199,703187724824897537175839735820),(201,549702808392734963764938588302),(202,67103537305263849730130062),(217,28412155085398837223964697),(218,86441664383096057816621070),(228,67405731727066671241920652),(237,115465033918148489311936534),(244,711654512695975969),(262,55616823417926319323906193),(266,633901773675207332047424520352),(268,869283249036443676),(282,762601591975086493424551100422),(292,1062975419295572101),(295,1026918033095172228),(300,807160482324201356930176049158),(317,93693780387184392930508809),(318,84626615338612293112111126),(319,8762847738151551168705753575063574),(320,348491351847960971952087673631713541742742),(321,11843025890646184722440),(333,220455974060076),(338,62870046267194771252543621),(350,9482747977199800098966),(353,9335065917328412975263),(370,1067448230785368200),(377,11806208974138261053457),(388,864796143695265936),(389,123159329702032),(390,130857387475110),(409,19647258394216945212899336),(413,846777897163456660),(418,77380587377133459514589337),(424,215426352397781691466688806934),(425,345767763238335145307299757450892049375382),(426,15200680120022714261529),(429,8523260544995784310824),(430,66499000599473590939918484),(433,855785096552431766),(435,67103020796430335752716433),(437,29319919473846178935898120),(459,6247608625407180270233084032884756),(461,1396149423549374502),(462,15237452002731642806327),(463,7932955736791659724950),(465,9298023808193998979227),(467,4686035998005518393373),(469,68009715161141307633746065),(470,1148524020133961878),(489,32945590042491546430193692),(490,37478951172067865758367772),(492,9445602261633114284177),(494,103915996954781),(500,106115557081245),(504,9335083933376122888361),(508,113260906021007),(509,77078282130749907755303060),(512,1783461190794838047),(517,1711436585126035507),(521,1720444882952609823),(527,38083487868852574695555102),(530,1148557008704118973),(535,9408978994412817670304),(539,140200551743647),(546,1144019871287656606),(547,5152341179578412069757485218709652),(548,9445881522748464226476),(557,14094852773211485429791),(560,5192923329947704292502123213824150),(561,77682560577619534850367654),(568,616563963369094323335022846103),(575,69823804974946435258982534),(577,693269394247027544480156811270),(579,9335151505515361181897),(582,1031448572972146821),(595,1148544913740783817),(597,1040455773166575782),(607,56830744269935243949374416237887561732),(608,240188780588186987199350358025),(611,8707894637619850805385),(612,69823804916390844010201257),(614,693309293558915852772340604950),(616,224306412503116),(622,1585320401457225760),(625,14020088513049064480837),(629,1153060606586691772),(633,9335092958717990576297),(642,68629144009654251201440942259461283910),(644,9408654724793481027741),(645,77378373745327715944472721),(672,1031423831812808851),(673,1148557009912176828),(677,1751949738842415122),(681,1139531116677685405),(682,968373436358566035),(683,869294245496037512),(685,9224480056518695641235),(700,122608969900183),(716,1801492083522560018),(718,115465033918161135642271766),(719,126941712488478997090025498),(720,5192928284428645756663307559354556),(721,1144052860663341242),(723,140204578291884),(724,626473226745166383067648458924),(743,123709890871453),(744,9445872502354197463197),(759,1540281106178498585),(792,562214267069036816479660004715971211501590),(796,1022576255403432186992226877477),(803,129757741613220),(806,6287861431433450082987026082316294),(812,5071206587893929989214439466221718),(813,63475357754257671850197139),(814,100615985537171),(817,69823878703367138647023751),(819,77380661335251488196714671),(845,38387490413869084560539692),(851,77380661434359820144066734),(858,1878068121400131634),(911,7932969250889076744342),(918,1575594755924955752810001186000992777954711950580188962973),(924,23386847573716036932035766885963330014925847470100),(926,1153060608667254972),(928,12618009843414641926169),(930,9445881521098123124919),(936,824246153520529555),(941,77380661420849021262217422),(944,1153061708313116862),(945,125355601207437),(952,76473745668179311771254838),(955,9445872512251077689564),(961,1033125766064871882756),(962,477901681466904744458668204177),(963,216055242866692),(964,218254266122244),(965,1121526064957112516),(966,213858904293420),(967,222652312633348),(968,224851335888900),(969,7748447747163028619411),(970,9076897086833086128283),(971,10330505466592283009046),(972,1855536379099578400),(973,3547445),(974,15301525545),(976,3350799),(977,3547409),(978,216057927548972),(980,3252501),(981,1139516820879220884),(982,3318037),(983,2629943),(986,3449113),(988,3514649),(989,3547417),(990,3219739),(992,3318043),(993,3416349),(994,3514653),(995,2547999),(996,3318049),(997,1108016365720461478),(998,3219749),(999,3252517),(1002,3252519),(1004,58337681405931764137058449),(1005,3542193746400837730332),(1006,220458121805900),(1007,217707194990636),(1008,222657145061452),(1009,222105241501740),(1010,224854020571180),(1014,15302459560),(1015,37783433305389451108917273),(1017,2140029502323630850052),(1018,53199193175658590463164552),(1020,3137847),(1023,3547447),(1024,5111781306086673683860640257933472),(1025,12987079838376621506589),(1028,9408947493957323702462),(1030,3350847),(1031,869295344739147911),(1033,71939609626716073085943942),(1036,3547457),(1037,3252551),(1038,9002880406064719110292),(1039,218259904036963),(1040,3285319),(1041,3318087),(1043,3481929),(1044,3514697),(1045,1824007332880343058),(1046,4095636601008770613294),(1047,217709342736460),(1048,9002857885317668872340),(1049,1837518131762454546),(1050,124826092304153396034289690),(1051,3318097),(1052,3320778767723590647824),(1053,3318109),(1054,8523251547150365327510),(1055,8744707058774215925929),(1056,77378373745326616365760657),(1057,9408978994412616229012),(1058,7674552683927042113669),(1060,3449175),(1061,3514711),(1063,7268863929193220677766),(1064,53198639737299335484866695),(1065,6247229764068414440926157362839558),(1067,762589200042650530362150666244),(1069,762589200042650530363560067078),(1072,945824577910268267328631742508),(1073,544988887534764064),(1074,1026915284316102793),(1076,604183654732200676539210301577),(1077,11437373174605322534943),(1078,3416421),(1079,3383655),(1080,3481959),(1081,4021840609816753848364),(1084,76775866384068990456938662),(1086,1040455772025577638),(1088,4990042272347147856988088550359193),(1089,9076838540037124972679),(1090,1040455772025577641),(1091,115767265224433358701256726),(1094,3121529),(1095,2629913),(1098,140202833862860),(1099,1153061709319733421),(1101,1540340484101824594),(1102,77380587633871626778149068),(1103,563017031751532604),(1104,15302197321),(1105,126459139391609),(1115,8117414157133615865989),(1165,76775608017030628871798920),(1167,4563938349694791472537718855139464),(1170,1035951070872805472),(1171,1026913084218744856),(1174,11806208974137992675345),(1175,105015844151468),(1176,626471412766127622371092439173),(1225,126459139653753),(1240,12618036868861838114889),(1241,12618036870511105556559),(1242,626473226892776309469433274421),(1243,828761848849604741),(1244,9076653869361651949718),(1245,6936804533563372576901),(1246,1720444885033271358),(1247,14093884498192558907423),(1248,6383316631413488566420),(1249,1720444882952806462),(1250,28412966809682178847457300),(1251,28412966809682178847457288),(1252,1540298698834763846),(1253,3383639),(1254,3383607),(1255,18740379517029239962648584),(1256,18740379584583234373206036),(1257,3416445),(1258,3121505),(1259,37783433323428041827393568),(1260,130857387319462),(1261,11437553330685045284895),(1262,544759509646406076895413289100),(1263,9335174031760170688681),(1264,3468379716618840866835),(1265,13023973324872827199510),(1266,12655038443398636167190),(1267,123710025072799),(1268,1540282755446104086),(1269,1396149973036736534),(1270,11437373172956055117855),(1271,1148557009912430812),(1272,1153061709319864540),(1273,3383679),(1274,9408965508355497320607),(1275,56826191963905616159858828),(1276,11363464594523139842073),(1277,11363568183911840456729),(1278,871587465716047383480655937568),(1279,106115691282591),(1280,136902083149888),(1281,105561169920064),(1282,8053653528),(1283,3137657),(1284,9408979022453518598337),(1285,1715907196182986784),(1286,995362044612689952),(1287,105559626096665),(1288,1148557007965921461),(1289,77077544414117043620905126),(1290,38387896273767753061204000),(1291,1724931989905735712),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,105563384512576),(1295,833201119059836952),(1296,29319919527919614859722784),(1297,3514721),(1298,29319919527907518889558048),(1299,1445708813008764960),(1300,19647332235247982129446932),(1301,115465033918161135642271814),(1302,9445881522748867313852),(1303,100065826373686),(1304,4686036011202409668663),(1305,3137857),(1306,9408979022453115945148),(1307,1035953273654157408),(1308,57429843203460139597349006),(1309,73751411801025943365296276),(1310,84122639171612),(1311,1112492474403037332),(1312,106115355779241),(1313,68010268423848631332905102),(1314,1387138925356941332),(1315,3579060201952221798408),(1316,344406301463664826438296545811037097812125),(1317,3320765255823988736044),(1318,9002857885867424587923),(1319,1098981675520925843),(1320,12147925126),(1321,1038062860307178659925579203507385371593272538695557548779064321605652),(1322,3088693),(1323,2531449),(1324,544965795038658580),(1325,9408695262688423854230),(1326,9445881522749001547998),(1327,855784545856987271),(1328,8449437547607555735699),(1329,9408668240540568223894),(1330,140754468380829),(1331,77380587606836832189685934),(1332,105015844151461),(1333,3416373),(1334,1265544484197122068),(1335,5192928284428498061084938158391454),(1336,1071983718196240553),(1337,7010591510958125162646),(1338,140200551833772),(1339,140204713124024),(1340,1153058410314768553),(1341,3449209),(1342,544971293066657824),(1343,1720444883154198590),(1344,950360688727212182),(1345,9335052421375286984858),(1346,77075773324008039138902151),(1347,119998505593084561550655492),(1348,1153060608667254963),(1349,115465033918152339079282710),(1350,7932928714643804045462),(1351,100615582834820),(1352,10330415389651463372805),(1353,215421214167891416914290016281),(1354,1265541735216627734),(1355,14020097521897922011165),(1356,11437553318590417354790),(1357,7121289990348647751840),(1358,106115557138606),(1359,125909249630372),(1360,711652310518341665),(1361,314473646016451012195346997273),(1362,8449437548707872874653),(1363,1135033015347019909),(1364,139100905971886),(1365,1098993770953416725),(1366,66497856775239681491239059),(1367,66797837551691871193407513),(1368,869299744127836317),(1369,37783433305411993916112928),(1370,37783433305410893599178784),(1371,103374594950228148538884118),(1372,1387141674270367780),(1373,1121496924677243028),(1374,12618144956902162448454),(1375,38388006895683750760792096),(1376,2039904),(1377,76473819387575779514982550),(1378,11806488200064608370720),(1379,1396149973036736550),(1380,139100905914525),(1381,38387896215219308503482400),(1382,9408668240540769550486),(1383,75566866777478066511241399),(1384,138555176222816),(1385,2810167),(1386,100617327853740),(1387,11437553318590417379366),(1388,1711437685778513980),(1389,927853684095951003),(1390,37782916796576829731733536),(1391,1148554809681158351),(1392,1544788004811014176),(1393,15385147558008749203476),(1394,68009604521225754697244822),(1395,2039894),(1396,140754200477880),(1397,28412966809694825110355993),(1398,136902083264576),(1399,10330505461644010881029),(1400,125909249327237),(1401,9445602261634255151261),(1402,1873515038850056200),(1403,136900472537128),(1404,139644487065687),(1405,1441249191900184608),(1406,828759099466383400),(1407,549700692219197856098387468438),(1408,10330613552982870114321),(1409,11806479192865219412000),(1410,74355948497810652302508182),(1411,11437801079793988935711),(1412,9002857885867559002276),(1413,19647258394216945212899348),(1414,29319919505397767626555414),(1415,1040433780048076967),(1416,66497856896837421320347788),(1417,15301419049),(1418,14093884496542821785631),(1419,77378373754333815486283921),(1420,92363875885065),(1421,77380661164111953577377937),(1422,141303955308668),(1423,9408830389920510238877),(1424,9003042556543501705380),(1425,2531609),(1426,9002839869819446468756),(1427,15237582613718174720022),(1428,1121499673590669476),(1429,756683907134595081),(1430,1121500773102297238),(1431,1139536614974136484),(1432,864776896871931929),(1433,1720444882952634419),(1434,12987070831177568067609),(1435,1148554807130644649),(1436,6937193211099269804917620864696407),(1437,477902286077393007963029151904),(1438,1445673074249875476),(1439,1261089811427696662),(1440,11437373174605322436639),(1441,38386973855493775927328800),(1442,435612610616322763330503279049835930656788),(1443,6715326459403781218327),(1444,117656267792479),(1445,9408771818932743168154),(1446,1396146124611698710),(1447,435612610616132115422792332304440208072724),(1449,1144019871287582878),(1450,1121523316177813670),(1451,963857191877664901),(1452,66497856833787026402869393),(1453,109957673000977),(1454,118209782145156),(1455,900799093062967305),(1456,77380661420849020926410911),(1457,9076694401758298259591),(1458,139654017376430),(1459,1071983720276615343),(1460,9408708777335394304030),(1461,9076870067985174544455),(1462,16071268686640419761972743615297345095938826478949837779968020),(1463,9076626847213796245527),(1464,9445602261634590695440),(1465,9445602263833815277713),(1466,8523224525002509770911),(1467,4686017978110256078873),(1468,9445872482560169549984),(1469,75564874335441879278280861),(1470,15468495261835317683181092758862256672061882924252315653447700),(1471,9408708773487305965734),(1472,626464157218722868461999202452),(1473,117661166788679),(1474,1108012517093875847),(1475,9445881518900173889726),(1476,1022420481855627428),(1477,1022418282630906004),(1478,1067447680156934276),(1479,14610258205025279508553),(1480,15301812265),(1481,8523224525002509566087),(1482,549700692145356836058130727057),(1483,9298023808193663434908),(1484,828761849185206425),(1485,8449437547608159715461),(1486,9076874545743393079471),(1487,77380661434325732129390767),(1488,9076626847213997645974),(1489,846777897163571348),(1490,8523251547150365376687),(1491,8523251547150365401238),(1492,79169199677481),(1493,67102172214685994126139542),(1494,77378373727311667563593878),(1495,1148518522441425049),(1496,5132021627240442073776506730184861),(1497,864788446912512165),(1498,71939277553794800009076881),(1499,77380661434328480975610037),(1500,6494006103054195196039),(1501,252558206272996199300352745478),(1502,1121500773102297223),(1503,139101174472878),(1504,73751264213560905203613829),(1505,4464566959640202780692),(1506,544971293200875552),(1507,767600205018338591858888204310),(1508,13422764073),(1509,1026930676807442462),(1510,5192928284428498160184473341567135),(1511,1026930678418055222),(1512,15436030053),(1513,1135032463845720185),(1514,9371986446864738533545),(1515,12618144956902430924870),(1516,9002857885867424759941),(1517,4624934140076169162931527503552660),(1518,42540468506039465927905355483297071324),(1519,106115355779217),(1520,1787959290313760772),(1521,7121289990348714803263),(1522,10330568524683647590420),(1523,1396163717401862163),(1524,1396149973036507155),(1525,725166955476254736),(1526,13909236883231651323929),(1527,9445872497403442348204),(1528,7564052382712339865754),(1529,1823973793681547270),(1530,14094708658021262041135),(1531,11437229051169969717255),(1532,62871559003799854209179781),(1533,9408979023552426025150),(1534,6383334645262242160775),(1535,11806479192865621934111),(1537,11437553313092724842521),(1538,38083524784862568542208030),(1539,1711436584052031547),(1540,1720444884831576111),(1541,1720444882952527919),(1542,9408979022453853921468),(1543,9445881522747390484639),(1544,1396146124343336982),(1545,940931148534558564588571697184),(1546,1711436584052072507),(1547,544953148775776276),(1548,9335092938926110187689),(1549,2515249074903823188992562502352900),(1550,71637267518359673010102420),(1551,1720444882952634427),(1552,1720444882952659003),(1553,141304223744064),(1554,141295700901952),(1555,1098999269787467924),(1556,6491004974942431212025287014883360),(1557,115465402853049207104331808),(1558,11806488233050628382752),(1559,344406301565081826216675123445727327658134),(1560,5172638446277990141194655717916862),(1561,65893578449967793822720146),(1562,990910128676315293),(1563,1720480069539807326),(1564,74356870862035935812698271),(1565,1783486482179801134),(1566,14093884496543492988990),(1567,1720444884026376251),(1568,11437229051169768464409),(1569,1837529677708247086),(1570,1819489987478298665),(1571,11806488200064138600480),(1572,1860056473280430142),(1573,38387896201692564689485856),(1574,7748194933777994114737284432904236),(1575,1117002666804551721),(1576,1117018065336598648),(1577,16980353230),(1578,76473561164703735578198173),(1579,106115154485405),(1580,9445854496202427998391),(1581,1720506457818873950),(1582,139654017458350),(1584,38388006895683750760775712),(1585,1783495277937418316),(1586,1720444885033402462),(1587,12987070831176427241489),(1588,12987070831177568362525),(1589,9261364504478491115668),(1590,8523395679381877997718),(1591,7121271974300132548756),(1592,40546078726349731936860903593536077972),(1593,19647332235249081641074710),(1594,74357461319984127709347974),(1595,9187347846801680384148),(1596,66498484090639526938181777),(1597,828761849185288349),(1598,11437274089915626545177),(1599,1067478469435760772),(1601,11437445232199360462895),(1602,51509674068472335329081600336944316420),(1603,92918531629193),(1604,7674638256168252850309),(1605,1026930676673224732),(1606,1026930679089143872),(1607,1026938925426352192),(1608,14020088513050138124341),(1609,981886983952621719),(1610,12986944728737324990481),(1611,12986944728737324933137),(1612,73753219784628593025654932),(1613,515044718053547161499015979150),(1614,1540353681462583378),(1615,1540298698834763798),(1616,29319919527919614859411478),(1617,7010591510958125006983),(1618,37782510954696409440813088),(1619,5192923329947298464133601450860704),(1620,8449491592453157101716),(1621,58337681405931763935740049),(1622,1153058410180960440),(1623,12986944724889504325663),(1624,1099008066954502308),(1625,1860038328989663254),(1626,1121526065091354820),(1627,52896666541324006669254792),(1628,824246153117843588),(1629,100615985488004),(1630,9187519006128649724039),(1631,75264155684703896891342982),(1632,62870636553997930703454343),(1633,609136019573626447386241253544),(1634,140204712665245),(1635,1121527164602982497),(1636,1842020078028251140),(1637,1148557009912316094),(1638,58337681405932864185557137),(1639,53198824209243672341971077),(1640,9408965514402811355326),(1641,9408961009155392938168),(1642,1035925232349929606),(1643,8449437547608159789189),(1644,4612122917624860639254),(1645,114859759342597481028755488),(1646,12617964804669589348377),(1647,3088695),(1648,554009278781251606),(1649,544969643463712790),(1650,75566940623003906559590578),(1651,9224493560170953719986),(1652,66498668580611457920770182),(1653,10330415389651731947542),(1654,10330613559580208341014),(1655,10330613566177009647636),(1656,103670074941846170930438166),(1657,5152304035938174120216531913924758),(1658,3375225),(1659,1148544913942110409),(1660,3539065),(1661,2302073),(1662,1067452079008948356),(1663,1153060608667033757),(1664,77380587633871626241056925),(1665,9445881514501254660255),(1666,1139548160517439645),(1667,1148557008569901229),(1668,127008962584740),(1669,314466089898014497342797111321),(1670,1387141674270367764),(1671,140204444229816),(1672,9445881518899099820187),(1673,38388006882169101775986713),(1674,130307430326444),(1675,74357461301979076927676551),(1676,71637304344289428509073540),(1677,1148555910400819431),(1678,10330505461644010897425),(1679,76473782561670216627486877),(1680,11363487113620989648916),(1681,567034875600269069930091192456),(1683,544953148775776264),(1684,11806208974138932191257),(1685,7379449814194140029060),(1686,16913375373),(1687,1099005318040944804),(1688,11806488200064943972400),(1689,9408852908469007302810),(1690,1153061706366836926),(1691,66498484090639526938230929),(1692,11437553318590417379350),(1693,138554371571901),(1694,1153058410314866869),(1695,11363464595622852796441),(1696,11806353092076257116189),(1697,12986944727638752886815),(1698,8523224517304988532871),(1699,7748752081750438496607742378762272),(1700,8523224525001905701000),(1701,7932955736241568268438),(1702,9408708772936409096342),(1703,8523224525002509721750),(1705,8449437548707872800916),(1706,626473226191728011716364329117),(1707,9372054001961546399910),(1708,9408663734191356371094),(1709,115465033918161135172050969),(1710,1031424932129874068),(1711,1099004218327728277),(1712,96718677692073663508422681),(1713,15237433991081509568534),(1714,8301958157414907936913),(1715,139654017433777),(1716,9335083926778918805640),(1717,8523251547150365376678),(1718,1148548762367180998),(1719,1837528577726980174),(1720,1139514621720789020),(1721,1040457421293019305),(1722,711647912471830561),(1723,9408965504507206557855),(1724,15436030025),(1725,15237433991081979469849),(1726,115457101791187840623108118),(1727,77380587633871626241040558),(1729,1139532205316579349),(1730,10330568523584068886553),(1732,14832746653),(1733,779215655408902277),(1734,633893913775676830700539207837),(1735,421966752096624259329823143097241952206852),(1736,15385147558008279416877),(1737,16040902799),(1738,13909236889828251287559),(1739,12027736547755672788998),(1740,945889557857517472536567668758),(1741,37783433305411992103944221),(1742,6493907013966452818001),(1743,633883637795520632507118895132),(1744,1697874653382606856),(1745,139651466641528),(1746,631425892489710327135999434904),(1747,828762948898201733),(1748,100617462030469),(1749,1472738107891236910),(1750,10330613552982870097937),(1751,1139536614974202029),(1752,9445872482559229943961),(1753,6789217067426303516838),(1754,1099005318040682605),(1755,14093884498193632993367),(1756,140204444229813),(1757,626452065303857769845063417908),(1758,42041297915282561720822145164371886213),(1759,10330307299411780313096),(1760,38083524784862568542150686),(1761,12986944728738600001553),(1762,103366625956788304536084501),(1763,1031445275041407124),(1765,12986944727638752878617),(1766,6789194547778630516869),(1767,8523220018653901873302),(1768,130307430383757),(1769,15906668685),(1770,1130537661654139028),(1771,544968543817842724),(1772,62870599741582824055120008),(1773,11806488200064943783967),(1774,12839492372788973019164),(1775,106390158035981836829073433),(1776,7748752081750438496603893685411872),(1777,84628017435285879810891796),(1778,1148557009173881015),(1779,63477573954799910717945228102432727127),(1780,633901773084911518938060529812),(1781,131404123218092),(1782,1153058410180567209),(1783,828759099802173573),(1784,1540278906014343187),(1785,761192459464155268),(1786,10330568524683177787400),(1787,12617996332616565071891),(1788,824251651548455047),(1789,12618036865013211799574),(1790,9003002015350494126228),(1791,8117513258868225253510),(1792,1396163716931960851),(1793,30830486416546749686530052),(1794,38386900045993434027507756),(1795,9408979022453115568285),(1796,1144031963700273247),(1797,15302459513),(1798,123709689569425),(1799,1148557008301383839),(1800,1148544911861473446),(1801,15436677241),(1802,124809335308436),(1803,10330469432297236119560),(1804,10330568530181138620424),(1805,240187571441019956135555612716),(1806,16710811672),(1807,628942455813101224312129699972),(1808,2039832),(1809,30829305680793252013326340),(1810,8781690611767021191318),(1811,77380587633871626173907101),(1812,30224768984008543076139012),(1813,3320765255821304053764),(1814,122113313990051685577596960),(1815,8744747577974843482260),(1816,9076622342514455814294),(1817,9445800424966601416864),(1818,864795044384989340),(1819,9002857885317668872356),(1820,9076838540038265684103),(1821,1783478785128718412),(1822,1648378493358686257),(1823,9408668240540165546134),(1824,1031424932129742981),(1825,9408965508355497320620),(1826,990907379897245829),(1827,11437373172956055117849),(1828,1071983720276615337),(1829,963883583378350217),(1830,1387190602537803812),(1831,130857387212871),(1832,74356870835014338048475289),(1833,15827545123067422515222),(1834,15237433991081509568537),(1835,103367843486942513972305945),(1836,1711437685778645084),(1837,56829324605287432133439569433671221335),(1838,103374594950219900188172295),(1839,69217054412140212074381445),(1840,12617996332616565317651),(1841,2576175538225075449395465706487852),(1842,100617461989529),(1843,933476609773169363829119238199),(1845,9076653869361651949734),(1846,124826276812127629019258942),(1847,9076901570639759335590),(1849,11806353092076257017881),(1850,7932955736791659626649),(1851,860284843727527968),(1852,1112492474403037348),(1853,1711437685778645052),(1854,1387199398966370324),(1855,1157564759124418752),(1856,12987079838376689066064),(1857,115759333124481663594061846),(1858,51509674068472335439780080278497861653),(1859,810742502202318997),(1860,1387212592636117012),(1861,1387177408666705956),(1862,14093884496543895789647),(1863,143617668984422448746939432964),(1864,1711436585125765173),(1865,9076653868811761819798),(1866,30829748429675369062522886),(1867,1819524072808636460),(1868,1139540463197888669),(1869,1396207697866973206),(1870,11363464594523140005933),(1871,33551012273072582468943916),(1872,103374594995273491332653087),(1873,14610114074992051601452),(1874,10330568516986596392967),(1875,15089828495700107870212),(1876,5172583969358076896419974768468118),(1877,440756830163169145189180882972),(1878,14093884498192559104071),(1879,14020088513049668321325),(1880,869283245211238428),(1881,7748648029807154386458399899836438),(1882,55617340012335922936791142),(1883,12617996332616565071879),(1884,14020088513049668362285),(1885,67704494910301063121977368),(1886,93702598165064096694992915),(1887,106115691372716),(1888,74356059178275094828253334),(1889,9408663735840623763606),(1891,1837538475210555468),(1892,77378373745326616365752473),(1893,59847953106111429574983815),(1894,1720444882952626235),(1895,9408695262138332397718),(1896,9334903781686459678748),(1897,1035923583082487951),(1898,5172633493307947841262007134445718),(1900,1148557008100139191),(1902,11363433064927097757716),(1903,136354542321736),(1904,7010591510957521100935),(1905,54709649410832983379918876),(1906,1819489987813892140),(1907,631425893006340754539971584148),(1908,88521356869660),(1909,141304358510688),(1910,1540340479806816278),(1911,13909236889828251312135),(1912,1148524020670898357),(1914,71635791567149200395419796),(1915,59243416400319521383055493),(1916,1387176309222187044),(1917,30831113605845255811284996),(1918,114859316620739711664037924),(1919,5756032705080064180249),(1920,9445881514501053210783),(1921,62569327548896196110172296),(1922,1040457421158785193),(1923,77076068480927015890034836),(1924,5608458752490387791896),(1925,15435636777),(1926,53199193144132843315757192),(1927,10330320810210796642311),(1928,626464157218668824716580651153),(1929,7010591510957722427527),(1930,1031427681043259561),(1931,105015642783903),(1932,5192928284428498070106432943407262),(1933,9445872502354264948909),(1934,99516339626118),(1935,6678405983748827086872),(1936,11363649248705133297709),(1937,8523224525001905586323),(1938,1040432131384615062),(1939,10847144917140509089798),(1940,4462608014484834334956961408409748),(1941,8523251547150365376681),(1942,8523220020303169265814),(1943,1139511872942481555),(1944,6789226074075533926550),(1945,11363685274753373192237),(1946,115464222261428487545389103),(1947,76775866384068989785850022),(1948,633902378470293668717298966711),(1949,76170776127303093832450181),(1950,628947897897719350262158770324),(1951,72241804224151581202047130),(1952,9408979025203170083004),(1953,529900603873446858035872211110),(1955,1139536614974136489),(1956,9150233644881875771401),(1958,9445872502353861918877),(1959,9335083936124767641753),(1960,9371950409822926119070),(1961,58337681405931764137042065),(1962,1148554809681133743),(1963,76171329678278180971315364),(1964,29319956398883712532529156),(1965,1148557009911980201),(1966,73751264213558706180432020),(1967,9482747976646218530880),(1968,9408965514402811355295),(1969,9334903780586948034588),(1970,14093884496541143916583),(1971,9408965512752537133215),(1973,10330505457795518857223),(1974,846825344332520074560618029138),(1975,127004733988935),(1976,27204041026120535947534340),(1977,77077839584549018143350918),(1978,5172633493308243056721180897829014),(1979,1062975419631083653),(1981,135805055565988),(1982,1112515015532159109),(1983,77682892790150197620842646),(1984,74356280539203979342659716),(1985,38083524784862568407949342),(1986,51510140578750918046434048998929317910),(1987,100617327526020),(1988,628943363872488966842255401110),(1989,10330568530181138620436),(1990,1153058410315161784),(1991,31133160660864922755940356),(1992,6247705145133200958469876819853316),(1993,9445872513899338244253),(1994,9445881522747994398879),(1995,5192923320879358670314356899561526),(1996,131407076245671),(1997,11363464594521126412293),(1999,77380587633871626240901277),(2000,115461677160245397711233118),(2001,1148557008569901247),(2002,633902378470293669817414828225),(2003,77380661434359820748185790),(2004,9445881522749001294014),(2005,1387212592636002324),(2007,1950091627557322772),(2008,422001312835811051288696157515889651105798),(2009,633902378470275654319527698622),(2010,1026943871618064480),(2011,15302197369),(2012,8523251548799699968166),(2013,7121280983148990349448),(2014,9408879933363091505321),(2015,11275280487),(2016,77378373727311667563585689),(2017,1040457420286337199),(2018,61662338081325388810788996),(2021,8264843959344669401113),(2022,127001042673703),(2023,62569327476838052316414088),(2024,633902378470208070085325979805),(2025,23386858736338801507992409703094841768152264843414),(2026,77380661434351570652618924),(2027,12986944728737727643665),(2028,9445881522746182525087),(2030,8523301086194899755143),(2031,422001312835816003955621464240004060561414),(2032,9335174032860554731704),(2033,631425893781212119518646886557),(2034,77380587633871626778149073),(2035,68009751991577410062631048),(2036,73753182891143743202107565),(2037,10367493555622657843225),(2038,1148544913941913775),(2039,71334740861516989099909265),(2040,11363464594523139973161),(2041,139100570427549),(2042,5172640916414970042948776526864541),(2043,1130507972356915350),(2044,2068998919981883341007817906733060),(2045,10330469431197724491796),(2046,67103463518288104782012566),(2047,702645111263600673),(2048,77379554490089513927573649),(2049,97019507005258390101475335),(2050,9334881263145949929620),(2052,1026913084621398046),(2053,13423149177),(2055,933476609773169363829119262775),(2056,1022421581367271574),(2057,1022608294668062850242853920850),(2058,15436906617),(2059,1153060608063275196),(2061,9408879910273145995433),(2062,76775608129653606582771881),(2063,6247229765579793089887425762836486),(2065,3320778766623810576400),(2066,7139722646575285913658079693742096),(2067,106389051217816168939388937),(2068,109959216627784),(2069,1646712),(2071,28412966638541544381030407),(2072,122113314269277611589206048),(2073,9335174032860554731703),(2074,983136),(2075,77380661434359818600587447),(2077,5192923329947298464133601450786961),(2079,4464503896599559348244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ec086807b1b79 0x7640fc88bf14a6 0x23c42eb890b16fa 0x38443598c9c94a7) (w 0xecc564832d1aee 0x2db448588f114a6 0x1e6c4e58f8b168a 0x224c44488190f76)) (q (w 0x1c4413486f90dfe 0x18cc1218af094a7 0x1dfc529893c96a3 0x2bc05c87390dfa) (w 0xc344ec8b3894a7 0x270c3a383fd0d2e 0x1be42f290130d5a 0x308c186c9f31396))) (q (q (w 0x256c13486ff1112 0x2bc05c873914a6 0x1b2467947398dc2 0xb040d3873f0396) (w 0xbb41488251057e 0x3e241fe893108ae 0x82c13486f906da 0x8ac28b891a94a7)) (q (w 0x1b444ec832f110a 0x23da48dc269061e 0x15448d85cb14a6 0x4545a783b31222) (w 0x2d147c5815502b6 0x224c3cd88190f76 0x294e37c82690dfe 0x1cfc06686c910f1)))) (q (q (q (w 0x1be414882c1057e 0x382a43cc30104d2 0x230c78b8879010e 0x1be41b68f891b9e) (w 0x32043c5cb04d2 0x246c5c2847f0102 0x21e637c86d10646 0x373c0438ac911ed)) (q (w 0x9a440c87bb168a 0x224c3cd88790df2 0x312043c5670dfe 0x7143498e0d09ea) (w 0x1c541d8873f02f6 0x2a4667829082f7 0x362c0bd82a305f6 0x345a88931115e))) (q (q (w 0x5ee09d814104d2 0xd5c78b823b1a91 0x246e0a0813b001a 0x12fc48d85cb02f5) (w 0x55c02a800d001e 0x21c08a81410276 0x2d1444489cb0c9e 0x1be413488190f76)) (q (w 0x1bfc449879b10f2 0x407472440878ace 0x1eec7c5891082f7 0x7e404386ff1126) (w 0x3f42043ca5303b2 0x383c39b88e3058a 0x21c51a87110ed2 0x1e6c7c58b450b96))))) (q (q (q (q (w 0x1bfc44988190f76 0x1592043c2690df2 0x2b940e684ed0332 0x2764544888505d2) (w 0x3c5c6e786d10da6 0x9a410583f51592 0x21c49e41998b96 0x381c44b8fd4810f)) (q (w 0x258225fc5cb0ed2 0x1ce405780b9010e 0x82c48f40878dc2 0xf143f147398126) (w 0xf2c3f143c5876e 0x1afc23043bb8776 0x55408a8d4f072e 0x1bfc44987bb0f36))) (q (q (w 0xe5e5bc81d906ee 0xb0c1cb903f1201 0x1dd45bc81d906ee 0x21e45b781568587) (w 0xa543dd879b00aa 0x1bfc3b584631126 0xddc13486f9072e 0x11862128da4872f)) (q (w 0x24e44a0830d19e9 0xb0c1348567072e 0x2bc2b3808708c2 0x17fc5ee40878172) (w 0x2be38886f10ed2 0x5a2043c087129d 0x237205cc59b0f7a 0xc841b64087810e)))) (q (q (q (w 0x9a4186416994ea 0xe5e189832c8587 0xff433486d11ad5 0x16744e184990d2e) (w 0x272c4f9856d0ae2 0x2dac2b544618df2 0x166e3a689c30d2e 0x105c2088e5d1775)) (q (w 0xd2c1a68df51a1a 0x1ffc3dd879b1396 0x296437f88931112 0x2fb23b4c1230622) (w 0x35f437f86971c9e 0x273474d812313e6 0x172c05747bd8246 0x33bc7c589391202))) (q (q (w 0x250467d86e10246 0x1ef467a48799266 0x1da448fc9330812 0xa4a3b4c2790c9e) (w 0xd346fa825300aa 0x1bfc44987ff0f76 0x48c1888a590456 0xd1c1c8876910f2)) (q (w 0x2e23b4c0870dfa 0x1f4c2b681af030a 0x388c12f854901a6 0xb4402d80630732) (w 0xd346fa81551a1a 0x1eec3cd89cb1c8e 0x224c44488910ffe 0x2e609183110dfe)))))) (q (q (q (q (q (w 0x75400480070295 0x30c29c89e70142 0xfac5df80a91bb2 0x1dd4182903b07da) (w 0x152471140a18b96 0x36ec6b1856d01a7 0xff420b80a11272 0x76448088b50f7a)) (q (w 0x15402d806300ce 0x27cc6fa815508b6 0x224c44487bb1396 0x113409183470ace) (w 0x9e405c86e10ed2 0x24e2050c64f010e 0x282447385cb03e2 0x1eec4a08155198a))) (q (q (w 0x1b8437f88930142 0x21c091864f0172 0x3a52050c76904f2 0xb4472e82af0732) (w 0x391c1a68df51a1a 0x1ffc3dd879b1396 0x296437f88931112 0x167205cc1230622)) (q (w 0x61672b8d631f9a 0x27cc2c389391b76 0x48c32788891396 0x1da437f81af889a) (w 0x21c13c80b9126a 0x2da2050c0a10c9e 0x13640f88fa9207e 0x172c2e185d31272)))) (q (q (q (w 0x1bc46628a0911ce 0x1b8405089410ed6 0x193c13c87690172 0x9ec05c40a1810e) (w 0x9ee091831114b2 0x48c67785871271 0x24cc0d789348ed3 0x1ffc3dd8df504f6)) (q (w 0x2c6a0d7c64f1126 0x6bc4a0876b084a 0x24d445a87691266 0x9ec48c8de300ca) (w 0x1eec6fa815503b2 0xe4c37f88930ffe 0xd1c32786fd0142 0x1a4a050c0870246))) (q (q (w 0xa8c62a816f1a6e 0x2ab20d7c30105f6 0x16244d2427b81fe 0x16244b147698142) (w 0x18cc79b8b5490f3 0x1bb414882fb035e 0x22dc13d800d04d6 0xcb419783b30456)) (q (w 0x23c453581af8bae 0x1fdc4c6890b117e 0x34e46778f8b1ff6 0x1543a183110dc2) (w 0x48c0aa81d902ae 0x15b420b80d2916b 0x48c4e58d7b1ac6 0x34c3f581ae81a7))))) (q (q (q (q (w 0x179459881e5120a 0x22d44b1895b1172 0xc4413c86e10c9e 0x7640ab80550e86) (w 0x18c033812302aa 0x6be091815700b6 0x179472b8f6f0b39 0xd3469c825312b6)) (q (w 0x1ec44e689cb13e6 0x2840918769035e 0x26b20d7c0870622 0x172c2c48913015e) (w 0x24063708f8b11cf 0x1ec44e6886b11cd 0xc4437088791202 0x26442eb8fe290f3))) (q (q (w 0x33bc478898d1216 0x1b840918f8b1ff6 0x113c73e828e91cf 0x2844d2444f85da) (w 0x136474485429203 0x1d9c6658fa90c0a 0x138426145439322 0x14a412f861f093e)) (q (w 0x178c3ef8a4b0faa 0xa9c22c49198bbe 0x2a1a499c3bf0662 0x97c0008e5d1232) (w 0x24cc09187df0faa 0x48c1a6864f03fa 0x391c20283ff0622 0x150e2a1890a9233)))) (q (q (q (w 0xc4443586ed1232 0x219c4808e4707fa 0x27344e58827102e 0x1edc3dc87bb14d6) (w 0x9e447387b30f62 0x21c05081af10f2 0x164c81441af92c2 0x6bc05088b51dbe)) (q (w 0x48c0aa81f919de 0x21e447347b7810e 0x1ede04380a10f6e 0x1f8431b84db0d25) (w 0x151c2f18f910e5a 0x33742b8873b0a8a 0x23e4000803f0bae 0xecc1e089b504be))) (q (q (w 0x1f7c22c87cf0faa 0x1bc4499844f1dca 0x26344d681fd0e22 0xd1c32783911226) (w 0x1ecc53582790dc2 0x21ac3dc88171396 0x391c20283ff07fa 0x21e4188834d04a6)) (q (w 0x1edc3d889cd1a72 0x604380a10246 0x48c69c8da312ed 0x365c4108854889f) (w 0x151c4fd803f0b7e 0x15c430d84dd0c3a 0x113c66585dd0ada 0x4376854303fa))))))) (q (q (q (q (q (q (w 0x34e443583fd10f2 0x272c4338e47069a 0x1ec43dd8a6b139a 0x193c38e87b70f66) (w 0x21c18880a10246 0x27cc0c24001835e 0x6162f281231396 0x2840d780011405)) (q (w 0x6be1c68cac8003 0x1b8400089df1349 0x78c54940018142 0x449e444f880e) (w 0x21ac1fe85428003 0x29ac4e68e471a72 0xc4409187b30f62 0x16fe2c6896a8a87))) (q (q (w 0x1bb449185431bc6 0x1c7458e8ae88a87 0x1ec44e68d390dda 0x16242a1812319de) (w 0x21c1a3838f134a 0xe3e4b080a10002 0x10442b685491f61 0xc441a682570bca)) (q (w 0x150e2e58a0884af 0x8b41178a870fbd 0x1774196832f0732 0x40d412b89a91996) (w 0x391c1a683fd05a2 0x1ec453589cd1396 0x48c4948de30f66 0x21c18880010142)))) (q (q (q (w 0xb1c06140a19202 0x117c00689ff014a 0x33fc13d903b116e 0x241c1f685d707b2) (w 0x1dcc2c68b5f11da 0x7640f881e500aa 0x48c117c15702aa 0x272c12b8d7a88bf)) (q (w 0x1ecc3d88a6b139a 0x48c2f2845f04af 0x1cb67d48c5288bf 0x1bb42c68fb312ed) (w 0x273472383fd0ee6 0x16fc22f822f0f62 0x1b8409180a115ee 0xe3c48080870002))) (q (q (w 0x403a000c93d0ed2 0x27cc20485e51386 0x446e40879112 0x159c25c85948003) (w 0x27cc4e18e668143 0x15c2117c5e51112 0x4ac1a6838f807e 0x1b842eb8f9e88bf)) (q (w 0x1434706853e8b7f 0x19dc4d2476989ce 0x136428886688f6f 0xfd42738769161e) (w 0x244a3b4cde90c5a 0x1592410c20b1796 0x1b2436587130ed2 0x1b846f48fe507c2))))) (q (q (q (q (w 0x82c3b4c5cb0c5a 0x23b448388278df2 0x1edc42ac587128a 0x177407780e50c6e) (w 0x209c48647b78be6 0x2f52413c94b11e6 0x662435c8e91c6a 0x244c5a886e11976)) (q (w 0x13c679487992a2 0x22d63198d7308fe 0x12e43a1894f1222 0x198428b84d891cf) (w 0x1594587848f0cca 0x1b0436587150e26 0x2442480c6330dc2 0x1cec43589198416))) (q (q (w 0x18cc78d88e71202 0x172c3708743104e 0x3942b388278972 0x17cc2ee800101de) (w 0x241c10588b491cf 0x21542c3894511da 0x159c3db88e710ab 0x4077874301ca)) (q (w 0x22123dbc5f30bba 0x1b2436588e79bfa 0x151477688849247 0x13442b28e151992) (w 0x248c44e84db090a 0x175c37085670b2a 0xa040c98fd29247 0x2f540bd8cbb05d2)))) (q (q (q (w 0x272c4918b511c92 0x242c37f85d71112 0x1edc4a4898d11e2 0x17742f685f30be2) (w 0x3bc3a180e50ace 0x64e370800101e2 0x1b343828c5b1cb5 0xc8472d42818d92)) (q (w 0x13b41fb86a91c2a 0x22741628e3509a6 0x1d0c140873b0e6e 0x1c146bf42e98dc2) (w 0xba41fe84390e96 0x238c44489cb13e6 0x23ac1348b770dfe 0xba637088e911f2))) (q (q (w 0x161c36088210ed1 0x3f9448c862c8f6f 0x1ede2e586e10f6e 0x272c4f98c370501) (w 0x124465d42818e0a 0x1bfc48989e7185e 0x172c37082811112 0x1cbc2b2894f0d9a)) (q (w 0xfd42e586e10d96 0x72c1b6894e9043 0x7240d186c50da6 0x13b427a86130aca) (w 0x1cdc44e84d309aa 0xfd41f08b0f1042 0x159c3db86231bd2 0x3942e586e10e86)))))) (q (q (q (q (q (w 0x56437f8f488397 0x19a23dbc7b11112 0x76c34b849906b6 0x272c4f98d5b0ae2) (w 0x1da40ec821d0f6e 0x161c13c86c10d92 0x32cc3db435b823a 0x15940ec821d0a8a)) (q (w 0x22747f284ed0c5a 0x172c370835b0e6e 0x1454334435b823a 0x1b2438986130a36) (w 0x134c7a845158d82 0xf845878515113a 0x14563118de907ea 0xd6c4b98b7712ad))) (q (q (w 0xba40e581ad0a2a 0x3942b386370b0e 0x172c37080ef0e86 0x23cc5bb81ca85d3) (w 0x72e077899712ba 0x1b8443589010e75 0xd6e2e586331e36 0x392424c86971455)) (q (w 0x279c48145159ae6 0x22244e589f30a2a 0x1cec7c988790dfe 0x3c6c37088271202) (w 0x72c1ad85cb0c66 0x3943a180ef05d2 0x2402309c5670002 0x15e40cc47698b96)))) (q (q (q (w 0x1b844a289071ae6 0x3bc1ad861310aa 0x3c6c3b4873b0e86 0x161c37085670c66) (w 0x3942e582e90396 0x153c64c41998002 0xb745c284d90522 0x39245ea847f0a2e)) (q (w 0x11fe31986f91ae6 0x11fc4a88b771285 0xf8458785870332 0x1da439d87371f26) (w 0x72c3198f1b06b6 0x1d0c072856705d2 0x172c370800101de 0x38542a28f6c8333))) (q (q (w 0x1cdc44e84ed0aca 0xa0428a86e10bae 0x1bfc44489cb13e6 0x263447886f904d2) (w 0x3bc07281991292 0x23da0c9c1930002 0x1b345ba419981de 0x37a43168ac91fca)) (q (w 0x3edc4a889130416 0x402a0e5c5cb0dc2 0xa7452442e98b0e 0x254448985d10416) (w 0x3940cc81cb05d2 0x17cc2ee85cb0dc2 0x23e433e88ec8397 0x72c000435b91ca))))) (q (q (q (q (w 0x3edc62841cb872a 0x123c26c447f8b0e 0x1b841058a488c27 0x11843d847b78b96) (w 0x1edc489811d1c32 0x1744035829d04de 0x25444b189731256 0x66423f858705d2)) (q (w 0x262c00083950396 0xb0c4a741938326 0x269437f88890397 0x9bc7a6447f8326) (w 0x22242eb8fb7061a 0x122c00645d18dfe 0x174447b47b78b2a 0x11fc4d2894f01de))) (q (q (w 0x37520c9c1930002 0x6ac04e8d1f092e 0x2b245c08931183a 0x382a23fc20b0dc2) (w 0x82c3a18567116a 0x30ea2e8c5dd0332 0x15c42ce8a870a06 0xc3c79087e29043)) (q (w 0x4540908dcf0f1e 0x265423f82c91042 0x193c61089710a2a 0x1e6c2e580e901e2) (w 0x3942c389f31126 0x258437f88891396 0x11fe2c381990ba2 0x244228ac04f06c5)))) (q (q (q (w 0x11fc4b085d196ee 0x64c3a1877f129e 0x127c4e3447f8002 0x11fc4d2482780b6) (w 0x1d0c174877e88ff 0x64e23f89a50326 0x140c174c03b1c05 0x3c40a985710b3a)) (q (w 0x37720a9c5e501d2 0x209442c8d9717ae 0x20962b3859488ff 0x17cc23048558c2a) (w 0xddc5bc8eb1023a 0x1a2c3b4485984d2 0x3a6410f873b1bd2 0x252476885d70ed3))) (q (q (w 0x1b84226885911d2 0x216637f88892016 0x852435c5871315 0x21ac42c4879843e) (w 0x64c00080ef01ca 0x1a5c262865e90b3 0x1c142b287470b2a 0x175c80b873b0d96)) (q (w 0x159c37c819907da 0x1bfc44489f301ca 0x253c2f286150dc2 0x2694000819310b2) (w 0x21643ba898a90b3 0x119471748b58326 0xa046f38d051d7e 0x27cc4e5826906ee)))))))) (q (q (q (q (q (q (q (w 0xa062eb83ed0bca 0x1594019884f1221 0x15142818e0303ca 0x15c42ce81591186) (w 0x1b842f28b010ada 0x11fc30e484f8bae 0x4840a88cc913fa 0x209425c8153109e)) (q (w 0x193c38e82811252 0x3a407880ef01ca 0x224c3dd8775089a 0x288c44489f31396) (w 0xfb42f286ff1122 0xa062a2856c82a7 0x22d40cc8153129d 0x26940c988590002))) (q (q (w 0x48402c4153927a 0x64e090882680b3 0x16742b682d51385 0x34e44b0447f9042) (w 0x48c37f88930ffe 0x247c49f4821934a 0x329a410c1531042 0x120426188ed07da)) (q (w 0x1dd437085650b0e 0x1dd42e5862d0a46 0x159413d87b68903 0x242c1f685d70dc2) (w 0x7642ee848111e2 0x15140ac8e570ae2 0xcc7778039007e 0x1eec2b382791c46)))) (q (q (q (w 0x224441488891396 0xc44091834d13b6 0x1ffc723841707fa 0x8b46c744819126) (w 0xfb419588e50462 0x367a413c3110766 0x213e4c586150eea 0x117c281847f1c05)) (q (w 0x213c2f28e570b3a 0x10442408393104e 0x391c4ed83fd082e 0x1ffc3cd89cb13e6) (w 0x39437f88931112 0x3bc18883470246 0x1da2413c0e901e2 0x1da62eb83ed0eea))) (q (q (w 0x1dd61f6877510f1 0x208432788271349 0x34a0a9c00102a6 0x272c0918d63071e) (w 0x1bfc0c2888881a7 0x54e0a9893c871f 0x208647482c311e1 0x38546b580251235)) (q (w 0x5042c68cbf0da2 0xdfc134890b1976 0x25240ed8ded057a 0x162436b85670ee2) (w 0x72e0e589f31396 0x253c0edc2bd1bd9 0x1b5c07281cb022a 0x35245ab8e1e8397))))) (q (q (q (q (w 0x18cc02a8d6b1236 0x7f423881590da2 0x258413481db0b1a 0x277c3a1856706fe) (w 0x76c08a81530dae 0x72c3d88ac1129e 0x72e0a986d70002 0x208415ec5e50f31)) (q (w 0x16bc2eb88f11662 0x407785890396 0x72e0a986d713be 0x1fb23b8cac102a5) (w 0x1a5c66387998b1a 0x27cc4e585e50b3a 0x3e841378d549043 0x25c44888b13061a))) (q (q (w 0x179407788f71b06 0x2084494811d13e6 0x16344b848218b1a 0x7f40ac8b19109f) (w 0x216641089610f62 0x81c788829d06a5 0x1bb447b89111186 0x18742d7858d16b6)) (q (w 0x45408e81510c36 0x159c410885d10b2 0x1854077874301ca 0x54c000894f0bca) (w 0x31620a8c7710396 0x1cea0e5c7730dae 0x23a476885d71f42 0x1dcc22686d70396)))) (q (q (q (w 0x3bc56089f30bca 0xfb410d88408397 0x253c47b88c306f6 0x21742f28773192e) (w 0x3bc56081cb12e2 0x40a981510b1a 0x7f43ff827e82a3 0x193c4b08d3919e2)) (q (w 0x72e36b89df0246 0x34e467887f91515 0x258413fc5e50812 0x27cc23f43538246) (w 0x27fc488447f9396 0x7640f2903b1c5e 0x1ec458081591186 0xfb467f806b08fe))) (q (q (w 0x1dcc47b8d831252 0x1b5c072864f06a6 0x179409180f101de 0x3fe472b43538396) (w 0x179409189cb1ac6 0x112c1738cc688ff 0x40ec6f48e2f13fe 0x1ec458088bb0436)) (q (w 0x13ac26c84f908fe 0x1b2c38a87130aca 0x175c1f68cff0e76 0x1dcc2c68af711da) (w 0x9fc0e583531402 0x1d0c072864f0ee2 0x3c407781530dae 0x48c1a3800101d2)))))) (q (q (q (q (q (w 0x7e468e415182a2 0x72e216903a82a7 0x23c20a8c1511279 0xd4e37088fd0a86) (w 0x23dc4c584bf129d 0x3bc0a886e11352 0xe4c3ba444b8002 0x33142eb89910ed2)) (q (w 0x2c1a1a9c6e106a6 0x2bc44989110ffe 0x360c4c589610dfe 0xd1c1a989a51352) (w 0x54407286e10896 0x16fa057c00101de 0x16fa1a9c7111f2a 0x1c442eb88971faa))) (q (q (w 0x1b4436988e68897 0x25c223fc2691ab2 0x13ae4c584bf8b0e 0x26a22a1c31118f9) (w 0x3974711415182a2 0x2a421f82ea8ed3 0x3c44350826505f6 0x18540504771840e)) (q (w 0x3fd470540a1815e 0x151444d88848eeb 0x3424585651c2a 0x1dd423f813b0282) (w 0x11fe07285d70dc2 0x3eda3bacb751e21 0x216607288219b8e 0x178c17448798bae)))) (q (q (q (w 0x1514174c56d0ade 0x159c0ac859510f2 0x11fc30a80e90c9e 0x224c3dd88891396) (w 0x21e60fe80f10dfe 0x1b4c13887b70ac9 0x1b843a88a5b06c6 0x1dd23dbc43d0bae)) (q (w 0x159445c8beb0da6 0x255c48e848b1602 0x21e42eb86e1001a 0x1edc08a813b0282) (w 0x3942b3847f072a 0x1eec050861501de 0x1bfc44489cb1126 0x40578199198a))) (q (q (w 0xb94349447f82a2 0x12147088ac91a0a 0x1b842b28dc7098a 0x159426585d70e22) (w 0x1982172c5d70dc2 0x1b4c3678ecf0eaa 0x45408e890705ca 0x131622582690de2)) (q (w 0x244417285e70501 0x22244e584c512e2 0x408a140c2690dfe 0x17bc3a08b0109ba) (w 0x7f408e85e7195e 0xa044b089291222 0x1eec05080e508fe 0x288c44489cb1126))))) (q (q (q (q (w 0x66466286ff1122 0xa060a88001015e 0x5b46828dd10351 0x198c132800d1592) (w 0x371c172848b090a 0x175c38886e10aca 0x2094174854508ff 0x185432781fd02b2)) (q (w 0x22244e588930f76 0x388a245ccc50722 0x15141a68eef05a2 0x250c23f83111c8e) (w 0x1ffc327848b12ae 0x9e466283911126 0x122e091894e88ff 0x3a407880e508fe))) (q (q (w 0x1514410859488ff 0x18542b3815905d2 0x272c44987bb0bae 0x13160fe86ff1112) (w 0x3a407880e50916 0x132e24285648917 0x193c23f848b12c1 0x66466286ff0142)) (q (w 0xa040a88001015e 0x94c1a6894e88ff 0xba4359854505ca 0x1eec3ff864f02b2) (w 0x7f444489cb1126 0xba60918b4685cb 0x1bfc66282e512c1 0x13144b042e585d2)))) (q (q (q (w 0x11fc174885505ca 0x3c4072864f0502 0x2bc0cc8cc501d2 0x269405081510002) (w 0x1d9c22581988143 0x1d9c1a98198815f 0x2524227895a8333 0x135430842819216)) (q (w 0x1a842df42e589a6 0x22743888767198e 0xf84537828105ca 0x175c662873b0766) (w 0x1d9c057819911ee 0x159c2c481510e22 0x1bb436b800101de 0x28649e80018142))) (q (q (w 0xa601480250189 0x15b2057c0a111b9 0x6662f681518a8e 0x3c42140c5491cc1) (w 0x200c5c742e5840e 0x15b2174c4dd0c3a 0x4b63c1812d0a92 0x3c8a1f0c5d70ee1)) (q (w 0x2ba225c37d0262 0x2d4c184444f8b16 0x11fe05280c48613 0x122e47b8d21129d) (w 0xa0431882d10fc9 0x15240928e0117ce 0x1ffc1888bc30c9a 0x343415788891396))))))) (q (q (q (q (q (q (w 0x296437f88930f36 0x13160958bf6855f 0x224c3ff8311055e 0x1f9462142af8dfe) (w 0x184675f883c8bdf 0xeec07580f30f1d 0x21e043894e8777 0x1bfc44489290586)) (q (w 0x18c637a90368587 0xddc35381c114e5 0x10c437a8b791db2 0x31041d98f968cc7) (w 0x1d044f48651065a 0x3efc53589cd1396 0x179c6c287b30f62 0x23740778567023a))) (q (q (w 0xf2c7c14693933a 0x27346868e47069a 0x5543d987b114d6 0xf2e07781230622) (w 0xf2c4a786631f7d 0x1d0c4ce86931222 0x258466288f703e2 0x2c8c68643cb91ba)) (q (w 0x105474a466382aa 0x358c3288570882b 0x29b40aa46939396 0xc4409181f101de) (w 0x272c4f4832c8ee3 0x5543d987b114d6 0x1b1436983648eeb 0x391c72987fc8f6f)))) (q (q (q (w 0x163c46e48258252 0x21e60918b0090ab 0x226e4e689cb1d41 0x83e10783830689) (w 0x31fa1a2c54f0da9 0x3440d940098012 0x19bc46c40d18632 0x13621c1c8cd0367)) (q (w 0x36419348b58d12 0x209206cc6d50aca 0x1ac52348258832 0x1b842eb8d00919b) (w 0x3bc5368cee91b3 0x378a473c3110782 0x95e09185e504ae 0x192e3258e870ac9))) (q (q (w 0x198a475cfb51319 0x7b468e46638246 0x24663ea887a83db 0x6a248ec0d50225) (w 0x3fac7c5491f9866 0x3c2c4b84923880e 0x1f8a49ac9291263 0x7c446d49398822)) (q (w 0xf1471648f591ea 0x16de2db861e927f 0xbbc22b49418a52 0x24fe49f8405136b) (w 0x151c38689b110c1 0x20e402e879093b7 0x56c4f0902f09a2 0x187426e880301de))))) (q (q (q (q (w 0x221c54549e78bca 0x221e20c812913ca 0x288c58090251cad 0x222444887bb1396) (w 0x27f609185e51126 0x1bd418d83451e31 0x350a500c7110dc2 0x36ac2524a0383d6)) (q (w 0x2af432a82d30a06 0x270c3a68b330692 0x17946cc84090256 0x33d44e689cb13e6) (w 0x103620689b49457 0x131414084111fbd 0x307c32649b58622 0xa044da832b098a))) (q (q (w 0x88481d44c58622 0x19360f88be48443 0x26d646481f51159 0x109451acfbf1339) (w 0x371a212c9611352 0xde47e04a4781ca 0x294e6b88f629493 0xc1a536c2810f05)) (q (w 0x1bc451a4a6f856e 0x258426c8fa31f52 0x170c7db8a2d0d12 0x109437087110e76) (w 0x49c3c444259352 0xcac07980eb0d66 0x20bc525822d1dba 0x23dc5df88030592)))) (q (q (q (w 0x179426e83ed0766 0x3784449879b0826 0x224451185e50c3a 0x1bfc44489cb13e6) (w 0x237433e89e6824f 0x253c4888bbf1492 0x13143dd83ed11ee 0x224c3ff879b0766)) (q (w 0x288c2f2861d1bc2 0x22244e589f31122 0x24a449e81270dfe 0x2924488412787ce) (w 0x2efc0f881df11ba 0x13141f688f7129e 0x1ffc3cd89cb13e6 0x179437f88931112))) (q (q (w 0xf9c494893d0766 0x49e4b08425024e 0x884461858f16b5 0x1cec382874b07fa) (w 0x288c30d861d0b5e 0x1b84444889113e6 0x19cc4ce42218dfe 0x23741948001045b)) (q (w 0x20e40728dac8e0b 0x137440187ab1bc2 0x27cc511894f0c3a 0x22444fe87bb1396) (w 0x1eae2f288931112 0x4041b282710019 0x1bfa401c6f91d7e 0x23dc80584b90f56)))))) (q (q (q (q (q (w 0x2374382893d14ca 0x49c49485e50442 0x175c0f44221884a 0xde410a88411d92) (w 0x23da0f4c1d90dc2 0xabc4ce81871762 0x13147668fbf2016 0x1ffc3cd89cb13e6)) (q (w 0xca437f88931112 0x61e49481d90bca 0x61c488820f1279 0x17940f4894f110e) (w 0x175c0e58f4c830f 0x7ec48888f71186 0x61c46e81e503e2 0x10947db81d90dc2))) (q (q (w 0x49e4b08221024e 0x402a0c3c58f12e1 0x1a9478041cb8b1e 0x23dc1a98a3483d3) (w 0x83e0f581f71222 0x1162110c0af1469 0x20643dd8d6304fa 0x1bfc09188931112)) (q (w 0x153c31e856484fb 0x3f6478c83391402 0x253c37a8a75176e 0x27c4344822104fa) (w 0x24a43708567112e 0x26a410781cb11ba 0x8867db81270766 0x3ea437a827d129d)))) (q (q (q (w 0x174c51284d907fa 0x24a411085af0b86 0x26a410781cb11ba 0x8b2107c1270766) (w 0x3e5451a4221815e 0x179c48882211552 0x24a44d481cb041e 0x1f844ed8530841f)) (q (w 0x137474b8de1106e 0x27cc51184550c3a 0xbc417a88191396 0x29f444988891122) (w 0x24a41d985e50dfe 0x314037800c8443 0x66c307850f108a 0x3c5c3a881cd02e2))) (q (q (w 0x13144a78135172a 0x1ffc3cd89cb13e6 0x2a437f88931112 0x29941fa8f4d127a) (w 0x244447b88c30bae 0x7ac0fb81ff11ba 0x179411081d903fa 0x159c494820f0e86)) (q (w 0x1be1d981271f6e 0x3efc8058cf71339 0x1cec34485c309b2 0x1b844d48711145a) (w 0x2d9c35184d8841f 0x2abc39d8bef0e26 0x253c2c788dd015e 0x342416084871456))))) (q (q (q (q (w 0x122437086330c86 0x3efc805867d133a 0x49c7db8929041e 0x1be432f406f80de) (w 0x1be037898a824f 0x3b9a107c5f3110d 0x3322110c5d7021e 0xa04753427d80c2)) (q (w 0xabc4f4845e855f 0xa0444987ff0f22 0x2a42157c8891396 0x272c6a342c180c2) (w 0xb5434e42f593e6 0x1ab44e183398e8e 0xfd62548bb486a7 0x207418d836f1005))) (q (q (w 0x10941c7894e884b 0x23741f3848d1b5e 0x26740e58633015e 0x19cc612900b12c2) (w 0x1bc370871d1252 0x3332212cfb70c2a 0x4cc0ea448d863a 0xb9421f80a9108a)) (q (w 0x3e4291852f1186 0x15a426640f9840a 0x1a247f741338932 0x1834302861309b2) (w 0x4142eb852301f2 0x1b5419a8dc681f3 0xcd42a784d8866b 0x121c32184a70e62)))) (q (q (q (w 0x18cc3788d09015e 0x1dfc4ce84890e22 0x1b840e58fbf2016 0x3edc30a806f0dfa) (w 0x243a037c425089a 0x14a426841cb9b62 0x238c09a820c866b 0x2efa106c8e9115e)) (q (w 0x1096691829504ca 0x53613580dd0299 0x109604183050849 0xf043f08ee508a9) (w 0xffc3d244c59282 0x240c76c8904899b 0x7c466288e28a63 0xf2a2b4c8cb120a))) (q (q (w 0x2bc3a1871d184a 0x48c67545c38652 0x3c407487908c7b 0x187425e85708d3b) (w 0x306a25ec9411c76 0x13742b884fb0b66 0x16da2d9c61d0c36 0x1b42d98e3b0a5a)) (q (w 0x1e243c3879f097a 0x22ba036c01301ce 0x1dac662847b060a 0x3c405c45b38862) (w 0xfc28186551c06 0x16dc2ce89a88b6f 0x15c4140806f04f2 0x208c3eb45b78246))))))))) (q (q (q (q (q (q (q (q (w 0x3da3a3c4a50e0b 0x4c01d806d0a92 0x5640aa856d0ae2 0x8f434586468ea3) (w 0x241c4868e430912 0x230a3cfc7111206 0xfb41bb89110f0a 0x23723c2c1d911ee)) (q (w 0x1f5e33887ab830e 0x200e4ce8a0d1411 0x236a40ec58f1c25 0x1b844014823815e) (w 0x10c448848038fae 0x179c0e586f117f6 0x1bc3b588030bba 0x230a0e5c7d71046))) (q (q (w 0x12e42978e0b084a 0x288c30e81870716 0x1bfc44388911222 0x1bc4ce894f1352) (w 0x200e3eb81cb1046 0x200a41bc58f1c15 0x72e4b081cb15f2 0x2843b583cb1279)) (q (w 0x358a1e5c1cb029e 0x22244e589f30b6e 0x179409186710dfe 0x72c4d4893d129e) (w 0x3a424045b78796 0x1bfc07280f101de 0x253449d80b91346 0x9e437e83cb0b6e)))) (q (q (q (w 0x72c0a780a100de 0xabc26841cb92c2 0x23dc245854701e6 0x12ec29280f90ad6) (w 0x1e6c0c389111186 0x163c5ad89cb1126 0x137437f88891136 0x1bfc4488a230c3a)) (q (w 0x3e641b894f0396 0x14f427484e70c85 0xf0474e8458830f 0x2e02157c311098a) (w 0x23dc08282050bae 0x163c6bb8971055e 0x18cc7a387111222 0x177c2f38837129e))) (q (q (w 0x288c07c85dd0bc6 0x224c44888190f36 0x24f40e5806f0dfe 0x3e63eb8823103a) (w 0x26a2102c22f0dfd 0x3e40e586ff010e 0x21e3eb8823103a 0x272c1a6876902b1)) (q (w 0x222420287ff0f76 0x338c07880e91126 0x48c18880b90dfe 0x337207cc94d1276) (w 0x19440728dc70a8a 0x23dc1a68cef0bae 0x239c3ff87bb1396 0x48c18888931112))))) (q (q (q (q (w 0x253c4ca89710dfe 0x3e43358671127a 0x72c043814f0142 0x1d42043c06f04f2) (w 0x6144f189e50f62 0x3e609185e50812 0x152475e874719b9 0x39742f1806d01ee)) (q (w 0x288c0ac87510026 0x22443ff87bb1396 0x305c37f88931112 0x2a7a036c1230cee) (w 0x9041f383811712 0x72e80a8e1312c2 0xabe46e817912c1 0x224c42187bb167d))) (q (q (w 0x26a21e5c6ff12c2 0x72c1e5838f871e 0x185403782af0246 0x72c2798960855f) (w 0x21c157894e8797 0x193c0368994855f 0x382c2c788dd202a 0xca403782790e3a)) (q (w 0x33bc555861a80db 0x48c34987b110ba 0x2f3439983428903 0x179467789a901ca) (w 0x17742f3891119f6 0x3dec32386e10902 0x48c36786d10912 0x90454f8f4f11ba)))) (q (q (q (w 0x1b44ce806f1c26 0x15046f98d688903 0x1b52245c8dd070e 0x3ef41ef831d107e) (w 0x26a41efc7110de2 0x191424580f90dc2 0x3c143198b511b5e 0x1c7403682410902)) (q (w 0xca403782790dc2 0x1b604382af129e 0x222434985c315f1 0x209c4d140878dfe) (w 0x21c4af80b9198a 0x23740f8812311ee 0x253c0e5893d0b1e 0x1bc13c86fd1c26))) (q (q (w 0x16cc598408780da 0x7940ec82210ad2 0x7c41948a5303f6 0x20dc05788dd071e) (w 0x21c036806f129e 0x230c212891081f3 0x72e0ef81f50716 0x58c691814d0529)) (q (w 0x1a2404f8083060a 0x24040d581a51a0a 0x23dc2eb810507da 0x3d1c4b0838b0396) (w 0xf2c3198b51015e 0x1bc2b3808701f2 0x384a043c06d03b2 0xf8448840f990aa)))))) (q (q (q (q (q (w 0xb0c4d4414d9186 0x9e447b8105029a 0x3e40f581ff03ee 0x1bc036808703fa) (w 0x1b404381fd11ba 0x21e37e859480db 0x385439f80e51f55 0x33aa0a6c6c90dc2)) (q (w 0x38fc0ec88f7022a 0x24f42178cc51a0e 0x4054709848907e2 0x33b447b41cb86ee) (w 0x4545ab8b7b0443 0x290475f8ec1177e 0x1a2c36486d105f2 0x90c7bb8a9f052e))) (q (q (w 0x24f42c78f7d0102 0x4054709848907e2 0x44a14bc37701f2 0x1cc43628dc701ae) (w 0xc8423b8ec10762 0x2a7c5df82a3050a 0x404453983631586 0x7c40778155022a)) (q (w 0xddc24483f10306 0x371a157c68b1d7e 0x3b041d886c50322 0xa8c142832108ea) (w 0x29cc1b18ac3153e 0x175c75f83772022 0x38242b6419187da 0x159c6e38f290a8a)))) (q (q (q (w 0x7ec3c242c3822a 0xb0c072815503ca 0x175c1f68191022a 0x163c34582af11ee) (w 0x72c1bb88891396 0x1bfc44987bb052e 0x12241f8893d01f2 0x1bc03690151c26)) (q (w 0x175c11041918ace 0x8f4760814d022a 0x191c36186d10456 0xfc449e86e10c86) (w 0xddc80a8e130912 0x224c3cd87bb0322 0x1bc03680f90dfe 0xc540908e288323))) (q (q (w 0xcb40aa89330662 0x1eec40c83c101de 0x72e37f88930f36 0x23dc2eb810d1c29) (w 0x3c1218a9f0396 0xfc449e8bd104f2 0x1b480a8e130912 0x3e40c8896103fa)) (q (w 0x3e6c0ad422180de 0x1eec1e080ef0396 0x72e37f88930f36 0xc3c3698a47065d) (w 0x4cc288879e852f 0x50426c85dd0bce 0x3408a856d0ade 0x1b5476785450a9e))))) (q (q (q (q (w 0x1c4437a8a750ab6 0xdb2099c3470dc2 0xabe36286cb1852 0x3c5c704874b122d) (w 0x1abc39d8ff707fa 0x2d3c7c5832f0766 0x159c1578dc701ca 0xabe14b81fd0dc2)) (q (w 0x342b681411c11 0x3946e385450aa2 0x1dfc157811502aa 0x8ac14382970266) (w 0x35e430a86fd153e 0x224c3cd87bb1032 0x1bfc44489f31396 0x72c47b85d70442))) (q (q (w 0x24f40c8896103fa 0x1b4709848907e2 0x9e45e8856701f2 0x4054345868900de) (w 0xdb473b8290850f 0x3408a805504ce 0x39407f815502b6 0x1b0c368863f1c2a)) (q (w 0xb0e37f88930f76 0x1dfc7a68261055d 0x206430a86fd1c7e 0x27cc449879b0f76) (w 0xa1c34586ff1112 0x175c1618a9f0456 0x9e45e881cb11ee 0x6444b081fd0442)))) (q (q (q (w 0x3e424483f1127a 0x1bc80a8e1300da 0x5040998e08850f 0x1544006856d04ce) (w 0x5540728dc70a8a 0x8ac14b8287022a 0x1a2434582c3153e 0x224c3cd87bb1af2)) (q (w 0x88437f88891396 0x7f40e588f70bae 0xfc449e819112c2 0x1b480a8e130912) (w 0x9e45e8856701f2 0x8ac0a6413380de 0x175c09986430c8e 0x25840fe81cb11ee))) (q (q (w 0x1bfc449879b0322 0x3e424483f1127a 0x1b8480a8e1317a2 0x3e6036806f04f2) (w 0x4ce7dd84211f71 0x287c46e89610112 0x382c134834704f2 0x28460c89608113)) (q (w 0x1b40378089029e 0xb64554408981f2 0x2861b88e37051e 0x406c78b85d11351) (w 0xc6c6b580a10472 0x20dc05788dd06e2 0x3e413486e10112 0x5ea044c06f00da))))))) (q (q (q (q (q (q (w 0x90405740a194ea 0x297a0a6cd090b1e 0x13c79280af0142 0x145c7a3814d096a) (w 0x2247248d730c66 0x159c037806d01f2 0x17cc35689b080db 0x1be4f989cb162a)) (q (w 0xf12044cfe90c95 0x153c58f40a197e6 0x5360a0836c81f3 0x15c20c8ceb317d9) (w 0x37da0e5c1210946 0x1b44c542218a92 0xa1e189901e80db 0xa5e03685871c25))) (q (q (w 0x1ef2157c3050fb1 0x2bbc3c742c38812 0x3124444431597e6 0x536138814c871f) (w 0xf1614883370529 0x9a41b886f91cd5 0x1b42c38e0a87c3 0x1096067878287e3)) (q (w 0x120639f86410685 0xa5a1efc6e107bd 0xa42227c06d089e 0xa8c5c289d905ba) (w 0xf2c22744a3961e 0x23da1e5c3f12016 0x204422a84bb83de 0x122c4d484090586)))) (q (q (q (w 0x13164a783f30766 0xc7c18e84a30019 0x131424044a38d8e 0xf2c2e58d5d1202) (w 0x1b4370864507be 0x113c1208f050946 0x18cc8058b511e8e 0x1b52240c29707e2)) (q (w 0x191439784c50df2 0x18cc7a382410946 0x1ec47fd88f68947 0x122c09189a90586) (w 0x128c78a894f01ca 0xf7c240810f0aba 0x19147828f4716a2 0x113c37086330482))) (q (q (w 0xf2c14b83f12016 0xa5c2c3806c852f 0xbdc3c687e680db 0x265c337892a852f) (w 0x2a8c6788c9e8587 0x22ba1e5c5e50246 0x1d2a1efc1f703fe 0xa321f8c70f0822)) (q (w 0x8fc08182fb0fea 0xe1c04182170126 0x113e0888b9a842f 0x3242240c0811b99) (w 0xf3c559448b911a 0x95474744a38b72 0x9545f0834c84ab 0x131618880e901e2))))) (q (q (q (q (w 0x28e428e80410169 0x9ca05ac15f03a2 0x9ce330865f00a2 0x29ca274c67112f9) (w 0x1bc44444f386ee 0x110e173844280df 0x14460fc81e31161 0x144448281e11171)) (q (w 0x146028836c83c3 0x39ba29ec3eb0e79 0x15f44bf45698d6e 0x37bc04582948b67) (w 0x170e35b87768b6f 0xf461e483d11809 0x1dc207cc5c501f1 0x15dc25b45cb879e))) (q (q (w 0x1a7c2578d6c896f 0x18fe1e78d3e8ba3 0x4e0ac801302a9 0xe40da87c71681) (w 0x4c0ac80f7006a 0x226c49187b101a2 0x1f7a01ac1230bce 0xe7a0daccdb182a)) (q (w 0xf6c0bb439f8852 0xf347f841778e2a 0x4b6536812c8c8f 0x192e1258b8b15e1) (w 0x3042328c5b109a1 0x1cc65e286ff19be 0x56418b80390fe5 0x1cc41a5834f0026)))) (q (q (q (w 0x224c3ff8be90f76 0x7f45e247338dfe 0x1d465038bf48e8f 0x9bc41e82e71c49) (w 0x3540a44769853a 0x1dde1bf8d488ee3 0x37e43c1c07f0019 0x112c1be82690526)) (q (w 0x272c4fd8dfa8f0b 0x3fec3d987b114d6 0xf0c6eb479f81de 0xe0454e8a3a8f7b) (w 0x1bac3b386a68f8f 0x151c2cb856a8faf 0x1fce2e681aa8fb3 0x30fa0fac1f51929))) (q (q (w 0x1ebc73948038822 0x17b475b47af8696 0x3a42de878f0a8e 0x16f641d80f101de) (w 0x1aa2411c1451729 0x197e332865f05c6 0x292a413c0950341 0x20de2da85b10bc6)) (q (w 0x15ba41dc6af113d 0x1c5c1a2483f8d5a 0x210609b8a84868b 0x1e0a421c1091745) (w 0x3a43c3478380ea 0x2f9c72380f68f0f 0x22be039847e910f 0x3bf245cc1ff1259)))))) (q (q (q (q (q (w 0x36d2473ca6b13a6 0x1b9465848e98dca 0xb341ff88369203 0x116422a861f0c3a) (w 0x240e336899a906f 0x24362f1849b138d 0x248e29485b50c3d 0x86c06685130185)) (q (w 0x2ae459181589257 0x1494586492d8246 0x2a540ac493b8bc6 0x195a4cdc05b04ba) (w 0x1ebc3588871059e 0x320c20283510ff6 0x271a1a8c12304b6 0x2b5476044c18982))) (q (q (w 0x16c01e81588f5f 0x1360268c748ff7 0x17542e2892b09b1 0xacc1568a7c90e3) (w 0x24ae319887c8567 0x270e06a80dd0341 0x9522d2c5a50301 0x191c07480f1077a)) (q (w 0x1e6c1a68a451572 0x1ef212ac3110ffe 0x3c3c17b49db8622 0x1e943c787e90242) (w 0x116422a82cd0fc6 0x68c1d181aa93c7 0x27967c2834a8747 0x184a4f3c6d91a5d)))) (q (q (q (w 0x135c2ed46038c06 0x179463045db89a6 0x1da45b28e2493d3 0x1c08947698aee) (w 0x1bac5c3808c93fb 0x281e74189bc9403 0x32b2506c5e50246 0x16ac38d4a1f8db2)) (q (w 0x28f2512c7950daa 0x368437f4a2b8306 0x28e60158564945b 0x28f6031805b0f11) (w 0x1d22523cf3f0ec9 0x5c0ad4a498812 0x292a00bc05d0176 0x6542ed40bb9366))) (q (q (w 0x33841c741958a26 0xe3e20c811b0dfe 0x10662f5840f0e99 0x144e3798fa31f51) (w 0x26ce3b586f31f49 0x2fe2289c76b0a25 0x24c7e74a5397be 0x17ac1c74a5f80fa)) (q (w 0x29ce655883c871f 0x208a19cc3390e95 0x149430c4823840e 0x4fc1b445e98bd2) (w 0x27f2542c6fb0646 0x7ec68e49fd8016 0x2a2e63182e89513 0x2c4254ac3e908e9))))) (q (q (q (q (w 0xbf617e8bdf07d2 0x309a3adc7170eb5 0x1cca551c6e5092a 0xb9c52e4aab8552) (w 0x2ab6388875f1afe 0x1aa2251c7070945 0x3c43c34aaf85ce 0xbd62f282f48f0f)) (q (w 0xade1d082b7125d 0x2a44078801514b1 0x14de29b88ae925f 0x24dc46a80ef11dd) (w 0x2af60fb8d9a926f 0x2b0e336866b1409 0xc6c19f83590f25 0x2d9c173836c8f27))) (q (q (w 0x21f2564c6f904de 0x154436a85a71e6e 0x1b9c37c86330636 0x1e4a56ac29f0542) (w 0x1e541d28ad50202 0x18cc37c85510daa 0xd0a1d2c6e70636 0x191416285518202)) (q (w 0x18cc13782a3048e 0x1e4e1d286e70636 0xdb436a8759155d 0x1b9c18d80d501b6) (w 0x1e4c330887d0a2e 0xd0a06dc6f90c66 0x1b9c1238645058a 0x121c38984d88f2b)))) (q (q (q (w 0x121c2d18dfe890f 0x4fc06f84b50daa 0x1e541518fed1592 0x21f4330851701b6) (w 0x1be400583a50f26 0x36e373831b0c66 0x341258af10019 0x18cc3308271027f)) (q (w 0x19221d2c6f901b6 0x1b5412387950aba 0xdb45b2875914ea 0x9c443e804f1592) (w 0x1b9c18d8633027e 0x36e1d286f901b6 0x91e37c84b31105 0x290a1d2c5391fcd))) (q (q (w 0x1aa2243c1710bee 0x5322aec71b09ae 0x78c471414d8df2 0x1a7c1a284d88b47) (w 0x1c6e09b8b92868b 0xc6c5928a63088d 0x22fc0f3890a8f27 0x34138892a8f2b)) (q (w 0x190e309864290fb 0xc8435082a30d1a 0x3fdc1b6875d0d7e 0x18cc37c842b0ede) (w 0x5a60b482a29107 0x1be46978fed047a 0x69c31484f69487 0x1a344fe8089013a)))))))) (q (q (q (q (q (q (w 0xc8453a85650302 0x2d8c1b18a811432 0x184c2e48a43072a 0x36c31986f90dca) (w 0x9c426c804f1106 0x226006887d0b12 0x184c4f38cfd1969 0x165436c81db0303)) (q (w 0x12b425980db0112 0x226006887d009e 0x190a0d3d00b1349 0x136434684ad8dca) (w 0x1be47f681690c66 0x5a6006804f04e2 0x184c2568d1913cd 0x13bc65a45c98c66))) (q (q (w 0x165c41644ef89ea 0x1d2c3a482cf0a0e 0x27cc449881908a6 0x1c1c64884e51112) (w 0x222c4e983c315b2 0x13d61908a68859f 0x1ca416684df1495 0x336c60a845908aa)) (q (w 0x1c9c1cc83d28c53 0x15b416886ad0e46 0x48c4e58d7b1caa 0xec01c8ab68733) (w 0x22244e588930ffe 0x12943828f2687a7 0x1c160778dbe8c87 0x183a29ec68f0a79)))) (q (q (q (w 0x3ef23a4c4d309aa 0x221a3a5c6c90e32 0x2f941a78013007e 0x1eec3ff812317da) (w 0x1b94672487d9126 0x18742d88e1a9107 0xd32443c4dd0c36 0x1c92521c34b1e4e)) (q (w 0x114e1e38453055a 0x298e4de82d518c9 0x277a55bc16f03a5 0x1dac31849df8dae) (w 0x12de02784b68c63 0x13ca527c6e9149d 0x84c1d54427884e 0x13ce088864a8757))) (q (q (w 0x5da1cfc145073d 0x1bec61c41778846 0x192e0868e5e8847 0x24ea321c03f0c85) (w 0x143c0ca449b8936 0xbf610d82fc832b 0x266a398c4050e61 0x29046d9493b823e)) (q (w 0x9a41f084211d7e 0x34b471783a28843 0x3afc1bb8f2a8747 0x2b261e382f29337) (w 0x21fc26885ed0671 0xac455c4ad59d8e 0x224c3cd83cd1cf6 0x2e5a572c88b13a6))))) (q (q (q (q (w 0x165c3934ae9853a 0x3afc1b245978e12 0xf3c4fc4aef86de 0x14de04b853693f3) (w 0x33742b685e30c85 0x14047564af78246 0x13fc27e8c6495f3 0x2c4657286fe960f)) (q (w 0x3da589ce150c91 0xf4c00981550502 0x224c44487bb1396 0x179c0f286ff1a4e) (w 0xdc45e042818b72 0x17042d64b158636 0x19542ce45c182e2 0xa542ab8b0e9633))) (q (q (w 0x1da472545578702 0x29047dd85170992 0x1b4419089d9110a 0x13261348b3706fe) (w 0x1ec43dd886705e9 0x290625a8c748ed3 0x291e38b8171148d 0x2c3e38b86050ebd)) (q (w 0x29121e9c03707a5 0x31aa58fcab90776 0xc6c5464b238d72 0x2ce62eb8c34951b) (w 0x56a099c2690265 0x298a13ec15504fa 0x17946894b3f8bca 0xee418b8c729683)))) (q (q (q (w 0x2d1e0919002968b 0x330a5a7c26d0545 0x282c75c4b5f973a 0x1032505c3c705e2) (w 0x288c17a440d9466 0x280a519c811102e 0x35020bec5e702fa 0x151c5104a038812)) (q (w 0xacc73d4b638bbe 0x2da611e878496cf 0x131c04580250491 0xa3c6a483010576) (w 0x13c80d823d16d2 0x2b3a124c2691ae6 0x1872263c2a30b4e 0x18a430f4acf8a4a))) (q (q (w 0x2dae0098f8e96d3 0x16d430c84df0e45 0x4741108b6a96db 0x2dae2f381e50e82) (w 0x28c25b7c4050f19 0xb1c5c64a318bca 0x9de0228276858f 0x1d6a5bcc11f1ed5)) (q (w 0x5bc666475b89ae 0xaa474f4b7d8342 0x29fc20984dd0c3a 0x288c6ed84191816) (w 0x2224448881913e6 0x103c0f58bc51126 0x2e0654e893c8833 0x2e1e3708dd511b1)))))) (q (q (q (w 0x2e364bd867712d1 0x138a1f3c3e71279 0x45c64244e189c2 0x1bc438b875e89c7) (w 0x2e246af833a971f 0xdcc3c94b958dd2 0x3a8a35ec6bd0d8a 0x1eb407a8be7080a)) (q (w 0x6411b87d10f9e 0x4b622f812c8f5b 0x1f461f482fd1e19 0xd725cbc1fd14f9) (w 0x27fc55b435d8b8a 0x25a2181cbdf0606 0x9240bd45c580da 0x5ee1348d6b1a9e))) (q (q (w 0x31da124c3fb1279 0xfee08783e5091a 0x32246c6551cad 0x25fa07fc10d01fe) (w 0xc3c488894f073e 0x1fbc1d38d0d13d2 0x3bc0f883cf0b72 0x16044b4439f8e0e)) (q (w 0x1956337896c874f 0x179465086ad1595 0xe9e2c683a692db 0x48c34985e510d5) (w 0x26744b8857f12fe 0x349c6ff1112 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473081297118850762317849),(2,220453289377796),(4,1067478469435760787),(9,1261025489527685125),(11,693328631907169929454030012421),(20,7674732831760427630725),(23,108312969494662),(26,1967609152768121632081322851926041),(38,74357461319984127709347991),(40,74356280566225577106915463),(44,10330568516987066195975),(52,900803498021822473),(54,16979533911),(55,113945944435592117216616479),(67,1008923977698181241),(68,5172586446448372684989348843765892),(70,1121527164602957921),(71,900812294652559497),(72,105564995911824),(80,19647295278696244109811718),(87,1139537711398584407),(90,3854088676190388249236063426576521),(91,113260906135695),(92,299612320325443395514253123604),(93,56826586148181901351099326660969087020),(104,28412155085388391460806675),(105,8376949633909195151582347344945156),(108,41543364945224170936755318475294425268),(109,127008962437301),(112,100067639189659),(113,56826302738945650591973523),(123,1918587496001439842308),(124,140202430685341),(127,10537312390),(129,6789217066326187810969),(147,1071983720075411639),(150,465557787439442404442638990741024547184644),(151,7121258456903845126292),(153,8523265057949247414408),(159,1031448571629682822),(166,8523251546600273862791),(168,1540282755714834454),(169,10330505479785952755729),(180,5172586446448372684998147017162884),(181,1270082716897075218),(186,9335052421375286550675),(187,9334921798841399500947),(188,1008912431551160473),(189,8523427187535832826025),(190,29319845718415974894657558),(191,1139548704904274066),(192,616563963479792805474123186308),(194,124830113842983000930181145),(195,73752924623214813747200200),(196,11806335077677747380245),(199,703187724824897537175839735820),(200,520014102812356786808349774545902649942038),(201,3468379739159299039239),(202,623989487800132324496889864342),(204,1540300897656692758),(211,16644636840),(215,9445854496202427998377),(217,1026904284836732952),(218,980563370873363775201135149088),(228,67405731727066671241920652),(229,12618036868861837647879),(237,9187577554022310420630),(240,864777999537676313),(244,9445881505703953555615),(246,10330505459994743455761),(250,12986944728737324965905),(258,69820152100728444130148407),(262,3732381837958938151758736755228688),(263,69824827285535),(266,633901773675207332047424520352),(267,6678482549341814923397),(268,869283249036443676),(272,1540282755445891091),(278,15436029993),(279,113949781466451338357882935),(282,762601591975086493424551100422),(291,1040455773166428295),(292,77078282130749906077515828),(295,1026918033095172228),(298,1072093854982382836655056953366),(299,2576106206328213556594696803000340),(300,807160482324201356930176049158),(313,74357719596934550942761128),(315,1035927981531652233),(317,8117414157133750182035),(318,123622995624112820179902484),(319,38386973832963681350492182),(320,20771641845889830722894291787378270230),(321,11843025890646184722440),(323,762601289743627086167227383814),(331,2140043014223769698320),(333,220455974060076),(338,62870046267194771252543621),(343,58337681405931763667296401),(345,544995482657988640),(347,12819341489),(350,15200689127221835259936),(352,10330415394599735599109),(353,1117018063188721767),(355,130302598029444),(359,113945944534679554819080245),(370,76472675441731484377055377),(372,980554901272057160655507292189),(377,11806208974138261053457),(378,124834577955048838641868832),(382,66498041319241612252029068),(385,549703714644373313368162967694),(388,9371810785588147372176),(389,123159329702032),(390,124830114095222515898785879),(394,1002816059321899812604786917382),(409,19647258394216945212899336),(410,15052980062794308763721),(412,115465919361883271307444302),(413,846777897163456660),(418,631423777976537835182761803954),(424,2089328375840462830992616904319001),(425,115465919361872275654205518),(426,15200680120022714261529),(429,1117002670026227740),(430,8080520668986331078804),(433,855785096552431766),(435,67103020796430335752716433),(437,29319919473846178935898120),(449,1026913084218597400),(455,4686017983607143129113),(459,1387141674538803220),(460,562209611018724086137806109663644539387929),(461,1396149423549374502),(462,15237452002731642806327),(463,6247460058395152385632812012904473),(465,623993416772076007855203000468),(466,68009641311112967805321352),(467,16710811720),(469,8301967182756440096913),(470,1148524020133961878),(477,2250741493063529701382),(482,6973684508163130572936),(485,38387195238940657437827097),(488,38085775287639561107390493),(489,1697904891965546503),(490,37478951172067865758367772),(492,9445602261633114284177),(494,103915996954781),(495,702640713217089569),(496,1040435979809628329),(499,139101174472756),(500,106115557081245),(504,1720444882952609847),(506,71939277553794797391716487),(508,113260906021007),(509,616552477245507292614983131281),(512,1783461190794838047),(517,1711436585126035507),(518,14130777953351474946080),(521,1720444882952609823),(522,2068961777548874065597864459100166),(524,113945944516662409476710431),(527,38083487868852574695555102),(528,8523265057949247512745),(529,7932955736241568268447),(530,1033125767164584837124),(531,869295345141883030),(535,9408978994412817670304),(539,140200551743647),(545,9372022455321329352886),(546,1144019871287656606),(547,5152341179578412069757485218709652),(548,9445881522748464226476),(549,1040432130579177619),(551,1031425481885761669),(553,114859759342613973703311405),(557,14094852773211485429791),(559,103374594981762691779411975),(560,8377207150223629689048501349703702),(561,77682560577619534850367654),(568,616563963369094323335022846103),(575,62870046294216368882516103),(576,7416419876731310383237),(577,693269394247027544480156811270),(579,68010157743385838343037070),(581,13909408048607880814645),(582,6936898554770341732061924385153049),(589,3579060206902842753046),(593,38388006895683748143300637),(595,1148544913740783817),(597,1040455773166575782),(598,1062975421309206734),(603,126457260597399),(605,85766269313049),(606,65803926046314127629115690897209737225),(607,1843272),(608,240188780588186987199350382614),(610,8052884153005523859052699559600149),(611,631423173033954123608812273836),(612,9187518986336433758377),(613,9003002015350762578068),(614,14499433610549794291756),(616,224306412503116),(622,1585320401457225760),(624,1711436586065436741),(625,51509674068472335329081600336944357380),(628,1035945570160263241),(629,786504),(631,1121523316177870989),(633,125906430894213),(634,860288146155643045),(642,68629144009654251201440942259461283910),(644,9408654724793481027741),(645,77378373745327715944472721),(648,711647910324084761),(649,9408979014206107541697),(650,7342659926432953974919),(664,77078356052819889910890526),(667,61964864567030738534408327),(670,9445872497405053116589),(672,1031423831812808851),(673,11437274089915827871769),(677,1751949738842415122),(680,9002857884217955877011),(681,1139531116677685405),(682,968373436358566035),(683,69822587363726335031976072),(685,9224480056518695641235),(686,9372081034555299414190),(692,1103486374659940518),(700,122608969900183),(715,1711436584253612092),(716,1801492083522560018),(717,63477573991950504935607605853692813374),(718,115465033918161135642271766),(719,126941712488478997090025498),(720,5192928284428645756663307559354556),(721,5829873724570430832665),(722,995397782834733202),(723,140204578291884),(724,626473226745166383067648458924),(729,1843286),(731,495231632795869496454140788870),(734,67299104185161602566683815973759426581),(735,1153060609606402205),(736,75566165760667020611018909),(737,1153060609405583580),(738,1139528366891671624),(740,5050891988826462662457761843183748),(741,37782510923150869070585881),(743,123709890871453),(744,1148544913740849359),(749,1135030266232430748),(756,12987079838376689000521),(759,4095636594410358423596),(769,8449613206687204286623),(776,8523265057949247438998),(777,125908712800453),(788,63144820480369490933441471402379542560),(792,1148557007093506231),(796,1022576255403432186992226877477),(798,84628017354219986402648089),(799,11363757329598631878681),(801,30830486416546752706707495),(803,11363757328498919055401),(805,8449347462419258081413),(806,84628386433217747979804692),(808,15053106167432971141196),(810,1026930673116053545),(812,5071206587893929989214439466221718),(813,63475357754257671850197139),(814,100615985537171),(815,9372054001961546662086),(817,26296350433634148407255060),(819,77380661335251488196714671),(841,8486074297584355565593),(845,38387490413869084560539692),(846,1842001386330562566),(851,77380661434359820144066734),(858,1878068121400131634),(862,63777921358654241313570964),(898,10330415388002196004872),(909,8523224525002509590663),(911,7932969250889076744342),(918,9445881522749001408702),(920,4464404830053214715926),(921,299601136839274751560570314774),(924,557121078272726585324201902213),(926,1153060608667254972),(928,12618009843414641926169),(930,9445881521098123124919),(931,4464548950739855474713),(932,1144037465621446861),(933,1148555909192319145),(936,11437553349376742924335),(941,9445881518899636977883),(944,1153061708313116862),(945,125355601207437),(948,10367642179909597126688),(952,7895918115861831000198),(954,232759023736076107084845989908),(955,9187518980837935972488),(961,92919001399433),(962,1040432130579267737),(963,1769943792292634630),(964,218254266122244),(965,1121526064957112516),(966,213858904293420),(967,222652312633348),(968,224851335888900),(969,609140250887782074883392061588),(970,8264852992934283845665),(971,10330505466592283009046),(972,16711975080),(973,3547445),(974,15301525545),(975,255041944922882352690147565590),(976,3350799),(977,3547409),(978,216057927548972),(980,3252501),(981,589848),(982,421966752096641590490151750466759366475797),(983,74356059178275094559817878),(986,3449113),(987,950363987329343654),(988,3514649),(989,3547417),(990,4612230989719984816164),(992,3318043),(993,3416349),(994,3514653),(995,9002880402215824334996),(996,3318049),(997,1108016365720461478),(998,3219749),(999,3252517),(1000,4462608014786180301107984052879496),(1002,3252519),(1003,9408979025202230313134),(1004,1540282205959020614),(1005,3542193746400837730332),(1006,220458121805900),(1007,217707194990636),(1008,222657145061452),(1009,222105241501740),(1010,224854020571180),(1014,15302459560),(1015,37783433305389451108917273),(1017,8301881597870711406732),(1018,53199193175658590463164552),(1020,3137847),(1021,10330505465492771381255),(1023,3547447),(1024,5111781306086673683860640257933472),(1025,1720444884026351671),(1028,9408947493957323702462),(1030,3350847),(1031,869295344739147911),(1033,71939609626716073085943942),(1036,3547457),(1037,3252551),(1038,15436292217),(1039,218259904036963),(1040,8117513258866144608377),(1041,67103315912816914783772817),(1042,38386604753960420403027993),(1043,56825896815999337094086801),(1044,3514697),(1045,1824007332880343058),(1046,4095636601008770613294),(1047,217709342736460),(1048,9002857885317668872340),(1049,1837518131762454546),(1050,124826092304153396034289690),(1051,479170744280054140312516114750020593745952),(1052,3320778767723590647824),(1053,563016480049299507),(1054,8523251547150365327510),(1055,1540298698364862486),(1056,9408663735840825090183),(1057,846777897163571353),(1058,7674552683927042113669),(1060,3449175),(1061,3514711),(1063,2039880),(1064,53198639737299335484866695),(1065,6247229764068414440926157362839558),(1066,1646616),(1067,762589200042650530362150666244),(1068,8117513258866144387093),(1069,762589200042650530363560067078),(1072,945824577910268267328631742508),(1073,544988887534764064),(1074,1026915284316102793),(1076,604183654732200676539210301577),(1077,1646688),(1078,3416421),(1079,3383655),(1080,66800272769640569601360008),(1081,4021840609816753848364),(1084,84628386433217748785111057),(1086,113944468511401040792485913),(1088,4990042272347147856988088550359193),(1089,9224480049372071608498),(1090,1040455772025577641),(1091,7139717694815128776633433838682144),(1094,3121529),(1095,2629913),(1098,140202833862860),(1099,1153061709319733421),(1101,15237447501881062907935),(1102,77380587633871626778149068),(1103,563017031751532604),(1104,15302197321),(1105,126459139391609),(1111,62871558931741709610090631),(1114,1139541013222342862),(1115,8117414157133615865989),(1116,11806353092076122742801),(1126,29319661187924841405341721),(1132,1153060609606557853),(1139,15385147558008749203492),(1140,127008962281581),(1141,1117018066947211360),(1146,8486204919017993150497),(1152,129757876101284),(1153,1144039658134233161),(1158,240186664672854735527751106568),(1164,3006759),(1165,69822513563232643100893320),(1166,6641530511650326749316),(1167,36558191927280464109599749622318907532),(1169,12987070831176427577376),(1170,1035951070872805472),(1171,1026913084218744856),(1173,1040457421293019302),(1174,215419702752330945951726510088),(1175,84629271732816998652125189),(1176,15436677161),(1177,96725429056282854917668884),(1178,15436677288),(1179,7896017197252722999317),(1180,14905541203348301398060),(1181,31132533327436932286980103),(1183,122113313990048935858929693),(1184,12986944719391476154397),(1206,38386973855493774584840214),(1225,126459139653753),(1229,8523265057399156080809),(1240,12618036868861838114889),(1241,77078356178959722744570049),(1242,5756068777312087449624),(1243,828761848849604741),(1244,9076653869361651949718),(1245,6936804533563372576901),(1246,1720444885033271358),(1247,14093884498192558907423),(1248,6383316631413488566420),(1249,6936696433976968110220),(1250,28412966809682178847457300),(1251,28412966809682178847457288),(1252,1540298698834763846),(1253,3383639),(1254,3383607),(1255,18740379517029239962648584),(1256,18740379584583234373206036),(1257,3416445),(1258,3121505),(1259,37783433323428041827393568),(1260,130857387319462),(1261,4612230989720119058468),(1262,544759509646406076895413289100),(1263,1139547610426122409),(1264,3468379716618840866835),(1265,3568500362472524113080327141714204949563457540),(1266,6287858957366981611589452087672854),(1267,1121523316177797284),(1268,38388006895682650913603616),(1269,1396149973036736534),(1270,11437373172956055117855),(1271,1148557009912430812),(1272,1153061709319864540),(1273,3383679),(1274,9408965508355497320607),(1275,56826191963905616159858828),(1276,11363757328498918924313),(1277,11363568183911840456729),(1278,810733705035423879),(1279,106115691282591),(1280,77380661416341023655182433),(1281,96718751479049958212427805),(1282,8053653528),(1283,38388006882169101574660118),(1284,9408979022453518598337),(1285,37783433323410446352719904),(1286,38388006895679900456771609),(1287,105559626096665),(1288,1148557007965921461),(1289,77077544414117043620905126),(1290,38387896273767753061204000),(1291,1724931989905735712),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,105563384512576),(1295,1153058409308528824),(1296,29319919527919614859722784),(1297,3514721),(1298,628949711360505988119847649435),(1299,1445708813008764960),(1300,19647332235247982129446932),(1301,86321931657268),(1302,544953148775759880),(1303,100065826373686),(1304,38388007003771790749605943),(1305,11843381705806361255968),(1306,15436415097),(1307,1035953273654157408),(1308,9003002015350158303365),(1309,73751411801025943365296276),(1310,1787969185918369801),(1311,1112492474403037332),(1312,4990044759108665712519609887031430),(1313,767611684168060962188527058950),(1314,1387138925356941332),(1315,5172623584951930333804486771073181),(1316,14093884496544365289527),(1317,3320765255823988736044),(1318,9002857885867424587923),(1319,103366442524819),(1320,12147925126),(1321,515043811986434799428110000261),(1322,3088693),(1323,2531449),(1324,544965795038658580),(1325,9408695262688423854230),(1326,9445881522749001547998),(1327,62569327476838053121761413),(1328,8449437547607555735699),(1329,1720444885033271343),(1330,140754468380829),(1331,77380587606836832189685934),(1332,105015844151461),(1333,3416373),(1334,6936816843472422781061918690951172),(1335,864795044183654568),(1336,1071983718196240553),(1337,4685714520729613260947474187731089),(1338,140200551833772),(1339,140204713124024),(1340,1153058410314768553),(1341,3449209),(1342,544971293066657824),(1343,1720444883154198590),(1344,950360688727212182),(1345,9335052421375286984858),(1346,968375087236694163),(1347,119998505593084561550655492),(1348,10330613570575056158737),(1349,980554901272057150759902642205),(1350,7932928714644005372054),(1351,100615582834820),(1352,10330415389651463372805),(1353,215421214167891416914290016281),(1354,58337681387912967446855837),(1355,14020097521897922011165),(1356,11437553318590417354790),(1357,7121289990348647751840),(1358,106115557138606),(1359,125909249630372),(1360,711652310518341665),(1361,1031445275376517253),(1362,8449437548707872874653),(1363,1135033015347019909),(1364,139100905971886),(1365,2454332512987560175262018752946198),(1366,77380661434359821083853020),(1367,139654017433791),(1368,869299744127836317),(1369,37783433305411993916112928),(1370,37783433305410893599178784),(1372,1387141674270367780),(1373,1121496924677243028),(1374,4612235510914549817373),(1375,38388006895683750760792096),(1376,2039904),(1377,6913040408),(1378,11806488200064608370720),(1379,1396149973036736550),(1380,11806479192864682352657),(1381,38387896215219308503482400),(1382,9408668240540769550486),(1383,12986944728737727979552),(1384,138555176222816),(1385,2810167),(1386,123324527485177723525644364),(1387,11437553318590417379366),(1388,1711437685778513980),(1389,927853684095951003),(1390,37782916796576829731733536),(1391,1148554809681158351),(1392,1544788004811014176),(1393,15385147558008749203476),(1394,13909417057452846129197),(1395,2039894),(1396,1135012671898640540),(1397,28412966809694825110355993),(1398,136902083264576),(1399,74356059173770395689255078),(1400,125909249327237),(1401,9445602261634255151261),(1402,1873515038850056200),(1403,465523227572399233601959590800921345712153),(1404,1720444885033148487),(1405,1441249191900184608),(1406,828759099466383400),(1407,549700692219197856098387468438),(1408,10330613552982870114321),(1409,11806479192865219412000),(1410,74355948497810652302508182),(1411,1720444885033164879),(1412,9002857885867559002276),(1413,19647258394216945212899348),(1414,29319919505397767626555414),(1415,9445881518898898518175),(1416,4686036011199792324653),(1417,9003042553244362768532),(1418,9002835366219214913669),(1419,77378373754333815486283921),(1420,7748727257969004527485739950465046),(1421,77380661164111953577377937),(1422,141303955308668),(1423,93089317490890625937285126),(1424,9003042556543501705380),(1425,1130504673687797908),(1426,9002839869819446468756),(1427,15237582613718174720022),(1428,1121499673590669476),(1429,756683907134595081),(1430,1121500773102297238),(1431,1139536614974136484),(1432,864776896871931929),(1433,1720444882952634419),(1434,12987070831177568067609),(1435,1148554807130644649),(1436,1139528916379541661),(1437,477902286077393007963029151904),(1438,1445673074249875476),(1439,14093884498192760496175),(1440,38388006895679900658098201),(1441,38386973855493775927328800),(1442,37781330218942360132517910),(1443,11843201538727830822919),(1444,117656267792479),(1445,9408771818932743168154),(1446,1396146124611698710),(1447,837770147548946567),(1448,127008962322565),(1449,1144019871287582878),(1450,1121523316177813670),(1451,963857191877664901),(1452,66497856833787026402869393),(1453,109957673000977),(1454,118209782145156),(1455,609138741132487128346504085672),(1456,77380661420849020926410911),(1457,3579082731498989207584),(1458,139654017376430),(1459,940872817863892763120085868576),(1460,517287690242321588260938783469957032673312),(1461,6937277362004290026742704670760985),(1462,114860939934234693262360653),(1463,14351859657960319279148),(1464,9445602261634590695440),(1465,9445602263833815277713),(1466,8523224525002509770911),(1467,4686017978110256078873),(1468,10330505474288394600455),(1469,75564874335441879278280861),(1470,32071479521656860513864413860519354508),(1471,9408708773487305965734),(1472,106115557081140),(1473,117661166788679),(1474,1108012517093875847),(1475,77380587498737247328641172),(1476,1022420481855627428),(1477,1022418282630906004),(1478,1026938376207409238),(1479,9445881510652762874046),(1480,15301812265),(1481,8523224525002509566087),(1482,1031427681110368420),(1483,4464548950739721256985),(1484,828761849185206425),(1485,8449437547608159715461),(1487,77380661434325732129390767),(1488,9076626847213997645974),(1490,8523251547150365376687),(1491,8523251547150365401238),(1492,79169199677481),(1493,67102172214685994126139542),(1494,77378373727311667563593878),(1495,1148518522441425049),(1497,864788446912512165),(1500,6494006103054195196039),(1502,1121500773102297223),(1503,139101174472878),(1506,544971293200875552),(1507,767600205018338591858888204310),(1508,13422764073),(1509,1026930676807442462),(1511,1026930678418055222),(1513,1135032463845720185),(1516,9002857885867424759941),(1517,4624934140076169162931527503552660),(1519,106115355779217),(1520,1787959290313760772),(1521,7121289990348714803263),(1524,1396149973036507155),(1528,7564052382712339865754),(1530,14094708658021262041135),(1534,6383334645262242160775),(1535,11806479192865621934111),(1537,11437553313092724842521),(1538,38083524784862568542208030),(1539,1711436584052031547),(1540,1720444884831576111),(1542,9408979022453853921468),(1543,9445881522747390484639),(1545,940931148534558564588571697184),(1547,544953148775776276),(1552,1720444882952659003),(1555,1098999269787467924),(1557,115465402853049207104331808),(1558,11806488233050628382752),(1560,5172638446277990141194655717916862),(1566,14093884496543492988990),(1570,1819489987478298665),(1571,11806488200064138600480),(1573,38387896201692564689485856),(1574,7748194933777994114737284432904236),(1575,1117002666804551721),(1577,16980353230),(1579,106115154485405),(1582,139654017458350),(1585,1783495277937418316),(1586,1720444885033402462),(1587,12987070831176427241489),(1588,12987070831177568362525),(1590,8523395679381877997718),(1591,7121271974300132548756),(1592,40546078726349731936860903593536077972),(1593,19647332235249081641074710),(1595,9187347846801680384148),(1596,66498484090639526938181777),(1597,828761849185288349),(1599,1067478469435760772),(1601,11437445232199360462895),(1602,51509674068472335329081600336944316420),(1603,92918531629193),(1604,7674638256168252850309),(1605,1026930676673224732),(1606,1026930679089143872),(1607,1026938925426352192),(1608,14020088513050138124341),(1609,981886983952621719),(1611,12986944728737324933137),(1613,515044718053547161499015979150),(1617,7010591510958125006983),(1618,37782510954696409440813088),(1620,8449491592453157101716),(1626,1121526065091354820),(1627,52896666541324006669254792),(1628,824246153117843588),(1629,100615985488004),(1630,9187519006128649724039),(1632,62870636553997930703454343),(1633,609136019573626447386241253544),(1634,140204712665245),(1635,1121527164602982497),(1636,1842020078028251140),(1637,1148557009912316094),(1640,9408965514402811355326),(1641,9408961009155392938168),(1642,1035925232349929606),(1643,8449437547608159789189),(1644,4612122917624860639254),(1646,12617964804669589348377),(1648,554009278781251606),(1649,544969643463712790),(1651,9224493560170953719986),(1652,66498668580611457920770182),(1655,10330613566177009647636),(1660,3539065),(1661,2302073),(1663,1153060608667033757),(1665,9445881514501254660255),(1668,127008962584740),(1669,314466089898014497342797111321),(1670,1387141674270367764),(1671,140204444229816),(1672,9445881518899099820187),(1674,130307430326444),(1675,74357461301979076927676551),(1677,1148555910400819431),(1683,544953148775776264),(1684,11806208974138932191257),(1685,7379449814194140029060),(1686,16913375373),(1688,11806488200064943972400),(1689,9408852908469007302810),(1690,1153061706366836926),(1693,138554371571901),(1694,1153058410314866869),(1698,8523224517304988532871),(1701,7932955736241568268438),(1702,9408708772936409096342),(1703,8523224525002509721750),(1705,8449437548707872800916),(1706,626473226191728011716364329117),(1707,9372054001961546399910),(1708,9408663734191356371094),(1712,96718677692073663508422681),(1713,15237433991081509568534),(1714,8301958157414907936913),(1715,139654017433777),(1717,8523251547150365376678),(1719,1837528577726980174),(1722,711647912471830561),(1723,9408965504507206557855),(1724,15436030025),(1729,1139532205316579349),(1732,14832746653),(1734,633893913775676830700539207837),(1736,15385147558008279416877),(1737,16040902799),(1738,13909236889828251287559),(1742,6493907013966452818001),(1747,828762948898201733),(1748,100617462030469),(1750,10330613552982870097937),(1755,14093884498193632993367),(1756,140204444229813),(1760,38083524784862568542150686),(1761,12986944728738600001553),(1762,103366625956788304536084501),(1765,12986944727638752878617),(1767,8523220018653901873302),(1769,15906668685),(1770,1130537661654139028),(1775,106390158035981836829073433),(1777,84628017435285879810891796),(1778,1148557009173881015),(1780,633901773084911518938060529812),(1781,131404123218092),(1782,1153058410180567209),(1783,828759099802173573),(1784,1540278906014343187),(1792,1396163716931960851),(1793,30830486416546749686530052),(1794,38386900045993434027507756),(1796,1144031963700273247),(1797,15302459513),(1798,123709689569425),(1799,1148557008301383839),(1800,1148544911861473446),(1801,15436677241),(1802,124809335308436),(1803,10330469432297236119560),(1806,16710811672),(1808,2039832),(1809,30829305680793252013326340),(1810,8781690611767021191318),(1811,77380587633871626173907101),(1813,3320765255821304053764),(1814,122113313990051685577596960),(1816,9076622342514455814294),(1817,9445800424966601416864),(1818,864795044384989340),(1820,9076838540038265684103),(1821,1783478785128718412),(1822,1648378493358686257),(1823,9408668240540165546134),(1824,1031424932129742981),(1825,9408965508355497320620),(1826,990907379897245829),(1827,11437373172956055117849),(1829,963883583378350217),(1830,1387190602537803812),(1832,74356870835014338048475289),(1834,15237433991081509568537),(1835,103367843486942513972305945),(1836,1711437685778645084),(1838,103374594950219900188172295),(1841,2576175538225075449395465706487852),(1842,100617461989529),(1846,124826276812127629019258942),(1849,11806353092076257017881),(1850,7932955736791659626649),(1852,1112492474403037348),(1853,1711437685778645052),(1855,1157564759124418752),(1856,12987079838376689066064),(1858,51509674068472335439780080278497861653),(1861,1387177408666705956),(1862,14093884496543895789647),(1864,1711436585125765173),(1865,9076653868811761819798),(1866,30829748429675369062522886),(1867,1819524072808636460),(1874,10330568516986596392967),(1876,5172583969358076896419974768468118),(1877,440756830163169145189180882972),(1879,14020088513049668321325),(1882,55617340012335922936791142),(1884,14020088513049668362285),(1885,67704494910301063121977368),(1886,93702598165064096694992915),(1887,106115691372716),(1889,9408663735840623763606),(1893,59847953106111429574983815),(1895,9408695262138332397718),(1897,1035923583082487951),(1898,5172633493307947841262007134445718),(1904,7010591510957521100935),(1905,54709649410832983379918876),(1906,1819489987813892140),(1908,88521356869660),(1909,141304358510688),(1912,1148524020670898357),(1914,71635791567149200395419796),(1915,59243416400319521383055493),(1916,1387176309222187044),(1917,30831113605845255811284996),(1919,5756032705080064180249),(1921,62569327548896196110172296),(1923,77076068480927015890034836),(1924,5608458752490387791896),(1926,53199193144132843315757192),(1927,10330320810210796642311),(1929,7010591510957722427527),(1930,1031427681043259561),(1931,105015642783903),(1934,99516339626118),(1935,6678405983748827086872),(1938,1040432131384615062),(1942,8523220020303169265814),(1943,1139511872942481555),(1944,6789226074075533926550),(1945,11363685274753373192237),(1946,115464222261428487545389103),(1948,633902378470293668717298966711),(1949,76170776127303093832450181),(1950,628947897897719350262158770324),(1952,9408979025203170083004),(1953,529900603873446858035872211110),(1958,9445872502353861918877),(1961,58337681405931764137042065),(1962,1148554809681133743),(1963,76171329678278180971315364),(1964,29319956398883712532529156),(1965,1148557009911980201),(1966,73751264213558706180432020),(1967,9482747976646218530880),(1968,9408965514402811355295),(1970,14093884496541143916583),(1971,9408965512752537133215),(1976,27204041026120535947534340),(1977,77077839584549018143350918),(1978,5172633493308243056721180897829014),(1981,135805055565988),(1983,77682892790150197620842646),(1984,74356280539203979342659716),(1987,100617327526020),(1990,1153058410315161784),(1991,31133160660864922755940356),(1993,9445872513899338244253),(1996,131407076245671),(2003,77380661434359820748185790),(2004,9445881522749001294014),(2007,1950091627557322772),(2010,1026943871618064480),(2011,15302197369),(2017,1040457420286337199),(2018,61662338081325388810788996),(2021,8264843959344669401113),(2027,12986944728737727643665),(2030,8523301086194899755143),(2032,9335174032860554731704),(2038,1148544913941913775),(2041,139100570427549),(2045,10330469431197724491796),(2046,67103463518288104782012566),(2047,702645111263600673),(2048,77379554490089513927573649),(2050,9334881263145949929620),(2052,1026913084621398046),(2056,1022421581367271574),(2058,15436906617),(2067,106389051217816168939388937),(2069,1646712),(2072,122113314269277611589206048),(2073,9335174032860554731703),(2077,5192923329947298464133601450786961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170255bc22b1c99 0x1a4c4d445c18bee 0x1a4e036897e8bef 0x1b44d24b9d8afe) (w 0x213c2fb89a49747 0x2ec62bf897e8bef 0x3c420e83bd1a19 0x1f847c78b6b1016)) (q (w 0x1ab42a384a116da 0x1eec2b682210ae2 0x272c44589d30f36 0x391c4488a231112) (w 0x224c3ff834d04b6 0x128618881230dfe 0x16d41de870b113d 0x1e24402882f083a))) (q (q (w 0x202e07480f10f0e 0x202c52c8dc11a19 0x12842f385df0bc6 0x391c1a6825b04ba) (w 0x1bfc44987ff0f36 0x15fc4bf812310d6 0x17dc3a18b9d134e 0x26944b8844d133a)) (q (w 0x301212dc311109e 0x56430b889f1b22 0x388c22f8e5d0bce 0x2bdc07480f10d5a) (w 0x272c3dd888b0172 0x48c1a682d11112 0x224c3ff8e470622 0x34244ca425d8dfe)))) (q (q (q (w 0x97412a822b0462 0x269c32789710246 0x25c212ac6ff1126 0x12864bf825d8afe) (w 0x2ec212ac74304aa 0x25c422682550002 0x53c42789a50652 0x9564b8886b04b6)) (q (w 0x17de60187f9137d 0x25fa3fcc1231761 0xe4c6c681850956 0x53c194834708f2) (w 0x2a5c77488f71112 0x244444589d3134e 0xff41a68253071e 0x11345ce87f90696))) (q (q (w 0x1bfc44987ff0622 0x381422f4393934a 0x16d43c786391056 0x3c426282370b62) (w 0x2ae444f8e7b01d2 0x1f3c1c983b31a1a 0xb4420887e30fbe 0x2c443fc834d0696)) (q (w 0x2e744d387790e0e 0x1ffc3cd89d31396 0x1bfc449888b1112 0x9544d485871316) (w 0x213c4d2897104b6 0x3c0a12ac7ab0622 0x2f7c26c80a500e6 0x9ec0b78097001a))))) (q (q (q (q (w 0xd740d281ab116e 0x16bc2dc88f707ca 0x1a941fa425b8422 0x25400682a309b2) (w 0x22dc13d816f012e 0xd761ae81a50356 0x6740b68cc10295 0x2ac0e981d50606)) (q (w 0x10c41ae8d890a66 0xf942ee85e51352 0xd1c22688f70732 0x96c10888dd12fe) (w 0xb441e8414b927a 0x102c3948ce1069a 0x179441c84df0e46 0x2cd430f8cd90bc6))) (q (q (w 0x230c12d814b03e2 0x48c12a893d12e2 0x274c44987ff1112 0x1bfc4488a231116) (w 0x25fc03689a711ba 0x12fc4c5884f134a 0x39c7ac414b835a 0x397409788f7166a)) (q (w 0x5640aa80131252 0x52c0fd887918ce 0x1ffc0918255127a 0x22244e588930f76) (w 0x237437f88911446 0x26944bf806d134e 0x4be25f898b109e 0x394087864d11ed)))) (q (q (q (w 0x24441408dca8297 0x1eec511814b025e 0x48c37f88931122 0x269c12a893d11ba) (w 0x12fc4c5897f00da 0x25c42c7884f134a 0x52e29b88c2825f 0x2cd2097c25d025d)) (q (w 0x315c44888f71446 0x1b42f389a70dfe 0x269446e857f12fe 0x96e6d4893c84ab) (w 0x27e41e785b91075 0xec5b58e028503 0x1d0430e84dd09f6 0x22244e585e719b2))) (q (q (w 0x4c0ac88911446 0xee0f288930f76 0x25c40aa80e91762 0x269c44987bb03ca) (w 0xc0c08e8bb08607 0x269437f898b12e2 0x26944b88b9d109e 0xc0e4b88855109e)) (q (w 0xdbc7db84212029 0x25c4427825486bb 0x24f42c7812f129e 0x9564c589710606) (w 0x11e459a83e911ed 0x26a43bc85e5175a 0x26944c5806d134e 0x36b40a5800c8607)))))) (q (q (q (q (q (w 0x12142b280e5021a 0x18143068d8909b2 0xfa453983f88297 0x2eac0ea8f750d3e) (w 0xa0447b814b13ea 0x1b3435f86d30646 0x1bd41d68a1b127a 0x1eec3cd8a230606)) (q (w 0x269c37f88931122 0x23742bf897f00da 0x10a41b1898b134a 0x1c120a5c58f1252) (w 0x2e9c51a439399f6 0x230c0328393127a 0x24a40a58ee90422 0x163c46e8429089a))) (q (q (w 0x3c541ae414b934a 0x269a1aec93d153a 0x1134774839f173a 0x1bfc449879b1222) (w 0x253c4d289a906ba 0xe4e03689a686bb 0xc8c17f84810019 0x109c1ae8a1b1c7e)) (q (w 0xd764a78911101e 0xfa43cd828111ed 0xbfc37f88011126 0x262c2178e3f134e) (w 0x1de21ccc9a5084e 0xbfc23a847d07d6 0xc0c4bf86fb0f5e 0xe6437f88911446)))) (q (q (q (w 0x39e2181c9a5084e 0x24f44dc8a9d1676 0x52c213835d0606 0x2374214898b06c6) (w 0x52e4a789110b1e 0x2a7423687631e19 0x4442278bd90682 0x230c5b8807d0dd2)) (q (w 0x1bfc44987bb1602 0x237418d8da71252 0x11b47864303934a 0x1f40498b7d07d2) (w 0x38ec7eb435d87b2 0x1e443c4839989a2 0x55469380e900ae 0x230c0fd8c6719b2))) (q (q (w 0xa0447b810d06ba 0x22443dd879b1446 0xc0c49e86ff1126 0x269c00788dd0852) (w 0xa0202bc9a500da 0x349a140c6ff14aa 0x24f46d3892900ca 0x3ba410888c30502)) (q (w 0x1b44d3805703b2 0x50409d897f001a 0x23740a58115028a 0x253c4d2844d0b1e) (w 0x36b202bc9111316 0x84407788c319f6 0x1964d2844d1dd2 0x7320a5c10d1041))))) (q (q (q (q (w 0xc0e052853715b6 0xc0c46188591b59 0x224c3dd892912e2 0xa0447b8d890dfe) (w 0x321aec06d134e 0x194214835d0296 0x244432e83771252 0x269c14088f71b12)) (q (w 0x269446e806d127a 0x15c1bc836f0942 0x4bc4a7897104aa 0x1f420a5c84f1316) (w 0x230c45b807d0126 0x4540a08b01001a 0x1d743a4435d8cba 0xfa417082e303aa))) (q (q (w 0xc0c461439f88d2 0x3940868dad001a 0x2745a7800c8607 0x2dec18181ab0136) (w 0x153c1b684d9073e 0x52c36286cb0da6 0x1942148d8906ba 0x1eec2b383771252)) (q (w 0x23dc32e86ff1126 0x1b449e89a70502 0xdbc25089a511ba 0x253c4b8805706f2) (w 0x2444427898b025e 0xae47e2414b84aa 0x754306877908f6 0xae6269800d0162)))) (q (q (q (w 0x16c438485470b3d 0x33240ea84d10bba 0x7ec5808c670166 0x22dc04c88c30546) (w 0x5940b782b9001e 0x1eec53d806d134e 0x1bfc4488a231126 0x59627c89a51316)) (q (w 0xae60e8851d0399 0x1cc76582fd1771 0x36b400688c30952 0x5940d580e5021a) (w 0x262c37f88930f76 0x3dc2039c2b9134a 0x3458085b1001e 0x9b44618b6d113e))) (q (q (w 0x26a417580c90e0e 0x1774306851b0a1e 0xfa423380b303aa 0xddc494819b0766) (w 0x222c4e988930f76 0x23dc37f88911446 0xdbc49e89a70502 0x13e41bc88dd00da)) (q (w 0x3d620b2c4290572 0x36b402c861b019e 0x66e0fd8b0118ce 0x3c0cd8a531185) (w 0x230c2ee8dc28337 0x3405888af03aa 0x16bc0ce81950336 0xae40b7816500e6))))))) (q (q (q (q (q (q (w 0xddc49480650852 0x224451188930f76 0xa0447b865d0dfe 0x2374036893d134e) (w 0x262c1bc836f134a 0x3452f88c280e7 0x1cc08a81411602 0x1eec47b865d0296)) (q (w 0x1bfc4d388930502 0x237403284a100da 0xddc1bc893d1252 0x954488805706de) (w 0x25c442789a51316 0x15a202bc12f129e 0x161c02b406584c2 0x10c1b1405792e2))) (q (q (w 0x1c1c44f4073808a 0x1594004891e8163 0x1ae436585ab075e 0x1b9461340098352) (w 0x9b405382ea825f 0x52e1588330814f 0x25e20b2c3cd1cf6 0x16d4731416f80da)) (q (w 0x1e94402841a832b 0x6763b686a88337 0x279a12ac48f0d29 0x93431986d91eae) (w 0x19141628ef4849b 0x145465e426d9382 0x91c4bf42b184e2 0x11c40ed42b98c66)))) (q (q (q (w 0x1c5c56f818083b7 0x1b64376855b0aba 0x93414f829d0c66 0x1c045c7418181b6) (w 0xb1621e8a190c0a 0x244449488cd12e1 0x12645b28089058a 0x32f4258804f0572)) (q (w 0xa740c0800d04e2 0x76c710814f049a 0x18cc04680db0db2 0x1d7a044c5810b1a) (w 0xa0c45c42b98e02 0x230c1e180691752 0x90c11589a71252 0x94c06d893d13ce))) (q (q (w 0x12d433284930b22 0x18cc376800709a6 0x286a034c0890b02 0x2dc0de81c30572) (w 0x1b4c03480cd018e 0x131c2d38a751766 0x12d4332865f04de 0x1a3412180230b02)) (q (w 0x124c0c38cb513ce 0x1b6437684d309de 0x1c22686150c66 0x2243198aa70112) (w 0x2bc4bf40698b1a 0x160406d80690113 0x3ff2034c94f0b22 0x1a44b040b78c0a))))) (q (q (q (q (w 0x2a9c0c0800c80d3 0x6745b284d3197a 0x287c3b687730c66 0xac425a40c786f6) (w 0x9bc35182e716aa 0xdec2c0858d018e 0xdec264817a818f 0x18cc0468069018e)) (q (w 0x2bc3be4069929e 0x1abc64840c792f2 0x1a60348ac082f7 0x22146a7857708e1) (w 0x6061bf86bb0d7e 0x1b44442857703b5 0x3dfc3aa8365030f 0x37b4134837f0dda))) (q (q (w 0xd940c38362833b 0x61e134837f0dda 0x1df20decb3d1ce5 0xad42d440898112) (w 0x224802833d0ac2 0x118c15b85890efa 0x37b4134837f0dda 0x1b443648aaf09a6)) (q (w 0x61c1738b65110a 0x1a42c68181033a 0x119406440898b02 0x28ea064cb53057e) (w 0x32415182510742 0x22c006813b01aa 0x37bc14782950086 0x31746f682690112)))) (q (q (q (w 0x1b446a78aaf0a3e 0x61c1738b65110a 0x1a42c68181033a 0x9c152408986fe) (w 0x4cc14a800d0612 0x4d40ae815f026e 0x353c04487850896 0x317428f88850da2)) (q (w 0x6741738aaf16ca 0x6040c3826906fe 0x31418440898b1a 0x3e040998295004e) (w 0x112c09a815d02be 0x6f2099c2690f0a 0x2a840aec8d5126e 0x16243be80c7015e))) (q (q (w 0x118c176818707fa 0x9a42c681811bda 0x2bc73f415f8dda 0x2f44e1815f12b2) (w 0x20c412887770182 0x5241848b5301aa 0x37b4231811516ae 0x61c15b86ed04d2)) (q (w 0x57205ec58d0302 0x1df406380af07be 0x2c940d089610b12 0x3e04010807b003e) (w 0x71c0df891b1e2e 0x118c15b80bd0276 0xff46f6826905da 0x143428c8133022a)))))) (q (q (q (q (q (w 0x61c0278577096a 0x1bb41bf858d0302 0x326c7978e7e803f 0x3cbc3be40bd86fe) (w 0x94405e862b044e 0x3409d80c91336 0x7c6f7828f0b6e 0x9a41bf86ed0266)) (q (w 0x143426981871bda 0x6042bb84b50a32 0x22a00fc04f0b1a 0xdfc3bb828f0602) (w 0x239c3d940bd84d2 0x235c56883c302b2 0x25fc0be89108183 0x31c11580c0818f))) (q (q (w 0xa540ec805512c2 0x176c05e82b51382 0x125c22585650b5e 0x604134837f001a) (w 0x163425a84d30932 0x2d5c11d8784817b 0x2c9405e893c8183 0x324c060800d01aa)) (q (w 0x29dc2c48435087a 0x135c00f8b371c86 0x1b243678115096a 0x27642bc804f0aee) (w 0x22453886611c4a 0x9a42c68181030e 0x7e03486ed06fe 0x3842044cae10ae1)))) (q (q (q (w 0x1db40d740bd84ca 0x7e00f894e8183 0xcb2063c3c70fc9 0x10ec5d240c982f6) (w 0x1a400f87988267 0x1a633d8928803f 0x33fc6f48dd30011 0x261f685d711b2)) (q (w 0x6820aec4291dc1 0xf740d5415f8b4a 0x5f65c2800c82f7 0x278a0c0c31f0aa1) (w 0x177c0a84187854e 0x6761c28c6e82a3 0x6be13282f9051d 0x24f40cec10f0339))) (q (q (w 0x3d745c58f54837b 0x2e520dfc6dd021e 0x19144f3848f1a76 0x3d0a0e1c6dd0c66) (w 0x99405e8f6705f6 0x43c11c8f5d0e96 0x71e36d86ed037e 0x71a0edcd1b0ec9)) (q (w 0x61c22c41c78712 0x29ac3dc88110656 0x7f43fb87fd139a 0x61e1e180f101d2) (w 0x1f946488d6f0e4d 0x178c4e989cb107e 0x271c3d987b1054e 0xfc0ac892d0666))))) (q (q (q (q (w 0x61c1a68e230072 0xf0c549840507fe 0x3a418881fd0246 0x9e44b089a701e2) (w 0xca4000864f003e 0x18340ed4039829e 0x6a20c3c6ed0d3e 0x175404e81ab0376)) (q (w 0x6ee07c84d8813b 0x27ec3f088fb09b6 0x271466e85e30bbe 0x61c3e98a43007e) (w 0x193c48a8ee50f4a 0xca400081fd04f2 0x272c3d98a6b029e 0xff4188834d1136))) (q (q (w 0x273472383ff080a 0x7c0918cef0f62 0x89e1e18d0c83b7 0x29ac40b893303b6) (w 0xe467787b30f72 0x7f44d4801f0246 0x2d6c17b403992c2 0x219c3c688370fce)) (q (w 0x11541ff84050f76 0x70a0edc7b9102e 0x16340ed41c38482 0x2c2c0edc279003e) (w 0x7c0918cef03fa 0xcfc3688f548507 0xe2436e810f1eba 0xa0c1d983c911ee)))) (q (q (q (w 0x16340e388f68507 0xaac48888c3031e 0xa0c1e382f31616 0x1ee43e1889b102e) (w 0x159c67787b30f62 0xa0e0fe801f0246 0x1ee44e988171825 0x2502152c3c70f66)) (q (w 0x20bc342872913aa 0x39c1528159147a 0xa961e381fd0b72 0xaae564888f02a5) (w 0xd446181c71221 0x126c15288f70556 0x33642b3858d12e2 0x7f449e801f0246))) (q (q (w 0xa961ff8b44838f 0x12642da85dd0111 0x10fc3a58a4b0eca 0x8e416486a1017a) (w 0x1b7437681bf1eba 0x7c0918cd90712 0x11640ed89e2817b 0x48c0fe82a504f2)) (q (w 0x12f40ac41bf803e 0x272c3da8a230f12 0x204440a8817168e 0xf2407680e7037e) (w 0x3b60fe801f0246 0xd447b80bd1221 0x16344b8849b01da 0xa0c07281c7054a)))))))) (q (q (q (q (q (q (q (w 0x24f40fe801f0246 0xe449e8f5b134e 0x30201cc9a912c2 0xe64d480390db6) (w 0x136205ecebd01e9 0x101c63940ed8baa 0x2c6c7788b16837f 0xd1426a85c8838f)) (q (w 0x2ba0edc29f064e 0x2be37687731a7a 0x12b2084c1091279 0x1d9c55642798d12) (w 0x2a421f81d28507 0x14241ee88268557 0xac638b81711aee 0xaac0d080950a11))) (q (q (w 0xaf60c282bc8573 0x2b6c0d180930a7d 0xb1608d8e16857f 0xbce34f860714b9) (w 0x9ce3308a9b04e5 0x70e49e83850385 0x444080826b0019 0x2a745c487c71aae)) (q (w 0x2e142ab42fd835e 0x3415082f90da2 0x43c52687c718ee 0x30417e823f07ca) (w 0x30637686dd070a 0x25b450a84171059 0x16e466c849b13ae 0x193c38388f703e2)))) (q (q (q (w 0x1794060801f0246 0x2b047108ae70072 0x70c4d38995127a 0xfec45940c193be) (w 0x70e1c288e511fe 0x1b4418e8deb04e5 0x67423a8c77056a 0x7c1a386ed07ca)) (q (w 0x76407288f7070a 0x2cd40e187971bc6 0x1ec442e83fd1512 0x17941078185140e) (w 0x36e405789a9134e 0x53c5738123127a 0x7c71080c11582 0x3065ad88c2815f))) (q (q (w 0x17742f2875f1351 0x1bb436585450ada 0x7c71081231582 0x1ec43cb8928833b) (w 0x7c71081230387 0x2c3c30987ec84e7 0x362401a85651222 0x26a4500869f12c2)) (q (w 0x60c05786dd030a 0x272c0ce86ed003e 0x2b04710810f04e6 0x25820cec93d0972) (w 0x3b947394273815e 0x1f847168c45078e 0x1ee426c881709b6 0x24443cb818701f2))))) (q (q (q (q (w 0x9cc01a82a51252 0x48c24d818319b2 0x388400f81851352 0x1c047f989a71582) (w 0x48c0e1893d033a 0x2bc5078e21003e 0x299201acac11c42 0x1df20c3cff30e02)) (q (w 0x1bb453c80390e86 0x18547108187015e 0xd40c3c93d1582 0x6760578aec806b) (w 0x3d7201ac03515cd 0x43c49e41c3821e 0x61e0c3819c84e7 0x24420cec2e70385))) (q (q (w 0x205421f87b5058a 0xf1422a877d00aa 0x99416c83b307e6 0x9cc3688f5d067e) (w 0x61c0fe819d011a 0x7c376838914f2 0x185449e86dd1c42 0xd41fe80af1582)) (q (w 0x331c0c3c8a1011b 0x27426c419d9582 0x6a204ec43701f2 0x339c1a2855909de) (w 0x274220831d0752 0x7c1a386ed021e 0xb9c1ee80af0dba 0x1a7c0c38633127a)))) (q (q (q (w 0x2760ce80350eb2 0x2cac4e7812315cd 0x94c0e781d9040e 0xea428f851b009a) (w 0x110c5578b651aae 0x61c319809d088a 0xff4376819d05ce 0x2bc710808d006a)) (q (w 0x1f8201ac01f068e 0x23dc49f894102a2 0x272c40b886712c2 0x24343d887b90f76) (w 0xd4598806b0f2e 0x38840918ac1015e 0x16044bf8929003e 0x1ec40c48154809b))) (q (q (w 0x48c0c282bd1022 0x258447b897f0812 0x388400f85811662 0x26a401a80af1582) (w 0x1d0c01c8ae6806b 0x2b04710804d006a 0x1b5c2d04035909e 0x25fa026c7110ece)) (q (w 0x53c01a83290002 0x2d4452040019c42 0x1362003c633000e 0x2046c5c70bb2) (w 0x314c50440018b02 0x2be2dc88ee813b 0x25e448585f30bed 0x62677d856c830f)))))) (q (q (q (q (q (w 0x143df816b0fdd 0x46c08b811f0022 0x56c0aa818f031a 0x16e43f887b90f8a) (w 0x7c18889f9079e 0x38840f8803501de 0x93400581da800b 0x1e56f80071482)) (q (w 0x2a1a008c001134d 0x48c3ef84c515a6 0x213c6f1811781e2 0x388400f8ae7006a) (w 0xc443d887eb0c8e 0x614008801f006a 0x283420b84110bca 0x7c710801115ce))) (q (q (w 0xcac11581ae82d7 0x230c15783b307d2 0x23dc4948a89071a 0x48c188896112e2) (w 0x38840028035003e 0x16573858d0022 0x16c5438ad31485 0x204a0c6c12300c6)) (q (w 0x2b54129869709f2 0x127c4548aeb1b6e 0x2a1c3c4884b0066 0x159c32787e50fbe) (w 0x283420b84110246 0x1794383889916da 0x3c4074818510ba 0xf347998724831f)))) (q (q (q (w 0x63c0c68156833b 0x1ec42f281230c9e 0x6743d287d30fbe 0x1c1c0c288990fd6) (w 0x283420884170622 0x1ec43f58004831b 0x28341fe816b030a 0x2b9c710801f1682)) (q (w 0x164d48ac10022 0x6340ce811704ad 0x104420b88990fd6 0xc442f28a0d030a) (w 0x388401a81870e0e 0x7c57385670b1a 0x162400280111352 0xe40344005909e))) (q (q (w 0x2b9c71080050e86 0x18cc0038cc68023 0x1bb436d8011132a 0x16340008329068e) (w 0xe400f80350ace 0x2b9c00287431c42 0x62c689711582 0x3bfa002c3891279)) (q (w 0x1024514400783de 0x50c00640118622 0xffc5b7401f827a 0x29bc2e781aa806b) (w 0xa406680a90156 0x24c103802d004a 0xb61f2893c8053 0x1e244298681105d))))) (q (q (q (q (w 0x1c2407580f31b2a 0x227c68687290d5a 0x1e6c18883cf1b22 0xe644589d31126) (w 0xe444f84fb1391 0x1a644489cb079e 0x88437f811d0075 0xee37f88891396)) (q (w 0x3b52055cbd91279 0x132c2ca40eb8c1a 0x50e3068366822f 0x5ae03180f102ad) (w 0x1f6a0c2c6b91ba9 0x17ac20c41878be2 0x63e5b38e96831b 0xea0d7c5970c51))) (q (q (w 0x16c45b1403b8bce 0x73e2f18ace8387 0x1acc18982cd0175 0x24cc2d88d6108b2) (w 0x2b8c4e58817065a 0x1ecc3d887b914d6 0x24f205dc1fd0786 0x16d457141db965a)) (q (w 0x24f2103c7b30176 0x3294510424d863e 0x7f405d815a84af 0x1c242d88ab28177) (w 0x43e087817a855f 0x5ee0f780ef1265 0x116464882a71df1 0x24f2159c3bf0566)))) (q (q (q (w 0x91449e42b587de 0x8e611c893c848b 0x24f215ec33d1279 0x26dc49e42d98682) (w 0xc0e4dc893c85fb 0x24f2184c33f1279 0xf5c49e431f86ea 0xcce1f1893c864f)) (q (w 0x24f219ec3431279 0x27dc49e433b8676 0xd064dd893c867f 0x24f2089c3290225) (w 0x42c49e43438dd2 0x3f607e893c8217 0x24f207dc0fb1279 0x41c49e41018202))) (q (q (w 0x446088893c820f 0x24f21a2c6dd1279 0x1b9c49e435d8dc6 0xdbe1c0893c86cf) (w 0x24f21bac3871279 0xdc449e423f847e 0xdce1b9893c86e3 0xfda18dc31b1279)) (q (w 0xc7449e43818652 0x906120893c863b 0xe52125c24b1279 0xca41c843858652) (w 0x9461948250870f 0x24f219bc3371279 0x2c2449e438987e6 0xe56594893c8723))))))) (q (q (q (q (q (q (w 0x24f21cfc3dd1279 0xca407043a19576 0xea65d7893c81c3 0x24f21d6cb251279) (w 0x111c49e43af9552 0xf46566893c878b 0x24f21ebcba11279 0x2e2c49e43d99736)) (q (w 0xf8e2aa893c87bb 0x24f21f2ca611279 0x1c7c49e43ef90d2 0xfd6508893c87e7) (w 0x24f21fbcc7b1279 0x2ef449e43f994a2 0x102e5ed893c87f7 0x24f220ccc711279))) (q (q (w 0x335c49e4421954a 0x10d6674893c884f 0x24f221bcb991279 0x150449e44419aa6) (w 0x5e60bc893c8887 0x24f2222cdb91279 0x38c449e44479c8a 0x1166720893c8897)) (q (w 0x24f2231c3291c69 0x3b0c49e44659d26 0x11a679e893c88cf 0x24f2236cba71279) (w 0x3c9449e44719e3e 0x124e796893c8903 0x24f224fcca91279 0x38c49e44a98a12)))) (q (q (q (w 0x12ae78a893c81c7 0x24f2256cf071279 0x28fc49e44b19dc6 0x40e081893c897b) (w 0x24f2262ca4d1279 0xca406c44c99fe6 0xf861f0893c81b3 0x24f210bc2171279)) (q (w 0xca448e44cb89e6 0x1356421893c89a7 0x24f226bc8411279 0x36c49e44db949e) (w 0x13763c9893c81b7 0x24f209fc13f1279 0xca44fe44df9e3a 0x113e227893c89df))) (q (q (w 0x24f2194c3290745 0x2a3449e43a395de 0x13e6591893c89e7 0x24f2284cb391279) (w 0x399449e450d962a 0x146635e893c8a2b 0x24f228ecb951279 0x71c49e41818302)) (q (w 0xac6158893c838f 0x24f215cc2b91279 0x19f44b4410f821e 0x16e401c86fe8a3f) (w 0x178c03486188073 0x1bfc4488a230072 0x2d6425440398b72 0x12b41f04069873e))))) (q (q (q (q (w 0xb5c17080ca8a67 0x192210ec39f043a 0xee4063453787ba 0xae4155839e818f) (w 0xae62c781a68557 0x2af229fc0e713c1 0x274c06445418d5a 0x15c4b040c994d6)) (q (w 0x1adc36382d88a8b 0x57e0af81aa8aa3 0xbdc051852d002d 0x28e36b8f40802f) (w 0x3244296c4e50d0d 0xe9a2aac3c30e4e 0x26021d3c9210cea 0xe9e49083a70ce6))) (q (q (w 0x2604490858f0a3d 0xe9e1d3897d0002 0x387228fcc2b1495 0x284a2abc981029e) (w 0x125424f4559863a 0x346a284e8893f 0x1e0c54f8969093e 0x424120844307ba)) (q (w 0x1bfa1d3c3a70aae 0x8c4296418d831a 0x1e6c14c8e8b1d22 0x8c644589d31126) (w 0x2b8a14cc6af0e49 0x195a221c3cf0b72 0x13c028449f90de 0x13a606d892480a3)))) (q (q (q (w 0x395472b8b1901a5 0x27cc4e585e50246 0x2022296c0f101a7 0x1586306855d8d86) (w 0x1a721f9cb5d07e5 0x167213ec27d00b2 0x15e64f989cb0bca 0x167638887571e71)) (q (w 0x45c50d838504e5 0x175435c86cb0d9a 0x222c4e9818e822f 0x1bfc449881908aa) (w 0x15b4091841a831f 0x20b456a8547101a 0x106e122833c870b 0x147a2cfc77908f1))) (q (q (w 0x16d42d882ad185a 0x32440fe8f3514fa 0x206438383c315b2 0x288c44489f31126) (w 0x186a156c6ff1122 0x104a28fc5e10b62 0x175463c44138bd6 0xa0e37582828b43)) (q (w 0x27122d2c3b31a19 0x42c0d545a7823a 0xa9c55c45a98126 0x2b1c01e89ea8b6f) (w 0x13f41e181ae807b 0x171e2fe9000835f 0x25a21c5c38b1251 0x48c4e245c98afa)))))) (q (q (q (q (q (w 0x176e01e8e948bb3 0x27ac3e984050999 0xc4400180cf1486 0x3428788448007) (w 0x7540b8816d0c1e 0x118c39d40cf839a 0x3e9a0b8c7110d4e 0x101622486f514ea)) (q (w 0x27344f98f65158d 0x2ac0064449882e 0x3cc435b839f098a 0xdc4789831b08ca) (w 0x1434032839e88c7 0x118c65d810b0682 0x321c494406586e2 0x269c0fe8b0288c7))) (q (q (w 0x13164b088dd1316 0xc6c37a84ad06c9 0x1a642f88504899b 0x14164f989cb160e) (w 0x1bfa287c92711bd 0x12ac49445e1859e 0x105c58889388be3 0x19847b986648be7)) (q (w 0x18c5f08a8a8bef 0x288c0ad81551282 0x3e4c1c045fd8f72 0xa74150804d09b2) (w 0x1f5c7d48ccb161e 0x1d9c37587110002 0x3409d8770809b 0x2da2150c3fb03b6)))) (q (q (q (w 0x222c4e988931032 0x7a21c0c8911446 0x311a0f4c0690f02 0x13440c780c71812) (w 0x7fc633851f0fc2 0x27cc44988190e0e 0x1bfc4488a231112 0x24a41f28986818f)) (q (w 0xcea0c7c67d0cee 0x13c460643e5805a 0xd761ae83e707ea 0xf9e35d86d10611) (w 0xc22120c2411251 0xae2278c6b90d9a 0x5e62c581790b22 0x1c6a03ac0751251))) (q (q (w 0x11bc39f42b98636 0xa4c494446f8e6e 0x183e2c188d68527 0xcf230cc67712d5) (w 0xde473a462987f2 0x292428385ee86f3 0x215a283c6af1666 0x1e6c22a817b059a)) (q (w 0x29f444980371032 0xf0437f8a2d182e 0x64212403781de 0x1096671803d02f7) (w 0xe7a2f7c00112f9 0xdc418d836504c2 0x24c03c80c28c57 0x4dc09882e1001a))))) (q (q (q (q (w 0xf44315888106ca 0xc6c15a839f14ea 0xc6c26a83730dea 0x12c41d488b106e6) (w 0x32da258c743068e 0x3425480930046 0x11c409d83a1075a 0xc7c1fd81db06ca)) (q (w 0x10f437a831b068a 0x30c1a183ee8743 0x12a4054826105ae 0x3417e84270126) (w 0xd940a0813b08e2 0x10f437a831b1436 0xa74052827487f7 0x10f4305882303aa))) (q (q (w 0xb8c3c0875c89ab 0x45e2ea8117021e 0x25c26a88d500da 0xdb405b814309b2) (w 0x237c21e86f50636 0x30c03e859485c7 0x7222eac0a90126 0x3bda0e4c60d1b12)) (q (w 0x6ac248807d066e 0x24c6c484d90b2a 0xcf401180c48c73 0x7a43c0819f1a6a) (w 0x72415581c50c72 0x34049806d01f2 0x50409d88d508e2 0xdc41a182e3028a)))) (q (q (q (w 0x10f41d088df07f6 0x12c455088ad1ffe 0x18540fb81eb03fe 0x3e622681d90636) (w 0x14d426c86270eb5 0x7161d280cb112a 0xa7416e85ab1c85 0x43c0d189dd112a)) (q (w 0x173400580bf0a72 0x1c5c26c40bf84e6 0xc1c16e85211c86 0x31404a8097112a) (w 0x2fe37a81c5017e 0x126024804f0086 0xad404a89c302bd 0x8e421b415f853e))) (q (q (w 0x320d1c3730636 0x320e2c8e3042e 0x68c1e8813104b6 0x68e46e84d706e6) (w 0x1bd41b9834309b9 0x85e2c5890a83d3 0x23741d480f903ba 0x85e1d48216853f)) (q (w 0x330a155c58b11b9 0x29d444083650fea 0x28ac049815f00f2 0xaac47888bf001a) (w 0x1bd418d81370262 0x85c0f383730752 0x3e446e81a3053e 0x4240b140f983b2))))))))) (q (q (q (q (q (q (q (q (w 0x112c2338275008a 0x23741b981a301f2 0x3b4a07cc6f503b2 0x10f40ea84650152) (w 0x1c4718eab0bfe 0x1d0c0ec831b068e 0x3e40f781e30dea 0x76c3398912800f)) (q (w 0x243c49482750876 0x6aa0afc31b1d52 0xad404a85cd09be 0x7640af8ecf14ea) (w 0xc6c0038ea90a22 0x43a0afc0f903c6 0x29d421d80950b9a 0x11402580be8347))) (q (q (w 0x57c0d1836d00a2 0x113418d8ea90a22 0x1c07c86f503b2 0xbf407e800c80a3) (w 0xda41e884ad04ce 0x1c028837108ca 0x45a003c6f50636 0x263426c816f012e)) (q (w 0x76c0a1846509aa 0x242c21e8d59016e 0xc6c00388f1117e 0x53c37a81d9089a) (w 0x7bc0f181fd03f2 0x19b44b5400781f2 0x2a44c380c300fa 0xd6466a8275084e)))) (q (q (q (w 0x24c0a089890636 0x1e043b040519976 0xd9418f85d505ba 0x2fe21e86f50636) (w 0x45e254839f0835 0x5bc1a181c9017e 0x1441b2831f131a 0x42c21e86f50636)) (q (w 0x1460a28cbb0126 0x1441b8862b0681 0x22fc4858cbb087a 0x32028c6f511e2) (w 0x1bd41b8862b0682 0x139c22340bf887a 0x51626c85cf0c5a 0x1b2c0a286a5022d))) (q (q (w 0x17fc5b08d030d72 0x1ce404841178216 0x12a420c80b305d6 0xcf412280230496) (w 0x1f425b41458216 0x24470687390a42 0xe7c05982eb1696 0x17fc35c874f028a)) (q (w 0xe7c04c87f280fb 0x42c03e8f670952 0x17fc5238117089a 0x4fc348407d83b2) (w 0x42c2488e1509ee 0x23c01840918136 0x42c048853909ce 0xad419b85870136))))) (q (q (q (q (w 0x13642e7809b0356 0x383c18d835900fa 0x34523810b017e 0x17fc37a81410276) (w 0x78c0f7800700a2 0x3e40a781f903fa 0xc621e844d03b2 0x74c017819f088d)) (q (w 0xb8436584f909e2 0xd945af8cc313ea 0x2fc006810b0062 0x17fc21e81410276) (w 0x1c02886f50636 0x7e40fe81e303de 0x11340ec80f9029e 0x14842c384b68063))) (q (q (w 0x17ec29a80ad0d4a 0x69469984d9073e 0x1dc406e80df1aca 0x1260248b57001a) (w 0x9cc1fb82610999 0xc6c2e6804906e2 0xc4288857d089a 0x78c0f7800700a2)) (q (w 0x3e40a781f903fa 0x7bc47b844d03b2 0x12ec46e400781f2 0x43c0c28d768063) (w 0x24c70680290b9a 0x137c2ff88c30562 0x10f41f0831b029a 0xc446e81f9089a)))) (q (q (q (w 0x10f40a6813b001a 0x1c0ec831b026a 0xa40f189108053 0x1894688403191ba) (w 0x102c0d082a30c42 0x40c1cf82fd004e 0x1c6c5158133001a 0x76418d803106e6)) (q (w 0x9e00380db0dea 0xdc4018c13307ed 0x9e003831b004e 0x29d41cf89c10675) (w 0xcea024c3570876 0x4cc1cf89c30ec6 0x35429980db0636 0x1a7c2fd876480a3))) (q (q (w 0x10640d286b90b9e 0x23e2ae866080fb 0x35940f08f091195 0x23c2fa85fb09b2) (w 0xd6403e839f0d42 0x374299804900a2 0xc6c01380d50262 0x36c37a81d9089a)) (q (w 0x232a013c029000e 0x2322024c1ef03ba 0x9c2c580490b46 0x78c46b40278052) (w 0x23aa014caa11216 0xf8406d800103fa 0x1c0138029087a 0xa421e83e10a1e)))))) (q (q (q (q (q (w 0x9c00380db0002 0x1241b980308093 0x238a018c0070636 0x23c2024c1f703d6) (w 0xea40248ebb03ba 0x9c3a18347029e 0x3f2c46b40498062 0xc402480519ffe)) (q (w 0x7bc46e4027804e 0x45c888f88063 0x1c240892901b6 0x3aa018c0270062) (w 0x6ac19e85cf0d72 0x5b40068099048a 0x74457f839f09be 0x10f40a68dcf0bfe))) (q (q (w 0x32024c6f50636 0x25415185a902e6 0xe7c2e681a50356 0x1f6138826f09be) (w 0xc6c03e81a31d9d 0x76401380490a22 0x12601888dd000e 0x22b40a180ed00d1)) (q (w 0x60c46b847103fe 0x1a601481d9016e 0xcfc006810b0b41 0x22fc0a1809509b2) (w 0xe7c03481f903fa 0x5346e780b70952 0xc40248029087a 0x1c01381d90636)))) (q (q (q (w 0x113401381e90063 0x41c07d800c804f 0xc41b9871b004e 0xeb2003c31b000e) (w 0x11478b83690d6e 0x2192013c31b00e6 0xd9c0818b530512 0xf14225830306d2)) (q (w 0xc651583730636 0x162c0f585911319 0x1242c889128093 0x35d43ca4049826a) (w 0x7ac12d8fb480d3 0x4c4006804908b2 0x402203ec58b026e 0x1f448581f7038a))) (q (q (w 0x3422c80690092 0x162c09a81370262 0x22fc0f988f08093 0x1544225810307be) (w 0x41c0b180790046 0x1242c5837303b2 0x9c32d800c80f3 0xdcc51581630a32)) (q (w 0x9c0c7800c80fb 0x1bbc234408f86e6 0x23c4c68091868a 0xdcc0b1808512d6) (w 0x23c40f988bf000e 0x764024807900fa 0x242c084858b089a 0x2141ad40798b16))))) (q (q (q (q (w 0x7dc1a383df041a 0x2440ec816303fe 0xdcc02480790212 0x20c51a407d800e) (w 0x230433888ba811f 0x163c0b181ff011e 0xc6c1fb849303b2 0x4241b9804900fa)) (q (w 0x2a4067408f80f2 0x244c46280270872 0xc6c2c183f7011e 0x7640b181ff0b16) (w 0x12403c81090122 0x9e03e800706e6 0x1bfc4c4806f12f1 0x263437c86fb12d6))) (q (q (w 0x58c0488031010a 0x1a447889911456 0x9c0d681dd03d6 0x11341b9858b0092) (w 0x2372013c00703b2 0x2452018c02703c6 0x18ac51a40498992 0xc241fb8ba500d3)) (q (w 0x1be1a182730636 0xff44de85ed030d 0x27cc73d84e500de 0x1bfc445888913a6) (w 0xc2448483b30162 0xc6c1a182730afa 0x245c02486150306 0x1f6a037c031000e)))) (q (q (q (w 0x127427285050fb2 0xecc48380b11cf6 0x274c4e584bd0b0e 0x1bfc445888904e6) (w 0x1be437d890f1212 0x1c48b804900de 0xc630a80310306 0x10e401781411945)) (q (w 0xfdc32e85650aa2 0x1adc18d85cd04e6 0x14e423f40498d8a 0xeac0e684d9032e) (w 0x1b042e08361008a 0xc2037c0a50d8a 0x10e403440498092 0x9cc1fb830916ea))) (q (q (w 0x124018831b0686 0x22b40fe88be8063 0x7e40ff88d68093 0xc6c1eb83f680d3) (w 0xb5c1f780c280f3 0xd0c1fb825b0152 0xbf40498f1706ca 0x1e465d810b07b2)) (q (w 0x143445140798636 0xc6c65d810b07b2 0x12aa03ec6f90d6e 0x28dc4928f31073e) (w 0x7f403c86f900fa 0xa4034804911ba 0xc601381d90062 0x341ca8a691771))))))) (q (q (q (q (q (q (w 0x42c07e839f012a 0xda41eb8f170866 0x263437781db0122 0x93c1ca40798636) (w 0x108404a8bfd1772 0x3c5c0858471073e 0x76c048836907ae 0x1e40fe88df0dde)) (q (w 0x60c00381d90636 0x1a402480290062 0x32dc1b24079804e 0x24c78b839f0046) (w 0x1f61d6830905b2 0x11c400683450dde 0x2160c1831b11be 0xd14377810b00f9))) (q (q (w 0x2140fe898d1976 0x12403c81410276 0x76418d802900d2 0xafa024c031004e) (w 0x14d429c853b0b9e 0x34054810b1912 0x4ec0a082d700d3 0x24c1f780c480f3)) (q (w 0x3834032810b07b2 0x1edc36085c11976 0x2a403c83650ad2 0xfda03cc31b0872) (w 0x237a03cc0790636 0x1e42c4891303c6 0x9c01881d90092 0x1f629d893480f3)))) (q (q (q (w 0x341ec850d0705 0x232c0a0813b08e2 0x41a281e711b6 0x9c18d88df115a) (w 0x21603c80310306 0x2140fc85891189 0x1e6024803100f2 0x2314042c2730121)) (q (w 0x1e4018800703f2 0x23c04288de811f 0x1e40188027000e 0x23e01388dc810b) (w 0x99c5d9807d0195 0x113400680450096 0x3f4085800103b2 0xda41eb839f072a))) (q (q (w 0x1c18d86ef0122 0x1e04280790092 0xe7c17e80e30019 0x1a2025c4391e2e) (w 0x1b1413a8cd50cb6 0xc0c236836300ca 0x12f2025c4df0096 0xd8c039806f043a)) (q (w 0x2ff416140658606 0x38340328f170842 0x2e4c052899f090e 0x78c00389130096) (w 0x12403c8085011e 0x12ec0ec831b0062 0x23ba003c02711ba 0x161c0d3402780da))))) (q (q (q (q (w 0xc60038371063e 0xc44c684e91f69 0xc7c1b8808f03fa 0x165c1574007800e) (w 0x30ac28f8c4c8063 0x12e2eb8b868093 0x1b840728c530ac9 0x1a60008f5e80cb)) (q (w 0x602037c32502ed 0xdcc15c40798686 0x21600087d680fb 0xa0a047c6f105e5) (w 0x84c2e340918dae 0x26e38889b28133 0x14da052c31b0745 0x461840ad86ce))) (q (q (w 0x2de04988708167 0x17da05fc3c30191 0xd0c31440c38de2 0x2d60b080b4818b) (w 0x1f42064c7071e69 0xbfc49440cb8422 0x3561808928819f 0x24a206ec23b1251)) (q (w 0xbe449440df8472 0x3ae182892881c7 0x24a2076c37f1251 0xddc49440f9871a) (w 0x40e1b7892881fb 0x24a2085c2851251 0xa2c494410f85f6 0x20e0418928822f)))) (q (q (q (w 0x24a203fc07f1251 0x1c4494407b80f6 0x1de03b892880e3 0x24a2099c23f1251) (w 0xdc4494413b86fa 0x50e13089288283 0x24a20a2c2631251 0x9ac494415f84ca)) (q (w 0x5be134892882c3 0x24a20b9c23d1251 0x20449441778486 0x60613389288103) (w 0x24a20c3c3751251 0xa3c4944005800a 0x65e1468928831f 0x24a20cfc2951251))) (q (q (w 0xf0c10341a18522 0x2f1455584548347 0xd9c1208648834f 0x7160b786648357) (w 0x2a520e4c6f51351 0x1abc24541cd9d7e 0x7120e9c7bd0dfe 0x223415641c58df2)) (q (w 0x2b2481841db8dfe 0x5940cd41dd83f2 0x16d43428adc82cb 0x8c40da41e18a52) (w 0x3a43c78789188a 0x164160887710b6 0x1eec40c83c304fa 0x222c4e988930f36)))))) (q (q (q (q (q (w 0xbdc2da839883cf 0x1e243c887e9036a 0x8d407880e90f0e 0xb340fe83c30062) (w 0x302414b40319ac2 0xc5c1698506836b 0xe020f4c34b069e 0x13f444589d30b2e)) (q (w 0x7ae4488a230c3e 0x2db41f885030709 0x283459f8db71cae 0x116c38385e51682) (w 0x292475c81e883e7 0x26620f4c7070812 0x5ac71142078cf2 0xcba01fc03f093a))) (q (q (w 0x55e0788157002a 0x320b5c1730341 0x83609d807f150a 0x85e37d813b1ca1) (w 0x3eba10ec3430679 0xdc5168893002a 0x5607783c10dfe 0xfb4713403783de)) (q (w 0x17ac68542318e26 0x8e60b7819e846b 0x8ee0b780fd16fd 0x3f425a804f1079) (w 0x2c4a11ec1c51d7e 0x8e37280230042 0xc741a58bdf17c5 0x9cc1f2423f861e)))) (q (q (q (w 0x50c04a81cc8487 0x2560758197019a 0xda41fe86d10b35 0x5bc230811506c6) (w 0x7364f989cb0df2 0x3a2c1968019046d 0x1f343d283bd0626 0x92e0bb818e848b)) (q (w 0x1452127c0dd032d 0x6046a6425b8266 0x5dc5784137826e 0x10ac1f942618c66) (w 0x274c4f981e884c7 0x224c44588890ffe 0x41c099833a83d3 0x8360b7820c820f))) (q (q (w 0xd8c1b484f5033d 0xc8c0c0800c84cb 0x1102133ca1b1432 0x1fc12742698482) (w 0xc8c263800d019e 0x5bc35f86d10da6 0x4de1c5823b026e 0x6e00e801b1489)) (q (w 0x15b200ec3bd072d 0x1f2a127c56f0a02 0x4dc11d816f0d42 0x5bc49541378de2) (w 0x9be080800c84d7 0xa4a038c07110a1 0xadc0c7426584ca 0x17940e5427186ca))))) (q (q (q (q (w 0x2e040a180a484eb 0x37c57e40a58666 0x1160a280450546 0x314c30088b513e1) (w 0x36204dc5130136 0x27c439d84ed07b6 0x1b8438883f5113a 0x1b84047809c81b3)) (q (w 0x86010808a811f 0x1c6435080cf0545 0x2763af876108f6 0x1a8415181731641) (w 0x1d8435c871909b2 0x516319875f171e 0x1d7c067862308f9 0x199c36683210546))) (q (q (w 0x10ac37880fd0476 0x116022818e8477 0x1b7c34581730c89 0x1d403f800c84fb) (w 0x1372141c32300eb 0xb6207dc13101f6 0x51c27941318266 0x349a0a3c1410302)) (q (w 0x46c0d3428580aa 0x1f3c43a4289880e 0x24cc271428b846e 0x78e0f18288851b) (w 0x1552144c187074d 0x21cc05f428b8516 0x8dc0e9428f803a 0x2ffc20088730f9e)))) (q (q (q (w 0x222c4e9879b0566 0x74e37f88931032 0x107c385828b1d15 0x319c14780f103a6) (w 0xb3412287e905ee 0x22445118b9708aa 0x274c3cd81fd0566 0x1bfc44988191116)) (q (w 0x185c6c841d38786 0x224c3cd88190566 0x1eb4096888b13a6 0xc4444489cb0ffe) (w 0x1e6c11389db0032 0x65a096c6ff1126 0x3d4a11bc35f056e 0x834132424581d6))) (q (q (w 0x91c0b781390276 0x204006420d8c66 0xd43d3407780ee 0x224c3ff80f5084a) (w 0x8cc00180190dfe 0x1f5475e87888007 0x11c0278264806b 0x1bc4319892b0186)) (q (w 0x43c175404782de 0x1a840af843f0152 0x2062768d3a809f 0x29f2054c3bd180d) (w 0x79a07ac2f1078e 0x10944ed410f85de 0x320c1468cee83cf 0x2442119c1fd0622)))))))) (q (q (q (q (q (q (w 0x89a145c8dd03c6 0x15fc70941e783ce 0x31a42dc81ea851b 0x7ae4488a230792) (w 0x24bc68683b50465 0x504098423383fa 0x98a098cb5d0636 0x29618d80a50156)) (q (w 0x292055c1770c95 0x7aa052c1030de6 0x9e426c41eb83ee 0x314c44180e11506) (w 0x63a131c6330e22 0xa8c0b986450576 0xe1c0068883064a 0x160c25986a10eb2))) (q (q (w 0x454129857b0cc2 0x224c3ff89eb158e 0x9842a686f30dfa 0x1bfc1fe86330dca) (w 0x17441318781028a 0x1bf44a78e0b0c66 0xa342bf854d0de6 0x23e3b5808e828b)) (q (w 0x184c0978ab70c91 0x16b4070888284c7 0x153437982630e2e 0x23da131c6330dca) (w 0x269c131863f1b12 0x17444a78145011e 0x382c2c188dd0c66 0x15f452b828d0afe)))) (q (q (q (w 0x3b3c2598f86828b 0x5bc3798b5d0af6 0x1d64191865884c7 0x98c1238661001a) (w 0x984372863316ba 0x1bcc0a2816f1c16 0x516146857f0a9a 0x20644a481e31215)) (q (w 0x584259855883c7 0x10d406f830907ce 0x90c01682731b12 0xb608183430a9a) (w 0x8440278b8108e9 0x13e218810301d6 0x13cc00681110261 0x5bc0a08147150a))) (q (q (w 0x58471c41318686 0x220c126800d02c3 0x174432486130e2e 0x382c13082410c66) (w 0xa342bf81450686 0x2d720a2c54d0de6 0xfe426e82d90266 0x51c0a0831b0686)) (q (w 0x9e62bf8bc884c7 0x160c46e4145828a 0x1ffc2a18910851f 0x182c4b086ff1126) (w 0xa3c4a78291828a 0x26c31a80d8852b 0x1bcc2e9876b011e 0x136414a89a70a9a))))) (q (q (q (q (w 0x23e0a286070c02 0x49c5098753112d 0x15d46a586d10642 0x13642e9859d0ae6) (w 0x5bc37086070c02 0x4ba04dc145051a 0x26c4d340d98c26 0x364705408f811e)) (q (w 0x46c67d815501ca 0x181c30084d90ba6 0x17e40148911028a 0x25840a284b90c16) (w 0xd742c1894f11ba 0x514303860109b2 0x98a014c08f134e 0x23c1a18029014a))) (q (q (w 0x101c48840298de6 0x7ac3ff879b03ce 0x253c4c586ff1126 0x5142fc860b0052) (w 0x23e4a7829112c2 0x25c10d82850199 0x230c291811b01d6 0x26e64b861d1222)) (q (w 0x182c04d81e51221 0x23c303860109b2 0x253c37f88911446 0x23dc14781450bba) (w 0x1bfc449879b13f2 0xa4147894f0622 0x23e0a285f91316 0x184c3248173098d)))) (q (q (q (w 0x382c7f686e50c66 0x181c300854d051a 0x23e0a2808f0972 0x206404dc28b12c1) (w 0x4c44a786ff1126 0x23c2c1860b051a 0xb447b40a5828a 0x177443185b91c26)) (q (w 0xa425c81450c0e 0xa3c0f280a5011e 0x262c0a2860b1222 0x25c433e81450bf2) (w 0x146c33440298afe 0x85c54086d10af6 0x1bdc09d813902de 0x31c0da402d895e))) (q (q (w 0xb540cd408f985a 0x20643cd8932814b 0x461e08010819b 0x4c6188811b037d) (w 0x180a0a2cf171609 0x50c0a2419b8c12 0x516808836304fa 0x18240ea85770a41)) (q (w 0x136416d82dd0616 0x10b4344847b2076 0x8c47a682090e7a 0x3e643ae41b587da) (w 0x6fe52d83630d9a 0x3fe07f8aa30019 0x5b413d8ab103a1 0x18cc12380fe83a3)))))) (q (q (q (q (w 0x82409e81d083ab 0x345c130800c827b 0x3a320e8c54d0dee 0x32a0f3c525142e) (w 0x82445b809300f6 0x32e37b8d168127 0x3f40bb807b0129 0x346b3824a80f7)) (q (w 0x91c5428661095e 0x1bec319816f038a 0xef41e687de812b 0x186c0d7861e838b) (w 0x1eec4e9881710ce 0x11e20d7c7b30f72 0x2bcc10480cf13fe 0x3e43b68f8c8463))) (q (q (w 0x92e2c089a4848f 0x24c2131c66d1329 0xf0450142858002 0x63c13b8afc851b) (w 0xa460708a2484ef 0x198414e86a30479 0x18cc37c816f1aae 0x1d8435083e8847b)) (q (w 0x1bc43b7821f013a 0x134434e8774813b 0x55210fc1930936 0x1a7405d42958346) (w 0x178c71d84d1147a 0x2ee24e81fd0386 0xa5e319816f0cc1 0x1e3c3fe884b0395)))) (q (q (q (w 0x1fac0ce87e3190a 0x3c407480d31132 0x105c2f287070622 0x3c3a069ca0d0822) (w 0xf3475741cb83f6 0x1c1c6db84130d36 0x272c4fd89b0853b 0xa7e3d987b114d6)) (q (w 0x21740668e971cd9 0xc5451e82e910ce 0x7f42f2829f02b6 0x1e7c08c812101de) (w 0x18c0d18a90819b 0x134410f8cc90d3a 0x27a40f381930b6a 0xf0c0fe87070bca))) (w 0x64e0fe829480c7 0x11cc071846b14cd 0x8c407183e88347 0x23195e6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,3456780219387541951730828596461024729385598997),(2,136901613223976),(3,100609676443681),(4,77380587534768243370860692),(8,38385793097221177249865748),(9,1261025489527685125),(10,4464404828952696430617),(11,15267628019025405356243147235402071364459498959358267163197445),(13,1387146622072692741),(14,1387177408666705940),(15,118208171532420),(16,7379382258550462029958),(17,1031445274101358725),(19,1139528363938881564),(20,17114521721),(22,8523364149785433153576),(23,108312969494662),(24,2329656649020704620888816833726423636061612058143222865926),(26,983018086707139706474528292868),(27,544971292596740121),(28,309521583406448604964677025821),(29,37783396411919996863897625),(30,1396149973036736519),(31,381130707786696944611212244686591058165778),(34,56221839806623085169639464),(35,631419243951199351076136869928),(36,4259921471596003737762564067762668464809279520),(37,9445872484210107981972),(38,631425893781144544081746321461),(39,77077544265476812688490536),(40,1008892088639037473),(43,1581128),(44,10330568516987066195975),(49,21104029989330963805870708446904885273),(50,1139526168271683605),(52,1157562001888428096),(54,16979533911),(55,1139516821147476115),(56,53198639737299335484858408),(57,855785096552194183),(58,84122438541352),(59,110510717607976),(60,103365100068916),(61,4645186840629998270677375729573928),(62,1040432129505288244),(63,84121834528808),(64,138554371514557),(65,84122371432488),(66,1148557009912053934),(67,1008923977698181241),(68,29319919527919614054105110),(70,139103053660317),(71,34896919883391286129840082300273267632044666847264),(72,1148557009912316124),(73,66498041238175718642327592),(74,76775312972733530924048424),(76,9445746396615620681873),(77,11806780985174188302391),(78,631419243803661423435591163944),(80,19647295278696244109811718),(81,1148557009912299708),(82,33550052961306060406489118),(83,71938096854073946101915783),(84,1711436584052023349),(85,8449315930624192716840),(86,8449491592452016078900),(87,7895909093815544946774),(88,572025880273715260),(89,631425591586592153365460287678),(90,470469809068369506084565680265),(91,66800272769640569601327237),(92,299612320325443395514253123604),(93,1393936787362151866221920289773963740274900998),(94,421998989709006407024954881336051130081284),(95,15385147566805177770004),(96,109960827248721),(97,77077544414125840653402246),(98,846774597487476788),(99,38388007003771790145626129),(100,115464222261430136812830767),(101,8523395679382683246727),(102,2576121064631516120100023564476441),(103,106114751766568),(104,28412155085388391460806675),(105,21104029989330963695046117819777490965),(106,97318390079528),(108,8449599697538193670292),(109,127008962437172),(110,95118829854760),(111,95118829191208),(112,100067571884085),(113,106114751782952),(117,106114751537192),(118,136901614297128),(122,4612230989719447871520),(123,1918587496001439842308),(124,136902151184424),(125,609140250887782074881512988724),(126,106115288719400),(127,8449599695885033422982),(128,10000425012),(129,106115287646248),(131,6936804518167793008680),(132,10268876852),(133,97317987590184),(135,62642404817985830805195379065619742745),(136,10000310324),(137,5756068780064155664437),(139,97317853143080),(147,1071983720075411639),(150,1393961288191071237026515198284697143901126680),(151,1031445275376910484),(152,19647258425753687946420249),(153,90718635196456),(155,9408879915220948164648),(157,101717107744808),(158,67103500524384384827236499),(159,1031448569280774196),(160,101717106917416),(161,100617059360808),(162,5132058765441214788802382247673896),(163,968374534258720808),(165,11363685274753373151252),(166,8523251546600273862791),(168,1540284404982276118),(169,10330505479785952755729),(171,93097618525725993520513029),(174,7121271975399778410631),(175,127005338427432),(176,9076838540038265430056),(178,4237560836700894885840137040723616779854921748),(180,5172586446448372684998147017162884),(181,8449401514412288835624),(183,127005875298344),(184,348491518001465400756106920877851969552437),(185,125905692565544),(186,9335052421375286550675),(187,125905155432488),(188,12953264180),(189,1365185175439756402694),(190,9076838540033634934916),(191,1139548704904274066),(192,100616522227752),(194,138003474841748),(195,101715093651496),(196,56826565841011078508630176460699648004),(198,572023679639625759),(199,828759099600830504),(200,520014102812356786808349774545902649942038),(201,2535556245424212743216733094068244),(202,314474553005990655443782287404),(203,6789194543930004275240),(204,1540300897656692758),(205,1031446924644360351),(206,114859316620756203868667949),(207,828759099600601128),(208,792724804889280552),(209,76473561092631298334531624),(211,792318197547042701465830498326),(213,1031448572635545640),(215,84931650950845872663339040),(217,1026904284836732952),(218,348491185511882672087939902712995114115229),(221,1148531168368648349),(222,1121502421094473780),(223,5192928282312287508890284713238678),(225,4612122917624860950560),(226,1783494176009527342),(227,77380661164109752943386676),(228,16577388670),(229,10330613544186575724551),(230,1022608294705032899583736995880),(231,12986944724889437282336),(232,69823915691447919261663272),(233,20937876534424597688551460826585038873),(234,69823915682440721617625234),(237,38388007003771789273112601),(238,1000352270494192412866270928913),(240,37782510878124768871424032),(241,1072123780582364215394722914329),(243,314473646016451016044577366048),(244,933445177628094932869316010006),(245,1697925785505505309),(246,10330505459994743455761),(249,520014602125248725536265438531966426603545),(250,12986944728737324965905),(258,69820152100728444130148407),(259,1135032458745421865),(262,74357461333504272507281448),(263,69824827285535),(266,633901773675207332047424520352),(267,7932924208294592192552),(268,869283249036443676),(270,846774597487591476),(271,132045178619906885453066029297402185457686),(272,1540282755445891091),(275,11363757335096324431892),(278,15436029993),(279,113949781466451338357882935),(280,9445602261633114284072),(281,3568541233080838878361316008530448027088003092),(282,38386973855481679487164441),(283,472950223541218124266982146088),(284,8523224525002375233576),(285,77380661335269080986738728),(286,628943363872628590526942601256),(287,51511499807240066811074635756151930902),(288,125905154768936),(289,869295894159401012),(290,58337681405931762861875240),(291,9408961009154386305064),(292,77078282130749906077515828),(293,1761400),(294,12013690932),(295,1540278906820091926),(296,1026915284114505781),(298,1135037413594800300),(299,309514329740872988338835390496),(300,807160482324201356930176049158),(301,824242853374230568),(302,1761352),(304,127008962027560),(305,15301664841),(306,74355727132368820700774440),(307,77075810226497888053133352),(308,8449437548705657290792),(309,1040457421293019176),(310,604183958513146043694744551572),(311,81922609938484),(312,609123627862609962203474067496),(313,10537312308),(314,103367843513969610435272711),(315,69520023849412203543560232),(316,14429397033),(317,8117414157133750182035),(318,1139536614974136360),(319,38386973832963681350492182),(320,4612231007312170688537),(321,824257148368265256),(322,16711745577),(323,762601289743627086167227383814),(324,8449572640197643239464),(325,11806627859486241988663),(326,96718751479049957876867101),(327,1761304),(328,5152356035465265054677792212607029),(329,828753601908244520),(331,9076870067985376010280),(332,1711436585125773363),(333,220455974060076),(334,4259959583221098835829959509437391939538690079),(336,616558824106055749874933071924),(338,4611978784842451255318),(342,940872817863892780712607522841),(345,7708108024104677745792057365340192),(347,12819341489),(350,9002857885867223318580),(354,10330469445491778330632),(355,130302598029444),(359,113945944534679554819080245),(364,9002839868169239298100),(370,76472675441731484377055377),(372,980554901272057160655507292189),(378,124834577955048838641868832),(390,124830114095222515898785879),(397,12282388532),(403,106115557187636),(404,623993416772075996859885322293),(410,15052980062794308763721),(412,115465919361883271307444302),(413,846777896022474804),(417,2007092),(424,2089328375840462830992616904319001),(425,115465919361872275654205518),(426,15200680120022714261529),(433,855785096552431766),(435,16443547700),(437,29319919473846178935898120),(444,7932969250889076621465),(452,139100905775156),(453,106115288473640),(455,4686017983607143129113),(456,9002857885867558862900),(457,8322490455),(461,1396149423549374502),(462,15237452002731642806327),(471,139100905914420),(477,2250741493063529701382),(485,38387195238940657437827097),(489,1697904891965546503),(490,37478951172067865758367772),(494,1022418281489924148),(497,968361341596360756),(500,106115557081245),(504,1720444882952609847),(507,828760199649271860),(508,10000318516),(514,9445881522746383851692),(518,14130777953351474946080),(522,2068961777548874065597864459100166),(527,38083487868852574695555102),(529,7932955736241568268447),(535,9408978994412817670304),(545,15385147560757058314260),(546,140204444229684),(548,15237582629110666403887),(551,1031425481684066356),(553,114859759342613973703311405),(559,103374594981762691779411975),(561,80274080735272),(567,76473782561670216291983521),(577,693269394247027544480156811270),(582,6936898554770341732061924385153049),(589,3579060206902842753046),(591,15237506057474526461990),(592,704584),(593,38388006895683748143300637),(595,1148544913740783817),(607,1843272),(608,240188780588186987199350382614),(610,96723363737095363438747696),(611,631423173033954123608812273836),(612,139100570230836),(613,125906430500916),(616,224306412503116),(617,5756068781163868618805),(621,103366442246196),(622,609140250887782074881311670324),(624,1711436586065436741),(629,786504),(631,702645114753835061),(644,1139528916379344948),(645,77378373745327715944472721),(654,1031427681110229044),(662,8376949632397779478530741355356181),(664,77078356052819889910890526),(670,9445872497405053116589),(671,3468379716619109343251),(672,4612122919273859915805),(674,589888),(677,1751949738842415122),(681,1139531116677685405),(683,117658012811350),(685,9224480056518695641235),(688,9408911459111648346271),(700,15237582622516415488022),(716,1801492083522560018),(718,77078356151934826311049399),(719,5152356036068989946092376001282208),(722,1387212592770359316),(723,28412966809682179250135060),(729,1843286),(731,11363464595622852960301),(734,67299104185161602566683815973759426581),(735,1153060609606402205),(737,1153060609405583580),(738,1139528366891671624),(740,123708480602184),(741,37782510923150869070585881),(748,28412966809694823700963348),(749,51509653795967158870557896596041039911),(752,38388007003774538052255797),(756,12987079838376689000521),(759,136903559790678),(760,1031427681042202664),(761,122106193817088746974535733),(766,8701468186055689696468287898198036),(775,123159731503128),(776,8523265057949247438998),(780,1008916275814768736),(792,1148557007093506231),(798,84628017354219986402648089),(799,11363757329598631878681),(801,30830486416546752706707495),(808,15053106167432971141196),(810,1026930673116053545),(814,100615985537171),(817,26296350433634148407255060),(841,16980295801),(845,38387490413869084560539692),(846,1842001386330562566),(858,1878068121400131634),(918,9445881522749001408702),(920,4464404830053214715926),(921,299601136839274751560570314774),(928,12618009843414641926169),(930,9445881521098123124919),(931,4464548950739855474713),(936,11437553349376742924335),(948,10367642179909597126688),(954,232759023736076107084845989908),(964,218254266122244),(965,1121526064957112516),(966,213858904293420),(967,222652312633348),(968,224851335888900),(973,3547445),(974,15301525545),(975,255041944922882352690147565590),(976,3350799),(977,3547409),(980,3252501),(987,950363987329343654),(988,3514649),(989,3547417),(992,3318043),(996,3318049),(1002,3252519),(1006,220458121805900),(1007,217707194990636),(1009,222105241501740),(1010,224854020571180),(1021,10330505465492771381255),(1023,3547447),(1025,1720444884026351671),(1036,3547457),(1037,3252551),(1038,15436292217),(1039,218259904036963),(1042,38386604753960420403027993),(1044,3514697),(1046,4095636601008770613294),(1047,217709342736460),(1049,1837518131762454546),(1050,124826092304153396034289690),(1052,3320778767723590647824),(1055,1540298698364862486),(1060,3449175),(1061,3514711),(1063,2039880),(1066,1646616),(1069,762589200042650530363560067078),(1072,945824577910268267328631742508),(1078,3416421),(1081,4021840609816753848364),(1086,113944468511401040792485913),(1089,9224480049372071608498),(1091,7139717694815128776633433838682144),(1099,1153061709319733421),(1101,15237447501881062907935),(1102,77380587633871626778149068),(1114,1139541013222342862),(1132,1153060609606557853),(1140,127008962281581),(1146,8486204919017993150497),(1152,129757876101284),(1153,1144039658134233161),(1164,3006759),(1169,12987070831176427577376),(1175,84629271732816998652125189),(1176,15436677161),(1181,31132533327436932286980103),(1184,12986944719391476154397),(1225,126459139653753),(1242,5756068777312087449624),(1246,1720444885033271358),(1251,28412966809682178847457288),(1253,3383639),(1256,18740379584583234373206036),(1257,3416445),(1259,37783433323428041827393568),(1260,130857387319462),(1261,4612230989720119058468),(1265,3568500362472524113080327141714204949563457540),(1266,6287858957366981611589452087672854),(1269,1396149973036736534),(1270,11437373172956055117855),(1271,1148557009912430812),(1273,3383679),(1274,9408965508355497320607),(1279,106115691282591),(1282,8053653528),(1285,37783433323410446352719904),(1286,38388006895679900456771609),(1290,38387896273767753061204000),(1292,9408668240539762811030),(1293,9408668240540568117398),(1294,105563384512576),(1296,29319919527919614859722784),(1297,3514721),(1299,1445708813008764960),(1303,100065826373686),(1304,38388007003771790749605943),(1305,11843381705806361255968),(1308,9003002015350158303365),(1310,1787969185918369801),(1317,3320765255823988736044),(1329,1720444885033271343),(1334,6936816843472422781061918690951172),(1338,140200551833772),(1339,140204713124024),(1342,544971293066657824),(1343,1720444883154198590),(1346,968375087236694163),(1348,10330613570575056158737),(1351,100615582834820),(1353,215421214167891416914290016281),(1356,11437553318590417354790),(1361,1031445275376517253),(1367,139654017433791),(1369,37783433305411993916112928),(1370,37783433305410893599178784),(1372,1387141674270367780),(1374,4612235510914549817373),(1375,38388006895683750760792096),(1377,6913040408),(1378,11806488200064608370720),(1379,1396149973036736550),(1380,11806479192864682352657),(1381,38387896215219308503482400),(1387,11437553318590417379366),(1390,37782916796576829731733536),(1394,13909417057452846129197),(1396,1135012671898640540),(1402,1873515038850056200),(1404,1720444885033148487),(1405,1441249191900184608),(1406,828759099466383400),(1414,29319919505397767626555414),(1416,4686036011199792324653),(1422,141303955308668),(1423,93089317490890625937285126),(1427,15237582613718174720022),(1431,1139536614974136484),(1439,14093884498192760496175),(1440,38388006895679900658098201),(1441,38386973855493775927328800),(1444,117656267792479),(1446,1396146124611698710),(1451,963857191877664901),(1454,118209782145156),(1462,114860939934234693262360653),(1465,9445602263833815277713),(1467,4686017978110256078873),(1468,10330505474288394600455),(1472,106115557081140),(1473,117661166788679),(1478,1026938376207409238),(1480,15301812265),(1483,4464548950739721256985),(1487,77380661434325732129390767),(1489,16980574295),(1496,1646678),(1503,139101174472878),(1506,544971293200875552),(1507,767600205018338591858888204310),(1508,13422764073),(1509,1026930676807442462),(1511,1026930678418055222),(1513,1135032463845720185),(1520,1787959290313760772),(1524,1396149973036507155),(1528,7564052382712339865754),(1530,14094708658021262041135),(1537,11437553313092724842521),(1538,38083524784862568542208030),(1543,9445881522747390484639),(1552,1720444882952659003),(1557,115465402853049207104331808),(1558,11806488233050628382752),(1566,14093884496543492988990),(1573,38387896201692564689485856),(1575,1117002666804551721),(1577,16980353230),(1585,1783495277937418316),(1586,1720444885033402462),(1590,8523395679381877997718),(1599,1067478469435760772),(1601,11437445232199360462895),(1605,1026930676673224732),(1606,1026930679089143872),(1607,1026938925426352192),(1628,824246153117843588),(1634,140204712665245),(1636,1842020078028251140),(1640,9408965514402811355326),(1641,9408961009155392938168),(1646,12617964804669589348377),(1649,544969643463712790),(1655,10330613566177009647636),(1660,3539065),(1671,140204444229816),(1674,130307430326444),(1683,544953148775776264),(1684,11806208974138932191257),(1685,7379449814194140029060),(1686,16913375373),(1688,11806488200064943972400),(1693,138554371571901),(1706,626473226191728011716364329117),(1707,9372054001961546399910),(1712,96718677692073663508422681),(1713,15237433991081509568534),(1717,8523251547150365376678),(1724,15436030025),(1729,1139532205316579349),(1737,16040902799),(1742,6493907013966452818001),(1755,14093884498193632993367),(1762,103366625956788304536084501),(1775,106390158035981836829073433),(1778,1148557009173881015),(1784,1540278906014343187),(1792,1396163716931960851),(1794,38386900045993434027507756),(1796,1144031963700273247),(1797,15302459513),(1801,15436677241),(1808,2039832),(1809,30829305680793252013326340),(1813,3320765255821304053764),(1817,9445800424966601416864),(1821,1783478785128718412),(1822,1648378493358686257),(1827,11437373172956055117849),(1829,963883583378350217),(1835,103367843486942513972305945),(1836,1711437685778645084),(1838,103374594950219900188172295),(1849,11806353092076257017881),(1853,1711437685778645052),(1856,12987079838376689066064),(1858,51509674068472335439780080278497861653),(1861,1387177408666705956),(1862,14093884496543895789647),(1864,1711436585125765173),(1866,30829748429675369062522886),(1867,1819524072808636460),(1874,10330568516986596392967),(1882,55617340012335922936791142),(1884,14020088513049668362285),(1908,88521356869660),(1909,141304358510688),(1931,105015642783903),(1949,76170776127303093832450181),(1958,9445872502353861918877),(1968,9408965514402811355295),(1981,135805055565988),(1987,100617327526020),(1990,1153058410315161784),(1991,31133160660864922755940356),(2017,1040457420286337199),(2030,8523301086194899755143),(2032,9335174032860554731704),(2038,1148544913941913775),(2045,10330469431197724491796),(2056,1022421581367271574),(2058,15436906617),(2067,106389051217816168939388937),(2069,1646712),(2073,9335174032860554731703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e423e80e3177d 0x1a24345809e852b 0x7dc513828c813f 0x3cc3868e2a853f) (w 0x446258a330a52 0x7dc1e0828d053e 0x4ac09284090bca 0xa0c13240f384fe)) (q (w 0x4ec37c816f06d2 0x9962eb82e4824b 0x7dc2dc85411441 0x67c17081d684ff) (w 0x134c089808b01ae 0x13bc2b18f7b0056 0x2bf4695818e8057 0xac2b284950c82))) (q (q (w 0x170c39d8bbf08ba 0x68c38186c10d8a 0xae07c86db0ee6 0x2bf432280cf0d29) (w 0xf3c2dc8ab481af 0x3044d3870711ee 0xa0e0ec898b0227 0x23f44c885cb12a9)) (q (w 0xa0c47089af130a 0xeec19742838496 0x253c09188c90656 0x1e6c5658a1505aa) (w 0x219c58686b30d5a 0x30430f85e51686 0xcc02984991316 0xec400681b70372)))) (q (q (q (w 0x45c08582a300de 0x26a44ff847701c6 0x9f439a822b02ee 0x1b0c363878b1ef6) (w 0x3e342d7855f0d82 0x25fc11281d90056 0x3e414187730496 0x942015c9a50452)) (q (w 0x227434784ed1472 0x2bf436086c50b86 0x3e43b986db0e06 0x14e4d286db0346) (w 0x75a010c4ef0041 0x10c02089ff02fe 0x22c29e846f0016 0x96012849718fe))) (q (q (w 0x942b286c50e05 0x1dcc36d80530042 0x253a010c9a501f2 0x219c3dd88dd0c7a) (w 0x82020c61f004b 0x1042d782250056 0x25fc4c580c111ee 0x764114824b0506)) (q (w 0x1794012861c8043 0x44988020804b 0x1b6c7f04021934a 0xae4d2837b0dde) (w 0xac020c1131351 0x8a4010898b03b2 0x19c077836a8043 0x30401288e112ee))))) (q (q (q (q (w 0x7644bf898b11ee 0x842ee824b1186 0xac020898a8043 0x860ec82290042) (w 0x23744a788251221 0x92c4bf88f71352 0x2532010c0210422 0x3bc0088945019a)) (q (w 0x234c07988ce8023 0x1e7a008c9610022 0x25dc4b389550246 0x23dc00888e11346) (w 0x4125897f1316 0x460ec8021134a 0x2442010c0011339 0x3bc010849d0b4e))) (q (q (w 0x26943779032804b 0x25c406680208057 0xac4d4896111ba 0x25fc00886db11ee) (w 0x464c589a50496 0x8647b84a31351 0x269c0108b491351 0x440ec80218496)) (q (w 0x464d285911316 0xa52015c5911349 0xdec01284290cea 0x25843b985d9129e) (w 0x23745c180ef019a 0x25fc2f28001133a 0x2372012c9a50496 0x44012804183e2)))) (q (q (q (w 0x464d4897111ee 0xa545b983eb13fd 0x444c5402581f2 0x262c47b80410042) (w 0x33444b040118056 0x17643cf83fd0bba 0x253c077812313a2 0x44ce88dd1706)) (q (w 0x92c38889a512fe 0x10f439681708043 0x179c60785308083 0x3672029c3470bba) (w 0xb1c58682250086 0x4540e08b570292 0x364c16e832313de 0x10bc5cf8c53037e))) (q (q (w 0x18c46f28053010a 0x11343a2842b06f6 0x1d9c4bf86eb0002 0x10448840538e22) (w 0x14c4b0879f023a 0x844ce88dd1706 0x1d9c36b86eb0002 0x92c4d2897f0022)) (q (w 0x27bc45a81b28043 0x1814306802518a6 0x26d446888cb1ec2 0x7c40fb81df11ea) (w 0x1d9c000802103b2 0x23dc0088711134a 0x864c5802b12e2 0x3882012c24b12fd)))))) (q (q (q (q (q (w 0x8401289a70b96 0x2bd2020c94f134a 0x7c4077806b0886 0x1be0768d0e80a7) (w 0x48442f89410175 0x1e7c13f84430232 0x2e0c029806f12c2 0x2694000899d0496)) (q (w 0x269c46e81f101de 0x8401280410022 0x25c447b89a50b22 0x28bc46740119316) (w 0x162481580108043 0x155c46a4011934a 0x10614289a4804b 0x764060811d1619))) (q (q (w 0x8c410a850b1222 0x1dcc1f686d701f2 0x1c544d485e50cea 0x175c3b988d9198a) (w 0x38844d384b9093a 0x26742a2898b12c2 0x26944bf80110002 0x16344b740538496)) (q (w 0x1634336897080df 0xff40268995010b 0xecc0988a931222 0x11341e589a90146) (w 0x7f44d38001133a 0x25c42f284c0809b 0x1edc032408b83fa 0x101468a81430eea)))) (q (q (q (w 0x16fc1d985dd0b3a 0x2444f788971f1a 0x26a458e87110146 0x1bbc0fe86d70116) (w 0x1344a7858d01da 0x3552032c9a70bae 0x10e40b98b2f0d92 0x3b437781451e2e)) (q (w 0x45408e891104c6 0x16345c1897100ca 0x1344a78001133a 0x262c4d380110bae) (w 0x2694125897f00a6 0x267433a884e809b 0x1344d280538002 0x26942c489a51c42))) (q (q (w 0x12540118f3a809b 0x572011c10d02ee 0x19632e800d0302 0x3ac0498463016d) (w 0x55c0a88f8e8117 0x88418881231cae 0x24c03240918bca 0x197404580648127)) (q (w 0x28e3b682308117 0x271a05bccb904cd 0x3cec8088055022a 0x1b6c0bb84950c92) (w 0x28c4d440cd81da 0x3e42f385e51222 0x2c3434e83348147 0x48c2ec893b0936))))) (q (q (q (q (w 0x3e1c1b240f38622 0x1ec1f48143014e 0x1a5c1fe8995048a 0x244463289bd053a) (w 0x3ac04989d31152 0x304423884b0436 0x70c58685710a46 0x19203dc5b50b5e)) (q (w 0x4746648911001e 0x1c1c0f384d100f6 0x25c40e180f3129e 0x3e466940658b6a) (w 0xf34052407b8dde 0x2b2c50a811d077a 0x1c1c03280891566 0x253c377807b1352))) (q (q (w 0x267436d81c301e6 0x28c07c89710002 0x1e6c2d2406592c2 0x395c1fe884d048a) (w 0x253c4d48a0d01a6 0x230c118808b0eda 0x1940f281fb1222 0x44ce896101f2)) (q (w 0x2ec0f087de80cb 0xa9407880e90f12 0x48c331893b06a2 0x1ee0fe83c30622) (w 0x26540d785af0045 0x267438e866d02b2 0x2652011c1fd0002 0x14a40558add0d02)))) (q (q (q (w 0x19c05d88c30b6a 0x3a4011805500b6 0xf0c000899d0326 0x1aac24f402383fa) (w 0x27d455a885d0d2e 0x1b342da85291246 0x286450d80bb04a6 0x8c08a81190242)) (q (w 0x253c076865d016e 0x17742f3891100f6 0x70c03189a90786 0x1345c1806503fa) (w 0x2694000899d0022 0x8e4b8824b12fe 0x99c08680cd04c5 0x45408e8911087a))) (q (q (w 0x16d44a7821f01da 0x26a4011825701e6 0xf0c0fe81c300c6 0x445c1897100ca) (w 0x44ce804d0e3a 0x262c125897f134a 0x163402089a50b1a 0x38844d24011934a)) (q (w 0x464d285890022 0x358a011c6eb048d 0x17944e58579091a 0x136000806e8083) (w 0x216a031c5891311 0x83c4a940658192 0x57c6364067922a 0x13644af801f095e))))))) (q (q (q (q (q (q (w 0x1b942a981b50336 0x7e24785d71e9a 0x3fa037cd790021 0x12cc2b980d902ea) (w 0x18cc0af8665095e 0x175c7a6806f0dee 0x9b412a407b91ee 0xa4432486450412)) (q (w 0xe3c37b8633122a 0x25944d788fb1342 0xd1c00886e500f6 0x24479407b8a9a) (w 0x242a004c95d1332 0x12c6018261003e 0x26444c4898f11e2 0x3bc004807b12b6))) (q (q (w 0x1bfc44987ff0972 0x165446e80e50022 0xc4419684b90dfa 0x224c3cd8ab90456) (w 0x27a004c0110dfe 0x3840d481a50436 0x18cc322872b0daa 0x175c551806f0dee)) (q (w 0x3941a388f707da 0x1bf43bc86e10efe 0x7e077854d0022 0x12e0cd827b03a1) (w 0x4425c801f1c15 0x8ac188832d11ba 0x1bfc449879b1572 0x12e437e85950022)))) (q (q (q (w 0x34ec0d4401f8022 0x19142af848f1a5a 0x1bdc31982910c92 0x23dc03786e50a9a) (w 0x39455c822b068e 0x165438e8311065a 0x1e6c31f84b90dfa 0x382c00886ff1126)) (q (w 0x2446e80110972 0x12e47058637003e 0x7c42fe40098022 0x7442af813d11ee) (w 0x258431986490336 0x8ac709891112fe 0x224418884b9065e 0x1b9437f88930f36))) (q (q (w 0x12a00fc011071e 0x244447b812f1dd2 0x3944ce897f1b06 0xe3c1d9801f01de) (w 0x12e4d3801f8022 0x1bfc444852d0171 0xff4719406f8022 0x19245638bf10d2a)) (q (w 0x153437b82910c8a 0x25843198ee91d2a 0x384c48888f712fe 0x12e45bc832f0456) (w 0x1eec3ff8311068e 0x18fc037838f0dca 0x112457288930f36 0x4437f88890e0e))))) (q (q (q (q (w 0x16642f4835280f7 0x21fc0d286b50b5e 0x153437b8291103e 0x3ba43ef829b0fca) (w 0x244447b897f0c66 0x1ec07280e91c26 0x1c1c1de87790892 0x12c00f863f15ca)) (q (w 0x1b944d4838f00de 0xc441a384b90dfa 0x27cc449879b1116 0x1bfc4488a231112) (w 0x12e470583b30022 0x4433b898b0022 0x26a2004c00911ba 0x224c40c84550812))) (q (q (w 0x176a00fc0110dfe 0x102456b8ac517ea 0x27cc44987ff1032 0x7f400886ff1112) (w 0x7c1df83b51352 0x2446e898b03fa 0xa5a004c0110ce2 0x3f404a401f8df2)) (q (w 0x253c4b0804b847a 0x1be25c8e131c16 0x75203dc0110012 0x25fc211808d0646) (w 0x145c4d3891111ee 0x546ab830d05ce 0xa5c13582ad031a 0x253c37c816f0c66)))) (q (q (q (w 0x1ec0fe8e131c16 0x1bfc445888913a6 0x26a400880090972 0x4433e88dd1316) (w 0xa425c80868013 0x23ea004c0110012 0x50c1b24015804e 0x1ee3b7823a804f)) (q (w 0x153c26380d502d5 0x1a7c725800b02d2 0xa5c13580c31fda 0x1bc431986e504c2) (w 0xa64196400b82de 0xde01b8010810f 0x1ba044c57d0011 0x267405c894f00f6))) (q (q (w 0x130a037c44d0022 0x1f2427082030a56 0x26a42f984111c0a 0x17740d8819d013a) (w 0x15c441f805b0ff6 0xff4168803f1c46 0xc440918e47169a 0x1b44d3899d0c2a)) (q (w 0x224c3cd87bb0ffe 0x22244e5888b13a6 0x4437f88911052 0x23dc07480f1089a) (w 0x265201fc06f01de 0x1ec025806f8cee 0x267425c803f129e 0x2404705403f8022)))))) (q (q (q (q (q (w 0xcc433f822b00f7 0x1e6c4ce84b9017e 0xf0c37f888b1126 0x22e008806d134e) (w 0x8ac105832900f5 0x267425c89db0136 0x269c37f88931032 0xdc47b85cd00da)) (q (w 0xfc4b0808b01ca 0x24044897f0022 0x9ac0a684b480f7 0x230c4ca830f0132) (w 0x3a5c0ee8683033a 0x24441fe84e50b7a 0xb3c0588e7b0ef6 0x1bf43a1870716ee))) (q (q (w 0x1e6c40c899d0c2a 0x272c44589d31126 0x269c1e186ff1112 0xdc47b85cd00da) (w 0xde008897f12c2 0x7e4564828713c5 0x2c06188c30066 0x1eec40c89950c66)) (q (w 0xf0c37f88930f36 0x444bf806d134e 0xdc4d4867702de 0x3c4074807b129e) (w 0x12e401f89610116 0x2244bf8009133a 0x19c4008867d0022 0x2552004c8dd0022)))) (q (q (q (w 0xce2005c9470052 0x21ca019c87b18c6 0x3a541a440378cee 0xa44ac403f980a) (w 0x409c0ac407b92ce 0x4743a085e703ca 0x22e51e82e88113 0x21a046c3111d09)) (q (w 0x34c2043c3cd0296 0x2b5a049c3bf0b6e 0x26a204ac4090bb6 0x151204cc97f0052) (w 0x2412e409b8012 0x1a7c2b0409d92fe 0xe4c04e409f894e 0x12c705409d8022))) (q (q (w 0xefc1da808c8097 0x232051c3111906 0x115455c82a707fe 0x206411980a314fa) (w 0x320c0fe879b0f76 0x1bfc44987ff0622 0x740b2408d8022 0x2be46e282f48147)) (q (w 0x2962f289f31396 0x4404e81db0135 0x25a40148976814f 0x29c0048bb10157) (w 0x3a44f140b78022 0x1eec05c892f07fe 0x7f41598d610786 0x20643cd888b13a6))))) (q (q (q (q (w 0x2e600886ff1126 0x5bc32e80770341 0x1de47e891712aa 0x274008828111ed) (w 0x13dc04b88c28177 0xc429181210396 0x2cc2ee81d30c3a 0x185438e8485030a)) (q (w 0x11344488a230f76 0x222c4e981fd0566 0x20646b083fd0f36 0xf0c5cb86ff1126) (w 0x27c0dd40318022 0x1dc05d80311222 0x8ac33f8595133a 0x3a2c74880e50b5e))) (q (q (w 0x2e420f801d0152 0xff4166803b05da 0x7f46b08b970566 0x1e6c4e9809b0786) (w 0x1bfc449888b1032 0x1bf405380b70ace 0x27414086150012 0xab4008401d8022)) (q (w 0xc433581d28063 0x274c04e809b011a 0x4400e86ff1116 0x7142d880b0803b) (w 0x3c434e878909a2 0x26f45b680910146 0x17940ed803b0442 0x1c1c13a8e8d167e)))) (q (q (q (w 0x274c449879b0f76 0x22244f989cb1116 0x4437f88911446 0x1de2da86508077) (w 0x1c2441a822102cd 0x2364e585df0a8e 0x274c449879b010d 0x15fc4bc40879116)) (q (w 0x25e08c87888123 0x6642b581210949 0x26e26785ed0a8e 0x76004801d09d5) (w 0x242e4858512fd 0x274c0188090813f 0x151400886ff1116 0xc604e809f0012))) (q (q (w 0x274c4b582ad0a89 0xc400886ff1116 0xc604e8009013e 0x3a9404383c300c9) (w 0x224c3cd87bb1032 0x4437f888913e6 0x21e00484be80cb 0x26a032c0650a89)) (q (w 0x2db4019882d1036 0x36dc2f2803b014a 0x222c4e98707167e 0x288c44489f31396) (w 0x262c00886ff1122 0x24018808700ca 0x4404c801d013a 0x7f4178810e8063)))))))) (q (q (q (q (q (q (q (w 0x1c74226898b098a 0x224c40c801d013a 0x21c00880310dfe 0x2646e80090a8a) (w 0x2200ece0b0021 0x162c00440318b1e 0x37400640339316 0x33c09381970966)) (q (w 0x18443688aaf00ea 0xb410b8379150a 0x44014816f0272 0x11a014c0090716) (w 0x19dc2a2402d8276 0x392c7e1819e8077 0x7c1358d570a2e 0x18cc09d86f902de))) (q (q (w 0x4d4092401f805a 0x244a3818d1212 0x72023c5830022 0x83400f40658062) (w 0x24008800b0df2 0x24032858f008e 0x7c00440478066 0x740238567129e)) (q (w 0x4b200ec0090b1e 0x226c004814f0072 0x7e00886ff1112 0xcc00e8637134e) (w 0x7a023c01100da 0x276c01c82270006 0x1e6c3ff8009029e 0x4401986ff1126)))) (q (q (q (w 0x193c036804717a6 0x42001c01d0022 0xcb2001c0030132 0x240a7832b02f6) (w 0x22f40828264803f 0x38240048011002a 0x1d340ff85831306 0xb2416582d308ae)) (q (w 0xf400f83b5012a 0x27cc14680931532 0x222440c87ff0f36 0x2437f8ce31126) (w 0x44188864f0066 0xc00e84090e86 0x1024008864f0bc2 0x1024102801d0006))) (q (q (w 0x7400880330006 0x160c4bf40038062 0x3ac57e401d8012 0x72018c38b0106) (w 0x2f201ec0110726 0x7a023c7a90faa 0x29b200fc3110256 0x1ffc004814f08be)) (q (w 0xcac00c88891396 0x224c3cd8311065a 0x2a2032c0110dfe 0x179c71d841d0b6a) (w 0x27ac5a682d100ca 0x640238807003e 0x240a7832b065a 0x224c3cd87ff0622))))) (q (q (q (q (w 0xe437f888b13a6 0x2d3200cc0330022 0x1ffc09489ed082a 0x7e00886ff1126) (w 0x2d2023c00312c1 0x91403a82c902da 0x4ac2188163007e 0xc444f28911022a)) (q (w 0x4437f88930ffe 0x4144d4838b0766 0x117c00f403f8012 0x224c3ff83110bce) (w 0xcc37f88891396 0xfc47b401f8022 0xe4004801f0432 0x641de83cd0066))) (q (q (w 0x193c001801d0022 0x382a00cc047007a 0x644b38943005a 0x442b380090006) (w 0x253c09b89a8803b 0x163c0048019003a 0xa44c2401d8012 0x74005807b026e)) (q (w 0xc00480110032 0x130c57c80768017 0x804297805f1d02 0x83c004814f110e) (w 0x1f944488a231052 0x2c4459f87e30f92 0x179444489f307e2 0x1bfc449879b0036)))) (q (q (q (w 0x71401a8a1d0022 0x259401c8b3f00ca 0x1ffc22f806d0012 0x27cc4e583111126) (w 0xcc2f286ff1112 0xecc2cf40198022 0x26f4032821907fa 0x1d0c30a86fd0072)) (q (w 0x22244f9820f0bca 0x241c580110dfe 0x543bc82308037 0x159c3a186150dfa) (w 0xcc00d80670716 0x24008806d068e 0x193c001800b0032 0x8ac20b8b1e802b))) (q (q (w 0x1e6c0048031045e 0xc4444987ff08be 0x179437f88891396 0x7d446380110066) (w 0x179437f88911446 0x25d200ec0110066 0x6c00a801d0b1e 0x2c00180090032)) (q (w 0x44036864f0066 0x9845478124802b 0x250c0048011191a 0x2400a858f0006) (w 0x1d0c025894e8007 0xc00a800b0022 0x160c4bf80090b1e 0x163c0088e130012)))))) (q (q (q (q (q (w 0x163c5e440038012 0x2400180110017 0x171433e82888007 0x160c2c789a700da) (w 0x5f2004c02b0006 0x13b469d80d709b6 0x18cc48082610356 0x40c12083670dee)) (q (w 0x2446e40118006 0x1e43978882802b 0x66c0e88019849a 0x1bdc31989010c92) (w 0x25ac1c789071c26 0x2ac2a6824106ce 0x15f4001857f00da 0x6200dc015134e))) (q (q (w 0x58409f40198006 0x1bdc31989010032 0xc2a682411af2 0x9ba00cc9a70036) (w 0x5040a38269089e 0x644a780030636 0x25fc13c89a70d26 0x92c00cc9a700da)) (q (w 0x6600c89a48037 0xa841d782df04e1 0x1bbc18d85f104d2 0x7600180050482) (w 0x272c4e3885d0115 0x12744a78e570246 0x26742f281f10a7e 0x25c44c5801f91ee)))) (q (q (q (w 0x1324265858d003a 0x540008009000a 0x642c4801b12fe 0x640298003134e) (w 0x1453b89a88013 0x2442780030cea 0x3e32004c019134e 0x267200ac003000a)) (q (w 0x2600c80010012 0xd9c48080810c91 0xc12080090e3a 0xf7419d881d0033) (w 0xc0c381090482 0x23744d2800b134a 0x93408082d88017 0x7608182428037))) (q (q (w 0x3962008c01112c1 0x19fc0818243015e 0x39ca014c90112b2 0x7f42298c3d011e) (w 0x274c44988190812 0x1bfc44489f31116 0x2674008802b8e0e 0x262c33880090e3a)) (q (w 0x25f401580288023 0x904338801112f2 0x2437f888b13a6 0x264001800b0942) (w 0x76001801c8023 0x222c4e9804103e5 0x288c44489f31396 0x262c09186ff1122))))) (q (q (q (q (w 0x3dec5e340298012 0x25c44d487810912 0x177432186530d6a 0x38041108df1049e) (w 0x397407b83190a92 0x33bc693801310fa 0x90438e81fd03d6 0x224c3dd87ff1116)) (q (w 0x2437f88891396 0x2c00880290246 0xb602b85450006 0x4c02d8035105d) (w 0x7f449181cf1a4e 0x224c3dd87ff0ce2 0x272c0a888911446 0x258409186ff1112))) (q (q (w 0x13c70940318012 0xc448889a91186 0xb425c8a890112 0x22244e588930f76) (w 0x48c37f88911446 0xc00580110052 0x1c400640119316 0xb62d980108053)) (q (w 0x1a5403c82bb0051 0x640d584ed1a5a 0x2674319890104c2 0xa2c46186710426) (w 0x9040a7871d02a6 0x224c3dd88190246 0xc25f80090dfe 0xc11f82bc8033)))) (q (q (q (w 0x39ec474899c8053 0xc12080090ce2 0x26a477581c68063 0x88c01483b30062) (w 0x7447b81ed1186 0x12fc00c89610206 0x222c3ff87bb13a6 0xb409186ff1126)) (q (w 0x1854120800b06ce 0x464d280030022 0x25fa00cc0030035 0x96200dc01104f2) (w 0x15247008df1049e 0x1f7c091881b0f12 0x4c02c80f500d6 0x48c6938731054a))) (q (q (w 0x272c44987bb0ffe 0x7600486ff1112 0x19f400e81fd09d5 0x2e008800b0036) (w 0x2c008867d0a89 0x462dd8e588017 0x20b2005c00b1349 0x73c59f85b10ce2)) (q (w 0x17946db8b6d0c36 0x22244f9888b13a6 0x6e38388911446 0x1ca005c00b129d) (w 0x5040c78293056e 0x113c00680030302 0x9040a085f10032 0x76001831b06ce))))))) (q (q (q (q (q (q (w 0xc00580db045a 0xa62c0800b934a 0xf742478d3b0c89 0x2438e8367015a) (w 0xa44bf402d8006 0x2e0407180448053 0x38840054031864e 0x144139802c8067)) (q (w 0x2c00282410b22 0x205c57d40358006 0x55457487b904ee 0x48c01680e504e6) (w 0xa400080090e3a 0x162401a80330766 0x1422682410a3a 0xd64a780030016))) (q (q (w 0xd601a80530015 0x23b402085e506a9 0x255c01181bd12ee 0xcc09180350012) (w 0x2c2c682410052 0x8c4d440098006 0x4004801f12c2 0x9cc0148033006a)) (q (w 0x904002851d005a 0x25ba004c0030016 0x540048069003e 0xb413985631ef6) (w 0x904002858d0a3a 0xcc01a800b0002 0x1512004c0030052 0x2401a80158cea)))) (q (q (q (w 0x7e2c6800a8013 0x2c00080091339 0x34018895a8013 0x6428e84cb0b12) (w 0x2c1b38241000a 0xd400480150006 0x2c000800900c6 0x7c4984005929e)) (q (w 0x2c002801d0002 0x2600182bc800b 0x9ca005c00305b1 0xc08040158006) (w 0x7e0018110803b 0xc6a011c0030685 0xc1c440298006 0xc60018390805b))) (q (q (w 0x922019c00307c5 0xc1ea40358006 0xf600180f68073 0x111201fc00307ed) (w 0xc26e40418006 0x11e00183f8808b 0x422025c0030a11 0xc0bc404f8006)) (q (w 0x17e001818680a3 0x1f2031c0030189 0xc09940658006 0x1e001800680cf) (w 0x37a034c0030281 0xc083406b8006 0x1c600180fa80db 0x51a039c0030439))))) (q (q (q (q (w 0xc12d40758006 0x1e62f789808007 0x234446f818d1195 0x634484407b8b06) (w 0x9603d8959004a 0x96012860f12f1 0x140c6857f1795 0x25cc02d803c80f7)) (q (w 0x5542bf818b01a2 0x34a411a82c50026 0x17ac59388110f62 0x1ec4a889130236) (w 0xe3c482405b83fa 0x242203dc94312c6 0x16c4a38981071e 0x33e202dc02500f6))) (q (q (w 0x16c4c6895b03c6 0xa3c4bf4025804a 0x1e740158bd280b7 0xbc031407b800a) (w 0x1a5c4c989d90196 0xfc440182530bba 0x2fd415480390736 0x1ffc4f98ac508aa)) (q (w 0x7f444988891032 0x142bf84090a9a 0xcc016804b0dfe 0x56a016c71d0306) (w 0x1f9c05082f700ba 0x1f7c3c6811f17c2 0x2fd415483b70e66 0x1eec4f98ac508aa)))) (q (q (q (w 0x224c44488190ffe 0x322c37f802f8812 0x1e742bf807b005a 0x2f3a016c00503fa) (w 0x2694002802d0afe 0x1f72016c02500b6 0x1f9c3d08791002e 0x1e742a588330b32)) (q (w 0x38f200bc00503fa 0xe74317825f1232 0x200c1f88c2b002e 0xaa401c870f0736) (w 0x2fa43a88a7f023e 0x27cc51181a708aa 0x20643ff87bb0f46 0x224c4448891005e))) (q (q (w 0x102401586ff0e8e 0xb44a3898112f6 0x16c0d6879d03fa 0x323a00bc005004a) (w 0x5c4ac8963000a 0x261c2bf8618802f 0x5c4c68979000a 0x7c033800a802f)) (q (w 0x74022400b8046 0x1d40058b5d001a 0x8c3ce801d80d2 0x1400b80290df6) (w 0xa400e401792fe 0x382a00ec6fb0046 0x382a00fc0050afe 0x7c4bf4025800a)))))) (q (q (q (q (q (w 0x25ec33b80568057 0x269400b801f000a 0x269a00bc97f0b02 0xb600b801f9746) (w 0xb44d28a3112c1 0x19ac4ca402f802e 0x1c40064033800a 0x253c03286f90006)) (q (w 0x237402f8023133a 0x2b0c4cb40038066 0x1fc1494039800a 0x1be41b48a8f00ce) (w 0xa401c899f02de 0xc46f895100be 0x10e41b14003805e 0x20e2017c0690286))) (q (q (w 0x187400d80c70b62 0x288c5b68c2b1bbe 0x222444889d313e6 0x17940fe86ff1116) (w 0xc4b08707002e 0x2672001c9a5005a 0xc0008995010a 0x81c4d54003800a)) (q (w 0xc00b8ba3000a 0x12e451880208037 0x2cfc07a80488043 0x288c5b6888913e6) (w 0x222c4e987071122 0x2512016c5e50dfe 0x39ec75c80370042 0xb400384511296)))) (q (q (q (w 0x2cfc4de8c2116da 0x22444e989f31446 0x28c437f888b1112 0x1438380170bca) (w 0x265c33d8a048043 0x258a010c021000a 0x8401bc95d0cf2 0x86002801b0006)) (q (w 0x18ea016c02d002d 0x15ac03086b10906 0x187427d822b0f12 0x1cc3ef80590442) (w 0x21b44248a231496 0xecc1dc87210f76 0x229445388a90b62 0x26f455f8c4b1156))) (q (q (w 0x7f450585e513ae 0x23442e40398e0e 0x179434d81950c36 0x2c3400780968093) (w 0x140c27f800d00b2 0x267c430814d0ed2 0x282c4eb8db70092 0x2d044a8802903fa)) (q (w 0x1c1c2f28997157a 0x267a024c0051226 0x19bc462800d1fba 0x1e3c03b8527001e) (w 0x164110861b0c3a 0x22a43dd88491446 0x197402488ab114e 0x244c3ef87e50f82))))) (q (q (q (q (w 0xff420784031d2e 0xa40fe8a0b0072 0x23e400a8b4112a2 0x1c1c2f28997157a) (w 0x298a007c0050972 0x3c6274015881a 0x7f40168997002a 0xdc00280170bca)) (q (w 0x1400d80030042 0x3c0298002801f 0xc25c80568007 0xc02885670b2a) (w 0x144ca4003802e 0x2654336899c801f 0x213c00ac001000a 0x15f4001c98b0006))) (q (q (w 0x6e2c58002802f 0xfc32e8cb9005d 0xa010c0290016 0x1400b8b8d0b0e) (w 0x1541768238805b 0x4540038d27178a 0x5bc1b283fd06d2 0xbe01480690df2)) (q (w 0x1e4336859312d1 0x3c00180171302 0x6440f44017805a 0x224c3ff81230812) (w 0x5c37f888913e6 0x19e4007402d801e 0x463408010806f 0x26740648e050399)))) (q (q (q (w 0x23dc01983c90022 0x27cc0108c2d1d72 0x1c034881913a6 0x253c449888b1112) (w 0xdc01686ff1222 0x3c00d88dd16ee 0x5c4d2801f0e0e 0x162400789a50076)) (q (w 0x40544cb40038006 0x2692003c0050c9e 0x156a003c0070cd6 0x3e023800d006a) (w 0x13c54781c90089 0xa4011800b11ba 0x9a008c00300d2 0x1bd403480290876))) (q (q (w 0x1bd4011800e802f 0x1ac11b8030801f 0xda41b2804314ea 0x2c01f800f0302) (w 0x1bd403480290046 0x2154012400b802e 0x38041278642801f 0xf4c01e85491be2)) (q (w 0x33bc0ac801310fa 0x224c3dd87ff03fa 0x13ac09188891396 0x337200bc4b90dfe) (w 0x388c1a686b30312 0x1cc400980e707a6 0x5c0f78ffb02b2 0x224c3dd87ff0246))))))))) (q (q (q (w 0x12e437f88891396 0x3c0158007129e 0x3e4d280051c16 0xc31a800b1345) (w 0x1c008802f000a 0x1b2005c00f089a 0x1a4547807f046e 0x3402182368023)) (q (w 0xa401180190012 0x4400e8b5700d2 0x35ac53a843d00d6 0x26b44cf816f1d6a) (w 0x3c01480690016 0x1e001844d000e 0x600089031345 0x1a004c84f000d))) (q (q (w 0x1514003c009002a 0x264d2800500de 0x22003c00712c1 0x4004400b8b1a) (w 0x2c4bb80050006 0x1c00480410006 0xe0028b910003 0x19540264007a056)) (q (w 0x4003800312e6 0x19f40004003800a 0x400a89a48003 0x6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h59 h64 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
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
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,Z798,Z1556,Z2420⟩,⟨⟨Z183,Z3830,Z183,Z183⟩,(R u52 Z1008 52),Z1712,Z2770⟩,⟨⟨(R u106 Z495 106),Z3964,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1220,(R u37 Z1969 37),(R u108 Z3097 108)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1431,(R u108 (R u106 Z2252 106) 108),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,Z820,Z1580,(R u108 Z2462 108)⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1066 85),Z1782,Z2850⟩,⟨⟨Z521,Z4024,Z521,Z521⟩,(R u121 Z1274 121),Z2009,Z3178⟩,⟨⟨Z718,Z4152,Z718,Z718⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,Z1600,Z2586⟩,⟨⟨Z396,Z3911,Z396,Z396⟩,(R u85 Z1109 85),(R u52 Z1837 52),(R u121 Z2935 121)⟩,⟨⟨Z555,Z4049,Z555,Z555⟩,Z1338,(R Z2062 u120 120),Z3210⟩,⟨Z757,Z1512,Z2359,Z3447⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,Z967,Z1640,(R Z2642 u116 116)⟩,⟨⟨(R u65 Z449 65),Z3939,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u108 Z609 108),(R (R Z4075 u56 56) u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1385,(R u108 (R u106 Z2156 106) 108),Z3261⟩,⟨Z782,Z1536,Z2385,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,Z1560,Z2426⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,Z1018,(R u106 Z1752 106),Z2796⟩,⟨⟨(R u106 Z501 106),Z3971,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1232 u120 120),(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨Z684,Z4134,Z684,Z684⟩,Z1435,(R u108 (R u106 Z2261 106) 108),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z829,Z1585,(R u108 Z2479 108)⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,(R u21 Z1078 21),Z1798,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z531,(R (R Z4030 u56 56) u120 120),Z531,Z531⟩,Z1288,Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z722,(R (R Z4164 u56 56) u120 120),Z722,Z722⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3415⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,Z1604,(R Z2591 u116 116)⟩,⟨⟨Z403,Z3918,Z403,Z403⟩,Z1129,(R u108 Z1853 108),(R u121 Z2939 121)⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z763,Z1516,(R u106 Z2366 106),Z3473⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,Z971,Z1645,Z2646⟩,⟨⟨Z462,Z3945,Z462,Z462⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z642 u5 5),Z4104,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1391,Z2188,Z3293⟩,⟨Z786,Z1540,Z2390,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1566,Z2430⟩,⟨⟨Z193,Z3863,Z193,Z193⟩,(R Z1038 u116 116),(R u106 Z1756 106),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u106 Z505 106),(R (R Z3977 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1239 57),(R u101 Z1987 101),(R u121 Z3132 121)⟩,⟨⟨Z698,Z4140,Z698,Z698⟩,Z1443,(R u108 (R u106 Z2265 106) 108),Z3327⟩⟩,⟨⟨⟨Z87,Z3666,Z87,Z87⟩,Z898,Z1589,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z344,Z3897,Z344,Z344⟩,(R u21 Z1083 21),Z1810,(R u57 Z2926 57)⟩,⟨⟨Z541,Z4034,Z541,Z541⟩,(R (R Z1314 u28 28) u58 58),(R Z2034 u56 56),Z3198⟩,⟨Z734,Z1496,Z2332,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z934 u81 81),Z1609,(R u52 Z2604 52)⟩,⟨⟨(R u1 Z411 1),Z3925,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1140 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121)⟩,⟨⟨Z566,Z4062,Z566,Z566⟩,(R Z1367 u59 59),(R u121 (R u106 Z2100 106) 121),Z3241⟩,⟨Z773,Z1520,Z2371,Z3495⟩⟩,⟨⟨⟨Z173,Z3789,Z173,Z173⟩,Z982,Z1650,(R u52 Z2655 52)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1193,(R u101 Z1939 101),(R u121 Z3036 121)⟩,⟨⟨Z648,(R (R Z4110 u56 56) u120 120),Z648,Z648⟩,Z1422,(R (R Z2195 u44 44) u59 59),Z3302⟩,⟨Z790,Z1544,Z2399,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,Z815,Z1572,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,(R u21 Z1046 21),Z1765,Z2823⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,(R u57 Z1251 57),(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3337⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,Z920,Z1596,Z2548⟩,⟨⟨Z372,Z3903,Z372,Z372⟩,(R u85 Z1105 85),Z1818,(R u121 Z2931 121)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,Z1326,Z2052,Z3206⟩,⟨Z752,Z1504,Z2345,Z3437⟩⟩,⟨⟨⟨Z149,Z3749,Z149,Z149⟩,Z945,(R (R Z1632 u28 28) u64 64),Z2632⟩,⟨⟨(R u65 Z440 65),Z3932,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2974 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4069,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1375,(R u108 (R u106 Z2144 106) 108),Z3252⟩,⟨Z777,Z1529,Z2375,Z3510⟩⟩,⟨⟨⟨Z178,Z3820,Z178,Z178⟩,Z989,Z1655,(R u52 Z2662 52)⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,Z1213,Z1958,(R u121 Z3040 121)⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1426,Z2214,(R Z3311 u120 120)⟩,⟨Z794,Z1548,Z2414,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R u1 Z9 1),(R u1 Z9 1)⟩,Z801,Z1557,Z2421⟩,⟨⟨Z184,Z3833,Z184,Z184⟩,(R Z1010 u28 28),(R (R Z1734 u33 33) u42 42),Z2771⟩,⟨⟨Z497,Z3965,Z497,Z497⟩,Z1222,(R u37 Z1970 37),(R Z3100 u116 116)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1432,(R u108 (R u106 Z2253 106) 108),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,Z1582,(R u108 Z2468 108)⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1785,Z2851⟩,⟨⟨Z522,Z4025,Z522,Z522⟩,(R u121 Z1277 121),Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z719,Z4153,Z719,Z719⟩,(R u85 Z1481 85),(R u101 Z2310 101),Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,Z1601,(R Z2588 u116 116)⟩,⟨⟨Z400,(R (R Z3914 u56 56) u120 120),Z400,Z400⟩,(R u85 Z1110 85),(R Z1840 u44 44),(R u121 Z2936 121)⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,Z1339,(R Z2063 u120 120),Z3211⟩,⟨Z759,Z1513,(R u106 Z2361 106),Z3452⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,Z968,Z1641,(R Z2643 u116 116)⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨⟨Z612,Z4076,Z612,Z612⟩,Z1388,(R u108 (R u106 Z2158 106) 108),Z3262⟩,⟨Z783,Z1537,Z2387,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,Z1561,Z2427⟩,⟨⟨Z189,Z3859,Z189,Z189⟩,Z1027,(R u106 Z1753 106),Z2797⟩,⟨⟨Z502,Z3972,Z502,Z502⟩,(R Z1233 u120 120),Z1983,(R u57 Z3112 57)⟩,⟨⟨Z690,(R (R Z4137 u56 56) u120 120),Z690,Z690⟩,Z1437,(R u108 (R u106 Z2262 106) 108),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1586,(R u108 Z2480 108)⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,(R u21 Z1079 21),Z1799,(R u57 Z2923 57)⟩,⟨⟨Z532,Z4031,Z532,Z532⟩,(R (R Z1310 u28 28) u58 58),Z2024,Z3186⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,(R u85 Z1488 85),(R u101 Z2322 101),Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,Z1605,Z2592⟩,⟨⟨Z404,Z3919,Z404,Z404⟩,(R u21 Z1130 21),(R u108 Z1859 108),(R u121 Z2940 121)⟩,⟨⟨Z562,Z4057,Z562,Z562⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2086 u33 33) u42 42),(R (R Z3234 u59 59) u64 64)⟩,⟨Z766,Z1517,(R u106 Z2367 106),Z3488⟩⟩,⟨⟨⟨Z161,Z3774,Z161,Z161⟩,Z972,Z1646,(R u52 Z2649 52)⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,Z1180,(R u101 Z1936 101),(R u121 Z3026 121)⟩,⟨⟨(R Z644 u5 5),Z4105,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1392,(R (R Z2191 u44 44) u59 59),Z3294⟩,⟨Z787,Z1541,Z2392,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,Z812,Z1569,Z2434⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,(R Z1039 u116 116),Z1757,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,(R u57 Z1242 57),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨Z700,Z4141,Z700,Z700⟩,Z1444,(R u108 Z2266 108),Z3328⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,Z901,Z1591,(R u121 Z2516 121)⟩,⟨⟨Z346,Z3900,Z346,Z346⟩,(R u21 Z1085 21),Z1811,(R u57 Z2928 57)⟩,⟨⟨Z543,Z4035,Z543,Z543⟩,Z1319,Z2044,Z3199⟩,⟨Z747,Z1500,Z2333,Z3433⟩⟩,⟨⟨⟨Z139,Z3742,Z139,Z139⟩,Z936,(R (R Z1628 u28 28) u64 64),Z2610⟩,⟨⟨Z429,Z3928,Z429,Z429⟩,(R u21 Z1142 21),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,Z1369,(R u121 Z2102 121),Z3245⟩,⟨Z774,Z1521,(R u106 Z2372 106),Z3500⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,(R Z983 u81 81),Z1652,(R u52 Z2656 52)⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,Z1196,(R u101 Z1940 101),(R u121 Z3037 121)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1423,(R u108 Z2201 108),Z3303⟩,⟨Z791,Z1545,Z2401,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,Z817,Z1574,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1770,Z2824⟩,⟨⟨Z518,Z4018,Z518,Z518⟩,(R u121 Z1265 121),(R u101 Z1998 101),(R Z3155 u117 117)⟩,⟨⟨Z705,Z4147,Z705,Z705⟩,(R u21 Z1452 21),(R u37 Z2291 37),Z3339⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,Z921,Z1597,(R Z2566 u58 58)⟩,⟨⟨Z375,Z3906,Z375,Z375⟩,(R u85 Z1106 85),(R u52 Z1824 52),(R u121 Z2932 121)⟩,⟨⟨Z550,Z4043,Z550,Z550⟩,Z1335,Z2055,Z3207⟩,⟨Z753,Z1506,Z2349,Z3439⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,Z954,Z1634,Z2636⟩,⟨⟨(R u65 Z441 65),Z3933,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1158 85),Z1905,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4070,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1378,(R u108 (R u106 Z2145 106) 108),Z3258⟩,⟨Z778,Z1530,Z2379,Z3517⟩⟩,⟨⟨⟨Z179,Z3821,Z179,Z179⟩,Z992,Z1656,(R u52 Z2663 52)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,Z1214,(R u37 Z1959 37),(R u121 Z3041 121)⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,Z1427,Z2222,(R Z3312 u120 120)⟩,⟨Z795,Z1550,Z2416,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3608,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z804,Z1558,Z2424⟩,⟨⟨Z185,Z3835,Z185,Z185⟩,Z1016,(R u106 Z1749 106),Z2773⟩,⟨⟨(R u106 Z498 106),Z3966,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1225,(R u37 Z1971 37),Z3105⟩,⟨⟨Z674,Z4132,Z674,Z674⟩,Z1433,(R u108 Z2254 108),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,Z825,Z1583,(R u108 Z2473 108)⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,Z1076,(R Z1788 u33 33),Z2852⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,(R u121 Z1280 121),Z2016,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z720,(R (R Z4162 u56 56) u120 120),Z720,Z720⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3408⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1602,(R Z2589 u116 116)⟩,⟨⟨Z401,Z3915,Z401,Z401⟩,(R u85 Z1111 85),(R u108 Z1846 108),(R u121 Z2937 121)⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,Z1340,Z2064,Z3227⟩,⟨Z761,Z1514,(R u106 Z2362 106),Z3456⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,Z969,Z1642,(R Z2644 u116 116)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u85 Z1169 85),(R u37 Z1913 37),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1389,(R u106 Z2168 106),Z3263⟩,⟨Z784,Z1538,Z2388,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3612,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z808,Z1562,Z2428⟩,⟨⟨Z191,Z3860,Z191,Z191⟩,Z1036,Z1754,Z2798⟩,⟨⟨(R u106 Z503 106),Z3973,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1234 u120 120),(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨⟨Z694,Z4138,Z694,Z694⟩,Z1438,(R u108 (R u106 Z2263 106) 108),Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1587,Z2485⟩,⟨⟨Z336,Z3895,Z336,Z336⟩,(R u21 Z1080 21),Z1801,(R u57 Z2924 57)⟩,⟨⟨Z533,Z4032,Z533,Z533⟩,(R (R Z1311 u28 28) u58 58),Z2026,Z3187⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,(R u85 Z1490 85),Z2325,Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),Z1606,(R Z2593 u116 116)⟩,⟨⟨Z405,Z3922,Z405,Z405⟩,(R u21 Z1131 21),(R Z1867 u116 116),(R u121 Z2941 121)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,(R (R Z1365 u28 28) u59 59),(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z771,Z1518,(R u106 Z2368 106),Z3489⟩⟩,⟨⟨⟨Z164,Z3776,Z164,Z164⟩,Z979,Z1647,(R u52 Z2650 52)⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,Z1182,(R u101 Z1937 101),(R u121 Z3027 121)⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,Z1393,(R (R Z2193 u44 44) u59 59),Z3297⟩,⟨Z788,Z1542,Z2394,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,Z813,Z1570,Z2435⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,(R Z1040 u116 116),(R u106 Z1758 106),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,(R u57 Z1245 57),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨Z701,(R (R Z4144 u56 56) u120 120),Z701,Z701⟩,Z1446,(R u108 Z2274 108),Z3331⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R u1 Z89 1),(R u1 Z89 1)⟩,Z903,Z1592,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R Z1813 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z544,Z4038,Z544,Z544⟩,Z1322,Z2046,Z3204⟩,⟨Z749,Z1501,Z2343,Z3434⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,Z941,(R (R Z1629 u28 28) u64 64),Z2613⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),(R u101 Z1891 101),(R u121 Z2945 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4064,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1372,(R u121 Z2106 121),Z3246⟩,⟨Z775,Z1525,(R u106 Z2373 106),Z3501⟩⟩,⟨⟨⟨Z175,Z3813,Z175,Z175⟩,(R Z985 u81 81),Z1653,(R u52 Z2657 52)⟩,⟨⟨(R Z481 u42 42),Z3954,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1199,(R u101 Z1941 101),(R u121 Z3038 121)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1424,(R u108 Z2203 108),Z3306⟩,⟨Z792,Z1546,Z2411,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,Z818,Z1577,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,(R u85 Z1060 85),Z1773,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z519,Z4019,Z519,Z519⟩,(R u121 Z1268 121),(R u101 Z1999 101),Z3158⟩,⟨⟨Z706,(R (R Z4150 u56 56) u120 120),Z706,Z706⟩,(R u21 Z1456 21),(R u37 Z2296 37),Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,Z1598,Z2573⟩,⟨⟨Z391,Z3908,Z391,Z391⟩,(R u85 Z1107 85),Z1825,(R u121 Z2933 121)⟩,⟨⟨Z551,(R (R Z4046 u56 56) u120 120),Z551,Z551⟩,Z1336,(R Z2058 u120 120),Z3208⟩,⟨Z755,Z1507,(R Z2351 u42 42),Z3443⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z956,Z1635,Z2639⟩,⟨⟨(R u65 Z443 65),(R (R Z3936 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R u121 Z2976 121)⟩,⟨⟨(R u108 Z598 108),Z4071,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1381,(R u106 Z2152 106),Z3259⟩,⟨Z780,Z1532,Z2382,Z3519⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,Z995,Z1657,(R u52 Z2667 52)⟩,⟨⟨Z491,Z3960,Z491,Z491⟩,Z1216,(R u37 Z1960 37),Z3052⟩,⟨⟨(R Z668 u69 69),Z4126,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1428,(R u108 (R u106 Z2250 106) 108),(R Z3314 u120 120)⟩,⟨Z796,Z1553,Z2417,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,Z805,Z1559,Z2425⟩,⟨⟨Z186,Z3854,Z186,Z186⟩,Z1017,Z1750,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z499,Z3969,Z499,Z499⟩,(R Z1230 u120 120),(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,Z1434,(R u108 (R u106 Z2260 106) 108),Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,Z826,Z1584,(R u108 Z2478 108)⟩,⟨⟨Z332,Z3883,Z332,Z332⟩,(R u21 Z1077 21),Z1797,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z530,Z4027,Z530,Z530⟩,(R Z1282 u81 81),Z2020,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z721,(R (R Z4163 u56 56) u120 120),Z721,Z721⟩,(R u85 Z1484 85),(R u101 Z2313 101),Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1603,(R Z2590 u116 116)⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,(R u85 Z1112 85),Z1848,(R u121 Z2938 121)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,Z1341,(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨Z762,Z1515,Z2365,Z3465⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,Z970,Z1643,(R Z2645 u116 116)⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u121 Z2981 121)⟩,⟨⟨(R Z639 u5 5),Z4078,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1390,Z2170,Z3291⟩,⟨Z785,Z1539,Z2389,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,Z809,Z1563,Z2429⟩,⟨⟨Z192,Z3861,Z192,Z192⟩,(R Z1037 u116 116),(R u106 Z1755 106),Z2799⟩,⟨⟨(R u106 Z504 106),Z3974,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1235,(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨⟨Z697,Z4139,Z697,Z697⟩,Z1441,(R u108 (R u106 Z2264 106) 108),Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1588,(R u57 Z2490 57)⟩,⟨⟨Z343,Z3896,Z343,Z343⟩,(R u21 Z1081 21),Z1808,(R u57 Z2925 57)⟩,⟨⟨Z539,Z4033,Z539,Z539⟩,(R (R Z1312 u28 28) u58 58),Z2029,Z3193⟩,⟨⟨Z727,Z4167,Z727,Z727⟩,(R u85 Z1493 85),Z2329,Z3424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),Z1608,Z2594⟩,⟨⟨(R u1 Z408 1),Z3924,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨⟨Z565,(R (R Z4061 u56 56) u120 120),Z565,Z565⟩,(R (R Z1366 u28 28) u59 59),(R u121 (R u106 Z2096 106) 121),Z3239⟩,⟨Z772,Z1519,Z2370,Z3491⟩⟩,⟨⟨⟨Z172,Z3784,Z172,Z172⟩,Z980,Z1648,(R u52 Z2651 52)⟩,⟨⟨Z471,Z3951,Z471,Z471⟩,Z1187,(R u101 Z1938 101),(R u121 Z3029 121)⟩,⟨⟨Z647,Z4107,Z647,Z647⟩,Z1421,(R (R Z2194 u44 44) u59 59),Z3300⟩,⟨Z789,Z1543,Z2395,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,Z814,Z1571,Z2439⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,(R Z1041 u116 116),(R Z1761 u97 97),Z2806⟩,⟨⟨Z515,Z3980,Z515,Z515⟩,(R u57 Z1248 57),(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,Z1447,(R u37 Z2278 37),Z3333⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z906 u17 17),Z1595,Z2541⟩,⟨⟨(R Z352 u69 69),Z3902,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1104 85),(R Z1815 u97 97),(R u121 Z2930 121)⟩,⟨⟨Z546,Z4040,Z546,Z546⟩,Z1325,Z2050,Z3205⟩,⟨Z751,Z1503,Z2344,Z3436⟩⟩,⟨⟨⟨Z146,Z3747,Z146,Z146⟩,Z944,(R (R Z1631 u28 28) u64 64),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u101 Z1895 101),(R u121 Z2973 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4067,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1373,(R u121 Z2109 121),Z3247⟩,⟨Z776,Z1527,(R u106 Z2374 106),Z3505⟩⟩,⟨⟨⟨Z177,Z3817,Z177,Z177⟩,(R Z988 u81 81),Z1654,(R u52 Z2661 52)⟩,⟨⟨(R Z484 u42 42),(R (R Z3957 u56 56) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1205 u56 56),Z1957,(R u121 Z3039 121)⟩,⟨⟨Z656,Z4113,Z656,Z656⟩,Z1425,(R u108 Z2205 108),Z3309⟩,⟨Z793,Z1547,Z2412,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,Z819,Z1579,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),Z1774,Z2849⟩,⟨⟨Z520,Z4022,Z520,Z520⟩,(R u121 Z1271 121),(R u101 Z2000 101),Z3166⟩,⟨⟨Z707,Z4151,Z707,Z707⟩,(R u21 Z1467 21),Z2299,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1599,Z2574⟩,⟨⟨Z395,Z3909,Z395,Z395⟩,(R u85 Z1108 85),(R u52 Z1828 52),(R u121 Z2934 121)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,Z1337,(R Z2060 u120 120),Z3209⟩,⟨Z756,Z1511,(R Z2354 u42 42),Z3446⟩⟩,⟨⟨⟨Z154,Z3759,Z154,Z154⟩,(R Z959 u17 17),Z1637,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z447 65),Z3937,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u121 Z2977 121)⟩,⟨⟨(R u108 Z600 108),Z4072,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1384,(R u108 (R u106 Z2154 106) 108),Z3260⟩,⟨Z781,Z1533,Z2383,Z3521⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,Z1001,Z1658,Z2753⟩,⟨⟨(R u106 Z492 106),Z3963,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1219,(R u37 Z1961 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),(R (R Z4129 u56 56) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1429,(R u108 (R u106 Z2251 106) 108),(R Z3315 u120 120)⟩,⟨Z797,Z1554,Z2418,Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
