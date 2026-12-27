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
private def s1885733 : Store4 := (node (node (node (node (node (lf 57349) (lf 16980353181) (lf 123155906297886) (lf 57349)) (node (lf 55528894341157) (lf 16040960177) (lf 55528894341157) (lf 55528894341157)) (node (lf 9150418326558640242840) (lf 141304359002305) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 13490512069) (lf 3490121) (lf 13490512069) (lf 13490512069))) (node (node (lf 1187857) (lf 123710025097375) (lf 98967321215016) (lf 1187857)) (node (lf 7315234853) (lf 16712114357) (lf 7315234853) (lf 7315234853)) (node (lf 106115557138589) (lf 3252619) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040714439) (lf 3408225) (lf 16040714439) (lf 16040714439))) (node (node (lf 47832446984211) (lf 134156258156740) (lf 139650057355316) (lf 47832446984211)) (node (lf 1387141674136125476) (lf 3080313) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 96111964126363120197550110) (lf 3522841) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810629) (lf 3539321) (lf 1810629) (lf 1810629))) (node (node (lf 53328528793625) (lf 8120999977) (lf 136352864600136) (lf 53328528793625)) (node (lf 135252682399894) (lf 9445872513900345131196) (lf 135252682399894) (lf 135252682399894)) (node (lf 13758963909) (lf 3506487) (lf 13758963909) (lf 13758963909)) (node (lf 2039961) (lf 125354526933016) (lf 2039961) (lf 2039961)))) (node (node (node (lf 2617319431) (lf 69825498701915) (lf 1376296) (lf 2617319431)) (node (lf 30239321546759) (lf 140753461969072) (lf 30239321546759) (lf 30239321546759)) (node (lf 68723839311931) (lf 141304358772929) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794255) (lf 3260747) (lf 1794255) (lf 1794255))) (node (node (lf 15944596496389) (lf 53332690051153) (lf 117659019165736) (lf 15944596496389)) (node (lf 4228243495) (lf 2007269) (lf 4228243495) (lf 4228243495)) (node (lf 138551351550108) (lf 3350935) (lf 138551351550108) (lf 138551351550108)) (node (lf 53331750395977) (lf 3309933) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 118209782210711) (lf 135255904018630) (lf 125356540198966) (lf 118209782210711)) (node (lf 103366442524820) (lf 8389615675) (lf 103366442524820) (lf 103366442524820)) (node (lf 140200686117023) (lf 3211559) (lf 140200686117023) (lf 140200686117023)) (node (lf 1540282755446358038) (lf 3416479) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 53328528744465) (lf 1639370194458083372) (lf 125359358771296) (lf 53328528744465)) (node (lf 106115288719529) (lf 2089087) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630279) (lf 3277119) (lf 1630279) (lf 1630279)) (node (lf 6241869907) (lf 1277980) (lf 6241869907) (lf 6241869907)))) (node (node (node (lf 1122313) (lf 69825498701903) (lf 1638472) (lf 1122313)) (node (lf 22542605918217) (lf 679987) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723839311925) (lf 17249050817) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241755205) (lf 3293521) (lf 6241755205) (lf 6241755205))) (node (node (lf 10537345173) (lf 1585320401323032608) (lf 139649252048936) (lf 10537345173)) (node (lf 35737416622121) (lf 16712130791) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356211759) (lf 3547567) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101206735) (lf 3309935) (lf 15101206735) (lf 15101206735))) (node (node (lf 1261025489527685140) (lf 135255904018630) (lf 109964048269376) (lf 1261025489527685140)) (node (lf 134153036538004) (lf 16980599003) (lf 134153036538004) (lf 134153036538004)) (node (lf 1441187619047702560) (lf 3195179) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1761481) (lf 3441023) (lf 1761481) (lf 1761481))) (node (node (lf 123705863954589) (lf 1957999) (lf 136354877866086) (lf 123705863954589)) (node (lf 106115288703145) (lf 1720444884026638398) (lf 106115288703145) (lf 106115288703145)) (node (lf 12027736546106405347334) (lf 3506497) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68725987057741) (lf 109961632350236) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 40134926082057) (lf 52232909938719) (lf 1884262) (lf 40134926082057)) (node (lf 163831125229612) (lf 2056403) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723570810925) (lf 3162371) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449747535) (lf 3277149) (lf 7449747535) (lf 7449747535))) (node (node (lf 47830433718291) (lf 134156258156740) (lf 123157382692916) (lf 47830433718291)) (node (lf 3691421747) (lf 16577781975) (lf 3691421747) (lf 3691421747)) (node (lf 69823350956063) (lf 3375385) (lf 69823350956063) (lf 69823350956063)) (node (lf 6107619411) (lf 3408249) (lf 6107619411) (lf 6107619411))) (node (node (lf 1302559) (lf 8121016393) (lf 139650862661696) (lf 1302559)) (node (lf 1396146124410372118) (lf 1711436586065690684) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9445602264933595545760) (lf 3391797) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2040033) (lf 92369177608216) (lf 2040033) (lf 2040033))) (node (node (lf 123708011454621) (lf 17114718415) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614280873) (lf 9445881521099197104318) (lf 136901614280873) (lf 136901614280873)) (node (lf 1646665) (lf 3260743) (lf 1646665) (lf 1646665)) (node (lf 123709890977949) (lf 1294366) (lf 123709890977949) (lf 123709890977949))))) (node (node (node (node (lf 155655) (lf 139103053652125) (lf 125354929586206) (lf 155655)) (node (lf 55528894275589) (lf 17248919729) (lf 55528894275589) (lf 55528894275589)) (node (lf 4228358203) (lf 17249067257) (lf 4228358203) (lf 4228358203)) (node (lf 181425459019852) (lf 3162443) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1220629) (lf 140202833862815) (lf 100066832859176) (lf 1220629)) (node (lf 7315365933) (lf 16980549861) (lf 7315365933) (lf 7315365933)) (node (lf 139101174472885) (lf 3260675) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040845519) (lf 3490145) (lf 16040845519) (lf 16040845519))) (node (node (lf 47832447049751) (lf 1892455) (lf 105565330604086) (lf 47832447049751)) (node (lf 1387141674136125460) (lf 1153058410315284664) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 96114251527134608856825886) (lf 3293473) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1098999269451923604) (lf 3187075) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 35736342732825) (lf 6778593321) (lf 139651399532616) (lf 35736342732825)) (node (lf 106115288719541) (lf 9445872513900345000124) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369576645) (lf 3522871) (lf 15369576645) (lf 15369576645)) (node (lf 16711950537) (lf 126454038577176) (lf 16711950537) (lf 16711950537)))) (node (node (node (lf 4764803079) (lf 53332690001999) (lf 1474612) (lf 4764803079)) (node (lf 56628540137479) (lf 140753327751344) (lf 56628540137479) (lf 56628540137479)) (node (lf 68723570860085) (lf 17249050873) (lf 68723570860085) (lf 68723570860085)) (node (lf 14631420108) (lf 3293515) (lf 14631420108) (lf 14631420108))) (node (node (lf 29139004497941) (lf 1585320401457348688) (lf 125355600674856) (lf 29139004497941)) (node (lf 7449468967) (lf 16443547829) (lf 7449468967) (lf 7449468967)) (node (lf 1564735) (lf 3416479) (lf 1564735) (lf 1564735)) (node (lf 53331750395921) (lf 3211631) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 117658348617879) (lf 16510730471) (lf 126456051843126) (lf 117658348617879)) (node (lf 134153036562613) (lf 8523833435) (lf 134153036562613) (lf 134153036562613)) (node (lf 105565935550622) (lf 3227943) (lf 105565935550622) (lf 105565935550622)) (node (lf 1540278906820018198) (lf 3441021) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 53330676293657) (lf 16980484325) (lf 126459138850916) (lf 53330676293657)) (node (lf 136902151184567) (lf 1720444884832075870) (lf 136902151184567) (lf 136902151184567)) (node (lf 47833655336967) (lf 3375425) (lf 47833655336967) (lf 47833655336967)) (node (lf 1810525) (lf 92369446043676) (lf 1810525) (lf 1810525)))) (node (node (node (lf 13745036271621) (lf 53332689936415) (lf 1753174) (lf 13745036271621)) (node (lf 12349472937) (lf 2023669) (lf 12349472937) (lf 12349472937)) (node (lf 35738221912093) (lf 141304224555201) (lf 35738221912093) (lf 35738221912093)) (node (lf 14027432133) (lf 3359063) (lf 14027432133) (lf 14027432133))) (node (node (lf 12147957909) (lf 9445746397716005126304) (lf 100067638165556) (lf 12147957909)) (node (lf 35737416605737) (lf 16712130743) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738356211743) (lf 3383707) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101206729) (lf 3482023) (lf 15101206729) (lf 15101206729))) (node (node (lf 1261021641035644936) (lf 8121016421) (lf 123158187999296) (lf 1261021641035644936)) (node (lf 1499191) (lf 17114816731) (lf 1499191) (lf 1499191)) (node (lf 1441187619047604256) (lf 3244331) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040023) (lf 3539327) (lf 2040023) (lf 2040023))) (node (node (lf 106113677910161) (lf 1648378493358686254) (lf 139653412798566) (lf 106113677910161)) (node (lf 106115288703129) (lf 9445881521099734106334) (lf 106115288703129) (lf 106115288703129)) (node (lf 127007486189767) (lf 3522881) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332555702301) (lf 123155772080156) (lf 53332555702301) (lf 53332555702301)))) (node (node (node (lf 79791760605864921497911300) (lf 69825364418591) (lf 2031736) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 137455464251602) (lf 3288703013) (lf 3288703013)) (node (lf 68723570810909) (lf 3187075) (lf 68723570810909) (lf 68723570810909)) (node (lf 6375989319) (lf 3342685) (lf 6375989319) (lf 6375989319))) (node (node (lf 47830836387863) (lf 16376496357) (lf 125356405981236) (lf 47830836387863)) (node (lf 3959857203) (lf 16577781943) (lf 3959857203) (lf 3959857203)) (node (lf 69823216705591) (lf 3408153) (lf 69823216705591) (lf 69823216705591)) (node (lf 5839151123) (lf 3424633) (lf 5839151123) (lf 5839151123))) (node (node (lf 1318945) (lf 8121016361) (lf 117661166649416) (lf 1318945)) (node (lf 135252682408119) (lf 1711436586065559612) (lf 135252682408119) (lf 135252682408119)) (node (lf 9445602264933595480224) (lf 3522869) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843353) (lf 100065759117336) (lf 1843353) (lf 1843353))) (node (node (lf 29140078370853) (lf 139654017630414) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 9445881518900173848766) (lf 106115288604825) (lf 106115288604825)) (node (lf 5436416071) (lf 3293511) (lf 5436416071) (lf 5436416071)) (node (lf 16980353243) (lf 92369580261406) (lf 16980353243) (lf 16980353243))))) (node (node (node (node (lf 141838207991812) (lf 1826911) (lf 126454441230366) (lf 141838207991812)) (node (lf 10773348923201055662084) (lf 15906513073) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1548349) (lf 17249067233) (lf 1548349) (lf 1548349)) (node (lf 1695949) (lf 3195211) (lf 1695949) (lf 1695949))) (node (node (lf 15944596496403) (lf 140202699514015) (lf 105564391079976) (lf 15944596496403)) (node (lf 4228259887) (lf 2072821) (lf 4228259887) (lf 4228259887)) (node (lf 139101174472861) (lf 3293443) (lf 139101174472861) (lf 139101174472861)) (node (lf 1712209) (lf 3514795) (lf 1712209) (lf 1712209))) (node (node (lf 47832446984199) (lf 7449927751) (lf 109963377180726) (lf 47832446984199)) (node (lf 1387137825643986964) (lf 2056315) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 106115691372703) (lf 3178789) (lf 106115691372703) (lf 106115691372703)) (node (lf 1761367) (lf 3219847) (lf 1761367) (lf 1761367))) (node (node (lf 53328528777241) (lf 8120770601) (lf 125358687682646) (lf 53328528777241)) (node (lf 101717107974313) (lf 9445872513899808129212) (lf 101717107974313) (lf 101717107974313)) (node (lf 15369609413) (lf 3178813) (lf 15369609413) (lf 15369609413)) (node (lf 15101141145) (lf 139648178307096) (lf 15101141145) (lf 15101141145)))) (node (node (node (lf 4764917767) (lf 69825498701911) (lf 1490998) (lf 4764917767)) (node (lf 10847144907794660253702) (lf 1007699) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738221977645) (lf 141304224751809) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241787981) (lf 3342667) (lf 6241787981) (lf 6241787981))) (node (node (lf 29138736029701) (lf 1585320401457348640) (lf 126455112319016) (lf 29138736029701)) (node (lf 7449600047) (lf 2007221) (lf 7449600047) (lf 7449600047)) (node (lf 35738356244535) (lf 3449251) (lf 35738356244535) (lf 35738356244535)) (node (lf 12396576851988690042896) (lf 3244399) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 1253401) (lf 15973802182) (lf 136351656640566) (lf 1253401)) (node (lf 1098981675520925844) (lf 8523833403) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1581121) (lf 3309863) (lf 1581121) (lf 1581121)) (node (lf 1540282755446259734) (lf 3359103) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 87046201075363972919820304) (lf 16980484301) (lf 136354743648356) (lf 87046201075363972919820304)) (node (lf 101717107875993) (lf 1720444884832075838) (lf 101717107875993) (lf 101717107875993)) (node (lf 56630687948871) (lf 3408193) (lf 56630687948871) (lf 56630687948871)) (node (lf 68725987057755) (lf 98966515908636) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 22541666164741) (lf 69825498701855) (lf 1835104) (lf 22541666164741)) (node (lf 11812544648) (lf 2056437) (lf 11812544648) (lf 11812544648)) (node (lf 68723839311901) (lf 17249018081) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906480325) (lf 3424599) (lf 15906480325) (lf 15906480325))) (node (node (lf 12147990677) (lf 1876069) (lf 105565196386356) (lf 12147990677)) (node (lf 12953460905) (lf 17114783975) (lf 12953460905) (lf 12953460905)) (node (lf 69823350956087) (lf 3211529) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101206673) (lf 3252619) (lf 15101206673) (lf 15101206673))) (node (node (lf 1261025489527685128) (lf 6913040457) (lf 125357211287616) (lf 1261025489527685128)) (node (lf 1396149973036711974) (lf 2072701) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1441187618913386528) (lf 3260715) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1761433) (lf 1179664) (lf 1761433) (lf 1761433))) (node (node (lf 123708011454623) (lf 17114718439) (lf 139654620758136) (lf 123708011454623)) (node (lf 136902151184565) (lf 9445881521099734106302) (lf 136902151184565) (lf 136902151184565)) (node (lf 127008023060679) (lf 3547567) (lf 127008023060679) (lf 127008023060679)) (node (lf 68725987057693) (lf 125354795368476) (lf 68725987057693) (lf 68725987057693)))) (node (node (node (lf 110512261243017) (lf 140202833862875) (lf 2064508) (lf 110512261243017)) (node (lf 7315267629) (lf 16980582645) (lf 7315267629) (lf 7315267629)) (node (lf 68723570745373) (lf 3195139) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449731143) (lf 3318163) (lf 7449731143) (lf 7449731143))) (node (node (lf 47830433718279) (lf 15839568068) (lf 126455917625396) (lf 47830433718279)) (node (lf 3691405331) (lf 16577650871) (lf 3691405331) (lf 3691405331)) (node (lf 69823216672815) (lf 3473689) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794259) (lf 3449251) (lf 1794259) (lf 1794259))) (node (node (lf 53328528793629) (lf 6912811049) (lf 125357748158536) (lf 53328528793629)) (node (lf 1107989974287310998) (lf 1711436585126035516) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9445602264933327044768) (lf 3359031) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2040009) (lf 105563317338136) (lf 2040009) (lf 2040009))) (node (node (lf 29139809902597) (lf 17248936173) (lf 29139809902597) (lf 29139809902597)) (node (lf 136902151184553) (lf 141304359002361) (lf 136902151184553) (lf 136902151184553)) (node (lf 44535120453641) (lf 3342663) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980386013) (lf 98966650126366) (lf 16980386013) (lf 16980386013))))) (node (node (node (node (lf 1409359877) (lf 53332690034775) (lf 136350046027806) (lf 1409359877)) (node (lf 30239724216359) (lf 140753462198480) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026781) (lf 17249067201) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794253) (lf 3244363) (lf 1794253) (lf 1794253))) (node (node (lf 29138736029715) (lf 1843297) (lf 109962437656616) (lf 29138736029715)) (node (lf 7449485359) (lf 16980549813) (lf 7449485359) (lf 7449485359)) (node (lf 139100905971869) (lf 3326211) (lf 139100905971869) (lf 139100905971869)) (node (lf 53331750412361) (lf 3539297) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 100615985504407) (lf 61029808136231) (lf 123157516910646) (lf 100615985504407)) (node (lf 1387141674136010772) (lf 8523849851) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 140200686117047) (lf 3227941) (lf 140200686117047) (lf 140200686117047)) (node (lf 1540282755446358086) (lf 3391869) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 53330676293661) (lf 1941613) (lf 136353804124246) (lf 53330676293661)) (node (lf 136901614297269) (lf 9445872510601273245884) (lf 136901614297269) (lf 136901614297269)) (node (lf 125358017413317) (lf 3211583) (lf 125358017413317) (lf 125358017413317)) (node (lf 1117015867253129368) (lf 86871887822876) (lf 1117015867253129368) (lf 1117015867253129368)))) (node (node (node (lf 4765048839) (lf 53332690001951) (lf 1572928) (lf 4765048839)) (node (lf 1384489) (lf 1007667) (lf 1384489) (lf 1384489)) (node (lf 35738221977629) (lf 17249050849) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315529805) (lf 3178833) (lf 7315529805) (lf 7315529805))) (node (node (lf 10182836931262867980292) (lf 1585320401457250336) (lf 136350717116456) (lf 10182836931262867980292)) (node (lf 1450033) (lf 17114800375) (lf 1450033) (lf 1450033)) (node (lf 69823350956091) (lf 3514795) (lf 69823350956091) (lf 69823350956091)) (node (lf 14027448521) (lf 3285391) (lf 14027448521) (lf 14027448521))) (node (node (lf 13745439023113) (lf 16510673094) (lf 139650191573046) (lf 13745439023113)) (node (lf 134152768102548) (lf 17114833147) (lf 134152768102548) (lf 134152768102548)) (node (lf 1441187619047702576) (lf 3162411) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843415) (lf 3383707) (lf 1843415) (lf 1843415))) (node (node (lf 106113677910173) (lf 138554371768524) (lf 139653278580836) (lf 106113677910173)) (node (lf 136901614297257) (lf 1720444884831944766) (lf 136901614297257) (lf 136901614297257)) (node (lf 56630687883271) (lf 3440961) (lf 56630687883271) (lf 56630687883271)) (node (lf 53332555816989) (lf 100066027552796) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 22541666230281) (lf 69825364451415) (lf 1867876) (lf 22541666230281)) (node (lf 12349415560) (lf 2056439) (lf 12349415560) (lf 12349415560)) (node (lf 33538661785629) (lf 17248821441) (lf 33538661785629) (lf 33538661785629)) (node (lf 5436465223) (lf 3490135) (lf 5436465223) (lf 5436465223))) (node (node (lf 1237015) (lf 7315693605) (lf 109963242962996) (lf 1237015)) (node (lf 12953460881) (lf 17114783927) (lf 12953460881) (lf 12953460881)) (node (lf 69823350956079) (lf 3277077) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728595) (lf 3375481) (lf 1728595) (lf 1728595))) (node (node (lf 1261025489527668744) (lf 6913040425) (lf 136352327729216) (lf 1261025489527668744)) (node (lf 1396149973036711958) (lf 1711436586065690716) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 7121298999747529801888) (lf 3309867) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843401) (lf 1245208) (lf 1843401) (lf 1843401))) (node (node (lf 123705863938193) (lf 16040911055) (lf 123705863938193) (lf 123705863938193)) (node (lf 101716973658265) (lf 9445881521099733975230) (lf 101716973658265) (lf 101716973658265)) (node (lf 117661570236615) (lf 3227975) (lf 117661570236615) (lf 117661570236615)) (node (lf 12839492372788972978204) (lf 136349911810076) (lf 12839492372788972978204) (lf 12839492372788972978204)))) (node (node (node (lf 109961364504713) (lf 123710025195679) (lf 2080894) (lf 109961364504713)) (node (lf 4094009381) (lf 16712114405) (lf 4094009381) (lf 4094009381)) (node (lf 95507501207548606221221916) (lf 3227907) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 14027448519) (lf 3375457) (lf 14027448519) (lf 14027448519))) (node (node (lf 47832447000599) (lf 16376438980) (lf 136351522422836) (lf 47832447000599)) (node (lf 1482805) (lf 2039929) (lf 1482805) (lf 1482805)) (node (lf 69823216672799) (lf 3490073) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728709) (lf 3506553) (lf 1728709) (lf 1728709))) (node (node (lf 35736342749209) (lf 8121000009) (lf 126457259802696) (lf 35736342749209)) (node (lf 135252279746710) (lf 9445872513900345131228) (lf 135252279746710) (lf 135252279746710)) (node (lf 1613893) (lf 3424567) (lf 1613893) (lf 1613893)) (node (lf 1646745) (lf 109961363914776) (lf 1646745) (lf 1646745))) (node (node (lf 55528894308389) (lf 16040960209) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084382990303170461848) (lf 17249067261) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12101424440460528091144) (lf 3457353) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16980353229) (lf 109961766567966) (lf 16980353229) (lf 16980353229))))))
set_option maxRecDepth 65536 in
private def p1885733 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc23bc2c705dd 0x11ee14682ee88f3 0xce419983930399 0xb9c14a82e48667) (w 0xb9610781cc852b 0xd72173c3cf0725 0xf241e3435d879e 0xb5c1d0c3a108fb)) (q (w 0x21c06a447f845a 0xd4c0428099027a 0xc7c18d8321068a 0xce2043c0050632) (w 0x35a18cc1c905ce 0xd8418dc2ef051e 0xe5c196832f07a2 0xa440e4432d872a))) (q (q (w 0xd8605c80d6868b 0xb3c16f43958086 0xf3c1e64397854a 0x120e01580c28903) (w 0xb92242c291021e 0x3cc21242e58076 0x774228448781ee 0xf3c1db448988ae)) (q (w 0xb8a245c2c1079a 0xdb2246c2cf0602 0xf141c2436d8792 0x123e1e7839e870b) (w 0x77c2284491879a 0xe4e24783928927 0xbaa247c3a50745 0x3c41ee4495851a)))) (q (q (q (w 0xdaa243c48707b2 0xcc1f643cf879e 0x125e05c80c487db 0xb8a24cc26b0529) (w 0xcbc1df449b854a 0xe2a197c3a30582 0x2640c18357073a 0xd641e483b88747)) (q (w 0x125e24b82c1093b 0xfb224fc47b038d 0xf241ac40318062 0x80c136829487db) (w 0xf361e783cc8407 0xb0a1e7c2ad01a1 0xef41dd40f981f2 0xbba1b7c36f0943))) (q (q (w 0xd5c04c44a38596 0x129623d81c886af 0xf1a253c3bd0795 0x58c11f436d86da) (w 0x12ae14880c28953 0x9cc0c183850755 0xb3c1794385826e 0xf441de835e8757)) (q (w 0xef617780d506bf 0x141a983b5063d 0xe861d082da87a3 0x71a256c0b90181) (w 0x2e406a44af841a 0x12ce24882ee8963 0xb6a193c329064d 0xe841164329858e))))) (q (q (q (q (w 0x12d60ee81768743 0xe021b6c36d05b1 0xcc41a04381874a 0x3e615080f88683) (w 0xc7e190831f0009 0xd6a190c33106c5 0xf4404c43318662 0xd4e1a9809886b7)) (q (w 0xcea1b1c3870305 0xdfa1c3c3590792 0xa3c177437f8766 0xf2601b81cc8767) (w 0x12d21e8c2cf05e9 0x2e406c44b583a6 0x12e614782da896f 0xcac1ac83c70186))) (q (q (w 0xd6613183f48657 0xf1e22d826308c9 0x10a6214820d0861 0x39e15080e70585) (w 0x11e225dc2b1049d 0xcc06744798436 0xeee25383ba8067 0x51c06d44a785b6)) (q (w 0x9ac17044bd856e 0x12fe15c825085c3 0x92a193c3270009 0xae412744c1856a) (w 0xdce1ba83728987 0x54a019c2ad0065 0xbea1bac2c106de 0x39a17cc2f9052e)))) (q (q (q (w 0xaa425440e78566 0xc96192800485f7 0x1218ec31d0009 0xd3c04c40058646) (w 0xd3e1a880988647 0x60a04cc3550131 0xe240c143518706 0xe0e1c5818286ab)) (q (w 0xcfa0c1c38d0305 0xf0c191433f874a 0xd461e183508647 0xd3a18ec3c50639) (w 0xed41a3434f878a 0xd2e1da834a868f 0xde21bbc3b506ed 0xebc0024379875e))) (q (q (w 0x2661d78098800b 0xd0a1aac3af06a9 0xe741bd4343873a 0xe261ce839086f7) (w 0xe0a192c39d0649 0x98422e4383873a 0xaec127438b84ca 0xf4c19080d6871b)) (q (w 0x2e409f84790723 0x4fc1ca439d8086 0x6ec0b5831e827f 0x11ba1cac1c9039a) (w 0xffa1d2c46304be 0x11121d7c40304be 0xb021dac44904be 0x9d4125436f86de)))))) (q (q (q (q (q (w 0xf1616782f68787 0x15a1ffc2090945 0x2f406b40298052 0x1240a280dc88f3) (w 0x8b2024c2bd01c6 0xa4406b40dd8412 0x1600283368413 0x36206ec1ef01b9)) (q (w 0x5240ad42bd8112 0xc84240831a866f 0x47a18dc3a7073e 0x2641b4411f86ca) (w 0xbb204cc1030286 0xcda052c0a5014e 0xd441c740a7860e 0x38c0664143835a))) (q (q (w 0x16002802e819b 0xf02017c06f014d 0x5d426140a78682 0xa9c09180ca866f) (w 0x7da1b2c0e306a3 0xd5418f8399004a 0xb34177436986c6 0xc4422c42cd825e)) (q (w 0xa9c068438f85fe 0x8bc0cc82ea8947 0x4bc0a841998422 0x24604880d8825f) (w 0x4ba254c1d10715 0x98423241098212 0x744230412f8952 0x4bc233846d04c6)))) (q (q (q (w 0x11b41318460825f 0x48401a80cc88cb 0x1cc0ad44a9855a 0x74c0974073816e) (w 0x130e1318448816f 0xe8610a82c70741 0x11421b6c36d02a1 0xfa2228c45504c6)) (q (w 0x48406544c5806a 0xd7406b412187d2 0x124417544c786d6 0xb1c1754491845a) (w 0x9b40ff83968993 0x77405b83c6872f 0x4404a40b7825e 0xf1e197822c825f))) (q (q (w 0x8ba265c2530859 0xabc12542138426 0x133e08882d8899b 0x722268c28d0391) (w 0xb0a1c9c22d0726 0xc2c16144d38562 0x494100848c89ab 0x12ce259822c89af)) (q (w 0xc9a26cc2b10495 0xe5426dc039007a 0xf1226ec3630306 0x1241fd44df855e) (w 0x1262188429042a 0xe4a10ac1b30515 0xe4e0f682070372 0x10a6163848b05d9))))) (q (q (q (q (w 0xeda218c03f0395 0x122e06b82c106ba 0x1ac02844e18172 0x83409a832c89c7) (w 0x139e1db82c089cb 0x8ca250c4a10581 0x5cc12444e9836a 0xad413a82f289d7)) (q (w 0x13b61df82c085e7 0xbe613c822505f1 0x54226fc2fd09bd 0x9ac11d44c7898e) (w 0x58e0b1823889df 0x122a11cc0b90185 0xcfc276448b851e 0x17c0a844ed80aa))) (q (q (w 0x88e111823280bf 0x552278c0b50515 0xa8c170436f86de 0x13ce09a814e85c3) (w 0x35a26bc2a509ad 0xb0a27ac0b9026a 0xa22150c2a101ea 0x83c11641af835e)) (q (w 0x13e6187849889ef 0xb3c13582ff05bd 0xa7426a44fb8546 0x13f61a280d889ab) (w 0x5da27fc2bb01b5 0xae6125824d0572 0x140609283110529 0xd7401f834501ad)))) (q (q (q (w 0xaf4042450385ce 0xd4c1928347008a 0x3c0e5408586ae 0xedc19082e701b2) (w 0x5c20e5c0450782 0x83425242bd832e 0x29c02b4347826a 0xeb61bb83ac8a0b)) (q (w 0x15a24ac4950391 0xad41e84507802e 0xad417b43d184ea 0x9340cf82b885ef) (w 0x92c0d08176833f 0x13da284c38d0573 0x9e40d744f780c2 0x133613a84cc835f))) (q (q (w 0x8b2285c18d03ed 0x12ba286c20d00d6 0x143e0cc8197051a 0x80a288c1a5045d) (w 0xbfc1e84203824a 0x80e188820287a3 0x32a1e1c2b50785 0xa7c27742938526)) (q (w 0x96c130846a8a27 0xd409384a28a2b 0x13a618284e88947 0xace15980ef0585) (w 0x13f2161c3890751 0x14a1c4c35d05ce 0xc0417b43a9807e 0xadc14d42f7859e))))))) (q (q (q (q (q (q (w 0xe40e44301859e 0x10405e80d889fb 0xce0798032817b 0xb02079c2fd0755) (w 0x85c17542fd894e 0x86c24a42178596 0x8640e442cb8076 0x122c17642198076)) (q (w 0x129e1be81708757 0x636117818d0459 0xa2e05781a50515 0xaca02fc13900bd) (w 0xd3404645178616 0x94c2254519864a 0xd541cc451b8892 0x3ce15780f286ab))) (q (q (w 0x60a28bc29d0a2d 0x1fc062451d864e 0x82c10383628a3f 0x2e401f80d68a43) (w 0x148e0b4824c81af 0xd8e1b1837702e1 0xe221bbc2a90475 0xfc0e64525807e)) (q (w 0x129e19384a68a4f 0xb5a120c2a90481 0x5a41e44529858e 0x10c2128c25101c2) (w 0x7221e4c0d90522 0x13940e6452b8082 0x824218452d841a 0xb9c1e08321007e)))) (q (q (q (w 0xdc0704209876e 0xb1c16c40378256 0xd141c882f08a5f 0x83401f813509ca) (w 0xd1412383bc8723 0xe4410684e50a5a 0x3021c8c03f026a 0x83429343bd80fe)) (q (w 0x2ee05d80c08a4f 0x14c6164810b05b1 0xfc00580090791 0x2341a783488793) (w 0x14ce022831e8693 0xbda29ac19d0991 0x1e420042f78292 0x1ec043407980de))) (q (q (w 0x382043c07f0172 0x49422142b7856e 0x51c207440187de 0x9ac11e4147856e) (w 0x2ee08580ba847b 0x11e2085c3090445 0xbdc21e42238082 0xade1fe84350882)) (q (w 0x107c17bc3c30831 0x47e191811e8613 0xf9a0e5c0b90395 0x1e603c83f300ea) (w 0xb6e16d828f0181 0x37a191c10d0745 0x2a404640df8096 0x107205ec0bd0446))))) (q (q (q (q (w 0x284060422386ca 0xc3c0d8823286cb 0x296052814e87cf 0x47a0a7c2b9049d) (w 0x8841f340a38146 0x88605582ec823f 0x292111c223081d 0x9c412640a5826e)) (q (w 0x26605480988573 0x53a1fec29f0565 0x5b428e44798562 0x22c1ad416d82de) (w 0x5be0b482b88117 0x21a151c2a309dd 0x68c1e2408780fa 0x141a0d1c2cf05ea))) (q (q (w 0x48c14942b980d2 0x9dc12640f581ea 0x21e04380c48527 0x11b2029c38700a5) (w 0xa8c20b42f584c6 0x10241c3c26106b7 0x25e00e8096878b 0x3ec04945078822)) (q (w 0xaac277451d87ae 0xf5c07d85068a6f 0x36e0a280da8a73 0x62a0b9c1730525) (w 0x9b416884d904ee 0x9de13b84ea8527 0xd42023c04701c1 0x6e410c40e181e2)))) (q (q (q (w 0xe00180bc8433 0x2f609380350191 0xea2064c2b109a9 0xeb413941278032) (w 0xd4603180508563 0xeb61fd82610805 0x100e28a84cb0855 0x132e257816f05e1)) (q (w 0xedc24082e7041a 0x11bc129847289ab 0x10ec129843c89b3 0x12bc0b4824e8877) (w 0x142275c2bb05ce 0xf8a053c2c1014e 0x106228ac3e104a6 0x117a29dc41704a6))) (q (q (w 0x11aa29ec25f04a6 0x14f629e845d04b2 0x141a29fc3c3083d 0x11d22a0c41704be) (w 0x12d4127454383ba 0x5ce15d841b02e6 0x11ec17581990709 0xe9c1e9818d049f)) (q (w 0x11942174385851a 0x105c131841087a7 0x5ce0b984658812 0x5cc22680ff0191) (w 0xc640284173829a 0x14201cc1bb0072 0xc6601e800b0666 0xe0c15e81e9038d)))))) (q (q (q (q (q (w 0xa8c0b941e986f6 0x1124131844482e7 0x114418684d301d6 0x83c15b4333854a) (w 0xcca15bc205041a 0x134a199c17303ba 0x1094075830d861a 0x144c19940eb8846)) (q (w 0x106c0b982a501d6 0x9dc136818a81d7 0xb8c16882950576 0x9de0dc84ae82e7) (w 0x8ba14ac20107d1 0xe1c07542d18a1e 0xcce0eb841081d7 0xe12075c0eb0811))) (q (q (w 0xe1610681c90372 0xe1e07585170835 0x1032149c29305c5 0xaec2844387870e) (w 0x9360bb824c884b 0xc8a186c0fd0619 0x11ec0618199026e 0x634148828d0372)) (q (w 0xcc410684eb059a 0x123c1db84810782 0x5ca148c2c1077e 0x43c14ac425052a) (w 0xdc0a8410f838a 0xd0414a806306a2 0xb0408783c106e6 0x103c15d81c50816)))) (q (q (q (w 0x15c057812e806f 0x1ac20a406382aa 0xf041b9834100c6 0x12ac27540638582) (w 0xb041e083b70662 0x18c21a845308b2 0xde1e18037020a 0x10540358291083d)) (q (w 0x6e4127406385fe 0xedc24084eb051a 0x834197818d0582 0x18c21c844100d6) (w 0xe1c01b824305fe 0x9c4128406381d6 0xa3423d82eb0256 0xb9c15d820d09d6))) (q (q (w 0xedc1c7810f8902 0xdc03184530582 0xde15280eb070e 0xe340d081d702ed) (w 0xdc0e282bb0496 0x41c0898356806f 0x3a406d80de80c7 0x71415d803701b7)) (q (w 0xeda01bc40d01d6 0xf5a06fc2c1021e 0x148c1044037806e 0x12041d582c104e2) (w 0x10d409a84e7007e 0x4be0dd851881d7 0xf2404f81030691 0x3641d482390152))))) (q (q (q (q (w 0xd0419882e701ae 0xb041e083b70642 0x27e01f80b9092e 0x5de293816f0929) (w 0x2e424b8091013d 0xd041d4840b007e 0x90c16083c10642 0x76420d4091806e)) (q (w 0x1052104c0910343 0x4ba127c03f09c6 0x140c1c481c9027a 0x11d2097c03f05ce) (w 0x94606b812b07a2 0x8c40b5819102fd 0xe8c1a581a9011a 0x5ae103820b06a6))) (q (q (w 0x434063809b02a9 0xf240b583948137 0xd4c1a5808d0002 0x90c035809b007e) (w 0x4b405c803f01b2 0xe9c20a80d70262 0xd74173837f06e2 0xcf419f834107da)) (q (w 0x23c127833b0672 0x103c01b80910342 0x2440d0824e8003 0x13d4128408d806e) (w 0xfc046833906ba 0x118a04dc0370122 0x43601f84f50a86 0x7dc15e83790731)))) (q (q (q (w 0x8bc0dc8485001e 0x7240e6822d031a 0x1ac08684df040a 0x4ac0d0809b082a) (w 0xb9c1d380d701b2 0xce41a083ed06ba 0x90c16a808d0676 0xdc05c8091007e)) (q (w 0x12040bb408d8002 0x26e106803f05ce 0x244000808d0911 0x4186841a8003) (w 0x62058091054a 0x34c07f80c90835 0x2360008091006e 0x4ec0e481bb010d))) (q (q (w 0x2e406c8089041a 0x226048841a810f 0x11ba086c51308d1 0xe541a9412d8a26) (w 0x314081807b00fa 0x4b426f82050186 0x4ac054810d010e 0xb9c28f80d701b2)) (q (w 0xcec19c83ed06ba 0x401f8409024e 0x82404480370172 0x21e0ee841080fb) (w 0x12ea03ec08900fa 0x10e415b81cd02d2 0x49c19c82e703b2 0x2340a681dd086e)))))))) (q (q (q (q (q (q (q (w 0x403e843f0842 0xdc121803f0122 0x120423d84d48003 0x73201bc20d076e) (w 0x98c1f0407d801e 0x600083d68113 0x8cc1f3827f0499 0x24614b814e811b)) (q (w 0x101a062c25f07ed 0x314038810d875e 0x71404882df011a 0x86c10282a50056) (w 0xccc0bc823503fa 0x31620a800106b6 0x62a048c1d70121 0x1c408f808d043e))) (q (q (w 0x7f404882df04da 0x1c60e2810d054a 0x1204165816f0399 0x115a046c03b05ce) (w 0xdac1db805f0582 0xb8c0828071011a 0x75c0fe82a50122 0xac1f482a3038a)) (q (w 0x17e06284150002 0xa9414c81670385 0x23617a842e80e3 0x106a062c1650315) (w 0x43608783b70582 0x103202fc05f081a 0xc3c20a410f821e 0x89c0f3405f80be)))) (q (q (q (w 0x67400584a6823f 0xb402781cd092a 0x142a027c20d004e 0xdf41cd82bd04ee) (w 0x13c02a803d09b6 0x8bc286811f02f2 0xd041738481091e 0x1ac1e083b7077e)) (q (w 0x43422684430582 0xac12182d5038a 0x402f820d005a 0x71415d80da809f) (w 0x80404882e280bf 0x17c1f784470802 0x17e152814d038a 0xfcc0eb84ef0715))) (q (q (w 0xb8a048c2a507d6 0x80c0b9849900e2 0xa9404881250402 0x8c015804f00be) (w 0x92202fc40d0002 0xbac0f382710302 0xa5c14c82c50386 0xfa4092820105c6)) (q (w 0xa9402f8227041a 0x40158023038a 0xb041db8481009e 0x102c02783110836) (w 0xc8427a840e809f 0x17e01f82c10782 0x106a038c03f068d 0x3ac21f405f80be))))) (q (q (q (q (w 0x104202fc04f00be 0x70c0eb815f02fe 0x7f411981a5054a 0x16c10284150626) (w 0x6dc02a8527039a 0x14640e58009001e 0xedc1738341011e 0xfc06c83bf0702)) (q (w 0xc8406b813d0172 0x1ec04240098782 0x49406083eb00fe 0x1e2007c0b9020a) (w 0x4ec00781590136 0x35c09f812b027a 0x2419083310202 0x90c16083c1076e))) (q (q (w 0xac02780d30046 0xc440008027005a 0x4ba007c41b00be 0xb9c01f838900fa) (w 0xb0404d83b6809f 0x3e007840a80b7 0xa7418582b30819 0xd641f8405f801e)) (q (w 0x144c232407987d6 0x17e02f800f03ba 0x129203dc2930a01 0x4d427a84e506be) (w 0x76420a407d841a 0xa74186840e810b 0x804092807a8123 0x144c03c830b053a)))) (q (q (q (w 0x21403e809101fe 0xac00780c903ba 0x17c01f80d30002 0xf2428c40018816) (w 0x72c0548518801f 0x1e611280f280bf 0x14aa000c0010a7d 0x41eb407b8376)) (q (w 0x120423d84ca80fb 0x24609a820d05ce 0x35c06c81170131 0xce41f6835d0472) (w 0xfc05c80510676 0x24a04cc0650056 0x32607d80c1816a 0xfb417383450185))) (q (q (w 0xac028833b0672 0xf5c107805d0076 0x176064810507f2 0x79c05a81af0315) (w 0x7fc0fd8227038a 0x30e152805d091a 0x30c0ef82e10a79 0x135c1f482cf00ba)) (q (w 0x147202ec3c3078a 0x6f4180840d0132 0xf1405a83e90316 0x534152839705f2) (w 0x52402c84d705d2 0x26612f845480b3 0x10ea061c1230815 0x30c16782e10786)))))) (q (q (q (q (q (w 0x34c070840281a7 0x30c16782e10786 0xa6a06dc41f01a7 0x1e2070c18b037a) (w 0x7841ec407984f2 0x3ce12a842a81d7 0x774208825d0811 0x3fe266841881f7)) (q (w 0x3d415040fb81f6 0x87417940f5881e 0x48c07880ca8203 0x45e12b8426821b) (w 0x8c208fc13b06ad 0x49e0d4812583e6 0xc9a058c0b102a5 0xc640c181430026))) (q (q (w 0x37401580570072 0x4e106822f031a 0x103a01cc05900b9 0xfa202bc0bf01a6) (w 0x5c202cc3d700ca 0x91c055819d0562 0xbc41d980d5095e 0xd1c09a804508f6)) (q (w 0xb9c2408045841a 0x2ae273805d86ba 0xe2058c1370161 0xa2c1184039857e) (w 0x32c20540d582aa 0x4b61aa81f681bb 0xb4200ac0150051 0x123c1db848105ce)))) (q (q (q (w 0x8341608029877e 0x44c0598154825f 0xbac05682728167 0x4ee146847b0227) (w 0x71c0e4800d06c5 0x4fe0ef8462801b 0xe20a1c16308c5 0xc4406d40398622)) (q (w 0x124c18884f081b7 0x114231414984d6 0xf140ef814909f6 0xce0198454808b) (w 0x732020c0410a65 0x49c290822f02fa 0x65c0f78368824f 0x8bc116818d039a))) (q (q (w 0x14840d581248293 0xcd4093801b0292 0x1c012831f063a 0x5c41bd834c8037) (w 0x2f607280bc804b 0x2c00d81bb0009 0x1440e481cd000e 0x4dc139412580aa)) (q (w 0x34a093c3ff042e 0x14e201cc2ff0072 0xf72069c3c504b2 0x34e12c80d30926) (w 0x32409bc07d07c5 0x124a064c0d3078a 0x4dc06482a30132 0x9c410b409981a6))))) (q (q (q (q (w 0x4c0d2812d0512 0xa4117822d031a 0xedc24083c10682 0x83416083bf091e) (w 0x2d4188841f0816 0x26412c83c505aa 0x9c00440298072 0x11cc1608023005a)) (q (w 0xa4225843d013e 0x41e2808f0072 0x262078099009a 0x90c014c1df0a79) (w 0x7ac08280d48073 0xb3c13584fb05c2 0x123c1e0837305fe 0xb0401c80c9877e))) (q (q (w 0x32416040398012 0x90c00480390a2a 0xb0406480288073 0x144414440298012) (w 0xdd41df80af091e 0xbcc09582050582 0xbfc014827507a2 0xe409b82cf0012)) (q (w 0x136402e851a8053 0x111201cc2590486 0x6940f581df008a 0x4fa022c22f045a) (w 0x123c01c8045041a 0xefc19082e70902 0x2416083c1076e 0x2ac1f2404584b2)))) (q (q (q (w 0x2412c804507b6 0x5e402e40458052 0x2ae22584730a7a 0xedc04881df0749) (w 0x77c1da40d38582 0x4dc01480ab01a6 0x2416083b7008a 0x8bc0bd849e8053)) (q (w 0x11cc106805d026a 0xedc24082e70896 0xa2022c3bf091e 0xb02014c2a509de) (w 0x105a02ec135006e 0x94c00482c10192 0xa9403881428157 0xb041db848105ce))) (q (q (w 0x85c12284ae80e3 0x634009812d0372 0x113c106812f0a1a 0xe4247826b00e2) (w 0xefc1a082e70902 0xb5416083c1076e 0x2ac12c80290012 0x4d424583908027)) (q (w 0x4c2198441007e 0x4e01480090156 0xb9c06c800f00a9 0xedc09883210682) (w 0x138401680270782 0xfc05c809f0582 0x4009844b087a 0x23c0048029009a))))))) (q (q (q (q (q (q (w 0xbfc02b4009878a 0xa8c01983e0801f 0xa6129835a8027 0x121c12f850707ad) (w 0xf14009c08f0026 0x36c22c40338012 0x103405f841900b6 0xa4004800f0066)) (q (w 0x4140f5849a8067 0xdac1cf8151045a 0x15e07b80968073 0xe92022c0450581) (w 0x1741f2407180ba 0x14dc1e2807100ae 0xa400482f7008a 0x15c1da40458066))) (q (q (w 0xf1402283db0546 0xce409240458012 0xe202bc31b065a 0xbcc09582050a06) (w 0xe616782ff07a2 0x83409a809b00ad 0x942184057807e 0x6c00281bb0006)) (q (w 0x49400383c90416 0xd04173848f00aa 0xf041db83bf0642 0xfc12f80a70582) (w 0xc29b846e8007 0xb5420c803900ae 0x103405f83c5011e 0xa40048033008a)))) (q (q (q (w 0x4ec093800c8007 0x63401e81e90762 0x123c2868125045e 0xefc1a082e70902) (w 0x97c16083c1076e 0x14ea002c12f041a 0x2d428e40098546 0xf140098098801b)) (q (w 0x107c02d840c8027 0x4c0268001001e 0x77c28a40018012 0x403582a30a7a) (w 0x24429f40038006 0x420682c1076e 0x3b42a040018006 0xc111807c8007))) (q (q (w 0xf14000800905aa 0x37c1d240038546 0x241e1807d03be 0x1420f400f8002) (w 0x150420b805907ae 0x3c05f80e5017a 0x90c001808f05aa 0xf1400080090786)) (q (w 0x6ec27e40018546 0x600084148007 0xf5a002c10d081d 0x97c208400983b6) (w 0x75c009c417001f 0x1172000c2a30002 0x10b200dc45f022e 0x98c235402581e6))))) (q (q (q (q (w 0x6e00d802504ba 0x14b2012c0eb085d 0x13942684029807e 0xce106803f0722) (w 0xe1201cc00107a5 0x15419c834105ce 0x1184000808c808b 0x2c4031815080b3)) (q (w 0x1ec02084e480b7 0x544192810706a6 0x83405880b300b6 0x1ac022404180ce) (w 0x130a00cc0890032 0x90c00c8089007e 0x66185807d01ce 0x94211806b00ad))) (q (q (w 0x540204025817e 0xdac19c80550016 0x4d404d803f0052 0xfc41ef844500ce) (w 0x416a80250032 0x78403e80e70946 0xe420a830b0036 0x5407d841e802b)) (q (w 0x78403e40158072 0xe400a830b01ea 0x402c81d90036 0x660728092802b) (w 0x104a00dc3cd05d9 0x1c02840258002 0xcdc209400780aa 0x102412b84168053)))) (q (q (q (w 0x1060f0841a8073 0x76c20a404587ae 0x103409a82c1006e 0x53c15a82bb083e) (w 0x106420781d50826 0x102c01883ce80a3 0xc60828111022a 0x13ca02bc2d301c1)) (q (w 0x2bc20681350036 0x74283809501da 0x98429f8409058e 0x5e401882fb082e) (w 0xfe415d80468037 0x4ac09a8139081a 0x106400d840e803b 0x4014401b80a2))) (q (q (w 0x1064138801b083a 0x5d425f401b80a2 0xb0401b84148063 0xc4209801d03ca) (w 0x130420f401d8832 0x1064028801b003a 0xbec29d401b881e 0x104200ec01b0486)) (q (w 0xf5c00d801d04b2 0xbec208401b808a 0x90c29d8259003b 0xde1eb80410063) (w 0x102c09182a701b9 0x33c01a8128808b 0x1314068403581ba 0x61c02b40478816)))))) (q (q (q (q (q (w 0xd420540518312 0x44408a8046806b 0x4442634047820a 0xa3c17e40578172) (w 0x16e013831c80b3 0xfb423e84b90779 0xfb423e82da80bb 0x19e14f823e80c7)) (q (w 0xb02038c0f10181 0x8fa034c0690a0a 0x44c177407b8552 0x23617f83968113) (w 0x16a047c1a70425 0xbec0a7405b805a 0x25e132841a8123 0x2460e882bb0121))) (q (q (w 0x106c13280190811 0x92c13e828101ce 0x24415d83770822 0x24613083f48033) (w 0xc2204cc1030145 0x28e174809f84b2 0xbec053c53f0a75 0x28e17480a30822)) (q (w 0x444055c2ad0815 0x1dc2744047808e 0x27e04f841080ef 0x132200cc0190809) (w 0x12057c477015a 0x3a40494005854e 0xb4c08040b1816a 0x28425640b3860a)))) (q (q (q (w 0xf0419881190a5e 0x120a05ec3b908fa 0x66c29a40c98236 0x2f605e82c0819f) (w 0x2ba068c2470929 0xec404440af841a 0x1c0b640898706 0x8ac0c782d681a7)) (q (w 0xc06940d583e2 0x83c03082e50076 0x2d407e809281a7 0x364054808a81b7) (w 0x162045c0b906c2 0x166064811b03ea 0x65c00580d3094d 0xe4c172822f031a))) (q (q (w 0x123c1db82e7041e 0xd040038055077e 0x162005c0610782 0x31a02ac2c1093a) (w 0x16608c852f0142 0x9a2054c065078d 0xae40c781ad0586 0x123c01185290462)) (q (w 0x474066834108fa 0xf041dc83bf020a 0xb0417e82350556 0x8440588049016e) (w 0x102c03280a9041a 0x32a011c2c705d2 0x2dc17e82ab020a 0xb1c17480e30092))))) (q (q (q (q (w 0x262024c0b1041a 0x124423f84b3015a 0x19616380610742 0xfec1d6825b0031) (w 0xaac09040198816 0x100c20580e30133 0x24604883ea8153 0x640a284ff0151)) (q (w 0x8c02480650162 0x6620580e3029a 0x12a400c81f50121 0x2c407180990816) (w 0x1074205801903ea 0x10440ef83d68033 0x6619984150032 0x6407184bd083d))) (q (q (w 0x102c07180450816 0xd3c1b381408033 0x1160e984128047 0x322024c13300ad) (w 0xb62015c02b00a6 0x11e2029c11906ca 0x11602281c503ba 0xc160803b0015)) (q (w 0xe16083b705ce 0x2e0d382290111 0xbe2001c20f0005 0x102a02bc12b0606) (w 0x39420540658556 0x24607c840a8113 0x1f2002c0050815 0x1c4205407d817e)))) (q (q (q (w 0x10e021804880e3 0x12610e81f900ed 0x1de18b80b50429 0xf2a04cc1990745) (w 0x13a054c5290942 0xfc292852701a2 0x13e24082e7041a 0xf52056c0b50129)) (q (w 0xdda034c3d700d2 0xee423e852f04ce 0x2740848098816f 0x2941b781f103da) (w 0x44419484cf00d6 0x12041e08373058e 0xb041df848f076e 0x2760e780248133))) (q (q (w 0x29600081cf08b5 0x75c05281d908c1 0x11c40ed807c814b 0x764233846d04aa) (w 0x29404e81cf0546 0x1400a841280fb 0x75c0a681cf09f2 0x1603e81fd0186)) (q (w 0xd7424082210961 0x2f408f407d827a 0x1c4204409d827a 0xdc20c40a584ca) (w 0xde01b8308817b 0x25a05fc261082d 0x104412e8419008a 0xbec05f40978812))))))))) (q (q (q (q (q (q (w 0x106a05fc0970812 0x25e04b80bf03c6 0xa1a05fc25f0835 0x2fc022831504f6) (w 0x10440ca8193030a 0xba40b2841702c2 0x32612a80fe8187 0x105c06480a30835)) (q (w 0x1044061841f02ca 0x1d408540a382c2 0xac02483e880eb 0x9e4008801f018a) (w 0x1c414480950172 0xc5c051817902ce 0x2d420983f90076 0x12c0a3840d012e))) (q (q (w 0x10740e7814d00ea 0x1260ed83d7000a 0x104417d826f00ed 0x1405180970092) (w 0x7c05640498382 0x2cc05e804d012e 0x6c40d981b50316 0x25a024c0a30092)) (q (w 0x2f4026801f012a 0xddc13f8285033e 0x6d405181b302ce 0x13b41a1806c8097) (w 0x84214839d013a 0x9c401f841b0056 0x3f405c8011003e 0x1c404a8289081a)))) (q (q (q (w 0x25c05a80b10182 0xc5c0a68227009a 0x73c2098005083a 0x12420f82fb0012) (w 0x98420d40098096 0x1dc043801f8812 0x105c0b3826f02f2 0x1605180050012)) (q (w 0x2605181d702cd 0x10741608047016d 0x104c0d0840f0002 0x160048005039e) (w 0x140ec809f0835 0x14ea002c00905f6 0x106a004c0130052 0x104c004801383a6))) (q (q (w 0x36006801a8043 0xf5c00681e1003d 0x1c26e400d882e 0x18401d820f0432) (w 0x954043841a800f 0x105c29f84190a76 0x106412a8086803f 0x43a014c417008a)) (q (w 0x14ec16083b70136 0x3400f80290836 0x3600284150042 0x1f40bf80cf0745) (w 0x46404a840d0022 0x29405a80b10a62 0x14bc0058047081e 0x7b423e84810702))))) (q (q (q (q (w 0xee41db83bf03e2 0x99420482c10152 0x1420a815f0062 0x1044151841d058e) (w 0x341bb826705f6 0xb1c09a836c8017 0xa0c049401180d6 0x4420683fd01de)) (q (w 0x102406d840f008e 0x11405e841904ba 0x1044133800b0836 0x1420a82fb06ee) (w 0x2e00682a3083a 0x4600580310611 0x10c1b6805707f1 0x103c206806b008e))) (q (q (w 0x102406d80910566 0x104c14d825d058a 0x74c0df8411018a 0x8ec13382fb00a2) (w 0x106c1578303053e 0x107c18480370022 0x1054151841d0016 0xe2002c00d000a)) (q (w 0x106a005c005047a 0x104c012801503ba 0x106a006c005047a 0x2c20c80450012) (w 0x1411e800d038a 0x22006c41d0017 0x10740e28005047a 0x52c0d140118026)))) (q (q (q (w 0x234028818b00f2 0x212009c30b055e 0x1034009841f0066 0xa9402285170832) (w 0x4420980250836 0x107400d840f001a 0x106c0008008801b 0x34002823d01b6)) (q (w 0x620e800b083a 0x1022004c0ab0069 0x3a4204400b816a 0x460448408801b) (w 0x1042009c065047d 0x1403d401583a2 0x105c0ef800e8037 0x7420b400f8036))) (q (q (w 0x10200dc26104ca 0x74c05f400f801e 0x1ec20b4015802a 0x560028015003b) (w 0x7e16083bb0131 0x514005800d02b9 0x8e4063840d00fe 0x51406b840c8043)) (q (w 0x104c00783d70256 0x97c00e4025802a 0x10440ec841b000a 0x5c034401d83ae) (w 0x56c039800b07aa 0x1bc1dc832b020a 0xfe4012805507d2 0xf5c1df848f09ee)))))) (q (q (q (q (q (w 0xb041e08321001e 0x5e00a84130002 0x4140ad801b0015 0x9402a83e900de) (w 0xefc24784f707f2 0xf04190800f07ae 0x5420980010582 0x12da014c01d082a)) (q (w 0xfc06b808b00be 0x574006840d0057 0x90420b805d0016 0xa3416482670142) (w 0xa403182fd05ba 0x9400b802d004e 0x1427b83f900de 0x3c1eb805507d2))) (q (q (w 0xee423e83c10642 0x416083bf091e 0x7420a80150826 0x1c030808e802f) (w 0xb9c1e083410006 0xb041df848f076e 0xa34013802a8007 0x3416c8021081a)) (q (w 0x14c4017815d020a 0x1fc041800b046e 0xee423e83310102 0x9402a83e900de) (w 0x5c0f8800307f2 0xc8400783d7060e 0x104c00082c10782 0x1e00e8415002a)))) (q (q (q (w 0x1c20b82fb03cd 0x3c00a801d057e 0x34256840c800f 0x2c017815d020a) (w 0x1c00d806f060e 0x7c400183f9004a 0x1541f48307002e 0xcc4190800f07ae)) (q (w 0x104c00082c10782 0x1e00e8415002a 0xd3c01e834500a5 0x13c0a0836700b6) (w 0x2bc16382e7005a 0x5e240820d08ee 0x5c24b80590045 0xf0419880bb0036))) (q (q (w 0xedc2408477015e 0x11f410680d50006 0x1c20f82c70772 0xb041df848f081e) (w 0x54209801d082a 0x5e000800f07ae 0x55c08282370a5d 0x20c027840d001a)) (q (w 0x14005807b082e 0xedc24084770256 0x35400183f900de 0xb1c1dc847d041a) (w 0xefc2478007083e 0xfa400a84130582 0x7420a800100aa 0x5c00d800f07ae))))) (q (q (q (w 0x95420b4003881e 0x21c20c8067000f 0x14001841b008a 0x104403d80068007) (w 0x11420c800503ba 0x7c03d80a6800f 0x400180070836 0xf5c00e8415000a)) (q (w 0x1c20d4003801e 0x26c0eb8414800f 0x5420982c1076e 0x2e003800f07ae) (w 0x103400c80110011 0x104420c853f0016 0xb5400d825f04a6 0x105c00380030002))) (w 0x280030026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885733 : (runProg 5 (evenMask 217) (s1885733,get4 s1885733 0) p1885733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h81 h106 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885733 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u106 Z2374 106),Z3972,(R u1 Z3 1)⟩,⟨Z901,(R u120 Z2889 120),Z901,Z901⟩,⟨Z1444,Z3294,Z1444,Z1444⟩,⟨(R u108 Z1846 108),Z3658,(R u108 Z1846 108),(R u108 Z1846 108)⟩⟩,⟨⟨Z353,Z2417,Z4017,Z353⟩,⟨(R u21 Z1083 21),(R u121 Z2976 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1538,Z3322,Z1538,Z1538⟩,⟨(R u101 Z1996 101),Z3759,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z528,(R (R Z2592 u82 82) u113 113),Z4049,Z528⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1574,Z3439,Z1574,Z1574⟩,⟨(R u108 (R u106 Z2154 106) 108),Z3864,(R u108 (R u106 Z2154 106) 108),(R u108 (R u106 Z2154 106) 108)⟩⟩,⟨⟨Z784,(R u52 Z2662 52),Z4111,Z784⟩,⟨(R (R Z1393 u83 83) u89 89),Z3206,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u106 Z1749 106),Z3578,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u108 (R u106 Z2265 106) 108),Z3932,(R u108 (R u106 Z2265 106) 108),(R u108 (R u106 Z2265 106) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2385,(R u81 Z3982 81),(R u1 Z91 1)⟩,⟨Z944,(R u120 (R Z2910 u116 116) 120),Z944,Z944⟩,⟨Z1504,Z3300,Z1504,Z1504⟩,⟨(R u101 Z1895 101),Z3666,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z470,Z2437,Z4024,Z470⟩,⟨(R u21 Z1140 21),(R u121 (R u106 Z2980 106) 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R Z1550 u86 86) u93 93),Z3328,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨Z2022,Z3816,Z2022,Z2022⟩⟩,⟨⟨Z557,(R (R Z2641 u113 113) u116 116),Z4057,Z557⟩,⟨(R (R Z1335 u82 82) u89 89),(R u57 Z3112 57),(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩,⟨Z1589,Z3500,Z1589,Z1589⟩,⟨(R (R Z2193 u44 44) u59 59),Z3875,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z795,(R (R Z2776 u53 53) u56 56),Z4133,Z795⟩,⟨Z1425,Z3211,Z1425,Z1425⟩,⟨Z1765,Z3610,Z1765,Z1765⟩,⟨(R u37 Z2281 37),(R u81 Z3942 81),(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩⟩,⟨⟨⟨Z141,Z2390,(R u81 Z3994 81),Z141⟩,⟨Z992,(R u57 Z2928 57),Z992,Z992⟩,⟨Z1513,(R u120 Z3305 120),Z1513,Z1513⟩,⟨(R u37 Z1910 37),Z3694,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z2461 u44 44) u64 64),Z4033,(R u106 Z498 106)⟩,⟨Z1187,(R u121 Z3027 121),Z1187,Z1187⟩,⟨Z1558,Z3339,Z1558,Z1558⟩,⟨(R u120 Z2045 120),Z3824,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z2646 u83 83) u113 113),Z4067,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u121 Z3137 121),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3519,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 (R u106 Z2251 106) 108),Z3883,(R u108 (R u106 Z2251 106) 108),(R u108 (R u106 Z2251 106) 108)⟩⟩,⟨⟨Z807,Z2806,Z4151,Z807⟩,⟨Z1431,(R (R Z3236 u59 59) u64 64),Z1431,Z1431⟩,⟨(R Z1788 u33 33),Z3618,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2343,Z3949,Z2343,Z2343⟩⟩⟩,⟨⟨⟨Z161,Z2395,(R u81 Z4004 81),Z161⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2940 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1518,Z3317,Z1518,Z1518⟩,⟨(R u37 Z1961 37),Z3746,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z516,(R (R Z2588 u113 113) u116 116),Z4041,Z516⟩,⟨(R u57 Z1239 57),(R u121 Z3039 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1563,Z3432,Z1563,Z1563⟩,⟨(R u57 Z2076 57),Z3859,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z724,(R u52 Z2655 52),Z4078,Z724⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R Z3180 u58 58) u64 64),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z1655,Z3564,Z1655,Z1655⟩,⟨(R u108 (R u106 Z2261 106) 108),Z3922,(R u108 (R u106 Z2261 106) 108),(R u108 (R u106 Z2261 106) 108)⟩⟩,⟨⟨Z819,(R u120 Z2840 120),Z819,Z819⟩,⟨Z1435,Z3261,Z1435,Z1435⟩,⟨Z1818,Z3647,Z1818,Z1818⟩,⟨Z2359,(R u81 Z3962 81),Z2359,Z2359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2375,Z3973,(R u1 Z9 1)⟩,⟨Z903,(R u120 Z2900 120),Z903,Z903⟩,⟨(R u21 Z1449 21),(R u120 Z3295 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3661,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z459,Z2418,Z4018,Z459⟩,⟨(R u21 Z1085 21),(R u121 Z2977 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1539,Z3323,Z1539,Z1539⟩,⟨(R u101 Z1998 101),Z3762,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z531,Z2594,Z4050,Z531⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z3100 u116 116),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1577,Z3473,Z1577,Z1577⟩,⟨(R u106 Z2168 106),Z3866,(R u106 Z2168 106),(R u106 Z2168 106)⟩⟩,⟨⟨Z789,(R u52 Z2663 52),Z4113,Z789⟩,⟨Z1421,Z3207,Z1421,Z1421⟩,⟨(R u106 Z1752 106),Z3579,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u108 Z2266 108),Z3933,(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2387,(R u81 Z3984 81),(R u1 Z92 1)⟩,⟨Z956,(R u120 (R Z2911 u116 116) 120),Z956,Z956⟩,⟨Z1507,(R u120 Z3301 120),Z1507,Z1507⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3668,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z471,(R (R Z2456 u44 44) u64 64),Z4026,Z471⟩,⟨(R u21 Z1142 21),(R u121 Z2981 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1553,Z3331,Z1553,Z1553⟩,⟨Z2026,Z3820,Z2026,Z2026⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z2642 u83 83) u113 113) u116 116),Z4058,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1336 u82 82) u89 89),(R u57 Z3117 57),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3501,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2194 u44 44) u59 59),Z3876,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨Z796,(R u120 Z2790 120),Z4141,Z796⟩,⟨Z1427,(R (R Z3232 u59 59) u64 64),Z1427,Z1427⟩,⟨Z1774,Z3614,Z1774,Z1774⟩,⟨Z2329,Z3943,Z2329,Z2329⟩⟩⟩,⟨⟨⟨Z152,Z2391,(R u81 Z3998 81),Z152⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R u121 Z2930 121),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1514,Z3306,Z1514,Z1514⟩,⟨(R u101 Z1932 101),Z3716,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u106 Z501 106),Z2485,Z4034,(R u106 Z501 106)⟩,⟨Z1193,(R u121 Z3029 121),Z1193,Z1193⟩,⟨Z1559,Z3341,Z1559,Z1559⟩,⟨(R u120 Z2054 120),Z3830,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R u52 Z2649 52),Z4070,(R (R Z589 u28 28) u44 44)⟩,⟨Z1341,(R u121 Z3143 121),Z1341,Z1341⟩,⟨(R (R Z1631 u28 28) u64 64),Z3521,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 (R u106 Z2252 106) 108),Z3886,(R u108 (R u106 Z2252 106) 108),(R u108 (R u106 Z2252 106) 108)⟩⟩,⟨⟨Z811,(R (R Z2829 u53 53) u56 56),Z4153,Z811⟩,⟨Z1432,Z3258,Z1432,Z1432⟩,⟨Z1797,Z3619,Z1797,Z1797⟩,⟨Z2344,Z3952,Z2344,Z2344⟩⟩⟩,⟨⟨⟨Z164,Z2401,(R u81 Z4012 81),Z164⟩,⟨(R u21 Z1077 21),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1519,Z3318,Z1519,Z1519⟩,⟨(R u37 Z1969 37),Z3749,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z519,(R (R (R Z2589 u82 82) u113 113) u116 116),Z4042,Z519⟩,⟨(R u57 Z1242 57),(R u121 Z3040 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1566,Z3433,Z1566,Z1566⟩,⟨(R u57 Z2080 57),Z3860,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z777,(R u52 Z2656 52),Z4104,Z777⟩,⟨(R (R Z1389 u83 83) u89 89),(R (R Z3181 u58 58) u64 64),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨Z1656,Z3570,Z1656,Z1656⟩,⟨(R u108 (R u106 Z2262 106) 108),Z3924,(R u108 (R u106 Z2262 106) 108),(R u108 (R u106 Z2262 106) 108)⟩⟩,⟨⟨Z894,(R (R Z2858 u87 87) u117 117),Z894,Z894⟩,⟨Z1437,Z3262,Z1437,Z1437⟩,⟨(R u52 Z1824 52),Z3649,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u106 Z2361 106),Z3963,(R u106 Z2361 106),(R u106 Z2361 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2382,Z3974,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z906 u17 17),(R u120 Z2901 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1500,(R u120 Z3298 120),Z1500,Z1500⟩,⟨(R u101 Z1889 101),Z3663,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z460,Z2428,Z4019,Z460⟩,⟨(R u21 Z1131 21),(R u121 (R u106 Z2978 106) 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1542,Z3325,Z1542,Z1542⟩,⟨Z2011,Z3763,Z2011,Z2011⟩⟩,⟨⟨Z532,(R u52 Z2600 52),Z4053,Z532⟩,⟨(R (R Z1312 u28 28) u58 58),Z3105,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1585,Z3488,Z1585,Z1585⟩,⟨Z2170,Z3868,Z2170,Z2170⟩⟩,⟨⟨Z790,(R u52 Z2667 52),Z4125,Z790⟩,⟨Z1422,Z3208,Z1422,Z1422⟩,⟨(R u106 Z1755 106),Z3598,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u108 Z2267 108),Z3939,(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2388,(R u81 Z3986 81),(R u1 Z103 1)⟩,⟨(R Z959 u17 17),(R u57 Z2924 57),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1511,Z3303,Z1511,Z1511⟩,⟨(R u37 Z1907 37),Z3670,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z473,(R (R Z2458 u44 44) u64 64),Z4027,Z473⟩,⟨(R u21 Z1144 21),(R u121 (R u106 Z2982 106) 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1554,Z3333,Z1554,Z1554⟩,⟨(R Z2034 u56 56),Z3821,(R Z2034 u56 56),(R Z2034 u56 56)⟩⟩,⟨⟨Z565,(R (R (R Z2643 u83 83) u113 113) u116 116),Z4062,Z565⟩,⟨(R Z1337 u89 89),(R u57 Z3118 57),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨Z1606,Z3505,Z1606,Z1606⟩,⟨(R (R Z2195 u44 44) u59 59),Z3880,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨Z801,(R u120 Z2793 120),Z4145,Z801⟩,⟨Z1428,(R (R Z3233 u59 59) u64 64),Z1428,Z1428⟩,⟨Z1782,Z3615,Z1782,Z1782⟩,⟨Z2332,Z3944,Z2332,Z2332⟩⟩⟩,⟨⟨⟨Z155,Z2392,(R u81 Z4000 81),Z155⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u121 Z2931 121),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1516,(R u120 Z3307 120),Z1516,Z1516⟩,⟨(R u101 Z1937 101),Z3719,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u106 Z504 106),Z2541,Z4035,(R u106 Z504 106)⟩,⟨(R u120 Z1226 120),(R u121 Z3036 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1560,Z3352,Z1560,Z1560⟩,⟨(R u120 Z2057 120),Z3854,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R u52 Z2650 52),Z4071,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3158,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3522,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 (R u106 Z2253 106) 108),(R u81 Z3899 81),(R u108 (R u106 Z2253 106) 108),(R u108 (R u106 Z2253 106) 108)⟩⟩,⟨⟨Z813,(R u120 Z2837 120),Z4166,Z813⟩,⟨Z1433,Z3259,Z1433,Z1433⟩,⟨Z1799,Z3620,Z1799,Z1799⟩,⟨Z2345,Z3953,Z2345,Z2345⟩⟩⟩,⟨⟨⟨Z187,Z2411,(R u81 Z4014 81),Z187⟩,⟨(R u21 Z1080 21),(R u121 Z2973 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1520,Z3319,Z1520,Z1520⟩,⟨(R u37 Z1970 37),Z3756,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z521,(R (R (R Z2590 u82 82) u113 113) u116 116),Z4043,Z521⟩,⟨(R u57 Z1251 57),(R u121 Z3041 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1571,Z3436,Z1571,Z1571⟩,⟨(R u121 (R u106 Z2096 106) 121),Z3861,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨Z781,(R u52 Z2657 52),Z4106,Z781⟩,⟨(R Z1390 u89 89),(R (R Z3184 u58 58) u64 64),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z1657,Z3572,Z1657,Z1657⟩,⟨(R u108 (R u106 Z2263 106) 108),Z3925,(R u108 (R u106 Z2263 106) 108),(R u108 (R u106 Z2263 106) 108)⟩⟩,⟨⟨Z897,(R u120 Z2887 120),Z897,Z897⟩,⟨Z1438,Z3291,Z1438,Z1438⟩,⟨Z1825,Z3651,Z1825,Z1825⟩,⟨(R u106 Z2367 106),Z3964,(R u106 Z2367 106),(R u106 Z2367 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2383,Z3978,(R u1 Z37 1)⟩,⟨Z941,(R u120 (R Z2906 u116 116) 120),Z941,Z941⟩,⟨Z1503,(R u120 Z3299 120),Z1503,Z1503⟩,⟨(R u101 Z1891 101),Z3665,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z462,Z2435,Z4022,Z462⟩,⟨(R u21 Z1133 21),(R u121 Z2979 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1545,Z3327,Z1545,Z1545⟩,⟨Z2016,Z3764,Z2016,Z2016⟩⟩,⟨⟨Z544,Z2613,Z4056,Z544⟩,⟨(R (R Z1314 u28 28) u58 58),(R u57 Z3106 57),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1586,Z3491,Z1586,Z1586⟩,⟨(R (R Z2191 u44 44) u59 59),Z3874,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z793,Z2753,Z4130,Z793⟩,⟨Z1424,Z3210,Z1424,Z1424⟩,⟨(R (R Z1761 u66 66) u97 97),Z3608,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u108 Z2274 108),Z3940,(R u108 Z2274 108),(R u108 Z2274 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2389,(R u81 Z3988 81),(R u1 Z104 1)⟩,⟨Z989,(R u57 Z2925 57),Z989,Z989⟩,⟨Z1512,(R u120 Z3304 120),Z1512,Z1512⟩,⟨(R u37 Z1908 37),Z3689,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z2460 u44 44) u64 64),Z4031,(R Z484 u42 42)⟩,⟨Z1182,(R u121 Z3026 121),Z1182,Z1182⟩,⟨Z1557,Z3337,Z1557,Z1557⟩,⟨(R u120 Z2043 120),Z3823,(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨Z567,(R (R (R Z2644 u83 83) u113 113) u116 116),Z4064,Z567⟩,⟨(R (R Z1338 u82 82) u89 89),(R u121 Z3132 121),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3517,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u108 (R u106 Z2250 106) 108),Z3881,(R u108 (R u106 Z2250 106) 108),(R u108 (R u106 Z2250 106) 108)⟩⟩,⟨⟨Z806,(R (R Z2804 u86 86) u117 117),Z4147,Z806⟩,⟨Z1429,(R (R Z3234 u59 59) u64 64),Z1429,Z1429⟩,⟨Z1785,Z3616,Z1785,Z1785⟩,⟨Z2333,Z3945,Z2333,Z2333⟩⟩⟩,⟨⟨⟨Z158,Z2394,(R u81 Z4002 81),Z158⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u121 Z2935 121),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1517,(R u120 Z3310 120),Z1517,Z1517⟩,⟨(R u37 Z1959 37),Z3722,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z512,(R u52 Z2554 52),Z4038,Z512⟩,⟨(R u120 Z1228 120),(R u121 Z3038 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1562,Z3417,Z1562,Z1562⟩,⟨Z2064,Z3858,Z2064,Z2064⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R u52 Z2651 52),Z4076,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z3179 u58 58) u64 64),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1653,Z3524,Z1653,Z1653⟩,⟨(R u108 (R u106 Z2260 106) 108),(R u81 Z3921 81),(R u108 (R u106 Z2260 106) 108),(R u108 (R u106 Z2260 106) 108)⟩⟩,⟨⟨Z818,(R u120 Z2838 120),Z818,Z818⟩,⟨Z1434,Z3260,Z1434,Z1434⟩,⟨(R (R Z1813 u67 67) u97 97),Z3645,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R Z2354 u42 42),Z3958,(R Z2354 u42 42),(R Z2354 u42 42)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2412,(R u81 Z4016 81),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1081 21),(R u121 Z2974 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1521,Z3321,Z1521,Z1521⟩,⟨(R u101 Z1985 101),Z3758,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z522,(R (R (R Z2591 u82 82) u113 113) u116 116),Z4047,Z522⟩,⟨Z1288,Z3052,Z1288,Z1288⟩,⟨Z1572,Z3437,Z1572,Z1572⟩,⟨(R u108 (R u106 Z2145 106) 108),Z3863,(R u108 (R u106 Z2145 106) 108),(R u108 (R u106 Z2145 106) 108)⟩⟩,⟨⟨Z783,(R u52 Z2661 52),Z4107,Z783⟩,⟨(R (R Z1391 u83 83) u89 89),Z3205,(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1712,Z3575,Z1712,Z1712⟩,⟨(R u108 (R u106 Z2264 106) 108),Z3928,(R u108 (R u106 Z2264 106) 108),(R u108 (R u106 Z2264 106) 108)⟩⟩,⟨⟨Z898,(R u120 Z2888 120),Z898,Z898⟩,⟨Z1441,(R u120 Z3292 120),Z1441,Z1441⟩,⟨(R Z1840 u44 44),Z3656,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u106 Z2372 106),Z3969,(R u106 Z2372 106),(R u106 Z2372 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885733 ok1885733)
