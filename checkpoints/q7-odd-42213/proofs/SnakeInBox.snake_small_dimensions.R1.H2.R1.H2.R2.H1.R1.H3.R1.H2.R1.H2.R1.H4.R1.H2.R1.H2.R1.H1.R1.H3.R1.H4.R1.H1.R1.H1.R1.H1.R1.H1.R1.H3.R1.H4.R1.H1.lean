import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2732400 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 990909030104334484) (lf 3490133)) (node (lf 96216999387271) (lf 16711606453) (lf 12986944728738600452128) (lf 123155772080156)) (node (lf 100615985488007) (lf 11806208975238779502624) (lf 15906676941) (lf 12885450816)) (node (lf 35736342749209) (lf 1695949) (lf 1139548161054703804) (lf 138553901154406))) (node (node (lf 11074183301) (lf 11879702695) (lf 16846135515) (lf 3219847)) (node (lf 10134659219) (lf 864791196094234776) (lf 9003074085041039229124) (lf 12080021539)) (node (lf 10805780631) (lf 125907840344261) (lf 15906709681) (lf 14362001475)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 3227907) (lf 123705863938201))) (node (node (lf 1122313) (lf 12953460911) (lf 105181121531399715726983196) (lf 125353990062096)) (node (lf 99516339626131) (lf 33538661785629) (lf 57731273269289) (lf 116559507521576)) (node (lf 1286173) (lf 56629748359175) (lf 1728691) (lf 13422805064)) (node (lf 125906229469349) (lf 53331750395977) (lf 3391773) (lf 125906229469349))) (node (node (lf 6198790635083801870468) (lf 169328347742228) (lf 139103053717661) (lf 117657945423896)) (node (lf 17044108140563) (lf 7084401006900703232156) (lf 15638241481) (lf 136351522422836)) (node (lf 86441664369572614550765582) (lf 12101424440460528091144) (lf 1040487) (lf 138552827412566)) (node (lf 127005875364007) (lf 14027399313) (lf 3408193) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 1098999269653250196) (lf 3318163)) (node (lf 927828394321764486) (lf 12282306713) (lf 123709958095008) (lf 138548935098396)) (node (lf 6715326495144419672198) (lf 869299194305052832) (lf 15906480301) (lf 117660629778496)) (node (lf 35736342732825) (lf 1794255) (lf 8523849849) (lf 16912449643))) (node (node (lf 4764917767) (lf 11745419407) (lf 14967070875) (lf 3539325)) (node (lf 14161240211) (lf 12685107355) (lf 9003074083391570215076) (lf 14227767331)) (node (lf 32437673631771) (lf 125907571875973) (lf 130857723101360) (lf 15436636262)) (node (lf 123705863905425) (lf 14966989007) (lf 3416479) (lf 123705863905425))) (node (node (lf 22541666230281) (lf 11879686289) (lf 123709890977949) (lf 9664708624)) (node (lf 117108257235077) (lf 139101174472891) (lf 66527500509225) (lf 136350717116456)) (node (lf 121506840682651) (lf 113812943986823) (lf 16712114389) (lf 126458065109076)) (node (lf 125906229436549) (lf 14027448521) (lf 3408169) (lf 125906229436549))) (node (node (lf 86321394720901) (lf 12685058197) (lf 53332690001951) (lf 15771828248)) (node (lf 47830836387863) (lf 69823350956063) (lf 16712016073) (lf 12214362166)) (node (lf 105014032031887) (lf 114912455614661) (lf 843831) (lf 15772418144)) (node (lf 1384489) (lf 14295916691) (lf 3408201) (lf 1384489)))) (node (node (node (lf 78582687194285503361908741) (lf 11611185293) (lf 122609976533143) (lf 3457381)) (node (lf 44533509398541) (lf 12953493657) (lf 15504023779) (lf 116558836432926)) (node (lf 10330320810210796666888) (lf 1728707) (lf 16040911055) (lf 12885778496)) (node (lf 53330676293657) (lf 14832771277) (lf 8523817025) (lf 16644030584))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 1810525) (lf 86871082516496)) (node (lf 46732801122323) (lf 16845856923) (lf 131407143297191) (lf 1925155)) (node (lf 120407194837147) (lf 125908377182341) (lf 2007267) (lf 1032259)) (node (lf 8264866511433774596240) (lf 16040714439) (lf 3383707) (lf 8264866511433774596240))) (node (node (lf 110510650499207) (lf 7084346957107568115856) (lf 123709890928845) (lf 92369177608216)) (node (lf 117110136348821) (lf 139101174472885) (lf 128108608659625) (lf 105565196386356)) (node (lf 121506840682637) (lf 127008023109831) (lf 16980549813) (lf 138552693194836)) (node (lf 1026919682362613892) (lf 123709085556937) (lf 3162411) (lf 1026919682362613892))) (node (node (lf 112710479126669) (lf 12819292327) (lf 123710025195679) (lf 10469269532)) (node (lf 118207768879251) (lf 106115691372719) (lf 893035) (lf 117659958689846)) (node (lf 8191210140627843104910) (lf 1044949476249747652) (lf 16980599003) (lf 126459138850916)) (node (lf 10920940892388331913224) (lf 8043744303020015894674) (lf 3195211) (lf 10920940892388331913224)))) (node (node (node (lf 13221568645) (lf 15906218125) (lf 122060220711062) (lf 3482023)) (node (lf 7674638247921714299016) (lf 12953395353) (lf 1603340847951945764) (lf 136350046027806)) (node (lf 1261025489527668744) (lf 55530505183301) (lf 1076488969238724782) (lf 12885934144)) (node (lf 123705863954585) (lf 15906480325) (lf 8389402689) (lf 123705863954585))) (node (node (lf 13355835527) (lf 35737416605737) (lf 68725987057749) (lf 109960827043856)) (node (lf 46732801155093) (lf 68723570860085) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 981871590655615122) (lf 8412670172895966150788) (lf 2056403) (lf 123158724870216)) (node (lf 29140078370853) (lf 16040714383) (lf 3408153) (lf 29140078370853))) (node (node (lf 110511187370117) (lf 12282388627) (lf 123709890863261) (lf 10201096216)) (node (lf 7822230220957885309074) (lf 103915996946589) (lf 136904835915977) (lf 117659824472116)) (node (lf 8117414155484147122316) (lf 8486430125394151096454) (lf 1040505) (lf 126458199326806)) (node (lf 88859811120685952352403462) (lf 123709085556881) (lf 3424565) (lf 88859811120685952352403462))) (node (node (lf 918828892453707908) (lf 855784546461073558) (lf 122610245099679) (lf 105563585773596)) (node (lf 118209782161559) (lf 105015642808479) (lf 1941613) (lf 12214689846)) (node (lf 18144022470681) (lf 1044949476249747592) (lf 1711436585126035516) (lf 15301853284)) (node (lf 15637749925) (lf 186922681532436) (lf 3211601) (lf 15637749925))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 1098999269653364884) (lf 3539285)) (node (lf 96217938927759) (lf 12953510057) (lf 123710025212065) (lf 125354795368476)) (node (lf 118208171532423) (lf 12953559201) (lf 15906676909) (lf 13087801408)) (node (lf 53328528793625) (lf 1679555) (lf 1139548161054572732) (lf 15436071014))) (node (node (lf 13221666949) (lf 12819243183) (lf 14832853147) (lf 3391869)) (node (lf 12013707411) (lf 1116992775226982552) (lf 9003074085041039229092) (lf 12214255651)) (node (lf 10268893321) (lf 112713432342661) (lf 130857723298000) (lf 14362894422)) (node (lf 106113677893777) (lf 1695823) (lf 3252619) (lf 106113677893777))) (node (node (lf 40133852209159) (lf 11879702673) (lf 105181121531399715324264476) (lf 126453501706256)) (node (lf 117108525670547) (lf 68723570810925) (lf 66527500738633) (lf 117659019165736)) (node (lf 85837127663781805736280084) (lf 98531217821735768159698950) (lf 1126034062429536434) (lf 117661971955796)) (node (lf 125905424130181) (lf 53331750363153) (lf 3490077) (lf 125905424130181))) (node (node (lf 15944059559941) (lf 1387141674136010772) (lf 139103053652125) (lf 123155503644696)) (node (lf 30238247673875) (lf 9298010295745849426076) (lf 15638241449) (lf 138550545711156)) (node (lf 88521357615255) (lf 12101532526851584983048) (lf 1040471) (lf 14362329174)) (node (lf 127005875298439) (lf 15101206673) (lf 3440961) (lf 127005875298439)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 1761367) (lf 3514795)) (node (lf 927837190414786694) (lf 16711606441) (lf 1013431976714698912) (lf 10470015004)) (node (lf 7895918115861830975622) (lf 581699) (lf 139104127590605) (lf 123158187999296)) (node (lf 53328528777241) (lf 1794243) (lf 8523849825) (lf 1032299))) (node (node (lf 4765048839) (lf 16040452263) (lf 14698569883) (lf 3383707)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 9003074085041038983332) (lf 14362001443)) (node (lf 50029859676187) (lf 125908377247941) (lf 130857454665904) (lf 16643981379)) (node (lf 123708011454617) (lf 16040730831) (lf 3457285) (lf 123708011454617))) (node (node (lf 40133852274697) (lf 12953460905) (lf 139103053766869) (lf 85772107743256)) (node (lf 117110136316053) (lf 103916399665309) (lf 15638257893) (lf 138549740404776)) (node (lf 103914386186381) (lf 127008023060679) (lf 16712114357) (lf 14227955796)) (node (lf 810742502202318980) (lf 15101206735) (lf 3424553) (lf 810742502202318980))) (node (node (lf 95117487743109) (lf 12148056213) (lf 69825498701855) (lf 136349643374616)) (node (lf 30238247673863) (lf 69823216607263) (lf 16712016041) (lf 13087719478)) (node (lf 122608365592719) (lf 128106595147973) (lf 712759) (lf 136354475212896)) (node (lf 10920940892388331929636) (lf 14698602707) (lf 3457353) (lf 10920940892388331929636)))) (node (node (node (lf 9463472261) (lf 15906218149) (lf 122060220809414) (lf 3539301)) (node (lf 82209907429036952849072136) (lf 16711688373) (lf 1053968771944571074) (lf 117658348077086)) (node (lf 1261025489527685140) (lf 1859779) (lf 16040911023) (lf 15772155968)) (node (lf 88521357631633) (lf 15906513101) (lf 8523620417) (lf 16912466044))) (node (node (lf 13355786375) (lf 1450033) (lf 53332555817045) (lf 98965710602256)) (node (lf 29139004497941) (lf 9224227824150620029082) (lf 1071984270166999238) (lf 16643981347)) (node (lf 120407060603027) (lf 7822338331541218279556) (lf 2007251) (lf 1597566)) (node (lf 303139) (lf 13893165199) (lf 3178765) (lf 303139))) (node (node (lf 110511187370119) (lf 12282405043) (lf 139103322218709) (lf 98966247473176)) (node (lf 117110136283269) (lf 106115557073053) (lf 16712016103) (lf 13087703092)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 16443547861) (lf 14228111444)) (node (lf 1026919682631049348) (lf 14027432137) (lf 3244331) (lf 1026919682631049348))) (node (node (lf 774704907479523460) (lf 12819292311) (lf 123710025162959) (lf 92369446043676)) (node (lf 118208171548823) (lf 106115691372703) (lf 1941739) (lf 123157516910646)) (node (lf 8191210140627843072142) (lf 936859236700815496) (lf 16980598971) (lf 15772450916)) (node (lf 11879653543) (lf 1744981) (lf 3244363) (lf 11879653543)))) (node (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 999917328870719638) (lf 3252619)) (node (lf 7674638256168252850316) (lf 16711688361) (lf 1603338648727093284) (lf 138549069316126)) (node (lf 84122774184073) (lf 55531042054213) (lf 16040960209) (lf 13423370312)) (node (lf 106113677910161) (lf 13758931085) (lf 8120967233) (lf 106113677910161))) (node (node (lf 11208417415) (lf 26941055115281) (lf 53332555767837) (lf 116557896908816)) (node (lf 46732801187861) (lf 35738221977645) (lf 1071983720075411622) (lf 100066832859176)) (node (lf 981886983952629915) (lf 1630279) (lf 2056371) (lf 126457259802696)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 3473689) (lf 29139809902597))) (node (node (lf 110512261111941) (lf 1482805) (lf 139103322218653) (lf 13087473688)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 136904835915945) (lf 123157382692916)) (node (lf 8117414157133615890572) (lf 8486466157489704943750) (lf 991335) (lf 14362173526)) (node (lf 127005338443943) (lf 14027432081) (lf 3473717) (lf 127005338443943))) (node (node (lf 17043571204103) (lf 12953510069) (lf 122609976598687) (lf 109961632350236)) (node (lf 100615985488019) (lf 864796144299262110) (lf 68726792429645) (lf 136351656640566)) (node (lf 18144022470673) (lf 1044949476249731208) (lf 139105067180253) (lf 15435915366)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 3391829) (lf 10994736881380318609442))))) (node (node (node (node (lf 1204357) (lf 1925295) (lf 1098995421161226388) (lf 3359063)) (node (lf 113810124972175) (lf 12953510041) (lf 123710025113761) (lf 126454307012636)) (node (lf 118209782210711) (lf 106115557105825) (lf 16980484301) (lf 109964048269376)) (node (lf 53330676293663) (lf 1794253) (lf 1139548160517701820) (lf 16643981419))) (node (node (lf 13221798021) (lf 16040468655) (lf 14967070931) (lf 3416479)) (node (lf 14161191059) (lf 1116998272785121432) (lf 8707908163813707907236) (lf 12885426211)) (node (lf 10805780629) (lf 125908377215173) (lf 130857723297968) (lf 15033983072)) (node (lf 123705863938193) (lf 5436465223) (lf 3326211) (lf 123705863938193))) (node (node (lf 40134925950983) (lf 11879686313) (lf 123709890978005) (lf 136349106503696)) (node (lf 117110136283283) (lf 68723570810909) (lf 66527500738601) (lf 123156577386536)) (node (lf 85837127663781805736230924) (lf 118211393167559) (lf 16980582645) (lf 123159530176596)) (node (lf 125906229502117) (lf 12396644407632502292496) (lf 3359007) (lf 125906229502117))) (node (node (lf 42333143965709) (lf 1387141674136010772) (lf 8265136760400524181660) (lf 125354526933016)) (node (lf 17044108140551) (lf 35738356211743) (lf 136904835899593) (lf 12080627764)) (node (lf 122606352326811) (lf 12101532530700077023240) (lf 1040439) (lf 125359358771296)) (node (lf 819750800968704134) (lf 14430150867) (lf 3506497) (lf 819750800968704134)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 1540282755446259734) (lf 3539297)) (node (lf 927837191354310790) (lf 16711606425) (lf 123709957996704) (lf 98966650126366)) (node (lf 1253401) (lf 1614019) (lf 139104127590573) (lf 125357211287616)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 8523849793) (lf 1925246))) (node (node (lf 9597689991) (lf 16040583343) (lf 16846119067) (lf 3342721)) (node (lf 1220629) (lf 16845889723) (lf 1892455) (lf 15301640227)) (node (lf 87421711769747) (lf 117111747289221) (lf 129757943038128) (lf 16644595832)) (node (lf 123708011454609) (lf 14027448463) (lf 3514795) (lf 123708011454609))) (node (node (lf 40134926016521) (lf 11879653521) (lf 121510733455517) (lf 86871619387416)) (node (lf 99516339626117) (lf 139100906021045) (lf 136904835916005) (lf 11275321384)) (node (lf 103914654638229) (lf 118210990497927) (lf 16980549861) (lf 15772319828)) (node (lf 1026919682631073957) (lf 123709085573265) (lf 3457321) (lf 1026919682631073957))) (node (node (lf 112709673787525) (lf 9002857884217955877012) (lf 69825364353055) (lf 138548666662936)) (node (lf 47832447000599) (lf 106115691405495) (lf 15638012073) (lf 109963377180726)) (node (lf 7010483411371519295630) (lf 128107132035271) (lf 2039929) (lf 138553498501216)) (node (lf 10920940888539839889416) (lf 14430134419) (lf 3539273) (lf 10920940888539839889416)))) (node (node (node (lf 10000343173) (lf 12684992653) (lf 122060220809366) (lf 3178861)) (node (lf 97317584773257) (lf 16711590057) (lf 1876069) (lf 123155906297886)) (node (lf 1261021641035644936) (lf 1613893) (lf 16040714415) (lf 136352327729216)) (node (lf 106113677910173) (lf 14027432077) (lf 8389599329) (lf 106113677910173))) (node (node (lf 10134610055) (lf 35737416622121) (lf 68725718605909) (lf 100065222246416)) (node (lf 46731190542357) (lf 1548349) (lf 1071984270166999206) (lf 16912449571)) (node (lf 120409073885339) (lf 8412634141899923931268) (lf 2007219) (lf 116561655005256)) (node (lf 319523) (lf 16040845519) (lf 3457297) (lf 319523))) (node (node (lf 110512261111943) (lf 12148170899) (lf 123709890928797) (lf 100065759117336)) (node (lf 6641530511650192507012) (lf 139101174472877) (lf 15638257865) (lf 109963242962996)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 16443547829) (lf 123159664394326)) (node (lf 1368103) (lf 114912724066449) (lf 3309867) (lf 1368103))) (node (node (lf 918828891648401540) (lf 12282290327) (lf 123710025162911) (lf 98966515908636)) (node (lf 100615582834823) (lf 106115691307167) (lf 1958123) (lf 125356540198966)) (node (lf 8191210140077751713934) (lf 8560226109437932765320) (lf 16846119099) (lf 136354743648356)) (node (lf 97318121808009) (lf 186923151433796) (lf 3293515) (lf 97318121808009)))) (node (node (node (lf 11074117765) (lf 1433647) (lf 14967087323) (lf 3449251)) (node (lf 7674638256168252850312) (lf 16711688345) (lf 13134568226422339960868) (lf 10604232734)) (node (lf 10268893333) (lf 55530236715013) (lf 16040960177) (lf 14227767363)) (node (lf 123705863954577) (lf 15906611405) (lf 1729451534465302624) (lf 123705863954577))) (node (node (lf 13355901063) (lf 35737416572945) (lf 68725718556749) (lf 117657408552976)) (node (lf 46732801122309) (lf 35738221977629) (lf 1908841) (lf 105564391079976)) (node (lf 981886983818403986) (lf 56630687899719) (lf 1859795) (lf 136352864600136)) (node (lf 55528894308389) (lf 1712209) (lf 3490073) (lf 55528894308389))) (node (node (lf 110512261177481) (lf 169328817643556) (lf 139103053717709) (lf 109961363914776)) (node (lf 7822230220957885309060) (lf 139100905971869) (lf 128108608430249) (lf 125356405981236)) (node (lf 17044242358287) (lf 1646665) (lf 991319) (lf 15772336214)) (node (lf 127005875314855) (lf 15101206729) (lf 3506485) (lf 127005875314855))) (node (node (lf 25840603766799) (lf 12282405033) (lf 1008928926708908190) (lf 116558702215196)) (node (lf 118208171532435) (lf 1581121) (lf 13429720636300764741676) (lf 138550679928886)) (node (lf 35736342749213) (lf 745549) (lf 139104127525053) (lf 15772467302)) (node (lf 1433773) (lf 134705007206597) (lf 3424597) (lf 1433773))))) (node (node (node (node (lf 1597573) (lf 128655344124076) (lf 9003002017000365523092) (lf 3293533)) (node (lf 783713206245908614) (lf 16711688375) (lf 123709958095056) (lf 136349911810076)) (node (lf 118209782145159) (lf 12953460897) (lf 16980484269) (lf 116561118134336)) (node (lf 18143888220177) (lf 1695939) (lf 1139544861982818492) (lf 16644923512))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 16846151899) (lf 3441021)) (node (lf 10403111059) (lf 12819341499) (lf 9003056068993060733092) (lf 13422362659)) (node (lf 17044376608787) (lf 117111478853765) (lf 1071986469257216176) (lf 15302418532)) (node (lf 123708011454621) (lf 14027448519) (lf 3350935) (lf 123708011454621))) (node (node (lf 40133852209157) (lf 12953460909) (lf 139103322218715) (lf 138548129792016)) (node (lf 117108525703317) (lf 106115557187741) (lf 57731139051561) (lf 126455112319016)) (node (lf 103914654638235) (lf 127007486189767) (lf 16712114405) (lf 125358553464916)) (node (lf 125905692565637) (lf 123709085573321) (lf 3211559) (lf 125905692565637))) (node (node (lf 9887797121270329483268) (lf 12685058213) (lf 9298167940976811278492) (lf 126454038577176)) (node (lf 30238650343447) (lf 69823350956087) (lf 128108474212521) (lf 105565330604086)) (node (lf 88521357582479) (lf 12101532530700077006856) (lf 843863) (lf 126458870415456)) (node (lf 1035923583082487942) (lf 14698586323) (lf 3342663) (lf 1035923583082487942)))) (node (node (node (lf 106662426886276) (lf 12684992677) (lf 122609976631495) (lf 3391845)) (node (lf 1187857) (lf 12953493673) (lf 123709823778976) (lf 100066161770526)) (node (lf 10330320810210796666888) (lf 1630403) (lf 9298226494919463764140) (lf 126456722931776)) (node (lf 53328528744465) (lf 14027432133) (lf 8523817057) (lf 138555109113976))) (node (node (lf 10134560903) (lf 16040452239) (lf 9224371956933029675162) (lf 83572547584016)) (node (lf 46730922074131) (lf 12550824091) (lf 128108608413863) (lf 15435874339)) (node (lf 102815008792731) (lf 125907840311429) (lf 2056437) (lf 16913031292)) (node (lf 7084274890716363292816) (lf 14966972615) (lf 3547567) (lf 7084274890716363292816))) (node (node (lf 40134926082057) (lf 12953460881) (lf 139103053766813) (lf 10200834072)) (node (lf 117108525670533) (lf 139100906021021) (lf 128108608659657) (lf 100067638165556)) (node (lf 103914654638221) (lf 127007083520135) (lf 16980549845) (lf 136353669906516)) (node (lf 1026915284316102788) (lf 14027448465) (lf 3522857) (lf 1026915284316102788))) (node (node (lf 95118293082253) (lf 1499191) (lf 123710025195735) (lf 10201579544)) (node (lf 100615582834835) (lf 106115691405471) (lf 9150634525732254580904) (lf 116560447045686)) (node (lf 8191210140627843104918) (lf 114912455614601) (lf 16712106216) (lf 15033417824)) (node (lf 10920940892388331929608) (lf 14698569875) (lf 3162443) (lf 10920940892388331929608)))) (node (node (node (lf 11074084997) (lf 15906349229) (lf 118211594469526) (lf 3309933)) (node (lf 7674566190327676371080) (lf 16711590041) (lf 1603340847951945796) (lf 126454441230366)) (node (lf 1261025489527685128) (lf 46734412161093) (lf 131407143362735) (lf 138551351017536)) (node (lf 123705863954589) (lf 14832738501) (lf 8389599297) (lf 123705863954589))) (node (node (lf 11208351879) (lf 26941189333009) (lf 53332555767885) (lf 105562780467216)) (node (lf 46730922074117) (lf 35738222026805) (lf 1044962122311188646) (lf 1032227)) (node (lf 837756402579759250) (lf 8412670170696942895236) (lf 2056419) (lf 117661166649416)) (node (lf 1351717) (lf 14966972559) (lf 3375385) (lf 1351717))) (node (node (lf 110510650499205) (lf 12550856883) (lf 139103322218701) (lf 105563317338136)) (node (lf 7822122132367603810436) (lf 139101174472861) (lf 15638257833) (lf 116560312827956)) (node (lf 8117414157133615939724) (lf 7896134315035445444742) (lf 16443416757) (lf 125358687682646)) (node (lf 56628540153895) (lf 15101206733) (lf 3391797) (lf 56628540153895))) (node (node (lf 918828892453732493) (lf 105015642742935) (lf 123710025097375) (lf 100066027552796)) (node (lf 118207768879239) (lf 105015911309471) (lf 1925347) (lf 126456051843126)) (node (lf 1318945) (lf 1044945627757707400) (lf 2072701) (lf 138553766936676)) (node (lf 11342749833) (lf 186923151433748) (lf 3342667) (lf 11342749833)))) (node (node (node (lf 13221601413) (lf 3288719399) (lf 14832853203) (lf 3187075)) (node (lf 7674638256168252833928) (lf 16711491737) (lf 128108474179749) (lf 11274616867)) (node (lf 88520954929289) (lf 117111747322053) (lf 15906709713) (lf 14228676692)) (node (lf 123708011454623) (lf 15906480269) (lf 3195139) (lf 123708011454623))) (node (node (lf 13356032135) (lf 11879702697) (lf 68725718556701) (lf 123154966773776)) (node (lf 117108257235091) (lf 68723839311925) (lf 57731273498665) (lf 13087604776)) (node (lf 981886983952621714) (lf 47833655336967) (lf 1859763) (lf 138551887888456)) (node (lf 125905692598437) (lf 53331750412361) (lf 3522841) (lf 125905692598437))) (node (node (lf 110512261243017) (lf 169328817643540) (lf 121510330736797) (lf 116558433779736)) (node (lf 1237015) (lf 139100905906333) (lf 16712016101) (lf 126455917625396)) (node (lf 86441664369572614550798358) (lf 12101532530700077023300) (lf 991287) (lf 136353804124246)) (node (lf 100617059360903) (lf 123709085524113) (lf 3522869) (lf 100617059360903))) (node (node (lf 87420906365063) (lf 12282405017) (lf 1843297) (lf 117658213859356)) (node (lf 118209782145171) (lf 4362575921) (lf 16980484325) (lf 12214845494)) (node (lf 18144022437905) (lf 12175328519692063703106) (lf 1139548161054703836) (lf 136354877866086)) (node (lf 1532077) (lf 1098999269653364932) (lf 3473749) (lf 1532077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1032307c6250c1d 0x45c2db85b10c0a 0x14bc2c2440d88d2 0x2e412f44698b0e) (w 0x161e31286228b0b 0x129625285310955 0x100c27f80230669 0x153c2b8857f07fe)) (q (w 0xaa409f44ab87ce 0x10022d8c15302b6 0x100a200c4090a66 0x153c2bf84098a72) (w 0x11cc1a284188c0b 0x34c19384048c47 0x1e5e059825e8f2b 0x1e6612c82570279))) (q (q (w 0x1e6e38a829f0d79 0x1e762a585510f1d 0xbbe17782f5040d 0x17822e0c6250b81) (w 0xa743cd479f8c4a 0x1e8e27487408f43 0x1e6c3d082990d91 0x1e6e1ee84868533)) (q (w 0x15ba3d0c5450add 0x13642b747a58a92 0x176630e85d88f4f 0x12823d4c6250bf5) (w 0x139c25047ab89fe 0x1ebe1a584b68f5b 0x1e7e180879f0bad 0x16a43d8c5d704c1)))) (q (q (q (w 0x1ed61a584168f67 0x194432b829b0cd5 0x18742fe42998532 0x1ede23a84148bfb) (w 0x9923dcc31f07fd 0x176618085e30bb2 0x123a3ddc31f0801 0x151437147bd87ba)) (q (w 0x13fc23447bf8a96 0x170e2d685c28f83 0x1f0e2a2854f0e9d 0xdfc2ea86090be9) (w 0x151437047c583f6 0xd3400747c78aa2 0x154416885828f93 0x1f3629984168f97))) (q (q (w 0x160a3e7c3e50805 0x1e423e8c2dd0aa2 0x15cc10347d38ac6 0x11842a784028fab) (w 0xddc1c783788faf 0x1f6e31285d68fb3 0x11a2396c72d001d 0x1f7e23187dd8a0a)) (q (w 0x1f86300860b0bb9 0x18023f1c3f904c2 0xc3c3e447e58c16 0x1f9e23a84188f93) (w 0x10ba3f4c4ff0a45 0x115c24347eb8ae2 0x17562ea81fa8fdb 0x14623f7c45b0fa1))))) (q (q (q (q (w 0xe5c1c647f18762 0x123424783af083a 0x1fd629a857e8fe7 0x4ce1f78133085d) (w 0x1bfc07a80ef001d 0x117c3dd40ef8e66 0x194c140865481eb 0xa3414b86ce8fef)) (q (w 0x18942e447f78fee 0x18742f147f98bae 0xc9425345cb8b96 0x18762ba85428bc7) (w 0x18ba0c2c1850c99 0x186c2d047fb809a 0x81a30dc0010ba6 0x10ba3fec2cd05b6))) (q (q (w 0x12823ffc131089e 0xb7c10348018a16 0x6f424d42df859e 0x16962d385a49007) (w 0x17ba2d3c2550155 0x16ce1bf85b30c3e 0x7aa2f7c2570a85 0x2ec1fb4805837a)) (q (w 0x162c33648078876 0x164c32b48098a8a 0x20362b2866e9017 0x203432a82871015) (w 0x131c24d480b8cde 0x12bc2b7480d837a 0x20462a3856e901f 0x792409c5010941)))) (q (q (q (w 0x1d8a40ac22103e6 0x3a420648178b16 0x20662cc8718881b 0x16bc2df481b8b16) (w 0x1d4a40ec1190b7f 0x203e40785490b16 0x19d240fc31b07e9 0x17f43134821816a)) (q (w 0x189e14d881a8bfb 0x16862d185a10001 0xfda2d1c5470941 0x9842ee85ad0c02) (w 0x20443bc85ad837a 0x180636680b9095e 0x1802408c2870dfd 0x203c40586270872))) (q (q (w 0x89c11083088c03 0x18062c58600844f 0x149429583930a1d 0x189e26383628a1f) (w 0x162c37282931031 0x203e097816e9017 0x1b32300c6011015 0xfac30e480b8b16)) (q (w 0x189e02786268c3b 0x206637a831b0dd9 0x81a2e7c5af0b9d 0x2e4130482383b6) (w 0x16be2d785de904b 0x7ea2efc61b03f5 0x13c1b145d38ba6 0x17ce2f9837e8c37)))))) (q (q (q (q (q (w 0xb2e16c82cb040d 0x1e82413c0410231 0x20ae3c98829895e 0x16e2416c4ff0945) (w 0x175e2eb86258c4a 0x1722417c60f0bd1 0x18642f548318c1e 0x2082419c5bb0bd7)) (q (w 0x20cc08c48218172 0x20d628684a29067 0xfe441bc7a90b71 0x20ee2c9882a9073) (w 0x6f408c86250f61 0x1ec614387168c4b 0x159437e483b9076 0x20a4415883b107b))) (q (q (w 0xfda300c6011053 0x17322d4c5a90bf6 0x17ee2dd85cd8c32 0x20ae1fb88370225) (w 0x209241dc83707ed 0x60c206483f8366 0x210612b82b2881b 0x210e38482870de1)) (q (w 0x210a422c0e90d1d 0x85c17048478ac6 0x212e19884a69093 0x7b2426c04f022d) (w 0x1d82427c1bd098e 0x92404d48518ac6 0x2156198840090a7 0x180242bc5630f25)))) (q (q (q (w 0x11842014859851a 0x217614f81e490b7 0x150a42fc3e50829 0x22a157c2b1055e) (w 0xfc42e48618452 0x151c28746018c02 0x81411085770ade 0x12c442c860103fa)) (q (w 0x1d8a287c829095e 0x152c2b746018ad6 0x7ae2e781ea9053 0x7ba42cc3e50809) (w 0x2d433b485d809e 0x219621f83f690c7 0x219e094812b0f89 0x104a434c3dd06e5))) (q (q (w 0x11bc209486b88e6 0xfb420b486d87d6 0xfe2438c0ff10df 0x3fc39648738636) (w 0x44606f811090eb 0x18e602780490c71 0xb1e16382d3040d 0x12d2169c3dd06f5)) (q (w 0xb1413148778922 0x123a43cc0bb04c7 0x15e243dc45707a2 0x137c37a45fd8bfa) (w 0x21fe1e5848c90fb 0x1232440c4750919 0x22161e5888388e6 0xf5c443c459091d))))) (q (q (q (q (w 0x11bc22484889113 0x1ec03e85de9117 0x57c0b08129024e 0x176c43c407b82f6) (w 0x49e30c861080fb 0x12da0afc4ff0b01 0x32c20241618066 0x16962d2800082f7)) (q (w 0x177e24884cb096d 0xbea308c08302e5 0xaac2a14879854e 0xf7426a8378911b) (w 0x22462298402911f 0x224e28083210941 0x225616a82c9040d 0xb8a432c0bb10c9))) (q (q (w 0x12ca171c1fd0406 0x15743e948978922 0x223e1a7888e9133 0x15fc44dc5370951) (w 0x7410881ce913b 0x218601b8860913f 0xd6a28cc4f50a31 0xc3c1ac435b861e)) (q (w 0x124e189849286b3 0xfc21abc30f06ad 0xc3419c43f18622 0xcce18683328673) (w 0xcda19ac30d0669 0x13d43f84337861a 0x13f627884fc8fe3 0xd0a0ecc1b503b1)))) (q (q (q (w 0x154c2f1430b8616 0x178e2a688348687 0x5ea41ac5531095 0x153444e417b8aae) (w 0x1fce18687f29097 0x2255c38b0955 0x16ac00840018b3e 0x7ee2e881fa8023)) (q (w 0xdfa2cfc5f106fd 0x17dc1bf45ab8bea 0x171631585c486ff 0x422dac6190b69) (w 0x182c2de40118c32 0x7ee30f81fa8b7b 0x167a000c6210001 0x1824303459f8c42))) (q (q (w 0x16ae30485aa8ba3 0x3a1c3c387001d 0xc3400743118622 0xc3e187800e861b) (w 0x3a189c313001d 0xe2c00743838706 0x17c635f800e8717 0x3a2fac727001d)) (q (w 0x1c7c00745f78e36 0x1826381800e8c0f 0x3a305c72f001d 0x1c8c00746198e66) (w 0x1886375800e8c3f 0x3a315c729001d 0x1c94007465b8cb6 0x3e369800e8d7f))))))) (q (q (q (q (q (q (w 0xe32006c00d0719 0x2c1c64007800e 0xe361c284aa8017 0x1272255c1bd04c1) (w 0x6f412e449d837a 0x1bae029888e8da7 0x1c0e270832506f5 0x1f6c369471b87ba)) (q (w 0x2c006872c8e3f 0x1d02391c787000e 0x1bfa392c7790636 0x1de2172c2e905ca) (w 0x1e4a393c7410986 0x1cbe2cb87298b22 0x1262399c3cb090d 0x1e42447c5db024e))) (q (q (w 0x2d41fd489d8b16 0x20ce41983669143 0x464451c83707f5 0x229e3ed825e914b) (w 0x11a42c1820d0fa9 0x1f5629c8416841b 0x15c423c83eb0ffd 0x22a613d86fa8fff)) (q (w 0x22ae37f82f30d39 0x1e2456c5730b05 0x39c08b40798736 0x22c622e87b8915f) (w 0xd9e027831b06cd 0x1e34003800b0c31 0x22d608386189167 0x1cb23cac5570f29)))) (q (q (q (w 0x21d245bc0fd0206 0x8ac3fe4875820e 0x6cc0f648b989ea 0x9ec37f48bb836a) (w 0x1e0c26a87ae917b 0x13c0f647af8e82 0x230629d8582917f 0x12ca461c55104da)) (q (w 0xf9420348c58696 0xd960278364918f 0x462464c0250619 0x163c3bc48cb809e) (w 0x3400585f4919b 0xf943da48cf800e 0x234e2de811291a3 0x9ec46ac58f0e31))) (q (q (w 0x23662c786fe91af 0x236e08c85fb03e1 0x235e2cd88d711b1 0x235a46cc58f0ea5) (w 0x183c24d48d78abe 0x65409f48dd8b92 0x2386120820691bf 0x2352471c10504f1)) (q (w 0x93c32448d58b36 0x2141e7809a91cb 0x14441a883ba91cf 0x23a623d8085079e) (w 0x23ae06f81d504f1 0x13f2476c00d061d 0x12d22d5c5ab0c2e 0x187a30bc51303c2))))) (q (q (q (q (w 0x1d7400680070016 0x23be2af86f08ebb 0x163c3b148f184f6 0x23ae47581ec91e7) (w 0x105a47ac8750829 0x7b247bc34d020e 0x1c8a47cc27903aa 0x1e4247dc463089e)) (q (w 0x235c47ec7150b26 0x24062b4877e91ff 0x1e42481c3510975 0x20c40f6490591ae) (w 0x22a2418c1d70936 0x235c47f89050aca 0x235e2b286fa9153 0x23fe127819b0611))) (q (q (w 0x1354482c34b06f1 0xf241e98722920f 0x242e2b287909213 0x100c20283970669) (w 0x243e00280c5121b 0x1de2488c5730b01 0x141c2c049138b26 0x1bfa48ac2070ffa)) (q (w 0x22a414089178b26 0x246e2c587189233 0x22a448c82810dcd 0x247600588c89233) (w 0x1b9a48fc0070669 0xe5c48f4917922e 0xfe2490c403080a 0x172c18049238f52)))) (q (q (q (w 0x2496269856e8b97 0x152c493c5690f06 0xb7446149298b26 0x6cc46e88ba9257) (w 0x1e3400688b29177 0x14441a884b89167 0x24a649488a891bb 0x246449485650e31)) (q (w 0x24a616e87de9233 0x45a496c5bd021d 0x23822fdc1ef0bf6 0xa4c48c48e1848e) (w 0x10e437e48a99152 0x24be1aa84169233 0x23b61a2834d11d9 0xc3a498c2430135))) (q (q (w 0xf943ca4933818a 0xf54191837a926b 0x1f6419c8376926f 0x12cc11581e49273) (w 0x15c49b422b896e 0x124e27b8492926f 0x24ee1bc801906e1 0x101249ec33906e1)) (q (w 0xf541b9493f818a 0x15ba191c0570646 0x41c20c494189d2 0xfb41884943869a) (w 0x251e2b48758928b 0x252612180830135 0x1a4a4a5c5930ec5 0x179c185469381ce)))))) (q (q (q (q (q (w 0xc6427d84968617 0x179e1cc833489f7 0x4e04e80130135 0xf41d7841106ad) (w 0x2536053813e813b 0xd6a4a7c3c70919 0x15242024951875e 0x84c27f81ce92a7)) (q (w 0x114c20049558b02 0x153427f857e92af 0x586018816092b3 0x11a24adc5010a59) (w 0x16cc033495d8a0e 0x16ce029831080cf 0x257e20a83af06b1 0x27a4b0c3ed082e))) (q (q (w 0x714251496380de 0x143c25a49658a06 0x124425149678966 0x25ae1f2841692d3) (w 0xffa450c31b1141 0xc941ff496d87ca 0x25c6229846892df 0xfea4b9c3dd0a59)) (q (w 0xf1c24349758636 0xf74246497788e6 0x25ee248854292f3 0x97c469c8d30bb9) (w 0xffc011840292fb 0x15ba4c0c54912ff 0x228c08944e589ca 0x26160d584889307)))) (q (q (q (w 0x44a4c3c0b30225 0x10ec1fd49898322 0x1f8412f498b816a 0x33c1938400931b) (w 0x26461f1848a931f 0x57a4c9c3470965 0x2ec12f415f8a9a 0x265e10981ca932b)) (q (w 0x160a4ccc2d708d1 0xc94202499b85ae 0x24f649d893c933b 0x267e4b983dd0a0a) (w 0x184a448c54f1121 0x159439841eb83d6 0xf3424646e98dd2 0x268e2d786129343))) (q (q (w 0xebc20b49a584c2 0xe5c20249a7882a 0x12fc24d49a98806 0x13342b749ab837a) (w 0x26be0d3848a935b 0x26924d8c4510801 0x137c2b749a5837a 0x104c01e84149367)) (q (w 0x26de1a98418936b 0x16124dcc3e51369 0xfac00549bb857e 0x1f6420b84190752) (w 0x1f66018803b06f2 0x24e24dec3d7091d 0x14c42a4854702c2 0xc26c834f0ade))))) (q (q (q (q (w 0x24e60cb848882c3 0xcd24dfc2670945 0x1e824e0c4ff0a0a 0x154c4ce49c389d2) (w 0x22c62a788b0933b 0x31c42d49c587ca 0xdea4e3c3e50a9e 0xad43ef49c98792)) (q (w 0x27361a783769397 0x14b24e7c5391369 0xc9420049d18496 0xfa420149d38196) (w 0x244627f891093ab 0x26724ebc0f7136d 0x11bc3f549d987d2 0x276e4da830e8fd7))) (q (q (w 0x15fa4eec05f06f1 0xe4c1ff89df8a72 0x9724f0c54f071e 0xfb43da49e3857e) (w 0x8ac3ec84b693cb 0x1f3a3ecc4d90696 0x27a4f3c549018e 0x1f024f4c3db00e2)) (q (w 0x13ac3d249eb85ba 0x1384192837093db 0x14924f7c3450792 0x7a427749f18a2a) (w 0x27d61ac841293e7 0x25b24fbc0cb0f9d 0xfac20a49f9864a 0x27f629e84a093f7)))) (q (q (q (w 0x14f425389970941 0x2fc4ec49ff8a66 0x1eae2a687aa93b3 0x2806229854f07fd) (w 0xa1438085910e61 0x1c06374828d0e56 0xce2398c5030945 0xce61b8893b0732)) (q (w 0x2c003800d0c0d 0xd544a2474d8e9a 0xd6a4a2c419082a 0xdc41bd83b10066) (w 0x281601281ca9407 0x14dc25185a3041e 0x281e27f87c10afe 0x16920c2c1910309))) (q (q (w 0x196a058c0b1017a 0x19a4003800b001a 0x111c1f587ea817b 0x1fae0bc89868cd3) (w 0x10624c3c55313f1 0x11443dc49f981f2 0x278e0d989e28f73 0x1036027833d0819)) (q (w 0x22fa504c0f9082d 0x126a0dac1b3036a 0x21da45fc1b30636 0x164435b487783c2) (w 0xa04359827b0d4a 0x283602481189417 0x27de2a8845313ed 0x1a8c507c5690d5d)))))))) (q (q (q (q (q (q (q (w 0x284e0e285e29423 0x1aba50ac55f0d65 0x282c3518569124a 0xe641994a178a96) (w 0x286e21c83f69433 0x282c3518a171429 0x285606f841a9417 0x1ab250bc1870231)) (q (w 0x160a50ec6a7117e 0x14e42034a1f88b6 0x1ece3d985c89443 0x2614511c3a9091d) (w 0x158c35b4a258356 0x22fe26388be944f 0x151435a858d0d6d 0x28ae275856e9453))) (q (q (w 0x12f426f84e91439 0x28a42ed81270ade 0xa342698a10943b 0x287441f864f0ade) (w 0x20fe50586a11452 0x193c14685690d45 0x28462ed85cd036a 0xaf4056885b0ce1)) (q (w 0x278c12e82610d6a 0x134c35386af1422 0x6cc3d284bd09d2 0xf945148a0b0d42) (w 0x289c355883f0d52 0x9744f6869e84bb 0x1a9212ec83f0d52 0x283a338c25d0536)))) (q (q (q (w 0x1ab445f86a70fb2 0x49c2b785310a8e 0x1a8c32788250bb6 0x6cc3588287053a) (w 0x9743528a270d56 0x282c35086710d3e 0xa740da864e8d47 0x173c25e825d0d4a)) (q (w 0x13a435388bf0c26 0x137c35686710d3e 0x2b44a941b58d46 0x284445d8261062a) (w 0x1ab435386af009e 0x137c27484d30c9e 0xf943d2829d097a 0x19c434f81b50d52))) (q (q (w 0x1a840d9825d0d4a 0x6ce51386ab1416 0x14620dac0f113c9 0x976292852d0756) (w 0xcca327c3e31101 0xf5c2964671804a 0x1564359469f8a0a 0x201a0d9c6b70366)) (q (w 0x1232350c5dd0fca 0x2242351c1a907c6 0xb5c3ef46a587ca 0x196638086588d4f) (w 0x25ba354c5490f9d 0xe444f046ab8aa6 0x1abe2a689108d5b 0x243a1c6c44b0719))))) (q (q (q (q (w 0x244b046b18aae 0xd9e26383668d67 0x245235ac547140d 0x12fc41846b78aa2) (w 0x36400280dc8e03 0x3761f486b081b3 0x21ba358c4df0d69 0x10dc1bf46b58142)) (q (w 0x116c4f548078866 0x20c6006891c904b 0x118406884090fa1 0x1fec32e44098a9e) (w 0x1f8413246398c72 0x140cb813e8ff7 0x227c0e7815902b6 0x15c422787d0907f))) (q (q (w 0x1c3c2b087188fa3 0x11a2437c4d310b7 0x21bc3d0489f8732 0x22ee1cb867090df) (w 0x126e13089a30935 0x26a4012849f0669 0x15742b3877e917f 0x23364668764921f)) (q (w 0x11a23b9c773119d 0x1862467c50705b6 0x1b32488c0f701e2 0x34c4994915898a) (w 0x24ce2c488b2923b 0x15644b0c55f0dfd 0x27862c7879292df 0x22743c749e38b2a)))) (q (q (q (w 0x23be2ae88ee93cb 0x23bc37d856b0ebd 0x281e2c4876e93d7 0x122a505ca230911) (w 0x2512507c3d708b2 0x2846002847501fa 0x1a50ec34b10d9 0x45a511c3d9079a)) (q (w 0x1ea513c0e90302 0x6cc433407b8366 0x60d9800090cf 0x16822d2c1b30b49) (w 0x6cc2ea45a18366 0x174e0d985d28bab 0x1f120fdc1b303f5 0x6cc05847c58366))) (q (q (w 0x1d5c0de86c28163 0x7409f81588367 0x149a09fc0050042 0x1afa514c2130412) (w 0x1da400680070016 0x28be0d18308945b 0x28c61f680ff0829 0x227a519c4ff0a59)) (q (w 0x14ec3fa489f872e 0x28d62ad87828feb 0x2cc33e4a378ab2 0x6ac2474a398172) (w 0x2a4215813c9477 0x25141ac8418827b 0x28fe0e384a4947b 0xb860fe820305c1)))))) (q (q (q (q (q (w 0x265203bc21900ed 0x3242004219857a 0x541b94995864e 0x7c2520c3270802) (w 0xfc2594a43837a 0x291627b84f5096a 0x452523c17f0231 0x163c5164a498172)) (q (w 0x292e2b0878c945b 0x1faa0f5c1eb0931 0x2052526c5dd0b7a 0x6b42474815850e) (w 0x292c269877c949f 0x12d4522881494a3 0x1df427b84f514a2 0x15643c648159496))) (q (q (w 0x205640a8a458f0e 0x1282529c0230665 0xc3a52ac4a3140a 0xf8c2914a57817e) (w 0x13d44b3876914b3 0x296252dc4f709e6 0x80412884f309ea 0x1da252cc815040a)) (q (w 0x296c3c38a590b36 0x205410082510e26 0x16443c64201840a 0x80426987870e26) (w 0x81626b8201902a 0x28020f9c1f30969 0xf944bf471387ca 0x7ca3b4c4530a9e)))) (q (q (q (w 0x80427b84f5040a 0x8064da89f483e7 0x1df2102c31b1005 0x7c20f9c1f31496) (w 0x13d429244f7809e 0x9920f9c1f309e6 0x49c24b44f3836e 0x1df605c88a689eb)) (q (w 0x125e24b882f06bd 0x7ca01cc03906b1 0xad412f41f394a2 0x7ce0f98a448f0f) (w 0xfd2071c0e30225 0x18521fac31b086a 0x153c3e741fb83f6 0x1e3622d89988c2b))) (q (q (w 0x14a23e7c0cf10a9 0x116c495480387c6 0x7c410f81d8902b 0x138451941d983da) (w 0x21562c48716843f 0x229e0de82bd04c9 0x9e2495c5910d15 0x1534184820d044e)) (q (w 0xf741b8420d83e6 0x78c25b422789aa 0x7662e381d89467 0x174a2e3c59110a9) (w 0xad43e04237846e 0x8342a688c08ba7 0x10f421a85f2841b 0x8de11d8236886b))))) (q (q (q (q (w 0x8ee3b2845b0d05 0x10f627f84e10949 0x212a2f9c8bd0dc9 0x13fc3e082b509e6) (w 0x21562b888b289e7 0x99245ec2d70f81 0xd8a160c1b90582 0x1282022c33f008a)) (q (w 0x132c250433f8a6e 0x230628681ca86c7 0x81a1b1c49106c5 0x7cc3f9420783e6) (w 0xbbe0f982ee8fe7 0xb2a16fc1f305bd 0x7cc16342cb83e6 0x22560f98894858f))) (q (q (w 0x1a3fec1f30ff9 0x7cc005400783e6 0x360f9800c8017 0x248235bc1f30d6d) (w 0x7cc48f492183e6 0x23860f988e0923f 0x1f62476c1f311d9 0x7cc51147d983e6)) (q (w 0x20c60f988309447 0x3a0f9c1f31045 0x34310400f800e 0x343054823800e) (w 0xf441e388b2948b 0x34005862a9497 0x16543c94a51800e 0x3e005800e94b3)))) (q (q (q (w 0x2c5224a5b801a 0xaec2ea4a45800e 0x2e436d45d5856e 0x2ec3294a5d8cc6) (w 0x81a52fc8210c96 0x1a3a530c23f048a 0xbdc1034a63833e 0x165c38c42f785f2)) (q (w 0x299e107846894cb 0x14aa431c8630ca9 0x208a534c3dd09da 0xbb410348238016) (w 0x29b621d868a94d7 0x29a2531ca630de5 0x280e12584ed1406 0x1692535c2f114d5))) (q (q (w 0x122a537c0af016e 0x203c1034a718796 0x153419f480f85ee 0xcfe4ac84e309fe) (w 0x17f2539c8e10611 0x17f6432843f058a 0x29d608080fb0e59 0x29de34380b50cd5)) (q (w 0x19ba53cc5670dbd 0x178a53dc68b016a 0x144c25a41bf837e 0x29fe224872294fb) (w 0x2a061e683d90e45 0x1c8a541c3e3091d 0x11dc5384a8588ee 0x2a2628a8528950f))))))) (q (q (q (q (q (q (w 0xcca545c50d040d 0x29bc1bf4a8d872e 0x128c0118a1886ff 0x11640064a19894e) (w 0x6944c84a8f8892 0x24e622d89389323 0x29fa548c58d0e29 0x10742324a7f88b2)) (q (w 0x2a560c3882a9527 0x3e2248a8f001d 0x15cc10381f314f9 0xe9c1ad41f38a6e) (w 0x1cb2547c37706f6 0xf443914a97825a 0x2a6e2c6876e9533 0x13f23f0c7e10431))) (q (q (w 0x16343c741fb83f6 0x2a762cc878e89fb 0x1c8a54fc58d0f21 0x157454f4aa187ae) (w 0x2a9617c82789547 0x1e3a553c77d0b71 0x2a8e2ae87151546 0x1574141856b0df5)) (q (w 0x2aae3f288649553 0x2a8a556c3d30a59 0x16343374aa39552 0x2a8e1458aa29553) (w 0x2a8c2b1856b0dfd 0x2abe0c081129547 0x1a2a558c58d0dfd 0x20743014ab38b1a)))) (q (q (q (w 0x8663ed8218956b 0x2ade2b3856b0ded 0x192a55cc5930f25 0x115c3914abb887e) (w 0x141c1034abd888e 0x2b0653e8206957f 0x1bda3c3c7db0f0d 0x3a45574ac3851a)) (q (w 0xa2c26d86f6955f 0x22642b385450ade 0xa7c3374aa39546 0x2b1e05d868a958b) (w 0x1f8a551c56b1545 0x19523f1c1bd0636 0x137c3b84ac9850e 0x15a43734acb89a6))) (q (q (w 0x159c3874acd851a 0x2b463ed84aa959f 0x20420c7c18f1419 0x1aea569c5630ad6) (w 0xa1c3674ad5850e 0x2b4c43746cf8526 0x2b5e28884b895a7 0x14aa56cc5710b05)) (q (w 0xb5444f4adb8a22 0x128c0128a050666 0x153427f84cb0942 0x23042534a058922) (w 0x1dd2460c54d0942 0x7242534add898e 0xec25b4adf8652 0x20c41e4852c8077))))) (q (q (q (q (w 0x12842b888e10642 0x13143b24ae18946 0x144c44a4ae38d8a 0x20b62a6882c95cb) (w 0x57c357853715c1 0x1de2570c4ff0a9a 0x258c5354915922a 0x4bc2b9884092c7)) (q (w 0x1f4e56987d295cf 0x1dd2569c02103a1 0x13845704ae98a9a 0x87e1ee821e95c3) (w 0x17da177c2ef14e5 0x2bae00680070016 0x298e07680e914c5 0x9923e9c55d0fa5))) (q (q (w 0x2b942924aed8bae 0x2bbe35788e095cb 0x200256bc34715ad 0xf2456d48018642) (w 0x2bc6282852c95b7 0x1e42579c44f0b05 0x81a57ac5630f4e 0x14dc2b989670a26)) (q (w 0x144445949678a0e 0x2bd42b7873c95ef 0x134c26a873c95eb 0x19ba57acaf515f3) (w 0x14444c94afb8b26 0x2bd42a288989327 0x2bf62b3878295eb 0x2bfe39d85690dd9)))) (q (q (q (w 0x15ba580c5051165 0x2c0e2b185450f46 0x49c24cc4bf0931 0x2c1e11e85d8960b) (w 0x2bd657a8b03121d 0x2c0e26f854d0add 0x2bf2584c5670d8d 0x164c2a2856f09a6)) (q (w 0x15ac37a47d38fa6 0x13e419d849695fb 0xa343374497877a 0x1f8c3bc4b0b8172) (w 0x2b0c3334b0b9616 0x2c3630b82069587 0x2ad2587c5370ae6 0x2c2a55ac3f70312))) (q (q (w 0x159c5614b0b8ac6 0x1f7c50588549587 0x1a2c22d81a1143e 0x158c2a2866f0ede) (w 0x21563f180bb0172 0x1bfc588c5690f05 0x18b42bb859c9627 0x1c7c2f480450162)) (q (w 0x1ba418d8855056a 0x131c3f187d31616 0x2c2c57e856315ea 0x158c372404595ea) (w 0x19c2022c0450163 0x14dc2d184a3113e 0x137c27f854502be 0x18b62c987828b3b)))))) (q (q (q (q (q (w 0x1123e9c2f702e5 0x134c58440459606 0x226402285450ade 0x21562658968808b) (w 0x236a4b4c477090d 0x2a2a57ac049031a 0x16e40c74a8b8ae6 0x142c231857e95fb)) (q (w 0x2c260d0848e88c7 0xb7c2c18a8b08d1 0x143453385e29517 0x299e22d8a8a8bc7) (w 0xacc054842b07e1 0x1e2054c2570bde 0xe7c03b4079803e 0xace26a8ad680ef))) (q (q (w 0x287a215c5471359 0x151c27245ef8a8a 0x26b62aa8ade89cb 0x118a4c9c4d51325) (w 0x131c10244638a9a 0x259e2698966840b 0x267a50fc54d14cd 0xa04022499f843e)) (q (w 0x299e2a287a6808b 0x2ada545c5451249 0x2afa022ca8b008a 0x2ade2c184690ae6) (w 0x2a8c0224abf85be 0x6340258118808b 0x2b5e22d8abe9547 0x226256fcb050bb5)))) (q (q (q (w 0x14ec13c4045808a 0x2a162388a848a77 0x203a582c5930ed5 0x1a308c2f70c22) (w 0x1fa2407c3d1078e 0x84c41f4b0b89c2 0x1f4423488c30ae6 0x20fe22d87ef05ba)) (q (w 0x22ca022c55d0089 0xcca461c5711326 0x18621b4c369071e 0x22b410341018202) (w 0xc4a456c5510ffa 0x2c56005800d000e 0x2c5e29b85310b05 0x189258ccad10b71))) (q (q (w 0xfa43eb4b1b809e 0xa1c3774b1d8186 0x2c862308998963f 0x20d4591c0210801) (w 0x9041844b258662 0x5ca593c2d7157e 0x1d3223bc477010a 0xd0a594c44708ae)) (q (w 0x1c8a595c491099e 0x81a596c44b08ba 0x259c2c142238446 0x15c4458872292cf) (w 0x116c33e48b18a72 0xe3c19a4b2f88a6 0x2cce12b82789663 0x7c259ac0c30e59))))) (q (q (q (q (w 0x341864b37847a 0x2ce6198832b0016 0x247c0068311080d 0x2afa48fc00b000e) (w 0x40ec4b3b83c2 0xb5c4b38b208003 0x320ecc54508c2 0x3b442249678266)) (q (w 0x2afc17a8b26908b 0x15fc12b884885eb 0x95e29d82790b06 0x208a04bc07f012d) (w 0xc34500484987ae 0x2c003800d0622 0x123c505838d07ae 0xbba593c4530f7a))) (q (q (w 0x160c23485730a0e 0x2cf619a8a0085df 0x21523fcc7f904c9 0x6f40f54b3f8a9a) (w 0x15f41828a8883d7 0xa7438c4b41912a 0x27f44ce4b438cde 0x153c27f832509c2)) (q (w 0x112c1f383fe93fb 0x96c1514b458a9e 0x2bf657e86448547 0x153c230819505dd) (w 0x235646a88fc85df 0x23f6322804b0e79 0x2d1e30985af0da5 0x18825a4c0050bcd)))) (q (q (q (w 0x82c2944b4b8ad6 0x3542034b4d8a0e 0x34003800b0622 0x2d3e2a7850b1672) (w 0x3a40598b190fd5 0x1fae143867681d3 0xa1c34740e981d2 0xa1c37a40e981d2)) (q (w 0x2b5456480e916a3 0x103437640e98ad6 0x250414386f70d1e 0x3a40ec8ad51592) (w 0x153c4d9854f0ad6 0x234c25540e9853a 0xbd20ecc0b30316 0x1bb217ac461032a))) (q (q (w 0xa1c0c580b31636 0x2b543f5854f1282 0xbd42b58ac916a2 0x153c4d942f58a9e) (w 0xa7417a80e8881b 0x2c644c80b1081a 0x462074c62d0e1d 0xaf405982f595da)) (q (w 0x13c0598624881b 0x159c49280e88d1f 0x2c605888990a9e 0x3a62a784611335) (w 0x256419f85711671 0xa6c2b58916867f 0x2c644c80b10516 0x22642b586ff0502))))))))) (q (q (q (q (q (q (q (q (w 0x234e149886e8fd7 0x2c444c87eb0b26 0x1fae2ae87908163 0x2c9a48bc00d01a9) (w 0xc5424e499b8356 0x160c29c84f9080e 0x2b438f82b512e2 0x183c229854f15a2)) (q (w 0x247c0038916893b 0x123c505838d07ae 0x153c16b83030f7a 0x992307c99b08a6) (w 0xed429447bd9346 0x22544708a88922f 0x225455b42c98592 0x29844f882069337))) (q (q (w 0x13fc29b8573037e 0x27c444a49a389c6 0x141448f49f18496 0x247e1c6854f0c0a) (w 0x2cf216fc2df035d 0x2986229854f12fe 0x35226ec4dd13b9 0x237c0ac49dd8142)) (q (w 0x2c42b1876e91bf 0x6240de840c8163 0x1ac429b89be956f 0x137c27f89590f82) (w 0x141429c8a608d63 0x183c4dfc9710b06 0x2b3a307c4530a9e 0x183c44c854f124a)))) (q (q (q (w 0x14e45004ac98162 0x34c4b885830bce 0x234c5644acf84d2 0x15ac56148d39132) (w 0x2b0e44c854f124a 0x190a564c5190a51 0x1a5c11e81971506 0x17243428a2703e2)) (q (w 0x6f424e8ab70b72 0x159c39d86c7009e 0x29e42a7892508a6 0x234c561854f124a) (w 0x25a224ec8990162 0xedc04c49698796 0x1e424381af0032 0x282c4b485210bce))) (q (q (w 0x247c30289570796 0x153c567407988a6 0x233c03c452188a6 0x127420482970a42) (w 0x114c2b788d305fa 0x1e644c80b10a9e 0x153c2b785671595 0x15bc275889900f2)) (q (w 0x1e9203cc8990a9e 0x277c50040b189be 0x114c2a78b39169e 0x118c0058310893b) (w 0x280458e87cf0a72 0x118e2298b39093a 0x1e644c80b100f1 0x226403c84bd0f49))))) (q (q (q (q (w 0x1e644c854f1282 0x1e402285670e91 0x14862b586ee893b 0x1d3c3e189250939) (w 0x1e602280790aba 0xbba24ec8cf1159 0x62c33342ef85ae 0x13459b46058d0a)) (q (w 0x233e26a8ada915b 0x14dc16a82d114a9 0x234e27f89590f82 0x81a48fc243040d) (w 0xc941ba4215842a 0x3ec080437589ce 0x2c18984a081f7 0xeac0068b39000e))) (q (q (w 0x2744292838d0d5a 0x40627f854f0496 0x27fa125c33d0c35 0x740e5433d8192) (w 0xdec01983708757 0xf241e980068c37 0x2106176884092af 0x1ed24b4c2030939)) (q (w 0x3418749df81f2 0x289e2a489409403 0x1dea52ac3e50825 0x1dee2a289250ac2) (w 0x1e242c682870e21 0xc0c23447118ef6 0x1e123bdc5050607 0x225a388c7110ab2)))) (q (q (q (w 0x14cc20947898a22 0x1be4388878a912f 0x44e05c81128df3 0xcf6200833d07fd) (w 0x792388c0f904f1 0xfe25a84b3007e 0x219605d898d10c9 0x29c1548147026d)) (q (w 0xf741c6413782c6 0x29e6223879a931b 0x27ea561c98d0e9d 0x1143af866902c6) (w 0x111c24484871586 0x15fc28f87a09587 0x2b3e2b884470a8a 0x2b0e22384871586))) (q (q (w 0x27ec56ac5590ec5 0x1224561807902c6 0x19a456a4163888e 0x58e561807902c6) (w 0x25ba561c9b506b1 0x1d6256dc9fb01f2 0x16443b14b278ab6 0x111c4c28adb0e12)) (q (w 0x2c341ac4adb808a 0x27ec20989b50212 0x2c5c23485070a3e 0xfac3348135028e) (w 0x58c24384890712 0x4ce22385710266 0x4cc0a3c04515a9 0x29e40b18489035e)))))) (q (q (q (q (q (w 0x111c24383e315b6 0x194456885e88267 0x42419d828306be 0x27ec20989b5014e) (w 0xfac33484c30636 0x197433086650ca6 0x1140b18487077a 0x1f2c52f895914f2)) (q (w 0x122409981a70ae2 0x12d21afcadb088e 0x11a428f851b04ea 0x29c09b8109162e) (w 0x19a410089fb136a 0x58c243838907d6 0x20ca0b1c4470912 0x1cdc02584c30636))) (q (q (w 0xd7c0b1863d0eae 0x4cc3e581a714be 0x5dc2b8895907c6 0x111c24383bd0912) (w 0x4ce53c8adb008a 0x121c0b18acf0ebd 0xf740998045088e 0x1bc2100c447090e)) (q (w 0x15141468925128e 0x4844fd435f8ebe 0x114099820106be 0x1f0a099c4470912) (w 0x1d4c09b85830b22 0x26144c6870713f6 0x121c2b8866902c6 0x4de09984470912)))) (q (q (q (w 0x26340b1c0790e85 0x4dc0998447090e 0x4ce223848707ba 0x4de0c681810c61) (w 0x80613785590be5 0x4ca1afc2d512b9 0x15643af413388de 0x1e40998763050e)) (q (w 0x147e1a284128987 0x23dc47688710619 0x1c4c3b4860f138a 0x1d7a2f4c4c307ca) (w 0xa1c2f485f395aa 0x18c62398a708bd3 0x1d3c334c5590ea5 0x1e413d82870bd2))) (q (q (w 0x212c16a83aa8bd3 0xc8428583a108d2 0xa1c3a742d587a2 0x11cc23143ab8cd2) (w 0x1d7c1f2876911ea 0x295451889da9067 0xf943b4846308e6 0xa1c56a883288c7)) (q (w 0x17a41d584c308c6 0x14a21d5c07904f6 0x51c3af44638762 0x51e1d58045050e) (w 0x1a622f4c88f0955 0x20ce179817f050e 0x1b82425c2f11335 0x14343ba827b15a2))))) (q (q (q (q (w 0x147e239851e911f 0x12a437081b704c1 0x1cf418d877504f6 0x160429b85390a3e) (w 0x2af44528315111e 0x16e43ed884b0862 0xa1c56b8a770232 0x29ac0a383ab1066)) (q (w 0x20ce02482f1112a 0x1dd405c817f0c49 0x15142a687c70d32 0xbcc1d580491066) (w 0x61c41d81189067 0x124218845b0d0e 0x174c12f484b8172 0x2e456887750fb6))) (q (q (w 0xa1c13d86e11096 0x218429d45d38756 0x122c0b98583075a 0x1a64343847505ae) (w 0x5dc0bf818701be 0x174c2dc8119022a 0x9ec37080b91096 0x191441980490756)) (q (w 0x4521d6c147050e 0x2b442dc85c911d6 0x1f1c3ba80b9037a 0x20cc1d685350a9a) (w 0xa1c32280490756 0xeb605c87e2822b 0x4542618a81149d 0x220c55e453b850e)))) (q (q (q (w 0x4540d68a810a76 0x1b240a382870986 0x11a208ac2870506 0x123c19c899f060a) (w 0x1dfc39e89090696 0x12f43ba84bf098e 0xc142a688d2860b 0xc42182c4bd0d92)) (q (w 0x147c4a18a311276 0x14ee23983c7068a 0x13043bf827b1409 0xc1455e853b0e7a) (w 0x12f426183ab07e6 0xa0c364866b022a 0x1cf456e8147050e 0x12f41828abd0a76))) (q (q (w 0x130c364866b022a 0xa1c14183ab07e6 0x15643bc4115828e 0x156425586e4860b) (w 0x20841fd86030b5e 0x174c2ac87248ba7 0x156436645d3860a 0x19ba2e9c5d30f8f)) (q (w 0x9ec2e988338ab2 0x10c408a82830756 0x1f8c3a045d388b6 0x454425c5590dca) (w 0xc1413d83ab14be 0xa0c08a87c7022a 0x18c43ef8772860b 0xc1416b81a70986))))))) (q (q (q (q (q (q (w 0x1f1c42581470ba6 0xa0c13d81150756 0x2f405c8a5a9097 0x2b40ad839f0c62) (w 0xb5c3c681a71096 0x130c2e9827b060a 0x2532182c1470756 0x36c1068155020a)) (q (w 0x130c006800714d6 0xeac13d814707e6 0x1e34286850b034e 0x153416b85830ae6) (w 0x55400d807481b7 0x106c082894d02ae 0x11cc24583cd074e 0x143429c857301b6))) (q (q (w 0x1e340d385830a16 0x15340a384c305ae 0x13fc16487c08037 0x16e203ac3050796) (w 0x142c08c84690f0e 0x19bc36688b30c72 0x61c32440db8ab2 0x156406d866f0d16)) (q (w 0xf6424740db94be 0x130c2ac88b3041b 0x1d406d81ad022a 0x9ec00d81150986) (w 0x8041d58283060a 0x16a42e4401b822a 0x1a7423b864880eb 0x16fc08c8179030e)))) (q (q (q (w 0x1d044598603009e 0x36e2ac83f70d16 0x20ac34581790d39 0x80606f81050ab2) (w 0x180c02781791039 0xfdc34587410d3a 0x36c17983058ab2 0x51c26187c70402)) (q (w 0x297c22b8431022a 0xa0c13d801b08b6 0x67c18240db8756 0x297c41980db0f8e) (w 0x9ec00d843108b6 0x6e1d581150506 0x22ca06dc45705a9 0x37c41542018ab2))) (q (q (w 0x8044bb86230862 0x130c13d8a5f01b6 0xeac00d81470506 0x36e0d38177022a) (w 0x192216ac27b1041 0x2b443bc43058ab2 0x4642ac85b90dca 0x9ec3e383050092)) (q (w 0x6b40d380db05aa 0x4541d5828302ee 0xb56239894e81b7 0x130c06d887b0402) (w 0x36e08a81470036 0x294418688ed044d 0x456005800d000e 0x6c22b877b10f5))))) (q (q (q (q (w 0x13e44d284988403 0x2d0426a85810cce 0x13843324305837a 0x9ec52f8653060a) (w 0x14ec22d85390a66 0x25dc1e3851f05aa 0x36c3288201017a 0xeac14181470036)) (q (w 0x1d5a00dc2850986 0x36e361875f098a 0x51e3ae80450e99 0x806209853d0975) (w 0xd62182c1bd0e01 0x208a1cfc3a70016 0x115c00d8abd0abe 0x6ac442829d088e))) (q (q (w 0xa742af8aa08757 0x12242378a0b1476 0x282c00d88490356 0x6ac244846f1476) (w 0x12ee1eb8a5a878f 0x104a1d5c3ab078d 0x1c4a1e3c30f0622 0x2c00684c3861a)) (q (w 0x14361ec8a230e9a 0x28ea2e9c4731341 0x67c4bc463187ae 0x11d4084470188ea) (w 0x15fa3bdc4170ebb 0x4223c3c7d50f9a 0x109423e478d8006 0xc323e3c419082e)))) (q (q (q (w 0x1e5a3e6c10701fe 0x11441ff4797858a 0x7ce26b81f29043 0x1862424c5410825) (w 0x114377484b8b22 0x172c0f848618de2 0x1d422e5c23d009a 0xa1c38380790b1a)) (q (w 0x163438348838ea6 0x129c4cb85a2911f 0x2cfa469c4df0a8e 0x164430448eb89fe) (w 0x142e28584a89287 0x22024a6c58f0e59 0xe44244494f833e 0x227c0a6848e92bb))) (q (q (w 0x26162228488913f 0x634506498d88de 0x1f9e07987e6932f 0xffa4d0c04f1491) (w 0x60c08949a58aae 0x152422a83fe93b7 0x20de41b8872940b 0x26d2506c4731369)) (q (w 0xf8c52749b588de 0x28ee06484049447 0x2192028c051012d 0x16643c94865858a) (w 0x1e261a887889493 0x7f4104821304b9 0x293e2a4892484bb 0x1012538c2870e31)))))) (q (q (q (q (q (w 0xf9430048bf917e 0x15241ae8a79917e 0xa0413586ff0f46 0x1d4c3c886e50f4a) (w 0x152453c87a48f47 0x1ecc0f64a7986ba 0x744266878303ae 0x29e425e80ad0042)) (q (w 0x13c12d81b70f4a 0x2c40e841d78d9a 0x7420f6c25b0042 0x103224fc025093e) (w 0x1154345840d8312 0xa1c38c849f0802 0x75c37f81ed0f4a 0x1b3412d81b7009e))) (q (q (w 0x75c513874083af 0x118452441d78cde 0x6dc538840d0d16 0x289c3a086cd009e) (w 0x1e440eb876f0cde 0x22fc26f8ad283af 0x1d8c1f285490ade 0x289c0eb86ff0ad6)) (q (w 0x2c8a0ebc79104b6 0xc944ff41ed804a 0x64415f82f4881b 0x7b44d981d0899b) (w 0x1e4412d854903ae 0x97457b852483af 0x2672104c2130412 0x11e44fd425d881a)))) (q (q (q (w 0x1ece4ab837a881b 0x75c493828d0dfd 0x254a0ebc7910a92 0x40c30c48bf87ca) (w 0x7e43d240fd81fa 0x1d4c3d181d70f22 0x9840738a4c8207 0x147c45941d78166)) (q (w 0x7e61f287b9088a 0x22ca130c92f146d 0x11cc2378b391042 0x22ca3d1c55307ca) (w 0x1e4c5a2845d13de 0x1dbc4c383250b2a 0x154c081898703f2 0x114c3b741f98ea6))) (q (q (w 0x1c6446a872f0f82 0x251451b47b98ada 0x20863d1845513ba 0x118445989dd134d) (w 0x16543c9838d08ba 0x249e1f288210ede 0x29362ca87c10f25 0x277400483cb1479)) (q (w 0x122424381a701aa 0x249c526876f0f46 0x28f23dcc0210f72 0x27740048419074e) (w 0x1224243814d01aa 0x138c4f847a38f46 0x16543c984ff067e 0x15b43d1876f11aa))))) (q (q (q (q (w 0x1e4c2718100867f 0x20843b788d50b2a 0x1ee410781cb067e 0x1d4c13580210ada) (w 0x982080c1f90206 0x2fc488861907ca 0x40c3a980210202 0x10741d78b388203)) (q (w 0x7e61f28945082e 0x9419fc7cd12dd 0xf940808553080a 0x10621d7c7530206) (w 0x28da1dac3b1076a 0x100c01283af03f2 0x1d4c2a983e5080a 0x22d2080c1030202))) (q (q (w 0xec11541f981fe 0x117c22682088077 0x29620ecc1d90d16 0xebe20282098a9e) (w 0xf9448880250042 0x7340ec81ec8f47 0x19bc45486e503a2 0x37c36687790f46)) (q (w 0x7661f283ae839b 0x22a40e8849f0042 0xd4443541cd839a 0x11442228006875f) (w 0x7e44b741ed83da 0x7343b783af03da 0x7420e6ca3707ca 0x76224fc1011152)))) (q (q (q (w 0x40c24f8021004a 0x11cc20a41d98ea6 0x26da0f6c3e503da 0x314459861908e6) (w 0x26942028451088a 0xf940f681d10aae 0x314130861883db 0x7b401281d107ca)) (q (w 0x40c0e681d90ede 0x20c224fc7530202 0x243422287a38c46 0x155c24f84031352) (w 0x1dbc0f6802503a2 0xf9408181cd03b2 0x10520e6c1010ea6 0x29920ecc3e508de))) (q (q (w 0x2ac09d815b034e 0x83c10882610c32 0x10540e9847503fe 0x9429a855707fa) (w 0x7641f288910f26 0x26a43d1890c83db 0x941f281d903da 0xf943da8a3683b3)) (q (w 0x7b4104890c83db 0x941f281d90ede 0xbea0ecc025067e 0x1bfc0ee82790506) (w 0x1a2c0fe81ff03ae 0x28c37281d30cde 0x186448e80bf0186 0xf940db841706aa)))))))) (q (q (q (q (q (q (q (w 0x28dc34e81d9004a 0x1d4c0818101039a 0xe3c26b89d083a7 0x235451b88d1066a) (w 0x25142f384750ede 0x15b40e98a3711a2 0x40c08081cd004a 0x40c012833f0ea6)) (q (w 0x74e2ab893e8203 0x22ca0ebc4511379 0x8422e81f9134e 0x153c5a2840507fe) (w 0x1cbc38c41d987ca 0x25bc14181d903db 0x1d4c08181cd0202 0x73605982628203))) (q (q (w 0x404081855d0ec5 0x40e1f481d28203 0x27ea0e9c1bd0935 0x11e459c41d988de) (w 0x8261a5822683ff 0x100a113c3271475 0x15145744261889a 0x84051830e84c7)) (q (w 0xbee2848aac8043 0xcfe1c0838908cd 0xd164768345000d 0x1b92195c32b1361) (w 0x151c4d943fd8b1a 0x236117808c88bb 0x1b7a24dc58d0da1 0x1fdc269849f8ad2)))) (q (q (q (w 0xff43684557821a 0x2a0a368c29d07fb 0x155c2b747a38352 0x105a2abc6d10f7e) (w 0x217c23c86d1868a 0x1ee608283e5138a 0x3523fbc3db15e1 0x158437248218006)) (q (w 0x1efe3df89250dbe 0x2c82418c9dd1219 0x11841ff897f0bce 0x158436f486b87ca) (w 0x12ee1e584ba9123 0x296a45ac1a5091d 0x3c24448ed88b2 0x12ea007c885141e))) (q (q (w 0x2476244848f08de 0x249406a89dd0d65 0x15241f286a912fe 0x1efc218843f0dae) (w 0x1efa493c6750aae 0x5e445743fd87fa 0x76425d894f0d1a 0x194a25dc5570ca6)) (q (w 0x18ca457c557022e 0x5e40c3868d0c9e 0x12ec06f88af02ee 0x23b20c3c5570ca6) (w 0x2214007891d08de 0x228436b400f834e 0x10ac49286dd0a92 0x61c2dc87a9093e))))) (q (q (q (q (w 0x1ae4027800f0cea 0x1b3c2ab86530536 0xd74007892707fa 0x1462007c6d507fa) (w 0xc220c3c5230482 0x162c3df43fd858e 0x14b224fc6e50dc2 0x1f640074187830e)) (q (w 0xa6c14389250a62 0x1b9424f86db1122 0x158c36c400f8dc2 0x2cca007c6e5001e) (w 0x2254577449f85da 0x109c2a144bb8482 0x28e05080a3082a 0x2ce4213c50106c5))) (q (q (w 0x18ce082841a8aaf 0x5ba046c3b90119 0x126a1dcc105032a 0x27ea007c7bf001e) (w 0x1642d9449b81e6 0x16ce2ac86e080b3 0x1e22327c24f145d 0xd241ba46538996)) (q (w 0x93c401437580aa 0x3e2b6800e8ceb 0x26e442f80a1061d 0x3c2d9468d94aa) (w 0x16ce0048820801f 0x1aa235cc54907fd 0x1a361f289810d1a 0x2342007c00f0dc9)))) (q (q (q (w 0x6fa367c3270f9a 0x88a0dfc49109a2 0x142111c2a70416 0x226456a405187aa) (w 0x1984059867e854f 0x13462388a4487ab 0x1b5607080e50b41 0xdf6221837d0881)) (q (w 0x169a1a7c34f1465 0x8b413c444184ea 0xd5a221c1e110ee 0xec42d3c00d1126) (w 0x242aa8491096e 0x3236bc3ef07da 0xe6419986db9326 0x2a413384a70946))) (q (q (w 0x14e400285550922 0x2a61f783ed07d2 0x2a413886d70969 0x3fc2d340a98922) (w 0x12dc25a82790762 0x150c15685750012 0x155424882530152 0x128c1cc86da84cf)) (q (w 0x3141358a19094e 0xabc2ba82670882 0x94c24880a90a86 0x259410340a98aaa) (w 0x2a42aa849103c2 0x81c135873084cf 0x155412980a10886 0x9b2135c4910152)))))) (q (q (q (q (q (w 0x15540e284a3042e 0x99c1358ac1042f 0x2a612984910152 0x99e3c785c70f25) (w 0x9b410383f11119 0xd5c50c85030712 0xc0e489ad0946 0x2a34250426b8aaa)) (q (w 0x1ff427f8b0f0b06 0x78c25b803d0886 0x284c2aa8253069e 0x11430f42af8922) (w 0xabe05482af0c0e 0x1c2a1f7c5890c31 0x171a220c58d0b16 0x162c3b545a78aee))) (q (q (w 0x169e13d85a70daf 0x169e2d387eb0ec5 0x21dc28b8357096d 0x286413687fd03c2) (w 0xabc00181c9135a 0xabe2aa82530922 0x99e13d85a704ce 0x21dc0f1826b061d)) (q (w 0x94c24884b50966 0xd3c186426b8152 0x85c25380231432 0x15541298491038a) (w 0x146c24342178152 0x107c1c283330942 0xab42a183f1084a 0xf4140827904ce)))) (q (q (q (w 0x12441a781e3096e 0x9ac054855504a6 0xe162c4872c8667 0x18641f8c60b0502) (w 0x81c15780a90666 0x107c24342af842e 0x146c2a18007084a 0x9b413382ab0a22)) (q (w 0x128c50c8281065e 0xabc0e489ad094e 0x15541298491040e 0xd5a133c21704d6) (w 0x12dc01e830f135a 0x99c0f085170886 0x9ac05482530922 0x9ae2aa896484cf))) (q (q (w 0xf9c59c88130015 0xf413c82ad0a86 0x155412984b106ae 0x124430b826b040e) (w 0x182a135c51104ce 0x78c0e48101070a 0x129c41a830c855b 0x13fc14082ac855f)) (q (w 0x12dc0f182af07e6 0x12442aa80a904d6 0xabc46484a104ce 0x124413584b703c6) (w 0x9ae13380a90aaa 0x78c18781c9055d 0x155424884b50966 0xdc20f1c2670152))))) (q (q (q (q (w 0xc9418784a10a36 0x78c135834f135a 0x2a42aa849104ce 0x12cc1f88af683c7) (w 0xc3c1c1838b161e 0x2a415781c9038a 0x94c0f183e50a86 0x28ca133c5550922)) (q (w 0x1444003426b86aa 0xfc2156c30d065e 0x7241c18af709fe 0x187415684a70942) (w 0x12cc0f08217040e 0x2a42aa8253096e 0x12440f1826b04ce 0x1c30e8b0c855b))) (q (q (w 0xc3c0e484a7065e 0x2a42aa8253042e 0xd44248826b04ce 0x142a054c1e3055a) (w 0x15540e48007065e 0x2a626580a883c7 0x15540e282db04d9 0x197c0228660838b)) (q (w 0x1b0402286c2842f 0x154c59c84a084cf 0x1d3c022875e855b 0xffc22685b2855f) (w 0x1daa197c3e7080a 0x6b42e943338b32 0xe160598a1686ab 0x13fc1b188bb11d5)))) (q (q (q (w 0x10162a9897a87e3 0x1c8a20fc7fb07f1 0x5c2212c44508a2 0x15b41534443825e) (w 0x128e2298b28854f 0x200223cc4790935 0x67423b449b8a9a 0x12c622d899088ef)) (q (w 0x1ac2285c3eb1369 0xf3428645178a8e 0x92e260824a879b 0x18421dcc2f30771) (w 0x14dc461450d8326 0x150e25f81d28a37 0x2bd22d3c54910d5 0x154c19e4611847a))) (q (q (w 0x187605c8922867b 0x1ac633680b90dc5 0x15d416381351081 0xb1e1908426826b) (w 0x149c25a8221007d 0x109e432868a807f 0xeea25ac5890f05 0xc8408a43bb8796)) (q (w 0x12b41048653143a 0xc4450486208a4f 0xf2c3b94575861e 0x3ac53746db87ae) (w 0x38a075c119022e 0x11c02185a514de 0x1c4028404381d6 0x14606189d4808f))))))) (q (q (q (q (q (q (w 0x7240e08369007d 0xd8c42a84910966 0x220201fc5550996 0x24c2071c47512ba) (w 0x222c1e640eb87c6 0x45e0d2845b091e 0x70622d81a51505 0x1d620e4c45b1505)) (q (w 0x1ab444f436980f2 0x1a34354847314a2 0xda4099845b0e26 0x121c1cf8412879b) (w 0x1414528847312ee 0x12ce2f784690a72 0xda4099845b029a 0x282c1eb8a508b4b))) (q (q (w 0x4cc22d85a5091e 0x29c35945a586d2 0x11d424285b102a6 0x54c4e789f482a7) (w 0xe541e8857f0a72 0x4cc2a2845b0726 0x6f458341538702 0xba427586c71596)) (q (w 0x65c05c86970f06 0x2c24247866702ee 0x15bc0e0864308b6 0xb5c38782b50a8a) (w 0xf343a482dd0dbe 0xe5623987328383 0x7040a983cd94a2 0x16941b4813308b6)))) (q (q (q (w 0xda422d81330966 0x104c1e8835882a7 0x14e41c08487139e 0xb5c2c8870e8383) (w 0x54c3bf87830fbe 0xda422d8133079a 0xf36238898482a7 0x12321e8c5690f01)) (q (w 0x225a259c4890722 0xa2c41e45a59586 0x290a2d8c6cb0f26 0x115424445ef898e) (w 0x1e4c146883c8d5b 0x1b762b287928d67 0x1b7e1b883971279 0x1bf2370c2810f7d))) (q (q (w 0xeb437046e58f62 0x16c439f86dd0dfa 0x1b863bb86b30cda 0xc54406882f0495) (w 0x115435484010ec2 0x1e0437180b30d12 0x19b42d889250502 0x1cfc36e86fd0d66)) (q (w 0x1b843a885490eee 0xf64268424b815a 0x123c2448a0b0d36 0x5dc0c0864708aa) (w 0x2adc46d86110d12 0x13c14086e3037a 0x1ddc26386b30cda 0x1d443d8873f0b62))))) (q (q (q (q (w 0x92c36e86fd0dc2 0xf8c22a848e8497 0x2adc3238689034a 0xa0412586e3047a) (w 0x19b42d8873f009e 0x1d443d887770d66 0x117436e86fd0dc2 0x1e4c08288508497)) (q (w 0xb4a1ecc6dd0dfa 0x67402b84d18fe6 0x2142344c3dd1276 0x14cc3c983d90f6e) (w 0xf6612584e90ade 0x1b861a585610f01 0x1b84438893b0c15 0x14cc1ee88f70f26))) (q (q (w 0x13a436e86fd0ade 0x2c6455746e18496 0xf6434d86e10ec2 0x1c5c37186b10eee) (w 0xa1c14084e50ea2 0x1acc33685b1144e 0x92e12586dd0dfa 0x10ba1ecc455131d)) (q (w 0x1aaa34dc1310892 0x8aa359c3e7088a 0x255c1b9435786ae 0x1b8641b81188dbb) (w 0x1d7a371c04f0312 0x1b64398c29311e2 0x1d8a3c4c7090172 0x72433f47b18b1a)))) (q (q (q (w 0x265c0bb81890c7a 0x22a43aa804f0232 0x1d842df83ad0db2 0x20fc33f41c98f62) (w 0x1d840e480ad016a 0x22a43aa81e90f62 0x72624a83ad0db2 0x19fc454883f0ea9)) (q (w 0x2b405c80b50db2 0x1b8233fc49503d2 0xa4c4f546e1809e 0x1b6445487550036) (w 0x21ca3d8c761075a 0x1c243dbc1c90c06 0x19fe3b0867f0f62 0x1b643db87310e11))) (q (q (w 0x10d440f4731875a 0x189c1d280290b42 0x7242f6860306ce 0x1c8405780b70f12) (w 0xa633f831b0eb6 0x2be1a084fb06fd 0x17ea05bca6f0615 0x17e41e2818d047a)) (q (w 0x2dc01584fb0b3e 0x189c1fa83a5015e 0x17b4301861306ce 0x1e2401481c91152) (w 0xeb436c867f0e62 0x131c3ad8721009e 0xcb420040298636 0x2be124891e8057)))))) (q (q (q (q (q (w 0x169205bc197110d 0x5c1a141c98a66 0x214a185c53d13fe 0x11cc4fc432d80de) (w 0x75424f434186a2 0x7be11988e103de 0x160201cc3b30071 0x6c47743678592)) (q (w 0xa46148800e86ff 0xe962a78a2101d1 0xdfe1bf88f30ea9 0x280a147c28f001d) (w 0x1e7c12f43b387ba 0xfd605d83c5857a 0x1d0a168c2d1001d 0x283400540298052))) (q (q (w 0x52c4a444358a16 0x52e041819302e2 0x24ba015c4510055 0x215c3b040f781ee) (w 0x127e2c5866282e3 0x8aa27dc293001d 0x1e9c1a58531050e 0x58614d84d902c2)) (q (w 0x205c2b5858b0dfd 0x15943b1459f850e 0x5c443080450b43 0x1d0a2cfc2870b3e) (w 0x1486143859f0a42 0x14822cfc58b0f01 0x15a437f4521944e 0x17e614385610b4b)))) (q (q (q (w 0x12ac2ee87e51435 0x1d243b887810172 0x11743d289c30bf2 0x13a42b785310fb2) (w 0x1b2a2fcc29b050e 0x270c2fc85fb9016 0x148627d829b0a42 0xe122fcc2870dd9)) (q (w 0x1d022ebc7970bae 0xa1c37686278aca 0x1cea290c5210cff 0x249457f46d98ac2) (w 0x1d0a390c549050e 0x14c42a487490fb2 0x15a433347318ade 0x19bc404856e8eb7))) (q (q (w 0xa74290865d09d2 0x1e261ce81868a43 0x1b7c300834b1625 0x9bc1ee848f09ca) (w 0x15a43b3460189d2 0x1d04300876e8f3f 0x289c29087210c03 0x180640885210c02)) (q (w 0xb540b087891045 0x25e420e83dd09d2 0x1bcc1ee848f108e 0x1484143860105fa) (w 0x18020b0c6010aca 0x5860b085f90aca 0x21140c7819b0c69 0x286c301882b0b7e))))) (q (q (q (q (w 0x5dc05c856b0872 0x17e627c85fc8a43 0x1bc2272c4e50cfd 0x17f62b585a18b42) (w 0x20ac0d3843f0ced 0x2e42908a630de6 0x5c42d085fd0dde 0x58433f89c302ee)) (q (w 0x13e456f81cc8a43 0x69c4b986770b43 0x162c2d245fd837a 0x1bf437b85fd0de6) (w 0x17f618384e90dea 0x39c321819b0d2d 0x17742de8113031e 0x1cc43b880b90956))) (q (q (w 0x1f6420581770ad2 0x44e274856f0a62 0x177407380491259 0x6b425586970c86) (w 0x1dc43b380b9033e 0x44c2b481770e62 0x15bc29887d90816 0x14c43ec85fd09d2)) (q (w 0x270c27485210ade 0x44e27281610cfe 0x69c4b985f90ce5 0x13a418385fb0d8a) (w 0x270c08986cb0d82 0x289c14381610cfe 0x192a089c29b0cfe 0x127c0d389730bf2)))) (q (q (q (w 0x270c3d2866d0cbe 0x197427483070cde 0x13ec0b0829d0226 0x586238869a8227) (w 0x1eea0cdc1a70d59 0xd241b8447188a2 0x5bc1db816c8693 0x9ee13d800e82db)) (q (w 0xede26a834b1275 0x28da24fc0b315a1 0x2c9a255c3dd076e 0x91c17d44e58aba) (w 0x12ae25582a68a43 0x17e6246841d091d 0xd121f7c3ef0c15 0x17ee07f887103b2))) (q (q (w 0x41c28586230015 0x6c2fd83ee8bfb 0x11bc3cd43ef8bfa 0x12ac1f782a68bfb) (w 0x23842848ac887df 0xe041768a6b05e2 0x12d625a87808c03 0x12d2339c01b09aa)) (q (w 0xc413c44b58036 0x241c4388541061a 0x12d41a587b50412 0xf74339852114d6) (w 0x41c07f8382896b 0xfbc153855b096a 0x16243a043ef8956 0xfbc00d84ab8e7e)))))))))) (q (q (q (q (q (w 0x19ce35b800e896b 0x19fe3a0858f0e71 0xac42038b4911bd 0x5642978539085a) (w 0xac625a867e82b3 0xf4c17d84d50c01 0x11f41e4891685f7 0xa9c1a2841a880f)) (q (w 0x14e42b8840704e6 0x238417d82f30b02 0x101e535850705da 0x106a1bfc07906fd) (w 0xd2c13b8af7083a 0xa9c3d784d5118a 0x14cc2ac855b146e 0xbec25a84070a62))) (q (q (w 0x11a415882ed11c2 0xbc444a8a6b0a0e 0xbb603c875484ef 0x29ca178c58f0d99) (w 0xdfa17dc19515ce 0x101e26a851d118a 0x6cc3a180b90bd1 0x85c36180db0eae)) (q (w 0x10a40b2847c81b7 0xd2c25b82750836 0x264c203830901b6 0x2c5c299854f09f2) (w 0x2b84141899b08d2 0x36e142807909aa 0x7bc40280490c81 0xbc436241b38466)))) (q (q (q (w 0x6ce05c80750366 0x6cc32881eb0cc9 0x163c48a41b38466 0x7aa0d9c1b315c6) (w 0x6cc3608747098a 0x147425c81d504ea 0x193c0a483090466 0x13541418ae108ca)) (q (w 0xd2c2118431050a 0x4e20a4c50509f2 0x234423087b9014e 0x23643a241398846) (w 0x245403a88048367 0x297c2ac86cd0ef2 0x59418482330366 0x9d420d847d05f6))) (q (q (w 0x14cc4c984b703aa 0x4e40a485810a62 0xa0c570825b0696 0x108c218828509aa) (w 0x1d642080db06fe 0x108c0ba8105054d 0x36e2328a930362 0x113c10d800703a1)) (q (w 0xd3c04580db02a2 0x14b4298854f07c2 0x141c29084690b02 0x23845398207119e) (w 0x2b8412d828500ea 0x146a03ac4d50506 0x2c3c4c98521145a 0x135403a85370ae2))))) (q (q (q (q (w 0x9ec25a8113146e 0x22203ac2b104ee 0x9e40b3803507c2 0x233c29f82310a56) (w 0x135430b851303c2 0x9041018a73146e 0xd6158827700ea 0x78425c834b06fd)) (q (w 0x225451b84d50a26 0x256201ac0350562 0x1d60df81f307e2 0x1bfc044c58d0dcd) (w 0x36e146866c8117 0x1db209cc275082d 0x2a6c38541498496 0x5962b1870882a3))) (q (q (w 0x5920b3c58d0ea5 0x20e408c41658b1a 0x106429e803a82eb 0x6c61a88473075e) (w 0x6ce14682870cad 0x1cda0dfc4751271 0x1d5c10b8743075a 0xeb438241d184ce)) (q (w 0x22920f0c70d0e0e 0x10e440f41eb8312 0x1aa20f7c5dd0fca 0xeb434141f388c2) (w 0xeb43bb42038cf6 0x99e454800e8463 0xa3439c83ad0cc5 0x1dbc2c6876d1386)))) (q (q (w 0xa1c38587a50e8a 0x10ac3b286f309a6 0xac62c6814884ef 0x1bcc13b828b0d89) (w 0xbc6140800e84ef 0x195a13bc6f304ee 0x220c3a141e183c2 0x10ac2c681e085f7)) (q (w 0x134c140800f0f4a 0xd3e143828d0613 0x42c0b080b7000d 0xacc1db852f0a66) (w 0xc00283dd0f4e 0x2c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,402911604467305548626650698080924291088388),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1474612),(8,128450877253388956818538501),(9,7674638256168252850309),(13,139103321989303),(16,896314743211597958),(20,64685353223780759960363033),(21,1013427027905249413),(26,1139516820878729288),(28,126457260597391),(29,70126220951332925597876375),(31,71939794170730649035915445),(33,1012719580079089380500709834777),(34,16979255381),(35,61964864567030738534408327),(40,1098999269652930707),(44,950370032562618505),(51,2150158270771006118234128973406212),(58,76473561142190687794036905),(59,130302598054029),(60,2072663),(61,389300641935207681905832873525591345864708),(62,15643401971191922327581),(68,864791192537112630),(69,105565331103798),(70,131402243891334),(75,62870046294216368882516103),(78,122608969900183),(81,73752813911220226362613907),(84,127008962437301),(87,12483698833),(88,16711983317),(91,1013424279126270109),(94,981897982155882520),(108,954862087519273109),(109,1135044007576961048),(110,1026937826452086931),(113,1013428127416975519),(116,1139548158973976733),(117,8301823051074750234764),(119,689133764974985270),(122,959379434061930644),(123,1040449725516685447),(125,824246153117728894),(126,968361341193584766),(128,11073994836),(129,117111143178387),(136,10330856742414945779720),(137,16711688264),(138,68010121102126211715899494),(139,9335065929421228744788),(147,3481957),(153,139103322202327),(154,8080543201829485658269),(155,711647910324084761),(156,968389381894627495),(158,116010960257179),(159,544759510679549850211432243333),(163,9335034403677772824780),(164,138555176222816),(165,549708248595942827329437540497),(168,123158188236896),(169,1139537164662710374),(172,2799066147986894791331911815439690567355891852),(175,139105000005820),(176,5050891987616909473374251290648709),(177,139102583947348),(178,117660630114429),(179,116556621840449),(182,7637807818416556556438),(184,16913186940),(186,3136252754899148898312),(189,959382182505652377),(194,711652310518341665),(195,8707908164362255843521),(199,10330613552982870097937),(205,1013431976244813981),(216,70126220946838673497178280),(217,136901479104536),(218,1040449724912705683),(223,1139534415212568733),(224,75868581696523863821312205),(226,9335083925129450070164),(228,9039940546092196282568),(230,11363757328497979400217),(232,5132014195067140420346216924758069),(233,3837377668280903606292),(235,123709353992352),(236,123709756727446),(240,564564738362135384879714967593),(241,76473007717344430653874309),(245,227806659411226725396275953672),(246,138551351033977),(247,11400650843037771669577),(249,9335174015816043831444),(252,968374535333118078),(253,32947139744644019507281964),(255,69219231389185426411004063),(256,8781690632659889864870),(257,564561109960881122918252380185),(258,13134536690777708732457),(259,12483674284),(260,1040455223410761924),(262,1013430876196044945),(266,103916332499085),(267,1139528367697231896),(268,1878047778220187677),(271,1139536614907257008),(273,12819341489),(275,9002970490153102155909),(277,70126220951332925597876358),(280,623990693146725068796143673369),(283,14610298719827592028177),(285,9335079443514820132892),(293,138555177050236),(299,42041784819392908223662170275306504342),(302,574473397090807682966138028164),(304,9002997513400737833108),(305,139104663568484),(307,794676),(309,8560329705974398378119),(315,1121523315841433654),(317,12953509940),(327,12953395252),(328,12953264180),(332,65974992961560),(337,1116992774421545013),(339,1753209),(342,71335183677961896652873934),(343,1139547059529613432),(344,1135044003818635329),(352,11363433064927097757716),(355,1099005318041018569),(356,9335115465172194959549),(357,103915996954781),(360,139101174472756),(361,1044958822098567304),(362,1013428127551529120),(367,626455695291396896018006212752),(368,864795044384989340),(369,1135011022027219100),(370,100059920719903),(374,139103255052384),(375,1139527816666407069),(376,16711606324),(378,18135842811238431282331656),(379,105015642783903),(381,1121513969188003924),(385,1139540462862344353),(386,31133566403654605366173704),(388,5050891980060791135947935385100329),(389,4706086068968265568331064403099785),(390,108311694327940),(391,109411205955716),(392,116008275722372),(393,124804368744580),(401,923348437818286213),(405,1031448024021835924),(406,7674624745370176069774),(407,73752555629771149290963079),(409,1117015861279785025),(410,1026932878649892996),(411,1026937276696404100),(412,71637415128354257066598598),(414,574473397349116151990498689177),(415,1135030266232430748),(416,8523409190181364228249),(417,8560320698775009566884),(418,981902929958609095),(420,8560226112736668975239),(423,75264155567593259250196521),(426,1013428127551463569),(427,4706091024657542326584348369027206),(428,1035941177416278150),(429,1035945575865442438),(431,139102986444973),(433,1099008066954502340),(434,99135754491495030974652441),(435,76473782561670215486791873),(436,139103657705574),(442,69218862422775455957721223),(446,12839492374438441811996),(449,112709740839044),(450,10330415388002196004872),(451,113809252466820),(453,120406322233476),(454,139102919499976),(458,123709823836367),(463,8486484173537817460935),(466,76472675617392213225611412),(469,1139534415212847257),(470,3726625148993387438105),(471,1040455223410835663),(473,69521536626555181174628521),(474,131406069620886),(475,1040449725382860933),(476,67103315957858958371430554),(477,8781663611061588770958),(482,19647332203720034750799892),(483,999917324575228036),(486,1013430326977101983),(488,138553901154359),(490,7895909108658213396501),(492,1013427027636887685),(503,1013420430030463097),(504,76473561142190688398115016),(506,25692072022792769380810781),(510,7121298993149788815517),(512,120960574849172),(514,9224412494277075681458),(516,139102516584605),(518,120410952949910),(527,3136252770294190866452),(530,9150598491986426708088),(531,702630819491651637),(533,16711999717),(538,1013428127752880263),(542,1139536613296603300),(544,123158188253309),(545,67102393593621030745907342),(558,2040037),(561,1062963875161890992),(564,139104060407996),(568,1013427027905683604),(571,8301967182756440096913),(572,120410952949913),(585,15436906723),(587,71636566447463096423882820),(588,13134568225872583925796),(589,9335097462319832735945),(590,139102986346670),(591,15385039450175940304921),(593,1139534415615606868),(594,1062977070777794724),(597,138551887863880),(600,1139534415682314385),(601,123709957972128),(602,1013416031312355400),(605,139103590424753),(609,76472860093849492270399620),(614,309514328670786163637647212552),(616,70125999509340898198814856),(622,8523332621290513440921),(626,15436791929),(633,93096623194273017586163732),(634,1914089222240510020),(635,89464347903039054343864345),(637,16711688244),(638,1135043454063018049),(645,123709756727431),(646,67102135271649454511538321),(647,1121523314164293729),(651,1139547610292125864),(652,131407076245678),(653,9335183031810787975294),(655,1013428127752904905),(659,1040457423105220809),(669,8560302678328783478967),(673,3800484180133484503060),(683,73752998423698609201070285),(698,7932789082711437377590),(706,1387155418501259289),(707,3416445),(718,9335174023512558469308),(719,1135033558458220641),(720,4807240592208833571637136569114649),(721,9187541525778134745284),(722,12214845543),(723,626472923923357118407934222493),(724,229254349103124),(725,269902968788186869195566759980),(726,3726656680787848798228),(727,3547445),(728,138555176222760),(729,810733705035423879),(730,3481873),(734,3514649),(735,3547417),(736,3416349),(737,3514653),(738,3383583),(739,138551351042169),(741,2109551357672841624852033526038545),(742,3481897),(743,3547433),(744,3318109),(745,1013428127551193233),(746,14905446628856040955950),(747,4611924725152235003912),(748,160950945671151468505186172948),(751,127008962560166),(753,9335097462319832858797),(755,1067478469435760772),(756,32644834507255021478117396),(757,3481929),(759,89464237222577361335427080),(760,756685010740740136),(761,16644751446),(762,1026900988382969956),(763,900800198816596040),(764,123709756670112),(765,8302003219252859297939),(766,1013430877136019657),(768,8486439135341782229175),(770,8486204919017993150497),(771,954843394345042004),(772,864771401797632064),(773,1134987379439861884),(775,76472970819349934425776308),(776,31434469571377318393446417),(778,1139531666433941652),(779,1044962122311065775),(780,80273342496894),(781,1044949476249731207),(782,1878047778421514265),(783,963850593599782998),(784,819735405523927094),(785,1013428127551529110),(786,30527332484806378459922440),(787,13422362679),(789,1035908187637710950),(790,126450683093057),(792,1013430876196315289),(793,8191322758108935544991),(796,900803498021822473),(807,869299194304897169),(809,127008962699471),(812,548888),(813,684627416702812184),(820,14228070484),(824,954875284611965093),(825,1139548157161881652),(826,1071986468787331217),(836,8560302670628980400261),(838,1121518367771648213),(839,30528070408617470642593817),(841,7895918079571503816727),(847,1139538264174731440),(848,1391665616876118045),(849,123709957546129),(850,1139534415213011092),(851,139101979811997),(852,1121517267924459668),(853,1031445275242807497),(855,139103590383803),(856,9297969744653746610197),(857,1031448024424554697),(858,118210788761747),(860,1121517267790217412),(863,1008886589873487968),(871,8523364153085176357047),(872,8043748805519661932694),(873,1387164214594281513),(874,14647012049144898576388),(875,1117015861414043768),(876,126457260007496),(877,1026944424730042468),(878,8043685748527271575685),(879,70126110248358183530209478),(880,30528513220547232219209748),(881,250089580302831017678893948948),(882,1135044003617046582),(884,1491011),(885,1040455222470844551),(892,876598),(896,1013428127148810399),(897,1031441426616492168),(904,7932955736241568268441),(905,1139534415213011140),(909,1031448024021803144),(911,1878056573977665577),(913,1117012568181407864),(914,1026930674659663941),(915,1026930674659958889),(916,138546787590209),(918,1116972980930379896),(919,16912425025),(921,123709958095055),(934,981901280825409620),(941,126454038192152),(942,557140423225784329681402740870),(948,1139534415213011077),(953,1026940575633997924),(957,4564094347066658453600804680122502),(958,1878047777884643353),(963,9335115471769801638038),(966,6715326495144419672197),(970,959382182841196677),(971,1387177408263856153),(972,981885336094474395),(973,123709958095049),(974,134702322122872),(975,126458870366263),(976,16980582632),(977,123709823328401),(978,16712007893),(979,136905574113481),(980,3416405),(981,1139538264443338948),(982,73753182891143743537709225),(985,8560271145434071761029),(986,1040449725517078678),(990,1607818055877165076),(992,139103590645948),(993,139104663568468),(994,262470492037476332793191841836),(995,8265109732204750291094),(996,968384434159108228),(997,1139548159443738805),(998,968382234062151812),(999,1031445275242373253),(1000,139102919237789),(1001,67102135271650004401569934),(1002,138003139313814),(1003,1139527817807241364),(1004,75264155684704446714396840),(1005,3416373),(1006,139102986543292),(1007,139101979771037),(1008,1535774206540029981),(1009,3726625148993387438100),(1010,3514709),(1011,1013428126947205273),(1012,1139541563179573456),(1014,1139534415682732237),(1015,1139548159779184797),(1016,131407076188334),(1018,139104060407987),(1019,1139538262832316561),(1020,1337602078234935316),(1022,139100905971886),(1023,1139531116677685405),(1027,123314344747336099095494722),(1030,13134536684180303421481),(1031,1013429776953188485),(1034,9335065910730000933012),(1036,8412616117598292582454),(1037,12885925985),(1038,1950076232515354632),(1042,1139536614907093149),(1043,1261083214357930004),(1044,16712007861),(1046,1139538264443338916),(1048,40546078788255499425032903639398801540),(1049,10201538584),(1053,154487558414356),(1057,1121513960731312182),(1058,819741999438700567),(1059,1121513963482775606),(1060,122060220711091),(1061,657599221734514753),(1062,10330505466592283009046),(1063,89464237222577360865640456),(1068,1098996520874180756),(1069,15436611648),(1070,89464347903039054343880729),(1071,122060220833942),(1073,6715317487940734992405),(1075,2150128559605231334346751075393563),(1076,1013420430366113928),(1078,123709756727494),(1079,139104932593728),(1081,1531279404348022804),(1082,9150553435095270719608),(1084,864796144500588702),(1085,1139534414541824160),(1086,1121524412534521910),(1087,123709957988512),(1088,1013428127618302111),(1090,123709488226464),(1092,123708816752797),(1093,1013430327111319709),(1095,954868682642661460),(1100,2031703),(1101,9261364533069014925476),(1102,136347831435361),(1104,102762421323924269040902169),(1105,1265562078530797588),(1106,27808430103891370167140360),(1107,93091014645392451370721300),(1109,869299739899117598),(1110,89464347903048400192700433),(1112,76473819473160116897390712),(1113,119860593524862),(1114,1013430876397346961),(1115,9150553421901131186296),(1116,1139542110049312935),(1118,1139536614571647133),(1119,1121514519011033236),(1120,626467786025566774630070681732),(1123,9003002018100078477460),(1125,10330505466592283009044),(1126,125359358943332),(1127,127007486189744),(1129,75264081897717705106325636),(1130,16644571233),(1131,136351656697976),(1134,1044962121573064870),(1136,12953534641),(1137,7932955736241568268447),(1138,106114751381520),(1139,7637744768021773295756),(1140,1040449725315408017),(1141,139103724937380),(1146,74961592138865116760277112),(1147,968389382095954055),(1148,6004063715210746853849494853025800),(1149,9335169515514481582200),(1150,9150485859658302169097),(1151,869299194304913553),(1152,136354877866039),(1153,8781690634858913194150),(1154,8560329699926614810760),(1155,1040449725382860936),(1156,1117012568382709880),(1157,16643981367),(1158,73752887671172173986431108),(1159,16644882519),(1160,968358042658701438),(1161,125351037247553),(1163,1062972121566273712),(1164,9297978721614351212598),(1165,105561505669184),(1168,604183655986723406334272274580),(1170,16712106215),(1172,139101979713693),(1173,85770027671580),(1177,981897982155661433),(1178,968391031363379333),(1179,1044947826981871749),(1181,1044949476249747589),(1182,70126110207823587592184006),(1184,16712106185),(1185,7084207323526202384505),(1187,126458199195703),(1188,7674633752569565028492),(1189,117654254436417),(1190,9150242659781672165473),(1192,1035950524204638342),(1193,1121513419298078868),(1194,76473782561643824523026564),(1196,139105000005852),(1197,1044961021591658672),(1199,69521167673658758919274630),(1200,12214845561),(1201,4219219100147671792618166002262152),(1203,75566055071188231870718099),(1204,139102986395829),(1205,118211795796118),(1206,1098999269787607236),(1207,1491065),(1208,1139540463198052540),(1209,1062977070509400240),(1210,12544240884268099248148),(1211,1013430876867518665),(1212,123709957939360),(1214,2213847997219260776468),(1215,1098999269653364869),(1216,1121517267790217349),(1217,27808430103891370167156756),(1219,1031445275377049801),(1220,10330613566177009647636),(1221,12544222866020157857817),(1222,1013430327111753888),(1223,990909029500035205),(1224,1013431976714281105),(1225,127008761307337),(1226,990909029500002437),(1227,10330469437794794242065),(1228,1139540462862344349),(1229,1139544860908855470),(1230,1031441426750709908),(1231,76473118393301974413525168),(1232,84627943648308485461057558),(1233,1139548709803647145),(1234,990909030104334517),(1235,118211594543254),(1237,13134545706772720951337),(1238,8560320698774204096645),(1239,8302034753246813757597),(1244,122060220833927),(1245,11363757346092111798297),(1246,123709823754400),(1247,626471412766127639966902714556),(1248,1139541011276013700),(1249,16980582601),(1250,1139528917520589001),(1251,1139528917520195737),(1252,1044948926493917320),(1253,139101979516989),(1254,8560329692229227577479),(1255,138003609215111),(1257,8449599694788474871961),(1259,999917328669024391),(1260,1031441426146336915),(1261,84628386424209449347653654),(1262,6641530511650326749316),(1263,8523364151435908800665),(1264,138546787590241),(1265,16912425057),(1266,138555109081185),(1267,9187469458837173674137),(1268,7563957791726800871560),(1270,16711852201),(1271,1031442526463713481),(1273,9150634525732254580777),(1275,9335065929424987136153),(1277,122060489285782),(1278,1139536614101950612),(1279,70126147096801536703266948),(1280,8043708269824144621700),(1282,9187491975735597891741),(1283,123153691910240),(1285,123709823770784),(1287,1013431975707672733),(1288,1040455223410417811),(1290,999917328870719511),(1294,1040455223679312073),(1295,1139536614907035805),(1297,123709823656081),(1298,1013430876330533017),(1299,16711852233),(1300,1071984268623061157),(1301,16712106153),(1304,122060220588179),(1306,15436071033),(1307,1884281),(1308,954848886466486293),(1310,67103316016415098771914884),(1311,8707908163811694452869),(1312,8117526773515532419205),(1314,1135026966690889852),(1315,10330316306611035054088),(1316,138546921611329),(1317,1013429776953188478),(1319,16711999701),(1320,1035947774888738918),(1321,954875284611965077),(1323,7859209275848755560580),(1326,8264952076524132671509),(1327,810733705034899477),(1328,76472970819349935096955080),(1331,139104932913353),(1332,1071980419862626473),(1333,106115691372716),(1334,702630817612669013),(1337,869299194305134752),(1338,9150409306713055330424),(1339,9150287705672744869909),(1341,702645113209921557),(1342,1044962122311000230),(1343,9150598491985956544632),(1344,9150598490336890331256),(1345,123709823385745),(1346,9150598493085333971064),(1347,1013430876330262687),(1348,1062963875161702575),(1349,16980582631),(1351,70126184003803232857030790),(1352,1116998269227999352),(1354,27808429928247136207667217),(1355,74959267587872811111186552),(1356,74961702832839809687953528),(1357,123153691705409),(1358,1135043453593067585),(1359,136347831435329),(1361,10330505479785952739345),(1362,6752310067929776644246),(1363,1265558228562255897),(1364,83571272851480),(1365,1932112965323366429),(1366,1062977069167222960),(1367,10330568530181138620436),(1368,100063947268150),(1369,85770296107036),(1370,27808430090378922017587208),(1371,30527775260712291088408584),(1372,138546787393601),(1373,5756068766866458976280),(1374,9335169517714511872120),(1375,1139544860908699805),(1378,136900540088344),(1379,702630816807034901),(1382,1121501870600020032),(1384,1878056573507805204),(1388,1139544860909068476),(1392,1139536613296578748),(1394,76473265998790206305050800),(1397,981897982156275784),(1398,1265544484197007380),(1401,9335178535358992711837),(1403,1076487319165960318),(1404,128108607766600),(1405,83569393803288),(1406,1030041071399455274237604077588),(1408,1139541012484046974),(1409,16980582629),(1410,1117015861414002753),(1412,1013430876397346969),(1413,1139541562978074825),(1415,9335183032362355581100),(1416,15436070967),(1417,15436529790),(1418,124809201172684),(1419,139103456428220),(1420,1265567024185417748),(1421,30528070408617470642561044),(1422,139102516387987),(1423,1121512868400496694),(1424,1139540462392582301),(1426,8560320698775479427205),(1429,1040457422299799716),(1430,9335169515514951745656),(1431,1139534415614607388),(1432,1026935627428962436),(1434,74961259836229473207877752),(1436,1031444175731146949),(1437,76473561142185738045284509),(1441,136897653899288),(1442,139102919499972),(1443,1607840596335435817),(1445,819735405523927127),(1446,1139541561568633005),(1448,1121521664493649974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732400,get4 s2732400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xace22c8449000d 0xd3a1bfc2e90b95 0xd3e13a828d02c2 0x6cc31b843f1529) (w 0xa3452f858d0cf2 0x42c344888f050e 0xd3c18483dd076e 0x1e94140828d050e)) (q (w 0xc00280df09a6 0x1f4093880c8217 0xeb4089407d837a 0x3c0f486550542) (w 0xd3e1ee84d08613 0x122433b83cb0565 0x206404e807d091a 0x48c090834f0dda))) (q (q (w 0x2494298822b0612 0x1bd43778829001e 0x134c3d2842b0216 0x92a085c1e90006) (w 0x1af2085c10b1516 0x92c143828b0b1a 0x222115c10b1516 0x92c11586bb0536)) (q (w 0x1bfc085c10b1516 0xace14586cc8457 0x19ba203c22b0216 0x1de4214c741075a) (w 0x1774555868a885b 0xafc3a0826502c2 0x19bc38c80b9075a 0x1d4c146828704ea)))) (q (q (q (w 0xa0400781bd0f4a 0x1514125877909a6 0x42c1158407124a 0x2bb4557410b8856) (w 0xeb40898719057e 0x1d8c337869d0172 0x7e407780fb037a 0xacc12587790ea6)) (q (w 0x42c3d2842b0a8a 0x3be2698281001e 0x15ba07dc42d0d99 0x3be37f84d301de) (w 0xa6c14983090d75 0x1514125808902c3 0x1e9437780ef0ade 0x10ac37a827709a6))) (q (q (w 0xd5c04e887e83f3 0xf4187834f01e2 0x48449285310076 0x134c0fc829f0246) (w 0x59201dc2770216 0xeb42fb409d850e 0x17d42f886070cb6 0xf404e80ff0696)) (q (w 0x14c42a284b70496 0x3bc08587a50856 0xa342698281001e 0x74201ec2750516) (w 0x15ba04ec00f00f2 0x1af201ec4d3007a 0xf401d40ef83c2 0x163407d403b84ee))))) (q (q (q (q (w 0x274077824b007b 0x1e94146842b05f6 0x134c13b8281001e 0x211a04ec28b050e) (w 0x3c6533824b0b1a 0x192421881771505 0x1044cb83f70232 0x17741bd85bd0fca)) (q (w 0xafc20f8265062a 0x1d4c38c81bd0172 0x92c07882b30ef2 0x10ac04e83dd14ce) (w 0x9dc140800f0f4a 0x59a04ec28709a6 0x92c3da80ef007a 0x2742b787a10a66))) (q (q (w 0x1e9401d828d0856 0x134c13b8281001e 0x92a01dc28b050e 0x2aa4125403d8b1a) (w 0xa3401d81b30f42 0x92a01dc4d304ee 0x299c089808b8116 0x27613b803b06ba)) (q (w 0x3c63d0858d0b61 0x1b9c376800f075a 0x1e94377810d02c2 0x27426986ff0dea) (w 0x134c414803b0856 0xf5c22c8b08813b 0xa74545808a8217 0x9dc01d809d0caa)))) (q (q (q (w 0x22e37f858b0077 0x22e0458a8b0df9 0xa1c40d409d8516 0xec2a2808b02e2) (w 0xec28781388247 0x166407741398116 0xa1c09c84b70696 0xa04007842b051a)) (q (w 0x1524299809d0116 0x48c269803b0a62 0xd2c09c84b68077 0x48c299853109a6) (w 0x1cfc1d680da81df 0x1ddc365875101de 0x10ac2a485450076 0x2740458281001e))) (q (q (w 0xa54007403b924a 0x1d8c2b5803a8117 0x36e2a58924813b 0x1e9a077c2bf1685) (w 0x3bc36941238a62 0x222c08588b281df 0x1dbc0d084d30362 0x27401d826f03de)) (q (w 0x3ec03e868b01de 0x1d0424a831b075a 0x10ac3bc407d83d2 0x2a2c3c9407d80fa) (w 0x23a4459407d80fa 0x39c324869d0ffe 0x3be45289830096 0x2afc58b81db14f9)))))) (q (q (q (q (q (w 0x1a2c3ef80ef0862 0x3be05c82b5057a 0x1a741d187ff1165 0x201c345824d0fee) (w 0x25d44c5864901ce 0x1f9455189890086 0x16143be85dd0b72 0x1d43bc872501de)) (q (w 0x16640c887930a8a 0x1e2c13786e90172 0x1c6426d809d07e6 0x1d0403e86cd0536) (w 0x1f43668ac50076 0x2a0c0d2868a8087 0xfec3248431087e 0x17742dc87e51546))) (q (q (w 0x2e415f85850efa 0x19bc54585b10e32 0x117414f829b0e4a 0x1f436680430ede) (w 0x116c45a40438e82 0x10c06d800e80eb 0x1f614b800e8087 0x1e9c38c85451491)) (q (w 0x43a06dc0430536 0x6342de869d01ce 0x186432485dd1422 0x15402e85850172) (w 0xde415f866f0082 0x1c643c984dd1276 0x287414d8a671496 0xa5400780db0ede)))) (q (q (q (w 0x10c1a584d90076 0x48c3ec405d813a 0x10c01d826f00ba 0x293c3a94043813a) (w 0x15244b640438086 0xec2b2804280bb 0x10e1f382608077 0x24ea04ec25b0541)) (q (w 0x3b434940db901e 0x3be003831081db 0x1d5a05ac0b50dc5 0x69410640298052) (w 0x3be00580ee8217 0x48e05c85b91545 0x2c4201ec7a10079 0x110438b41398076))) (q (q (w 0x42e22c810a82cb 0x183a009c0af0025 0x44c1ae84530a2e 0x2ce41ff41718526) (w 0x6ce1f2851e8363 0x3a0e8c3250679 0x158436340d181a2 0x1fb20f7c6cd0076)) (q (w 0x156436441f987ae 0x3a0f7c6cd03de 0x14bc44d420d84aa 0x9562a985568457) (w 0x3a015c0c90055 0x32c00740c985b2 0x986136800e8197 0x3a06ac25b01a9))))) (q (q (q (q (w 0x30400740cd819a 0x316062800e8183 0x3a134c269001d 0x152c00740d381a6) (w 0x9d62a8800e84db 0x3a13bc555001d 0x9fc007427d84fa 0x94e129800e84ff)) (q (w 0xa92140c2cd001d 0x96c0e5429384b6 0xa5616e800e8397 0x3a14bc2db001d) (w 0xb2c00742a18f3a 0x5ee0bd800e854b 0xb8a159c7fd001d 0x24a400742cb84b6))) (q (q (w 0x37606e800e859b 0x3a16cc795001d 0x274c00742db9172 0xb8e3f7800e85bb) (w 0x3a17dc7cb001d 0x96c4ff430993ee 0xd3e49a800e867b 0x3a1abc825001d)) (q (w 0x102400743f78fa2 0x36612d80d8880f 0x3a170c25b05c1 0x96c52e4409902a) (w 0x10ae12d8a5e883f 0x3a216c25b1181 0x96c12b4441935a 0x11264b4800e84af)))) (q (q (q (w 0x234a227c49d001d 0x96c4ee446584b6 0x12de4d2800e893b 0x20c2081c103001d) (w 0x2a400744d184b6 0x134e12d86b08153 0x3a0f1c1e3001d 0x96c19741c5838a)) (q (w 0x136612d85b2865f 0xc2a007c03f001d 0x96c12e403f84b6 0x74612d81d084bb) (w 0x96e3a7803b0e91 0xe120dcc1b904c9 0x15a4421404b8096 0xc2e01d875905fa))) (q (q (w 0x1404296838f0949 0xe3e01d8946870b 0x69c34344db9086 0x222c54c848e89bb) (w 0x6c2287c2d514fe 0x1cf20d8c3e50aa6 0x11cc21245179196 0x14864c78b348a3b)) (q (w 0x1ae438a85890e31 0xf944e28717063e 0x14ce2b0877e8a63 0xf9418f86b907de) (w 0x11c623886b50696 0x1e4229fc4b50f1d 0x1ae41ae8471096a 0x1a1a238c3e5063e))))))) (q (q (q (q (q (q (w 0xd7425a872d07b2 0xf6614383e511ee 0x6c143835d0a7d 0x172430088f88a7f) (w 0x1240de871f000e 0x1b2425e846f0822 0xa0c16984870c8a 0x147c1a583dd1446)) (q (w 0x265433589870eea 0xd3c162897f0a6a 0x100400a853f07b2 0x23dc1f7872d064e) (w 0x29021a7c28707ca 0xfbc396834f07ba 0xd3e14383e511ee 0xd3e1a784710bf5))) (q (q (w 0x1cbc1ecc4fd0f21 0x271418f85310d72 0xfbe1a783e50bf6 0xd3c29889c50e51) (w 0xf641a785310b2e 0x271418f85310d72 0x1a1a7c34f07ca 0xd3c1f2851f0bfa)) (q (w 0x1624261860a869f 0xd3c30c8a270e5a 0xd3e1f783e511ee 0x1e0c4e285890f01) (w 0x25dc2fe811487df 0x1ae41f7877e822b 0x8241f28115063e 0x295a08ac115063e)))) (q (q (q (w 0x156c08a43ef932a 0x11c646b8790822b 0xf9435c834f022a 0x7643684115863e) (w 0xd3c1f284350212 0x764006434f822a 0x130e08a80a10c46 0x130c1a784750f35)) (q (w 0x25ac08d8868869f 0xf9421a83ef061a 0xd3c05f8995022a 0x1004193830c8237) (w 0x4541f2811b086a 0x27ec053842e869f 0x147c1a7800d08de 0x45408d84030a5e))) (q (q (w 0x24cc52240a787ca 0x114451381b3084a 0x29e0538453088a 0x45622384570689) (w 0x250208dc197141d 0x2704389419784da 0x6ce05389710ed2 0x1c54136c5590e31)) (q (w 0x2af4247434f8076 0x138425043ef910a 0x1eca190c3210a02 0xa34378442f89c2) (w 0x1d7c01d87590ad2 0xc2e185875e888b 0xc2a261c2a70889 0x31c4ce430b854e))))) (q (q (q (q (w 0x276402c8702818f 0x74627081d08a3f 0x14c61c883c901dd 0x7444ec83e70a3e) (w 0xe4c1d380ee83a3 0x154c27387ad06ee 0x1641f3853d064a 0x7460e8851f13b2)) (q (w 0x147c0e8853105b9 0x27320e8c9d907ce 0x14c18742dd899e 0x11921c9c37b06e2) (w 0x1cb4189837700be 0xc940bd89d9061e 0x13842a981d1044e 0x13842a9856e899f))) (q (q (w 0x147c48784448a3f 0x14c16e8377069a 0x133e19284e1099e 0xb741bb834d09c9) (w 0xc9426784e100a6 0x119c02f842c80a7 0xc3c1c5831306ee 0xe4c1c883dd00a6)) (q (w 0x31c355822709c2 0x154c4ec81d102f6 0x13fc1564053864a 0x2792063c467162a) (w 0x25043b5417b944e 0xf740bdc55302f6 0x18fc2eb866283a3 0x7444f1876d0d02)))) (q (q (q (w 0xf841e480c70896 0xdc4020839107ba 0x1384029832506ee 0x2674010840483a3) (w 0x119c010c3e70842 0xcfc1ad8b2b058e 0x27145a280c6844f 0xab64f784e1064a)) (q (w 0xa9c23f859513c2 0xbb622982ec85bb 0xbb40e88553044d 0x54030422785ba) (w 0x123401f81ad133a 0x14c19289510766 0xd3638d83dd09c2 0x2cac4c980171401))) (q (q (w 0x171c0f640178922 0xbb400b834d03db 0x1c6c359845105ba 0x267200bc1d1044e) (w 0xc9402d8015007e 0x89e503876c807f 0xb7400b80a7055a 0x1e3c44e876a802f)) (q (w 0xab4053817a85bb 0xd6a0bdc017014e 0x29a2156c381058e 0xec451481cb03ea) (w 0xd6c1b7803f067e 0x7442708325151e 0x8406341f582f6 0x13840fa8347084a)))))) (q (q (q (q (q (w 0x5c2a981d1055a 0x5c3af807902f6 0x2a7c38a402182f6 0xd6c3c7833f069a) (w 0xc940108b2b087a 0x289c0bd801703a2 0xc8438d8466802f 0x27f412e853d00aa)) (q (w 0xc26c832f133a 0x14c1928553002e 0x2c9406a401789c2 0xffc200853d07d2) (w 0x14c1928553002e 0x2724005401789c2 0xcf4188832100aa 0x1f3c028853d07ce))) (q (q (w 0x1384192855307fe 0xf241ba4021802e 0xfa4077833d0622 0xd22028c4e1064a) (w 0x18202ac00b0792 0xdc41a183e103ee 0x30c187831306ee 0x1540298051133a)) (q (w 0x5c010845f089a 0x10ba028c32509c2 0x842268051007e 0x5e2708325002e) (w 0x3bc02a8441070d 0x3d44ce80430a7a 0x40c270855301a2 0x31a010c325002e)))) (q (q (q (w 0xc441b884b707ba 0x13841878383070e 0x8419280170206 0x1541e9861a8043) (w 0x110429e82d8807f 0xc9401f80208087 0x5e27080170086 0xb74010c9e3044d)) (q (w 0x5c1928b450d66 0x211407686f0802f 0x13842b78016807f 0x9ec38a40178aa6) (w 0x14603c875e8087 0x2a8a029c5690df5 0x3340ad40558172 0xc541fc406180d2))) (q (q (w 0xd62034c0b90942 0xe7a061c86d0a16 0x14e420984870382 0xdb41d08344818f) (w 0xec1c480c2819b 0x34614a84688187 0x22ca076c4570fb9 0x3be09982d510f6)) (q (w 0x270c137896f0f21 0x11602284c281eb 0x3d2002c0050f19 0x1e418540f58aca) (w 0x5dc15a897c8207 0x5ee0cf826f007e 0x114c50584730f82 0x74624e84188383))))) (q (q (q (q (w 0x2b422981c10e65 0xf940bd85828383 0x2b40e08a610a72 0x282c2a7838101ea) (w 0x5dc4be417b88a6 0x70403c83d48383 0xf942c1803f056a 0x67c0bd84030a72)) (q (w 0x153c1378a0b034e 0x74201fc453144a 0x66c2438403074e 0x1984239876907ca) (w 0x153c512803f00f2 0xc6c182403f88a6 0xa6431c845d0cca 0x19ac01d866706aa))) (q (q (w 0xbf432e82170cbe 0x5ee2af803f01ea 0x5ec1d5804502c5 0x268c1b34045807e) (w 0x117415183cb09fe 0x98c022810d04de 0xa6c2b280fa82c7 0x3d40b187470eea)) (q (w 0x3ee022810d007e 0xeb40b1c29b03dd 0x66e2b4825a82f7 0x3ec485862702f6) (w 0x157c022803f01ea 0x1c8c01d8a50807f 0x3ee2378722808b 0x1b6c3a683ad0179)))) (q (q (q (w 0x5ec3b941c187ae 0x5ee01f874d017a 0x115c2828303091d 0x5c40f781c102f6) (w 0x44c515813308ba 0x40c1d5890b0a8a 0x10ac32f403f807e 0x157c01f41039472)) (q (w 0x1d3a0b8c291007f 0x5ee01f84fb0abe 0x3d428287c114c1 0xbec29c82d112e2) (w 0x5ee0bd803f08a6 0x14e423983af018d 0xf1c3ae87d4818f 0x10d4003800d061e))) (q (q (w 0x11a429c80c70a0a 0xb4407a826f05f6 0x31e099803f02e2 0x13ec239855f1579) (w 0x28f20e0c0c7007e 0x2c003800d0212 0x15ec23184128213 0x984147830712aa)) (q (w 0x8341f6827505a2 0x744050841483a3 0x22141e5803f07da 0x31c22b81c10212) (w 0x9bc07a81710266 0x98414789548143 0xe1c4e783531092 0x9d416880a101ae)))))))) (q (q (q (q (q (q (q (w 0x116c0bd83f3007e 0x31c22b81c10212 0x9bc07a81710266 0x13fc14784ee8143) (w 0xd44183852b0a52 0x2840028419076a 0x70408483cb110a 0x13ec0b880f504de)) (q (w 0x31c22b8133007e 0x22142b288b28143 0x115c09980a1033e 0x13ec15740a1818e) (w 0x5ec1f980a1054e 0x114c4df403f807e 0x164433740c78a9e 0x2a9207ac65701af))) (q (q (w 0x245a084c10703be 0x5442c41718752 0x5ee13e81ee802b 0x95a0e0c9190ddd) (w 0x67408780df10f2 0x2a0c17083d502ee 0x8f431e83e300ea 0x172442785ef03aa)) (q (w 0x31c15a871f0b72 0xa4027845305e2 0x137c27487570e6e 0x6c0f787090f42) (w 0x15141c786f10516 0xa62b684450cc2 0xa6014894b0ea9 0x136a03ac08b03dd)))) (q (q (q (w 0x13ac0f740298052 0x74614f81ee8117 0x18820efc4590c61 0x15a437941f58ad2) (w 0x6f43fc85ee83ef 0x5bc03f8a96841b 0x91c10d407f82e6 0x2cb44588582842f)) (q (w 0x1a540c086628437 0x9fc06b4185830a 0x164434e40d78302 0xc404b40d781ae) (w 0x25e2c8876e8063 0x60634c81810cd5 0x89e34381890cd5 0xbc411381891255))) (q (q (w 0x3d4113418984fe 0x62413f82fd05e2 0xbc407a866a8313 0x34207ac2fd04fe) (w 0x18ca123c45b0a0e 0x34005830f08ea 0x14142038007028e 0x34454385390ae2)) (q (w 0x62422d817705c6 0x1434064806084af 0xc4396407f80fe 0x1c44a482a500c2) (w 0x11dc53f807f150a 0xc61f1825304f2 0x239c0b48a7f02ad 0xa940378249065a))))) (q (q (q (q (w 0x1be1f182f905ee 0x1bc0308a750061 0x3ac0388a848063 0xf8c152814b0106) (w 0x29d4221801280c3 0x29fc5428477010a 0x552009c3e308b2 0x4c018812d0182)) (q (w 0x1cbc322806f00c2 0x6340c482f102ee 0x1daa009c25701ea 0x6441788013012e) (w 0x35c0c0401381ea 0x4e13f82f10026 0x1eaa018c3dd1615 0x157c2ba406189c6))) (q (q (w 0x1822037c0790c3e 0x163430c407f9096 0x6c01f86208107 0x3064f681ee812f) (w 0xe92064c0790c3d 0x163c35f40d788c2 0x3ae30c860b012e 0xc34230805d0191)) (q (w 0xe1c1c580eb0e46 0x32207ac60b0706 0x3ac391830d117e 0x182c1c183870716) (w 0x4b406a84fa825b 0x434075872301ea 0x3ae1c1838b070e 0x2f414e806f0e59)))) (q (q (q (w 0xe0c1c5838701d6 0x47420b406f8c16 0x3ae2cd872c817b 0xc3c18680bd10b1) (w 0x324305854f0622 0x1e430540bd8c16 0xffc23080d48193 0x99c07ac54f12a6)) (q (w 0x1afc18880bd01d6 0xc3403786090e26 0x1be064861f0c16 0x182c4e1855f0e59) (w 0x32627681ee817b 0x188430c80351285 0x182c4e1872d017a 0xe2c1c1838715d6))) (q (q (w 0x3ae2ac872c817b 0x187208ec58f0c31 0x25c03f412d8636 0x25e305811d0d7e) (w 0x25c02285690ae9 0x182c1c5806f028e 0x7d208ec3870706 0xeb40a5c1ef0516)) (q (w 0xe2c04b8723008a 0x181c05e83870706 0x11608e865b00de 0x17d2030c06108c9) (w 0x25c3918061008a 0x182c1c5830d0626 0x104a022c3870706 0xbc413386bf0ef6)))))) (q (q (q (q (q (w 0x51c188830f00fa 0xe1c1c1860b0716 0xa2030c04500de 0x64c023406f80f2) (w 0x1e61c08254808f 0xfc204bc45b01a1 0x13c40fd40bd8a9a 0x476053899e81a3)) (q (w 0x16aa051c0a50145 0xa1c0b040a589e2 0x3361b580cc828f 0x56a0aac5890089) (w 0x9140f7415782b2 0x56e27181ee82b3 0x7ba0b0c4e703dd 0xa2c0f7416989ae))) (q (q (w 0x7ee14181ee8313 0x7ba122c24d03dd 0x17c0f7423f847e 0x92614481ee80bf) (w 0x7ba0edc1db03dd 0x70c0f741dd83ba 0x16e02d81ee8387 0x79a0f2c1e903c9)) (q (w 0x7a40e741e783d2 0x72e0f481ca839f 0xa4a0f7c1e904a1 0x7a4151424d83d2) (w 0x2760f4809c84a3 0x7a630c80611299 0x7a435f803f00fd 0x7a6030872d0c16)))) (q (q (q (w 0x186030884b0e59 0x18412ac27b0c11 0x11602281e90c42 0x117439640618b12) (w 0x95e2cb872c83d3 0x72a12ec55b0e59 0x151c2d184a70426 0x18603086188427)) (q (w 0xa4403f41e983d2 0x1fc0aa861880ff 0x18ac14681f480ff 0x1fe03f872d0076) (w 0x11408980830c11 0x1fc32d83ad04ba 0x55626f82128107 0x20c0f4c1e90be9))) (q (q (w 0x17dc10480208107 0x1142bb830d075a 0x20c315803b0e5a 0x52c0f4807f0cb6) (w 0x184396803b0c56 0x184060860680c3 0x1843d286068107 0x182414381f48297)) (q (w 0x13a42fb804f099a 0x5542fa81bd0296 0x35450286bf0106 0xec45f862b015a) (w 0x196c189830d008a 0x18430383e500fe 0x1cb2030c61901d6 0xa1c5a5407f8aba))))) (q (q (q (q (w 0x1fe030861f00fe 0x187c01d85670c55 0x1fc304825700c2 0x1cb41788061808a) (w 0x1cb401d862b03ea 0x952041c55f00ff 0x1fc03080450b2e 0x2412022c0830c42)) (q (w 0x1a842c2406187ba 0x1c5c4e187048107 0xb5c57940eb8226 0xa74387414b8ae2) (w 0x81a0aac03b0cce 0x23520f4c159047e 0x3241bc41f585fa 0x11cc07d405f80be))) (q (q (w 0x1f5c47b852081f7 0x3c2104c3e508c2 0x1c03f40f18116 0x25e4061800d0016) (w 0x84e2b684b3110a 0x115c528847306d1 0x107423f803b0292 0x1d0c23a869084ab)) (q (w 0x1914122852c84af 0x27c016809a84bb 0x84400e81ca805b 0xf5c28084a90742) (w 0x27e1a7870e803b 0xa34379803b0f3d 0x9d622e87648423 0x9f60be88670285)))) (q (q (q (w 0x1272141c95f12d5 0xcc442c428992fe 0x6f43de82048517 0x1e8404e808a851f) (w 0x2afc3fa81088523 0xe5c1cc84d908fa 0x3d448689a7066a 0x2400181071372)) (q (w 0x1e8426f854907ca 0x33c03f4009871a 0xa0a067c1f3163a 0xcc4b540f587ca) (w 0x5600c80148067 0xcb200cc02f0065 0x97a017c2f702d6 0xe9c23140338572))) (q (q (w 0x5ae48b841a8213 0x1bba0f9c5590edd 0x2b8405e425f8ad2 0x132c27f8ae50f82) (w 0xa144b742838976 0x7cc2c7859b0e32 0x189447587788527 0x55a14cc04f146e)) (q (w 0x13fc2f3801f803e 0xb5c590846101ae 0x2b4059868b01d2 0x1a2c177869c81af) (w 0x35a0abc18b0306 0x156c2f487830a36 0x13fc46684c5037a 0x3a43538b2109f2))))))) (q (q (q (q (q (q (w 0x19bc010859b0e32 0x35e0f9858f0526 0x2cc14c803512dd 0x55c08080d70d16) (w 0x84149866f0ea6 0x7cc2c7859b0e32 0x25ba06bc1f304ce 0xea420d415783f6)) (q (w 0x1c6406b81568537 0x35e0f9858f0b36 0x2ab20b5c10902d5 0x55c38c429f8192) (w 0x14a40b485188547 0xab62c78a34854b 0x99c1d6803512c1 0x842cd8719119a))) (q (q (w 0x7cc2c782930cde 0xa0c156403581ae 0x163c2cd8719006a 0x35c1f9802103e6) (w 0x7cc2cd858f0546 0x2c00680448043 0x115c2238007800e 0x20b434f86708017)) (q (w 0xaac29b81e90942 0x153427f87c112b2 0x2f451b400d82b6 0x6ba01ac021001a) (w 0x188c06d805f01fa 0x8fc28c87f1143e 0x3bc09987e9048a 0xd41ee8527043e)))) (q (q (q (w 0xbf4153802102b6 0x144c00740358b22 0x256458781cb0566 0x2f42f180250f82) (w 0x132c24888eb06c6 0xd42a684ff146e 0x244404a81ae801f 0x188c1bc80db01fa)) (q (w 0x89428c87f1143e 0x87c07781330fd2 0x3c1ee852709c2 0x164417e82a70042) (w 0xc0412482e4801f 0xa0434582190bc2 0x7a40bb81a10d3a 0xad424784750466))) (q (q (w 0x3b41eb81f90d3e 0xa9c01081331166 0x13d201ac1690b22 0x21cc29685ff09f2) (w 0x2a8c32483e3048a 0x8405c861d0b72 0x125c295405f8b22 0x144c11f84b90a4a)) (q (w 0xd205ec16903b6 0x113c02f866f072a 0x16440108169017a 0x2b1c1064035854e) (w 0x884388896080bf 0x113c28985290446 0x123c3fa81a100be 0x3b41eb8505056a))))) (q (q (q (q (w 0x1924459804d047a 0x164415387a30266 0xfdc580404d8042 0x2d4345405f812e) (w 0x13433783ad00be 0xe5401085910e82 0x1d041538021006a 0x7744b040358b22)) (q (w 0x21a026c16911ba 0x275c3f382010452 0x11cc1a883bb0d46 0x29ec02781ea80bf) (w 0x2bdc026805f0cde 0x116c223800b0d16 0x28dc01a843108ae 0x843a087250e4e))) (q (q (w 0xd62c88779054e 0x14645a681ef0a51 0x11d408f82de809b 0x148c0fc87870a26) (w 0x24f436f809508d2 0xd2c03083390a5a 0xf740778a3709aa 0x16443a9800f006a)) (q (w 0x3e153802105fa 0x1c1c01f801b0ddd 0x14a44f981e8806b 0x940e540618a46) (w 0x3e007826c810f 0x3c04ac01b12dd 0x6404c400f8042 0xc2406e81af008a)))) (q (q (q (w 0x146411782e1044a 0x11d40a6857300c2 0x7e40eb839b0afe 0x2ce453085e71662) (w 0x153c2b681b3072a 0x29c22986a507ca 0x3c09987130ed2 0x212a04bc021054e)) (q (w 0x2d61f280f7017e 0x5a42898299089d 0x19bc05787f70a52 0x1d0408080b5035e) (w 0x298405683f30b22 0x153c2f3857f0ae6 0x31c247814d02ee 0x2cc424384750d4a))) (q (q (w 0xf9404b83af1672 0x1c4c3b480a70266 0x84153800f08a6 0x25404b84ad013e) (w 0x564296400f8042 0x1cc00e815b0a06 0xffc1d080cb0a7a 0x154c59c832b0a02)) (q (w 0x6841eb802b0f46 0x3c0f6401d83ae 0x1d44118866c8057 0x2560d38a0e80e7) (w 0xff204bc56d04a1 0x1424294409f834e 0x3c25540b587ae 0x31e0eb8006817b)))))) (q (q (q (q (q (w 0xf34065c885000d 0x31a06bc19f01c6 0x1e4a063c885131a 0x1a007c00f0ab2) (w 0x6ac442888b03be 0xa9c334842701b7 0x1624010802b1066 0x31c15340dd801e)) (q (w 0x20cc0d580dd01df 0x25a06ec02b0042 0x55c0154097821a 0x3f404b80dc81fb) (w 0x17b40bf881c812f 0xef41f183650c92 0x140c2ef852d0676 0x27c4558a6b04e2))) (q (q (w 0x124430b826f009e 0xeb43bc84270996 0xac01086690172 0x3c2c480dd146e) (w 0x25c05e80fd0992 0x1a080c02101de 0x1a2a08fc1351112 0x1de4329811f0bae)) (q (w 0x841538669075a 0x2f407e804f146e 0x2394470824101ba 0x25c080800f0b12) (w 0x25e01080ef0056 0x6b434585d70c91 0x3f40278097034e 0x8406e800f0b12)))) (q (q (q (w 0xac13d80bd0056 0xe74003400f92de 0x25e16a85f9091e 0x3c1ae84b512dd) (w 0x276a007c02b0042 0xf5c003402181ce 0x2f620883228057 0xde01b822903cd)) (q (w 0x134206ec3a3000d 0x154c1454005800a 0x1db44e3868081cf 0x256a077c2bf057a) (w 0x29b43a940fd82b6 0x47e16b864e8203 0x55e3a082050ef1 0x214196847b0fa5))) (q (q (w 0x2160c98105079e 0x29cc003812f02d9 0x65416b87ff0d4e 0x1f7c06e87c4825f) (w 0xadc56c82b50576 0x37655f821d056a 0x164c01d81891625 0x2fc07b807e82b3)) (q (w 0x164c080407f87ca 0x3de04587a0817f 0x28e00384930145 0x3d44d389c5130e) (w 0xf9424e84d901aa 0x5b607b81f48203 0x15a40e04195953a 0xec3c08189033f))))) (q (q (q (q (w 0x6542cc808b0f4a 0x1e4391416d82da 0x1ef44d540798ca6 0x11ec0ff4195837a) (w 0x131c03c87748357 0x72e47587748383 0x75e0fa803b0c59 0x2b426f85430ef1)) (q (w 0x17435487a5062a 0x10c42c981db8ea6 0x20b404384a083bb 0x33a043c9590a6e) (w 0x7740fa40098012 0x22067c1d702da 0x260408040099386 0x151401d83e50d52))) (q (q (w 0x15cc2f1820683bb 0x137c4ac82e10a6e 0x270c0ee87470b3a 0x136424e80f483bf) (w 0xf943548981002e 0xec0ef87510eee 0x137c27f808683bf 0x7f448980878a8a)) (q (w 0x7ae2188545157e 0x7ae0f5845d0eed 0x7b64e185930851 0xc541bd80410c49) (w 0x191c27483e10a86 0x1cc0c886110e7e 0x12fc0f684d30cda 0xfcc0f58495037a)))) (q (q (q (w 0x55c06e8b4680e7 0x137c48985930f16 0x10c42a289c30f42 0x43432c84370866) (w 0xa340cf40dd80e6 0x2fc1f9807301ba 0x7d40eb80cf07e6 0x6ca039c16d0b32)) (q (w 0x2fe35280c7029a 0x652067c7650e8e 0xc5419a80ad1396 0xf9402e86a91302) (w 0x2afc0fe80871386 0xdfc12b40dd8a8a 0x1c31d81f9031a 0x17540618395022e))) (q (q (w 0x1d2c3a287350cbe 0x102c0ed84bf01ba 0x33c0de821d1386 0x151455f81fd010e) (w 0x54e0a98766829b 0x54c4f3828d04bd 0x22c2b741578076 0x54c2a28157029a)) (q (w 0x15dc1be85d10076 0x5360a080730862 0x55e2c6845d0ef1 0x12f40d288ad0c85) (w 0x15bc06385cd0e76 0x9943b385db1282 0x2b40ab81bd032a 0x1743548549062a))))))))) (q (q (q (q (q (q (q (q (w 0x30a0abc2bf0076 0x55c0b3416d8bfa 0x2c240b6802a82af 0x3040b3402b872a) (w 0x6543bc415782ae 0x55e0ab8148831b 0x5360398431029a 0x64604383ad0ec9)) (q (w 0x54c0ebc5610edd 0xa340fb41db8076 0x2e4553810e83d7 0x172c174866e83db) (w 0x1994326862f037a 0x1f5406f81ed0cba 0xe8419b800306b2 0x123c31c8177029e))) (q (q (w 0x42c2bf82b51612 0x14143ef83d7016e 0x1e8407b8007097a 0x76c22e83950266) (w 0xec2a283f31386 0x53403984310007 0x96401788e2816f 0x25240f380451462)) (q (w 0x1c0388937008e 0x10341f080850326 0xbe274803b020a 0x16f40c2882706f5) (w 0x177401784e907c2 0x1bcc18a87390c7e 0x654147861104ca 0x9d40de84bf0ad2)))) (q (q (q (w 0xec3b38149057e 0x1bca017c663083e 0xbc023c5690312 0x53405b803b0ece) (w 0x7ac3b3402f80e6 0x1cc108802e810b 0x6f405c8610805f 0x1de4324866f097e)) (q (w 0x1c085858d0f06 0x10c422e839502da 0x1cc05b81490076 0x10c4015802f029a) (w 0x1634589402b805e 0xac017c03b0312 0xae03980b70292 0xb841d085730429))) (q (q (w 0xf5c07683150afe 0x77c00381950a0a 0x28e40998545072a 0xaf417e81dd0cbe) (w 0x3dc05bc1dd0cfa 0x5240ee825b0e8a 0x261c18f80a2829b 0x127406a80f5134e)) (q (w 0x1aa44c0854909b2 0x28e01d83e500ba 0x35605181670299 0x15fc26f85370bc5) (w 0x6441d685070eca 0x3d62a289c30e72 0x3d401d80470ecd 0x1a04331843f0292))))) (q (q (q (q (w 0x2bc05a40478862 0x1342b982070a32 0xf5c076857f05c2 0xec1ca80070a0a) (w 0x524057c1330a8a 0x11e02382fd0862 0x11e023843f1565 0x2d602380f70291)) (q (w 0x2d421f80f10d15 0x1cc21880d5008e 0x2c43b240478056 0x3bc01d8767032a) (w 0x1aa405681d1062a 0x2ba05ac74500ba 0x35605a82b105fa 0xc540568b390319))) (q (q (w 0x174354847308de 0x1d4c3c182bd0d1a 0x2d401d80d50d16 0x1f8c3b240b583a2) (w 0x270c3d0873909be 0x52407b81490176 0xac206ac681087e 0x35417e8431015e)) (q (w 0x1e0c14685a481ab 0x74401d80d501df 0x10c40158047016a 0x2fc27e402b80e6) (w 0xac039876b0e9e 0x1782023c02b0f22 0x191411e83010efa 0xba43ef810b056a)))) (q (q (q (w 0xe5434c81810e46 0x2d633581bf0266 0x1dd439e812d0245 0x19140f480fd053e) (w 0x14141eb810b059e 0x4cc1ca87230fbe 0x27a40c0882681ab 0x694122847501f6)) (q (w 0x2e402a86450962 0x2d406a40f18cd6 0x1dac21880b58cd6 0x13f4015804700e6) (w 0x11e01587910056 0xfbc24483d701f5 0x3f60d083d901eb 0x10c4039876b008e))) (q (q (w 0xbf412640478056 0x914152869e8247 0xb8409180f5035e 0xf641eb850501da) (w 0xbf4239847501f6 0x5361ca8006825b 0xf640a7c1f90266 0x1cc3b58047025a)) (q (w 0x100a0b3c4310056 0x146403041858512 0x742bf807f0ae6 0x1f0c05386a50ed2) (w 0x121423784730e9e 0x53c07d850501ea 0x6dc0de81ca803b 0xbf411e804d0bb2)))))) (q (q (q (q (q (w 0x8cc1fa404d8c8a 0x1fe28c852900c3 0x1fc0b480610a59 0x3e446b40618a0a) (w 0x18405d804c80ff 0x3b417482e1003a 0x6a424286990a0a 0x11cc23a80fb02ee)) (q (w 0xaf417e814f01ea 0x11c218801d8d0e 0x1cc015876b02ce 0xac3c8802b09fa) (w 0x1c1c00482908057 0x169c0cd86ee808f 0x270c0158047050e 0x19f2023c7a109be))) (q (q (w 0x11e21880470146 0x51a026c5650de9 0x18601d83ad0eb6 0xfcc0f08287009a) (w 0x3ac07b89c3008e 0x1e8426f802b0aee 0x1360c5868e808f 0x1ce3a2865f0e8e)) (q (w 0x1cc21d81910cc5 0x50405181e106be 0x1e8407584df008e 0x10c42bb89c301ee) (w 0xa1c0b240478056 0x3d61e886fc80e7 0x3d42c581f70ecd 0x11c015803b00e6)))) (q (q (q (w 0x1ce2b08766808f 0x3d63c084390e91 0x7720b2c2c30371 0x1de41d6875301ba) (w 0x1c643c1835f010e 0x10c42bb803b01d6 0x58c38c40878056 0x21e337802b010e)) (q (w 0x1e9425e81d30ef1 0x2b402e831508ba 0x67a02ec4310d52 0x17401d80f5050e) (w 0xac043871902c6 0xa1c0fb4047808e 0x11c385803b0ece 0x22f438a40478056))) (q (q (w 0x2854426405d8862 0x14ac2df83a9074e 0x12b424c89f30c26 0x1dfc59d8902810f) (w 0x1c8c0c18515010e 0xbbc35388e10d32 0x153c0a583e51336 0x2c8427c82d7162e)) (q (w 0x82439e80e90ae6 0x1743ba81bd0eea 0xac38a876b0862 0x42414d82c880bb) (w 0x15c41988b390f9a 0x13fc25d895909e6 0x1f6c1f284310f82 0x1cf402781190b72))))) (q (q (q (q (w 0x5e0158715002e 0x402043cb1b0e79 0x18541ff897f0d9e 0x5c3ba808701bb) (w 0x174343818b0166 0xf94335876b0862 0x106a00bc0470a9e 0x2ce40d588b70212)) (q (w 0x256427985710662 0x1761f284ff0976 0x5e023801704a1 0x3762a783e501b9) (w 0x1c5407ac1fb11ad 0x5c07a41018056 0x1e4401580470e2a 0x2c640c74017808e))) (q (q (w 0x1bec535811f0c8a 0x1f043ba80f50aca 0x19ac05c843106be 0x1d3c21d868705ae) (w 0x11c38a876b002e 0x5e02387910056 0x11c00b86d70f1d 0x1bea00bc0470f22)) (q (w 0x6c2023c03f0036 0x28f20a5c46f08e6 0x25fc201818509b2 0x4043c8416787ca) (w 0x123c21f84dc8203 0x10c405383dd0e9e 0x59a0b4c0470f1e 0x16840c341858392)))) (q (q (q (w 0x12143ba89f3037a 0x19ac3bf81850296 0x31c34380470f1e 0x1c7c2dc4185872a) (w 0x154c06f8775021e 0x1cf4027816710be 0x59e33586870166 0x4031831d0021)) (q (w 0x176c08780e101ca 0x1c7c0e685b90b92 0x15940e08775037a 0x12b40b3846f0296) (w 0x5dc3c88645030a 0x31c51183950d32 0x2cc162874f01ae 0x1cac2188687087e))) (q (q (w 0x40402780470f1e 0xac38a81690e7a 0x942000c66b002e 0x1e42008c1310772) (w 0x28fa070c77f0ac2 0x259c1b08045062a 0x1a420d852f0676 0x81c04f850304e6)) (q (w 0x4d43d485eb11c2 0x9ac30b85b90b76 0x15940bf86fb0a2e 0x19141f580110d32) (w 0x26bc4c88723077a 0x132c05c804f012a 0x1dd432987910922 0x69c063874f075a))))))) (q (q (q (q (q (q (w 0x3ea034c73d0cd6 0x69c0708069137a 0x1c540b481010002 0x600b802b0862) (w 0x21f2034cabb0cbd 0x6c3d08035028e 0x6f417a401b807e 0x117433e8747058a)) (q (w 0x44c1ae863902ee 0x1a451c8a2302c6 0x28c015801b0496 0x1c1eb848f034e) (w 0x400b839502da 0x10fc10140358862 0x6c1258069006a 0x44c0d3835d0146))) (q (q (w 0x123c22e802b02c6 0xe540b6800707ae 0x216c00b80010862 0x601580010076) (w 0x400bc28508e1 0x2b3200dc02b0e2a 0x43400d8155053a 0x552000c02b0002)) (q (w 0x6e14e810d159a 0x2354015c0f50f21 0xbcc12840358ed6 0x233c3bf403f91fe) (w 0x2afc2b4821b0482 0x11842a782d70df6 0xcd2034c7150412 0x266446380e9003e)))) (q (q (q (w 0x11842a782d70f82 0x414097401f8d4e 0x14ca04ac25105e6 0x1f6c02e844b00f2) (w 0x1e4402781190b72 0x17458d877480bb 0x6ec095806680bb 0x170417a8143028a)) (q (w 0x4642dc87db0582 0x1ac10b40678166 0x145443a8207038e 0x1f043578b2d02d6) (w 0x93c1f284ff0a52 0x1ac24f877480d7 0xf0c3228067056a 0x1bec1de83c1077e))) (q (q (w 0x1a6423585650902 0x1e14000879100ba 0x16fc30685b90e56 0x2cc0c5804f0232) (w 0x1742d4874e80bb 0x13c08c85b90002 0x1e3a02ec0b30316 0x16e43ed805d0f2e)) (q (w 0x62c39e804f0232 0x5436e405d8166 0xd144d38875064e 0x1bec06e844b165a) (w 0x153c4e287910aca 0xf8457e401587ca 0x13fc25d852d0b52 0x16b43ba406789c2))))) (q (q (q (q (w 0x400a874f00ce 0x1a1c38a805d0166 0x2794335876b006a 0x5601a81230ed6) (w 0x1b540ae82370125 0x4a40248063021e 0x1dd40c1808680bb 0x11843e08699015a)) (q (w 0x19ac16b8095003e 0x1c5400a80350ed6 0x104a00fc76b13ca 0x23ec29c810902e2) (w 0x13fc25d87c102be 0x20ec28b406b85ae 0x1dd403589e480f3 0x1c5400f874f075a))) (q (q (w 0xd439e876b002a 0x7e3b581f50cd6 0x47a034c06913c9 0xf8412781a312c6) (w 0x8432280410df6 0x2b442dc818f0232 0x19c34c87750306 0x2e438a8001012a)) (q (w 0x5400f80690e9e 0x2794335876b006a 0x563b581f50ed6 0x26342128a81091d) (w 0x291a00fc1ad06aa 0x238a010c64511fa 0x9e201ac633095e 0xe43198541006e)))) (q (q (q (w 0x188c0ec8006806f 0x26c04686748073 0xac38a402d805a 0x1ea033c2510057) (w 0x34405282eb08da 0x15e4095806300ca 0x50c0a281650066 0x17043ed85870b8a)) (q (w 0x2cc08785b90b6e 0x14740a54033858a 0x125401980df10be 0x1e3c39587850002) (w 0x19ac015804f008e 0x19140bb80d70d32 0x31c0d38687003e 0x172031c0150e2a))) (q (q (w 0x170c0a181450122 0x176c2ee85b50b7a 0x13c0de820d039a 0x1e4202ec2c50166) (w 0x1a1c02e877500c6 0x1a640bb81a70c8a 0x406b80c7003e 0x1e3c335872b0f0a)) (q (w 0xac00a8715008e 0x83c1c2401f8e7a 0xdc1038007006a 0xaa42118799027a) (w 0x11dc0b781730596 0x11d4179803f0916 0x191434c83e3049e 0x12c06f817702f2)))))) (q (q (q (q (q (w 0x16a42dc89a10a2e 0x1c5402380010282 0x1dd405c8067002a 0x1cf400f874f075a) (w 0xda01ac02b0cd6 0x46c0b987230ca6 0x11d417981050022 0x1d3c1d6877500ce)) (q (w 0xac335873d003e 0x1c5401a8687034e 0x20ec0104011802a 0x1d3c05c8001011e) (w 0x4434c866b003e 0xfe32985328043 0x69c28080710059 0x29fa016c24f07c6))) (q (q (w 0xb407d8991007e 0x5438a80210c8a 0x7c3a783ad0eea 0x1a1c015866b0e7a) (w 0x463c88011006a 0x191406f80490065 0x25c28081ad0072 0x1cac3c28001030e)) (q (w 0x14ec24a817907ba 0x149c3bf85690df6 0x1e3c01587010d32 0x543358715008e) (w 0x7e3c8801109c2 0x1b7c4b98307091d 0x15843bf834b15f2 0xd74000857909f2)))) (q (q (q (w 0x1a1c16283dd014e 0x18a43c880470f1e 0x1dd40de81cd0b5e 0x11c3c78687003e) (w 0x5400887150056 0x69c287401f8cd6 0x5438a8011003e 0x134409684148023)) (q (w 0x1f0c1f2876908a6 0x7e00880150e9e 0x86229814b029d 0x16e41e5805504b9) (w 0x1d3c006877d157a 0x4400a84ff0042 0xae0ad873d0cd6 0xb63c8858d0021))) (q (q (w 0x1a1c15e802b07b1 0x1f84450402b8022 0x1e3a019c66b0e7a 0xcc00f802d805a) (w 0x4343802b0eea 0x2fc006401f8022 0x4400a83d908b6 0x228c078400d803e)) (q (w 0x2fc3a780b90636 0x4400a866b0002 0x7c006877507b2 0x1d3a006c73d0022) (w 0x4b40a7401f80f2 0xb400a801108a6 0x1a1c11380b3003e 0x19ac00680110002))))) (q (q (q (q (w 0x1d3c05a8790801b 0x4400a845b017e 0x3600883d9001a 0xdec25283df00ed) (w 0x16c19481c3004e 0x14f447a401f82c2 0x2af401c812d0936 0x34008853b10ea)) (q (w 0x3640b0801f002a 0x7e00a800d014e 0x8cc37d82e70789 0x1d3c05c821f003e) (w 0x89c343866b014e 0x5400687910022 0x1a7c1a2811c803f 0x45436f40278266))) (q (q (w 0x9140d784750f36 0x3241f7801f004e 0x29c00882fd07ba 0x7e0168015001a) (w 0x44335845b01a9 0x5400680a70e9e 0x443c884fd003e 0x3600882fd049a)) (q (w 0x32008c03702e5 0x1e4200ac715002e 0x5e0068453003a 0x7e3b581f50029) (w 0x11c2015cabd0039 0xf62016c00d0492 0x5e00a801f002e 0x160410582e103dd)))) (q (q (q (w 0x269c35185290a72 0x2af407d83b50796 0x13fc3c8801d08ae 0x3e400f82fd04c6) (w 0x2ec1478775001a 0xb43438015057a 0x240437d80170e9e 0x5e00a83d90e7a)) (q (w 0x7455e851100bd 0x3400f80150f22 0x163400a4017802e 0x563c880170f1e) (w 0x1c5400bc28500a5 0x1dac0fa877f001a 0x242402c8906803b 0x6d4079840d0f6a))) (q (q (w 0x1f1c29e89928067 0x11c41a580f913be 0x3400a801d0066 0x1dfc00b800c8067) (w 0x1fc311802a802f 0x13f400a8033001a 0xae3c880170e2a 0x6d437583b70e59)) (q (w 0x5401983dd0056 0x221453f4015801a 0x68400b871501fa 0x5e0068015003a) (w 0xeec100822903c9 0x14441a8847313ae 0xb407e8a7f0682 0x3400f80db0e2a)))))))) (q (q (q (q (q (q (w 0x42006c017002a 0x11440034011820a 0x27200ac4730296 0x2ad200bc26f0142) (w 0x38c1cf401d8172 0x7e0cc87e71102 0x3401d816310b5 0x181434786848057)) (q (w 0xb42d3859e805b 0xec0aa87830ee2 0x342b484df0226 0xeb43a4402d8056) (w 0xec0aa80338ee2 0xeb42b08752806b 0xfe2b48034806f 0x137c089802b005a))) (q (q (w 0x13433b402d801a 0x1bd408986550b4e 0x126015800d050e 0x1bfc024858b0dc9) (w 0xb400684df050e 0x2d441d68b1e8093 0x18432f404b8226 0x1245a8804b009b)) (q (w 0x44c01584df005a 0x20c342402d801a 0x1d242ce82b505ae 0xec3c1859f0076) (w 0x1d6a024c7a50ad2 0x44c01f80490076 0x158437f403f8f4a 0xfc01d82870dee)))) (q (q (q (w 0xb6006802b005a 0x28c241800510bd 0xf9406b80c7034e 0x75c3b340058a92) (w 0x1601d8287000a 0xd401b85610ef1 0xeb43a240358226 0x1401a40378eca)) (q (w 0x134332403f89be 0x44c26f8005007e 0x1e9422e8034800b 0x11740308664806b) (w 0x143d280350cbe 0xac0068113005a 0x16006803b10b6 0x177442f85bd0221))) (q (q (w 0xb62c98b128057 0xfec30185af1375 0x16343a980b90e4a 0x56406080f70292) (w 0xf4331403588ba 0x22c01a866f0b26 0xf62c98004806b 0x1bfc34580091491)) (q (w 0x1de40278569156e 0xec01e87830e82 0x4006803508ba 0x1de201fc00508fe) (w 0x1263a08753075a 0xd422e803f007a 0xf6000800d000a 0x1dc40a98ab70d09))))) (q (q (q (q (w 0x12e22980b6807f 0x15dc1f98765019e 0x340048680809b 0x12e05f804a8013) (w 0xfc0268ab70012 0xa442bb83f30076 0x13c158800d05fa 0x15dc0254009801a)) (q (w 0x1ce4158803f87e6 0x117401d80090e76 0x14000800d006a 0x11540ab4009807a) (w 0x732025c3f3001a 0x1a2c24180b30056 0x5dc0a4804b0146 0x13c063803f037a))) (q (q (w 0x1e0c3a0876f0ef2 0xd422e803b0012 0xf40028001001a 0x1a0c11d80028013) (w 0x172a001c747003a 0x1c17480ed056a 0xe5431d8691026e 0x19f45978117037e)) (q (w 0x67413e8690803b 0xe8c442863b0b86 0x8d411c823d0bba 0x83445384a30632) (w 0xaf405980af032a 0xeb438e801d0282 0x1be40198003037a 0x30c2b78017097a)))) (q (q (q (w 0xbf401d804f006e 0xe2a2803508ba 0xac4001803b0db1 0x117401e80090092) (w 0x14000800d006a 0x264d389208007 0x5e002800315f5 0xfc00ec58d0cd9)) (q (w 0x199c01a80170cc6 0x14001866f0076 0x192a00bc001001a 0x32a015c103114e) (w 0x30c015810b034a 0x22b431785930cc6 0x81430985cf0b5e 0x13040de80170cbe))) (q (q (w 0x199c32e866f0cca 0x422e80350006 0x6002800d0076 0xd74089803b10b5) (w 0x2ae2001c00d0002 0x522002c5991386 0x5e4e18005005e 0x270c0a480a71535)) (q (w 0x7c411989728057 0xb4c24c804109f2 0x176c18a85cd024e 0x12fc05c8265032a) (w 0x1e0c3bc8753037a 0xac0a8845d0b1a 0x5c0028149057e 0x13a44e1803b0006)))))) (q (q (q (q (w 0x34000835d0226 0x195c00e866e8007 0xd7408989c30006 0xb2000c00d0002) (w 0xe146801b0076 0x84423c803b003d 0x49400440178006 0x30c22e80c70242)) (q (w 0xec042854907ca 0x172c35186428013 0x6f415e817d04aa 0x1dc434280af05ce) (w 0x1d9c37b81530d2e 0x15dc14e803b0e76 0x1e8426f84bd051a 0x6a42e9800a803b))) (q (q (w 0x173c45686350f46 0x1bd40de82050c26 0x15a437986ed0dde 0xa3425e84df003a) (w 0x2400d82b10f42 0x3bc0e88003002e 0xa7448d40038076 0x26001835d01d6)) (q (w 0x1600480050005 0x52401d858d1621 0xc002801b1386 0x52400d828d1562) (w 0x400189c3000a 0x22643af4001801a 0xa43b040038002 0x426d40058b1a)))) (q (q (q (w 0x400180050006 0x1a000c0010ec6 0x158c000400587b6 0xc01d8782800f) (w 0x3c0008567000e 0xe229814e8003 0x238a003c4750021 0x41401c400985ee)) (q (w 0x14ec1128518801b 0x5e000807c8023 0x1e3a00dc00100e9 0x39a00ec00f0162) (w 0x843b5401f81a6 0x2c0c00e800f11aa 0x9ec46b4021803a 0x8400780010f22))) (q (w 0x86000802109f6 0xae007878f00a2 0xb600082810d5d 0x74015802100dd) (w 0x860078790803b 0x5200fc001003d 0xac85f03b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,1139534415682789589),(2,119860794867857),(3,4665511346844704976331919615844393),(4,7932924208294994952351),(5,139103322218702),(6,8302003219252859297951),(7,121),(8,591805464962465121927456809137),(9,100609676443681),(10,1031448024156119190),(11,2039961),(12,118211795296391),(13,2039848),(14,15369674876),(15,125908511531141),(16,2031742),(19,9335097460120071250096),(20,139104932773974),(22,16980418747),(24,1139541562978214089),(28,1013428127350202518),(29,2040039),(33,1116993320955412532),(34,9798992004),(35,1139547060267655288),(57,126458870620256),(68,864791192537112630),(84,127008962437172),(94,67405547466815706261233797),(95,1139534415213011101),(97,1121520016971981000),(98,117107988783156),(99,123709488275616),(102,584378126589241337263773245580),(105,117107988668468),(118,139103322087612),(125,9150598493086072537208),(153,139103322202327),(156,16711139383),(159,544759510679549850211432243333),(164,138555176222816),(166,1013430877068910796),(167,1139534415682830551),(175,139105000005820),(181,71334556403085101264928918),(186,3136252754899148898312),(189,12281348136),(192,9150296712871999447073),(203,16711753780),(217,1139534415213011132),(223,1139534415212568733),(226,9335083923479846879284),(231,1026915284114505769),(241,76473007717344430653481012),(252,139103322226893),(265,1121520017173307552),(271,1139536614907257008),(275,9150287705672744706081),(277,1130533264211607716),(291,1139534412393979956),(297,12282388532),(304,9002857882567748780084),(307,794676),(308,12684795956),(315,16443547700),(317,12953509940),(319,12282175540),(330,139100905775156),(331,139100905906228),(336,134698496884788),(345,139100905914420),(358,139101979516980),(365,1139542110049198132),(376,16711606324),(379,105015642783903),(409,1117015861279785025),(418,981902929958609095),(427,1139536614906896436),(503,76473708689113982856069240),(507,139102919041076),(516,9335065901383682261044),(548,139102986395700),(551,139102986289204),(558,2040037),(635,89464347903039054343864345),(637,16711688244),(651,693321382779867144933582512148),(734,3514649),(736,3416349),(742,3481897),(761,16644751446),(785,1013428127551529110),(825,1139548157161881652),(850,1139534415213011092),(880,30528513220547232219209748),(892,876598),(905,1139534415213011140),(963,9335115471769801638038),(973,123709958095049),(980,3416405),(992,139103590645948),(996,968384434159108228),(1007,139101979771037),(1036,8412616117598292582454),(1070,89464347903039054343880729),(1073,6715317487940734992405),(1075,2150128559605231334346751075393563),(1079,139104932593728),(1082,9150553435095270719608),(1106,27808430103891370167140360),(1131,136351656697976),(1157,16643981367),(1159,16644882519),(1184,16712106185),(1196,139105000005852),(1321,954875284611965077),(1328,76472970819349935096955080),(1339,9150287705672744869909),(1348,1062963875161702575),(1352,1116998269227999352),(1410,1117015861414002753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x112015c00f1215 0x5400f80ff020e 0xac37d875f0666 0x1bec021801d001e) (w 0x159c000802b001e 0xac37d80a90efe 0x9ea00ac001001e 0x117400a401d8002)) (q (w 0x7e00082f0802b 0x982017c00109f5 0x406240338002 0xde0008268806b) (w 0x9da01ec00101a5 0x4129403f8002 0x10e00082948083 0xa82024c001052d))) (q (q (w 0x4159404b8002 0x1460008672809b 0xb6a029c0010599 0x413340558002) (w 0x16e000835680b3 0x9fa02ec00107ed 0x4204405f8002 0x18e000844880c3)) (q (w 0x78a032c001089d 0x40e240678002 0x1ae00080a880d3 0x91a037c001032d) (w 0x400940718002 0x6000817a8027 0x1bea015c45d0055 0xae015800f08ba)))) (q (q (q (w 0xaa03ac1490f1d 0x7c3a740778002 0x1e60158015001e 0x2c1203dc05f0055) (w 0x1a03ec021001e 0x1384008400785ee 0xac0358031043e 0x14e41e5816a8023)) (q (w 0x13fc3e0815f0016 0x19c43a82788063 0x15c402a822d0a2a 0x25643e080650a6e) (w 0x219a02ac02b0082 0xfec0a183a3062e 0xbfc02a84310016 0x8f432283e30a52))) (q (q (w 0x1be411982350472 0x1a1c27f872b04de 0x16e43d485c10e7a 0x19ac02d8a770a2e) (w 0x4c008807900f6 0x8aa02ac0770056 0x57c019806794a6 0x13dc15a81b701da)) (q (w 0xfc17480550602 0x130427f8041002a 0x1734035877f0e7a 0x145c2de85e50b76) (w 0x1ec335805b14ee 0xac009801100f2 0x674003403f80ee 0x8f401886450092))))) (q (q (q (q (w 0x41403b806b0466 0x3b403340078056 0x7f4024806900a2 0x13dc0ea81b70012) (w 0xfc34c800710ba 0x145c26085bb0b9a 0x29dc016866b0e7a 0x16c27f807b0022)) (q (w 0x54007877f0f1e 0xac009806b0082 0x8403b807d00f2 0xf3c00240078b1a) (w 0x1c3c840058132 0x17ca003c45d001e 0x1c015806b121e 0x1c52003c02b003e))) (q (q (w 0x1c015800f003a 0x112003c02b003e 0x1daa004c035007a 0x1ca008c00f00b2) (w 0x4602c80110076 0x4e030813f039d 0x1bd4007801f0ee9 0x2a2200ac0070aca)) (q (w 0x134005857d0796 0x5c02f88d68043 0x116c029814c802f 0x199a015c06f0186) (w 0x82016c03b0ac2 0x19aa010c04d0486 0x5e0078017005a 0x1e6a006c1f90019)))) (q (q (q (w 0x116c02187df01f6 0x2041218004805b 0xe6c00481af0032 0x1a940638a61009a) (w 0x4cc1f281b30e26 0x89c3704005800e 0x26086873d14ee 0x1bea00cc86f0e29)) (q (w 0x1f22000c01b0002 0x9c05580cd00da 0x90c09d840f006e 0x141403280630f0e) (w 0xe400580ed03f2 0x2e02081330c46 0xdcc01280230065 0x4cc1ee80ed068a))) (q (q (w 0x1e6c05e80fa8037 0x21d402b801b0042 0xfbc01681af0016 0x1d4025894107ba) (w 0x32005c04108fe 0x250437d800b08ea 0x2e23f80750096 0x13c0ba80ad0025)) (q (w 0x18c39e81810636 0x1c4015805d0e9e 0x43405f845b0086 0x243a7400d800e) (w 0x158437b4009802a 0x14004803b003e 0x11fc03a8015001a 0x43417e800b0002)))))) (q (q (q (w 0x206445240058022 0x218c0bb8431009e 0x84c0a786ed0dde 0x6fc0018009003e) (w 0x4005800508ea 0x11fc03a810d05fa 0x11a000c0070022 0x15940008019005e)) (q (w 0x11fc0078075002e 0xa43af40018022 0x4423f80750002 0x745484001801e) (w 0x3c2b286fb0002 0xbc00f80888007 0x158c2b280010006 0x3c00f87908003))) (w 0x3c09c87908007 0x400180010dfe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732400 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),(R Z2165 u108 108),Z3713⟩,⟨Z332,(R u92 Z1424 92),(R Z2457 u44 44),Z3952⟩,⟨Z555,(R Z1627 u28 28),(R u120 Z2791 120),Z4065⟩,⟨Z783,(R u101 Z1889 101),(R Z3206 u128 128),Z4152⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R u101 Z2310 101),Z3868⟩,⟨(R u65 Z434 65),(R u92 Z1441 92),Z2588,Z3983⟩,⟨(R u92 Z597 92),Z1750,(R u120 Z2898 120),Z4083⟩,⟨Z816,Z1957,Z3321,Z816⟩⟩,⟨⟨Z141,(R u120 Z1217 120),Z2352,Z3910⟩,⟨Z491,Z1517,Z2657,Z4023⟩,⟨Z671,Z1775,(R u121 Z2944 121),(R Z4113 u127 127)⟩,⟨Z924,Z2022,Z3452,Z924⟩⟩,⟨⟨Z188,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2374,Z3930⟩,⟨Z513,Z1547,(R u120 Z2685 120),Z4047⟩,⟨Z749,(R Z1840 u44 44),(R u59 (R u57 Z3010 57) 59),Z4131⟩,⟨Z980,(R u120 Z2056 120),Z3615,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),(R Z2169 u108 108),Z3756⟩,⟨(R Z348 u69 69),(R u92 Z1428 92),(R (R Z2484 u108 108) u128 128),Z3959⟩,⟨Z559,(R Z1656 u128 128),(R u120 Z2795 120),Z4069⟩,⟨Z789,(R u101 Z1895 101),(R u64 Z3265 64),Z4158⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R u101 Z2317 101),Z3879⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2592,Z3995⟩,⟨Z621,Z1754,(R (R u120 Z2909 120) u128 128),Z4090⟩,⟨Z821,(R u101 Z1986 101),Z3331,Z821⟩⟩,⟨⟨Z158,(R u120 Z1224 120),Z2359,(R Z3917 u127 127)⟩,⟨Z500,Z1530,Z2667,Z4031⟩,⟨Z701,Z1798,(R u121 Z2975 121),Z4117⟩,⟨Z929,(R u120 Z2043 120),Z3509,Z929⟩⟩,⟨⟨Z284,(R u92 Z1326 92),Z2389,Z3935⟩,⟨Z519,Z1563,(R u120 Z2690 120),Z4051⟩,⟨Z764,Z1845,(R u59 (R u57 Z3014 57) 59),Z4136⟩,⟨Z989,(R u121 Z2100 121),Z3653,Z989⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1108 85),Z2214,Z3780⟩,⟨Z369,(R u92 Z1432 92),(R u121 Z2516 121),Z3970⟩,⟨(R Z587 u44 44),(R u101 (R u65 Z1703 65) 101),(R u120 Z2838 120),Z4073⟩,⟨Z796,(R u101 Z1933 101),(R u64 Z3271 64),(R Z4166 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),Z1180,Z2329,Z3897⟩,⟨Z469,(R u85 Z1493 85),Z2639,Z4006⟩,⟨Z648,Z1758,(R u121 Z2932 121),(R Z4101 u127 127)⟩,⟨Z825,(R u101 Z1996 101),Z3341,Z825⟩⟩,⟨⟨Z174,Z1229,Z2366,Z3922⟩,⟨Z504,Z1539,Z2677,Z4035⟩,⟨Z712,Z1808,(R u121 Z2979 121),Z4122⟩,⟨(R Z933 u81 81),Z2048,Z3517,(R Z933 u81 81)⟩⟩,⟨⟨Z288,(R u92 Z1372 92),Z2412,Z3941⟩,⟨Z542,Z1584,(R u37 (R u21 Z2710 21) 37),Z4055⟩,⟨Z774,(R Z1865 u108 108),(R u121 Z3137 121),Z4141⟩,⟨(R Z1015 u28 28),Z2112,Z3663,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R (R Z2221 u108 108) u123 123),Z3830⟩,⟨Z402,(R u92 Z1437 92),(R (R Z2563 u49 49) u58 58),Z3978⟩,⟨(R (R Z591 u28 28) u44 44),Z1724,(R Z2858 u127 127),(R Z4078 u127 127)⟩,⟨Z810,(R u101 Z1937 101),(R u64 Z3280 64),Z810⟩⟩,⟨⟨(R u65 Z127 65),Z1193,Z2341,Z3906⟩,⟨Z475,Z1507,(R Z2645 u123 123),Z4017⟩,⟨(R Z666 u69 69),Z1763,(R u121 Z2940 121),Z4105⟩,⟨Z894,(R u101 Z2000 101),Z3433,Z894⟩⟩,⟨⟨Z182,(R u121 Z1277 121),Z2370,Z3926⟩,⟨Z508,Z1543,Z2681,Z4040⟩,⟨Z722,Z1814,(R u59 (R u57 Z3000 57) 59),Z4126⟩,⟨Z962,Z2052,Z3566,Z962⟩⟩,⟨⟨(R Z298 u69 69),(R Z1393 u123 123),Z2421,Z3946⟩,⟨Z548,Z1596,Z2753,Z4059⟩,⟨Z778,(R Z1869 u108 108),(R (R Z3183 u58 58) u61 61),(R Z4147 u127 127)⟩,⟨(R u92 Z1030 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3690,(R u92 Z1030 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R Z2166 u108 108),Z3715⟩,⟨Z334,(R u92 Z1425 92),Z2465,Z3953⟩,⟨Z556,(R u92 Z1644 92),(R u120 Z2792 120),Z4066⟩,⟨Z784,(R u101 Z1890 101),(R Z3207 u128 128),(R Z4153 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R u101 Z2311 101),Z3874⟩,⟨(R u65 Z440 65),(R u92 Z1444 92),Z2589,Z3985⟩,⟨(R u92 Z599 92),Z1751,(R (R u120 Z2906 120) u128 128),Z4084⟩,⟨Z817,Z1958,Z3322,Z817⟩⟩,⟨⟨Z150,(R u120 Z1218 120),Z2355,Z3911⟩,⟨Z492,Z1518,Z2661,Z4024⟩,⟨Z694,Z1791,(R (R u121 Z2945 121) u123 123),Z4114⟩,⟨Z925,Z2029,Z3456,Z925⟩⟩,⟨⟨Z258,(R (R Z1313 u25 25) u58 58),Z2375,Z3931⟩,⟨Z515,Z1551,(R u120 Z2686 120),Z4048⟩,⟨Z751,(R Z1842 u44 44),(R u59 (R u57 Z3011 57) 59),(R Z4132 u127 127)⟩,⟨Z982,(R u120 Z2057 120),Z3616,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),Z2170,Z3763⟩,⟨(R Z349 u69 69),(R u92 Z1429 92),(R Z2485 u128 128),(R Z3960 u127 127)⟩,⟨Z560,(R u37 (R u1 Z1672 1) 37),Z2796,Z4070⟩,⟨Z790,(R u101 Z1898 101),(R u64 Z3267 64),(R Z4160 u127 127)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R u101 Z2320 101),Z3881⟩,⟨Z455,(R u85 Z1482 85),Z2593,Z3997⟩,⟨Z622,Z1755,(R (R u120 Z2910 120) u128 128),Z4097⟩,⟨Z822,(R u101 Z1987 101),Z3334,Z822⟩⟩,⟨⟨Z159,(R u120 Z1226 120),Z2361,Z3918⟩,⟨Z501,Z1532,(R u120 Z2674 120),Z4032⟩,⟨Z705,Z1799,(R u121 Z2976 121),Z4118⟩,⟨(R Z930 u81 81),(R u120 Z2045 120),Z3510,(R Z930 u81 81)⟩⟩,⟨⟨Z285,(R u92 Z1328 92),Z2392,Z3937⟩,⟨Z520,Z1573,(R u120 Z2691 120),Z4052⟩,⟨Z770,Z1847,(R u59 (R u57 Z3015 57) 59),Z4138⟩,⟨(R Z1011 u28 28),(R u121 Z2102 121),Z3656,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R (R Z2217 u108 108) u123 123),Z3783⟩,⟨Z378,(R u92 Z1433 92),(R Z2537 u81 81),Z3971⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u120 Z2839 120),Z4074⟩,⟨Z805,(R u101 Z1934 101),(R u64 Z3274 64),(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2330,Z3901⟩,⟨Z471,Z1496,(R Z2641 u123 123),Z4011⟩,⟨Z651,Z1760,(R u121 Z2933 121),(R Z4102 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3372,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z176,(R u121 Z1265 121),Z2367,Z3923⟩,⟨Z505,Z1540,(R u120 Z2678 120),Z4037⟩,⟨Z719,Z1809,(R u121 Z2980 121),(R Z4123 u127 127)⟩,⟨(R Z934 u81 81),(R u120 Z2049 120),Z3521,(R Z934 u81 81)⟩⟩,⟨⟨(R Z294 u69 69),(R u92 Z1373 92),Z2413,Z3943⟩,⟨Z545,Z1585,(R u101 (R u85 Z2736 85) 101),Z4056⟩,⟨Z775,(R Z1866 u108 108),(R u121 Z3138 121),Z4143⟩,⟨(R u92 Z1020 92),Z2117,Z3665,(R u92 Z1020 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1128,(R Z2222 u123 123),Z3854⟩,⟨Z403,(R u92 Z1438 92),(R (R Z2565 u49 49) u58 58),Z3979⟩,⟨Z593,Z1726,(R u120 Z2888 120),Z4080⟩,⟨Z811,(R u101 Z1938 101),(R u64 Z3283 64),Z811⟩⟩,⟨⟨(R u65 Z128 65),Z1194,Z2342,Z3907⟩,⟨Z478,Z1511,(R Z2646 u123 123),Z4018⟩,⟨(R Z668 u69 69),Z1765,(R u121 Z2941 121),Z4107⟩,⟨Z897,Z2009,Z3436,Z897⟩⟩,⟨⟨Z183,Z1288,Z2371,Z3927⟩,⟨Z509,Z1544,Z2682,Z4041⟩,⟨Z723,Z1817,(R u59 (R u57 Z3001 57) 59),Z4127⟩,⟨Z969,(R u120 Z2053 120),Z3568,Z969⟩⟩,⟨⟨Z305,(R u92 Z1421 92),Z2426,Z3949⟩,⟨Z550,(R Z1603 u127 127),Z2770,Z4062⟩,⟨Z779,(R Z1870 u108 108),Z3192,Z4148⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),Z3708,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R Z2167 u108 108),Z3716⟩,⟨Z335,(R u92 Z1426 92),Z2470,Z3954⟩,⟨Z557,Z1646,(R u120 Z2793 120),Z4067⟩,⟨Z787,(R u101 Z1891 101),(R Z3208 u128 128),Z4156⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R u101 Z2313 101),Z3875⟩,⟨(R u65 Z441 65),(R u92 Z1446 92),Z2590,Z3987⟩,⟨(R u92 Z603 92),Z1752,(R (R u120 Z2907 120) u128 128),Z4086⟩,⟨Z818,(R u37 Z1959 37),Z3327,Z818⟩⟩,⟨⟨Z151,(R u120 Z1221 120),Z2356,Z3915⟩,⟨Z495,Z1519,Z2662,Z4025⟩,⟨Z697,Z1796,(R u121 Z2973 121),Z4115⟩,⟨Z927,(R Z2035 u56 56),Z3460,Z927⟩⟩,⟨⟨Z262,(R (R Z1314 u28 28) u58 58),Z2377,Z3932⟩,⟨Z517,Z1559,Z2687,(R Z4049 u127 127)⟩,⟨Z754,(R Z1843 u44 44),(R u59 (R u57 Z3012 57) 59),Z4133⟩,⟨(R Z983 u81 81),(R u121 Z2093 121),Z3618,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),(R (R Z2192 u41 41) u44 44),Z3764⟩,⟨(R Z352 u69 69),(R u92 Z1430 92),(R (R Z2486 u108 108) u128 128),Z3964⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),Z2797,Z4071⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R u64 Z3268 64),(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1170 85),(R u101 Z2322 101),Z3892⟩,⟨Z459,(R u85 Z1488 85),Z2594,Z4001⟩,⟨Z645,Z1756,(R (R u120 Z2911 120) u128 128),Z4098⟩,⟨Z823,(R u101 Z1988 101),Z3337,Z823⟩⟩,⟨⟨Z160,(R u120 Z1227 120),Z2362,Z3919⟩,⟨Z502,Z1533,Z2675,(R Z4033 u127 127)⟩,⟨Z709,Z1800,(R u121 Z2977 121),Z4119⟩,⟨(R Z931 u81 81),Z2046,Z3512,(R Z931 u81 81)⟩⟩,⟨⟨Z286,Z1339,Z2402,Z3938⟩,⟨Z522,Z1580,(R u120 Z2692 120),Z4053⟩,⟨Z771,Z1850,Z3052,Z4139⟩,⟨(R Z1013 u28 28),(R u121 Z2106 121),Z3660,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1110 85),(R (R Z2219 u108 108) u123 123),Z3810⟩,⟨Z396,(R u92 Z1435 92),Z2541,Z3972⟩,⟨(R (R Z589 u28 28) u44 44),Z1712,(R u120 Z2842 120),Z4076⟩,⟨Z806,(R u101 Z1935 101),(R u64 Z3276 64),Z806⟩⟩,⟨⟨(R u65 Z125 65),Z1187,Z2335,Z3902⟩,⟨Z472,Z1500,(R Z2642 u123 123),Z4013⟩,⟨Z654,Z1761,(R u121 Z2934 121),Z4103⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),Z3395,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z177,(R u121 Z1271 121),Z2368,Z3924⟩,⟨Z506,Z1541,(R u120 Z2679 120),Z4038⟩,⟨Z720,Z1811,(R u121 Z2981 121),Z4124⟩,⟨Z936,Z2050,Z3524,Z936⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1375 92),Z2415,Z3944⟩,⟨Z546,Z1587,(R u101 (R u85 Z2742 85) 101),Z4057⟩,⟨Z776,Z1867,(R u121 Z3150 121),Z4145⟩,⟨Z1027,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3668,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1129,(R u101 Z2304 101),Z3861⟩,⟨Z404,(R u92 Z1439 92),(R Z2567 u58 58),(R Z3980 u127 127)⟩,⟨(R u92 Z594 92),Z1728,(R u120 Z2889 120),Z4081⟩,⟨Z812,(R u101 Z1939 101),(R u64 (R Z3285 u56 56) 64),Z812⟩⟩,⟨⟨(R u65 Z129 65),Z1199,Z2346,Z3908⟩,⟨Z479,Z1512,Z2647,Z4019⟩,⟨(R Z669 u69 69),Z1773,(R u121 Z2942 121),Z4111⟩,⟨Z898,Z2011,Z3437,Z898⟩⟩,⟨⟨Z186,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2372,Z3928⟩,⟨Z511,Z1545,Z2683,Z4042⟩,⟨Z735,Z1818,(R u59 (R u57 Z3002 57) 59),Z4128⟩,⟨Z971,(R u120 Z2054 120),Z3569,Z971⟩⟩,⟨⟨Z308,(R u92 Z1422 92),(R Z2432 u127 127),Z3950⟩,⟨Z551,Z1606,(R Z2776 u56 56),Z4063⟩,⟨Z780,(R u37 Z1875 37),Z3204,Z4149⟩,⟨(R u85 Z1060 85),Z2160,Z3710,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2168,Z3747⟩,⟨(R Z347 u69 69),(R u92 Z1427 92),(R (R Z2482 u108 108) u128 128),Z3958⟩,⟨Z558,(R u92 Z1649 92),(R u120 Z2794 120),Z4068⟩,⟨Z788,(R u101 Z1894 101),(R Z3210 u128 128),Z4157⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R u101 Z2316 101),Z3876⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2591,Z3993⟩,⟨Z619,Z1753,(R u120 Z2908 120),Z4088⟩,⟨Z819,(R u101 Z1985 101),Z3328,Z819⟩⟩,⟨⟨Z156,(R u120 Z1223 120),Z2358,Z3916⟩,⟨Z498,Z1529,Z2663,Z4027⟩,⟨Z700,Z1797,(R u121 Z2974 121),Z4116⟩,⟨Z928,Z2042,Z3500,Z928⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1325 92),Z2379,Z3933⟩,⟨Z518,Z1560,Z2689,Z4050⟩,⟨Z755,(R Z1844 u44 44),(R u59 (R u57 Z3013 57) 59),Z4134⟩,⟨(R Z985 u81 81),(R u121 Z2096 121),Z3651,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1107 85),Z2207,Z3776⟩,⟨Z353,(R u92 Z1431 92),(R (R Z2487 u108 108) u128 128),Z3965⟩,⟨(R Z586 u28 28),(R u101 (R u65 Z1698 65) 101),Z2804,Z4072⟩,⟨Z795,(R u101 Z1932 101),(R u64 Z3270 64),Z4165⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2325,Z3895⟩,⟨Z463,(R u85 Z1490 85),Z2630,Z4003⟩,⟨Z647,Z1757,(R u121 Z2931 121),Z4100⟩,⟨Z824,(R u101 Z1995 101),Z3339,Z824⟩⟩,⟨⟨Z161,(R u120 Z1228 120),Z2365,Z3920⟩,⟨Z503,Z1536,Z2676,Z4034⟩,⟨Z711,Z1801,(R u121 Z2978 121),Z4121⟩,⟨(R Z932 u81 81),(R u120 Z2047 120),Z3515,(R Z932 u81 81)⟩⟩,⟨⟨Z287,Z1341,Z2409,(R Z3939 u127 127)⟩,⟨Z541,Z1582,Z2697,Z4054⟩,⟨Z773,Z1851,(R (R (R Z3099 u108 108) u123 123) u128 128),(R Z4140 u127 127)⟩,⟨(R Z1014 u28 28),(R u121 Z2109 121),Z3661,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R (R Z2220 u108 108) u123 123),Z3816⟩,⟨Z401,(R u92 Z1436 92),(R (R Z2562 u49 49) u58 58),Z3974⟩,⟨(R (R Z590 u28 28) u44 44),Z1723,Z2851,Z4077⟩,⟨Z807,(R u101 Z1936 101),(R u64 Z3277 64),Z807⟩⟩,⟨⟨(R u65 Z126 65),Z1188,Z2340,Z3903⟩,⟨Z474,Z1501,(R Z2644 u123 123),(R Z4015 u127 127)⟩,⟨(R Z665 u69 69),Z1762,(R u121 Z2939 121),Z4104⟩,⟨Z883,(R u101 Z1999 101),Z3432,Z883⟩⟩,⟨⟨Z180,(R u121 Z1274 121),Z2369,Z3925⟩,⟨Z507,Z1542,(R u120 Z2680 120),Z4039⟩,⟨Z721,Z1813,(R u121 Z2982 121),Z4125⟩,⟨Z945,(R u120 Z2051 120),Z3564,Z945⟩⟩,⟨⟨(R Z297 u69 69),Z1384,Z2417,Z3945⟩,⟨Z547,Z1591,(R u101 (R u85 Z2745 85) 101),Z4058⟩,⟨Z777,(R Z1868 u108 108),Z3158,Z4146⟩,⟨(R u92 Z1029 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3670,(R u92 Z1029 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1130 21),(R u101 Z2307 101),Z3866⟩,⟨Z405,(R u92 Z1440 92),Z2583,Z3981⟩,⟨Z596,Z1749,(R u120 Z2897 120),Z4082⟩,⟨Z813,(R u101 Z1941 101),Z3319,Z813⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1215 120),Z2348,Z3909⟩,⟨Z489,Z1513,Z2651,Z4021⟩,⟨(R Z670 u69 69),Z1774,(R u121 Z2943 121),Z4112⟩,⟨Z922,Z2016,Z3439,Z922⟩⟩,⟨⟨Z187,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2373,Z3929⟩,⟨Z512,Z1546,(R u120 Z2684 120),Z4043⟩,⟨Z747,(R Z1839 u44 44),(R u59 (R u57 Z3003 57) 59),Z4130⟩,⟨Z979,Z2055,Z3570,Z979⟩⟩,⟨⟨Z331,(R u92 Z1423 92),Z2435,Z3951⟩,⟨Z554,(R u64 Z1621 64),(R u120 Z2790 120),(R Z4064 u127 127)⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),(R Z3205 u128 128),Z4151⟩,⟨(R u85 Z1062 85),(R Z2164 u108 108),Z3712,(R u85 Z1062 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
