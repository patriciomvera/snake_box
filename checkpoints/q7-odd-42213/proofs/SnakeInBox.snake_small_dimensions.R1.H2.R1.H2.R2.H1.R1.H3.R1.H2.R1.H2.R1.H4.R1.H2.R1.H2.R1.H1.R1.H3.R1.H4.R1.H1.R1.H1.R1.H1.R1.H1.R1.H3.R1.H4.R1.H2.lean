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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 1597507) (lf 128108608413863)) (node (node (lf 7379454317793767399558) (lf 123155906297886) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15637749925) (lf 1044949476249731208) (lf 16040960209)) (node (node (lf 117108525670547) (lf 13087801408) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 123709085524113) (lf 16779034814)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 139103322218653) (lf 3359031))) (node (node (node (lf 13221568645) (lf 126453501706256) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773784) (lf 112713432342661) (lf 136904835916005)) (node (node (lf 9961593105863934074886) (lf 15301640227) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3020201997) (lf 6241787981) (lf 2056419)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 9002857884217955877012) (lf 121510330671253) (lf 3416479)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 15101321435) (lf 3408201))) (node (node (node (lf 10134610055) (lf 125354526933016) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 47833655336967) (lf 15638012073)) (node (node (lf 97317584773257) (lf 11275165736) (lf 97317584773257) (lf 97317584773257)) (lf 4228259887) (lf 15906480269) (lf 16443416757)) (node (node (lf 100615985488007) (lf 125357748158536) (lf 100615985488007) (lf 100615985488007)) (lf 12953510041) (lf 14967087323) (lf 3522841)) (node (lf 105014032031895) (lf 35738356244535) (lf 1843297) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298439) (lf 8486466154191170060422) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 53331750412361) (lf 2072701)) (node (node (lf 10805780617) (lf 126458199326806) (lf 10805780617) (lf 10805780617)) (lf 1116998272919437464) (lf 68725987057741) (lf 3424553)) (node (lf 35736342749201) (lf 105015642808479) (lf 1603340847951945796) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 1630403) (lf 1044962122311188646)) (node (node (lf 24740957921293) (lf 15771877406) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 15906709713)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 837769598330101906) (lf 14698586323) (lf 8389599297)) (node (node (lf 85837127537679366701088780) (lf 16643981419) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977645) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 125908377247941) (lf 15638257865)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 7315497029) (lf 1859763)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 12819292339) (lf 1098995421161226388) (lf 3178761)) (node (lf 17044242358287) (lf 106115557073053) (lf 123710025162911) (lf 3539273))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 1026919682362613892) (lf 118211393167559) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 14027448519) (lf 843863)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711606425) (lf 16846151899) (lf 3490077)) (node (lf 7010483411371519295630) (lf 35738356146207) (lf 123710025212113) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 10469859356) (lf 110511187370119) (lf 110511187370119)) (lf 1384489) (lf 12101424440460528091144) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 13087719478) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783057) (lf 123709085573321) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 105181121531399715726917660) (lf 3162411)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 13134568226422339960868) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 55530505183301) (lf 57731273498697)) (node (node (lf 95118293082253) (lf 12080021539) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 1925325) (lf 1071986469257216176)) (node (node (lf 117108525670533) (lf 15772155968) (lf 117108525670533) (lf 117108525670533)) (lf 169328817643540) (lf 14698569875) (lf 3162371)) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3522881))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 55528088969221) (lf 7822338331541218279556) (lf 128108608430249)) (node (node (lf 783713206245908614) (lf 11274838056) (lf 783713206245908614) (lf 783713206245908614)) (lf 11611185293) (lf 14832771277) (lf 16712114405)) (node (node (lf 100615582834835) (lf 1597547) (lf 100615582834835) (lf 100615582834835)) (lf 12282290327) (lf 1540282755446259734) (lf 3211535)) (node (lf 52231030431759) (lf 139100905971885) (lf 14967070935) (lf 3260747))) (node (node (node (lf 22541129293831) (lf 92369446043676) (lf 22541129293831) (lf 22541129293831)) (lf 30239321546759) (lf 118210990497927) (lf 1941613)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 14966972615) (lf 16712114409)) (node (node (lf 1261025489527685140) (lf 125358553464916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148088985) (lf 9224371956933029675162) (lf 3440927)) (node (lf 1318945) (lf 106115691372719) (lf 123709958095056) (lf 3408225))) (node (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (lf 10920940888539839889416) (lf 128106595147973) (lf 16040911023)) (node (node (lf 29138736029701) (lf 123157516910646) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 14027448465) (lf 1139548161054703804)) (node (node (lf 10404368998033204142098) (lf 15772418144) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107355) (lf 139103053766869) (lf 3178801)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 8707908163813707907236) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (lf 123708011454617) (lf 97926090784102505085681668) (lf 66527500738601)) (node (node (lf 112711552966797) (lf 13422362659) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 1794243) (lf 2056437)) (node (node (lf 7822122132367603810436) (lf 13423370312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170901) (lf 186923151433748) (lf 3252619)) (node (lf 121508719763613) (lf 106115557187741) (lf 52232909938719) (lf 3211591))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (lf 125905692598437) (lf 1630279) (lf 136904835899593)) (node (node (lf 26939175837705) (lf 117659019165736) (lf 26939175837705) (lf 26939175837705)) (lf 15906218125) (lf 15906480325) (lf 16980549845)) (node (node (lf 118209782161559) (lf 16913031292) (lf 118209782161559) (lf 118209782161559)) (lf 12282405033) (lf 118211594469526) (lf 3408153)) (node (lf 88521357615255) (lf 9298023808194401697948) (lf 122609976598687) (lf 3293521))) (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 127007486173319) (lf 15906676941)) (node (node (lf 10403111059) (lf 125356405981236) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14966972559) (lf 16980598971)) (node (node (lf 10268893333) (lf 136353669906516) (lf 10268893333) (lf 10268893333)) (lf 16711688361) (lf 68725718605909) (lf 3309861)) (node (lf 53328528793629) (lf 12953575583) (lf 123709823778976) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 13087522846) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 936859236700815496) (lf 16040911055)) (node (node (lf 46732801187861) (lf 15772074038) (lf 46732801187861) (lf 46732801187861)) (lf 11879653521) (lf 15101206733) (lf 16846151871)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 139103322218709) (lf 3424565)) (node (lf 53330676293649) (lf 12953559217) (lf 1892455) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3342721) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 565315) (lf 131407143297191)) (node (node (lf 7379454317793767399556) (lf 125354929586206) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879653513) (lf 647245) (lf 16040960177)) (node (node (lf 117110136283283) (lf 109964048269376) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 14027399313) (lf 15973728446)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 139103053717709) (lf 3424567))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 303139) (lf 125908377215173) (lf 128108608659657)) (node (node (lf 87420906365063) (lf 15435874339) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 7315529805) (lf 2056403)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 1098999269653364932) (lf 3514795)) (node (lf 8117414155484147122316) (lf 106115557138605) (lf 123710025195679) (lf 3424585))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 56629748359175) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719375) (lf 8707854109071898083468) (lf 991335)) (node (node (lf 118208171532423) (lf 126457259802696) (lf 118208171532423) (lf 118208171532423)) (lf 16711688375) (lf 14832853203) (lf 3244315)) (node (lf 122606218076311) (lf 35738356244511) (lf 6510338129) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 123155772080156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 819750800968704134) (lf 8486466157489704943750) (lf 139104127590605)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 53331750395977) (lf 8389501021)) (node (node (lf 720660063086346376) (lf 14362173526) (lf 720660063086346376) (lf 720660063086346376)) (lf 1116992775226982552) (lf 68725987057693) (lf 3457321)) (node (lf 53328528793617) (lf 12819292335) (lf 1603340847951945764) (lf 3506533)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 106113677893785) (lf 1728707) (lf 1071984270166769830)) (node (node (lf 9887797121270329483268) (lf 136350046027806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433773) (lf 1695949) (lf 15906709681)) (node (node (lf 117108257235077) (lf 125357211287616) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 14295916691) (lf 8389402689)) (node (node (lf 85837127663781805736280084) (lf 16644923512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 9298167940976811344076) (lf 3408193))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 117111747289221) (lf 15638257833)) (node (node (lf 113811198713999) (lf 98967321215016) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 5167947789) (lf 1728691)) (node (node (lf 30238247673863) (lf 15435874371) (lf 30238247673863) (lf 30238247673863)) (lf 12282388631) (lf 9003002017000365523092) (lf 3178765)) (node (lf 34636696870935) (lf 139101174472877) (lf 15101321423) (lf 3162443))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 127007486189767) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 14966989007) (lf 843831)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953493673) (lf 14967070875) (lf 3522845)) (node (lf 8191075032088930599054) (lf 34638576148511) (lf 123710025212065) (lf 3277149))) (node (node (node (lf 110512261111943) (lf 136349911810076) (lf 110512261111943) (lf 110512261111943)) (lf 26940786663461) (lf 12101532526851584983048) (lf 1957999)) (node (node (lf 15944596496389) (lf 109963377180726) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 14027448521) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 125359358771296) (lf 50029859676187) (lf 50029859676187)) (lf 1414164371881811994) (lf 123709890978005) (lf 3195179)) (node (lf 53328528777241) (lf 1581121) (lf 128108474179749) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 9664225296) (lf 872488965) (lf 872488965)) (lf 123708011454621) (lf 55531042054213) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 1695939) (lf 130857723101360)) (node (node (lf 117110136348821) (lf 136352327729216) (lf 117110136348821) (lf 117110136348821)) (lf 169328347742228) (lf 8043744303020015894674) (lf 3187075)) (node (lf 121506572230797) (lf 68723570810925) (lf 1826911) (lf 3547567))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 8412634141899923931268) (lf 16712016101)) (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 15906513101) (lf 16712114389)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 122609976533143) (lf 3457297)) (node (lf 86441664234464075638292494) (lf 139100905971869) (lf 122610245099679) (lf 3293515))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (lf 56628540153895) (lf 127007083520135) (lf 68726792429645)) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 16040714439) (lf 16712106216)) (node (node (lf 1261021641035644936) (lf 126458065109076) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711590057) (lf 1810525) (lf 3490079)) (node (lf 18144022470681) (lf 106115691372703) (lf 123709958095008) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 100066161770526) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331929608) (lf 114912455614601) (lf 1958095)) (node (node (lf 46730922074117) (lf 125356540198966) (lf 46730922074117) (lf 46730922074117)) (lf 12953460909) (lf 123709085556937) (lf 1139548161054572732)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 16845873339) (lf 121510733455517) (lf 3211569)) (node (lf 35736342700049) (lf 12953575613) (lf 9003056068993060733092) (lf 3482023)))) (node (node (node (node (lf 9463472261) (lf 117657408552976) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 97926681079912863791333380) (lf 57731139051561)) (node (node (lf 774704907479523460) (lf 14227767331) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685058213) (lf 186922681532436) (lf 3293443)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 52232641437727) (lf 3293511))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 47834058006599) (lf 128108474212521)) (node (node (lf 44531361882121) (lf 123156577386536) (lf 44531361882121) (lf 44531361882121)) (lf 8707709976289488437388) (lf 13758931085) (lf 16980549813)) (node (node (lf 100615985488019) (lf 116561655005256) (lf 100615985488019) (lf 100615985488019)) (lf 12282405017) (lf 122060220711062) (lf 3424537)) (node (lf 105014166282395) (lf 9298023808194401632412) (lf 14967038111) (lf 3342673))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 127008023044231) (lf 15906676909)) (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 16040714383) (lf 2056411)) (node (node (lf 10805780631) (lf 138552693194836) (lf 10805780631) (lf 10805780631)) (lf 16711688345) (lf 53332555767885) (lf 3211559)) (node (lf 18144022437905) (lf 105015911309471) (lf 15504023779) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 109961766567966) (lf 110512261243017) (lf 110512261243017)) (lf 11879653541) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (lf 12953460881) (lf 123709085556881) (lf 16040845503)) (node (node (lf 120409073885339) (lf 15772450916) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 123709890928797) (lf 3473717)) (node (lf 88521357631633) (lf 12953559201) (lf 13208364209916567142438) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 581699) (lf 1071984270166999238)) (node (node (lf 1155085) (lf 126454441230366) (lf 1155085) (lf 1155085)) (lf 15637749897) (lf 745549) (lf 16040927441)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 15101206673) (lf 137454927200446)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 121510330736797) (lf 3522871))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 319523) (lf 117111478853765) (lf 128108608659625)) (node (node (lf 113809185431687) (lf 1925155) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 5436448781) (lf 2056371)) (node (node (lf 17044108140551) (lf 15033983072) (lf 17044108140551) (lf 17044108140551)) (lf 34638307581975) (lf 990909030104334484) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 123710025162959) (lf 3457353))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 810742502202318980) (lf 56630687883271) (lf 9150634525732254580904)) (node (node (lf 7674566190327676371080) (lf 136350717116456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 1695823) (lf 991319)) (node (node (lf 118209782210711) (lf 13422649416) (lf 118209782210711) (lf 118209782210711)) (lf 12282306713) (lf 16846135515) (lf 3391773)) (node (lf 105014031999119) (lf 35738356211759) (lf 6510321745) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 1035923583082487942) (lf 1646665) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 105565330604086) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 53331750363153) (lf 8389500989)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 1116998272919339160) (lf 68725718556749) (lf 3506473)) (node (lf 53330676293663) (lf 12819292319) (lf 1603338648727093284) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 1859779) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 1679555) (lf 130857723298000)) (node (node (lf 117110136316053) (lf 126456722931776) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 14698602707) (lf 8120967233)) (node (node (lf 85837127663781805736230924) (lf 16912449643) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3440961))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 125907840311429) (lf 136904835915977)) (node (node (lf 96217938911367) (lf 100066832859176) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 7315496973) (lf 1126034062429536434)) (node (node (lf 47830433718279) (lf 15436636262) (lf 47830433718279) (lf 47830433718279)) (lf 12819292327) (lf 1098999269653250196) (lf 3244301)) (node (lf 52228882915351) (lf 139101174472861) (lf 123710025097375) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724216359) (lf 113812943986823) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 16040730831) (lf 712759)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 12953493657) (lf 14698569883) (lf 3359007)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 123710025113761) (lf 3211615))) (node (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 10920688686960707141640) (lf 12101532530700077023240) (lf 1958119)) (node (node (lf 29139004497941) (lf 116560447045686) (lf 29139004497941) (lf 29139004497941)) (lf 11879702673) (lf 15101206735) (lf 139105067180253)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (lf 12819341499) (lf 139103322218715) (lf 3244331)) (node (lf 35736342732817) (lf 35738356162593) (lf 9003074085041039229124) (lf 3309933)))) (node (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 46734143692805) (lf 57731273269289)) (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (lf 1925307) (lf 1794255) (lf 130857454665904)) (node (node (lf 117110136283269) (lf 138551351017536) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 1744981) (lf 3195139)) (node (lf 103914654638229) (lf 68723570810909) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 88253503491431971867082756) (lf 8412670170696942895236) (lf 15638241481)) (node (node (lf 927837191354310790) (lf 109962437656616) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992653) (lf 14027432077) (lf 16712114357)) (node (node (lf 118208171548823) (lf 16644595832) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 122060220809414) (lf 3490065)) (node (lf 86441664369572614550798358) (lf 139100905906333) (lf 14967070879) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 100066027552796) (lf 40134925950983) (lf 40134925950983)) (lf 56627600613383) (lf 127008023109831) (lf 13429788191944845393964)) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 13893165199) (lf 2072827)) (node (node (lf 1261025489527685128) (lf 14227955796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711590041) (lf 53332555817045) (lf 3522847)) (node (lf 18144022470673) (lf 12953575607) (lf 1013431976714698912) (lf 3473761))) (node (node (node (lf 110512261111941) (lf 105563719991326) (lf 110512261111941) (lf 110512261111941)) (lf 10920940892388331913224) (lf 128106595147913) (lf 1958063)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 14027432137) (lf 1139548160517701820)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 12819325107) (lf 139103053766813) (lf 3375413)) (node (lf 53328528744465) (lf 12953575601) (lf 9003074083391570215076) (lf 3252619)))) (node (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 117111747322053) (lf 66527500509225)) (node (node (lf 918828892453707908) (lf 14362001443) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288702989) (lf 1679437) (lf 2007251)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 1531274456545656852) (lf 3326211)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 12913148743045081579550) (lf 3342663))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 56630151028807) (lf 16712016073)) (node (node (lf 44533509398541) (lf 125355600674856) (lf 44533509398541) (lf 44533509398541)) (lf 1433647) (lf 15906611405) (lf 16443547861)) (node (node (lf 118208171532435) (lf 117661166649416) (lf 118208171532435) (lf 118208171532435)) (lf 16711606453) (lf 999917328870719638) (lf 3473689)) (node (lf 105014166282391) (lf 9298023808193998979228) (lf 14966972575) (lf 3375445))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 100617059360903) (lf 7896134315035445444742) (lf 16980484301)) (node (node (lf 12013756563) (lf 12080472116) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 8781650092566125265038) (lf 2056379)) (node (node (lf 10805780629) (lf 123159664394326) (lf 10805780629) (lf 10805780629)) (lf 16711491737) (lf 68725987057749) (lf 3227943)) (node (lf 35736342749209) (lf 12819325111) (lf 1053968771944571074) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 116558836432926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121808009) (lf 1044945627757707400) (lf 16040714415)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 14027432081) (lf 16779165918)) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 139103322218701) (lf 3506485)) (node (lf 106113677910173) (lf 12953460897) (lf 128108608643271) (lf 3416479))))) (node (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 1614019) (lf 1071984270166999206)) (node (node (lf 15944059559941) (lf 10604077086) (lf 15944059559941) (lf 15944059559941)) (lf 8560081976655523119240) (lf 745551) (lf 16040927409)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 14430150867) (lf 8389599329)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 139103053717661) (lf 3522875))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 125907571875973) (lf 16712016103)) (node (node (lf 96217938927759) (lf 16643981347) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 6241755205) (lf 1859795)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 1098999269653364884) (lf 3383707)) (node (lf 1302559) (lf 139101174472885) (lf 15101321431) (lf 3490121))) (node (node (node (lf 11208417415) (lf 15771828248) (lf 11208417415) (lf 11208417415)) (lf 1026915284316102788) (lf 98531217821735768159698950) (lf 893035)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 5436465223) (lf 991287)) (node (node (lf 118209782145159) (lf 15772221512) (lf 118209782145159) (lf 118209782145159)) (lf 16711606441) (lf 14832853147) (lf 3440925)) (node (lf 122608365592719) (lf 35738356211743) (lf 12986944728738600452128) (lf 3539285))) (node (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 1035927981531652230) (lf 12101532530700077023300) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 12214362166) (lf 46730922074131) (lf 46730922074131)) (lf 11879702697) (lf 12396644407632502292496) (lf 8389369917)) (node (node (lf 17044376608787) (lf 136353804124246) (lf 17044376608787) (lf 17044376608787)) (lf 1116998272785121432) (lf 68725718556701) (lf 3522857)) (node (lf 18143888220177) (lf 12819226783) (lf 1603340847750348836) (lf 3359079)))) (node (node (node (node (lf 106662426886276) (lf 100065222246416) (lf 106662426886276) (lf 106662426886276)) (lf 106113677893777) (lf 1613893) (lf 1908841)) (node (node (lf 95117487743109) (lf 11274616867) (lf 95117487743109) (lf 95117487743109)) (lf 1925293) (lf 1794253) (lf 130857723297968)) (node (node (lf 99516339626117) (lf 12885778496) (lf 99516339626117) (lf 99516339626117)) (lf 169328817643556) (lf 14430134419) (lf 211114555015264)) (node (node (lf 88521223397525) (lf 16913358972) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894308389) (lf 125908377182341) (lf 136904835915945)) (node (node (lf 113811198828687) (lf 105564391079976) (lf 113811198828687) (lf 113811198828687)) (lf 12684992677) (lf 14027432133) (lf 16980582645)) (node (node (lf 47832447000599) (lf 1925187) (lf 47832447000599) (lf 47832447000599)) (lf 12819292311) (lf 1761367) (lf 3326221)) (node (lf 52228882882575) (lf 103915996946589) (lf 15101321375) (lf 3244363))) (node (node (node (lf 1122313) (lf 10469269532) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 127008023060679) (lf 2056427)) (node (node (lf 1812127763) (lf 13087703092) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14027448463) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 123159530176596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711688373) (lf 16846119067) (lf 3408159)) (node (lf 8191210140627843072142) (lf 12953575611) (lf 123709890896033) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 16040911055)) (node (node (lf 46731190542357) (lf 117659958689846) (lf 46731190542357) (lf 46731190542357)) (lf 11879686313) (lf 123709085573265) (lf 1139548161054703836)) (node (node (lf 50031738740763) (lf 15033262176) (lf 50031738740763) (lf 50031738740763)) (lf 12685107379) (lf 123709890977949) (lf 3309867)) (node (lf 53328528777233) (lf 4362592305) (lf 9003074085041039229092) (lf 3342701)))) (node (node (node (node (lf 4630585349) (lf 109960827043856) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 55531042021381) (lf 66527500738633)) (node (node (lf 112710479093893) (lf 1597475) (lf 112710479093893) (lf 112710479093893)) (lf 128655344124076) (lf 1925327) (lf 129757943038128)) (node (node (lf 6641530511650192507012) (lf 13422362691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 186923151433796) (lf 3227907)) (node (lf 121506840682645) (lf 106115557187765) (lf 53332690001951) (lf 3342661))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (lf 95119098552453) (lf 8412670172895966150788) (lf 15638241449)) (node (node (lf 44531361898505) (lf 116559507521576) (lf 44531361898505) (lf 44531361898505)) (lf 15906349229) (lf 14832738501) (lf 16980549861)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 12953510069) (lf 122060220809366) (lf 3375385)) (node (lf 86441664369572614550765582) (lf 7084401006900703232156) (lf 14967038159) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 118211393151111) (lf 16980484325)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 16040845519) (lf 16980599003)) (node (node (lf 1261025489527668744) (lf 15772319828) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953395353) (lf 68725987057755) (lf 3178789)) (node (lf 35736342749213) (lf 12953575599) (lf 123709957996704) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 11879653543) (lf 1044949476249747652) (lf 16040714415)) (node (node (lf 46731190509573) (lf 12214689846) (lf 46731190509573) (lf 46731190509573)) (lf 12953460905) (lf 114912724066449) (lf 1139544861982818492)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 123709890928845) (lf 3391797)) (node (lf 53330676293657) (lf 12953575585) (lf 9003074085041038983332) (lf 3449251)))) (node (node (node (node (lf 11074084997) (lf 125353990062096) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 125907840344261) (lf 15638257893)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 5436448837) (lf 2007219)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 12148056213) (lf 1531274456545656852) (lf 3350935)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 123710025195735) (lf 3375433))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 56630687899719) (lf 16712016041)) (node (node (lf 82209907429036952849072136) (lf 126455112319016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719399) (lf 14832738445) (lf 16443547829)) (node (node (lf 118209782145171) (lf 123158724870216) (lf 118209782145171) (lf 118209782145171)) (lf 12953510057) (lf 1794139) (lf 3490073)) (node (lf 122606352326807) (lf 1564735) (lf 8265145767599913156766) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 8486430125394151096454) (lf 16980484269)) (node (node (lf 14161240211) (lf 15772057652) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 1712209) (lf 16846119099)) (node (node (lf 10268876937) (lf 125358687682646) (lf 10268876937) (lf 10268876937)) (lf 864791196094234776) (lf 53332555767837) (lf 3408169)) (node (lf 53328528793625) (lf 12819325087) (lf 1876069) (lf 3424613))) (node (node (node (lf 7379454317793297612932) (lf 117658348077086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11342749833) (lf 1044949476249747592) (lf 16040960233)) (node (node (lf 99516339626131) (lf 12885450816) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 15101206729) (lf 16779165886)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3522869)) (node (lf 123705863954589) (lf 869299194305052832) (lf 131407277777095) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf3e1e783d7052d 0x14c23eec7fd0fb9 0x55439b87270f92 0x1bd24cac5971327) (w 0x14c237ac6f70d32 0x3d418846f78b2e 0x26662db8534932f 0x1e024cdc8010f91)) (q (w 0x267e39b899d9002 0x17c62f8869b0bed 0x1bf22fbc12f02a1 0xac21949a18d46) (w 0x1bbc29185270cae 0x268e28486b90dae 0x63e0c780d302f9 0x6740d283710309))) (q (q (w 0x14b434e8524934b 0x14b635185268a4b 0x1bba4d3c6b90dde 0x26ae35c89a98daa) (w 0x66a4d6c1350a6d 0x14ea4d7c17301fe 0x14a24d8c5a50892 0xc424d9c115084a)) (q (w 0x4a437b49b581da 0xb2c19682668def 0x244c1ae88ae936f 0x26ee35789a89373) (w 0x25424dec8e111c6 0x26424dfc95b0cae 0x22324e0c6b50d76 0x270e4ba8915040e)))) (q (q (q (w 0x27161a8834d115d 0x1bca3a2c7fd0e89 0x43429349c78daa 0x222c10389129393) (w 0x1fdc3a349cb92e6 0xc340c689cd8ef2 0x273e3fe878a861b 0x1eb24e8c35b1371)) (q (w 0x1cc624487310ff6 0x26e44e883571189 0x274627f85d09373 0xe9c4e9c6bb138d) (w 0x275e35786d293ab 0x1b4a4ecc6b30da5 0x1fdc3bc49db8c5a 0x27761ec87008ef3))) (q (q (w 0xf544efc66d0dfd 0x221444689e18daa 0x1ff43df49e390e6 0x279e32b85ec93cb) (w 0x1f5a4f4c63b0bd9 0x273c3bb47d78fb2 0x1ddc18949cf87e2 0x27b6227853893d7)) (q (w 0x20b441983591091 0x1fdc3e049ef9372 0x14743a3c7470f83 0x14da4f9c18d13e3) (w 0x107429149f58b52 0x27e636a86f093ef 0x16ec4fdc4510a75 0x272636089c893fb))))) (q (q (q (q (w 0xc5a4ffc5a713f5 0x1de61f8878d0ef2 0x26aa500c957079d 0x10742924a038cba) (w 0x281e27f85d8940b 0x238a504c0990341 0x1bd2505c6b50d5e 0x1a943784a0d8cae)) (q (w 0x1c8c3a4469f8d3e 0x1abc35c89588e93 0x232c1ab88aa941f 0x1f3c3d949c5938a) (w 0x284614484890ede 0x1bca509c451001d 0x62250ac6bb074e 0x14e20c4c55f13e2))) (q (q (w 0x141c29349f18d3a 0xecc35d86f2942f 0x286e32f82969433 0x149a4d6c5bb1359) (w 0x11fa50ec5870d72 0xa5a50fc47d095e 0x1ff43bb4a21854e 0x24d649a800e9447)) (q (w 0x28962c4865d0de9 0x1f14513c7d90ef9 0x28ae28d83131453 0x28b63f087f30f85) (w 0x2862517c5e50a36 0xf7414b4a318daa 0x1c2c4eb884a9467 0x1f1251ac84913de)))) (q (q (q (w 0x15744254a378fb2 0x235c10c88ca9473 0x284e2048a129477 0x28f64ae8219120d) (w 0x14ea4fdc59f13f5 0x20043f34a3f8b52 0x290636b85508fcf 0x1bca521c57d0ba1)) (q (w 0x1dbc1444a458aa6 0x1ae42bc89c68edf 0x8042d785d6948f 0x292e2c08a189493) (w 0x126a526c4b90d19 0x17642688541096e 0x5e42a84a4f8bae 0x1a6438041798a22))) (q (q (w 0x21e643c800e94a3 0x1ffa529c5630319 0x15143564a558fee 0x29662c28a0494af) (w 0x296e26f804f0901 0x234a52ec3190d59 0x20c252fc83b06aa 0x298e4178a61867a)) (q (w 0x298c1a483551191 0x29961a488ec94c7 0x1ff43af4a679076 0x1fdc3c64a698eee) (w 0x108c2f94a6b8ec2 0x29be36f86ac94db 0x20a2538c4f50901 0x1fdc3d14a7383ca)))))) (q (q (q (q (q (w 0x29d636a86fc8f47 0x20123c1c7f70f05 0x1fd438b4a7780be 0xa5a53cc0010eda) (w 0x1fdc3b04a7b8762 0x29ee1cf8a7a8ec3 0x29f63df87fd0f41 0x29fe0bb85750aa1)) (q (w 0xa5a540c0930189 0x1792541c3a1076a 0x1c7c38e4a85845e 0x1c7e18180e08e3b) (w 0x122439587f90f55 0x1c843df8516950f 0x1ab2545c7a11513 0x8bc1374a8d860a))) (q (q (w 0x2a3e36b86ac84df 0x2a462af80f90a31 0x2a4e117861b0bc9 0x28d254ac6010da5) (w 0x20cc1ea826304d2 0x1bfc165804b0e16 0x18043678a950d32 0x1b344184a358c06)) (q (w 0x275c51a884a952b 0x1c2c4654a358c02 0xb2c131835306b2 0x104c4814a978096) (w 0x1c2c4724a999216 0x49c1c688749537 0x1e043be8327132e 0x1ef43e287270e46)))) (q (q (q (w 0x16ec1ac8a9b0a32 0x98c1df855d0496 0x2a5c07a804b0596 0x241c1ec887e953b) (w 0xc9c366838d024e 0x1c9c3c083bf132e 0x1f14391877d0f7a 0x21cc1ec8a9a8f03)) (q (w 0x1f243c088ef0dee 0x10e428c87bd0e4e 0x1b4a37bc0f50aba 0x2a7437b47278d62) (w 0x17b237bc24b152e 0x1a6436947818cb2 0x1bdc3e4c6ff0f7b 0x1bde51a86030c02))) (q (q (w 0x1a3c26486610935 0x9dc51ac4090d2a 0x1b741658263052e 0x1bf4381864f0db6) (w 0x180c300804b0dee 0x2a5e19687c88def 0xab634a82ad0d19 0x180c3008a970ded)) (q (w 0x1a3415686688def 0xb1413b8262953b 0xd643858904953f 0x1bfc165832d04c6) (w 0x2a8602586990d66 0x1b4a551c6dd052d 0x180c30086f71542 0x2a8626486948def))))) (q (q (q (q (w 0x21624cac1291329 0x1e9a552c81303f6 0x2a9e3b287a78fb2 0x55c3a0c7250e81) (w 0x2aae20985169553 0x1ffa556c0ef10a5 0x1c5c00047c18f82 0x1ac42f647178e32)) (q (w 0x147c53e84688e33 0x1c8c3e285188fff 0x8bc18987238efa 0x1a542598668955f) (w 0x186c2354ab18d1e 0x2ad60ba81cc9567 0x29ba55bc05b02a9 0x1845594ab98a1a))) (q (q (w 0x234420988d89567 0x23cc20988ea9577 0x2144030885c957b 0x1d9e3928766957f) (w 0xa5a3c2c7250f09 0x3d41894ac184b2 0x1c96392877e9587 0x29e4144477f9586)) (q (w 0x1db63b6828894f3 0x1222562c06108d5 0xe5c14b47af8f5e 0xebc1ce8296872f) (w 0x16d40bb8550873b 0x13c0ab4ac78db6 0x2a2e545846a9593 0x275a565c0610c36)))) (q (q (q (w 0x16d437e4acd8c02 0xa3451a83e90db6 0x98c1ac82771562 0x263c3e482cb065a) (w 0x180c300804b159a 0x2b3e3008726959b 0x1ce2568c6570bdd 0x1dde3bb87fd8ffa)) (q (w 0x1e82566cacf1599 0x12c43464acf8fba 0x2b563ee875e95a7 0x1cf43d2c7f30f49) (w 0x2ab607a8aac95af 0xaea06ec0dd0611 0x19942f74ad98122 0x1ffe07787fe95b7))) (q (q (w 0x2b760fb81eb10ad 0x1ce256fc99f02a9 0x1c440004ae193ca 0x1ff44f547118e26) (w 0x2452389c22f02ae 0xd6446347fd8686 0x282c117897e93d7 0x1bdc5664ae38d62)) (q (w 0x1c843df85188def 0x1efe36688fc8e43 0x1cf43b1c7f30ec5 0x2b9e1ea86fe95cb) (w 0x2a8a574c11d0a61 0x2b840a84aa38c9e 0x1462576c51915d7 0x88c5614aef95c2))))))) (q (q (q (q (q (q (w 0x2bce207851695e3 0x242a57ac12b02a9 0x2bde113822f0be6 0x1cea4cac1df1329) (w 0xc141bf473b8fee 0x9b6113826c8fef 0x23ba57cc6d50dfd 0x21ca57dc9070686)) (q (w 0x10bc2f94afd8252 0x2c06030815495ff 0x2c0e117861b04e1 0x289e39f8a270621) (w 0x2c160c587450e71 0x21ea583cad702a9 0xbd40644b098252 0x2c3621785249617))) (q (q (w 0x2c3e43d806110dd 0x2c0a588c0e30a55 0x5cc0704b1380c2 0x96c4574b158202) (w 0x1f8c2f44b1791ca 0xd2437b4b198fb2 0x2c762c385269637 0x14da58fc35d04c5)) (q (w 0xdec3564b218a0e 0xb340594b2386fa 0xe5e1d183968167 0xe8e1dc828d0779) (w 0xee637b804b163d 0x1b8436986b11561 0xee41458293058a 0x2b3430086031636)))) (q (q (q (w 0xb2c1a48b1e8773 0x1f221dec04b0f92 0x1bde02582630596 0x193c36d8a351545) (w 0xa3414a8ab0959b 0x1b4c1f486af0d62 0x2b3437e86ff0b5e 0x2a7c37b825906b2)) (q (w 0x2c6e02586030c02 0x23c458fc6cd12b9 0x54258dc3b91636 0x77407a8327133e) (w 0x235c484894f024e 0x16ec2d3888111e2 0x267c56686fc933f 0x1f241df89d90496))) (q (q (w 0x169c3de86fc8f93 0xd6458d87c9107e 0x2a7c37b835304b2 0xee430186010096) (w 0x1bde3018601152e 0x1df43ec87c50a35 0x1ad436947bd932e 0x18041de86f68f93)) (q (w 0x2a9c23543bd8c06 0x1806030841304e6 0x1a3a301c5070a51 0x2d237bc6950966) (w 0x2b940ab499f859a 0x9ca54fc273152f 0x3bc42a4aa780c2 0x2c6e2b38518959b))))) (q (q (q (q (w 0x11e2592c0a70195 0x19fc15d4b278a02 0xc0a54b2985e6 0x19ec14b4b2b800a) (w 0x29f653e846e965b 0x14d23efca550fbd 0x167c29a4a558b4a 0x143c29c4b2f8a1a)) (q (w 0x15fc5044b31827e 0x2cce209851a9413 0x1c0259ac13f1269 0x205a59bc3d50b4e) (w 0xa5a59cc06100b6 0x1c0259dc3990752 0x2a6428d4b3d8b5e 0x2d06567846a967f))) (q (q (w 0x181a5a1c4ff0901 0xe5418a4b458bb6 0x17625a3c0f9062b 0x2d2e2be8b4989e6) (w 0x251a3e0c7c10dd5 0x1f643f14b4d8c7a 0x2d4651685e0969f 0x175a5a9c4ed0bad)) (q (w 0x16942eb4b558b52 0x15bc2e94b5789da 0x18f449d4b598b3e 0x2d7621c860c96b7) (w 0x2d1a3e2cb190f89 0x28a428e4b198ef6 0x1f863f987e0968f 0x67a5afc17506fd)))) (q (q (q (w 0x11c1314b6182ea 0x2d96165833316c7 0x28825b3c6570de1 0x4342944a21858e) (w 0x2dae35086fe96d3 0x19b437e4b6d8c1a 0x18d427f869496df 0x1c7638e800096e3)) (q (w 0x14ea5b9c2531309 0x17c2374b758b4e 0x2b9e34c8ae696ef 0x32a5bcc0a7039d) (w 0xf8c5194b7b8146 0x2df62d385369467 0x1e425bfc3730d59 0x141406647918f26))) (q (q (w 0x2e0e55186fe9703 0x2e1627f862908fd 0x149a5a7cb4f0e7d 0x107c2f64b878af2) (w 0xe6c14b4b898cb2 0x3e458d4b8b8756 0x2e3e2ed8604971b 0x145a3aac7930ea9)) (q (w 0x114c5c247c58f8a 0x1c0433a8aa2970b 0x1a842fa4b918e06 0xa5c1ef87009727) (w 0x104c4bf4b959546 0xac41234b979296 0x10c4cf4b99804a 0x2ce02180b2933f)))))) (q (q (q (q (q (w 0x117a231c40908c5 0x10342ee445f8812 0x1176204845c8bbb 0x10da289c40b0a25) (w 0x101c2184437880e 0x10ce20384328863 0x118221ac4070869 0x192433444618812)) (q (w 0x2b8e3578ae28cd3 0x195206ec37b01b9 0x89412b46558c8e 0x106e201841a84af) (w 0x8d2223c405088d 0x100c20c42358446 0x27f60a189fc8833 0x2b6a536c6bd14d9))) (q (q (w 0x1af457f4adb8d6e 0x2da63608b6895ff 0x28d2527c407149d 0x12644d14a35851e) (w 0x180630d86009347 0x238dc71b0001 0x1da414440018e2a 0xa263b582888e2b)) (q (w 0x12221b5c78706d5 0x1eb424447698f56 0x1e1e3d884888ed7 0x12223d5c7b30911) (w 0x20043a644898f6a 0x1cce3f987328e9b 0x1cfa39ac7d90e69 0x1f643a9473f8fb2)))) (q (q (q (w 0x1d2e3c9874a8ea7 0x1c521b5c79306d5 0x1fe43b447158ff2 0x63fd80008ed3) (w 0x1daa144c7fb0511 0x1fd43ae476b8ff6 0x1e1e3f887868ebb 0x1ee23c9c7cf0f35)) (q (w 0x1f3c38d479b8f9e 0x1eae3e787aa8e37 0x3a397c7890e5d 0x102c00744938926) (w 0x101e203800e8817 0x3a3c4c897001d 0x100400747ad9262 0x1026204800e8803))) (q (q (w 0x3a206c40d001d 0x1264007448d891a 0x1ec6459800e8933 0x3a3d9c929001d) (w 0x247400747b59232 0x1f3e480800e8f73 0x3a3ecc939001d 0x23a400747f19242)) (q (w 0x1fd6496800e8fe7 0x3a3fcc837001d 0x233c00747fb924a 0x205640a800e9003) (w 0x126a007c85b001d 0x1c24d400d801a 0x2e005849a800f 0xc4a24dc48f1345))))) (q (q (q (q (w 0x1c2054837845e 0x2684339885b8016 0x8bc2f448978a16 0x233e117830e9167) (w 0x197444b85ab10b5 0x269c28585090c92 0x216e35c85790a4e 0x21b244bc0691709)) (q (w 0x1202474c38b071a 0x13fc480c6350846 0x247651188ce9233 0x1c005800d1269) (w 0x1f742f149219316 0x13fc2138480924b 0x96c30449298c6a 0x196427c868c925b))) (q (q (w 0x16842d5800a9263 0x268e15b86f29273 0x191c14f84a91421 0x1a3a254c5e30bca) (w 0xfa2508c62b0cda 0x1b5453a870105a6 0x2e6e27685d0970b 0xf1c4754b9d8b56)) (q (w 0x185c4a54b9f90f6 0x21c4f94ba192fe 0x1f842f149f3882e 0x161c37a4ba38ef6) (w 0x2e9e08e8538974b 0x147a5d4c0ef0a3d 0x2eb60ab8bab95c2 0xc425d7c55f01de)))) (q (q (q (w 0x95453c4bb19446 0x1b54380424f849e 0xbc4174829684ab 0x2ece090871694f3) (w 0x14e25dac0cf02e1 0x3ac0ab4bb78d46 0x2d7e1808b5e81d7 0x2ee60aa832504e5)) (q (w 0x1b5c2d9850d14fd 0x143c09e80e094ff 0x38607f81730606 0x2ee63b387411771) (w 0x3cc073812b0e39 0x23ea5ddc15702aa 0x155428b4bbd866e 0x2f062dd8254977f))) (q (q (w 0x2f0e073811f02a1 0x135c5e2c5b11241 0x2bb25e3caf904aa 0x1b643794bc9824e) (w 0x16ec1ec82549797 0x2f3e25d809c979b 0x1f3a5e8c12702a9 0x113423c4bd3822a)) (q (w 0x2f5e089852697ab 0x2f1c5ecc4bd0de5 0x26625edc6d513f2 0x160c4fb4bdd8892) (w 0x2f8608a852697bf 0x2f8e2dc85b31241 0x1c005800d0f9d 0x184209846e97cb)))))))) (q (q (q (q (q (q (q (w 0x23403880cc97cf 0x2dee0338b7a97d3 0x2eca5f5c3d907fd 0x51443a4bb38256) (w 0x12ec013843297db 0x44c0d2852b17df 0x2dec49a4bf18d82 0x1b044d94b7b97d2)) (q (w 0x4f40a189349367 0x2cd60a38b3497e7 0x27e25fac4030a2d 0xf3c12a4bf78cbe) (w 0xf3a5fcc9f90cbe 0xf9412a4bfb8cbe 0x2ffe0fe8bea97fb 0x191c3b487e90ca9))) (q (q (w 0xb9438a87708ed3 0x300614f86548ee3 0x6420c871d0f2d 0x19b453a40198806) (w 0x2fe2602c8f51807 0x100c5594c0791f2 0x88c1384c09880a 0x80c5f54c0b844a)) (q (w 0x30362dd887497d7 0x21d2602cc0511f9 0xcdc48a8c0f97fa 0x55a608c6c3180a) (w 0x2fe2609c05701e6 0x1c025fcc6bb074e 0x305636a83e50b76 0x305e48a887511ca)))) (q (q (q (w 0x304436185bb13c5 0x16ec44649e3982e 0x2fee3248bfa9823 0x278a60bc66d0d29) (w 0x18413849e38d8e 0x2c00687f29833 0x12f42db8c1b800e 0x271c4fc8c070a82)) (q (w 0x239447c86bb074e 0xcdc44a4c0791fa 0xc8435286f2983b 0xb0416181b6983f) (w 0xb0e35d8c1e8583 0x256a60fc66d0e05 0x113c3024c218d82 0x14aa611c66d0c52))) (q (q (w 0x30042f44c258a0e 0x30a6030846c984f 0x2f5a615c6470bc5 0x101a616c6c10a0e) (w 0x1840ab4c2f805a 0x30ce272846e9863 0x29ec519825f0669 0x1ab437982b70bba)) (q (w 0xbfc35d86d50dde 0x2bd60298af4986b 0x1eca61bc0e70a31 0x30e6003800d0016) (w 0x9d261dc66d0e09 0x27b261ec23100ae 0x1aec6104c3f8a0e 0x310639f81509843))))) (q (q (q (q (w 0x30d25e9cbd31209 0x2f4c2934c359222 0x141c61a8147027e 0x2f4e6108915120a) (w 0x30d639e876304e5 0x9d25e9c33717a5 0x2f4a621c15715ca 0x1c1c60387070aa6)) (q (w 0x19b43054bd38e1a 0x2f4e3638bd2988b 0x215c623ca311229 0x31262af855d0aa6) (w 0x1d7c625c7dd0bc9 0x301e19b8c06989b 0x2f4c2ae870d1892 0x31260fe818497a7))) (q (q (w 0x2f4a627c2eb052d 0x44c2954bd38d8e 0x51419a4c518a0e 0x1c1c4e3891498a7) (w 0x2f964888be498ab 0x16c45f28a031209 0x29ec33a8a750b6e 0x244462a8707122a)) (q (w 0x1c1c6104a038e1a 0xfac6034a039406 0x280c603c6c70e0e 0x127e24f8a889407) (w 0x28cc6068bc911c9 0x29ec33a8af914ea 0x215c37980ef0762 0x244448a8c470daa)))) (q (q (q (w 0x280c5e9870d0e0e 0x1c3438389149407 0x280e50186bb17a7 0x30864468c1113b9) (w 0x203a501cc071405 0x1c1c4f14c4785f6 0x278e50181f703be 0x163a501c6470bc1)) (q (w 0x29d262ac529096e 0x31662db8c578ce6 0x316e35d83b117ed 0x29ec62ec4bd13f1) (w 0x15042db867517ca 0x1aec4888b9115f2 0x28cc1b24c5f98b6 0x2f4c4888c5b18be))) (q (q (w 0x278c134814d0e1a 0x64c06449e3980e 0x2c2dc84f10396 0x10220c9c1430146) (w 0xbcc1ff4c07801a 0x317e1ec81fd1722 0x29ea630c66d0c0d 0x274c53a8c638cea)) (q (w 0xb6c16f876e98cb 0x19c412f860698cf 0x278c386890698d3 0x1c00587f098d7) (w 0x23ba636c965001a 0x31c619b8c6f8d8e 0x2fe2639c3cf1721 0x19cc37f4bf992ca)))))) (q (q (q (q (q (w 0x12f45fc854118da 0x1b5462d89f9079e 0x25a435d83a713aa 0x278c63589650e0e) (w 0x2dee0fd8b7a93c7 0x19b429e86a70c09 0x1c125fcc629089e 0x2fe43028b650d42)) (q (w 0x2fe6227866d188a 0x278c635c70b1225 0x31de59a853698eb 0x31e622881470a71) (w 0x248427a841d08f1 0x14d429c85b10076 0xee228850717ba 0x1b5462d8a330e01))) (q (q (w 0x31f6283853c98f7 0x104c29d84391515 0x2f6a545c94912b2 0x316c5198af918c6) (w 0x318e4e089911316 0xd9263fc41312b1 0x15d44904c6398c6 0x31d46314c818b12)) (q (w 0x278c0a6826912ce 0x11bc0938b0698c7 0xc9c3068b7298eb 0x1c0c35083bf16ca) (w 0x26125b9c2690dfa 0x32163368c838d96 0x11b421c853d16e6 0x1cdc39e899d0f4a)))) (q (q (q (w 0x18430d812702aa 0x32143814b738b26 0x2dcc4458c8787b2 0x25244be85070b86) (w 0x2dce2c9833711f6 0x170c0aa8ad717cd 0x25642ae8a8b023a 0x1844be861b16e6)) (q (w 0x318c4b385931292 0x316c4c84a8b93c6 0x262c2c98c731516 0x11ba545c9e318c6) (w 0x139456bc73d0f4a 0x83c093882302aa 0x2ffc5f8840f1116 0x1b0428383a518a2))) (q (q (w 0x15742b1895910d6 0x178a5b9c9490aa6 0xa6e3ee829f0536 0x1dcc0da816f0ed5) (w 0xa6c3b882e50796 0x171c27284e109c6 0x1cec3a687d30582 0x49c0aa87390e6e)) (q (w 0x222c2dd8c8682df 0x229c16c8b7302de 0x186c1f589331312 0x23ec4a4806112fa) (w 0xf3c5c1416f866e 0x183214fc2f305d6 0x1a8436d892108aa 0x262c63986fd0cc2))))) (q (q (q (q (w 0x148c63f846a8583 0x2db434c86a30872 0x12e425e83cf0dfe 0x16c42db89210cc2) (w 0x137c4c286930582 0x9cc2e3824b04a6 0x1cec3b187a50fa6 0x186c642829f0e7a)) (q (w 0xf6438142c19316 0x554093888b0b76 0x321414f8b730582 0x25f430d898b02de) (w 0xcdc47d894900c2 0x316c1e78bda82df 0x5bc4c889c1074e 0x278c4b3898b1516))) (q (q (w 0x2b54138416f98c6 0x9c2160c2530bca 0x18a45fc42e584a6 0xc9a39dcc830797) (w 0x80c1ff477395be 0xefc3b94a8b85f6 0x1cee134873a95ab 0x2b7e314866d0ded)) (q (w 0x320c5b9c66d053e 0x1cec2d885b71242 0x259c4c5833711f6 0x5be0b78c6313c6) (w 0x182430282cf052d 0x1bcc32f86a10db2 0x113c23f473b8dea 0x13d44904b838c52)))) (q (q (q (w 0xe945f54bdb89d6 0x244c445882305f6 0x7dc0ef81f510d6 0x5be4f1816f03d6) (w 0x14a44f1c4b70865 0x140818bf18a4e 0x314636c86f097f3 0x19b4631c6cb1285)) (q (w 0x1ed2642ca7518ff 0x32144a54c87801a 0x321603088eb0e16 0x95453a82d31729) (w 0x189c6314c8998b6 0x2afa645c06113b2 0x32362a9855f1432 0x1624003800b190d))) (q (q (w 0x2f240778abf1432 0x1b542d885b7191a 0x24ec385894b128e 0x23ac1348b0f1916) (w 0xcf464285bb00c2 0x2afe030890302de 0x256a587c70b1295 0x2d3c0ab4c858e16)) (q (w 0x29ec32f86f0969f 0x1240a44c87852e 0x2fe4645c5370a6a 0x23f2646c6b50a0e) (w 0x342054c8f8e16 0x162435680070016 0x177418086730aea 0x2e1436a8a7518ca))))))) (q (q (q (q (q (q (w 0x1c2c60288fd0bf2 0x2ebc42a88f90d6a 0x23b455e816f067a 0x2afc19e814d191a) (w 0x103c2354c0582de 0x1cf408a87a50a52 0x50c21c81550812 0x2fe429b8535023a)) (q (w 0x323a648c6b50a0e 0xcf460288f91912 0xcf44724c0582de 0x30160b78c051927) (w 0xc6435686d5191d 0x2c61743198a52 0x323e0038432985f 0xc7438589f911f9))) (q (q (w 0x323c25c84b70a4e 0x276431385dd0632 0x141c47c85b10b6e 0x323a18cc8e50d6a) (w 0x32562938529096e 0x16dc4e985891835 0x23f41d988f90b62 0x2af45d788550e16)) (q (w 0xcf4472831911da 0xc6655f816f180a 0xc9c1298c911285 0x117c3398703077e) (w 0x14d44ec860f0c4e 0x5341918c8d0286 0x4740aa8737133a 0x181a602c5070a6e)))) (q (q (q (w 0x189c33686fd0d42 0x92c12989531837 0x55439b899d064e 0x181264bc3c7024e) (w 0x19b41dc86fd0d42 0x2e4260dc6271836 0x32246424c9987ce 0x301464b887d12ae)) (q (w 0x32446464c0582de 0x242c48189050c36 0x2afc0b7814d180a 0x2c3a602c3190646) (w 0x2c3a646c3bf04aa 0x1dcc093887b1912 0x306c4a18253191a 0x2efc3d54947928e))) (q (q (w 0x2f9c63384e109c6 0x27943b187a504e6 0x104c30d87390e7a 0x111c2708be68f57) (w 0x18045dc82c10f52 0x1e743b683ef0456 0x2bd46098bbb1766 0x186c300c7ab02aa)) (q (w 0x1eae1e283c10826 0x280c3f283ef1771 0xb0460d88a29407 0x19ac2fd4bb38446) (w 0x306c38187e71256 0x1eac2028c090f3e 0x186c1df8a031766 0x322444245fb8826))))) (q (q (q (q (w 0x19ae60d89871306 0x1b4a3cfca6b07e1 0x1b2c33547ab8c4e 0x17ec3b981270e16) (w 0x88c6268c0a8bf7 0x319c11582748fcf 0x111c3cc87930512 0x1e945f3846b09c2)) (q (w 0xc940aa873d0ec6 0x186c20987e70782 0xa26128824d04a6 0x5542a98a890e71) (w 0x261c4c1812718ca 0x94c3858c1b0cd6 0xc964a384130bf6 0x220c2fdc1270ee5))) (q (q (w 0x25fc12a8c89077e 0x25da335c97b0e16 0xc9433582531836 0x1b2c486432582de) (w 0x2f923c9cc1b0cd7 0x289439d86d708aa 0x157448a83b31432 0x189c48886b50aa6)) (q (w 0x301419287928e77 0xc9618c8abf02de 0x2a7a3c9c5bb10f9 0x141c29480e307de) (w 0x27e23ccc3c70f26 0x160c22f800b0c92 0x2764608831d0c4e 0x14e42a0870b09a2)))) (q (q (q (w 0x1e4c28385230a52 0x1e643b9811d024e 0x24ea3ccc40f0d6a 0x1e64307861b13b2) (w 0x251e2dd8b9e8f33 0x2acc0aa8439174d 0x2ee43b287a90e7e 0x1e4c30d850704e6)) (q (w 0xc8c1e383ef128e 0x251e2dd887a87df 0x38c29489e3142d 0x2acc3d4874102ae) (w 0x134422f8003128e 0x276429c86270872 0x47409387930a0e 0x1ad43cc83ef0ee6))) (q (q (w 0x16ec44143ef82de 0x1e4a3ccc3c70f27 0xfbc3cc8773024e 0x1e4e3d5895287df) (w 0x177436a8a5d1929 0x260c4c385b10b6e 0x1e4c28389d90c4e 0x1ad41f782530e16)) (q (w 0x189c33543ef82de 0x5bc1f7890513b2 0xfbe1928319157e 0x122422385551595) (w 0x221a3c9c4130f3a 0xf1c2fd48878b76 0x278e2dd88768bf7 0x1f9c1e083c50c01)))))) (q (q (q (q (q (w 0x1782300c4130c36 0x1d9c3ee82731802 0x13845f387a90f42 0x280e209861b0906) (w 0x156c27187d50b8d 0x111c55987930f4a 0x280c3ce84130f27 0x280e3b9812b0fde)) (q (w 0x8c452ec76304e1 0x280c5dd871d0e7a 0x1b2c3b981210256 0x186c3f3870b0c02) (w 0x9ac61346018826 0x89c1c082c284d7 0x154c135827507e2 0x1d9c3ee87d50b8e))) (q (q (w 0x1ea43d087a50f22 0x1c2c24184e117ce 0x1fbc3c9861b0826 0x55c5dd80e30f3a) (w 0x94c209861b0fce 0x9ae300828904a2 0xa2623785c50a2d 0x1ce439e89e50f4a)) (q (w 0x3044209861b04d6 0x164c4a3888713c6 0x1eac4a1426b8e16 0x104c30d82888c03) (w 0x94c4f287a50c02 0x5543b987390e7a 0x1ad413583c7024e 0x94c3d5897684d7)))) (q (q (q (w 0x16ec44181270ee6 0x5bc35a826b0f32 0x243439d8a8884d7 0x49c0aa87390d96) (w 0x2a645d78857181a 0xc6419283ef04d6 0x53a135cabf02de 0x2b940aa42898e7e)) (q (w 0x313a192c2730633 0x193c37e43ef85e6 0x65c08c46018c96 0x5bc1a7826a8e77) (w 0x1e4e33d870284d7 0x14e23ccc55d11f9 0x1b2c64947d588b6 0x7dc6068c1b121a))) (q (q (w 0x1f742f0488783be 0x9ac1a788869407 0x1144603426b82de 0x2e640cd48878892) (w 0xbb40644a6b8642 0x2afe0818408953f 0x1202565c5071365 0x98a572c4f70842)) (q (w 0x2e7e3048605059e 0x1772572c07115c9 0x8423b45dd8c9a 0x10dc23b4ba788fe) (w 0x2ee608185289767 0x141c22884710812 0x2f644fc4bbb9596 0x108427b847897b3))))) (q (q (q (q (w 0x18f43694c0180e2 0x9ac603c6b5180b 0x51c29d426b82de 0x143c2054c0988a2) (w 0x14fc39880a09817 0x16fc27284e109c6 0x6dc21c84d108da 0x306c33685930c16)) (q (w 0x9443a687a512c2 0x1cf41258253049a 0xf1c0aa87730e6e 0x247c2e0887f024e) (w 0x28603081f712c6 0x2a8c14b83df0dfd 0xbf2398c2f505da 0x25a462d8af907ce))) (q (q (w 0x31b437b87310e16 0x306c33685bd0b6a 0x23bc050896504d2 0x286483861b067a) (w 0x692398c6731539 0x19d437f4c138126 0x31363858968984f 0x313e32e85831355)) (q (w 0x284632c6cb12c1 0x257c49e833d11de 0x322050c26b02de 0x1bfa646c2ed014e) (w 0x241a648c67507ce 0x1bfa626c26b189a 0x29ec1ef89f90cfe 0x17ec43f8c91190e)))) (q (q (q (w 0x1b5419e88ef04a6 0x1ad43138961189a 0x28403081f712ca 0x5bc1358907127a) (w 0x18f43e4816e8143 0x21fa050c16f0142 0xd3c050426b824e 0x1e74223416f82de)) (q (w 0x30ce02e8c328f93 0x2eee2838bbb0a69 0x313620886530bc1 0x145a649c4b90865) (w 0x119a64bc7e3146e 0x19b43484c9b8872 0x327e2d88534993b 0x1812151c2a30469))) (q (q (w 0xc9a650c66d0c52 0x181a651c127078e 0x117a1dec605077a 0x329e2ff8ca589a6) (w 0x124268853308b9 0x32ae06c81849953 0x324065801b0139 0x27627485d68037)) (q (w 0x13442314cad8b5a 0x32c63598528995f 0x1bc41598657048d 0x32d62bc85249967) (w 0x1adc65bc6570ddd 0x32ee34486ee9973 0x1bf265ec66d053d 0x104c2354cbf994e))))))))) (q (q (q (q (q (q (q (q (w 0x330e01f845e9983 0x1a5a662c13513e9 0x4e429b4cc78cb2 0x332e32f86f49993) (w 0x164c2e18c9b0a69 0x2a1e543808a8b87 0x117a64dc0690815 0x14e4666c53709a2)) (q (w 0x1e5420d4ccf8a1e 0x244066441b8e22 0x196c11f85ee8f2b 0x1f1620987c499a3) (w 0xee630283b90c0d 0x14e2669c5db0bdd 0x104c5d44cd58a0e 0xeb42c389c69753))) (q (q (w 0x18842ed83b899af 0x336e283852299b3 0x99266ec4230a45 0x15e437a4cdf858a) (w 0x338e27f869699c3 0x672672c4130a3d 0x17420dfc1bf0386 0x175a0e1c5a509d2)) (q (w 0x1744094ce789fe 0x33a60e8821102aa 0x33ae02d81db17a1 0x1ac4676c5db0d59) (w 0x1e9c2e181b499df 0x186c3f287e30eaa 0x117c67789271526 0x24cc1ae85351162)))) (q (q (q (w 0xf1c0f284030e1a 0x1b2c49545c3922e 0x14d4678c44f19df 0x33ce473854b0a9a) (w 0xc4467acc410ef9 0xe2c07681e919ef 0x20d40a4817710b2 0x15342a58537023a)) (q (w 0x33ee2e9892299f3 0x21dc0ad811d0b86 0x33e46798537026a 0x15342a7849502ca) (w 0x37447385470a96 0x153429b80d90616 0x36429b45c38a96 0x33ea679c54b0a9a))) (q (q (w 0x1f1c3a0815103d6 0x33e607684030a36 0x33f6291802b0a4d 0x33e448d8cff8d66) (w 0x5240dc817710b2 0x33cc2008537023a 0x170c47f835b106a 0x170e2a3854b0a9a)) (q (w 0x33ea31cc6390da5 0x33e62018061175e 0x246c67c8cf1122d 0x5dc42c81e917c2) (w 0x14dc29a81490372 0x151c2a5854d11ce 0x10041a788ff0d6a 0x20d41a988b119e6))))) (q (q (q (q (w 0x170e2e188cd06aa 0x5425d7c1eb175d 0x7ac2af8be19756 0x8642e94cf181de) (w 0x33e610685d299e7 0x2fd267dc63d194d 0x265c4664d018aba 0x2332681c34f0702)) (q (w 0x3b40a84d0586a6 0x34260fb81509a0f 0x342e077855f0a3d 0x23fa686c6cd123d) (w 0x3432687c35b0e16 0x174a2e1c8e70b86 0x159c5fa4d118402 0x344e514831097eb))) (q (q (w 0x24ca68ac6750e05 0x239c2e18d178d8e 0x346636388e68b87 0x10942924d1b9266) (w 0x49c43b4d1d8222 0x348628285d49a3f 0x321a494c0731251 0x348e36a892f1a2a)) (q (w 0x349633c844b0c09 0x2692693c5071359 0x16ac3814d29812e 0x1002696c6731a57) (w 0x13b4697c00d000e 0x34ce49784b11a63 0x2d9a69acb470621 0x3e41884d378d6e)))) (q (q (q (w 0x34ee15982449a73 0x183269ec3ad0de9 0x5cc42c4d3f8cf2 0x350e1d686f29a83) (w 0x14a2698c4f91a61 0x13fc5d34d458846 0x16f43814d47889e 0x2e9c5d94d498ce6)) (q (w 0x352e1d586f09767 0x353633286b70daa 0x353e06981110801 0x348a6a8c6d51495) (w 0x1aec4978c8707ce 0x350443b4d238daa 0x354e35c8b869a83 0x2e545ec85bd000d))) (q (q (w 0x5fc146829106e2 0x1b54357892f0306 0x2a0c64881849aab 0x35542c386f306e2) (w 0x1004357892f0daa 0x35662018a849aaf 0x1f846ac8633124d 0x183c20185170f86)) (q (w 0x1abc369835d1162 0x356c1aa88cc9ab7 0xe0450d89f89ab7 0x21dc4cb81751922) (w 0x2f843e381270e4a 0x100c49780f50a2e 0x28250dc6d50d5e 0xd4c12188b10d9a)))))) (q (q (q (q (q (w 0x23341d9810f0642 0x356c41a81f71436 0x2866aa88ff0d5e 0x1c944cb8381138d) (w 0x100c07a851b0f8e 0x1abc4e34a1b8d5e 0x357668c89331ab7 0x6146afc6d51921)) (q (w 0x154c6ae83711506 0x10044978d550142 0x34644998d571236 0x1ef2050c8e70b86) (w 0x1a3dec40301ea 0x34442ec85ad09f2 0xecc46687bd106a 0x6140c181ff0b02))) (q (q (w 0x1ef6497838106e2 0x1ef43578581138d 0x16b469985d69a23 0x245c02e8bac9a67) (w 0x3bc366891f1362 0x8140dc88351026 0x1c69981d10402 0xdf437985530afa)) (q (w 0x344442c818302fe 0x246c05089230f7a 0x239c201892f1aae 0x346449986af0b86) (w 0x16f469140a18802 0x24bc50c8589000e 0x6140c186a506f6 0x170c05080dd06f6)))) (q (q (q (w 0xeb46ad40a18802 0x8bc32b892681bb 0x1f1c37887251586 0x246c07a851b0daa) (w 0x20d445880dd0b0e 0xd3c466835b06b2 0x2843578403075a 0x175a06ecd191266)) (q (w 0x1c943f2437b89de 0x179c688c3130f7b 0x2d9a2f3c403045e 0x179c4934b678d5e) (w 0x19441ac88b116ce 0x179e07686af0de2 0x179c5b3c35b1069 0xdc41be834f119a))) (q (q (w 0x28406e88590306 0x28668c89330b86 0x37629b84d10a71 0x12f400686cd123e) (w 0x1abc49786f30de2 0x35022f3c0d901be 0x62a691c1e503e2 0x285a4e6c311139a)) (q (w 0x1b542f34d338b06 0x100c07c8d348bcf 0x11d43138cce9a6b 0x1abc0c881630da6) (w 0x36406f853901a6 0x35060d389e288eb 0x37c29b8d558302 0x1b3448f847501b2))))) (q (q (q (q (w 0x34ca23ac5e706e2 0x1d4c3be4d338d5e 0x49c0ee8997036a 0xecc43b88cd078e) (w 0x34cc48d8d5502e6 0x14e42c984d1001a 0x34c0b2892f0a6e 0xdc41c080d901be)) (q (w 0x1abc5c347539a1a 0x35562af8d34970f 0x14dc69985b90019 0x27d44918d551236) (w 0x60446686cd123e 0x23fc1d683a710b2 0xdc423a88350ea6 0x37c06c85e70702))) (q (q (w 0x239c49780a101a6 0x28668c89330b86 0x34e1ca80ed1399 0x11d629384b70a51) (w 0x23fa2f3cc550a4d 0x34c466870b069e 0x2164491856303d6 0x20d2069c165126e)) (q (w 0x248c49b80d31a1e 0x1d4e2838d0c81a7 0x26624fac6b30a52 0x24ac48f8c5588aa) (w 0x1d4c687c6cb0d9a 0x24bc4fa842b000e 0x28406984011a9e 0x239c2e18d191266)))) (q (q (q (w 0x3406f8d0e8ea7 0x353c3a980df08ea 0x239c49786b301a6 0x28468c89330b86) (w 0x1d4e339870281a7 0x248c4facc1b19dd 0xdf41bb87009a1f 0x77c5b388fe9a67)) (q (w 0x340c1ff4d239a46 0x204c05b81549a07 0x6cc1df8d03041e 0x2d9c0b28127036a) (w 0x171c38588ff07de 0x24bc0c281811a46 0x1c943aa87410aba 0x34044f287d10f8e))) (q (q (w 0x19b467740b790ee 0x2dc1be83770dfe 0x35042c989371246 0x239c48f891b1a1e) (w 0x34c68c89330b86 0x184c2f240a18142 0x1b3405040b7845e 0x24bc69840a191ce)) (q (w 0x834699818081a7 0x60606985d71492 0x6040d9c5a71a19 0x60605085c311ce) (w 0x5220dac5770a49 0x169c06c87010382 0x1a6434e8d0d16fa 0x2840c088e70da6))))))) (q (q (q (q (q (q (w 0x285a2e1cd191266 0x246c42c86b30af6 0x1d5607180f501da 0x2d9e6ac822f1a21) (w 0x249c5b3863f1161 0x1b3448f87550c66 0x239c46685c30c1e 0x24cc0508181106a)) (q (w 0x189c67740a19a32 0x170e35a86d30303 0x2823aac6330da5 0x239c68c89330b86) (w 0x33be10285d68143 0x340e29a80490a6d 0x340a687c4570a75 0xe344cb4d118a0e))) (q (q (w 0x3d43098b669a47 0x1acc358891b124e 0x34c6512843096cf 0x14ec265850d0015) (w 0x11c23f8a1f0a72 0x11c29c4a1f807a 0x1a6c34e86091a83 0x24ac313845b0da6)) (q (w 0x28605088e70d96 0x239a6a7c4f90bb1 0x355e48f8d558d9a 0x7fc2e940a18142) (w 0x100c07a851a9ab3 0xef633683bc9abb 0x17ba6b0c66d19b1 0x19742194d638636)))) (q (q (q (w 0x1740aa4d658cae 0x35a631e89d69acf 0x2f7a6a2c6bd1a89 0x14f25efc5070d72) (w 0x41c58e4d6b88ae 0xc426b6c5070d72 0x13ac2404d6f872a 0x1a0e34183fe9ae3)) (q (w 0x11f26b9c553138d 0x1a8c6814d7588a6 0x13cc20f84789aef 0x35ee2d38ce69af3) (w 0x28647380a11a2d 0x33a60ff8d1f19d1 0x34a65bc6d5196d 0x108c29240d38016))) (q (q (w 0x27ec0054d17821a 0x169c2e849fb9362 0x35f628585269a3f 0x3142697c00b1a5d) (w 0x24bc0694c518cae 0x24bc69740d389da 0x35fe16386929a5f 0x27ea687c1371a1d)) (q (w 0x1a409b84511af2 0x35e62858d4493f7 0x146a520c59f1481 0x16946974d819a26) (w 0x1ae466b4d2f8b3e 0x168436d855099af 0x361668184089b07 0x216469ac3951a69))))) (q (q (q (q (w 0x15f42bf89371b0f 0x1a8c3774d898aa6 0x12bc25985231b17 0x34d44664d8d8d72) (w 0x34d649b885906aa 0x246a0d9c1b311cd 0x17426c4c5771b12 0x23320d9cd890366)) (q (w 0x24cc47381b30b86 0x15bc6c341b39a32 0x16bc67745c38aa6 0x1ac43368a9c99df) (w 0x24bc31386d30d5e 0x24ac36588e69b0f 0x346449981b31b0e 0x246c3ff88588367))) (q (q (w 0x10142a9856b0ade 0x33a42e947ff8806 0x1d044738bf510b2 0x11a43d089e50f52) (w 0x101420181b309be 0x14246c1440580c2 0x1ffc05084051236 0x10160d984df00c2)) (q (w 0x355c234c50d1a05 0x149c07e84008fff 0x10062b5850919fa 0x2fd62a9856f1a69) (w 0x3432674c0a11b05 0x246c5fa8ce90a1a 0x101441a87ff0802 0x346449988e7122e)))) (q (q (q (w 0x34c0d984ff0dc2 0x170c48d44018366 0x1ad43598551119a 0x34c20086990d3a) (w 0x6cc68c89330142 0x10162b680d28803 0x101406986d71975 0x24dc35781b30da6)) (q (w 0x100668c89330802 0x1004202cd2f1a19 0x170c49b440191ce 0x1abc46685511236) (w 0xd4c34c869d0d66 0x24cc050863f0da6 0x22c447384051a32 0x13e40d980d30802))) (q (q (w 0xe3418740a18366 0x6ce28789ec81a7 0x113c5cf8a1f0c11 0x1c2c49144018c5a) (w 0x1b4c35789370142 0x2d9c49544058c7a 0xd6441a88b10802 0x1a6c20288ff06b6)) (q (w 0x233431e892f0da6 0x34da202cd57180e 0x60447345c38daa 0x34045168a928c5b) (w 0x1abc3588937124e 0x22c44ec86d31236 0x18b41aa835d119a 0x245c05089230806)))))) (q (q (q (q (q (w 0x3574682462d880a 0x249e04980cc8fff 0x2b840a94a1f89fa 0x28325b3c0f51aba) (w 0x35844954b9f8766 0x239c6aa816f0d96 0x18b441a80a11246 0x49c4f189f497eb)) (q (w 0x246c5fa88cd16ce 0x247c050892313b2 0x101448b80611aaa 0x604473862d106a) (w 0x18fc4ec418191ce 0x2d9e0c088b113eb 0x55c0fb835911fd 0x1ffc3e3874101ea))) (q (q (w 0x18b441a8b671236 0x60445880a11246 0x2fd60c088b11a0a 0x29fc6af819304cd) (w 0x2a943578a1b17b2 0x216449b86d51836 0xe2c1c689e310ee 0xd6412588ff1946)) (q (w 0x265c1138381050e 0xbe41a988cd1586 0x2fd4027805d1026 0x1ffc3e387850e4a) (w 0x22c431f8b671236 0x20d46aa891f0302 0x24bc20289170c5a 0x346c050892311ce)))) (q (q (q (w 0x1a5c266868e8143 0x18d421184768303 0x1a3a0c9c44909d6 0x9a432244058cee) (w 0x1ffe03481628c5b 0x336a409c45f0a69 0x143429b48598846 0x239e35385ec90ef)) (q (w 0x17b2497c6d5166d 0x1a7435385f31a76 0x286e07e8d7893c7 0x279a552c5a714e9) (w 0x1adc65b49e78d6e 0x15e435c852296cf 0x2fd62bc89aa97b3 0xd2447f87091265))) (q (q (w 0xfc2603c0a10682 0x19b45524ca385c6 0x1b0c491891f1256 0x301c49b870d0d8a) (w 0xd24499834111fe 0x16ac62b49238142 0x1d763ae82569257 0xcd2603c65b0bdd)) (q (w 0x1b244bb4cb787ca 0x17da674c95f1977 0x13b439845f781ea 0x343dc47318916) (w 0x34064ab800b000e 0xe745afc3df16bd 0xbd417682971546 0x14dc22d8c0a9a0b))))) (q (q (q (q (w 0x24c0ce4c0b8a76 0xb9c3474d0d8afe 0x346637a8a830ce2 0x1204269803f08c5) (w 0x148421b4d1b88ee 0x286446544378056 0x148607780f510ae 0xabc697c02d0489)) (q (w 0x1bbc35085ef0e32 0x24b269ac657141a 0x7dc5394d558bb6 0x3a407d871c94e7) (w 0x2c00687f89aaf 0x29026aec847000e 0x60a520c56d0a1a 0x1a8c59e418386ee))) (q (q (w 0x13a4279800a86ef 0x35e65198af89ac3 0x1bbc15b836d052d 0x74c6834d878de6) (w 0x216635e88589a0f 0x72a64fc50d193d 0x4e429d41838306 0x18963128d548397)) (q (w 0x34a4fbc57713ed 0x10e429840d38446 0x3626385889e9aab 0x363e030843f1329) (w 0x30626c8c1390a71 0x225260cc223044a 0x1c1c44f4d938e12 0x365e20985e49b2b)))) (q (q (q (w 0x1c244534d998446 0x364e6c988a89b37 0x35e25a2c25f1689 0x229438488a90cea) (w 0x229c19b88950516 0x176c6114d9d867a 0x368636188a29b3f 0x22941cb8a7b1b25)) (q (w 0x364e6ce833d114e 0x1e226cec05b02ad 0x16ac49c800d000e 0x274c63d857d0ada) (w 0x1c34384889f1152 0x364c19e88a7114a 0x19744fc4789983a 0x364e2d38254983b))) (q (q (w 0x228a6d1c6c71125 0x369e4498da58d96 0x229a6d4c5071a89 0x19b457c4dab8d8e) (w 0x36be3d588a29b5b 0x1ad43c488930d96 0x36ce25c84309b63 0x1462492c9250ebd)) (q (w 0x36c46d54db58aba 0x55a3c4c7891126 0x13fc5244dab83ce 0x1c344f088949b63) (w 0x22646cc88a093c3 0x28b65168aaa9b6f 0x14aa6dcc5810de5 0x19d45c54dbb8d46)))))))) (q (q (q (q (q (q (q (w 0x36fe26585d89b7b 0x36ba679c21919e6 0x36be36288a70d92 0x370634d86d10779) (w 0x1b1445188a71b5e 0x189c1de4daf8d92 0xefc1938892877b 0x2df4380811d065e)) (q (w 0x36bc44e82250b4e 0x26746c4869d0d32 0x1e2444880d30eea 0x3662112c6af1152) (w 0x18fc3694d898c36 0x18cc31e8db69b33 0x1dec3f086d30c1e 0x189c6d34db7844a))) (q (q (w 0x2bc441586d30692 0x1e2444882251b6e 0xd24365889295e3 0x1dec3b18c191056) (w 0x38c58e884e9b4f 0xc3c18988a90716 0x22644518da701a6 0x2764307863d0c4e)) (q (w 0x8943c488910446 0x2274578889b0a0e 0x27d444740d39b5e 0x34e578889b01a6) (w 0x89606983591129 0x362444c84011b49 0x1b4c34d86b11142 0x20ac561877b0fc2)))) (q (q (q (w 0x22941a1835b1126 0x22546d7889d0446 0x2244112888f01a6 0x3064415484f8f12) (w 0x183c069889506b6 0x22646c487e50ece 0x2284112888f0c7a 0x32c2427c84f0c66)) (q (w 0x1f9c189840f01c6 0x226445180611b4e 0x18f4313882b1142 0x27641ad860f0c66) (w 0x223c427889b0a0e 0x88c0698895044a 0x36bc44e87891122 0x6ce09981b281a7))) (q (q (w 0x228a111c50516a9 0x1b1c361889313c2 0x89644f80d3114e 0x1a5a3c4c02d0861) (w 0x36823f3c65d09f2 0x169c37e882b8cda 0x36bc44e80d3114e 0x175a112c2250daa)) (q (w 0x354a427c2170a0a 0xeb4512488f8a0e 0x89611288a89123 0x224e11280d31b35) (w 0x69429286bd17dd 0x20ac38148998a4e 0x368a415c0d3114e 0x22742d3882b07aa))))) (q (q (q (q (w 0x229c44988951b5e 0x229c1128d9501a6 0x248c41a40d381a6 0x10de25b8436844b) (w 0x285a415c6af13f1 0xbec5f548358d66 0x225628380dc9127 0x363244dc6bd19b9)) (q (w 0x1adc628489d8962 0x22861088d0c913f 0x2fe224dc5710935 0x2466748a38d82) (w 0x125e24b8730914b 0x2eea398c61b17cd 0x1ac469a48a78d82 0x3de07b89f29153))) (q (q (w 0xb02491c6bb190d 0x18ac68c42c18c26 0x204001808293c3 0x20e28588a28103) (w 0x127a248c49116e5 0x18cc454449f8942 0xc004873a8943 0x15542ad84888e77)) (q (w 0x228e2c08b9e8aab 0x2862454c00d185d 0x1ae42c381130a5a 0x2ce453b88388a5b) (w 0x285e5f688e493e7 0x106a53bca7d0a2d 0xbd434b441b81a6 0x1464514831694fb)))) (q (q (q (w 0x1bbc37885530702 0x2c7636688e495e3 0x69400281ff0309 0x2dce5cc82470346) (w 0xc8437a83530cbe 0x1b5c36c88a30766 0x3bc29088570d4a 0x215a290c0e30d5e)) (q (w 0x20cc07785210b02 0x2862290c90906aa 0x5ba451c6d70aea 0x23944eb86330d9a) (w 0xd5419e88af1066 0x28c42c0890906a6 0x139c3cd87ec9433 0x1784251822b0caa))) (q (q (w 0x1f840f387310bca 0x1843e18bad0f4a 0xd54419479b9752 0x16342e085210f36) (w 0x1b842458495098a 0x22bc3078a1910ae 0x18f454c89030c7e 0x154c319890b120a)) (q (w 0x30cc0458188898b 0x15f40b6890915ba 0x1fbc5f287110e5e 0x1da432a853f0fd2) (w 0x131c22182310456 0x2acc2f285e10946 0x1f0c3d287e10e62 0xd544198ba901de)))))) (q (q (q (q (q (w 0x1b8447f8553098a 0x22bc3078a1910ae 0x189c48689030c7e 0x242c482863d1532) (w 0x26a20b6c0d30c66 0x6263f085e10ca2 0xd544198ba90f86 0x1f0c59f44a38d5e)) (q (w 0x128c2af85210312 0x1abc4828a9902da 0x242c3078a1910ae 0x5b631e89030c66) (w 0x10cc0c4c4b90de9 0x2f642bc8115063a 0x20cc0b78909170e 0x1b2448383550a0e))) (q (q (w 0x189c486863302da 0x275c31f88af0c7a 0x128e25b878882db 0x2aac28d8d570aa9) (w 0x1ef42f244c581a6 0x17ac21945218626 0x261229fc475005a 0x1cbe36285eb8d92)) (q (w 0x1ab23cdc97b1871 0xec437a47ed8daa 0x15f43cd43b18cbe 0x361c5c847ef8ada) (w 0x168453a8675056e 0x271c377865d0f36 0x1b544bd892b0fde 0x23fe2d3884e8fdf)))) (q (q (q (w 0x46e00480030235 0x14f24d4c115157d 0x1b146374a198a1a 0x2afe36689669463) (w 0x213259fca3111f6 0x201a5c3c80903de 0x78e5c381d903c6 0x1834596c64b1659)) (q (w 0x2e666df85d2970f 0x17525cfc5a70a79 0x2cf25ddc4f90afe 0x113c5974be787b2) (w 0x4a40ee815497d7 0x93e069824e97db 0x1c42254c0d30951 0x34c000471181a6))) (q (q (w 0x1c76069871c8003 0x1c6a38bc0d30e2d 0x34c3b7471b81a6 0x1db6069876c8edf) (w 0x319a38ac0d30e29 0x34c3b84bef81a6 0x6606980188ee3 0x22e2069c0d31aad)) (q (w 0x68a5fcc95f045e 0x140148025030a 0xacc15386909833 0x18c38887288d23) (w 0x1c00587fa80c7 0x1a32394c971001a 0x1222617c65d09ea 0x10ec2334c398e3a))))) (q (q (q (q (w 0x83c1ff4c5189c2 0x321e2d58d5c98cf 0x333e287813f0a6d 0x62266ec6570d2d) (w 0x1b5c2c64189896e 0x2be2686c6f10dea 0x3b442f4d199b7a 0x17626a9c0f51a6b)) (q (w 0x2d042f04d578432 0x362609c8b209683 0x3636605845f0a75 0x1b453c808f0185) (w 0x365612085f094f3 0x366e1458291076d 0x34e26d0ca330e09 0x42c2924d398716))) (q (q (w 0x7423c4da3884a 0x181a6d2c4250a4a 0x8bc13a4da78c3e 0x36de35786f09b5f) (w 0xc9a6dec1db02ad 0x193c6db4dbf824e 0x76c0aa4db78c92 0x371607a81529b87)) (q (w 0x371e68885071025 0x193c32583f50dfd 0x372e36588f89b93 0x86c2ec4dcd8686) (w 0x9d4534830e9b9f 0x10e45744dd1845e 0x10c2574c60d066a 0x34bc2f64dd38056)))) (q (q (q (w 0x14143464d2f8bde 0x192c1dc89711bab 0x37526ebc64d0c92 0xbf46eac6490c96) (w 0x37666e48293051e 0x37646edc70d12e1 0xbf44888dd71316 0x375e1498dc9051e)) (q (w 0x37666e4870d1221 0x25c46eec5a70c01 0x375c313898b1bb2 0x378636289649bbf) (w 0x375c313898b1bbe 0x262a6efc62b1baf 0x9dc3034de38e1a 0x37962838bd884ef))) (q (q (w 0x15e435c850719f9 0x192c6ef82769bcf 0x260a13bcdd70c9a 0x372a326c2770d86) (w 0x262c13b8983068e 0x8c0cf4dd78c9a 0x340c40940238342 0x2a162098a849bbf)) (q (w 0x37a613b8dcb1305 0x263a6f5c6c912c9 0x3724488870b13ae 0x37544b8864d1316) (w 0xa4c1478dd705fa 0xd246f442939b92 0x8bc19e88de8c9b 0x1e346f4876104ea))))))) (q (q (q (q (q (q (w 0x3756030897b05b2 0xe04385882b131d 0x19240fb8dd507e2 0xefc6e4891105b2) (w 0x375432688469bab 0x192c32786330dfe 0x24446f182930c1e 0x2d346f1464d9b92)) (q (w 0xa4c6e489110c9a 0x376431f898a8c9b 0xa4e149864d1186 0x37aa326c3e51679) (w 0x25c413b89831bba 0x4a44c942778526 0x3d45d6429383ba 0x7dc0b7806111be))) (q (q (w 0x58a46fc97b0826 0x35024bdc5391986 0x12c22f4cc38096 0x193c2d786fc9a83) (w 0x192c3474dc98c96 0x2ec26eac2770c92 0x2b3c2334bb181ea 0x237c4ab4dd78bc2)) (q (w 0x1bbc1db85530b0e 0xa54327828f1b6e 0x24446ea86d10c92 0x11422f428f82de) (w 0x189c6e68982808b 0x1e8c61442959baa 0xa3c2e3843f0fa6 0x154c2e4897103ee)))) (q (q (q (w 0x1b44307864f0dde 0x137c31389830c66 0x9dc324864b0d26 0x230c5a682951222) (w 0x9de2c98dd50c7e 0x2594444843f0525 0x1c2c4b88ddd1b92 0x18042c98277131e)) (q (w 0xa5448886271306 0x18fc4618b4d00c2 0x104c5d642779baa 0x211c1a48dca851f) (w 0x3754313898304ee 0xf5436388f884ef 0x9dc4c5864f0dfe 0x89c2fa42938c96))) (q (q (w 0x17261c08310852b 0x1782149c2931221 0x30e2151c5e50546 0x156428b460181ca) (w 0x1c6c5f746498826 0x8ac16f82748c97 0xc1c09d8b148457 0x37746f042df8a16)) (q (w 0xa4c6ed82771316 0x11ba13bc2771316 0x94438b429380c2 0x160469e464f8eda) (w 0x1f4e0888b0c8f47 0x30ea423c69d0a6d 0x14cc30648898b76 0x237e3928d389187))))) (q (q (q (q (w 0x2ff247cc0fb0e2d 0xb3413249118b5e 0x32dc1f281cf0086 0x32dc426495783fe) (w 0x16bc4ab496590aa 0x1e1c3e5856892af 0x1e1e2d78d208ad3 0x19b42d783e50e05)) (q (w 0x239448888748f97 0xafc12b49719212 0x2f9212bc27104ea 0x33724c1c56f0afe) (w 0x9dc63d498b8c6a 0x8bc1c58316931f 0x317c1d48b90961b 0x10ee21d8488962b))) (q (q (w 0xc5a5a6c70711c5 0x212a119c3890466 0x20bc41f88271aa2 0x317e19d88f09873) (w 0x354631484ff08ed 0x232a3aec75d0ed9 0x9843044db78e1a 0x372e3148c449b93)) (q (w 0x1db212bc75b04ad 0x18d423b42dd85ba 0x19b45c7475b89fe 0x220a6eac61f1b9b) (w 0x3766479896b1222 0x23926edc20d140d 0x35e26eec855075a 0x9dc5194d7984ee)))) (q (q (q (w 0x15942ac87ae9467 0x1ebe51983348acb 0x219216ec2e105b9 0x17c2170c96b0b02) (w 0xc3a6f0c6570c6a 0xf243b64de3870e 0x10c13243c38786 0x37a61ea82548793)) (q (w 0xc5a607cc0f11c9 0x369a1c8c2290722 0x1c026d3c5db0cda 0x1542354deb87aa) (w 0x31ec47b4ded8882 0x317c41f4c7b84ee 0x23246f488ca98bf 0x37c630f85ec9bdf))) (q (q (w 0x37c26f9c6650489 0x9dc1e74df18bb6 0xa5e13b8296879f 0x2ac2527c277149d) (w 0x9dc5414ab184ee 0xe7613b839c9507 0x2cea1cbc277072d 0x9dc54e4b3b84ee)) (q (w 0x288613b8a20953b 0x29ea5c5c2771715 0x9dc5ca4a7b84ee 0x1e13b8006972b) (w 0x32005c2770015 0x9dc49c400d84ee 0x322613b8c889273 0x248a14fc277053d)))))) (q (q (q (q (q (w 0x9dc64a492384ee 0x31ce13b8c72992b 0xfba647c277191d 0x9dc65e43ef84ee) (w 0x221e13b8886997b 0x361a4fdc27713f5 0x9dc2004d8784ee 0x278613b89e08803)) (q (w 0x3582682c2771a09 0x9dc4544d6184ee 0x368613b8da09153 0x2b0253cc27714f1) (w 0x9dc68c4ac184ee 0x317e62f88d684ef 0x1dba68cc0071001 0x343f943c5878a))) (q (q (w 0x8146904df5800e 0x37e600687d89bef 0x13cc2748d61000e 0x37ee33c8a749ac3) (w 0x1c006800b0fe9 0x37fe32d83ce9bfb 0x3468cc00b1a31 0x380e5198b909c03)) (q (w 0x1ec6003800d0f61 0x3452702cc911729 0x382653d8e0787ce 0x20c2705c3011709) (w 0x2340174e0d81ea 0x1c0058df8805f 0x383e1ef82969bf3 0x3d446b4e1187ce)))) (q (q (q (w 0x19d453d4e13907e 0x201e0f988069c2b 0x2ab441380f9105d 0x38663208ce29c2f) (w 0x20ca4e9ce0913a5 0x7844024e098e12 0xb9c17782969c37 0x387e0948d069c3b)) (q (w 0xa5a710c20710e5 0x1bf2711c3e107b6 0x118c2688e2589a6 0x2be426b85be9c4f) (w 0x16f45f24e2984aa 0x2c0074e2b8b6a 0x1bd2716c007001a 0x2b344184e2f855e))) (q (q (w 0x38c633d8af8959b 0x209c07f810f0ff1 0x16d42de872881ff 0x13fc32086949c67) (w 0x1ec600587b09c6b 0xa5a6fac00b1be9 0x38844784e37879a 0xf461e88e369c43)) (q (w 0x38de07380f30e39 0xa5a71cc4ed0ba9 0xffa55ace23156a 0x31ec4c64e3b87de) (w 0x159c1ca87c098f7 0x4ec49a47c1971a 0x3bc4244e3d8282 0x1b2446d4e3f90d6))))) (q (q (q (q (w 0x390e1f18d869c83 0x66a253c4a70ad1 0x8e456d4095812a 0x391633886068ad3) (w 0x13b4723c56f1241 0x39262eb85d31776 0x392e27784fb1241 0x2d7e14b8aa316bd)) (q (w 0x16ac2d0857f1241 0x141472485d91c9b 0x2bac58d4e4f8422 0x1762728c1e915d7) (w 0x16b44904e538a0a 0x19de33b86929cab 0x21ac71f81e915d9 0x248272cc8491caf))) (q (q (w 0x157c72c4e5b8b6a 0x27945794e5990d6 0x325e64b85e495e7 0x36ca72ece370911) (w 0x36ce2f985ef0056 0x3272fc55d15d9 0x145a730c56f0afe 0x2b5c0aa4b5196a2)) (q (w 0x34861088d2095af 0x95453a82d31b0d 0x326664c8b949cc7 0x23ea732c65f1055) (w 0x399e1a986c50672 0x17c2723c57f1c8d 0x2482734c659083e 0x399a735c5a10b56)))) (q (q (q (w 0x16f472d4e678d9a 0x39b62a0858c9cb7 0x2ac2737c6e30bc1 0x2ac659d83a90cea) (w 0x34662b78e611a31 0xd1c738c6cd1191 0x399c36288e11ce7 0x39d62ed83bc9ccf)) (q (w 0x39de2b6857d1c01 0x11f424084c908c5 0x39ee0f988229cf3 0xc5a73ec4f31241) (w 0x28a469c4e7f99ea 0x1b141a288489453 0x3a0e2978b3e9d03 0x13b44904e819d02))) (q (q (w 0x3a1e38589909d0b 0xcd2744c4f91241 0x2ec439c43e187c2 0x208c0f981511d17) (w 0xe34728886b1c9e 0x198434b4e4f81ea 0x32dc490827909f2 0xbbc35286db0ce6)) (q (w 0xf945c887010e06 0x474094888b0b5e 0x399c36688fb1c9e 0x3a044c886c512e6) (w 0x244c38586c51226 0x353a13cc6c51322 0x168c2d689211c8e 0x76c4114e499c92)))))))))) (q (q (q (q (q (w 0x394636688fa9c9f 0x1a5a746c6c5067e 0x3a3413c4e8f89ea 0x3a462d0892084f3) (w 0x2a52749c34704f1 0x3a5613c835d068e 0x119407a8abd1b01 0x1b2473a88f49b03)) (q (w 0x9e436683471b02 0x1b344754d819cce 0x399c1a3838d1b02 0x2c7413c85af19ce) (w 0x360613c83471d2a 0x310274bc1dd02a1 0x21cc3be812903ba 0x3d41c686cd0622))) (q (q (w 0x360474a8e93163a 0xd1c4724c419cce 0x2aa655487c69b03 0x2e474cc3bf07e1) (w 0x1a640ab818d167a 0x1b4c3c887410e96 0x203c5c685670f8e 0x3a6e1c680f510aa)) (q (w 0x3a6c2fbce8b0bed 0x4bc5764e9b871a 0x3a6c42b88e50ace 0x18fc1a381ff040a) (w 0x33da74dc0f503a2 0x3d44398e9d8252 0x399c1c68e930bee 0x3a7e1a38b1c8bef)))) (q (q (q (w 0x74474a8e9b0bee 0x17de13c8e671882 0x310639c8a231a71 0x17dc74ac3470f7d) (w 0x1b3447a45f784f2 0x16bc6ac4e9b8d92 0x3a86385883e9ab3 0x1c2c751c6cd11e1)) (q (w 0x3a4c58e8e930bee 0x3a961ae884a8bef 0xd642fb8e930f7d 0x266c6aa427984f2) (w 0x23ec39787370c4a 0x3d40fb86cd02a2 0x15b42be89208bef 0x355622e860c8c4b))) (q (q (w 0x3a4e4b98b4b1291 0x3a9e37a865f052d 0x34e21e0c3c10789 0x160443580f90e46) (w 0xf9c38043c58aa6 0x1b5435b86f31506 0x3aae33289f89d53 0xe845418e1d0809)) (q (w 0x227c70e81808743 0x248431b86570742 0x396a0c0c5890aea 0x1adc75486ef0cc6) (w 0x7fc72443a18daa 0x129a724c6c512e6 0x271a253c5990b36 0x24b41c08ea98d36))))) (q (q (q (w 0x1cbc21c83110c62 0x104c4a484a70a62 0x288c4f2899b0a36 0x54457687390e6e) (w 0x3924445812903ba 0x9e437081870b02 0x399c74080f51266 0x9e2253c6c512e6)) (q (w 0x1b144b986319222 0x3ab65138d06925b 0xe2c496888b0252 0x3d436284a710d6) (w 0xa5a253ce671d02 0x197c4f0492d9c8a 0x3abe6d6872e93c3 0x1b1447d827907ca))) (q (q (w 0x3abc4f08a329d63 0x3964576872f0aa6 0x7dc758888b0252 0x3d40a68279094e) (w 0x1b1447d8e671d02 0x271c51185c8894f 0x4a40ee81510e72 0x3d42c08e491116)) (w 0x25f435b8e671d02 0x1b144b98279094e 0xb93 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(12,25390246441303524251942918),(13,515044718053547161499015979150),(17,8117414157133615939717),(23,59243416400319521383055493),(29,9150553451591300604024),(34,1035941177416278159),(49,178283314408939000453610389508),(64,900812294652559497),(65,1026937826452086931),(74,56825896815999337094086789),(78,1013431975842226336),(80,1491011),(89,113260906021007),(91,13134545706772720951337),(105,15089819494550180372486),(110,118211594543254),(112,968373436358566035),(117,10330320812410021150725),(123,250091696365714678103039680517),(127,6678405983748827086872),(141,954862087519248519),(182,1139547607808778304),(183,8412530502476195242009),(188,9224371956933029240979),(192,76473708707131677283164280),(193,4503234731599910820776388678795406),(196,139101979844796),(199,837758051981418645),(201,1031442526463713481),(217,1040449724912705683),(218,1013427027905642644),(223,67405731727066671241920652),(225,1013430876867518665),(229,999917328065290393),(241,711654512695975969),(273,1013428124397068433),(274,548888),(277,89464348029149190027550728),(281,11363649248705133256724),(282,10773132750418941878276),(295,2150190453584585897409895756611588),(298,16980361406),(299,7951437456570546440298380358909958),(309,7895918079571503816727),(310,10921215611965601529864),(311,89464348029142593159110694),(315,139101174481085),(316,138549807210581),(324,15827450544176243048456),(327,250091696365773224897927086088),(329,99135754491495030840434713),(330,9003074083391570214949),(331,12483674284),(333,1878058225996537901),(335,15973490865),(337,881501563393400291938766487556),(342,130857454665901),(352,31133566403654604560826376),(353,9335043396581295685780),(366,14610298719827592028177),(367,959367336615452819),(368,9335079443514820132892),(370,89464348038150891455676424),(390,227799103071321209012989624332),(394,11363757328497979400212),(396,1337586683192983560),(402,257506036793998641153001570312),(437,1950092727538901018),(443,123709219651743),(445,1013431975841890449),(456,11363433064927097757716),(459,106115557138606),(462,103915996954781),(464,76473708707131126856261752),(465,1135012671898681500),(472,139102986346669),(476,9187550532977523703905),(478,16711999714),(480,14905446628856175190060),(481,14610298723676822274079),(482,626472621581248720771138199605),(484,1035923583082487951),(485,1040453574143320232),(487,12953575596),(488,106115691372716),(496,6752310067929776644246),(503,12953534641),(512,75264155684704446714396840),(514,1062977069301235887),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(524,11953868503918762827780),(525,247610980104290664207699984388),(536,954875284611965060),(537,1026932878649892996),(538,1026937276696404100),(539,125359158239381),(541,1010191111911895880212456988738),(547,12027736550504854511622),(558,963883583378350214),(559,1035941177416278150),(560,1035945575462789254),(561,1035945575865442438),(564,122060489285767),(570,1098995421161300116),(580,15053020595190753755202),(582,112709740839044),(584,127007351972033),(585,113809252466820),(587,1135034664748851407),(588,120406322233476),(589,139102919499976),(591,229253879308365),(592,9335174023513095176360),(593,995412079304810661),(595,614069340512591989455846907958),(596,59152755433118627762520994345885483044),(610,462801633332184016474497205829285567700998),(649,981902380739747986),(656,3837377668280903565332),(658,120960574849172),(662,139102516584605),(671,604185166959516967586600624276),(682,123314344747336099095494722),(690,119688268305299409180672066),(692,9335097462319832473769),(737,16980418748),(740,5030456052893142285683054443241526),(750,15436906723),(755,623995532539951397781544075412),(757,136354877866071),(760,1062977070777794724),(763,2765604131348272389480528120733629792508911638),(765,19647073881740212246355976),(768,17614096554156082120614521895129235460),(769,1098996520874180756),(786,9335169517714511872120),(790,9150634525732254580777),(792,8301859084820510597205),(796,136905574097097),(804,12544348975607361216585),(805,2150098845719447346883892655210500),(806,137454054465695),(807,17613609726801645310645872814238875652),(810,1639378441399271468),(820,1135037413527748780),(821,126456722620471),(827,1062963875161702575),(833,8818611126460476784800),(840,1071984268623061157),(847,139104060145843),(890,139104060407996),(891,130857454641328),(904,1751936540138848260),(905,30527332484806378459922440),(906,1751958533056086060),(907,1787965337157812228),(908,9187541525778134745284),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(912,229254349103124),(913,169880721203220),(914,3547445),(915,16712007909),(916,1008926177124515936),(919,16644882519),(920,99135643833552435346219033),(921,3481873),(922,3514641),(925,8154415732221512163463),(927,3514649),(928,3547417),(930,3416349),(931,2793757),(932,3514653),(933,3547421),(934,3383583),(937,14899863742),(938,16712106213),(941,1031448023216472260),(942,262474118076966323544475885574),(944,3449129),(945,3481897),(947,3547433),(948,37480722203628425615786028),(949,14499618272979467206722),(950,1783483730447679532),(951,1819512527466643500),(952,32038895664264827462058000),(953,18740379517029239962648584),(955,2531609),(956,160950945671151468505186172948),(959,1950105371452669977),(960,9003056068993060806852),(961,3449143),(962,3547447),(963,1013430873176137873),(964,954875284611965093),(968,3547457),(969,127008492732591),(970,62870636653085369849487496),(972,9297978721614351212598),(973,1026940575633997924),(975,10957658747848140128288),(977,1139540463197888669),(978,3481929),(979,3514697),(981,16712106215),(982,80273342496875),(983,824256599887757462),(984,981897982156013608),(985,1026900988382969956),(986,900800198816596040),(988,954843394345042004),(990,2924853),(991,138550679928919),(992,563009332753899549),(994,32644834507276464907952164),(996,15053002578593220976646),(997,127008694001823),(999,864771401797632064),(1001,1031445275242373253),(1002,1040449725516660871),(1003,3514721),(1004,1134987379439861884),(1006,3416421),(1007,3121509),(1008,3481957),(1011,1139538264174731440),(1014,1139544861311647922),(1015,1139544861445988452),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,9224227824150620070042),(1020,684627416702812184),(1021,1008886589873487968),(1022,1135044007576961088),(1023,7416311777694326096007),(1024,810728206269186100),(1027,5756032705080064180249),(1033,69521425950599287018160262),(1034,657604719426961424),(1045,139104932954300),(1050,1121517267924459668),(1051,1387164214124421140),(1059,134705074331798),(1063,123709957546129),(1068,1031445275377049801),(1069,139103322153108),(1083,122060489285782),(1084,711649014467035166),(1091,8043748802220925706372),(1092,1126026914865594527),(1095,1139534415213011092),(1096,139101979811997),(1097,106115489849489),(1098,118211795869846),(1099,1040455222470844551),(1100,544758000333995134207485255828),(1101,1031445275242807497),(1102,139102516814029),(1103,139103590383803),(1104,8301958157414907936913),(1105,139102919237789),(1106,1035946125218201747),(1107,8597182655677723123893),(1108,981897982156251301),(1113,107598382910851808959569961),(1121,71939609680768615469858967),(1127,1387164214594281513),(1135,1950105372258115613),(1139,9003074085041039106244),(1140,1134992872366907445),(1148,119989023840511190087385094),(1151,123709487784081),(1152,1031441426616492168),(1160,139103321907359),(1164,1031448024021803144),(1166,1878056573977665577),(1168,1117012568181407864),(1169,1139548157161939118),(1170,1337628469937086500),(1171,62871706577752443885592712),(1172,1031448023216103557),(1173,16980385999),(1174,8560329705972452130982),(1175,1139534415212847287),(1176,1071984270032773325),(1178,1116972980930379896),(1180,123710025072775),(1187,1004420927825969182),(1195,569520426900938313425690534038),(1202,53803323994527478711566364),(1208,9334917245206341795870),(1213,4665486586532983400160371099746452),(1217,8302030241949530955840),(1221,1139536613766406320),(1223,139103120580789),(1225,28412966809682178847457288),(1226,3579060201952221798408),(1227,1387155418501259289),(1228,118211594543302),(1229,3383639),(1230,3383607),(1231,113260906135695),(1232,15973728467),(1233,9335178535360200933549),(1234,544759509646406076895413289100),(1235,1139540462862508180),(1236,959376134184804486),(1237,139104060408021),(1238,118211594150041),(1239,56826191963905616159858828),(1240,1013428127551529110),(1241,959382182841196677),(1242,1387141674135953433),(1243,126456656355462),(1244,84120693112872),(1245,139104932954332),(1246,8707854093673298853940),(1247,1067469668241670228),(1248,134702322122872),(1249,9297884160865784561694),(1250,84116934918184),(1251,139104597278908),(1252,990909030104211609),(1253,9150310206077084893214),(1254,27807507699133690547486740),(1255,11400380605617169367072),(1256,123709958095049),(1257,1139532766280851615),(1258,139102986444981),(1259,16980582632),(1260,16712007893),(1261,136905574113481),(1262,137453853221023),(1263,16779108542),(1265,70126147096801536703266948),(1266,3416405),(1267,1139538264443338948),(1268,73753182891143743537709225),(1269,1135044008248049704),(1270,1040449725517078678),(1271,65974992961560),(1272,134704604430486),(1273,900803498021822473),(1274,16711852201),(1275,9003024534998502449353),(1276,139104597409980),(1277,8449622213886123122823),(1278,118210990170247),(1279,1013428127148458119),(1280,954869236693827668),(1281,1878060425221546052),(1282,990909029768831124),(1283,123709823721632),(1284,68009641365164960433545370),(1285,136905640345652),(1286,139103590645948),(1287,139104663568468),(1288,129757875667113),(1289,968384434159108228),(1290,1139548159443738805),(1291,7932964725840985636894),(1292,999919528229519510),(1293,1031441426146336915),(1294,1139527817807241364),(1295,7563957791726800871560),(1296,105015844151461),(1297,3416373),(1298,139101979771037),(1299,154485410668564),(1300,1535774206540029981),(1301,382843355278901268),(1302,1607840598483181641),(1303,3837377677627759034388),(1304,14362787961),(1305,12819292332),(1306,8781695134059420057773),(1307,3514709),(1308,9297843613625530097688),(1309,6641553030194527731764),(1310,7895931627206777421888),(1311,1013428126947205270),(1312,1139534415481462938),(1313,1139534415682732237),(1314,1139548161054310493),(1315,139103322153148),(1316,123709018071193),(1317,1139548159779184797),(1318,1071984268623323333),(1319,1013424278723928224),(1320,16443490494),(1321,703187724824897537175839735820),(1322,1013428127752904902),(1323,9003029042996780351666),(1324,959379434061930644),(1325,1044945627622547465),(1326,15680200859556904206344),(1327,1121512861085368344),(1328,1121495823218556952),(1329,136892821962776),(1330,1121512865716142134),(1331,1121512861085384728),(1332,2531625),(1333,40546078726349731936860903593536077972),(1334,8560320698775009566884),(1335,9003029041896664555698),(1336,1044947826982289544),(1337,711652310518341665),(1338,16980492510),(1339,31435465893739874790965256),(1340,477901076598062975933941399685),(1341,139100905971886),(1342,1062977069368320145),(1343,1139531116677685405),(1344,62871706505693199774892168),(1345,139100905914525),(1346,107598235323379624643567657),(1347,2150158270771006118234128973406212),(1348,229254349103172),(1349,869299194304913553),(1350,9224471039422762541239),(1351,9335151503865624019122),(1352,1531277205324603421),(1353,13134536684180303421481),(1354,100065759387672),(1355,1337586683192967176),(1356,8412616123095850721344),(1357,864791192402665526),(1358,9298230997419579539660),(1359,7674633752568625479820),(1360,1071984268556165296),(1361,16845750444),(1362,139104194666711),(1363,89464347903039054343880729),(1364,1535745066797269000),(1365,1531279404817883209),(1366,810733700538114069),(1367,3726656680787848798228),(1368,76170886951898669836009629),(1369,99135643779503741924089881),(1370,549700692219197856098387468438),(1371,10330361346455935041553),(1372,9003029041897000100018),(1373,8412616116498780954676),(1374,8412616117598292582454),(1375,136353804124215),(1376,1040433780048076967),(1377,1387155418031357977),(1378,99135754459968184181399577),(1379,990912328638914717),(1380,1261083214357930004),(1381,968391031363379333),(1382,6715317487940734992405),(1383,2924873),(1384,9335151507164830122148),(1385,1071986469257322701),(1386,57728237199601030846922760),(1387,257515709381282286892631638024),(1388,71333560125763489279221905),(1389,9335097462319832473764),(1390,864776896871931929),(1391,127007351972016),(1392,2793753),(1393,1121531005711491109),(1394,1044947826981871749),(1395,134706147893431),(1396,56829324605287432133439569433671221335),(1397,37782067953580825005703188),(1398,3394583733124747935764),(1399,154487558414356),(1400,626473226745202337637497864212),(1401,229261395591253),(1402,10330424401798990340103),(1403,4949482415780776796520441406890021),(1404,16980492478),(1405,1121513960731312182),(1406,6715326459403781218327),(1407,8560320698775009263749),(1408,10330505466592283009046),(1409,89464237222577360865640456),(1410,84930433299070833855250452),(1411,1481701871268839432),(1412,7379409246058533036055),(1413,7674624745369370738828),(1414,93091014645392451370721300),(1415,1135017063770292289),(1416,9003002017000365522965),(1417,89464237222577360865640473),(1418,999905232900317341),(1419,8523260544995784310824),(1420,15643401971191922327581),(1421,1531292598487195668),(1422,105565330792512),(1423,123159664394295),(1424,122060220833942),(1425,1099002567986733211),(1426,62870636662092569238446216),(1427,8301940165559205372040),(1428,72241914774010535626440844),(1429,963857191877664901),(1430,131407143190700),(1431,123709756727494),(1432,118210789040275),(1433,1531279404348022804),(1434,9150553435095270719608),(1435,1126023616330735799),(1436,900799093062967305),(1437,106115557081245),(1438,137454054523039),(1439,16644751542),(1440,32644834507266018540814344),(1441,1044958822098567304),(1442,8781695141208258961583),(1443,1391662868097171476),(1444,1013430876196380832),(1445,1139534414541824160),(1446,1135006070264832052),(1447,1607802660835196936),(1448,3984965149814021595204),(1449,123709957988512),(1450,1013428127618302111),(1451,123709488226464),(1452,1013430327111319709),(1453,1121524414547656776),(1454,1071983720075149383),(1455,6936791018916401111197),(1456,66497856896837421320347796),(1457,819750800968704151),(1458,105014636109975),(1459,16980418780),(1460,959382182505652377),(1461,15973769406),(1462,1071983718196297894),(1463,16779108574),(1464,1071982620496699568),(1465,310374907631947240924395466014091417723028),(1466,123709488152726),(1467,99135754491495030840434705),(1468,67102393539577835217404049),(1469,5030552625516973389041000359534712),(1470,123709488251030),(1471,9003029036947452944562),(1472,8301827554674377588872),(1473,1040449725382860936),(1474,9335052405979909374110),(1475,8523413684433733386406),(1476,9003056068993060806857),(1477,139101174472878),(1478,1531292598487392285),(1479,1071984270167023814),(1480,14899724460),(1481,9261364533069014925476),(1482,122057469034655),(1483,9298185943824139460677),(1484,123709823770784),(1485,123709958095055),(1486,15101296847),(1487,1013428127752831126),(1488,9298185943824139755625),(1489,1391671665465532452),(1490,1139540462392541341),(1491,1044949476249747589),(1492,102762421323924269040902169),(1493,1265562078530797588),(1494,27808430103891370167140360),(1495,3579051193653321211912),(1496,1878047777884643353),(1497,70126110207823587592184006),(1498,10404368998033204142103),(1499,138003139313814),(1500,9002970490152766840979),(1501,1013431975707672733),(1502,1116998822607650870),(1503,1531277205727518788),(1504,139102650876063),(1505,10330559504839942021139),(1506,9150589481488167305336),(1507,9335169512215812751480),(1508,27808430045344575414018068),(1509,1139544860908814523),(1510,139102650900639),(1511,887303695062114436),(1512,10330424396851120906248),(1513,138551350992993),(1514,7674777890300112208007),(1515,9003002017000365400221),(1516,1139534415078768836),(1517,1117012568382709880),(1518,118211594543305),(1519,1139528917520589001),(1520,27808430103891370167156756),(1521,9150589481488032718968),(1522,981897982156210240),(1523,137454054547615),(1524,62871559003799854209179781),(1525,1040455223679312073),(1526,10330568530181138620424),(1527,14905446628855839596585),(1528,73752887671172173986431108),(1529,9150553421901131186296),(1530,139104060448981),(1531,139104597016749),(1532,8412679160296561352741),(1533,139104127295679),(1534,139103120580767),(1535,869298093987979421),(1536,923348437818286213),(1537,16980435166),(1538,16712106185),(1539,9003056068993060544676),(1540,999917328266616967),(1541,1040453574142902404),(1542,1004420927289032734),(1543,9335052405971721043998),(1544,1135029716073283614),(1545,66498484090639526938181777),(1546,139102650818719),(1547,127558852673712),(1548,544759510679549850211432243333),(1549,136904701624417),(1550,139104597156028),(1551,15503966398),(1552,9298285031266909650974),(1553,127008761372873),(1554,9003002018100078477460),(1555,16778772655),(1556,99135754491495030974652441),(1557,1603340298196131876),(1558,990910129817165981),(1559,1139541563179376841),(1560,10330505466592283009044),(1561,99135754568056224505602065),(1562,10367538570177045381128),(1563,1531274456545304595),(1564,5608368697541545656344),(1565,137454457438398),(1566,89464348029139843910148101),(1567,1040449725718405270),(1568,1265558228897800221),(1569,257506036793989633953746812936),(1570,127558852591782),(1571,869294795519344656),(1572,65893578449967793822720146),(1573,1878058225996693540),(1574,13134644787616005333065),(1575,16980287693),(1576,99135754568063921825587268),(1577,7932955736241568268447),(1578,127008023134415),(1579,16980361423),(1580,16980304079),(1581,16980025517),(1582,1139544860976062652),(1583,1008859096713429016),(1584,127558852821158),(1585,126457259556919),(1586,126458199195703),(1587,7121298999746992775313),(1588,1044962122311065775),(1589,1116998269093740641),(1590,981902380337037398),(1591,117659958976598),(1592,963876435277062230),(1593,14899749036),(1594,2109568691251464597811078703030280),(1595,74961592138865116760277112),(1596,968389382095954055),(1597,999898631400939574),(1598,999917329072046230),(1599,131405061881911),(1600,9335169515514481582200),(1601,136354877866039),(1602,1135023660840157249),(1603,8302039255746660728856),(1604,139103120564383),(1605,67103316034419602213765266),(1606,7674633752569565028492),(1607,8412697195593711812805),(1608,16778649759),(1609,1067478469435760772),(1610,604183655986723406334272274580),(1611,3837377681477190844452),(1612,14899576991),(1613,7785431306752970793092),(1614,1062977070912110768),(1615,14698602694),(1616,127008761258182),(1617,96716463925156081215733777),(1618,1076486768202145926),(1619,1076488417469587590),(1620,122608969900183),(1621,981886983952621719),(1622,1013423729102028959),(1623,1035950524204638342),(1624,1121513419298078868),(1625,76473782561643824523026564),(1626,1139534415078654100),(1627,824256599485046934),(1628,139105000005852),(1629,126459138834519),(1630,15503728817),(1631,9224421497627167219846),(1632,99135754586077220420763656),(1633,118211594215559),(1634,1013428127752511641),(1635,1044961021591658672),(1636,999917328870596761),(1637,139102986404013),(1638,69521167673658758919274630),(1639,122060220588179),(1640,9003056068993060610221),(1641,9003074085041173471396),(1642,118211795796118),(1643,139102516682909),(1644,1121527164602982497),(1645,1098999269787607236),(1646,1139538264443191472),(1647,1035925232349929606),(1648,1139540463198052540),(1649,1062977070509400240),(1650,12544240884268099248148),(1651,123709957939360),(1652,126459139768420),(1653,10330424401798923231249),(1654,9224471042172816867506),(1655,123709018071185),(1656,3579051193653321211926),(1657,1013430876330533017),(1658,1391629878721429524),(1659,2213847997219260776468),(1660,1013431976714281113),(1661,1121527714492768390),(1662,1098999269653364869),(1663,1121517267790217349),(1664,981901280825409620),(1665,122060220809351),(1666,815248850004713617),(1667,10330415389101976133654),(1668,10330613566177009647636),(1669,12544222866020157857817),(1670,626471413061271037147977580700),(1671,999917328669024391),(1672,122060220833927),(1673,187470759501844),(1674,14899724463),(1675,8449599694788474871961),(1676,68010231742057156204273716),(1677,72241878047169870420320452),(1678,990909029500035205),(1679,123709823836368),(1680,1013431976714281105),(1681,11363757346092111798297),(1682,1044962122311262409),(1683,118211795476633),(1684,4462669916623847844076646281920645),(1685,130856984895678),(1686,15101190334),(1687,604186074354943536044875022504),(1688,76472380410940788137238660),(1689,14899699867),(1690,7822122094977765023765),(1691,139105000005820),(1692,1387155418836803613),(1693,1067452079008948356),(1694,1139540462862344349),(1695,1040455772629680294),(1696,1035941177416278183),(1697,9335178535359059861661),(1698,1031441426750709908),(1699,8560329705424642711685),(1700,13893091487),(1701,9335178535360133603501),(1702,139103590424749),(1703,123709823754400),(1704,1040455222471213252),(1705,954848886466486293),(1706,589329282504815960586917822598),(1707,1013430876397641881),(1708,123709823377565),(1709,139104932823228),(1710,981897982155882520),(1711,16979976351),(1712,9298172442926567202940),(1713,73753182904656193364926645),(1714,1139541011276013700),(1715,10330505461644010897425),(1716,16980582601),(1717,8191322758109539254407),(1718,1139528917520195737),(1719,1387177408263856148),(1720,1044948926493917320),(1721,139104597016669),(1722,8560329692229227577479),(1723,138003609215111),(1724,139104194322604),(1725,123709488177312),(1726,1098999269652856979),(1727,1071986467646464175),(1728,1121501871673442358),(1729,1013430877135978650),(1730,8191322758109002350724),(1731,9335178535359059845294),(1732,999917329071923353),(1733,1139544861982818515),(1734,67103316016415098771914884),(1735,31133418915280303409061913),(1736,968389381894627481),(1737,139103322169534),(1738,8707908163811694452869),(1739,13134550210373489336356),(1740,16712106153),(1741,864795044384989340),(1742,10330361346455935025169),(1743,127008962699465),(1744,1126030763625996460),(1745,990909029500002437),(1746,8117526773515532419205),(1747,15504023718),(1748,1031442526463664276),(1749,10330307299411780313096),(1750,16980435134),(1751,89464348029142593159110664),(1752,123708548309145),(1753,604184865318429938479321612437),(1754,1531292599292960788),(1755,864790092622602292),(1756,9335178535359395365021),(1757,9261364524271848161428),(1758,10330316306611035054088),(1759,11437260579115939127321),(1760,16712114407),(1761,10330316306611169271816),(1762,10330559516384411435016),(1763,8486502191235465855176),(1764,8560329705973257527431),(1765,127007083511974),(1766,127558852845766),(1767,1013430876397641873),(1768,31435797822528365793714184),(1769,954875284611965077),(1770,15504023750),(1771,32644834507269867032854596),(1772,9335079376994097872926),(1773,1013430875927584921),(1774,9334903781686459678748),(1775,8486502191235264528584),(1776,1139536613296603300),(1777,1387177408666705956),(1778,1139534415213011140),(1779,1139534415213011077),(1780,139103120662711),(1781,137453853221047),(1782,99135754523020228232028167),(1783,9335052399374651277364),(1784,1099008066954502340),(1785,76473302878739515617616004),(1786,981897982156128310),(1787,1013431976714297489),(1788,1135026966690889852),(1789,139103724880079),(1790,1035947774888738918),(1791,130307497402559),(1792,981897982156111924),(1793,14899667116),(1794,137453853048991),(1795,14899601567),(1796,864774699728445464),(1797,76472749309785218502516894),(1798,6715299436706505596949),(1799,105015038804127),(1800,12819202207),(1801,8264952076524132671509),(1802,139104261480629),(1803,810733705034899477),(1804,1062973220607885481),(1805,5608458752490387791896),(1806,12483698857),(1807,10330568523584068886553),(1808,7121262956101197283358),(1809,105015642783903),(1810,137453853335751),(1811,1126026365042745478),(1812,9335061427474694389918),(1813,1004414879975858240),(1814,981897982155915292),(1815,1139540462862180517),(1816,139103724617903),(1817,1008928925768999008),(1818,1071980419862626473),(1819,15089819494548301324294),(1820,1013431976714690720),(1821,869299194305134752),(1822,9150409306713055330424),(1823,9150287705672744869909),(1824,126455917502516),(1825,9335178535359059845303),(1826,1044962122311000230),(1827,9150598491985956544632),(1829,9150598490336890331256),(1830,9150598493086474805368),(1831,9150233644879191466009),(1832,136351656640599),(1833,123709823385745),(1834,74961702855362755492569208),(1835,5030423864941480082096185101459478),(1837,1117015316825890936),(1838,2150158272886700134584116373004294),(1839,37782510914131023553019924),(1840,1013431426018943123),(1841,1139548161054589148),(1842,139104932561069),(1843,11342110772),(1844,1044961021390299300),(1845,1117016417612955768),(1846,8265145769249046364316),(1847,13134644787616005464132),(1848,100067638435892),(1849,1121495274603864116),(1850,16711999717),(1851,9335065932723052249140),(1852,70126184003803232857030790),(1853,9150233644881338966041),(1854,74961702832839809687953528),(1855,18135842811238431282348052),(1856,136350783954968),(1857,16644489303),(1858,9150598490336890814584),(1859,1135043453593067585),(1860,9150598490336890830968),(1861,1265558228562255897),(1862,136352395239511),(1863,1062977069167222960),(1864,9150598493085468557432),(1865,76473708599011747832791112),(1866,1135044006637437015),(1867,10330469432297236119572),(1868,11806776430441095626784),(1869,15436529751),(1870,26296350424615404213313556),(1871,1121501871673630784),(1872,1008889887803842584),(1873,123157516910679),(1874,1135044006637436952),(1875,1139531664621781166),(1876,139103456428220),(1877,1139544861512794285),(1878,18135842788718783878053908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b144b9863111f5 0x4a462081508c63 0x21ac0f486311116 0x399c74080f50b92) (w 0xe844be45c98d8a 0x17da0c0c97d0302 0x17c21d0c1290b2e 0x195c5b38227096e)) (q (w 0x2ff418b8e5b0c6e 0xe2c54887c70e4a 0xe84445818110d6 0x23ec253897d0b92) (w 0x3a0407a82790d8a 0x244a0c0c6cd1cce 0x2cfc3628181067e 0x7ac57643a18a5e))) (q (q (w 0xd2447a44a78abe 0x17260948e968b2f 0x1b4c1a3862f11e9 0x9e41d086c90d5e) (w 0x16d42de8df484f3 0x17de54186f28743 0x3a7a13cc6cd04f1 0x104c515462f86b2)) (q (w 0xeb46dc4631845e 0x28ae2728b7693c3 0x2dde313863312ed 0x20c254ac3431529) (w 0xfcc13b4c418d96 0xa7a6dcc9c704ef 0x8bc517429f8d0e 0xd6c54a4a2f8826)))) (q (q (q (w 0x2c761a48b1c952b 0x1b5437f84d704a9 0x396636588e49c93 0xdd43564e678692) (w 0xa5c2a085430e02 0x3074379866517ca 0x3a0636a86af13f2 0x28be4818a2f1215)) (q (w 0x20ca74bc6c91219 0x232a54aca95163a 0x7d455b4b1d82da 0x3a7e5118836956f) (w 0x1f1c757c725106d 0x3ace0fa8d9c9d63 0x14642a98ddd138d 0xd0c4798eb11522))) (q (q (w 0x2a5407a86af0d9a 0x30742a08df49d6b 0x3ade36a86af0de6 0xe046ee8d131521) (w 0xf3c12a8e491d6e 0xd0c36680f51a9a 0x22b275aca951d6a 0x3ad43668eb78686)) (q (w 0xd0c4644eb58c5e 0x3aee3668eb9869e 0x387c1704eb59d6a 0x1f1c75887411bb2) (w 0x3d44e385530a32 0x2e2c33d8e9a85c3 0x1b541a183f30dfe 0xb8635782e107e7))))) (q (q (q (q (w 0xf3c2b68e491be9 0x30744e3834311e2 0xb846a683f30d5e 0xb8675a8a950d9a) (w 0x3aea4f0c6af13c1 0xfcc4e342e185c2 0x279435785190aa6 0x3bc0e981510e72)) (q (w 0x21bc09489e110a2 0xb8445d86d517ce 0xb8654a862f1d6a 0xed41f9c6751af1) (w 0x154c37989e19506 0x3ac4548851910ae 0x2a0c7404be78daa 0x176c66c86790cf6))) (q (q (w 0x129e25388571d2e 0x12dc11386330be1 0x38ac33186ef15e2 0x129c0948875181e) (w 0x239436a8be71216 0xb8445786af0d9a 0x129e3178a9501ea 0x177c51789db1d2d)) (q (w 0x2a5407a88af0d5e 0x2bda517c2e10c5e 0x176c561851b081e 0x243451189e50c42) (w 0x1840a986c90e72 0x28bc48586391206 0x2a5407a88af0d5e 0x25c2310c2e10c5e)))) (q (q (q (w 0x129c310812f0252 0x2e52253c2e1152a 0x9541f38a7b1d56 0xb842538b1c8c43) (w 0x129e337860a85c3 0x275a305c6cd1159 0x22ba170c2e10c1e 0x197c519462f9b02)) (q (w 0x1ddc0a949719b5a 0x2a561a08e82945f 0x12f457bc5411241 0x19ec5c589f9138e) (w 0xf3c12a8af91c92 0x212258ec6b71a9a 0x2a5617086c5152a 0x1adc2f68df30be5))) (q (q (w 0x36b45fd868e97cf 0x17ca5fdccbd0cda 0x1a5a607c4270486 0xfbc20f88a909d6) (w 0x22a62f785ed0dae 0x2b4266cc6711715 0x1a844544ad18d6e 0x195c35b8d37113e)) (q (w 0xf463ca83d09153 0x283468684b10d2d 0x3942686c6b70cae 0x18a45fd4d4d8682) (w 0x3606094888a97f7 0xb844c28bfb1291 0xeac1e78e3097f7 0x8bc4be4dd99716)))))) (q (q (q (q (q (w 0x38ae35b897c9be7 0x2fea454c6351151 0x2c3da4bfb8d92 0x3882718c00d000e) (w 0x2fea710c12f0252 0x1ddc18b4bfb8d8a 0x336666c868e9d03 0x17aa755c89f07dd)) (q (w 0x3d4318897d163a 0x3a344624b1d91c2 0xcdc7284b1d963a 0x2fec54a82e1163a) (w 0x1b144894a958d8a 0x129a170ca9505c2 0x2b0472244a78896 0x197c6bc4a95852e))) (q (q (w 0x2c766bc8b3e9583 0x276c33689f90cbe 0x2cb41dc4bfb8a5e 0xee632f86a10db2) (w 0x3a9a596c66d1af1 0x1bcc35086d918d2 0x2fec36989489d1b 0x189c314894897f7)) (q (w 0x1b4a5fdcbfb1d4f 0xaa43474eb19d4e 0x19b458e8eb58cbe 0xbb45924b1d8a5e) (w 0x3a9c7588b1c964b 0x2b0437a4bfb97f6 0x2484165854104c6 0x1814617860708a6)))) (q (q (q (w 0x19b46d68b1d1a4a 0x5ec2a84ac196de 0x2522617c69d0d32 0x1a6434d86af1582) (w 0x23aa560cea717f6 0x3ac64a18bfb8d96 0x197c33f8d7917f5 0x1b4c31e89431056)) (q (w 0x178a75ec6af1582 0x3afe3f085e38c26 0xc5c578877b0ca2 0x250c07a86d5045e) (w 0xd2431e88391282 0xe043578ac10da6 0x39045608e9b1d7a 0x2bdc3804af19582))) (q (q (w 0x19746bc8a330ce6 0x1b544fc86f30cbe 0x3af633f8d7895ef 0x2b065608af10e5d) (w 0x2bc631986b70da5 0x2b02760c1e910c5 0x2c743974ec395e2 0x18d432b86b713f2)) (q (w 0x34bc15385ee963b 0x3b0c58e89489d8b 0x1b2445f4ac19582 0x23146b488b4963b) (w 0x197c75e4ac19582 0x14bc3188ce89d7b 0x3af44154ce98c4e 0x219a761c6af0da6))))) (q (q (q (q (w 0x3e476189e10d92 0x1abc369862719d2 0x1f1611787c499d3 0x1b4c3138ce91c81) (w 0x23ca674c6af1582 0x3b263188ec78d9a 0x2914765c61b0f89 0x27e435786510772)) (q (w 0x3b2a1dcc6af1d8e 0x1abc3288cbb1ae6 0x1abc1dc89f9148b 0x1f94392830e8773) (w 0x186c11784130bd2 0x1c742aa8c968bd3 0x191c3d08c511bda 0x8bc20985e9123a))) (q (q (w 0x3a407d80a10c36 0x155676483811d8e 0xee43138a451055 0x154c5a843b98aaa) (w 0x1b5441586f30ca2 0x119455d88d90d5e 0x194421c8dd68aab 0x1a543478c4509be)) (q (w 0xa5c16382cb0bd3 0x19b46d68eb506da 0x155472086478c4e 0xee446c8abb0c36) (w 0xee6560846519d2 0xa5a2aac5971085 0x7a4554459798d2 0x278470b4a458a32)))) (q (q (q (w 0x1b242aa4aa98692 0x2aa655486308aab 0x3b0c55487ef12d5 0x154c76547ef8d5e) (w 0x1b5441586f30ca2 0x1b843874aa98d5e 0x1e846f680d31006 0x104c5548381123a)) (q (w 0x18c41dc87ef0142 0x1fbc7638ac10c36 0x271a387c3b91582 0x24ac73b8e410c8e) (w 0x119455d88d70d5e 0xee438788d90c36 0x6243c443b99582 0x34dc35087190bde))) (q (q (w 0x62631986570d5e 0xee2323ce23039d 0x189c58e43b995e2 0xee61dc86af0da6) (w 0x28dc6288ded0989 0x1316209861b0f4e 0x131420987e31525 0x1812262c9891266)) (q (w 0x24843378e3909a2 0x1a6c634829702f6 0x1bd4746819f0cbe 0x1c3e2c089e1144a) (w 0x18c407c89e110d5 0x1e9c75e86f48f4f 0x8342c080e30e1e 0x3e443584c512e6))))))) (q (q (q (q (q (q (w 0x2cfc31880f51092 0x3432262c72f0a5e 0x3b14157802d1a62 0x176c69785ed0bde) (w 0x17ac32b86b70c3e 0x145423284c512fa 0x2b041dc88e1118a 0x1e9e30f8cd28e1f)) (q (w 0x25f438783c516cd 0xee447088c5098a 0x17421dcc2e11582 0x7cc62143c58b5a) (w 0x38cc5fe44c580b6 0x1fbe39c8eb28e1f 0x200e33185890ddd 0xeda554c05302a9))) (q (q (w 0x97c1f04ac186da 0x19947178ada87c3 0x2d4604984c295b7 0x3a62628ce910ba5) (w 0x8a41874c978f22 0x152e2a581848453 0xdfc06f854d0a25 0x355206fc305151a)) (q (w 0x153605780ad05aa 0x30725e7c027179d 0x16c450c4cbb8d5e 0x334e31a8e689433) (w 0x1e1a253c629094d 0x1ac431c4787840a 0x303e35f8c0e8c73 0x200a674c6291a49)))) (q (q (q (w 0x16ec64448038d6e 0x100e201841a9913 0x2d7a20dc61b1509 0x24443874a85873a) (w 0x2d7e17f8e0a8e1f 0x2c522a6c2cd0a99 0x85453c4b1587b2 0x2ac61d68ab094f3)) (q (w 0x1eaa686c33d0771 0xe847024d258d5e 0x18863108b848743 0x34366928d0d1d35) (w 0x9e2692c6c912d9 0x3434366834711ee 0x7cc02e815684f3 0x34be75f877a9a1b))) (q (q (w 0xb8413c89890301 0x1a9419a41818772 0xee62d18e5485c3 0x2ad2698ca8317ed) (w 0x35e255ace2316f2 0x316c35d8af71c2a 0x9e40c08e8316f3 0x9e60bb81cc8303)) (q (w 0x272628cb9918a1 0x31443128d558b56 0x31464b989491d26 0x35ce0f881f7104d) (w 0x23d26ebc91d0ebd 0x1b244214e058d92 0x188635d86209c17 0x2dca70ac06d02c5))))) (q (q (q (q (w 0x1bd416186d90566 0x160452583b31146 0x20b407788508587 0x292e07c88549147) (w 0x17525b9c0f910cd 0x6021dcc1ff0772 0x316c5964e2f8d8a 0x387451a8a94965b)) (q (w 0x29ec5e58296952b 0x3443c4bcb8d76 0x321e2d08c869c67 0x2c00680070819) (w 0x395674f87389c73 0xc4a734c0610e25 0x2872091c12319ea 0x23b2189c1010a16))) (q (q (w 0xf547244a1d8686 0x3a3650789da9d07 0x1a526eccdd9138d 0xa42924e918ce2) (w 0x26aa749c42f15fe 0x268e35c86d51346 0x26ae04681110349 0x16b474cc0a9039d)) (q (w 0x176c3118a6c9d6b 0x3b0e12f82e09d7f 0x3b162b885831241 0x38b2763c2c7052d) (w 0x10ca716c5710b06 0x14042404ec9895e 0x3b3608089349d97 0x17de35c85870bed)))) (q (q (q (w 0x101a767c2e304e9 0x10bc214800b001a 0x34205852a9da3 0x323e0058007191e) (w 0x2aa212bc00104ad 0x7cc6b34aa9825a 0x3b4e4f08a249acf 0x29d257ec12f15f9)) (q (w 0x160c7004ed58b7a 0x28c0624ed78ae2 0x3b6e1c0891c9db3 0x2f6276ec4f91be9) (w 0x1c006840b080e 0x2e6424d84f90016 0x3b7e2bc8a070bb2 0xc5a770c43317b1))) (q (q (w 0x1adc3d34a6994d2 0x18d44738d449dc7 0x239e35c86570846 0x1ae42b885090a45) (w 0x29d426586929dcb 0x197c1548ec50ce6 0x2bdc36a8a331b0e 0x1b3447d83e30d72)) (q (w 0x243257bc72f1b5a 0x134422e4ee78d86 0x2bde3628af69dd3 0xd8a775c0ed19ed) (w 0x3b47564eed8616 0x1fbe3f788229d5b 0x3baa777c34111f5 0xdbc3f64eeb8252)))))) (q (q (q (q (q (w 0x2d9c4d185dd076e 0x2ada778c5710a12 0x1744a44ef3825e 0x16fc5c84ef59046) (w 0x271c32f8571079e 0x16fe35c82771056 0x2e4613b8e65079d 0x170429785bf1c92)) (q (w 0xd2474d45bf95ee 0x1fb2732c6b90f56 0x3bc47144ef7860a 0x21e2778c6b91b5a) (w 0x2c6ae81f11dd6 0x38b45f2800d000e 0x366c7788d870ae2 0x1704297835f13c2))) (q (q (w 0x1ae436a8c4f1cca 0xdbc3564e2d8702 0x3bae0028c9286df 0x38b635c8d991c59) (w 0x28cc77cc6cd0fe5 0x38a400680070016 0x20ac379865f0ae2 0x170435c852f1c5a)) (q (w 0x1a4a716cc4f0daa 0xd7a77dc65f0552 0xb1c34a8efd8c7e 0x3bec1db89e107d2) (w 0x132c7248e6506da 0x3bfe716867314ea 0x3c06472838b10a9 0x16fc57b8e6506bd)))) (q (q (q (w 0x197c7168e491466 0x2bdc2df8eff1056 0x38b657b86b91b32 0x19d437985f71de1) (w 0x1ae47148af90ae2 0x132c77d4e298daa 0x38043398e6594ea 0x366c1db8d870ae2)) (q (w 0xdb462786d50d72 0xf8c32f85f71056 0x38a473886d51466 0x170429785bf1c5a) (w 0xa341f443b795ee 0x1b246fe45bf8516 0xa5c205836e8bef 0x177400680070016))) (q (q (w 0x9546d68d490b6a 0x1bcc6c38d5f0daa 0x1b5435c8b671346 0x17da1b7cd5f189e) (w 0x15c46278dad1a92 0x19cc76a45f786de 0xf7c1f283089c5b 0x103420586ad0bee)) (q (w 0x1b5435c80070016 0xdbc2b88e2d001a 0x14aa1b7c3b7189e 0x1c005840b022e) (w 0x1ae43318ed1001a 0x1b541f38d86876f 0x33fc649852287bf 0x23ca1f3c6b90dde))))) (q (q (q (q (w 0x363c47545f78686 0x33d441b4e2d90e6 0x1d5267ac0ed03d6 0x3a040ab4e718d72) (w 0xe2c778c0ed1dab 0x1ae42c38d429dff 0xc443bb8d089a87 0x11b2684c38b01da)) (q (w 0x1b345304b07960e 0xe847164a6186aa 0x316c36a833d115a 0xcf43d588f48743) (w 0x313c60286cd0742 0x2bdc1b78a610d72 0x298625c85248743 0xdba0b6c34f02d9))) (q (q (w 0xdbe57b83a106a6 0x45a1d0c6c312d9 0x86476f4e2d801a 0x14ac20788b29e07) (w 0x338437986a30ca2 0x3a7c071891d0702 0x3c163ee85790d72 0x13e464780071c59)) (q (w 0x281c2ec8b990936 0x15e435c83ad07f6 0x1ef418b4e2d9e06 0x2e2c1f786768f7b) (w 0x28cc714439b8736 0x268c7518c4f0e1e 0x39946bc46778a5e 0x1b144b9470f8ce6)))) (q (q (q (w 0x38a62d08b6e9af3 0x2524732c06117d9 0x3c0e36388f09d47 0x2f2a783c5bd1c0d) (w 0xfce2bc83b107e6 0x35225e5cbcf018d 0x4bc67b4f0987b2 0x387420282969e17)) (q (w 0x195c35086d90ad2 0xf5c69544058c6e 0x269c32e8c8e8ad3 0x174236cc49b0d72) (w 0x33f47704c8f89f2 0x15a2695c5790d72 0x34408b45698cfa 0x3b8627985d08cfb))) (q (q (w 0x36e2624cc490345 0x94c4b64db98d72 0x23c419e86769e1b 0xdbc57b8db90d9a) (w 0x1b341a188f08cef 0x36e61b78af71212 0x3c3e0f4822f1dfd 0x184787833d11ad)) (q (w 0xd1c1a488bb107e 0x2bdc6dc86cd11e2 0xdbc2c3886312d6 0x19de1b7893f0cee) (w 0x283425086a11ac5 0x128631986571972 0x19de57b8e710ced 0x34926b1c6b91809)))))))) (q (q (q (q (q (q (q (w 0x19dc71786cf1d1a 0x34aa1b7c36f15ee 0x3384379865d0d46 0x19de2bc86b91c5a) (w 0x2bdc35c87ab1d2d 0x2f626dcc36f0cee 0x33843798c930d46 0x36e2716c31d022a)) (q (w 0x2fd20b6caf702da 0x1b342aa4db99d7a 0x155657b86b90f56 0xb8c0ff8e531041) (w 0x219c5f68275110a 0x3c1478787390ebe 0x250c45f8061045e 0x1ae43d585790d92))) (q (q (w 0x155435c87ab1c82 0x155657b836f02da 0x31a1e2c4ed0789 0x174410e802109b2) (w 0xf143458c93179e 0x269c65a84ed1732 0x38b2010c5790db2 0x821e2c5790d72)) (q (w 0x14b41aa83c50762 0x1b4c0b683eb0aaa 0x2bdc1b786b90af2 0x1b4c3648b768043) (w 0x18fc57b80210d72 0x8657b86b90da6 0x2f620b6c63313b1 0x1ae476883b71b16)))) (q (q (q (w 0x2c205436f8af2 0xc4c3e986a31006 0x15e4768836f17b2 0x2bdc0b680208627) (w 0x8430789d88043 0x2bdc35c8c0515ee 0x38bc36489528043 0x1b34476436f8042)) (q (w 0x283c3d5836e8763 0x38bc01086c512b2 0xdbe2d58dfa8043 0x383a1dbc2ad1465) (w 0x3b3a1e2cd491e0e 0x1a2e113855580be 0x6e06482b50035 0x11e215ac2ed052d))) (q (q (w 0x15c07542ed80ee 0x6600c883681d7 0x11ea23ccdad1301 0x17b223dc63b0846) (w 0x2b1236cc4b3095e 0x42c4f149a7887e 0xdde1ef8376958b 0x11da1efc509158d)) (q (w 0xcd2563c481007e 0x13d40034af78282 0x11142984bcf89d6 0xf343fb412d825a) (w 0x11161308af6879b 0xa5a3fbc5a70a69 0x1b746348605146a 0x32f437f86a10db6))))) (q (q (q (q (w 0x25ba57bc3d50cda 0x263438185a70e0e 0x258c1ea84790cda 0x243a23cc98111ee) (w 0x300c4c64bd98e1a 0x2f644b785a70e12 0x26044b18479121e 0x2f66197870088f3)) (q (w 0x342044c698b4e 0x14e4003800b196b 0x225428384750b62 0x3d44aa8b210d66) (w 0x37043d54d8b81c6 0x370423c89889b83 0x1a8c5ec44799302 0x383e3598c049bf7))) (q (q (w 0x134c369863d08bd 0xed44154e2d8d32 0x343d64e718cca 0x39242d8800b000e) (w 0x200c7388a3304aa 0x1ce45118d3910d2 0x18c4030897902ae 0x263436a80f503ee)) (q (w 0x35a44a247ad8e16 0x1eb6385898d0f5a 0xcac3f28d8b1d5d 0x177411787ed1856) (w 0x23741a388c112f2 0x1c2c4c6432b867a 0x276430786330656 0x1eb44aa86b30a0e)))) (q (q (q (w 0xd0c46088dd121e 0x2622195c347067a 0x258c19587ad8d86 0x211423c85f911ee) (w 0x200e1a187ac8657 0x1b3c3848c7b06cd 0x18c44bc4869921e 0x1b4c31e8633128a)) (q (w 0x362c590869d12aa 0x14d2487c5a716fa 0x37ec38087031c5a 0x23744878147065e) (w 0x9a44348989067a 0x21162d3884511ee 0x211446083470f59 0x200e47b88030bf2))) (q (q (w 0x25ba422c5070a69 0x11e44b1832b1006 0x23dc1a487ac8657 0x1bd2195c4790656) (w 0x19bc5c7447987f6 0x200e34e85348f5b 0x101a434c2130ba5 0x3d40a848c1974e)) (q (w 0x936126864e91bb 0x193e2928ac50a45 0xcd2256c4ad0115 0x16e422f48f78272) (w 0x39ba487c5370a72 0x25562098aab0c36 0x25be07c8d131719 0x3641b8819102f9)))))) (q (q (q (q (q (w 0x13fc24d41918372 0x126e2b689d086e3 0x1abc377868913ad 0x2cf24bcc6d70ada) (w 0x15b42e981bb8376 0xddc2a84ac58dae 0xdde2b686d7158a 0xddc34e81bb0aa1)) (q (w 0x6ee2b685d30dae 0x377a1bbcd0308bd 0x1b5c24a850d16de 0x258224dc49b158b) (w 0x126c5b78b3d8d86 0x181a24dce2f0dae 0x1bd434486810662 0x3640c881491d52))) (q (q (w 0x29046ef88771a06 0x6ec2e884950a1a 0x259a0c8c56d0ba6 0x15b42e8819112f2) (w 0x174427f849b1c5e 0x319447741918ada 0x259c35783490f56 0x1a260ad88768377)) (q (w 0x38bc24d81910376 0x25320c8c56d0ba6 0x17441b881bb8042 0x13fc56281910ada) (w 0x20220c8c56d0ba2 0x20421b8c1f303ba 0x126e1b8887503b6 0x332a404c04b0669)))) (q (q (q (w 0x167c0c843ab8756 0x234c71788d492f3 0x259c0c08a0e9483 0x2b162d08dea8303) (w 0x112429a4b8d8dae 0x221c5988406971f 0x379c33b8bdf18f2 0x30ae5c685071bca)) (q (w 0x31e63618dd912c1 0x15e435c8c2b12ce 0xafc13a4c2b8686 0xafe11780611606) (w 0x30ac63dc92f1299 0x31ea615c021066e 0x16941894c7b8042 0x259c2838de718ee))) (q (q (w 0x21146678d8498ef 0x141c6f383130b4a 0x31dc35b8c788627 0x15e45c683130686) (w 0x8419b8c2b18f6 0x17f62fe85dc8627 0x1a4a615c4130bc1 0xcdc46a4c7789a6)) (q (w 0x376263dce2f01ea 0x25844af85530d6e 0x38bc36188370a32 0x22e439c89e51446) (w 0x3372689ce2f11aa 0x183c30c895f05f6 0x140417d898a9b0b 0x16c40d8061127a))))) (q (q (q (q (w 0x259c19b8d1302ae 0x22e441e8c7b0686 0x262e1898e2f067e 0x31b25d1cba3106d) (w 0x38bc5c6857d1d06 0x2b9c63c4d8b8626 0x2e2c1fc80cb05aa 0x2e8c3288d8b0dea)) (q (w 0x36144c5895f17f2 0x206c49e821b0a02 0x55c027805b00c2 0x22e41a189671a26) (w 0x235441e8c7b067e 0x14061898e2f066e 0x21840e9891110fd 0xc4c717883d0f46))) (q (q (w 0x195c4af45018a02 0x2fe45d146198c32 0x3a0c636866312be 0xcfc45c8b8d0c32) (w 0xcdc46a883d18f6 0x140432883131c5e 0x14041a189668a03 0x2e3a189c3131c5e)) (q (w 0x2bbc0ab45018b4a 0x198e07a86308c33 0x102a30cc0f50c31 0x14046048ccf174e) (w 0x13a62d284e90892 0x1d7a3d1c4fb0bb1 0x24bc189498b8e42 0x24be08e8aec8627)))) (q (q (q (w 0x370a04ec5a50139 0x221c6a84b8d80b6 0x340038dfd080e 0xd041894b8f8016) (w 0x31b47178d008627 0x14d4353860c9747 0x31ee353853498f3 0x117a160c22f0581)) (q (w 0x37d2689c4c90016 0x15f418986250d8e 0x8645ab835b0ada 0xd6c3638e889b0b) (w 0x174c2cf8b991aae 0x2e641898edd0432 0x8642e9859f1aae 0x370e27c8e009b17))) (q (q (w 0x14d26c2cd851b15 0xdea6c5c4090816 0x13e46ab437b8b4a 0x16a41038ce69aaf) (w 0x38b62d481489bbf 0x27c43774e6f8a72 0xc0a449f1976e 0xf7e2b983de9ce3)) (q (w 0x3a0e211863b0be1 0x3a2633c84550c09 0x3a360a3813f080d 0x369a4dac3951369) (w 0x8a2025cdd50096 0x1aac29a42298726 0x1b4c67d85349d2f 0x3aa638687ce99f7))))))) (q (q (q (q (q (q (w 0xb8c02f879f04e9 0x3abe6e089528f3f 0x16c47004ebd8d92 0x3b761e58ecf8b6e) (w 0x6cc23b8cc31181 0x8446a48c1889e 0x17cc69d87189e0b 0x3b8a69dc6330d62)) (q (w 0x10f42334ee38cae 0x23e607488f89e0f 0x19cc788c45f0a79 0x3c4e38087030d46) (w 0x2d2278ac4c908bd 0x169c2eb4b498aee 0x3c662d38b209e2f 0x3c5478dc20716a9))) (q (q (w 0x3c7629b85350292 0x174a78fc4b10ba5 0x3c8e2cf8f218ad6 0x3672792c145196d) (w 0x15ec6164d9d83e6 0x134c1ea87029e4f 0x3c762d3845f1e3a 0x28fa55ac1451569)) (q (w 0x190c4eb4a3f826a 0xbfc35d87ec9e53 0x39c079871a8fdb 0x37160308dc49e57) (w 0x2372796c6c10a45 0x15ec2914f2f83be 0x16946814f318d66 0x3cd62cf8d029e67)))) (q (q (q (w 0x1b6c36e8a950c09 0x2dbc336862b0d42 0x3cde0108990952b 0x2ada6e7c5051b9d) (w 0x42c2944ab7824e 0x3cee0338ed89e73 0x25ba79ec0f51d39 0xc6413a496f872a)) (q (w 0x1eb622a87ac9e7f 0x3bfa29fc53f0a51 0x108c4f14eff83d2 0x7dc1c68ed49e83) (w 0x1e0631987809e87 0x21da7a0cf411a89 0x2f3c2404f458b66 0x3d1e2838cb0979f))) (q (q (w 0x14e42a084d11da1 0x14ea268c5071816 0xb9226bc4d309ae 0xc6458142e580c2) (w 0x15cc003431980c2 0x115452a4f498b0a 0x2ee63608bb894ab 0x66a7a5c5771a9d)) (q (w 0xc527a6c0d101b2 0x151c0c2431581da 0x151e2858bb8830b 0x14821c3c3870499) (w 0x27d41af4521845e 0x3d3e2cf88769773 0x3ce26a8c44f1aa1 0x15cc2934425884a))))) (q (q (q (q (w 0x237e46f87da9e73 0x14c03084ab0805 0x55c0c6851f186e 0x1cfc3a48a3701d6) (w 0x1abc715440381de 0xa406a8408986f 0xcbc2ff8b749c57 0x17fe2d387010dfa)) (q (w 0x329c7a8c32f0e05 0x1a8c6bb8b7d0fee 0x1b442d389db0bfe 0xcbc67d87028bff) (w 0x169c3518d7716fa 0x385c5d649db8da2 0x2aec2a9857f00c2 0x18f446985d111a2))) (q (q (w 0x3d3c70084f90c66 0xcbc26b81dd1642 0x193438086fd10e2 0xd0c53188cb13b6) (w 0x22ac2d383230692 0x31a45be49db868e 0x33ee36986990d3a 0x198474749db93b6)) (q (w 0x122c24a858e9d1f 0x221c22480069ea7 0x132c2588e00910f 0x10a40da4f558a82) (w 0x3d5e2b58e00836b 0x34a27acc6b10ea9 0x2d2694c48f0afe 0x1b2c46d42d585aa)))) (q (q (q (w 0x53453186271eb7 0x3d7e3658a629ebb 0x23540a686cd14c5 0x85c7294f618b4e) (w 0x200609988009ec7 0x1b4c34c8b6f1eb5 0x5345318f611eba 0x3d8601088e29ebb)) (q (w 0x117a7b2c7ab1eb5 0x200c5b78d03092e 0x1b4634c869d0da2 0x3802400c1371001) (w 0x19fc2b88a750b6e 0x2b0465d89f90de6 0xd246938d6d0b7e 0x238c4ec86d51416))) (q (q (w 0x17f429c4bb99772 0xca6194832f0d5a 0x282c1948b911771 0x141c47189d90daa) (w 0x160c1f3432982da 0x39242d88e0117be 0x141c0b6832904aa 0x2352194c8e30daa)) (q (w 0x2eba194c3291ec2 0xb4c14b43e780c2 0x1b4c4ed8efc8bfb 0xca45208a0b1eba) (w 0x1bdc7674bb991c6 0xb4c1638b851ec3 0xca452082911abe 0x3802163c8e30c7e)))))) (q (q (q (q (q (w 0x16242ba8ecf18ae 0x236c3088d9698af 0x1d6460d8299046a 0x1f8438d85bb172a) (w 0xc4090805910e2 0x33c45d78bc90f86 0x315c4298e171752 0x23241638d870aa6)) (q (w 0x236436a8a0b119a 0x234c55d88d104d2 0x20bc0fb8f291eb2 0x238c1948a4106ba) (w 0xd1c5dc88d71196 0x282c7b288c8846b 0xc8c1f38a62858f 0x234455d8853058e))) (q (q (w 0x282c6c38d6918ae 0xca452088d30daa 0x2ee446b8f5911c6 0x26f211ac2351156) (w 0x32ec6cd85890cba 0x357c1f18b851d9e 0x290436782350522 0x238c5c888e30652)) (q (w 0x3b3c13b8cba846b 0xca4520823504aa 0xd1c464429191c6 0x33c403081271156) (w 0x3d6446c8413175a 0x21c414888cb03ca 0x364c46b855f1782 0x234c4718a41046a)))) (q (q (q (w 0x234c4178e170652 0x3b3c65d8a8310a6 0x8d46b488d104aa 0x79647183291482) (w 0x236c0f2814d1ebd 0x19d447182351b5a 0x796471823515f2 0x2fc211ac003022d)) (q (w 0x5141af42918cfa 0x353c70042c7826a 0xca64bc8b571cee 0x38023acc4ed1b85) (w 0x34642e948cd8afe 0x1b424decb571776 0xd7c31f86d30d62 0x79437085a713b6))) (q (q (w 0x167c3ac4a419eba 0x22925dcc5d30bb2 0x33f43d581170cfa 0x234c3598507106a) (w 0x3d740f285530ace 0x11945204c5790a6 0x21c40e98bd09483 0x20bc7a787591e36)) (q (w 0x5544174d199eba 0x88c4064d4f9eba 0x7440e981e710e2 0x20bc68c811d1a9e) (w 0x167c46642239eba 0x84c5ab89bd1772 0x1acc5d488d2901b 0x3d6c73a87ab11b2))))) (q (q (q (q (w 0x214c111873913ca 0xd644558061101a 0x290475c8f5d105e 0x2904232880d18ae) (w 0x35dc65387f68447 0x22ae2d3880d8d46 0x2342466c3f70bad 0x10047ad42238446)) (q (w 0xd644ed88c90d36 0x23661118c050446 0x17f24decebb11a9 0xdb434b8695056e) (w 0x315e0a28b208bfb 0x2ee45ab8f4b1ead 0x309e1eb8c269773 0x10d268ccb3b07fd))) (q (q (w 0x249461e4d4f8056 0x26f447042318462 0x26f62dd8b14924b 0x306c65e86271ec1) (w 0x3d6c46c88d70cda 0x238475c88e1124a 0x1ce44f28b1a924b 0x361e38388d6987b)) (q (w 0x3b726c9c6c51249 0x232256fccbd15be 0xd044928d978d8e 0x236e36188da9b87) (w 0x22445a64eb9924a 0x187c55d83e710a6 0x169c76788d70dee 0x32f44928dc3105e)))) (q (q (q (w 0x3ae456f88d10cda 0xf9e1348d9311aa 0xf9c38183d506c5 0x1b3c6e18eb90cda) (w 0x331a1b1c92504d2 0x2e2c75543e789ea 0x28ec5dc4abb85d6 0x15243564a3b91ae)) (q (w 0x35606880d50a6e 0x151426880db0d59 0x141c06a85270a52 0x37c206dc5db0d7a) (w 0x152676884d18cb2 0x14da06dc00501b5 0x11a422f4adf9d9e 0x51429e4b4d993e))) (q (q (w 0xb5626d82d49773 0x238a663c6c511a9 0xca26c9c70714ea 0x13346c943298b9e) (w 0xca446b4d939eaa 0x2712194cf051b26 0x234c38688cb06c6 0xca473b88d71dae)) (q (w 0x2f345e4887086c7 0x3c143868def1196 0xd8c4178e1703d6 0x15d446988d710a6) (w 0xca47008ed71cee 0xca62588f550aa6 0xd8e6ea804b08b9 0x3d543ac854516dd))))))))) (q (q (q (q (q (q (q (q (w 0x214e19488e31b0e 0xca447184ff1b0d 0x150c79a8f14938b 0x1c1c46b8759193e) (w 0x2714429832911c6 0x150e4d089988653 0x21c2194c329198d 0x1b3446483e50b92)) (q (w 0x1d0446b8f5d105e 0x339a417c5190f8e 0x20ba429cf550b9e 0x15bc38088d31c2e) (w 0x3d542a985450ad6 0x235c7ae89251196 0x235c3ac832911c2 0x13342648542905f))) (q (q (w 0x11946e08f14899b 0x21c442988d090e3 0x13347008469193e 0x3d5446b882f11aa) (w 0x20be19488e10962 0x20ba429c13510ed 0x232c47081e50e16 0x6a194c329124a)) (q (w 0x6e1748203014e 0x326a417c8870a75 0xbec633407380e6 0x23262db8a7490e3) (w 0x111a3d6c61f0f59 0xce233846f0066 0x174a223c1fb1569 0x11ea194c5d70652)))) (q (q (q (w 0x235a233c06b089a 0x7947ae88cb0e16 0x28ea237c8e1124a 0x11ee23787090e0e) (w 0x1ae467e8c591dad 0x2004283847b11c6 0x11ec5be88d688f7 0x313c56f48018a0e)) (q (w 0x141c400870711c6 0x1022237c46f08f6 0x21146888b2101a2 0x8d6004823488f7) (w 0x20062cf85a51c01 0x234e35e842f1849 0x20d24ccc6d51cc5 0x27162838cff08f6))) (q (q (w 0x2d251dc6b91331 0xcbc77e42d185a2 0x2c844ec8ca70e06 0x238449288451a22) (w 0x2794548446f88de 0x12ec2184a918fa2 0x3a944634ab5804e 0x1bf436e8e1c95bf)) (q (w 0xaa47634c678d2a 0x13dc79d4c9b86da 0xcd405981c889ef 0x2182059c30502ea) (w 0x10626c9c83d01da 0x168c6fc4017802e 0x47c09287168833 0x114e2298dc8823f))))) (q (q (q (q (w 0x29ba52bc51114ad 0xcc438f4a6f8a22 0x2d1416983348e3f 0x2e2422e4dc384be) (w 0x18242698b89801a 0x143c00486bf0bb6 0x33a40064def8a22 0x17bc25c84311c3b)) (q (w 0x176c06f831b0be6 0x142c35180050d7e 0x181a06fc5110a1e 0x176c06f832d1bde) (w 0x134c09f8b8881bf 0x243048607066a 0x37c35683790dbe 0xcb635f85db05fe))) (q (q (w 0x17cc2f784b91c39 0x1c7c081831f1b66 0x1ab459186df065a 0x1afc17f85db01be) (w 0x97c668829681bf 0xcb606f86bf0bb6 0x370c14b831f180d 0x37c35f82ff01a2)) (q (w 0xadc19043798bb6 0x10c635f823f0bde 0x37c1968379125a 0x2dfa06fc2ff0bb6) (w 0x125419082970a26 0x17bc22e8db30cb6 0x1afc0018243181e 0xde6385895c865b)))) (q (q (q (w 0x2d14130832d0811 0xbfc2ed86070c0a 0x101a196c66d01be 0x17cc0158db308a6) (w 0xbfc2ed823f0862 0x3342015c0df0d7e 0x2bfc20344318d7e 0x102412184538be6)) (q (w 0x176c303860504c2 0x19b419680df0d7e 0x10243368604865b 0x176c06f84530486) (w 0x116c6e444538d7e 0x1c55c859688b7 0x102412185f3085a 0x37c35f82ff0056))) (q (q (w 0x11542ed845b08a6 0x2a3a015c32d1b9a 0x187c01540df8a1a 0x90e0ee884c8057) (w 0xcb641d8e2f1079 0x114e45b8e2f1171 0x238222eced10bd9 0x1af422e4511998e)) (q (w 0x2564717896688bb 0x98422c8d3e8a27 0x148c2b9823484c3 0x1ec222cc5090a52) (w 0x25ca2cbc56b0aee 0x86c1bd46098e16 0x1c7e0768daa8dbf 0x3ae0758aa90e2d)))))) (q (q (q (q (q (w 0x195c6f884a31dc5 0x24b654a88ae8947 0x33b2547c5a71a41 0x15dc4904aa98d7a) (w 0x1abc0c04aff8ad6 0x12b615284ac8303 0x642591c5a918ad 0x16cc42941918b42)) (q (w 0x214e1468a788b67 0x3b8253cc2051d69 0x16046904b458aee 0x2e2610c8f1696ff) (w 0x3cd2562c6db1589 0x1ac43c04c078a1a 0xf9e31a83e68f03 0x1282266c5b70999))) (q (q (w 0x185c66044a18d62 0x315e0028d288c2f 0x17f24d3c615134d 0x16dc2a145fd9936) (w 0xb9630a82e48a87 0x1482660c4131511 0xb8c2624cc78c26 0x48e0728122898b)) (q (w 0x25ea327c6bd0c9d 0x3bc575497b81ba 0x118678e846095d7 0x33406282c90169) (w 0x33b627f8c1699a3 0x34a642580f511c5 0x38a2268c41f09a1 0x293454e4d3f8db6)))) (q (q (q (w 0x36ae65e8c16949b 0x1a8455182c50c0d 0x36ce27684dc858b 0x1eb45f5841f171d) (w 0x1fca5c7c5f91aa2 0x2fae204840b1b22 0x354627c84ed0f35 0x36464af8e2f12a1)) (q (w 0x370e04c86610985 0x3726004813f1e21 0x373648986c5120d 0x28c0c581ef102d) (w 0x7be0e681cf02ca 0x1adc32b8b931a6d 0x13de04984f69bdf 0x33e26acc57b1ab1))) (q (q (w 0xd544684cf98ade 0x38a62d38d029c3b 0x2d526bec1011af9 0x2a7a5aac5a91e3e) (w 0x8447294a9f8a0a 0x39de2c08e529cc7 0x2e6a752c02112c1 0x3ad66fe8eab8b4a)) (q (w 0x35dc29a84f308bd 0x13ce351848b0ba2 0x160464785a71d49 0x3a942c089791d6a) (w 0xd6c69c89149d4b 0x3ae61aa81e49d6b 0x37e275dc5a31e41 0x3b1e258856b09da))))) (q (q (q (q (w 0x167c767c6cd12d1 0x23f42e98b991bf2 0x2c847674ed78692 0x13e476b815b0b9a) (w 0x3b1e1a488fd1d8e 0x190e369864306bd 0x113c76bc6cb130d 0xfac2d386431006)) (q (w 0x190e185814d0646 0x1b4a76eca371665 0xc2c191869d1dfa 0x115476b4ee1829a) (w 0x3b8c6e0845e9dc7 0xfac77085351a06 0x3b1c2eb4d038b4e 0x3b1e2d38b2102b6))) (q (q (w 0xc9c0b3829d0499 0x1d240c5830d0ef2 0x23a40eb8369133a 0x24541f487750efa) (w 0x2b7c1ad8eb5045e 0x212c1918937131a 0xefc43680f9111a 0x1264169897f0022)) (q (w 0x4cc37e87011eb2 0x21dc23486db023a 0x13346fc85b319f2 0x174c2eb85530962) (w 0x212c763895b0b4e 0xb8c1ae88c68023 0x34e4511878b07e2 0x223441288e9078e)))) (q (q (q (w 0x80410b886d122a 0x440e8820d0432 0x464258ec712b6 0x1df21b4c6431a05) (w 0x1d544bf44698512 0x2b0c4f5822f15c6 0x49c68387391446 0x16ce4368369122a)) (q (w 0x84c6fc84cd0bad 0x169c434856f0afe 0x1c0c26688cc8c87 0x15ac4438ca71bf2) (w 0x211468889d90aee 0x190c2d9895b138a 0x16ce2d38369122a 0xc840de85bf0775))) (q (q (w 0x133435286dd0bae 0x37e437e87030a7e 0x15dc2b58ca71352 0x2c8468888a71e4e) (w 0x169c28389c5108a 0x282c36981e5069e 0x2eb47ac8b968eab 0x30143bac94b00c2)) (q (w 0x7945058353118e 0x229e191875512b6 0x21b407781d10aa6 0x2336191875512b6) (w 0xa5c4348c690b7d 0x34cc06c82d302fa 0x360c37e87010372 0x37e443b850d0db6))))))) (q (q (q (q (q (q (w 0x5f62d385d1099a 0x5f20dcc5a7191d 0x1cec2d385d109f2 0x7941a982470642) (w 0xfa42d9800306da 0x223447e81490b7e 0xb4c0de832f07ee 0x56c3808f591096)) (q (w 0x3a5c351850f1342 0x200c422853b0fee 0x3bc43642478b4e 0x231c2a9857f0eea) (w 0x256c342863f0ba2 0x1bf43698ca71a22 0x16cc47e436d8b4e 0x2df40de888d18d2))) (q (q (w 0x7441b6869d1416 0xdb62d38701048e 0x3ae4008834911f9 0xb1c10e40119096) (w 0xfdc14180c116fa 0x2d0c671869d1382 0x12dc25e8c050c7a 0xdb46b085d10afe)) (q (w 0x5342d386cf0e02 0x2332163c48f0022 0x30121b6c0110b66 0xdb239dc2c70d32) (w 0x22340a481b91cc2 0x17fc38188fd037a 0x2df439d845f194e 0x1a643518d770da6)))) (q (q (q (w 0x169c2458247058e 0x2952123c011029a 0x94c19089870d56 0xb8c79f8773044e) (w 0x183c1a988c700b6 0xf1c0f28a0b0da6 0x4447e812706d2 0x37e426685d703a2)) (q (w 0x1402163c88d0b4e 0xdb62d389b11bf6 0xdb44a58aef1a19 0xcf4008814d1a52) (w 0x65c0cc8825058e 0x13342eb821103fe 0x190c4ad8df9122a 0x154c2d3857b0ade))) (q (q (w 0x2c847a78590832f 0x22ac44385348333 0x1c0438186a30db6 0xb1e2d38cfb065e) (w 0x16cc1b489c30bad 0x16446fc8755099a 0xb1c47e80110b82 0xdb62d381970332)) (q (w 0xd3c61085b311b1 0xda445345b38022 0x3bc2d9891503d2 0xdb436d856b12b6) (w 0x21b40cc82c711fa 0x442d38553032e 0x440be85d28023 0x12c42eb40118b4e))))) (q (q (q (q (w 0x44123817d8ba6 0x288c56140118b4e 0x200a0cbc14f0e72 0x3a544b4424786ee) (w 0x36ba163c8c70022 0x15ec2e943698c36 0x25a41a487be86db 0x4476743778022)) (q (w 0x11dc25b8bb28b67 0x190e19e81e48bff 0x23f239dc6c9130d 0x198c32147558ffa) (w 0xb1c4a585b311fa 0x190e4bf83771096 0x103c5498acf134d 0x15ec41a852512d2))) (q (q (w 0x261c47180ed10da 0x212c16387ab067a 0x252c2d988fd06ee 0x190c4ad86b312fe) (w 0x13ec20c477581c6 0x17642e98b99111a 0x7440ee88250af6 0x3c3c62184c510da)) (q (w 0x18419e88e3045e 0x25fc30d83771096 0x256c3fe894b058e 0x1dd42d988fd0c86) (w 0x14142bd85d88833 0x3c3c412886d0422 0xcf420c88e305c6 0x212c163894b00c2)))) (q (q (q (w 0x256c3fe897f06ee 0x3d642d988fd0c86 0x1b4c34c864c8833 0x16cc47e863d0c87) (w 0x39542e447758832 0x1dd4446801112d2 0x24544718d2912fe 0xd0c19e863912b6)) (q (w 0xddc42582c71c1e 0x4620c85b311fa 0x5de0bb856f0aa1 0xb1e284856b1135) (w 0x1cec6e086c51321 0x1b6c2da870086ef 0x24401e80c28833 0x3222a8c04305ea))) (q (q (w 0x15ac4e445b3897e 0xd345e9473b8a12 0x143c5be477592ea 0x23f2434c1330ffb) (w 0x25a409c888d8d8e 0x2dbc4c348a786ee 0x229c5be86a30d86 0xddc4b487750b4e)) (q (w 0x1dd41aa89908eeb 0x229e76e87e28eeb 0x22ae1a78c7112cd 0x233648380f511aa) (w 0x23665f7824d154d 0x12142ac84e714ed 0x7740b88487890e 0x3bc03084130c36)))))) (q (q (q (q (q (w 0x1c5c3a18e370f76 0x5c617180f301ce 0x55409384871769 0x1d0420982e302e2) (w 0x1d0c71b87bb01de 0x18407980e70e2e 0x141460b41718c36 0x206c43f86271a0a)) (q (w 0x7cc0ee896112ce 0x2a9c1f882530e12 0xf0446c836b02e2 0x23540b7895d12c6) (w 0x8ac3c885df0cc6 0x39c30d80610ece 0x3cac077886101e6 0x1c244b34171923e))) (q (q (w 0x5c41b5c8ef067a 0xdaa0b8c66311aa 0x3cac0b8838511b2 0x198c46a8963123e) (w 0x186c03087670456 0x2a9a0b8c0f301ce 0x2bd4128832707da 0x259c19e88ef0256)) (q (w 0x235430d81710e12 0x1d9c3a087850cc6 0x175c2d68c6c82e3 0x1414729857f0ade) (w 0x77440d886110fe 0x55c6ce81d103d2 0x5bc4ae806102e2 0x1d042ef866311aa)))) (q (q (q (w 0x206c73b886082e3 0x55c6ce81d103d2 0x23540b7895d00c2 0x25a43a085df0cc6) (w 0xb0c430422b82e2 0x25a411580e301de 0x5bc4ae826902e2 0x5c62ef866311aa)) (q (w 0x21840b782c312b9 0x38c07a80ef11aa 0x2cfa115c5df04d2 0x5bc4ae8313069e) (w 0x177c4b4866311aa 0x5c43e38b3284a3 0x8ac12889070587 0x22ac483422b92d2))) (q (q (w 0x94633188d50586 0xd438b85651555 0x1f1c3988ab3098e 0x3cc46681710f52) (w 0x104c4b1891f01ce 0x313472e40358456 0x38dc3e440f38886 0x7cc17183248587)) (q (w 0x31343b587b709ce 0x131c07982c3006e 0x1f943988ab30c92 0x5c40b787a90f8e) (w 0x8ac12888cd006a 0x247c030866311aa 0x104c30d85df12c6 0xae42608668806b))))) (q (q (q (q (w 0x1d641db86fe81e7 0xef43368d3f0d42 0x8ae215852482e3 0x3862128c40f134d) (w 0xbd415a42838506 0x39043138170856b 0x3d74367892506be 0x134c54e41719ce6)) (q (w 0x366431f88030d62 0x18f4274835e8573 0x3d74367892511a2 0x1bf2161c17111aa) (w 0x290416143278d32 0x24942b78e010572 0x17440f286e10d9e 0xae60b888d51002))) (q (q (w 0x12542c88e0f08dd 0x17440f286e10d9e 0xae40b888d51002 0x5c411188d48587) (w 0x2494634835e86d7 0x5c446a8f5d0d9e 0x19a417c8e188783 0x1b440de85bf043a)) (q (w 0x366435883470e02 0xb0c70085450782 0xca42e882b90332 0x24940f286e11002) (w 0x5c446a8f5d0d9e 0x12f41418b428333 0x18fc0cc8d1f096e 0x2354111817111aa)))) (q (q (q (w 0x1a74123419982e2 0x6644ed835e8447 0x23547ae86cf124a 0x13fc1b5417182e2) (w 0x140a4417182e2 0x235c38581e48333 0x1b3c49288cb02e2 0x141c23d8bf082e3)) (q (w 0x122c24a858a83cb 0x278c00f8a6c848f 0x196c53e42838d4e 0xb0e35e87a68573) (w 0x2c2a194c207140d 0x16940e5436b8122 0x5c428843c188aa 0x11be30f8af687db))) (q (q (w 0x121e14b8aa31519 0x238438185a71b0d 0x19b46d688e302e2 0xf546db43ed87da) (w 0x13060b888e107da 0x169c3848c0311c5 0x130446b86c511aa 0x23841f683d51196)) (q (w 0x5c447088db02e2 0x130655a82ba87db 0x322082c1051c29 0x365c47044c78126) (w 0x305a0b8c3ed02e2 0x24c21f6c2f70c56 0x12bc29244e79a36 0x11626a804489d3)))))))) (q (q (q (q (q (q (q (w 0x1bc2288c5ab16a5 0x35545d1439b8736 0x31b22accb4b0322 0x17645cc84b30322) (w 0x1a4a2b2c57917ea 0x15f432e86f51936 0x19b41b78c6d09f2 0x1b0c4b08dad1a7e)) (q (w 0xd361a681708b17 0x97c19a8ca90c19 0x1a843528aa3167e 0x1a4c33083cf0dfe) (w 0x1b3c3368cbd0922 0x241c59e84f90baa 0x189e2c589690e12 0x2e646368ac51461))) (q (q (w 0x25a438489070c4e 0x34fc59e46278b16 0x1b4627684b118da 0x31ba378c0f91add) (w 0x19cc381873187aa 0x15fc2b78c6d0b56 0x1d0c4b788608e87 0x31b42d585d68e87)) (q (w 0x1d0c4a685770ad6 0x1c2448386270da2 0x5c2313c58b12d2 0x1c24483862718e2) (w 0x3ba2313c58b12d2 0x37540258c1f16e2 0x5c2368c66d197a 0x36b459e4397872e)))) (q (q (q (w 0x241c4b487438e62 0x189c4ae870d0e0e 0x13fc3148daa8c4f 0xd2e1a581708eb3) (w 0x12e401a85231299 0xfb43498c6d1172 0x16ac49e86990d46 0x1bfc4af85cd0b96)) (q (w 0x32f43688c1f0eb2 0x1b0c4b08d3f0cda 0x257451e883d0e62 0xfac3a189690e0e) (w 0x162c4b445cd8c4e 0x241c386895d0e12 0x273c188458b8b9a 0x5c2313c0f90716))) (q (q (w 0x16ac63643a7874e 0xd44a646d18b42 0x301c799800a8e63 0x176c30f84308ecf) (w 0x1e162db8bc48ed7 0x1f52115c5770455 0xddc4b447b7826e 0x1f261a781708f77)) (q (w 0x311c2818c171d35 0x1b344568eb3101e 0x3d46da87c70e82 0xffc6ff86968fab) (w 0x1bfa400c2fb0a06 0x196c35083cf0d06 0x2eb420785f10be6 0x200440d81f500b6))))) (q (q (q (q (w 0x1ac41ac88b90c7a 0x2b0c1c0822717f2 0xd642ae80f50622 0x18f42ae87d50e46) (w 0xc4607a834306b2 0x9dc57c86831055 0xc443dd86839722 0xc441d8894c8623)) (q (w 0xc463e48e0f0686 0x3d40fa805b1885 0x184c36588ed188e 0x23ca1d8c2d9045e) (w 0xec61d887d58d96 0x1a5c27a86cb1be9 0x276438085b10762 0x1a745ee86991eb2))) (q (q (w 0x65a1d8c63d0da6 0x203c07a81f500b6 0x1f5411786cb11da 0x1bec2818537023a) (w 0xec41fa868f0d2e 0x1a747ac89d90686 0x23b20cbc63d0da6 0x178c36587e50efe)) (q (w 0x19443ea83f5845e 0x18f47ac89d9032e 0x28dc6da41978686 0x261c07a88370efa) (w 0x35a40cb895312ee 0x1a6c2008f5913b2 0xd641a1863d0da6 0x1dfe2dd89dc832f)))) (q (q (q (w 0x157407a81df1791 0x1f543bf886e8fab 0x22b43f2c8b7118e 0x27643698699032e) (w 0xd641a183111ad2 0x23aa0cbc7c90c7a 0x1ddc38f43118686 0x39d46314801936a)) (q (w 0x20ae1a188eb1282 0x306c04f8593036d 0x250c0ef81270186 0xf3c365887b0122) (w 0x30e17d83bf07b2 0x1bfc35083bd18c5 0x30e63f804f0186 0x250c3bd825314b9))) (q (q (w 0x2ac41de88cf0c1e 0x1bfc1ff86a10702 0x2f42455c22f0bbe 0x22ac1ec887b03be) (w 0x30e17d8c7f0186 0x21ec49e89471629 0x21ea455cab71de6 0xffc44983bf1b7e)) (q (w 0xe0407280f1049a 0x233c41b82291bc6 0x1d3c3a88a230f06 0x22ac40b82fb0186) (w 0x30e1178945122e 0x1b2c4a18ea713b1 0x1ce45118ac31276 0x30e11786cf0186)))))) (q (q (q (q (q (w 0xf640f78c1b1e25 0x1d2449e887b128e 0x1df408e812f024e 0xe542b189b519ea) (w 0x20ac061885d01da 0x65c1a188eb116a 0x252a061c3590f92 0x30e0cb80c30d06)) (q (w 0x1acc1a187ab1d61 0x254c200894c832f 0x7be369869b0d66 0x210a341c9d9116d) (w 0x1d3e4188dc10d96 0xd6c06187518686 0x32bc01f8b428187 0x37043c1c4ff149e))) (q (q (w 0x176431c85ff19ce 0x339c2d3863d09fe 0x3704365896c8f57 0x318a3d5c7ab1057) (w 0x1eae3d588319b82 0x1eac70780c3032e 0x383c18841978186 0x169c3c185fe8f57)) (q (w 0x339c3ac86390bb2 0x18f41a188f109fe 0x30c0cb87ab0622 0x65e0ed814e8187) (w 0x3b44da812708d1 0xd0c41888ea83b7 0x11a630588b88623 0x2bf47598203101d)))) (q (q (q (w 0x36d43e38aed0e82 0x74407a86cd0aba 0x1eae07a8aee8c17 0xc42455c6510f81) (w 0xfdc5b548cb8c72 0x1b2c4b083bd0cda 0x30c36683bd91de 0x84c2b38854919b)) (q (w 0x182c71088f115da 0xef446688ed01ea 0xc446b481d10f76 0x34bc18a43bd8186) (w 0x84c67188550ca2 0x19441d8460b845e 0x23d430588f107ea 0xff431e88f311fa))) (q (q (w 0x80c44243b187ee 0x237475981271042 0x3d441b877d0e7e 0x74436581ef12ee) (w 0x1b4c34d84010a5e 0x16c14443f58c7a 0x2214410877d024e 0x3d4103821b106e)) (q (w 0x7440f7897712da 0x100429783f50d96 0xec431e86d30d36 0xef4369869b0802) (w 0x30c1888d690c7a 0x1a643f241ef9196 0x2142144c63d0da6 0x22ec1098ce31156))))) (q (q (q (q (w 0x22dc31e83fd0512 0x7bc4568469118e 0x30e06183111ad2 0x30a0f7c0f51cbd) (w 0xd641888e0f0686 0x30e3e4835b0ea2 0x284a0bbc5a302ed 0x5e636d85b102f2)) (q (w 0x21da144c21306d9 0x15dc50243118b62 0x11da1d8c10d06db 0x2a8c1bf43bd889a) (w 0x7221fac297079e 0x5c20e6c1cd09b2 0x169c7014401866e 0x11a625e8668889b))) (q (q (w 0x1366314844f174d 0x16940e188450b21 0x17642bf80068387 0x168e1098b5916ae) (w 0x122c24a84490385 0x112636188668387 0x182e39c8a23062a 0x1a6e0b88aad1a69)) (q (w 0x182e0b8860b02a2 0x182e30586c31085 0x182c3f2c6c3130d 0x2df4594811d044e) (w 0xfec7478b45097e 0x1c35182f303a2 0x1c0c2268ce70ba2 0xf542d38ac5166e)))) (q (q (q (w 0xcdc1a085a30386 0xcde27f831309b2 0x3a3a1fdc6c51679 0x1b142c545a385e6) (w 0x20f219bc3370c17 0x15042ec48778d8a 0x1b1443048ab8bae 0x233636187f49197)) (q (w 0x4fc746840908ed 0x169c6c548d1828e 0x2cc47a7888691ab 0x26c400548d7827e) (w 0x235246cc147180e 0x274246bc8d911ae 0x235c30548d98b3e 0x51c4ff48d7866e))) (q (q (w 0x236c3fe848c91b7 0x51c09f848c8ffb 0xcdc46b860b0ffa 0x307c3618942866f) (w 0x1b1449e83d50b4e 0x248c0b84337866e 0x14ac7758c488ffb 0x1a64351854f06fa)) (q (w 0x1af461241a38346 0xfbc59d8b6086fb 0x212a175c1fd05d6 0x843a1454f8eea) (w 0x1dd6010895c8e87 0x1a6e185869b1cfd 0x32300c0f10c01 0x3d46da48d794de))))))) (q (q (q (q (q (w 0x9e62da827891b7 0x3bfa470c01112e9 0x11542a148e380c2 0x198c49e49178cf2) (w 0x114c4af832d129a 0x2414331890288a7 0x7a45d6491f9216 0x24962b3892381de)) (q (w 0x37b45598e370875 0x28dc2ae8aaa8877 0x198c43249378efa 0x198c4bf494590ba) (w 0x5be0b78170928f 0x5c24b1c1850335 0x247c419498d867a 0x15fc04b81be923f))) (q (q (w 0x5dc0ff80071776 0x6fe75e894c812f 0x26762bf856f000d 0x8bc58c87e11525) (w 0x172674085c8934f 0x34024d4c38d19ed 0x25024e1c5750b12 0x23444f649c99c1e)) (q (w 0xd4e1a9817091a3 0x30a1aac35502e1 0xadc33449cf88ca 0xc0c081832093b7) (w 0x414032840a93bb 0x1acc66d406582c6 0x27ae3858832820b 0x16c406f837504a9)))) (q (q (q (w 0xe4c1c343758d5e 0x1e821c3c3230142 0xe1a1c9ca2b1982 0x3ce24f6c0e901f6) (w 0x154c55549ff8a12 0x282e185835e940b 0x102a135c12f04d5 0x16f437e4a2b800e)) (q (w 0x7962d381e49483 0x2684352853f0641 0x2b840aa453f8dfa 0x1cc44af4a5d9556) (w 0x1e8e10887a28e63 0x231a464c6791191 0x2c5154a6f8e16 0x20da46bc8d71457))) (q (q (w 0x3c402b8a2f945e 0x29f6061890294ef 0xe1a517c061145d 0x77c517831901ca) (w 0xe1e39c891d024e 0x2a4e39c89e51b69 0x77c53b83871601 0x1ce46864387824e)) (q (w 0x2a76365895294ef 0x1c0a555cc411085 0x20362d38701101a 0x1a644018e250445) (w 0x1642556c5a71007 0x122c2e885d7041a 0x289c0a74ab5892a 0x143c09e85369587))))) (q (q (q (q (w 0x201e0f4880695bf 0x2b867178b1b06ed 0x1e8a571cdc11639 0x2d643d887a38afe) (w 0x1b2c45f437b86f6 0x1b2445c4aed9b82 0x2c565768eb695eb 0x1b4a1d2c3a502e1)) (q (w 0x2c666e08aad955a 0x22e2576caed1159 0x211c3694b1b95c6 0x15e42508676908f) (w 0xd3e1a780c308ca 0x3692250ced10a45 0x141c28046779c4e 0x2c5436388c48a03))) (q (q (w 0x1a4c32d8644963b 0x2ca62648455146a 0x249e10782fb124d 0x36b459ec6c3117d) (w 0x2c544628707118e 0x3a625a5c8ad07aa 0x1a8c29445bd8b7a 0x2c745a545298d32)) (q (w 0x17642d58596963b 0x1a646dd4b4b8bae 0x1ec42d085d296c3 0x3d2c5a584ed0b2e) (w 0xf5460f8b3c8b2f 0x22e42d386c7115a 0x22ec58a88c50d8a 0x13f40664b1d963a)))) (q (q (q (w 0x193e211864e9697 0x5c25b5c62919d9 0x33ec57a41138226 0x301431e86b506be) (w 0xd7e58a8dc1117e 0x22b21bdc21106f5 0x22fc0b8833d0d96 0x25bc428433d9b82)) (q (w 0x1ce4686880b06f6 0xcf41c680f51762 0x20b445b8ae31172 0x1c2c45d835f116a) (w 0x66219ecb15115e 0x794406832f037a 0x383c2cb8f191c52 0x141c35986831eb2))) (q (w 0x2ec453b4199916e 0x24bc26b41e581ea 0x214445187b103d2 0x26642a985810afa) (w 0x2c544578aa50b4e 0x25e43578199105a 0x6bf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,138555177050236),(11,11953868503918762827785),(12,51177326569086128772667878758819184646),(13,515044718680813029445344657553),(16,2072663),(17,8117414157133615939717),(21,127008962437301),(23,59243416400319521383055493),(25,6653437518339196800118881595760708),(26,64681257979041852273532953),(29,9150553451591300604024),(34,126457260597391),(37,15504023687),(49,178283314408939000453610389508),(50,522459059404181833535510954129),(57,950370032562618505),(64,900812294652559497),(65,1026937826452086931),(74,56825896815999337094086789),(75,5071159537406802331595579984085125),(78,1013428127551529120),(80,1491011),(89,4178646852091206847815849136537744),(91,13134545706772720951337),(97,16711688264),(105,15089819494550180372486),(106,73752813911220226362613907),(109,8523427206779434082451),(110,118211594543254),(111,9335151503865624060082),(112,968373436358566035),(117,8052809885368284702762095335383058),(121,138554371768461),(123,250091696365714678103039680517),(127,6678405983748827086872),(130,1121517267924459716),(137,117108525670452),(141,954862087519248519),(143,14647012049144898576388),(145,3209972179399069605907),(150,12618036868861837647879),(182,16711983317),(183,8412152194057900466201),(184,1474612),(187,9224385467181551575197),(188,66499000721093323551645828),(190,123709957972128),(192,139104664338552),(193,4503234731599910820776388678795406),(194,995397782834733202),(196,9335174023512558469308),(199,837758051981418645),(200,16980386011),(201,1031442526463713481),(203,84625951183758698876117000),(204,75263934274210124486311976),(209,2799066147986894791331911815439690567355891852),(217,1040449724912705683),(218,1031448024021835924),(220,123709823836365),(221,139102583947348),(223,136903560691796),(225,9298172441277165543580),(229,999917328065290393),(230,7637807818416556556438),(237,309501634506863773921598185480),(241,711654512695975969),(242,25692367184212596241932305),(247,37782510914142568894898198),(273,9039940546092196282568),(274,548888),(276,1387177408263987241),(277,1013427027905249413),(280,32644834507252272698957829),(281,11363649248705133256724),(282,810733705035423879),(289,5829873724570430832665),(291,1135030266232471759),(294,2150098843603716459575852614696964),(295,2150190453584585897409895756611588),(296,99139185689483229163495449),(298,16980361406),(299,402911604467305548626650698080924291088388),(304,1040455772629557383),(309,963857185367072791),(310,10921215611965601529864),(311,89464348029142593159110694),(315,16980123837),(316,8080529676185585819798),(321,4706086068968265568331064403099785),(324,1013431976244813981),(327,250091696365773224897927086088),(328,40546078788255499425032903639398801540),(329,99135754491495030840434713),(330,9003074083391570214949),(331,12483674284),(333,1878058225996537901),(335,15637946545),(337,881501563393400291938766487556),(342,130857454665901),(346,12483698833),(348,1044961021591396497),(351,732891939054826197901163962393),(352,31133566403654605366173704),(353,1062976521022120100),(354,9261337509272361509036),(355,1031448024424554697),(360,927846537203146886),(362,131402243891334),(366,14610298719827592028177),(367,959367336615452819),(368,1130507972356915350),(370,89464311009554755215458329),(373,8117436684477735870612),(374,7674750867053080682641),(390,227799103071321209012989624332),(392,14698602646),(393,139103321989303),(394,11363757328497979400217),(396,250085952787394322802864758806),(402,257506036793998641153001570312),(403,16443621598),(404,1013430875927879839),(405,7181353014),(406,1139528367697231896),(411,1013416031312355400),(414,9187433404197537554472),(421,12953395252),(422,12953264180),(423,9335174021313602265256),(425,16711491636),(426,16711360564),(431,76473745582602127590752296),(433,1040457422366949576),(436,89464237222577361335427080),(437,7674624745370176069774),(438,1013427027905683604),(439,139103724904655),(440,711647910324084761),(442,9335174021863760912571),(443,16912449623),(444,1008923972664475713),(446,8449599695888791928980),(451,20771337619650504671431755893536186393),(456,11363433064927097757716),(457,2109620691987555080316468865605649),(459,106115557081140),(461,76473782561670215486791873),(462,103915996954781),(464,126458870571104),(465,1135012671898681500),(466,106115556941876),(467,139101174472756),(469,139102986444973),(472,8301994212603360354457),(475,1071984268623208631),(476,614086269680406192556596240504),(478,8560226112736668975239),(480,8523409190181364228249),(481,14610298723676822274079),(482,13892944031),(484,1035923583082487951),(485,1040453574143320232),(486,9224241334949502181530),(487,12953575596),(488,4219219100147671792618166002262152),(495,120410818732189),(496,8523220018653901873302),(499,125907840344240),(502,127007553233065),(503,12953534641),(505,1139534415078547637),(506,7121289987050045800602),(509,15436791929),(512,12953509940),(513,8701401335782853755795872046882841),(514,1139548709803647145),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(524,14698397855),(525,13134536690777708732457),(530,9002970490153102155909),(536,1044961022799421613),(537,1026932878649892996),(538,1026937276696404100),(539,125359158239381),(541,245448422574926069058695310666755232196014489836134421),(546,8523251546600273862791),(547,67103315912816914783772817),(548,126454307168284),(550,123709488029868),(553,5132014195067140420346216924758069),(556,73752555629771149290963079),(557,8560329705974398378119),(558,71335183677961896652873934),(559,1035941177416278150),(560,4665511345333547742351526814957702),(561,1035945575865442438),(563,69218862422775455957721223),(564,1135037413527888044),(567,127008962519223),(570,1098995421161300116),(572,1139540462862344353),(573,999917329071644804),(579,9003029036947050184876),(580,15053020595190753755202),(582,112709740839044),(584,127007351972033),(585,113809252466820),(587,1135034664748851407),(588,120406322233476),(589,864777999537676313),(591,229253879308365),(592,73752924596189917716562126),(593,76473561142190688398115016),(595,127007486189734),(596,59152755433118627762520994345885483044),(598,1207024624592855044),(608,584371778990724007074964283556),(610,31434469571377318393446417),(611,62871706577752443885592718),(614,14430118095),(616,1099005318041018569),(619,131406069620886),(620,1040449725382860933),(627,4706088549684563984937588671193284),(628,990909030037299348),(633,75868581696523863821312205),(635,61964864567030738534408327),(640,1013428127954231497),(648,15101190304),(649,1139547059529613432),(656,3837377668280903606292),(658,120960574849172),(660,138003005079700),(662,139102516584605),(671,4949497273177827730751542175113364),(673,130856313807046),(675,117111143178387),(676,73752998423698609201070285),(677,1004404982089474194),(678,69823804974946434722029711),(679,138550612819992),(680,6383325638612743233671),(682,89464347903048400192700433),(684,9335065928875164377248),(690,9335065928875231150166),(692,123708951240879),(709,14362288214),(721,1044947826982265005),(729,66800826302577616448790670),(734,7637807818416556523665),(735,864796144030818462),(737,16980418748),(740,215421214094072904975223300116),(742,117660697174102),(750,15436906723),(753,13134568225872583925796),(755,623995532539951397781544075412),(756,4827787959669286061660499127902276),(757,136354877866071),(760,1062977070777794724),(763,1121521664493649974),(765,19647073881740212246355976),(766,127557309030589),(767,70126110248358183530209478),(768,2150158270771006118239077379776518),(769,1098996520874180756),(772,1117015861279785025),(773,1753209),(779,99136381775375726545518600),(780,3394583744670089814024),(784,76473007699315737151062197),(786,9335169517714511872120),(787,25692072022792769380810781),(790,9150634525732254580777),(791,1121501864626929704),(792,3726625148993387438100),(796,16711983305),(801,1121523865665069215),(803,67102135271650004401569934),(804,12544348975607361216585),(805,2150098845719447346883892655210500),(806,137454054465695),(807,574473397349116154739277758617),(810,1639378441399271468),(817,3726625148993387438105),(820,1135037413527748780),(821,126456722620471),(827,5071171919829805125562502044762245),(830,6641530511650326749316),(836,999919528229216409),(837,89466598545441380863647761),(840,1071984268623061157),(845,524933726977814206513796030486),(847,139104060145843),(872,1013432526067826774),(876,9003056068993060839629),(879,1013428127551463569),(888,1387177410411536413),(890,139104060407996),(891,130857454641328),(903,139102113996983),(904,1751936540138848260),(905,30527332484806378459922440),(906,1751958533056086060),(907,1787965337157812228),(908,9187541525778134745284),(909,1823994134176776196),(910,1842008532686258180),(911,10330415388002196004872),(912,229254349103124),(913,169880721203220),(914,3547445),(915,16712007909),(916,1008926177124515936),(919,16644882519),(920,68916667879307815548166169),(921,3481873),(922,3514641),(925,1013430326977274009),(927,3514649),(928,3547417),(929,139102583791737),(930,3416349),(931,2793757),(932,3514653),(933,3547421),(934,3383583),(935,136901412716568),(936,136902150914072),(937,14899863742),(938,1135044003617046582),(940,127008694149313),(941,1031448023216472260),(942,262474118076966323544475885574),(944,3449129),(945,3481897),(947,1013428127752880263),(948,37480722203628425615786028),(949,127008962420909),(950,1783483730447679532),(951,1819512527466643500),(952,32038895664264827462058000),(953,18740379517029239962648584),(954,139103255052384),(955,2531609),(956,160950945671151468505186172948),(959,137453383458975),(960,1121522216464916676),(961,574473699765083542278175776928),(962,1117015317564457080),(963,123709823377553),(964,954875284611965093),(968,3547457),(969,127008492732591),(970,62870636653085369849487496),(972,9297978721614351212598),(973,1026940575633997924),(975,2109551357672841624852033526038545),(977,123708816728209),(978,3481929),(979,1099008066954502308),(981,1265562078530674713),(982,127008962699471),(983,824256599887757462),(984,981897982156013608),(985,1026900988382969956),(986,900800198816596040),(987,1040449725516685447),(988,954843394345042004),(989,16913186940),(990,1607818055877165076),(991,138550679928919),(992,563009332753899549),(994,267426484283608800525944266793),(996,16711688244),(997,127008694001823),(999,864771401797632064),(1001,1031445275242373253),(1002,37782510914143669815861273),(1003,3514721),(1004,1134987379439861884),(1006,3416421),(1007,3121509),(1008,3481957),(1010,138553901154425),(1011,1139538264174731440),(1014,1139534964633034933),(1015,1030041071399455274237604077588),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,123709488251078),(1020,684627416702812184),(1021,1008886589873487968),(1022,1139548157161881652),(1023,7416311777694326096007),(1024,4611924725152235003912),(1025,1103508367442895048),(1027,702640711069343769),(1028,7342659925882862485639),(1033,69521425950599287018160262),(1034,657604719426961424),(1045,136904230830135),(1047,8191336271656999526550),(1048,136902620020791),(1050,1121517267924459668),(1051,1387164214124421140),(1058,122060220833990),(1059,1121523865464004758),(1063,123709957546129),(1065,7121222419309793493125),(1068,1031445275377049801),(1069,139103322153108),(1076,123709487784083),(1080,869299194304897169),(1083,117657945710616),(1084,711649014467035166),(1091,981902929958609095),(1092,1126026914865594527),(1094,138550679928953),(1095,1139534415213011092),(1096,139101979811997),(1097,106115489849489),(1098,118211795869846),(1099,1040455222470844551),(1100,544758000333995134207485255828),(1101,1031445275242807497),(1102,139102516814029),(1103,139103590383803),(1104,8301958157414907936913),(1106,1035946125218201747),(1107,1607840598013321236),(1108,1139536613296578748),(1109,123709756670112),(1113,107598382910851808959569961),(1120,574474001627545014367587459225),(1121,71939609680768615469858967),(1124,139103724822735),(1125,117658214146076),(1126,1035908187637710969),(1127,1387164214594281513),(1128,574474001627545014367587590276),(1129,8449599695888791535749),(1130,1013428123457339524),(1131,604183051523804589621272600754),(1132,1013430877136019657),(1133,12544348973407935045657),(1134,10330559516384881221654),(1135,1589817402068475933),(1136,138555176222816),(1137,22065294523409887335260185),(1139,1139536614101950612),(1140,1134992872366907445),(1147,7932955736241568268441),(1148,14647097636781151133702),(1151,123709487784081),(1152,1031441426616492168),(1159,69521167673658756234920070),(1160,139103321907359),(1163,15503909071),(1164,1031448024021803144),(1166,1878056573977665577),(1167,564564738362135384879714967593),(1168,1117012568181407864),(1169,27808430103909512377475080),(1170,37782068115730203068801032),(1171,7674768878700193783944),(1172,1031448023216103557),(1173,16980385999),(1174,1040453572598693928),(1176,1071984270032773325),(1178,1116972980930379896),(1179,11400650843037771669577),(1180,123710025072775),(1186,564561109960881122918252380185),(1187,623990693146725068796143673369),(1194,107606942294677603507314729),(1195,569520426900938313425690534038),(1201,4482878044082744748514611005898892),(1202,53803323994527478711566364),(1207,68725181423645),(1208,139104127606967),(1212,139103322202327),(1213,569517405582612531626422485140),(1217,8302030241949530955840),(1221,163283651436564),(1222,16711606324),(1223,139103120580789),(1225,28412966809682178847457288),(1226,3579060201952221798408),(1227,1387155418501259289),(1228,139104597295324),(1229,3383639),(1230,1013431426018943109),(1231,113260906135695),(1232,15973728467),(1233,139102986608813),(1234,544759509646406076895413289100),(1235,309515538334565630801816657949),(1236,37781330178395118065860628),(1237,66498779238544706290983045),(1238,118211594150041),(1239,56826191963905616159858828),(1240,1013428127551529110),(1241,959382182841196677),(1242,1387177408263856153),(1243,126456656355462),(1244,84120693112872),(1245,139104932954332),(1246,118210453299357),(1247,1067469668241670228),(1248,134702322122872),(1249,9335047913376740253780),(1250,1121518367771648213),(1251,139104597278908),(1252,1121521665835827272),(1253,9150310206077084893214),(1254,27807507699133690547486740),(1255,16711753921),(1256,123709958095049),(1257,1139532766280851615),(1258,139102986444981),(1259,16980582632),(1260,16712007893),(1261,1135037413527748797),(1262,9002970478057132163219),(1263,16779108542),(1264,139100905988253),(1265,70126147096801536703266948),(1266,3416405),(1267,1139538264443338948),(1268,73753182891143743537709225),(1269,864774699728248856),(1270,2535563669436711720926666868187157),(1271,65974992961560),(1272,9335115471769801638038),(1273,900803498021822473),(1274,16711852201),(1275,9003024534998502449353),(1276,139104597409980),(1277,8449622213886123122823),(1278,118210990170247),(1279,1098998719897116820),(1280,954869236693827668),(1281,1878060425221546052),(1282,1531345376119529545),(1283,123709823721632),(1284,68009641365164960433545370),(1285,864791195288797237),(1286,139103590645948),(1287,139104663568468),(1288,129757875667113),(1289,968384434159108228),(1290,1139548159443738805),(1291,7932964725840985636894),(1292,120410953269398),(1293,1031441426146336915),(1294,1121512868400496694),(1295,7563957791726800871560),(1296,105015844151461),(1297,3416373),(1298,139101979771037),(1299,154485410668564),(1300,1535774206540029981),(1301,981900731069595794),(1302,1607840598483181641),(1303,30528070408617470172774420),(1304,14362787961),(1305,12819292332),(1306,8781695134059420057773),(1307,3514709),(1308,9297843613625530097688),(1309,139103120883925),(1310,7895931627206777421888),(1311,1013428126947205273),(1312,137454927077535),(1313,1139534415682732237),(1314,27808430090378922017587208),(1315,139103322153148),(1316,123709018071193),(1317,6715317451105015078933),(1318,9298230997419579539653),(1319,1013424278723928224),(1320,16443490494),(1321,703187724824897537175839735820),(1322,1040455223410835663),(1323,9003029042996780089491),(1324,959379434061930644),(1325,1044945627622547465),(1326,250091696365773224897927102472),(1327,1121512861085368344),(1328,1067474072261730452),(1329,136892821962776),(1330,1121512865716142134),(1331,1121512861085384728),(1332,1337602078234935316),(1333,40546078726349731936860903593536077972),(1334,8560320698775009566884),(1335,1134999471584190504),(1336,1044947826982289544),(1337,711652310518341665),(1338,16980492510),(1340,8301967182756440096913),(1341,139100905971886),(1342,136902620020800),(1343,1139531116677685405),(1344,62871706505693199774892168),(1345,139100905914525),(1346,815247201609703581),(1347,2150158270771006118234128973406212),(1348,229254349103172),(1349,869299194304913553),(1350,9224471039422762541239),(1351,1013430876867109009),(1352,1589824000480419869),(1353,1265580221278101524),(1354,15503966377),(1355,1337586683192967176),(1356,8412616123095850721344),(1357,864791192402665526),(1358,126458064961591),(1359,8301823051074750234764),(1360,1071984268556165296),(1361,16845750444),(1362,139104194666711),(1363,89464347903039054343880729),(1364,9224412494277075681458),(1365,126456052252696),(1366,9187523510279845109960),(1367,3726656680787848798228),(1368,8560316177031829520541),(1369,99135643779503741924089881),(1370,76170628670470486773850265),(1371,84628386289094863456772113),(1372,9003029041897000100018),(1373,139103590424753),(1374,8412616117598292582454),(1375,136353804124215),(1376,7084410015749225414812),(1377,18135842793220184280825864),(1378,123709756547255),(1379,1044949476249731207),(1380,1261083214357930004),(1381,968391031363379333),(1382,6715317487940734992405),(1383,2924873),(1384,1139538264443338916),(1385,1071986469257322701),(1386,57728237199601030846922760),(1387,257515709381282286892631638024),(1388,71333560125763489279221905),(1389,9335097462319832858797),(1390,864776896871931929),(1391,122060220391571),(1392,1531271707766267924),(1394,1044947826981871749),(1395,134706147893431),(1396,56829324605287432133439569433671221335),(1397,4612068841989846802454),(1398,136901412847656),(1399,154487558414356),(1400,16980582629),(1401,229261395591253),(1403,127558852550839),(1404,16980492478),(1405,1121513960731312182),(1406,819741999438700567),(1407,9150598491986426708088),(1408,10330505466592283009046),(1409,89464237222577360865640456),(1410,84930433299070833855250452),(1411,257515709381291294091886379016),(1412,7379409246058533036055),(1413,7674624745369370738828),(1414,93091014645392451370721300),(1415,1135017063770292289),(1416,9003002017000365522965),(1417,89464237222577360865640473),(1418,136902151045160),(1419,8523260544995784310824),(1420,1121523865665331400),(1421,136903560331304),(1422,12953387048),(1423,123159664394295),(1424,122060220833942),(1425,1013428127954034847),(1426,7674633752569565028488),(1427,8301940165559205372040),(1428,41210895622624905686661880343103381672),(1429,963857191877664901),(1430,139103724560565),(1431,123709756727494),(1432,118210789040275),(1433,1531279404348022804),(1434,9150553435095270719608),(1435,1126023616330735799),(1436,900799093062967305),(1437,106115557081245),(1438,126455112474664),(1439,16644751542),(1440,32644834507266018540814344),(1441,1044958822098567304),(1442,1013431976244912329),(1443,1391662868097171476),(1444,1013427027905683616),(1445,7563957791725995524232),(1446,8486502193434623328456),(1447,1607802660835196936),(1448,71334740861516989099909265),(1449,123709957988512),(1450,1013428127416975519),(1451,123709488226464),(1452,1013430327111319709),(1453,1121524414547656776),(1454,1071983720075149383),(1455,9335052405979573805214),(1456,1130524467044843668),(1457,819750800968704151),(1458,105014636109975),(1459,16980418780),(1460,959382182505652377),(1461,127008694149296),(1462,1071983718196297894),(1463,16779108574),(1465,8486204891529061244949),(1466,123709488152726),(1467,136904834859108),(1468,1139547057448984696),(1469,5030552625516973389041000359534712),(1470,123709488251030),(1471,1139534415682314385),(1472,8301827554674377588872),(1473,1040449725382860936),(1474,9335052405979909374110),(1475,8523413684433733386406),(1476,1013428127618572441),(1477,139101174472878),(1478,10330361345906179227665),(1479,1040457423105220809),(1481,9261364533069014925476),(1482,122057469034655),(1483,9298185943824139460677),(1484,123709823770784),(1485,123709958095055),(1486,15101296847),(1487,1013428127752831126),(1488,9298185943824139755625),(1489,9335034403677772824780),(1490,1139540462392541341),(1492,102762421323924269040902169),(1493,1265562078530797588),(1494,27808430103891370167140360),(1495,3579051193653321211912),(1496,1878047777884643353),(1499,138003139313814),(1500,8191322758108935544991),(1501,1013431975707672733),(1502,1116998822607650870),(1503,1531277205727518788),(1504,139102650876063),(1505,10330559504839942021139),(1507,9335169512215812751480),(1509,515042602433362833698198765704),(1510,139102650900639),(1511,8560271145434071761029),(1513,138551350992993),(1514,7674777890300112208007),(1515,9003002017000365400221),(1516,137453853139095),(1517,1117012568382709880),(1518,118211594543305),(1519,1139528917520589001),(1520,27808430103891370167156756),(1521,9150589481488032718968),(1522,981897982156210240),(1523,626467786025566774630070681732),(1524,62871559003799854209179781),(1525,7932789082711437377590),(1526,10330568530181138620424),(1528,73752887671172173986431108),(1529,9150553421901131186296),(1531,139104597016749),(1533,109963377434696),(1534,139103120580767),(1535,869298093987979421),(1536,923348437818286213),(1538,16712106185),(1539,123709756727431),(1540,999917328266616967),(1541,1040453574142902404),(1542,1004420927289032734),(1543,8560320698774204096645),(1544,1135029716073283614),(1545,66498484090639526938181777),(1546,139102650818719),(1547,127558852673712),(1548,544759510679549850211432243333),(1550,139104597156028),(1551,15503966398),(1553,127008761372873),(1554,9003002018100078477460),(1555,16778797231),(1556,99135754491495030974652441),(1557,13134568226422340100169),(1558,990910129817165981),(1559,9039904516195933970589),(1560,10330505466592283009044),(1561,99135754568056224505602065),(1562,10367538570177045381128),(1563,139104663568484),(1564,5608368697541545656344),(1565,137454457438398),(1566,1265580220472336404),(1567,1040449725718405270),(1570,127558852591782),(1573,1878058225996693540),(1575,16980287693),(1576,9335169481973605072968),(1577,7932955736241568268447),(1578,127008023134415),(1579,68009641239055924328562821),(1580,16980304079),(1581,16980025517),(1582,1139544860976062652),(1583,1008859096713429016),(1584,127558852821158),(1586,126458199195703),(1587,1071984269562871977),(1589,1116998269093740641),(1593,14899749036),(1594,2109568691251464597811078703030280),(1595,1062963875161890992),(1596,8781690632659889864870),(1597,124809469681862),(1598,999917329072046230),(1600,9335169515514481582200),(1601,136354877866039),(1602,1135023660840157249),(1603,1013432525396312088),(1604,139102650802335),(1605,67103316034419602213765266),(1606,7674633752569565028492),(1607,123709958095053),(1608,16778649759),(1609,1067478469435760772),(1610,604183655986723406334272274580),(1611,15975740591099454292000),(1612,14899576991),(1613,12819341489),(1614,1062977070912110768),(1615,14698602694),(1616,127008761258182),(1617,96716463925156081215733777),(1618,1076486768202145926),(1620,122608969900183),(1621,981886983952621719),(1622,1013423729102028959),(1623,1035950524204638342),(1624,1121513419298078868),(1625,76473782561643824523026564),(1626,8043708269824144621700),(1627,824256599485046934),(1628,139105000005852),(1629,139104932700348),(1630,15503728817),(1631,9224421497627167219846),(1632,1878056576125411401),(1633,118211594215559),(1634,1013428127752511641),(1635,3800484180133484503060),(1636,999917328870596761),(1637,139102986404013),(1638,69521167673658758919274630),(1639,122060220588179),(1640,515045321926098099812703469702),(1641,125907840344228),(1642,118211795796118),(1643,139102516682909),(1644,76473265998790206305050800),(1646,1139538264443191472),(1647,1035925232349929606),(1648,1139540463198052540),(1649,1062977070509400240),(1650,12544240884268099248148),(1651,123709957939360),(1652,127008761307337),(1653,10330424401798923231249),(1655,123709018071185),(1656,3579051193653321211926),(1657,1013430876330533017),(1659,2213847997219260776468),(1660,1013431976647172249),(1661,1121523865665331383),(1662,1098999269653364869),(1663,1121517267790217349),(1664,981901280825409620),(1666,815248850004713617),(1668,3578961113414436593686),(1669,12544222866020157857817),(1670,10330505479785952739345),(1671,999917328669024391),(1673,8486484173537817460935),(1674,14899724463),(1675,8449599694788474871961),(1676,7121298993149788815517),(1677,72241878047169870420320452),(1678,990909029500035205),(1679,123709823836368),(1680,1013431976714281105),(1681,11363757346092111798297),(1682,126458870366295),(1683,118211795476633),(1684,9297969744653746610197),(1685,76472970819349935096955080),(1686,15101190334),(1688,1139544857821683869),(1691,139105000005820),(1692,1387155418836803613),(1693,75264081897717705106325636),(1694,1139540462862344349),(1695,15503991003),(1696,1035941177416278183),(1697,1139548158973976733),(1698,1031441426750709908),(1699,8560329705424642711685),(1700,13893091487),(1701,9335178535360133603501),(1702,1116998820728602711),(1703,1026937276696404117),(1704,1026944424730042468),(1705,954848886466486293),(1707,1013430876196315289),(1708,123709353615517),(1709,139104932823228),(1710,981897982155882520),(1711,16979976351),(1713,139104932765897),(1714,1139541011276013700),(1715,10330505479785952755729),(1716,16980582601),(1717,8191322758109539254407),(1718,1139528917520195737),(1720,1044948926493917320),(1721,702645111263600673),(1722,8560329692229227577479),(1723,138003609215111),(1724,136354475016279),(1725,123709488177312),(1726,1098999269652930707),(1727,1071986467646464175),(1728,9150296695277598482455),(1729,1013430877135978650),(1730,1139534415212847257),(1732,999917329071923353),(1733,999917324575228036),(1734,67103316016415098771914884),(1735,31133418915280303409061913),(1736,1139536064413335652),(1737,7895909108658213396501),(1738,8707908163811694452869),(1740,16712106153),(1741,864795044384989340),(1742,10330469437794794242065),(1743,127008962699465),(1744,1126030763625996460),(1745,990909029500002437),(1747,15504023718),(1748,1031442526463664276),(1750,16980435134),(1752,123708548309145),(1753,8781663611061588770958),(1756,1139538813930610871),(1758,10330316306611035054088),(1760,2040039),(1761,8117504253867792375965),(1762,84627943648308485461057558),(1763,8486502191235465855176),(1764,569519521387309359252769267859),(1765,127007083511974),(1766,136353804714048),(1767,123709823656081),(1768,31435797822528365793714184),(1769,954875284611965077),(1770,15504023750),(1771,1337624618693206057),(1772,1139544861647274177),(1773,1013430875927584921),(1774,9334903781686459678748),(1775,1013428127148810399),(1776,1139536613296603300),(1777,1387177408666705956),(1778,1139534415213011140),(1779,1139534415213011077),(1780,139103120662711),(1781,137453853221047),(1783,1139536612960993444),(1784,1099008066954502340),(1785,9150611947249232846885),(1786,981897982156128310),(1787,1013431976714297489),(1788,1135026966690889852),(1790,1035947774888738918),(1793,14899667116),(1794,126456051720246),(1795,14899601567),(1796,864774699728445464),(1797,126454038454296),(1798,6715299436706505596949),(1799,16711852233),(1800,12819202207),(1801,8264952076524132671509),(1803,810733705034899477),(1805,5608458752490387791896),(1806,1121506268646277172),(1807,10330568523584068886553),(1809,105015642783903),(1811,1126026365042745478),(1812,123709488251015),(1813,896314743211597958),(1814,557140423225784329681402740870),(1815,16979255381),(1816,981897982156275784),(1817,65894058146376852752597022),(1818,1071980419862626473),(1820,124809201172684),(1821,869299194305134752),(1822,9150409306713055330424),(1823,9150287705672744869909),(1825,9335178535359059845303),(1826,1044962122311000230),(1827,9150598491985956544632),(1828,16980238526),(1829,9150598490336890331256),(1830,9150598493086474805368),(1831,9150233644879191466009),(1832,136351656640599),(1835,5030423864941480082096185101459478),(1836,105565330923584),(1837,1117015316825890936),(1840,1013431426018943123),(1841,123709823361169),(1842,84628017435291377369079833),(1843,1121501870600020032),(1844,30528070408617470642561044),(1845,1117016417612955768),(1846,8265145769249046364316),(1847,4564094347066658453600804680122502),(1848,6715326495144419672197),(1852,70126184003803232857030790),(1853,9150233644881338966041),(1854,74961702832839809687953528),(1857,8707894644217054830756),(1858,9150598490336890814584),(1859,1135043453593067585),(1860,1044962122311327951),(1861,1265558228562255897),(1863,1044947826982125741),(1864,1044962121103048879),(1865,8560320698775479427205),(1867,122060220711091),(1869,15436529751),(1870,26296350424615404213313556),(1871,1878056573507805204),(1872,1008889887803842584),(1873,5679688767732671858479633814249497),(1874,1139537164662710374),(1875,128108607766600),(1876,7084207323526202335329),(1877,123709823836367),(1878,2213847996669773422614),(1879,136903425572948),(1881,10330613552982870097937),(1885,1013430326977101983),(1887,1040457422299799716),(1888,8264843959344669401113),(1889,9261305960982004490390),(1890,9335169515514951745656),(1892,1026935627428962436),(1893,8560302670631463428232),(1894,74961259836229473207877752),(1896,1031444175731146949),(1897,139101979730077),(1898,18135842811238431282331656),(1899,138553901154359),(1900,62870046294216368882516103),(1901,1878104955240751145),(1903,139103322153120),(1906,139102919499972),(1907,126456723087424),(1910,1116992774421545013),(1911,1116998820728602678),(1912,18135842811238431550808072),(1914,9150485859658302169097),(1915,9335151503865019850935),(1916,819735405523927127),(1917,1139541561568633005),(1919,2398315440155648008200),(1920,7084369465202650300469),(1921,123157517115488),(1923,99135754595081671299113028),(1924,13893116063),(1925,26296350433634148407255060),(1926,8486511133003174191143),(1927,30527775260712291088408584),(1929,69521425950593788385869958),(1930,1035942826683719814),(1932,123709488275606),(1937,1013430327111753888),(1938,968374537145335967),(1942,990909030104334517),(1943,84628386424209449347653654),(1944,9187491975735597891741),(1947,136347764326487),(1950,26297272793355832021737497),(1951,257506036793989633953746829320),(1952,574473397090807682966138028164),(1953,309514328670786163637647212552),(1954,120410952949910),(1955,1121514519011033236),(1956,995412629462950021),(1957,123709353992352),(1958,6936696433976968110220),(1959,123709756727446),(1960,130856783372439),(1961,1135030266232430748),(1964,2040037),(1969,123709823328401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14541af833d118d 0xd2457641998332 0x290a0cccb1b0332 0x19b459e433d89f2) (w 0xd7e0cc88c5154a 0x1c241bdcb1d115d 0x841af88b88b2f 0x6644628597118e)) (q (w 0x22ec386837a8333 0x35fc37f435f8332 0x3bec560437b8cea 0x33922cbc6d50dfe) (w 0x18cc341c8bd1452 0x154c6b488b50bfa 0xdec53d817101f2 0x22dc65d86d50962))) (q (q (w 0x26ec2c48851189e 0x231458a88af0cba 0x5ac3b4480b86be 0x1f84119818b1856) (w 0x1f1c3e187250e96 0x184407c81f119ca 0x171c2708af1117a 0x9545e0859310de)) (q (w 0x29ec0b888df1016 0x12c442881f106f6 0x26ec1c085530b12 0x313c32e8cbb116e) (w 0x370445f88b1093a 0x35a445a86d50dc2 0x66445d8b15115e 0x8445c835f118a)))) (q (q (q (w 0x154c34188b48467 0x31646e388b701f2 0x15d44288dc11ad2 0x2c5445785b11332) (w 0x231435780211172 0x29ec0b88f5906be 0x16c453a825505a6 0x8445c8c590f62)) (q (w 0xa5a341c35f118a 0x6245fb85dd06ea 0x29d46e382d30d06 0x37043d885b104aa) (w 0x23146b48c590d5e 0x8cc01088b906be 0x231458a88af14de 0x6660cc88bb06be))) (q (q (w 0x2d32119c5bb1931 0x5c2169c4950b62 0x1a645c943038606 0xdd635e854886bf) (w 0x1062115c10b0455 0xebc0b8454987ca 0x8f611e8170875f 0x5c2184c30b0611)) (q (w 0xc840b8410d821a 0x1a0e4d781708643 0x5c208bc30b022d 0x40c0b8410f821e) (w 0x42608481708207 0x5c218ec31d02e1 0xc7c0b84115822a 0x1ad635a8170863f))))) (q (q (q (q (w 0x5c235dc6bb02e1 0x1afc0b846c18d82 0xd461a881708d7f 0x5c219cc33902e1) (w 0xbfc0b8433b8676 0xc06180817085ff 0x5c21cfc39f02e1 0x8fc0b8423b8476)) (q (w 0xd9e1858366847f 0x9121b0c30b06c1 0xc2c12442458616 0xe8e18583a28493) (w 0x5c218dc31b02e1 0x27040b843b38766 0xe761ce81708ed3 0x5c23d8cb6902e1))) (q (q (w 0x2ef40b8480b94f6 0x3860708170901b 0x5c2416c98f02e1 0x32240b8485198b6) (w 0x20e041817090df 0x5c2451c9b302e1 0x29ac0b848ad93aa 0x22c66168170915f)) (q (w 0x5c245acd1702e1 0xc2c4f148b7942a 0x22ee56581709173 0x5c245ecd0502e1) (w 0xc2c08d452d8a5a 0x22fe1858d9a8237 0x5c2462c30b1c25 0x274c0b848c796be)))) (q (q (q (w 0x24be1858e1691bf 0x5c207fc0ff02e1 0x2de40b8498f950a 0x18863108170935f) (w 0x5c24d9c30b17cd 0xfcc0b849c1981e 0x274e596817087e7 0x34ea4eac30b1581)) (q (w 0xc2c33e49e38616 0x285679681708cfb 0xa422a3c54702e1 0x1fb40b842918616) (w 0xae01581708fdb 0x5c2535c30b1a51 0xc2c22c44318862 0x8d6185823488b3))) (q (q (w 0xa0a39dc73b02e1 0x153c0b842838616 0x27764ee81708a9f 0x5c2537c30b1e81) (w 0x1dac0b843b18762 0x14fe29f81708ed7 0x193a0b8cbd702e1 0xc2c2cb464f8616)) (q (w 0x165e2c589668617 0xb4253bceaf12b1 0x17438f42d1838a 0x195c35087188e3f) (w 0x2bea53dc6331a6e 0x37044b083eb0d96 0x2b066e08c64950b 0x1bdc71c4acb95f6)))))) (q (q (q (q (q (w 0x1c71946078c0e 0xc043564ae38016 0x39f42ec46ad8dba 0x2bb604e8e4716b2) (w 0x128628386bd0941 0x252200dc01b072d 0xe9c4894af19862 0x1504258892095eb)) (q (w 0x2c5668e8ecc95f7 0x2c6e2d0856f1a41 0x17862f087df0dd5 0x3a1a375c50717b9) (w 0x169c4e847df8042 0x15ac280800c963b 0x1fda596cb1d0aee 0x140400580070812))) (q (q (w 0x2c742b58577165a 0x7fc5dd45018a0e 0x2c7635a8c048fef 0x1c1c4ad8dad1539) (w 0x31cc50085a7129e 0x1b6c2d886fc9403 0x1a946e98320953b 0x34dc4548def096e)) (q (w 0x2cb635f83a7141a 0x33846f38d651bc9 0x38bc1bb4b3d8a02 0xad44ce821c86ef) (w 0x13e434985d10bae 0x183422a8be50cc2 0x1c0c5b2828d0d42 0x34fc54a844d16de)))) (q (q (q (w 0x1f3c0a285a70cda 0x5ba54ac13f028e 0x15ac5f24b4d8056 0x232c4354b5f8aee) (w 0x258e4b181a49197 0x122c24a85911731 0x196431a85ec96cb 0x378c2544b69883e)) (q (w 0x2dc631a8bce8953 0x23ba4d3c413134d 0x37044b086cb0692 0x1e446514b7992ce) (w 0x2a1654289669723 0x17925c9c50b17e1 0x326c34745e58fc2 0x162c5bc468f95f2))) (q (q (w 0x2a162c58a84974f 0x41c6a24907920e 0x286c03989009767 0x2ed6258858e9203) (w 0x28aa327c6350c9d 0x24045dec4b109d6 0x193e3278a1b0a12 0x11f425984c91455)) (q (w 0x108c35e863b13d2 0x286c03985090d4e 0x22d2039c64f1202 0x14244808073177a) (w 0x188c6ba40739436 0x11dc03484088c47 0x1ec4f1463b8902 0x102449a840d08fa))))) (q (q (q (q (w 0x109421187b11436 0x193e31a86bd00e6 0x22d631a86bd0da5 0x114445a872f16f1) (w 0x193c034862308fa 0xfea327c4230c6a 0x1a4311847d08a2 0x1a6211864f0c6a)) (q (w 0x11f42c7807b1365 0x1a42048499081a 0x18d431d84b109fe 0x1ec45d9889b084a) (w 0x108c35e8a1b00e6 0x38e432b845c80d3 0x1a0437e40738b1e 0x109413f8e82884b))) (q (q (w 0x18ee60289728c47 0x351400e862300f9 0x1cc28485410a8a 0x12c427f850309d6) (w 0x1a4211847d08ee 0x38ac55446238c6a 0x193e28485451a8a 0x118c75f84d10b1e)) (q (w 0x14bc010889b9ea6 0x22d62e086230d7a 0x1ca480ca5b02ad 0x18d42118bdf1dca) (w 0xbdc12241938326 0x334c1f385a30052 0x196c6ca45a38c6a 0x15041888c730cfa)))) (q (q (q (w 0x64c5e985a30b1e 0x18d403484231b52 0x22d645a858b0b82 0x226a4d9c5790ee9) (w 0x22d44d986230d7a 0x33a400f8cb49137 0x319a45ac5db1d7e 0x30434a49b389fe)) (q (w 0x26cc03e80c18bae 0x13fc68d8caf00d2 0x15dc45a84230c6a 0x188c44d8919058e) (w 0x741418d44858f 0xb1c141c42300ea 0xb1e31a889b1232 0xf9c153827d0489))) (q (q (w 0x2c842a0858f19a6 0x36a431a82830cfa 0xb1c28080690326 0x36a40688b20854f) (w 0x17c43408a9c9137 0x226c24c80290d03 0xa9c2408bb50a82 0xb1c6d485010326)) (q (w 0x1202153c6350846 0x740148b710d02 0x766d486350846 0x1a400e867d0a6d) (w 0x31aa00ec5071b52 0x1af46d48c050b46 0x14040c985410b1e 0x74602899112e6))))))) (q (q (q (q (q (q (w 0xa9c35e85010326 0x122c2688462803b 0x91413e8e348053 0xa0c7a984d30d22) (w 0x108c73c846308e6 0x64e00e86230c6a 0x112c57f864f00e5 0x188c01486350326)) (q (w 0x8400e82a70d7a 0xa600e82a712ce 0x134c0608c6700f9 0x118c23982831ea6) (w 0x3afc6f08e79195e 0x18d403484230052 0x76707801d0c46 0x1ac5b489190b1d))) (q (q (w 0x35144738a6f0d4e 0x74001823508b2 0x18d403484230d7a 0x142c7498116803b) (w 0x7429185250d4e 0x18d403484230d7a 0x1ac6b8800a803b 0x142445c840b16d2)) (q (w 0x148c3e98d7d0d4e 0x7431a84230d7a 0x102c27584668053 0x108c2858a2b1172) (w 0x13ac1de406b8c6a 0x9fc03e40c18016 0x11f423b8a6d0a06 0x35140808409081a)))) (q (q (q (w 0x15cc060806900d6 0x18d400e80290b0a 0xa0c5b840698846 0x74014857300d2) (w 0x124a00ec6350846 0x1a9c51580c11382 0x44c52c8d4513fe 0x742a386350d7a)) (q (w 0x13fc03940298846 0x124c2058477142a 0x151c31a8409091a 0xa60148423003a) (w 0x1a606084f5158d 0x1ae4e086a71145 0x1ac21180690051 0x17c2014c635003a))) (q (q (w 0x7431a8d45063e 0x109401485090846 0x1ac24c8ac70a8a 0x28542a085470c6a) (w 0xa42848423003a 0x2bf413588ee803b 0x142c2848a2a8053 0x1ae362895c80d3)) (q (w 0x2022039ca330dfd 0x1004489407d8092 0x94c6d389848183 0x844b341018496) (w 0xe540768f0a8327 0x1b2c47d426b83d6 0xba405385b284fb 0x6e10183970036))))) (q (q (q (q (w 0xc8213fc6d51c85 0xc82141c3af047a 0x161460942a7847e 0xba607a8d0c858f) (w 0xe5e046810f0349 0x3d42f6840f0a35 0x2cbc603845e877b 0x17442798d128847)) (q (w 0x108a212c6a30a6a 0x2a0a211cdc1092a 0x13d432e8a2506f6 0x221c33985428897) (w 0x357c698823288b3 0x119e374851e88c7 0x235a239c72d0959 0x17743568ab90afa))) (q (q (w 0x231c3368b851332 0x2a94416886f0d76 0x362a23ec5a71256 0x290c006800b000e) (w 0x25e427f85a718b2 0x142c33b840a89a3 0x22741b689f7046a 0x2e2c0c885691242)) (q (w 0x291c66b88ad1bb2 0x60436a85130af2 0x17320c0c14d139e 0x1d0c0c041919c5e) (w 0x8642ac418189a2 0x28f42b244d19076 0x6442688021107a 0x3572268c3eb0b82)))) (q (q (q (w 0x25e427f8c591486 0x2122275cd850b4e 0x3142279c4d10ea2 0x1344279821906b6) (w 0x60423285c109d6 0x38bc0c88b788303 0x13ae0028e7089a3 0x33da279c0211509)) (q (w 0xc8c01481d10702 0x16945068509840e 0x14ea285c5791732 0x142c5cd451b8cfa) (w 0x1bca285c0e30af2 0x34ac35185070a12 0x122c0c080e30a16 0x14262bc8b990d72))) (q (q (w 0x364a285c1d119ed 0xa41c0850b0042 0x149c35185070de6 0x2e6410982070a12) (w 0x15e467986b90646 0x149c264851a8053 0x379c28382890ba2 0xa4010883d0b4a)) (q (w 0xa62bc86b919e6 0xb021abc3570331 0x27cc7ac88410826 0x370442186df13de) (w 0x20e4196883b1092 0x1b1c014818107d6 0x361426881ba8583 0xe6a0ddc0290582)))))) (q (q (q (q (q (w 0x3bb42768657080a 0x6ec0a683231eb2 0x31646c842c1986e 0x320a160c0290582) (w 0xd640cc432d86de 0x29da1cdc66306df 0x20c41cd84058d96 0xa40c082c1065a)) (q (w 0x37f2014c6c70376 0x144a0ddc9211b82 0x167c49042c19dbe 0x169c1e78254865b) (w 0x13cc01486250756 0x34043318d5c89a3 0x1e6a284c4f91aa2 0xa46808d5d0736))) (q (q (w 0x197423c85d88737 0x664284839b0afa 0x36644bc8f59069e 0x361426886af0186) (w 0x20ea014c02909e6 0xa21a7cd53125e 0xe6e1a680298d8e 0x256223cc34b0331)) (q (w 0x134601487c90d8e 0x60432e8a0d1a55 0x22dc35183a719c2 0x134626880290af2) (w 0x1a8c2d28a550849 0x362c7168bb6884b 0x1d9c003800d0812 0x1bd435184250cba)))) (q (q (q (w 0xe9c0c08323116e 0x10964bc80290736 0x1f242d286c70c49 0x3632279c4250052) (w 0x2c003800d0292 0x1bb463b85348a13 0xc841a583fd1966 0xc0c28786bb074e)) (q (w 0x142c06885368a17 0x2d5c27680290a1e 0x10942be84f30a12 0xc8c0c0839b12f2) (w 0xc841a58cb28a17 0x124c6bb84571d2e 0x1aec1d3850b0232 0x160426885150052))) (q (q (w 0x10942be84f30a12 0xc8c0c0839b12f2 0x195c1a586448233 0x11541fe86950d26) (w 0x464275853b09ae 0x13cc28484ed16ae 0x1f241cd81810646 0x10942be89790052)) (q (w 0x1f242894119979a 0x134428a81190322 0x3bc45340298052 0x18442f287c28233) (w 0x6620c0cce50826 0xf5470441918672 0xe6e3088c2a8697 0x486090812b0e21))))) (q (q (q (q (w 0x24b2095c79911d9 0x1cc21fec9090b4e 0x18cc31e893d1b72 0x23bc1a3819913ae) (w 0x1b3c5bc883d1582 0x3c3c4f08860884b 0x18f449e806112be 0x2de441e863302de)) (q (w 0x356c212895d0d9e 0x114c78788610b0e 0x24f403086cb11de 0x25740b782690c7a) (w 0x20f4319895f084a 0x37044b086cf16f2 0x3c402b8ed4884b 0x109621289d680af))) (q (q (w 0xb960308a9705c9 0x66218dc31b0311 0x2b04477445386a6 0x2b2c2128199068e) (w 0x265c2078b46884b 0x134607a8cf688af 0x154235c03708d5 0x13ce10b8a0689af)) (q (w 0x1aec1d38c5d1159 0xbde17b81988a13 0x217211dc23b0331 0x24d2285c93b0abe) (w 0xe4a28dc133026e 0xdfa1c9c61b0826 0x1e544c7437f8602 0x29d22a0cb25117a)))) (q (q (q (w 0x75440e45438f0a 0x78e0f1888110c6 0x6622a3c7070ff5 0xd740cc45598c7e) (w 0x33426780b486bb 0x85414582f110a6 0x15fc6ab406d80da 0x370409988a485e3)) (q (w 0x133e36587f28267 0xda22b2c6cb11e1 0x1a4a2b4c22f14d2 0x15c400545818cb6) (w 0x32f4550458f8b06 0x187c6ea866d06c6 0x187c37b87288b47 0x12c434945b38f5a))) (q (q (w 0x1a4c25884e88b9b 0x1a845b745e58cc2 0x1ca4311c5b71d12 0x28441f6862b0966) (w 0xfb63368a9d197a 0x1a8429e8b630c19 0x2dbc4d083d707aa 0x19b42db8455183e)) (q (w 0x19161ea8f028967 0x193e6e08973183e 0x19de6e08f0312e5 0x78c1a08ef1107d) (w 0x78e1c083a910c6 0xd041248c19043d 0x17c0f183ff0576 0x12c425a84fd103a)))))))) (q (q (q (q (q (q (q (w 0x66411786610d26 0x230c19a41e392d6 0x10040f1848704be 0x1a8435186a50dba) (w 0x16cc37f86770d32 0x1ca4248893f197a 0x19b454e83ed0966 0x25cc322864f0b76)) (q (w 0x37046bc41e39b82 0x25ca0f1c1e312ba 0x113c63d406b80d6 0x18c40cc43ed9846) (w 0x16ce17982ba8967 0x352a322c3cf07fd 0x19344ae464f8cbe 0x19de0ee81f710fe))) (q (q (w 0x17740348ef7052d 0x1ae46d6865d0cea 0x1a466e089608d03 0x1bb619186cb167e) (w 0x73c14580a304c9 0x28e1f285bb088e 0xf9417f833510ee 0x51443b44479092)) (q (w 0x26344248339088e 0xcec53988051ae6 0x2122223c1d103f2 0x263442446f38e12) (w 0x1bca3b3c6c50e87 0x20fc488854f131a 0x13ec26346f3888e 0x16842d58d5d098f)))) (q (q (q (w 0x99416782cd0e06 0x13ee17f833519be 0x13ec3a1c34b0e85 0x2a0400544fb904e) (w 0x5ec3cacd2d0a0a 0x1544551829706fe 0xf4021825d073a 0xbfc27d8743066a)) (q (w 0x1d9c41e417b904e 0x20140bd814704bb 0x20a40eb8c3903c2 0x744223883f0de6) (w 0x2447a6896286ff 0x31227dc28d075e 0x4fc12e40c58a0a 0x314046825d8ff2))) (q (q (w 0xc8454f839c818b 0x23400f85a714a2 0xbfc062825d1656 0x7e27d8a33107e) (w 0x1b6c55180ab1ab9 0x315c2d38da10157 0x321c6d040c59656 0x1fe406c88a10156)) (q (w 0x13ec00f82d5018a 0x7440bd837f01fe 0x209c2238c39107e 0x20a40f0880503ae) (w 0x222a00fc3390de6 0xcec00f40ab8d8a 0xce405383c8803f 0x25942d783e5039e))))) (q (q (q (q (w 0xbfc1918807109a 0x7c0f481dd03a2 0x16ac2638ae2818b 0xb3416787030b42) (w 0x255c1328cdf07c6 0x1b1433b417b85fe 0x2e7a12ec5a70df2 0xdac26d84d51342)) (q (w 0x2b8c27786c510fe 0x974690856f0afe 0xcd44c68a331116 0x255c1b881d102f6) (w 0x7c0ee82ff018a 0x13bc0528b0a82f7 0x2442b7857f0016 0x6842a58d20814b))) (q (q (w 0xf741d78091014a 0x2417f89571466 0x21fc50c8794814b 0xf4021888b0d8a) (w 0x29419a898d00fa 0xbfc4ab837102f6 0x31400f81dd03a2 0x28c03540a58672)) (q (w 0x220465b898d0672 0xbfc0528863103a 0x7740fb81f303a2 0x35e2051c01f03d2) (w 0x22040a2895d131a 0x1b144c68b7a814b 0x14142a088bd00fe 0x31619c88150fe2)))) (q (q (q (w 0x34b43fb8419000d 0xd449e417b8b5e 0x4ec0bd80c4806b 0x2941f281450282) (w 0x7cc0fb81dd0146 0x3160e8801f029a 0x2ae43f898d0155 0x28cc5478d2d1339)) (q (w 0x51c43c810f09f6 0x3141b880ab027e 0x7dc0ee80a3014a 0x232a052c1d1003e) (w 0x2944268145131a 0x7c0ee81e90146 0x24e2051c7cb003f 0x1bf41d78cab1412))) (q (q (w 0x2db43508a3307ba 0x52c02380490c1a 0x7443368d3f0676 0x1c12052c0a3003e) (w 0x1a6473086790b56 0x20a2055c8af033e 0x34450849b1c36 0x19ec38185a10b56)) (q (w 0xce419780ab073a 0x294068813101b2 0xac0e883eb05fe 0x20a2052c0a3003e) (w 0x209a055c1e903ae 0xcec062c0ab0486 0x1c12052c0a3014a 0x26740c286790dba)))))) (q (q (q (q (q (w 0x34604683970336 0x34606887930739 0x30e407f88050696 0x7740f088490ff2) (w 0x170400f8dc103a2 0x2ac0a3813f0b4e 0x28c0528139018a 0x13ec51980d08157)) (q (w 0x20a443c8371021e 0x4fc0a380c50156 0x28c05281390b4e 0x20fa051c01f03a2) (w 0x296539888103ba 0x1aa055c139028a 0x28c0558dc103ee 0x1c3462f406b803e))) (q (q (w 0x3704191806b1092 0x1ae19d80a3003e 0x1f2c6b98ec1107d 0x2b8a051c01f018a) (w 0x2eec17a8b9f1652 0x169c22683cb1342 0x2ae69f866d1b82 0x222c05586c510fd)) (q (w 0xce46e081dd06e2 0x74400f806b0f96 0x20f42d38c1e8157 0x212461c834b0d8a) (w 0x7c6e085c10156 0x2222055c0a3030e 0x1b14190883d0d32 0x24434187f9047a)))) (q (q (q (w 0x20fc07f81f9100a 0x7440c38dc11092 0x3161ce80a5131e 0x1b1461d85bb0069) (w 0xbc4a7869900e2 0x8f416384b70642 0x1a0c3fd810f072e 0x25ac2de80910e52)) (q (w 0x7cc0fb881d12e6 0x9e44c7839d018a 0x2941f2844507c2 0x74417f80a30156) (w 0xce40cc802b1b82 0x7e19d801f00d6 0xbe44581dd1091 0x2122035c0931db1))) (q (q (w 0x37d2051c86b03d2 0x270a055c5890aea 0x18dc4f340c58b0e 0x1fc43638bea81a3) (w 0x140c17640ff8042 0xc4c01487f28263 0x5064fa81988277 0x6620a5c0210fe1)) (q (w 0xd643d980ed1cd2 0x30c13b8a7b0f92 0x4ec3fd81eb080e 0x1b1c3f9413b8fb2) (w 0x2be42e189f90d02 0xf3c09d893504ee 0x1b5466b864f001e 0x3e3ec86b90926))))) (q (q (q (q (w 0x24d209dc16f0331 0x3c6ae835b01fe 0x1f6424684990926 0x5660ac8538801f) (w 0x180a0bdc70d1269 0x102c204840702b2 0x1f640a587d90d72 0x56601087d88297)) (q (w 0x32c42918587022d 0x18cc31f813b0d72 0x52c3fc817b13b2 0x1f3c6f287fb0816) (w 0x1fc43ec8407001e 0x308c466400f82b2 0x2e8c6b48935081a 0x124c2468499001e))) (q (q (w 0x19040cc413b8fb2 0x124c09d8e308297 0x1eca09dc499091a 0x5242e1833f0966) (w 0x1f3c5e6853904ee 0x2e8c20584090e1a 0x124c24687d90932 0x3c0a687b901ea)) (q (w 0x3fc6ae41498276 0x12343ec84990292 0x2dbc46640ff8926 0x12645d186d50b4e) (w 0x1fec0078493091a 0x2faa07fc7d901fe 0x2e8c07f81bb0d96 0x12343ec8499001e)))) (q (q (q (w 0xd1c26741498926 0x6ec33181598332 0x123424c80ff1242 0x3c3dc813b0926) (w 0x278a09dc1490ff2 0x4ec3d940d181a2 0x103407f892101a2 0x12343ec8499080e)) (q (w 0x39bc29a40d18926 0x6644c6816f0ff6 0x10241aa87f906a6 0x1f6424c8ba30816) (w 0x1ee41bb8493091a 0x1bb207fc0d1001e 0x104168413b8d9a 0x5260068a2a8083))) (q (q (w 0x27720bdc0210849 0x169c36841858d82 0x67e2658afa8337 0x13da0d0cdc11b8d) (w 0x236c1bb41e983f6 0x8f6245837483f3 0x249a0b8c6c102e1 0x1abc4cc424389fa)) (q (w 0x9e630d82be84bb 0x372215fc6b70945 0xc03642c78a1e 0x35606b80d480db) (w 0x188200dc3a50035 0x2bac1bb40d7931a 0x2ce1ed80b285a3 0x692032c20900c9))))))) (q (q (q (q (q (q (w 0xbbc0cc41a38346 0x8de11b8198834b 0x662176c6370331 0xd1c0cc42ef8c56) (w 0xcfe19f81988673 0x66217cc2f90331 0x1e40cc42e785ce 0x1ee03d819880f3)) (q (w 0x662037c06f0331 0xa140cc4345868a 0xa061408198850b 0x66212cc2590331) (w 0x8e40cc425b84b6 0x1d603a81988473 0x66213dc27b0331 0xa1c0cc434786a2))) (q (q (w 0x98e13482628333 0x912132c26904c9 0x9a4124424584d2 0x20613480808493) (w 0xd92143c26905f9 0x9a403f42fd84d2 0xd2e134836680ff 0x282a1a8c2691dd9)) (q (w 0x1b0429f426984d2 0x1ff46138ea886a7 0x1aec20686d50d5a 0x24d43ec840b01a2) (w 0xa423e40ff81fe 0x2e8c06880ff0ff6 0x1f6424684930932 0x1fb43f9400f801e)))) (q (q (q (w 0x344205840d001e 0x10043e7400f8fb2 0x24d46f888cc81ff 0x101c32b85ed0c66) (w 0x3443ec86bb081a 0x346383800f801e 0x18cc1acc8cd1269 0x1c2400743658c3e)) (q (w 0x8ec2f94367926a 0x37543fa43718d7e 0xdbc38587ce86eb 0xe5e384893486ff) (w 0xd9435f800f0da6 0xf263618934873b 0x1f3c6ea87c906b1 0x9121acc409073a))) (q (q (w 0x1ac438c85f30566 0x103420383c9073b 0x10241ba836506b2 0x1c1c1bf893486b3) (w 0x1fea1acc359001e 0x98a1acc35911aa 0x15432543658596 0xdc6176837086eb)) (q (w 0x151c36288d50fe1 0xd24267437f801e 0xdfc49a8dc10fea 0x1c2c67d87fa86ff) (w 0x3c061863d0f9e 0x1b2c3f983c90f6a 0xf261bf87f90cc6 0x1eca1cec6330739))))) (q (q (q (q (w 0xf261e4835986b2 0x10343318c230f69 0xdfc3fc83c90fea 0xbbc630435986b2) (w 0x1b0c3f987f504b6 0xf261ac840d0d8e 0x104c1cd84671761 0xf2e3ee89e501ea)) (q (w 0x37043fa835902b1 0x1ee20acc3c9126a 0x1ee21acc1590282 0x133a1e4c15913b2) (w 0x1847a187cf0686 0x8bc1e4863d0f6a 0x1fec1ac839d0f66 0x1fd407181171e62))) (q (q (w 0x101c0078dc11e8e 0x141c1bf87f9081a 0x24d21acc1590f72 0xd9a068c35901a2) (w 0x19f4294436786b2 0x169c5be8b6f0512 0x1ee4283837f080e 0x1fec1b387cf02b2)) (q (w 0x1184422428981a2 0xa2428085070b4e 0x3443fd83670f9e 0x3461bf81590f72) (w 0x3be20acc6c51269 0x3443f881590686 0xa2611788e282b3 0x1fc46e086c90fe9)))) (q (q (q (w 0x5643e7839701a2 0x24d44c680d1801e 0x24d46e087f5099e 0x3fa1b3c6c702b3) (w 0x564068800f0e12 0x2e02007c3670fe6 0x66207fc2f90422 0x25d21b3c1a50472)) (q (w 0x2d2a1bfcbd3089a 0x98c177439785f2 0x19b435086050c1a 0x43c141439d96de) (w 0x252141c6a50d32 0x6f470881c1075e 0x2f8c29b4095821e 0x109c5f985f1083e))) (q (q (w 0x265c1d9410f8be2 0x16720e0c7250702 0x27943e885c7035a 0x33c0008d0b0f9a) (w 0x62c00984a50956 0xe04242855b031a 0x21ba000c0311c5e 0x1454289888b132e)) (q (w 0x21e4c3810e4a 0xfc448940018906 0x22c15e80b91716 0x4c4c483810ede) (w 0xfc418b8af48117 0x4045829d0542 0x1cac1e481ab02d2 0x4c06787110e36)))))) (q (q (q (q (q (w 0xc42af818d0316 0x21ac71f815702a2 0x1d04392874b0382 0x61c0814d0f22) (w 0x2dbc045cc8311f5 0x144c2dd86d517fa 0xc3205cc88b0a2a 0x240a009c0150026)) (q (w 0x5606189151ad2 0x3704421835b1219 0x69417382968357 0xa764b886f48383) (w 0x186c581837504dd 0xe042a9829c8543 0x93447d838d1322 0x1d7c150824f130a))) (q (q (w 0x262407483830712 0x22ca14ec63101f6 0x145c3e187e10caa 0xe3430d8413053a) (w 0x18c447c87eb0712 0x120c2718032853b 0x104c069879d053a 0xa8412787a10c36)) (q (w 0x3a41c183890ebe 0x135c31880fb1312 0x104c4c483830542 0x18c407d80e90c36) (w 0x9c2019c7a10ebe 0x1e843af805508d6 0x1dec3f0841a80ab 0x894019822f061e)))) (q (q (q (w 0x20bc4a44033829a 0x11fa074c4950916 0xcb207dc07b0296 0x444295429d8b4a) (w 0x395a150c5070856 0x1c0ac42bd829a 0x339c211800d0016 0xc36367817d16ae)) (q (w 0xcb632c84290be1 0xdd641182f90d2d 0x164c2d78d811325 0xe260888e3c8707) (w 0x130c15880250489 0x13e432c80258bea 0xf2658488388563 0x5e21edcf491a39))) (q (q (w 0x1bac1ed8c9f0ae6 0xd2441588f082f3 0x25ac663814087b7 0x44c291840f1da2) (w 0x1ca423a858501c6 0x3704169896d112a 0x5021f1c5070d66 0x3b444b586110a42)) (q (w 0x16140718523081e 0x25b42db872908ea 0x101e28386b31b82 0x13aa204c11108f5) (w 0x1acc2ef8bf11ea2 0x10367ac896a8817 0x141c0d084d30816 0x5142b2440b908a))))) (q (q (q (q (w 0x25b420384090816 0xf8c6e082d3127e 0x13ac04a8d48880f 0x44c1f185df17e2) (w 0x5c42c287290d66 0x37041698507080e 0x23c44b98323081a 0x2564b98407131a)) (q (w 0x99a1f1c4b10de9 0x333466a44079986 0x102e21786028813 0x109e20f863514e1) (w 0x10ae11787bd0835 0x1022035c4fd00d5 0xfc66a44098a0e 0xfe6e08507121e))) (q (q (w 0x71e71181c706d5 0xe82036c08f00d9 0x1a3c1f141e383c6 0x16c4394865d0d1a) (w 0x232436a8b6f0cda 0x10be2648c7687c7 0x1b0c4b689d31e05 0x12c41bd444592ea)) (q (w 0x197460e86ef1016 0xe82223c6bb0daa 0x1b543ba85b116de 0x25ac318893e88c3) (w 0x25b41f1861f0c52 0x313c4a780f90d86 0x1dd462c84610e52 0x218c7698f0288cf)))) (q (q (q (w 0x1114230872908ce 0x11164ba877518b2 0x26621f1c2ef07c5 0x15d453f8b85185e) (w 0xf8c1d044618b62 0x1c244ba8775088a 0x3b9a0f1c1e31212 0xe8636a85b116de)) (q (w 0x3b9a1f1c5c304ee 0xf8c5f284b71be2 0x31645b386b70cae 0x2b4a1f1c5c304ee) (w 0xbbc54e8be50cba 0x3164361890d0cda 0x197434786f4888b 0x19b41778a9d17ca))) (q (q (w 0x11162228ee718b2 0x119e07c855f155d 0x289476986c71bb9 0x111c482846710ae) (w 0x11141d08be5189e 0xe861f18c591216 0x16cc1e78dad0891 0x19b422444458492)) (q (w 0x224422282f70d26 0x1bd425f84b10a12 0x87c32244458cba 0xa0414285b3018e) (w 0xa1617b869706ae 0x111423386c312ed 0x9242d983cf1b5a 0x197437a84bf0a12))))))))) (q (q (q (q (q (q (q (q (w 0x111450088ec888b 0x36b406c82650f5e 0x9242d983cf07ea 0x1a7c25884bf050a) (w 0x197444885090dea 0x9dc00783e3189e 0x2f3436a8c27016a 0x23b206ccc590742)) (q (w 0x1b0c47a44458d96 0x2dbc6f584498d8e 0xe8406c800d0b62 0x36662c86d5001e) (w 0x1bd425884bf0509 0xa1632e82771122 0xbdc0ccc2370331 0x8de03a814b18e6))) (q (q (w 0x1b5461380b50509 0x119c42a428598b2 0x313c448828511da 0x143440943a1979a) (w 0x119c476446b8b62 0x11ac2b88855046e 0x16c463983ab0aea 0x309c13383a1000e)) (q (w 0x1b5436388e511e6 0x162c06c83e318b2 0x8de0f1870d0042 0x3b9a1d0c45f1431) (w 0x11ae36a85b11bd6 0x87c2998c010c59 0xfbc71d83350d2e 0x1a7c1e682650962)))) (q (q (q (w 0xd04142817f0dea 0x309c13b8de907aa 0x19747698ee7179a 0x1b3c11b846b000e) (w 0x141f18c590daa 0x1c34010858b01b2 0x31cc463421f83c6 0x111c00385b101be)) (q (w 0x87c43786bb10a2 0x3641f18c590bba 0x78c38680210b16 0x2c5c0e08606843f) (w 0x3b4c42b846705de 0x36b4336832307ba 0x8de6278905088e 0x242c11b86c711c9))) (q (q (w 0x8de3368a9d18b2 0x9dc65e85cd0de9 0x1c11bc65d046e 0x36410f866d153a) (w 0x842c583e318b2 0x2a06cc1e30e1a 0x31643368a9d046e 0x9241408696843f)) (q (w 0x12fc1fa85b305e6 0x1bd434f817f0962 0x123c32e84471122 0x1b546138bcd07c6) (w 0x87c224417f84ee 0x2c2d886d51bd6 0xc0048c5902fe 0x842c583e301b2))))) (q (q (q (q (w 0x3b9a0bfc1e30e1a 0x2a10fc3e3043e 0x313c2c789990b62 0x87a11bcc590d72) (w 0x842c580d902fe 0x21c206cc1e30e1a 0xd04446417f87aa 0xa0619f888c843f)) (q (w 0xdf2142c6c5120d 0xa121e6ced10b0a 0x37e2142c1e30e1a 0x1f943368491153a) (w 0xf8e4ad894b0dd6 0x55c25884af1621 0x1d94330873f0d26 0x1840ef82711546))) (q (q (w 0x8bc425824b04be 0x1874200834105c2 0x11bc4bf8ae7197a 0x9c633683d50dfe) (w 0x77c1fac24b0631 0x14cc4258b6d169a 0x37e4138811d0272 0x307c4bf85b71822)) (q (w 0x141c29783d508de 0x1f94446866d153a 0x1c1c142895b07c6 0x9c60f180d917a6) (w 0x1f9210fc21f1095 0x18a457b428588de 0x25fa1f1c6c3130e 0x252c2008663050a)))) (q (q (q (w 0x87c36388fd07c6 0x3645e9870704e2 0x133434a421f83c6 0x87c14042718ce6) (w 0x78c38380d917a6 0xaec25a869281b3 0x22a415f41e38cc2 0x187c32b8cd9141a)) (q (w 0x9c0d1421f9576 0x68e5018738804f 0xa0617782591c89 0x1c005800d001d) (w 0x362be856d000f 0x1b545b782231331 0x31642d3800d13a2 0x842c580d90447))) (q (q (w 0x2b443f38788850b 0xdcc35081c10bda 0x1adc32b8a0d1972 0xb9c2f4437385da) (w 0x96617782590ce2 0x28fc63c82cd0161 0x11546d9884f1a1e 0x332c70140b18b4a)) (q (w 0xf8e217853485cf 0x34aa016c02d0489 0x141c7558ed1189e 0x25e46f285010af2) (w 0x196c0d2869688cf 0x1c243f2446b85da 0x2ad223dcee7050a 0x38a4409447d89da)))))) (q (q (q (q (q (w 0x27ec00744838b4e 0x1a242c844859252 0x1ec5098b430842 0x13fc2d3814b01f6) (w 0x11aa03dc20d10d2 0x434353809b0562 0x6d432c85230986 0x8ac7b186bd1da2)) (q (w 0x26e7a5820d09f2 0x37e207dc2c9050d 0x6d630f87ad1262 0x7043028a351545) (w 0x1a8433682ef04b2 0x8345dd422b8dba 0x3e423e886d1bf2 0x256c318895b14d6))) (q (q (w 0x130c6a783208593 0x1a4c51082ab0552 0x1b1c47e837f0cc2 0x1b7435283270e06) (w 0x2e5c5d0822b0592 0x19b40da897f16de 0x252c4ad87bb0b4e 0x13e4384847b1a7e)) (q (w 0x21b2154c28501b2 0xaa42a9857f1246 0x8ac164854f00c2 0x6d45cb897f1742) (w 0x1eec2d38b6f0cda 0x34fc384894b12b6 0x6d6142847b01b2 0xb2c19981c507d1)))) (q (q (q (w 0x11543068db30a7a 0x1a8436e81b51bf2 0x169c5b789a10e06 0x19b406c8d3f0f76) (w 0x6d6384828508f6 0x34fc6fc8577191d 0x36423d8709036a 0x245c30541b5850a)) (q (w 0x6d623d81b5038b 0x6d4115c5a70c15 0x169c3dd41b581b2 0x2dac15682c50dfa) (w 0x1c240da84ff0c52 0xa1423d866d01b2 0xaa630f8930836b 0x13e40da8d1f1b99))) (q (q (w 0x185a155c0d90d9e 0x9cc3d2824b16ba 0x17c28f898b0f86 0xad4190881101c6) (w 0x269c16c8c9b1442 0x260c25e88570d26 0x2a6448582ab0aa6 0x34fc5f284f90552)) (q (w 0xc9c3818905122a 0x17041fe861d0cda 0x1b7435286a11206 0x6d46e685a716de) (w 0xa14367847b01b2 0x10c54a839c850b 0x18346d9853d0596 0x1a8414284550162))))) (q (q (q (q (w 0x169c5b789a10e06 0x1b3c33680d91b9a 0x2f92058c1b508f6 0x2c469f8b5f191e) (w 0x2c60da80d908f6 0x305c142c2ad0589 0x71405842ab8cda 0x2c606c822b08f6)) (q (w 0xaac37e85a71b99 0x6d405884ff0c52 0x364367847b0cda 0x256c4a3884a8163) (w 0x716371839a836b 0x199c120842d06bd 0x1c0c26984828483 0xb162d38507108a))) (q (q (w 0x18b2164c1271109 0x13b433986950b02 0xcce1098d188597 0xdfe2b585a10ba9) (w 0x2cfa1f4c4ed000d 0x11243678c1f0b4e 0x11c5cf43fd81b2 0x19b44d0839d0c1a)) (q (w 0xe762d38b6f0d42 0x108627c86610d25 0xe761ce8455000e 0xf3c1eb82f31462) (w 0x36469f80b107fa 0xcfc1ebc4490cda 0x1f45cf43fd8162 0x18b412080d1028e)))) (q (q (q (w 0x1a9422686610d2e 0x169c59b82c70d46 0xf54696800709f2 0xff41fd82c7958a) (w 0x36405883d70d9e 0xbcc22683fa87fb 0x36405883d707fa 0x15dc21482b087f7)) (q (w 0x1002158c6a10d32 0xfee05883d707f6 0xf541fd822b183d 0x8ae05880d907ae) (w 0x1a1ebcf4b000d 0x81c5aa8ebb16ae 0x2d5c79183d6840f 0x3aec2d6800687af))) (q (q (w 0x2d64178800687f7 0xb0a178c21916ae 0x44404b42c38cb6 0x1aa435380d1066a) (w 0x153405780ad0d42 0xccc338825f05ae 0x1a04bc3d305be 0x13fc1bf85d70b56)) (q (w 0x12f400340ad9692 0x27604e88ab0bb2 0xcdc2d383ed0891 0x2c406c822b08ca) (w 0x8e42f740af8c16 0x14d2058c6b70cca 0x1c0c3518d77194a 0xe8c15d40d18e02))))))) (q (q (q (q (q (q (w 0x2664495800c81b3 0xaee32e80068457 0x5f4003433788c2 0x169c169847d041a) (w 0xff620c800682fb 0x19cc349442d9a5a 0x1b6c28681768893 0x8ae2d3822a82ef)) (q (w 0x11ee1ec85bb01a1 0x3164230844b000d 0x15d4173444b8daa 0x3b4c4f080070b62) (w 0x316400642e798b2 0x13fc03d85d6801b 0x362d389d1001a 0x15fc2b78459000d))) (q (q (w 0x1a03dc5a713a2 0x49c79744598b62 0xafe15f8b66891b 0x1a247c70b11e1) (w 0x1a841558e8909f2 0x124669f85a716de 0x19b454e8623000d 0x111c54e80068927)) (q (w 0x1bdc249449598b2 0x126617b866d05de 0x1c1419a82cf04c9 0xb3413242cf80fa) (w 0x128e35582ce8937 0x129660681df1065 0xa9e35f83af054d 0xb3a180c3011571)))) (q (q (q (w 0x169c5be8b750d46 0x3324251853a859f 0x10c24d44a38272 0x316422384588087) (w 0x18a4142445984aa 0x13fc33689df16d6 0x369c0258364850b 0x1c0436d80068097)) (q (w 0x12121b2c5a71a5a 0xe0456c448590d2 0x25fc17388648937 0x125433a880a8957) (w 0x34fc1ce44af8b86 0x66a1cec28b0cda 0x66e10885d70f46 0x1c0c1ea839d18e5))) (q (q (w 0x1a1cec5a70cda 0x84458d8bbb0596 0x1a259c2f500f6 0xaa63368d3f0552) (w 0x100422682f3058d 0x50e0a18d6a858f 0x28ec25ac571000d 0x14f2261cc4f18b2)) (q (w 0x234a023cd41008e 0x13ac14844c78222 0x11a42df83570993 0x704138842f05da) (w 0x6f437e857b0dba 0x200c1628673173a 0x140426185070906 0x9c61eb88451e32))))) (q (q (q (q (w 0x31a217c2ef0921 0x874148808f00de 0xf546c481c108d6 0x9c41ee8a3307ca) (w 0xb1440183d71e32 0x21147148f15008a 0x10bc2418b9d0af6 0x102a037c5010a0e)) (q (w 0x3b441be42718d7a 0xb1662780068523 0x12921bec2ef1939 0xdec59d440b83ee) (w 0x11d444c84b90d32 0x13a4083820b0a4a 0x218a234c585020e 0xe341c589751ada))) (q (q (w 0x129612d8c4488eb 0x191a25cc3ad10e1 0x13c4054836b0b72 0x1a054c1fb028a) (w 0x5d40e6436b8b12 0x29fc4488e3b000e 0x26ea261c1fd075a 0xcde19c8c59066e)) (q (w 0x96464144cb87d6 0x25242098a251506 0x118447d897d1242 0xb9c5b38c590896) (w 0x9661f585530996 0x2a0c34786711309 0x252432e8a250c22 0x112c230897d1242)))) (q (q (q (w 0x183c1738b6718b2 0x96612c83eb0aa6 0x962266c6d9000d 0x1e1212cc5530996) (w 0x154c265ca3b189e 0x96612c8959099f 0x9641f58553066d 0xcde265895884b3)) (q (w 0x141c07e87b702b1 0x21ac2af833689ab 0xaea12cc2590aa6 0x31644dd825d0b62) (w 0xaee2ac89d684bb 0x35600385dd01a9 0x102406e8bdf10b2 0x141c33e8235022e))) (q (q (w 0x96615d8258866f 0x296449044d79d0e 0xec5ee8179162a 0x13042f844db8a0e) (w 0x13060d2865b0472 0xce4095c6cb0255 0x15644ec8dc1130e 0x96612c84d70e16)) (q (w 0x8f63d6823d1241 0x135e11787bd016d 0x3c4c351804705c1 0xf940a28d490e02) (w 0x2f6442344e99b82 0x1c2c267899089df 0x13de20784d689e3 0x176c30f86570779)))))) (q (q (q (q (q (w 0x1ce44be8c3713ca 0x7dc4a48af10cc6 0xb9c22543bd81ea 0xfac4c283bd0897) (w 0x21ac385899104b2 0xef627889590abe 0xef427dc2e704f9 0x13c44ac855f10d6)) (q (w 0x3a1dec70b1322 0x149c67e80fd046e 0x154c50789590a0e 0xef4424870b1322) (w 0xcc76d8a2481fb 0x112c4be85431292 0x14bc4c28b670cda 0x264412c83eb0aa6))) (q (q (w 0x21ac1de88490e16 0x21ac27d80fd0abe 0x1c2c4c880fd0abe 0x154c12e898681fb) (w 0x8de07e8dc10e16 0x12aa1dec25d12b5 0x41c3198269198e 0x20d44ec840f01c6)) (q (w 0xfac0c383bd020a 0x17b21dec553030f 0x32e43508ad1005a 0x1c2c1de80fc805b) (w 0xcda1dec23704b2 0x3704283883519fe 0x5b44bf43378d5e 0x142a255c25d12b6)))) (q (q (q (w 0xcdc41d885f0512 0x13da144c5531ad2 0x23a4425810501da 0x12ac144895b10da) (w 0x38c29042898aa6 0x184c0828835081e 0xcdc3658a66866f 0xef42558289029a)) (q (w 0x3f438582590aa6 0x195c0164289846e 0x972016c6af0c66 0x16ec27443378aa6) (w 0xcdc7ac897e877b 0x120402787128957 0x140c274ccc7081e 0x13144a588250c7a))) (q (q (w 0x29ac42581b503ee 0x177c1178613066e 0x4aa255c5150956 0x145425583370692) (w 0x1c2c07e82370512 0x65459e40fd84b2 0x61a0cac88f07ae 0x3a944b641878dc2)) (q (w 0x61c2ac86d2846f 0x154c6e082370d5e 0x169c206418781fa 0x8442aa882084b3) (w 0xf5c3b189430c1e 0x25b43bd8c050da6 0x96411784d7062e 0x20d4359840f01c6))))) (q (q (q (q (w 0xe346e089c5020a 0xa2646c842284b3 0x3aac14481b9000d 0x964144c94f0373) (w 0x9640a0828884b3 0x3f42a9818711c2 0xb4331896a830f 0x12ae1a4856484b3)) (q (w 0x333c18381c718a5 0x7a46468265001e 0x7ec003809315ca 0x5147a285030152) (w 0x12020e3c63d1b82 0x140c39f80a51592 0x20743be81c70c7a 0xc5c478840f127e))) (q (q (w 0x1b2c26b842b098a 0xe34206822f0c26 0x23146e0896d11c2 0xce447841c7907e) (w 0x25b40e381e98d96 0x3f40c383371b82 0x71e255896c830f 0x61e07e83db030d)) (q (w 0x61e0c385530371 0x37442c841d01a9 0x8d433e81170812 0x41441a8cff0d66) (w 0xa2406acdc10a0e 0x18cc3508ada822f 0x198c32f896b0dde 0x1abc6b4893f04b2)))) (q (q (q (w 0x7a60f4896c83f7 0x159c47081fb1b82 0x6e42a98863107e 0x3f42a981170aa6) (w 0x5b44b54117830e 0x11d46e0896d09ae 0x20d4071835d081e 0x7ee0dc894f020a)) (q (w 0x24fc319863112d5 0x238407c8d6913ae 0x218c2b388e10576 0x45c0fd85530372) (w 0x45e07e8553030e 0x55a0c3c5a700dd 0xbc56441fb9d16 0xbe42d4829d143e))) (q (q (w 0xba44118b7f0422 0x1a11ac84901ea 0x9660ff8b990fee 0x174a144c66312f9) (w 0xd2a183c20d0b4e 0x3aac00343db87d6 0x189a19ec33d12f2 0xd1447d440985b2)) (q (w 0x1c69f82d288eb 0x347c5ce84ff09f2 0x3f408b89730903 0x101447640fd8aa6) (w 0x101676b88fc822f 0x2452255c56512d9 0x131648289090aba 0x13c64c3855d12a5)))))))) (q (q (q (q (q (q (w 0x2d3a27bca391075 0x68a284c0b700c2 0x49c67b81510dd2 0x1844284833911ca) (w 0x1c485841d1206 0x16dc20780e31da2 0x20d42058c0d0b62 0x243426289c5020a)) (q (w 0x68e6e08553122a 0x23cc44185c518e9 0x16cc32281d11cd2 0xa7c34986751676) (w 0x10cc76484bb137a 0x383c030860f1926 0x3d64061824913b2 0x33fc1a18105081e))) (q (q (w 0x154c41a80e301aa 0xd0c095429f8a0e 0x1802095cdc109e2 0x4aa205c43d0886) (w 0x4ae0d1836f053e 0x3b4430785211081 0x16dc20780e30da6 0x20d4359836f0b62)) (q (w 0x20cc27b89c5020a 0x3f42a983370256 0x25b41a18564820b 0x414095c9091b82) (w 0x39a44a4410581fa 0xa7e19f88fa8347 0x31ca19bc105099d 0xeae1d588910f0a)))) (q (q (q (w 0x256421ec55f10d6 0x244c4b98553066e 0x67219bc10501fa 0x26ac04683990a96) (w 0x160888005041e 0x9f2088c6e71da9 0x67624c8985067e 0xe6608280fd1226)) (q (w 0x31f4352807d1e25 0xf5459a8deb08de 0x110e26d84c706a2 0x198415082490b65) (w 0x1b6c33989210132 0xf546f587030d32 0x110c4be838711f6 0x21244c48c730752))) (q (q (w 0x26f444584db1292 0x55c3738a268133 0x2524030829101c6 0x154c2ae895909b6) (w 0x244c4de888b03be 0xa462b1886b01fa 0xdc205876304ad 0x2c0418c8b070e7a)) (q (w 0x394078822f00c2 0x24cc6eb82568543 0x2b3c6144319845e 0x49418c840b0bc6) (w 0x39437186e70542 0x8bc1c3811101e2 0x24cc4c4829112fa 0x252403085570ac2))))) (q (q (q (q (w 0x154c2ae895909b6 0x244c4de888b03be 0x4462b1886b01fa 0x24c064803900fd) (w 0x83c17d80050486 0x44426f84e51046 0x2643c285b10b6e 0x252407e8913137a)) (q (w 0x21ac424839909b6 0x26442ae89590ac6 0x4142a98973066e 0x124c65e86f6800b) (w 0x18544c280398cda 0x136c4a480050c1e 0x158c4ac886b0732 0x244c19b89910aba))) (q (q (w 0x3f42a9810512e6 0xa418988fa800b 0x167c2d284a08053 0x24e5a8882280ff) (w 0x1600285530901 0x148c768851b01b9 0x21ac2af895919fa 0x32e41d686a30dae)) (q (w 0x244c2a986b7141a 0x103c66389848133 0x33f429180e309aa 0x256450785070a4e) (w 0x25f421e80050aa6 0x154c4c883570132 0x25cc07e8913000a 0x368c28d8c3e8133)))) (q (q (q (w 0x22646138b3a8193 0x1a6436589850192 0x82c1a0852711f6 0x25644358507020e) (w 0x25cc04c855d0ac6 0x3f448980050aa6 0x159c1eb89588133 0x146c289910432)) (q (w 0x32604c80fd1226 0x26406482f110d5 0x26600280fd1226 0x2640d5835b1ccd) (w 0x1607e8005029a 0xd6c0a68e670355 0x105402c8bae8133 0x16142b980068193))) (q (q (w 0x1d603a819881fb 0x41605f81b10b8d 0x1bac0bc8585000d 0x3b14265410789b6) (w 0x1c2c4c8811198b2 0x2e20ccc91302f3 0x1c2c15e8991024e 0x244c002819912b2)) (q (w 0x1144f841b19092 0xe5c1be80cb097e 0x884490865d09fa 0xbe460a8c590622) (w 0x55c411811d009e 0x264439c871f11ba 0x6644ac870b0e42 0x21ac07681b111f6)))))) (q (q (q (q (q (w 0x67448981f7000a 0x32e4a489731092 0x33920ccc5870995 0x3d44be80010f8e) (w 0x24844ac8b67144a 0x31640cc84611902 0x14191870b1322 0x25cc48981f71266)) (q (w 0xb9c4c840019292 0x32c00088fb0e16 0x67448989731092 0x2e624680b88003) (w 0x3b41c581ad1399 0x14643a3818c8197 0x18c06585c70176 0x23ec60a888b1786))) (q (q (w 0x55c01880130172 0x2a44390873911ba 0x1c2c4c8811112b2 0x24cc002838b01da) (w 0x4e232891303ee 0xc6385844b1321 0x2124000801310d6 0x60ce891312e6)) (q (w 0x4e54583d306a1 0x30946a180270865 0x1ae41d68a0d1a7a 0x1a013c8910b0e) (w 0x130a031c0a91e8a 0x2a61a883d3028a 0x3acc47d817f1045 0x2a1a05cc0f5091a)))) (q (q (q (w 0x62c0c6822d02d6 0x288c1c887451daa 0x2ee07681570e72 0x14088872112b1) (w 0x7ac03081570e72 0x26d44c840cb81da 0x55c39c8a230196 0x3b40f5894900c2)) (q (w 0x1c8428187ee8197 0x18d432b8abb0d2e 0x514557897c828b 0x3b4002811112b2) (w 0x443589130196 0x5a0b5c84912e6 0x1e143cb80b7093a 0x2e0c590871d130a))) (q (q (w 0x62c281811d019e 0x1cfc3a4882302a2 0x13c02d80530fc2 0x3b5402b877b0efa) (w 0x744be822f062a 0x3b449980050a2a 0x31ca00bc39508ca 0xf9c34b87850cb6)) (q (w 0x1c8c18a40538c6a 0xbec029897d045e 0x1ce475988230a06 0x264400b89590e42) (w 0x1448980cb02d6 0x3b44b981eb0002 0x41ed884910d6 0x6a416e80be802f))))) (q (q (q (q (w 0x16c043814f023e 0x77c0d140cb82d2 0x283444580e312fa 0xeb405480270b0e) (w 0x5c00089731092 0x161401240279226 0x3b4422e80070d0a 0x1c0c35086db0ce6)) (q (w 0x196c1a883d51bd6 0x1af400b800118e6 0x137c2728092804b 0x171c2c286590852) (w 0x1401285930f0a 0x26f444581df1292 0x1f6c4b98849002e 0x20dc4be40258e82))) (q (q (w 0x55c39c8a23004a 0x77c000894900c2 0x212400b89bd1116 0x16dc3a9409392e6) (w 0x37ac6a082e0819f 0xf320a7c3d518fa 0x33c0a787850b62 0x49c47d83d508de)) (q (w 0x40128b01023a 0x26f444581df1292 0x964b98849002e 0x139438b803708d9) (w 0x2c4c14d87710eda 0x1e946f1827906d2 0x1ce439e8a230ec6 0xde30d822f00c2)))) (q (q (w 0x1f5c05f81af0b8d 0x13941b487650e6a 0x10442ca840a817f 0x95c619846d0b8e) (w 0x1df43b187a50fae 0x2fc16e8de30ef6 0x3940ef806109ca 0x4941c3861b045e)) (w 0x5fc0f1023e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961665925809521532772392),(2,118205553811509),(3,14631420108),(5,119860593524871),(6,8302003223650905563176),(7,9798992004),(8,138555177050236),(9,614076597093036949835803435049),(10,136897519747136),(11,74961665925811722704060469),(12,51177326569086128772667878758819184646),(13,66800826248541567678816308),(14,15369674953),(15,100609676443681),(16,2072663),(17,8117414157133615939717),(18,337598161680742428790075831918593775173685),(19,42041865958941795316716465569313325109),(20,1139547060267655288),(21,127008962437172),(22,76473745600619275146928169),(23,9150296712871999447073),(24,614083246664808797747517595713),(25,4638892586826274743027346898052912275341615145),(26,64684910501922991736430617),(27,25669016446495397710397744677923147409663969083396),(28,127558852731073),(29,9150553451591300604024),(31,75263565330339043696885897),(32,113262516691087),(33,126455045546025),(34,126457260597391),(35,569519521387309359252769136775),(37,1040457420823248937),(41,614087478421758364801689845880),(42,125732122491488924701327367),(43,18135842833758628912242693),(49,64987289900114545158045841),(50,63776629951444050058035345),(52,117112150016204),(53,61963351929511994406797447),(54,7121222422059109458053),(55,8302034750498369085480),(57,137454926880940),(58,70125113921494776686878760),(60,110510650499112),(61,123709488177309),(62,896320791733747847),(63,8449622218285445210325),(64,900803498022608937),(65,1026937826451808308),(69,136354878374008),(73,41210611661462209606367888045995630612),(74,554662125221868431120555507808),(75,314458295913291669090688847761753140076597),(76,16711360576),(77,567044548187606783057660059801),(78,8744770119065946103968),(80,1491011),(81,9150287705672744706081),(82,1008893188150665249),(84,5132063712970242129532437184028713),(85,9335047910076594757686),(86,123709353959584),(87,121),(88,9335097462319832473640),(89,510087820219872651512143593616),(91,13134545706772720951337),(92,3122441919973711690836781862874420938763657241),(93,79327021365469935418116363277563995498527570048188424),(95,93545788363844781368633452328940496636869529309454353),(96,1116993320955412532),(97,16711688264),(98,1139532215585316948),(100,3579051196402100281349),(101,209545721437641264549790070326902288176858230453051405),(103,14430101694),(104,1035949974515941566),(105,15089819494550180372486),(106,75263749806794126671413301),(107,76473745600620376001822772),(108,5111751585853697020953511817478197),(109,8523427206779434082451),(110,118211594543254),(111,9335151503865624060082),(112,968361341596360756),(116,74961592138863465278144584),(117,8052809885368284702762095335383058),(121,138554371768461),(123,250091696365714678103039680517),(125,7084346956006177234985),(126,121510330744989),(127,8301741978034784763944),(128,9150616450848994435111),(129,117107988783156),(130,479162768344159580398391616033691265015816),(131,9150553451591300784248),(132,84122639835188),(134,117108257234996),(135,41210855092472251018873273622220497016),(136,1139547059596730488),(137,117108525670452),(138,117107988668468),(139,116560447340628),(140,13171430178925127639065),(141,954848892909838389),(143,14647012049144898576388),(144,14351864157159685283844),(145,3209972179399069605907),(149,136904230830144),(150,12618036868861837647879),(152,905332389907210385),(153,1121514518138265747),(157,1753143),(160,16711852072),(161,8191322758109539328135),(162,2821381865775338019914701394555233726275723284),(164,119860929085644),(165,15638011944),(172,80273342496888),(182,16711983317),(183,8412152194057900466201),(184,990909030104014900),(187,1013430327111311517),(188,9150553451585864474689),(189,16980582614),(190,623991301336462723377542701209),(192,31133566511757490439618580),(193,4503234731599910820776388678795406),(194,959370085729984564),(195,1013428127952969768),(196,9335174023512558469308),(199,837758051981418645),(200,12281348136),(201,139104865665144),(202,1139534415213011101),(203,84625951183758698876117000),(205,1013424275904929878),(207,1117015317967151224),(208,9187478466036428816584),(210,11879686184),(213,136896043286552),(217,1040449724912705683),(218,623990696393653794982947364905),(220,136904298954967),(221,981897982155620454),(223,136903560691796),(224,12483698728),(225,9298172441277165543580),(226,107599010095646717134938185),(227,1121522766086086752),(229,999917328065290393),(230,7637807818416556556438),(237,309501634506863773921598185480),(241,8781573520375263109284),(242,25692367184212596241932305),(244,1121522766085619752),(247,37782510914142568894898198),(252,12544222867120810532889),(253,25691887514808089223266312),(259,1013428127954116767),(271,1139537714687410369),(273,16980386007),(274,548888),(276,1387177408263987241),(277,139104597319895),(280,32644834507252272698957829),(281,14429814943),(282,25579100035155912076451119256542970342274922618920),(283,1139537160098857056),(284,125905692565544),(285,125905154768936),(286,74961924243313238510051448),(287,125905692565556),(288,1130529414310109317),(289,923344037020311688),(290,774709854475821097),(291,1135030266232471759),(292,1026911433608568873),(294,2150098843603716459575852614696964),(295,2150190453584585897409895756611588),(296,99139185689483229163495449),(298,16980361406),(300,8302034753247484567709),(301,127005875298344),(302,139104932823255),(304,1040455772629557383),(305,819750800901324841),(306,1035923583015108649),(308,864791194214244393),(309,37782510923150869070585881),(310,10921215611965601529864),(311,89464348029142593159110694),(312,1031442526463230085),(315,16980123837),(316,89464237222577361268318233),(317,11879620648),(318,136351656640615),(319,1139544860908839095),(320,127008761045032),(321,1130498624762978356),(322,127008694149310),(323,7084346957107567919145),(324,614087172684868074007274266649),(327,250091696365773224897927086088),(329,99135754491495030840434713),(330,9003074083391570214949),(331,12483674284),(334,9150598493086072537208),(335,1116998818513469480),(337,881501563393400291938766487556),(339,8449410521610939695156),(340,127008962781390),(341,138004280434896),(342,130857454665901),(344,75868544803030767591923753),(346,12483698833),(348,1044961021591396497),(349,16980582440),(351,1139537714687410376),(352,9335169517714041733240),(353,1040457422299570340),(354,139102852391118),(355,614087781022179674580810391593),(356,8486213898726302490647),(357,614087781022143645782650495017),(359,569520428081583985586242502697),(360,3210116292387920879638),(361,126458535796936),(362,131402243891334),(367,959367336615452819),(370,255037713018322819097787834388),(371,139102650818717),(372,84627943648315083336130577),(373,8117436684477735870612),(374,15638241320),(375,15638257704),(379,12953460776),(380,11879456808),(382,1116998272919207977),(383,12282388532),(384,9003029041897000099892),(385,12013690932),(387,1013430876867109017),(388,837769598262722613),(389,76473339677658669340917813),(390,1121520017173307552),(392,14698602646),(394,11363757328497979400217),(397,76473745600614878980382772),(398,12684795956),(399,11074183220),(400,9002857882567748780084),(402,257506036793998641153001570312),(403,16443621598),(404,1013430875927879839),(405,7181353014),(406,1044961021927202980),(409,8301904132362797957277),(412,16711606312),(413,12282175540),(414,1139534415682830551),(415,12953509928),(418,12282175528),(419,10268082216),(421,1116998270905131049),(422,12953264180),(423,954848893110493205),(424,1116992773346992169),(425,589329886820147308412861055028),(426,16711360564),(428,9187446902900583858229),(430,16711360552),(431,1130533264211607716),(432,1116998272919207989),(433,1040457422366949576),(434,123709488201918),(435,8560320669634796781608),(436,89464237222577361335427080),(437,1139532216391024797),(438,1013427027905683604),(439,16711688232),(440,1031448572635545640),(441,76473007712841930940940328),(442,74962108724259270552780816),(443,8322211925),(444,1008923972664475713),(445,137454792868015),(447,1013430326977495200),(449,5030594722125334740207542342983688),(451,20771337619650504671431755893536186393),(452,614082641537667584993763958904),(457,30528956027997586175893521),(461,13134568225872584286281),(462,1040455223410696368),(463,139100906020916),(464,69521315270132645334532230),(465,1135012671898484789),(466,106115556941876),(467,139101174472756),(469,76473708666595983712559224),(471,103915459944500),(472,8301994212603360124980),(473,139100905775156),(475,1071984268623208631),(476,614086269680406192556596240504),(478,1121514518138511519),(480,8523409190181364228249),(481,14610298723676822274079),(482,13892944031),(484,7379409281793667956759),(485,1032479775496354295908254785561),(487,12953575596),(488,4219219100147671792618166002262152),(491,123709488275616),(495,120410818732189),(496,8523220018653901873302),(497,8707863120119779156144),(499,125907840344240),(500,123709689569484),(502,127008492937417),(503,12953534641),(505,1139534415078547508),(506,413502501191725629286950051862),(509,8302039252997881725087),(510,113263389425823),(512,12953509940),(513,8701401335782853755795872046882841),(514,138553901629564),(515,8486470663287214555303),(516,53498103757207935801098269),(518,136904230862944),(524,14698397855),(525,13134536690777708732457),(528,1071980420131061933),(529,1121520016971981000),(530,139104932773974),(531,125907840344200),(533,30528513220557678989090836),(534,123708749889695),(535,127008694263848),(536,1044961022799355956),(538,1026937276696404100),(539,125359158239381),(541,245448422574926069058695310666755232196014489836134421),(546,116560447201364),(547,16980222004),(548,129756332417200),(550,123709488029868),(553,16710533160),(555,59542991199769006644076564),(556,139102650875956),(557,8560329705974398378119),(559,1035941177416278150),(561,1139544860573032605),(563,139103322169557),(564,64383048450337849291808921),(565,125908041441320),(567,127008962519223),(569,1783485376896278532),(570,1116976828280913960),(572,12952436776),(573,1035946125218554015),(574,9298172445125791834265),(576,15101296855),(577,8486515702034146640072),(578,1031448024156020889),(579,9003029036947050184876),(580,15053020595190753755202),(582,84628386424210550335725593),(583,1008906380478259254),(584,127558852813015),(586,139104194584628),(587,1135034664748851407),(589,71333117390389973095686205),(591,229253879308365),(593,619039541068640725739920105513),(594,1044962120432017448),(595,127007486189734),(596,3969951893985794570209526662471327018012491812),(597,126458871070816),(598,1207024624592855044),(599,139103590604852),(601,5030607102133954216126028211953705),(602,1139532216055480524),(604,1139516821348786321),(608,70126147101307335890804776),(612,332153477433389051289943342599648165683253),(614,73753035317191155002253518),(616,3136216737647471829014),(619,31133566403657354145243156),(620,1040449725382860933),(627,4706088549684563984937588671193284),(628,38551831116643149220717549198810226708),(629,819742003801809029),(631,9224493560720239812791),(633,1013430875927552145),(637,9335169512212658061415),(640,123709488275657),(648,15101190304),(649,1139547059529613432),(653,9150553418602596302968),(660,138003005079700),(662,139102516387892),(673,9335169524860934783096),(676,14698340511),(678,69823804974946434722029711),(679,138546787024920),(684,16712015912),(692,250085953045702788528489005064),(715,16644751446),(721,1040457422366900417),(735,864796144030818462),(737,16980418748),(740,215421214094072904975223300116),(750,15436906723),(752,37782916828106975731023932),(753,13134568225872583925796),(754,8781609558518130909332),(755,623995532539951397781544075412),(757,136354877866071),(760,1062977070777794724),(763,1121521664493649974),(765,19647073881740212246355976),(766,127557309030589),(767,70126110248358183530209478),(772,1117015861279785025),(780,3394583744670089814024),(786,9335169517714511872120),(787,25692072022792769380810781),(790,9150634525732254580777),(791,1121501864626929704),(792,3726625148993387438100),(796,16711983305),(797,1099001467870576736),(801,1121523865665069215),(802,869298093988085920),(804,12544348975607361216585),(806,137454054465695),(810,1639378441399271468),(817,3726625148993387438105),(820,1135037413527748780),(821,126456722620471),(837,89466598545441380863647761),(839,1139541563448033469),(840,136903559790678),(845,524933726977814206513796030486),(854,1099002567986733108),(858,16712114228),(861,16980549684),(863,16443547700),(864,16443416628),(879,1013428127551463569),(885,118211795869897),(888,1387177410411536413),(891,130857454641328),(903,139102113996983),(906,1751958533056086060),(907,1787965337157812228),(911,10330505473189151449105),(912,229254349103124),(913,169880721203220),(914,3547445),(915,16712007909),(919,16644882519),(920,68916667879307815548166169),(921,3481873),(925,1013430326977044532),(927,3514649),(928,3547417),(932,3514653),(933,3547421),(934,3383583),(935,136901412716568),(936,136902150914072),(938,1135044003617046582),(940,127008694149313),(941,1031448023216472260),(942,262474118076966323544475885574),(944,3449129),(945,3481897),(948,134698496884788),(949,127008962355252),(953,18740379517029239962648584),(955,2531609),(956,160950945671151468505186172948),(959,137453383458975),(960,1121522216464916676),(961,574473699765083542278175776928),(962,1117015317564457080),(963,123709823377553),(975,2109551357672841624852033526038545),(978,3481929),(979,1099008066954502308),(981,1265562078530674713),(982,127008962699471),(983,824256599887757462),(984,959382182505422900),(987,1040449725516685447),(989,16913186940),(991,138550679928919),(992,563009332753899549),(994,267426484283608800525944266793),(996,16711688244),(997,127008694001823),(1002,37782510914143669815861273),(1006,3416421),(1007,1116958684795822145),(1008,3481957),(1019,1013431975707664541),(1023,7416311777694326096007),(1024,4611924725152235003912),(1030,1116998818513469492),(1058,122060220833990),(1063,123709957546129),(1064,16979959860),(1069,139103322153108),(1079,139102650622004),(1080,869299194304897169),(1097,106115489849489),(1098,118211795869846),(1099,1040455222470844551),(1103,139103590383803),(1112,990910129816969268),(1117,968391031362986036),(1119,864795044049289269),(1120,574474001627545014367587459225),(1122,8264825944947502260245),(1123,9335052405979439415348),(1127,1387164214594281513),(1128,574474001627545014367587590276),(1135,1139532766280671284),(1136,138555176222816),(1147,7932955736241568268441),(1151,123709487784081),(1152,693316547113824470126215503892),(1159,69521167673658756234920070),(1163,15503909071),(1166,1878056573977665577),(1167,564564738362135384879714967593),(1168,1117012568181407864),(1170,37782068115730203068801032),(1178,1116972980930379896),(1179,11400650843037771669577),(1186,564561109960881122918252380185),(1194,107606942294677603507314729),(1207,68725181423645),(1213,569517405582612531626422485140),(1222,16711606324),(1223,783720903834050612),(1225,28412966809682178847457288),(1226,3579060201952221798408),(1227,1387155418501259289),(1229,3383639),(1230,1013431426018943109),(1231,113260906135695),(1232,15973728467),(1233,139102986608813),(1234,544759509646406076895413289100),(1235,37782658488106155097006109),(1236,37781330178395118065860628),(1238,118211594150041),(1239,1139547057448484916),(1240,1013428127551529110),(1242,1387177408263856153),(1243,126456656355462),(1244,84120693112872),(1246,118210453299357),(1247,1067469668241670228),(1250,1121518367771648213),(1251,139104597278908),(1252,1121521665835827272),(1253,9150310206077084893214),(1256,123709958095049),(1258,7084410015748688412725),(1259,16980582632),(1260,16712007893),(1261,1135037413527748797),(1263,16779108542),(1264,139100905988253),(1266,3416405),(1269,864774699728248856),(1270,2535563669436711720926666868187157),(1278,118210990170247),(1282,1531345376119529545),(1283,123709823721632),(1286,139103590645948),(1287,139104663568468),(1289,968384434159108228),(1291,7932964725840985636894),(1294,1121512868400496694),(1295,7563957791726800871560),(1296,105015844151461),(1297,3416373),(1298,139101979771037),(1300,1535774206540029981),(1302,1607840598483181641),(1303,30528070408617470172774420),(1305,12819292332),(1306,8781695134059420057773),(1307,3514709),(1312,137454927077535),(1314,27808430090378922017587208),(1316,123709018071193),(1317,6715317451105015078933),(1318,9298230997419579539653),(1319,1013424278723928224),(1321,703187724824897537175839735820),(1323,9003029042996780089491),(1326,250091696365773224897927102472),(1327,1121512861085368344),(1328,1067474072261730452),(1329,136892821962776),(1330,1121512865716142134),(1331,1121512861085384728),(1333,9297843628468399939605),(1336,1044947826982289544),(1340,8301967182756440096913),(1342,136902620020800),(1345,139100905914525),(1348,229254349103172),(1349,869299194304913553),(1350,9224471039422762541239),(1352,1589824000480419869),(1353,1265580221278101524),(1356,8412616123095850721344),(1357,864791192402665526),(1358,15973703895),(1363,89464347903039054343880729),(1365,126456052252696),(1366,9187523510279845109960),(1367,3726656680787848798228),(1368,8560316177031829520541),(1369,99135643779503741924089881),(1371,84628386289094863456772113),(1374,8412616117598292582454),(1375,136353804124215),(1376,136903559659575),(1377,18135842793220184280825864),(1379,1044949476249731207),(1381,136903559659584),(1382,6715317487940734992405),(1384,1139538264443338916),(1386,57728237199601030846922760),(1387,257515709381282286892631638024),(1390,864776896871931929),(1391,122060220391571),(1392,1531271707766267924),(1395,134706147893431),(1396,56829324605287432133439569433671221335),(1398,74961702819324609671962744),(1399,154487558414356),(1400,693321382779867144933582512148),(1401,229261395591253),(1403,127558852550839),(1404,16980492478),(1407,9150598491986426708088),(1408,10330505466592283009046),(1409,89464237222577360865640456),(1410,84930433299070833855250452),(1414,93091014645392451370721300),(1415,1135017063770292289),(1420,1121523865665331400),(1422,16711753780),(1423,123159664394295),(1424,122060220833942),(1425,1013428127954034847),(1427,8301940165559205372040),(1430,9335083942172886859828),(1432,118210789040275),(1433,1531279404348022804),(1434,9150553435095270719608),(1435,1126023616330735799),(1436,900799093062967305),(1437,106115557081245),(1439,16644751542),(1440,32644834507266018540814344),(1441,1044958822098567304),(1442,1013431976244912329),(1449,123709957988512),(1451,123709488226464),(1453,1121524414547656776),(1456,1130524467044843668),(1458,9298172439627897766044),(1459,16980418780),(1460,1099004218328064201),(1462,1071983718196297894),(1463,16779108574),(1465,8486204891529061244949),(1466,123709488152726),(1467,136904834859108),(1468,117658012811350),(1469,5030552625516973389041000359534712),(1470,123709488251030),(1473,1040449725382860936),(1475,8523413684433733386406),(1476,1013428127618572441),(1478,10330361345906179227665),(1479,1040457423105220809),(1480,130868618329269355401183249),(1481,73752887671166672938623108),(1482,122057469034655),(1484,123709823770784),(1486,15101296847),(1490,1139540462392541341),(1491,14362550358),(1492,102762421323924269040902169),(1493,1265562078530797588),(1494,27808430103891370167140360),(1496,1878047777884643353),(1500,8191322758108935544991),(1501,1013431975707672733),(1503,1531277205727518788),(1504,139102650876063),(1507,9335169512215812751480),(1509,515042602433362833698198765704),(1514,7674777890300112208007),(1517,1117012568382709880),(1518,118211594543305),(1520,27808430103891370167156756),(1524,62871559003799854209179781),(1526,10330568530181138620424),(1528,73752887671172173986431108),(1531,139104597016749),(1533,109963377434696),(1535,869298093987979421),(1538,16712106185),(1540,999917328266616967),(1541,1040453574142902404),(1546,139102650818719),(1551,15503966398),(1555,16778797231),(1561,99135754568056224505602065),(1562,10367538570177045381128),(1563,139104663568484),(1566,1265580220472336404),(1570,127558852591782),(1573,1878058225996693540),(1575,16980287693),(1576,9335169481973605072968),(1578,127008023134415),(1580,16980304079),(1593,14899749036),(1596,8781690632659889864870),(1600,9335169515514481582200),(1601,136354877866039),(1602,1135023660840157249),(1605,67103316034419602213765266),(1608,16778649759),(1610,604183655986723406334272274580),(1611,15975740591099454292000),(1613,12819341489),(1615,14698602694),(1616,127008761258182),(1620,122608969900183),(1622,1013423729102028959),(1628,139105000005852),(1630,15503728817),(1631,9224421497627167219846),(1632,1878056576125411401),(1634,1013428127752511641),(1635,3800484180133484503060),(1636,999917328870596761),(1639,122060220588179),(1640,515045321926098099812703469702),(1641,125907840344228),(1646,1139538264443191472),(1649,1062977070509400240),(1650,12544240884268099248148),(1651,123709957939360),(1653,10330424401798923231249),(1655,123709018071185),(1656,3579051193653321211926),(1660,1013431976647172249),(1661,1121523865665331383),(1668,3578961113414436593686),(1671,999917328669024391),(1674,14899724463),(1680,1013431976714281105),(1681,11363757346092111798297),(1682,126458870366295),(1683,118211795476633),(1686,15101190334),(1692,1387155418836803613),(1695,15503991003),(1699,8560329705424642711685),(1700,13893091487),(1702,1116998820728602711),(1708,123709353615517),(1713,139104932765897),(1715,10330505479785952755729),(1716,16980582601),(1718,1139528917520195737),(1725,123709488177312),(1729,1013430877135978650),(1730,1139534415212847257),(1735,31133418915280303409061913),(1742,10330469437794794242065),(1743,127008962699465),(1750,16980435134),(1752,123708548309145),(1753,8781663611061588770958),(1756,1139538813930610871),(1758,10330316306611035054088),(1760,2040039),(1761,8117504253867792375965),(1762,84627943648308485461057558),(1765,127007083511974),(1767,123709823656081),(1768,31435797822528365793714184),(1770,15504023750),(1771,1337624618693206057),(1773,1013430875927584921),(1775,1013428127148810399),(1777,1387177408666705956),(1785,9150611947249232846885),(1787,1013431976714297489),(1793,14899667116),(1794,126456051720246),(1795,14899601567),(1797,126454038454296),(1798,6715299436706505596949),(1799,16711852233),(1800,12819202207),(1806,1121506268646277172),(1807,10330568523584068886553),(1811,1126026365042745478),(1812,123709488251015),(1822,9150409306713055330424),(1823,9150287705672744869909),(1827,9150598491985956544632),(1828,16980238526),(1829,9150598490336890331256),(1830,9150598493086474805368),(1831,9150233644879191466009),(1832,136351656640599),(1836,105565330923584),(1837,1117015316825890936),(1841,123709823361169),(1842,84628017435291377369079833),(1844,30528070408617470642561044),(1845,1117016417612955768),(1846,8265145769249046364316),(1853,9150233644881338966041),(1858,9150598490336890814584),(1859,1135043453593067585),(1863,1044947826982125741),(1864,1044962121103048879),(1869,15436529751),(1870,26296350424615404213313556),(1871,1878056573507805204),(1872,1008889887803842584),(1873,5679688767732671858479633814249497),(1875,128108607766600),(1878,2213847996669773422614),(1881,10330613552982870097937),(1885,1013430326977101983),(1889,9261305960982004490390),(1890,9335169515514951745656),(1893,8560302670631463428232),(1896,1031444175731146949),(1898,18135842811238431282331656),(1899,138553901154359),(1911,1116998820728602678),(1914,9150485859658302169097),(1919,2398315440155648008200),(1920,7084369465202650300469),(1923,99135754595081671299113028),(1924,13893116063),(1925,26296350433634148407255060),(1926,8486511133003174191143),(1927,30527775260712291088408584),(1930,1035942826683719814),(1932,123709488275606),(1937,1013430327111753888),(1938,968374537145335967),(1947,136347764326487),(1950,26297272793355832021737497),(1951,257506036793989633953746829320),(1957,123709353992352),(1959,123709756727446),(1961,1135030266232430748),(1964,2040037),(1969,123709823328401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac46138ec30c59 0x208c17d88711676 0xdc580811d017e 0x25f41c388fb07aa) (w 0x38c07880e5004a 0x26f444581df0126 0x262400280271322 0x252400b80011266)) (q (w 0x96489884912e6 0x77c013caef15e1 0x256407a89bd1116 0x5c0028913004a) (w 0x96424800112e6 0x32044ac8b670511 0x1c2c4c88c590222 0x25cc4248949004a))) (q (q (w 0x12e2012c0170002 0x140c17d820f07a2 0x1234411804f11f6 0x3a7c39c8eb302ae) (w 0x514445897d03be 0x3d448980050152 0x5c012810712b2 0xde42489730002)) (q (w 0x24e07a80050e41 0x208c28182fb00a5 0x3d404987391d66 0x90c3c28d148127) (w 0x208c0278b3b07aa 0x3acc0ab80b911f6 0x3a7c0f78739024e 0x222c0ef809312fa)))) (q (q (q (w 0x3d401b8991137a 0x2124489810712b2 0x9400b800112e6 0x41f580308003) (w 0x64b98017004a 0x3c8c57f8e4b0bb1 0x2b0a00bc21b0dbe 0x36f2012c39501da)) (q (w 0xcd2018c8231dea 0x1145dc86ab0086 0x26c47a78006806f 0x24e02d81968087) (w 0x2440a9804f01fd 0xc64458031024e 0x169c037872312b1 0x264400280ed136a))) (q (q (w 0x212400089130052 0x1eac0188c7280df 0x256407a85a7137a 0x1bc435821307ae) (w 0x44898849000a 0x2642018c913053e 0x14044ac80290f82 0x274109886b0ca2)) (q (w 0x13fc17b814b19c6 0xc600089130062 0x2f4065406f86a2 0x1cfc3a4818b031a) (w 0xc543bd877d0e66 0x3b4030822f0ad2 0x11bc1634091872a 0x21ac048809d92fa))))) (q (q (q (q (w 0x222c0e882131046 0x1410383d7002e 0x264442489331312 0xc400089130052) (w 0x27200bc94900de 0x1bc00b89590cc6 0x244c00088491292 0xbcc02940178062)) (q (w 0x261436588fb089a 0x400b84ff171e 0x2e0c4c2406f9226 0x74c0ed86cb009e) (w 0x14dc08e80928123 0x2cdc10d86a31046 0x24447d85a71af6 0x8bc18a877d0e7e))) (q (q (w 0x2644435806f12fa 0x222c27f80310052 0x256407a89131bbe 0x212400080170a02) (w 0xc41098aec8063 0x5e0008913002e 0xc62bc807f0679 0x1ce427682e906e9)) (q (w 0x25641b98bb10c4a 0x5c00086570062 0xc617689491092 0x22a037c1870001) (w 0x1bc260842f089a 0x417680310746 0x5c435838b07d6 0x25245148ba88063)))) (q (q (q (w 0x1bc4ac40919092 0x21ac018897d0122 0x1202018c017000a 0x246000806f8af6) (w 0xbe434a86731c8d 0x169c41185051a42 0x3d4390873905d2 0x14176809112b2)) (q (w 0x252442480170002 0x2eac11a40938062 0x6544ac80f50826 0x5c0008849000a) (w 0x391c3288448813b 0x348417c86110bc2 0x10bc41189850a0a 0x2ec439c82e90b4e))) (q (q (w 0xe3404889590826 0x24c4be809d1322 0x5c00080050062 0x2562018c9491092) (w 0x119c0004027804e 0x3c6408e80248127 0x3b401380931322 0x4002886b0146)) (q (w 0x25240188061002e 0x1eb425940259092 0x381c5ca8823000e 0x7cc2d38bbb02ee) (w 0x9c4be81d1005e 0x2444ac80f50cc6 0x144a48031004a 0x9642480170002)))))) (q (q (q (q (q (w 0x2614235844d04f9 0x9400084ff171e 0x5c1f58360804f 0x10c19880748063) (w 0x333c0d28e8f001e 0x17fc2288031089a 0x52c01385a70902 0x4012850109fe)) (q (w 0x9617a80c68003 0x5c1f5834b0001 0x5e06d81588003 0x9c2013c037039d) (w 0x16dc07440318216 0x26b435184a2806f 0x9a021c5bb07ca 0x4e47a782010306))) (q (q (w 0x9e0e58045199e 0x2562022c9b90001 0x18c44be40918222 0x145407c821f0127) (w 0x244c4a4886b0122 0x8f401880168123 0x93200bc5070f6e 0x2982018c089010e)) (q (w 0x334349815f097a 0x2c0a043c21509fa 0x208a018c05f0062 0x59c0b48031010e) (w 0x2624529818b010a 0x1d243bd87631266 0x7641ca88cf0efa 0x277c2f283ce8063)))) (q (q (q (w 0xc407185e70d32 0x315454e888b000e 0x25f43368cbd1a4e 0x40028507002e) (w 0x5e4c8897310d6 0x269c4be861f0071 0x2444c8801712b2 0x21ac47d808b008a)) (q (w 0x41a089131292 0xd0400040179226 0x269c154897c8063 0x2564018808b1372) (w 0x8644c88b5707ae 0x448980171b0a 0x5e400bc94910d6 0x1384783403192e6))) (q (q (w 0x46418474810b 0x31c34385f0810f 0x208c001803d048a 0x23dc272899f04ca) (w 0xc1425b84bf0b8e 0xa5c5e38593033e 0x145198e0300e6 0x305462c86d50002)) (q (w 0xfc201ecb670cae 0xb8c272805f020a 0x1bec03e845e80e7 0x1aa43538cc90a72) (w 0x12dc25885f50616 0x316409c82d3000e 0xabc2e18b670cae 0x30dc2e188bf007a))))) (q (q (q (q (w 0x320c47d81f107d6 0x10ac4be8a910002 0xe2c4b98949010e 0xc44ac80f9002e) (w 0x5c4b98e8710d6 0xefc20486f68063 0x19b46d689590a86 0x25cc0f880310222)) (q (w 0x5c743801710d6 0xf601882ef12e6 0x256415f80f90125 0xc44a4886b0222) (w 0x5c4b98e87007a 0xf621780868063 0x3c6401840918062 0xc2049c0010272))) (q (q (w 0xa543cf409d8446 0xefc44581d5096e 0x34401388230b22 0x120434e86a70cb6) (w 0x2df422685a711fe 0x3e4215897d013a 0x4e47a7809312b2 0x2614641861511f6)) (q (w 0xc4435838b1292 0x9e00b80910002 0x17c1718dd112f9 0x1244411860f0c3e) (w 0xc4048802711fe 0x44a480170716 0xd0413e401790d6 0x9e4c280011226)))) (q (q (q (w 0xf9c03b82af050d 0xc62138cd30b86 0x93c38a82db04dd 0x19540b481670fd2) (w 0x178c0c5818d054a 0x105c3b187e10e92 0x2c3426b877b0efa 0xc44be822f0c26)) (q (w 0x1b8436a865d06f6 0xe2c1f589891266 0x256474380f9093a 0x222c5ed892102f2) (w 0x4e402180370622 0x7c404386cb11f6 0x21ac0028985004e 0x25cc000801708ca))) (q (q (w 0x1a9c5ed88c08063 0x113c6508dcb193e 0x5c01880378c52 0x1aac16740318002) (w 0x1de409c8cc9077e 0xb8c365822f11f6 0x244c4be838d03a2 0x12144c88d7b1046)) (q (w 0x169c47f800d1712 0x13fc00089850446 0xc4280895901f2 0x24d2006c86b002e) (w 0x340d9889709b2 0x400b803109fe 0x316464083aa801b 0x25ec2878064802f))))))) (q (q (q (q (q (q (w 0x1c2c27d89908063 0x25cc0138985001a 0xc1c5ab8e46804f 0x40068027041a) (w 0x289464d86f6804f 0x3a1c3368dad0a86 0x25cc02282ef001a 0x26f40064043804e)) (q (w 0x14bc6608032808b 0x25240218001000a 0xafc4be403392e6 0x46b689590066) (w 0x1144898027001a 0x25cc02289131d0e 0x5e00b800c808b 0x31542348a9d1241))) (q (q (w 0x3401385070cda 0x58a032c9130002 0x2c0c036804f0a36 0x208c1c089ed0c8a) (w 0x24dc187875f01c6 0x8bc66086310726 0x32f401c861f12fa 0x1403289591dde)) (q (w 0x3410580271312 0x244c00b89910002 0x25244b98043008a 0x46b68e86802f) (w 0xe600b8973001a 0x25f438582bf1321 0x9c01c89590066 0xf400bc01712e6)))) (q (q (q (w 0x31e416682628067 0x11542d28d0f1b66 0xc1c72383c10cde 0x3400080170066) (w 0x40138037004e 0x366e0847a8003 0x5e4a788c519c9 0x169403f8577000d)) (q (w 0xce07a8a44804f 0x101201bc0791d95 0x126c42b40399b82 0xaec48a403d8ca2) (w 0x115c2f8404386de 0x130432d82390702 0xf4408404581ea 0x30cc37889970736))) (q (q (w 0x89c3d087250fc2 0x6041e587c70f86 0x242c54c861119ca 0x21d411981a5008a) (w 0x241407a89030faa 0xdbc419890d0c5e 0x15644ec8dc10086 0xdbc5568908807b)) (q (w 0x37040028559007a 0x198c4a9403d8002 0x10e6e081ab12ee 0x1962fb86631439) (w 0x3542e584c91641 0x141c10383d70426 0x198c4a7406d8d66 0x198c479407f92d6))))) (q (q (q (q (w 0xfc0358062810f 0x21d450b8811121e 0x7440ef81f515ba 0xfe19185071b82) (w 0x2212031cc590589 0x26044bb88f5070e 0x3254275889480d7 0xb4c359850717e2)) (q (w 0x77c73440919b82 0x1b2c47988730127 0x2aac6e0803900d6 0xd0c031809101c6) (w 0x37047ac82d3001a 0x3600080c3007a 0x1a5a01cc2770311 0x196c35086db099a))) (q (q (w 0x8cc784877f05e6 0x2212035c6b10c66 0x23d44a989870faa 0x27636587548123) (w 0x38340ef8a9302ad 0x27436588ed10e6 0xd0c01c806b0122 0xe606180611b82)) (q (w 0x21f2035c08711d9 0x192043c9510126 0x30c01c80430d96 0x401e800d0ea2) (w 0xd0c03684aa801b 0x34201ccf591b82 0x37042d3830d07ee 0x20fc01c807e8087)))) (q (q (q (w 0x30c0068f590086 0x2252006c03d0002 0x39a201cc0cf065e 0x325448480e3007e) (w 0xb4c13480390906 0x242c48f85070d66 0x3448188331eb2 0x360008dc1007a)) (q (w 0x348a01ec48f11f9 0x219a01fc7c70e4a 0x10e4bb82371e1e 0x25fa032c0dd1929) (w 0x1b6587870b1cd2 0x1b44b58e69127d 0x120c64a80a501c6 0x9a403183bd0072))) (q (q (w 0x27647ac82d30ab2 0xfac6e085070d66 0x342411982c880db 0x23d44a98867008a) (w 0x1a9c02389b6808b 0x16ec5e080b106ce 0x2752023cc590466 0x9ec2f840918b7e)) (q (w 0x39b425884b719ba 0x13c023809104aa 0x1114390873902ae 0x19d4541834f008a) (w 0x9740c486570d1e 0x7dc2e083eb1b82 0x11619c855900da 0x1b2c023c70b130d)))))) (q (q (q (q (q (w 0x370419c8045007a 0x118c43340458b82 0x49c39288851a72 0x104c6728be10f8e) (w 0x25dc47a895301ea 0xe82048c1f71286 0x37c1848009027a 0x197c34b84b10b1a)) (q (w 0x8cc231828d034a 0x49c684400998b2 0x23b443e80c510be 0x1cb4256818c8127) (w 0x1741cd811f0e96 0x32408c8cf10f8e 0x2af47808ce50066 0x23ac43980ab10aa))) (q (q (w 0x24c07a86cb11e6 0xce405080910012 0xfac3578c5904ba 0x17742ac81f70b82) (w 0x1b2c01e40099b82 0x11c19c805d8b82 0x1b46e080450012 0x21427180ba8013)) (q (w 0x17c4039840f0526 0x1ccc3d2878f0fb6 0x1cf439f8741044e 0x18430a81571daa) (w 0x254c48d887d10be 0x34e2022c1f71276 0x18442e84030efa 0x114390873902ae)))) (q (q (q (w 0x195c1738381069e 0x1b40fb8dc10312 0xcac1de86330bbe 0xfac00482690646) (w 0x186464240458a5e 0x7dc0228b0f00c2 0x23aa022c00900da 0x370404886cb00d6)) (q (w 0x34022800900da 0x1ae00086af000a 0x2502039c0871275 0x25140198061155e) (w 0xef4173834f00e6 0x114004806d00d6 0x1ae0028001001a 0x1ac587870b0369))) (q (q (w 0x340368009008a 0x7a2004c0050002 0x1166e086af0456 0x25ac49f803f002d) (w 0x1144708b19129e 0x5e7ac806d0ab2 0x36201fc07f127d 0x2c124857f097e)) (q (w 0x19fc33986870006 0x2dd435189a1197e 0x9a4226832f16fa 0x169c58c80d10446) (w 0x5c01f84230372 0x1403680091eb2 0x400683eb1b82 0x212c2418ea08007))))) (q (q (q (q (w 0x156413480630072 0x370428389d905a6 0xce43a7400987d6 0x5e385884a8017) (w 0x3d644208a2d0835 0x2441d88390016 0x4002800d0006 0xd640d280748007)) (q (w 0x13bc56f840704d2 0x8cc2dd89fd1922 0x18f423280c31b82 0x26602869d0d32) (w 0x1f4420789010b8d 0x3a7c66385930e72 0x1f54472833909de 0x242c43a80f503be))) (q (q (w 0x1400a890d120a 0x276423280c31b82 0x18f460286990e4e 0x2e00080030012) (w 0x256c53584e912fd 0x16c400384f50e16 0x1b2c01e833909de 0x170400581f7008e)) (q (w 0x1c9c4ec8d691b82 0x1a745ee863d0d32 0x2e0008003180a 0x1e417c8bcb006d) (w 0x87413480410b7e 0x35ec67d8b7d0e02 0x30c03d84ff0b4e 0x2f7434c863d08ca)))) (q (q (q (w 0x360048c050d3a 0x103c003804f14e1 0x1ce426b85b102ae 0x23c4390833909de) (w 0x2941c686cb01ea 0x24244b6840d129e 0x3704002800b11c2 0x276423280c31ad2)) (q (w 0x1a745ee863d0d32 0xc0068009180a 0x5c41940098002 0x30c0068009107e) (w 0x400184651ad2 0x266e0866a8007 0xf5c0ad815d00c9 0x1acc28384231eb2))) (q (q (w 0x2392005cdc1038e 0x396448640098012 0x5602e8046801b 0xb4c1a480630132) (w 0xdac12e40179b82 0x18c45b9804718b2 0xb4c4a1895312ee 0x3d6400b80991b82)) (q (w 0xf6365803986ba 0x1c4d28c59048d 0x12241ac849d011a 0x2145df8135026e) (w 0x1e8451b80d30062 0x33043f180550412 0x8bc0718a4b101e 0xe4c55e86150836)))))))) (q (q (q (q (q (q (q (w 0x89447588f30c62 0x37041698133029a 0xe41ae8f590b82 0xf4532852f0656) (w 0x269c4334017802e 0x25dc111817d11c2 0x2c4a1896d12a6 0xc61ae8dc11eb2)) (q (w 0x162431880f910c5 0x1c49f840d129e 0x1abc62c825d0456 0x37041ae800b05a6) (w 0xb8c1df86268073 0x207c068886503da 0x25ac47f85a702fa 0xd24005800d12a2))) (q (q (w 0x37041ad8f5906ba 0x5f442a400d8072 0x299447888eb134e 0xe4470800d0d96) (w 0xd2400b800b0062 0x2df2005cdc106ba 0x542558d7b02b6 0x30141a4869d0012)) (q (w 0xc1ad800b1ad2 0x600280011b82 0x4001cf3712cd 0x259c09489a8800b) (w 0x13b41dc40098002 0x1b244b3400b8916 0x564c2800d8002 0x2ffc558835105dd)))) (q (q (q (w 0x9ac43585a3197a 0x844c8884911f6 0x28ba00bc00112ce 0xbbc3518c9501c6) (w 0x106437f897d15ce 0x168c784866d15ee 0x2524489801707a6 0x5e00a88490002)) (q (w 0x2ca018c001167d 0xfbc175800b0712 0x404b857b05f6 0x25cc3e580308017) (w 0xbba00bc015002e 0x26143a08af71b8a 0x21240fc86c90f8e 0x261201cc00112ce))) (q (q (w 0x25cc01ec6c90f96 0x5c4ac80310072 0x44a4891312ce 0xe62d1897c802f) (w 0xe540f58ed5045e 0x259c010899101da 0x21244a480610002 0xb5c354854c807f)) (q (w 0x2cec338825f07c2 0x1060fe83d307fe 0xfbc0ba81cd0165 0x1160fe83d305f6) (w 0xcfc01f886b0082 0x4bc47d811d002a 0x44b38849002e 0x2c1438f403f9226))))) (q (q (q (q (w 0x208c0b2855303ce 0x16b453c81cd0baa 0x10642480ed09da 0x373c42488011045) (w 0x21ac1ca804115fe 0xcfc03080150016 0x25cc4e580291322 0x4744a481a7007e)) (q (w 0x5c09788fb07a6 0x244c00089671092 0xfe4b783768017 0x5419f86630071) (w 0x4bc47d800b12b2 0x44b38949002e 0x244a005c9131092 0x294a00bc031067e))) (q (q (w 0x16c2f180eb08e6 0x15c3f0873f0e92 0xe543bd877d1daa 0x7ac09180ed062a) (w 0x259c4998005045e 0x5c4c288490002 0x11408e8f3e8073 0xbec41181f500b6)) (q (w 0x16c76a404185b2 0x2d8441180e303ea 0x3f45ed841d16f6 0x3c2420c8e5b0dfe) (w 0xe0459d8d150cea 0x21241e9804107fe 0x744be822f0c26 0xe443582df03fa)))) (q (q (q (w 0x2c489801d12fa 0xe600b89850062 0x7240538b3b0025 0x2fa45bd8e3d02e6) (w 0xbec101803f10d6 0x1d0475988230a06 0x256407a81f90f8e 0xf4c00580170072)) (q (w 0x259c42489130062 0x3a9c57b40138002 0x2c23289130026 0x32b457f40138062) (w 0x25bc4c840398652 0x3a44199403f8052 0x8c253899c8083 0xfe40ba8e3d0662))) (q (q (w 0x21ac02083ef008a 0x344c28ea7007e 0x272c27f803912b2 0xc41e9801312e6) (w 0x244c0d3800b08ca 0x26146c780168017 0x259c005888b1092 0x25f2006c0011292)) (q (w 0x19b41ea8b6d07ea 0x10e436688fb0b46 0x3400b8061132a 0x77c09489131292) (w 0x259c005888b1092 0x2bdc018400d8002 0x34489814b002a 0x4b432980188027)))))) (q (q (q (q (q (w 0x1f744cd80b70bc6 0x8bc39c87371446 0x2bdc1a880128033 0x3423280151d4e) (w 0xe54756400d9226 0x5e1a880168027 0x222c009c1290025 0x264400089670016)) (q (w 0x244c00689730052 0x8a43ae400b9092 0x14c458182790882 0x288c4cd87631bc6) (w 0x18439c87370e7a 0x32a45c34023845e 0x1b741d4825f0f5e 0xffc19986a10d4a))) (q (q (w 0x19b41ea86ff183e 0x21ac1098017002a 0x344b989130016 0x2e4898015197a) (w 0x25cc00587590029 0x64a005c913001a 0x360058e870002 0x2c4b9870b0005)) (q (w 0x27844e340038002 0x26004888a802f 0x25642bd83df04b1 0x259c47d812f09a2) (w 0xe3400188490002 0x10b201cc00b000a 0x33ba01fc3e50fee 0x28d462240418a0a)))) (q (q (q (w 0xbbc12d866d1a7e 0x380c0d286c9130a 0x44b386cd11f6 0xd7a022c5930006) (w 0x1e9432d898504a2 0x1cf470187cb0c9a 0x55c4be822711f6 0x3b47878eff1e16)) (q (w 0x44b3886b0146 0x164c0058005071a 0x21244a4804500c2 0x39ec01c40558006) (w 0x15401cc03f0082 0x164c001800b1092 0x261416189588083 0x1b24570897d044e))) (q (q (w 0x1840768f0f1dfe 0x1b3447d8e0313ca 0x25240228e650e72 0x104424888b0b26) (w 0x15600089670016 0x10401780091091 0x2482004c0050016 0x34b438082b10db6)) (q (w 0xfc41b483bf12fa 0x15ec690882305c6 0x21ac00480f512b2 0x1cfc3b1878f00aa) (w 0x222c0178e650e7a 0x164c02280610082 0x2124000894912ce 0x2c002838d0006))))) (q (q (q (q (w 0x222c01e88fa8013 0x28c07680131e16 0x2124000896710d6 0x2c002838d0006) (w 0x21242d78038807b 0xe601e80030016 0x1b3417784a511f5 0x264c21c843f130a)) (q (w 0xe4445802f0252 0x2124000894912ce 0x25f2020c0090016 0x10fc4c280231baa) (w 0x399436689930872 0xe4445802f0252 0x2c4b389890082 0x1442480011292))) (q (q (w 0x33bc44540098012 0x44b3886b0026 0x2477a8505000a 0x175a009c0031092) (w 0x4c1088a1f1cd6 0x3bd4030850505f2 0x25240018009009e 0x15ec4e840039092)) (q (w 0x4e0a580368013 0x8e2d7803f167d 0x8c445802f1d39 0xf4424800112ce) (w 0x25cc0058005071a 0x39ac0044005801a 0x2564006897306da 0xf400280e301ea)))) (q (q (q (w 0x3534001c8490006 0x244c002c00112ce 0x177454682968013 0x1a433a8b671346) (w 0x36b47248af91d8a 0x5a005cc4f0daa 0x3628a8a0f0b0e 0x9fc5fb870f1d89)) (q (w 0x1454507800b1466 0x259c3ef80088017 0x3aec74240098002 0x5e1008a491e96) (w 0x8e00183450061 0x183c30f87c512f9 0x19bc34986950ca2 0xda2017c2cb0046))) (q (q (w 0x168404d40379bae 0x63c2e940399cd6 0x24840348d830a4e 0x174470184f9051a) (w 0xdc4be86bd0072 0xe2c0188003002e 0xb8c4a4805f10d6 0x2e7400289130046)) (q (w 0x144a00bc00912e6 0x39ac427400b8016 0x1e7a01cc2171e96 0xaac307861f1be6) (w 0x13b46968b6f077e 0xe2c4a480230b56 0x543e5888b03ae 0x244c00489730062))))))) (q (q (q (q (q (q (w 0x5a002c86b000a 0x25f44d3895915fe 0x25cc01180050552 0x264443589490012) (w 0x5400080310016 0xe44b78958800b 0x2c4c880051046 0x25cc001800110d6)) (q (w 0xfa002c0310012 0xd8c2f540158b5e 0x17c171803712fa 0xe344a4802312ce) (w 0x244c00082c11322 0x8345cc80310682 0xc0048973000a 0x5c7b18822802f))) (q (q (w 0x5e00489730006 0x89c32d8af306bd 0xfc43cf897d0f16 0x17c17181e1006e) (w 0xb044c8838d0046 0xc1a08913041a 0x25642a980151116 0xefc00089490af6)) (q (w 0xab430786fd1a5a 0x15fc7358e030ce6 0x5c72384ed0062 0xf60048973000a) (w 0xf441182f5005d 0x256473584ed1c06 0x154c2bd857f1c8e 0x25240188005002e)))) (q (q (q (w 0x16011800912e6 0x5e4c880291225 0x1f1a014c15d0005 0x151428e8701192e) (w 0x2d0c2c880f9081e 0x7431a842712b2 0x17442a9886b0716 0x244b9800509fe)) (q (w 0x1e2c2078c4a805f 0x1bf430783f10a52 0x34b43398497077e 0x25f427f85d115fe) (w 0xefc142872e807b 0xfe4ac80f90ef2 0xbc4be822f007a 0xe2c0ea89670052))) (q (q (w 0x244c17180310016 0x36c444580230432 0xc002800110d6 0xc0b0800912e6) (w 0x5741b6803e8017 0xe2c0ea8967045e 0xb8c000800b1cd6 0x222c01182191226)) (q (w 0x244b980051b62 0x139a014c00310d6 0x25f431a841f0552 0x2c73585ab0052) (w 0x25cc00284ff0002 0x1e0c3ad400b8012 0x339c2d586350552 0x261430982748053))))) (q (q (q (q (w 0xefc38b828500a2 0x244c17183f10786 0x62c04481670682 0x1d8c3a4878b031a) (w 0xc5c3bd877d1446 0xa44be822f01ee 0xe5425b80f90062 0x2644735855312b2)) (q (w 0x31446738a07015a 0x262449981d50016 0x222c23280230002 0x25cc00180051b62) (w 0x1ffa005c86b0012 0x3344098811b0092 0x2d9473584bf096e 0xe4279884f18a2))) (q (q (w 0x2c4118077042e 0x146d884ff08ca 0x2e00489730006 0x8346ed8e4d19cd) (w 0x244b980050016 0x2de441e40038006 0x262128968800b 0x3704486834311e9)) (q (w 0x8e31c89508017 0xc00081411299 0xc0008aca8053 0xc004870b005f) (w 0x14140cd40318002 0xe3401b82e31036 0xde00080030012 0x18401b8eff10c1)))) (q (q (q (w 0x2764319895f045e 0x2534018895d005e 0xa601480010006 0x25340148e0f1279) (w 0x2b02014c0010006 0x23ba018c0030002 0xc00080310672 0x164425b87808063)) (q (w 0x152400a87870d42 0x7740fd40378c9a 0x79440d803710fe 0x534398806104d2) (w 0xfac01880f5084a 0x14540178379071a 0x400180090052 0x11dc5638e26806f))) (q (q (w 0x257c34c84d7081e 0x18f427f86390da6 0xe341bc8037127a 0xa407a8031005e) (w 0x370400089610012 0x40bd40298006 0xce474d402f8006 0xc600180291b82)) (q (w 0xde65c86a115a1 0xa40018dc11d35 0xfec5a980068073 0x1efa01ecf4b1d76) (w 0xc8c005403f8e16 0x250a005c0030072 0xed401640419c1e 0x195c0018587174a)))))) (q (q (q (q (q (w 0x48c00c8154805b 0x5b44e44019845e 0xa4364800a808b 0x1c62780468017) (w 0xe41f28d490a92 0x1260018dc10016 0x3424433802d008d 0x25dc02488850252)) (q (w 0x370400580310052 0x34023402d8006 0x254c0168f0f10ce 0x18401c80031b82) (w 0xa4364800b0062 0x247439c8e64801b 0xe344338015110a 0x10c4bb88e11e1e))) (q (q (w 0x37044a9896d02da 0x2c00180390052 0x1b24006803100c2 0x159c019400d8052) (w 0x22140ee8f3c805b 0x37044b68867002a 0x1c2c1c680390006 0x340148377005a)) (q (w 0x1b24018800b00c2 0x1044a9400d8052 0x1c2c3dd402d9b82 0xbe0058001005e) (w 0x81442e8b391e1d 0x2c018803d1ab2 0xce0018e0f001a 0x3b470f87771619)))) (q (q (q (w 0x2e347318816807b 0x21742bd891d0e72 0xcc43d83c9007a 0x27646dc88e1071a) (w 0x5340228e0f127e 0x3400580310052 0xce01780030072 0xb6c51187dd0951)) (q (w 0x3cfc39c859b0b32 0x184c1178bed0032 0x293a00cc1dd0252 0x2d0c23f88190422) (w 0x1a6c00c804f00b6 0xe3443e812903ba 0x8bc34c87bb0c9a 0x13fc01186d313ae))) (q (q (w 0x246c5ad893b129e 0x4016802f0066 0xc01c80310052 0x250a00cc00d0016) (w 0x340018dc10d92 0x190c69240238052 0xe46e080230c7a 0x2c01483770e16)) (q (w 0x1342011c0030032 0x53443d83c903ba 0x25da017c377071a 0x221431c85c9045e) (w 0x8c01786c91b82 0x641bb80f5071a 0xc0188029001a 0x1b34002400b8016))))) (q (q (q (q (w 0x3a006c0010016 0x1b2400240199726 0xa6000800b0047 0x370442180010045) (w 0x23d2000c00b0006 0xd240018dc10052 0x6001800d0002 0x50a001cdc11c15)) (q (w 0x2bc000400b8b72 0x3627c83e88003 0xf8a011c45b001d 0xa600389db0b4a) (w 0x1a017c5830969 0x15241f28b451a5a 0xaac5b740318b5e 0xce15484ed0b56))) (q (q (w 0x14447a5837f000d 0xd5201cc2170a0a 0x4180403d8002 0xdc476882970083) (w 0x176c3b587ad0502 0x11e2021c0010d7e 0x422940458002 0x2bc0b68990808f)) (q (w 0x13e08a82708093 0x14600084af0091 0x64a02ac001095d 0x15e057899100a2) (w 0x176000839f113d 0x12402b805102f5 0x1465d3883c8093 0x244a02bc0af1091)))) (q (q (q (w 0x41a34063815e 0x13e000804e80cb 0x244a035c70b0091 0x2bc4b9806b08f2) (w 0x17f40c2406b8002 0x38a442289351e2a 0xcb4021829d06ca 0x141c00e823b05da)) (q (w 0x2bc4b3806b009e 0x114489401d8002 0x76366801c8087 0x9e5908f4f004d) (w 0x12c36d85b10e09 0x1b2c4c2823d0cda 0x2bc4b3801d0646 0x51c007401d8d9a))) (q (q (w 0x1824013804f027e 0x2bc00e88fb12ce 0x2bc47d80c10092 0x26143648001003a) (w 0x2bc00e88fb0056 0x4200401d8002 0x767ac801c804f 0x126000857b02e1)) (q (w 0x153a025c0011319 0x402880550e16 0x21241a68912809f 0x40278051815e) (w 0x402880af0fbe 0x26442578966809f 0x1ae385805186ee 0x744ac80451226))))))))) (q (q (q (q (q (q (q (q (w 0x1ac4ac406d8002 0x1ae00080af003a 0x154c2ae8a0d1321 0x222a039c01d12b2) (w 0x7d40ef88231126 0x334c3b1826c80ef 0x16c55b87850e7a 0xbec179882318e6)) (q (w 0x1c0203fc10105b2 0x208c36d805b15aa 0xf9c2818bdb0f0a 0x222c093807f00a6) (w 0xe9403b8101137a 0x342029cabf0002 0x13942e38593183e 0xefc3ed88711046))) (q (q (w 0x49c58087730e82 0xe9403b89bd1116 0x2afc000894900c2 0xe94039810100a6) (w 0x13c036806b1226 0x14e00080af11f6 0x2562035c6a7021d 0x1c2c000801d00a2)) (q (w 0x8ec172898480a3 0x74596821f044e 0x4bc168406d8002 0x367c641407392ce) (w 0x744ac81eb00e6 0x13c47d805310d6 0x30f45784073815e 0x1b44c8804500ef)))) (q (q (q (w 0x14448980731292 0x14c4358e3f03d6 0x744ac804f029a 0x297a022c0af11f6) (w 0x7452f404f8002 0x12bc2a740518002 0x1b3c0288377000a 0xff2028c0450002)) (q (w 0x2da42188e11078a 0x112029c0010d7e 0x27aa036c00106aa 0x144022806d0f92) (w 0x18e402240518002 0x12dc73680d680db 0xe9c1d980370be2 0x256c0c4805d0636))) (q (q (w 0x18cc2e085df137e 0x2eb202ec001003a 0x12bc76b4073881e 0x1741bb80091b82) (w 0x184039405d8002 0x17c42a98acd15ba 0xdc1d983a708a6 0x23f40c486570636)) (q (w 0x1b402e88ed11d6 0x18cc028814d003a 0x290201bc001008a 0x1c2c33540518ce6) (w 0x43e4405d9b82 0x1b402e803680db 0xdc0368a9b008a 0xddc0044037808a))))) (q (q (q (q (w 0x19c038800e8013 0x1760578958808b 0xc82038c001075d 0x408940738002) (w 0x216000810280ff 0xc72043c0010211 0x408a40898002 0x246000831e811b)) (q (w 0x1ad2049c0010605 0x435d40978002 0x26e00086c08133 0xbfa04ec0010d7d) (w 0x411f40a78002 0x2ae00087688153 0x1ec2058c00114c5 0x440640b38002))) (q (q (w 0x2e600080e0816f 0x21ba05dc00110a1 0x404140bd8002 0x2fe000816e8107) (w 0x22ea060c0011161 0x429640c58002 0x32e000833a8193 0x237a066c001118d)) (q (w 0x44c740cf8002 0x35600089ae81a7 0xa8a06bc00107e5 0x401540d98002) (w 0x36e0008e1c8057 0xec206ec0010a9d 0x43b540e18002 0x3a6000873a81cb)))) (q (q (q (w 0x432075c00106a5 0x400d40ed8002 0x3c600086ac8037 0x8ea07ac0011639) (w 0x41a640f78002 0x7e000801e81f3 0x111a07fc0010321 0x414141018002)) (q (w 0x41600084588207 0xa9a083c0010929 0x2bc4b940018002 0x42e03688328213) (w 0xdc4b68dc10211 0x187c01940378d96 0xdc01e86cb130a 0x370402b4033815e))) (q (q (w 0xce36580331086 0x53444080a50bf5 0x196402081ba814b 0x1eb414087a7052e) (w 0x2744c285db01ca 0x3d6436580af01ee 0x2a432d806a8083 0x14e31a823300a6)) (q (w 0x5347ac82fd0081 0x34a019c03307d6 0xcc09d40419c0e 0x10e05780428067) (w 0x1414545801b1bed 0x31cc0728c828037 0x3d6405789130b4e 0xce09d8033006e)))))) (q (q (q (q (q (w 0x23ea01bc06d11c9 0xce01980af1eb2 0x1ae41c80db1291 0x212204ec8e11321) (w 0x2428940a98216 0x1a444b340098f76 0x36e07f803281a7 0x396057804b12b1)) (q (w 0x367200ec033003a 0x264202dc05b186a 0xcd202ac0af00aa 0x182402a40f7966a) (w 0xae410e410b815e 0x1ec31a84ff1af6 0x436019844d0196 0x12cc71f807710d5))) (q (q (w 0x15400f82e31046 0x212400e844d0b4e 0xac057810b0196 0x38fa03bc0db0066) (w 0xcc05380e30002 0xfc437385188003 0x1ce439f89e50f1e 0x15400f807715e2)) (q (w 0x1134000884901b6 0x2bc019810b0196 0x14c0864055803a 0x90412580f680a7) (w 0x1d8c1b28701154e 0x15430a873d077e 0x14c4a4807715e2 0x169c22688490002)))) (q (q (q (w 0x36c053810b0196 0x261400e801f07d6 0x3d6405780330056 0xac39785968003) (w 0xcc02580010066 0x7607c80568003 0x2bc015c0271225 0xcc02580010066)) (q (w 0x214046800e8003 0x40c005800e8067 0x27147a981a08017 0x15638580dc80a7) (w 0x25f203bc03d1071 0x20c6454085815e 0x244a041c0010a0e 0x2bc05480f9007a))) (q (q (w 0x2cc43538022811b 0x18a46a3844f11a2 0x28142ea402389fe 0x2b5c39c84df13ca) (w 0x2a6209806102aa 0x256471f8567051d 0x302a06dc86b029a 0x19442440e38a36)) (q (w 0x3de01e883280cb 0x19201bc6cd006d 0x40424065808e 0x1960578064810b) (w 0x2bc085c1110009 0x37a086c0dd0042 0x40437d8007019a 0x264083810518b2))))) (q (q (q (q (w 0x17e42ee83eb0133 0x1c2da80ce819b 0x313c05d83c5005e 0x259c0668990805f) (w 0x259c4c880bd0002 0x2f404c40bb815e 0x264401080ba8133 0x2f638580bb815e)) (q (w 0x1241b68b9d00d1 0x302024c57b00fe 0x24c52b406981fa 0xcc00785270bce) (w 0x1bac034803b0136 0x1b8428080c50a0e 0x1ec084403b92ce 0x1a60578967017a))) (q (q (w 0x1a5c16a80f3018d 0x1e400982f9149a 0x427f814b043a 0x69413380748027) (w 0x2b7c1198e071426 0x17fc6bd84510026 0x169c0a584ff0902 0x1a438581090002)) (q (w 0x17e42ee83eb0076 0x1940a680bb0dc2 0x4e00080af12ce 0x70424b802901d5) (w 0x169c42284d30916 0x42838e290066 0x141c078848305a6 0x1b842fc85dd0136)))) (q (q (q (w 0x2f408480130176 0xa600080af12ce 0x1ce43ee81c51511 0xee09384131ace) (w 0x19cc2df86690d25 0x34845dd8e4706ca 0x208c108850505f2 0x2141f581a70076)) (q (w 0x2ec47d85a70dc2 0x4c4a4806512ce 0x424057802900ba 0x2a01dc001017a) (w 0x1c33980511342 0x2e40bb87f70082 0x4242d3803b1116 0x2e0578967017a))) (q (q (w 0x2f8406c81210ead 0x38fc08c856700b2 0x2c43580a301b6 0x1844014805d0826) (w 0x2bc47d80131292 0x2ec0508065029a 0x1c2c084400b810a 0x2c2fc872e8027)) (q (w 0x41c743400b81fe 0x2614217866d0212 0x394405789670016 0x2e02380ff015e) (w 0xa62e78bd515fd 0x2e023800b0085 0x43406e8d6300ed 0x106027805c8077))))))) (q (q (q (q (q (q (w 0x10401d801300c5 0x301403b4013803a 0x4e020809b0026 0x11c434980fb09b9) (w 0x26842df80b30cd2 0x36c46968673092e 0x16ac27f80f90072 0x2c07480e1000e)) (q (w 0x32c076885b0002 0x4e00980af00d6 0x4c41c8c0500ad 0x2fa009c0410136) (w 0x4ea00ec00b0002 0x4c01cc01d0a5e 0x18ec0578e0f11f6 0x264201dc09b015e))) (q (q (w 0x2bc3858e0f01aa 0x383c01540438076 0xac021863a8057 0xee04d803b015e) (w 0x40058021017d 0x4c53e8b0f0043 0xec0578949127e 0x14047078b3e8077)) (q (w 0xadc03940438076 0xbd433986930566 0x39ac4e88e0315fe 0x12c053809b06da) (w 0x39ac4e8404789fe 0x13e000841d086e 0x39ac37d82b503c5 0xf7451980890122)))) (q (q (q (w 0x2c9c014807d13a2 0x11c0198067009e 0x124018821d015e 0x29c009814d015a) (w 0xfac01d80430096 0x4c057802a8027 0x2fec01640138086 0xa600980af1292)) (q (w 0xa402580af1291 0x3d449d40138026 0x152009c01300ba 0xf408487df0216) (w 0x1404c80548053 0x37042ee88430d92 0xfac014883f1092 0x16ec02940298002))) (q (q (w 0xa605780288057 0x2bc065804b1091 0x2c3ef80be805b 0xfc05f40318002) (w 0xfe00580010077 0x25cc0528dc11e19 0x18401f804391e2 0xea023c00b0026)) (q (w 0xee000800b0192 0x23c4366809512b9 0x2bc0a684650076 0x10a01dc0130052) (w 0x2bc03080470042 0x8600580290026 0x23c44b9802b163d 0xec010802f007e))))) (q (q (q (q (w 0xa40098465015e 0xae02589728043 0x2bc015804b0061 0x234010c0290042) (w 0xdc728801c8053 0x25ca00ec0af003a 0xa4057801d0256 0x12c489401d8042)) (q (w 0x74013c0af004e 0xe4020401d8042 0x6fc29780be8043 0x1744a7802114ce) (w 0x760058001003a 0x125c275803d0c59 0xd9400381bd122e 0x15dc2b580330032))) (q (q (w 0x8ac24083d71c52 0x2bc00285071e32 0x66000800b0136 0x86297803d167d) (w 0x2bc01080031091 0x4c23280410032 0xd92001c02d003a 0xf5c0418577037a)) (q (w 0x6678c85a70902 0x6447786cb01a5 0x381200cc465029a 0x6436688fb1b82) (w 0x2bc08b4019815e 0x7400180130032 0x8616c84208033 0x2bfc17a89170595)))) (q (q (q (w 0x2c8c24083d7043a 0x2c025806f089a 0xae02585ea8053 0x97c1928021090d) (w 0x1a843518ae90496 0x1c0c4ef80070b26 0x34fc33680a71a5a 0x1a2c41140218016)) (q (w 0x15ec0388d2100e6 0x25f430d809b00fe 0x1ca016c0010016 0xacc15b82610066) (w 0xb642108693000e 0xb4435838f07e2 0x7c0538b6f0d42 0x35c04e804b0136))) (q (q (w 0x34fc006866d0b82 0xcbc0268032805b 0xc9404080730496 0xb6415a8a211936) (w 0x6dc2108439013e 0xb42c98e6b0706 0x841df83dd1466 0x1d344cd87630f1e)) (q (w 0x2fb439b873d0e7e 0x19b43e5888b0252 0x186c01489670056 0x26c02580af12fa) (w 0xc030814d08ca 0x29c00e83eb0026 0x40058019003e 0x62001c01901ca)))))) (q (q (q (q (q (w 0x422001c003004e 0x4e0058001017e 0x177200cc5150005 0x37404c81070cda) (w 0x244c4b380130e16 0x1f7c00080af12e6 0x7605789731226 0x2d404780450049)) (q (w 0x35ec1328f25043a 0x1ec22681c30516 0x2bc27f80d50046 0x333c00780cb014e) (w 0x2c00e85a71812 0x19b431483b6801f 0x175a010c4ff050a 0x8e1068cf9001a))) (q (q (w 0x2bc4c880ab0455 0x10d42bf8dc2804b 0xd9438084f90206 0x9e00080190b4e) (w 0x169c00783ed0115 0x1ca007c0af003a 0x1b7404385bf0776 0x38c38183270d4a)) (q (w 0x94c4c2866d16de 0x1e34113876104e6 0x69c1e383f10f3e 0x23ec370897d0c36) (w 0xb8c007894900be 0xe3c47f882303da 0x244c2d3802310d6 0x2c00e8025015e)))) (q (q (q (w 0x13e40a440238002 0x4d46628a491e9e 0x2bc23e80231116 0x7401286e10b4e) (w 0x8e00582fd0032 0x39c3af824f154d 0x1b945d68a890462 0x186c20986e7070a)) (q (w 0xa6001800b00c2 0x1e2c4f287dd12a9 0x208c171802907e2 0x24cc4c489850966) (w 0x18406d82990b4e 0xc01280af12fa 0xa600080190016 0x11547238dc3000d))) (q (q (w 0x40c21a8b350a7a 0x19b45b7800d1342 0x9c1df80291a7e 0x380c424806101b6) (w 0x94011801f0196 0x742d3897d1226 0x64057800f1292 0x2cfc003c00b0002)) (q (w 0x165c010872e801f 0x3c003801d1292 0x192421d4021815e 0x127c4f287a51666) (w 0x3a8c56b87390e7a 0x36c00a888b0252 0x186c065884900c2 0x7c01084650826))))) (q (q (q (q (w 0x1c2cb8009001e 0x26244be8933003a 0x6400080af1226 0x2972003c0030016) (w 0x14ec0e88553023a 0x108c006830d0ba2 0xc0308097180a 0x15441f40098016)) (q (w 0x3405f84aa801b 0x2c297803d1b82 0x177404c804b0002 0x3600080071b82) (w 0x1c29780bf01ed 0x2c000800d1212 0xb8c077805a801b 0x33bc0ff881f10ca))) (q (q (w 0x94c03085fb1106 0x23cc4a0884116ee 0xc0e8860f007a 0x33aa007c0010016) (w 0x1ea441088850e82 0x219c559821103fe 0x18400489250872 0x1b2c42189430826)) (q (w 0x173c007803d1b82 0x30142d3830d0372 0x2c04b86d30096 0x2e4440740158006) (w 0x2d0410887a90dca 0x249421c88551566 0x23ac55e80610012 0xefc00780150162)))) (q (q (q (w 0x34400881d10b9e 0x17746028099061a 0x12c2d381b91b82 0x25c00686d30c1e) (w 0x4001800b000e 0x24340258e588013 0x260038dc10012 0x301401a400d8276)) (q (w 0x25c367800512be 0xc00580070012 0x23d2000c6c90002 0x370400680010096) (w 0x161f58001800e 0x4a003c0f90001 0x2bc4c287590d9a 0x119406180570d96))) (q (q (w 0x2004c0070002 0x1b402b400d80da 0x4a003c0070002 0x2bc00383231ca2) (w 0x393a007c00100da 0x49c1ce80a90966 0x26f4639888b05e6 0x2bc4a4861b000e)) (q (w 0x84c2d380850012 0x4001800b001e 0x222c1ec801a8007 0x36c0f381d31046) (w 0x5c2d3800310d6 0x25240038061001e 0x40428009015e 0xe002800b0032)))))))) (w 0x3400186cd0b2d 0x405780b68007 0xd0006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,Z1659,Z2630⟩,⟨⟨Z192,Z3972,Z192,Z192⟩,(R u92 Z1030 92),(R Z1870 u108 108),(R u120 Z2888 120)⟩,⟨⟨Z492,Z4066,Z492,Z492⟩,(R u121 Z1268 121),Z2055,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,Z2371,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,Z826,Z1751,Z2675⟩,⟨⟨(R Z323 u5 5),Z4001,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1082 21),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z515,Z4084,Z515,Z515⟩,Z1339,Z2161,Z3331⟩,⟨Z721,Z1536,(R u127 Z2411 127),Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3932,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,Z1774,(R u120 Z2692 120)⟩,⟨⟨Z396,Z4028,Z396,Z396⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R u121 Z2982 121)⟩,⟨⟨Z555,Z4106,Z555,Z555⟩,(R u92 Z1426 92),(R u101 Z2304 101),Z3439⟩,⟨Z762,Z1554,Z2435,Z3710⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,Z982,Z1815,(R u120 Z2795 120)⟩,⟨⟨Z455,Z4047,Z455,Z455⟩,Z1194,Z2016,Z3158⟩,⟨⟨(R u92 Z608 92),Z4126,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1443 92),Z2343,Z3510⟩,⟨Z785,Z1596,(R (R Z2562 u49 49) u58 58),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123)⟩,⟨⟨Z261,Z3976,Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2897 120)⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,(R Z1282 u81 81),(R u121 Z2096 121),(R u64 Z3277 64)⟩,⟨⟨Z693,Z4156,Z693,Z693⟩,Z1511,Z2375,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,Z1755,(R u120 Z2679 120)⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R u92 Z1368 92),(R Z2167 u108 108),Z3351⟩,⟨Z735,Z1540,Z2415,Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3937,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z933 u81 81),Z1796,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z559,Z4111,Z559,Z559⟩,(R u92 Z1430 92),(R u101 Z2316 101),Z3456⟩,⟨Z771,Z1561,Z2463,Z3716⟩⟩,⟨⟨⟨Z176,Z3955,Z176,Z176⟩,Z989,(R Z1840 u44 44),Z2804⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,Z1216,Z2042,Z3178⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1447,Z2353,Z3517⟩,⟨Z789,Z1600,(R Z2567 u58 58),Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z818,Z1724,Z2650⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2109 121),Z3317⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,Z1517,Z2380,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,Z899,Z1760,Z2683⟩,⟨⟨(R Z347 u69 69),Z4020,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u121 Z2974 121)⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,(R u92 Z1375 92),(R (R Z2192 u41 41) u44 44),Z3384⟩,⟨Z744,Z1544,(R u127 Z2420 127),Z3666⟩⟩,⟨⟨⟨Z147,Z3943,Z147,Z147⟩,Z944,Z1800,Z2753⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u92 Z3093 92)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4116,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1434 92),Z2325,Z3463⟩,⟨Z777,Z1584,(R (R Z2482 u108 108) u128 128),Z3759⟩⟩,⟨⟨⟨Z180,Z3964,Z180,Z180⟩,(R Z1013 u28 28),Z1847,(R u120 Z2839 120)⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,Z1222,(R u120 Z2047 120),(R Z3206 u128 128)⟩,⟨⟨(R Z640 u5 5),Z4136,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1481 85),Z2361,Z3545⟩,⟨Z793,(R Z1627 u28 28),Z2590,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,Z822,Z1734,Z2662⟩,⟨⟨Z293,Z3993,Z293,Z293⟩,Z1076,(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,(R u92 Z1317 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322⟩,⟨Z713,Z1529,Z2395,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3928,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,Z1765,Z2687⟩,⟨⟨Z365,Z4024,Z365,Z365⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u121 Z2978 121)⟩,⟨⟨Z548,Z4100,Z548,Z548⟩,(R u92 Z1422 92),(R (R Z2220 u108 108) u123 123),Z3433⟩,⟨Z751,Z1549,Z2426,Z3694⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,Z969,Z1810,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z443 65),Z4042,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨⟨(R u92 Z594 92),Z4121,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1438 92),Z2335,Z3495⟩,⟨Z781,(R u127 Z1589 127),(R (R Z2487 u108 108) u128 128),Z3763⟩⟩,⟨⟨⟨Z186,Z3968,Z186,Z186⟩,(R u92 Z1024 92),(R Z1866 u108 108),(R u127 Z2849 127)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,(R u120 Z1227 120),(R u120 Z2051 120),(R u127 Z3253 127)⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,(R u85 Z1488 85),Z2367,Z3566⟩,⟨Z797,(R u92 Z1643 92),Z2594,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3892,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨Z193,Z3973,Z193,Z193⟩,(R u92 Z1032 92),(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨⟨Z495,Z4067,Z495,Z495⟩,(R u121 Z1271 121),(R u120 Z2056 120),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,Z2372,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u1 Z836 1) 21),Z1752,Z2676⟩,⟨⟨Z331,Z4003,Z331,Z331⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨⟨Z516,Z4085,Z516,Z516⟩,Z1341,(R Z2164 u108 108),Z3337⟩,⟨Z722,Z1537,Z2412,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,Z1775,Z2693⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R u21 Z1132 21),Z1957,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,(R u92 Z1427 92),(R u101 Z2307 101),Z3445⟩,⟨Z763,Z1556,(R u64 Z2443 64),Z3712⟩⟩,⟨⟨⟨Z164,Z3952,Z164,Z164⟩,(R Z983 u81 81),Z1817,Z2796⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,Z1199,Z2022,(R u64 Z3172 64)⟩,⟨⟨(R Z613 u108 108),Z4127,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u92 Z1444 92),Z2345,Z3512⟩,⟨Z786,(R u127 Z1597 127),(R (R Z2563 u49 49) u58 58),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z815,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123)⟩,⟨⟨(R Z270 u5 5),Z3978,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u120 Z2898 120)⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,Z1288,(R u121 Z2100 121),(R u64 Z3280 64)⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,Z1512,Z2376,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z896,Z1756,(R u120 Z2680 120)⟩,⟨⟨Z336,Z4017,Z336,Z336⟩,(R u85 Z1105 85),(R u37 Z1912 37),(R u121 Z2944 121)⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,(R u92 Z1370 92),Z2168,Z3372⟩,⟨Z736,Z1541,(R u127 Z2416 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,(R u92 Z1431 92),(R u101 Z2317 101),Z3458⟩,⟨Z772,Z1565,Z2465,Z3746⟩⟩,⟨⟨⟨Z177,Z3958,Z177,Z177⟩,Z990,(R Z1842 u44 44),Z2806⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,(R (R Z1470 u25 25) u61 61),Z2356,Z3519⟩,⟨Z790,Z1606,Z2583,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3904,(R u1 Z36 1),(R u1 Z36 1)⟩,Z819,Z1726,Z2651⟩,⟨⟨Z288,Z3985,Z288,Z288⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z504,Z4076,Z504,Z504⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2112,Z3318⟩,⟨Z706,Z1518,Z2382,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3925,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,Z1761,(R u120 Z2684 120)⟩,⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u121 Z2975 121)⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,Z1384,Z2214,Z3395⟩,⟨Z746,Z1545,Z2421,Z3668⟩⟩,⟨⟨⟨Z149,Z3944,Z149,Z149⟩,Z945,Z1801,Z2770⟩,⟨⟨(R u65 Z437 65),Z4039,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4117,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1435 92),Z2329,Z3465⟩,⟨Z778,Z1585,(R (R Z2484 u108 108) u128 128),Z3760⟩⟩,⟨⟨⟨Z182,Z3965,Z182,Z182⟩,(R Z1014 u28 28),Z1851,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z474,Z4057,Z474,Z474⟩,(R u120 Z1223 120),Z2048,(R Z3207 u128 128)⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,(R u85 Z1482 85),Z2362,Z3546⟩,⟨Z794,(R u92 Z1633 92),Z2591,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3908,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1735,Z2663⟩,⟨⟨(R Z294 u69 69),Z3995,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨Z510,Z4081,Z510,Z510⟩,(R u92 Z1325 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3325⟩,⟨Z718,Z1530,Z2400,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3929,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1770,Z2689⟩,⟨⟨Z366,Z4025,Z366,Z366⟩,Z1128,(R u101 Z1938 101),(R u121 Z2979 121)⟩,⟨⟨Z550,Z4103,Z550,Z550⟩,(R u92 Z1423 92),(R (R Z2221 u108 108) u123 123),Z3434⟩,⟨Z753,Z1550,(R u127 Z2427 127),Z3696⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z971,Z1811,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u92 Z597 92),Z4122,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1439 92),Z2340,Z3500⟩,⟨Z782,Z1591,(R u121 Z2516 121),Z3764⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,(R u92 Z1026 92),Z1867,(R u127 Z2850 127)⟩,⟨⟨Z479,Z4062,Z479,Z479⟩,(R u120 Z1228 120),Z2052,(R u127 Z3257 127)⟩,⟨⟨Z654,Z4143,Z654,Z654⟩,(R u85 Z1490 85),Z2368,Z3568⟩,⟨Z805,(R u92 Z1644 92),(R Z2617 u49 49),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123)⟩,⟨⟨Z247,Z3974,Z247,Z247⟩,(R u92 Z1035 92),(R u37 Z1875 37),(R u120 Z2891 120)⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,(R u121 Z1274 121),(R u120 Z2057 120),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R Z670 u69 69),Z4151,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1504,Z2373,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z842 1) 21),Z1753,Z2677⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u21 Z1086 21),(R u37 Z1909 37),(R u121 Z2941 121)⟩,⟨⟨Z517,Z4086,Z517,Z517⟩,Z1358,(R Z2165 u108 108),Z3339⟩,⟨Z723,Z1538,Z2413,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z930 u81 81),Z1785,Z2697⟩,⟨⟨Z401,Z4031,Z401,Z401⟩,(R u85 Z1156 85),Z1958,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,(R u92 Z1428 92),(R u101 Z2310 101),Z3452⟩,⟨Z767,Z1558,(R u64 Z2449 64),Z3713⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,(R Z985 u81 81),Z1818,Z2797⟩,⟨⟨Z462,Z4050,Z462,Z462⟩,(R Z1206 u56 56),Z2029,(R u64 Z3173 64)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R u92 Z1445 92),Z2346,Z3514⟩,⟨Z787,(R u127 Z1598 127),(R (R Z2565 u49 49) u58 58),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2102 121),(R u64 Z3283 64)⟩,⟨⟨Z697,Z4158,Z697,Z697⟩,Z1513,Z2377,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1757,Z2681⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,(R u92 Z1372 92),(R Z2169 u108 108),Z3375⟩,⟨Z737,Z1542,Z2417,Z3663⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,Z941,Z1798,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u92 Z1432 92),(R u101 Z2320 101),Z3460⟩,⟨Z773,Z1580,Z2470,Z3752⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,(R Z1010 u28 28),(R Z1843 u44 44),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,(R u120 Z1218 120),(R u120 Z2045 120),Z3192⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,(R u85 Z1475 85),Z2358,Z3521⟩,⟨Z791,Z1614,Z2588,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z820,Z1727,Z2657⟩,⟨⟨Z290,Z3987,Z290,Z290⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z505,Z4077,Z505,Z505⟩,(R (R Z1313 u25 25) u58 58),Z2117,Z3319⟩,⟨Z709,Z1519,Z2386,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,Z904,Z1762,(R u120 Z2685 120)⟩,⟨⟨(R Z352 u69 69),Z4022,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1935 101),(R u121 Z2976 121)⟩,⟨⟨Z545,Z4098,Z545,Z545⟩,(R Z1393 u123 123),(R (R Z2217 u108 108) u123 123),Z3397⟩,⟨Z747,Z1546,(R u127 Z2424 127),Z3670⟩⟩,⟨⟨⟨Z151,Z3945,Z151,Z151⟩,Z946,Z1808,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4118,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1436 92),Z2330,Z3467⟩,⟨Z779,(R u127 Z1586 127),(R Z2485 u128 128),Z3761⟩⟩,⟨⟨⟨Z183,Z3966,Z183,Z183⟩,(R Z1015 u28 28),Z1854,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z475,Z4058,Z475,Z475⟩,(R u120 Z1224 120),(R u120 Z2049 120),(R Z3208 u128 128)⟩,⟨⟨Z647,Z4139,Z647,Z647⟩,(R u85 Z1484 85),Z2365,Z3563⟩,⟨Z795,(R u92 Z1637 92),Z2592,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3909,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,Z1749,Z2667⟩,⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1079 21),Z1905,(R u121 Z2933 121)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R u92 Z1326 92),(R (R Z2142 u41 41) u58 58),Z3327⟩,⟨Z719,Z1532,(R Z2408 u63 63),Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1771,(R u120 Z2690 120)⟩,⟨⟨Z369,Z4026,Z369,Z369⟩,Z1129,(R u101 Z1939 101),(R u121 Z2980 121)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u92 Z1424 92),(R Z2222 u123 123),Z3436⟩,⟨Z756,Z1552,(R u127 Z2428 127),Z3707⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z979,Z1813,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,Z2009,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u92 Z603 92),Z4124,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1440 92),Z2341,Z3501⟩,⟨Z783,(R u127 Z1592 127),(R Z2537 u81 81),Z3776⟩⟩,⟨⟨⟨Z188,Z3970,Z188,Z188⟩,Z1027,(R Z1868 u108 108),(R u127 Z2852 127)⟩,⟨⟨Z489,Z4063,Z489,Z489⟩,Z1229,(R u120 Z2053 120),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4145,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),Z2369,Z3569⟩,⟨Z806,(R u92 Z1649 92),Z2623,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z813,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123)⟩,⟨⟨Z258,Z3975,Z258,Z258⟩,Z1038,(R u37 Z1879 37),(R u120 Z2892 120)⟩,⟨⟨Z498,Z4069,Z498,Z498⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u64 Z3276 64)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,Z1507,Z2374,Z3596⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,Z1754,(R u120 Z2678 120)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨Z518,Z4087,Z518,Z518⟩,(R (R Z1362 u25 25) u28 28),(R Z2166 u108 108),Z3341⟩,⟨Z724,Z1539,(R u127 Z2414 127),Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z932 u81 81),Z1791,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z558,Z4109,Z558,Z558⟩,(R u92 Z1429 92),(R u101 Z2311 101),Z3454⟩,⟨Z770,Z1559,(R Z2457 u44 44),Z3715⟩⟩,⟨⟨⟨Z174,Z3954,Z174,Z174⟩,(R Z988 u81 81),(R Z1839 u44 44),Z2798⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,(R u120 Z1215 120),(R Z2035 u56 56),(R u64 Z3174 64)⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,(R u92 Z1446 92),Z2348,Z3515⟩,⟨Z788,(R u127 Z1599 127),(R (R Z2566 u49 49) u58 58),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3902,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z817,Z1712,Z2647⟩,⟨⟨Z285,Z3981,Z285,Z285⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z502,Z4073,Z502,Z502⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2106 121),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z698,Z4159,Z698,Z698⟩,Z1516,Z2379,Z3618⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z898,Z1758,Z2682⟩,⟨⟨Z346,Z4019,Z346,Z346⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u121 Z2973 121)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,(R u92 Z1373 92),Z2170,Z3380⟩,⟨Z742,Z1543,(R u127 Z2418 127),Z3665⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z943,Z1799,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4037,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1168 85),(R u101 Z1988 101),Z3052⟩,⟨⟨(R Z586 u28 28),Z4115,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1433 92),(R u101 Z2322 101),Z3462⟩,⟨Z775,(R u127 Z1583 127),Z2476,Z3756⟩⟩,⟨⟨⟨Z179,Z3963,Z179,Z179⟩,(R Z1011 u28 28),(R Z1844 u44 44),(R u120 Z2838 120)⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u120 Z1221 120),Z2046,(R Z3205 u128 128)⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,(R u85 Z1478 85),Z2359,Z3524⟩,⟨Z792,(R u64 Z1615 64),Z2589,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z821,Z1732,Z2661⟩,⟨⟨Z291,Z3990,Z291,Z291⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1896 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z506,Z4079,Z506,Z506⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3321⟩,⟨Z710,Z1527,Z2389,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,Z921,Z1763,(R u120 Z2686 120)⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u121 Z2977 121)⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,(R u92 Z1421 92),(R (R Z2219 u108 108) u123 123),Z3432⟩,⟨Z749,Z1547,(R u127 Z2425 127),Z3690⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,Z962,Z1809,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4119,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1437 92),Z2332,Z3488⟩,⟨Z780,(R u127 Z1588 127),(R (R Z2486 u108 108) u128 128),Z3762⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,(R u92 Z1020 92),(R Z1865 u108 108),(R u120 Z2842 120)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R u120 Z1226 120),Z2050,(R Z3210 u128 128)⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,(R u85 Z1487 85),Z2366,Z3564⟩,⟨Z796,(R u92 Z1638 92),Z2593,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,Z1750,(R u120 Z2674 120)⟩,⟨⟨Z300,Z3999,Z300,Z300⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,(R u92 Z1328 92),(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨Z720,Z1533,Z2409,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1773,(R u120 Z2691 120)⟩,⟨⟨Z378,Z4027,Z378,Z378⟩,(R u21 Z1130 21),(R u101 Z1940 101),(R u121 Z2981 121)⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,(R u92 Z1425 92),Z2276,Z3437⟩,⟨Z757,Z1553,Z2430,Z3708⟩⟩,⟨⟨⟨Z160,Z3950,Z160,Z160⟩,Z980,Z1814,(R u120 Z2794 120)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1193,Z2011,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z605 92),Z4125,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1441 92),Z2342,Z3509⟩,⟨Z784,(R u127 Z1595 127),Z2541,Z3778⟩⟩,⟨⟨⟨Z191,Z3971,Z191,Z191⟩,(R u92 Z1029 92),(R Z1869 u108 108),(R u120 Z2886 120)⟩,⟨⟨Z491,Z4065,Z491,Z491⟩,(R u121 Z1265 121),(R u120 Z2054 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4146,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1496,Z2370,Z3570⟩,⟨Z807,(R Z1656 u128 128),Z2626,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
