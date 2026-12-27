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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 125907840344261) (lf 1603338648727093284)) (node (node (lf 112710479126669) (lf 116558433779736) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 6241755205) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 11274838056) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 14295802005) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 15435874371) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (lf 1026915284316102788) (lf 56630687899719) (lf 1044962122311188646)) (node (node (lf 927837191354310790) (lf 13087506460) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 14027448519) (lf 16040960177)) (node (node (lf 100615985488007) (lf 13087703092) (lf 100615985488007) (lf 100615985488007)) (lf 16711688375) (lf 16711950551) (lf 140204578693311)) (node (node (lf 7010483411371519295630) (lf 15772221512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211759) (lf 1826911) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681342992) (lf 53331750363153) (lf 2056371)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 1116992775226982552) (lf 1117010369560772760) (lf 8120967233)) (node (node (lf 53330676293663) (lf 14362173526) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 123710025162911) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 123154966773776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11342749833) (lf 745551) (lf 1941739)) (node (node (lf 46732801155093) (lf 12214255651) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 14698586323) (lf 991319)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311931) (lf 68725987057755) (lf 3178761)) (node (node (lf 123708011454623) (lf 138553766936676) (lf 123708011454623) (lf 123708011454623)) (lf 12953559217) (lf 6510338129) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (lf 88253503491431971867082756) (lf 125908377247941) (lf 9003074085041039229092)) (node (node (lf 918828892453732493) (lf 126454038577176) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 14832771277) (lf 16040911055)) (node (node (lf 30238650343447) (lf 117659019165736) (lf 30238650343447) (lf 30238650343447)) (lf 12282388647) (lf 1540282755446259734) (lf 8389369917)) (node (node (lf 1302559) (lf 16643981379) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 123709890928797) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 118211393167559) (lf 57731273498697)) (node (node (lf 82209907429036952849072136) (lf 123155772080156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11745419407) (lf 14966972615) (lf 130857723298000)) (node (node (lf 6715326495144419672198) (lf 123157382692916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953493673) (lf 16711868569) (lf 140204511576254)) (node (node (lf 8191210140627843072142) (lf 117661971955796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 34638576148511) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3342721) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 12101424440460528091144) (lf 128108608430249)) (node (node (lf 12013756563) (lf 116558836432926) (lf 12013756563) (lf 12013756563)) (lf 11879702673) (lf 123709085573265) (lf 1126034062429536434)) (node (node (lf 50031738740763) (lf 126456051843126) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 6241869851) (lf 3195139)) (node (node (lf 53328528777233) (lf 139652339056726) (lf 53328528777233) (lf 53328528777233)) (lf 140200551768223) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 138548129792016) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 1794253) (lf 1941613)) (node (node (lf 117108525670547) (lf 14227767331) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 14698569875) (lf 1040439)) (node (node (lf 85837127537679366701088780) (lf 136352327729216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723839311925) (lf 68725987057749) (lf 3326221)) (node (node (lf 106113677893777) (lf 136354877866086) (lf 106113677893777) (lf 106113677893777)) (lf 581699) (lf 123710025212113) (lf 3539273)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 8412670172896167502018) (lf 9003074085041038983332)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 15906480325) (lf 16040714415)) (node (node (lf 47832447000599) (lf 11275165736) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 14430036119) (lf 139105067049149)) (node (node (lf 86441664369572614550798358) (lf 17046683715) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905906333) (lf 139103053717709) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (lf 56627600613383) (lf 118210990497927) (lf 66527500738601)) (node (node (lf 6493974569610265067656) (lf 15771861020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 14966972559) (lf 130857454665904)) (node (node (lf 1261021641035644936) (lf 15772057652) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711590057) (lf 16711852233) (lf 8523849825)) (node (node (lf 18144022470673) (lf 14227955796) (lf 18144022470673) (lf 18144022470673)) (lf 106115691372719) (lf 52232641437727) (lf 3178801))) (node (node (node (lf 40133852209159) (lf 92368640737296) (lf 40133852209159) (lf 40133852209159)) (lf 10920940888539839889416) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 29138736029715) (lf 126454441230366) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 123709085556881) (lf 16980549861)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 12819325107) (lf 14832853147) (lf 3326211)) (node (node (lf 53330676293657) (lf 15772418144) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 122609976598687) (lf 3522881))) (node (node (node (lf 7379454317793767399556) (lf 10200834072) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1532079) (lf 1925327) (lf 15906676941)) (node (node (lf 117110136348821) (lf 15435874339) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 186923151433748) (lf 2039929)) (node (node (lf 103914386186381) (lf 13423370312) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810909) (lf 68725718556749) (lf 3490065)) (node (node (lf 7084274890716363292816) (lf 16644923512) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1859779) (lf 15101304993) (lf 3260747)))) (node (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 8412670172895966150788) (lf 127008828350631)) (node (node (lf 113811198713999) (lf 98966515908636) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 15906480269) (lf 140203773255855)) (node (node (lf 118209782161559) (lf 139649252048936) (lf 118209782161559) (lf 118209782161559)) (lf 12282405017) (lf 14430150857) (lf 1139548161054572732)) (node (node (lf 88521357582479) (lf 123158724870216) (lf 88521357582479) (lf 88521357582479)) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 127007486173319) (lf 136904835916005)) (node (node (lf 7674638256168252850312) (lf 10603487262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 53331750412361) (lf 2007251)) (node (node (lf 1253527) (lf 105565330604086) (lf 1253527) (lf 1253527)) (lf 16711688345) (lf 15101141145) (lf 8523620417)) (node (node (lf 35736342749209) (lf 139652204838996) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 140202833862875) (lf 3424565))) (node (node (node (lf 22541666230281) (lf 13087408144) (lf 22541666230281) (lf 22541666230281)) (lf 11879653543) (lf 14027399365) (lf 15638012073)) (node (node (lf 29139004497941) (lf 138549069316126) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 14027399313) (lf 16443547829)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 16845856923) (lf 16846119067) (lf 3514795)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779502624) (lf 8265145767599913156766) (lf 3211591))) (node (node (node (lf 9887797121271134789636) (lf 105563317338136) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 1679437) (lf 15906480301)) (node (node (lf 7822230220957885309074) (lf 17046683683) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148170901) (lf 14832804051) (lf 16980599003)) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (lf 103916399665309) (lf 123709890978005) (lf 3408153)) (node (node (lf 319523) (lf 17047576702) (lf 319523) (lf 319523)) (lf 55531042054213) (lf 1053968771944571074) (lf 3211601))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 112713432342661) (lf 13134568226422339960868)) (node (node (lf 112710479093893) (lf 117657945423896) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 5167947789) (lf 9298226494919463764140)) (node (node (lf 30238247673875) (lf 13087604776) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 121510330671253) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 15436636262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 139103053766813) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (lf 1026919682362613892) (lf 47833655336967) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14966989007) (lf 16040927441)) (node (node (lf 118208171532423) (lf 109963242962996) (lf 118208171532423) (lf 118208171532423)) (lf 12282306713) (lf 15101255833) (lf 140203773386943)) (node (node (lf 8191075032088930599054) (lf 136352864600136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211743) (lf 69825498701915) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 1035923583082487942) (lf 1646665) (lf 15638257833)) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 12396644407632502292496) (lf 1859795)) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (lf 1116998272919339160) (lf 1117015867253129368) (lf 1729451534465302624)) (node (node (lf 18143888220177) (lf 15772336214) (lf 18143888220177) (lf 18143888220177)) (lf 105015642808479) (lf 140202833862863) (lf 3424567))) (node (node (node (lf 110510650499207) (lf 125353990062096) (lf 110510650499207) (lf 110510650499207)) (lf 15637749925) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 46732801187861) (lf 12885426211) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 14295916691) (lf 991287)) (node (node (lf 981886983952621714) (lf 126456722931776) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 68725718605909) (lf 3178765)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 12953460897) (lf 6510321745) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 8707908163813707907236)) (node (node (lf 918828892453707908) (lf 10201423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 15906513101) (lf 16040911023)) (node (node (lf 47830836387863) (lf 123156577386536) (lf 47830836387863) (lf 47830836387863)) (lf 12819292327) (lf 14430134471) (lf 68726792364093)) (node (node (lf 52228882915351) (lf 16644595832) (lf 52228882915351) (lf 52228882915351)) (lf 103915996946589) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 127007486189767) (lf 57731273498665)) (node (node (lf 82209907429036952849055752) (lf 125354795368476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452263) (lf 16040714439) (lf 130857723297968)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953493657) (lf 15101239497) (lf 140203706269886)) (node (node (lf 8191210140077751713934) (lf 123159530176596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691405495) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57727112224777) (lf 12101532526851584983048) (lf 16712016101)) (node (node (lf 14161240211) (lf 117658348077086) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 14027448465) (lf 16980582645)) (node (node (lf 10404368998033204142098) (lf 12214689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107379) (lf 14967087323) (lf 3227907)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 7084410014100092207262) (lf 122610245099679) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 139647641436176) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 1925325) (lf 68726792429645)) (node (node (lf 117110136283283) (lf 14362001443) (lf 117110136283283) (lf 117110136283283)) (lf 169328817643556) (lf 8043744303020015894674) (lf 843863)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311901) (lf 53332555767837) (lf 3211535)) (node (node (lf 123705863938193) (lf 138553901154406) (lf 123705863938193) (lf 123705863938193)) (lf 1614019) (lf 15101321425) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 113809185431687) (lf 139648178307096) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 13758931085) (lf 140203773452495)) (node (node (lf 100615582834835) (lf 15771959336) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 122609976533143) (lf 139104127525053)) (node (node (lf 86441664369572614550798350) (lf 17047249022) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7084401006900703232156) (lf 121510330736797) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (lf 88859811120685952352403462) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 16040714383) (lf 129757943038128)) (node (node (lf 1261025489527685128) (lf 136351522422836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711590041) (lf 14295834777) (lf 8523849793)) (node (node (lf 35736342749213) (lf 15772319828) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 69825364418591) (lf 3211569))) (node (node (node (lf 40134925950983) (lf 100065222246416) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 13490512069) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 10604077086) (lf 46730922074131) (lf 46730922074131)) (lf 12953460905) (lf 14027432081) (lf 16980549845)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 14967070931) (lf 3350935)) (node (node (lf 53330676293649) (lf 136354475212896) (lf 53330676293649) (lf 53330676293649)) (lf 35738356162593) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 1794243) (lf 15906676909)) (node (node (lf 117110136283269) (lf 1925155) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 186922681532436) (lf 16712114409)) (node (node (lf 121506572230797) (lf 14227767363) (lf 121506572230797) (lf 121506572230797)) (lf 106115557187765) (lf 51132995575837) (lf 3522833)) (node (node (lf 8264866511433774596240) (lf 16912449643) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1613893) (lf 15101206689) (lf 3293515)))) (node (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 1630279) (lf 131407143297191)) (node (node (lf 113811198828687) (lf 100066027552796) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 16711606453) (lf 16711868629) (lf 1139548160517701820)) (node (node (lf 122606352326807) (lf 125357748158536) (lf 122606352326807) (lf 122606352326807)) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 100617059360903) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 7674638256168252833928) (lf 92369580261406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 44535523123217) (lf 2007219)) (node (node (lf 1253525) (lf 12214362166) (lf 1253525) (lf 1253525)) (lf 16711491737) (lf 16711950489) (lf 8389599329)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 123710025195679) (lf 3473717))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 46731190542357) (lf 139648580960286) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 15101206673) (lf 16443416757)) (node (node (lf 120409073868947) (lf 116561118134336) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3522821)) (node (node (lf 123705863954589) (lf 15301697636) (lf 123705863954589) (lf 123705863954589)) (lf 12953575613) (lf 9371954918371161129118) (lf 3293511))) (node (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 5436448837) (lf 139104127590605)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12685058213) (lf 14295916693) (lf 16980598971)) (node (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021045) (lf 139103322218715) (lf 3424537)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 46734143692805) (lf 1876069) (lf 3293521))))) (node (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 7315496973) (lf 1957999)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 9003002017000365523092) (lf 8389501021)) (node (node (lf 8117414155484147122316) (lf 1925187) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 123709890928845) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (lf 1026919682631049348) (lf 56629748359175) (lf 1071983720075411622)) (node (node (lf 44531361882121) (lf 116558702215196) (lf 44531361882121) (lf 44531361882121)) (lf 16040468655) (lf 16040730831) (lf 16040927409)) (node (node (lf 118209782210711) (lf 116560312827956) (lf 118209782210711) (lf 118209782210711)) (lf 16711606441) (lf 16711868617) (lf 140204511707358)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 53332690034719) (lf 3506473))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 44535120437257) (lf 136904835915977)) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 14027448521) (lf 1859763)) (node (node (lf 50029859676187) (lf 123157516910646) (lf 50029859676187) (lf 50029859676187)) (lf 1116998272785121432) (lf 1117015867118911640) (lf 3162371)) (node (node (lf 35736342732825) (lf 136353804124246) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 123710025097375) (lf 3522871))) (node (node (node (lf 110512261111943) (lf 126453501706256) (lf 110512261111943) (lf 110512261111943)) (lf 15637749897) (lf 1695949) (lf 1925347)) (node (node (lf 46732801122309) (lf 1597475) (lf 46732801122309) (lf 46732801122309)) (lf 837769598330101906) (lf 14698602707) (lf 1040487)) (node (node (lf 1286173) (lf 12885778496) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 51133398294557) (lf 3195149)) (node (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 869299194305052832) (lf 12986944728738600452128) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 125907840311429) (lf 9003056068993060733092)) (node (node (lf 1171471) (lf 15771828248) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 14027432077) (lf 17114718415)) (node (node (lf 30238247673863) (lf 125355600674856) (lf 30238247673863) (lf 30238247673863)) (lf 12819292311) (lf 14967038151) (lf 1711436585126035516)) (node (node (lf 52228882882575) (lf 16912449603) (lf 52228882882575) (lf 52228882882575)) (lf 139100905971885) (lf 123709890863261) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546759) (lf 113812943986823) (lf 57731273269289)) (node (node (lf 97317584773261) (lf 126454307012636) (lf 97317584773261) (lf 97317584773261)) (lf 12819226767) (lf 13893165199) (lf 1071986469257216176)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 16711688373) (lf 16711950549) (lf 1148555359906676926)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 69825498701855) (lf 3244331))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 12101532530700077023240) (lf 15638241481)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 14027432137) (lf 16712114405)) (node (node (lf 87421711769747) (lf 15772074038) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 14832853203) (lf 3252619)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 9371810785588751483038) (lf 140202699612319) (lf 3440961))) (node (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532077) (lf 1695939) (lf 13429788191944845393964)) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (lf 169328817643540) (lf 1744981) (lf 843831)) (node (node (lf 85837127663781805736230924) (lf 139650862661696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 68725987057741) (lf 3408145)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 1630403) (lf 15101321377) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 8412634141899923931268) (lf 13208364209916567142438)) (node (node (lf 96217938927759) (lf 86871887822876) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 15906611405) (lf 140203773452463)) (node (node (lf 100615985504407) (lf 136350717116456) (lf 100615985504407) (lf 100615985504407)) (lf 12953510069) (lf 999917328870719638) (lf 1139548161054703836)) (node (node (lf 86441664369572614550765582) (lf 116561655005256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808194401697964) (lf 139103053717661) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 127008023109831) (lf 66527500509225)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 8781650092566125265038) (lf 2056437)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953395353) (lf 16711852185) (lf 8523817057)) (node (node (lf 53328528793629) (lf 136353669906516) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117047) (lf 69825364353055) (lf 3375413))) (node (node (node (lf 22541666164741) (lf 105562780467216) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 14027399367) (lf 16712016073)) (node (node (lf 46732801122323) (lf 15771877406) (lf 46732801122323) (lf 46732801122323)) (lf 11879653521) (lf 15101206729) (lf 16980549813)) (node (node (lf 120407060603027) (lf 12885450816) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 14967070875) (lf 3416479)) (node (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (lf 4362592305) (lf 140202699514015) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 98966247473176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925307) (lf 1925339) (lf 16980484301)) (node (node (lf 6641530511650192507012) (lf 16643981347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058227) (lf 1531274456545656852) (lf 2040053)) (node (node (lf 103914654638229) (lf 14228676692) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187741) (lf 68725718556701) (lf 3391763)) (node (node (lf 8265006124671624773784) (lf 16913358972) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734412161093) (lf 1013431976714698912) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 47834058006599) (lf 1071984270166999238)) (node (node (lf 927828394321764486) (lf 105563585773596) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288719375) (lf 1695823) (lf 16040960233)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (lf 12953510057) (lf 14430150809) (lf 1139544861982818492)) (node (node (lf 105014032031887) (lf 126457259802696) (lf 105014032031887) (lf 105014032031887)) (lf 1564735) (lf 9298167940976811278492) (lf 3375401))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 1812127763) (lf 98966650126366) (lf 1812127763) (lf 1812127763)) (lf 26941055115281) (lf 53331750395977) (lf 2056419)) (node (node (lf 1319065) (lf 13087719478) (lf 1319065) (lf 1319065)) (lf 864791196094234776) (lf 16711753881) (lf 8389599297)) (node (node (lf 35736342749201) (lf 125358687682646) (lf 35736342749201) (lf 35736342749201)) (lf 105015911309471) (lf 123710025162959) (lf 3506485))) (node (node (node (lf 40134926016521) (lf 116557896908816) (lf 40134926016521) (lf 40134926016521)) (lf 15637749927) (lf 647245) (lf 9150634525732254580904)) (node (node (lf 29138736029701) (lf 11274616867) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 8265082710607389065360) (lf 1040505)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 1810525) (lf 3547567)) (node (node (lf 106113677910161) (lf 15772450916) (lf 106113677910161) (lf 106113677910161)) (lf 12953575601) (lf 9371950412022486253726) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 13087473688) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 6241787981) (lf 139104127590573)) (node (node (lf 7822230220957885309060) (lf 100066832859176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148056213) (lf 14832804037) (lf 17114816731)) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 123709890977949) (lf 3473689)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 97926681079912863791333380) (lf 1603340847951945796) (lf 3342673))))) (node (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 125907571875973) (lf 9003074085041039229124)) (node (node (lf 918828891648401540) (lf 125354526933016) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 14027432133) (lf 17114718439)) (node (node (lf 17044108140551) (lf 116559507521576) (lf 17044108140551) (lf 17044108140551)) (lf 12819292339) (lf 1761367) (lf 8389500989)) (node (node (lf 8117414157133615890572) (lf 1597547) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 139103322218709) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 98531217821735768159698950) (lf 1908841)) (node (node (lf 82208726765350394861289480) (lf 117658213859356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819226791) (lf 14027448463) (lf 15906709713)) (node (node (lf 118209782145159) (lf 117659824472116) (lf 118209782145159) (lf 118209782145159)) (lf 16711606425) (lf 14430052505) (lf 140204511707326)) (node (node (lf 8191210140627843104910) (lf 139651399532616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823350956063) (lf 69825498701911) (lf 3522857))) (node (node (node (lf 13355901063) (lf 3244417) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 12101532530700077023300) (lf 136904835915945)) (node (node (lf 10403111059) (lf 109961766567966) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 15101206735) (lf 1728691)) (node (node (lf 50029725442067) (lf 125356540198966) (lf 50029725442067) (lf 50029725442067)) (lf 1414164371881811994) (lf 1794139) (lf 3187075)) (node (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833759) (lf 140202833862815) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 136349106503696) (lf 110510650499205) (lf 110510650499205)) (lf 8560081976655523119240) (lf 1679555) (lf 2056427)) (node (node (lf 99516339626131) (lf 13422362659) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14430134419) (lf 1040471)) (node (node (lf 85835946946058649289785356) (lf 15772155968) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977629) (lf 53332555767885) (lf 3244301)) (node (node (lf 123705863938201) (lf 15772467302) (lf 123705863938201) (lf 123705863938201)) (lf 565315) (lf 15101321437) (lf 3490121)))) (node (node (node (node (lf 106662426886276) (lf 3277149) (lf 106662426886276) (lf 106662426886276)) (lf 125905692598437) (lf 125908377182341) (lf 9003074083391570215076)) (node (node (lf 9961593105863934074886) (lf 136349643374616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218149) (lf 14832738501) (lf 17114718383)) (node (node (lf 47830433718279) (lf 126455112319016) (lf 47830433718279) (lf 47830433718279)) (lf 12282290327) (lf 14967038103) (lf 139105067180253)) (node (node (lf 52231030431759) (lf 16913031292) (lf 52231030431759) (lf 52231030431759)) (lf 139100905971869) (lf 139103322218653) (lf 3408159))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 97317584773257) (lf 10469859356) (lf 97317584773257) (lf 97317584773257)) (lf 16040583343) (lf 16040845519) (lf 130857723101360)) (node (node (lf 1261025489527685140) (lf 12080472116) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148088985) (lf 15101239449) (lf 8523849849)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117051) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 22541666164743) (lf 86871082516496) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 15638241449)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 15101206733) (lf 16712114357)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 16845873339) (lf 16846135515) (lf 3293443)) (node (node (lf 53328528744465) (lf 15033262176) (lf 53328528744465) (lf 53328528744465)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3506497))) (node (node (node (lf 7379454317793767399558) (lf 86871619387416) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1925293) (lf 1794255) (lf 16980484325)) (node (node (lf 117108525670533) (lf 15301640227) (lf 117108525670533) (lf 117108525670533)) (lf 169328347742228) (lf 186923151433796) (lf 712759)) (node (node (lf 121506840682651) (lf 13422362691) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810925) (lf 68725987057693) (lf 3457297)) (node (node (lf 123708011454609) (lf 16643981419) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 15101305041) (lf 3244363)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3473761) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 8412670170696942895236) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 14832738445) (lf 131407143362735)) (node (node (lf 100615582834823) (lf 138549740404776) (lf 100615582834823) (lf 100615582834823)) (lf 12282405033) (lf 15101255893) (lf 1139548161054703804)) (node (node (lf 122606352326811) (lf 117661166649416) (lf 122606352326811) (lf 122606352326811)) (lf 9298023808194401697948) (lf 139103053652125) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 118211393151111) (lf 15638257893)) (node (node (lf 7674638256168252850316) (lf 139648446742556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 1712209) (lf 2007267)) (node (node (lf 10805780631) (lf 139650057355316) (lf 10805780631) (lf 10805780631)) (lf 16711688361) (lf 16711950537) (lf 8523817025)) (node (node (lf 18144022437905) (lf 138552693194836) (lf 18144022437905) (lf 18144022437905)) (lf 106115691307167) (lf 123710025195735) (lf 3391797))) (node (node (node (lf 40133852209157) (lf 9664225296) (lf 40133852209157) (lf 40133852209157)) (lf 11342766245) (lf 13490512009) (lf 16712016041)) (node (node (lf 15944596496389) (lf 136350046027806) (lf 15944596496389) (lf 15944596496389)) (lf 12953460881) (lf 123709085524113) (lf 16443547861)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 14698569883) (lf 3482023)) (node (node (lf 88521357631633) (lf 139653010145376) (lf 88521357631633) (lf 88521357631633)) (lf 4362575921) (lf 9371954918371161194702) (lf 3260741))) (node (node (node (lf 9887797121271134814221) (lf 100065759117336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 128655344124076) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 7822122132367603810436) (lf 16912449571) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170917) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 121506840682637) (lf 14362001475) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472891) (lf 105181121531399715726917660) (lf 3375385)) (node (node (lf 303139) (lf 17046683755) (lf 303139) (lf 303139)) (lf 55530505183301) (lf 15504023779) (lf 3178833)))) (node (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 1026919682631073957) (lf 56630151028807) (lf 1071984270166999206)) (node (node (lf 927837190414786694) (lf 10469531676) (lf 927837190414786694) (lf 927837190414786694)) (lf 3154436111) (lf 5436465223) (lf 16040960209)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 12953510041) (lf 15101255881) (lf 2089087)) (node (node (lf 105014031999119) (lf 13422649416) (lf 105014031999119) (lf 105014031999119)) (lf 35738356244535) (lf 9298154428528259072156) (lf 3408169))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 8486430125394151096454) (lf 16712016103)) (node (node (lf 1234000593027235859) (lf 100066161770526) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416572945) (lf 44535388905489) (lf 2056403)) (node (node (lf 1253513) (lf 109963377180726) (lf 1253513) (lf 1253513)) (lf 1116998272919437464) (lf 1008923978503880856) (lf 8389402689)) (node (node (lf 53328528793617) (lf 126458199326806) (lf 53328528793617) (lf 53328528793617)) (lf 140200551866551) (lf 140202833862871) (lf 3522869))) (node (node (node (lf 40134926082057) (lf 117657408552976) (lf 40134926082057) (lf 40134926082057)) (lf 11879653541) (lf 745549) (lf 893035)) (node (node (lf 46730922074117) (lf 12080021539) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 14430150867) (lf 991335)) (node (node (lf 981871590655615122) (lf 123158187999296) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 53332555817045) (lf 3383707)) (node (node (lf 123705863954577) (lf 136354743648356) (lf 123705863954577) (lf 123705863954577)) (lf 12953575585) (lf 1843297) (lf 3375433))) (node (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 7315529805) (lf 130307497500845)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 9002857884217955877012) (lf 14832803989) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 15302418532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 139103053766869) (lf 3490073)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 1603340847951945764) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebe1d783b904ed 0x142240fc83f103d 0x28063bb875f1016 0x28162d48a038266) (w 0x1c6e38e86b50e35 0xbb238ec5a90a11 0x21144054a0781c2 0x282e42287c09413)) (q (w 0xaac1894a0d8eee 0xe4413b83c50e4e 0x1842507c71b06fa 0x27a305c60b0d6e) (w 0x1b1430f46118562 0x284e088812e9423 0x58a50ac6bf0e49 0x285e0bf8187069a))) (q (q (w 0x1b4c50cc6f70e29 0x534073817c9437 0x287e06c82ec943b 0x288617182e102c1) (w 0x91238ec10b0e39 0x23fa511c2a70616 0x2862512c9690676 0x24d449b8a198d96)) (q (w 0x19bc4954a279266 0x19bc4d64a29926a 0x1b544fd4a2b936e 0xedc13b4a2d8d9e) (w 0x14c44924a2f875a 0x256a518c9331246 0x28ce4b489590a62 0x28d629a853d1329)))) (q (q (q (w 0x28d44d185331369 0x21fc2988880946b 0x266251aca35111e 0x268a51bc53d0a76) (w 0x28e651b89d30a72 0x28ee43f85371109 0x1e1251eca39111e 0x1bdc38c4785907e)) (q (w 0x235c0f08968947f 0x20e43c34a4193a6 0xba40b68a438f72 0x291641f87ca85d3) (w 0x1fb2523c3391449 0x1dae231876b107a 0x289452383351229 0x291e36a8a3e944b))) (q (q (w 0x14bc4ca4a498706 0x20e43dc4a4b8a72 0x29361dd87288f73 0xed4527c6870e4d) (w 0x236446d8a518dee 0x2002529c8bf11a2 0x19bc3034a55907e 0x2966217862094af)) (q (w 0x1f3c40cc81b1031 0xf6452287b694b7 0x29763db82ee948b 0x21cc43c8337111d) (w 0x20e44014a5f944a 0x13d43c3c7871007 0x298e37b871694c3 0xf643e687b905e5))))) (q (q (q (q (w 0x248c29e89328f73 0x26cc1d789b894cb 0x29a633a8a1a94cf 0x24d2535c0850305) (w 0x1c6a536c6cf0d96 0x1b0438b4a6f8cde 0x1d643c44a718d76 0x1b2c36989b48f13)) (q (w 0x1ebc40887f294e7 0x9da53ac26908c6 0x29e63318a778d1e 0x29ee36a86cb1265) (w 0x29f636a83830e31 0x5a62b58a6102d1 0x29861c786d50e31 0x9da53fc6e713f9))) (q (q (w 0xa0c13b4a818df6 0x2a1641f87b69507 0x1c6a4c5c98b001d 0x2a262cb8a878cea) (w 0x201c545c81b0f79 0x2a3e27982ef151b 0x2a4641188351009 0x2982549c60109e6)) (q (w 0xefc13b4a958dee 0x2a6640d8806952f 0x156a414c8451051 0x1e240b34a9b8df2) (w 0x157438c41678f7a 0x2a7e2c18476953b 0x29823d7c7af04d1 0x1aec38a4aa18b1e)))) (q (q (q (w 0x156a507ca0f1547 0x1ca20aac4e902aa 0x23140074aa58d6a 0x2a9e2b7816c918b) (w 0x2492554c8391081 0x21da555c8810666 0x2abe43a8aad8636 0x2abc19383331235)) (q (w 0x22041938940955f 0x1edc41f879e9563 0x1e8441c87cc9567 0x12a42aa85d6956b) (w 0x183255bc1a90342 0x1c043644ab9880a 0x2af60e0886e9577 0x1c923f1c8390fc5))) (q (q (w 0x20e43e14abf8dee 0x2b0615086b08f87 0x1744254ac38482 0x1eb441b874a958b) (w 0xe3413b4ac78002 0x1e8641c87a09593 0x1f82564c37b1591 0x156a565c801107e)) (q (w 0x2ca566c1510b06 0xe4413b4acf8102 0x165c54f4ad186fa 0x2b4e1018600953f) (w 0x3323a8c7530ea1 0x20ec3f5475385be 0x13ba56ac4630ec6 0x1f8456bc7551002)))))) (q (q (q (q (q (w 0x2b6e17086c895b3 0x1b2256ec203049d 0x175c2a98adf8df2 0x15ac07184f08baf) (w 0x11dc340827695c3 0x1c6c38c86f90df6 0x21e2571ca9f15a2 0x1ba44494ae58e72)) (q (w 0x21dc1908ae495cf 0x1802573c89315ce 0x1ac2574c2030c66 0x143421e8aeb88aa) (w 0xa84576c72b0952 0xcdc1908241054e 0x1241f6873f10f2 0x2bbe573861b0c2e))) (q (q (w 0x220c578c6ef10ed 0x1c94393850d0616 0x2bbc4484af38dee 0x2b9e30d8ae715e6) (w 0xcc419b873f1239 0x124153824115df 0x25841fc895895e7 0x2bde39f893895eb)) (q (w 0x281c08483691181 0x1d643e087bd060a 0x13c43ff88070ebe 0x89c2e9833715ee) (w 0xa9c120839d0ad2 0x2be657980e10092 0x4244ae83bb1195 0x281c18286ef06d2)))) (q (q (q (w 0x1ffc3af87c1073a 0x2bee40387590f7a 0x1c7445f83bb15ed 0x1d7c4058afb1286) (w 0x15a420d84f10ffe 0x89c5798af901c2 0x2be6338860695e7 0x80c57dc33711f9)) (q (w 0x229a57ec9471272 0xf940d681d91426 0xb9c120833d0542 0x1bbc4ae4a1381c2) (w 0x2bf4509833715ff 0xbb41ae836906e2 0x1d643bc87bd05de 0x13c440088070eaa))) (q (q (w 0x284e2b48af901c2 0x17645098aef1585 0x143429f845308aa 0x199c35a86fd08ee) (w 0xfb42548af30e4e 0x186c30b80490bbe 0x284e2768ae70c32 0x1aac250867908ed)) (q (w 0x964561c3ed0d62 0xa9c1208aef84ee 0x1cac33386fd0dfe 0x185c0248a130e4a) (w 0x19e43544a138c36 0x143429f845515e7 0x1bf437f847704ee 0x1cac39384a90cce))))) (q (q (q (q (w 0x13b42ef83ed0616 0x1ac414486a895fb 0x2bf2581c2771603 0x186c30b8a13047a) (w 0x2bf619b83ca9427 0x1caa582c50d0e49 0x1a0c3554b078a1a 0x9b41a886c90d9a)) (q (w 0xa9c19b82590796 0x1aa458086829613 0x11d42a98b089617 0x1c9425485d908d2) (w 0x11d602482a70482 0x90423a86ff15f9 0x2bba23ac049054e 0x12412086670dfa))) (q (q (w 0x10f412c8aea8aa7 0xf042a987250952 0xfb4153824108ea 0x141c38180490bbe) (w 0xa8412c824088eb 0x12a421e8aeb0aa7 0x1241f684750e56 0x115435444758a0e)) (q (w 0x10f413b8aeb0512 0x1c9c25486670dfe 0xc2c1f68afd8e56 0x1242838475047a) (w 0x11d630c861b0c2e 0x90437e86ff15dd 0xa9c18589b30e4a 0x124583851b0a1a)))) (q (q (q (w 0x2c2637f827695df 0x1ac458087250542 0x14c421e84a10952 0x11d457789a91386) (w 0x185c02483ed1426 0x1cc44e444758c36 0x2bbe25086b09427 0xa84586caeb087a)) (q (w 0x1241f683210482 0x2c461f68b0c961f 0x2c4e02482410542 0x6b40dd8ab71181) (w 0x42c5024ab78bbe 0x215c0eb889e940b 0x2c5e40d87e6962b 0x2c6e2268b198f4a))) (q (q (w 0x1cc458ec73f12d9 0x185c30d8b0f163f 0x2c3c12c8b10961f 0x2c3e30b861b0092) (w 0x4d43c0c75d0f01 0x146c39889b89643 0x942587c475161e 0x13ba58dc6331636)) (q (w 0x36c44c4b2387f2 0x200e4018840964b 0x2420c337163d 0x181a3a5c74d0e96) (w 0x2b2c224474d8d9a 0x1de409a4b1f89ee 0x2c4593c755035a 0x8c177801d0f6e))))))) (q (q (q (q (q (q (w 0xfcc30681fb043a 0x13744d3805f163e 0x19c425b84550942 0xaa415086ab0d62) (w 0x1b34190824104d6 0x38417380490836 0x201c2784b299232 0xbbc595c7bd0eb2)) (q (w 0x2ca44f18b2d8406 0x38430c861b0c2e 0xc844a94b299232 0x1cfc594896c965f) (w 0x11d442085690bbe 0x902420cb0f15ce 0xa841f24b0f854e 0x1cc44204b29854e))) (q (q (w 0x1ac424586829083 0x18cc2254b318d56 0x24dc1968b1c9667 0x53c0d24b1d8e62) (w 0x11d44208b1c966b 0x210602c813288eb 0x2c7601584870825 0x2cca59bc4e51575)) (q (w 0xfe44954b3380be 0xfe449f4b399246 0x17c4514b3b928e 0x1d743d34b3d912e) (w 0x1f163ae87c48f4f 0xbba59fc23704ed 0x1d743df4b4181c2 0x1efe4048b410ebb)))) (q (q (q (w 0x2972563cac704d1 0xfcc3064b4381c2 0x20045a184f703f6 0x1eb41344b4381c2) (w 0x2d1602f844a8f5b 0x9da3f7c7ef08c5 0xde413b437386e6 0x1bdc58243798716)) (q (w 0x2d1e4d389a5160b 0x9dc12086fb15b5 0x1ac458082a104b2 0x2b8c1c48b289693) (w 0x7440e3896d116e 0xbfa5a5c9f9035a 0x24dc1c78a610d82 0x94406780e103f6))) (q (q (w 0x1d643be87a5026a 0x112c3f287e70eae 0x8dc48c805f0c66 0x1b2c1fc8ae31696) (w 0x27fc4fc89e3116e 0x1574113841b07da 0x5442ad47578ad6 0x13943f3c6fd0b9a)) (q (w 0x2cc41368ac30796 0x22d4120833704b2 0x2c14153830b13ea 0x1245a38757160e) (w 0x10d4217861b0c2e 0x4d23abc56b0aba 0x2b642254b4b809a 0x246456cc05f0c66))))) (q (q (q (q (w 0x281a5a6c3f9046e 0xcdc49b896d06ce 0x1ef402f89190662 0x201c25b8759163e) (w 0x22dc06d84f71692 0x142c1fc8b4d15c6 0x1b2c58289f913c6 0x185c024841b07da)) (q (w 0x1d6621a86190c36 0xf2c37e85cd0e49 0x964598826d1586 0xa9c1858241066e) (w 0x1d644fa89ff160e 0x185c0248b470eae 0x18223abc42f0c36 0x95c23b82770cfe))) (q (q (w 0x1c9412086fd0dfe 0x2c1c28682a70616 0x27fc366804907da 0x186430d861713ea) (w 0x19bc3044759886a 0x1de25a6c6cd168f 0x2d463db8b4f907e 0x2d243378b1d0e99)) (q (w 0x2c1428589f9169a 0xfb43ab86cd0eb2 0x186430d86170092 0x8723abc42f09da) (w 0x207c3f047598516 0x2d3624486a8963b 0x1e7a5a9c0db1145 0x1ba449c4b55903e)))) (q (q (q (w 0x1d5c11c873916af 0x2d6619b8ae708ea 0x1df43f2c8350fc9 0x2c960708b2496b7) (w 0xa5a5aec0c905c9 0x16c4284b5f80fe 0x1ba447e4b6180be 0x2d9633e860896c7)) (q (w 0x1c6a5b3c6e9127d 0x2da62448ac3050a 0x1bec23b82770cea 0x8f418486c90df2) (w 0x26842858b4916ce 0x186c30b804907da 0x1b2c21a842f0c32 0x1245b48b4896cf))) (q (q (w 0x1bec23b82770d02 0x1b2433386818df2 0x185c36583ed0612 0x8f421a86190c36) (w 0x1ba459d4b698a16 0x2c945b1805f163e 0x2d742ad855d153e 0x9c420d83ed065a)) (q (w 0x1be4024824104e6 0x227406d8b1e96bb 0x23fa58fc73915ea 0x2c7c02f8b638e72) (w 0x7440e3889c963f 0x157454f8b1e96d7 0x2d7419e82f50e32 0x19bc23b86f90d92)))))) (q (q (q (q (q (w 0x2d2435584b70cea 0x186c20d83ed0a1a 0x9cc3658435085e 0x2da402482410542) (w 0x11d43ab8b5916ce 0xbd630b861915ce 0xbd254fca0d0265 0x29543bc42f58a16)) (q (w 0x25acc4f3163f 0x1d5a3a2c7470e8a 0x2d3c52e47478e72 0x2d761018135169f) (w 0x1d1c5b3c32112d5 0x2da619b89168e8f 0x1d5c3a386e912a1 0x29b410189e08e8f))) (q (q (w 0xbd43a347578d9a 0x13c217acae708ea 0x25423a3c7551002 0x271c18d8b6d8dde) (w 0x20d43d14b6f85ea 0x2c0a5b8c77d0f47 0x21a439384d90dfe 0x4d402f8059134a)) (q (w 0x27fc3db87550ef2 0x3844fa86e71682 0xc2c48b896b03a2 0x254411c823d0642) (w 0x1d5630d86170dde 0x80c48b823916d9 0x14fc229860d13c2 0x13b430c86170bbe)))) (q (q (q (w 0x2dbc49a82f5138e 0x2dbc49a875503f6 0x1ede57382f5138e 0x25aa581c32116d9) (w 0xed43934b6f8e72 0x245c3ab875496e7 0x29b437789510472 0xbd457389c70f6e)) (q (w 0x1d5e07f85088eab 0x4ba3dbc6671611 0x2dd62788b09963e 0x2d025bbcb1f09e1) (w 0xfcc2774b7983ee 0x2df6086813296f7 0x25823aac4750ea9 0x2dfe0fd82030c1a))) (q (q (w 0x26f25c0c1bb1409 0x3845a18a5d0406 0x1dee41c877a94bb 0x93241cc2e106b5) (w 0x1bdc3934b4383f6 0x2e162a986b09707 0x14fc22a861b0092 0x177c27682f50c2e)) (q (w 0x272438e88da970f 0xb405681a50e72 0x155c274800f01f2 0x2b8c5a48477043e) (w 0xb6433086750cde 0x175c3588b010d52 0xc6c18583091706 0x3fc5c38239047a))))) (q (q (q (q (w 0x186c024841b07da 0x114c22b84550c32 0x1d54365853f0856 0x177c27682f50c2e) (w 0x2b64058ae707a2 0x15ac3bc883f14b9 0x249c59288a7025e 0x8f418d890915c6)) (q (w 0x115e4e186cb0472 0x1b9c22b86e91285 0x74430c861707da 0x250c1ce83048baf) (w 0x89c4e484571706 0x22dc2b58b7488af 0x8f418d8ae3164a 0x1bbc55f895313f2))) (q (q (w 0x175c22b85090b42 0xfb43e0880b015a 0x10ac30c861b0836 0x185c3aa86cb0a7e) (w 0x7442ef84ed05ea 0x2b8445b40ad95ce 0x2e0c4fc893715c6 0x1b2c11e831b0616)) (q (w 0x175e2b5889a88af 0xfb439c84571709 0x10ac22a861b0092 0xbd430b87550a7e) (w 0x1d7c3ff85df09da 0xc045c240ad815a 0x1d7e196896c88af 0x272419b8b0f1705)))) (q (q (q (w 0x1f0618086ef12ba 0x1ffe4ae83211285 0x9044a982a71705 0x2e0a405c3370642) (w 0x202c4b689390616 0x42c45f47c18f82 0x1f0437387fe9017 0x2b422b80490c36)) (q (w 0xbd43aa853f08aa 0x185c02485df09da 0x146c58940ad8c36 0x14c421e42f592b6) (w 0x1d561f689a908af 0x146c3e0c7391371 0x186c0248aef0eaa 0x2c3252ec617015a))) (q (q (w 0x2e0c17a8a5d0a0e 0xa9c1508237047a 0x2b430d804907da 0xa4c1c942f58c2e) (w 0x1c6438a8ad1069a 0x2c4252ec6c909f2 0x185c0248ae38a0e 0x1b9c46d4b0d8c36)) (q (w 0x1ee2587c05f140a 0xe9c10187b981b2 0x269c463899b1146 0xd745688b0f1462) (w 0x13e452e87190356 0x1aa45a4866f0d7e 0xc2c5c18309061e 0x28c60e882b50482)))))))) (q (q (q (q (q (q (q (w 0x28c4587c7391231 0x11c425684a10952 0x106c1f6853f087a 0xc2c5c185070bbe) (w 0x1f02518c0490482 0x18643788a310a62 0x2e0c18d80ad15ce 0x12417a82410616)) (q (w 0x2c3430d86cb0c2e 0x230452e81aa9463 0x2adc5a48a050d7e 0x10f425684a10952) (w 0x259c47f853100be 0x2e0c518895b1466 0xc6c187830b0612 0x106c1f686f10482))) (q (q (w 0x2b9c30c861b0092 0xbd43658617015a 0x9645714a058a0e 0x185c30d8049140a) (w 0x28c629889a8940b 0x1f044ad4ab7885e 0x964588851b160a 0x185c056861b0092)) (q (w 0x142c34086c895c7 0xfb44d9853f086a 0x186430d86170bbe 0x1a0602482410612) (w 0x232c45383a70f71 0x6ac1ae8ad10406 0x19bc52e8719137a 0x2d2435486bf09f2)))) (q (q (q (w 0x12842548aef056a 0x249c4e481d1095a 0x257448487551386 0xc245c186810a36) (w 0x90418d830f0616 0xbd45028ab715c6 0x2b9c30c861b0092 0xbd63658617015a)) (q (w 0x2c6a184c51b1621 0x1aac25b8a2b0406 0x2654285805f1692 0x26e43738ab71352) (w 0x2e0c1848907124a 0x154c1208273054e 0xbd419b832d0642 0x185c02482270836))) (q (q (w 0x2b457386190c36 0x183217ac6cb0e06 0x17c0994309881e 0x1a0623a89b68a17) (w 0x9423aac0dd0269 0x1a023dcc2030c66 0x2da056c2f5015a 0x2a2c176468180fe)) (q (w 0x2d6c0994a058efe 0x2a2e08588c694bb 0x22ea55bc2d1016d 0x1412571c8c700be) (w 0x17c3dc4ae7819e 0x2ccc58c87b8960b 0x5340664b0d80be 0x8e447f4b1181d2))))) (q (q (q (q (w 0x2db44e34b139272 0x2d2637389fe9637 0x271c58d830b0e56 0x186c254843508ea) (w 0x146c22b42f585ea 0x2b417a845787da 0x154c57740ad8092 0x14a429e8327087a)) (q (w 0x186c30b804907da 0x209430140ad815a 0xcec12042f59036 0x2c6e06181a288eb) (w 0x1b225adc53d0879 0xe525c2c35906ae 0xaa404f4b87869a 0xdce1bf83729713))) (q (q (w 0xdfe1cb826d0735 0x2c1c39584a916b5 0x14ec4eb439787da 0xa9c19384748737) (w 0xe5e024839b072e 0xfb412082a715d9 0x1eda23ac0490aa6 0x2bb633386fd1586)) (q (w 0x1c9425485370879 0x154c23a823715da 0x1241f6861b0c2e 0x2e2e37789ba96b7) (w 0x2d6e0568b5b128a 0x3841828a0d025d 0x257c4d581090372 0x16fc46689451252)))) (q (q (q (w 0x2bb43924a0d8ba6 0xe7428d8227141a 0x14844424a0d960e 0xcdc5ad8a0d15db) (w 0x154c23a8331046e 0x2b430d86170092 0xc2c5838afc88eb 0x1241f68475047a)) (q (w 0x272223ac61b0c2e 0x275c4a985210dde 0x186c056839708ea 0x2bf61fc8b0c941b) (w 0x944008b270165 0xfcc20984f3003e 0xbcc559824c9003 0xda4400860d03f6))) (q (q (w 0xad416c866f13fe 0x25b43588b010d52 0x269c02f89b901c2 0x12b457e89e31232) (w 0x26e44d384650942 0x14842968537087a 0xc6c49b83210dea 0x283411c823d1232)) (q (w 0xe5c23a889313ae 0x1241f6841b044e 0x2b430d86190c2e 0x94c58c844a872f) (w 0x93a23ac05f07f2 0x122c35546198f4e 0xaa405046f58d62 0x28365b881349003)))))) (q (q (q (q (q (w 0x2ace21a842b0a7d 0x88257ec05f04a5 0x36c44d4b078506 0x2c662ba84f0961b) (w 0x29d2593c0950171 0xf320a1c143028a 0x18821e6c26b04da 0x4aa5adc6390bee)) (q (w 0x9da5c6c0050006 0x2b2c2274b8f8d2a 0x208655488209597 0x13ca535c58d14d5) (w 0x47c4c54aa987f2 0xed42df87289723 0x17c02c885a9727 0xdd41c28276972b))) (q (q (w 0x2e662e38728972f 0x112a5cdcaf509e5 0x17dc30f4b9d963a 0xbc61b882f0973f) (w 0x200c3864ba181c6 0x2e8e32a89a09007 0x26525d2ca910bf9 0x106c3124ba78caa)) (q (w 0xbd617a88069753 0x13d2403c7bb1741 0x20d441144f5951a 0x2e8604a82b29047) (w 0x9025d5c14f06b5 0xa9c1888bad808a 0x2ec63378716975f 0x1c9a541c2a31505)))) (q (q (q (w 0x2ed63128bb38d7a 0x25dbc6870e49 0x8bc4f447518ea2 0x17dc31b86209773) (w 0x2ef602e844e9777 0x6a25b9c6b516e5 0x24405c4bbf812a 0x1a3c34382429783)) (q (w 0x2a5e1e28a969787 0x1f425e2c34f0d91 0x136c05d47d18fa6 0x2f263db8726978f) (w 0x2f2e33884010c0d 0x2f361c3837704ed 0xe625e7c0e31631 0x18721ccc26b04e2))) (q (q (w 0xbd42774bd18bee 0x29fe3708a7e85eb 0x1cac394868f0f6d 0x2f5635e860e97a7) (w 0xf043944bd78e2a 0x27825ecc7b704ee 0x8825edc9a507f2 0x18425eec023051a)) (q (w 0x10440046118966 0x2e260208b889003 0x110234dc6630d35 0xfb421f444187da) (w 0x17e61f885f8887f 0x104221ec3ed0879 0xfbc275441187d6 0x10661f5841889d7))))) (q (q (q (q (w 0x1052209c3eb0825 0xfac20b441587d6 0x1a0e3308682882f 0x8ca336c65f0cd9) (w 0xf9c1fe423383f2 0x109e1f4842687fb 0x82a104c1f70411 0x1b5c55c420b83ee)) (q (w 0x2d963688b649573 0x2f5a184c6d70611 0x9bc5614bd78da2 0x11d631984749587) (w 0x2507c6f7141d 0x1d24000474f8e9e 0x5e3ad80168003 0x9a205fc775017d))) (q (q (w 0x1eac13447498f52 0xd1e3e3834684d3 0x118a3adc7eb08c5 0x1fc423147758fda) (w 0x1eae3f984628f53 0x1e32231c7f508c5 0x20fc05f478d908a 0x1dbe41a876e817f)) (q (w 0x1dfa3b8c81b0ee1 0x1f4c3c5477f9036 0x1dce3e987728f17 0xd1a00bc7d3002d) (w 0x20ec3a443478fa6 0x1d6e41d875a8e93 0x23b2c83d0ec9 0x20f41344001907a)))) (q (q (q (w 0x1dd641e877484d3 0x1f5a3ccc8370f31 0x20cc3d447c79066 0x1f4e40887da8f53) (w 0x1d3a3ebc8110ff5 0x20443d5474f9022 0x1da63e487688f57 0x3a236c46d001d)) (q (w 0xfac00743ef87de 0x1f26472800e87d7 0x3a3edc987001d 0xfc400743ed87da) (w 0x119e233800e87e3 0x3a239c473001d 0x25fc00747eb9206 0x1fc64b8800e8fdb))) (q (q (w 0x3a3f9c975001d 0x263c00747f592ae 0x20464c9800e8ff7 0x3a40dc979001d) (w 0x260c0074833927a 0x20de43e800e906b 0x3a41dc97d001d 0x2164007483d9242)) (q (w 0x3e450800e907f 0x11da006c00d08ed 0x2c23b4007800e 0x11de10182ee8017) (w 0xbaa422c2030c05 0x21f654288598406 0x1c005800d1315 0x207c2ff48a193e2))))))) (q (q (q (q (q (q (w 0x240e11c862091cb 0x248633884cf0d51 0x24f62dc85c30015 0x1aaa4abc2930e31) (w 0xf2a4b8c6430d0e 0x1bdc55f8729055e 0x278c1fc89a692eb 0x269c31789e292f3)) (q (w 0x1cf439b89fe92fb 0x278431789a492ff 0x1eec41185fe9307 0x263e2ca871a930f) (w 0x13da4c9c73113f9 0x2c7c27b4bdf81b6 0x36c5f1c13517c3 0x2a141764be58ad6))) (q (q (w 0x1c641448a8097cf 0x8c456342898e36 0x1bdc39442318456 0x7ec113824e9503) (w 0xb341628276849f 0x2fa6081874a958f 0x4d205ec0bd0295 0xb745d540d781ae)) (q (w 0x4cc181825297d7 0x172c2728acc97db 0x4740664acd8df2 0x39c0a682df09ce) (w 0x1e9c3c08bec819b 0x34c086875097db 0x2fbe09a813301be 0x13ba5f8c315129d)))) (q (q (q (w 0x174c5404bf38abe 0x254c1dd88be97eb 0xecc1da88da97ef 0x4040974bf797ee) (w 0x17244504bf981a6 0x2e0c54084af17f7 0x2ffe0848b7497fb 0x2a02600c6fb0e31)) (q (w 0x4ca601c5d30776 0x125438c4c058212 0x1bdc5318bfd180f 0x2c00687f49813) (w 0xfe42274c0b800e 0x2c4084c0d80be 0x2ea607c9f9000e 0x2f02608c07b00ce))) (q (q (w 0xeec1f2406380c6 0x2fa60868be89783 0x141424980250829 0x304e36d80f1030e) (w 0x18e60880631315 0x305608e81231315 0x298a5c8c1271721 0xebc5404c178cee)) (q (w 0xd0a60cca630cee 0xeba60dc2ff05b6 0xf1c5404c1d8cee 0x30860ec8bc0983f) (w 0x197c3ad882b0cd9 0xb043a487b09847 0x1ec63ad87f68e93 0x2e823fbc27d0cd9))))) (q (q (q (q (w 0x1a1c55f4ba18786 0x2524613c953184b 0x254c4a68c189853 0xfa41f38b329857) (w 0x1b2434385f8985b 0x137c37b8abf05b6 0x256c4b3893912da 0xaac5644c2f8daa)) (q (w 0x7dc1284c318cc6 0x7745e04c3383f2 0x23042e9896c986b 0x30a66148950986f) (w 0x25ac4608c1f12d9 0x30e636f8c29062a 0x30ee02a80df0269 0x306636a83831831))) (q (q (w 0x1ca2617cc2f12d5 0x30f637b83c70ba6 0x25ac460896d1272 0x294c2e98952987f) (w 0x30fc61c86df062a 0x27fc2e988d894a7 0x27b43208a589873 0x198460e4a59934e)) (q (w 0x1ac261fca63183b 0x1b8c5294c418d0e 0x310e02f825094a7 0x1c005800d1065) (w 0x152c24a85cf188b 0xe0c51f8a631856 0x24e44a9894d0daa 0xc544714c2b92a2)))) (q (q (q (w 0x31263608718988f 0x1b541c18c4b85fe 0xa6c14e8194989b 0x312e36a8c4a8537) (w 0x26da627c6870e55 0x10bc30e4c518db6 0x3156343864118a7 0x180a62bc4df0a09)) (q (w 0x17c2264c598fee 0x317601583ea98b7 0x113a62fc05f0269 0x8f41894c618982) (w 0x17e45648a9718c7 0x1c5436487190526 0x319616d86d50dee 0x2df2633c73513c5))) (q (q (w 0x34c2784b7d809e 0x3400587ec98d3 0x1a1c3964c6b800e 0x81402a825498db) (w 0x314636a8c5098df 0x25b2638c77f025d 0x259c6328c738e6a 0x143c39a8c2e98cb)) (q (w 0x25ac4ad84df18ca 0x1df43d18252985f 0xc546174c65844e 0x31d639a8c2a985f) (w 0x31de09a8b7104a9 0x31d439d855d185d 0x188a617c7410e76 0x1cd44d34c758d0e)))))) (q (q (q (q (q (w 0x31ee39a89b898f3 0x25b2617c6e3185d 0x1cd463ec96b152a 0x15ac2b4855d113a) (w 0x1e7c40f860098ff 0x30ae18a8c2a9903 0x15a43a08c7f0e6a 0x7640b14c2f985e)) (q (w 0x320e163827698ff 0x1412617c6e3185d 0xc4a642c4df01e2 0x12428a4c87824a) (w 0x28fc4b64c898626 0x322e39d873512d6 0x256a605c9671815 0x173c2e48c0b14d2))) (q (q (w 0x25b4564868f157e 0x322c39d873512d6 0x3142534c74112ce 0x30aa534ca690e76) (w 0x1b8c39a873b07a2 0x2b5a534ca691857 0x2ffc49c447b88f6 0x2e0c55f8a97186e)) (q (w 0x36c1c68ac90d1e 0x31f437b889d0e32 0x1cd44b3896b12da 0x29a461787410e76) (w 0x1d0439d896a94d3 0x30ac53486d5185f 0x314616b885294d3 0x294a63ec2d710d5)))) (q (q (q (w 0x7440dd873b0e6a 0x197c2fe4a5394d2 0x322e3468abe94d3 0xe3460b4c8d8b9e) (w 0x12545314c8f8daa 0x1a3c6058ac91923 0x2f4c5c1854b0b9e 0x324e64786d512ce)) (q (w 0x323c6498a970685 0x1cd4617896712da 0x294c123812d0e82 0x5cc05b4a539856) (w 0x2c2e884cb0346 0x2da0b9c1230122 0x12d2615c0970996 0x25c2658689086a))) (q (q (w 0x89c1894c938ba2 0x341f64c9581fe 0x2f4c16783e4992f 0x187a64cc3bb03b2) (w 0x1a3c5644c9b8d0e 0x327e5238abf193b 0x328615b82bb0f5d 0x328e345823d0c3d)) (q (w 0x15ac4e38a95114d 0x1d044ae4a958ad2 0x2c40d4ca594a6 0x329e4e1800d000e) (w 0xc54654c6e31285 0x32b61d78bd29957 0x1c9a60cc9c31831 0x30642a58ca70d1a))))) (q (q (q (q (w 0x323c53183af092a 0x1b541c18a490dee 0x30664e1873b138e 0x329460c87351391) (w 0x32541284a5394a6 0x18e0eb80629833 0x325628a86c30c39 0x3296320842f0d0e)) (q (w 0x2ebc657c6bd0e59 0x1a1c63a8ca50c3a 0x1cfc4b44ca5885e 0x2a5c3944cb194a6) (w 0x1452659c6f7191e 0x32746044cb589be 0x27c46478a971706 0x32761a18a2d13f6))) (q (q (w 0x32de2cb85831141 0x327465cc73913f9 0x4b412389c51962 0x2ee264eca5312d2) (w 0xe745d783050c4a 0x91c392872b0d7a 0x32c637689e89773 0x14545dc8cbb8d0e)) (q (w 0x282c3f2844d0836 0x42409987770efa 0x16844fe805f0c66 0xeec65d872a9773) (w 0x17845dc88d7197b 0x253c4d189df09be 0x15142d089fd062a 0x32744e285df025a)))) (q (q (q (w 0x1f9422745e194a6 0x4cc2608bb98efa 0x235c0f4810910ce 0x32146108c1307e6) (w 0x22cc36d84df0702 0x15742b4856f136a 0x9ec2ff4c139346 0x1dd213dc81f04fa)) (q (w 0xea43d981910292 0x12f413d87490582 0xa6c2f284c10972 0x1ddc3bd878d102a) (w 0x52608481330ef2 0x52446b85d31979 0x27bc47a82b51826 0x277c31983d11312))) (q (q (w 0xc544a789a300be 0xb1c1d78bc88293 0x10d43124191859e 0x1af437e88a104fb) (w 0x27c465687250cf2 0xebc2868bb48537 0x17242e788a10cf2 0x12dc4f486af0536)) (q (w 0x94c2f28227045e 0x1df43bd87a3102a 0x27c43198cbb0322 0x174c1dd872a8537) (w 0xa6c099810911ae 0x52465d81911826 0x17c4ef863313e2 0x52618a894f1346))))))))) (q (q (q (q (q (q (q (q (w 0xe0c64783af1811 0x17840a489fb145a 0x294c4e289f113fa 0x2d541284149993a) (w 0x2fc214dc22f0c02 0x32740a482c18dd2 0x8bc128414994a6 0x1786374894e8753)) (q (w 0x32c43bdc6411949 0x2a7e54f83048f67 0x2f2616b81dd07c9 0x1eca604c39d153d) (w 0x1a1c37a47b3848e 0x304e34381910c82 0x17242e788a11962 0x27f418a894f0f66))) (q (q (w 0x327452989c513e2 0x294c64e82c10292 0x187415582768293 0x19dc35e86fb0c42) (w 0x2282160c71b0e32 0x27ea3d9c4c5099a 0x1ba44fe4c218e62 0xb5c1c08c35190b)) (q (w 0x25a446b8bf110ce 0x7440dd81cf1166 0x5265298149038e 0x1c5a529c739134d) (w 0x1bb44ce4c9d8df6 0x2afc65dc687194b 0x32fe00687f0997b 0x1cfc4d28cbd14a5)))) (q (q (q (w 0x2f6265ec05f127e 0x323c5408abf055e 0x330e31f8ca49983 0x15742b58a611679) (w 0x1c0058cbe998b 0x36c59e8a610b2e 0x17242e78cc517fe 0x269452989a10dee)) (q (w 0x2b8c28d89950e7e 0x2b8e02f893f048e 0x32f457185d314a5 0x17c4ac81490636) (w 0x2cf639f89a495c7 0x188a65ec73f136d 0xf541294cbf8d16 0x278a662c77d0f46))) (q (q (w 0x19dc38b4cc78e72 0x2542664c2771592 0x341f74ccb8e7e 0x165c36480070016) (w 0x17e416e868d0b06 0x25d437b8abf193e 0x1cfc61489510c26 0x226c4a686cf0e3e)) (q (w 0x30a60a4831b17ca 0x30a4666c73912a5 0xc6c28d89411676 0x332a614c14915c6) (w 0x30a4666894d1982 0x24e2614c1490636 0x5246148ccb8636 0x333e0058c5c9853))))) (q (q (q (q (w 0x173c52385971889 0x33341c7894d0b92 0x2f9444d873f12a2 0x24e428d89411676) (w 0x2b8c0a48c290636 0x1c9435e861e9853 0x1f04622c63f0d0e 0xc14113822f135e)) (q (w 0x42409987771416 0x1af430e4cd18746 0x311434380ad0e4a 0xf245e94c458c7e) (w 0x26cc6608cbc99a7 0x1fba668ccd11192 0x1f022d1c5ab0b46 0x16ae0a4851b19a2))) (q (q (w 0x16ac668c51b12b5 0x16ae6148ae30292 0x33561ce8a811679 0x4244638cc11679) (w 0x26741178cd5153e 0x268652989a1188a 0x1eaa66aca5509e5 0x328425c84bd17e6)) (q (w 0x1e8c3f28253181a 0x18cc3bc877d14aa 0x12e46064bf387f2 0x2fb414d87e9084e) (w 0x1eb41ea81ff08ea 0x30ec5f78be90fba 0x11d65f9813316fa 0xe841cf83f90c66)))) (q (q (q (w 0x209c1ea8bec97e7 0x311447843d594d2 0xa6e0fb88f90536 0x20a44c086850c29) (w 0x26443ef8c450e56 0xa6c5f983e9185a 0x18cc1ce83a507aa 0x3304468429b87f2)) (q (w 0xf5662289eb13ce 0x32521f4cab507b1 0x2a246078ab30d12 0x2b341c780cd0c7e) (w 0x27fc45b88db13da 0x4b439f86ed07aa 0xfe45f284ed0bbe 0x1ce454f810901fe))) (q (q (w 0xe3c625429b8536 0x7dc6408c328c2b 0x32840ff82548d0b 0x109c3ec87d304d2) (w 0x1f94606844b0972 0xc0c099877d0f46 0x18cc1fc8685073e 0x9a61168229045e)) (q (w 0x4cc2ae8ad70ef1 0x27ac4f38109193e 0x303a181cc4507aa 0x10d437c83d5801a) (w 0x2a244fc82c114c2 0x27e41ea47d3871e 0x1a2421a862287ab 0x1f4c2c183d50fb3)))))) (q (q (q (q (q (w 0x27b41c7863f1512 0x1ce418189ff116e 0x8bc5f286cf0e7e 0x26841fc829b044e) (w 0xc0e0848a9e8537 0x2a04660839d119e 0x1cfc39c89e113c6 0x311466347d393ba)) (q (w 0xa6c3e9822f13b2 0x1bb44b1429b8292 0x1ba44b68c450fa7 0x1be421a8c0a8fbf) (w 0xe3c5308a890582 0x1b3c2ae856912d6 0x1f7a414c63f12ce 0x2b8c0a485ab0536))) (q (q (w 0x174c464429b9852 0xe8c28d85ab9372 0x1ce42d547df874a 0x1f7c54f81090a36) (w 0x269c2e988c68fbf 0x1f7e3ef81489343 0xe8c4f185d3119d 0x143463a4a69874a)) (q (w 0x26e44d78ab58c7e 0x89c11787390a36 0x52466881490fbe 0x1f7e14d8c2915c6) (w 0x118c213855f15b1 0x234a56cc3f90fba 0xc0a469c9f70ba6 0x174c46143038746)))) (q (q (q (w 0xe8423a4bed9322 0xfe43198685073e 0x94c3fb85fc88eb 0x1fa43f087a7103e) (w 0x18cc22e84b9181a 0x205c2f247f787f2 0x2b643f28567097a 0xfe456cc4271666)) (q (w 0x43441887f70fba 0x1e8c12847f7953e 0x1d443be820517e7 0x40c08687f717de) (w 0x1cfc23a86ed153e 0x11d61fc86330d0a 0x312a124c24918b1 0x9541ec81fb06ba))) (q (q (w 0x205c2f2855d0492 0x1f943e887a7103e 0x12e460687e90fc2 0x18cc1fc873f08ba) (w 0x33c3ee883115b2 0x18cc342813517de 0x9a4116822f07f2 0x178c277424988ea)) (q (w 0x29543f28269889e 0x18cc12487790efa 0x234c5f68c3907f2 0x92639f85a11342) (w 0x11d64d38ab51339 0x11d41fc863304d1 0x89c1178a550fca 0x4cc54f87790efa))))) (q (q (q (q (w 0x92612483a30212 0x89c1178ab513b1 0x174c4678109153e 0x5241248a6913c6) (w 0x20a456b42498e72 0x4cc3bc86ed12c6 0x2f9444e8c370212 0x11d61c78a8884d3)) (q (w 0x92457a86e904d1 0x524614829b0fbe 0x2dc4099424995c6 0x320a14dc25304d3) (w 0x1c944fc4685859e 0x9223efc6630cce 0x1caa124c149065a 0x15a44a847f78d2a))) (q (q (w 0x258c3768cca902f 0x7444b68c37188a 0x207c2fe48298376 0x24e4374882891a7) (w 0x92419681d10636 0x10c464b42498292 0x2f740be44318852 0xb2405b482985fe)) (q (w 0x1874155824094d3 0x19942fc4ab58c42 0x2b666038a628bf3 0x9260a485250491) (w 0x12f42a3876b011d 0x11342ec84c10972 0x188c0ca841b0952 0x26fc62286870b42)))) (q (q (q (w 0x8a4116878d0fca 0x1ddc3be8227045e 0x4241d18133153e 0x27044bb85df1196) (w 0x1c9a047c05f03a2 0xb243db82770782 0xf2416c476b85a2 0x1cfc4e38c8f1706)) (q (w 0x173465386f50ed6 0x91c62286870baa 0xc6c4a1808f1386 0x2c2a047c95d0c66) (w 0x2040c3476b8d1a 0x2dc6347872695c7 0x286a5f7c73f138d 0x26fa603c6750b22))) (q (q (w 0x250c0478c0f8dda 0x5244de89970636 0x25405b408f8492 0xf243934c298592) (w 0x2fbc4ae4c2d8d1e 0x1a743934bef8492 0x332456483c114c6 0x8bc18188cb185a)) (q (w 0x2fbc37b831b1286 0x270c367863f137e 0x265c047805f03a2 0x23e0a4824912ba) (w 0x23c619c7391391 0x250a047c24912ba 0x30de0a482490636 0x2a52281c50305fd))))))) (q (q (q (q (q (q (w 0xac22d4a958aba 0xbfc4148221015e 0xb741a98bff019e 0x12a466482d91196) (w 0x1ac455f82a30baa 0x329c262868d1706 0x11d41c78a610b06 0x26a464786f71386)) (q (w 0x166a057c6cf0a62 0x2f645238ad90b9a 0x2ffc4658c2d1592 0x2a5405788a701b6) (w 0x1bdc64785311352 0x91c2ef87391392 0x7444e181490d9e 0x30dc047824912ba))) (q (q (w 0x524047865517de 0x2be08488ca811f 0x5260a4832d011d 0x3182124c7dd084d) (w 0x19ac2fe4a9580b6 0x124420a466b87ee 0x209454c84ee97df 0x30ee5118266986f)) (q (w 0x316605c8019016d 0xc1213fc27f0411 0x187a1d1c1090746 0x1c7c30e8397872e) (w 0x12a4289843c98c3 0x31c0b14c81808e 0x2e400c808a9907 0xfc0504019816e)))) (q (q (q (w 0x5ec0454c958962 0x2e41438021092e 0x12a4220408b8166 0x325e337871482f7) (w 0x332e37c8c9f8da2 0x112a66bc6870321 0x19c43054cd987f2 0x337633886b299b7)) (q (w 0x90a66fc6770e35 0x338602482ab0c36 0xff256acad500e9 0x2ea3eac7450faa) (w 0x85c3044ce380fe 0xfe417a4ce58ce6 0x1874056861e85eb 0x33a62fb860899cf))) (q (q (w 0x33ae31c85f70e99 0x2d2676c5251209 0x7cc64a812b0072 0x2f7a0cdc19b0a1e) (w 0x165451f4bdf87f2 0x17dc6734c958712 0xa841214cef8c72 0x33ce26a86b299e3)) (q (w 0x1b2267ac3f909ed 0x260267bc6cd0bee 0x31c43de4cf98dda 0x2f9267dc2ed18e3) (w 0x2f840974be5838e 0x36c0e3856b19fb 0x3406198891e99ff 0x4ba681c0d9025d))))) (q (q (q (q (w 0x15ac27b4d0583a2 0x1bbc4bb4d0781b6 0x342e54682ec9a13 0x6a2686c68f0e55) (w 0x2ffa687c72b0562 0x1b8c49d4d11835e 0x17d268ac9891a27 0x10ac30e4d1789b6)) (q (w 0x285a68dc6931a33 0x170c39540838106 0x13d41764a178d1a 0x2ec63688bb09a3b) (w 0x87268fc0e305d9 0xe2438d4d21851e 0x349634986249a47 0x1412693c3890e31))) (q (q (w 0x17543954d298c0a 0xe1c38b4d2b8d1a 0x19f436886f71a5b 0x34c637b8aa09a5f) (w 0x342230cc619104d 0x1ba44c84d338a52 0x281c1ae87190dee 0x38427988090eba)) (q (w 0x30b269ac6cb07ce 0x1d744134d378dee 0xbb4521816a9a73 0x34ee346872a9487) (w 0x17d267ccc4519f1 0x1ba449d4d3d83da 0x34262908d089a7f 0x24ea6a0ca890825)))) (q (q (q (w 0x35164bb8d438dde 0x351e1f380e109e5 0x33ba6a4c68718c1 0xbec3044d4b8d0e) (w 0x4ca6a7c7171a9b 0x10dc28a4d5180b6 0x354e1b882ec886f 0x28fa6aac6a107c9)) (q (w 0x98c17f4d578aba 0x356e16986b29ab3 0x35761f38b59025d 0x327264bc6f7192d) (w 0xa8c3574d5f8cde 0x2a6e2db8a9a9ac3 0x32526b1cd0b09e5 0x342449d4c958da6))) (q (q (w 0x3512684cd131312 0x1bdc5d84d138a4a 0x34ce699893a9a8b 0x2ea6b2cd471a01) (w 0x35a62698d678102 0x3846a38b1f0261 0x35ae1c78a6e9a8f 0x35b637b838f1761)) (q (w 0x5243768d4b1301 0x34244bd893b1a86 0x33e26b7cd3310f6 0x247c6a3810917da) (w 0x25cc69f89911ade 0x25dc684897b0a36 0x344c4b7805f1a86 0x33e649d8d3310f6)))))) (q (q (q (q (q (w 0x34fe6a1851b12ed 0x4d40e8833712a9 0x3594404878101c2 0x34cc43d8d3f12e6) (w 0x33e44808d0912f6 0x340667c89011a02 0x2b3469b81730489 0x2c543658d3515b2)) (q (w 0x227c4c686f7188a 0xda44c88bed1186 0x255437483a306ce 0xd741338337044e) (w 0x247c5a08a0703f6 0x16c42b82d50662 0x1f143ae8d01009a 0x34fc4b98d651012))) (q (q (w 0x25dc67c89010cae 0x25bc699887b1a86 0x25ec49d89851a26 0x1ac20b9cd151a12) (w 0x12943554857898a 0x1a44355489f8d66 0x24ee123865c9187 0x2e4a4c2c68d0d51)) (q (w 0x34843034ad98dee 0x2c5635c86c30c1a 0x182a5f6c5bf157d 0x1b4452b4cf98ce6) (w 0x325e3688c9694af 0xc9c4aa873d1311 0x1c92680c173063e 0x1a1c5f64d098b7e)))) (q (q (q (w 0x25ec4c889771302 0x1d0439b86e10dbe 0xc7c4aa8d01131a 0x25ee0b983271312) (w 0x8ca4c0c5c31915 0xa3410e47998f32 0x340633986089323 0x2762689c3c70625)) (q (w 0x34ce4de8d158dd6 0x1dae23284c70ed5 0x2c003800d0fe5 0xf045f54d359366) (w 0x9dc3db837917d7 0x5fa69fc2d10592 0x1aaa6a1c58d0102 0x1c6c568868b0586))) (q (q (w 0x2274530891c9a8f 0x8726b2c0db01c2 0x1d341458d6f8056 0x29bc38a86bd0c12) (w 0xe3c44e4d718cde 0x35d62fb89029ae7 0x1d4255ec1d11579 0x20da6bbc0d501ca)) (q (w 0x2234003800b001a 0x2c6e0608b1a9af3 0x2a6e2bd84e51535 0x2e0a6bdc35302c1) (w 0xd2413b4d7d952e 0x35fe38c87150526 0xbe606282f905c9 0x35d2681c1af1a05))))) (q (q (q (q (w 0xe2438b4d758c7a 0xe526c0c6b70d7a 0x14221cac26b04e2 0x10845c04d838836) (w 0x7e46214d8580be 0x1cf44714c4383ee 0x362639d88ec9b0f 0x7dc6c5c3f90c01)) (q (w 0x363e39e88f49b1b 0x2e7a6c3cd8711ed 0x1a3c6be4b9f847a 0x1cdc39e88f911ee) (w 0xc54471826b11e6 0x31526c8c31b11ea 0x1b7c4784d938bee 0xdcc5648d869b2b))) (q (q (w 0x364418d88f511e6 0x364602c81349b0f 0x24f400680070f91 0x32cc2c5857b0b86) (w 0x23e447688f7148e 0x23cc39b87410e7a 0x311c6c3831b11ea 0x311e33a8a628f93)) (q (w 0x23826c3c5bf1501 0x1bb44784d978dc6 0x366e10b8b649b33 0x2e0a6cec6e311e9) (w 0x352c0474d9f8d0e 0x23e4198832d11ba 0x21c437688f10dd2 0x1f2447086ef0666)))) (q (q (q (w 0x23c29088ec811f 0x1f2447086ef11d6 0x36862488412811f 0x13c2472c8e50f3d) (w 0x23c6ce4da38ad2 0x32fa047c7c911c2 0x3fc28a47c9846e 0x36763438b30997f)) (q (w 0x10f26d2c1c30269 0x36a630f8da78956 0x36ae36b84050a09 0x23e242bc68d10ad) (w 0x1d0439a88e314a2 0x2a465488b2294a3 0x33aa6d6c58f0e31 0x1afc2824daf89fa))) (q (q (w 0x36ce3478bcc9b63 0x23825d5c2e11755 0x1b8447a86ef0642 0x280c02f88e69b6b) (w 0x42c0dc841b08aa 0x168445c8c751602 0x1c941e3830b152e 0x1a1c63086bd0e4e)) (q (w 0x1bac47888f30c7e 0x36d447186e711f2 0xc9c438832511ba 0x1bbc47086e111ea) (w 0x352631f8d4891e7 0x36626c6c6331b19 0x23e445c85d3188a 0x1ed450586e90746)))))))) (q (q (q (q (q (q (q (w 0x21c41928b7911c2 0x7e429088ed0676 0x23cc475808f11be 0x3840e88c5e83f3) (w 0x1494476887111ce 0x23cc47585210a52 0x1ef43bf808f11be 0x21c20fcc1f911ba)) (q (w 0x23ac0fc8b790a52 0x7e604788df11e6 0x7e43dac51b11d1 0x238a0fcc8f311d6) (w 0x23e245cc1f9066e 0x23c42fb8d490dd2 0x363462188ef0c5a 0x23cc475852511ce))) (q (q (w 0x208c3d188b911ba 0xc844708b410f76 0x238c19c887103ee 0x1ed404788df03f2) (w 0x1a6a047c8f311d6 0x7de35586b3094a 0x1b7c4708a5111e1 0x23b404788f50dc6)) (q (w 0x1ed6015841283f3 0x1c6c30486070b2e 0x133c35948718da2 0x1b7447a48b98cea) (w 0x1a1c6ca48dd811e 0x23d42df872511bf 0x1bdc47988eb011e 0x7e60fc88dd11f2)))) (q (q (q (w 0x23863de8a9915c1 0x23da473c3891511 0x23c6c741f983f2 0x237c39548e983f2) (w 0x365a46fc08f11ea 0x23ac2df88df076a 0x23e447488e311e6 0x362404788f511ba)) (q (w 0x23e04788f503f2 0x298a0fcc97b10f5 0xb5c61a487b8d96 0x237e3688d5e91bb) (w 0x1f22471c1eb1a85 0x11c43b547c98c86 0x1dae3198c0c88e3 0x35c2474cd5d03f1))) (q (q (w 0x1b5466448eb8d9a 0x23be3218d4691db 0x1c20cdc5ed0335 0x3f2037c06f0006) (w 0x304a038c0f9000a 0x11f423d40f988d6 0x11ae32588ea81fb 0x60a09bc1370335)) (q (w 0x118a0cdc48f0926 0x35aa23dc55f0ace 0x1afc694447d8b1e 0x165438c871b1896) (w 0x333a475c0f1071e 0x1ac434888f1801a 0x1054131825f08b2 0x9dc01584910442))))) (q (q (q (q (w 0x1bec37c828f0a0a 0x312c38d86670d7e 0x1654078838f14c2 0x2b1443f48f38da6) (w 0x2b2c27748f5972a 0x1f5247cc3f911ef 0xb4435947d5811e 0x2a34179497b8cee)) (q (w 0x15741ae84f114a3 0x24e2562c7150e2e 0x2de618d8acb8dde 0x58a5cac52512ba) (w 0x6140c3800503b6 0x19dc5eecbdd0442 0xe3c17f871b0662 0x1b0437c86fb08fa))) (q (q (w 0x1b2c06d8d65113a 0x163c44e4c0d819e 0xccc43c80db181a 0x160c5304c0d92be) (w 0xc6c5ab4c138df2 0x2d5e1c78a4712da 0x30d65d886bd0c11 0x2ec435e852510e1)) (q (w 0xe3c4ae81490cde 0xccc43c833111fe 0x2d5c2c7895f0b2a 0x310e22c86a890e3) (w 0x21c2664c5f90d91 0x21c618d89390dde 0x192c667c6ef0291 0x23fc43c893910e2)))) (q (q (q (w 0x257c19883330636 0x20ba438cb570b1e 0x7fc33684c30fae 0x1dac30085fd08fe) (w 0x2f8c3f288230386 0x1f5e5ef805f100a 0x30343eb833310f1 0x11bc24e859b0bbe)) (q (w 0x21c444e870308ca 0x256432b88ff0c4e 0x25844ad865515ea 0x5a23ebc55d0c96) (w 0x257c5b58a9500ea 0x1d143b4858b028e 0x151c41588311816 0x8140ff8c230cda))) (q (q (w 0x17f423f849f084a 0x208c3b58b330c02 0x2f7c06d88050fca 0x15743eb833310f2) (w 0x21c444e870312aa 0x256432b88ff0c4e 0x195457a863f12c6 0x23c325896112b6)) (q (w 0x1bdc372896c828f 0x208c2fe86690e2a 0x21e45ef880502d3 0x2e6a23fc6cb0666) (w 0x15ac6068169100a 0x256c57a814708fe 0x189c438889d0d96 0x192c4b0863f12c6)))))) (q (q (q (q (q (w 0x1c6a0a3c65512b2 0x146c4ae41698922 0x18fc4b181470dd6 0x24e428d8afe828f) (w 0xbec5d8447f8636 0xfcc3a6860b0d7a 0x2564337805f17ca 0x14844af8b950292)) (q (w 0xcc447f8b7912ba 0x227443c847f12b6 0x1ed20a3c14710e2 0x151e304847f891e) (w 0x11ea0a3c333028d 0x23c59184f31aee 0x17d426a85408ed3 0x20ae37589e88faf))) (q (q (w 0x319c4e5482f8dc2 0x21c64ee8c6a9063 0x1c6a4aac6f70d91 0x21c25abc677071a) (w 0x2f4a5bcc57b0b16 0x2afc34782931afe 0x1c5433a88710b72 0x27744c08b79147e)) (q (w 0x18c448c4b798dee 0x2e6e2728514972b 0x6a40d581d502c1 0x3036371895283ab) (w 0x1cd44ff4c678dba 0x1a543114c6b8e76 0x350e3708ca89a53 0x253c6a3c6ef1389)))) (q (q (q (w 0x1cbc4eb4d5d9a86 0x213c0e488949abf 0x6d40df884c9acb 0x198c5c741bf9aca) (w 0x16fc28a4b8f8c4a 0x133c2c685f49acb 0x35c61dd8b989ad7 0x14126c4c1df0345)) (q (w 0x4ca6c6c6b70d86 0x50a6c7c10b0372 0x23c1184143811e 0x1d1604787448463) (w 0x1d42000c08f0001 0x23c3a54751811e 0x1d3e047874e8e97 0x1eb23d7c08f0f5d))) (q (q (w 0x23c53a47ad811e 0x32860478ca094eb 0x2fa23a4c08f0e91 0x23c6bb4be9811e) (w 0x35de2a585d8811f 0x3656447851d1389 0x365e28d85351105 0x14a44404d959b2a)) (q (w 0x36663788d951352 0x36d64de82031211 0x9c01181630309 0x1d143b04db7800a) (w 0x1d3c3ca406180c2 0x2afc4a8420b8416 0x2c41d476192a6 0x36e64e8800d000e))))) (q (q (q (q (w 0x36ee33a84cd0d51 0x35e26dec75108c5 0x111a6dfc5970b06 0xf926e0c4b9083a) (w 0x170c6bc4dc383d2 0x371e1da8af09b8b 0x5a26e4c66f0d65 0x1be42cd4169891e)) (q (w 0x2e0a6e5c7170e36 0x1b045514db39b66 0x373636f89ec9547 0x3644524dcf8dba) (w 0x61a6e9c0e11ba3 0x188a6eac2950526 0x2e742fe4dd7967e 0x32c2ab8160973b))) (q (q (w 0x376e10c860a9bb3 0x377613582710725 0x347a6efca970e59 0xf421e4d1f86ce) (w 0x378631b861e807b 0x18726f1c20304a9 0x1994331861f0092 0x379e36587169bcb)) (q (w 0xc126f4c1b70269 0x199c6f34deb8212 0x3840984de78cc2 0x37be1f984f69bdb) (w 0x199c33183dd0e4d 0x37ce39a8db89be3 0x37c46fac6e513f1 0x37de376894c9be3)))) (q (q (q (w 0x18642ff4df98642 0x1ef43bf8d028c33 0x37f619085529bf7 0x37fe6f8863f13cd) (w 0x37fc30f8de51bf9 0x37c44f386650cc6 0x37c620d86229bcb 0x1894189841b0ead)) (q (w 0x37f636e89f88eaf 0xf7433186670e4e 0x104a6f2cde513e2 0x1b2c38a4dff8052) (w 0x181a700c6610cce 0x752701c6091ade 0x75600480450082 0x2744702c4db0d51))) (q (q (w 0x1994330866319ce 0x19843318e049c0f 0x9cc13782d91c0b 0x1d044e84e099bca) (w 0x381c4f88e091c17 0x379413782d912ce 0x1cdc4fc4e0784e6 0x37943a089669c13)) (q (w 0x259c2df8e089c1b 0x1cdc3ef4e099bca 0x259c70689d11c12 0x3794703863f13e2) (w 0x383e37089c29c13 0x381c31f89f11c12 0x38262c485f49c0f 0x27c2708c6431c0d))))))) (q (q (q (q (q (q (w 0x14dc21e4e138e82 0x96430f4e158a42 0x386639b89f09c2f 0x19943318e111c2d) (w 0x199c68446659c0e 0x1b7c4f34d098cc6 0xc946fb4e078cca 0x381c4f8866513ce)) (q (w 0x385e39c89d09c23 0x386e0c180210301 0x198c35484db1c2d 0x9cc13782d90cc2) (w 0x385e7088de512ce 0x279a569c3f915a5 0x270a6fbc6651bee 0x387e2948e1d8dd6))) (q (q (w 0x1792710c66513ce 0xd742ae83d914b6 0xad4330887b1c02 0x1c9c1ce8de512ce) (w 0x198c33387250b42 0x296c39f89f494b7 0x12dc710888d03a2 0x274470389f10d52)) (q (w 0xb6470b89f91c0a 0x9cc331826f1c22 0x9ce6f289670cc2 0x954101831b1261) (w 0xad43e68df70f42 0x27d23d0c05f13ba 0xf641ae873f10f6 0xad433081d10f42)))) (q (q (q (w 0x1e861ce8de512ce 0x1c9c3d08e211119 0x189c33186670c96 0x37944b38e1304e6) (w 0x1e845d18e128f43 0x1e861398de512ce 0x244c706865713e1 0x2e62139c2730f42)) (q (w 0xc1c36447a1878e 0x279c6848e1c860f 0x9ce13989d10cca 0x1f360dc810b1405) (w 0x19944f382731be9 0x24c40708be284e7 0xfe40e8814900be 0x17c12a466593ba))) (q (q (w 0x296e024843e9263 0x198c33385c70e49 0x198433186aa9733 0x7ec1794de584e6) (w 0x37de41185fc9beb 0x111a700c0e117cd 0x1c52702c5fd163a 0x381e33086670b1e)) (q (w 0x15742ca86651365 0x9bc6f387150726 0x1bcc33082750cce 0x9be0a489671bca) (w 0x279a13ac043087d 0x19966f2863f1bf2 0x108440a87e318b5 0x27440e8826f0bca))))) (q (q (q (q (w 0x199c38a855d0bd2 0x279c32586f30c4e 0x198c35784b70c7e 0x19944b382730cc2) (w 0x379432b89131746 0x10843e6426f8b42 0x34245cc89c311aa 0x9bc4fa873f13a2)) (q (w 0x279c4fc87df0b42 0x17c33289670c7e 0x379432b89131746 0x9ce1fc8be284df) (w 0x161c0e289b301b6 0x381c38a88b10aba 0x1ce439989d113ea 0x17c332896704de))) (q (q (w 0x2e8c37986610cce 0x192c4ee86571226 0x387c446426f9bca 0x379431f89e704de) (w 0xed4371894c84df 0x9bc4f886670e4e 0xd7417645e98cc6 0x259c2f48dfc8cc3)) (q (w 0x4ba2f4c26f13e2 0x9fc2fe46638206 0x3446de427f8c02 0xfe42b184ee8ccb) (w 0x1bce3a78ca08ccf 0x7fe0ff82bb04a9 0x2c423d8c7b10985 0xb8e27182e30236)))) (q (q (q (w 0x383a3efc26f1c31 0x27c43ef89f91a12 0x17a470585e904de 0x113a137c26f13e2) (w 0x8b43a545e980be 0x135c2a047df8f5a 0x163c69147e38bea 0x223626d86ae902b)) (q (w 0x1892458c5d318d9 0x1d7468f48d58a26 0x89611282669227 0x4c24a6c0e50e95) (w 0x307a4b3c04f021e 0xaa412149b38b8e 0x344c1e381a90082 0x344c44a49c383b6))) (q (q (w 0x18524e8c89b116e 0x171c4e146158b1e 0x277639b89ec9387 0x1ea63d4880f0aed) (w 0x2e425680910881 0x171c68b49e788b6 0x171c1e3872a93e3 0xc544a949f58d0e)) (q (w 0x2c461c18d7293f3 0x24e446089b312d9 0xa641194b9992be 0x302a5d1c25104aa) (w 0x3722684c57d0b1a 0x1cbc4b54d738c9a 0x37961378cb29b7b 0x379e101836705e5)))))) (q (q (q (q (q (w 0x2f4a6fcc737116d 0x118a64ccc99070a 0x81c1794dfd883a 0x2ca4189420786ca) (w 0x9bc36883e50512 0x21b469888909653 0x34c643a88851126 0x24fc46389b3134d)) (q (w 0x382e18c89449c0f 0xc4a3ccc7990f59 0x1d0448e4e0d8d8a 0x384611f86209c1f) (w 0x2e8a709c64118e9 0x1cdc6de47978f2e 0x36f615c87ac9747 0xbca70bc72f1349))) (q (q (w 0x29ba70cc1fd06ca 0x1b446244e1d86ba 0x19f43074b299652 0x18dc3438bd09893) (w 0x278c4d988ce9c3f 0xff2710c9471396 0x203c3ad87c7083a 0xff62408577101a)) (q (w 0x15de44d83891271 0x2a5a3adc26f1af9 0x158c3f747c784de 0x1f1c189480d8ae2) (w 0xaf615e8dbc901f 0x2a5e4e5858f1155 0x35f64cc858f1145 0x36f6337864d0c15)))) (q (q (q (w 0x2582711c36305d5 0x24da712c96b192e 0x10412149f993f2 0xd746fa8bd69c4f) (w 0x29da5ebc66f14de 0xa2c5e98abf0692 0x9bc37b8bb11b7a 0x37d61c48a6e94ef)) (q (w 0x2a024c8c0231321 0x307c4604e29876a 0xdb41794e2b9272 0x1a1c6f0436d83fa) (w 0xed43944de18bee 0x108c029844a9c5b 0x252c65989f69c5f 0x12ac3544cb384de))) (q (q (w 0x382e70588849c63 0x2afa719c6bd0c0d 0x18dc3034e358d2a 0x28a43688e378bee) (w 0xeba71cc92b125a 0x9bc13b43af84de 0x283e1378a0e84ef 0x2cc2517c26f145d)) (q (w 0x9bc5684b3184de 0xde6137837895a3 0x2e5a1b9c26f06e5 0x9bc5854b9784de) (w 0x2a0e1378a829617 0x2b225e6c26f1799 0x9bc5ec4ac984de 0x1e137800697b3))))) (q (q (q (q (w 0x2b1a144c26f0511 0x9bc0054ac784de 0x36137800c8017 0x330249ec26f1279) (w 0x9bc1604cc184de 0x64613781908583 0x32b2476c26f11d9 0x9bc3424cad84de)) (q (w 0x335e1378cd68d0b 0x35fa218c26f0861 0x9bc4774d7f84de 0x34fe1378d3e91df) (w 0x3672478c26f11e1 0x9bc6ef4d9d84de 0x375e1378dd69bbf 0x36ca59fc26f167d))) (q (q (w 0xeec627426f84de 0x382e70589289b67 0x1eba41ec0071079 0x3441943a18742) (w 0x1a2c5d04e3b800e 0x345a5d0c23d0592 0x343fd4e3d83be 0x39063498abe9c7f)) (q (w 0x1c006800b1069 0x391639d89fe9c87 0x20f2723c673075d 0x33e241ec00d0016) (w 0x2f4a724c64f041e 0x343f54e4b8f8e 0x163c51f47eb800e 0x393e6168bd89c9b)))) (q (q (q (w 0x2b24728c3c91a19 0x395616e89749ca7 0x246c72bc0e110ed 0x396e03d802c9cb3) (w 0x38fe003800b1c7d 0x1ebe1af83650f5d 0x24a272ec3c104ed 0x2b2272fc88501c2)) (q (w 0x7344264e618d1e 0x343e1e48d0e909b 0x2c9443680e310e9 0x39962c18db89cc7) (w 0x21e2523ce53148d 0x6f44254e538e7a 0xb0c16582769ccf 0x39ae0858d029cd3))) (q (q (w 0x39b60ed81ed1181 0x245c47e89b31175 0xf0c1de82769cdf 0x2e0c25785d89ce3) (w 0x160c6054e739502 0x39de73488569ceb 0x1c5c35982a51591 0x1b5433a84cd1b76)) (w 0x17342ea8c0a9cf3 0x1cf7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,130868728892618215167950853),(12,515044718053547161499015979150),(30,963883583378350217),(48,178283314408939000453610389508),(49,5030552625516973389041000359534712),(55,900812294652559497),(56,954862087519273109),(65,4462669916623847844076646281920645),(69,66800826099900788803485832),(71,15089819494550180372486),(86,1121523314164293729),(87,7895918079571503816727),(94,10404368998033204142103),(95,1878015339741216787),(102,968373436358566035),(107,10330320812410021150725),(124,1148544912331448513),(126,229253879308365),(155,4523492377869821477881241731743884),(161,2150128559605231334346751075393563),(163,1139547607808778304),(164,8412530502476195242009),(170,9224371956933029240979),(179,93391733318650081631698956),(180,139101979844796),(185,1491011),(189,1035950524204638342),(200,140203706032305),(205,7564052382712339865754),(223,711654512695975969),(234,549711270910478348705445650567),(251,9372008966515296960686),(252,548888),(255,89464348029149190027550728),(259,11363649248705133256724),(260,10773132750418941878276),(261,247607956756593339174915981316),(274,4706083583113257583045430704406660),(280,2150190453584585897409895756611588),(281,10847144912193109417990),(292,15053002578593220976646),(295,10921224683490514436137),(308,1337586683192983560),(311,1148557006153957565),(313,250091696365773224897927086088),(314,1035941177416278159),(315,12483674284),(317,1878058225996537901),(318,8781690634858913194150),(319,881501563393400291938766487556),(324,9335151500565008490670),(333,257506036793998641153001570312),(350,14610298719827592028177),(352,76473561146695387469889724),(369,959367336615452819),(372,227799103071321209012989624332),(376,11363757328497979400212),(378,32644834507276464907952164),(380,102266796662933),(385,19647073881740212246355976),(387,9224471039422762574007),(388,8560320698775009263749),(419,1950092727538901018),(438,11363433064927097757716),(441,106115557138606),(444,103915996954781),(447,1135012671898681500),(458,1135012671898681519),(459,75264413966151874183225470),(460,1135011022027219100),(461,1144051204818452576),(464,122105418783589787358388268),(465,11437274089914821238809),(468,89464348038150891455676424),(471,140200686117036),(486,1144019871287582878),(490,1144034165945630846),(500,10957658747848140128288),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(510,1382790498649770401601173323471359296974061572),(520,1026937276964864197),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1026937276964839556),(531,12027736550504854511622),(536,8043748802220925706372),(539,8191322758109539254407),(542,963883583378350214),(543,1035941177416278150),(544,1035945575865442438),(555,1121513419029667974),(561,15053020595190753755202),(563,112709740839044),(565,9335174023513095176360),(566,113809252466820),(568,9408974512256620175567),(569,120406322233476),(570,139101979713693),(571,1387164214124421140),(573,123314344747336099095494722),(574,1139536614907093149),(575,995412079304810661),(629,981902380739747986),(634,1391662868097171476),(641,604181540181999570305777287332),(645,10330505466592283009046),(675,4949492321115697447302158857339077),(681,100067437764742),(699,9334903781686459678748),(721,119688342092277903713206338),(725,8228216247351033626654),(747,6715317457704702353462),(752,136351656697976),(756,99135754491495030840434713),(764,15436906723),(773,1062977070777794724),(776,131401304367238),(778,9335065910730000933012),(780,32644834507252272699064356),(816,169337474686996),(817,10330424396850718212115),(818,17614096554156082120614521895129235460),(819,12544348975607361216585),(821,13134644787616005333065),(822,1639378441399271468),(832,62870636653085369849487502),(833,1135037413527748780),(834,12953534641),(845,1144045712428351662),(889,2150098845719447346883892655210500),(890,130857454641328),(909,139104060407996),(910,12618009843414641926169),(930,1751936540138848260),(931,229254349103124),(932,32038895664264827462058000),(933,1787965337157812228),(934,9187541525778134745284),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,10330415389651463372805),(939,56829324605287432133439569433671221335),(940,851279296895164548),(941,1148557009173799084),(942,3547445),(943,1144051206697500736),(944,8781650078267037679670),(946,3219725),(948,462801633332184016474497205829285567700998),(949,99135643833552435346219033),(951,3481873),(952,3514641),(953,3547409),(954,14499618272979467206722),(957,9408879931166014644392),(959,3514649),(960,3547417),(962,3416349),(963,2793757),(964,3514653),(965,3547421),(966,3383583),(971,7951437456570546440298380358909958),(972,262474118076966323544475885574),(976,1148555359033942175),(977,3481897),(979,3547433),(980,2515281263158786803703400460992540),(981,14942340130748496445506),(982,1783483730447679532),(983,14905446628856040955950),(984,262472305868950137102397882384),(985,1117012568382709880),(986,954875284611965093),(987,140204578291884),(988,89464237222577360865640456),(991,1535774205734584345),(992,1144030860094898241),(993,3449143),(994,3547447),(995,140200551833772),(996,127006881996969),(998,28412966809700321191993352),(1000,3547457),(1001,126456722620471),(1002,247610980104290664207699984388),(1003,614086269754247217548077826200),(1004,1044962121573064870),(1005,80273342496875),(1007,17613609726801645310645872814238875652),(1009,5030594721826793206153853552230545),(1010,3481929),(1011,9408830389920510238877),(1013,8043708269822064246824),(1014,1026900988382969956),(1015,14610298737421724516418),(1016,900800198816596040),(1017,954843394345042004),(1018,864771401797632064),(1019,1148544913472209071),(1021,1134987379439861884),(1023,1121513960731312182),(1024,113260906135695),(1025,1535796199658586172),(1027,15643401971191922327581),(1029,6715326459403781218327),(1030,119688268305299409180672066),(1031,9408663734191759081622),(1032,1143994578694602878),(1034,1139540463197888669),(1035,9297978721614351212598),(1036,3514721),(1037,963850593599782998),(1039,3416421),(1040,3121509),(1041,3481957),(1044,40546078726349731936860903593536077972),(1045,136354877866071),(1047,16644882519),(1048,1144039664711049316),(1049,819735405523927094),(1050,1035908187637710950),(1051,684627416702812184),(1052,9224227824150620070042),(1053,1008886589873487968),(1054,981897982156111924),(1055,657604719426961424),(1056,10330361346455935041553),(1058,107598382910851808959569961),(1062,5756032705080064180249),(1067,1148545462221480112),(1068,1387164214594281513),(1080,1026940575633997924),(1085,1148557009912430780),(1086,1878056573977665577),(1094,1071986468787191953),(1103,129757943029936),(1104,1117012568181407864),(1112,9408965504506736918687),(1116,1139538264174731440),(1121,1062977069301235887),(1122,711649014467035166),(1129,1878060425221546052),(1130,71939609680768615469858967),(1134,1148524020469325969),(1135,139103590383803),(1136,1391665616876118045),(1137,8301958157414907936913),(1138,1337628469937086500),(1139,139101979811997),(1140,382842804113686548),(1141,9335151505514488570013),(1142,1139548157161939118),(1143,9335115477817450897565),(1144,981897982156251301),(1145,1139536064345972893),(1146,900803498021822473),(1147,31435465893739874790965256),(1148,31435797966661148203360264),(1153,8560329705973257527465),(1161,1950105372258115613),(1168,1071984270032773325),(1176,89464347903039054343864345),(1181,9150634525732254580777),(1182,1148541615004549255),(1190,119989023840511190087385094),(1194,9408979022453182972082),(1195,9335178535360200933549),(1203,10330568516986596392967),(1208,1148547662855143593),(1210,77078356052838589796892830),(1212,9371972920119111884869),(1213,1139538263033618577),(1214,9371972920119112179817),(1215,139654889152577),(1216,140204712927439),(1217,9298185943824139755625),(1218,1148547662922514639),(1219,1391671665465532452),(1221,1116972980930379896),(1223,1139540462392541341),(1224,98967322140813),(1225,1144050653183541345),(1232,8228216240753963761694),(1241,1148557008301383839),(1249,5172583969358076896419974768468118),(1256,440756830163169145189180882972),(1262,1144040757310308417),(1267,315820256148460409418912161102249963167880),(1272,9408852908465047462033),(1274,1148544913673478303),(1276,1144020416680345652),(1280,1265563178176659478),(1281,28412966809682178847457288),(1282,154485410668564),(1283,1387155418501259289),(1284,3383639),(1285,3383607),(1286,1337586683192967176),(1287,77078356115904377541337238),(1288,1071984270166614182),(1289,1144031961485680726),(1290,140203706269907),(1291,140202833731774),(1292,1148557009912430812),(1293,1148557009039884501),(1294,56826191963905616159858828),(1295,1387141674135953433),(1296,981885336094474395),(1297,126456656355462),(1298,84120693112872),(1299,71334740735372763992096820),(1300,1067452076055625780),(1301,1067469668241670228),(1302,134702322122872),(1303,106115691282591),(1304,1121513968449011796),(1305,864757104790536256),(1306,65976335400984),(1307,136899466100808),(1308,84120693375048),(1309,1121479876542005272),(1310,65977140707352),(1311,1148557009576755388),(1312,9150310206077084893214),(1313,27807507699133690547486740),(1314,11400380605617169367072),(1315,9408979010358152175775),(1316,1148557007965921461),(1317,123705326469192),(1318,1148555358832697503),(1319,140204511649982),(1320,1535760461839237140),(1321,1144024263025033281),(1322,3416405),(1323,1139538264443338948),(1324,76775128442215457117487176),(1325,1035941177416278183),(1326,1481701871268839432),(1327,65974992961560),(1328,1139548159443640477),(1329,1148557009576886460),(1330,810732053619867700),(1331,7822288786995836600404),(1332,7674633752568625479820),(1333,68009641365164960433545370),(1334,136905640345652),(1335,139103590645948),(1336,139104060145843),(1337,139104663568468),(1338,262470492037476332793191841836),(1339,9408979014206577254596),(1340,140203773083820),(1341,139104663568436),(1342,1139548159443738805),(1343,17047683159),(1344,140204712902846),(1345,105015844151461),(1346,3416373),(1347,139102986543292),(1348,139101979771037),(1349,7379409246058533036055),(1350,2793781),(1351,382843355278901268),(1352,1607840598483181641),(1353,3837377677627759034388),(1354,99135754568056224505602065),(1355,9335079443514820132892),(1356,3514709),(1357,1139534415481462938),(1358,1139548161054310493),(1359,18740379517029239962648584),(1360,1139548159779184797),(1361,139104060407987),(1362,140204176031934),(1363,703187724824897537175839735820),(1364,1531279404348022804),(1365,1121512861085368344),(1366,1121495823218556952),(1367,136892821962776),(1368,1121512861085384728),(1369,8523404684932469547160),(1370,70126220951332925597876358),(1371,7674624745369370738828),(1372,8560320698775009566884),(1373,9003029041896664555698),(1374,711652310518341665),(1375,140204713033950),(1376,1071984268623077543),(1377,8781695134059420057773),(1378,626473226745202337637497864212),(1379,106115355779217),(1380,139100905971886),(1381,105565330792512),(1382,1139531116677685405),(1383,62871706505693199774892168),(1384,139100905914525),(1385,107598235323379624643567657),(1386,2150158270771006118234128973406212),(1387,229254349103172),(1388,9408979012007084171447),(1389,9224471039422762541239),(1390,89464348029142593159110694),(1391,9335151503865624019122),(1392,1531277205324603421),(1393,66498484090639526938181777),(1394,864774699862466584),(1395,9003002017000365522965),(1396,13134536684180303421481),(1397,1071984268153512112),(1398,1121514514916573208),(1399,1071984268556165296),(1400,100065759387672),(1401,1071984268623323309),(1402,8412616123095850721344),(1403,864791192402665526),(1404,9003056068993060806852),(1405,1121502422301589544),(1406,89464347903039054343880729),(1407,117660629598263),(1408,130857454665901),(1409,1135044008248049751),(1410,89464237222577360865640473),(1411,1026918033095172228),(1412,1535745066797285396),(1413,9298230997419579539660),(1414,6715317451105014849557),(1415,1144006670838931496),(1416,1139514621720789020),(1417,8523260544995784310824),(1418,70126147096801536703266948),(1419,3514697),(1420,1531292598487195668),(1421,8191075032088595030158),(1422,2924873),(1423,2793753),(1424,1950076232515354632),(1425,1531279404817883209),(1426,810733700538114069),(1427,62870636662092569238446216),(1428,5132016672759906699228910445658262),(1429,169880721203220),(1430,3726656680787848798228),(1431,1144051207502807094),(1432,9298230997419579277484),(1433,99135643779503741924089881),(1434,67102393593621030745907350),(1435,9003029041897000100018),(1436,8412616116498780954676),(1437,8412616117598292582454),(1438,1135017063770292289),(1439,1040433780048076967),(1440,1387155418031357977),(1441,10921215611965601529864),(1442,99135754459968184181399577),(1443,9335151507164830122148),(1444,139654889177175),(1445,1261083214357930004),(1446,1071986469257322701),(1447,154484940767252),(1448,2531609),(1449,7379400237759766667285),(1450,2924841),(1451,139102986346669),(1452,154487088513044),(1453,1121523316177813670),(1454,30527332484806378459922440),(1455,71333560125763489279221905),(1456,756683907134595081),(1457,864783495955488808),(1458,9335097462319832473764),(1459,1135044007576961088),(1460,1135044008248049704),(1461,864776896871931929),(1462,138550679928919),(1463,1135012667737473121),(1464,140204511314095),(1465,1148552611127369911),(1466,3394583733124747935764),(1467,154487558414356),(1468,9408979022453317312612),(1469,186930197921877),(1470,10330424401798990340103),(1471,4949482415780776796520441406890021),(1472,3579060201952221798408),(1473,140204713033918),(1474,1099002567986733211),(1475,9298023808193998979227),(1476,113260906021007),(1477,123159664394295),(1478,963857191877664901),(1479,77077544414117043620905126),(1480,9150553435095270719608),(1481,9408965501208202059959),(1482,9371702663459204046949),(1483,106115557081245),(1484,76471642207855933670211614),(1485,999919528229519510),(1486,32644834507266018540814344),(1487,8781695141208258961583),(1488,1040432130981879953),(1489,138551351042169),(1490,1535786853541388356),(1491,1121524414547656776),(1492,1071983720075149383),(1493,75564874335441879613825181),(1494,819750800968704151),(1495,105014636109975),(1496,139105000005820),(1497,140203706310846),(1498,9408911461310067622054),(1499,140204511650014),(1500,10367538587771379154952),(1501,127008962560166),(1502,99135754491495030840434705),(1503,67102393539577835217404049),(1504,9408708775685859311775),(1505,1148549307894653062),(1506,9003029036947452944562),(1507,8301827554674377588872),(1508,869299194304913553),(1509,9003056068993060806857),(1510,139101174472878),(1511,1531292598487392285),(1512,1071984270167023814),(1513,140202632265900),(1514,9261364533069014925476),(1515,93096623194273017586163732),(1516,1148539962448511135),(1517,9298185943824139460677),(1518,310374907631947240924395466014091417723028),(1519,102762421323924269040902169),(1520,1265562078530797588),(1521,27808430103891370167140360),(1522,3579051193653321211912),(1523,229252201357332),(1524,14647012062339038109700),(1525,77078245219249011094184093),(1526,1148557009174143191),(1527,1067478469435760772),(1528,1116998822607650870),(1529,15680200859556904206344),(1530,1148557007630352543),(1531,869299739899117598),(1532,10330559504839942021139),(1533,77078171589914098054824056),(1534,77078356169944825700270200),(1535,27808430045344575414018068),(1536,1139544860908814523),(1537,1148557007630377119),(1538,10330424396851120906248),(1539,140204712829133),(1540,57728237199601030846922760),(1541,981897982156210240),(1542,139650191573113),(1543,126458199195703),(1544,62871559003799854209179781),(1545,139102919237789),(1546,9150553421901131186296),(1547,1148557009576493229),(1548,6004063715210746646649277042057224),(1549,5030641754480161663230886806749332),(1550,1148557009106772159),(1551,1148557008100057247),(1552,1135043454063018081),(1553,37480722203628425615786028),(1554,140204712976606),(1555,9335092954868961230902),(1556,7674633752569565028492),(1557,7637744768021773295756),(1558,140204511191199),(1559,138551350992993),(1560,1139542110049312935),(1561,1144031959606542401),(1562,76473561164710336339083428),(1563,196269000269892),(1564,9298163434072474353694),(1565,574473698510493251341944684678),(1566,1148557007630295199),(1567,9408979022450968223932),(1568,1148545463832150192),(1569,1071986469257158853),(1570,1148554809681100897),(1571,1148557009576632508),(1572,76473561133181838197891236),(1573,9335043396581295685780),(1574,9335043399330074755220),(1575,140203236507838),(1576,869294795519344656),(1577,8781695141208057897161),(1578,1148544913740849353),(1579,9003002018100078477460),(1580,7674638256168252850309),(1581,99135754491495030974652441),(1582,108312969494662),(1583,10330505466592283009044),(1584,9408961004756541432034),(1585,8523251546600273993878),(1586,10367822327740365086728),(1587,17047142521),(1588,1531274456545304595),(1589,139654889152609),(1590,1148555359436914878),(1591,89464348029139843910148101),(1592,1391629878721429524),(1593,1144019866589339712),(1594,1148545463832068262),(1595,257506036793989633953746812936),(1596,1144024264635850824),(1597,1144030861705617492),(1598,1144020420103487504),(1599,65893578449967793822720146),(1600,122608969900183),(1601,981886983952621719),(1602,139654620708919),(1603,7932955736241568268447),(1604,549710364954001423877824233607),(1605,140204712902863),(1606,140204712845519),(1607,140204712566957),(1608,9408979022452847386812),(1609,1040449725315408017),(1610,1148557007496159389),(1611,140204712960220),(1612,9408839382824771641501),(1613,1148545463832297638),(1614,1139544861982556347),(1615,139105000005852),(1616,14905446628855839596585),(1617,1044962122311065775),(1618,126457259556919),(1619,981902380337037398),(1620,117659958976598),(1621,963876435277062230),(1622,140202632290476),(1623,1148548762098712766),(1624,136354877866039),(1625,9335052399928568274998),(1626,999917329072046230),(1627,9335169515514481582200),(1628,1144050652847808577),(1629,1148549310041358391),(1630,1135023660840157249),(1631,999917328870719511),(1632,1148557008100040863),(1633,1121524413742252087),(1634,84930876043463644256976904),(1635,1144039656389353537),(1636,9224471041622993944754),(1637,139103590645979),(1638,1144014367420325942),(1639,8412530502474114867225),(1640,1121514517600829504),(1641,1148539962515619999),(1642,229253879201812),(1643,140203236270257),(1644,99135754586077220420763656),(1645,1044961021390258340),(1646,1044961021591658672),(1647,139102986404013),(1648,131404995559591),(1649,62870636653085369849487496),(1650,9003056068993060610221),(1651,9187550532977523703905),(1652,9003074085041173471396),(1653,1121526065091354820),(1654,1121514515990118440),(1655,1121527164602982497),(1656,1035925232349929606),(1657,1062977070509400240),(1658,12544240884268099248148),(1659,9224493560170953719986),(1660,1044961020786090148),(1661,2213847997219260776468),(1662,27808430103891370167156756),(1663,3579051193653321211926),(1664,9003056068993060544676),(1665,10330415389101976133654),(1666,10330613566177009647636),(1667,12544222866020157857817),(1668,8302030241949530955840),(1669,187470759501844),(1670,140202632265903),(1671,9408839372927153725590),(1672,27808430045344025523986452),(1673,9408663734191356371094),(1674,126459138834519),(1675,1013431976714305681),(1676,8781695141208057831625),(1677,9408884439714182586569),(1678,3394583752918306299924),(1679,1387155418836803613),(1680,1067452079008948356),(1681,1139540462862344349),(1682,9408879933364501004454),(1683,9335178535359059861661),(1684,9408884439712303276198),(1685,140201625632927),(1686,9335178535360133603501),(1687,1148557008569901229),(1688,45943830283361617287807000),(1689,126459139768420),(1690,981901280825409620),(1691,140204712517791),(1692,2924853),(1693,140202632405182),(1694,8302034753246813757597),(1695,9408654726441876037777),(1696,76472380410940788137238660),(1697,14362787961),(1698,140204712960188),(1699,136353804124215),(1700,140204444541154),(1701,1148554809681158241),(1702,73753182904656193364926645),(1703,626473226745202418463415222453),(1704,10330505461644010897425),(1705,1387177408263856148),(1706,8818611126460476784800),(1707,1148557009576493149),(1708,73753072026006976002859156),(1709,1062977069368484009),(1710,16644751542),(1711,1144037459044016224),(1712,1071986467646464175),(1713,382843355748802580),(1714,9408852905719624155286),(1715,62871706577752443885592712),(1716,7563957791726800871560),(1717,1013431975707672733),(1718,1148557008569802909),(1719,887308094182588581),(1720,1148555359034024095),(1721,1139536613766406320),(1722,1040457421293019305),(1723,8265145769249180598430),(1724,981897982155882520),(1725,981889732597473426),(1726,9335047906772287815708),(1727,9335178535359059845294),(1728,1139540463332106397),(1729,1540340480276619286),(1730,31133418915280303409061913),(1731,1148557008301646014),(1732,68010268423848631332905102),(1733,13134550210373489336356),(1734,1022438075987951764),(1735,10330568530181138620424),(1736,10330361346455935025169),(1737,1148544913942175945),(1738,117106042126360),(1739,136903492550680),(1740,136894969708568),(1741,9335097462319832539309),(1742,77078319204407881946759340),(1743,140204712976574),(1744,1067469673342738564),(1745,1531292599292960788),(1746,10330307299411780313096),(1747,1076477972109123718),(1748,574474002033391393989526339718),(1749,8449599694789079015572),(1750,9335178535359395365021),(1751,9187541525228378890453),(1752,9261364524271848161428),(1753,1148544913472233631),(1754,8412679160296561352741),(1755,544759510679549850211432243333),(1756,1008926177124515936),(1757,1139541563179376841),(1758,1139536613296603300),(1759,9335047910074916995096),(1760,99135754568063921825587268),(1761,7121298999746992775313),(1762,77077323039688356548247576),(1763,9408708777333515542552),(1764,1139538264443191472),(1765,626471413061271037147977580700),(1766,139653412798585),(1767,17047535737),(1768,7822122094977765023765),(1769,954848886466486293),(1770,8744747577974843482260),(1771,71939646596761015184359593),(1772,116010960257179),(1773,8707908163811694452869),(1774,864795044384989340),(1775,9408965508355497320620),(1776,140203236565158),(1777,89464348029142593159110664),(1778,1148557008100057269),(1779,93091014645392451370721300),(1780,10330316306611035054088),(1781,11437260579115939127321),(1782,10330559516384411435016),(1783,1531332181376016404),(1784,1071984270166507591),(1785,8265123243004034801785),(1786,1139536614571647133),(1787,1914089222240510020),(1788,1144000075379777564),(1789,11400326545377130127382),(1790,1010191111911895880212456988738),(1791,954875284611965077),(1792,1878047777884643353),(1793,604186074354943536044875022504),(1794,32644834507269867032854596),(1795,76472860026247664137322526),(1796,8302034749398522790045),(1797,1008859096713429016),(1798,1022421581300023446),(1799,864790092622602292),(1800,8560329705973257527431),(1801,1148544912062988454),(1802,1121520016099434630),(1803,1135017065783959624),(1804,11363487112520941248532),(1805,8117414157133615939717),(1806,139103590645821),(1807,140203236565190),(1808,76472970373431441928667166),(1809,1387177408666705956),(1810,9408830375071331418176),(1811,1035923583082487951),(1812,1148557008100139191),(1813,77078356052838581608562718),(1814,1148555358832697527),(1815,99135754523020228232028167),(1816,1062977069368598727),(1817,9261364533069216522436),(1818,1148557008704356527),(1819,1099008066954502340),(1820,76471790025018298937933876),(1821,8043708269823003770934),(1822,1013431976714297489),(1823,1135026966690889852),(1824,1148557008704356559),(1825,1035947774888738918),(1826,1144052852273913953),(1827,1148548212476879039),(1828,125907236135081),(1829,140202632208556),(1830,9408979022453115682973),(1831,1148555358832525471),(1832,140202632143007),(1833,864774699728445464),(1834,631425892784853725417055871134),(1835,6715299436706505596949),(1836,6715425574331791884309),(1837,59243416400319521383055493),(1838,1148522920018280607),(1839,8264952076524132671509),(1840,1148557009240957109),(1841,810733705034899477),(1842,76472823227379098217324640),(1843,5608458752490387791896),(1844,12483698857),(1845,10330568523584068886553),(1846,1013398437381013534),(1847,77077322791938689929117726),(1848,105015642783903),(1849,77078356061860084581908638),(1850,76472712479359561232523328),(1851,9408884426518365159593),(1852,9335178528760983527605),(1853,9408843892471847182400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c006800b001d 0x39fe145871a9cfb 0x2e0a586cb0d10ed 0x2b2438c4e818d2a) (w 0x3b441b4e838daa 0x36e2742c86d01ce 0x22fa743c5cd0baa 0x2c3f54e898b8e)) (q (w 0x38ee0058e3a8fd7 0x5600a83650415 0x22da105c3ab04ed 0x1bec13b4e8b8ad6) (w 0x82e1d8820a9d1b 0x3a3e06980df0ea1 0x9da748c4c70be9 0x203259ace71166a))) (q (q (w 0x1b447194e938e96 0x38ce64f864f0cde 0x2b4445c82a51b75 0x3a5e262869a9d2b) (w 0x27ca74cc68507c9 0xdc44014cb39966 0x262a401cbcf0aea 0x188274dc1210236)) (q (w 0x223a6d4c6471b52 0x24b274ec8b301b6 0xf146bf4e9f8dd6 0x22dc06d88929d43) (w 0x120624087a89d47 0x187a3d4c20f16c9 0x15f44504ea58d16 0x132426888a09d4f)))) (q (q (q (w 0x9dc3db8bea9d53 0x2c265848b1897d7 0x17144504eab838a 0x3abe2e28e909d5b) (w 0x1aba758c48b0be9 0x7145ba4eb38d22 0x3ad644788b31d3a 0x3ad275bc5cd1141)) (q (w 0x2dea75ac8b30ad6 0x123c2094b7b94aa 0x191c34a8c609d73 0x30de61b86009d77) (w 0x3682231ce8f08c5 0x368630686090052 0x3275ec56916e9 0x13ba75fc57d0b1a))) (q (q (w 0xe2448e4ec1974a 0x10747494ec39132 0x3b1634688a09d27 0x1f5c6b5872b0afa) (w 0x2ee65dc81329d8f 0x2b42764c1eb1a2d 0xabc6bf4ecb855e 0x2f62766ca81157e)) (q (w 0x334c5ec4ebb9d76 0x3b3e33b887a99a7 0x253a768c73312d1 0x3b4e19886e1062e) (w 0x3a9a76ac55d1521 0xf0473b4ea78b1a 0x76c3eb8ec71d4e 0x182a73bc6590b8e))))) (q (q (q (q (w 0x2282763c6710802 0x3b4a76bc5b90b86 0x175475b4ed38dde 0x3b662a5859a9d6f) (w 0x247276dc7050bf9 0x1a3c5984edd866e 0x246a598cb97070a 0x3b861928edf8dde)) (q (w 0x3b4e76986e11266 0x3a92771c5f71a91 0x1af437d8277167e 0x15ec2c5883c9dcb) (w 0x3ba60e688669dcf 0x275a775c14d1315 0x196c4ce4eed8e66 0x2a3468f465b8c8e))) (q (q (w 0x46c09087fa951b 0x3bc639989fa9ddf 0x223a779c4cf0825 0x357277ac6e10646) (w 0x3bd677a8ef78a0e 0x27f277cc73f13f5 0x3bf63708efb8e66 0x1de277fc3c30625)) (q (w 0x110c2a04f019c02 0x3c0e276812d0a0e 0x235c782c1b919f5 0x13b475588b31cee) (w 0x38409683690a0e 0x33ca755c9a313a6 0x22cc16588030cd2 0x171c1e38e7717a6)))) (q (q (q (w 0x444085894f11ae 0x3c0c4d186591d56 0x4b4769850709da 0x27ec37089d31dfa) (w 0x1cfc37089691dea 0x33ce37089fb12d2 0x253a73bc1b710cd 0x3bf618e8eab8dde)) (q (w 0x13343594f038dc2 0x33ce7818cf29e0f 0x33ca784c7331125 0x1bbc4a94f0b864a) (w 0x3c3e78586e71e1b 0x33cc19d832515e1 0x38459d8d629e23 0x3b8c4a44f138886))) (q (q (w 0x1bbc1928f130dd6 0x24fa789ced319e6 0xda47898f158dde 0x33cc29b8ed3064a) (w 0x33cc1928f111596 0x6e40974f0f9e1e 0x3c4e39988b69e23 0x202278bc3251271)) (q (w 0x14dc49f4f199642 0x3c760858cfa9e37 0x347a78fc3251595 0x2db2790c779150a) (w 0x33cc7878f23864a 0x1bac37789489e1f 0x3c9e37789449e4b 0x3c3e7858f0f0e7e)))))) (q (q (q (q (q (w 0x3ca63988d4912d9 0x3c3e7858f0f1595 0xcdc7878f0b16d9 0x545a04cf399e6) (w 0x4d200ac0e105da 0x28246c14f0b838a 0x253c41787771aea 0x3840e886ef025e)) (q (w 0x15ec2c588a09aeb 0x3c3e33b82769b07 0x36ec75b4f2b8e36 0x3cb637b8bb70d0e) (w 0x2e0a1cfc39f0741 0x347a1d0c6950792 0x163c45980e31656 0xf243944f2f8aba))) (q (q (w 0x1bdc368871915a2 0x3cce33e8a629e63 0x160c79ac7c71ce5 0x2b4473488c29e6f) (w 0x39a444f4f3986fa 0x193c3378f3911be 0x227e2cb85831142 0x3cc438a867b1d6d)) (q (w 0x3722798c6f70da2 0x3a545444f3985a6 0x15042dd86591142 0x76c2c78eaf0fae) (w 0x4b4679850709da 0x1f5e37089d31dea 0x12062d785b10901 0x240c1ae86b7147d)))) (q (q (q (w 0x20bc20d82ed0c92 0x1b9c4fe84810a12 0x282427983f91346 0x1de43bb8a8514aa) (w 0x42c0dc812f16ea 0x5942c787d711ae 0x3844c48cf30e06 0x1b844e98ed31dea)) (q (w 0x33cc4d98a7e8903 0x16c637089d30b5f 0x42c324ca051a05 0x22cc1b385b111ae) (w 0x3bd407086e10902 0x3a9413b44819da6 0xc4c36282e10b63 0x19dc47749039ce2))) (q (q (w 0x253c39c84809d2b 0x367c4174f3b8dc2 0x3cec4fe83c71e7b 0x3cee370894f19e6) (w 0x157479e8e950f8d 0x3ad45ba8a7f105e 0x74479d88d70216 0x3840968cf30902)) (q (w 0x1b844a78ed31dea 0x198654286608903 0x4bc4fe8779147e 0x235c08581b90dce) (w 0x3bd4070858f0fae 0x12044ef86d11da6 0x1f5e37089d319e6 0x1b844e985af129d))))) (q (q (q (q (w 0x42c790812e8b5f 0x22cc0e285af11ae 0x3b4c77a80e10fae 0x3cc465c45af8dc2) (w 0x1f5e4ef889f13be 0x227e08585a91ae9 0x325c0fd848f0c15 0xbcc75b864f0cde)) (q (w 0x20244fe875d183e 0x22cc1b38ae10e72 0x16bc44f88d70fae 0x1b844a7848113be) (w 0x3b4c77a80e119e6 0xc744b444818dde 0x141c6ae86e10902 0x15ac0e38b748b5f))) (q (q (w 0x1ae03589e68faf 0xb0244fc33b10ed 0x25224f3c7c915a2 0xc9444f4d75864a) (w 0x35d41928c26913f 0x15ec2c58e3a984f 0x2a043498e351afe 0x25143b089490dee)) (q (w 0x1d86365870312a6 0x1b9c37585a1184d 0x3c426baccf30b5e 0x3a243b04e958216) (w 0x3a261928953128a 0xff400a8549017d 0x14241fd83f90846 0x29545048d1f09e6)))) (q (q (q (w 0x2dd43bc8777150a 0x42c0dc8e9511d2 0x1bac744401581c2 0x91c44f8d75002a) (w 0x33cc2d787031da6 0x4b429f40158dce 0x110c28384ed113e 0x562d780150bbe)) (q (w 0x251205fc89f0b5d 0x152619283fd9e36 0x227e2e685d51c75 0x28244f3841b0e39) (w 0x2dd43bb889b0aba 0x22fc0858e950fae 0x309c3438dbb113e 0xc944a4895303a2))) (q (q (w 0x2b4438c471d8d96 0xc9438e893e91d3 0x5407085490cb6 0x3b4c67985af0dce) (w 0x224a00ac6eb017e 0x17545ec40bf8676 0x1c6438b8dbf0cee 0x152637b8c2d15a2)) (q (w 0x39d200ac6ef0029 0xcdc78f465b8b2e 0x80c1fc8a8e8e3b 0x30b61c48dac984f) (w 0x33ce25484a10be9 0x21da6bac6bd1761 0x13045de4dad8642 0x2bc61908af0977b))))))) (q (q (q (q (q (q (w 0xeba73ac6ed10ed 0xe2451f4e899a5e 0x3b4e1ed826e9d6b 0x80c5494ef5947e) (w 0xce45784a9387f2 0x2b2e1938aca9e37 0x1bdc39384af1501 0xc9c37689389e63)) (q (w 0x1ca41a886c89e77 0x302c13b854b0a9a 0x298c62387190cfa 0x258279ec6f70d96) (w 0x258a549c9591526 0x2b2c43c4f3f8dd6 0x17ec5144acb9e36 0x3d060a3891c9e37))) (q (q (w 0x21026d3cda71569 0xb3c3594841839e 0x3d1654284769e87 0x3d1e404875d08ed) (w 0x1ed27a4c1cf1b21 0x11ac67586090b16 0x15dc51f4f4b8cde 0x3d1c57084f10aba)) (q (w 0x1bbc1908953128e 0x2b2c07086e70d96 0x311c2a58e3a9e9b 0x3d3e37b86cb0e32) (w 0xd742bb8d0b15c1 0xebc5408f311e9e 0x1bbc07089531a5e 0x2b2c3738f4d0642)))) (q (q (q (w 0x3d4619088fc9e9b 0x3d3638e8f4d0dde 0x3d4e19683211235 0x3d367a68f558dde) (w 0x1e047108e6b152d 0x157427888091e8e 0x3c9254bc0e1147e 0xf6c3938bcd0d2a)) (q (w 0x2a5c735c6f70642 0x38ea54bc6cb165e 0x25141d7857b1e62 0x1b2c6238a3f0642) (w 0x2a5c5978d2f1cd6 0x3d343738acb0dde 0x30b63658c2c952f 0x28fa54bca971ea9))) (q (q (w 0x1b2c278855d1cd6 0x6bc097877914aa 0x42c616889701b6 0x242c37b8d711176) (w 0x1b9c7a68a971232 0x1d6a54bcacb0e3a 0x2b441c88c2d8d1e 0x22742ae87191ae3)) (q (w 0x1bdc7a38ae109e2 0x2b441e28f309cd7 0x1c0c7128bb10cb6 0x3cf27a3c9610dee) (w 0x33bc349869515a2 0x227479f8f578bee 0x192c3054f598fae 0x2b1424781fb1eb7))))) (q (q (q (q (w 0x38ac73d867b0e2a 0x25847ac810b1182 0x1b9c4b686f71cd6 0x23fc36586ef1272) (w 0x1c7456580e1152e 0x17ec29b8a929c57 0x1c7456580e111fe 0x2a4e54b8e2b12be)) (q (w 0x2d0427983f316fd 0x2a1452a86390bee 0x4c4375877912c6 0x258429b895900be) (w 0x38447f86cb1526 0x38ac4af871d1596 0x42c5cc471d952e 0x38ac373871d0222))) (q (q (w 0x2f6238eca971596 0x2a041e48ac91e66 0x2a5c38e8f408793 0x2a4e34486228e3b) (w 0xc01d841908b5 0x2dfe37788fc9597 0x18cc4b18ee312c1 0x297c29e89590c5a)) (q (w 0x1bc443c86e712da 0x23fa5cccf4d0e3a 0x19dc3e34e2b9e2e 0x80c5628e6b9b3e) (w 0x1bbc49c832511fe 0x3d0437b86cb01c2 0x4d412582f29cf7 0xc943c0875d11fe)))) (q (q (q (w 0x1bbc57089391012 0x3cf41ae8ac9123a 0x2274349869501b6 0x3d5c2fb8cef16d6) (w 0x39ee38e8e7b12c2 0x13c45b5824b1e31 0xcf40708f47158a 0x51c337855d123a)) (q (w 0x23fc3158e2512c2 0x1bdc73d89631e3e 0x2e6409686e712da 0x1c7436587031e9a) (w 0x2e665a881308497 0x23fa712c6ef07f9 0x25643198e7b9e3e 0x91c0a38f4a9e2f))) (q (q (w 0x39ec2fb86270d96 0x14dc78b896109da 0x2a5c38e824b12be 0x367a125ca971e7e) (w 0x1a24358471d987e 0x30fe34486a8952f 0x228273dc31f1ded 0x28fc24a8f178a96)) (q (w 0x3cc434a8bcd14c6 0x34bc1d78a811706 0xe1c0b44d2f8da2 0x18240158d6f0826) (w 0x1b4433786370c0e 0x39ec4474f1f8bee 0x1aaa73dc24b0dc2 0x335c3438d9f183a)))))) (q (q (q (q (q (w 0x3cce31989de983b 0x101e203821b0c19 0x1aca79ecbcd07c9 0x1a1420088f1098a) (w 0x23c630486070df2 0x3d1e48586311395 0x2d1a7a5c68b1799 0x1af44784b478da2)) (q (w 0x19bc3688bb111be 0x2e565ca89e291e3 0x82a7a6c6950c3d 0x12243594f5799c6) (w 0x1b443378a6f1b96 0x3d7618f8eaa9eb3 0x3d7e0a786fb1071 0x30764fe86411839))) (q (q (w 0x235a7b0c0091569 0x1b9c60e4f638216 0x307612589e91346 0x2f341c383af1d01) (w 0x3d9636889de9d03 0x3072478c64d11e1 0x80c5624c1d8dd6 0x3da65178e989ecf)) (q (w 0x34003800b0fe1 0x30763708c1c9ed7 0x1aaa7b6cb5105e5 0x237c3424f4b9e96) (w 0x277c697882a9edf 0x34be49980e1184e 0x34be6978f031229 0x27f469783151d55)))) (q (q (q (w 0x1b9c60e8e7b0496 0x1b844b44c1d8dc2 0x2a4a125cc1d0496 0x240c4604a938856) (w 0x3d3260ec0ff0216 0x2a5a59fc277167e 0x19d43594a97898a 0x39ee29e833c9a5f)) (q (w 0x1d6a781c7390495 0x39ac43d4f4d8cee 0x14f473d88931ee3 0x3dd62c187189ee7) (w 0x19dc7bbc75b1ab9 0x3dcc4fe868714c6 0x92c1e885070dce 0x3de634582769ee7))) (q (q (w 0x19dc35e86fb19ce 0x1efe3df84f09ef7 0x10ac6dc4f7d8aba 0x3df438c82c10df2) (w 0x131461f4f7d8cea 0xd9c4548a891b72 0x13c4404875d05e6 0x1c6c38b855d0df2)) (q (w 0x24a472f82031efa 0x92c09685371e06 0x92c09683d1068a 0x1a1c34483d4987f) (w 0x3dfe343875a9efb 0x157410180e10f7d 0x3e067bf89368f7f 0x19dc7bd87190f7e))))) (q (q (q (q (w 0x25ec7a4886a8f7f 0x202413b84cd0f02 0x339c278868b1efa 0x1af437c86fb01c2) (w 0x1c6c38b89370aba 0x275a3dfc7bf10f6 0x14dc73d87bf1ee2 0x2dd23dfc24b07a2)) (q (w 0x235c2ae810b0372 0x38437b8f2d0e32 0x30fc3df893313fa 0x29423dfc24b1ee6) (w 0x15746be84f106ce 0x1bec6518f2a94a3 0x294461fc7190d7a 0x38429f833d0bbe))) (q (q (w 0xf4428384ed025a 0x39726bec9230496 0x21ec6cf83a10cee 0x21fc1938f149e57) (w 0x268c49182031afa 0x19044d147bf8f7e 0x3dc44f14d7d8c7e 0x14dc73d89cb1e06)) (q (w 0x92c1e887bf13be 0x2b422d4f719afa 0x21ac46d84d91206 0x13407f83f31efe) (w 0x3a5409a812f09e6 0x1ef43bf8a991e92 0x74410180e105e6 0x3d9a7b9cf810496)))) (q (q (q (w 0x1a1c7be89370df2 0x2c9435986ab099a 0x3d9e33b8391050a 0x3d9c7b98f7f13ad) (w 0x1ac27b3c53706ba 0x1b9c7b34f738592 0xc2c22a8e129ecf 0x367c3ad8e139602)) (q (w 0x1ce44494f818d0e 0x3d9c51e8f811f07 0x92c1e8853d1cf6 0x3cb453f4f679afa) (w 0x1ef43bf8e9511ae 0x92c6be80e105e6 0xa143554f2d8406 0x1a1c7bb8f858cee))) (q (q (w 0x14e44e94f778a0e 0xb245934f87911e 0x27f439c8f86964f 0x3d9c4998f2d1eee) (w 0x3cb61ae8d7d0496 0x39ec4e58f81198d 0x3dc479689df0a6e 0x39ee6be824b07a2)) (q (w 0x1a1c7c2875b1e29 0x48421e4f2d9afa 0x8f475786231206 0x269a7b3cad103b6) (w 0x266c3df8f2d0dce 0x1c6a3dfcd7d1cf6 0xa9c2a582411e9a 0x36ec30f84331142)))))))) (q (q (q (q (q (q (q (w 0x367c7bb8d1b0c3a 0x156a68dcbb70d0e 0x39ee35c86b502ae 0x29fa68cc6891a31) (w 0xa843554f2d8d96 0x268c68d8f2c9e9b 0x1efc35a86b70d96 0x1bac4f647bf9afa)) (q (w 0x34dc5d582769a37 0x160c79a86f7078e 0x19dc36586f70e32 0xc1c5404bab90f6) (w 0x311c2cd854b0a9a 0x346c37b87191756 0x1b2c2fc850709da 0x1bb449f43078bbe))) (q (q (w 0xcf429e899d1e5b 0xc1e12583d1060e 0x3cd64d3853713ad 0x38827b8c5371399) (w 0x1e043ae8e9508ee 0x1c642ae84f11012 0x28f40708f350dee 0x388612586cb0602)) (q (w 0xcf27c3c67507a9 0xf441838e21146e 0x2a02183c7bf0496 0x2eac3e3859b0a96) (w 0x299429b8677067a 0x1bdc43d8c470e32 0x13b41838923126e 0x1b2c12583d10a0e)))) (q (q (q (w 0xc4c1558ac0860f 0xc1a51bc2771ce2 0xe4479b43078dce 0x38473188930a92) (w 0x15262838713158a 0x2b4454c8ae11159 0x1d6c179868f0f7a 0xd7444489ed01c2)) (q (w 0x224c6168ad094cb 0x1d7417980e11cc6 0x299431585ff104e 0x80c1ae86690cee) (w 0x15262a4871494cb 0x29942a486f71a35 0xc9c69985df0406 0x17fa2a4c6cb0a0e))) (q (q (w 0x3dc44ce4a658c56 0x19a44118a649583 0x80c1798ac50f76 0x2eac5bc89ca9757) (w 0x28f437b80e11582 0x1efc2a486cb1e6a 0x1aa2183c30706ba 0xaac7a645498d22)) (q (w 0x3c9437383069757 0x1ce449b43078f7e 0x1efc1838e9e9a67 0x1a3478b8728860f) (w 0x19dc33a875b0f8e 0x388637b8a630e32 0x20ba34ec69d0eb5 0x1aca183c7bf060e))))) (q (q (q (q (w 0x182422c87bf8506 0x17dc67584599c06 0x3b1c2cd4f178c96 0x35c460f81fb0a96) (w 0x1bdc53188d1158a 0x3c5c44489ed1d2a 0x92c28384ed0a7e 0x1b4432583270cde)) (q (w 0x157427888090f02 0x3a5451e4f3588d6 0x3cd42ef85371c0e 0x20243c083010496) (w 0x28f6235855d09e2 0x3c5c30481fb14a1 0x28f439c8ac10bee 0x1b44235866f0496))) (q (q (w 0x3c5c43f4a3d8c96 0xc9c51e80e11112 0x151a51ec66f0da2 0x192c2fb8ceb1e2e) (w 0x192c22c874c8a8f 0x29460e288a888b3 0x3c9418386eb1479 0x13b4337846b0a8e)) (q (w 0x151c74f83070da2 0x19bc36884ed08d6 0x3ddc4174a3d860e 0x193433786d114c6) (w 0x380c3df86089583 0x92c5608cb89c0f 0x380c14186089583 0x2b0451c83449e2f)))) (q (q (q (w 0x28f44d1824b07a2 0x1bac4874307860e 0x241432a8f811473 0x242c5bf824b161e) (w 0xc1c48a89050a6e 0x28f6193853e860f 0x28f234ec6770d39 0x13b428384430bbe)) (q (w 0xbd610182f49583 0x110c28384ed1479 0x251a587c5df060e 0x3cde6138f358dde) (w 0x2a747a6c63305e9 0x2a7636586691ef6 0x1be45448f7d19cd 0x298c38b88b70d7a))) (q (q (w 0x38c3658f35153a 0x355c68d4a9d9e6e 0x1b2c3348d151e9a 0x34545318d1a9a2b) (w 0xbaa54ec6cb153a 0xfe430188270eba 0x30da301c6330406 0x3704717875108f6)) (q (w 0x180c43e865f0fc2 0x5cc319820307f2 0xd7479a80d501ca 0x345443d46039e6e) (w 0x180c54e863f1a36 0x157476046039e06 0x1bdc43d87190cd2 0x89c311465f8d96)))))) (q (q (q (q (q (w 0x92c32f8d32953b 0x197e2218b391256 0x12dc334841b1c09 0x1ac43558c75186f) (w 0xd2413b82a3054e 0x18fc3438d9f1f0a 0x197c74f8d331a2b 0x180c4958b390c66)) (q (w 0xc1c221824b161e 0x224c7268e628c07 0x197e07086cb064e 0x197c6138b7913c5) (w 0x110c28384ed147a 0x328c13b465f8d96 0x346e35e86fb161f 0x355e27881c51e31))) (q (q (w 0x398a32fc6e70cbd 0x1b9c19388931ae2 0x3d9a702cc2701c2 0x3b0656883910d16) (w 0x272c5bc86e713c5 0x197e365865f1c0a 0x1c64334855d1e99 0x2de636586f710f6)) (q (w 0x2de4373839b1125 0x27b21cdcc2701c2 0x38164a98b798dda 0x23c42487030e85) (w 0xd7443e87e11c5e 0x197c0b983f90736 0xc1c3198c270c06 0xc1c32f8f350dce)))) (q (q (q (w 0x345451f439b8c06 0x24dc4c08ee71d3e 0x280a32fc9290d96 0x1b9c32f48498836) (w 0x24ac31984431672 0xe6e18386030736 0x1d3430481690f69 0x19bc3658bb10d7a)) (q (w 0x1ce44f646038c96 0x1c25980b28cbf 0x182c2098025003e 0x2b1414282d903f6) (w 0x398c6ee86a90d66 0x15ec2c785ef0be2 0x141c51e83270b16 0x192c337824b07a2))) (q (q (w 0x13b430187110d96 0x151c79282d988d6 0x110c365866f08d6 0x11ac2a38e9f09da) (w 0xc1c276839b0cde 0x1b9c48c439b8d96 0x20243c08e951cde 0x13cc18087030496)) (q (w 0xc9c43983f901c2 0x23ec5bf8ac11216 0x243416c8b7e8e23 0x110c1cd88fb0e22) (w 0x38bc3b442d9860e 0x18cc58b8a991b82 0x2094574439b87f2 0x27bc4c4839b07f2))))) (q (q (q (q (w 0x1c466b88a7e8737 0x1a2474884a90c39 0x328c13b81571142 0x30fc0c086770d6e) (w 0x163c3888a890e36 0x38c38888b28ed3 0x1a7453f4711984e 0x33c3b487110e36)) (q (w 0xe6c4e981e70b1e 0x38444780e31166 0x20bc2838d5d184e 0xac6a08f588737) (w 0x181c3048f170516 0x1b4431b85f71c06 0xe6c4ef882b0cde 0x24cc48a84ed0886))) (q (q (w 0x33a234ec30705b2 0x3cbc64b47118c6e 0xe6c4ef869d14fe 0xc1c16c8933122a) (w 0x14f444942d98496 0xc2c3114307934e 0x1640e68c768737 0x1da67438c1e8d3b)) (q (w 0x1c52560c7791e91 0x4ca562c67b0b2e 0xd241c94ce9809e 0x370611e8efe9a83) (w 0x2d9633e8e7f16c9 0x126a737c695173d 0x7f41754e7f8102 0x3b9e11582529d0f)))) (q (q (q (w 0x13aa77fc55502c5 0xd6c065c0cb0aae 0x311a2abc2e115b6 0x17245cd4f038d96) (w 0x3b1e3268ec69737 0x23aa549c6411525 0x77c4f848eb8db2 0x101e36c840693e3)) (q (w 0x2b1268cc6411a31 0x174c6604ac58da2 0xf9e1f387d49983 0x38e23eac63315a5) (w 0xde45f54ad38e06 0x38e631f8f7a97d7 0x39523b4c9b30ed1 0xeec64c4e5585b6))) (q (q (w 0x116636684589933 0x23ca4f3c64313cd 0xe2459848eb91d6 0x2cc602f8c7691e7) (w 0x2dd2797c31b05b1 0x10ac0e882c10aba 0x14dc1ea811113ae 0x1b2c23a83071826)) (q (w 0xe3c4d386450496 0x224c08887d7116e 0x269c29b89d70666 0x2b2c2a9430792a6) (w 0x131421588571526 0x2edc29f8f2b0bb2 0x152c78186f70c7e 0x1bdc5db86cb0e32))))))) (q (q (q (q (q (q (w 0xa8c5758c748857 0x14fc2158ac9054e 0xccc31f86871b3e 0x191628384ed0857) (w 0x191632285371e29 0x1f5e5408e351afd 0x3c32183c645060d 0xc1e18385f71a92)) (q (w 0x191628384ed0a7d 0x18cc4c08d151e9d 0x184c4a38b3b0ec2 0x191437785df0886) (w 0x3c3477183330886 0xb647978b7f060e 0x191644f8e4e860f 0x23b21e4c3c912e9))) (q (q (w 0x3cbc79247618782 0x19bc6a74307860e 0x2b2e37589cc913f 0x1acc35482a504ed) (w 0x345639c888495d7 0x2baa183c6e7060d 0x2bae35e84c51b36 0x19bc30182fb0e21)) (q (w 0x1c6c37d8f0e9a9f 0x393e5688e358e32 0x1314787c6910d61 0x92c4a580149e57) (w 0x5618386ef064a 0xc1e0e6805b0269 0x120279ac58f1c9d 0xb64125801513de)))) (q (q (q (w 0x3cde36083128903 0x305a756c5bb1d59 0x32e44e94f4d95a2 0x1ce44e94cb98496) (w 0x3d6600a8a7e9e9f 0x2cd67388bbf1669 0x5a4354868b1591 0x181c10d8413099e)) (q (w 0x1b5431b85f70e22 0x39843ad41698cde 0x2efe64786d51c42 0x542408f591dee) (w 0xe843b08d9e802b 0x71409744818dee 0x39860a881a48ec3 0x2a4c54b82a10481))) (q (q (w 0x7444364ef78c82 0x3bdc0034f598396 0x1ce41ea4f678006 0x3dde01d845a9ee3) (w 0x10645598a931dee 0x3c9420cc4c51ece 0x13b423a8c131ee2 0x22da559c24b0caa)) (q (w 0x2baa77bc0db0e72 0x3dc45d8866f11be 0xe3c23a8c131566 0x3e0c32a824b1dee) (w 0x3cbc2218e250496 0x224a559c01505b2 0x2acc29f4aeb9a2a 0xb62559c4ed0a0e))))) (q (q (q (q (w 0x1e7a559cab30666 0x2acc65c4e2590fa 0x32e637589489567 0x141c18d842b1e49) (w 0x1bac444442b89da 0x14fc3478c429def 0xdec17d88ed0c16 0x13b43378bb10c96)) (q (w 0xb64283842b0dee 0x1b541e4442b9566 0xb64199842a8793 0xf445df83428857) (w 0x10ac55982d90496 0x357418c82d88497 0x92c21585071567 0xa8c2a5872a8497))) (q (q (w 0x193473c86ab0b36 0x1a3c6b68c9f0cde 0x10ae37b8bb11592 0x17dc31c869318c1) (w 0x1bec1478bdc9887 0xe3c609871b1896 0x2c325eec58f1542 0x92c16c8bdd1e5e)) (q (w 0x21fa630c015019e 0x1bbc6304b5396a6 0x17d2630c2d90666 0x5a44564d6d83b6) (w 0x13b406d85370dd6 0x39e629b887e82d3 0x162c2f785491af1 0x182435e8c9f0af6)))) (q (q (q (w 0x180c3258ac905f6 0x39e422186cb0cde 0x54276847d02d2 0xccc63082d90496) (w 0xd241e5416985b2 0x540678bdc8a93 0x3a72630c2d90496 0x141c00a8c611566)) (q (w 0xa8c3954ab382d2 0x170c263868d0d5e 0x325c5318d831592 0x92c53f866f0da2) (w 0x5a616c81691566 0x5419286ef1cb1 0xcc40b4833b02d2 0x27bc2d7401582d2))) (q (q (w 0x56370801502d2 0x1c5a0b4cc8f1efd 0x19dc7c2861f0d6e 0x367c34387c70616) (w 0x34641ea424b8dee 0x121c20942d98df2 0x1a3c354445188a2 0x10ac5d884d51592)) (q (w 0x380a215c66f0dee 0x16be2fb87110516 0x2ace7348ac3167d 0x9da240c481117d) (w 0x2cfe36a8ac91802 0x3712600c00d1189 0x1c1f84c618b72 0x1c626e2c00b001a)))))) (q (q (q (q (q (w 0x219a73cc6bd0d6e 0x18cc4954f2f80b2 0x14b44cc4f6791f6 0x3dee4d189951ee3) (w 0x2d727bfcf450ef1 0x3b0461f4f8180be 0x2324452858f1d83 0x2e847274f859356)) (q (w 0x21844548ba18b2a 0x3b044594f89919a 0x3e24296858711ae 0x6e40e681c51f0a) (w 0x31c41774ec194e6 0x28040974f89820a 0x3e2e29b89aa9403 0x1be438a4f8d936a))) (q (q (w 0x17dc33784589f1f 0x11ac6d7853e88b3 0x14b42a34f918cde 0x151e337846b1f22) (w 0x2dac4608ba110a9 0x2e860e781bb1272 0x3cc27c8c3211281 0x14c47c64f93876a)) (q (w 0x3e5e2ca8d229f2b 0x1ac27ccce81147d 0xb141444f9b8d16 0x255c50d428987ca) (w 0xf924abc6d30dee 0x3e761c48e4f058e 0x3e7e03d80ef030d 0x17147d0c0970351)))) (q (q (q (w 0x15ec2c58d349f47 0x17dc31d8ab89f4b 0x3ea611e8f369f4f 0x3eae2bf85911141) (w 0x1c627d6c2a304ed 0x164473e4e399c72 0x163c4524faf8afe 0x1ebc1764fb18b0e)) (q (w 0x1bdc2e387d68f5f 0x3ece17083128faf 0x34d238ece810e39 0x16544744fb58a96) (w 0x39b444e48e98da6 0x3ede15f82549cdb 0x1a9e55186a71421 0x1024005800d07d5))) (q (q (w 0x8f47274a11881e 0x1e5e00087969f73 0x115a087c10f19d1 0x363425084150006) (w 0x3a9433a866f0d62 0x1a2c6f844578586 0x42c2d98a0319d3 0x3e1402f8e4f1f72)) (q (w 0x3e347608f7b1f62 0x5445285071356 0x279c11b84569be3 0x1a2c298863f11de) (w 0x115e36585951c9e 0x16541c48e391f2d 0x7346a848ef8d96 0x5560aa800c93cf))))) (q (q (q (q (w 0x202a6a8cd711511 0x115c19e480b8222 0x175455f445791de 0x393c1db8f9c9c73) (w 0x3b0604880b2876f 0x3da27bdc35d10f9 0x1c6438d86fb0cee 0x3e1636887109ed3)) (q (w 0x25b230cc2030c31 0xbfa7c6c8930672 0x128c3574f9d8442 0xa147d5868d157e) (w 0x1bdc3e38d7f0cee 0x253c1e286d31c42 0x38864178d9f0dde 0x38827d8c6df12c5))) (q (q (w 0x36467d4e218dc2 0xd0617383409f77 0x4d2324c0d90c91 0x2b044334fbd940a) (w 0x19bc31b85ae9583 0x16540ec8f688b5f 0x42c7dd4f698da6 0x38867108a7e9f77)) (q (w 0x3efe4fe873912d1 0x31ce7df874118e5 0x25527dfc1b51f75 0x255c2fc83930696) (w 0x3f062bf84e1192e 0x21027e1c5a10bc9 0x140c3074fc58222 0x219c02d89a28a07)))) (q (q (q (w 0xebc2ec8bd29f8f 0x21ec51f86770afe 0xeba7e4c6d31da6 0x3cc4767ced31d9e) (w 0x38842ef85071f92 0x3f2e17089549f93 0x1b4c6cf8fc11ce5 0x72c7dd88c49f83)) (q (w 0x34003800b1af2 0x35fc2bf8faf1816 0xcf46b88ddd1f82 0x301c29a85df0a0e) (w 0x3ebe1ae86d30dee 0x3f021a5c34b0d91 0x2fba2a4cddd0a92 0xb942828fbb800a))) (q (q (w 0x5d405842f985f2 0x375c22b803d02f2 0x138417c86c90bf2 0x1ac42ec82ad09ba) (w 0x1a3c16189751706 0xe441be8c971436 0x14c42a485951c9e 0x141c7d78657064a)) (q (w 0x1bdc60385350bbe 0x1bbc41941758da6 0x1c00587c702f3 0x19dc2bf8e73001a) (w 0x141c0ba887b0e32 0x301c37b85df0da6 0x19dc14286ae82eb 0x1ac432b833c85f3))))))))) (q (q (q (q (q (q (q (q (w 0xe4c6b883cb0546 0x3cc429a834905f2 0x5d43468abf0946 0x24e41b3889a86fb) (w 0x388429a833c88af 0x5d479887c71f92 0x3f241be887b0cee 0xd4466445499c42)) (q (w 0xb0c12c83cb18ea 0x195c19286b109f2 0xdf438c8bb10a92 0x3cc455f84a90946) (w 0x1bdc36981750d1a 0x3f020bacfc91c42 0x15fc347871911d2 0x1bdc3698e731706))) (q (q (w 0x2afc25182f886fb 0x15fc41e868d05f3 0x1b4c6ee83931afe 0x21ec1a48c070dee) (w 0x1f1c1e2867711d2 0x5d41be8edf0dee 0x38842ef85071f92 0x21dc7df889a82eb)) (q (w 0xf2a27cc6ef117e 0x390a2a4c26b04da 0xfbc1a545d98dd6 0x34003800b04ee) (w 0x367c69585cd0bf2 0x35fc69b86f71502 0x1b4c64b89570e32 0xd2e69b8c070dee)))) (q (q (q (w 0x301c6cf8d2b0bb1 0x38e22ecc34b0afe 0xf1c1724a1b8d1a 0xfbc36485d90782) (w 0x1b4c003800b07e2 0x15fc50d800d0dee 0x5d60ba8c070696 0x42c06c8f7f1a05)) (q (w 0xf0645b88db0697 0x226a2ecc05f1701 0xd2e1a58cc98642 0xd2e1a58321117d) (w 0xd2c681c321128d 0xd2e3778f511b5a 0x375e45f8d85127d 0x36b429883211292))) (q (q (w 0x1bbc1a588ef1ea2 0x181c1ae8d748697 0x165419084fd09f2 0xd2c235866f0c96) (w 0x11da1a5c3390da6 0x13e606c81c718e2 0xede2ca81d9076d 0x71c06c8f81127d)) (q (w 0x3d4466485310642 0xedc3778dad1a06 0x129400343b78da6 0xf8410e86b30d56) (w 0x182c35e8bb1070e 0x15fc2c884fd0c0e 0x1b4c235866f0c96 0xce41db834a98e3))))) (q (q (q (q (w 0x1b9c49b434b98e2 0xd2e0ba8e210696 0x25821dbcb631231 0x258a5b1c9e30e72) (w 0x333449c4cc98cbe 0x36b629a8e209aeb 0x36b41a583010679 0x393c7dc8ce89c73)) (q (w 0x236c1e08b810b2a 0x3db409a43c18da6 0xd9c739c0d919d3 0x21f43bc81329dbf) (w 0x9ac481835d01fe 0x16547278fb9187e 0x17c1e08edf116e 0x25b444989a703a2))) (q (q (w 0x2d721e0c2030da6 0x188a481c05f01b2 0x9ac3458c1d1092 0x22742ca8e4f1f72) (w 0x25645d0805f1206 0xf0439c85a710f2 0x332431f854716c6 0x38e46ba85310dd6)) (q (w 0x388436985071b5a 0xede0ba834b076e 0xd2c1db8d331239 0x1654693434b82ea) (w 0x13f43a643b78da6 0x151e5a88d048783 0x21261b380d905da 0x2842481ca5d0899)))) (q (q (q (w 0x297664f8e330df2 0x1a2427e8ccb1421 0x2d8e3378cef19d6 0xc9419b86ef1ae9) (w 0x5d6710834b02ea 0x90427f80031f39 0x1b4c1538ac9167e 0xccc3778aac8697)) (q (w 0xbec27e860a89ff 0x325c337864b1762 0x19146eb4aad8dee 0x323c37b831b11fa) (w 0x106c1a58c748c8b 0x367c2408b810d8a 0x24fc02f863f1a92 0x191418d88fd1292))) (q (q (w 0x323c2988aad0dde 0x2a7a1a5c4ff180e 0x5d2240c133198a 0x388437789530636) (w 0xd2e71081750696 0x1ce427fc32d028d 0xd2e0ba8e210696 0x38841a5833102e9)) (q (w 0xd2e36f89cc82eb 0x1aba322cd3905e5 0x1a147594aad895e 0x131c5d0c377179a) (w 0x1da43e3837c983b 0x141c4ab8f27180e 0x1a3417c875a86fb 0x1d6e37089d285f3)))))) (q (q (q (q (q (w 0x363a3b4c5b9176d 0x33164d18c3f80be 0x3942664c6e31289 0x132c4304ccb8baa) (w 0x2d5c6168b3e9a4f 0x2f3471a4c2d8b0e 0x36b618e89449a73 0x33ea6ebc3bb1a55)) (q (w 0x16446dc4e358222 0x230c13b4e398afe 0x1af437d87a91cd2 0x2f32734c64f0cde) (w 0x892461c2d31186 0xf621e803d0006 0x612112c0c101e9 0x1b9c4eb4c7f98fe))) (q (q (w 0x5d43698ef51d67 0x3db611789cc9deb 0x2514759831b06f9 0x5d47108ef50dde) (w 0x1bbc190894486fb 0x3ace0ba8e2112be 0x3bd60e282031dbd 0x17c77a831b1251)) (q (w 0xc94193890b110a 0x388475986ef128a 0x5d42ca88a91396 0xdf60ba899906fa) (w 0x3ace196833708d5 0x2ec227fc4ff18e1 0x38e427f8e691186 0x192c337895f1d66)))) (q (q (q (w 0x11ac35e8d4c89ff 0x192c3378c9f14de 0x182c0fd8ede88d7 0x221427e81c500be) (w 0x192c33789290a6a 0x1654454890b09fe 0x2732638c6d308d6 0x444240822f1b5e)) (q (w 0x22144a281c500be 0x22a463883330636 0x1b4c485846b0b2a 0xdf427f866f1332) (w 0x3c9a1bec1751c42 0x38841be8481864a 0x1bc47ca437d82ea 0x5d4710837d002a))) (q (q (w 0x18cc240890a86fb 0x13fe1be8e2102ea 0x27343378daf08d5 0x1204369890b0c5a) (w 0x38840ba84ff1396 0x14c44cc437d86fa 0x5d6710817506fa 0x5d21bec69b0d5d)) (q (w 0x3ed20bace210a5a 0x2a047988a3f1e06 0x26d45398ecf1da6 0x13fe37789408903) (w 0x1b844da8507147a 0x26d2638c01502ea 0x35360ba80150dc2 0x34d43e385b917a5))))) (q (q (q (q (w 0x1c6438a86750526 0x2f4e4c08fa50dee 0x2cfa6d7c5c31c81 0x1bbc7c84b3f96ae) (w 0x388600a81751a9a 0x37c22d9c5b30f99 0x26e437589af0c7e 0x1b2c37885df17a6)) (q (w 0x256c483805f1dea 0x250419388811c42 0x26546a68c710dde 0x1f3600a8175135a) (w 0x1f345e9c31b1249 0x540ba86ef1282 0x16e476647cd9a9a 0x3e9438a86751a6a))) (q (q (w 0x37c636586f71302 0x25046f886e91371 0x1f3400a8175064a 0x3e923e6cc711a9a) (w 0x19bc2358603183a 0x5463887cd0da2 0x232260ecd4d02ea 0x22040d3805f0b66)) (q (w 0x35041a6853b0be2 0x26bc56482770842 0x1a2415284b3095e 0x131c35986a9050a) (w 0x37c42c78fa51372 0x19bc325846b0c06 0x241c3e686d1132a 0x30744ad8d4d18e2)))) (q (q (q (w 0x34d2152c175002a 0x1acc2638fa51f1e 0x19bc32782d31172 0x31c43e680150da2) (w 0x26122d9c175054a 0x325c3278fa5098e 0x256c39b89b91456 0x5d400a87030b66)) (q (w 0xa9463887cd0bf6 0x26d419284fe8b67 0x5415285b30f9b 0x1b8424042a582ea) (w 0x34d2240c01502ea 0x1be47ba44198832 0x22941c488e70832 0x14f4440811109f2))) (q (q (w 0xc844a086e5135e 0x26e45d3832d124a 0x1b8453989b50902 0x26ac1528443135a) (w 0x10660ba8015120e 0x26e4744826f11e1 0x1162137c9ab0e6a 0x26d437589af065a)) (q (w 0x54152841904de 0x1a3c7b9426f82ea 0x26bc12584fe8833 0x2e9c39c89b90dd6) (w 0x1d041528443136a 0x54137895b1356 0xcdc6a6426f82ea 0x1d043e6448184de))))))) (q (q (q (q (q (q (w 0x26ac137848112b6 0x34d2137c175002a 0x2c043e344818cea 0x1b8429b89b48b67) (w 0x5d400a826f054a 0x34ac6658e5c82eb 0xa961c48f6884df 0x1f360fd805d1f6d)) (q (w 0x624c2c641152d 0x380a54bc0b70522 0x29bc35e83870706 0x9da5d3c66f193e) (w 0x2c447614c1d8592 0x35e02a80d69623 0x27923aac0550ea9 0x116a638c9f71b3e))) (q (q (w 0x2ae2665c653080a 0x121c30346538ca6 0x95c1894d4d8916 0x4841f84df18d8a) (w 0x2d162108b449c07 0xc4a3f3c4e10fcd 0x12b40d34e218242 0x39061d588389c73)) (q (w 0x388200bc205002d 0x9c459f4e21847e 0x3a2624c80b69cbb 0x12242f785510b31) (w 0x3ace05d818702fa 0x328c30e8ac304ed 0x1c9c35e86fd0dfe 0x3b0e1da868719ae)))) (q (q (q (w 0x1cac2df873b139d 0xed4638868713e6 0x27944fb894b1382 0x3da63a0896498e3) (w 0x16fc39e8c2513e5 0x31c44b28f69139e 0x31c64f289f71382 0x26c27b4c31b125d)) (q (w 0x3e3e0708f738a36 0x24bc7c783271115 0x3e3e4a589c10636 0x26c46138ee313b5) (w 0x2444292851b133e 0x3da44fb894b064a 0x3da64e0894b1f1e 0x27947b48c7113dd))) (q (q (w 0x19f41c8887a93cb 0x1c00687da98e3 0x2a0479885c90016 0x22bc5628c710f8e) (w 0x4d43bc8a851a3e 0x744613805f13b6 0x1cfc4f986f701c2 0x1f6c292899e8fb7)) (q (w 0x244449789651ee6 0x1f6e192831b0642 0x1f6c457c6df13dd 0x27944fb894b1382) (w 0xc8445747db9116 0x1cf465983449117 0x27ba497c9650de2 0x16fc123892f0a42))))) (q (q (q (q (w 0xc94457492f93ee 0x252c445892f1222 0x27944e087db139e 0x252c19388ae8fb7) (w 0x25923edc9e50fb6 0x14844e787390642 0x222c36e89ee9117 0x22be0928fa29117)) (q (w 0x1f6a488c68917a1 0x1f6e4a589c11116 0x1f7a445c0e1025d 0x121403a42298452) (w 0x121608c831280eb 0x187c30e80490481 0x2c8c3198eda8fbf 0x342c5e7492f87f2))) (q (q (w 0x1b744e4496581c6 0x276e36f89be939f 0x213a4f2c1751351 0x2152427c1cd0372) (w 0x2f3e42788c1036e 0x27e618086dd13f1 0x32225e8c0490625 0x87c0168473024e)) (q (w 0x22438c86d10822 0x9b41a9834d06ae 0x139437c846902ba 0x82c63182768113) (w 0xd4e1c38cde843f 0x32428a843f043e 0x22400480c702b6 0x1c418e808980de)))) (q (q (q (w 0x11bc0f081ef03da 0x1be454d857b14fa 0x147c28b852309ca 0x11bc04440c98b6e) (w 0x1be453e807109ca 0x145c2918a9b1a2e 0xc742db857b0a3e 0x2545638f3c8113)) (q (w 0x1844353831282b7 0x10c21f815b1712 0xecc09281a90a2a 0xd5e272846f02b2) (w 0x1a1433b820b07c9 0x2241c4881502ae 0x17d428f8a9b06ae 0x22606485b70af6))) (q (q (w 0x3264928015124d 0x27121abc5b91c59 0x10464e483210dba 0x5d404486f906ae) (w 0x27247cc89be8113 0x2714353c6dd0dbe 0xc842c386d30a2e 0x31c62de8e9098c7)) (q (w 0x17c3dc829904a9 0x1b744dc42998406 0x26a44da8ad91913 0x318e0ba832118c6) (w 0x17f2659c97909e5 0x12ac3574d0b87f2 0x38418a89269a2f 0x1b447cc4edb802a)))))) (q (q (q (q (q (w 0x27244df89bd0aba 0x1b7436f847709e2 0x1de452a8a85002a 0x3cf600a89271212) (w 0x18c44de82d71b91 0xb5c6b94f698c4e 0xf8464e8ac69ae7 0x265c26b8d72993b)) (q (w 0x4d402c885f00be 0xc844e283151e7a 0xc7448488831db6 0x11da6b9cc63002a) (w 0x3e4c4e74987930e 0x2714044858b194e 0x3dce63180150642 0xac43538b730bb9))) (q (q (w 0xf8405c809902b6 0x1f8c1bb8bcd07b6 0x261c3348f730e36 0x3da46b989bd1b6a) (w 0x217c4cb81ef09ae 0x4d4026805900be 0x22419089c51e7a 0x3b6c18e890909da)) (q (w 0x5418a89271106 0x26cc208415b98c6 0x205445381af1196 0x56c63180151106) (w 0x18c433789bc82b7 0x26f46da89868823 0x27247c98ca70cf6 0x242404484110dba)))) (q (q (q (w 0x249c4418edb063a 0x19a46318015062a 0xc844e2415b82b6 0x56e631801502b6) (w 0xecc0db832111ad 0x135e1d88d388823 0x277c18a8f451265 0x7ec17745dd8cfa)) (q (w 0xc5430789330d4f 0x147c4d183f913be 0xfcc2ee87170d7a 0x2a1426b855d17c6) (w 0x3cd474e81350ef2 0x56c63184110642 0x1641d88bcd0416 0x3840db8b5c8823))) (q (q (w 0x1b4453d88d713be 0x318c02c84110d96 0x2ddc09a44118766 0x163c45981c309af) (w 0x177607080590aba 0x277c5428e1d05d9 0x24cc2ee80e11e8a 0x1f8e6318321062a)) (q (w 0x1c642538b891e6d 0x17041c485f50352 0x70c07f88d71166 0x4d409881ad036e) (w 0x3842ee87e30ef2 0x16463183151266 0x56c19088670822 0x1e7c60c8130894f))))) (q (q (q (q (w 0x3841018f450ef2 0x1aec3688a7b13be 0x1646318411094e 0x309a208c32110ce) (w 0xaac35744a781c2 0x1c545e683db1e6e 0x1b4433d871b193a 0x22844d184a713be)) (q (w 0x17d42de851f0a1e 0x22475481ef18c6 0xc8420883151266 0x38426b43db82b6) (w 0x22ba35dc05f0bbb 0x1aec0d788d70766 0x360c459851f1346 0x24cc1ed855d0b1e))) (q (q (w 0x318c20881ef062a 0xc7448a815b0642 0xc5478f43db8642 0x147c4d1862d13d2) (w 0x223c1ed8c6309da 0x56c190831d122a 0xf6c28f89a31e66 0xc8418e8915111e)) (q (w 0x1b744f143db82b6 0x1b7423b89368823 0x2c9427b88090eba 0x1aec36e89788d77) (w 0x1b7448c46bb8822 0x224a35dc6bb0fc7 0xc5435d88af8dba 0x56c56c831d18c6)))) (q (q (q (w 0x1aee2c7855d07b6 0x1b7449b8c27134d 0xf6c0ad8ad914f7 0x104418a8c631cc6) (w 0x1f8c0ad8ad907b6 0xc741ed815b15b2 0x31c454488708823 0x10441c481ed0112)) (q (w 0x1f8c53d815b0d76 0xf6c631815b15b2 0x20f253dc31d062a 0x12646388d7901c2) (w 0x7b453d80cf030e 0xc542088389102a 0x56c63180890d76 0x6040928c828823))) (q (q (w 0x1c10580fb1652 0x56c2768089001a 0x19ec0f68c63062a 0x1c6437d88150cfa) (w 0x21a35dc6d10712 0x320c0c181810042 0x13242508515024a 0x1bec35d85bd0bea)) (q (w 0x1c6433d867d0d7e 0x2241c4881503da 0x29ba010c6d102b6 0x1044263866f1742) (w 0x1c6c33087788d77 0xf5447a867b026a 0x198636e88931232 0x224c45b81c310d5)))))))) (q (q (q (q (q (q (q (w 0x198673186dd0cc2 0xddc1c3850f043d 0x134438d8aa30bea 0x1b746e783d50cf6) (w 0xf6c0ad8ad90112 0x22435d866103de 0x841ed815b15b2 0x318c18e8411062a)) (q (w 0xf6c0ad8ad913f2 0x87e36e89368043 0x21aa1bbc7470f3d 0x6bc0e188db1f46) (w 0x202402f8781026a 0x13c445b89a707aa 0x6bc46d43878dba 0x49436e8b75116e))) (q (q (w 0x6bc590441181fe 0x269c46d880900be 0x198636e84f1116e 0x1f8c20883870766) (w 0xf6c0ad8ad90112 0x163c731858b0aba 0x318c18e83150042 0x1f8c0f086608113)) (q (w 0x163c73188af0112 0xc7418a80210aba 0x318c1ed815b15b2 0x8618f815b0a3e) (w 0x24244e286311379 0x329c00a8d348113 0xe1e267883c82b7 0x30821edc6e91065)))) (q (q (q (w 0x16043f3441182ea 0x1a4c21a861c8cc3 0x49c08f83ea8d77 0x1f9e1b88a1e8fc7) (w 0x23d62fb86390c39 0x27e670f80491bc1 0x3b9250fc36f1d0d 0x1cdc4084a7b8c86)) (q (w 0x2ca63a087f495b3 0x30664a180151281 0x952610c6390c19 0xfa615f805d07d2) (w 0x3522631c733136d 0x1ac2638ca4f0d7a 0x18fc34384db05a2 0xda40dc83e910ba))) (q (q (w 0xe741da87c712b6 0x80c31983271102 0x26dc63889f51192 0x304095485d82ea) (w 0x241c42e8bd2993b 0x26b437589af064a 0x141c2218a3c90bb 0x5d4631485d90ba)) (q (w 0x21744dc832112b6 0x28f60a4890890bb 0x248c47d8f670bd1 0x20f25e9c9251672) (w 0x35ce2e78c638b92 0x1b343068d210e99 0x19bc7c24d218c96 0x3a1e39b87f49c3b))))) (q (q (q (q (w 0x183a76dc41f088d 0x3544a64ee58cf6 0x3c7e21f8514929b 0x1ca439586bf0d1a) (w 0x3cd6250843e9e67 0x364279ec7351315 0x33cc21e4d91839a 0x3da60928b3499e7)) (q (w 0x255616d86d512a9 0x3dce06980df0e9d 0x222a6f6c05f1bd9 0x38a40944f858376) (w 0x2c7c5544f8f9806 0x1bfc559861c963f 0x1a1c32186bd0dfa 0x5d44fd4ab3976e))) (q (q (w 0x210608488409f27 0x45e08981171035 0x25927cac0e11e39 0x1cfc4ff496586e2) (w 0x25b47d2c1751f3b 0x95613482549f5f 0x7da7dac4351221 0x7de1358283051e)) (q (w 0x275a76fc1c51dbd 0x146c4e4852d1f5e 0x27243778b2e9f6f 0x2be2597cfb70a36) (w 0x2cbc4fe4fb78c96 0x3c3678689c8965f 0x37ea597cb2f1371 0xbbe06c82ef0212)))) (q (q (q (w 0x37ee39d8a6f13fd 0x29721d4c05f0751 0x31cc6fd8ba71186 0x1cec4ff86d70de2) (w 0x275c597860509fa 0x3912302c9b90a2e 0x2cbc28b89d70cde 0x38dc6e748c39372)) (q (w 0x2cbc36b86051186 0x1b7c59746059372 0x1816302863713da 0x9a602f82690f71) (w 0x275a461c6d31c89 0x5244494a5d8a2e 0x31ca6fdc5070a3a 0x88c0a488930656))) (q (q (w 0x181448c85070de2 0x71c5ae4e45965e 0x165445b80d91f7f 0x230c62b873b13fe) (w 0x224c28c89a700be 0x9c6fd89370a3a 0x24644f18e450056 0x29744dc8b2f0c0a)) (q (w 0xc7463946059372 0x275c37189530de2 0x25fc4b648c38a2e 0x2cbc461860494bb) (w 0x31c0be46059372 0x36417848c38182 0x58e2a8816285e3 0x181459786e11391)))))) (q (q (q (q (q (w 0x2cbe1b182288c0b 0x2e1e0bf8b87030d 0x308636685f71841 0x20726fdc5cb1421) (w 0x120c1f349139226 0x13dc634804f00be 0x2a6406b813502da 0x13e06d877f0f12)) (q (w 0x23d21f3c6cb1ec9 0xfb21cbc5f7072e 0x3c1a062c027018a 0x10a400344838cf2) (w 0x122441e44298862 0x24da218c54b0946 0x16340414c698e66 0xac4050408388d2))) (q (q (w 0x3916376892c8563 0x24d2783c6ed155d 0x3f064938f6582ea 0x3cc46314fc98a36) (w 0x19ec33e87c71502 0x2abc5928b3098c7 0x248c15a81fb0c5a 0x192c29286b30c16)) (q (w 0x33ac44c892d036a 0x22f441e848f0b2e 0x3cc45fa85c90862 0x23ec29089291502) (w 0x6d648d8c63064a 0x2f92598c48f1eb5 0x2abc1f98c6380be 0x2494491864b0c16)))) (q (q (q (w 0x149448d832511f6 0x14a419e4f5b8192 0x30ea7e7c2471f9b 0x2f94209804d0006) (w 0x21d42fb83f3091e 0x194419d87a90c16 0x35041428fcf11f6 0xc040b28525124a)) (q (w 0x1c7c3788a271eb6 0x24d47e480c910f6 0x1724598883c8ca3 0x3243288a811e62) (w 0x1c7c3788a271f92 0x24d443d8ed3126a 0x173c34c8abe8ca3 0x2b145688583107a))) (q (q (w 0x289c43d86511132 0x32437b871f0de2 0x9da328c9351f92 0x2afc1a48699855e) (w 0x97c3594ac59502 0x6d4180864b1f9a 0x10c44928bcd1a82 0xa2c5628d730b2e)) (q (w 0x3f24064887b0ca2 0x1c7c3788a27126a 0x3b4c6ee41b59e36 0x2b146b98597036a) (w 0x289c43d86510516 0x32438f86f11e36 0x24a20dac9351f92 0x3240da84318a42))))) (q (q (q (q (w 0x3220dac9351f92 0x194649a8fc90a42 0x25d4562c6f51ae5 0x9c469b82af0546) (w 0x24d432b8fc90192 0x35cc645883c9663 0x362a61dc5970b06 0x9e4104892d0c52)) (q (w 0x174c5ec8795188a 0x15c45e88230e9e 0x2ffc402802f0206 0x398c5ef8cff17ca) (w 0x35fc2ae8c3b1132 0x29b448f891b1662 0x248c123892b0dee 0x14940da89251672))) (q (q (w 0x32419d887503a2 0x24a448e89351f92 0x3f34104c3250ca2 0x1e567e489350192) (w 0x1e541808c63155d 0x30ec4918b391132 0x1bdc5368d7f0a4a 0x24d47e480c9124a)) (q (w 0x23ec3288929036a 0x19d451342098412 0x35cc7818ddd0b2e 0x9c469b83c512ea) (w 0x32438f86f10412 0x20f2104c9351f92 0x3b3c10446518b06 0x3b4c7814209926a)))) (q (q (q (w 0x3241048a811ae6 0x246a3cac9351f92 0x17c08488fb064a 0x24ac1fc8be319fe) (w 0x1e5448e81c1036a 0x24a42b58bf5117a 0x24d406482091b0e 0x21d47318fc9124a)) (q (w 0x3c0c5688899124a 0x14944918a811ae6 0x24d47e480c90412 0x3240968f068193) (w 0x24d41048d9f125a 0x24d41048b830d1e 0x248c2928fc08193 0x7060648d32836b))) (q (q (w 0x2f7a104c4d31a5d 0x28a459c8629174a 0x110c49a86690cde 0x20f66ee869a8f2b) (w 0x2b4a45ec1c11db9 0x15ac6838bdf07e6 0x6d402f89351e32 0x247e0e388bd11f6)) (q (w 0x22f447d805f1e31 0x129441e4a27836a 0xea435586b31ea6 0x1df463b87a3056a) (w 0x192c305813503f6 0x341c1f98b390c06 0x184c3168795144e 0x110c0648935123e))))))) (q (q (q (q (w 0x22f447d81b500be 0x4b473184ed038e 0x3d2252c8990ad6 0x146c49240f58006) (w 0x12967b28927094a 0x21d419c81c11239 0x2d5412944a5894a 0x19a415a82270bfa)) (q (w 0x18fc35486b10c46 0x393c2cb86508f2b 0x2f4a328c6890d16 0x106c3f08795096e) (w 0x19a42ae8b9d15ae 0x2ce46738d811cf2 0x1944492892b1ece 0x110c477863f0c06))) (q (q (w 0x17c25281651622 0x70448e833910ea 0x23ec0da8a6d126a 0x1b9449641b5917a) (w 0x3260648937036a 0x249a0dac4c7070d 0x24a40ba81c18a42 0x249a064c9350192)) (q (w 0xa4c34c43879eaa 0x12961a486b30d62 0x339a328c3b916e1 0x2e5c1f246999766) (w 0x32e0658b848f2b 0x31ba41ec029082d 0x24ca102c20511ca 0x174c64c4387870e)))) (q (w 0x335c31f8ac490eb 0x14844948687188a 0x3d4c49983871c8a 0x295458c43879266) (w 0x1cc406448998ef2 0x22f61c389371266 0x23d430f804919e5 0x239629b86390bee))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(10,16979255381),(11,1072086601907026440054445768709),(12,515044718053547161499015979150),(16,139103321989303),(30,315819923841456511127666037213365735334054),(39,8701401335782853755795872046882841),(48,178283314408939000453610389508),(49,5030552625516973389041000359534712),(53,315820256148460409418912161107197832716433),(55,900812294652559497),(56,954862087519273109),(58,9887945740058032709636),(65,557134981030346132099586736261),(68,9150611998933997396054),(69,66800826099900788803485832),(71,15089819494550180372486),(86,1121523314164293729),(87,7895918079571503816727),(94,10404368998033204142103),(95,1144051205892194328),(98,896314743211597958),(100,136901278269492),(101,9003029039148019703963),(102,968373436358566035),(107,10330361346456203501573),(122,6641530511650192507015),(124,1148544912331448513),(126,229253879308365),(135,10330568516987066195975),(139,7896030706402270937174),(155,4523492377869821477881241731743884),(161,2150128559605231334346751075393563),(163,1139547607808778304),(164,8412530502476195242009),(170,75566055071188231870718099),(173,9335034403677772824780),(177,995397782834733202),(179,93391733318650081631698956),(180,1148557008704037045),(185,1491011),(186,2072663),(188,819735405523927127),(189,1035950524204638342),(200,140203706032305),(205,7564052382712339865754),(218,1013429776953016372),(223,711654512695975969),(224,1121520014353678388),(234,549711270910478348705445650567),(251,1144041864137384101),(252,548888),(255,89464348029149190027550728),(258,32644834507252272698957829),(259,11363649248705133256724),(260,1139538262832316561),(261,106115691372716),(271,139650057314356),(274,6641530511650326749316),(276,2150098843603716459575852614696964),(280,2150190453584585897409895756611588),(281,10847144912193109417990),(292,15053002578593220976646),(293,1148557008771539127),(295,10921224683490514436137),(298,257506036793989633953746829320),(308,250085952787394322802864758806),(311,140201625485471),(313,250091696365773224897927086088),(314,1035941177416278159),(315,12483674284),(317,1878058225996537901),(318,8781690634858913194150),(319,881501563393400291938766487556),(324,626471412470835603105121566865),(332,732891939054826197901163962393),(333,257506036793998641153001570312),(338,1139527816666407069),(344,1076473571243581574),(350,14610298719827592028177),(352,76473561146695387469889724),(364,628950013776369785718678560894),(369,959367336615452819),(372,227799103071321209012989624332),(375,2029380558681591226393),(376,11363757328497979400217),(378,267426484283608800525944266793),(380,1148557007093473463),(385,19647073881740212246355976),(387,10330505479785952739345),(388,8560320698775009263749),(416,1116992774421545013),(419,1950092727538901018),(421,126458870571104),(425,139102986444973),(427,9408965501208470495415),(438,11363433064927097757716),(441,106115557138606),(443,163283651436564),(444,103915996954781),(446,76775497444674020832575662),(447,1135012671898681500),(451,1148524019932135476),(458,1135012671898681519),(459,9187550532977523728510),(460,1135011022027219100),(461,8781695141206178652343),(463,14905446628856175190060),(464,1148557008703971487),(465,11437274089914821238809),(468,732891939128613175295111102489),(471,140200686117036),(475,1139548158973976733),(480,75264340179174479833571541),(484,631425893043243255935704416437),(486,1144019871287582878),(490,1144034165945630846),(493,819735405523927167),(499,139104663568484),(500,2109551357672841624852033526038545),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(510,1121496369216421942),(515,8560320698774204096645),(520,1116962534630105175),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1148545462288375953),(531,12027736550504854511622),(532,981902929958609095),(533,77078356097894928780697781),(536,1121514516795621428),(539,8191322758109539254407),(542,963883583378350214),(543,1035941177416278150),(544,1035945575865442438),(552,954878033323925636),(555,7084369465202650300469),(556,76473745609631424151191720),(561,2150158272886700134584116373004294),(563,112709740839044),(565,9335174031760036692136),(566,113809252466820),(568,9408974512256620175567),(569,120406322233476),(570,139101979713693),(571,1387164214124421140),(573,123314344747336099095494722),(574,1139536614907093149),(575,995412079304810661),(576,9335119974269716119636),(577,1044947826982125741),(578,7932955736241568268441),(594,1044949475578585264),(595,3726625148993387438105),(619,3394583733124747919368),(629,981902380739747986),(634,1391662868097171476),(636,30528955852333008499712022),(639,116560447070292),(641,40546241087151246373718810008516706468),(645,10330505466592283009046),(675,11400524722452163641364),(676,864796144030818462),(681,100067437764742),(683,5071206583964293841118646878298295),(699,9334903781686459678748),(721,119688342092277903713206338),(725,8228216247351033626654),(727,76473561142190686250369192),(728,8560329705972452130982),(729,9408911461860494532791),(747,6715317457704702353462),(748,29319661187924841405341721),(750,3394583744670089814024),(752,136351656697976),(756,99135754491495030840434713),(764,15436906723),(769,9335174023512558469308),(770,139649050722388),(773,1062977070777794724),(776,131401304367238),(778,9335065910730000933012),(780,32644834507255021947920422),(802,1607818055877165076),(804,2213847996669773422614),(808,140204511338671),(809,8449626716386238996644),(813,9335047910077265846336),(815,1144040756035199041),(816,1148538315798208669),(817,10330424396850718212115),(818,17614096554156082120614521895129235460),(819,12544348975607361216585),(821,13134644787616005333065),(822,1639378441399271468),(832,62870636653085369849487502),(833,1135037413527748780),(834,12953534641),(844,77078208550965587410927713),(845,1144045712428351662),(846,257511174986999933356833144849),(851,169335864074260),(861,9408884439714182652111),(889,2150098845719447346883892655210500),(890,130857454641328),(904,1099008066954502308),(909,139104060407996),(910,1148557009576845505),(930,1751936540138848260),(931,229254349103124),(932,32038895664264827462058000),(933,1787965337157812228),(934,9187541525778134745284),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,10330415394599735599109),(939,56829324605287432133439569433671221335),(940,851279296895164548),(941,136354475016279),(942,3547445),(943,1144051206697500736),(944,10330469431197724491796),(946,3219725),(948,1148555359436939483),(949,99135643833552435346219033),(951,3481873),(952,3514641),(953,3547409),(954,14499618272979467206722),(957,9408879931166014644392),(959,3514649),(960,3547417),(962,3416349),(963,2793757),(964,3514653),(965,3547421),(966,3383583),(970,7121298993149788815517),(971,402911604467305548626650698080924291088388),(972,262474118076966323544475885574),(976,1148555359033942175),(977,3481897),(979,3547433),(980,9335097462319832473769),(981,14942340130748496445506),(982,1783483730447679532),(983,122112871452844249915441172),(984,262472305868950137102397882384),(985,1117012568382709880),(986,954875284611965093),(987,140204578291884),(988,89464237222577360865640456),(991,1062977069368320165),(992,1144030860094898241),(993,3449143),(994,3547447),(995,140200551833772),(996,127006881996969),(998,89466598545441380863647761),(1000,3547457),(1001,126456722620471),(1002,13134536690777708732457),(1003,77078356151939224693342367),(1004,1044962121573064870),(1005,7181353014),(1007,71939646596776408078729384),(1009,968382234062151812),(1010,3481929),(1011,1387177408263856153),(1013,981897982156013608),(1014,1026900988382969956),(1015,14610298737421724516418),(1016,900800198816596040),(1017,954843394345042004),(1018,864771401797632064),(1019,1148544913472209071),(1021,1134987379439861884),(1023,1121513960731312182),(1024,113260906135695),(1025,563009332753899549),(1027,15643401971191922327581),(1029,819741999438700567),(1030,119688268305299409180672066),(1031,9408663734191759081622),(1032,1143994578694602878),(1034,1139540463197888669),(1035,9297978721614351212598),(1036,3514721),(1037,963850593599782998),(1039,3416421),(1040,3121509),(1041,3481957),(1044,40546078726349731936860903593536077972),(1045,136354877866071),(1047,16644882519),(1048,1144039664711049316),(1049,819735405523927094),(1050,1035908187637710950),(1051,684627416702812184),(1052,9224227824150620070042),(1053,1008886589873487968),(1054,1026937276696404117),(1055,657604719426961424),(1056,84628386289094863456772113),(1058,107598382910851808959569961),(1060,3578961113414436593686),(1062,5756032705080064180249),(1063,711647910324084761),(1067,1148545462221480112),(1068,1387164214594281513),(1070,75264044941172009836642377),(1080,1026940575633997924),(1082,1148536115432775837),(1085,1148557009912430780),(1086,1878056573977665577),(1093,10330559516384881221654),(1094,1071986468787191953),(1100,1265580220472336404),(1103,76473782561668017872978101),(1104,1117012568181407864),(1111,139648178266136),(1112,9408965504506736918687),(1116,1139538264174731440),(1118,869293692182863924),(1121,6936696433976968110220),(1122,711649014467035166),(1129,1878060425221546052),(1130,71939609680768615469858967),(1134,1148524020469325969),(1135,139103590383803),(1136,1391665616876118045),(1137,8301958157414907936913),(1138,616566079173813657413963399328),(1139,139101979811997),(1140,1139548158973821085),(1141,139102516584605),(1142,1139548157161939118),(1144,1139536613296578748),(1145,77077581316609641717039261),(1147,31435465893739874790965256),(1148,31435797966661148203360264),(1153,257515709381291294091886379016),(1160,1044962122512588998),(1161,1589817402068475933),(1168,1071984270032773325),(1175,107606942294677603507314729),(1176,89464347903039054343864345),(1181,9150634525732254580777),(1182,1148541615004549255),(1190,14647097636781151133702),(1194,9408979012556504359093),(1195,1148557007966085293),(1202,68725181423645),(1203,10330568516986596392967),(1208,1148547662855143593),(1210,77078356052838589796892830),(1212,9371972920119111884869),(1213,1139538263033618577),(1214,9371972920119112179817),(1215,139654889152577),(1216,140204712927439),(1217,9298185943824139755625),(1218,127007486189744),(1219,32644834507255021478117396),(1221,1116972980930379896),(1223,1139540462392541341),(1224,98967322140813),(1225,1144050653183541345),(1232,8228216240753963761694),(1241,1148557008301383839),(1249,5172583969358076896419974768468118),(1255,139652339015766),(1256,440756830163169145189180882972),(1261,126458199482454),(1262,1144040757310308417),(1266,139102583947348),(1267,10330505479785952755729),(1272,1148541614802854033),(1274,1148544913673478303),(1276,140203236565127),(1280,28412966809682178847457300),(1281,28412966809682178847457288),(1282,154485410668564),(1283,1387155418501259289),(1284,3383639),(1285,3383607),(1286,1337586683192967176),(1287,77078356115904377541337238),(1288,1031444175731146949),(1289,1144031961485680726),(1290,140203706269907),(1291,140202833731774),(1292,1148557009912430812),(1293,140204712779935),(1294,56826191963905616159858828),(1295,1387177408263987241),(1296,981885336094474395),(1297,126456656355462),(1298,84120693112872),(1301,1067469668241670228),(1302,134702322122872),(1303,106115691282591),(1304,1121513968449011796),(1305,864757104790536256),(1306,65976335400984),(1307,574467049234049460290119262358),(1308,126455112196136),(1309,1121479876542005272),(1310,68916667739741308687400985),(1311,1148557009576755388),(1312,9150310206077084893214),(1313,27807507699133690547486740),(1314,11400380605617169367072),(1315,9408979010358152175775),(1316,1148557007965921461),(1317,123705326469192),(1318,1148555358832697503),(1319,140204511649982),(1320,8264843959344669401113),(1321,1144024263025033281),(1322,3416405),(1323,1139538264443338948),(1324,76775128442215457117487176),(1325,1035941177416278183),(1326,1144052856703139961),(1327,65974992961560),(1328,1139548159443640477),(1329,1148557009576886460),(1330,13134568225872583925796),(1331,7822288786995836600404),(1332,7674633752568625479820),(1333,68009641365164960433545370),(1335,139103590645948),(1336,139104060145843),(1337,139104663568468),(1338,262470492037476332793191841836),(1339,9408979014206577254596),(1340,140203773083820),(1341,1139548709937578153),(1342,1139548159443738805),(1343,17047683159),(1344,140204712902846),(1345,105015844151461),(1346,3416373),(1347,139102986543292),(1348,139101979771037),(1349,7379409246058533036055),(1350,1535774206540029981),(1351,382843355278901268),(1352,1607840598483181641),(1353,127007486189734),(1354,99135754568056224505602065),(1355,515044718533180521813973803150),(1356,3514709),(1357,1139534415481462938),(1358,1071984270166769703),(1359,18740379517029239962648584),(1360,1139548159779184797),(1361,139104060407987),(1362,140204176031934),(1363,703187724824897537175839735820),(1364,1531279404348022804),(1365,1121512861085368344),(1366,1062972121566273712),(1367,136892821962776),(1368,1121512861085384728),(1369,140203236507817),(1370,70126220951332925597876358),(1371,7674624745369370738828),(1372,8560320698775009566884),(1373,9003029041896664555698),(1374,711652310518341665),(1375,140204713033950),(1376,1030041071399455274237604077588),(1377,8781695134059420057773),(1379,106115355779217),(1380,139100905971886),(1381,126458870366295),(1382,1139531116677685405),(1383,62871706505693199774892168),(1384,139100905914525),(1386,2150158270771006118234128973406212),(1387,229254349103172),(1388,9371603588666186735681),(1389,9224471039422762541239),(1390,89464348029142593159110694),(1391,9335151503865624019122),(1392,1531277205324603421),(1393,66498484090639526938181777),(1394,864774699862466584),(1395,9003002017000365522965),(1396,13134536684180303421481),(1397,1144037460855496728),(1398,1121514514916573208),(1399,1071984268556165296),(1400,1121502420288593944),(1401,1071984268623323309),(1402,8412616123095850721344),(1403,864791192402665526),(1404,9003056068993060806852),(1405,1121502422301589544),(1406,89464347903039054343880729),(1407,117660629598263),(1408,130857454665901),(1409,1135044008248049751),(1410,89464237222577360865640473),(1411,1026918033095172228),(1412,37782067953580825005703188),(1413,9298230997419579539660),(1414,6715317487940734992405),(1415,8560329705972452221100),(1417,8523260544995784310824),(1418,70126147096801536703266948),(1419,3514697),(1420,1531292598487195668),(1421,8191075032088595030158),(1422,2924873),(1423,1265567026333163540),(1424,1950076232515354632),(1425,1531279404817883209),(1426,810733700538114069),(1427,7674633752569565028488),(1428,7084207323526202335329),(1429,169880721203220),(1430,3726656680787848798228),(1431,170158797070203461017491916287379673071620),(1433,99135643779503741924089881),(1434,549700692145356836058130727057),(1435,9003029041897000100018),(1437,8412616117598292582454),(1438,1135017063770292289),(1439,139102986346670),(1440,1387155418031357977),(1441,10921215611965601529864),(1442,812120101642940573180854870041),(1443,1139538264443338916),(1444,139654889177175),(1445,1261083214357930004),(1446,1071986469257322701),(1447,154484940767252),(1448,2531609),(1449,7379400274594278998037),(1451,139102986346669),(1452,154487088513044),(1453,1121523316177813670),(1454,30527332484806378459922440),(1455,71333560125763489279221905),(1456,756683907134595081),(1457,9335174024613211054177),(1458,9335097462319832858797),(1459,1135044007576961088),(1460,1135044008248049704),(1461,864776896871931929),(1462,138550679928919),(1463,1135012667737473121),(1464,140204511314095),(1465,1148552611127369911),(1466,3394583733124747935764),(1467,154487558414356),(1468,139653412798519),(1469,229261395591253),(1470,10330424401798990340103),(1471,100066833129512),(1472,3579060201952221798408),(1473,140204713033918),(1474,1099002567986733211),(1475,5111711971772587458231506138464396),(1476,113260906021007),(1477,123159664394295),(1478,963857191877664901),(1479,77077544414117043620905126),(1480,9150553435095270719608),(1481,9408965501208202059959),(1482,9371972902526926135401),(1483,106115557081245),(1484,1391626030229389320),(1485,1148538315932745878),(1487,8781695141208258961583),(1488,9335115465172194959549),(1489,138551351042169),(1491,76473561146694287958220968),(1492,1071983720075149383),(1493,129757942767783),(1494,819750800968704151),(1495,105014636109975),(1496,139105000005820),(1498,9408911461310067622054),(1499,140204511650014),(1500,257515709381282286892631638024),(1501,127008962560166),(1502,99135754568056224505733137),(1503,9408979024649320308856),(1504,9408708775685859311775),(1505,1148549307894653062),(1506,9003029036947452944562),(1507,8301827554674377588872),(1508,869299194304913553),(1509,9003056068993060806857),(1510,139101174472878),(1511,864777999537676313),(1512,7342659925882862485639),(1514,9261364533069014925476),(1515,93096623194273017586163732),(1516,1148539962448511135),(1517,9298185943824139460677),(1518,76472970819332340091953300),(1519,102762421323924269040902169),(1520,1265562078530797588),(1521,27808430103891370167140360),(1522,3579051193653321211912),(1523,229252201357332),(1524,14647012062339038109700),(1525,9408654724793481027741),(1526,1148557009174143191),(1527,1067478469435760772),(1528,1116998822607650870),(1529,15680200859556904206344),(1530,1148557007630352543),(1531,869299739899117598),(1532,10330559504839942021139),(1533,77078171589914098054824056),(1534,77078356169944825700270200),(1535,27808430045344575414018068),(1536,65894058146376852752597022),(1537,1148557007630377119),(1538,10330424396851120906248),(1539,140204712829133),(1540,57728237199601030846922760),(1541,981897982156210240),(1542,139650191573113),(1543,126458199195703),(1544,62871559003799854209179781),(1545,139102919237789),(1546,9150553421901131186296),(1547,1148557009576493229),(1548,1139528367697477686),(1549,5030641754480161663230886806749332),(1550,102266461061265),(1551,1148557008100057247),(1552,1121523316177797284),(1553,37480722203628425615786028),(1554,140204712976606),(1555,3726625148993387438100),(1556,7674633752569565028492),(1557,7637744768021773295756),(1558,9408979012006949871797),(1559,138551350992993),(1560,1139542110049312935),(1561,1144031959606542401),(1562,76473561164710336339083428),(1563,71636566447463096423882820),(1564,9298163434072474353694),(1566,1148557007630295199),(1567,84628017435291377369079833),(1568,1148545463832150192),(1569,1148554809681158351),(1570,1148554809681100897),(1571,1148557009576632508),(1572,76473561133181838197891236),(1573,9335043396581295685780),(1574,9335043399330074755220),(1575,140203236507838),(1576,869294795519344656),(1577,8781695141208057897161),(1578,1148544913740849353),(1579,9003002018100078477460),(1580,7674638256168252850309),(1581,99135754491495030974652441),(1582,108312969494662),(1583,10330505466592283009044),(1584,9408852910117267636248),(1586,10367822327740365086728),(1587,17047142521),(1588,1144013269787746356),(1589,139654889152609),(1590,1148555359436914878),(1592,140204444541118),(1593,139654621298785),(1594,1148545463832068262),(1595,257506036793989633953746812936),(1596,1144024264635850824),(1597,1144030861705617492),(1598,1144020420103487504),(1599,36558191927280464109599749622318907532),(1600,122608969900183),(1601,981886983952621719),(1602,139654620708919),(1603,7932955736241568268447),(1604,139652204798036),(1606,140204712845519),(1607,140204712566957),(1608,9408979022452847386812),(1609,1040449725315408017),(1610,1148557007496159389),(1611,140204712960220),(1612,1148539963723473053),(1613,1148545463832297638),(1614,7895918115861831000198),(1615,139105000005852),(1616,14905446628855839596585),(1617,1044962122311065775),(1618,126457259556919),(1619,981902380337037398),(1620,117659958976598),(1621,963876435277062230),(1622,140202632290476),(1623,1148548762098712766),(1624,136354877866039),(1625,102768066640163598961909780),(1626,999917329072046230),(1627,9335169515514481582200),(1628,126456051720246),(1629,1148549310041358391),(1630,1135023660840157249),(1631,999917328870719511),(1632,1148557007630278815),(1633,1121524413742252087),(1634,5679688767732671858479633814249497),(1635,1144039656389353537),(1636,123157517115488),(1637,69218862422772157221511304),(1638,1144014367420325942),(1639,8412530502474114867225),(1640,1121514517600829504),(1641,140202632118431),(1642,229253879201812),(1643,140203236270257),(1644,99135754586077220420763656),(1645,1044961021390258340),(1646,1044961021591658672),(1647,139102986404013),(1648,131404995559591),(1649,62870636653085369849487496),(1650,9003056068993060610221),(1651,9187550532977523703905),(1652,18135842811238431282331656),(1653,1121526065091354820),(1654,1121514515990118440),(1655,1121527164602982497),(1656,1035925232349929606),(1657,68010194884595608055971974),(1658,12544240884268099248148),(1659,9224493560170953719986),(1660,1044961020786090148),(1661,2213847997219260776468),(1662,27808430103891370167156756),(1663,3579051193653321211926),(1664,9003056068993060544676),(1665,1121521664493649974),(1666,10330613566177009647636),(1667,12544222866020157857817),(1668,8302030241949530955840),(1669,13134568226422340100169),(1670,140202632265903),(1671,9408839372927153725590),(1672,27808430045344025523986452),(1673,9408663734191356371094),(1674,1008889887938060312),(1675,1062963875161890992),(1676,127008761307337),(1677,9335183032362355581100),(1678,3394583752918306299924),(1679,1387155418836803613),(1680,75264081897717705106325636),(1681,1139540462862344349),(1682,9408879933364501004454),(1683,1008921229388414992),(1684,9408884439712303276198),(1685,140201625632927),(1686,9335178535360133603501),(1688,45943830283361617287807000),(1690,981901280825409620),(1691,140204712517791),(1692,1139544860908855470),(1693,140202632405182),(1694,8302034753246813757597),(1695,9408654726441876037777),(1696,7084410015749225414812),(1697,14362787961),(1698,140204712960188),(1699,136353804124215),(1700,140204444541154),(1701,1148554809681158241),(1702,9003056068993060839629),(1703,626472924513724995157576188085),(1704,1148557006959206557),(1705,1387177408263856148),(1706,8818611126460476784800),(1707,27808430090378922017587208),(1708,73753072026006976002859156),(1709,1062977069368484009),(1710,16644751542),(1711,1144037459044016224),(1712,1071986467646464175),(1713,382843355748802580),(1714,9408852905719624155286),(1715,62871706577752443885592712),(1716,7563957791726800871560),(1717,1013431975707672733),(1718,8302034753246813479069),(1719,887308094182588581),(1720,1148557005885464733),(1722,1144019870682980406),(1723,8265145769249180598430),(1724,981897982155882520),(1725,981889732597473426),(1726,128108607766600),(1727,9335178535359059845294),(1729,9335169517714511872120),(1730,31133418915280303409061913),(1731,1148557008301646014),(1732,68010268423848631332905102),(1733,13134550210373489336356),(1734,1022438075987951764),(1735,10330568530181138620424),(1736,10330469437794794242065),(1737,1148544913942175945),(1738,117106042126360),(1739,136903492550680),(1740,136894969708568),(1741,9335097462319832539309),(1742,77078319204407881946759340),(1743,140204712976574),(1744,604184865318429938479321612437),(1745,1531292599292960788),(1746,10330307299411780313096),(1747,4848070369274782622717381442863238),(1748,616563963369094323334083297414),(1749,8449599694789079015572),(1750,1008912430745255990),(1751,1148557008704381135),(1752,9261364524271848161428),(1753,1148544913472233631),(1754,8412679160296561352741),(1755,544759510679549850211432243333),(1756,1008926177124515936),(1757,1139541563179376841),(1758,1139536613296603300),(1759,9335047910074916995096),(1760,8523220018653901873302),(1761,7121298999746992775313),(1762,124809201172684),(1763,9408708777333515542552),(1764,1139538264443191472),(1765,626471413061271037147977580700),(1766,139653412798585),(1767,17047535737),(1768,7822122094977765023765),(1769,954848886466486293),(1770,8744747577974843482260),(1771,140201625657503),(1772,116010960257179),(1773,8707908163811694452869),(1774,864795044384989340),(1775,9408965508355497320620),(1776,140203236565158),(1777,89464348029142593159110664),(1778,1148557008100057269),(1779,93091014645392451370721300),(1780,10330316306611035054088),(1781,11437260579115939127321),(1782,84627943648308485461057558),(1783,1531332181376016404),(1784,8375677594009993519254),(1785,8265123243004034801785),(1786,1139536614571647133),(1787,1914089222240510020),(1788,1144000075379777564),(1789,69219231389185426411004063),(1790,1010191111911895880212456988738),(1791,954875284611965077),(1792,1878047777884643353),(1793,8375646055617254277252),(1794,139653413257342),(1795,604186074354943536046754136232),(1796,8302034749398522790045),(1797,1008859096713429016),(1798,1022421581300023446),(1799,864790092622602292),(1800,8560329705973257527431),(1801,631421359682140702863340789933),(1802,1121520016099434630),(1803,1135017065783959624),(1804,11363487112520941248532),(1805,8117414157133615939717),(1806,139103724937380),(1807,140203236565190),(1808,8523251546600273862791),(1809,1387177408666705956),(1810,1337624618693206057),(1811,1035923583082487951),(1812,1148557008100139191),(1813,1121501864626929704),(1814,1148555358832697527),(1815,99135754523020228232028167),(1816,1062977069368598727),(1817,1139536614571671721),(1818,26296350433634148407255060),(1819,1099008066954502340),(1820,67103020836979225140650138),(1821,981897982156128310),(1822,1013431976714297489),(1823,1135026966690889852),(1824,9224241334949502181530),(1825,1035947774888738918),(1827,1148548212476879039),(1828,125907236135081),(1829,140202632208556),(1830,9408979022453115682973),(1831,1139544860908699805),(1832,140202632143007),(1833,864774699728445464),(1834,77078356052838589461323934),(1835,6715299436706505596949),(1836,6715425574331791884309),(1837,59243416400319521383055493),(1838,139102986395829),(1839,8264952076524132671509),(1840,67103463518288104782012566),(1841,810733705034899477),(1842,76472823227379098217324640),(1843,5608458752490387791896),(1844,1139548709803647145),(1845,1148557009107083447),(1846,8301899612812734611484),(1847,9408884439714383716527),(1848,105015642783903),(1849,18135842811238431550808072),(1850,100065759518744),(1851,9150233644879191466009),(1852,139103456428220),(1853,9039904516195933970589),(1854,981897982155915292),(1855,71334740861516989099909265),(1856,1148557008704118973),(1857,1139548159443640494),(1858,6678405983748827086872),(1859,7084207323526202384505),(1860,71636529581036133147615374),(1861,9371648620262064889941),(1862,139105066664108),(1863,15089819494548301324294),(1864,1013431976714690720),(1865,170158797617892902265811495991849829580804),(1866,10330568530181138620436),(1867,9372022476213258363054),(1868,869299194305134752),(1869,9150409306713055330424),(1870,9150287705672744869909),(1871,126455917502516),(1872,77078356178967968947364023),(1873,9371648634557662142485),(1874,1044962122311000230),(1875,9150598491985956544632),(1876,9150598490336890331256),(1877,136351656640599),(1878,9150598493085333971064),(1879,1013430876330262687),(1880,8744770122915042140320),(1881,41874982203579477561631076364007342216),(1882,9408979022452780179613),(1883,9408956492908697215096),(1884,995412079304810628),(1885,631424684191228648491612184735),(1886,37782510914131023553019924),(1887,1013431426018943123),(1888,62870046294216368882516103),(1889,1148545463832027319),(1890,9408956501705730130040),(1891,125907840344228),(1892,1013431976714281105),(1893,1139542110183596189),(1894,9408979025752925913308),(1895,1148557009912078527),(1896,1116998269227999352),(1897,140204712665277),(1898,1607906569784827977),(1899,9408956494009484279928),(1900,8265145769249046364316),(1901,99135754595081671299113028),(1903,2398315440155648008200),(1904,1121495274603864116),(1905,140204444541157),(1906,76473561133181838802059428),(1907,89464348038147043567673352),(1908,9150233644881338966041),(1909,74959267587872811111186552),(1910,1144037459043811393),(1911,9297983259302731743356),(1912,1135043454063018049),(1913,8301989711202689261700),(1914,30527775260712291088408584),(1915,126454038454296),(1916,1135043453593067585),(1917,1144050653183541313),(1918,1116998821802344535),(1919,1004404982089474194),(1920,1265558228562255897),(1921,1148557009912176828),(1922,19647258416734393593937940),(1924,1143997876624957464),(1925,10330469431197724475400),(1926,139652339515518),(1927,1044949476652220591),(1928,10330469432297236119572),(1929,1144000075648213020),(1930,109963377303624),(1931,604186074354943536044875063464),(1934,26296350424615404213313556),(1935,569519521387309359252768997510),(1936,1265558228897800221),(1937,1135044006637437015),(1938,15436529751),(1939,123157516910679),(1940,75264155684691797229707328),(1941,1044948926493753519),(1942,109963377434696),(1943,9150233644879728287753),(1944,140204712779966),(1945,631418941461494533986939224198),(1946,1035942826683719814),(1947,1130507972356915350),(1948,9335097462318624678057),(1949,1121501870600020032),(1950,9150242659781672165473),(1951,126456722808896),(1952,1139547607807819828),(1953,1062977069368484013),(1954,1878056573507805204),(1955,8412724196295184293984),(1956,10330613552982870097937),(1957,76473265998790206305050800),(1958,9408979022449693008029),(1959,1117015861414002753),(1960,1121502421362065448),(1961,136902150111284),(1963,4219219100147671792618166002262152),(1964,702645111263600673),(1966,1116998820728602711),(1967,76471568700152851494854813),(1968,70126220951332925597876371),(1969,9150296695277598482455),(1972,549710363957796166458557046929),(1973,981897982156275784),(1974,8486511133003174191143),(1975,1139536612759666865),(1976,1121513418626170952),(1977,14942245541958624911366),(1978,9335178535358992711837),(1979,70125372288515545213755527),(1980,131407143190700),(1981,1878104955240751145),(1982,1076487319165960318),(1983,1265567024185417748),(1984,30528070408617470642561044),(1985,1143997874745909272),(1986,84628386424209449347653654),(1987,9372085530456936267902),(1988,26296092093637178211598355),(1989,1121512868937465940),(1990,1144051203006005272),(1991,5172640913694370318367563439030406),(1992,1121512868400496694),(1993,136347764326487),(1994,26297272793355832021737497),(1995,1139540462392582301),(1996,9408979022453518598337),(1997,1044962121103048879),(1998,1144052852273717313),(1999,66498779238544706290983045),(2000,67103020796430335752716433),(2001,68009715161141307633746065),(2002,1143983581094928449),(2003,1040457422299799716),(2004,9261305960982004490390),(2005,9335169515514951745656),(2006,105015844151468),(2007,1144019866924884055),(2008,126456723087424),(2009,855786745819873430),(2010,1044962122512654543),(2011,9187577552925684768964),(2012,76473561142185738045284509),(2013,1067478469435760787),(2014,2213847997219260760072),(2015,250093206342312005629640867848),(2017,12987512183940916576288),(2018,84628386433217748785111057),(2019,9150485859658302169097),(2021,77078356151936474907369655),(2022,9187446928192572915880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187430f80490aa5 0x24cc45e84308093 0x10c437389268863 0x24a21c3c387126e) (w 0x1b8c48d44318e76 0x22f636f892c8aa7 0x3eca477c4cd19b9 0x2f347b748f58756)) (q (w 0x19c471b48fb858e 0x145248fca111237 0x12cc1584925824a 0x24ae37089268563) (w 0x692109c2130ca5 0x10f2329c12503b2 0x38da49bce1f13f2 0x25454b4a278ce6))) (q (q (w 0x370a514c2c503ba 0x173c55f4a6d85ae 0x2b1631b8fb4952f 0x111c2278031084d) (w 0x109e0eb8f688063 0x10b6032842d1995 0x101427180e90a09 0xb5c44640e98dae)) (q (w 0x3d600480f4888f 0x223636b840f18ad 0x1b4c569c6f71d99 0x29e653c8dde9623) (w 0x2b864098a5515c1 0x18f62fb863d0f51 0x124e01284930825 0x1ea61a482851f59)))) (q (q (q (w 0x53c1898b890341 0x29fc4e74b3185c2 0x220c06c88a6939f 0x1d2a5aac9271673) (w 0x3842080c101020e 0x17dc67244338866 0x2aea5c4c63b0db2 0x38fc13b8abb89d2)) (q (w 0x1d4a5cecd191946 0x19c45ce4753861e 0x101c3fd86d905b6 0x2e2431d85f70866) (w 0x2e7c15783128c77 0x2f2c21e4b89847a 0x18842558b9d801a 0x139c00486d90bee))) (q (q (w 0x34640064ba589d2 0x182424884131767 0x17dc2ab82fb0c1a 0x138c35f80050db2) (w 0x187a274c4e909ce 0x17dc274830b174a 0x12ac08f8b9c89d3 0x24310861f0626)) (q (w 0x13a436483550e02 0x2e7636c85f705b6 0x183430484911765 0x1d4c07582fd1b42) (w 0x1b245c28701173a 0x1b6416d85f709d2 0x8f4672827689d3 0x1d4e27486d90bee))))) (q (q (q (q (w 0x2e2413b82fd1a01 0x13a436c82db0182 0xa4c17f4b9d8bee 0x2e9636c82170c12) (w 0x13a43a98b9d0b62 0x2f12274c2db0bee 0x11bc17f827709d6 0x182421e8da10ce6)) (q (w 0x1b64001821b080e 0x1c6475c86068b63 0x2e24564866f1a36 0x10cc11f8621008e) (w 0x17dc6cd86d905b6 0x1fcc00a881a8ea7 0x26ea3a9c4e90ea6 0x1ccc4d34b898e7e))) (q (q (w 0x2ece3998918973b 0x257a5e2c72f1021 0x274a5e5c7330e62 0x10f43104bd38e62) (w 0x2b2411e8b9f0d2e 0x86c2038da105fe 0xb6c2fb87530006 0x16c41f646978db2)) (q (w 0x187c30e8b9f047e 0x1a1c27482db0bee 0x368421983ea8b63 0x85c5d2860d0052) (w 0x13a436c82db0bee 0xc6c18c85408ea7 0x262a5cfc5f70866 0x1fec18d8ba58e5e)))) (q (q (q (w 0x13a45cf88111877 0x15022d8c5b10d2e 0x16c418c84070636 0x1b6467245b18bee) (w 0x284457c800a8d2f 0xc4c1aa86c909c2 0xb6c30d843d008e 0x328c34b82770db2)) (q (w 0xd5634485b10bee 0x86c3028ba50ff5 0xc241f5461b847e 0xc6c30d43098c1a) (w 0xc2434384ed0cde 0x13a41aa8621047e 0x181c2d885f70db2 0x188411f830918ba))) (q (q (w 0x13a436c85f706aa 0x86c18443558b62 0x187c30e823f07da 0x16c427486d90bee) (w 0x14ac398883a8c37 0x1814303866f0c76 0x10cc20384051f4e 0x13b430d83550d0e)) (q (w 0x13a436c85f70b62 0x187461d8f7c86ab 0xfb423384731a36 0x13a4184821b042e) (w 0xb6c1aa84df0d92 0x3842184c6d90bee 0x1a2400345b18876 0x30ea30dc3eb081a)))))) (q (q (q (q (q (w 0x86c2338f7d0cde 0x2cdc30d860d0c0e 0x187411e875304ee 0x13a436c82db0c42) (w 0x17dc1aa85b10612 0x1c59b8b0e8c37 0xfb410d860d081a 0x13a436c82db0ea6)) (q (w 0x10d42fb85b10612 0x2b7a184c3550c36 0x1034772435589ca 0x13a636c821b000e) (w 0xbfa184c6370611 0x186e36c8217071a 0x225231dcb9d1349 0x5444147538372))) (q (q (w 0x544844adf9102 0x85c6244af9920e 0x28443034b0f8db2 0x24ae4958932973b) (w 0x27125cec6d71739 0x126a5cfc9b5002a 0x10e46924c3b9322 0x1cfc4e94439847e)) (q (w 0x1b5c2028a269893 0x317606c8da4944f 0x35e06b810f0e95 0x19bc71b847f1c39) (w 0xe5e31c839688ff 0x3b22631cab311fd 0x16144504c6f8b7e 0x53c0d34c8b8af2)))) (q (q (q (w 0x273e37889ce9997 0x45a03ac28100e9 0x1ce47d241178232 0x33760ef8fa28503) (w 0xd5a672c58f1d91 0x18dc48843578dfa 0x34063668fb69223 0x16ba477c64d11dd)) (q (w 0x1b3423545af8da2 0x18be3178cd888d7 0x2d12041c0050105 0x1ea42524b458c5a) (w 0x194e1d98652894b 0x10aa59ac1d71669 0x1af416c442b8c9a 0xea631683a885b3))) (q (q (w 0x1a7266cc3f915ad 0x1b4444f469d857e 0x140e36c8502913f 0x2c22692c0d11f11) (w 0x38466a4b0981b6 0x34be26a8c4099ab 0x34ce44880e11269 0x30ee3388c3b1d8d)) (q (w 0x1c045cb81571c81 0x3606200891a9ae7 0x1ab430f82a10fbd 0x36964b288b68d5b) (w 0x35b23b4c6fd0ed1 0x31026b6c57d0b76 0xa8430f4dc399ae 0x12d2150c6bd0f6e))))) (q (q (q (q (w 0x131c4384e11898e 0x544d64e45899e 0x4347474eb9937a 0x198a766c1350266) (w 0x15c02887511d1e 0x19e424d46639d9a 0x47c78f4751810a 0xe3c0c34ecd8012)) (q (w 0x1b844ae4edd8b1e 0x72442d4ee592d2 0x6a40a0809102d6 0x2f545d841c9834a) (w 0x1ab2783c6d10cde 0x187410d821108a2 0x18dc71b87110bee 0x2d4c5ba44518db2))) (q (q (w 0x1ab643f81650aea 0x384782c3691e09 0xc6c190892312b2 0x1b844d188c70216) (w 0x3daa78cc015134a 0xf1c6b586fd1a56 0x3c642e381db0f42 0x182278cc9a71e2a)) (q (w 0x379c0fd899b0c96 0xc84491895905e2 0x34ac7b586790636 0x392c35a86bd0dfa) (w 0x24142e387a1078e 0x42c0d786ac9247 0x1ab60968015134a 0x1ab446389231e29)))) (q (q (q (w 0x2d4c58c88090eba 0x269c0968f191146 0x1b844d18015134a 0x248e26d8a688d5b) (w 0x27a467285bf13b9 0x29a600a89bf0a42 0x29a653488e712c5 0x29a472185bd19c9)) (q (w 0x3392534c015137e 0x544df8a690b6e 0x29a428b89ae94d3 0x2d4e0ba89be94d3) (w 0x14845a94a6994d2 0xe2439b89629bcf 0x390a78ac9ed1512 0x3c662c784cf1d22))) (q (q (w 0xfe478dccd50ef1 0x327c07089d9060e 0x3c6437c8c13125a 0x148c44485f5133a) (w 0x2d4c28f8517135e 0x3c662c78a6910ca 0x258c01086e31291 0x3c666f389e91e32)) (q (w 0x27a42c78c9713b9 0x2c7c18349dd9bce 0xb0c6ac8f0e9e3f 0x1b046db82211c86) (w 0x39745ab8c4b1512 0x1b541c78aa11826 0x33c070892d167e 0x163c4ee89d91e3e))))))) (q (q (q (q (q (q (w 0x17cc0f6896303b6 0x145c4d785231112 0x147c4ce8a6910ca 0x3c54721486596a6) (w 0x3c642de85b70b7e 0x2d4c6f389e910ca 0x3cdc0ea8bc290cb 0x1cac39486fd0dfe)) (q (w 0x45608a89ff078e 0x27aa0eac6ef138d 0x2a64554492d8dda 0x29a650387bd13bb) (w 0x3c8c4e34b5381c2 0x378a5abc9170a42 0x310c49b4bc38c66 0x35661938b6c9897))) (q (q (w 0x7526f1c521138e 0xc6c06441d58a42 0x3c3e0ea8de792a2 0x271c78ac6eb13d5) (w 0x19c47034f198a42 0x91c26d8d6d1c7e 0x18e436682e716ae 0x3c7e7878f190bee)) (q (w 0x2c0430f830f1669 0x3c7c26485c50d12 0x6e443488b511b2 0x378c44881cd038a) (w 0x17dc31c81d512a2 0x2d9c4a84f1f9e32 0xfcc3538c2096cf 0x1de45428a5509e6)))) (q (q (q (w 0x3c645b38f1f026a 0x2d5c4d2805f03aa 0x3c3c6f1889101c2 0x27820eac52d136e) (w 0x3c3c07081d5184e 0x22445ab852d136e 0x75629b89a51bc6 0x1a9e0a8857d0ab5)) (q (w 0x7545abc6e113f5 0x378c6a589d49bc7 0x384c3e34d4b96ae 0x1a645b68e138d0e) (w 0x278431989a50d0e 0x2d5c6f189d51a96 0x2d2478a8627122e 0x25ac5818b569693))) (q (q (w 0x352e3778de69607 0x11dc4f04de796ae 0x27fc4f58a851c3e 0x1b9c375841b0ef2) (w 0x1a62500ca01025e 0x2c0451b4f0f8d0e 0x1b0437f8e3f099a 0x34ac39587270b9a)) (q (w 0x17343944a37878e 0x3ddc1214f158dfa 0xb442414ce199c2 0x338418982e104ee) (w 0x2a3c34e83f310d2 0x1a7626689170406 0x10043a68ce11c19 0x133434e89e10ce2))))) (q (q (q (q (w 0x28dc3478f151c7e 0x19541e38d2b1e1e 0x42c46c82810d3b 0x34cc0e88a0101fe) (w 0x2d246f189d51122 0x379c17386ef12a2 0xc9c5ab89171606 0x21a65ab86ef12a2)) (q (w 0x2dd4201855d0935 0x19e407f8eef050e 0x74434e84cd0906 0x22446998d2b1c7e) (w 0x4541e38e4b1e2a 0x16a42d388d913fe 0x275432a88690b42 0x1bbc4a88b491bc6))) (q (q (w 0x2c0c6f382e716ae 0x1fc01d80b0822b 0x2d5a201c04105a2 0x13b4283853f1ab2) (w 0x2d5a08ac1151bc6 0x2da08ac1151e46 0x14bc4ea45a7892e 0x25ac3a089fa8b53)) (q (w 0x30ba34ec32b0666 0x1a742d448698656 0x1a7643489d48b53 0x1a72434c6e312a1) (w 0x26dc08a89c70a46 0xccc4fd45a98b52 0x2c7c09a45a98b52 0x280602f81c50d3b)))) (q (q (q (w 0x27224eec9dd1049 0xe3c7268a378dd2 0x25744a18a01114e 0x1b3c4e3832d0636) (w 0x150429f84a7124e 0x2a3e22184ed025a 0x199c24f85710f61 0x36443b58b3309ee)) (q (w 0x20943c08b171532 0x5a3d8c3f9104e 0x1fe43b2800100ee 0x40c000c66b0986) (w 0xcc24f831b1286 0x7fc3b58b33038a 0x1f9409a81311b22 0x202440287810f4e))) (q (q (w 0x150402f83f90c66 0x2a3c3d884a7124e 0x110c096853f0bbe 0x2aa44bb89c109da) (w 0x5c196895c802f 0x4b425389270a82 0x271200bc4ed0886 0x384493832d1956)) (q (w 0x8a457e407792ba 0x130c47b47659942 0x117e230845f0ac6 0xfe431981b90296) (w 0x3a3c3fe80db00be 0x37c069874b0f06 0x117c05e414b857e 0xafc0a581330212)))))) (q (q (q (q (q (w 0x1ff406d878107f2 0x34c3a587831d1e 0x2f6319805f01be 0x18fc69f84db1881) (w 0x27244e2885f1196 0x1cf40e681b9137e 0x2bf41ec822f0e66 0xe7c3b28347017a)) (q (w 0x249c0a489bb1382 0x7fc3e885fb094e 0x34c319805f0f4e 0x3dcc06d88a701be) (w 0x1cf44e240bd92ee 0x2f40a5c9430636 0x52a05ec4a7124e 0x3dcc05e83610eca))) (q (q (w 0x129c49389c112ee 0x18cc02f87a703fe 0x2bf205ec0df01a6 0x2df4116830507a6) (w 0x271418d8943021a 0x249c31980bd0e7a 0x1e9c3c087c5094e 0x2f7445340bd802e)) (q (w 0x271c00b80cf01b6 0x5244dd8247017a 0x2f62fd84a7124e 0x229c0a48bdd1375) (w 0x33c07080db124e 0x1a720a5c5fb048e 0x52c547422d80be 0x2034591414b938e)))) (q (q (q (w 0x2ccc24f80330e96 0x2f43f488090ed6 0x25dc06980df00ee 0xce0a583f91382) (w 0xc16212866b08c5 0xa6a124ce8f0491 0x1fe426181cd057e 0x92401a866b0eea)) (q (w 0x2ccc333849f060a 0x1fa440488270ed6 0x1dc01980bd0292 0x129c493814b002e) (w 0x17ec4e0897700be 0x1c9a00bc3f90c66 0x1da435e81b50b66 0x2d12019cd490d0e))) (q (q (w 0xb4460e407787e6 0x18fc0198c68817b 0x1bc41c3891d0192 0x1bc41c3833d1d3e) (w 0x1c92019cee10a76 0xcc0e0414b8d6a 0x24a439f80c88067 0x1bc41c3891d0066)) (q (w 0x2c5400e8ab88067 0x1b5c38840c98d86 0x70603f8ab6836b 0x9262d7847f14dd) (w 0x87e019821f1265 0x3b0a182c0331255 0x1edc56d43478c6e 0x16fc218438784ee))))) (q (q (q (q (w 0x24d401989330e56 0xc1410f86871b3e 0xc141da8e0e860b 0xe7e0198933043e) (w 0x16fc39e8c251269 0xe7c49486e1124e 0x87c18283b5123a 0x24cc45e80331266)) (q (w 0x124c14b421f8066 0xe7e04080b6860b 0x1a14129822711e9 0x154c49943d3856a) (w 0x3102019c21f0066 0x113a10fc2d30c86 0x12b413a443180ae 0x1cbc6eb89c884eb))) (q (q (w 0x161c2c289c7194e 0x117e5d08716889f 0x3a42230c0211a85 0x1ea435744638b86) (w 0x133c2c586750e36 0x1da43438daf194e 0x127e36f89bf1b3e 0x1892195c32b0065)) (q (w 0x357411e83131902 0x1c9c35e86c10f6e 0x3e43578679075e 0x17d4378868719ae) (w 0x1cf44ae89db099e 0x32a22a9c49f138e 0xd5c6a14765863a 0x25742a98463194e)))) (q (q (q (w 0x154e24f89c70e7a 0x32a23bac0e31aa5 0x1a343958783876a 0x16342be8ca70b86) (w 0x1f144b288a68f8b 0x220c17789428f8b 0x1a34395852f076a 0x329c45388cb0b86)) (q (w 0x16142bc8589089e 0x1d946da87c51352 0x271c39e895d0aa6 0x32ac01942ef893e) (w 0x271c39e895d05de 0xd1c4ed42ef893e 0x257417786e31286 0xbbe24f89c70e7a))) (q (q (w 0x276a1b9c3730065 0x271c227c7831b3e 0x26ec3a0873b12ba 0x36c41db42ef85de) (w 0xbbc4e745538da6 0x1cd422789c885df 0x370a227c4611376 0xbba230c4d50c82)) (q (w 0xca4019457987be 0x26fc2f68c4e8653 0x27244dd85790dbe 0x113c4e3872f0e76) (w 0x127c4e3457985de 0x27243a089bb0e7a 0x127e2bc895d0e6e 0x38c1b38a4505d9)))))))) (q (q (q (q (q (q (q (w 0x15ec2c58ca68bdb 0xe0e1c180328ecb 0x1e0e2dc85c3194d 0x1a5a3e2c0171351) (w 0x26da34bc5f70c6e 0x5c461447d18ad6 0x5c604a81d7034e 0x2fea0d3c175132d)) (q (w 0x4544db41d78b9e 0xcb401947f9938e 0x254c6208f24917b 0x214c62884d90e62) (w 0x1e0437788fd1e92 0x23d60708da31012 0x13641f28e470d65 0x355439348f785ae))) (q (q (w 0x183433986bd075e 0x1645f183f30c16 0x195447b885f039e 0x284c36683371212) (w 0x2d041ae81fb1b6a 0xcdc2b480e105da 0x19542b488f51656 0x23d60708321066e)) (q (w 0x3b4c5c18d5510f5 0x1ba44e488f79d9e 0x23d43fc8c19002a 0x5d43fc48f58642) (w 0x23d427f89a8923b 0x1cc44f548f58642 0x24a60688230924f 0x23d2495c17512a1)))) (q (q (q (w 0x3a5a47ac8bd0a62 0xf7435586b3055e 0x24d637689529267 0x2ffa509c5d31499) (w 0x29162b480e10376 0x3c5a47ac52511e9 0x1a1c1cb4a4d8d42 0x1f9c5a88c5c951f)) (q (w 0x266c5478ca49607 0x2c5e4d38321127e 0x311404685a10329 0x26740dd81090162) (w 0xebc37688c700fe 0x2c7e16b839d0776 0x1c9c35e8d491949 0x2c7e65d804d163e))) (q (q (w 0x26743dd822f17e5 0x23cc6a488590c4e 0x1c9c1f286bd06ba 0x30125a2c2030bf6) (w 0x2d141dd88c70376 0x2c7e16b8cbb163e 0x231c4cb89a11931 0x2d164d388411f8a)) (q (w 0x23741ce8deb118d 0x34406e822907ca 0x11dc50f8e2306ba 0x1e4454287c310b2) (w 0x216c16b8b1f0f1e 0x269c4cf896f168a 0x35dc6ea47918406 0x1aac28d8bc10946))))) (q (q (q (q (w 0x335c6ce8c41188a 0x1bb44ce8d7d0d0e 0x11dc4ca835d019e 0x1de45428b4110b2) (w 0x1c0c2ef86f10f22 0x1e4610185fb134e 0xeec0e48c451e65 0x1e244cb88c71342)) (q (w 0x1ef407f81110212 0xdc42b787e709f2 0x2c5c3c888a301b2 0x24fc4828731134e) (w 0xcdc45e88f50642 0x13e637489a68393 0x24fc0e489a511ee 0x26720e4c8f50642))) (q (q (w 0x1bb444447918dca 0x216e37788828f87 0x21fc2928af11105 0x72619c81c911eb) (w 0x2e2a47bc6ed1399 0x1ab24b7c5370a4a 0x26642908997066e 0x25be51d896f132a)) (q (w 0x14c419c81c91ee2 0x25be19c81c912de 0x25bc4cfc32107f9 0x7244cf496f8392) (w 0x24fa0e4c96f0dd2 0x26624b7c3211986 0x13e47878c410be6 0x24fc4b786ed133a)))) (q (q (q (w 0x72419083e307be 0x26fc38e8a3687c7 0x13b400a8c190dda 0x13e619086cb0a4a) (w 0x149427c853113c9 0x25be5bf890889f3 0x202c7a481dd10a5 0x368c4048b750f02)) (q (w 0x6b407086ef0ad2 0x3c9c298832109fe 0x2dda27fc5370642 0x774465499f81c2) (w 0x4bc7a4810910be 0x26ec0708569133e 0x25bc27f89431352 0x14c429b85250ff2))) (q (q (w 0xf8c27c8321035a 0x38475e41c98392 0x23d419b81c887c7 0x1a9a0e4c8bd0672) (w 0x1edc1ad44f98b76 0x68227fc277075e 0xca258c1a50962 0x16fc7254315862a)) (q (w 0x1a9e06c8f448b77 0x374247ac6df1159 0x27aa4b7c033164a 0x1b844ed49a18dbe) (w 0x28de167848293b7 0x147c51dc6e1093d 0x2c5e370888295e3 0x20d258fc6e1114d)))))) (q (q (q (q (q (w 0x19e41be4b258dbe 0xeac10583b10d0a 0x1b7c4ce437d88ca 0xed42df8c4f168b) (w 0x844d2872f134e 0x2bc657886e1132e 0x31e25a4c73b1349 0x23b40194b51876a)) (q (w 0x2d5e39a899891db 0x2d5c4d38d9f1689 0x31fa5a8c99916a2 0x15641ac85051f76) (w 0x6160c286b50d7e 0x2d221acc6d718ad 0x1566578899916a2 0x22922d4c5a91121))) (q (q (w 0xdf25a4c5690ade 0xed426684830c82 0x176c2628aac86fb 0x10a621485148907) (w 0xc34214817505dd 0x1afc37c848307be 0x1a141be83b30e2e 0xbbe10586770756)) (q (w 0x1452214c175089d 0x10bc1888f7d0a96 0x273c52c864118a6 0x1ae436e86df1b9e) (w 0xdf457882ef0d6e 0x1c6c2ac83ab0d0a 0xec45e6820b0cee 0xdf60ba89ba85df)))) (q (q (q (w 0x3a621d5c7351231 0x10a21d8c1d91ebe 0x113e32086a118a6 0x36d44d480e1130d) (w 0x2b7c4848089137a 0x15540cb85da8113 0x10bc310830f0a2a 0x346422783e50112)) (q (w 0x39e435c86d30cd2 0x23c418e8d390e36 0x22618f81750c82 0xf4c56e805910c5) (w 0xeac48543d3856a 0xeae070837707a6 0xeac4398619110d 0x1cd45ca43ab856a))) (q (q (w 0x18621d5c3ab1e8e 0xeac48389ad0c62 0x1a843118227061e 0x29b40b783e5056a) (w 0x190418e88f10b36 0x10bc2a8855d063e 0x26aa0b7c6750cd2 0xddc56e43ab98f6)) (q (w 0x1b7448c89e3172a 0xf9415a83ab1cc6 0x14542ed83b1032e 0x34643108227061e) (w 0x5bc38b86b70d72 0x23c4173842f0a32 0x157418f8641063a 0x390404484290aa2))))) (q (q (q (q (w 0x6ac092849e8113 0x166c76c81f30aa2 0xa5c003822282df 0x27c0b781770b06) (w 0x1adc36984d90866 0x28dc38d87170d66 0x3a6413b89850cee 0xc7c0ba80890d0a)) (q (w 0x190418e88f105ce 0x28dc6f982d88113 0x1af437c8d1b1a32 0x7246e786410112) (w 0x1564177831515e2 0xfc26c809c8113 0xacc35883130332 0x1a2c11e89850d8a))) (q (q (w 0x3a646e786411946 0xbbc04482c704e2 0x10bc214403f8ab2 0x1904345823d0c46) (w 0x26f2044cbcd1b9e 0x2242ac409d82ea 0xcdc57b403f807e 0xa3c17e8027043a)) (q (w 0x14044a28ceb1842 0x246d440898a5a 0x3684013825701f6 0x24e439f89450a6e) (w 0x18e42fb86cd066e 0x10f204fc0890276 0x1d3455a84ab08a6 0x9ac14780090fbe)))) (q (q (q (w 0x17dc013821d01f6 0x3d8407d416f8c72 0x30846d0802908a6 0x17dc366809f02de) (w 0xa6044813b0c72 0x3684221873f07f9 0xa419682fd1272 0x18e42fb86cd0a0e)) (q (w 0x6b40cd40298112 0x1d341f9841317c6 0x8743ac805f051e 0x30c49c833711fa) (w 0x15a403880fb0e7e 0x36844a282fd004e 0x250c2928521127e 0x21dc04489410052))) (q (q (w 0x17dc36680cf0276 0xcb412440298c72 0x1c65b186cd066e 0x18f453d847f193d) (w 0x1c43668fcd0113 0x11aa038cb631832 0x353c038409f88fe 0x3062038c6cd16c6)) (q (w 0x306207dc5310a4a 0x1c44a2852d0a42 0x124358407181f6 0x5be39989388093) (w 0x17dc6a4817792a6 0x226a0cbc07112a2 0x1a244018e3b0afa 0x381c0248669092a))))))) (q (q (q (q (q (q (w 0x6020ccc5f70bde 0x226c1ba815703da 0x19c440182771c76 0x3bca0cdc6690ce6) (w 0x182435981ab8056 0x1a2c526819b0e9a 0x66401485370d12 0x25042fb832d1ea6)) (q (w 0x18e403889510a5a 0x17cc02440298d9a 0x3d4c0cc802911ca 0x17dc3668197065a) (w 0x148403889510c72 0xa64a2852d1282 0xa46a4833702ed 0xa603889510bee))) (q (q (w 0x254a0bbc0dd0cc9 0x1aca0cbc731151e 0x3c5c0158413090e 0x25420ccc6cd0e9a) (w 0xa60148071032e 0x1c639f832d1271 0x146c04fc6cd013d 0x25ac0ba87ff0a4a)) (q (w 0xc8419285f71e52 0x116404f41978052 0x66e192830916c6 0x1ce40cd8d4913fd) (w 0xa42fb81970e7e 0x66e1af8a06832f 0x2242124cabb0019 0x39bc1c34271864e)))) (q (q (q (w 0xc942d7860285df 0x3846d142fd8612 0xec6398896a8757 0x1a1e9c5cd1cc1) (w 0x7544ea43fd881a 0x11641e082fc885f 0x18e42fb866f08d6 0x3bb44af42fd8612)) (q (w 0x3524190852d0783 0x10ce17e842f0bee 0x10f644980e11371 0x18ec3998c3f1125) (w 0x10f2227c7bd0efe 0x10f61b482f30e66 0x10f621e844f1765 0x10f621e87331391))) (q (q (w 0xcc21e873311b5 0x113e373895c887b 0x244221ec43d12da 0x2e1c68485e71c72) (w 0x259444e8e6d029e 0x114e0c4803312b6 0x332c00384ad1221 0x1c042ab44598afa)) (q (w 0x11641bf859f0907 0xc242fb85f10bce 0x14060ed8b8688b3 0x155601988031e25) (w 0x241c4ca805f1dbd 0x14042aa88a51102 0x10f4738845308b2 0xf0429b853b0a42))))) (q (q (q (q (w 0x7ec4c8802704ee 0x348468086690ce6 0xcc3668ceb1842 0x328c6a483210612) (w 0xbf421785f70c72 0x6ac703443d8866 0x1a7c47241ab8c12 0x114e29085ef0be6)) (q (w 0x1884003830b0905 0x2394679837f095e 0x17dc3668b870bea 0x116600183090c72) (w 0x18ea241c7331371 0x2f9c3bc813516c2 0x120e2418f0901c2 0x256c4608f9512b9))) (q (q (w 0x76c0f5848310f2 0x6b4019835d06fe 0xe5c399844e8907 0x113e38083fd0d12) (w 0xc2c2378e1516b5 0x113c67b835b09d6 0xbf46a484590906 0xb846ff84930a76)) (q (w 0x19c42098003000a 0x19cc13b80cb08a6 0x14dc65183090356 0x1b342fb85210c72) (w 0x1c042a68cf6889f 0x2b6c1a7817c88a7 0x17c422984eb0b3e 0xb8400280cb089e)))) (q (q (q (w 0x19c413b8dff0826 0x148424981ab0ce6 0x328c18486cd0a6e 0xf0417e85f70c72) (w 0x35241908433087a 0xa417e842f0bee 0xa60148325032e 0x34a2065c85d1329)) (q (w 0x2d6409a4197846e 0xc9c19088788357 0x26a4253899685fb 0xf0657c89bd15be) (w 0x25844ad84a712b1 0x10f60e28be28867 0x11662ba844f81b6 0x38bc5998e8f1bf9))) (q (q (w 0xe6e1cd86988907 0x13ae45184a71155 0xca280c4a713c1 0x58c0be454d8292) (w 0x155e29289988aab 0x12dc08581b91205 0x2334319805f0836 0xf1c4cc8c751602)) (q (w 0x2214709830b0f8e 0x1a1c35e83270e4e 0x10bc39989d71a92 0x22122acc63f02ea) (w 0x14941938999094e 0x15644dd851b1356 0x272c4a2832112be 0x1ccc21745598052)))))) (q (q (q (q (q (w 0x1564192890a8b5f 0xc6c0194559928a 0x15664a285590bb7 0x26a2219c43310f1) (w 0x129c44140cb8196 0x1a2f9c9bd132e 0x2ba230cc58d0afa 0x80c40386219046)) (q (w 0xcf425381c88c77 0x18f6019824710ee 0x19964d384a71125 0x116234cc91913c6) (w 0x24e4429889b00b6 0x7860f081df03b6 0xcdc196863d11f9 0xcc0ba83c08c7b))) (q (q (w 0x1a8621988fe8d3f 0x1a6235bc4a7118d 0x3a5445d873313ea 0x3844848e010ef2) (w 0x2bcc3e346b986d2 0x1af439388711c8a 0x1a1c3b48471094e 0xa434c86ad1a92)) (q (w 0x1ccc31f831b0066 0x1a840ea86b90be6 0xc9c01480cb0d3e 0x156418d80330a5a) (w 0x156429b83250642 0x17ce35b88ba88e3 0x1484238469f919e 0x148456f44718ab2)))) (q (q (q (w 0x1ade39981d48d5b 0x1c9439385eb0b65 0x18fc6a486870d7a 0xbf435681d51e12) (w 0x1564296832708e2 0x17ae29b855888e3 0x148449c8c190d6d 0x14b44a0812d0c7a)) (q (w 0xda467d46ad928e 0x202c78281d48d6f 0x171c4a18c19117e 0x1ab44a98ab30a42) (w 0x4b472c863d1272 0x250401984a711fa 0x17ac49f85590a5a 0x1ab62388029128e))) (q (q (w 0x1dac082841d0001 0xc1c09881ff1666 0x1e043d387e512ce 0x2aa43d88809100a) (w 0x602f84590c66 0x3a3c3fe866b0985 0x2ccc3b58e2f083a 0x18cc40287e51046)) (q (w 0xde40c34105839a 0x171471d80811852 0x414591855d0bea 0x73442984db1ada) (w 0x254a082c0cf02e6 0x2aa2e2c9f10dce 0x171442982bf0976 0x1e9c3b981ff00f2))))) (q (q (q (q (w 0x203420e8b330fd2 0x252c0b9855d0ae2 0x1d9c02f84590c66 0x8cc14f80a68157) (w 0xafc25f8afd00f2 0x1ccc7be407980be 0x1e426184791616 0x35b40ff8b33083a)) (q (w 0x12dc3d387730fca 0x2c8c47c8809100a 0x1e6c3fe87670156 0x43c7b98e8f0e96) (w 0x363c45f81e1020a 0x116444d86330c26 0x406f80d300be 0x1e60b9894b128e))) (q (q (w 0x2c8c5998e2f1d25 0x1de43be8a550fca 0x406980df00f2 0x250c60c863303aa) (w 0xcc4290893911fa 0x24fc59d86ad065a 0x251c4a581730bd6 0x14b423889410052)) (q (w 0x21da000c5590c7e 0x156423880010a76 0x21dc253854c8003 0x1e64a389430a52) (w 0x4b44028621155d 0x1e4283853f09de 0x177c4a0856907f2 0x110c01489470002)))) (q (q (q (w 0x106c54e8268814f 0x2fdc0dd8b810216 0x14d443b833d00be 0x18fc4a986871e1e) (w 0xb9c1238029128e 0x29c00087310002 0x2ac28d89428157 0x1c401940a7814e)) (q (w 0x2bdc57d8001014e 0x1cfc00040718002 0x1c603881c91272 0x172462240a79256) (w 0x251c31e8d750157 0x250429480290002 0x37e05389430a36 0x38ec082c2590de9))) (q (q (w 0x1a1c2e7850d0c46 0x250403c88fd188a 0x24fc05389430a36 0x4038895101f6) (w 0x1c606f80290c7e 0x333203cc1050c45 0x250431e893900e2 0x29c4a1851b0a52)) (q (w 0x1c60008029128e 0x1cfc51940a7864a 0x3ee39f86a081bf 0x245c13884a7136d) (w 0x1ce434c410593c2 0x1a84000810f8496 0xc9c19080a70a36 0x18fc038831b0066))))))))) (q (q (q (q (q (q (q (q (w 0x165c69a41d58052 0x92c3e041e18b06 0x1a84000810503aa 0xc9c19080a70a36) (w 0x18fc038831b0066 0x43c4d241058052 0x146c3508105132a 0xc6c01980010052)) (q (w 0xc8419380a70c7e 0x69c4d2410580e2 0x272439c87fe821f 0x40d3c1750496) (w 0x2dbc0eac0710c7e 0x40388321020a 0x106c5c088d883ff 0x1a1c787839b078e))) (q (q (w 0x271c02f81ff13fe 0x43c0ea891704e2 0x29c31f8001020a 0x69c3fc410580e2) (w 0x408285310a4a 0x1ffa082c0710c7e 0x69e08280010e7e 0x69c28d852501f5)) (q (w 0xc9c05380010052 0xc6c01981050642 0x1cfc17e402980e2 0x69e1e38f0e81f7) (w 0x41403880fb0001 0x4398810481f7 0x25b40d388c083ab 0x1cfc03880010c7e)))) (q (q (q (w 0x1c4190800103aa 0x1cfc08241a7820a 0x17644ac41d58002 0x3c3c1cd8e130836) (w 0x7544b688ff0d0e 0xc8405380010c7e 0x69c07d802900e2 0x600081050e62)) (q (w 0x2014c3310065 0x29e4e480718dde 0x25e448d8f7d072d 0x104c69040fb87e6) (w 0x14a405341058006 0x69e12385fb0d32 0x75605385291125 0x2e145f181ad02f9))) (q (q (w 0x275c27282770ad2 0x14843458f7d0ce6 0x36841f984930922 0x7ec45b8c210c12) (w 0x281c5a087e706ba 0x13b40ea80e100be 0x17dc36689a7014e 0x69c4f183970c72)) (q (w 0x3841e88f8c83ff 0x30841f984f71f9a 0xb9c05380010602 0x2e5c013817c8467) (w 0x236c45b8d2102a2 0x6b40e383f301f6 0x4d427b810912da 0x38402f8ded0e7e))))) (q (q (q (q (w 0x15a4119899103aa 0x29c290868b13ae 0x412382e7134e 0x278c1cb85f70d9a) (w 0x1ef454c877f034e 0x13b404f41a783fe 0x754294869883ab 0x29c12381a713fe)) (q (w 0xfcc6758978834f 0x2b3464983d483ab 0x16c084886b11b6 0x3a920ffcbe319fa) (w 0x15747278e79046e 0xd9c45b8a8903fe 0xf520ffc0e106ba 0x82446d849d159a))) (q (q (w 0x42423d88b705aa 0x198c67a8d0710d6 0x1de454c83071a0a 0x7fc5038e010f7a) (w 0x1b2c04489e312f2 0x38439f81d113fe 0x13b44fb830102e6 0xcdc4b68647014e)) (q (w 0x44d381a71232 0x2fe0d38919017e 0x29c05f852113ad 0x69e29080a6817f) (w 0x2fc0ffc3330065 0xde43018f9c8467 0x5241cb84ed0d16 0x29c28382331126)))) (q (q (q (w 0x69c4eb80bf0066 0x92e05f80330ebe 0x92c48c80bf0051 0x3ec59b82768497) (w 0x308414782f70d16 0x17c5f283f303aa 0x17dc1cb83311232 0x2fc01986cf014e)) (q (w 0x275c12588b7134e 0x3ee1198893034e 0x3ec0a483311231 0x69c4eb82331126) (w 0x29c28380bf0066 0x722053c0a70a4a 0x146c4e440bf8886 0x29e05389b900e2))) (q (q (w 0x29a07dc73f10f1 0x1ce405341a78e66 0x8ce39880a683ab 0x92e038833b1105) (w 0x1c64286819715a1 0x1b2c32386f715a6 0x92c39f8aec832f 0xa7e2e98c4484e3)) (q (w 0x17241aa83511501 0x148468a42f78d96 0x1e46bc42fd8496 0x3114646850d0b92) (w 0x221417e80a70d0e 0x191c13888910a42 0x1bc452f833b0496 0x17bc472424b848e)))))) (q (q (q (q (q (w 0x17dc00083010092 0x148442d40498c72 0x2138c8850002 0xc6e05382fd8dd2) (w 0x9c429480711375 0x2cba138c2710a76 0xcce180817306de 0xcee000852915fd)) (q (w 0xd465de8cd90fc1 0x8ca19dc3390675 0x1cc413843979896 0xe6e19d81751122) (w 0xe6c0538dc71e1d 0x18fc19d887904e2 0xf9416686108737 0xeec0ec81a917b2))) (q (q (w 0x8cc44842cd972e 0x92c2fb846b1a92 0x3a9220ec2710676 0xb047278e79015a) (w 0x2b631f86cb0712 0xf7c1d78dd50d55 0x29c638868719ae 0x398c05688910e62)) (q (w 0x10744438c27019e 0x92c196803310e6 0x18fc43c851b1102 0x9c419d839b1106) (w 0x1bd42e48598815b 0x177c3438cd7188a 0x2244119863f0a36 0x21e41cd888304e2)))) (q (q (q (w 0x1ac2160c0ad0676 0x1a2442582d70996 0x398c3f08dbf177a 0x18cc61383f919b2) (w 0xb04365847f110e 0x146c44080ad0aba 0x220c31f832d0066 0x21cc13884430736)) (q (w 0x72419d88790496 0x9c2056c33b10f2 0x2782160c0ad0e7e 0xb042948ee3013a) (w 0xb742298d78813b 0x2b2474182771e06 0x1bdc34a833d1b36 0x17dc31c8cef1886))) (q (q (w 0xc0404e88871122 0xf44138824b0002 0x2b40ea82c1015a 0x1ce4138409d84e2) (w 0x14d448e433b815a 0x2c8a1cdc2c10a52 0xd7451f83df8aba 0x20943ae8a9910b2)) (q (w 0x18cc3658d8b104e 0xcec053809d0406 0xb0429a87f915f2 0xe6c4cb8d990496) (w 0x7521cdc1ff0a52 0x9c456f80ad191a 0x1076160839b1122 0x92c439863311a5))))) (q (q (q (q (w 0x21fc04e888107f2 0x17246bc44538736 0xcec0538f03188a 0x224456f8271083a) (w 0x2b4a19dc39b0582 0x1c4c25b80a71f86 0x15ac35586b10e72 0x21b47ac868b0592)) (q (w 0x212c19d838f1592 0x114c3f08813177a 0x21cc31986cb015a 0x22041fc82710496) (w 0x18fc019887f013a 0x276160839b1122 0xb2438a848909b9 0x1aa435587d90d7a))) (q (q (w 0x177c3458bab19ce 0x75219dc63f0d96 0x19a419d8ac910f6 0x2b7c0568033013a) (w 0xb041cd889104e2 0x9c6173833c813b 0x2b41e88301013a 0x276125839b0002)) (q (w 0x224404e81751b2d 0x14c404ec39b0582 0xb0429287f8815b 0x2b7a125c0ad013a) (w 0x2b4125853d0a4a 0x444057409d813a 0x2be00383ee815b 0x26ea125c5d50e49)))) (q (q (q (w 0x36c50042c1947a 0xe6e3e289bc8677 0x29a20eccbf153d 0x41ce83a518e2) (w 0x257c290895c88a7 0x4240dc8a9e88b3 0x31d4466805f044e 0x14342e9890b1332)) (q (w 0x27400085210a4a 0xe6c4cb44718c7e 0x11c44dd89090a6e 0x352435e8471976e) (w 0x114c39980a7151e 0xcc404e807108b2 0x1bdc238447b8066 0x114c04e80a7151e))) (q (q (w 0x10bc0ba81470dd2 0xcc000833108f6 0x11c63498a9688a7 0x14b423dc51b1715) (w 0xcc196800108a6 0x114e39f8916865b 0x17242e787eb08ea 0xcc47f86ef0582)) (q (w 0x22f404e80290bbe 0x311438f8a8f0002 0x1c7c5478ccf065a 0x404e832d0066) (w 0xcc0a383b08583 0x22f416080a7065a 0x2be00580ae828f 0x1ce40a342498492))))))) (q (q (q (q (q (q (w 0x51e19682c1014e 0x28f44ae8c4b03a9 0xcb4019809d00e2 0x29a0eac8bd0886) (w 0xb7459b42c1951e 0x52439c82c08763 0xcc04e81d50a0e 0xec413b4475865a)) (q (w 0x1a24345891b1816 0x2f941f98c21042e 0x33bc23a889d12b6 0x1b3c02f81490bee) (w 0x27445e81470066 0x75428d8507065a 0x33045ff88ba8763 0x1cfc39c8917014e))) (q (q (w 0x225c483856b01b6 0x75428d83b111fe 0x51c5b580330002 0xa4196809d117a) (w 0x14c428d810e828f 0x26dc0ba814883ab 0x29c54781d5120e 0x28cc014873f0e72)) (q (w 0xcb4019809d0de2 0x33b20eac1470392 0xcc04e8a3d0292 0x3a320a4c147065a) (w 0x33bc34b889f0d16 0x18fc19881490bee 0x7541968033002a 0x1fe429289a48293)))) (q (q (q (w 0x13b40a4873f0663 0x52619681d5028e 0x5244ac852515fd 0x51e0a380010392) (w 0x526298851b132d 0x5244ca85251351 0xcc429889a483ab 0x172403c8f6a865b)) (q (w 0x18fc2928c8d0a1a 0x11543e443318d0e 0x1bdc51f8d7f094a 0x56c50d88ca8763) (w 0xec42ae854b17fe 0x43c4ae8dbb03a2 0x3c3c622833d0662 0xc040e4863f0d0e))) (q (q (w 0x52436587030002 0xb9c0ba81d501c2 0x29c0a3809d025a 0x43c29b89ba8293) (w 0x155a087c1750e06 0x5260a4810f0a42 0x5240e4873912b1 0xcc629085251332)) (q (w 0x1ce41d8c1c912b9 0x5d40a48331021e 0x2d547df88a6821f 0x26a40708aa88293) (w 0x26f408789bb0a5a 0x295404e814702ea 0x17c0a489ba8663 0x24241e085870b2a))))) (q (q (q (q (w 0x110c36583371f32 0xb9c0ba89bd021e 0x29c04e812d028e 0x286c653414985fa) (w 0x3c3a23ac57f0b22 0x242432384751afe 0x1ef43bf813500be 0xd9c05682ed0742)) (q (w 0x45aa88a71092 0x29c37b810f0d96 0x14b44dd81d105fa 0xb9c0ba814912ba) (w 0xe8604e812d028e 0x31d419e84a90079 0x2e0c15182a70c7e 0x23a456989570d2a))) (q (q (w 0x418083a10b2a 0xb9c08784430d96 0x1bdc04e812d028e 0xf60a482fd014e) (w 0x1f5c46580ad1e21 0x36bc19887650ef2 0x26a429f80e10bbe 0x29c0a4895d007a)) (q (w 0x110c365800105fa 0x4b40a38175021e 0x19ec3c1403d813a 0xc6c3658a1915a6) (w 0xf408784430a7e 0x11fc04e812d02ea 0xf408784430d96 0x14b45b189ba815b)))) (q (q (q (w 0xf60ba803d015a 0x110c3658089013d 0x22601e851b021e 0x22a204fc4a71215) (w 0xd9c78187191cca 0x29a437b86cb06ba 0x129c485833712be 0x224290810f1396)) (q (w 0xf417e80a708e2 0x2b60a3809d01c2 0x174c45d81971129 0x341c67a855d15a6) (w 0x1ef46828a990212 0x1b2c7008a070ef2 0x38417e80a7007a 0x40a384a7015a))) (q (q (w 0x52608783f9013a 0x22542c18dc51a91 0xf417e80a708e2 0x157467e8109053e) (w 0xd741b38f030e32 0x1b2c00081d10292 0xf417e80a70dee 0x2b40a3809d01c2)) (q (w 0x31120a4c10f07f2 0xf428d85211db2 0x1b2c38c80ad1e06 0xa7e17e80a70dee) (w 0x1c6414f871d0cb5 0x29c23886f70d96 0xa7e0a4803d05fa 0x33d444e855d032d)))))) (q (q (q (q (q (w 0x23fc3de8a991a0e 0xa7c1ae8e81140e 0x43c25383f90292 0x38417e80a7007a) (w 0x5260568147013a 0x233c50381090a8d 0x1c644b085d306ba 0x38437b8f9915a6)) (q (w 0x243416a8970832f 0xc1c09a886300be 0x25843de81d10efe 0xd747408713140e) (w 0x2ac438429f81c2 0x5240cb829f1e06 0x2740008147015a 0x11c4044810f0d96))) (q (q (w 0x2ae01e82fd014e 0x212408485ab1889 0x3e04483833712b6 0x7844b788a5038e) (w 0x43c04e800105ce 0x26ac17e80a708e2 0x22405589ad0a42 0x2260a3803d0a36)) (q (w 0x286456985c90901 0x29c23880ab0112 0x1b2c01e851b05fa 0x2265cc8476807b) (w 0x27e4e5809f1331 0x1bbc4dd873f0761 0xcb429285370002 0x222055c443007a)))) (q (q (q (w 0xb02056c0dd00aa 0x7244ac410f8e62 0x1cfc03a805b0293 0x443a287630e1a) (w 0x4bc5538103021a 0x1dfc3c48843026a 0xdc42b787bd0eba 0x418081730fce)) (q (w 0x71c0a380d90156 0x3aec0534197813a 0x30842d185a1051e 0x179446c85f719d6) (w 0xfcc1fa891717d2 0x15c222810913c2 0x4bc67a84f700be 0x1dfc54c8819026a))) (q (q (w 0x274000830102e6 0xf44f980ab134a 0x27402f8b68853f 0xa8e01e80ab134a) (w 0x2f941f98c2117b5 0x2d044b581fb0546 0x15ac14f87bd1a3e 0xf40e38197136e)) (q (w 0x51c04e80d90156 0x26ac29089a8853f 0xf414f842f12ca 0x146c4dd429f828e) (w 0x271a151c29f0a5a 0x146c151803d032e 0x30e43924197853e 0x20243c0812f0212))))) (q (q (q (q (w 0x26944f080e11552 0x27400081470156 0x339c35e80a7007a 0x74425389170c8e) (w 0x2ac4d289e10e72 0x1a1c04e8147007a 0xf44b58739014e 0x27842538917066e)) (q (w 0xf44db80ab134a 0xa7e28d8147013a 0x46a486e9014d 0xa7e14f82a38bee) (w 0xb0639f85f71e51 0x173c2e480791b89 0x29c3438c450a1a 0x191c39f87311e52))) (q (q (w 0x13b439f82c10d42 0x2ac0a3809d025a 0xa7c39f8cd1053e 0x22602f808880f3) (w 0x22413480d10665 0x1de443e81090376 0x1de452a8da28113 0xbf60708ded0583)) (q (w 0xa7a18dc69f1191 0x10ec16642338466 0x1afc3958d0f0a2a 0x284c1dd85d303b2) (w 0x291417e88cf01fe 0x266c04e8001028e 0xcdc48642cd8156 0xa7c4d688ab059a)))) (q (q (q (w 0x31c2166c2330a36 0x6ec67e42fd8776 0xcdc17e85f30212 0x51c070856907f2) (w 0x274055829f0002 0x241a17ec2cd0466 0x72428d82fd066e 0x2b4044850a85fb)) (q (w 0x36ca044c1090376 0x26c4044831b0b56 0xbf412381c9094e 0x51c119871f059a) (w 0x2ac28d829f0002 0x66430440ad813a 0x1b34055814705ce 0xa7a0ccc6390bee))) (q (q (w 0x65c03c80ad021e 0x2ac290809e80f3 0xa8c19b8147013a 0x2b628d89aa813f) (w 0x27e04f810f8a42 0x29a119c779060d 0x2d4c04e429f9796 0xda44e580ab1332)) (q (w 0x2b401e842f028e 0x3b8c04f852112be 0x27c01e842f053e 0x242203cc0790a42) (w 0x274296839b066e 0x27e0558079132e 0x6646d386710209 0x17dc31c83370092)))))))) (q (q (q (q (q (q (w 0xc040f6852d013e 0x2ac0a382e70002 0x1260cb8079114e 0xf44e38c4b034d) (w 0x1e4024895d0156 0x136c62081a6813f 0xe6c484864705aa 0x1dfc183885f013e)) (q (w 0x26a40708a070f7a 0xda40558997013a 0x271c0a3804912ba 0x126296803d00f2) (w 0x26ec01e8397138d 0x27e03c80ab0092 0xcdc46580891211 0x257431f8f0f0776))) (q (q (w 0x4398873f014e 0x270401e89c7028e 0x265c04e80491376 0x1e404f89bd0156) (w 0x1bb44d7400180e2 0x1267928942807b 0x2132038c00116f1 0x2c6408a4079838a)) (q (w 0x451c409d802a 0x29e05e8c58813f 0x3d4400086ed121d 0x2b61c080328157) (w 0x245204fc09f1211 0x1972082c0ab0dc6 0x10d456186af0ce6 0xb5c6b341478942)))) (q (q (q (w 0xac4058419783d2 0x69e36f890e8333 0x245439d89171b3e 0xa7e47e83b50156) (w 0xa7a151c5d51f41 0x36c2082c919020a 0x313c0d3429f8d6a 0x16fc37188fd076a)) (q (w 0x2ac48a86e11212 0x416082890b1232 0x3cd405c8c5900d9 0x190469740b984ea) (w 0x3c60788032859b 0x8ce0708e010465 0x245204fc521013d 0x69a17ec09f0dba))) (q (q (w 0xbf448c8bed0d0e 0x23fa0d3c09f122a 0x1cf43978105820a 0x5d40d3890885fb) (w 0x27c48a82fd122e 0x1d0439a8104813f 0x1c9a082c09f1216 0x33d20d3c68f1ac2)) (q (w 0x192c17ec90d151a 0x15742928905094a 0x69c564803301c6 0x5d448486f70912) (w 0x225c60389071e06 0x246433a8a190b2e 0x242c05588ff0e72 0xc6e0828915013e))))) (q (q (q (q (w 0x5ac68581451845 0x1d743c58823040e 0x72c67a8809100a 0xc678420781c6) (w 0x1b1428787590626 0x34041048fcd0c16 0x123c78180010c96 0xcc654086751432)) (q (w 0xcc44868629040d 0x179426084b910a2 0x2a045fa85a11176 0x2b2401989130636) (w 0x122444b81cb034e 0x28641ae855d0b2e 0x301c33a8f03120e 0x4487890108f2))) (q (q (w 0x1ce448c86f70e06 0x2ac47f8525120a 0x41448a809f1216 0x2412103c1751212) (w 0x241c071855d05fa 0x160c44b85250a36 0x1ce448c85c915a6 0x27c48580ab11fe)) (q (w 0x245436581751212 0xc05c42fd820a 0xc3420981f50a2a 0x182c29484dd183e) (w 0xbf432586b31f9a 0x2b2413b80330516 0x139438983490f52 0xabc00085250a36)))) (q (q (q (w 0x2b4c2c18abf1502 0x32343f586cb0b92 0x1ce448c81751212 0x41448a80ab11fe) (w 0x9da05cc09f1216 0x180c60b85f905ee 0x2afc28d82af0172 0x43f585c91502)) (q (w 0x1ce448c8c8d0d96 0x242c05588ff0a4a 0x24240828915013e 0x23fc229820702ea) (w 0x242c08289150156 0x174c669409f813e 0x2e616f80328157 0x247a082c6b517a9))) (q (q (w 0xf1c78a42078dae 0xbde1c5803285bf 0xb9210ac2150065 0xbfc01942e585ce) (w 0xbfe50e803285fb 0xca076c0ed0065 0x3ac01940e781ce 0x3ce079803281d7)) (q (w 0xca18dc6d50065 0x1b6401943318db6 0xcbe19780328667 0xca18bc3170065) (w 0xb6c01943198632 0xcf6173839285b7 0xca16ec2dd0065 0x844019434986f6)))))) (q (q (q (q (w 0x85e10b80328423 0xd1210dc21b0065 0xb9c19f434585ce 0x876173821c867f) (w 0xdfa111c2e70445 0xbec019437b85ce 0xdfe1c7803285f7 0xca1c0c38d0065)) (q (w 0x2984019438b945a 0xde61bc8032871b 0xe621c7cac90065 0x2fc4019439385ce) (w 0x3360668032872f 0xca1cccde50065 0x330401943a1991e 0x10ee60d80328763))) (q (q (w 0xca222ca490065 0x30c40194453989a 0x11e6414803288eb 0xca240caa10065) (w 0xb9c1ca449194fa 0x124e1738b14872b 0xca25dcd3f0065 0x304c019447d88fa)) (q (w 0x130e4758032897f 0x377226ec2e71add 0x1854019453585ce 0x14f61738e5e8a77) (w 0xca2a3ce550065 0xb9c7314557948e 0x161e74280328ab3 0xca2cccbeb0065)))) (q (q (q (w 0x2f7401945a3977e 0xf261e480328b57 0xca203c4070065 0x5a401945c5985a) (w 0x10ae215803282d3 0x3502281c5030065 0x397401945d585ce 0x17ae59f80328bb3)) (q (w 0x8922f9c2e71a41 0xb9c5c3422585ce 0x18564aa80328c23 0x34ca184c3090065) (w 0xb9c61d462185ce 0x13a627480328c73 0x3d230dc61b0065 0x2c3c01940f585ce))) (q (q (w 0x114622880328c7f 0x322323cedd0065 0x16a401940c985ce 0xce34b803285cf) (w 0x26ba2d4c49f1389 0xbf2331c9b50002 0x35ec05b828d0172 0x25c6c483dd145e)) (w 0x66b99ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(10,16979255381),(11,64681257979041852273532953),(12,515044718053547161499015979150),(16,139103321989303),(20,16711491636),(24,6653437518339196800118881595760708),(25,127008962355252),(30,126458064961591),(31,9372085506265330950216),(36,126458199982134),(39,8701401335782853755795872046882841),(48,178283314408939000453610389508),(49,5030552625516973389041000359534712),(53,315820256148460409418912161107197832716433),(55,900812294652559497),(56,139654687866935),(58,1207024624592855044),(59,99139185689483229163495449),(60,702640711069343769),(65,68009641239055924328562821),(68,20771337619650504671431755893536186393),(69,66800826099900788803485832),(71,15089819494550180372486),(78,1531271707766267924),(79,1376296),(83,7674683292164526555269),(85,140202162356383),(86,106115556941876),(87,981900731069595794),(92,12013690932),(94,12483698833),(95,16711753921),(98,896314743211597958),(100,4706086068968265568331063597539381),(101,75264044950195159594098772),(102,968361341596360756),(107,8052809885368284702762095335383058),(111,7084112740235097047112),(115,86321663205428),(116,8449599694788474675347),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,702645114753835061),(124,1148544912331448513),(125,864774699728248856),(126,229253879308365),(128,14647012049144898576388),(130,1130533264211607716),(135,136903626850388),(138,138546787311701),(139,824242854582845526),(155,4523492377869821477881241731743884),(161,2150128559605231334346751075393563),(163,41210895622624905686661880343103381672),(164,136902620020800),(165,140204176163038),(170,75566055071188231870718099),(173,9335034403677772824780),(177,995397782834733202),(179,93391733318650081631698956),(180,1148557008704036916),(183,864791192537112630),(184,549708248595942827329437540497),(185,1491011),(186,2072663),(187,2150158270771006118239077379776518),(188,819735405523927127),(189,1035950524204638342),(194,2799066147986894791331911815439690567355891852),(200,140203706032305),(203,7674768878700193783944),(204,591788537418144567137638875270),(205,11363577191111498047513),(211,1148555359772344495),(213,3136252754899148898312),(218,1062976521022120100),(223,711654512695975969),(224,7674624745370176069774),(228,16711688264),(234,136894969708616),(235,9408956492909435781240),(240,9335047913376740253780),(251,1144041864137384101),(252,548888),(255,16711360564),(258,32644834507252272698957829),(259,8523427206229543993549),(260,1139538262832316561),(261,106115691372716),(264,125905424130100),(265,8449626716386238996613),(266,95118829854772),(267,125905692565556),(269,125905155432500),(270,774711505958502453),(271,1148544912532709545),(273,1026913085091250229),(274,5756068781163868618805),(276,2150098843603716459575852614696964),(278,30528513220547232219209748),(280,2150190453584585897409895756611588),(281,25692367184212596241932305),(292,604183051523804589621272600754),(293,1148555359906554015),(295,10921224683490514436137),(298,257506036793989633953746829320),(308,250085952787394322802864758806),(311,140201625485471),(312,864791195288797237),(313,250091696365773224897927086088),(314,126457260597391),(315,12483674284),(317,1878058225996537901),(318,8781690634858913194150),(319,881501563393400291938766487556),(320,139644487000129),(324,626471412470835603105121566865),(332,732891939054826197901163962393),(333,257506036793998641153001570312),(335,1130524467044843668),(336,77078282337941882249027756),(337,77076658808251026444042385),(338,1139527816666407069),(344,131402243891334),(350,14610298719827592028177),(352,1265580221278101524),(358,1148544913673625776),(364,76776124728560763381817470),(365,12282388532),(366,12550823988),(367,140202430881951),(369,959367336615452819),(370,837769598262722613),(371,138546787024920),(372,227799103071321209012989624332),(375,5172618633796568188539819372503212),(376,11363757328497979400217),(378,267426484283608800525944266793),(379,103915459944500),(380,1148557007093473463),(381,12684927028),(382,9002857882567748780084),(383,56825417196149820548546612),(385,19647073881740212246355976),(386,584371778990724007074964283556),(387,10330505479785952739345),(388,127008962437172),(394,12953509940),(395,12282306612),(396,12282175540),(397,16980549684),(404,12953395252),(405,12953264180),(406,138555176222792),(407,11342651444),(408,16443416628),(409,16443547700),(413,30528513220560426962755609),(414,7084401006900166230069),(415,1116998272919207989),(416,1116992774421545013),(418,1116998271979683893),(419,1148544913941995703),(420,139100906020916),(421,126458870571104),(424,2109620691987555080316468865605649),(425,139102986444973),(426,9335151503865624060082),(427,1148541614736023735),(428,8449599695888791928980),(438,11363433064927097757716),(441,106115557081140),(443,163283651436564),(444,103915527053364),(445,1135012671898484789),(446,139103255052384),(447,139100905775156),(448,139100905906228),(449,139101174472756),(451,77078024029469556937703596),(453,134698496884788),(454,1139548159443443764),(455,139100905914420),(457,1135011021691519029),(458,1135012671898640437),(459,1116998818513469492),(460,1148557008100057140),(461,68916667879307815548166169),(463,62871706577752443885592718),(464,140204712501300),(465,11437274089914821238809),(468,89464311009554755215458329),(469,12544348973407935045657),(471,140200686117036),(472,1148557007630098484),(475,1139548158973976733),(480,5132014195067140420346216924758069),(484,631425893043243255935704416308),(486,1144019871287582878),(489,77077101530108795473338518),(490,1144034165945630846),(493,819735405523927167),(495,1531345376119529545),(497,37782510914142568894898198),(499,139104663568484),(500,2109551357672841624852033526038545),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(510,1031444175261311109),(513,6383325638612743233671),(515,8560320698774203703348),(520,1116962534630105175),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(524,1148545462288375953),(526,36890438121090861197796418195944579080),(531,67103315912816914783772817),(532,139102583791737),(533,9408979014205906165812),(534,69218862422775455957721223),(535,138555176222816),(536,99135754491495030840303621),(537,564564738362135384879714967593),(539,8191322758109539254407),(540,9408879933364500881543),(541,5030641754480161604681891822338100),(542,227806659411226725396275953672),(543,1035941177416278150),(544,1035945575865442438),(546,1148557007965921332),(547,1071986468787331217),(551,27808430103909512377475080),(552,71939794170730649035915316),(553,9335043399328933773364),(555,7084369465202650300469),(556,1121501866774675520),(559,76473782561670215486791873),(560,1148544913673625793),(561,1148541614803247264),(563,112709740839044),(565,1139547610292125864),(566,113809252466820),(568,1148557008704299215),(569,120406322233476),(570,1139542110049198132),(571,1387164214124421140),(572,40546078726348824873525280700976234548),(573,1121519466812538935),(574,1139536614906896436),(575,76473561142190688398115016),(576,1139548159778988084),(577,245448422574926069058695310666755232196014489836134421),(578,7932955736241568268441),(584,1139548159443738676),(585,70126147096801535897665589),(591,14362288214),(594,127557309030589),(595,3726625148993387438105),(600,7637807818416556556438),(605,9408636702147627589684),(607,139102919041076),(609,139102516387892),(619,3394583733124747919368),(622,887303695867617333),(628,76473007717344430653481012),(629,564561109960881122918252380185),(634,1391662868097171476),(636,9224385467181551575197),(639,77076142290419659933319322),(640,623990693146725068796143673369),(641,4787215711312250152694669764755508),(645,10330505466592283009046),(666,864795044049289269),(669,9335065901383682261044),(670,8264825944947502260245),(675,77078356052838589326934068),(676,864796144030818462),(678,8412152194057900466201),(681,76472675617392213225611412),(682,4482878044082744748514611005898892),(683,9408979010358151995444),(684,702645110458195989),(699,9334903781686459678748),(700,117660697174102),(707,5608481308422950846488),(716,9408623198495705374772),(721,9408979024649319809076),(723,66800826302577616448790670),(724,16644751446),(725,76472970819325192528101428),(727,1135044003818635329),(728,8560329705974398378119),(729,9408911461860494532791),(733,1148541614467506348),(738,9408979012006949871668),(746,7084410015748688412725),(747,6715317457704702353462),(748,139102986395700),(749,16711606324),(750,3394583744670089814024),(752,136351656697976),(756,99135754491495030840434713),(757,139102986289204),(758,25692072022792769380810781),(761,75264081897717704300724277),(764,15436906723),(769,9335174023512558469308),(770,139649050722388),(773,1062977070777794724),(776,5111711971772292256281481385705525),(778,9408979012556504358964),(780,1013431426018943109),(781,9335083923479846879284),(784,9297843628468399939605),(791,99136381775375726545518600),(796,567043036587551853609265463349),(797,309515538334565630801816657949),(798,75262753533961819856216118),(799,9335083949869669654580),(802,1607818055877165076),(803,76472859846120726573711412),(804,2213847996669773422614),(808,140204511338671),(809,67103315957858958371430554),(813,9335047910077265846336),(815,1144040756035199041),(816,1148538315798208669),(817,116556286443604),(818,628933991856331618599284678697),(819,12544348975607361216585),(821,1495884033154494328116168558572288748428205356529638055988),(822,1639378441399271468),(832,62870636653085369849487502),(833,1135037413527748780),(834,12953534641),(844,628942456108145531304272371765),(845,1144045712428351662),(846,30528513220542283947081736),(851,15385039450175940304921),(859,37781330178395118065860628),(861,9408884439714182652111),(889,2150098845719447346883892655210500),(890,130857454641328),(904,1099008066954502308),(909,139104060407996),(930,1751936540138848260),(931,229254349103124),(932,32038895664264827462058000),(933,1787965337157812228),(934,9187541525778134745284),(935,1823994134176776196),(936,8117504253867792375965),(937,5829873724570430832665),(938,10330415394599735599109),(939,56829324605287432133439569433671221335),(941,136354475016279),(942,3547445),(944,10330469431197724491796),(948,140203236532443),(951,3481873),(952,3514641),(954,1387177410411536413),(957,9408879931166014644392),(959,3514649),(960,3547417),(962,3416349),(963,2793757),(964,3514653),(965,3547421),(966,3383583),(968,126457260007496),(970,7121298993149788815517),(971,402911604467305548626650698080924291088388),(972,262474118076966323544475885574),(976,1148555359033942175),(977,3481897),(979,3547433),(980,12819341489),(981,14942340130748496445506),(982,1783483730447679532),(983,122112871452844249915441172),(985,1117012568382709880),(986,954875284611965093),(987,140204578291884),(988,89464237222577360865640456),(991,1062977069368320165),(992,1144030860094898241),(993,126454038192152),(995,140200551833772),(998,89466598545441380863647761),(1000,9298113844446847803421),(1001,126456722620471),(1002,13134536690777708732457),(1004,1044962121573064870),(1005,7181353014),(1009,968382234062151812),(1010,3481929),(1011,1387177408263856153),(1014,1026900988382969956),(1015,14610298737421724516418),(1016,900800198816596040),(1017,954843394345042004),(1018,864771401797632064),(1019,1148544913472209071),(1020,138552828133500),(1021,1134987379439861884),(1023,1121513960731312182),(1024,113260906135695),(1030,119688268305299409180672066),(1031,9408663734191759081622),(1032,1143994578694602878),(1034,1139540463197888669),(1035,9297978721614351212598),(1036,3514721),(1037,963850593599782998),(1039,3416421),(1040,3121509),(1041,3481957),(1045,136354877866071),(1047,16644882519),(1048,1144039664711049316),(1049,819735405523927094),(1050,1035908187637710950),(1051,684627416702812184),(1052,9224227824150620070042),(1053,1008886589873487968),(1054,1026937276696404117),(1055,657604719426961424),(1056,84628386289094863456772113),(1058,107598382910851808959569961),(1060,3578961113414436593686),(1063,711647910324084761),(1067,1148545462221480112),(1074,1139537164662710374),(1076,138550679928953),(1080,1026940575633997924),(1082,1148536115432775837),(1093,10330559516384881221654),(1094,8449599695888791535749),(1100,1265580220472336404),(1104,1117012568181407864),(1111,139648178266136),(1112,9408965504506736918687),(1116,1139538264174731440),(1118,16711688244),(1121,6936696433976968110220),(1122,711649014467035166),(1130,71939609680768615469858967),(1134,1148524020469325969),(1135,139103590383803),(1136,1391665616876118045),(1137,8301958157414907936913),(1139,139101979811997),(1142,1139548157161881652),(1143,125907840344240),(1144,1139536613296578748),(1145,77077581316609641717039261),(1146,126454307168284),(1147,126458870366263),(1149,139103590424753),(1153,257515709381291294091886379016),(1161,1589817402068475933),(1168,1071984270032773325),(1169,8301823051074750234764),(1170,8191322758108935544991),(1171,1135033558458220641),(1172,144296838723706290205792430200727596605444),(1174,138553901154359),(1175,107606942294677603507314729),(1176,89464347903039054343864345),(1177,76775497453693314379817151),(1178,139650191573095),(1179,9408879935014238273736),(1181,9150634525732254580777),(1182,1148541615004549255),(1190,14647097636781151133702),(1195,1148557007966085293),(1202,68725181423645),(1208,1148547662855143593),(1210,77078356052838589796892830),(1212,9371972920119111884869),(1213,1139538263033618577),(1214,9371972920119112179817),(1215,139654889152577),(1216,140204712927439),(1217,9298185943824139755625),(1219,32644834507255021478117396),(1221,1116972980930379896),(1223,1139540462392541341),(1225,1144050653183541345),(1231,1265562078530674713),(1232,138553901154425),(1241,1148557008301383839),(1249,5172583969358076896419974768468118),(1255,17047404665),(1256,440756830163169145189180882972),(1261,15436791929),(1262,1607840598013321236),(1266,139102583947348),(1267,10330505479785952755729),(1272,1148541614802854033),(1274,1148544913673478303),(1276,140203236565127),(1281,28412966809682178847457288),(1282,154485410668564),(1283,1387155418501259289),(1284,3383639),(1285,3383607),(1286,1337586683192967176),(1287,77078356115904377541337238),(1288,1031444175731146949),(1289,1148555358362935455),(1290,140203706269907),(1291,140202833731774),(1292,1148557009912430812),(1293,140204712779935),(1295,1387177408263987241),(1296,981885336094474395),(1297,126456656355462),(1298,84120693112872),(1299,1040457422299799725),(1300,515044718680813029445344657553),(1301,1067469668241670228),(1303,106115691282591),(1304,1121513968449011796),(1306,65976335400984),(1309,1753209),(1311,1148557009576755388),(1312,9150310206077084893214),(1313,27807507699133690547486740),(1314,37782510914143669815861273),(1317,123705326469192),(1319,140204511649982),(1320,8264843959344669401113),(1321,1144024263025033281),(1322,3416405),(1323,1139538264443338948),(1325,1035941177416278183),(1326,1144052856703139961),(1329,1148557009576886460),(1330,13134568225872583925796),(1331,7822288786995836600404),(1333,68009641365164960433545370),(1334,869299194304897169),(1335,139103590645948),(1336,139104060145843),(1337,139104663568468),(1338,262470492037476332793191841836),(1339,9408979014206577254596),(1340,9408965499556988379308),(1343,17047683159),(1344,140204712902846),(1345,105015844151461),(1346,3416373),(1347,139102986543292),(1348,139101979771037),(1349,7379409246058533036055),(1350,1535774206540029981),(1352,1607840598483181641),(1353,127007486189734),(1354,99135754568056224505602065),(1356,3514709),(1357,1139534415481462938),(1361,139104060407987),(1362,140204176031934),(1363,703187724824897537175839735820),(1364,1531279404348022804),(1365,1121512861085368344),(1366,1062972121566273712),(1368,1121512861085384728),(1369,140203236507817),(1371,7674624745369370738828),(1372,8560320698775009566884),(1374,711652310518341665),(1375,140204713033950),(1376,1030041071399455274237604077588),(1377,8781695134059420057773),(1378,127008962699471),(1379,106115355779217),(1381,126458870366295),(1382,1139531116677685405),(1383,62871706505693199774892168),(1384,139100905914525),(1385,1148557009576771804),(1386,2150158270771006118234128973406212),(1387,229254349103172),(1388,9371603588666186735681),(1389,9224471039422762541239),(1390,89464348029142593159110694),(1391,1139528367697231896),(1392,1589824000480419869),(1393,66498484090639526938181777),(1394,864774699862466584),(1395,9003002017000365522965),(1397,1144037460855496728),(1398,1121514514916573208),(1399,1071984268556165296),(1402,8412616123095850721344),(1403,864791192402665526),(1406,89464347903039054343880729),(1408,130857454665901),(1409,4611924725152235003912),(1410,89464237222577360865640473),(1411,1026918033095172228),(1412,4612068841989846802454),(1414,6715317487940734992405),(1416,1148557008100360405),(1417,8523260544995784310824),(1419,117657945710616),(1421,8191075032088595030158),(1422,2924873),(1423,117658214146076),(1424,1950076232515354632),(1426,1035908187637710969),(1427,7674633752569565028488),(1428,7084207323526202335329),(1429,169880721203220),(1430,3726656680787848798228),(1432,4178646852091206847815849136537744),(1434,67102135271649454511538321),(1435,9003029041897000100018),(1436,7895909108658213396501),(1437,8412616117598292582454),(1438,1135017063770292289),(1441,10921215611965601529864),(1442,126457259958344),(1443,1139538264443338916),(1444,954848891298914397),(1445,1261083214357930004),(1446,1071986469257322701),(1447,154484940767252),(1454,30527332484806378459922440),(1455,71333560125763489279221905),(1458,9335097462319832858797),(1459,1135044003617046582),(1461,864776896871931929),(1462,138550679928919),(1463,1135012667737473121),(1464,140204511314095),(1465,1148552611127369911),(1467,154487558414356),(1469,229261395591253),(1472,3579060201952221798408),(1473,140204713033918),(1476,1008923972664475713),(1478,963857191877664901),(1479,77077544414117043620905126),(1480,9150553435095270719608),(1481,9408965501208202059959),(1483,106115557081245),(1485,1148538315932745878),(1486,71335183677961896652873934),(1487,1139547059529613432),(1488,9335115465172194959549),(1489,138551351042169),(1490,9150242659781672165501),(1491,76473561146694287958220968),(1492,1071983720075149383),(1494,819750800968704151),(1495,105014636109975),(1496,139105000005820),(1498,9408911461310067622054),(1499,140204511650014),(1500,257515709381282286892631638024),(1501,127008962560166),(1505,89464237222577361335427080),(1506,9371603588666186768505),(1507,8301827554674377588872),(1508,869299194304913553),(1509,123158188253309),(1511,864777999537676313),(1512,7342659925882862485639),(1513,1117015861414043768),(1515,93096623194273017586163732),(1516,1148539962448511135),(1517,9298185943824139460677),(1519,102762421323924269040902169),(1520,1265562078530797588),(1521,27808430103891370167140360),(1522,3579051193653321211912),(1526,1148557009174143191),(1527,1067478469435760772),(1530,1148557007630352543),(1531,869299739899117598),(1532,10330559504839942021139),(1534,77078356169944825700270200),(1535,27808430045344575414018068),(1536,65894058146376852752597022),(1537,1148557007630377119),(1539,140204712829133),(1540,57728237199601030846922760),(1541,981897982156210240),(1542,139650191573113),(1543,126458199195703),(1544,62871559003799854209179781),(1546,9150553421901131186296),(1547,1148557009576493229),(1551,1148557008100057247),(1555,3726625148993387438100),(1556,7674633752569565028492),(1557,7637744768021773295756),(1559,138551350992993),(1561,1144031959606542401),(1562,76473561164710336339083428),(1563,71636566447463096423882820),(1564,9298163434072474353694),(1566,1148557007630295199),(1567,84628017435291377369079833),(1568,1148545463832150192),(1571,1148557009576632508),(1572,1117015861279785025),(1575,140203236507838),(1578,1148544913740849353),(1579,9003002018100078477460),(1581,99135754491495030974652441),(1582,10330415388002196004872),(1583,10330505466592283009044),(1584,9408852910117267636248),(1585,9408879931164470018088),(1586,10367822327740365086728),(1587,17047142521),(1589,139654889152609),(1590,1148555359436914878),(1591,9408852908468738433169),(1593,139654621298785),(1594,1148545463832068262),(1595,257506036793989633953746812936),(1598,1144020420103487504),(1600,122608969900183),(1601,981886983952621719),(1602,139654620708919),(1603,7932955736241568268447),(1604,139652204798036),(1605,9150598491986426708088),(1606,140204712845519),(1608,9408979022452847386812),(1610,1148557007496159389),(1611,140204712960220),(1613,1148545463832297638),(1614,7895918115861831000198),(1615,139105000005852),(1616,14905446628855839596585),(1617,1044962122311065775),(1618,126457259556919),(1619,981902380337037398),(1622,140202632290476),(1623,1148548762098712766),(1624,136354877866039),(1625,102768066640163598961909780),(1626,999917329072046230),(1627,9335169515514481582200),(1628,126456051720246),(1630,1135023660840157249),(1631,999917328870719511),(1634,5679688767732671858479633814249497),(1635,1144039656389353537),(1636,123157517115488),(1637,67102393593621030745907342),(1638,1144014367420325942),(1642,1878047778421514265),(1643,140203236270257),(1644,1878056576125411401),(1645,1044961021390258340),(1646,8301967182756440096913),(1647,139102986404013),(1648,4848070368971887026478075889385639),(1649,62870636653085369849487496),(1650,1139534415682314385),(1652,18135842811238431282331656),(1656,1035925232349929606),(1658,12544240884268099248148),(1660,1044961020786090148),(1661,2213847997219260776468),(1662,27808430103891370167156756),(1663,3579051193653321211926),(1664,1121522216464916676),(1665,1121521664493649974),(1667,12544222866020157857817),(1668,8302030241949530955840),(1669,13134568226422340100169),(1670,140202632265903),(1672,27808430045344025523986452),(1673,9408663734191356371094),(1675,1062963875161890992),(1676,127008761307337),(1677,9335183032362355581100),(1678,3394583752918306299924),(1679,1387155418836803613),(1681,1139540462862344349),(1682,3209972179399069605907),(1683,1008921229388414992),(1685,140201625632927),(1686,9335178535360133603501),(1688,45943830283361617287807000),(1691,140204712517791),(1692,1139544860908855470),(1693,140202632405182),(1694,8302034753246813757597),(1697,14362787961),(1698,140204712960188),(1699,136353804124215),(1701,1135044003617234996),(1702,9003056068993060839629),(1704,1148557006959206557),(1707,27808430090378922017587208),(1709,1062977069368484009),(1710,16644751542),(1711,1144037459044016224),(1713,382843355748802580),(1714,9408852905719624155286),(1716,7563957791726800871560),(1717,1013431975707672733),(1720,1148557005885464733),(1721,8080543201829485658269),(1724,981897982155882520),(1726,128108607766600),(1728,1099005318041018569),(1729,9335169517714511872120),(1730,31133418915280303409061913),(1731,1148557008301646014),(1734,1022438075987951764),(1735,10330568530181138620424),(1736,10330469437794794242065),(1737,1148544913942175945),(1738,117106042126360),(1743,140204712976574),(1746,9371648620263943872565),(1749,8449599694789079015572),(1750,1008912430745255990),(1751,1148557008704381135),(1754,8412679160296561352741),(1755,544759510679549850211432243333),(1756,1008926177124515936),(1758,1139536613296603300),(1760,8523220018653901873302),(1762,124809201172684),(1764,1139538264443191472),(1765,626471413061271037147977580700),(1766,139653412798585),(1767,17047535737),(1769,954848886466486293),(1771,140201625657503),(1772,116010960257179),(1773,8707908163811694452869),(1775,9408965508355497320620),(1776,140203236565158),(1780,10330316306611035054088),(1782,84627943648308485461057558),(1783,1531332181376016404),(1784,8375677594009993519254),(1786,1139536614571647133),(1787,1914089222240510020),(1788,1144000075379777564),(1789,69219231389185426411004063),(1791,954875284611965077),(1792,1878047777884643353),(1793,8375646055617254277252),(1794,139653413257342),(1796,8302034749398522790045),(1797,1008859096713429016),(1800,8781663611061588770958),(1803,1135017065783959624),(1804,11363487112520941248532),(1805,8117414157133615939717),(1806,139103724937380),(1807,140203236565190),(1808,8523251546600273862791),(1809,1387177408666705956),(1810,1337624618693206057),(1811,1035923583082487951),(1812,1148557008100139191),(1813,1121501864626929704),(1814,1148555358832697527),(1816,1062977069368598727),(1817,1139536614571671721),(1818,26296350433634148407255060),(1819,1099008066954502340),(1821,981897982156128310),(1822,1013431976714297489),(1823,1135026966690889852),(1824,9224241334949502181530),(1825,1035947774888738918),(1826,1026944424730042468),(1828,125907236135081),(1829,140202632208556),(1831,1139544860908699805),(1832,140202632143007),(1833,864774699728445464),(1835,6715299436706505596949),(1837,59243416400319521383055493),(1843,5608458752490387791896),(1844,1139548709803647145),(1845,1148557009107083447),(1848,105015642783903),(1849,18135842811238431550808072),(1850,100065759518744),(1851,9150233644879191466009),(1852,139103456428220),(1853,9039904516195933970589),(1854,981897982155915292),(1855,71334740861516989099909265),(1859,7084207323526202384505),(1860,71636529581036133147615374),(1861,9371648620262064889941),(1864,1013431976714690720),(1868,869299194305134752),(1869,9150409306713055330424),(1870,9150287705672744869909),(1872,77078356178967968947364023),(1873,9371648634557662142485),(1874,1044962122311000230),(1875,9150598491985956544632),(1876,9150598490336890331256),(1877,136351656640599),(1878,9150598493085333971064),(1879,1013430876330262687),(1880,8744770122915042140320),(1881,41874982203579477561631076364007342216),(1882,9408979022452780179613),(1883,9408956492908697215096),(1884,1139536064413335652),(1887,1013431426018943123),(1888,62870046294216368882516103),(1889,1148545463832027319),(1890,9408956501705730130040),(1891,125907840344228),(1892,1013431976714281105),(1893,1139542110183596189),(1894,569519521387309359252769267859),(1896,1116998269227999352),(1897,140204712665277),(1898,1607906569784827977),(1899,9408956494009484279928),(1900,8265145769249046364316),(1901,99135754595081671299113028),(1903,2398315440155648008200),(1906,136353804714048),(1907,89464348038147043567673352),(1908,9150233644881338966041),(1909,74959267587872811111186552),(1912,1135043454063018049),(1914,30527775260712291088408584),(1915,126454038454296),(1916,1135043453593067585),(1917,1144050653183541313),(1918,1116998821802344535),(1919,1004404982089474194),(1920,1265558228562255897),(1923,1139536612960993444),(1925,10330469431197724475400),(1926,139652339515518),(1930,140202430939295),(1933,1265558229099126809),(1934,26296350424615404213313556),(1936,1265558228897800221),(1938,15436529751),(1941,1044948926493753519),(1942,109963377434696),(1943,9150233644879728287753),(1944,140204712779966),(1945,631418941461494533986939224198),(1947,1130507972356915350),(1948,9335097462318624678057),(1949,1121501870600020032),(1950,9150242659781672165473),(1951,126456722808896),(1952,1139547607807819828),(1953,1062977069368484013),(1954,1878056573507805204),(1956,10330613552982870097937),(1957,76473265998790206305050800),(1958,9408979022449693008029),(1959,1117015861414002753),(1963,4219219100147671792618166002262152),(1964,702645111263600673),(1966,1116998820728602711),(1969,9150296695277598482455),(1973,981897982156275784),(1974,8486511133003174191143),(1976,1121513418626170952),(1978,9335178535358992711837),(1980,131407143190700),(1981,1878104955240751145),(1983,1265567024185417748),(1984,30528070408617470642561044),(1985,1143997874745909272),(1986,84628386424209449347653654),(1987,9372085530456936267902),(1989,1121512868937465940),(1991,5172640913694370318367563439030406),(1992,1121512868400496694),(1993,136347764326487),(1994,26297272793355832021737497),(1995,1139540462392582301),(1997,1044962121103048879),(1999,66498779238544706290983045),(2003,1040457422299799716),(2004,9261305960982004490390),(2005,9335169515514951745656),(2007,1144019866924884055),(2008,126456723087424),(2012,76473561142185738045284509),(2014,2213847997219260760072),(2019,9150485859658302169097),(2021,77078356151936474907369655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31720fec1fd05e5 0x7ec783467b80b6 0x19bc35e874c8d2f 0x26a234fc64b1762) (w 0x1bb43ff46a18b2a 0x1ab600089bf07a2 0x19c435984870c15 0x1b3e0008c0e8d73)) (q (w 0x1bd46e246d58ffe 0x1c600461f8c3e 0xc8473a46d98016 0x1b2236dc0011112) (w 0xdca380c6ff05ba 0x317c4d147139452 0x152c24488a08e3b 0x16e42be8ec88eb3))) (q (q (w 0x17f4410870c8ebf 0x1c360ba8ef88bfb 0x27f23b1c6e513d1 0x17844fe47659de2) (w 0x1dce0ed8d6a8ed7 0x1cec4db8d9f0079 0x32b453385bf1356 0x1724392403d9372)) (q (w 0x37fc17e47838dfa 0x23c4783848f0d82 0xccc1c18a6f1762 0x45600a81148f37) (w 0x2ebc35e85110c49 0x1a1c5598bb70e56 0xc242a645118b7e 0x1f1636e896c8f63)))) (q (q (q (w 0x254a3e4cb1f1165 0x10444fe47d78e6a 0x61a3f5cec30fbf 0x193430345558aaa) (w 0x28fa200c4010ce2 0xfe431d47fd8d96 0x1bb419389428c77 0x1ffe4e28001137e)) (q (w 0x1802401c6ad1389 0x1ea435548079046 0x127c3ff480b9706 0x200e24f88029027) (w 0xa54016482192ba 0x2e72016c2190c1e 0x20962ce8dc50cde 0x2972414c7350c09))) (q (q (w 0x360422048439746 0x1314216484d88ca 0x138c057849307de 0x2542216c64d080a) (w 0x357c4ea48518e76 0x14644ed485398d6 0x216e0ba849e90b3 0x21647d38e1f1051)) (q (w 0x209222ac45509da 0x2ba412c5950afe 0x22a242cc4e309c2 0x33c06c8dab0b02) (w 0x26ea42ec533110a 0x115428c88638dc2 0x38d46d644558a56 0x2332439c95f0652))))) (q (q (q (q (w 0x70c0d7886100d6 0x22141b88873035a 0x87c28c89bb0a66 0x101432682d30652) (w 0x3322035c52b12be 0x217403588a91ae6 0x1ac434782770652 0x214c39e895f05a6)) (q (w 0xdf44ea84550c9a 0x1014724852b0a32 0xb4c42b885280d7 0x2754326873d12be) (w 0x2176295851906fa 0x1cf442b819112bd 0xdf44ea864d0d1a 0x23ba439c52b0a32))) (q (q (w 0x356c4af487b85a6 0x21746dc86710e7a 0x275422a864d00d6 0x1ae295851906fa) (w 0x1004109842d0421 0x1ac36184e11572 0x357a035c64d0dae 0x12ac37789451bbe)) (q (w 0x2bc016845b0952 0x13ec24980c90802 0x1afc36184e309c2 0x115432684050dae) (w 0x14641be89d51376 0x2512016c52b00d6 0x1cbc4eb86ef1c96 0x87400e845b0952)))) (q (q (q (w 0x115432684050ce6 0x26ec1be89d500d6 0x116a057c52b0a32 0x1934202801d1c62) (w 0x3247a1821c8193 0x257c22a864d015e 0xdf44ea806b0e7a 0xd2a057c52b0a32)) (q (w 0x32629586d71b02 0x275a109c52b0695 0x152c2a7872f176e 0x289c10e80271b56) (w 0x2bc0648db90426 0x1ac28c837d13aa 0xd2a016c02d0a56 0xb6295802d1f4e))) (q (q (w 0x116c01d80390625 0x1ae3e387268073 0x1af437e84011b71 0x3260238bd0815f) (w 0x21641f680b90d91 0x36044fc8e1f080e 0x21cc057834b0bee 0xb4295864d0dae)) (q (w 0x14641be89d51abe 0x12bc412402d8a56 0x301c53b8c970d52 0x14ac32684050cde) (w 0x1464377849e815f 0x84e270842c8173 0x32b453c837b1071 0x1bf42c0854b0aa2)))))) (q (q (q (q (q (w 0x14ac42944078f8e 0x25442038e3e885b 0x10b443d88570e76 0x392405c802d0c9a) (w 0x193479c82d3080a 0x146442d44af88aa 0xb425784e1985e 0x1c9c3468dc4895f)) (q (w 0x1af442987c7080e 0x2ae4305867310a2 0x19342028ec71b7a 0x138e05c802d0a56) (w 0x101c00384a91c95 0x7422d884d085a 0x101436b821d0006 0x138c22a85190c9a))) (q (q (w 0x19cc3df442d895e 0x138c22a864d085a 0x10b405789ce885b 0x2142216c4550a32) (w 0x10b4254c94302ea 0x10b605c802d0a32 0x12be05c87d70059 0x14c4257831518e5)) (q (w 0x30ba257c42d005a 0x2bc216802d062a 0x2142216c455095e 0x2e42168455015e) (w 0x12a2216c4af005a 0x2e605c802d0a32 0x38fa254c73b0059 0x2bc2548d2b1e2a)))) (q (q (q (w 0x2be05c83c708aa 0x17342ad815914f1 0x30470141598dfa 0x100476386391be2) (w 0x115420286d7015e 0x2be05c83c7085a 0x12a60bd868d195d 0x3b1c55c845b000e)) (q (w 0xc013801b1f4e 0x19342028159015e 0x13ec21684550a32 0x182a057c0b9078e) (w 0x193420286730f7e 0x2be057815988aa 0x116a01cc0c90071 0x8d403282b30086))) (q (q (w 0x9dc10e868f0586 0xe436282e11572 0x1f1c22a864d080a 0xc4a021c0b902b2) (w 0x98412b845b018a 0x11543268405043a 0x327405c81590f8e 0x14cc28c80af0086)) (q (w 0x316254844080cb 0x116c12d8b710485 0x1af43628313018a 0x10c64e80651572) (w 0x14643268533080a 0x5643e380af08aa 0x31422d40438172 0xc013801b1572))))) (q (q (q (q (w 0x146432684050086 0x2e40ac87c708aa 0x10c2fb82ee8087 0x2e432686d702b2) (w 0x13b4414804389f6 0x36f44294065805a 0x14ac202804300ca 0x12ac6ef88528087)) (q (w 0xc00e845b02f6 0x84c33786731a32 0x181c20086bf10b2 0x10c6c68dab1572) (w 0x146432684050dae 0x2e421684550a56 0x10c18a84e08087 0x37a016c02d0172))) (q (q (w 0xb44e984ed0886 0x3aaa021c52b0a62 0xb44e28043062a 0x2712032c5310a32) (w 0xc544b440af8822 0x8bc6f089e88173 0x1947c940c5844e 0x1464298802d138a)) (q (w 0x5660ba89c480cb 0x84e28c8531005a 0x32b4393854b1d89 0x1cfc4b487df075e) (w 0x2ae430586bd0ce6 0x274c32684051d8e 0x27ec28c89c50a56 0x95e298802d0426)))) (q (q (q (w 0x1af43ac8e2d1d55 0xa0c30386b310ae 0x1f7c20286d70ce6 0x274c28c89c504ae) (w 0x1934298802d0a56 0xdc406c8e3484b7 0x101c459894f038e 0x33a2130c9fb0b02)) (q (w 0x23bc48a82d71e5e 0x71c1b880d910f6 0x27ec4e988b30b3a 0x1a340c888568567) (w 0x98415985931142 0x28d432687df04b6 0x14ac4e984ed0886 0x84c0328519138a))) (q (q (w 0x95c0fd8531005a 0x110c10989fb01be 0xb429589d309da 0x100442c40df8a62) (w 0x101436b8dab1b1a 0x10c7c9419181be 0x1464298802d138a 0x84e7198ba68087)) (q (w 0xb428c8efd1389 0x3d2212bc0430a62 0xe426c8867169e 0xe41da89328073) (w 0x1f7a01cc9150682 0x1bb44a7425b876a 0x262a12dc25b04c3 0x181c36280e90072))))))) (q (q (q (q (q (q (w 0x33c10e8a270ce6 0x14cc12b84931b56 0x1b5c202864d01be 0x274c03281fb0086) (w 0x13b42218a350a56 0x253a01cc531005a 0xdc41218e350626 0x22cc07a8225038e)) (q (w 0x181c362825b0072 0x289c33980cf13d2 0x124c10e8dab04d6 0x274c2768443146a) (w 0x27ec28c89c50a56 0x193406f80430426 0x19429986d7080a 0xe6016853104ae))) (q (q (w 0x116c0bd8cad0fbd 0x36340c884c51a32 0xc0138219003a 0x193420280430072) (w 0xb44e2852b13a6 0x9e06f85190a62 0x14644e28fa7105d 0x9e0138531005a)) (q (w 0x1c4c16280950b4d 0x3a82016c1dd06e6 0x6c04540398dee 0x85417e401b812e) (w 0x85c17e404385ee 0x22e2c98ae280cb 0x61a06fc0e1060d 0x13ca074c07b01da)))) (q (q (q (w 0x3d6070860707e6 0x2b420bdc21b08a5 0x133433a8a89034e 0x361c765871a8323) (w 0x2aa109c58f17da 0x1c6a112cd371e9a 0x1c2c27b425786fe 0xace3b3807484b7)) (q (w 0x1c0459b858b0491 0x1a1c4ba8ad30bf2 0xe641d8831b0a8e 0x9262df898117da) (w 0x2e7a162c58b150d 0x15e205fc0bf0a56 0x10a405f42ef802a 0xbbc3ff40bf8a3e))) (q (q (w 0x5d44014373802a 0x56428b84288733 0x27a200c52d0a2e 0x14844474405866a) (w 0x101e371840115be 0x101c291837313c9 0x5d435643738802 0x117a203c401173e)) (q (w 0xd04263866f1cd2 0xdcc09683010a42 0x1a62203c3e7080e 0x277c19b8c8d0dd2) (w 0x2fc2038eb9135a 0x101e1b9812d0802 0x1ba44fe8daf1961 0x10b619b809e8853))))) (q (q (q (q (w 0x1bb43314441894e 0x3292220c44108a7 0x101c21484410002 0x1b8c1b98401017e) (w 0x22840008e4286e7 0x10a629089de880f 0x18b42c5857b080d 0x1106313809f174e)) (q (w 0x228222ac52f173d 0xebc540445b8b6e 0x360c1a98c850b7e 0xe64290839906e6) (w 0x374c2ac888086e7 0xdce37183728733 0x117e2c58eb10e35 0x27a249c3730655))) (q (q (w 0x1b8c4da44a98652 0x582255c373117a 0x19ac58d81a3075a 0x1004255416199ba) (w 0x223c34e89a28347 0x3a7468843ad93be 0x100644788b311ae 0xeb2194c3730651)) (q (w 0x12ae0d681ed1d3a 0x12be06785ab1d39 0x22842508c150a29 0x117c2fa86bf01da) (w 0x163c1c685ab097e 0x70c46b88b30b82 0x12ac25783ad036e 0x268c447805f0706)))) (q (q (q (w 0x11f21c6c09f117a 0xe0c537445f86e6 0x305420044ab86e6 0x1c3c28a860f0436) (w 0x157418d86bd0d7e 0x1a5c1d444019762 0xfcc200843513d2 0x15742f38d8309ee)) (q (w 0x1df452a87a30956 0x22cc0e181350ef2 0x223c02f838308be 0x219c1c6809f1346) (w 0x124c0d18329117a 0x21a200c0bf06e6 0x205424c829502f6 0x33c74e86470b1e))) (q (q (w 0x22f4433838d0802 0xdcc24981a30652 0x17c45374087817e 0x68c1c1838d010e) (w 0x219c19480bf0926 0x1102043c373117a 0x18cc21489e9158a 0x5ee4d1809f0c5a)) (q (w 0x119400c809904ed 0x85c182863e8033 0x1af437d8ac70032 0x6618d83830e2e) (w 0x85e5178d1111ad 0x30c07b801b02bd 0x3054335401b88de 0x86c63b81af11ae)))))) (q (q (q (q (q (w 0xd6c00d82fd03f6 0xf9415a8ac705ba 0x64387867d042e 0x15742c788b31d3a) (w 0x11bc2de84c90bea 0x17c0d184ed0706 0x27c4d18493111e 0xca40bd808703de)) (q (w 0x2fc1b9831b117a 0x646c18a6e8033 0x661b988bd0706 0xf3c45082ad1d11) (w 0x3aa42fa85c10b7a 0xa2437c86fb07ba 0xe0c22284910e36 0x6e0f788bd0636))) (q (q (w 0x4c404b80ff02c1 0x20240d7878111ae 0x17bc6c184f71166 0x15742c7857b0bce) (w 0x12bc1fc83ad0036 0x21c0f7801913be 0xc0444789a300be 0xdcc45e831b0706)) (q (w 0x27c05f84930346 0x2e7a00cc6e30652 0x13b400c82ef117a 0x277200cc3730346) (w 0x4e428a401b81b6 0x18a44038804810f 0x224a05fccf507f2 0x36e43c80c38e6e)))) (q (q (q (w 0x22141908735111d 0x3de1da88930042 0xed4449872f111d 0x3de19080f71122) (w 0x394a09cc317013d 0x18a468540f781ee 0x5ee2b5886c82c3 0x40e081810d0e89)) (q (w 0x22d2086c8171281 0x25020d1cb490fa2 0x544e441ef8bae 0x16fc63140159372) (w 0xff466d421792be 0x192c61a421b800e 0x1de478542898cde 0x15742c78747114e))) (q (q (w 0xf044cb846b00be 0x14b44d4853701c2 0x1bc43ff88830bb6 0x844ae8325013e) (w 0x30ca14ac6cf1286 0x3bd445382ad9ae2 0x19544cb805f137a 0x1ffc441864b0a9a)) (q (w 0xbbe14a89bb0de2 0xbbc194c7fd1865 0xf0477a88a70b2a 0x265c02f86ed1286) (w 0x26ec2a682470caa 0x220c32589bd052a 0x44df86f10ffe 0x4d449487b885df))))) (q (q (q (q (w 0x17fc41387810f4e 0xe6c02f898f0cd2 0x1ffc44189771382 0x26fc31585fb0de2) (w 0x28c21b9c2030002 0x1bc43ff888301c2 0x3cac653438d932e 0x1c6472786f90592)) (q (w 0x157459642c99512 0x265c6c8885f0592 0x1b2c17781d5071a 0xd941b388a706e6) (w 0x220c0e8835d06be 0xa544dd86f10ffe 0x7441b9838d1efe 0x1ffc44182951376))) (q (q (w 0xd941af835d0de2 0x1372164c367114e 0x3514144869f03ee 0x1d520fbc6cb0002) (w 0x26f416480dd1efe 0x26ec0e8835d03ee 0x91c1778883052a 0x33a2144c6f10ffe)) (q (w 0x272202ac0dd00aa 0x2994334873914c6 0x26fc17987bb1046 0x1b2c14a89bb0002) (w 0x7dc4de8db50512 0x2ce20fbc24705de 0x220c0fb80e10d42 0x26ec19486f10ffe)))) (q (q (q (w 0xab44a141f7852a 0x44df8b390dda 0x1bc43ff82951376 0xfcc67042ad83ee) (w 0x229c1708d070626 0x2e0c1388ad104ee 0x25ec39c89c90832 0x4bc26c80ff094a)) (q (w 0x2a6442f899703aa 0x1ef402c805f0efe 0x74400082f319d2 0xbbc44182951376) (w 0x1bc43ff83d1048e 0x4be15681f70512 0xfcc27e8d1d1351 0x19bc235860b0aba))) (q (q (w 0xab409781fb1b6a 0x4be17782470512 0x75639c842b1391 0x19bc30584fd0a7e) (w 0x1ffc441854d08d6 0x91c14a89bb0de2 0xea20fbc2ef025e 0x752144c05f141a)) (q (w 0x1ffc441854d004e 0x4bc14a89bb0de2 0xab617d860283ab 0x16444128a1b1865) (w 0x282c1d188cb055a 0x7544cb83a90f3a 0x250c11781f703f6 0x4bc2a685db08d6)))))))) (q (q (q (q (q (q (q (w 0x44df824705de 0x26ec37887ff1106 0xa404f412f852a 0xc94367894283ab) (w 0x166a097c12f013e 0x1b520fbc46508de 0xfcc27a412f825e 0x38467d4295940e)) (q (w 0x14c01a844a8593 0xbce09785a885df 0xc6c1c18c910889 0xb4e169809e85f7) (w 0xd42108c211013d 0xd6a194c63307f2 0x338c2cc435185ba 0x2afa1b9cb270976))) (q (q (w 0x6c4430438d83ae 0x6c60df88cd1152 0x27a0dfc73b1075 0x1bb441943a38cae) (w 0xeb637689448753 0x2bba1e0c6730d5d 0x387c343893719ae 0x1bd46dc43cf8c6e)) (q (w 0x1aba1eecac50c6e 0x1af45db43fd8912 0x36e4200c5cf0d76 0x25c410f86430916) (w 0x87e343878319ae 0x1af428a8bad0c49 0x2edc50a83b9076a 0x1a1c2e78435189e)))) (q (q (q (w 0x10a61da8cc88833 0x110600089d3189e 0x11160008cc913a5 0x6c418f8e731109) (w 0x6c61ae83851152 0xc7c1118db703e5 0x1740d883e5052e 0x122424684d310c2)) (q (w 0x27c10186790d5e 0x235418941b19396 0xc540d88387047a 0x1af435f86c10dfe) (w 0xf7439384450d6a 0x36e407c899919ae 0x1a1c3c1821f0832 0x274c21484410ba6))) (q (q (w 0x43ad40f98002 0x274a0d8c0f91376 0x309c04f421f90c6 0x17442e58db887bb) (w 0x10a633a8db88833 0x6a40d280911dd5 0xa5e16782968883 0x34b2222c3af07c9)) (q (w 0x1e844dd444b8cee 0x117e0dc81d11196 0x17e442c8fcb04ed 0x1b4c6cf86750d1e) (w 0x11be00089be88d7 0x122e18086ed1aba 0x6a413580910485 0x2461e385d3084e))))) (q (q (q (q (w 0xf1c16d8313162e 0x49458b4427911e 0x176c4478317084e 0xc6455e884b1eb2) (w 0x223a213c1ad03a6 0x176c447448d8e7a 0x1232249c6e10923 0x22144d982e70bb6)) (q (w 0x13441cf448d884e 0x16e42e18d79073f 0x90c15582a90e56 0x126616d831319e2) (w 0x1264248c0f70921 0x2b3c005449990da 0x55c252ca1709b6 0x100c3db827706a2))) (q (q (w 0xec020823b06f2 0xb6c24c84910626 0x124c441415790da 0x212c0ab81270477) (w 0x6cc38f8d31037a 0x109c442848d10de 0x230c2aa4351835a 0x100e13682f700fe)) (q (w 0x8ea059c4db0165 0x1ec11dc837023e 0x248c1bc40b38166 0x742df8aa505fa) (w 0x2cc11d8b8d00f6 0x100c3e3888505b6 0x1edc04c8d78803b 0x16fc6ef80b38dfa)))) (q (q (q (w 0x377a041cb8d0106 0x31c47180b318c2 0x741588083106e 0x55c1a885870806) (w 0x1c7c6988885035a 0x212c0d9886d084e 0xc5c246886f037a 0x20e37088d6803b)) (q (w 0x389a00ec3190039 0xf1c0d48317012a 0x1e444a89d10b8e 0x1c7c0d682db0602) (w 0x1e600e81c50372 0x16e42e1839f0db1 0xf1415482ab0e56 0xb6c4e1824319e2))) (q (q (w 0x1c84370845e8167 0x28546b241578b7e 0x232c0e084b3095a 0x163436c84c90dc2) (w 0x235c0ab8ec90afa 0x2cc18985db0f8e 0x1e44e1884f035a 0x2ce00e81b905b6)) (q (w 0x2c2648093156d 0x24e03f857d0b1a 0x24c0c18eff1d91 0x1f1c1df82f700fe) (w 0x24e00482db1386 0x1b844658b9b0949 0x32401d804111ae 0x2cc04983130bb6)))))) (q (q (q (q (q (w 0x6b416d89c3109e 0xc5c03c801d0372 0xc5c048821e80f3 0x21844668d130bb6) (w 0x6b416d80791152 0x7140dc81d1039a 0x176c3ad4079803a 0x24646681251376)) (q (w 0x1b437085db00c5 0x206c26d83730976 0x1a049c317107e 0x171c50b87731e2a) (w 0x5e00b89968167 0x48408d80b30125 0x1e404883c7024a 0x4b40e681d10372))) (q (q (w 0x20a049c1ad003a 0x1862041c8cb0bb6 0x100c3e38c6f142e 0x47c09388c501da) (w 0x244049884f0106 0x740e881b900f2 0x176c3e44083835a 0x1e40418895024a)) (q (w 0x7600e81b9038a 0x29ac49e407993ea 0xefc39282f71906 0x18945da86bd0f8e) (w 0xc640958045008e 0x740d686870ed2 0x170c396404780f2 0x60435a8ebf0d26)))) (q (q (q (w 0x399c437408388f2 0x170c00688e3179e 0xde434a872b0b72 0x31c18b830d0106) (w 0xb6c02380c10226 0x7418481ad07a2 0x6cc437404780f2 0x1d4c4364083838a)) (q (w 0x11c18c80918106 0x1bfc396404780f2 0x5f430c81630d26 0xde2049c07b01d2) (w 0x3dc049c0930fee 0x20dc69885871096 0x6b40dc81bd111e 0x177c00e80010e3e))) (q (q (w 0x20c093811f0b7e 0x1e402381190122 0x100c3e380928107 0x21bc462884f01da) (w 0x47c09380910106 0x1e402381190b7e 0x2212023c01d035a 0x1e655e88cd0372)) (q (w 0x87a041c119024a 0x11c041800103a2 0x1d047054083803a 0x41808083111e) (w 0x11e18c8047003a 0x27d47ac8a511109 0x1b62041c01d0122 0x35ac1688d65028e))))) (q (q (q (q (w 0x16fc2dd877b142a 0x2463b486870002 0x235c04886e11195 0xc5c00081b9109e) (w 0x6b400e804713ea 0x220c2df8c4e8123 0x223c69880f70dc2 0x438f85df0122)) (q (w 0x2460418165003a 0xbf444186b51161 0xbfc41b82150dc2 0x161c0e9884b00fe) (w 0x594000888f110a 0xde403c8599035a 0x31b42e980168127 0x26ac35a80670dc2))) (q (q (w 0x22c24782fd1cb6 0x20ec07680e9042a 0xa8c03f8db905fe 0x74443089d31396) (w 0x16641bc8093039a 0xf1c7108dc107a6 0xb6c041809100f2 0x27c1848001035a)) (q (w 0xc6400e8047062e 0x6e418c80c3003b 0x7439b88da808f 0xec7604047808e) (w 0x20e39b89d680cf 0x22e46b81b9111d 0x24645981c5111d 0x24400e81c51bf1)))) (q (q (q (w 0x242049c3190bb6 0xf4400e85db01b6 0x223a049c0930632 0x7418c85db01b6) (w 0x19dc12b40b387a2 0x170449240c18b1e 0x56c006800b07da 0x1be433a84c3000e)) (q (w 0x120412b8eaf0d7e 0x30e049858f035a 0x110459a82f701d1 0x3a4033898a81b7) (w 0x3ab40408c2906f2 0xc4c66e8ea701b6 0x60a033c4db05b6 0x704615819d1d4e))) (q (q (w 0x39c41bc807f05a2 0x19a06dc4db0786 0x19e06d80e91d36 0x25449180811d59) (w 0x3a626d837902e2 0x25c74d8ccb014d 0x16347538ead19ba 0x39c0c0409789b6)) (q (w 0x3a404b8067029a 0x6b44bf886701b6 0x73404985db003a 0x20a033c0c30166) (w 0x176c03389d3003a 0x22a00ec0b303a2 0xc642ed801d008e 0xc2452a8cb2803b))))))) (q (q (q (q (q (q (w 0x17c09a8dcf0ef2 0x15342144047934e 0x35145318d870b92 0xe8464687c71502) (w 0x39e2033c5070636 0x1892041c3550af6 0x1a2421a8515061e 0x147c02340938b7a)) (q (w 0x1c6c04bc58f1d46 0x4b404b40a7825a 0x10ec6db8b06812f 0x1a440678ea30d62) (w 0x1afc049865d008e 0x176473c851f0bd6 0x29c33780970e32 0x1cdc4dc83d5098e))) (q (q (w 0x1bc4096801d07a2 0x20c28b809f00ce 0xc6c0c4831710b6 0x11e63382c505b6) (w 0x19e2cb85831c75 0x295a041c59503c1 0x39ac50740938c9e 0x1b7c36e8e431022)) (q (w 0x11b43718833022e 0x3b540ba846708e6 0xfe40718e7d0c02 0x206c29387f107ba) (w 0x119c239846d02ea 0x27c3f682030c62 0x25c28e87f2812f 0x2b6204bc1751036)))) (q (q (q (w 0x20ca053c7f50492 0x2e92059c0210032 0x5d440d40c38642 0x39e2ca855281b7) (w 0x1fb406c8f81013d 0x3b4c34f88bd066e 0x20ec0e383eb0392 0x20ca074c7fb0166)) (q (w 0x298c23580f78dc6 0x262c7698b831a8a 0x112c00783af01d2 0x1b4c23686f7192a) (w 0x1cd441d400f8ff6 0x3c40887fb0166 0x228428d80da801f 0x119c2368473001e))) (q (q (w 0xcd404b400f8ff6 0x5d428e881a812f 0x11cc236800f1af2 0x262a007c7fb08ce) (w 0x5d43fd40db8e82 0x20ec28d80da81d3 0x206c00787f50a2e 0x1b8c4c5400f81d2)) (q (w 0x11cc007815b0a4a 0x36e3fd846d08ce 0x262c1f88c551649 0x11cc007815b0a4a) (w 0x3a63fd846d08ce 0x3a1a089c659013d 0x20cc0748811007e 0x56c292898b01b6))))) (q (q (q (q (w 0x11b47b587fb001e 0x151206dc47308ce 0x36c221800f025a 0x25a074c6f10bbe) (w 0x1fd44088ed31a8a 0x3a46bc87410e6a 0x11b423387fb08e6 0x16fc5db8b24812f)) (q (w 0x119c239815b0dee 0x25c41d800f08da 0x2cc3fa8ad90ff6 0x25e3fd80971076) (w 0x56c04b85291141 0x119c3fd8473001e 0xc941d440b388da 0x101c25380e9813e))) (q (q (w 0x119c23980971142 0x3c3f980db08da 0x17ca059c0b3106e 0x2cc3f640938126) (w 0xfc404b88a10126 0x119c3fd847307d6 0x148441d409388da 0xa404f854d012f)) (q (w 0x11cc0ad81ff106e 0x45423684670ff6 0xa6049800f0fe6 0x4ba059c6ef0915) (w 0x1cd420840db82ea 0x46e2518758822f 0x45208fc5c10831 0x119410341218756)))) (q (q (q (w 0x51e26981968257 0x95a0abc6cb15a5 0x9c21541638b1e 0x5f637b82d882e3) (w 0x11fa0c0c6330531 0x139c76641838da2 0x676190863c832f 0xf22016c0ad0059)) (q (w 0x2c2408a41b38bb6 0x7161de8b308383 0x27a0c2c185030d 0x83404f41d38596) (w 0x81e327809e83c3 0x27a106c643013d 0xc7404f4215864a 0x8ee16a809e843f))) (q (q (w 0x27a124c2c3013d 0xc8c04f425784b2 0x996132809e84b3 0x27a131c263013d) (w 0x8d404f425d84ba 0x8de11b809e846b 0x27a11cc239013d 0x1a404f420f841e)) (q (w 0x97e12f809e80d3 0x27a14cc32f013d 0x91c120409f84ce 0x90e12382428483) (w 0x872110c2470441 0x91c111421d848e 0x1be123806e8447 0x1b2133c2470685)))))) (q (q (q (q (q (w 0x91c1a2406d848e 0xb0e12383408557 0x3cf2123c24704e1 0x194459442718052) (w 0x204437b870111da 0x24c18d83f104e2 0xa44c587fb07de 0x20ec00c80a684e3)) (q (w 0x11cc0ad809304e2 0x3c3fd846708da 0x2b62007c0291316 0xfc400788330c2a) (w 0x262c3fd809307de 0xc543fa40298052 0x3c4198029014f 0x38dc592400f8126))) (q (q (w 0x19bc303864b1316 0x1fec18d83f107d6 0x1cec007c00f0126 0x24e592898a8053) (w 0x2f120adc6370c96 0x1cbc00742719c3e 0x47c49280f68597 0x119c1f783ed0052)) (q (w 0x9c441a40f7918a 0x9c639f87f4823f 0x36e400782d5885a 0x119c23684730a42) (w 0x9c216cc0f71316 0xa3c16c821d117a 0x14843a6860d1b72 0xfc407b898b0d9a)))) (q (q (q (w 0x11cc233800f07d6 0x3a07bc15b08da 0x148c09442718e7e 0x262a094c5bb1aca) (w 0x20ec29082d98e7a 0x3a138c00f04e2 0x262a061c3db0186 0x22f404942ff8dbe)) (q (w 0x1fd406188111c3e 0x872049c3ed04e2 0x1b343a6860d051e 0xfc41f582ff0187) (w 0x262c08f815b0126 0xfac1f880930186 0x24e0ad83ed001e 0x3c39d82d51315))) (q (q (w 0x83c67c40c38126 0xfac16588110252 0x6240ad83ef07da 0x30c41d809301ee) (w 0x14840618db88127 0x262c233846d08e6 0xa9c12040938126 0x14e02986f28187)) (q (w 0x6fc37085231035 0xc9c1d440f7801e 0x3dc4c58001106a 0x1fd439f809681ef) (w 0x129c17f800f0392 0x1fb204bc0f7106e 0x25e04b80938126 0x1fc428f8c5510a5))))) (q (q (q (q (w 0x3c38183f1094e 0x25c41a80011316 0x24e04980f7106e 0x20d411c820d1935) (w 0x204437186df1066 0x24c1f8800f0e5e 0x58412d8e00812f 0x207c52a80e107f2)) (q (w 0x20d404980e881ef 0x24e04b898b0002 0x25e049851b0fe5 0xa604b80291315) (w 0x20ec04985170fe5 0x1b844c540298052 0x24c19081788127 0x20d2049c0291036))) (q (q (w 0xa440d80010dd6 0x3c04987f505b2 0xea44c585db0053 0x24e4c58001106a) (w 0x1cf405340978dc6 0x20cc0498029001e 0x7ac5e3400f812e 0x83c04f40938476)) (q (w 0x16ec4ea409783a6 0x832053c843185e 0x1af430e86250482 0x10a074cbb70d0e) (w 0x10e36086b501da 0x2edc076ccb1129d 0x31cc2e986f7183e 0x47e46b84ed173e)))) (q (q (q (w 0xba2094c8e1140d 0x258a008c0130022 0x2562009c001085a 0x56e0e4895d0a4a) (w 0x5e637c83891ee9 0x4444833912c5 0x74c1248276837f 0x31cc735871a8483)) (q (w 0x14c56e425b87a2 0x96a029c6330f72 0xda44fd835d0aba 0x8c44f48229129e) (w 0xd7c1b2879f00a6 0x309c07289ef01aa 0x208c33688448453 0xfe411484ef100a))) (q (q (w 0x20b41b283690c66 0xc2114cc27129a 0x1f74114845d097a 0x1f8431983f9011e) (w 0xd943cf80530462 0x3944f780d506be 0xd7c02982ef184e 0x35431983f913de)) (q (w 0x1f843cf8c2701ca 0x1eec41187d48063 0x7e4018820305d6 0x16f422d4031825a) (w 0x102c077850480a7 0x2a6c450408f89be 0x1ccc35989fb0cea 0x219c11d86b281ab))))))))) (q (q (q (q (q (q (q (q (w 0x171c7b18a0281cb 0xdc05b41f98b42 0x8c10e42298176 0x8e307849b051a) (w 0x3a12dc4cf0ce2 0x8f411f827702a6 0x8fe545887e82a7 0xc9c4a2800111ed)) (q (w 0xa36244871a84e3 0xb2e10186450fa9 0x273216ac36305d9 0x3e64eb895f01f2) (w 0x19d4354880b0519 0x2edc34385c91b72 0x345a146c4710dee 0x2ab428a42d98942))) (q (q (w 0x1b7436f80f885d3 0xd2a07cc37d07a2 0x3e607c88530362 0x1b7c4e681691991) (w 0x12240d3416993aa 0x19d46238715071e 0xd2a0d3c31b0dee 0x1bdc1be85c9176e)) (q (w 0x272c61389988363 0x273414686370c82 0x301c4d580e30dbe 0xdf464681b11b72) (w 0x22a46a88cc885d7 0x5a40d88db905d6 0x5a64ea837d191a 0x2b4a0d8c20d0519)))) (q (q (q (w 0x160c56689751cf6 0x6c41a5428d8b92 0x275c4ea837d02d2 0x3e44af873d0e6e) (w 0x17245db8fb081f3 0x351476981698dee 0x123c71b8fb08363 0x1b4433781b11816)) (q (w 0x35147698c8d192e 0x302c33a8b4c8363 0x258c343820d0f06 0x1c6a175cc8d0dbe) (w 0x1e0c60586751016 0x3ec46468687041a 0x15ac59642eb85d6 0x1b8c2bb42ed81c6))) (q (q (w 0xbb444e8a891aa2 0x302c60381a712b6 0x32344b082eb02d2 0x367c47a41698362) (w 0xbae1118297075e 0xb4c357868711e9 0x122417d88e705d6 0xbae33a871b092e)) (q (w 0xa5c05a81f30889 0x1acc202826304ca 0x1b7c4ec41f385a6 0xebc6cf82eb05da) (w 0x125c17d8223052e 0x2502132c6750e36 0x90c4078265007a 0xebc27f8d9f018e))))) (q (q (q (q (w 0x125c0f98223052e 0xbec38d8a710912 0x6c4603867511ce 0x19440508ed3001e) (w 0x32340b48c030dee 0x31e3768940807b 0x99637186df1291 0x342e48bb71c5a)) (q (w 0x1bdc0078169007a 0x125c0f9403d991a 0x3b4c473871b0912 0x78404f41698cea) (w 0x1a40898cad05a6 0x1944050816880d3 0x226a04fcc8d0dee 0x239c04f894105da))) (q (q (w 0x3e3a0b4cc03180e 0x139421f8b9b010e 0xbb44a040878b92 0x21c2bf889b00d2) (w 0x172465683530b06 0x19441228169000e 0x1bdc3718939128e 0xf400281b1191a)) (q (w 0x1cd43a08175093e 0x10fc5cd406981f2 0x17247168fb0810f 0x4dc18941698dee) (w 0x122424b86851d32 0x1c6c5388e410486 0x38a41da809f02be 0x3ec460186511da6)))) (q (q (q (w 0x5a400386751aa2 0x1464686f700d2 0x1d040ba849f007a 0x151a034c0f90e6a) (w 0x1c2e48355195a 0xec418d83a1034e 0x6c464685f900d2 0x1d040ba849f007a)) (q (w 0x187a034c0f90e6a 0xbb41068b130482 0xc041df8d51113a 0x256c0d38d9f0d0e) (w 0x1b8c49c409f980e 0x1e0c6468961013e 0xff438d409f8d0e 0x19d404f8ed319ae))) (q (q (w 0x1a1c3c18007013f 0x323439a803d00d2 0x1d040ba849f0362 0x27c005403d81f2) (w 0x1a664686870f06 0xb3c11182630d65 0x122424b84ff052e 0x239c38d8a7102be)) (q (w 0x6c42348675034e 0x3b4c37b86511806 0x38b40348264813f 0x27c00585c90dee) (w 0xf40018009191a 0x1d040ba849f0362 0x1a47d8409f81f2 0x127c01e809f0362)))))) (q (q (q (q (q (w 0xf607c874102ea 0x21a2034c3b514d9 0x87c434409f863e 0x57e3708820826f) (w 0x5a6508859306b1 0x57e07c874102bd 0x6c64db85191349 0x4d4244848715cd)) (q (w 0x1e9433c877f0d5e 0x17c0dd82510f6e 0x80c4488227047a 0x18d418a831f1e6e) (w 0xd1c4f08b7319ae 0x78634383b50e4e 0x6ec0f9c22704d1 0x144c4488bb50f62))) (q (q (w 0x38fc0f080ff0232 0x313c4f085cf1872 0x137c28383b5068e 0x268443486870f06) (w 0x1cd40af89b70362 0x3e401e8c2f0e76 0x27e04f889082bf 0x3b0a0d8c3471341)) (q (w 0x78636f89eb0c82 0xc5425381b113c1 0x1b8c4a881e1134a 0x30bc39d815f013e) (w 0x30bc09b80f9007a 0xf607c873b007a 0x3d2c53788f10305 0xf4633409f8cde)))) (q (q (q (w 0x23ec31b809e826f 0x25b418f8136813f 0xf407c87350e82 0x2d7470e89e2826f) (w 0x6120afc05f1b9e 0x19bc5f78025804a 0xe247cb859501ce 0x33c06c88b7076e)) (q (w 0x22dc15288da81cf 0x39a0c2c1c70376 0x1b7c4c389ed02fa 0x19bc41886310406) (w 0xedc4738f970cd2 0x224c429874112da 0x3e439a803d026e 0x57c01f8c6681cf))) (q (q (w 0x181407388b701b2 0x4dc44989b9030a 0xf43a0896d10a6 0x140a073c0f90e6a) (w 0x19bc53786bd0d82 0x39c1c1854d1762 0x214c0ba874112da 0x26e430281371126)) (q (w 0x39e07c8735007a 0x14520afc21f18cd 0x39c0af417d8946 0x1cd43a0803d12da) (w 0xb6417440e781f2 0x83411b8ea4830b 0x57e0af896c8363 0x30320f0c7351b99))))) (q (q (q (q (w 0x20c42a684a7007e 0x214c0ba874112da 0x1cd401e81371126 0x78201fc0e701f2) (w 0x1d044b6803f013e 0xf442980f90e6a 0xf40af80e709da 0xf607c87410e6a)) (q (w 0x1c005800d001d 0x2e2c5857b000f 0x126a006c6df135d 0xfcc1fc88711c8a) (w 0xd741488a9b1ac6 0x84c38d855902ba 0x26cc1df81970cee 0x325c6c382651c96))) (q (q (w 0x148c5f6868f0bd6 0x2c28f86f7176e 0x127c01e8c8d0b7e 0x147c0068b4502ea) (w 0xf42df86f7176e 0x1ed2006c175093e 0x9043038b471172 0x29bc64f834f0d7a)) (q (w 0xfe10386d10cde 0xf401f81831b9d 0x127c01e851f001a 0x1a2c22840e782ea) (w 0x327c68d821d071e 0x60c5b2802b14de 0x18dc2fb8e1d1c6e 0x1b44337800d1b9e)))) (q (q (q (w 0x127c01e851f01ce 0x19a46fb40e782ea 0x8ec55486b3100a 0x1de4183886b09b6) (w 0x1cdc01e80e119aa 0x1aac61b86b081f3 0x8dc34582490c46 0x148c4494137841a)) (q (w 0x83409b85eb01f2 0x5d424f8737007a 0x5d4291849e81f3 0x12fc7c3415d807a) (w 0xcec45b415f82c6 0x57444984a702be 0x57601e8737134e 0x236c0f8837f008d))) (q (q (w 0x129c2f5809b0132 0x3a4425a85231126 0x16f42638689086a 0x127c01e80f902ba) (w 0x1cdc4d383d102ea 0x1f6411c8c0c808f 0x17c21e4099841a 0x26429188931d46)) (q (w 0x15742c7800b116e 0x25e44be8dcf008e 0x5d424f803d134e 0x39c28f873713c6) (w 0xf439b800d1372 0x392a023c175093e 0xac10e409999be 0x3402387c48057))))))) (q (q (q (q (q (q (w 0x11c0108c66808f 0x127c28b800d007a 0x2682006c03d02ea 0x11e7d8800d0e7a) (w 0x18dc56289211c7d 0x187456187b68137 0x1a1c10681370482 0x1882073c6ff0d7a)) (q (w 0x309c3fc89b70a46 0x20f417e40f9936e 0x57614382850936 0x29c33c86af1506) (w 0x52c39586e312a2 0x39c07c86ff0d82 0x27845db8bdb1306 0x1fe42df86870136))) (q (q (w 0x11c3b489a5136e 0xf4267873d1086 0x113c45a40a7801a 0x17c053855d0b1a) (w 0x260c07380f905ce 0x1a1c04d8bdb13c2 0x26dc3fc85bf176e 0xf43b4873d134a)) (q (w 0x26e0068843008e 0xa9c188819f0795 0x10d43128e110a2a 0x1af437f809b1c7e) (w 0x16fc5db8a150e56 0x1a1c01e87690ff2 0x1cf40068843008e 0x29e28b8a3a8137)))) (q (q (q (w 0x28ea04dc03d0136 0x14ac3fc40e78b7e 0x2c0415087250b7e 0x26c26a8641059a) (w 0x11c343803d0e7a 0x248204dc00d1086 0xa0c0ae40f98c6e 0x24e472586790d5e)) (q (w 0x85c29184330dc6 0x2edc360814b0bbe 0x133c04d8ee50b7e 0x11c421868701f2) (w 0x57601e800d0de2 0x1f941138ba90c5d 0x13dc1bb880504a6 0xbf442a80cf00ba))) (q (q (w 0xad43d48a83017a 0x125444e86af0c76 0x25840ae855d1a12 0x302c26780f915ea) (w 0x1cac4ad896b0ed2 0x85c31a86870296 0x1b0435e89590bbe 0x3b942df8bb70dfe)) (q (w 0x1bc4023803d0136 0x14520a5c00d1086 0x28540a584350a22 0x1a1c01e8ee50b7e) (w 0x3442180470de2 0x29e01e80a70136 0x31040a5cb010541 0x16fc772415d8d0e))))) (q (q (q (q (w 0x1354320815d0e4a 0x11c343809b014e 0x3401e86f11086 0x26dc2808890808f) (w 0x29e38281608137 0x19fc10c840d0209 0x58e0f68d6a82bf 0x23420cfc6f10585)) (q (w 0xf0449d41e18212 0x7c6263868d0d62 0x1a109c1ed0f29 0x310437a8217898e) (w 0x1a1c3b4820d05a6 0x313c2df8d5c846f 0x90601e82650de2 0x3a431280451ac9))) (q (q (w 0x2edc35e8687142a 0x19e435740e98b7e 0x10d40038245899e 0xb3c6a180e981d2) (w 0x11c12083af0772 0x994343803d0ed2 0x926023821f0483 0xa409380c91ac9)) (q (w 0x19e4359893b02be 0x65c35f86c10b76 0x1c26785bf1726 0xa61ab83b5142e) (w 0x904378824913b6 0x276a093c03d008e 0x90409382cf0b76 0x96a093c03d008e)))) (q (q (q (w 0x1af435a85850812 0x9040938314832f 0x39c6274127808e 0xf412083b5024e) (w 0x148c51d40e7808e 0x385c4d34127807a 0x373a120c0e7001a 0x1b744ff424981ce)) (q (w 0x22ba006c0e7001a 0x273a093c0e7024e 0x4b40cf42518a2e 0x6d633981b4833f) (w 0x11c10f80e718cd 0x94c0cf812684a7 0x1fa40db8b20833f 0x12dc26d8c5b10d6))) (q (q (w 0x19cc5dd86b30836 0x84c5fb820b0616 0x17dc651830100be 0x129c4f18da50c6e) (w 0x11c01e8c8901c2 0x1cbc093824901ce 0x9041298635001a 0x39c01e8251033e)) (q (w 0xc4c632813484b7 0x170446d850f036e 0xb846b9800702c6 0x98c58188b684c7) (w 0x38425389e3158a 0x92401e8a3b1912 0x904129805f0c6a 0x1a1416382b5024e)))))) (q (q (q (q (q (w 0x3439780e718fa 0x67c12d82cf0416 0x39c01e8251008e 0x39c6338047062a) (w 0x3651d803d0a3e 0x1b4433e820f0c11 0x2b4c4c0800a807b 0x39e33a8006808f)) (q (w 0x3c540034127851a 0x1a34357419f942e 0x1bf427284f88483 0x11e2df80468493) (w 0x32341468191000d 0x160c04c41918dee 0x35446b880070b92 0x17240034099991a))) (q (q (w 0x94e0848f8484a3 0x25120c1c183192d 0x133c003425b8e7e 0x2edc35e815d0d76) (w 0x1a131c7690b7e 0x99634387830802 0x32340d38783000d 0x83437a82648507)) (q (w 0x90a143c2d30d0e 0xbdc03242a18552 0xb7459b40658666 0x10602082a0854f) (w 0x2a0464681a704a1 0xb34320814a84a3 0x52e26a8687149e 0x30e6f089f90185)))) (q (q (q (w 0x285c39486fd000d 0xd745af42a18b7e 0xa0c347838e8553 0x1da407442c79a8a) (w 0xed4656826b0d0e 0x3a62df86870e56 0x1a166c07f1d65 0x7ac3af8d6b03e2)) (q (w 0x1a169c2d10a3e 0xb76343876901f2 0xc542dd82cf0051 0x48e09184368053) (w 0x1452174c57f000d 0x2232022ca5b008a 0x83413142eb81de 0xbb6508835884c7))) (q (q (w 0x31d20f1c1e31ad1 0x3a2c4dc42ef8472 0x5ee0bd888085f7 0x12c217fc38914d9) (w 0x239c74c8007029e 0xc1e0ec8389159a 0x49e64681271431 0xf4400082151c0a)) (q (w 0x2b4409b8cb08617 0x22844d183f91512 0x644146894f13be 0x31cc04c8c97191a) (w 0xf442ae87390616 0x202c34589e8826f 0x19d4544862915a2 0xa344ef88a11346))))) (q (q (q (q (w 0x26464b8c8d0322 0xf442ae862718e6 0x35340034137826e 0x4dc39c830a851b) (w 0x301c0eb41378aba 0x1574639830b9622 0x4dc4da831187a2 0x146c09387c0862f)) (q (w 0x4dc1e8855d042a 0xf446394127862e 0x15ac4da830b026f 0xc5e093855d1166) (w 0x22b217dc73905f5 0xc76000856b0dda 0x28640ab85c901cd 0xc743e080e7991a))) (q (q (w 0x49c2ae821503de 0x49e18b851b062e 0x1a6c37a41579df2 0xc4c11a825d04ae) (w 0x83c182860a83df 0x43211ac1d30ce6 0x27ac10a82578dda 0x55c39f851b0002)) (q (w 0x4ac4504127824e 0x11479b412b958a 0x34ac3948f330d7e 0x55e00083c7024a) (w 0x27ea12ec5d11bf5 0x3d2182c73f0622 0x29542fb86370cde 0x129c3bc89df07ce)))) (q (q (q (w 0x3840e889a30e3a 0x64604c81908623 0xf444f4831118e6 0x22cc39f89fb024e) (w 0xc4618289b50ad6 0x31cc18bc09904c1 0x15ac4598311063b 0x27ec1e88305136a)) (q (w 0x36544da43058e7e 0xc14191c5070623 0xc47bd8a88864b 0x6444ef838d1346) (w 0x27a46398c970d0e 0x49c1e8855d0a0e 0xc14447873f13f6 0xc74192856b1166))) (q (q (w 0x27ec192856b1166 0x197a182c73f07a2 0x1cfc2ae89eb01ce 0x26e218ec3050002) (w 0xc9628d89b701ce 0x181a197c55d0e72 0x327c35e8b470056 0x1cfc19783048057)) (q (w 0x192c337802a865f 0x9ac663802b8d96 0x157436580e71c9e 0x55e2e98156866b) (w 0x1eac53a8ca11dcd 0x38642f1844d083e 0x2a143d187e50336 0x17c09a87790efa)))))))) (q (q (q (q (q (q (w 0x22440e8832d0c5a 0xcd44c689f30c42 0x19920cdc5670abe 0x157429280e70e72) (w 0xcd404d832c866b 0x14a4276819b0bf6 0x68c07382fa8337 0xc7419784ed0336)) (q (w 0x1574093873f060a 0x66e43289cc824f 0x272a0d1c127021d 0x275a17dc02b094e) (w 0x40cd80e70dca 0x66e093855d0a42 0x91c0ab80791f79 0x266402f85af13ae))) (q (q (w 0x10bc1b483d10a4a 0x2512182c8850a7a 0xc1418ec6ed042a 0x68c0cd8001139a) (w 0x14840938271024e 0x192c35e8b648337 0x129c33b89cb0e2a 0x1b2c292899905f6)) (q (w 0x9c618e89cc8347 0x15d421781a30002 0x14842ae88a9110a 0x14a40cd8127021e) (w 0x66e28b89b4821f 0xbee093810f13a6 0x76c3b98e91000d 0x3c0409a43058b82)))) (q (q (q (w 0x1be4182808b063b 0x277c5378c9f06ba 0x147c4d1805f094e 0x2d2a196c88f01c2) (w 0x17040298d690116 0x219c67281eb0476 0xcbe44780e101be 0xfc4ef83f91e36)) (q (w 0x223c196851f1346 0x274c2ae832d89da 0x3bc408782fb024e 0x1dcc0034335821e) (w 0x277a19bc1db08c6 0xda4700433b894e 0x277c64b834193f6 0x219c06f8779094e))) (q (q (w 0x147c4d185bf1d92 0x253c04c83408687 0xd0c13189e90dda 0x268c43380df0ef2) (w 0x16fc447851f1d92 0x157417d833513fa 0x148c087812713a6 0xbee087812713a6)) (q (w 0xaaa19ac3cd0ba9 0x8e418942ab87a2 0x16f419f850f03de 0xb1419a86751546) (w 0xaac2df85c100a6 0x7be1e885bf0eca 0x147c4da8f210e39 0x24409389d30a2e))))) (q (q (q (q (w 0xbec459888f01b2 0x1cc0b34335821e 0x23414e80b50f5e 0x1d8a039c3670326) (w 0x1cc0a080d5041a 0x1f2c1d385b507b2 0x8ec26d804d0f1e 0x2fe43a780df10ce)) (q (w 0x4043f7849d00a2 0x1de43b0813500ae 0x262406c83671c02 0x404423874313de) (w 0x219c02b8e3d11ae 0x1de43b080df026a 0x15942b985751c02 0x145c28f89b51346))) (q (q (w 0x2441b38989066a 0x7bc459888f01b2 0x43c09389d305f6 0xad42f640518aba) (w 0x35612c894e80e7 0x43c4e9852300a1 0x114c4a04051824e 0x49e3748946821f)) (q (w 0x425387c30339 0x2732093c321024e 0x15a44b54141875a 0x1b944b1416792be) (w 0x256a0cec0010327 0x1ba4086416782ce 0x7be3728662821b 0x10b41a9802b024d)))) (q (q (q (w 0x141c0ad819d03de 0x49e2ae851b00a2 0x4340cec6e51399 0x49c0b380010642) (w 0x26ba086c0510a36 0x7f2093c9eb0ad2 0x129c19241ef86de 0x25b41a9802b13c6)) (q (w 0x1c0c28380e702b6 0x25b20fec0510aba 0x15740fe80e7085a 0x146c0bd41fd80a2) (w 0x7f443c88931d6a 0x5ee028855d0d96 0x95a0b3c51b02cd 0x49e00081270642))) (q (q (w 0x5de20f842502ed 0x5ec0b3851b024d 0xeb2086c10d00a2 0x4093c9cd0642) (w 0x144086816792be 0x15746fa8968821b 0x128465f850a82f7 0x209c35887810946)) (q (w 0x7f63098a651276 0x7f44f48fb904f9 0x235c45081bb0d22 0x34e415288e70d0a) (w 0x39e4369817909be 0x1bec7cb86690712 0x277c28c89a3076e 0x15740bd89df0406)))))) (q (q (q (q (w 0x5e6028896913a6 0x1f8c16c817d1741 0x2f5c37c840f1422 0x29bc33788fb193e) (w 0x1de454284df0aba 0x9c4d1805f026a 0x268a0bdc05112d2 0x277c28c817d9f02)) (q (w 0x22cc0e380d902f6 0x43444789d302f2 0x305416c851482f3 0x1be42078a1104ba) (w 0x19bc47d8c9f17ae 0x5e4161417b89be 0x87c2f04179821a 0x95e028896903fb))) (q (q (w 0x7f212ec21f129d 0x144086896902f2 0x5e418589fc82f3 0x3d220bcc10d0aba) (w 0x82c17f88671efe 0x277c0fe86e9129e 0x3842ae835314de 0x15ac4598389111e)) (q (w 0x25a44e98179136a 0x32b213ec051021a 0xa761a988e703ae 0x15ac459827d13fa) (w 0x274c2ae8179136a 0x5e6086805112d2 0x5fa13ecbd313f5 0x3e7c03d83751dfe)))) (w 0x16077800503d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(2,552187756300540664209925611653),(3,14631420108),(5,139103322218702),(6,121),(7,9798992004),(8,227799103071303192964608630789),(9,136896043286568),(10,1144053407936053374),(11,64684910501922991736430617),(12,139103321989175),(13,13171430178925127639065),(14,100609676443681),(16,139103321989303),(17,40546241087151246336802813209815195689),(18,2799066147986894791331911963036175998576132229),(19,15369674953),(20,5172628536712198137781129888325673),(21,76473745600619275146928169),(22,66800826248541567678816308),(24,4638892586826274743027346898052912275341615145),(25,127008962355252),(28,9408979022452780163255),(30,9335097462319832473640),(31,76473007712841930940940328),(32,126455045546025),(33,1130498624762978356),(34,569519521387309359252769136775),(35,1148557009576796375),(36,126458199982134),(39,8701401335782853755795872046882841),(40,968339896823980085),(41,9150598493086072537208),(42,18135842833758628912242693),(48,178283314408939000453610389508),(49,5030552625516973389041000359534712),(50,8449410521610939695156),(51,9335047910076594757686),(52,9408708775686329049233),(53,1148555359906357420),(54,7379382251952721133609),(55,900803498022608937),(56,139654687866935),(57,53498103757207935801098269),(58,1207024624592855044),(59,99139185689483229163495449),(60,1008893188150665249),(65,1139532215585316948),(67,631418941350814072843887886470),(68,20771337619650504671431755893536186393),(69,9150296712871999447073),(71,73752592532275843491405957),(72,9150287705672744706081),(73,8301741978034784763944),(75,8560320669634796781608),(76,1148557007630295197),(77,623990696393653794982947364905),(78,1531271707766267924),(79,1139537714687410369),(83,107599010095646717134938185),(85,140202162356383),(86,106115556941876),(87,1117010363855863905),(89,1753143),(92,1116993320955412532),(94,12483698833),(95,31133566511757490439618580),(96,1139534412393979956),(97,9408879935012694573097),(98,77078171616883458881953831),(99,116560447201364),(100,896320791733747847),(101,75264044950195159594098772),(102,968361341596360756),(106,1116976828280913960),(107,8052809885368284702762095335383058),(109,16980582614),(111,84627943648315083336130577),(114,74962108724259270552780816),(115,1148557009912299735),(116,9408879932815282020528),(117,117107988783156),(118,136354878374008),(120,117108525670452),(121,117107988668468),(122,6896623451315922887678103935950873),(123,1032479775496354295908254785561),(124,1071983720276959437),(125,864774699728248856),(126,229253879308365),(128,14647012049144898576388),(129,14351864157159685283844),(130,1130533264211607716),(134,75263897380713178826776629),(135,116560447340628),(137,15638011944),(138,8322211925),(139,136347965464663),(141,1117015317967151224),(143,76473708540442960900825118),(144,12544222867120810532889),(145,8191322758109539328135),(147,1121522766086414432),(148,3579051189256885346329),(149,74961924243313238510051448),(151,139104932773974),(155,139654620520513),(156,12281348136),(160,126458871070816),(161,2150128559605231334346751075393563),(163,923344037020311688),(164,136902620020800),(165,1148544913673625790),(169,69822218365786768201179268),(170,75566055071188231870718099),(171,9408960992110009835679),(172,139104865665144),(173,136894969610304),(174,1148555909259911376),(175,1130529414310109317),(176,13134568225872584286281),(177,1013431975707943069),(179,136904230830144),(180,567042432382932494873013756052),(183,864791192537112630),(184,1148557008569966644),(185,1491011),(186,2072663),(187,17614360255191490793514664174337335317),(188,76472823200327808001482805),(189,3434659167539753039411758749189536231920672788),(190,5030532793992829486703964925927444),(192,89464237222577361268318233),(193,9408979015306558734536),(194,71334556403085101264928918),(200,9408979006508586500253),(201,126456723136576),(203,75868544803030767591923753),(204,591788537418144567137638875270),(205,1117016417075396692),(206,126458870620256),(207,1148541613729366175),(209,42041886241352910198979972898488655897),(211,140204712763444),(213,3136252754899148898312),(216,127008761045032),(217,631425893781144560574555177012),(218,1040457422299570340),(223,136896043286552),(224,3210116292387920879638),(226,510087820219872651512143593616),(228,16711688264),(233,11879686184),(234,16710533160),(235,9408956492909435781240),(240,8486213898726302490647),(241,7563957790077264994440),(247,11363757328498583478292),(248,5172628536712198101752331728429097),(249,413502501191725629286950051862),(251,1008927826794635420),(252,42374172960366318783549057588778967048),(254,1116998818983772200),(255,16711360564),(258,32644834507252272698957829),(259,15638241320),(260,1139538262832316561),(261,106115691372716),(262,15638257704),(263,125905692565544),(264,125905154768936),(265,8301904132362797957277),(266,16711606312),(267,123709689569484),(269,8560320694376492990597),(270,774709854475821097),(271,12953509928),(272,1026915284114505769),(273,1026911433608568873),(274,9408979022452444356765),(276,7674638256168252833927),(278,30528513220547232219209748),(280,2150190453584585897409895756611588),(281,25692367184212596241932305),(282,70126147101307335890804776),(283,1148544913673560104),(284,127005875298344),(285,11879456808),(287,7379409281793667956759),(288,1148547661311893680),(289,1035923583015108649),(290,1071980420131061933),(291,864791194214244393),(292,9408852907918982635677),(293,1148555359906554015),(295,10921224683490514436137),(296,1148557007630352436),(297,84628386424210550335725593),(298,257506036793989633953746829320),(299,74961333488081833554255912),(300,12282175528),(301,1008906380478259254),(302,1116998818513469480),(303,11879620648),(304,136351656640615),(305,1148544913673740328),(306,1148545463832207564),(307,1116998272919207977),(308,250085952787394322802864758806),(311,140201625485471),(312,1121522766085619752),(313,250091696365773224897927086088),(314,126457260597391),(315,12483674284),(317,1878058225996537901),(318,1135043460572635256),(319,881501563393400291938766487556),(320,139644487000129),(321,1148557009174061108),(323,1148544913002471464),(324,255037713018322819097787834388),(326,73753035317191155002253518),(330,59542991199769006644076564),(331,8707732500884695056524),(332,10268082216),(333,257506036793998641153001570312),(334,631425893744210536182265913464),(335,1130524467044843668),(336,1148541614467678398),(337,77076658808251026444042385),(339,9003029041897000099892),(340,71333117390389973095686205),(341,1116976274834104361),(342,76473745600614878980382772),(344,131402243891334),(345,1783485376896278532),(350,14610298719827592028177),(352,1265580221278101524),(353,1116992773346992169),(354,139103322087612),(355,1148557008570081332),(356,3136216737647471829014),(357,30528513220557678989090836),(358,41874982203579478041259938027341488264),(361,42374172972746327403024976074647937065),(362,1387177408666705940),(365,12282388532),(366,1148544913942257870),(367,140202430881951),(369,959367336615452819),(370,837769598262722613),(371,138546787024920),(372,1139532216055480524),(373,8449599695888791609477),(374,69219120722232883017269396),(375,9408884439712303341608),(376,11363757328497979400217),(377,16980295766),(378,267426484283608800525944266793),(379,103915459944500),(380,1148557007093473463),(382,9002857882567748780084),(383,1139516821348786321),(385,19647073881740212246355976),(386,8302025744948516872349),(387,76472491059876182766100630),(388,127008962437172),(389,77078356169947575217725560),(392,1116958684057600024),(394,12953509940),(395,77078356169944822545580135),(396,12282175540),(397,16980549684),(398,25691887514808089223266312),(401,1117010913141620760),(404,30528956027997586175893521),(405,12953264180),(406,344406965955945976841462299987487977119797),(407,25579100035155912076451119256542970342274922618920),(408,16443416628),(409,16443547700),(411,77077323035185857372086429),(413,614087172684868074007274266649),(414,7084401006900166230069),(419,1148544913941995703),(420,139100906020916),(426,9335151503865624060082),(438,11363433064927097757716),(445,1135012671898484789),(447,139100905775156),(448,139100905906228),(449,139101174472756),(451,77078024029469556937703596),(453,134698496884788),(454,77078356169957470822301816),(457,1135011021691519029),(458,1135012671898640437),(459,1116998818513469492),(460,954848893110493205),(461,68916667879307815548166169),(464,140204712501300),(465,16712015912),(472,1148557007630098484),(475,1139548158973976733),(487,9408879935014238224577),(495,1531345376119529545),(497,37782510914142568894898198),(500,2109551357672841624852033526038545),(515,981897982155620454),(521,954875284611965060),(522,1026932878649892996),(523,1026937276696404100),(526,36890438121090861197796418195944579080),(534,16711688232),(535,138555176222816),(536,99135754491495030840303621),(540,9408879933364500881543),(543,1035941177416278150),(547,1071986468787331217),(552,71939794170730649035915316),(554,9335169517714041675896),(555,7084369465202650300469),(556,1121501866774675520),(560,1148544913673625793),(561,1148541614803247264),(567,136903559790678),(570,1139542110049198132),(571,1387164214124421140),(573,1121519466812538935),(574,1139536614906896436),(577,245448422574926069058695310666755232196014489836134421),(578,7932955736241568268441),(595,3726625148993387438105),(596,12952436776),(600,7637807818416556556438),(607,139102919041076),(619,3394583733124747919368),(628,76473007717344430653481012),(629,564561109960881122918252380185),(645,10330505466592283009046),(666,864795044049289269),(669,9335065901383682261044),(670,8264825944947502260245),(675,77078356052838589326934068),(676,864796144030818462),(678,8412152194057900466201),(683,9408979010358151995444),(716,9408623198495705374772),(721,9408979024649319809076),(724,16644751446),(728,8560329705974398378119),(729,9408911461860494532791),(733,1148541614467506348),(738,9408979012006949871668),(746,7084410015748688412725),(748,139102986395700),(749,16711606324),(750,3394583744670089814024),(752,136351656697976),(756,99135754491495030840434713),(757,139102986289204),(764,15436906723),(766,37782916828106975731023932),(769,9335174023512558469308),(773,1062977070777794724),(776,5111711971772292256281481385705525),(780,1013431426018943109),(781,9335083923479846879284),(797,37782658488106155097006109),(804,2213847996669773422614),(808,140204511338671),(809,67103315957858958371430554),(813,9335047910077265846336),(815,1144040756035199041),(816,1148538315798208669),(817,116556286443604),(819,12544348975607361216585),(829,10330505473189151449105),(832,62870636653085369849487502),(833,1135037413527748780),(834,12953534641),(851,15385039450175940304921),(859,37781330178395118065860628),(860,1044961021390094500),(871,136903559659575),(874,136903559659584),(877,136902150914072),(890,130857454641328),(902,1116958684795822145),(904,1099008066954502308),(909,139104060407996),(910,693321382779867144933582512148),(931,229254349103124),(932,32038895664264827462058000),(933,1787965337157812228),(936,8117504253867792375965),(939,56829324605287432133439569433671221335),(942,3547445),(943,1148541614735728785),(945,136354877923448),(948,140203236532443),(949,139654621216888),(951,3481873),(952,3514641),(953,1013431975707664541),(954,1387177410411536413),(959,3514649),(960,3547417),(962,3416349),(963,2793757),(964,3514653),(965,3547421),(966,3383583),(968,126457260007496),(971,402911604467305548626650698080924291088388),(972,262474118076966323544475885574),(973,9335083942172886859828),(976,1148555359033942175),(977,3481897),(980,12819341489),(982,1783483730447679532),(985,1117012568382709880),(988,89464237222577360865640456),(993,126454038192152),(995,140200551833772),(998,89466598545441380863647761),(1001,126456722620471),(1002,13134536690777708732457),(1005,7181353014),(1010,3481929),(1011,1387177408263856153),(1013,614088385706351322237361725527),(1020,138552828133500),(1023,117658012811350),(1024,113260906135695),(1029,9408979019155319357629),(1030,119688268305299409180672066),(1031,9408663734191759081622),(1033,14362550358),(1036,3514721),(1039,3416421),(1040,14362001472),(1041,3481957),(1045,136354877866071),(1047,16644882519),(1056,84628386289094863456772113),(1060,3578961113414436593686),(1068,117112150016204),(1082,1148536115432775837),(1093,10330559516384881221654),(1100,1265580220472336404),(1104,1117012568181407864),(1118,16711688244),(1134,1148524020469325969),(1135,139103590383803),(1139,139101979811997),(1142,1139548157161881652),(1143,125907840344240),(1144,1139536613296578748),(1145,77077581316609641717039261),(1149,139103590424753),(1153,257515709381291294091886379016),(1161,1589817402068475933),(1170,8191322758108935544991),(1171,1135033558458220641),(1174,138553901154359),(1175,107606942294677603507314729),(1176,89464347903039054343864345),(1178,139650191573095),(1179,9408879935014238273736),(1181,9150634525732254580777),(1195,1148557007966085293),(1202,68725181423645),(1223,1139540462392541341),(1225,1144050653183541345),(1231,1265562078530674713),(1267,10330505479785952755729),(1272,1148541614802854033),(1274,1148544913673478303),(1281,28412966809682178847457288),(1282,154485410668564),(1283,1387155418501259289),(1284,3383639),(1288,1031444175731146949),(1289,1148555358362935455),(1290,140203706269907),(1291,140202833731774),(1295,1387177408263987241),(1296,981885336094474395),(1297,126456656355462),(1298,84120693112872),(1301,1067469668241670228),(1306,65976335400984),(1311,1148557009576755388),(1312,9150310206077084893214),(1313,27807507699133690547486740),(1314,37782510914143669815861273),(1317,123705326469192),(1319,140204511649982),(1321,1144024263025033281),(1322,3416405),(1325,1035941177416278183),(1330,13134568225872583925796),(1334,869299194304897169),(1335,139103590645948),(1337,139104663568468),(1338,262470492037476332793191841836),(1343,17047683159),(1344,140204712902846),(1345,105015844151461),(1346,3416373),(1348,139101979771037),(1350,1535774206540029981),(1352,1607840598483181641),(1353,127007486189734),(1354,99135754568056224505602065),(1356,3514709),(1363,703187724824897537175839735820),(1364,1531279404348022804),(1365,1121512861085368344),(1368,1121512861085384728),(1374,711652310518341665),(1376,1030041071399455274237604077588),(1377,8781695134059420057773),(1378,127008962699471),(1381,126458870366295),(1382,1139531116677685405),(1384,139100905914525),(1386,2150158270771006118234128973406212),(1387,229254349103172),(1389,9224471039422762541239),(1392,1589824000480419869),(1394,864774699862466584),(1397,1144037460855496728),(1398,1121514514916573208),(1402,8412616123095850721344),(1403,864791192402665526),(1406,89464347903039054343880729),(1408,130857454665901),(1410,89464237222577360865640473),(1414,6715317487940734992405),(1422,2924873),(1429,169880721203220),(1430,3726656680787848798228),(1437,8412616117598292582454),(1438,1135017063770292289),(1441,10921215611965601529864),(1443,1139538264443338916),(1459,1135044003617046582),(1461,864776896871931929),(1462,138550679928919),(1463,1135012667737473121),(1467,154487558414356),(1469,229261395591253),(1472,3579060201952221798408),(1473,140204713033918),(1476,1008923972664475713),(1479,77077544414117043620905126),(1480,9150553435095270719608),(1483,106115557081245),(1485,1148538315932745878),(1486,71335183677961896652873934),(1487,1139547059529613432),(1496,139105000005820),(1498,9408911461310067622054),(1499,140204511650014),(1500,257515709381282286892631638024),(1501,127008962560166),(1505,89464237222577361335427080),(1508,869299194304913553),(1509,123158188253309),(1516,1148539962448511135),(1519,102762421323924269040902169),(1520,1265562078530797588),(1521,27808430103891370167140360),(1522,3579051193653321211912),(1530,1148557007630352543),(1532,10330559504839942021139),(1534,77078356169944825700270200),(1535,27808430045344575414018068),(1539,140204712829133),(1540,57728237199601030846922760),(1544,62871559003799854209179781),(1547,1148557009576493229),(1555,3726625148993387438100),(1566,1148557007630295199),(1567,84628017435291377369079833),(1572,1117015861279785025),(1575,140203236507838),(1579,9003002018100078477460),(1581,99135754491495030974652441),(1593,139654621298785),(1594,1148545463832068262),(1600,122608969900183),(1602,139654620708919),(1603,7932955736241568268447),(1605,9150598491986426708088),(1606,140204712845519),(1611,140204712960220),(1615,139105000005852),(1617,1044962122311065775),(1622,140202632290476),(1624,136354877866039),(1626,999917329072046230),(1627,9335169515514481582200),(1628,126456051720246),(1630,1135023660840157249),(1634,5679688767732671858479633814249497),(1638,1144014367420325942),(1643,140203236270257),(1644,1878056576125411401),(1646,8301967182756440096913),(1652,18135842811238431282331656),(1658,12544240884268099248148),(1661,2213847997219260776468),(1662,27808430103891370167156756),(1663,3579051193653321211926),(1664,1121522216464916676),(1665,1121521664493649974),(1670,140202632265903),(1679,1387155418836803613),(1681,1139540462862344349),(1682,3209972179399069605907),(1683,1008921229388414992),(1685,140201625632927),(1693,140202632405182),(1694,8302034753246813757597),(1698,140204712960188),(1699,136353804124215),(1701,1135044003617234996),(1707,27808430090378922017587208),(1710,16644751542),(1716,7563957791726800871560),(1717,1013431975707672733),(1720,1148557005885464733),(1721,8080543201829485658269),(1726,128108607766600),(1729,9335169517714511872120),(1730,31133418915280303409061913),(1735,10330568530181138620424),(1737,1148544913942175945),(1738,117106042126360),(1743,140204712976574),(1755,544759510679549850211432243333),(1764,1139538264443191472),(1765,626471413061271037147977580700),(1771,140201625657503),(1772,116010960257179),(1773,8707908163811694452869),(1780,10330316306611035054088),(1782,84627943648308485461057558),(1783,1531332181376016404),(1791,954875284611965077),(1792,1878047777884643353),(1796,8302034749398522790045),(1805,8117414157133615939717),(1807,140203236565190),(1809,1387177408666705956),(1810,1337624618693206057),(1813,1121501864626929704),(1814,1148555358832697527),(1818,26296350433634148407255060),(1822,1013431976714297489),(1829,140202632208556),(1832,140202632143007),(1835,6715299436706505596949),(1848,105015642783903),(1851,9150233644879191466009),(1855,71334740861516989099909265),(1869,9150409306713055330424),(1870,9150287705672744869909),(1873,9371648634557662142485),(1875,9150598491985956544632),(1877,136351656640599),(1883,9408956492908697215096),(1889,1148545463832027319),(1891,125907840344228),(1892,1013431976714281105),(1896,1116998269227999352),(1897,140204712665277),(1899,9408956494009484279928),(1900,8265145769249046364316),(1901,99135754595081671299113028),(1903,2398315440155648008200),(1908,9150233644881338966041),(1914,30527775260712291088408584),(1915,126454038454296),(1916,1135043453593067585),(1917,1144050653183541313),(1926,139652339515518),(1930,140202430939295),(1934,26296350424615404213313556),(1938,15436529751),(1942,109963377434696),(1944,140204712779966),(1945,631418941461494533986939224198),(1947,1130507972356915350),(1949,1121501870600020032),(1951,126456722808896),(1952,1139547607807819828),(1954,1878056573507805204),(1956,10330613552982870097937),(1959,1117015861414002753),(1963,4219219100147671792618166002262152),(1966,1116998820728602711),(1974,8486511133003174191143),(1976,1121513418626170952),(1980,131407143190700),(1984,30528070408617470642561044),(1985,1143997874745909272),(1989,1121512868937465940),(1992,1121512868400496694),(1993,136347764326487),(1994,26297272793355832021737497),(1997,1044962121103048879),(2004,9261305960982004490390),(2005,9335169515514951745656),(2007,1144019866924884055),(2019,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755667 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee086817904f9 0x982077c70919d1 0xa1c0bfc9e9043e 0x1444b4807b13fa) (w 0x324799427d821a 0x38b41a38cb50d82 0xbac16183b51722 0x88c14b40c98a32)) (q (w 0x22840428679011e 0x1cac35a86fd0d1a 0x2244a783b51c5a 0x32b41c280c913be) (w 0x14644d1888f13de 0x2812042c87511ae 0xbb406781350e12 0x26d428c89a300be))) (q (q (w 0x235c0dd855d0ad2 0x22cc028896910ea 0x1e8c3cb408f8ade 0x240c3be803502ee) (w 0x80c02f850b04d2 0x1e5a064c0d101ba 0x88e10189891c4a 0x5dc5328b1d18b5)) (q (w 0x1c2406481070446 0x3bc06e80d10e0a 0x23c4ef82030112 0x15842b6898913de) (w 0x26d428c89a300be 0x21d446b81bb0ad2 0x15bc459805112d2 0x2dc01b806c811f)))) (q (q (q (w 0xb5c00281470102 0x12dc260886703d2 0x75c2e485cf011e 0x1444b48875010a) (w 0x223c13e85191346 0x1ec4fe856f1166 0x5e44fd8569136a 0x16086855d13a6)) (q (w 0x1a1c1328cd70de9 0x189c31689e9006f 0x9f428c89a3000a 0x15a44da807b13fa) (w 0x274c4b4817913f6 0x253a002c051021a 0x10c200cc0190042 0x39fc433402187f6))) (q (q (w 0x1ee12b89fc80db 0x1403d823702fd 0x66a03dc05112d2 0x644fd88b30aea) (w 0x216002805112d2 0x23e0a886530585 0x8ac15c81010535 0x113420f880d14ea)) (q (w 0x1f940f782d50042 0x1c743bc877d150a 0x228404788d7036e 0x3b2425b84c710ce) (w 0x27bc2ae81631a7a 0x223c070805f1312 0x145c4da85710ac6 0x18b400c89fb010a))))) (q (q (q (q (w 0x25a428f89a300f6 0x27f2010c00500a2 0x27a401085bf0dca 0xfcc6ed4021800a) (w 0x106c0aa8449001e 0xc3407a85150d6a 0x1a1413b82130ce6 0x1df46b98a550fca)) (q (w 0x1c742d88ca30ef2 0x235c37481b7129e 0x12dc43384e5011e 0x58c69e8ec91142) (w 0x17dc31b80e100be 0x277c56282dd13fa 0x223c28b89b5094e 0x86c0a940c99346))) (q (q (w 0x93435a81fb06b6 0x1df452a87a301ea 0x89c0db871d0ef2 0x2eec10582e110ce) (w 0xad4167868505ae 0x1acc4a7850d172e 0x3e433886e90d16 0x170402988d7099e)) (q (w 0xb744fe80c90b6e 0x8456286370bee 0x26d407084a713be 0x1ec02f80850a2e) (w 0x25a4447851f1346 0x148400280510aba 0x64c4b64005800a 0x1409683228043)))) (q (q (q (w 0xa7418f876a80f7 0x27ec03d856b1166 0x1444b480050aba 0x15a4188407b93a6) (w 0x4b428389d300f6 0x148c002407b800a 0xce479d407b80f6 0x14096807b037e)) (q (w 0x15c5f2400580a2 0x7f44fe405187f6 0x1a03dc17f050e 0x1792042c5930b02) (w 0xc2a064c0a9031e 0x27ec077cc8d1f56 0x15144b4873f18e6 0x47a07ac9d300f6))) (q (q (w 0x62c52140f984a6 0x5b2086c0d906ce 0x179405284f10f0e 0x235c5fc8061021a) (w 0x4407c894f187a 0x1de44458135005e 0x3bc4da8ae10e8e 0x36439f8c7313f6)) (q (w 0x7444c4800506ce 0x27ea008c44312d2 0xbe39f8c730322 0x223c07a80111166) (w 0x4603d896913a6 0x1865e483b30585 0x315c1db80250829 0x1b4c1c48a6f1a46)))))) (q (q (q (q (q (w 0xc1a012c8e70b2a 0x1ee16183b3024a 0x3d244a7806910cd 0x1d8a034c0e104a6) (w 0x2a140bd857f0256 0x27f402f81350ef2 0x3e044ef40a581de 0x51456a40a5814a)) (q (w 0x33a40b5816d0402 0x1de4542836d0f0a 0xa5a07ac0d9026a 0x2e4413b821900fa) (w 0x237c7d581850d22 0x137c33786af14de 0x1a9c4ef407d85ae 0x219c07a835d00fa))) (q (q (w 0x12dc25e84b90982 0x16b437485e5129e 0x3bc4fe80a511ae 0x1de44c489ef000a) (w 0x17c09a8781103a 0x26d203ec0d9038e 0x1de4002807d0e8e 0x3640e3805f026a)) (q (w 0x1f43f389fa80fb 0x17c09a8779150a 0x1f606c81c71346 0x1acc3a384d91581) (w 0x296326866f11f6 0x26d40528b2d13bd 0x1f406c80050a32 0x274c00888b312d2)))) (q (q (q (w 0x19cc65640f9911e 0x193447786b303ae 0x80c59582f0821b 0x136416b810d13be) (w 0x1d1c3bc8f4910ce 0x1cc44fe8519136a 0x25a403e80f913f6 0x3644e98011000a)) (q (w 0x44155888f1166 0x277c0dd817c80fb 0x165453788d7019e 0x223c1c4807b004a) (w 0x25a403e801113a6 0x1a8c2c98022804b 0x1a345088b9d000e 0x38b439586bd0dfa))) (q (q (w 0x32b433982c3076a 0x8e36b807d0022 0x102425b84c100d9 0x75c2f285930ce2) (w 0x268c00280230b42 0x1f443a88d70376 0x1e0440e89d3111e 0x8c23b89de8047)) (q (w 0x17c09a8779150a 0x235c0dd80111346 0x1f439889fd10ea 0x34ea036c9d3111e) (w 0x296c79b40f98b9e 0x47e1da8cb51c5a 0x47c0eb85c902d1 0x253c1da834701f2))))) (q (q (q (q (w 0x8c28580ff0212 0x235c0dd89a30022 0x274c447807d10ea 0x1d2c01a844c8047) (w 0x9ec3a487ad0982 0x388c0c08bc3160a 0x1df454287a30fca 0x18cc101805f0ef2)) (q (w 0x2a40c685e4806b 0x2f0c3d287711032 0x16940bb40a98982 0x2a5422685e507ee) (w 0x1e8c3f288190f2e 0xaf471187bb0f7a 0x6ec02f84c10152 0x224319820301a2))) (q (q (w 0x2a606e8101020e 0x23cc3288fa91275 0x219c16b8a6d172e 0xd428580ff0152) (w 0x277c044894f076a 0x33c06e80d10046 0x21d446b81bb00da 0x944fd873113fa)) (q (w 0x444c489ef000a 0x223c4e989a300fa 0x2ddc38e402392d2 0x8e0118544804b) (w 0x32dc4da8c970675 0x31cc4fd8c8d01de 0x268c01183d10e7e 0x1f400889d3111e)))) (q (q (q (w 0x7a47ab82fe8047 0x1344a784d905ae 0x3d2409a825310ce 0x277c0dd8f450ef2) (w 0x1403d80a511ae 0x14644da80e112d2 0x274c008807d0046 0x143a34035911e)) (q (w 0xb5c086406d81c2 0x1de47a4886709b2 0x3432036c0e100da 0x2e5c1da814703ae) (w 0x1a44a78867009a 0x1de40848f49026a 0x1b44ef8f4507c6 0x27f443a88d70376))) (q (q (w 0x38401a89fb0e62 0x223c4b48519136a 0x8c03e801113a6 0x441e8802e8023) (w 0x464e9807d0046 0x8e4338fc71bd1 0xbe4928617190d 0x249436380410625)) (q (w 0x134049403584ea 0x8c084807f0262 0x2cac4da404191ae 0x1406c87e70a2e) (w 0x444b4801913f6 0x1046564069911e 0x32142df8875133e 0x22cc28b89b501c2))))))) (q (q (q (q (q (q (w 0x25a4447800500d2 0xac422340418022 0x972034c229016e 0x4428f89690082) (w 0x42036c2c30083 0xd1c014407b8a2e 0xa2c35c402993fa 0xd413b8007005e)) (q (w 0xd342a88a211bb2 0x33740d281a90726 0x17041d980610bea 0x219c46b84db05ae) (w 0x19ec07f81ad035e 0x1d1c3bc8ded0e3a 0x25a400c800502ca 0x277c070806d0022))) (q (q (w 0x268c03d89b5094e 0xd2017c041111e 0x1dcc0d488a1158a 0x17041d98125011e) (w 0x26d425389df00da 0x10444789a300f6 0x25a401788b303da 0x2ddc011407d8022)) (q (w 0x26d407080050146 0x1f446b888f00f6 0x22656287628047 0x7b4338808100d1) (w 0x3a9a034c2d709b6 0x1a40298ec90112 0x444b4802310ce 0x1ec4da84a713be)))) (q (q (q (w 0x22cc020888f1346 0x277c014807d005e 0x1b403d89b5094e 0x25a4008888f1346) (w 0x8e008851f0082 0x392014c19b0021 0x360c3bc84c701be 0x145c4da803f1c02)) (q (w 0x223c01180110cde 0x3b2017c2071346 0x1ccc4fe82630b76 0x27ec1bd807b046a) (w 0xf440088207005e 0xbe01188b306ce 0x223c4d18a8d17bd 0x22cc01789df0052))) (q (q (w 0xfa014c023000a 0x3a9a017c58f0a2e 0x3b2411d86b10d1a 0x37c2df886709b6) (w 0x1d1c399877913fa 0x27ec03d89b501c2 0x440028207005e 0xa44d1888f0046)) (q (w 0xfe45f0832e805f 0x1428b89b501c2 0xfe0118011111e 0x17f475386690481) (w 0x136c764823b0c52 0x16fc131886713d2 0x1ccc3bc89fd01be 0x1ec4da83f91c02))))) (q (q (q (q (w 0x277c01f89fb06d2 0x440028029005e 0xa64d1888f0046 0x145c012c0251369) (w 0x14459809101b2 0x223c01480230022 0x145c19689b4805f 0xbc01180110b1e)) (q (w 0x1c56282d2807f 0x9247288bd910ce 0x22c0e685bf1ad6 0x944ef89fd035a) (w 0x26d407084a70e66 0xbc01f89fb00f6 0x4400289a30052 0x4428f888f0046))) (q (q (w 0x8e01a81a88023 0x3212012ca250021 0x277a014c9b501de 0x38c04f802f984e) (w 0x268c459802909da 0x141c6ca402992d2 0xda01ac011025a 0x1cc44ef89fd0c6e)) (q (w 0x27ec01a89b50c76 0x253c07680250052 0x274c4b489a31166 0x148c4b48011063e) (w 0x3bc63940298022 0xa477c802907a2 0x12e476d403f93a6 0x4465880d48083)))) (q (q (q (w 0x2d4352860a80a7 0x219c001803b043a 0x121426088010486 0xb8424784970bca) (w 0x9dc5fe85a10236 0x143e38e4b00d6 0x30f464686f70022 0x228201dcc970cde)) (q (w 0x2ec13a84891736 0x3241ec40698162 0x1ae15f84c100ba 0x219c09e813f00d1) (w 0xec142829100d6 0x325c6a288d70a6a 0x72c1e88c8d187a 0x32c44a78119026e))) (q (q (w 0xb2c4ef8ae10022 0x14c3a3876d0f96 0xd9c4e989a3000a 0xfc4da80e30052) (w 0xa44e98ef91166 0xe7403986f48077 0x1a1c6cf89b5071a 0x72c01d813701de)) (q (w 0x3be401488b313a6 0xec10689d30052 0x274c09b8028807f 0x60c071802e80a7) (w 0x22cc02980ef136a 0x3be401f803b1346 0x44291802913a6 0x25a418f82608053)))))) (q (q (q (q (q (w 0xa2017c9e90022 0xa72014c0110a4e 0xb3201dcc8d196e 0x78c0eb8cad070a) (w 0x147401d81e505ae 0xba01fc13f0276 0xc5c4fd4053826e 0xbc4f480290e7e)) (q (w 0x4429189d300a6 0x2a243d486f4805f 0x3be43438d9f071a 0x941068029026e) (w 0xc2012c02f13a6 0x44002850719b2 0xc64e989a3004a 0xa418f803b0ed5))) (q (q (w 0xfc433403b8022 0xdc31b89df0652 0xd44da873113fa 0x44014802f000a) (w 0x944b4803b13f6 0x27ea012c9a313a6 0x277c639873f0306 0xbc01a89b50062)) (q (w 0x148c01283d113a6 0x4600885270022 0x355a011c1250045 0x132c32d402581c2) (w 0x8ec10486b31b96 0xd7442a86690e36 0x208c5038a9502c2 0x2024402875d0fca)))) (q (q (q (w 0x256c0708af519ea 0x21e44b0851b0c52 0x141c21686cb02b6 0x2272014c5df0746) (w 0x82017c6690552 0xc60088001085a 0x1ef43058a991bdd 0xd740558a07041e)) (q (w 0x2ffc301866f1182 0x196c49c8b6b0052 0x323407380e1042a 0x10b443c896b12b6) (w 0x4e1d1851b0026 0x83c1ae82950c15 0xa607082350ce6 0x281c0b0802f10a9))) (q (q (w 0x1d744118a950eea 0x202440281fb0fc2 0x18a467a80bf01ee 0x74c014896115ea) (w 0x256452288c10156 0x258c715895b01c2 0x4009842d10f2 0x1162009c3a30a36)) (q (w 0x141c0188013085a 0x42009c011000a 0x129c4d7402f8a36 0xc600081bf13b2) (w 0x129c7c840358dda 0x4a445640379a06 0x26bc301835d0712 0x44f689270002))))) (q (q (q (q (w 0x1f0a01dc51b0dda 0xd401d803f8002 0x254a01ac51b0392 0x419089490dca) (w 0xd60088013006a 0xee4e584a71355 0x14e0008521024d 0x14a034c4a7128d)) (q (w 0x40108011006a 0x6ec7c040218022 0x1b67698602806b 0x1af437e828d0d65) (w 0x375c50982cf0ce6 0x1ce366864b0156 0x26bc4f58a4511a1 0x1bb45b3407b9292))) (q (q (w 0x6ec160813480fb 0x1bb44a088bf1cae 0x1b4039807b00fa 0x72402f80010642) (w 0x1a6034894080db 0xd64d680351191 0x1b401886ed006d 0x4c01786db0392)) (q (w 0x4402980110042 0x3840dd84d68063 0x11640ab895b1182 0x17c28382470a36) (w 0x84018895910f2 0x4e00880050026 0x8637680010cbd 0x8601082151999)))) (q (q (q (w 0x275c00085210339 0x26e2010c5210042 0x17c0e887390bba 0xc6529851b0042) (w 0x1a4406f8d270d51 0x160c3a380070ef2 0x19bc0d18ad10b2e 0x94454864b0c06)) (q (w 0x14844d5899900be 0xdc5e5842e806f 0xc44eb89ab0a7a 0x8429083d10a36) (w 0x2542018c52115d6 0x1ce4009403784b6 0x26e425389e280a7 0xbc029806d934e))) (q (q (w 0x4400980210062 0x148401d4053800a 0x1e4201dc0210062 0xbc036803b0002) (w 0x44010803100a6 0x3e0c010c013000a 0x440108aed0026 0x212405581e08043)) (q (w 0x25244d788ad0052 0x1b0c0228a228053 0x174c5fa803d012e 0x1752017cc8d0156) (w 0x97c30540318a92 0x3b64244848f1b92 0x13401780311502 0x31c3a38779026a)))))))) (q (q (q (q (q (q (q (w 0x1a3c56883990052 0x39c301866f1016 0x7442ef83d10002 0xa610a83a30a36) (w 0x1bb4017c73f13d5 0x410a8029006e 0x89445640298bbe 0x4243ae88d11a3e)) (q (w 0xfe467a8cfd1012 0x27644a489af01c2 0x21a018c1d1133a 0xd541728009023a) (w 0x19dc35984890b36 0x2ac112826d03a6 0x4244244009991a 0x25044648083114a))) (q (q (w 0x1d9c03a816c8077 0x16c0b081010f16 0x14400d8cff1012 0x2cec22b8cf5004a) (w 0x24fc45f80671136 0xec07086ed128e 0x8540b980310012 0xf443658c8d01ce)) (q (w 0x17e41d181d10bbe 0x1bb401b40098002 0x2401782150bbe 0x2628d80010052) (w 0x17a402084bd01e9 0x2074305806b07e6 0x7ec3b787e50f9e 0x33a43be877f0f02)))) (q (q (q (w 0x229402f862d026a 0x26544d789731192 0x1ef468f402983a2 0x4d402f88a3009e) (w 0xe6401487470ef2 0x180c337809906ba 0x17ec28d81d10002 0xc043ed81570c96)) (q (w 0x141c1e88009048e 0x17c2ee8cbc8053 0x146c0e88029167a 0x1a449f40298012) (w 0x146c00080310dda 0x4c01080290012 0xc600886cb000a 0x266a01ac0351329))) (q (q (w 0x13ac012805f165a 0x55c04c8399006a 0xa4004851b0062 0x1400880130042) (w 0x2cf439f809a8063 0x146c00480290062 0x1400880130042 0x429082708013)) (q (w 0x55c03c84d68053 0x14f4014824700be 0xf4429089ab1332 0x4c00280090a36) (w 0x21da004c0110042 0x2242014c215007e 0x93c30540318e7e 0x8242478313056a))))) (q (q (q (q (w 0xcf42878ed905c2 0x2643378e4b0f8e 0xc00f8198806b 0xa44104860b0826) (w 0x212c01a82850516 0x1f2c3b6879f00d6 0x21b40fa87471226 0x2641ae880b0732)) (q (w 0x220407386030cde 0x21fc316851b0bbe 0x21bc32580011112 0xa41238157157a) (w 0x1f5200fc03107a2 0xa400f88871522 0x2bb428d888110fe 0x1400980210012))) (q (q (w 0x14a400885250022 0x3e4c4e240058022 0x1ada008c0050013 0x4e00289c50216) (w 0x7e00286eb1389 0x177c2a1402193d2 0x146ae4029800a 0xc44fa8a7e8063)) (q (w 0x2714010802913a6 0x12c40e24029800a 0xecc16b8685029e 0x259408a403583b2) (w 0xc410f8968806f 0x35c1598aa68077 0x1dfc3c4805914ca 0x1ef467480551046)))) (q (q (q (w 0x36417883710f76 0x4410181c71a4a 0x223c00289c51312 0x2ba01ec03b13d2) (w 0x3fc12a403f800a 0x219c0e78059006a 0x33a2020c2b505ae 0x219c06781cf00b2)) (q (w 0x1ecc1ff8063053e 0x3c5475b8727010a 0x27f4686868f1bae 0xf9401f835d172e) (w 0x18ac44783b30082 0x76401389df0406 0x277c01e88b305c6 0xc40148969004e))) (q (q (w 0x182013c03b13d2 0x5340d08095172e 0x22cc60880631d36 0x136416b81dd006e) (w 0x20243c08f4910ce 0x9c4da80e10242 0xc41d980290076 0x144e2888f12d2)) (q (w 0x9c6be87ea804f 0x110c4b48005138a 0x27ea013c0310052 0x84a01bc01912ca) (w 0x2a4c30c403d9f36 0x53c74d830f1c36 0xf4342803507c2 0x27a46be80371166)))))) (q (q (q (q (q (w 0x135429589b5003e 0xecc01389d31482 0x62401484430062 0x361401d401f92d2) (w 0x7c46b888f13d2 0x9e00289a3138a 0xed45da81f313bd 0x45c4fe83cf0d0e)) (q (w 0x2e0420d86ef129e 0x268c013803b00be 0x223c0dd810b12d2 0x144e2801f11ae) (w 0xc47618992804f 0x44c010817513f6 0x9c00289c512d2 0x846be87eb0586))) (q (q (w 0x27144b480270886 0xdc43244027800a 0xde161803a806b 0x235c01ac10b0069) (w 0x27ec00289c5003e 0x25a401389d30032 0x287c3cc401f911e 0x14243dc81810846)) (q (w 0x2a1450487a31c46 0x17c3bc87770efa 0x29fc4e2403b8406 0x32045c7403d800a) (w 0x1bfc1c2823d101e 0xf9410986bd0d82 0x1a1c1da8727189e 0x7b401b8021007a)))) (q (q (q (w 0x274c4b4801f1166 0x335c53f401f804e 0x144e28021003e 0x118453f401f92d2) (w 0x144e2801f0042 0x7e4b4802713a6 0x7c77c800502b1 0x274c39f80088043)) (q (w 0x28fa004c005003e 0x4c46b40279ae2 0x162433083368027 0xb2439989b513fa) (w 0x144e2894f0222 0x441b48009111e 0x1ccc0084037803e 0x1dcc0cf403f803e))) (q (q (w 0xfc4fe4041878e 0x13e7048540808b 0x31d2028c4db03b6 0x8e434387691586) (w 0x74c37589e9041a 0x27f4377894f1c96 0x144e2801f0e66 0x14e2d080090022)) (q (w 0x19cc4f480770209 0x392c4fa87a10fca 0x277c0fd894f0efa 0x3bd476f8e35026a) (w 0x2714459809101b2 0x7c0088369000a 0x268c029805f0b42 0x2401f89fd111e))))) (q (q (q (q (w 0x144774803680ab 0xfc4fe80550082 0x2400f888f000a 0x6d44da40378b42) (w 0x2744ef81fb13d2 0x36477a8edf0dd6 0x253c7258a5500be 0x14c61f87790dde)) (q (w 0x1ccc4fe85a11346 0x7c01b888f11ae 0x1460088005138a 0xdc0458013111d) (w 0x2282009c011003e 0x285c39481970dfa 0xf645e1839d13be 0x16247648867057e))) (q (q (w 0x22cc00980e1136a 0x1dfc3d187cf00a2 0x1ccc61f89fd0efa 0x17c01b88d70116) (w 0x268c4e285a100a6 0xda4004888f000a 0x3bea009c01f0022 0x253c37589e913ea)) (q (w 0x36401a8e3511ae 0x144e288b30122 0x441b48009111e 0xbbc4a74037803e) (w 0x10844f486ef041a 0x1ccc50189fd0836 0xa446b808b0216 0x223c00289a3138a)))) (q (q (q (w 0x146009801f0022 0x27a401d8e1f13bd 0x1bbc501841b0842 0x235c045810b187e) (w 0x14401f89fd0052 0x268c00f89c513de 0x4c008888f000a 0xa8c64585408027)) (q (w 0x3fc0ef89f1078e 0x38d467d88d7129e 0x22cc04880d9006a 0x441b48005138a) (w 0x223c0098fc7003e 0xa6004803f13fa 0x7ac6b48ed7009d 0x8ec01f89fd0052))) (q (q (w 0x1347e3805f09b6 0x144d180090026 0x1046ae4009911e 0x22c78e40138b8e) (w 0x144e2801311ae 0x441b48037111e 0x11401089d3003e 0x8429589d28023)) (q (w 0x2400880e1136a 0x27147ae8009911e 0x9da008c969000a 0x325c4ab85f915b6) (w 0x2e0c7d588590d1e 0x301c37b8d9f1e62 0x29cc2ca80268027 0xbe47d5401f89da))))))) (q (q (q (q (q (q (w 0x4c3e38039182e 0x42009c4ed14e6 0x4600289c50e1a 0x8600482590061) (w 0x189c31b82f513bd 0x1a2435786b10cd2 0x282013c1f10042 0xa1403f86810452)) (q (w 0xa60c38611072a 0x2e7a01ace251785 0x25944da40138026 0xf400989fb0a5e) (w 0x274c00480051166 0x102009c0310022 0x24dc41540378b8e 0x17415f803513be))) (q (q (w 0xda44d18021138a 0x25a4002845513f6 0xf42318031063e 0x444e9801303ce) (w 0x4ec01440398012 0x136c3af88a10102 0xc7c231803910ce 0x1400481e708aa)) (q (w 0xc4009803d006e 0x412014c01113a6 0x1f2c0fd867316f6 0xd41ec83e913be) (w 0x8402e82bf037a 0x25a422a89fb06d2 0xdc46b8009063e 0x268c2c489b50aba)))) (q (q (q (w 0x1c9450b839d000a 0x392c3468b010c4e 0xc401e858d1dae 0x4c0148ea7098e) (w 0x9a01ac01113a6 0x392c01a886705a2 0x3a9c4da8ed7098e 0xa42ae85890b1a)) (q (w 0x268c0188013007a 0x4e010801113a6 0x864fd801912d1 0x274c00485390025) (w 0x1ffc44140098022 0x4e09789c68023 0x44b183211291 0xa63998012804f))) (q (q (w 0xc600480050da9 0x1400480130e7e 0x240148030806b 0x14b44dd4029800a) (w 0x1400489a9006a 0x2400286ce806b 0xe410a89428073 0x340201cc009000a)) (q (w 0x27c435e859f091e 0xee3d082df006e 0xec46581b90639 0x2724123823310be) (w 0x4b41cd805f0052 0xf4401c80e1025e 0x13b40188b8906d2 0x140048013006a))))) (q (q (q (q (w 0xa429b89968053 0x1400980311712 0x1406d40298012 0x85479240318012) (w 0xd600480290002 0x2d1a01cc0011e7d 0x3c9201dcc9f0d7a 0xf601480090002)) (q (w 0x9a01fc73f16d9 0x9e004803d0602 0xaa020c5311339 0x242ca898f0722) (w 0x1b9c014402b8cde 0xa43758026808b 0x1c603802e804f 0xf41e38d2b05be))) (q (q (w 0x402289ed004e 0xac017404d8012 0x23440858849115a 0xd401489d9009a) (w 0xae0048001004e 0x3bd4456801f005d 0x44f689af0056 0x17c022803d0012)) (q (w 0x9a015c027006a 0xaa017c0290502 0x2732015c0290dd6 0x2400089af0a5a) (w 0xae01486eb0056 0x3e52012c5750049 0x22b401b88d10372 0x2400089ed139a)))) (q (q (q (w 0x1cfc1b48045007a 0xac0148115004a 0x1bac01a802700be 0x1044d740258052) (w 0x301c59e402b8002 0xf1c16f8d2b000e 0xf40178531004e 0x2cf201ac0250012)) (q (w 0x8fc42488a3003e 0x940968531006a 0xbc0138029007a 0x1cfc3fc401f8012) (w 0x9c002801f0062 0x942988f70803f 0x2652017c01f0012 0x2400f802f1f16))) (q (q (w 0x1bac4ce401f804a 0xa401280090002 0x9429b8aca804b 0xa408a873f0002) (w 0x7e004801f004e 0x1400f86ef0021 0x9e3758010804b 0x9a014c005003e)) (q (w 0x240008889000a 0xa44a44005803e 0x1419380090002 0x3bda002c009004a) (w 0x174409140098002 0x160068004803f 0x85a012cacd0609 0x5d44ea4027899e)))))) (q (q (q (q (q (w 0x8e2e080228053 0x321a017c59105d1 0x5745db40319ce2 0xd616e84c70b86) (w 0x7fa012c58f0049 0x14153403d800a 0x11600284a88083 0x27ea026c00503a9)) (q (w 0x31ca027c00d0a36 0x145c4e94051858e 0x14028804e80a7 0x15628d800d00a6) (w 0xb1c4fe83150bc1 0x154027800d000a 0x13e0028055117a 0x15600689fb02b2))) (q (q (w 0x13c02a8d4b0025 0xd2446f405b800a 0x13c06d405d800a 0x220a027c05b00aa) (w 0x3444740559026 0x186398804e80b7 0xa62031c00d12d1 0x1cfc0274067800a)) (q (w 0x1a4254896880d3 0x145c002800d13a6 0x25a2035c00d138a 0x1bbc035406d808a) (w 0x1bf42e4872c80d7 0x27f409586870186 0xc0437689e900c2 0x14c00689c500d6)))) (q (q (q (w 0x14e377800d138a 0x344e285171891 0x344a780b9009e 0x27a4375800500a6) (w 0x34029894f0612 0x1418a4053800a 0x1ae28d805280c3 0x14c29680691375)) (q (w 0x1ac410406980d6 0x96a034c6ef00d2 0x14c034804f0a5a 0x1a445e8938809f) (w 0x13e0028053009e 0x1402785db00a5 0x14e00285da809f 0x1a600283d100a1))) (q (q (w 0x154034873f05cd 0xe0c4784055800a 0x223c195896880d3 0x1402a806b801a) (w 0x14035800d0e1a 0x27ec02889c480ab 0x25a4028c73f022a 0x1402789b5008a)) (q (w 0x26d41e8805080d7 0x146002800d009e 0x6ec43388dd11ad 0x23c42a24073839e) (w 0x1d600280ad009e 0x1df476387a31685 0x32b402c884103ae 0xad416b82cf10ce))))) (q (q (q (q (w 0x30243944077818a 0x75c43386fd00b2 0x43447784d90f66 0x21d446b810900ee) (w 0x140568073018a 0x1cc44fe85451a8e 0x1444b4807513f6 0x15409685df00d6)) (q (w 0x146006894f009e 0x4544fd82c71389 0x31cc002804f136a 0x1a202cc3d10e7e) (w 0xa244f44069800a 0x1e6c04f81fb0422 0x702035c005009e 0x32c2039c9c50222))) (q (q (w 0x1cc44fe80731b26 0x25a40e3806913f6 0x22cc02789b500b2 0x3402a894f00a2) (w 0x1ce44c871c80d3 0x268c03589fb008a 0x71c02c896900d2 0x4b402888b31d3a)) (q (w 0x253c02789b500aa 0x145554051801a 0x140278aaa80ab 0x224c39c8f4080b3) (w 0xb9c0ff82c7117a 0x1bc402c81150022 0x142034c051000a 0x3ea035c00503fe)))) (q (q (q (w 0x1a4028806b117a 0x1ce400a4069800a 0x256c4db852502e2 0x1422181c9009e) (w 0x4542928012802b 0x107200ac051002a 0xc4dc843f074a 0x3b644d484130366)) (q (w 0x17c36181f7091e 0x256c5b5822f0dde 0x7545a3803b0c16 0x174156838306fe) (w 0x28ac4ca89b70c06 0x42ef85fb0cc6 0x14027864b0de2 0x1ae1f98be28007))) (q (q (w 0xdfc305855d1d46 0x180c33782ad0076 0x192c096804f13fe 0xb1c4d34075800a) (w 0x24b203bc005134a 0x1dc02f8075058e 0x40e8804d0e72 0x1400181150026)) (q (w 0xc7a0896a8007 0x1aa001c005117a 0x15745868b6b00be 0xdfc1c181d50c16) (w 0x180c33782ad0076 0xc4a0893f12a2 0x1a4096804f002a 0xe00280510c96))))))))) (q (q (q (q (q (q (q (w 0x1f4a00ac68d0495 0x22f201dc0010e7e 0xec0014069800a 0x1a457b805100d2) (w 0x4a001c0510006 0x344da4013822a 0x14602780590077 0xbf202cc00505ed)) (q (w 0x14078406b800a 0x1de00280ea80eb 0xc6a03dc00501e5 0x14198407d800a) (w 0x206002833280ff 0xdfa041c00505b5 0x141c04085800a 0x226002838a810f))) (q (q (w 0x332047c005072d 0x141d04093800a 0x25e00283b0812b 0x11d204cc00511d9) (w 0x142a6409b800a 0x27e002847c813b 0x3d02050c005097d 0x1418c40a3800a)) (q (w 0x2a6002853a814b 0x155a055c0050a8d 0x142cc40ad800a 0x2c600285a2815f) (w 0x176205ac0050b89 0x142f540b7800a 0x2ee00284e88173 0x186a05fc00504fd)))) (q (q (q (w 0x1418440c3800a 0x31e0028450818b 0xca064c00505cd 0x140164033800a) (w 0x3360028210805b 0x302068c0050655 0x1400e40c1800a 0x3560028138803b)) (q (w 0x10a06bc005034d 0x141284043800a 0x37600282c681b3 0x19206fc0050505) (w 0x344e94005800a 0x38600689fc80cb 0x192071c06910f1 0x1bb400189cd0002))) (q (q (w 0xcc7bc80c681cb 0x344f440c7809e 0xbcc02e8521018e 0x1ccc06481150cde) (w 0x18dc01a89fd00a2 0x39401e86ed13d2 0x3401e8969001a 0x402d403581a2)) (q (w 0xd637680351112 0x4b446680790605 0x19c4020840680a3 0x2b140d8871104ee) (w 0x2044f485f70066 0x1484376800d019a 0x4b4290826701ca 0xd601a83d101ca))))) (q (q (q (q (w 0x2ca020ce51015d 0x340364035806a 0x2f240168e3c80db 0xcc658402d89b6) (w 0x1ba44fe85bf195a 0x394290800d12d2 0x24e2019c0b3006a 0x1484024403580d2)) (q (w 0x2514006894f0002 0x27ea001c0030066 0x38c4474033885e 0x1fe40098b9e8093) (w 0x2be23789c480f3 0x26d2063c0d50005 0x13c066c00d00a6 0x29400140e38006))) (q (q (w 0x39e0068f4e81cb 0x344fd80dd13f9 0x8a073c0e701bb 0x131c0c240239ce2) (w 0x29bc5d8800b0d7e 0x2e4418940eb8cde 0xabc34880bb01db 0x2e435e86f90136)) (q (w 0xc0418c9f14de 0x12741fa81428137 0x157400584f702d6 0x136c35783d70136) (w 0xadc15d82bf10ce 0xc0428387db056a 0x268c459866f1312 0x1c743bc8a550f0a)))) (q (q (q (w 0x394447809f1d3a 0xc00e851f01c6 0x37fc082400b818e 0xb145d8806b0137) (w 0xf64498835d03f6 0x13c04083a70016 0x268c316866f0106 0x1df43d180c513d2)) (q (w 0x3a7438e877f0f9e 0x38c072888f013e 0x31c001801d0a3e 0x21c0ef80228017) (w 0xad415f80eb10ce 0xc09280c7018a 0x264162809a8047 0xc413580870186))) (q (q (w 0x2bf4498822703f6 0x1e8c00588d70046 0x268c38e862d0efa 0x147c74e805d111e) (w 0x27ec04f866f01ca 0x20c027800d13d2 0x38c001801d018a 0x2e06e80c701ce)) (q (w 0x312400540238e66 0x1cc4594031801a 0xafc43382d31d3a 0x16ec2df800b003a) (w 0xc4052888f01c6 0x314006802313fa 0x3a72027c0c70006 0xc04180cf000a)))))) (q (q (q (q (q (w 0xf6438484f0800b 0x1de43bf8a550f9e 0x2c00e804f0e3a 0x16ec002888f018e) (w 0x27f40018031014a 0x2e071800d0046 0x2bf40af822701d9 0xe743d182a10e52)) (q (w 0x1c74005862d0efa 0x1428f89a3009e 0x2942df85bb111e 0x7406380830062) (w 0xc06289e901c6 0x16006802313fa 0x1600280530005 0xc062882f0b51))) (q (q (w 0x160018053000a 0x25a2005c0d100b5 0xc006802380c2 0xe0018053000a) (w 0x16032871f18e5 0xc603b807b001d 0x3e021801f001d 0x223c04e80450009)) (q (w 0x14068800d13a6 0x7e02680058006 0x2b92022c73f0191 0x7c001803d013a) (w 0x7e0028069000a 0x7c00280010339 0x36a00fc117000b 0x7c5b780050a0e)))) (q (q (q (w 0xf443f404f8e62 0x13c034801e80bb 0x7c0148004803f 0x7c03240059796) (w 0x277a002c00500d2 0x36dc110401f801a 0x14c4ef40298152 0xc3748947001a)) (q (w 0xf405285e0809f 0x4372888880e7 0x1ce0068073111e 0x124068803d12d1) (w 0x2441164049801a 0x1de09689a31d3a 0x253a03dc0a312d1 0xa2040c04d01aa))) (q (q (w 0xfe402f81ab019e 0x26d405b89a30116 0x21406085210142 0xc09685170b1e) (w 0x13c03b89b48053 0x14c372894880ef 0xa428b80770002 0x2042ef8033009e)) (q (w 0x1da014c0050a3e 0xa401285170a42 0x177c01980810a3e 0x1a400c4025800a) (w 0x1cc374802500f6 0x142ef800d0066 0x6409789c48033 0x3400285df0066))))) (q (q (q (q (w 0x29541ef85f4800b 0x4cc5dc8779096e 0x3b4200cc3f900be 0x1ba44a7800500c2) (w 0x15d41394025801a 0x22cc09689b51d3a 0x1a4029816e8053 0x163748005004a)) (q (w 0x12012c067111d 0xf443c40058dce 0xd63778034809f 0x7a012c04d0049) (w 0x34012401f8006 0x4407789fc804b 0x5d40068067800a 0x2ac1aa40738192))) (q (q (w 0x323406b8723000e 0x1de03e80df01b2 0x27f430985f907a2 0x1c2e680ac80f7) (w 0x301c04a826f005e 0x271403d89fa805f 0x27f404b8003000a 0x1400689c513f6)) (q (w 0x1de04b807680f7 0x344fd817500f5 0x19203ec73f00f7 0x344e2807d0a3e) (w 0x1f428b80648103 0x2b5a042c00d138a 0x279c3bc881f014e 0x1aba043c10907f2)))) (q (q (q (w 0xa8434685490d06 0x8ec7648d6b1d4e 0x21c43381eb09b6 0x1c0c00f83d10312) (w 0x271403d894f0b7e 0xec04089a3004a 0x19400689fd010a 0x21e002800300fa)) (q (w 0x1a3400a8a15001d 0x9243b98041000e 0x16fc04388d70126 0x27f44e2807d00ca) (w 0x1e4a007c005001a 0x15c67e80bf0206 0xa474e801b0aea 0xfe400788b30122))) (q (q (w 0x268c31480850076 0x4b4006894f0102 0x7c03d8173004a 0x5639f8064801f) (w 0x3540078613105d 0x19406f8ef8801f 0x3c4f482630d0e 0x3400289c513fa)) (q (w 0x13406a800d1d56 0x6e00280e0801f 0x3e026800f00d9 0x96039853100b9) (w 0x18a020c0550075 0x2c0208025002a 0x2c3788a348017 0x224c01e80e08017))))))) (q (q (q (q (q (q (w 0x292c0054015800a 0x94295887e804b 0x3eba005c0410016 0x27400689fd0392) (w 0xc002800f0016 0x275c28f8f0c804b 0x9600289a7004a 0x136006805313f9)) (q (w 0x272012c005004a 0x2ca02ac00f0006 0x2c02bc0550a0e 0x1760068531129e) (w 0x174031c53113a5 0x2c44fd405d801a 0x34012873f0a62 0x14c4011402580ba))) (q (q (w 0x8c01280628047 0x272011c05d001a 0x96001800f02ea 0x26640058149167a) (w 0x14ac011800d1346 0x268c796802a8017 0x268a011c00b001a 0x2c0118053001a)) (q (w 0xec06d8cbc8017 0x14944ad85371356 0x2c01d89950392 0x8e140809c8017) (w 0x3c00289d7002a 0x1bbc04e40158006 0x544b680d11126 0x1400189d712a6)))) (q (q (q (w 0x8c4494015801e 0x3c0018005014a 0x8c030896c8047 0x5600289d7002a) (w 0x19438680670089 0x1dc0224023807a 0x17e444486eb0022 0x8c442888f0002)) (q (w 0x54006800307a2 0x294029888e8047 0x1c3404e402b801a 0x27202ec003001e) (w 0xfe0078003007e 0x274c02880011ed9 0x17c01f8051928a 0x274a031c00f0016))) (q (q (w 0x142033c94508f6 0x3402f8063004a 0x9600780230016 0x94017803f00cd) (w 0x560118015001a 0x172012c05313a5 0x54006802500a6 0x8e02480158046)) (q (w 0x15401a8eab00a9 0x59c4e94025801a 0x54011800d004a 0x18402989688047) (w 0x540118025801a 0x8e02b8040802b 0x2ac406585070139 0xec4d580231282))))) (q (q (q (q (w 0xc0058443002a 0x346ca4015801e 0x141c01e8d5c8047 0xbc004888e805f) (w 0xac0208023001a 0x3403889fc8013 0x14026800512a6 0x250c37680ae8047)) (q (w 0x465c402b8a2e 0x3401586ef129e 0xac006810e8057 0xad4122402b802a) (w 0xd6029882a805f 0x8f414d802f070d 0x1af435f8757044e 0x1cac52780070b42))) (q (q (w 0x1da43438083142e 0x1f34433402f801e 0x162402c8ec900d6 0x277c319807f00ea) (w 0x1aa01dc003001e 0xa3c14984390062 0xad412286af000e 0xec459836b07b2)) (q (w 0x740418bb70d7a 0x2d4019805300fe 0x1da401386870bbe 0xc3402580308067) (w 0xa6c037806b044e 0xad405e8a830f52 0x654122841b011a 0xcc2d08ed703f2)))) (q (q (q (w 0xbc1ce83bf0f8e 0x1e3450487a30f9e 0x363c3bb877d0efe 0x1a1c4fa88d70216) (w 0x18cc28b89c5006a 0x1fc029800d13be 0x2402f812d0886 0x20c00a80230016)) (q (w 0xc007802b003a 0xaa004c02b019a 0x192004c009004a 0x2e0078003013a) (w 0x17e200ac4ed0011 0x32403b80df0d0e 0x25a44e2800b0e7e 0xc00d800d13a6))) (q (q (w 0x344e989690e1a 0x1a1c32085b28047 0x11a012c4d50296 0xae00689fb0112) (w 0x10c20b858d0ea1 0x16fc1508729099e 0x8a017c003002a 0x148c01140318a3e)) (q (w 0x2bf2019c00f04ce 0x814069879f0462 0xd843838be315ae 0x17c31983f90e12) (w 0x24ba01ac009001e 0xf643e58a55103e 0xb4c43382bf006a 0x16fc4c489ef13d2)))))) (q (q (q (q (q (w 0x277c02f802904f2 0x3c004802b001a 0x1a01ac003002a 0x145421a8ea70ea2) (w 0x285402184171722 0x1da43438bb7004e 0xa4017839d006a 0x294725888f00be)) (q (w 0x25a40158033003a 0x268c01185bf13be 0x5400d800d0062 0x3574003c00f0006) (w 0x16a4012882e804f 0x9c00380231346 0x120a012c01b001a 0x29543f28aa90cce))) (q (q (w 0x2ee43bc877d01fa 0xdc46b810b198a 0x294447805f0052 0x9422183f90c66) (w 0x16a403c8027003a 0x277c4c48023000e 0x6c006896913de 0x2400780150006)) (q (w 0x27b40298934800f 0x7600380050002 0x502011c0451109 0xf40008023013a) (w 0x14c001800f0a0e 0x1c00085f900ee 0x13a00ec003003a 0x257c0038507013a)))) (q (q (q (w 0x14840078003003a 0x8e059801d800e 0x74009805304b6 0x1a009c009000e) (w 0x4c00e895d0072 0x26f429b80168027 0x1c00e86f10022 0xc004800f0026)) (q (w 0x14c4a440038dd6 0x1c00080230006 0x2001c3d10003 0x724070400781a2) (w 0x1600080050886 0x27a423086ef0015 0x16c3768005001a 0x1c00084430392))) (q (q (w 0x460348000800b 0x1c000806900b5 0xc04755800a800f 0x4034800d000e) (w 0x641698e768017 0x235c167810901d2 0x18cc0038875195a 0x7c002800d1346)) (q (w 0x2c0f6801b0b7e 0x260008009001e 0x219c46b83bb0059 0x22cc01481c3035e) (w 0x2c01085bf0012 0x344d1800700be 0x400f80050036 0xe001800f002a))))) (q (w 0x4400186ef0b51 0x4006808e8007 0x110006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h81 h92 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1750,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z288,Z3929,Z288,Z288⟩,(R u21 Z1086 21),(R u37 Z1910 37),Z2799⟩,⟨⟨Z513,Z4020,Z513,Z513⟩,Z1341,(R u108 Z2158 108),(R u121 Z3150 121)⟩,⟨⟨Z720,Z4089,Z720,Z720⟩,Z1538,Z2362,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z932 u81 81),Z1773,(R Z2644 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3948,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u120 Z2889 120)⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,(R u92 Z1427 92),(R u108 Z2255 108),Z3253⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1558,Z2382,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z983 u81 81),Z1817,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z434 65),Z3966,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1206 u56 56),Z2029,(R u121 Z2941 121)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,(R u92 Z1444 92),(R u108 Z2273 108),(R u64 Z3283 64)⟩,⟨⟨Z787,Z4127,Z787,Z787⟩,Z1595,Z2415,Z3572⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,(R u92 Z1029 92),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z475,Z3985,Z475,Z475⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z669 u69 69),Z4071,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1504,Z2332,Z3351⟩,⟨⟨Z813,Z4146,Z813,Z813⟩,(R u92 Z1643 92),(R u64 Z2443 64),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,Z1755,Z2589⟩,⟨⟨(R Z297 u69 69),Z3933,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u120 Z2838 120)⟩,⟨⟨Z518,Z4024,Z518,Z518⟩,(R u92 Z1369 92),(R (R Z2192 u41 41) u44 44),(R u64 Z3174 64)⟩,⟨⟨Z724,Z4097,Z724,Z724⟩,Z1542,Z2368,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,Z1796,Z2650⟩,⟨⟨Z378,Z3952,Z378,Z378⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z559,Z4041,Z559,Z559⟩,(R u92 Z1431 92),(R u108 Z2259 108),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1565,Z2389,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3892,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R Z1840 u44 44),Z2683⟩,⟨⟨(R u65 Z449 65),Z3970,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1218 120),Z2046,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z634,Z4058,Z634,Z634⟩,(R u85 Z1475 85),(R u37 Z2285 37),Z3319⟩,⟨⟨Z792,Z4132,Z792,Z792⟩,Z1599,Z2420,Z3613⟩⟩,⟨⟨⟨Z183,Z3916,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),Z2753⟩,⟨⟨Z492,Z3995,Z492,Z492⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2109 121),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z693,Z4076,Z693,Z693⟩,Z1513,Z2341,Z3380⟩,⟨⟨Z817,Z4151,Z817,Z817⟩,(R u37 (R u1 Z1672 1) 37),Z2463,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,Z924,Z1759,Z2593⟩,⟨⟨Z331,Z3938,Z331,Z331⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨⟨Z522,Z4028,Z522,Z522⟩,Z1384,(R u108 Z2205 108),Z3194⟩,⟨⟨Z747,Z4101,Z747,Z747⟩,Z1546,Z2372,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,Z946,Z1800,Z2662⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4045,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1435 92),(R u108 Z2263 108),(R u64 Z3267 64)⟩,⟨⟨Z779,Z4118,Z779,Z779⟩,Z1584,Z2400,Z3545⟩⟩,⟨⟨⟨Z150,Z3900,Z150,Z150⟩,(R Z1013 u28 28),Z1845,Z2688⟩,⟨⟨Z462,Z3974,Z462,Z462⟩,(R u120 Z1224 120),Z2052,(R u121 Z2977 121)⟩,⟨⟨Z648,Z4063,Z648,Z648⟩,(R u85 Z1484 85),(R u101 Z2311 101),Z3327⟩,⟨⟨Z796,Z4136,Z796,Z796⟩,Z1606,Z2426,Z3619⟩⟩,⟨⟨⟨Z193,Z3920,Z193,Z193⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u120 Z2791 120)⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,Z1519,Z2346,Z3397⟩,⟨⟨Z824,Z4157,Z824,Z824⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z2474 108),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,Z928,Z1763,Z2636⟩,⟨⟨Z336,Z3944,Z336,Z336⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2852⟩,⟨⟨Z548,Z4033,Z548,Z548⟩,(R u92 Z1423 92),(R u108 Z2251 108),(R Z3207 u128 128)⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,Z1551,Z2376,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,Z1810,Z2675⟩,⟨⟨Z404,Z3961,Z404,Z404⟩,Z1188,Z2016,(R u121 Z2933 121)⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4050,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,(R u92 Z1439 92),(R u108 Z2267 108),(R u64 Z3274 64)⟩,⟨⟨Z783,Z4123,Z783,Z783⟩,Z1588,Z2411,Z3566⟩⟩,⟨⟨⟨Z158,Z3905,Z158,Z158⟩,(R u92 Z1020 92),(R u108 Z1855 108),(R u120 Z2692 120)⟩,⟨⟨Z471,Z3979,Z471,Z471⟩,Z1229,(R u120 Z2056 120),(R u121 Z2981 121)⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3337⟩,⟨⟨Z806,Z4141,Z806,Z806⟩,(R Z1627 u28 28),Z2430,Z3644⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3925,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,Z1905,(R u120 Z2795 120)⟩,⟨⟨Z508,Z4015,Z508,Z508⟩,(R u92 Z1317 92),(R u108 Z2144 108),(R u121 Z3137 121)⟩,⟨⟨Z714,Z4084,Z714,Z714⟩,Z1532,Z2356,Z3433⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4161,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1726,(R Z2537 u81 81),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,Z898,Z1751,(R Z2567 u58 58)⟩,⟨⟨Z291,Z3930,Z291,Z291⟩,(R u85 Z1103 85),(R u37 Z1912 37),Z2804⟩,⟨⟨Z515,Z4021,Z515,Z515⟩,Z1358,Z2161,Z3158⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,Z1539,Z2365,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z933 u81 81),Z1774,(R Z2645 u123 123)⟩,⟨⟨Z353,Z3949,Z353,Z353⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u120 Z2891 120)⟩,⟨⟨Z556,Z4038,Z556,Z556⟩,(R u92 Z1428 92),(R u108 Z2256 108),Z3257⟩,⟨⟨Z772,Z4111,Z772,Z772⟩,Z1559,Z2385,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z985 u81 81),Z1818,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3967,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1215 120),(R Z2035 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z621,Z4055,Z621,Z621⟩,(R u92 Z1445 92),(R u108 Z2274 108),(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,Z1596,Z2416,Z3575⟩⟩,⟨⟨⟨Z174,Z3910,Z174,Z174⟩,(R u92 Z1030 92),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z670 u69 69),Z4072,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1507,Z2335,Z3372⟩,⟨⟨Z814,Z4147,Z814,Z814⟩,(R u92 Z1649 92),(R u64 Z2449 64),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,Z1756,Z2590⟩,⟨⟨(R Z298 u69 69),Z3934,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,(R u92 Z1372 92),(R u108 Z2198 108),Z3178⟩,⟨⟨Z737,Z4098,Z737,Z737⟩,Z1543,Z2369,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,Z1797,Z2651⟩,⟨⟨Z379,Z3953,Z379,Z379⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z560,Z4042,Z560,Z560⟩,(R u92 Z1432 92),(R u108 Z2260 108),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1580,Z2390,Z3519⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,Z1005,(R Z1842 u44 44),(R u120 Z2684 120)⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R u120 Z2047 120),(R u121 Z2973 121)⟩,⟨⟨(R Z640 u5 5),Z4059,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3321⟩,⟨⟨Z793,Z4133,Z793,Z793⟩,Z1600,Z2421,Z3615⟩⟩,⟨⟨⟨Z186,Z3917,Z186,Z186⟩,(R u85 Z1060 85),(R u101 Z1892 101),Z2770⟩,⟨⟨Z495,Z3997,Z495,Z495⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2112,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z694,Z4077,Z694,Z694⟩,Z1516,Z2342,Z3384⟩,⟨⟨Z818,Z4152,Z818,Z818⟩,(R u101 (R u65 Z1692 65) 101),(R u108 Z2466 108),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1760,Z2594⟩,⟨⟨Z333,Z3939,Z333,Z333⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2849⟩,⟨⟨Z541,Z4029,Z541,Z541⟩,(R Z1393 u123 123),Z2214,Z3204⟩,⟨⟨Z748,Z4102,Z748,Z748⟩,Z1547,Z2373,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,Z962,Z1801,Z2663⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,Z1180,(R u101 Z2000 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4047,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1436 92),(R u108 Z2264 108),(R u64 Z3268 64)⟩,⟨⟨Z780,Z4119,Z780,Z780⟩,Z1585,Z2401,Z3546⟩⟩,⟨⟨⟨Z151,Z3902,Z151,Z151⟩,(R Z1014 u28 28),(R u108 Z1846 108),Z2689⟩,⟨⟨Z463,Z3975,Z463,Z463⟩,(R u120 Z1226 120),(R u120 Z2053 120),(R u121 Z2978 121)⟩,⟨⟨Z650,Z4064,Z650,Z650⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3328⟩,⟨⟨Z797,Z4138,Z797,Z797⟩,Z1614,Z2427,Z3620⟩⟩,⟨⟨⟨Z247,Z3922,Z247,Z247⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨Z505,Z4006,Z505,Z505⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u92 Z3093 92)⟩,⟨⟨Z706,Z4081,Z706,Z706⟩,Z1527,Z2347,Z3399⟩,⟨⟨Z825,Z4158,Z825,Z825⟩,Z1712,(R u108 Z2479 108),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,Z1765,Z2639⟩,⟨⟨Z346,Z3945,Z346,Z346⟩,(R u21 Z1131 21),Z1957,Z2858⟩,⟨⟨Z550,Z4034,Z550,Z550⟩,(R u92 Z1424 92),(R u108 Z2252 108),(R Z3208 u128 128)⟩,⟨⟨Z757,Z4106,Z757,Z757⟩,Z1552,Z2377,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,Z979,Z1811,Z2676⟩,⟨⟨Z405,Z3963,Z405,Z405⟩,Z1193,Z2018,(R u121 Z2934 121)⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4051,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,(R u92 Z1440 92),(R u108 Z2268 108),(R u64 Z3276 64)⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,Z1589,Z2412,Z3568⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,(R u92 Z1023 92),Z1867,Z2693⟩,⟨⟨Z472,Z3980,Z472,Z472⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R u121 Z2982 121)⟩,⟨⟨Z663,Z4068,Z663,Z663⟩,Z1496,Z2325,Z3338⟩,⟨⟨Z807,Z4142,Z807,Z807⟩,(R u92 Z1633 92),Z2432,Z3649⟩⟩,⟨⟨⟨Z284,Z3926,Z284,Z284⟩,(R u21 Z1077 21),(R u37 Z1906 37),Z2796⟩,⟨⟨Z509,Z4017,Z509,Z509⟩,(R u92 Z1325 92),(R u108 Z2147 108),(R u121 Z3138 121)⟩,⟨⟨Z715,Z4085,Z715,Z715⟩,Z1533,Z2358,Z3434⟩,⟨⟨Z883,Z4165,Z883,Z883⟩,Z1727,Z2541,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,Z1752,Z2586⟩,⟨⟨Z293,Z3931,Z293,Z293⟩,(R u85 Z1104 85),(R u37 Z1915 37),Z2806⟩,⟨⟨Z516,Z4022,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),Z2168,(R u64 Z3172 64)⟩,⟨⟨Z722,Z4092,Z722,Z722⟩,Z1540,Z2366,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z934 u81 81),Z1775,(R Z2646 u123 123)⟩,⟨⟨Z366,Z3950,Z366,Z366⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u120 Z2892 120)⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,(R u92 Z1429 92),(R u108 Z2257 108),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,Z1560,Z2386,Z3514⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u81 81),Z1831,Z2681⟩,⟨⟨(R u65 Z440 65),Z3968,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z622,Z4056,Z622,Z622⟩,(R u92 Z1446 92),(R u108 Z2275 108),Z3317⟩,⟨⟨Z789,Z4130,Z789,Z789⟩,Z1597,Z2417,Z3579⟩⟩,⟨⟨⟨Z177,Z3911,Z177,Z177⟩,(R u92 Z1035 92),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,(R Z1282 u81 81),(R u121 Z2102 121),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1511,Z2336,Z3373⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,(R Z1656 u128 128),(R Z2457 u44 44),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1757,Z2591⟩,⟨⟨Z300,Z3935,Z300,Z300⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u120 Z2840 120)⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,(R u92 Z1373 92),(R u108 Z2201 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z742,Z4099,Z742,Z742⟩,Z1544,Z2370,Z3460⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,Z944,Z1798,Z2657⟩,⟨⟨Z393,Z3954,Z393,Z393⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u120 Z2908 120)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,(R u92 Z1433 92),(R u108 Z2261 108),(R Z3263 u123 123)⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1582,Z2392,Z3521⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,(R Z1010 u28 28),(R Z1843 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,Z1222,(R u120 Z2049 120),(R u121 Z2974 121)⟩,⟨⟨Z645,Z4060,Z645,Z645⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3322⟩,⟨⟨Z794,Z4134,Z794,Z794⟩,Z1603,Z2424,Z3616⟩⟩,⟨⟨⟨Z191,Z3918,Z191,Z191⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R Z2777 u56 56)⟩,⟨⟨Z502,Z3999,Z502,Z502⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2117,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z697,Z4078,Z697,Z697⟩,Z1517,Z2343,Z3393⟩,⟨⟨Z819,Z4153,Z819,Z819⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2468 108),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1761,(R Z2617 u49 49)⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z2850⟩,⟨⟨Z544,Z4031,Z544,Z544⟩,(R u92 Z1421 92),(R Z2222 u123 123),(R Z3205 u128 128)⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,Z1548,Z2374,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,Z1808,Z2667⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,Z1182,Z2009,(R u121 Z2931 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4048,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1437 92),(R u108 Z2265 108),(R u64 Z3270 64)⟩,⟨⟨Z781,Z4121,Z781,Z781⟩,Z1586,Z2402,Z3563⟩⟩,⟨⟨⟨Z155,Z3903,Z155,Z155⟩,(R Z1015 u28 28),(R u108 Z1849 108),(R u120 Z2690 120)⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,(R u120 Z1227 120),(R u120 Z2054 120),(R u121 Z2979 121)⟩,⟨⟨Z651,Z4065,Z651,Z651⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3331⟩,⟨⟨Z804,Z4139,Z804,Z804⟩,(R u64 Z1615 64),Z2428,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3923,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u120 Z2793 120)⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,(R u92 Z1315 92),(R (R Z2142 u41 41) u58 58),(R u108 (R u92 Z3094 92) 108)⟩,⟨⟨Z709,Z4082,Z709,Z709⟩,Z1529,Z2348,Z3403⟩,⟨⟨Z826,Z4159,Z826,Z826⟩,Z1723,(R Z2485 u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z930 u81 81),Z1770,(R Z2641 u123 123)⟩,⟨⟨(R Z348 u69 69),Z3946,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1132 21),Z1958,(R u120 Z2886 120)⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,(R u92 Z1425 92),(R u108 Z2253 108),(R Z3210 u128 128)⟩,⟨⟨Z764,Z4107,Z764,Z764⟩,Z1553,Z2379,Z3508⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1813,Z2677⟩,⟨⟨(R u1 Z417 1),Z3964,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1194,Z2022,(R u121 Z2939 121)⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4052,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,(R u92 Z1441 92),(R u108 Z2269 108),(R u64 Z3277 64)⟩,⟨⟨Z785,Z4125,Z785,Z785⟩,Z1591,Z2413,Z3569⟩⟩,⟨⟨⟨Z160,Z3907,Z160,Z160⟩,(R u92 Z1024 92),(R u37 Z1873 37),Z2697⟩,⟨⟨Z473,Z3981,Z473,Z473⟩,(R u121 Z1268 121),Z2059,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4069,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,Z2329,Z3339⟩,⟨⟨Z811,Z4143,Z811,Z811⟩,(R u92 Z1637 92),Z2434,Z3651⟩⟩,⟨⟨⟨Z285,Z3927,Z285,Z285⟩,(R u21 Z1080 21),(R u37 Z1907 37),Z2797⟩,⟨⟨Z511,Z4018,Z511,Z511⟩,(R u92 Z1328 92),(R u108 Z2154 108),(R u121 Z3143 121)⟩,⟨⟨Z718,Z4086,Z718,Z718⟩,Z1536,Z2359,Z3436⟩,⟨⟨Z894,Z4166,Z894,Z894⟩,Z1735,(R (R Z2562 u49 49) u58 58),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,Z1754,Z2588⟩,⟨⟨(R Z296 u69 69),Z3932,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨Z517,Z4023,Z517,Z517⟩,(R u92 Z1368 92),Z2170,(R u64 Z3173 64)⟩,⟨⟨Z723,Z4093,Z723,Z723⟩,Z1541,Z2367,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,Z1791,Z2647⟩,⟨⟨Z374,Z3951,Z374,Z374⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u120 Z2897 120)⟩,⟨⟨Z558,Z4040,Z558,Z558⟩,(R u92 Z1430 92),(R u108 Z2258 108),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z774,Z4113,Z774,Z774⟩,Z1563,Z2388,Z3515⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3889,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R Z1839 u44 44),Z2682⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1217 120),(R u120 Z2045 120),(R u121 Z2944 121)⟩,⟨⟨Z625,Z4057,Z625,Z625⟩,(R (R Z1470 u25 25) u61 61),Z2276,Z3318⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,Z1598,Z2418,Z3596⟩⟩,⟨⟨⟨Z180,Z3915,Z180,Z180⟩,Z1038,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z491,Z3993,Z491,Z491⟩,Z1288,(R u121 Z2106 121),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z692,Z4074,Z692,Z692⟩,Z1512,Z2340,Z3375⟩,⟨⟨Z816,Z4149,Z816,Z816⟩,(R u37 (R u1 Z1666 1) 37),(R u108 Z2462 108),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3746,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z922,Z1758,Z2592⟩,⟨⟨(R Z323 u5 5),Z3937,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨Z521,Z4027,Z521,Z521⟩,(R u92 Z1375 92),(R u108 Z2203 108),Z3192⟩,⟨⟨Z744,Z4100,Z744,Z744⟩,Z1545,Z2371,Z3462⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,Z945,Z1799,Z2661⟩,⟨⟨Z396,Z3955,Z396,Z396⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4044,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1434 92),(R u108 Z2262 108),(R u64 Z3265 64)⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1583,Z2395,Z3524⟩⟩,⟨⟨⟨Z149,Z3897,Z149,Z149⟩,(R Z1011 u28 28),(R Z1844 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R u120 Z1223 120),(R u120 Z2051 120),(R u121 Z2976 121)⟩,⟨⟨Z647,Z4062,Z647,Z647⟩,(R u85 Z1482 85),(R u101 Z2310 101),Z3325⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,Z1605,Z2425,Z3618⟩⟩,⟨⟨⟨Z192,Z3919,Z192,Z192⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u120 Z2790 120)⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z701,Z4079,Z701,Z701⟩,Z1518,Z2345,Z3395⟩,⟨⟨Z823,Z4156,Z823,Z823⟩,(R u101 (R u65 Z1703 65) 101),(R u108 Z2472 108),Z3665⟩⟩⟩,⟨⟨⟨⟨Z61,Z3761,Z61,Z61⟩,Z927,Z1762,Z2630⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,Z1128,(R u101 Z1940 101),Z2851⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,(R u92 Z1422 92),(R u108 Z2250 108),(R Z3206 u128 128)⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,Z1549,Z2375,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,Z1809,(R u120 Z2674 120)⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,Z1187,Z2011,(R u121 Z2932 121)⟩,⟨⟨(R u108 Z598 108),Z4049,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u92 Z1438 92),(R u108 Z2266 108),(R u64 Z3271 64)⟩,⟨⟨Z782,Z4122,Z782,Z782⟩,Z1587,Z2409,Z3564⟩⟩,⟨⟨⟨Z156,Z3904,Z156,Z156⟩,(R u92 Z1017 92),(R u108 Z1853 108),(R u120 Z2691 120)⟩,⟨⟨Z470,Z3978,Z470,Z470⟩,(R u120 Z1228 120),Z2055,(R u121 Z2980 121)⟩,⟨⟨Z654,Z4066,Z654,Z654⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3335⟩,⟨⟨Z805,Z4140,Z805,Z805⟩,(R u64 Z1621 64),Z2429,Z3637⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3924,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120)⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,(R u92 Z1316 92),(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z712,Z4083,Z712,Z712⟩,Z1530,Z2353,Z3432⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4160,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1724,(R u121 Z2516 121),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z931 u81 81),Z1771,(R Z2642 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3947,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R u120 Z2888 120)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R u92 Z1426 92),(R u108 Z2254 108),Z3211⟩,⟨⟨Z767,Z4108,Z767,Z767⟩,Z1554,Z2380,Z3509⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,Z982,Z1814,(R u120 Z2678 120)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3965,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1199,Z2024,(R u121 Z2940 121)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4053,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,(R u92 Z1443 92),(R u108 Z2271 108),(R u64 Z3280 64)⟩,⟨⟨Z786,Z4126,Z786,Z786⟩,Z1592,Z2414,Z3570⟩⟩,⟨⟨⟨Z161,Z3908,Z161,Z161⟩,(R u92 Z1026 92),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z474,Z3983,Z474,Z474⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z666 u69 69),Z4070,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1501,Z2330,Z3341⟩,⟨⟨Z812,Z4145,Z812,Z812⟩,(R u92 Z1638 92),Z2435,Z3652⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R u21 Z1083 21),(R u37 Z1908 37),Z2798⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1339,(R u108 Z2156 108),(R u121 Z3144 121)⟩,⟨⟨Z719,Z4088,Z719,Z719⟩,Z1537,Z2361,Z3437⟩,⟨⟨Z896,Z4167,Z896,Z896⟩,Z1749,(R (R Z2563 u49 49) u58 58),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
