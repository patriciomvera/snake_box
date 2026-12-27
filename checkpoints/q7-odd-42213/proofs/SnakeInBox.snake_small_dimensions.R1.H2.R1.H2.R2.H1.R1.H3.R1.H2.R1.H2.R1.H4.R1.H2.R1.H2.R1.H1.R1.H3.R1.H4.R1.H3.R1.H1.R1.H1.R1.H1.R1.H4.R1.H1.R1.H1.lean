import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2745295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (lf 88521223397525) (lf 175926021685296) (lf 140202833862863)) (node (node (lf 92918464454791) (lf 3457383) (lf 92918464454791) (lf 92918464454791)) (lf 56628003282983) (lf 119310502109321) (lf 13282160193960349040680)) (node (node (lf 7674638256168252833928) (lf 131954818023496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 53331750395921) (lf 13577312605488242360368)) (node (lf 100615582834835) (lf 101717107875993) (lf 1558297154291458074) (lf 3416479))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (lf 88521357582479) (lf 112713432342661) (lf 193520556818524)) (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 819750800968704134) (lf 5436448837) (lf 62129722662989)) (node (node (lf 15944596496389) (lf 2080894) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 132506252353741) (lf 827477)) (node (lf 13745439023113) (lf 4094124061) (lf 51132995575837) (lf 3211543))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (lf 123705863954585) (lf 56630687883271) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123428) (lf 15906611405) (lf 1135039063399170220)) (node (lf 117110136283283) (lf 97318524493969) (lf 121510330671253) (lf 140754468831452)) (node (lf 7969822190145161576596) (lf 139100905971885) (lf 123709890863261) (lf 3522845))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 13745036271623) (lf 13745036271623)) (lf 10773348923201055662084) (lf 44535120453701) (lf 1612345848116068390)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 7315234853) (lf 14027448463) (lf 132507192058031)) (node (lf 47830433718291) (lf 103366442524836) (lf 119311441764553) (lf 141304358904033)) (node (lf 120407194820755) (lf 69823216705591) (lf 53332690001951) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (lf 121506572181645) (lf 21475328048) (lf 122610245099679)) (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (lf 56628540203047) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 4228243471) (lf 62128917192721) (lf 141303419363505)) (node (lf 118208171548823) (lf 101717040758936) (lf 122060556427418) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (lf 122606218076311) (lf 125908377247941) (lf 123710025212121)) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 6241755205) (lf 13429788193594314358828)) (node (lf 46730922074117) (lf 3288719401) (lf 123709085524113) (lf 2089175)) (node (lf 153933305790472) (lf 4094074909) (lf 105181121531399715726917660) (lf 3408153))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 17043571204103) (lf 117657945423896) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034107016) (lf 1695823) (lf 62129856897103)) (node (lf 99516071190661) (lf 132503030833321) (lf 120960574849172) (lf 1153060608667254972)) (node (lf 1269787) (lf 1135011022429913260) (lf 139103053717661) (lf 3178789))) (node (node (node (lf 40133852209159) (lf 3211615) (lf 40133852209159) (lf 40133852209159)) (lf 95119098552453) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 10035389073414974177288) (lf 1376296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685025453) (lf 16040845519) (lf 140203773452495)) (node (lf 30238247673863) (lf 846777897163456660) (lf 119311441666201) (lf 141304291786976)) (node (lf 981886983818403986) (lf 69823216607263) (lf 52232909938719) (lf 3326251)))) (node (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (lf 8117414157133615939724) (lf 42336097181701) (lf 140202699514015)) (node (node (lf 92919001325701) (lf 3244399) (lf 92919001325701) (lf 92919001325701)) (lf 10847144912193109417990) (lf 8560262142083443753096) (lf 132506789388457)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 132505178595529) (lf 9445818464107210014896)) (node (lf 118208171532435) (lf 4228341787) (lf 53332555816989) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (lf 8191210140627843104918) (lf 1026932878649892996) (lf 141302345375905)) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331929636) (lf 100344827939109294114897932) (lf 132507057823949)) (node (lf 83417800140907063963435012) (lf 3288703017) (lf 8855378520966094717072) (lf 1761463)) (node (lf 119309428007063) (lf 8389107741) (lf 139103322218715) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (lf 1008894837821505680) (lf 127007083520135) (lf 129757741613220)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 1532077) (lf 6375989319) (lf 69826438291535)) (node (lf 117108525670533) (lf 1080961229026328744) (lf 188022797295686) (lf 210015244632126)) (node (lf 50029725442067) (lf 4228341791) (lf 9298167940976811278492) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 12101532530700077006856) (lf 62129454243913)) (node (node (lf 114908697043081) (lf 139650057355316) (lf 114908697043081) (lf 114908697043081)) (lf 11611185293) (lf 1712209) (lf 1080995317645164718)) (node (lf 47832446984211) (lf 170428463505446) (lf 123709622395033) (lf 3195139)) (node (lf 33537050976269) (lf 105015642808479) (lf 105784551419033653416149022) (lf 3211569)))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (lf 10551960982613777399830) (lf 11953940561512800755716) (lf 9371954918370892693662)) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 1794253) (lf 1080992019110461608)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 132505178595473) (lf 9445818463007429755056)) (node (lf 6715326495144419672198) (lf 12819325083) (lf 53332555767837) (lf 3522833))) (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (lf 88521357631641) (lf 56630687899719) (lf 9445746397716005126304)) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222821) (lf 14027432077) (lf 139104127590605)) (node (lf 99516071190675) (lf 7583703081) (lf 1744981) (lf 1711436585126035516)) (node (lf 101715631349897) (lf 103916399665309) (lf 123709890928845) (lf 3375389))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (lf 29139809902597) (lf 1035941177416278150) (lf 57731273252903)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 3288703013) (lf 100949364644900102929432590) (lf 13503584177088541343790)) (node (lf 7822122132367603810436) (lf 103916265447589) (lf 1540282755446259734) (lf 141304358887615)) (node (lf 102815008792731) (lf 8523341879) (lf 69825498701915) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (lf 1026915284316102788) (lf 128107132035271) (lf 62129454227497)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 53331750395977) (lf 62129722499121)) (node (lf 84022336846697872777953286) (lf 1396149973036613654) (lf 1008925627771322520) (lf 3293443)) (node (lf 10478020865789331144716) (lf 1144019321196298414) (lf 123710025195679) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (lf 103914654638235) (lf 21475344444) (lf 123710025097375)) (node (node (lf 110510650499207) (lf 3506535) (lf 110510650499207) (lf 110510650499207)) (lf 30239321546759) (lf 128107668971721) (lf 132506789404901)) (node (node (lf 1204243) (lf 1638472) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 62128917192777) (lf 13577312604388730732592)) (node (lf 118207768879251) (lf 101716973658265) (lf 14967087323) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (lf 105014166282391) (lf 125908377215173) (lf 1585320401457348688)) (node (node (lf 7379454317793297612932) (lf 3539313) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1035927981531660455) (lf 6241787981) (lf 62129722662957)) (node (lf 29139004497941) (lf 16040452239) (lf 123709085556881) (lf 827445)) (node (lf 1261021641035644936) (lf 8389107771) (lf 68725718491165) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (lf 123705863954577) (lf 12027664488512367419398) (lf 130307766132933)) (node (node (lf 918828892453732493) (lf 86871082516496) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560081976655523119240) (lf 14832738445) (lf 1135037413527748780)) (node (lf 86321931657349) (lf 132503030849705) (lf 120960776315076) (lf 140754468831420)) (node (lf 7969822186296669536392) (lf 139100905971869) (lf 139103322218653) (lf 3359007))) (node (node (node (lf 22541129293831) (lf 3277149) (lf 22541129293831) (lf 22541129293831)) (lf 10773348927599102173188) (lf 44535120453641) (lf 13208364209916567142438)) (node (node (lf 927837190414786694) (lf 109962437656616) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 14966972615) (lf 140203907735759)) (node (lf 17044108140551) (lf 103366442524820) (lf 119311441764505) (lf 141304224686305)) (node (lf 120409073901723) (lf 69823216705567) (lf 69825498701903) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (lf 6936696433977169445004) (lf 1613893) (lf 140202699612319)) (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137479) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 1234000593027235859) (lf 125358687682646) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7449600047) (lf 101553901283135817486237712) (lf 141303419347121)) (node (lf 100615582834823) (lf 1531963) (lf 1810525) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (lf 122606218043535) (lf 117111747289221) (lf 123710025179345)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 7315497029) (lf 13429734148748914294828)) (node (lf 46732801155093) (lf 62125695688745) (lf 132505178546321) (lf 2089143)) (node (lf 153933305774088) (lf 8389107765) (lf 105181121517887267174711324) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 113812943986823) (lf 129757943210180)) (node (node (lf 25840603766799) (lf 125354526933016) (lf 25840603766799) (lf 25840603766799)) (lf 385069) (lf 5436465223) (lf 62129856897071)) (node (lf 117108257235077) (lf 132503030833297) (lf 990910679573102740) (lf 2089087)) (node (lf 17044376608787) (lf 1135011022429847708) (lf 139103053652125) (lf 3227941))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (lf 125905692598437) (lf 12101424440460528091144) (lf 62129454243941)) (node (node (lf 10035389090457605750796) (lf 100067638165556) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 11879686285) (lf 14966972559) (lf 131407143362735)) (node (lf 47830433718279) (lf 1499191) (lf 123709622493385) (lf 141304157569248)) (node (lf 981886983952621714) (lf 96114251522628260181950494) (lf 69825364418639) (lf 3391789)))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (lf 8117414157133615890572) (lf 55531042054213) (lf 9371954918371161194702)) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 745549) (lf 128108474212521)) (node (node (lf 84672462880915) (lf 1835104) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 114912858284177) (lf 8892402629997261095088)) (node (lf 100615985488007) (lf 1414164371881811994) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (lf 8191210140627843104910) (lf 1026937276964839556) (lf 9445746397716005191888)) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 14027432133) (lf 132507057823917)) (node (lf 83418980732527781374738436) (lf 3288702993) (lf 8855446076609906966672) (lf 2072701)) (node (lf 88520954912905) (lf 33538661785629) (lf 139103053766869) (lf 3244315))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (lf 1351717) (lf 118211393151111) (lf 1062977070777794724)) (node (node (lf 96216999387271) (lf 125354795368476) (lf 96216999387271) (lf 96216999387271)) (lf 1532079) (lf 7449731143) (lf 69826438291503)) (node (lf 117110136348821) (lf 1482805) (lf 188022797295638) (lf 210015244501054)) (node (lf 10404369013426501156891) (lf 8523341883) (lf 9298167940976408625308) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 3473761) (lf 40134925950981) (lf 40134925950981)) (lf 125906229502117) (lf 114912455614661) (lf 62129454243881)) (node (node (lf 97317584773257) (lf 116560447045686) (lf 97317584773257) (lf 97317584773257)) (lf 15906218149) (lf 53331750412361) (lf 1144046262788145326)) (node (lf 47830836371463) (lf 170428463505430) (lf 1008925627905638600) (lf 3227907)) (node (lf 51129237020685) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3244337)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (lf 10551960982613777367054) (lf 11953940565911115702276) (lf 1843297)) (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 1794255) (lf 1049465172316979368)) (node (node (lf 46730922074131) (lf 1884262) (lf 46730922074131) (lf 46730922074131)) (lf 11745419407) (lf 123709085556937) (lf 1024101)) (node (lf 7895918115861830975622) (lf 104466222637210) (lf 68725987057741) (lf 3391763))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (lf 88521357631633) (lf 47833655336967) (lf 9445746397715736690848)) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (lf 97318121808009) (lf 14832738501) (lf 139104127590573)) (node (lf 117108257235091) (lf 62125695639569) (lf 1531274456545656852) (lf 141304224653501)) (node (lf 119309428007049) (lf 139100906021045) (lf 139103322218709) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (lf 55528894308389) (lf 1035945575462789254) (lf 61029808136231)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 14027448519) (lf 13503584176538181550126)) (node (lf 1237015) (lf 103916265447573) (lf 14967038103) (lf 1153061708313116862)) (node (lf 120407194837147) (lf 4228243487) (lf 53332690034719) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 1026919682631049348) (lf 114912455614601) (lf 57731139051561)) (node (node (lf 7674638247921714299016) (lf 116561655005256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 62127843418185) (lf 13577312605488510992464)) (node (lf 84023517438318590189256710) (lf 855785096552431766) (lf 1794139) (lf 3318163)) (node (lf 10478164980977407000588) (lf 1144019321196232862) (lf 123710025162959) (lf 3506485))))) (node (node (node (node (node (lf 141838207991812) (lf 3473719) (lf 141838207991812) (lf 141838207991812)) (lf 103914654638229) (lf 175926021685296) (lf 140202833862815)) (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (lf 56628540153895) (lf 128107668906121) (lf 128108608659657)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 53331750363153) (lf 141303419363565)) (node (lf 87421443301511) (lf 101717040857256) (lf 14832853147) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 105014166282383) (lf 117111478853765) (lf 193520556818512)) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (lf 1035927981128999046) (lf 7315529805) (lf 68727060930637)) (node (lf 46731190542357) (lf 8781505959783715618958) (lf 132505178579089) (lf 696373)) (node (lf 153933305790484) (lf 33539064504349) (lf 105181121531399715726983244) (lf 3293463))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 12027736546106405347334) (lf 130307766132901)) (node (node (lf 918828892453707908) (lf 125353990062096) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 15906480269) (lf 1957999)) (node (lf 99516339658901) (lf 132503030849681) (lf 120960776315028) (lf 140754468700348)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 139103053717709) (lf 3490079))) (node (node (node (lf 40133315338247) (lf 3293533) (lf 40133315338247) (lf 40133315338247)) (lf 10773348927599370608644) (lf 57729259970569) (lf 1612349146650951718)) (node (node (lf 927837191354310790) (lf 126455112319016) (lf 927837191354310790) (lf 927837191354310790)) (lf 90673421238059478307602444) (lf 16040714439) (lf 140203907735727)) (node (lf 30238650343447) (lf 101167217803412) (lf 123709622509769) (lf 141304291885296)) (node (lf 837756402579759250) (lf 69823216672815) (lf 69825498701855) (lf 3260715)))) (node (node (node (node (lf 9798992004) (lf 3244349) (lf 9798992004) (lf 9798992004)) (lf 8117288054694580748428) (lf 46734412161093) (lf 140202699579599)) (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (lf 10846928735012546469894) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 10134659219) (lf 1753174) (lf 10134659219) (lf 10134659219)) (lf 7449468943) (lf 101553901350691461298487312) (lf 141303419314353)) (node (lf 118207768879239) (lf 4228358203) (lf 53332555817045) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (lf 7010483411371519295630) (lf 125908377182341) (lf 141302345441489)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 7315628109) (lf 13429788191944442740780)) (node (lf 29139004465157) (lf 3288719377) (lf 132506252353681) (lf 1892567)) (node (lf 101715094462601) (lf 4094009373) (lf 105181121531399715324264476) (lf 3473689))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (lf 725166411895472272) (lf 127008023060679) (lf 129757943210148)) (node (node (lf 9961593105863934074886) (lf 1245208) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 163831125229612) (lf 6376005711) (lf 69826572574799)) (node (lf 117110136316053) (lf 132503030800529) (lf 1761367) (lf 69826438225983)) (node (lf 32437673631771) (lf 1564735) (lf 8265136760400524181660) (lf 3309861))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063557) (lf 12101532526851584983048) (lf 57731273498697)) (node (node (lf 10035389090457605750792) (lf 123157382692916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 15906250925) (lf 16040714383) (lf 140203773255855)) (node (lf 47832447000599) (lf 34638307581975) (lf 123709622493337) (lf 3162371)) (node (lf 1286173) (lf 105015911309471) (lf 52232641437727) (lf 3457327)))) (node (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (lf 1302559) (lf 46734143692805) (lf 9371954918371161194654)) (node (node (lf 110512261111941) (lf 3309935) (lf 110512261111941) (lf 110512261111941)) (lf 96218610196615) (lf 181425459019852) (lf 132506789159081)) (node (node (lf 1220629) (lf 1867876) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 132506252353743) (lf 9445818464107209818288)) (node (lf 118208171532423) (lf 12819341499) (lf 53332555767885) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (lf 8191210140627843072142) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 14832771277) (lf 139104396091597)) (node (lf 83418980840616371454885892) (lf 7583703085) (lf 8855446076609906933904) (lf 8389369917)) (node (lf 101715631349909) (lf 68723570745373) (lf 121510733455517) (lf 3293467))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (lf 29140078370853) (lf 127007486173319) (lf 1892455)) (node (node (lf 113809185431687) (lf 1277980) (lf 113809185431687) (lf 113809185431687)) (lf 12483674284) (lf 5302181903) (lf 69826438094895)) (node (lf 117110136283269) (lf 33538661720085) (lf 188022327394326) (lf 1720444884026638398)) (node (lf 10404369013426501148690) (lf 4228309039) (lf 1826911) (lf 3375401))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436549) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 114910844690577) (lf 117659958689846) (lf 114910844690577) (lf 114910844690577)) (lf 12684992653) (lf 62127843434569) (lf 1144045712428351662)) (node (lf 47832447049751) (lf 170427993604118) (lf 1008925627905638552) (lf 3252619)) (node (lf 51131384569877) (lf 140200551768223) (lf 123710025195735) (lf 3375413)))) (node (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (lf 88521357615255) (lf 117111747322053) (lf 53332690051153)) (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360903) (lf 14631420108) (lf 1080992019110232232)) (node (node (lf 29139004465171) (lf 1966192) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 132505178579145) (lf 1024085)) (node (lf 7896026205551422750854) (lf 1548349) (lf 53332555702301) (lf 3178773))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (lf 123705863954589) (lf 56629748359175) (lf 9445746396616225063072)) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 101716168319113) (lf 15906480325) (lf 130307497500845)) (node (lf 99516339626131) (lf 7583703057) (lf 121510599237781) (lf 141304224522429)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 123709890928797) (lf 3440925))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528088969221) (lf 1035945575865442438) (lf 1612349146718330950)) (node (node (lf 96217938911367) (lf 1294366) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 14966989007) (lf 140203907735783)) (node (lf 17044108140563) (lf 101716973625493) (lf 999917878962077846) (lf 141304359002353)) (node (lf 120407060603027) (lf 8523341871) (lf 53332690001999) (lf 3522857))) (node (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1368103) (lf 128107668906183) (lf 62129453998121)) (node (node (lf 7674638256168252850316) (lf 123158724870216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 44535388905489) (lf 13577312605488510992432)) (node (lf 84023517546408279781031942) (lf 101717107974313) (lf 6376104027) (lf 3326211)) (node (lf 10478164998020038606868) (lf 4228358193) (lf 140202833862871) (lf 3522869))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (lf 121508719763613) (lf 21475344432) (lf 140202699612375)) (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (lf 56627600613383) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 1812111379) (lf 1736788) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 62127843385361) (lf 141303419363561)) (node (lf 100615985504407) (lf 101717040857240) (lf 14967070875) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (lf 87421577519247) (lf 125907571875973) (lf 193520556802128)) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (lf 1035927981531652230) (lf 5436448781) (lf 68727060930605)) (node (lf 29138736029701) (lf 1450033) (lf 132506252353737) (lf 2089191)) (node (lf 1261021641035644936) (lf 4094074925) (lf 105181121531399715726983196) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3391821) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 69826572574823)) (node (lf 117108525703317) (lf 97318390276241) (lf 118761551593620) (lf 139104060407996)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 121510330736797) (lf 3522847))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 22541666164743) (lf 22541666164743)) (lf 99517413531813) (lf 57729796874249) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 13893165199) (lf 132507191861423)) (node (lf 47830836387863) (lf 103366241058964) (lf 123709622509721) (lf 141304291885280)) (node (lf 981871590655615122) (lf 69823216672799) (lf 69825364451415) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (lf 8117414157133615939732) (lf 55530505183301) (lf 122609976598687)) (node (node (lf 110510650499205) (lf 3211631) (lf 110510650499205) (lf 110510650499205)) (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 132506789388489)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 123709085573321) (lf 9445818464107210014928)) (node (lf 100615985488019) (lf 4094124059) (lf 68725987057755) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (lf 8191075032088930599054) (lf 954875284611965060) (lf 123709622460577)) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 6241755149) (lf 139104396091621)) (node (lf 46731190509573) (lf 7583703087) (lf 8855446076609906966728) (lf 1892535)) (node (lf 119307280507017) (lf 8389107757) (lf 123709890978005) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (lf 1008894837821505688) (lf 118210990497927) (lf 127558718357668)) (node (node (lf 9961593105864873598982) (lf 139648178307096) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433773) (lf 7449747535) (lf 69826572574767)) (node (lf 99516339626117) (lf 797232803100295312) (lf 52232641372183) (lf 210015244632158)) (node (lf 50029859676187) (lf 4228341815) (lf 9298167940976811344028) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3408225) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 12101532530700077023240) (lf 57731273498665)) (node (node (lf 10035389090457605734408) (lf 1474612) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12684992677) (lf 8781650092566125265038) (lf 1144046262788341934)) (node (lf 47830836371475) (lf 1396149973036613654) (lf 119311307448473) (lf 3187075)) (node (lf 51131384569883) (lf 140200551866527) (lf 69825364418591) (lf 3178801)))) (node (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (lf 10551960965571011592206) (lf 55530236715013) (lf 9371954918371161129118)) (node (node (lf 92919001391241) (lf 3342703) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 1695949) (lf 1080992019110461640)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 123709085573265) (lf 9445818464106941382832)) (node (lf 118209782210711) (lf 12685107355) (lf 68725987057749) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3490121) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8191210140077751713934) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331913224) (lf 15906513101) (lf 139104396091565)) (node (lf 86321931657363) (lf 3288670225) (lf 8855446076609772716176) (lf 68726792364093)) (node (lf 101715094446217) (lf 95509714816837451367415836) (lf 139103053766813) (lf 3326235))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (lf 55528357437477) (lf 1035945575865450695) (lf 61029942616135)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 7449862223) (lf 13503521126143398363182)) (node (lf 6641530511650192507012) (lf 1387141674136010772) (lf 1540282755446259734) (lf 1720444884026638398)) (node (lf 87421711769747) (lf 4228309023) (lf 53332690034775) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (lf 810742502202318980) (lf 128106595147973) (lf 62129454227529)) (node (node (lf 6493974569610265067656) (lf 1490998) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 62128917192783) (lf 1974385)) (node (lf 47832446984199) (lf 1396149973036613654) (lf 1008925627905540248) (lf 3260675)) (node (lf 51131384569869) (lf 860289795624386718) (lf 140202833862875) (lf 3391797)))) (node (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (lf 105014166282395) (lf 125907840344261) (lf 1585320401457348688)) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338427527) (lf 1679437) (lf 1941613)) (node (node (lf 46731190509587) (lf 2064508) (lf 46731190509587) (lf 46731190509587)) (lf 12819226767) (lf 114912724066449) (lf 1024053)) (node (lf 1253401) (lf 4094124085) (lf 68725987057693) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 56630687948871) (lf 1876069)) (node (node (lf 774704907479523460) (lf 3539327) (lf 774704907479523460) (lf 774704907479523460)) (lf 6789194545579406164104) (lf 13758931085) (lf 1080994217999302828)) (node (lf 117108525670547) (lf 91882494582086001678942224) (lf 119311307415701) (lf 139104127525053)) (node (lf 7969714099905612644488) (lf 103915996946589) (lf 139103322218701) (lf 3490077))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (lf 29140078338053) (lf 1646665) (lf 1612349146718330918)) (node (node (lf 113810124955783) (lf 138549069316126) (lf 113810124955783) (lf 113810124955783)) (lf 4094009381) (lf 16040730831) (lf 132507192058063)) (node (lf 30238247673875) (lf 103915996881045) (lf 123709622509781) (lf 141304359002337)) (node (lf 102815008776339) (lf 8523341855) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 84122371432583) (lf 3424615) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 128107668906181) (lf 13282160193960349040712)) (node (node (lf 7674638256168252850312) (lf 126457259802696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 62128917192781) (lf 13577312605488510795824)) (node (lf 87421443301523) (lf 101717107974297) (lf 6241869851) (lf 3350935)) (node (lf 10478164998020038557708) (lf 175926021685296) (lf 123710025162911) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1542491c3d70805 0x17742a849258872 0x172446a4927887e 0xe741d487471253) (w 0x24b645388709257 0x24c6310892f8f56 0x180c11a805909dd 0xb4c189831703d6)) (q (w 0x1e2c42a855683d7 0x24d60d489338f4e 0x17842ab49378bc2 0x24ee45b88549273) (w 0x21643c288810cc1 0x19d414285570f0b 0x22dc3ff493d8872 0xdcc4a0c7a7127f))) (q (q (w 0x4ac4a2c1a51287 0x252645888ae928f 0x252e033806f0009 0x1d424a6c16d0349) (w 0x35407d494f8d8e 0x10c24a8c49d018a 0x150c2a286af0066 0x43c0f249538e82)) (q (w 0x24ec3d349558402 0x1d4a4acc55312af 0x256e42b87831172 0x214463833711d1) (w 0x5d41b9495d80fe 0x258645b88b492bf 0x258e1b382bd06c5 0x17bc4adc95b0aa5)))) (q (q (q (w 0x111c2ae496582ea 0x10942a349678bf6 0x24e24b5c15512d3 0x9040e2493982ce) (w 0x240c2b7890692db 0x240a4b8c8cd12df 0x23344b9c9130ae2 0x1eee45887ba92eb)) (q (w 0x205a4bbc14d0a89 0x1abc3a049799162 0x25f6455883c92f7 0x21b24bfc4950f22) (w 0x260e45a8981916e 0xe0c47449858c4a 0x23f42b78904930f 0x15c42b688fa91fb))) (q (q (w 0x229c3fc48fb91fa 0x220444f88588ff3 0x2416458884e91fb 0x21524c4c6af0c95) (w 0x262e2a889819302 0x20744c6c87710e9 0x1fda4c8c625131f 0x10742a1499392f2)) (q (w 0x265e4c388ee932b 0x1d4a4ccc44f0ab9 0x22dc40a499b87b2 0x267e3af8744933b) (w 0x20520bcc7a102f1 0x26861b887a1927e 0x8e411649a3880e 0xc241828370934b))))) (q (q (q (q (w 0x269e20e854a860b 0xdc24d4c239045d 0x149c31e49ab8ffe 0x162c34f8746935b) (w 0x26c645b8898935f 0x53448349b390f6 0x1abc3a449b591de 0x1dee3bd87a4936f)) (q (w 0x18923d2c7870f7d 0x21ac42147bf90da 0x26e616684950fce 0x15424ddc14106c5) (w 0x113c00649bd89aa 0x1e0c428853a937f 0x21462cc81fb0f7a 0x1fa6166877f0fd1))) (q (q (w 0x1d124e0c29906f5 0x17242a249c38786 0x18944c78406938b 0x1234259848e938f) (w 0x272e17382d49393 0x23da4e6c8b10fed 0x1ad43a449cf8702 0x270a4e9c5cb13a3)) (q (w 0xf0c1b149d58b92 0xdea4ecc15313af 0x267445a49db8526 0x277e4c9840893bb) (w 0x26624f0c26f06cd 0x91c0df49e38bea 0x279e45b887a93cb 0x18ca4f4c6af0e1d)))) (q (q (q (w 0x1f9c16649eb8b7e 0x27b62dd899e8fcf 0x27be12086050c75 0x270a45ac9b11169) (w 0x7742c449b18b86 0x27c64ee894e83bb 0xd5a4f9c7a10805 0x277e12d833913be)) (q (w 0xdba4fac099037d 0x1c6c465436f8f42 0x26ae3c589aa9197 0xdc24d1c3d91345) (w 0x205420149f787b2 0x27ee4f9837093f3 0x25e445749fd87b2 0x27fe0a181c6915f))) (q (q (w 0x28063eb88a71031 0x138c2c3c5870c25 0x193a501c235045a 0x216c2a84a058846) (w 0xdc44038a078f0e 0x215a504c3d90bbe 0x283645c8a0b914e 0xf7c2034a0f8aa2)) (q (w 0x1e2c42a85509423 0x285645388329427 0x28662378a1790e2 0x229c4014a1b8c4a) (w 0x28761b888b91007 0x22943b94a1f8ea6 0x1b02510c0050fc6 0x288e325864f05e6)))))) (q (q (q (q (q (w 0x1b0417682f30591 0x289e1e082d4944b 0x226c514c8a70fad 0x289e1dd8a269457) (w 0x28b62348a131061 0x28be3c188570aa1 0xdd2518c98d0c49 0x20fa3c5c78b0ffe)) (q (w 0x177c2a84a33914a 0x76c2db8588946b 0x28e635c864a946f 0x193251dc3d9080d) (w 0xf1416a4a3d8d72 0x260c3a943bd877a 0x29062f28625147f 0xe641fc4a4387be))) (q (q (w 0x1df2522c235045e 0x21dc42d477d8efe 0xd8a523c8070eff 0xf6450f4a49827a) (w 0x1e1c40383709497 0x263c2014a4d90b6 0x1882528c621149f 0x140c313498b9316)) (q (w 0x1c5c176870e94a7 0x295e4c0862094ab 0x201c3c3885b0aa9 0x201c1ba4a5986ee) (w 0x1b0a42dc85b0f0e 0xad252ac70f14aa 0x20dc3c387db0672 0x1e1e33e850308de)))) (q (q (q (w 0x20da49bc167126d 0x296e3ed883790ee 0x1ec252ec2b508de 0x142431247b18f12) (w 0x2986278862694bf 0x298e3ba87730009 0x8c2498c9310355 0x1d40d44a6583b2)) (q (w 0x29a63f4889694cf 0x1f723ebc92d0fad 0x1e2440447dd8f12 0x140c33e846e9013) (w 0x1ff63c487fc925b 0x189a510ca210599 0x1f8c1664a6b942e 0x29b603d846c8fc7))) (q (q (w 0xb5241fc83f0929 0x2272537c3bf0772 0x29c6439889d913e 0x1622539c6270e06) (w 0x29de3058a7583b6 0x1fde3fb88b10f51 0x207c38187891145 0x206440189f68f13)) (q (w 0x29ee177836294f3 0x251e0b283e7128d 0x1eb441ac89f1069 0x27f253fc1ab14fb) (w 0x2b41094a81873a 0x1e04427853a9507 0x2a1640c84068f03 0x24b603d8a7f1259))))) (q (q (q (q (w 0x6ac543c92f0c4d 0x2a2e35d864c9513 0x6a2546c16506ed 0x1ea24a0c3771282) (w 0x1db40024a8f920a 0x216c2aa476d8ede 0x1f6644f87d88edf 0x255c2aa4a918f5a)) (q (w 0x2a560b6894d1527 0x6a254bc5990c41 0x252c0028a9982d2 0x1eaa3b9c7750ee6) (w 0x1eae40c8775914e 0x2a6e203894b834a 0x28d254ec3d706ed 0x213a54fc5df14ae))) (q (q (w 0xf4c534484f92f2 0x1d3c3a9830b0dae 0x2a8603881aa92f3 0x266a4cec99d10a9) (w 0x1e0e42b87831172 0x193a42bc5df0aae 0x1eac0d44aa3885a 0x6aa553c409154b)) (q (w 0x19ec1594aa9824e 0x75c107425b84b6 0x155c4c086249557 0x29f653e81a8955b) (w 0x152a557c34b01f9 0x1ec12d4ab1885a 0x2ace0eb811284b7 0x263c3134ab5827e)))) (q (q (q (w 0x2ae62818aac956f 0x14ba55dc08b01f1 0x2af607f80f70972 0x1ffc55fc8b70fa9) (w 0x2b0604b80fe8fff 0x83a561c3e712c9 0xf7c3a94ac583b6 0x12544be8868958f)) (q (w 0xf261cb83c892fb 0x1022564c09d038d 0x189c43a8877103a 0x2b2e19b840890eb) (w 0x2b02566c2ef0795 0x177c4cd4ac1869a 0xdbe1b78406959f 0x11b2568c5ff0c69))) (q (q (w 0x49454a4ad394b6 0x2b5e34f864c95ab 0x10224a5c94b0811 0x17bc5634ad98762) (w 0x2b6e54881aa958f 0x2b7603d867d056a 0x19f456fc07b0569 0x2b8e2dd854295c3)) (q (w 0x1d0a572c10d02b1 0x141c2374ae785da 0x2bae06b80fe95d3 0x26e2576c6c70e9d) (w 0x22e2577c1cd039e 0xb441fd4af1914e 0x2cc10943fb859e 0x215655f885495e7))))))) (q (q (q (q (q (q (w 0x2bd633188fd0aa9 0x2bde168827906c1 0x26e257cc2f10425 0x197257dc6d10da6) (w 0x226a57ec6fd1366 0x22643804aff914e 0x2c0e02681c49603 0x21fc45388b90ead)) (q (w 0x8b42fc81e88eaf 0x2c1e28d863c960b 0x2bc443f4b098b7e 0x220644f888095e3) (w 0x18ea585c5150c75 0x17ec31d4b0d8bfe 0x170431e4b0f8a2a 0x21ee55f887a9623))) (q (q (w 0x28824ffc09313fd 0x7340e580c90196 0x702064c2190436 0x2b32065c1c5004a) (w 0x72e1b28363072a 0x20ca55fc14506d1 0x11c4381883395fe 0xe6a566c0790a0e)) (q (w 0x28342a9439b83b2 0x2c4e0ec820e95ff 0x272a58ac6af0e85 0x5342a349cb8626) (w 0x2c6626280c4962f 0x2bba3bec77d0009 0x29e0fe81ff014e 0x11c2577c5f50ab9)))) (q (q (q (w 0x10e452c4b1b80f2 0x2c7e06b8234963b 0xd92590c0d101fd 0x27743aa4b2384ea) (w 0x2c96363840513bb 0x1b1c380883308dd 0x29ec1b24b278a0e 0x24003819c94f7)) (q (w 0x17bc1ef8b24833b 0x2ca636386fc964b 0x101440fc821103d 0x1012596c8bf1657) (w 0xc6c11a4b2f87be 0xdea18dc3f106f6 0x10e43304b318622 0x17bc57f8ac69667))) (q (q (w 0x2cde06c84ee966b 0x2bd6363843915e9 0xd942a3842304f1 0x149c344848e9673) (w 0x21fe453887e9677 0x151a453c5bb0a89 0x1e45744b3d8052 0x22e42f78a2e967f)) (q (w 0x2cb65968ac6945f 0x20843e34b4187be 0x2cee2288b3a8f8f 0x106424a8a331049) (w 0x15b42dd89768833 0xb417882789467 0x259e2b289669687 0x2cca5a2c563162d))))) (q (q (q (q (w 0x5d454e4b338cda 0x2b9e1e08ae6953b 0x2b324dec5eb1379 0x19c457a4acd8676) (w 0x7ae18a81ea95eb 0x12593c671164d 0x1dc400247798ef2 0x163bb80048ee3)) (q (w 0xb32085c79b0215 0x1f8416647778fbe 0xb363f282cc8f37 0xc3a172c7eb05c9) (w 0x202c1c9430f8fda 0x1f7e41d84948727 0x12523f0c83d0929 0x210c24a47e59082))) (q (q (w 0x125642284948fd7 0x1362258c8470961 0x217c2c044d99092 0x1f0e45b87c28b03) (w 0x160226cc8b709b1 0x22c40854581916e 0xb9645882e48217 0x1e5a258c8b10961)) (q (w 0x227c1874797913e 0x1ebe43b87ae861f 0x1f023e2c8770f89 0x20843cc47c19042) (w 0x1fb645488288f33 0x1f7a3bbc8a90eed 0x22ac3b847df9152 0x1e6e455879a8ee3)))) (q (q (q (w 0x1f2a3f0c8ab0fc1 0x229441247cb914a 0x2086452882c9017 0xb32002c8930009) (w 0x224c3f242cd9126 0x1e4e43587928fcb 0x209a3dac86b0f69 0x21ac432482590d6)) (q (w 0x1de64358778904f 0x1e523f5c86b0fd5 0x204c3db47959026 0x1f4e40987d28f6f) (w 0x254a3c7c8130f1d 0x19f456648138932 0x7ae00581ea9053 0xffa416c00712a1))) (q (q (w 0x20ee1eb895f0f42 0xd9453d802704f1 0x149c2138490907b 0x60400648418d1e) (w 0xf5c4af48438316 0x211e4048372908b 0x9bc1b24849917e 0x17dc300849c90bf)) (q (w 0x21ae17b874490cb 0x1a5424748778d7e 0x17a43f548938a4e 0x9b41b2489f8bda) (w 0x21de43b8740914b 0x1804454c5150c65 0x150c25e88769157 0x22de2dd88b18e82)))))) (q (q (q (q (q (w 0x1c0a41dc3a91075 0x142415b89519456 0x23724a9c33b00ea 0xac2515c37302ca) (w 0x15842a34acd9402 0x2d261ce8408968f 0x2bdc5a5c03106c1 0x2d36281847095ef)) (q (w 0x6ac547ca8f0a75 0x11c25a7c599024a 0xa1c5104a6b94d6 0x2bdc1b14a218502) (w 0x2d460af8a6295ef 0x1b1c5a9c2850cbd 0x2d5e2ec875296ab 0x2d6627b84ff0929))) (q (q (w 0x2d6e1098b4306cd 0x6aa5aec6a10df5 0x26bc3814b5f8242 0x176c31049af8c4e) (w 0x6a41b682b48bb7 0x2d8e19c840896c3 0x228a51bc609146d 0x6440894b658f62)) (q (w 0x2da609e81d716cf 0x2d863ee87b116c1 0x5f43d1c0050f45 0x1fac44686ac82fb) (w 0x2dae0b4877c8d5b 0x6a45b6c1290236 0x46c0d24b6f8356 0x19c3be4b7182be)))) (q (q (q (w 0x2dc45b78b7380de 0x2dd64c1862096e3 0x2dde2c685d916ae 0x1df45bcc15f06e5) (w 0xadc15a825d0506 0x24525b9cb7916e6 0x176431046798cf2 0x12725bec58d16f7)) (q (w 0x94c1b346078c0e 0x203a5c0c11516ff 0x8d2407c3b7059a 0x2e0415b4b8381a2) (w 0x1c8448a4b818356 0x1e7a5c3c907170b 0x16445bd4005800a 0x2dee25f80c48f3f))) (q (q (w 0x2e260af81170349 0x12525c5c2850cc1 0x112c2444b8d96e6 0x2e46396891a971f) (w 0x54c2a24b938d8e 0x16cc24e4b958b92 0x2e5e3a187450982 0x23da5ccc5c51329)) (q (w 0x182424e4b9b8e62 0x207c5084b9d8c1e 0x28462f2862510f2 0x1d3a5cfc1170ef1) (w 0x1b1c32e4ba19176 0xadc32087029747 0x1ec2098470974b 0x2ea61418374974f))))) (q (q (q (q (w 0x2eae056808f0201 0x1bea590c0831641 0x13fc3134bad8d3e 0xf8e1f18752975f) (w 0x6a25a8c16916a1 0x5941b94bb180f6 0x26660ca89989767 0x10940a08bb5801a)) (q (w 0x2ede2b085430a8a 0x2e240d4812116d5 0x179446e4b6b8356 0x22fc3e382189713) (w 0x2eee4b087529773 0x152425f802f0861 0x15125dec1530426 0x1be43134bbf8ac2))) (q (q (w 0x2eac590800c8df3 0x2e265c489209643 0x23525d5c7291241 0x6540064bc18762) (w 0x1c6c48a4bc38322 0xc041818750978b 0x2f2608a81aa978f 0x142c425c7df1095)) (q (w 0x2f2e18e8a268a17 0x2f3618082ff06ed 0x6aa002c0050269 0x197209ac06f0252) (w 0x1fca5e7c4d109ae 0x13cc41f47f394c6 0x46c08b85aa97a3 0x20fc3f28a6310c6)))) (q (q (q (w 0x2f561e9875297a7 0x11ba5ebc69f0e81 0x133c3a74bd980f6 0x100a5edc5e30c4a) (w 0x4140024bdd87a6 0x2f8601a800c97bf 0x100a5f1c07b0355 0x11c25f2c3a307a2)) (q (w 0x15845de4be78a0a 0x2fa61e18b950476 0xaca54cc0671531 0x17245f44beb803a) (w 0x97403782b697d3 0x6ac54882b697db 0x2fc60a9854897df 0x2e063d887dd1701))) (q (q (w 0x1d0a5f9c16506e9 0x2fde1e08bf58d6e 0x2fe606c851901f9 0x1aaa5fdc75d0e89) (w 0x1b5a355c7eb111a 0x208441f488d912e 0x2ffe49781a897fb 0x1f9a5eec3a317b9)) (q (w 0xd9a600c3290662 0x1d745fb4c038786 0x189450b847097ef 0x301e40f8bdc980b) (w 0x2c82604cbbb1029 0x20441f54b218476 0x204650082b487d7 0x2dd44cd4c0b880e)))))))) (q (q (q (q (q (q (q (w 0x303e4c1899a981b 0x25ac0a08a7b1671 0x1ca40ca8b889673 0x2ce4006844f0aba) (w 0x25ac2ea87310712 0x2e2640f84029673 0x2e02608c721120d 0x189a5a4c81f1692)) (q (w 0xeb43f34a199432 0x10241e983dd1703 0x2e6c4864c13880e 0x305e6048402982b) (w 0x21841e985ab0742 0x152260cc7df1372 0x21e420587b11792 0x2f4a60dc625180a))) (q (q (w 0x6ac5f682b50086 0x20643ba8a290352 0x1fac43085ab1826 0x2fb603d867b0fbe) (w 0x100a5eacbd51371 0xe84609c7751032 0x12544dc8b6b96d6 0x45453f4c1d8b3a)) (q (w 0x8ec4838b5b174e 0x307446a83c317d2 0xcdc1948331118e 0x1ec48a867b0552) (w 0x12a45f64c1d8b16 0x2d2441c8ba708e2 0x19ec48f861d183a 0x178c1ec807b122a)))) (q (q (q (w 0x2e9e2f288dd0bb2 0x1ec441f8b790ee5 0x21e420b840f1012 0x1ec33d862714d6) (w 0x23545f48c108ee7 0xcc446389b916d6 0x1ec48a83370652 0x28a45b94b6b892a)) (q (w 0x101c40a8819127e 0x1dcc27c849516d6 0x17642f288dd174e 0x245433d891f0bc6) (w 0x104c483477387b2 0x2dc2209cc051836 0x125460c88bf0f62 0x2dae198832917aa))) (q (q (w 0x22fc5f488091455 0x16445ab890711aa 0xcdc4638b6b0b1a 0x1ca449083d9123e) (w 0x24fc5148b8c9457 0x22fc40a881916ae 0x13cc5158b49080e 0x19ec2c584130946)) (q (w 0x1dcc1ec807b122a 0x266a209c7291242 0x104c6064a2b92c2 0x305439489210ee6) (w 0x104e5e2890d1206 0x1d523b9c7ab0355 0x27742034b4992c2 0x172c2db849c93bb))))) (q (q (q (q (w 0x30442b08b3896d7 0x2eda59cc2a9033e 0x7bc2014b71973a 0x1dd43e188190432) (w 0x23740b281a50f4e 0x162c2a2811516e2 0x2e6446a8c0d0ac2 0x30441ec8561172a)) (q (w 0x24542098c151672 0x2f143948921123e 0x2e742ae4413921a 0x302420347c39786) (w 0x2dc64c686269673 0x11c25b9c87b0569 0xaca5c6c7ad106a 0x24fc1b94ba7850a))) (q (q (w 0x86c3ca80cc976f 0x1136226848e8f2b 0x2fa6288851d0939 0x15142a384bb0861) (w 0x3036004814117db 0x14642e8823b01f1 0x1d4a60cc49b01b2 0x1dcc2034b7596ea)) (q (w 0x307e1ec8372983b 0x2212610c5e50ea5 0x20241b84c239012 0x178c2ec87ea984b) (w 0x178c2ec883e984f 0x30ae4b087509853 0xffa4d5c9ab0fa9 0x2d244364c2d9402)))) (q (q (q (w 0x30be45f87549693 0x1982618c98f0c41 0x2dce337828516e6 0x30ce40387af0345) (w 0xad4548ca910351 0x207c5b08406986b 0x2d8619c862510f2 0x14ba61bc35b0e89)) (q (w 0x167c3104c3989b6 0x6ac49786249877 0x30fe223849c987b 0x2052620c71b122d) (w 0x5040064c43976e 0x311e5388622988b 0x27264e484330919 0x2a12624c8790c4d))) (q (q (w 0x14ac2474a858eea 0xa144d14c4b8106 0xa42434c4d8672 0x10cc2434c4f891e) (w 0x314640a84068867 0xad2629c3d91456 0xa141b74c558fae 0x31660a0854698af)) (q (w 0xd8a62dc2851815 0x20244fb4b4b9696 0x2d561428b55110a 0x101a62ec3d706dd) (w 0x260c3a74c5f93e2 0x1b8c52a49838c42 0x318605a821294ab 0x318e35a85c50e81)))))) (q (q (q (q (q (w 0x31961a280d701f9 0x319e0a98a6f06c5 0x2772634c0d101ed 0x1bca635c5e507be) (w 0x1dc5f34c6d89be 0x31be03481a897cf 0x594638c3d706e5 0x31d625e843098e7)) (q (w 0x189263bc43508d5 0x11c2214bcf979e 0x5941eb821a808f 0xf5414483708887) (w 0x31ee145837498f3 0x1f9c3f1877916a2 0x133c265865c98fb 0x11a25e7cbcf099f))) (q (q (w 0x223c36c4c7f886a 0x3fc01180fc9903 0x3216259849c9907 0x173a643c3330811) (w 0x18922e7c5d30932 0x8c06245d38a0a 0x188a644c0fd01fe 0x5141b14c8b8a02)) (q (w 0x323e287863a991b 0xc7c0714c918c06 0x126c2fc8231045e 0x13ac02880e481c7) (w 0x130c10480c481cb 0x3e407f82eb0056 0x826271845c8057 0x130e0498149038d)))) (q (q (q (w 0x152a649c7630e81 0x227437d4c958b76 0x10e45934c9790b2 0x18844c08552964f) (w 0x326e04581c69933 0x1c0a64ec93b1249 0x14245394c9f8a12 0x6140e24ca1867a)) (q (w 0x329603f823f1947 0x3262653c6c70ea9 0x29ec13c4ca98b16 0x402656c3651957) (w 0x26cc3314caf8166 0x1acc139864c9963 0x32d62f086249967 0x6f265bc93b0aa5))) (q (q (w 0x155a65cc1430116 0x9f41bd4cbb8872 0x5840b5877c997b 0x330624a8553197f) (w 0x1b3421b89bd09b1 0x23f432e44d99276 0x22d437d49bd8aae 0x330e2118542916b)) (q (w 0x1dc5934cc58ad6 0x33262af8544998f 0x1d6a665c93b0aa9 0x20c42374ccd862e) (w 0x33462dd8748999f 0x8d2669c5270e31 0x1d42029c37b00a6 0x175c64c4cd595e2))))) (q (q (q (q (w 0x5b42aa4cd78b1e 0x150c019854499b3 0x2a3e54781a499b7 0x69266ec1250b32) (w 0xf5c2034cdf8246 0x4942cc853a99c3 0x1e0e2ef878299c7 0x217254bc5df152d)) (q (w 0x1b943ad4ce5908e 0x1d6c191823499cf 0x5d42f08c9899d3 0x33b62b6897699d7) (w 0x33be29385650c65 0x33c60a884250a95 0x1d8c679c52d0c71 0x33de13a836699eb))) (q (q (w 0x79a67cc34501ed 0x18d20f3c2470482 0x33f62fd8cfb8a1e 0x33fe37186010eb5) (w 0x151a680c42d0a91 0x18143ad4d038846 0x1b8c308875a9a0b 0x34262e487469a0f)) (q (w 0x1ad4219cc4f0865 0x313e66985270aca 0x336a685c6af0c99 0x8c0df4d0d8b76) (w 0x692687c1430426 0x2dd2688c55512ae 0x8fc4fa4d1387ae 0x205c4828ce29a2b)))) (q (q (q (w 0x151425d85469a2f 0x346e37087129a33 0x101a68ecc430805 0x20544914d1f866e) (w 0x348e1ec87509a43 0x253a5d9c3e71765 0x16e42a54d2587b2 0x34a625e86be9a4f)) (q (w 0x654229c4530ab9 0x34ae3e28806832b 0x59463983d70432 0x1abc35a843098e7) (w 0x79c0c282349a5b 0x1dc0d441e78016 0xf641428a1e9a5f 0x28261428a089a63))) (q (q (w 0x1d52699c2850edd 0x1a4c5024d3587b2 0xf3406382349a6f 0x2d1e2118b46818f) (w 0x271269cc5611731 0x123269dc563028e 0x80c3a24d3d88a2 0x35062ff89989a7f)) (q (w 0x350e28d841f0911 0x12726a2c76312f5 0x114a4f1c96713c6 0x24c4204453831a) (w 0x113c6a189e29083 0x1b024f1c087031a 0x17d42c44d4385f2 0x35262fb85889a8f))))))) (q (q (q (q (q (q (w 0x352e26e84df0eb5 0x314a6a6c4b30a85 0x5b460f4d4f8672 0xcf428387009aa3) (w 0x355617b86c09aa7 0x1c026abca151031 0x227437f4d598672 0x30be4048c2e9ab7)) (q (w 0x1d526aec15b06e5 0x27441e4d5f930a 0x149405a81009ac3 0x35961e189b69ac7) (w 0x1c5a6b3c3c31629 0x108c2434d698a22 0x35ae22385110d1e 0x123a6b6c2a90d35))) (q (q (w 0x13742444d6f8892 0x6342ae80871ae3 0x35d604381be9ae7 0x15126bbc5e10c41) (w 0x12426bcc14d0ac6 0x4ec6814d7b8a4e 0x35fe04381c49afb 0x13c431c4d818316)) (q (w 0x26de3b189b69b07 0x3616357875d0e81 0x16ec6c3c75f0e81 0x362e0a683649b13) (w 0x363601480330385 0xd926c7c4990c2d 0x70a6c8c26f0272 0xdf442f4d619ac2)))) (q (q (q (w 0x14fe29f864e9b27 0x29526cac08f0911 0x29563b084970a2a 0xb5453783ef0735) (w 0x36661a583451b2f 0xd826cdc3170de5 0xd0c3884d9d84de 0x367e3a483bd0dc2)) (q (w 0x3686256857d0929 0x192c177803504ed 0x1984183828c9b47 0x144c59b428d8cba) (w 0x36961de8746966f 0x351a6d3c1410225 0xe640f44d478b62 0x143c28d849c8733))) (q (q (w 0x36ae0b683729b53 0xe5416a4dad927e 0x1d143a082f71b5f 0xb401182be9b63) (w 0xc401282be8047 0x8be1cc822e9b67 0x26521ccc14914f5 0x2ea413049958b72)) (q (w 0x1f8c3bc87cb02ee 0x13b43784ba98fce 0x177c2a946f18646 0x201c3bf85529b6b) (w 0x257e4af8db782ea 0x20546dcc961158d 0x2ccc47e85569b77 0x52459148fd8872))))) (q (q (q (q (w 0x304e60981a49b7b 0x36fe03d8439126d 0x30726e0c5031431 0x229260ec075066e) (w 0x15844b548a582aa 0x37162c585489b87 0x371e13680250589 0x1d3a6e4c1671669)) (q (w 0x1d40d54dcb8bbe 0x373e3ff89f69b9b 0x197a6e8c5bb1af1 0x2c526e9c8051102) (w 0x3756357864d06b2 0x2a2a42dc85b0aa5 0xaa41c44dd784e6 0x376e27886249bb3))) (q (q (w 0x10ba3abc7570cbd 0x14143134ddd897a 0x378621185489bbf 0x1f526b4c6e31ad1) (w 0x12dc3254de38f16 0x26b62b889ac9bcb 0x379e26282f90d7d 0x1112564c5711591)) (q (w 0x16545d7482b9056 0x37a63c18db4975f 0xd045754deb82da 0x37be2b688a69bdb) (w 0x100a6f8c4dd0c79 0x128c2d54df387be 0x149c2b5863c9beb 0x37e621a848c9bef)))) (q (q (q (w 0x1c626fdc05f0565 0x18ea6fec6b50a42 0x229a6ffc24b0a5a 0xc9c3884e018abe) (w 0x38165788aec9c07 0x350a072c22b01c9 0x15946a0422b898a 0x350e2b08cc29a83)) (q (w 0x22aa6bec56f1af9 0x12d46a648ab8ec2 0x33f62b28cfc9a9b 0x359a420c5711081) (w 0x15846b54d678eba 0x36461c18d909ad7 0x229a409c5b31025 0x19ac5d14e078ad6))) (q (q (w 0x278e2b489e29747 0x22da0f5c49b03d5 0x125c60c48b78ebe 0x13662f584d89833) (w 0x367a627c763189d 0x125c29a4d9f8d16 0x126c30c45358a6e 0x19bc5a945378c2a)) (q (w 0x136627a84d88c2b 0x1866474809b118d 0x2d4e47480890019 0x38262c685950929) (w 0x35925cfc121173d 0x379c1094d658b86 0x33ce3b08cf29bcf 0x270a705c28506e9)))))) (q (q (q (q (q (w 0x12f43a44e0d8b6e 0x69c4ab8cd89c1f 0x255e0b6807b0872 0x10e4708c1610aa9) (w 0x25664ac81a49c27 0x197a70ac7f3067d 0x191c2184e178606 0x10e432e4647806a)) (q (w 0x31b618b8c6c9c33 0x386e35b83c10e91 0x3876293856b0c65 0x17ca70fc1610aa5) (w 0x15522f9c7e110d2 0x332c43648698872 0x31160aa8c449c43 0x31142a484750a89))) (q (q (w 0x8dc11c81e888eb 0x5c41ba4e23846a 0x389e18386da9c4b 0x4c63b6879d0261) (w 0x992714c2d904c9 0x52464d4e2b8f92 0x60c09c81c09937 0x5346558d8a9c5b)) (q (w 0x17942f089109957 0x236c2ef88e09c5f 0x115c02e48e19c5e 0x155a717c3230dce) (w 0x17bc2a949819302 0x37c431b4e3182ea 0x5c40bb81309be3 0x170c3a34e3382da)))) (q (q (q (w 0x14842e086389c6b 0x38de2af8ae28b83 0x1bec38082dd0d59 0x26164c28aec9c73) (w 0xf6471dcc430801 0xc7c17a8dae9c7b 0x8c44d4820d041e 0xdc4021817a863f)) (q (w 0x16c2ae4daf86e6 0x13c2ae4e3f80ae 0x5d41bb4e418096 0x10946ca4e4387ce) (w 0x39162f3874e9b2b 0x17a60b385e90aa5 0x26e2417c82f0889 0x1d02723c5e70bd6))) (q (q (w 0x6a2724c8770d76 0x128c3104e4b82ce 0x158c4864e4d8c4a 0xf7c6104e4f919a) (w 0x1de43e8828e9843 0x394e3f288629ca3 0x160c30b4df59bea 0x1b5c53188908c2f)) (q (w 0x249451a84d30876 0x5ce0b9855289a7 0x3084448cb89117d 0xb9c3894c2187be) (w 0x19ac3ab42e785e6 0x1db43c64e558d8e 0x140c380407d80fa 0x395e0b689588f1b))))) (q (q (q (q (w 0x14743874e59824a 0x1df424a4e5b8d6a 0x10241e78c009cbb 0x10dc2344e5f8806) (w 0x12ec7074e6189e6 0xb1c01382c09c1f 0xbe417b82129cc7 0x5e63b8817885ef)) (q (w 0xd82732c16712b1 0x15a44fa4e6786fa 0x4c6082813093eb 0x39a62ee85d7107d) (w 0x2c8a181c3030dad 0x248a735c14906fe 0x39b61eb83730f42 0x1882737c40d1cb9))) (q (q (w 0x15bc2a54e718b2e 0x2292739c4250296 0x5542a448a586fa 0x39de0a683629ceb) (w 0x71a73cc17514b1 0xad273dc1c5021a 0xa141b84e7d8ffe 0x2a361428a8c9cff)) (q (w 0x69a740c40b0a75 0x52c0e34e838f62 0x3a1e21c84689d0b 0x20ba744c4350ccd) (w 0x5c42a9482f8efa 0x15e02b8b029d17 0x15602c80551489 0x3202cc5df18a5)))) (q (q (q (w 0x32aa581c033021e 0x61c4b64cab86fe 0xe7c1d387e89d1b 0x264e4c984009d1f) (w 0x3a461d183af1371 0x24d2749c6d30fc5 0x25844a74e9582ce 0x3a6640f84069d2f)) (q (w 0x26e274dca210561 0xd542044e9d8d96 0x27ce4f98daa9d3f 0x177c0b68aff1b95) (w 0x177c281898495ff 0x3a8e49d88689d43 0x3a9614687790fa1 0x287a753c9e71c31))) (q (q (w 0x2bfc2ef88570cb6 0x1efa42bc16d07b2 0x282c4924aff8a06 0x372e2ef8dcb1172) (w 0x3aa628185df0c3d 0x10224d9c9b31c31 0x1b1c4c14c319862 0x26e2756c5df1d57)) (q (w 0x392a757c6a30d42 0x1de23d5c4070f56 0x2a4c0d44eb19532 0x3ace3b984089527) (w 0x5b4424c8491335 0x2bb275bc3d91d6b 0x316a507c439141e 0x57c0d24eb987b2))))))))) (q (q (q (q (q (q (q (q (w 0x3af61e68b569d77 0x3afe2f186d10e9d 0x3b0612b8331056d 0x2ad2286c84b0a19) (w 0x12a4313484b831e 0x2caa55ac4f908e2 0x1a43f94b2b873a 0x2b423f9c33f00e2)) (q (w 0x1ec2384ad18aca 0x3b1629486349d87 0x1002763c3390e05 0x5b47054ec98672) (w 0x3b2e21a85509c17 0xdd2766c5950c4d 0x1f3a767c16d007e 0x128c3814ed18f36))) (q (q (w 0x3b561e684029da7 0x1f9a768ced1051d 0x309c76bc3dd07a6 0x2ac60a88ab09db3) (w 0x2bb241ec83d0379 0x5dc5314aed92c2 0x3b760a581c29db7 0x10ba3d1c7a31b5d)) (q (w 0xb8c3814daf8052 0x135c26687009dbf 0x3b8e0bb877c9dc3 0x16a2772c7631361) (w 0xada2d4c7e510c6 0x1d8c6b247e580ea 0x359619887e290c7 0x38a61598e290569)))) (q (q (q (w 0xffa773c33d0e05 0x21c0064ee99802 0x1abc34787189dd7 0x5141bf89d69ddb) (w 0x105421b8e5c9ddf 0x3bce2b88d149de3 0x1d744bd89c311a5 0x2fae0098bea91a7)) (q (w 0x3bd6009801d056d 0x15c4293868f090d 0x3be6068805c9def 0x194a77dc38d0ea5) (w 0x1f8a77ec6af0d1e 0x19421e8c3d107b6 0xc2406743db8e7e 0x103421d8ef09dff))) (q (q (w 0x3c06347864a9de3 0x12ac3814f038d5e 0x16a42568ed29e0b 0x1252769cee10afa) (w 0xd5a770cb591e0a 0x26ba782c2550766 0x1a0c32549af873a 0x3c260b883729e0f)) (q (w 0x1df401080170565 0xa142224f0b9c4a 0x3c3e0fa84029e1b 0xb8615882e104c9) (w 0xac2788c17f0019 0xaca789c253064e 0xa041584cbd997a 0x3c561ea87e68503))))) (q (q (q (q (w 0x1d1c26282f70d7d 0x3c5e1e1821317f6 0x1bea78cc1450472 0xfd46734f1b8956) (w 0xd8c78eca2719cf 0x3c861fa82d49e3f 0x61406f822f0469 0x8be056803681bf)) (q (w 0x1f9a791c6870c9d 0x3c7a792c39f074e 0x10ec2aa4f278eba 0x1d6c37882349e53) (w 0x1bc616a872707de 0x1d0a674c3f519d1 0x33a451386f10d76 0x1d6a378c75f0482))) (q (q (w 0x37e42aa4f2b87ea 0x3ca26fcc15b0362 0x8fc4604f2982ee 0x91446148c18472) (w 0x71a460c8c111a2 0x3c745fd48c3812e 0x33a451348d18eba 0x3c8e1378f229e5b)) (q (w 0x3cbe04e85710385 0x1d12798c0d701ed 0x1840d44f33877a 0x27060c589c09e6b) (w 0xb5266fc16719bd 0x83c0598f3783b2 0x3b1279cc3bd0426 0x9bc7334f3b8ae2)))) (q (q (q (w 0xfc41f682d49ccf 0x3cfe18b8a269e7b 0x147472d87430e32 0x37402e4e5b8d6a) (w 0x75c18f4f41852a 0x3c7e3028f1e863f 0x2444628d910019 0x25b2462c085012e)) (q (w 0x1d7c78f4f438ae2 0x389c1ea83709e3f 0x1b2c3804e278db6 0xef458982d49e8b) (w 0x32fc26584949627 0x4a43128b7d1c9a 0x3cf44ed4f478bbe 0x6f24edc3c1144e))) (q (q (w 0xc7a7a4c085030a 0x1a4413d431f82fe 0x35d27a5c2bf058e 0x10547374d758ae2) (w 0x46c094877c9cdf 0x289c18982be9e9b 0x3d4634382c49e9f 0x2747a14f538536)) (q (w 0x3d56137864e9e87 0x1d8c7abc5150c71 0x3cf453282d49eb3 0x3d7625184689eb7) (w 0x3d7e0c382410381 0x63e0c9818f0019 0x3d8646a81251199 0x8ae329822b006d)))))) (q (q (q (q (q (w 0x2372538ca710e01 0x2cd60ad8187166a 0x26342a98f470aa1 0xd7c7a74f478efe) (w 0x28be5178ac69e9f 0x246c48e8cc7118d 0x1cbc34883270682 0x23340ac8dc71b66)) (q (w 0xa4c6c98b35021a 0x237421c8a2e966b 0x2cd439789db1236 0x276e7338a270786) (w 0xc4c5a9810d06f5 0x1a4c6e382c1058a 0xa4c1378d930552 0x2cd63958920945f))) (q (q (w 0x289c517890313b6 0x276e48f89151cce 0x1b1c42c88811c31 0x1c844ed4db390d2) (w 0x289a4edc5390e3a 0x24544818e67145e 0x9ac5454a2f923e 0x276e4ed88ee9517)) (q (w 0x276c6e3c37d11dd 0x5fc0c2800c93b7 0x145c291849c9ec7 0x135c64b8cd89ecb) (w 0x13362f984d1099a 0x3d8a26bc78519b1 0x23344ba82410986 0x23722f9c9030c36)))) (q (q (q (w 0x148c0624c9799d6 0xa5c07f80f70046 0x289c1e080d70682 0x240c2f98f428047) (w 0x3d9e301849c8be7 0x18e27acc6031eb1 0x181443b8741096e 0x7840714f698ebe)) (q (w 0x17ce0cf85f281c7 0xd0c7b5c6e70e29 0x12727b6ca270e7e 0x1e0c2a94f6f8c16) (w 0x16644e188d49ee3 0x3d846094f738b16 0x3dd6466839d0786 0xafa7bbc33d118d))) (q (q (w 0x9bc46388c50682 0x24400648c5922a 0x333a7a4cf49037a 0x246a667c4d9086e) (w 0x2314011827d15ea 0x17cc1208a27118e 0x1abc348864c8047 0x2bd6434891a918b)) (q (w 0x219415f8f4f1999 0x1d0451386b9052a 0x33363af826f133e 0x8d255fc3c3157d) (w 0x3d047a7845709c6 0x115e513829501ba 0xd827a7c3130469 0x340428f5308ae))))) (q (q (q (q (w 0x3d0c1208f490292 0x246a22bc26f1b22 0xde4434827d1ea2 0x101440a893f1276) (w 0x231448e8023067a 0x5240488369073a 0x153422b815b1ec6 0xf6448a826f157e)) (q (w 0xde656188dc8047 0xf6c1b040238046 0x21466685bf085e 0x248442f8149001a) (w 0x23dc29c89030046 0x8e48a8d9104de 0xb241888a271b39 0x2743498457858a))) (q (q (w 0x5c47374ccd84de 0x241449d853b0aaa 0x175c2ee886f10da 0x10e4282898b0c4e) (w 0x70c48d88c7022a 0xe40428f53194a 0x36446de800d1ec6 0x23542cc8ccd1206)) (q (w 0x166464b826f157e 0x333401189130ae6 0x23dc29c8abf11aa 0x8e48a826f0a9a) (w 0xf0c7b083d91825 0xd842b9c8cd073a 0x2454137871d123e 0x325e466816d0e42)))) (q (q (q (w 0xfd43ad8323046d 0x4340878361144e 0x18144d8836502b2 0x14e464b89210ebe) (w 0x2454137871d123e 0x36cc48d410f8e42 0x2314327891d0d0e 0x9bc2b983690066)) (q (w 0x2a520acc8cd02da 0x1c9c48d8c978872 0x1d7c4d88f611b23 0x23dc08781591242) (w 0x1c8448a871d123e 0x39b2087c903119a 0x43c46e8361073a 0x5b4390891504de))) (q (q (w 0x1d6a087c8f7119a 0xb041e685d51796 0x1d7c72c894b064e 0x23547b089211826) (w 0x36741ce83c30ae6 0x1c7448f810f0d26 0x5b4390891504de 0x692087c8f7119a)) (q (w 0xda442e81150f62 0x9bc2ef85730aa6 0x246a0acc8cd02da 0x2b5421c85738e4e) (w 0xd841e18bcb91aa 0x233413781591242 0x21e4530848682b3 0x36ce3d8840b086a))))))) (q (q (q (q (q (q (w 0x6942cc8cdd15aa 0x36741e188d51ec2 0x15d40ac89030d26 0x23340b6810f1226) (w 0x153447b85390046 0x1c8448a871d123e 0x6144b6402393b6 0x29bc1b4410f810a)) (q (w 0x207c4514159828a 0x36f619a87029b3b 0x217222bc26f08ad 0xf341b94e839d06) (w 0x19340198ddc9e87 0x37761b280338c9e 0x29627a4ca851299 0x2ab252cc4410516))) (q (q (w 0x3d462ee84f7087e 0x197a7a9c43519b1 0x101a7bcc6cb0512 0x8c4774f7b9b3a) (w 0x3df6333891a8047 0xcf4542ca850351 0x300c7b04f7f80ee 0x9bc7c0c1151807)) (q (w 0x201c3d7894c9f07 0x23340b68f8586e6 0x3e2648f8f831f0f 0x24843af89b11795) (w 0x247c4668f8907b2 0x7745904bcb9226 0x231c59b8529093a 0xc9c19e86c5086a)))) (q (q (q (w 0x1dfc76986fb19b2 0xdcc4028807113a 0x16a424f84ad0946 0x24844b285eb11ba) (w 0xf0c4db899f123a 0x244c48f816d03da 0x7762be85d50b16 0x2474256c32f080d)) (q (w 0xeb44db881d0fd2 0x134424a87af0742 0x16840d28c131eea 0x15f40ee88d515aa) (w 0x240c7c188cd02da 0x162c48f89131796 0x5b4672855283bb 0x14ec2058f548b53))) (q (q (w 0x5b41b98801120a 0x23347c185a903ba 0x2f2c4818693123e 0x15f42d084cc83bb) (w 0x102c34f8e59151e 0x2314327864d123a 0x1d7c4d888d51ec2 0x7741ec83d71242)) (q (w 0x244c5e589030d26 0x247c13788cd02da 0xd9c08a8d9083bb 0x9bc2cc88d50786) (w 0x1ec42308c48899b 0x3e040d28a95151e 0x37a4490826f099a 0x26e2230c8cd02da))))) (q (q (q (q (w 0x134430e889d1b7a 0x69454a8e570f5a 0x1d1c34f8367022a 0x235446983c3123a) (w 0x162c2cc85950b1a 0x2a3a266c63f02da 0x3e040d28a951b66 0x11844818693099a)) (q (w 0x24847c483cf07aa 0x77430d8de90aea 0x2e14137871d123e 0x14e447b88cd02da) (w 0x8c4cb89db0a9a 0x2e340d440238552 0x118649d8f5283bb 0x23ba266c83508dd))) (q (q (w 0x3a8c3d340238046 0x16a628a8f6c8b43 0x31fa469c1390019 0x9bc462496589e2) (w 0xca4edcb85118b 0x240c21c891b0d0e 0x1ac420f8652951f 0x2e365138b1495ab)) (q (w 0x21a25e5c6111edd 0x1c940114c1399ca 0x69e03481a68047 0x123424884db08b9) (w 0x31fe21c8ba29893 0x32672ccbf0929 0x17ac7374d9183ae 0x36f666a865e9b67)))) (q (q (q (w 0x257a153c311054d 0x189a4afc5e107ae 0xfbc5324e578a12 0x396628a849c94cb) (w 0x1272769c5210c79 0x1dcc2014f538bee 0x3d560ed820c8ee7 0x39727b6c6c71c31)) (q (w 0x1c027b7c441087e 0xcf42034f758a12 0x3e2635c849c9f03 0xb527c5c0d901fd) (w 0x3e027c6c3470682 0x3b5a7c7c5091322 0x1cbc47b4f918ef2 0x118c24789029f27))) (q (q (w 0x189402f843509e2 0x24ec43781ab146a 0x214c42689050f62 0x67c2a6861b0aea) (w 0x16fc24e4f958a72 0x137c24e4f978b62 0x32442d8849c9f33 0x240c4ba8b090c6e)) (q (w 0xa2c220876e9f37 0x240c4ba8b089f3b 0x17e424e4b099226 0xcf464f4c919922) (w 0x3c561e78f14993f 0x244c46682411f35 0x3e7e1ef8ca69f37 0x25d47cd8b091921)))))) (q (q (q (q (q (w 0x244c46682411206 0x3e6e35c87409923 0x2cd27d0c01506ad 0xcf45934fa38bbe) (w 0x5ac2208d10964f 0x3e960b381a49a23 0xada7cec1771f39 0x13b452247d78fae)) (q (w 0x2c6a276c6eb09d2 0x22743c64fa78a0a 0x3a0e74185529f53 0x2df403384f717a5) (w 0x6a464c8625175e 0x21b442e87b10252 0x3eae2ef85531276 0xb527d6c6df0ccd))) (q (q (w 0x166446a4faf81ba 0x3ece0ba88dc9f63 0x3ed621382750c9d 0x29a7dbcc9111b9) (w 0x2c82053c1ff0152 0x75c05a849d0a26 0x3ee6107821303b6 0x3bb26e9cdd306e9)) (q (w 0x1fdc1ab4eed8a4e 0x3eb62248fac8fef 0x1d1251cc41f1471 0x274c36f849d0b6e) (w 0x3eee1f782d48dbf 0x2baa7dec6891205 0x1b846d24fbf868a 0x1c9447747058e0a)))) (q (q (q (w 0x3f0e373870e9f83 0x390a6fdcdfb0379 0x1d1a6dbc5ef1b6e 0xfbc79045b78b6e) (w 0x3c8621c8a089c87 0x36ca7e2c5c3133d 0x3bc42aa855102d6 0x3bc679e82349b67)) (q (w 0x19827e3c6830c99 0x180c319487b90f6 0x2fba7e5c50f1f93 0x1de47924fcd80ea) (w 0xbf44dc4fcf84fe 0x3f4e3f58ed69fa3 0xce420381351f21 0x3a0a7c8c7b1103e))) (q (q (w 0xaba741c16b00ce 0x19c0d4485590aa 0xadc33982909fab 0x1f4476b82df055e) (w 0x101c204877907ba 0x20743ed816b0342 0x16408d81291f56 0x177c19c87331e8e)) (q (w 0x3e44442865c9f57 0x3f5e33981610a9e 0x21da7ecc07b1879 0x5845104fdb896e) (w 0x3f761ca83c69443 0x3b1a7edcfdb0e81 0xf3460e4fdf8d3e 0x3ace03d8eb29fc3))))) (q (q (q (q (w 0x13d426c86cd1601 0x3f8e1978f249603 0x2d327f2cdad0f4d 0x3f9e0098ef514b6) (w 0x3bd27f4c5c31e65 0x1b2474e4feb8fba 0x147c05a84c69d3b 0x3fb635c841f0b96)) (q (w 0x10227a9cf530c6d 0xe742848fef9322 0x1ae47f68747118e 0x17543088bcb16d6) (w 0x50e0a18a829fe3 0x193a4c9c99306ad 0x24c21381bf0062 0x2e421786509507))) (q (q (w 0x3205cc0bd05e2 0xbc5bd40bd80fe 0x34362af8d0c96f7 0x2b524e0c3811381) (w 0x1a247d64ad58d1e 0x37f63b18dfc9f5b 0x3bb279dc24b1e75 0x2c0714eed8ec6)) (q (w 0x33361c18ccc81c7 0x28ba06fc00b01bd 0xe0c2f94a2f86fa 0x13b637484ec8be7) (w 0x313a374c17714b1 0x1b847174a599dda 0x385e1448e16989f 0x16a2667c4f5199d)))) (q (q (q (w 0x181437845a98ec6 0x38be11d8fb88de3 0x29226fcc1ad1bf1 0x19b470c4a498786) (w 0x37e24d80de9c33 0x313a18fc137063d 0x24fc7a1431d863a 0x102c21a8486989f)) (q (w 0x3ee63c587a69e87 0x149c3878f3f0e85 0xf0c6464f3f9dda 0x39e61eb8e78991b) (w 0x3fce27d80731cb9 0x2462615cc2b1029 0x1c5a48cc67d0cea 0x122a7fac5110dce))) (q (q (w 0x1dc0d54ff78896 0x3fee376849c9ff3 0x3cca7b3c5f91ecd 0x3fb47bb4ffd99ce) (w 0x1bca7bbcbcb1fe2 0x3d04247866709c2 0x1bce228829b00ba 0x3d0e29d8f43153d)) (q (w 0x2fa47a1858b0e8d 0x1abc7e083c30b6e 0x37344634ff18d1e 0x3d0c43c852b0f62) (w 0x3fc446a8599152e 0x1c8448a868f1f2a 0x1cbc48d4f438bbe 0x24ec7f8c9251f2b)))))))) (q (q (q (q (q (q (q (w 0x240c03d81ab0f4e 0x3d0e2ef88f71e86 0x1cbc48d8f731d55 0x15d47a1891d0ed2) (w 0x3f0429c854d119a 0x248448985df11ee 0x240c781891c8aeb 0x1cbc48d89250d8e)) (q (w 0x241449d853b0816 0x260c437886d122a 0x23542cc8a970e42 0x24842ef8fc11dde) (w 0x117c3908a2e9307 0x3aae4748fc10e66 0x2a3c1e18fb1153d 0x24541378d931cce))) (q (q (w 0x3f0449085390e42 0x260c2ba88e91d56 0x123a2bac8f71226 0xc5c5c64983810e) (w 0x3bb4357868f0e1e 0x3f042938721122a 0x23a2547c5750ec6 0x3aae4668b8d97c6)) (q (w 0x19d47098db308d9 0x179c7ca807b0872 0x1eb449d88351fe2 0x24844748eab0f4e) (w 0x2334547890311ee 0x35142d48f969b67 0x272c59845a99cce 0x194428a86e70e2a)))) (q (q (q (w 0x16fc2d8842f093a 0x2c5451383bb12f6 0x36cc1bf8e6b1086 0x1c8448a86af0b52) (w 0x3f0429c8763151e 0x20ba2d4c57511ee 0x101a4e5c6cd0d8e 0xb8c37e4a8f9dae)) (q (w 0x3e4444e8b318812 0x1d3c45f88bb103e 0x1cbc48d86c70ce6 0x247419c895902c2) (w 0x23a474189210b52 0x1ccc390845f145e 0x36ce4668fc111ee 0x2c7e79e8b1f1eb5))) (q (q (w 0x1aec6eb847f0ca1 0x3d9c31a8b1f04e6 0x11fe2e185291fda 0x279c40f88991661) (w 0x153c7eb865d110a 0x19cc3638d110672 0x12941718fd29663 0x20746ac86fd080e)) (q (w 0x252c3d687af113a 0x1b1c3398b31034a 0x3e542f385eb0672 0x117c51788e91b66) (w 0x23dc4908fc10e66 0x1c8446685a9123a 0x34465078f949663 0x391a6d9c9031242))))) (q (q (q (q (w 0x1d3416f8d5909f6 0x101c20483d307ba 0x1ebc5f7889d103a 0xce403d867d0f5a) (w 0x3e525c6c8e9171a 0x36cc5c680230ce2 0x16a448e88f71242 0x2cc65988903119a)) (q (w 0x24842d48d111239 0x234a5c6c90311ee 0x9047af80cb1b02 0x32e2b8837f030e) (w 0x2774469c6c71f29 0x1c8451788e90672 0x117c2d4891d0e66 0x32c46e892107be))) (q (q (w 0x3f0447b8b310aea 0x3f0406588dd0bde 0x2cc42ba88f71242 0x3cf402945a9971a) (w 0x34390891504e6 0xd841b18b4b0272 0x61c120831b144e 0x16a42ea85ef11ba)) (q (w 0x23dc2ba8b3106fe 0x2482029c9211f82 0x15d602988cd1d6e 0x16a60b683d91f09) (w 0x28be02988cd1242 0x343c6ba8d91041d 0x15c40a285c30786 0xc4c5824b318482)))) (q (q (q (w 0xbac1a88f3b05a6 0x34407f802b01f2 0x14a409c8149001a 0x9042b880991a2a) (w 0x231c7f6849c960b 0x207c48d8d1f1f5a 0x287c45f827d050a 0xf641e185b71336)) (q (w 0x28bc7e08ccd11d2 0x1c8448a86af00a6 0x2a5a5c6c9210bbe 0x177c5c688d5181e) (w 0xde25c6c0531242 0x2e3448987631922 0x28bc0cf845f1242 0x13b424e4b8d80a6))) (q (q (w 0x23543338e0d1fda 0x154454b8685086a 0xa14505898d1236 0x287c45c88bd04fa) (w 0x56c463823f1336 0x1da42ef8de91f1e 0x2b0c46e83d91226 0x33344748b8d123a)) (q (w 0x28bc7e08721122a 0x343e029892106d6 0x76c05d8cfb0939 0x84c1078f630452) (w 0x5142e183c31662 0x131a114c2410ae2 0x1ae420f85bf0a36 0x2fc00680e3093a)))))) (q (q (q (q (q (w 0x375c541844908a2 0x246c36286850cce 0xdc44a7875104fa 0x101c40a893f12c2) (w 0x247419c83d9160a 0x9042b88ccd11d2 0x1a1448d40bf8452 0x1dfc45f8df9129e)) (q (w 0x109c26188071012 0x2fc0ad8f6306e6 0x237468785710482 0x24545c6891d1586) (w 0xf647e08a2f0e42 0x1c1205fc92100a6 0x199c27686df16d6 0x246c46a86830786))) (q (q (w 0x249454b88c1086a 0x26344748d1f0aa2 0x9f4462881f1416 0x245445f88b9117a) (w 0x56c390899b143e 0x3f045618de911ba 0x240c02983d906d6 0x244c2ef8575017e)) (q (w 0x3dcc75444279242 0x3f044cd88bd131a 0x109c48e87690bbe 0x2fc48180531226) (w 0x28f46d744279242 0x146e1378f2308ae 0x383c38786e1144d 0x192c13a842f0a42)))) (q (q (q (w 0x1abc3b186831f8e 0x1b7e61186608aeb 0x10e433a828506e2 0x23142ba88e91236) (w 0x14e448e8721122a 0x248402983d91f82 0x109e21380bf1206 0x109c19c8c5300a5)) (q (w 0x24fc62847059242 0x11a47f9846c918b 0x3a6441c4a2f8cfa 0x5dc2a78e6f145e) (w 0xdca541c33902e2 0x1c142f38a83118a 0xf6433e83391602 0x2fc4818053084e))) (q (q (w 0x261c7c347059242 0x28f4217802908ae 0x19a4338891b1e46 0x1c14474802304de) (w 0x14e42138721122a 0x248402983d91f82 0x3c9a029c0bf1206 0x2c546ea864d06be)) (q (w 0x246c33789150d5e 0x19a472d8bcb0e4e 0x257c47b40bf8eba 0x3a02213c0530e56) (w 0x361478189050b16 0x19bc54e89151002 0x2374393891b050a 0x14c39588f7017e))))) (q (q (q (q (w 0x339a05fc9031f82 0x2c5472d8a271796 0x2e14382c75d0d1e 0x109c51ec8dd118b) (w 0x240c7e08053123a 0x5d40b68fb6884f 0x2c1630288d09507 0x211448a870511b9)) (q (w 0x154c42e88090e42 0x23dc3ae84271506 0x3f04029891d0e56 0x5d451e44279206) (w 0x240c7e0872b11ee 0x390c3ad470580a6 0x17846e988dd0d8a 0x3f0439588f717ee))) (q (q (w 0x1d742ea87271236 0x23144814a3d80a6 0x1c8477b8914918b 0x18cc2c5853b0816) (w 0x1ebc4a688cd12ea 0x20044038435120a 0x231446e8a9d1cf2 0x1c1451e89130a4e)) (q (w 0x1754393891b050a 0x1d7448180bf084e 0x14c48e872b11ee 0x19d42b940bf9f82) (w 0xa143c28924884f 0x109c393891b0872 0x109e029872b11ee 0x245446e8f1d1629)))) (q (q (q (w 0x10e414287211cf2 0x109c2ea87271236 0x1cac47b875d017e 0x2fe7e08053123a) (w 0x23a2213cc7111b9 0x3f0448e80bf13b6 0x1c1639588f6817f 0x1d7c541478580a6)) (q (w 0xfd471148c59226 0x12746cb80e1147b 0xc7c26281db0d76 0x84c107874714ca) (w 0x5141e182391eee 0x29962c5859911aa 0x2ea2541c6730ae5 0xac41e783ad002a))) (q (q (w 0x101c2048c79056a 0x21e440f88090fba 0x203a598c2850c42 0x31e415883cf05be) (w 0x20243ee84070812 0xa143108879103e 0x2a0c393891b1662 0x1ccc390891514ca)) (q (w 0x23a419c8fc106a6 0x5d446e817102b6 0x1e14462816d119a 0x2cc605f80531206) (w 0x226429d8f0b1dc1 0x279c40487dd120a 0xa14330888510fa 0x299454187271236))))))) (q (q (q (q (q (q (w 0x17742eb8721122a 0x23344628b310a9e 0x5d40b6817711ba 0x14c7e0815b0f0a) (w 0x2fc47483391206 0xf0c0a28cf690fb 0x166453288d51ec6 0x29961428572918b)) (q (w 0xac242dc05310b6 0x246c1428b318ce6 0x2ebc4dc82df0e4e 0xf3c1ea87d910f2) (w 0x3d244a587ad0f62 0x106216fc339034a 0xad41588015175e 0x24143ec898d0a76))) (q (q (w 0xdd44008805100e 0x2314393891b050a 0x233439089151506 0x17742eb88dd05be) (w 0x14c7e0885b0bc2 0x2fc47483391206 0x109a16fc78510fa 0x20243d881a51922)) (q (w 0x1e1443e855310ba 0x14c16f89130ebe 0x24fc5328374884f 0x23a464881a50f4e) (w 0x244c3af878510fa 0x3e92400c05305be 0x216e1eb88cd1286 0xa1413f879b1055)))) (q (q (q (w 0x15541d083ad0506 0x202449d83ff153a 0xf5c429884d103e 0x6e40d983649057) (w 0x121c244863b0c8a 0x14ec24e840b0a1e 0x1d0c2c585b10b7e 0xffc21a839d133e)) (q (w 0x24fc3bf88150aaa 0x1c841b98915100e 0x17b442d89731056 0x175440088dd07ae) (w 0x1d7c4d888d5084e 0x21f43c282df1226 0x14c7e088e90672 0x2e120dcc903017e))) (q (q (w 0x240c0b688cd199a 0x3f04029872b11ee 0x2a5432c8fb885bf 0x1c9c466891b034a) (w 0x240c3908915199a 0x14c011872b11ee 0x6e60dc82df1f82 0x1b6a16fc72b00a5)) (q (w 0xf3c1ea843714d2 0x15443c68ec705c6 0x22742048407124a 0x21b4439881f1276) (w 0xce433e862510f2 0x26bc20444278a06 0x20d440f88a110e6 0x39bc5178839106e))))) (q (q (q (q (w 0x109c2a785dd0bae 0xce433e874b0a06 0x2e1236dc17702e2 0x233436d89130de2) (w 0x23dc0ba816d11ba 0x14c7e0815b05be 0xb7e0dc80bf0dee 0xb8c1e783d50fd1)) (q (w 0x1024203853b1dc2 0x21cc40f8905113a 0x189c539887910de 0x2264751891a9003) (w 0x1d1c34f87030e4e 0x140c2c58fb10786 0x109c2ee85d71002 0x14c3a58fc10a06))) (q (q (w 0x2fc19c81b90cfa 0x109e3c288e905be 0xb7c0dc893d0ae5 0xb7e029878511d2) (w 0x23a40dc89570ae5 0x18da400c0530f0a 0x6c41b3864d0e7e 0x1a740a48b2304ea)) (q (w 0x2e1437887271ec6 0x1bc63af845f0482 0x246c21c82851cf1 0x233437888dd0e4e) (w 0x244c16f85d51002 0x3f044748785084e 0x6e405f86f700a6 0x109e338857285bf)))) (q (q (q (w 0x2fc0dc82df0046 0x146c48d405380a6 0x19a433b8671122a 0x37c47a940bf88be) (w 0x3e5c3008c8e8373 0x1d7c4818b090372 0x6d41b341b99226 0x1f64158825306c2)) (q (w 0xa143398a9d100a 0x2c5448e87271236 0x92c463833711ba 0xb7e3af872b11ee) (w 0xb8228dc28513f9 0x1f3443c8a730fba 0xdd43ff82b085c3 0x200603a8a848f0b))) (q (q (w 0x203a3c2c2530f09 0x100c19483311df6 0x8ec463482b880e 0x162c3d8821314ce) (w 0x21362a98c9910ba 0x1f8c48d866f1d81 0x6840b58a630e5e 0x45448a8b43109a)) (q (w 0x196454f484d91d2 0x30043a382af0b16 0x214e0d0816b0ef2 0x299c31286d10a15) (w 0x16543d8886d0e9e 0x326442e893b0b1a 0xada2c6c5df0aa6 0x5ac42987791802)))))) (q (q (q (q (q (w 0x1cbc48d858d0342 0x1f6c08d812908be 0x20ac1ec88f707a6 0x4947a3881d117a) (w 0x1abc09587330bbe 0x16360298fab123a 0x188465f84f31c11 0x1ec443681a90c4a)) (q (w 0x1ec7f8885d1276 0x2374426858d1206 0xf7c1e983dd11ee 0xd9c129882b07b2) (w 0x20743ed88bd0786 0x49408d8f4711de 0x23347b081290256 0x23a402981150e66))) (q (q (w 0xf8c774458d8bbe 0x1140bc877907be 0x2a7c64c881f12c2 0x16641ce887910da) (w 0xd8c097811f152e 0xdac1bf8eef11aa 0x67c2ef8053022a 0x28d4193885482f3)) (q (w 0x3eb4222871304fa 0x12743f684c909da 0x195433f8a39110e 0x117c35786f70c7e) (w 0x1d521f1cbe90d1e 0xa145048657143a 0x5dc0ad83e31236 0x8e42ef83d912b6)))) (q (q (q (w 0x16dc47b8ac311ba 0x9f450f43e38d5e 0x177c51c849d1f5a 0x1abc2db868f07b2) (w 0xa146e782b2888b 0x4c1f184451236 0x7b41e18131003a 0x5dc1a9819f00a6)) (q (w 0x23dc2ef83d912b6 0x3004203401d82f2 0x21e4528881f0742 0x4bc54b85990ef2) (w 0x12fc10942b38bbe 0x1a0c325842f0b96 0x744818f211236 0xf0c08a85390d5e))) (q (q (w 0x2b0c46e88d50472 0x4141598131001e 0x14c0bb8353033e 0x177c47b83d912b6) (w 0x1746c8401d82f2 0xc4c1888a03045a 0x3e407f80b306a2 0x3fb424e80d90a26)) (q (w 0x3bd2188c2390132 0x140c33e847114b6 0x383446383111206 0x24743b483391f1e) (w 0x3c00f8013003a 0x2e1415988d50262 0x56c082817711ba 0x23dc1ec895b1586))))) (q (q (q (q (w 0x67c7e0835302f2 0x244c49085df0b1a 0x76029854d11d2 0x4c60d4805f0915) (w 0xd8a0bcc3bb15ed 0x3d841e1872b0712 0x747e08053022a 0x365c5e58f2a8567)) (q (w 0x142455b8f808623 0x207c78a840686a3 0x18846188879075a 0xf8e53187791cd2) (w 0x2fa4217c5830eb5 0x1c4438789030626 0x111637286690cea 0x1c442e68313085d))) (q (q (w 0x25ec357868f1cb6 0x2c5451386e51ace 0x3c4c38a442f8eba 0x12ec25a87d507b6) (w 0x1d6c2ea8bcb193a 0x10e473c88dd07ea 0xa14222842f1206 0x289c37287271236)) (q (w 0x1abc58a897b11ee 0xf6e29c875d0e56 0x72217c08b037d 0x3fac43c44458e4e) (w 0x11c664c86211c66 0x38cc2a7887b1de9 0x1e141b344bf850a 0xd4c08a8471097e)))) (q (q (q (w 0x19cc142833903da 0xf0c48e88e91236 0x14c7e0872b11ee 0x10e436d876e88e3) (w 0x231423844bf850a 0x111448d84bf1206 0x1cac47b895f11ba 0x2e141ed891d0566)) (q (w 0xace00e8fc111d2 0x1de45d784ff05c1 0x47c097833907c6 0xa143398f9d0b32) (w 0xacc46a87271236 0xf6c48e872b11ee 0xd4c4748b850c7e 0x244c00e80531f82))) (q (q (w 0xace7378a2e803b 0xb86142843909ad 0x2c721edc5170c71 0x379c71a43e3850a) (w 0xa142f6882e888b 0x2a742a985550506 0xffc40a893f1276 0x61c41e4471873a)) (q (w 0x3d3c52244bf86fe 0x3e5c7b38b0a8b1b 0x14847b345958b7e 0x9042ca863d0c6e) (w 0x8f47b386388b2b 0x17b64e188ee8b9b 0x3d84095867f8b86 0x1b6e00e8053119a)))))))))) (q (q (q (q (q (w 0x3c7c3a181b11e59 0xc6a0d8c2410c0a 0xd8c5138d450c52 0x9041bf8e6b1086) (w 0xa1436f89f68c53 0x6c4490862911ee 0x165448d86750872 0x14e47e086af0aea)) (q (w 0x2e144748053022a 0x7430d8c9108be 0x1bc20d8c6db033e 0x12722cac01d0c0a) (w 0x1ae406085cd0a2e 0xd9c3a4821304ea 0x3fa41e18e0d059e 0x175450745178b86))) (q (q (w 0x289c48d831b0c53 0xdfc0c383630e5e 0x179c2a782b28dbf 0x285479483730ea6) (w 0x206449f893b12c2 0x23dc1ec8407102a 0x235408f82b38dbe 0x16544908b010a2e)) (q (w 0x247419c867d1f82 0x4541208c910362 0x23a400e861b00a6 0x6c636d819f170a) (w 0x1b8c38a83130eb5 0x3e5c51386010a2a 0x145e3578d850e86 0x1abc481868f1e7d)))) (q (q (q (w 0x3e5c28a87148b2b 0xe741ff8d45064e 0x1b7e357837f06c6 0x1b7c47b82851b6d) (w 0x207c440865d0d8a 0x10e4492885d10b2 0x117c2ba891b0cea 0x24842f783df0b2a)) (q (w 0x14c08a85390a2e 0x1b6c5c288e9003a 0x145e7e081b111ba 0x25cc0dc847105bd) (w 0xf5c0ba819f0c36 0xf8c2b942df91ba 0xf5c097811f05be 0x26c447b88d502ea))) (q (q (w 0x2e1400e80530e56 0x3f040d888dd0db6 0x23a428b891d0672 0x11c65928f9485bf) (w 0x23dc1bf8363073a 0xce416f89211586 0x14c08a8517123a 0x6c446e86db11d2)) (q (w 0x1ae471a41b19f82 0xf0c0c7847f0182 0x7ac24e42df847a 0x20044638fed1c5e) (w 0xb7c47b83d902da 0x76400682d51b52 0x83c10981db03ae 0xf0c2e18339047a))))) (q (q (q (w 0x101c4ce855283d7 0xb7e0b385ef07be 0x1cbc11a86291235 0x23da23fc18f1e7a) (w 0x1f5449f847f1aa2 0x3416a82b701ba 0x75c0ec807b0cfa 0x8f40f5820f1206)) (q (w 0x9cc13a82df11ba 0x170c1e1836704a6 0x14c08a88cd1ec2 0xce43af8921170a) (w 0x6c43b1891d11d2 0x1f520f5cfc1003a 0x256c7198ef51776 0x1aec05c42df8cfa))) (w 0x173 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(14,1139533862302048341),(17,92915712581717),(21,66800826099900788803485832),(25,8560320691077555454101),(35,12027664488512367419431),(41,139094060081172),(42,628940642682585683704784609415),(43,7969822193993922060423),(44,572010484828921904),(62,21762140573662811898560516),(83,5760432131980570209328342092644369),(92,76473007654284138051248269),(94,689131017068421252),(95,626461739736059058019202048073),(99,8191075032088661450767),(100,5801001898111737049873366395265028),(101,8301940157311861645465),(111,67103020661321796974485639),(113,68010157747890537482051728),(114,122607224676495),(133,1878015339741216787),(135,68010047175517984443801735),(152,693316547372101469488722157590),(154,1261054627659587589),(161,66497856775238581711151237),(172,6789217066326187810969),(185,1540282755445940231),(188,9335079424828760301736),(190,25993897505195122300600324),(199,100615985488004),(202,8191327264457945768071),(206,963870386419851397),(211,10330505457795518857223),(216,1153060604102762581),(220,77078356025799393805926424),(229,9298019301845659517076),(238,31435023117832309941911560),(243,4564091872092536202133049573490823),(245,1139503074902728789),(260,1035950524204638342),(276,76472860030781506173771929),(277,5111761501465224958596606862622853),(279,59243416400319521383055493),(301,89464237222577360865640473),(320,89464348038147043567673380),(326,886453928013460628651850924038),(339,1035927981732978822),(345,1551020942252803744923597179615711787115161681436430639122),(358,220455974060076),(367,1416251143356736534539268872827955051202052117),(368,31435871731112846156963865),(370,126034501461787381667758092),(371,8892402627796626940069),(379,8744747577974843482260),(385,13503521126143398363185),(386,170427993677839),(391,128452426897000134244352014),(392,633902377916684146285315612829),(397,67102172214685994126139542),(398,596759340149382546285063635079),(399,67103500276667713489936531),(424,508960090381336593),(439,279253416688271382),(444,86869942132791),(457,1891545932383084570),(460,828761848849571973),(461,855787295844065437),(478,139100905914525),(484,1135011022027194523),(488,217707530518559),(493,77379554490089513927573649),(497,31133049917342388060495894),(501,120897230824728158263427102),(509,139650795937950),(521,8412530502476195242009),(524,30226466255621554296102916),(531,140195316703305),(535,65287897906426778783719557),(537,574473094970082798742581878982),(545,10551960978765486694414),(546,5132043909859803343552921264693396),(550,70126220906306276918108296),(553,8191327264457945718919),(555,76473118411300978417803400),(560,1860096053349900313),(568,55313042229318597644517407),(570,8117526769667107364998),(586,224306412503116),(598,175929444253743),(600,126034501605920164077404172),(607,564555972948858822030601166996),(609,65289410679069454651039877),(614,15680200880999730036744),(615,1612345848116158543),(617,465527381714181631175006758200778338484228),(619,31435871731111196889497625),(620,15237582624165011775561),(630,72241841050081336164081814),(645,33853243727977340482420752),(646,33853465129440271045066768),(653,572013781551865897),(666,1080987069898621072),(667,1144037465621446814),(671,8560320693827206938773),(697,2089062),(704,1860038329325281306),(707,9371954918370892693659),(710,628940642055373859503874424974),(720,1265568125979009046),(724,572004985123053588),(731,1139540462795194525),(736,77380144799411770892746909),(742,77379554481075717401731229),(743,1135030266232471708),(745,1585320401457192977),(749,1585320401323122719),(756,1540281106178498585),(758,1153060607592996916),(761,8301850077621256396872),(771,1148540514956067020),(778,13208364209366676987945),(779,9371954918371362455710),(780,110510112833552),(803,1049450876786745509),(828,125351909728297),(831,1153060607928541236),(853,33853944789827131569438764),(854,37480722248671019093557292),(884,463918594536169479),(889,345766766337638047989723710908615548272775),(892,12987016794579311231025),(898,2089014),(939,38387453524891684802379814),(950,213856219611140),(952,216055242866692),(953,279256163923689480),(954,3449113),(955,213858904293420),(956,222652312633348),(957,3318039),(958,224851335888900),(959,3514711),(960,1878051627853185044),(961,1544804497686716471),(963,34155733401264832295256072),(964,11843318661460032880688),(965,227052842434582),(966,111225344864159682557190192),(967,3350797),(969,3318031),(970,67962582286406772106685809587392741382),(971,3481873),(972,3547409),(973,216057927548972),(975,1585336894333083677),(976,2629943),(977,6287759921559154397826974975311876),(978,3514653),(981,3210012718392718598152),(983,3514649),(984,3547417),(986,3318043),(987,3350811),(989,3416349),(991,226505905651792),(992,3547421),(993,7969961825925885845636),(994,3514655),(995,3547423),(997,3252517),(1001,3350823),(1003,13023869716791220797448),(1004,3481897),(1006,3547433),(1007,213861052039244),(1008,216060075294796),(1009,217707194990636),(1010,89464347790445215033270289),(1011,222105241501740),(1012,224854020571180),(1013,222657145061452),(1017,18610672678221916912980718385530798089),(1019,1265544484197007380),(1020,3449141),(1022,3547445),(1023,2548009),(1024,2287612460463764455441),(1025,3449143),(1028,3547447),(1029,3252549),(1031,37478951172067865758367772),(1032,11843278096073809510408),(1033,77380587593325485431103688),(1039,3547457),(1040,3252551),(1042,3318085),(1043,3318109),(1044,4169450589554852831249),(1046,4422080338314117699579800034803847),(1049,3023177),(1050,3481929),(1051,3514697),(1053,3209981195945246973981),(1055,217709342736460),(1056,8892362091551219982469),(1057,100615582834820),(1058,170430141227039),(1059,238048428613654),(1060,572008833883758614),(1061,959367336615452819),(1063,2793793),(1064,29319587378408007435190284),(1067,4685936918815998140441),(1071,1031425481885687956),(1073,9335137994716411764893),(1074,140202833862860),(1076,1540287703248609302),(1077,1153060608734363821),(1082,436899746759016496),(1083,9445872508401713119436),(1087,3449191),(1088,3481959),(1094,15053047628335000698926),(1096,25703202876),(1097,72846082639502610793832584),(1102,3481969),(1103,1824010081726464031),(1106,959367338091946117),(1107,1139534415280119956),(1108,77380144799411771899838671),(1109,9408924968811891458255),(1111,3121473),(1112,77380587588826833874518229),(1114,14130714927699797540944),(1115,77078356133923176916386005),(1120,725163654659670032),(1121,65288783422205408773832849),(1125,125354527137816),(1128,77078356138423477673042079),(1129,100613837693039),(1136,1144031963700273247),(1149,977365238222061640),(1150,31133566520765789206003734),(1154,3416405),(1164,1080990361453142057),(1169,175925887426591),(1170,1540287703718486089),(1171,1540287703919812687),(1172,139103053717532),(1173,1139540462391500853),(1174,34155733401264832295149588),(1175,2892057),(1176,3579091739243838603272),(1177,1265563178176659478),(1178,3468379737509561810952),(1179,3579060201952221798408),(1180,12618009843414641926169),(1181,3383639),(1183,3383607),(1184,2287643984011888607240),(1185,154485544902678),(1186,279253415144636436),(1187,4685855830930679390233),(1188,3416445),(1189,270242367599198228),(1190,1261055728110739476),(1191,1720444884228038718),(1192,10957874945921974403120),(1193,279807093712985176152765308945),(1194,837758051981418645),(1196,423386195406536724),(1198,84121834545201),(1200,3383679),(1201,846776247090577545),(1202,12102005474083973177412),(1203,1013428127551529110),(1204,972894630990479493),(1205,972894630990749829),(1206,68010047175512486482985096),(1207,119307279958088),(1208,119302649348120),(1210,119303454654488),(1211,990910679572979865),(1212,115457101750651048077934636),(1213,1153060609002873052),(1214,192970331111500),(1215,148989866000460),(1216,1589822351347335190),(1217,70125667467947571359719559),(1218,4685981958111478136912),(1219,101716973527080),(1220,1139543212447015108),(1221,436900847076171846),(1222,3514721),(1223,2892097),(1224,176478126587984),(1225,2287666510257906286612),(1226,1013428677710029001),(1227,101715093651496),(1228,8191327264457543114887),(1229,210015244501047),(1231,1148557008301686972),(1232,176475777458214),(1233,69822679744550),(1234,57429843203460139597349006),(1235,8117540287063462060180),(1236,67101249760377172994998414),(1237,163281637924902),(1238,77380144799410671112683673),(1241,13614192579538177417289),(1242,84122639433780),(1243,9335137994716412084412),(1244,3320765255823988736044),(1245,959370087072440467),(1246,33249297426092078395867158),(1247,968384434159108228),(1248,855784545856987271),(1250,1139529467276009620),(1251,436900846270660656),(1252,574473094970082794893887996036),(1253,314470926228392185669124931588),(1254,3416373),(1255,101716168220726),(1256,9445872508950931939516),(1257,9445872508949925167261),(1258,1153060607123431581),(1259,1139511872942481556),(1260,1139527816062607517),(1261,1139543209023971413),(1262,572017632124321840),(1263,4169419057209629024276),(1264,1031427680908943508),(1265,8449622213886123122823),(1266,68010047053911997807755400),(1267,3383655),(1268,77380587593335931865440464),(1269,77380587521269540660576461),(1270,1148557008301629628),(1271,77380661308242536426627225),(1272,1445725306958438462),(1273,391847256468676633),(1274,64987179116064012466552977),(1275,170432825581606),(1276,27649359932),(1277,34088887443494),(1278,69823015346214),(1279,65289410679057909577621637),(1280,2629929),(1281,5152286701149998147341654684778638),(1282,1044961021927170212),(1283,235851553103942),(1284,38387195238940657773371433),(1285,3449175),(1286,3137879),(1287,4685981958111276752969),(1288,572010484359102495),(1289,227055460081734),(1290,3449161),(1291,2892105),(1292,31435650392705809278091272),(1293,31435650401713008532832264),(1295,572008833883758630),(1296,2089303608274005592394035680698372),(1297,9298240004618901356740),(1298,623994324093810174514053849224),(1299,139100905971886),(1300,3449129),(1301,227057674731575),(1302,31435539689723368883929156),(1304,235851754487888),(1305,1139534415078531225),(1306,1540300898059345990),(1307,1139531116677685405),(1308,1139538264443166921),(1309,175930383720496),(1310,42373645600374282755757428710665502862),(1311,194072325898302),(1312,572010484359217183),(1313,69825498578975),(1314,628940642055360348704992313486),(1315,2810167),(1316,1139511872942481555),(1317,69825297047590),(1318,188570405363750),(1319,23689936956),(1320,436900847075967036),(1321,1585329197751697481),(1322,77078319244940828349309135),(1323,188572754493532),(1324,5132046386948807711423298992128176),(1326,257515709381291302889053274120),(1327,1585329197751713809),(1328,193528073035868),(1329,218254266122244),(1331,1261030437330010129),(1332,201764276387884),(1333,31435650392705809278074888),(1334,99135754459968184181399577),(1335,103915996954781),(1336,13023910283276955811888),(1337,34156139369260889183748144),(1338,999920078253449373),(1339,1148538865956675741),(1340,176480139534374),(1341,101167217877140),(1342,180871340670984),(1343,180871340654600),(1344,103912372101158),(1346,279249566853939208),(1347,154487894016080),(1348,3579082725447514095624),(1349,1139538264442904745),(1350,93695551328666361425813529),(1351,1819630179841343532),(1352,163279154626568),(1353,391851652166107144),(1355,12987079838376353505309),(1356,1261038134985170951),(1357,279249566853939220),(1358,1396163716931960863),(1359,572010485164728390),(1360,1261048029516038149),(1361,1044961021926867077),(1362,176473294159880),(1363,270242367599198216),(1364,1261037034399662085),(1365,66497856775239681491239059),(1366,3579091736498750930966),(1367,72845455256526777146785932),(1368,8449599696438547423365),(1369,716158662482231443),(1370,106397573658627413568462856),(1372,34155733495849772466618390),(1373,62870046267194771252543621),(1374,4868332964281059952614886513688712),(1375,9334881263145278742681),(1376,72845455238512379174199438),(1377,69824827285535),(1378,66499000599473590939918484),(1379,210015244443679),(1380,68009493773195773224362132),(1381,175925887311889),(1382,11843278096073809510436),(1383,1720444883154165815),(1384,68010194889103605864071327),(1385,10957834394281592782856),(1386,1085493418036633764),(1387,127558718095469),(1388,175930249445405),(1389,163279154610184),(1390,34154847844943360432480276),(1391,89464347903039054343880729),(1392,89464679944432381115809817),(1393,1139534415280120004),(1394,7822122132367738052740),(1395,1153060604975915181),(1396,99136086640974748803276808),(1397,62870636662092569238446216),(1398,1860056472676524126),(1399,8302021240249378193558),(1400,3137895),(1401,66497856833787026402869393),(1402,1540357522236973078),(1404,66497856833789775383339156),(1405,38387490413869084560539692),(1406,34156213174255431560249392),(1407,1855545175393943625),(1408,38387564205347329960124464),(1409,108312298430598),(1410,77078356138425126940483743),(1411,77379554481080115515695264),(1413,77380144799411771631329440),(1414,77379554463065167451390111),(1415,77380144799408473029337248),(1416,77379554463061318959366301),(1417,626464157218722868461999202452),(1418,1153060609002873020),(1419,972894630655205529),(1420,1067447680156934276),(1421,99135754491495030840434705),(1423,549700692145356836058130727057),(1424,62871559003799304453374097),(1425,1031425481885515909),(1426,38387564200843729057480735),(1427,38387564200843729929641992),(1428,111225861386506744800010288),(1429,238056951496752),(1430,4685864841978694729759),(1431,1441221703773847583),(1432,89464680079540369936924708),(1433,13208332683068834390054),(1434,1499262),(1435,71939277553794800009076881),(1436,69825297104944),(1437,72846304040972138493051015),(1438,972894627433619589),(1439,99136086640974748803473425),(1440,572004985458786335),(1442,968391031027835033),(1443,1031442526463664276),(1444,1589840494832894014),(1445,103366442524805),(1446,99136086640987943144554504),(1447,3579051193653321211912),(1448,1787959290313760772),(1449,905303798645293096),(1450,4685981958661636284457),(1451,1720444883154198590),(1452,1837530776884428881),(1453,564567155771003225575670390932),(1454,111225344864159682825683021),(1455,1261023840260128773),(1456,2292169806060729590862042806558728),(1457,175929444237353),(1458,3023129),(1459,968361341395042451),(1460,968373436358566035),(1461,139103053660317),(1462,15089819488500987387925),(1463,15090697706923012333576),(1464,235851754471504),(1465,31133566412661804285370376),(1466,572010485298987070),(1467,572010485097603134),(1468,1396149973036507155),(1469,108313439338637),(1470,1585336894333083733),(1471,103366240927781),(1472,1819487788455018525),(1473,67102393472023290447011975),(1474,1867861),(1475,1867988),(1476,29058646076),(1477,13208337187766832390185),(1479,65289669037080275546341511),(1480,1761382),(1481,118206023737455),(1482,1139529467276206237),(1483,1153060607123636412),(1484,1139529467276402889),(1485,1761334),(1486,122609976574111),(1487,1823973793681547270),(1488,233104988815454),(1489,13208440776058035019846),(1490,61150491679154695724429164440912732168),(1491,89464348038150891455676424),(1493,1761406),(1494,13577871053491706593360),(1495,1585329197751640141),(1496,1261048030589820950),(1497,1396185707164459033),(1498,67103352950436193197244548),(1499,227053312335894),(1500,14130629332913430413334),(1502,564567156693426008650593599645),(1503,990910129817329812),(1504,10470006845),(1505,118208171532420),(1506,1867901),(1507,210015244132399),(1508,153941627314184),(1509,140202699489439),(1510,1396146124343336982),(1511,13209454081026391023695),(1512,14610258205025279508553),(1513,2515249074903823188992562502352900),(1514,945824576877196547209141010476),(1515,140754468700269),(1516,99135754491495030974652441),(1517,1720568580225638479),(1518,175930384293947),(1519,25389360799404313821626372),(1520,108312969494662),(1521,1261048030589820948),(1522,175930249535519),(1523,99135754568056224505602065),(1524,132505782591689),(1525,10920940888539839766533),(1526,8412688192242478907524),(1527,31433842382078812268691464),(1528,990909029164687517),(1529,1396146123605008409),(1530,1153060609002537133),(1531,1148557009375109293),(1532,72845418376549429549342860),(1533,1148557009375428796),(1534,179776191578188),(1535,194065480204296),(1536,222105241526313),(1537,76471236550653889863131157),(1538,31435650401713008532815880),(1539,238052791263291),(1540,176480139853886),(1541,3837202016899514548232),(1542,8412688192242479177875),(1543,194072325898295),(1544,1736805),(1545,3800421132488084480022),(1546,704566),(1547,69825297104956),(1548,5111763974927156791759565879345288),(1549,4462657506695753466978510842306568),(1550,279245718563225617),(1551,170432825581590),(1552,69825498415135),(1553,2941239),(1554,238048428613670),(1555,1824027674583752780),(1556,1783495277937418316),(1557,176480139984958),(1558,163281637965872),(1559,1400689310483333182),(1560,436900847075950640),(1561,1400633229484130312),(1562,31433842382079911780335624),(1563,9445872497403710840981),(1564,8855446076609772716231),(1565,1585335794821480477),(1566,3579091732646768836616),(1567,981902929958609095),(1568,139653278580861),(1569,176475777458198),(1570,117110136283270),(1571,1661881595122647120),(1572,574473699433001609407595872390),(1573,72846340893919642727358599),(1574,572019281995685929),(1575,227061969379350),(1578,13023869716791220813832),(1579,3800308532600855928854),(1580,972894630655205523),(1581,31435871618512959398289416),(1582,247724370334834710),(1583,572019281995743280),(1584,66498484090639526938181777),(1585,1153060609002741965),(1586,72845455265533977341075596),(1587,959367887847800989),(1588,53198639737299335484866695),(1589,572017632325533727),(1590,1144046262788169905),(1591,1261048029516054535),(1593,423368603623178265),(1594,1067478469435760772),(1595,12101960372664677203976),(1596,170431214968879),(1597,1396172513024851975),(1598,6287802010311564353210281994895364),(1599,108203546837467422882717769),(1600,14462814868921438027822),(1601,7674638256168252850309),(1602,119860794867909),(1603,175925887344657),(1604,515044718053547161499015979150),(1605,12986944728738600427537),(1606,1139511872942481561),(1609,1139543212715417820),(1610,9335065929974743072916),(1611,3800421132487614472212),(1612,436900847076171798),(1613,65288783476248604302254213),(1614,1860043277261791305),(1615,13577312604388730871825),(1616,4169450606599229636625),(1617,65288783381672462371586183),(1618,7969822189595405721735),(1619,14093884491596093440062),(1620,995348850271772694),(1621,68916630855267512113897604),(1622,8412544059460069523588),(1623,62870636653085369849487496),(1624,13614192579538177277990),(1625,1085495068914524333),(1626,1585320400987488287),(1627,227055460081686),(1628,55616491367525793297211525),(1629,12618036868861838041110),(1630,6004063715513162776193889242218504),(1631,1842020078028251140),(1632,846779399948766841137961050116),(1633,1031445275444158665),(1634,1031448024491663561),(1635,314470925933311835585707712529),(1636,1013430876867567764),(1637,227054990180374),(1638,9335083936124767641753),(1639,38387564205347329960124424),(1640,9445872506202488479932),(1641,77380144848956865694474416),(1642,197370860912702),(1643,563003285842878486),(1644,1540278906014588953),(1645,120960776315013),(1646,3579051193653321211926),(1647,10330568523584068886553),(1648,175925551824927),(1649,12544222866020157857817),(1650,27204041026120535947534340),(1651,9445881516150320652447),(1652,77380661294709194334920854),(1653,436899747228737567),(1654,1013430876733087897),(1655,77380144799411771899830473),(1656,8117540287063193264261),(1657,77077913344508114605703313),(1658,76473450434700800018350225),(1660,72844237712862870622011528),(1662,8302025743298712903840),(1663,9445881516150522241214),(1664,1031445275242299525),(1665,1031443076219478164),(1666,9445881514501254660255),(1667,9445881516149314142367),(1668,1139540462392541341),(1669,1139543212447015076),(1670,1139534415213011077),(1673,4685909895569302020127),(1674,65289410566464070132859025),(1675,11843246591219194896409),(1676,118761551667348),(1677,72846488539946319787458735),(1678,34088887443478),(1679,175926021529617),(1680,226503422304287),(1681,210015244632119),(1682,1720444884228038711),(1683,8302007727800557535380),(1684,1080994217999245484),(1685,2547999),(1686,9335137999112780685444),(1687,1261048029516054545),(1688,572013783833567273),(1689,3800421130838347161622),(1690,1720444884026638391),(1691,1031441426146468004),(1692,1139528917520589001),(1693,1139528917520195737),(1694,70126220906298579530875015),(1695,9445872497402100031643),(1696,1013428127148531847),(1697,1031445275377049801),(1698,1139543212245655772),(1699,1139534415481462938),(1700,1148541614803345562),(1701,1153061706366836926),(1702,118761551700173),(1703,572019281391706153),(1705,13577312605488242302993),(1706,1135039063399170237),(1707,2695489),(1708,13577312605488242360361),(1709,15680241429891399680048),(1710,170434436251703),(1711,4685968444013859700798),(1712,564565947324812474808181899412),(1713,72845344589573134576918664),(1714,1783457341564633129),(1716,77380661380308926490812592),(1717,8892362086054467592393),(1718,1049465172316979241),(1719,70126220906302428560302216),(1720,67405584369311056089612424),(1721,534855084371945943980223701127),(1722,68009493665100585403318407),(1723,1585320401323089951),(1724,990910129817165977),(1725,72846340934460285912645768),(1726,1031441426146336915),(1727,65289410679057909309161607),(1729,9445746397716004733009),(1730,1148557009375502556),(1731,1148557009039925468),(1732,1148557009039925461),(1733,959367887847719065),(1734,7969880750134456926341),(1735,9371954918370355814558),(1736,716158662817661060),(1737,1031424932129874068),(1738,65289853509024612403519621),(1739,9408654724793481027741),(1740,77077913146324987896111249),(1741,1144046262788145329),(1742,3023169),(1743,633901773564598946092073427101),(1744,1837528577726980174),(1745,71335183677941553137254565),(1746,1139540462862188701),(1747,959366236768223379),(1748,123709689569481),(1749,1396163717401862169),(1750,1860034479021023257),(1752,1153060607593275566),(1754,1540300898059345942),(1756,227057674674207),(1757,176480139796511),(1758,4685968447862754230310),(1759,31133418915280303409061913),(1760,34155991763780352061521928),(1761,968391031363379333),(1762,117111142907997),(1763,101717107875892),(1764,69824827088921),(1765,4685968447312595968073),(1766,1261030437329993745),(1767,163286000001062),(1768,9335065929424987136153),(1771,1139538264442970285),(1772,101717040627753),(1773,193528073035870),(1774,70126147101307335622434980),(1775,1585320401322975249),(1776,1031445275242733716),(1777,163281168023574),(1778,1044961021658767556),(1779,594282856124500891624589729940),(1780,572010484828921878),(1781,572010484828921881),(1782,62870599741582824055120008),(1783,1139534415078301844),(1784,9445746396616225054880),(1785,175930383761439),(1786,307037240588872628475169177628),(1787,77380144799410671918325920),(1789,49185168203596018723410627093334376484),(1790,9335137996365679403184),(1791,77380144799411771630887057),(1792,1139534415213011092),(1793,9445818464107210014769),(1794,1616862092798517342),(1795,1139534415078695060),(1797,11437445244293988294681),(1798,1153060607526084765),(1800,1540278906014343187),(1801,12618036865012607426579),(1802,2271751207637107473949635981131780),(1803,13208337187765825708079),(1804,13208364209366677250121),(1805,9445872508950931742893),(1806,77380144799411771899814089),(1807,1540282755445891091),(1808,194069641347094),(1810,1396163716931960851),(1811,110628150043578852197384247),(1812,6004316231099598000573751083728900),(1813,14315123789751604518916),(1814,65289927187903518518485139),(1816,1540300897387995167),(1817,26296165952668867930267652),(1819,1139534415213011140),(1820,61147003104704681136616215439278194764),(1821,279256165937184790),(1822,571990141716267030),(1823,999917878961823879),(1824,999917878961578119),(1825,140200551743647),(1826,1720444884026613847),(1827,38386900045993434027507756),(1828,9445872508401176117421),(1829,1261055726500126728),(1830,193520556818509),(1831,119311306506264),(1832,30829305680793252013326340),(1833,191870819483724),(1834,38387564200851427920691238),(1835,1585329197751697425),(1836,1085491219885859020),(1838,3320765255821304053764),(1839,1819630175345106985),(1840,99135754568063921825587268),(1841,8560118009301034123397),(1842,423386195809214484),(1843,1031427681043259561),(1844,1783478785128718412),(1845,1031424932129742981),(1846,32989040074774),(1847,27203967239142594794635270),(1848,1585335794821480533),(1849,990909029500002437),(1850,990909029164687493),(1851,959370087072440473),(1853,7969822190145161552008),(1854,11474343214599618478088),(1855,1396172513494884393),(1858,65289853400915678338285701),(1859,99135754595085519656919108),(1860,1071984270166507591),(1861,1540282755446136851),(1862,68010047175525681025196168),(1863,224854221955118),(1864,4612091385279905505326),(1865,14610393324560448962604),(1866,3468379737509964488712),(1867,1860056472676524094),(1869,49183545469673846359423312498885017604),(1870,34156250045217882449068076),(1871,1441181021038223381),(1872,4685981958111478079561),(1874,7261360160767892013333686882713604),(1875,15237506058024617959497),(1876,106390158108042179981795401),(1878,4685981958111478120535),(1879,34156176249234388490338350),(1880,122414069660383002459521028),(1881,2693494877130267500564),(1882,4685896380920115945497),(1884,38387232159432809294143496),(1885,1261038133911388179),(1886,1720480069539602523),(1887,1720444883556900943),(1888,10920940921525658525704),(1889,99135754491495030840434713),(1890,68010268698602296885641361),(1891,13577312604388730732585),(1892,1441214007326769193),(1893,188029843783767),(1894,1585320400853270605),(1895,11437373169105750794247),(1896,30829748429675369062522886),(1897,77380144799410672119685280),(1898,21476401212),(1899,222109872152620),(1900,4685909896117984157740),(1901,14647106637931078631428),(1902,65289853400911829846261893),(1903,111225344837124888237309997),(1905,15089828495700107870212),(1906,1139543211976859805),(1907,13577312604388730732561),(1909,905307647540011140),(1910,9335137994716411928752),(1911,1139511323186667673),(1912,67102135271650004401569934),(1913,68009493660596985775947921),(1914,10920940892388331790341),(1916,59847953106111429574983815),(1918,9335137994714801275044),(1919,9961593115210722435078),(1920,1085497267937943748),(1922,11363433064927097757716),(1923,1085497268072390852),(1924,1396163717401862163),(1926,807160482324201356930176049158),(1927,1441203012210237461),(1928,716156463525970052),(1930,222105577119788),(1931,631425893006340754539971584148),(1932,631425893006340754539904475289),(1933,111225344864159681416372293),(1936,38387195238940657974698025),(1938,222105442885678),(1939,631425893485965109306351411348),(1943,68009493773195772754575508),(1944,53199193144132843315757192),(1945,1153060607593136285),(1946,1261021641035620359),(1947,783720903834050715),(1948,626464157218668824716580651153),(1950,105015642783903),(1952,59848285192545700758487175),(1954,111225344837137533896097839),(1957,4888516330822665503396764843049092),(1958,1842018978516606982),(1960,4169428084752130891798),(1962,66499000473372251483439244),(1963,77380144799411771899764896),(1964,76473450434699699634307231),(1966,99135754550044025355288644),(1967,68010047175525681025196180),(1968,85772108210197),(1969,87421443301508),(1970,123709689569425),(1971,123710025072799),(1972,631425893449098665299302154399),(1973,77380144848943670346776751),(1974,108203546837467972772749385),(1975,31133160660864922755940356),(1976,4685909895568966475798),(1978,111225344864159682556985361),(1980,13208377720715449131055),(1981,24763678768),(1982,1071984267951915110),(1983,4169292957517695074321),(1985,76473007514655505762656277),(1988,1139541013222342862),(1989,62871780364728738858016904),(1990,102266461036689),(1991,508960090515554321),(1993,1892406),(1994,1499238),(1995,139103322218702),(1996,131406270963916),(1997,1153060608197492941),(1999,14093884491596093440031),(2000,11363464594521126412293),(2001,100611824279639),(2002,1261055726500126740),(2003,99135754568056224505733137),(2004,128452537793668148296753200),(2006,1085494517682479270),(2007,837764099362381959),(2009,86867257516055),(2010,1044961021121699973),(2012,154485075001366),(2013,1148522920018280607),(2014,132506789404744),(2015,72845455265533977341075592),(2016,1474645),(2017,77380144848956864553672879),(2018,1148557008301424797),(2019,1085497268072390820),(2020,77379554481080115717071007),(2021,77379554481080115649912991),(2022,31433842382078812268691473),(2023,151045309478375635528464777220),(2024,6456765792650860642348),(2026,1261030437330010119),(2028,29319919473868719998050324),(2029,9445872508401713119441),(2030,860291444757594268),(2031,13577871053491303743529),(2032,860210070494019601),(2033,1819516375958724657),(2034,1265559328208117785),(2035,2292169806059954773563903186214917),(2036,1153060607928680605),(2038,9335083938325132976273),(2039,436900846270644272),(2042,77380144830928721678827695),(2043,70125372315538792245166215),(2044,1261048029516038161),(2045,1148549311250399407),(2046,633902378470253124226024464541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745295,get4 s2745295 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745295 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc763889d1009 0x231c32885070d3e 0x9d4056802f1c66 0x19f40f68353001e) (w 0x4c5698ef488ff 0x414719854f1cde 0x1740dd8c8c820b 0x231c41a8b3e8377)) (q (w 0x13c2aa80ff10b2 0x91c31681bb086a 0x6ee3b1891d0cfa 0x18d407884b90181) (w 0xc4c08281bb037e 0xe406e829f03ce 0xb5423f8f63001a 0x84c5c285390172))) (q (q (w 0x83c0ec81d703b6 0x170c08a83c3048e 0x179c2ea867d1602 0x2374114890305be) (w 0x3bbc47b83d91586 0x3f041a981ed03d6 0x23a43b1891d0672 0x6c43af892100a6)) (q (w 0x4141f140b9803a 0x179c05c891b0dd2 0x240c33e8b0105be 0x2b0c1ec88dd0452) (w 0x14c0f68eef11ee 0x23a419c875f1242 0x740d88763123a 0x2e60f58fc106a6)))) (q (q (q (w 0x13bc33380e10541 0x127428784ed0892 0x3bcc6ba800d01c6 0x3ed451c8f631ece) (w 0x38e06582410d0a 0x38c078c94f1235 0xf64203881512c2 0xce408a80cb11ee)) (q (w 0x2c0415940cb91d2 0x90406589030cfa 0x1d7c4908b85022a 0x1d8c48e88e90672) (w 0x7ac7e0801d0362 0x14c05c88d5023e 0x277446988f68173 0x23742f783df1586))) (q (q (w 0xce43af89210172 0x6c43b1891d11d2 0x3b3c0d4401d803a 0x206449f87750173) (w 0x30bc63c40cb902a 0xd9a071c3d90da6 0x1d745b58d690572 0x37ac1e1892117f6)) (q (w 0xdf44668f6111ee 0xaa40298115130e 0x244c00e80230cd2 0x2e12082cfc11206) (w 0x14c08a810510be 0x2482082cfc1003a 0x6ee6f581b18e4e 0x261c466837d11ee))))) (q (q (q (q (w 0x2454335891b0552 0x1fa20f3c01d0046 0x79a0f5c335065e 0x261c7b083c313c2) (w 0x741548053022a 0x272c69a88f683cf 0x21b402289610e5e 0x177c54b8a9f1932)) (q (w 0x47c39385991242 0x246c4eb88d5025e 0x79c42f89150cd6 0x4547e08105123a) (w 0x244c00e802300a6 0x23bc4ed801c820b 0x261c601411f8e4a 0x24547e080bf04de))) (q (q (w 0x41408f891d0cee 0xaa402981150a72 0x1112082c01d0046 0x170c11e8ee51f06) (w 0x23dc56188dd022a 0xf0c7e2892106fa 0x3f044c38f61020a 0x4be029801d0552)) (q (w 0x3f04029811513ad 0x2cac1b141e7825e 0x10d41eb855510ba 0x210c4e4833d11ee) (w 0x92c0ad826d118e 0x27466688dd06ca 0x17cc4ba8ac91e5e 0x47c48e80bf1206)))) (q (q (q (w 0x79c46a8f61024a 0x41430d8fc1025e 0x45429c80230cd2 0x3f1a00ec01d00a6) (w 0x78c2c440239b46 0x1abc2e18d9e80a7 0x195c2a840bf8ec6 0x47e1838e50820b)) (q (w 0x2452092ca270e89 0x79e477812f8e46 0x25e2114c075118d 0x1c8c47742b392c2) (w 0xb7e5ac8a308573 0x6921bec16112b1 0x8c4db43e39266 0x1892011c6830d5e))) (q (q (w 0x4fc4e2444594e2 0x145e49781a488ff 0x2d622a8c86b0e81 0x1adc3a345758efa) (w 0x100c7f184068b2b 0x8d2314ced70be7 0x1b6e301862d81b2 0x3fa36fc6851409)) (q (w 0x36411a86e989ba 0x1ae421486508de3 0x398c179827a8e87 0xb341f547498582) (w 0xfae2ef8c98859b 0x1dbe2d985c50939 0x2482189c31305a9 0x2b1c49047859be6)))))) (q (q (q (q (q (w 0x241c2dd899f0fdb 0x13ec37d482b803a 0x133626687ac905f 0x20f67fc80770a0e) (w 0x1da2426c3351dad 0xe845c048538e56 0x100c426840890ab 0x1254350882e909b)) (q (w 0xecc3f346a19c8a 0x24ec6da482f874a 0x217e259843090b7 0x18a442682cb1e49) (w 0x1622314c7790597 0x4fc555486b8bf2 0x21f64a68f9290f7 0x21f43d3893f183d))) (q (q (w 0x32da43ecf9302da 0xb64204488782da 0x6c216cc3a706ae 0x10747b3487d90fa) (w 0x1afe24f86be9143 0xb0a443c5df110d 0x1c8c12989150d0e 0x234e1eb89f2918b)) (q (w 0x33d243ec87d1199 0x92467a49338486 0x255e214849c927b 0x46409380670c51) (w 0x1d261a187488c53 0x24d24adcac711b9 0x134a4afc0690876 0x33047228b5707ba)))) (q (q (q (w 0x21e2269c5df09e6 0x23aa4b9c0ef0f32 0x1adc3a048eb8e5e 0x261e0b58fd492f3) (w 0x29d24afc16b12bd 0x3a2466c499d8b92 0x3f405a849d0dd6 0x2a2c589834101ae)) (q (w 0x8f42e4812f0d0e 0x23742ea899d1eca 0x22fc403877f158e 0x241c46a8c1f1012) (w 0x5b47bf88c7003a 0x244c1ec891d1206 0x244c11e8f39052e 0x24744818f7f118e))) (q (q (w 0x22fc56388dd07b2 0x17240b68c1f1012 0x154c46a801d120e 0x7448389131c0e) (w 0x5b460f88070efe 0x307c403877f1b6a 0xa0c7e746eb82da 0x20541aa8629055e)) (q (w 0x201449f8e3d0fb2 0x24744748c1f0672 0x48c0b681150dd6 0x1d221aac119024e) (w 0x2fc7998d9f052e 0x36d205fc68b0ec6 0x39642e6462982da 0x2fc011812e8dd7))))) (q (q (q (q (w 0x201c3bf86291226 0x241c46a85c9183e 0x5b400e812306aa 0x2fe2dd8d448047) (w 0x21f41c3802311dd 0xada011cf9306d6 0x134c31243559d3e 0x177c41b898d156a)) (q (w 0x100c1e98c0089a7 0x8c0d846298812 0x207c3ee83548047 0xbc01480f886ab) (w 0x1db43ce81328053 0x5ce0b98a628267 0x3ce2099c0130265 0x1e7c5e847498476))) (q (q (w 0x23323cece4d0c4a 0x10c3c3487d8046 0x267e21d806b0aae 0x26be33e801f1fcd) (w 0x3fba4d8c59d1371 0x3e24dbc5030672 0x1a3437949c381a2 0xd5c19388c48de7)) (q (w 0x231640f87fd0802 0xb0c298834100a9 0x1d0c06f86350cce 0x24542ea86c50d0e) (w 0x94c391899b0ea2 0x22fc2b685bb06ae 0xa6c49083d9118a 0x724435405591ee)))) (q (q (q (w 0x34407f83931eca 0xcd43e788c70f36 0xbfc1478327067a 0x24fc40b89f70802) (w 0x1543fa89cd0ff2 0x247415485bb0caa 0x248447b83d90072 0x217471888dd0de6)) (q (w 0xa6c1ec83a9118a 0x248400688f711aa 0x52c0a381b7036a 0x21f42b681150276) (w 0x15b439788a7070a 0x2174718405590fa 0x2144b688c511ba 0x18d20dbc3d90536))) (q (q (w 0x17543a180df0a62 0x25844cd8915010e 0x94c1208ca512da 0x264c46e88150e46) (w 0x23a419c883b0802 0x23541ec83a9036e 0x248448e88f7001a 0x45409d814b028e)) (q (w 0x154453856d0b76 0x23bc43e856d0e5e 0x23741d48e6c80ab 0x340c288f711aa) (w 0x56c09d814b028e 0x1cbc43e856d114e 0x15648988ef00aa 0x37c440985210939))))))) (q (q (q (q (q (q (w 0x15b42dd89ad0c7a 0x36ec20141b78ec6 0x237446a83df0752 0x6dc12382411242) (w 0x22321c9c87d00aa 0xe4c48946f38fd2 0x235c56188ea8727 0x23b443e81b70482)) (q (w 0x15602a839311e2 0x1d121c9c01d120e 0x1f3e1ce83a91252 0x1e2a435c5b30a85) (w 0x6c130478b850a 0x22360918e6484c3 0x1e2a462c1151389 0x161c11a478b82ea))) (q (q (w 0x35c2c3c6f1045a 0x235e0b68a668de3 0x30021f7c3ef1a0d 0x135402080cd0f26) (w 0x86410d8557039a 0xffc3e2877f066e 0x1e2c54e8815100e 0x1061eb8175050a)) (q (w 0x15ca1ffc93f1089 0xe7451382fd0082 0x23a44ea88d50bc2 0x1dfe46e872b11ee) (w 0x10436c83ad14d1 0x86410d81cd061a 0x201c44087c50c2a 0x5d41428a9d100a)))) (q (q (q (w 0x132448a857307ae 0x23a43bf8b97162a 0x275446a88dd0bc2 0x1cac47b86f70e96) (w 0x1dc481404191de 0xfbc16a41cd918e 0x2f2c4688ce70ede 0x31ca1f7cc6317ee)) (q (w 0xb441fb4107820e 0x13340d543f7859e 0x1b663fb81aa899b 0x34ca3bfca7d08dd) (w 0x308c30a478b8872 0x240c03d8e4a8fef 0x23ae1428b32900b 0x246a476c61119cd))) (q (q (w 0xdea478c93f151a 0x3f940d44929986e 0x5b42b5890300f6 0x34c07d496d87b2) (w 0x24a24c9c3450106 0x3fe2494cf3d031e 0x116c27749ad8246 0x272e2b78b989393)) (q (w 0x55a4ebc28509ad 0xb8448149db821a 0x36b43d38e4a93c3 0x20ee19b883a93e7) (w 0x1d1250ec5151f91 0x3f947d24a2f8b76 0x19cc47f4a3187ae 0x239247fc9191202))))) (q (q (q (q (w 0x23fc47388e30ce2 0x1e9c230866691c7 0x5b44a081a904fa 0x23962f78e9488c3) (w 0x3eea170c67505c1 0x2fea473cd0711da 0x1fac60048ff873a 0xb3c1a28c889203)) (q (w 0x397c17e88549233 0x162c2c887eb024a 0x18943108e4d09e6 0x296e42a8e5e9473) (w 0x13e4532c59d0c4d 0x29c6194840694d3 0x12fa52dca5b07aa 0x151225fc14d047e))) (q (q (w 0x3646444a758ade 0x260e2b7898294fb 0x29d60a385c914e9 0x29c2541c3ff1a41) (w 0xbd46444a7187ba 0xffc4364a8b81fa 0x2a5e1a282d4952b 0x124254fc12117a5)) (q (w 0x150a555c56f0132 0x340a55ac4230ade 0x5342a44ab78ade 0x2b4e225848c9593) (w 0x102420183351e29 0x299627f8a6495ef 0x2c262e481531e2d 0x5be2a9816f02e5)))) (q (q (q (w 0x6f20b9ce530b55 0x105c5a64b1d80fe 0x379c6844b2b80e6 0x1bc65f4b3f8b92) (w 0x2e067458ee29687 0x2aa25afc06f16bd 0x10fc32e4aa980de 0x25845ed4b8d8d92)) (q (w 0x246606b89189753 0x2d6a5ddc3451a35 0x2d6e2e481530786 0x2f461d683310811) (w 0x1b5a601c0ad0861 0x194236bc74f0616 0xadc205869f04a6 0xcec03c8b1b0e06))) (q (q (w 0x208e3b688229637 0x308e2eb85910c41 0x4c621a854f0261 0x3c02617c1151bc1) (w 0xd143784c378846 0x314e2ce8bd298a3 0x1894310859116b1 0xfa61f4875496b3)) (q (w 0x2bdc42a83d50959 0x1242638c7eb095b 0x108c2b7809d0d26 0x32360b88eda9913) (w 0x2ccc3f083071901 0x215457b4b339c32 0x11a400b841a9903 0x202c7344c8f88de)))))) (q (q (q (q (q (w 0x144c6b74c91991e 0x1fac7928af69983 0x33665328c70999b 0x33d609381190ef9) (w 0x3ff267bc5131f15 0x308c66c4cfb8eba 0x1a4c211848a9847 0x115e34984569a1f)) (q (w 0x1272688cecb1a1d 0x21ac24684db1396 0x108c2b7809d1912 0x29b621c8a6c9397) (w 0x1d1a61bc6af186d 0x8ec5ad4d1b8d5e 0x34862b58b9896b7 0x2152699c6c71d4d))) (q (q (w 0x13c2434d35973e 0x323463d4d518922 0xf3c78a87e30ef2 0x5ac220855698f7) (w 0x6945cf8c809acf 0x10e47098ea49adf 0x36061248ec49aeb 0x21a649d816d10d1)) (q (w 0x1f9205cc0b91add 0x2a843bc47e58676 0xb4c0924aa1973e 0x368e55087e69b3f) (w 0x36be13a842d0ca1 0x21b449d89e71ae9 0x286c312806900e2 0x1ddc3f74d758872)))) (q (q (q (w 0x16444c547ef867e 0x36ce0908cbf092a 0x6ac6dbcc9d0f4d 0xfbc0204db39b66) (w 0x1b9c701404186a6 0x162c3b7873f1862 0xb545a5839d1cea 0xe640bc8d8b17c2)) (q (w 0x32ac1bf8009000e 0x24842ef8a0911ee 0x244c34d88cd0082 0x260f388e90872) (w 0x13cc27c8db31269 0x275c47b8fa31436 0x23a446a866f00f6 0x275421c8913122a))) (q (q (w 0x1de2004c00903ce 0x207c4048a5b1c4a 0x2dcc442807300d6 0x1cac47b828511d6) (w 0x10e419c8ea11242 0x235448e88e9122a 0x79c004891313aa 0xd439e85488013)) (q (w 0x32ac1bf8d8b06c6 0x36cc46a4179829a 0x13e428288c716b6 0x237449a8a1b09e6) (w 0x5e44668dbf00f6 0x19bc2ef8a0911ee 0x244c48a88e91242 0x2421c81e70eba))))) (q (q (q (q (w 0x11a43208ec682f3 0x1f7441b88990562 0x23ac442888313ce 0x23dc19c8439050a) (w 0x24743b485030e56 0x24489891511d2 0x2f52004c17911c6 0x2074638417989e6)) (q (w 0x26004891a8733 0x35ba320c3d31371 0x240a34dc8150f4e 0x28cc46640098012) (w 0x20c2504c00903ce 0xa740064b5b993a 0x152473a89290282 0x19bc5ad8a6d0816))) (q (q (w 0x239446e81251c36 0x10e403d872b1242 0x101c3a68e189253 0x20e4418881f13ce) (w 0x215465f8aa68e9b 0x103c20b87eb092a 0x231c19b874d14da 0x17542f585e71266)) (q (w 0x248447288dd1252 0x1ec4f088f70e56 0x16ec09282fd1412 0x79c4ea88d50012) (w 0x10e447489150cde 0x360a494c9031236 0x23744638bd90486 0x239466385d50e9a)))) (q (q (q (w 0xce43958921141e 0x233403d89e111ee 0x10e44948a33123a 0x2454474891b0cde) (w 0x79c00485bb1206 0x1fac76b87508e9b 0x391427d84f50d46 0x226445d8d590dfa)) (q (w 0x1b1c63f89e71102 0x238c48e89210672 0x240c48a88e91236 0x243a687630ebe) (w 0x1e43eb86248013 0x2f542318ec08e9b 0x24ec4b08a29146a 0x393440a881909e6))) (q (q (w 0x303c51c879f0c4a 0x177c33d812505fa 0x118c2c58b7488c7 0x177c4ea88d507b2) (w 0x6a442d87a688c7 0x24842318f928faf 0x79c47489150082 0x1602020c9030012)) (q (w 0x298c75781d10b22 0x1f8c4cf8b2b1d8e 0xe8449d8a15113a 0x21c443986cf075a) (w 0x189422289b710da 0xce458085df0a06 0x275415c41d18cf6 0x247448a81d111aa)))))))) (q (q (q (q (q (q (q (w 0x2402087271242 0x10647489031226 0x7460d8874b0ed1 0x2215cca951969) (w 0x1d320e8c04103a2 0x1f5a231c3370a0a 0x233446e807b02ce 0x118a2c0c2450476)) (q (w 0x2ef42c088c716fe 0x19ec2e481530786 0x177c48188e9122a 0x21b421b82b28b03) (w 0x189450d82570d9f 0x19ec282807908c6 0x1b3c50d44638bbe 0x1b3e2ef867b0c4a))) (q (q (w 0x100a159c2b310d9 0x238e538874d90aa 0x2e0446e84bf11ed 0x205449d8cb702de) (w 0x1fac24a8ed711c6 0x13e4159879d0f3e 0x97412b86cf09e6 0x23a423188c70bbe)) (q (w 0xca40bc416f922a 0x3b0453486250f3e 0x2584514898d056e 0x19ec40a8819103a) (w 0x1fac76b88e282f3 0x13cc27c82b30f3e 0x95e5e885df0d9e 0x23a448a816f02f2)))) (q (q (q (w 0xf647c9416f8bbe 0x1e0c74542b39242 0x118e2ef88e30ef2 0x32dc4c68c8d0f39) (w 0x23dc2318815103a 0x1cc03582b30e5e 0x177c474865502de 0x974269416f9242)) (q (w 0x20740bc893b12c2 0x1ec2ef867b102a 0x1ec3eb816104ae 0x160446a816f119a) (w 0x245448180090caa 0x4bc477892111d2 0x1040e886f70eba 0x2e945a640419226))) (q (q (w 0x20d43ec85030672 0x303c312416f913a 0xf640b68a8482f3 0x6a40b68f9283a3) (w 0xce420488190eea 0x233403d8745073a 0x240c02085bb0012 0x277a12bc91d11d2)) (q (w 0x229c47781150f9e 0x247412b856d1466 0x95e47489150082 0x23da0f3ca3303cd) (w 0x248c6f98463966a 0x258440e882b073a 0x12fe40287a70f5e 0x25b42d48115114d))))) (q (q (q (q (w 0x2334474872f11ee 0x79c43e83ef1242 0x233447484bf11ba 0x95c020800903ce) (w 0x23340e888f683cf 0x240c466807b0e5e 0x23a43b1891d0672 0x1040f3875f1242)) (q (w 0x1540208a330012 0x10430d81e70ebe 0x24c76e40098012 0x1560aa8b228083) (w 0x24e19c867315f9 0x1efa0e8c67d0f19 0xf5c3d541e7993a 0xe5c10181e484af))) (q (q (w 0x1d14088c21d0222 0x3f6c7da800c843b 0xfbe2938d4108f2 0x126424d88130a61) (w 0x149c6628fda897f 0xf1a25fc5b1097e 0x15743a28e4907de 0x351c10e81e103c6)) (q (w 0x149c31b823d0932 0x241a1f7c5b10c66 0x35145c244bf897e 0x7448683ef0a62) (w 0x18cc24c849b097e 0xfbe2d886370486 0x70a25fc49910ed 0x193c4aa83c706b2)))) (q (q (q (w 0x1d147ed8e49072e 0x1574239847908f6 0xfbc24c8d47043a 0x18dc12386330a4e) (w 0x93431b421d8b62 0x11621e3c6330a52 0x4440f2855d0016 0x351a088c745072e)) (q (w 0x11ce2d886371a7e 0x351c088c72d0221 0x18dc24d811088f7 0x11cc6a383ef0b62) (w 0x932088c01d121a 0x24346a387450406 0x18cc31b81110a52 0x44600e83ef0b62))) (q (q (w 0x44400e821d1219 0x80c23d890c8407 0x126c00e8111048e 0x4461f785b10c6e) (w 0x229c2c4839712a9 0x18dc3a289070b62 0x44608883ef0b62 0x442101c32107f1)) (q (w 0x1ec5ff421d8bea 0x178c366875487df 0x6ac00b853a87f3 0x241443c87b10252) (w 0x16d453b447390de 0x134e3388e8688f7 0x4e0d480130349 0x1106145844109ad)))))) (q (q (q (q (q (w 0x1df22c0c3d91a39 0x24fc3ba8b790026 0x2a722d4c8151032 0xec01f84431a56) (w 0x6a473880050077 0x1e9c43681070026 0x5b42f083ff1462 0x110e38f891e807f)) (q (w 0x2c6a367c1531991 0x13fc5ae47838a0e 0x1efe1d48c208f57 0x29423e7c3ab1841) (w 0xada3ebc5e10b3e 0x1f6619b8079185a 0x742402c5051435 0x21b2415c6731962))) (q (q (w 0x10e455c48e3993a 0x56c2d081a89253 0x25b62f3892492ab 0x168609185a10349) (w 0x3d724cfc6af1f8d 0x25f42f849df8952 0x25f63ae8b148be3 0x379a4f0c6af0ca1)) (q (w 0x172c5fd87470d72 0xa2c21e86629413 0x198e3478a04887b 0x2c1a22cc4db08b1) (w 0x3dec3c64a338b72 0xf861f087508f1b 0x11e32f80470cb9 0x152a32fc33917dd)))) (q (q (q (w 0x16bc31b4a398b7a 0x1022542c5f514ef 0x16f43674a95867a 0x2ae62948ad08d9f) (w 0x34720cbc197163d 0x200c1b94ad18756 0x46c09487789007 0x4a641080468237)) (q (w 0x82a57ec55f0a85 0x58403e4b078166 0x13dc2eb8ce49637 0x19441778af89647) (w 0x16f42a442ef85ee 0x28e62b68a3895f3 0x2cae301824101bd 0x745adc71d123d))) (q (q (w 0x4425b9c90716bb 0x379451141118ebe 0x52c2a34b7f890e 0x1dc608c87709703) (w 0x39925d2c0831385 0x252439c4bd98256 0x22bc5b14c0f902e 0x151a457c3b10e72)) (q (w 0x2f3a323cd190c8e 0x21e46114c2d8cde 0x6943d787b1103a 0x2a846404c239ea2) (w 0x2a4415b4c8182be 0x13e42cd86269523 0x40427080f69957 0x2cc619c8b309963))))) (q (q (q (q (w 0x2ab2664c5e11251 0x6a2672c5dd09e6 0x34ae034828b1f72 0x157269fcd710ab9) (w 0x2e9a274c4e509d2 0x10c0d44ba780f6 0x16d424e4d4780d2 0x16e47694d718b8e)) (q (w 0xed435387389b07 0x5ac79a833e876b 0x1f9c3cd87790fe2 0xcfe20484030602) (w 0xc7a178c2f116f5 0xf24109431f8472 0x128420d420d841a 0x1fc602d848e8793))) (q (q (w 0x15125c0c4251701 0x10b41174db38b6a 0x28e60a38a389b77 0x15126dfc1410a89) (w 0x13143294dd38b7a 0x1742262c0c516f6 0x14ca6eac4970936 0xfbc312453389ba)) (q (w 0x349e2148d2687df 0x18526f2c4db0ab9 0x303c56c461599aa 0x335625a8490981f) (w 0x185636383d90c29 0x379e6d6886d1aed 0x1f8a6fccd9d0df9 0x30ac20341298252)))) (q (q (q (w 0x2052615c33907be 0x3a5c4364e039456 0x2fe437a4e098c4e 0x14145438ff89c1f) (w 0x388e00381569c37 0x2a32663c33d198d 0x177c75a47f78fee 0x82e0ec820a951b)) (q (w 0x38be4ab86b11e0d 0x298a28bc5170c4d 0x6aa718c07100d2 0x6603680e90032) (w 0x188a036c80b191d 0x62468a40e98a12 0x38d62f286249c67 0x131a6c7c4971b1d))) (q (q (w 0x1d4a05dc4210176 0x1fc4e144218dae 0x65e11d81968daf 0x187e2f184f30c3d) (w 0x1522724c2f50189 0x2cf2725c423027e 0x51c4f24b3d8296 0x39462f28b7493cb)) (q (w 0x18825b3c1df16cd 0x2c7114e538bca 0x150c58185889c47 0x396e2da8f549607) (w 0x192a72fcc290f39 0x1d746314e6392ae 0x3996124863498c7 0x312736c3d91a3d))))))) (q (q (q (q (q (q (w 0x39be07d80ff048a 0x2bc67cf8af11745 0xc4a3b8c1270ee1 0x2e92174c39505d2) (w 0x222c35443138a3e 0x2c426343958eee 0x124c2d340b18856 0x1c7448344938b5a)) (q (w 0x16b6551800c8b4f 0x16b62d682750019 0x2d8a354c3391d65 0xd9a445c07b154a) (w 0x32552c2730782 0x24325d2c13d029e 0x32738c907003a 0x2b6273cc13b0296))) (q (q (w 0x15bc0204e81866e 0x3a0e28e84908083 0x12643094e87883a 0x261c5314e89892e) (w 0x61458e4e9996be 0x1abc347864c830b 0x33ce1248cf2963b 0x127274fc41708d1)) (q (w 0x442751c5af0b72 0x9140a141118bee 0x1b6e12186da8287 0x265249ec5c31279) (w 0x1d745fa49958ad6 0x2ae61218ab897eb 0x36ea4f2c56d13c9 0x19d45364dbb82a2)))) (q (q (q (w 0x3a963388f6c94db 0x6e258fc23b163d 0x19c469941b992ea 0x339621b8ce492eb) (w 0x3f325d3c675174d 0xcdc4004d33866e 0x128e2518df49003 0x303a3ebc3b10fad)) (q (w 0x5a46954c0f8762 0x5be33d816e9a57 0x1d3a350c6770d41 0xebc6434105820a) (w 0x321e28a84ee8e9f 0x3b326fac76113dd 0x3d3475d4ea789f2 0x2dbc03880690efa))) (q (q (w 0x3aae0b68c9896df 0xc4a1c6c38d06e5 0x1d8c6684313816a 0xf644488d2299a3) (w 0x3ad609f85449d5f 0x342275bce310fc5 0xf242364ec5877a 0x17e453b43c988de)) (q (w 0x17e61ec8c1288db 0x211e1ec88471109 0x28ea461c24b1185 0x1ec4f94a77867a) (w 0x12ec21949f387ae 0x1ffc1bb4433890e 0x208c1e444bb95c2 0x208e3398b288fff))))) (q (q (q (q (w 0x3312570c5bd19e1 0x15a47194b298b5e 0x1ec443c8ba89827 0xc8c07d4e338f4e) (w 0x31e663c8c7a8647 0x2f2605c3371815 0x39a45ac40bd8116 0x14531877d18f7)) (q (w 0x6340c1800c9d97 0x3b3e2d78cec9d9b 0x347a769c5df1939 0x8fc0c24edb903e) (w 0x6342b48d7e830b 0x2fc62e48bf09aff 0x17243b4856b0a89 0x1882770c15313aa))) (q (q (w 0x1ec49848e191c2 0x6945a181aa9263 0x3b8e2938df49687 0x2b62772c7611c39) (w 0xe8c68e4ee9867a 0x32e0b680ca8747 0x29b22a5c42b0a95 0xd2c54b4ef38816)) (q (w 0x2c4611e8b10952f 0x39b2728c3df1ca1 0x21e277ac8bf103e 0x3a647344edb9db6) (w 0x20744c68ba89def 0x167c43a4ba9902a 0x3bd456748758762 0x17844c08d769deb)))) (q (q (q (w 0x3bee1ec84029303 0x286a5b7cb6f0929 0x262a781c4f3086e 0x26bc5ef4f078bae) (w 0x2abe0598aae9e17 0x1892789c59f0c4d 0x10347614f1789e6 0x3c7e0b385569e3b)) (q (w 0x1dda78ec4f91e39 0xbe458c477787aa 0x69e0b481a685f3 0x37a58cc5bd1cc9) (w 0x3dc25c852f09ba 0x37e068807f01fe 0x2c2a25cc76313d1 0x18047ab49e98c02))) (q (q (w 0x111636384449617 0x2a12732c6831965 0x14fc1b44a858abe 0x27ae3b189ea8a7f) (w 0x294a562c5b51589 0x1e6441c4f23949e 0x181e30686069e53 0x2cf22a5c5b90a95)) (q (w 0xdfc6c541af835e 0x2cf60438ca28c1b 0x24264878b5d1211 0xc3a487cb511851) (w 0xc1436982891c2e 0x16e44d3430587ca 0x269e2b8814d061f 0x130c7168d7f0019)))))) (q (q (q (q (q (w 0x362e22584869947 0x5941f385e51091 0x8c4275822c9c2f 0x111c2fd84ee9e57) (w 0x134025837a9e5b 0xc3e2b5830e9e5f 0x34e14e80d30649 0x18a214ec0250019)) (q (w 0x3702314ca711e4a 0x295c2ab46778cee 0xcec4a887e494af 0x3cd670f8e9892a3) (w 0x1e47d383551071 0x3ce663a874086ab 0x22ba209c41311dd 0x5041b34f3b8b3e))) (q (q (w 0x3d0e2eb85529e7f 0x1022445c3b11115 0x252440e873905ba 0x3d1e1d787a90f5e) (w 0x7021d1c3cf0745 0xcf47f74f119e22 0x5dc21d85569e93 0x155e28181788877)) (q (w 0x23627a6c9611a45 0x8fc36b47218e42 0x329464d8f108daf 0x140c15c4ca5847e) (w 0x35c1fa82328573 0x365c5378b069e23 0x4f609e81d71e22 0x28ea583c3b11d91)))) (q (q (q (w 0xce456c4c439886 0x38f619c8e3c9e9f 0x3fc07c82eb0189 0xbae6fc8a3a81f3) (w 0x357a067c791019d 0x2ebc72e46cd8d9a 0x39760b281a89bf3 0x205c3d48c6f1add)) (q (w 0x175c2c88c9898df 0x1e9c78781a49933 0x207c76a4f53902a 0x2d265a486209dab) (w 0x38d27aacf4d1029 0x38d62f283e7147e 0x3d5e6e6892f1cad 0x21da568c3d715a1))) (q (q (w 0x21de2dd8cc51732 0x2cba3d0c7a114ed 0x16f475a4b2f867a 0x24ec4b081049733) (w 0x2cc61428b30820b 0x31223bbc3cf0eed 0x2c0c2a24eb5884a 0x18240294f5b8b66)) (q (w 0x18264ab854280a7 0x12fa73bce7711dd 0x2d2c47744bf8b66 0x3d76308862c9697) (w 0x15725b6cb6d0929 0x111c6b941918322 0x10ac72d849c9ae7 0x8ec6b880ad0a92))))) (q (q (q (q (w 0x1b3e36788ee9edb 0x27aa0a9c15311dd 0x163c78349eb8a42 0x3dde2ee8f169ee7) (w 0x8d20a2c14511dd 0x10ba11bc2370402 0x32744fc442f847e 0x8cc17480f693f3)) (q (w 0x21e437c87388467 0x6943d487b11292 0x52c2a546f99296 0x48c16c454b8ada) (w 0xefe1df88ee9ef7 0x23ba133c26711dd 0xd94477436186c2 0xd8e1b188ee86cb))) (q (q (w 0x23ba0a6c14d11dd 0xda4477436786ce 0x55e1a9815686d3 0x23ba0a7c14f11dd) (w 0x50447741398272 0x5260a488ee8283 0x23ba1adc35b11dd 0xd74477415582aa)) (q (w 0xe0e1c188ee86bb 0x23ba136c26d11dd 0xdfc477496392c6 0xee61dc88ee86ff) (w 0x23ba1ddc3bb11dd 0x9cc477426f84de 0x9d613a88ee84e7 0xe121c3c353070d)))) (q (q (q (w 0xd4c13b438586a6 0x9ee1a9827a84ef 0x23ba1acc35911dd 0xf0c477435f86be) (w 0xf061e088ee8787 0x23ba4bbc97711dd 0x2c5c4774a6f94de 0x2d165a288ee962f)) (q (w 0x23ba573cae711dd 0x72c4774a7b94f6 0x289e51388ee8397 0x23ba5cacb9511dd) (w 0x2fdc4774b6996d2 0x2ef65de88ee97ef 0x23ba606cc0d11dd 0x319c477496b92d6))) (q (q (w 0x130e26188ee98cf 0x23ba676cced11dd 0x35844774dd19ba2 0x369e6d388ee9ac3) (w 0x23ba6e1cdc311dd 0x35e44774d939b26 0x36666cc88ee9af3 0x23ba23ac47511dd)) (q (w 0x3834477486390c6 0x38b671688ee9c1b 0x23ba64dcc9b11dd 0x229447749d593aa) (w 0x39d673a88ee914b 0x23ba735ce6b11dd 0x23444774eef9dde 0x3c9e79388ee91a3))))))))) (q (q (q (q (q (q (q (q (w 0x23ba7a5c3531e95 0x399c4774d979b2e 0x3c6678c88ee9ccf 0x23ba0acc15911dd) (w 0x2afc4774ddd9bba 0x27664ec88ee957f 0x23ba582cb0511dd 0x29244774dd79bae)) (q (w 0xc4618888ee9493 0x8a7c0cfb511dd 0x494477402386a6 0x3e0e1a98fdc824b) (w 0x23ba1c9c3530725 0x2c24477445788ae 0x36be6d788ee9613 0x21f26cfcd9f11dd))) (q (q (w 0xd4c4ed487d86a6 0x36fe6df88ee93b7 0x23ba106c3530419 0x32b44774ac99592) (w 0x316662c88ee995b 0x23ba4ddc9bb11dd 0x32cc47745ad8b5a 0x2a9655288ee9967)) (q (w 0x23ba622cc4511dd 0xd4c7114ba5974a 0x15602a88ee86a7 0x23ba711cecf11dd) (w 0x3b844774bf197e2 0x183630688ee9d9f 0x23ba651cca311dd 0x3cfc477453f8a7e)))) (q (q (q (w 0x269e4d388ee9dc3 0x23ba732ce6511dd 0x4f44774ca5994a 0x23be2928100827b) (w 0x11a568c17515a1 0x29fc5a640478d8e 0xa2419789a294ff 0x1c42088a7e9347)) (q (w 0xf8463e89b9024e 0x19c449f896116f2 0x140c6af85d90bc6 0x3a3c6d04a7f8d8e) (w 0x22642018a530df6 0x178c53f881510da 0x268c3c68d5f066a 0x140c1ec86c70ce2))) (q (q (w 0x381c3948e708f1b 0x365400649a3923e 0x15ac6814a7f8106 0x36565b188e8969b) (w 0x268e4d18b4d1789 0x2bce5378af31b2d 0xd9a226c5650899 0x157c30443b98772)) (q (w 0x121c22885ac8c13 0x16b25a6cc590d0a 0x31642438491009e 0x194434f88ae9b43) (w 0x54c1ae858b11aa 0x23a41bd8547198a 0x2ca46d48da10d26 0x1c7448384230ad6))))) (q (q (q (q (w 0x39f41ba4f3f8e3e 0x68a73ec16d050a 0x1dd408a88dd02ce 0x248440c89a307e6) (w 0x3cfc1e68c5f080e 0x246c4868e7d11ee 0xcec4668669169a 0x36a46d0869311d2)) (q (w 0x241c211856b1652 0x151a1f9c71f0e3a 0x268e62c800d02aa 0x240a5a6c56d1ba5) (w 0x31c2034be397c6 0xd0c7fa40c781da 0x123c4b18a270e7a 0x3a24b1c8e90d2a))) (q (q (w 0x2ff26d0c619147e 0x86402387ab039e 0x22ec3e3887f113a 0x329c36388bf1172) (w 0x123c334868d1236 0x23a44b1891d1b42 0x24542c589030826 0x1c8c264816507ce)) (q (w 0x185c2e88c3f09ba 0x17542b088dd1b1e 0x235430d874b0b06 0x24344818b47122a) (w 0x11c68c8b9c808f 0x11e48689030ac2 0x24840748aed10d9 0x1a3c48d8729123a)))) (q (q (q (w 0x29fc20988c70e5a 0x113c244848716a6 0x1c7c0a08dc3001a 0x158469c84b5123e) (w 0x162c2ea890d1206 0x30cc5d940e98a82 0x1374244816500be 0x127461f892111ba)) (q (w 0x15040748607173a 0x24344818561022a 0x346430340e98b06 0x158407480471242) (w 0x1272023c90d1206 0x2bd2303c583096a 0x189c436893b0e4e 0xfac490891d0a06))) (q (q (w 0x352a30bc9130b16 0x154435c849d1f06 0x27b46c481110c66 0x1dd479a46338ebe) (w 0x258e40a88191276 0x258c2018bd11dad 0x16442ef87eb107e 0x2e7c1be4af58b3a)) (q (w 0x3b5c3f1898714c6 0x2f445388b5f07a6 0x2bd45d48e330806 0x39345ea4af58bbe) (w 0x38cc4b088790f3e 0x29c45e887a70f62 0xdf608b837c9753 0x2b2c2858c2d0ae5)))))) (q (q (q (q (q (w 0x2454004839d08be 0xaa448e8d8517f6 0x3e525eac54d1ce2 0x1a7c18586fd0ce6) (w 0xe8447b87470fd2 0x13dc6388407073a 0x2f5419c8b6316b2 0x1894726858b0b22)) (q (w 0x30ec48f8bd10c42 0x279c44e88791242 0x1e9c3d687b11752 0xc2e1be89631d32) (w 0xe843f183d50e09 0x2f4419c8b63080e 0x220c2658a0692c7 0x162c2c88bd5107e))) (q (q (w 0x18843128e4d123e 0x132e18589631876 0x256a4b1ceab0e09 0x12724adc961031e) (w 0x336c4ed89671606 0xd82503c9950aca 0x1c3407d8e4905e2 0x224c62580510712)) (q (w 0x15942278e410aba 0x2bbc24e42f18a4e 0x2bbe227856512ce 0x387431a82f10499) (w 0x336c4ca87310a4e 0xf1a178c5650a86 0xe5c69487470eca 0x9320f2c1e505a2)))) (q (q (q (w 0x1bbc1678317105a 0x12746d48cfd1e5a 0x14417881e50b12 0x34577855b0096) (w 0x1ca466d854302ae 0x2e4432a8d430aca 0x17d450341e5932a 0x36fc0868967093a)) (q (w 0xb464ca85650016 0x35042b28cdb0019 0x2bba0f2c2d103ca 0x39cc09d800d031a) (w 0x1e845d942d1932a 0x247449088dd118e 0x23342ad8d8111ee 0x1ca46a0899515de))) (q (q (w 0x159439882d103ca 0x1624643849c85e3 0x18d424782010e0e 0x14417885271c3a) (w 0x113c577855b0096 0xb440f289950aca 0x4fc2b28cf1001a 0x15942a282d103ca)) (q (w 0x4345a38bc483cb 0x12744b385bb123e 0x8060f285b90b5e 0x27a168c71b123d) (w 0x39040128a7f1cf2 0x340c5bf84890d26 0x247c38d89150846 0x1224720829c813f))))) (q (q (q (q (w 0x17ec04f429d8a82 0x159424e8da9187e 0x7942dc85af0b76 0xe24656409f8402) (w 0x1fda178c9170e46 0x245446e88e907ce 0x224c46682f111ee 0x664003804b053a)) (q (w 0x1ca4293820103ca 0x17ec4b3809f1ad6 0x2e443988565088e 0xa744b4800c8333) (w 0x6646a0829d888e 0x149c10081e50aca 0xa720ccc5fb013e 0x6643628c8700a2))) (q (q (w 0x259c293820103ca 0x27c22385650bf6 0x144229829c80a3 0x8040f285650bf6) (w 0x794751809f0a4e 0x16c42df8c3e80a3 0x168c2be85f0813f 0x79611e85c08333)) (q (w 0x8060ba85e111f9 0x33446868d2d1c6d 0x92c64d429d80a2 0x2c3c7cb863c85e3) (w 0x107c3588f00878f 0xf0c0a98b3e88a7 0x15f61d48d1c8ab7 0x16c6349826f0ca5)))) (q (q (q (w 0x17063478be90921 0xd822f8ca791cd9 0x2f4432046ef84a6 0xd8a320c40314e2) (w 0x39d2383c3c3028a 0x16ec4bb47a1885a 0x51c55b47f78ada 0x224e25a85d0905b)) (q (w 0x26c247ec32b1e89 0x311c38049698b22 0x231c19d86c70bbe 0x23a4489891d1236) (w 0x5d41b74995921a 0x2e3c24e49b1850a 0x108c59485b91b52 0x35f40068087156a))) (q (q (w 0x2e3a503c56f1702 0x1a1469e4a7f8a26 0x1dbc2c18892956f 0x113c6b9855d0912) (w 0x160e043856f031a 0x272c64484b51445 0x224e2118ab50d26 0x11e426d876f1445)) (q (w 0x11e655a84b50846 0x28f24e5c76f0885 0x28f639582a305a6 0x227447e83a9014d) (w 0x188c43c88730f82 0x28f402e40a78bc2 0x248405388dd1ec6 0x137427088c7132a))))))) (q (q (q (q (q (q (w 0x272c24d84c90a26 0x247448d88d511d2 0x11e424686691226 0x340c08a8b1709e2) (w 0x24340438ab70b16 0x35f40068a070b06 0x20b455a856f1702 0x272a02ec8930846)) (q (w 0x21c02e84890896 0x108c58b8d7d001a 0x17655a856f1702 0x110a043ceeb0921) (w 0x2c5c24e80a78b66 0x21c2888ab5096a 0x35f42b78b810d1e 0x398a02ec05d0846))) (q (q (w 0x29c043c5d10d5e 0x121c25a85270a22 0x21a053c68f0846 0x1a3c2118d3910d6) (w 0x9468140879ad6 0xaee15d827688f3 0x21e02880870885 0x312417382bb0e25)) (q (w 0x8c5f4803109ca 0x21ac68186af0ede 0x29c34784230886 0x21c486805d119a) (w 0x21c77e8442810f 0xd4c68140878846 0x108c2a1805d010e 0x12742888d8a810f)))) (q (q (q (w 0x340c09f800c814f 0x330c2e385b5014e 0xaee211868f010e 0x16d415d84790b81) (w 0x21e21180871986 0x108c0438c590019 0x29c28e8d508577 0x21c7c084230576)) (q (w 0x177c61e40a78d1e 0xb9e5438dcc8577 0x233223cc7b11b99 0x244c46388e905ce) (w 0x13c42958a0504de 0x150c08a858b1aa2 0x29c594800d1a06 0x108c0438c591f02))) (q (q (w 0x1522043c68f00ba 0x8146f040a782a6 0x340448ff685cf 0x1acc13986528923) (w 0x13866e488dc896b 0x3201fc59f007d 0x364c45284e58282 0x1bc08282b68a3b)) (q (w 0x3b5c70f83fd0ef2 0x24ec3ee85df16ea 0x21e43d8898710da 0x21bc4a48739075e) (w 0x416129890d166a 0x4141fecfa30c41 0x14e422f89710b16 0x1584486856b1226))))) (q (q (q (q (w 0x15841fe890c8b07 0x414043856b1226 0x1a7c29c845f12e2 0x1cbc48d85610c96) (w 0x1a3c331826f11d2 0x21c2b589130846 0x23540a98de0820b 0x244c08283fd8b3e)) (q (w 0x192c34f85830ad6 0x9bc474872f1236 0x108c34780870cc6 0xfe01f8cea820b) (w 0x2a344908e4311ba 0xff22c1c971079a 0x15ac48983fd8b16 0x112c15245b5810e))) (q (q (w 0x384385832509de 0x2f2c24e83110e4e 0x11ec2c1864b08a6 0xfc46e8d970dca) (w 0x1a3c25a866304de 0x23dc6f589210846 0x25c42b0890d020a 0x15ac489853908be)) (q (w 0x38443bc403f810e 0x296c54c80130262 0x22b440f87b11276 0x192c34f87391166) (w 0xfc46a89630762 0x5b46f589210b6a 0x198c13788e912e2 0x108c347810511ee)))) (q (q (q (w 0x15ac4898561121a 0xfe22f8539010e 0x4c613e82851ef9 0x299c3d8887914c1) (w 0x23a401f852b118e 0x23dc0b6866304de 0x244c2b0890d020a 0x14e422f89710ad6)) (q (w 0x54c46a403f810e 0x244c1fe803e820b 0x289a01fc0870ad6 0x247a043c73d1f86) (w 0x1a3c211803f1312 0xfc61b8442807f 0x150c2e48442807f 0x172451142a58846))) (q (q (w 0x2d4c72583118b8e 0x9c17982770552 0xa942428a050c96 0xc42013c03f0846) (w 0x3784242803f0846 0x54c681802702a6 0xcac4174027804e 0x2d8c54a8618854b)) (q (w 0x6ac3d7881d0752 0x9c46a805f0246 0xfc48e805d119a 0xe740b68aa68623) (w 0xcf45a98ee111ee 0x22404a826f0a3a 0xfc48e88e90c32 0xff602f805d119a)))))) (q (q (q (q (q (w 0x373407781f31cad 0x20743ba8797131a 0x142419c88191036 0x7c44b98e5688a7) (w 0x3ba242c50903ea 0x3d5c3d681f70f2e 0x114c54a84850356 0x3b2a0fbc3390a12)) (q (w 0x5ac4c6845394ca 0xadc54881210fb6 0x1cbc48d86730cbe 0x26ec770838904a6) (w 0xce415488cd0a72 0x261c22944858206 0x1dd44c68b5f0356 0xe745b18819103a))) (q (q (w 0x20c0068103090a 0xff40fb88c7011e 0x9c46a805f0a72 0xfc48e805d119a) (w 0x111c4e5408f8622 0x158422f80e90aba 0x31640868b9b121a 0x350c02e88cd0846)) (q (w 0x23c4868b470ac2 0x390402388f6821b 0x94086800d0e62 0x24345a38d430ac2) (w 0x174466845f011e 0xfcc48f4027804e 0x17402f891d0b76 0x9c4898051007e)))) (q (q (q (w 0x12c02688c7198a 0x244c012800d0106 0x244c2b58d03004e 0x2b8c2214025804e) (w 0x15ac211802518b2 0x1392012c0271226 0x268a013cb471b86 0x36a42448ea30896)) (q (w 0x15ac01284231652 0x3362025ccc5008f 0x175c047c81d10f2 0xf8c46a87af0f62) (w 0x378408a8153034a 0xfc48e816d1ea2 0x12c4898d43121a 0x247a086c05d119a))) (q (q (w 0x23a43a288d51e76 0x9bc1af81530d3e 0x193c6f0864b0ed2 0x11f408688f70e56) (w 0x108c228891b0a86 0x12c489803f123a 0x2c8a086c475086a 0x21d437c8c310d4a)) (q (w 0x247c2cf83b11e76 0x191432f874700de 0xce4334891304a6 0x31ea0fbc361123a) (w 0x3a645a1831194ca 0x20740b08775131a 0xe745b1894b1032 0x1a4c474833903ee))))) (q (q (q (q (w 0x350c486803f123a 0x174466804b1226 0x37840a988d5022a 0xfce1af864e83ef) (w 0x69415883a11441 0x1ec43ee8bd116c6 0x1c0c03788a3103e 0x1d1c129869f0cbe)) (q (w 0x21d448f83f30a7e 0x244c48e83390ce6 0xfce0a988d5022a 0x16c422b84b71449) (w 0x6c21fec03f0846 0x246c39788f700b2 0xff4474833907e6 0x37840fb848b09e2))) (q (q (w 0x233401f891d0846 0x12c489802500ba 0x150c0868d43121a 0x3e8c618410d8846) (w 0x3dba0fbc363073a 0x2634712862709fe 0x205440e85d7127e 0xa1419c8b631862)) (q (w 0x94c6f18b3087e7 0x1bc1f9839d06d2 0x19cc4eb8285186a 0x246a1f9c16d0672) (w 0x23dc1f980590362 0xce4086858b03ee 0x12c489803f123a 0x3bda02cc05d119a)))) (q (q (q (w 0x206435281610eea 0x2b6479d8c311296 0x29fc3b7891f0762 0x3d5c46a800d118e) (w 0x54c0aa81410a7a 0x942118059022a 0x4342c5804b1226 0x247419c805d119a)) (q (w 0x317446e4059807e 0xa142ae899902b6 0x1cc448d88f701d2 0x1584013844f156e) (w 0xce402c890d168e 0x174466842308be 0x24740258913004a 0x2892025c10d007e))) (q (q (w 0x1a4c2d884570982 0x108c086804b11d2 0x32025c025007e 0x3b840aa853d15a6) (w 0x16639f876f06ce 0x2352074c26f1a6d 0x35541b38153115e 0x24742118059123e)) (q (w 0x23a42c58025007e 0x166260869f01d2 0x1bfc18687d10521 0x19cc5cf88d7055e) (w 0x1f743cc889d01da 0xcec4a88f570f62 0x231c43c887300ea 0x122c27885130c4e)))))))) (q (q (q (q (q (q (q (w 0x1212076c0390896 0x23a428988c700ea 0x244c02e88cd01d2 0x43601f891d008e) (w 0x29cc033806f0ae9 0x231c07d8327090a 0x3c1c48d867312a6 0x122c21a844909ce)) (q (w 0x3b42d68103021a 0x172448688d505f2 0xd643608b470ede 0x94c13a827306ba) (w 0xfc48e842300b2 0x12c012805d119a 0x23a402389130b16 0x166260869f01d2))) (q (q (w 0x10d44eb885311ed 0x192a033c91d0ce6 0x3202cc42300b2 0x382c47b40ed94fe) (w 0x188443c88090e56 0x19c27740fb8b16 0x365c37680e10eb6 0x17542f088dd1c86)) (q (w 0x3ab4490891301f6 0x19e48e858b1226 0x375207dc4831a05 0x45c5a1406780ce) (w 0x39a424a87751d32 0x30c427b88190bae 0xec443a8ad90d4a 0x35c446a83391e76)))) (q (q (q (w 0x162c48f80fb00ce 0x9cc48d80e911d2 0x11c489805d119a 0x2d1c486803f123a) (w 0x164342804b06ba 0x3ee7d1891280cf 0xeb43ee82810fc5 0xc2c61888790742)) (q (w 0xe2419c80fb0c42 0x243403385c911aa 0x2474129835d168e 0x12c02e88cd007e) (w 0x23a402389130b16 0x1a1448d866901d2 0x14f4076406780b2 0x1dbc1b38ee102aa))) (q (q (w 0x4141b340ed8e7e 0x3b448f8d551e76 0x1a7c2608ca1118e 0x108c328858b123a) (w 0x19a407488e9004a 0x11c489806700b2 0x1ec40474047807e 0x5b461140598f5e)) (q (w 0xb32033c8cd11ee 0x208c3658e9d0bd2 0xe843a3869f0dfa 0x2f445b18a65123e) (w 0x207443c8ad9080e 0x1ebc3d8893b113a 0xce433987a70f5a 0xe8474d408f923a))))) (q (q (q (q (w 0x1f6c5e88b6304ca 0x3a619c8673103a 0x1f34074898d0621 0x2d0c0b08e990ef2) (w 0x23a40478b5f034a 0x246c033836b1b8e 0x235400686df0072 0x5540a0835d06b6)) (q (w 0x12c31f811502a6 0x350c486805d119a 0x378401f891d008e 0x3314489404b808e) (w 0x11e023804b00cf 0x110a025c6b90885 0x244c033808f8b76 0x110c0234067808e))) (q (q (w 0x2d0c4c38cf481d3 0x280c173874481db 0x3ccc7a080dd07e2 0x186c012803f0ed2) (w 0x1cac07485c900ce 0x5b40b388f711ba 0x153402e88cd02b6 0x21e46ed8d0e81f7)) (q (w 0x4c1f187b1086a 0x11c093802501f6 0x34033805d119a 0x3c07485c91c96) (w 0x1bc12c865e81f7 0x49c07d88e90ce6 0x8c48d803f123a 0x17446680e9008e)))) (q (q (q (w 0x21e43f48b5881f7 0x1ec41d983a50656 0x9645af86d917de 0x49c474867300de) (w 0x13c46884105919a 0x1ec449d88790c4a 0x43603380250f4e 0x1edc0ea83910805)) (q (w 0x7e40ff8b590afe 0x27343d2898d102e 0x441d483570ff6 0x43466f81ab002a) (w 0x235408281270006 0x3a4011891b01f6 0x24740238067119a 0x2532001c05d007e))) (q (q (w 0x6c1ab401180b2 0x1663dd89cd03f2 0x49c07dc0110e09 0x2334023803f123a) (w 0x24842eb85dd00ba 0x41603380030bbe 0xc9c28980eb118d 0x1a4c1638491095e)) (q (w 0x23a477f849d0c4e 0xa143c9849f09fe 0xdd478a8ccd04fa 0xe1c0b6894507aa) (w 0x3c012842311ee 0x1774011891b0002 0x26742e48e4b0bae 0x24fc2f088dd0baa)))))) (q (q (q (q (q (w 0x21e43d687970f4e 0x1ea44e682d90f62 0x41446a87af103a 0x247403380e90006) (w 0x1744668127007e 0x1cac47b894d008e 0x19c00185df1242 0x11c02e88cd024e)) (q (w 0x111c4ed8d3e8007 0x350c2b0876f0b92 0x3c001890d168e 0x11c012805d0846) (w 0x2d940d1400381d2 0x1d419d815b0e02 0x23a4463855d0d8e 0x13c428984dd1236))) (q (q (w 0x122433486850d26 0x1ca42238921091a 0x350c2b081150ede 0xfc48e8423168e) (w 0x3a4012805d119a 0x177c07d892080eb 0x3ee091843514ae 0x1b140ff82a50df9)) (q (w 0x23743c78b370156 0x35dc24a87eb0d5a 0x227443c8f0514ca 0x1eb43d887bb139a) (w 0x3d5c0d288c70f52 0x343c24588e90cd2 0x1ccc01284230c7e 0x326407d81230006)))) (q (q (q (w 0x162c3b785c911aa 0x2434011891b1ea2 0x11c03380e900ea 0xfc48e805d119a) (w 0x2ac27885168157 0x162c2e488d50246 0x2334074804700ce 0x1ed40e940ab80ba)) (q (w 0xf3c63c8f150216 0x3d444a28011108a 0x1e9c49d8f43127e 0x27343d7881d05b2) (w 0x118c008c1a50f52 0x3a4011891b02b6 0x19c0018075121a 0x247402e88cd008e))) (q (q (w 0x1e9c49d8db5007e 0x1d44868067034a 0x30bc0ad805d119a 0x69207dc15b0156) (w 0x17446687a7185e 0x1c12082c0e90b92 0x2434082810b82da 0x41602e88cd00ea)) (q (w 0x23dc1678b1f118d 0x177c42b8f3314be 0x186c08289210ed2 0x246c01f891d00ce) (w 0x11c03a890d0046 0x21b407d805d119a 0x3e9207dc0e90b92 0x172407d88dd185e))))) (q (q (q (q (w 0x1e9c03a890d01d2 0x2c6a07dc05d119a 0x6ac5b18a9502d6 0x235409183a9034a) (w 0xc023845f01f6 0x1d4486805d119a 0x1e9c40a803f123a 0x3ec42d8b3481f7)) (q (w 0x4160338075121a 0x23da008cc2f0021 0xc0558011020a 0x246c01f891d00ce) (w 0x1d448680e90046 0x4602e88cd008e 0x233403a890d0216 0xb7c40e40ab80ba))) (q (q (w 0x41636382cb1c8a 0x1de405589210bbe 0x440b58161197e 0x19c00180fb12c2) (w 0x8c48d803f123a 0x3a40238075121a 0x1252008c05d119a 0x23745e5849f124e)) (q (w 0xc70f877d02ce 0x11c011891b1ace 0x243402e88cd01d2 0x442ea806700ea) (w 0x243400885d50aa6 0x42c7a140ab80ea 0x247408289210156 0x1de43be8961007e)))) (q (q (q (w 0x24ec6b380031c3e 0x3a402380231236 0x1d448680110baa 0x2ae02e88cd00ce) (w 0x3e941e8811914c5 0xe9c7f68bcb11ba 0x132c5b1840711aa 0x297c46389870672)) (q (w 0x15ec24e40fb8baa 0x14e40f68fed02e6 0x32fc5ac41058e66 0x41446a8123034a) (w 0x3ec4748d0f09c6 0x3a40238003004a 0x393431087a7102a 0x13dc2788a5f118e))) (q (q (w 0x2334055886d0c4a 0x175403a890d00ba 0x19c01f891d0022 0x4140ab8de08007) (w 0x824271800b000e 0x2f5a005c58b00ba 0x2c8419388230ed2 0x3b45ac88d51c96)) (q (w 0x14dc0058d0f11d2 0x13c427b80031242 0x297c312858b118e 0x21b444c86211c9a) (w 0x442ea80ab0f4e 0x1d448680231236 0x11c033861b01d2 0x17448e88cd004a))))))) (q (q (q (q (w 0x90c31a4003807e 0x463b08cfe8017 0x3b42012c27306cd 0x2b45fc406798fa) (w 0x171c63040759b32 0x3a62818d5e8157 0x253a076c1531ba5 0x5d42be40fb9122)) (q (w 0xf7c448410587ae 0x30246f9410b958e 0x53c109410d87be 0x13d437d414f815a) (w 0x68e3b18cee82af 0xd9a0e9cd171df5 0x16fc4e841f7822a 0x96630183da8413))) (q (q (w 0x9964818cbb1219 0x39c2140c5f50939 0x1a469a4291945e 0x6a42018a3b178e) (w 0x1ebc40a88bf129a 0x5b4403893f1012 0x39da152c37307b2 0x4c08f42af8706)) (q (w 0x22741bb8f090d42 0x258426c89750eea 0x206c06585a9127e 0xf640b688151032) (w 0x156c15288d4823f 0x3dfc46e88c70486 0x24740b683d91586 0xabc48688cd1242)))) (q (q (q (w 0xa443b1875f1ce2 0xf6408f84028523 0x233448a8921123a 0x23745828920823f) (w 0x248c1ec8e710b76 0x211446e42a58806 0xabe2dd893f160a 0xe7415785811241)) (q (w 0x2054483891d02da 0x7448e839d054a 0x20544348572854b 0x231c1218f68855f) (w 0xabc4918a9511ba 0x1bdc15485bb023e 0xe7446682a51ce2 0x39c208fc90d0522))) (q (q (w 0xffc40a42918fee 0x47e148811e854b 0x16ec63188ab0939 0xabe12081b68523) (w 0x2c440b685a111a9 0xabc24e88cd0a42 0x2b0c48d88dd143a 0x204c14889210726)) (w 0x16ec22f861b0ec6 0x523 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15369674953),(2,25389360799403214108672004),(4,9335079439123485098071),(5,68010268698602297355395217),(8,1148550411231813822),(9,153933305790469),(12,84634842762101855451463685),(14,16979255381),(17,9335092916379678318617),(18,1031427680371900468),(19,8449577176790337634356),(20,7674732831760427630725),(21,66800826099900788803485832),(25,8560320691077555454101),(29,28412966742127634680979463),(31,132506520821961),(32,7859218300090709098629),(35,125908377215028),(37,130307497500725),(40,123709488275657),(41,990912328974688415),(42,1031441425005322292),(43,7969822193993922060423),(44,126032730542820661523546117),(46,125908377215129),(51,421959773000579567318779125059917411565572),(54,8052928732751245404908847303827526),(58,5172611198597926350718359449935924),(62,21762140573662811898560516),(67,5132046388157991812474359244103732),(71,123709890928693),(73,4169459615997910106153),(79,9335065932723656401095),(83,990909029164490804),(85,64382863906313925882445969),(88,71334740884036637108084869),(92,53175408071654344298181965372488622102),(93,71334740861516989435453573),(94,84122438606985),(95,1139543212245655765),(99,53174637196502568512741222653192445960),(100,5801001898111737049873366395265028),(101,1445703312832929799),(103,14462598659850004193286),(105,71938096854073946101915783),(111,39881383628527908515178591336019402887),(113,572013783833567279),(114,122607224676495),(116,38387564232374426289119294),(118,1013428677709635636),(120,1720501510016475198),(124,515044717463179285298995593348),(125,572019281995743292),(130,391843407708020765),(131,3468235600881009205267),(133,69824827326495),(134,69825297088543),(135,68010047175517984443801735),(136,1148557008301678808),(141,1824004580007124998),(143,626466576952119149365102567476),(146,1153060607593136180),(148,59485184133954048180597475060742471724),(151,1867829),(152,8781695123054638997543),(153,25388475337673277540737030),(154,1261054627659587589),(156,84122639949876),(158,631416521322206814367086944308),(160,117107988783156),(161,8117414155484079988869),(162,86321931657268),(164,84122639835188),(166,117108257234996),(167,66497856775238581174181940),(169,117108525670452),(170,117107988668468),(171,111225344864161882050256969),(172,6789185535630768283700),(183,128452537753131901748846600),(185,37480131907821365579317276),(188,572010485298888759),(190,25993897505195122300600324),(194,6789117975588439728263),(199,100615985488004),(200,8191327264457341788307),(202,8191327264457945768071),(203,67103315912816914783772817),(204,309514027546316075879368998941),(206,963870386419851397),(209,76473450434700800018800841),(211,10330505474288394600455),(215,959350843404001413),(216,1892478),(219,9335137992516583030937),(220,9408978976264969322520),(221,1040384846075453465),(229,9298019301843981729844),(230,109960826658825),(232,111225344864155832655675433),(233,314466089565865014876189204505),(238,31435023117832309941911560),(242,77380144799411770892738717),(243,3800466180030908203081),(245,224857711657009),(251,103365099290645),(256,255046177048793809618980880415),(257,1144045709810942134),(260,9445872508951267483836),(261,56826413324834500674486412),(262,623988277066311086771828523061),(270,9445872500154771898583),(276,79167588868105),(277,5111761501465224958596606862622853),(279,59243416400319521383055493),(281,4503162921708420250694875018789000),(283,67102393467518591308046478),(299,3209981193195327004680),(300,77379554481075164693127313),(301,89464237222577360865640473),(304,10773348923201055662093),(306,12618536826695666352150),(307,95119098552372),(310,92919806599220),(311,125905424130100),(313,125905692565556),(314,125905155432500),(315,774711505958502453),(317,1026915284114505781),(320,1013432526134952140),(326,886453928013460628651850924038),(328,5132046384832855476628443841880117),(334,9335137992516717682876),(338,176477455179807),(339,1035927981732978822),(343,9335137992516583022745),(345,17047543871),(348,4169401057655868809247),(349,38386973832971925674164232),(357,1819630179841876021),(358,38083487868852574695555102),(360,2064485),(364,1441321209106374676),(368,3800421132487614603289),(370,126034501461787381667758092),(372,12819341489),(373,38387564232380474274013232),(375,69219120623130597913763988),(376,68010047175509187411091508),(379,8744747577974843482260),(380,130302598029444),(385,13503521126143398363185),(386,1052357243690982083009507156015),(389,119989466688488441722937369),(391,1013427027905683604),(393,61964864567030738534408327),(397,67102172214685994126139542),(398,596759340149382546285063635079),(399,8191345248066774179987),(401,72240992360238507778736264),(415,435607954910499000600521189122061157679108),(424,508960090381336593),(425,702645114753835061),(426,2109610781212800291742022782590993),(428,103916265316404),(429,103916265185332),(430,101715899752500),(431,103914923008052),(432,103366442385460),(433,103366442254388),(434,101166076821556),(435,103365100077108),(436,846777896022474804),(439,279253416688271382),(444,86869942132791),(446,423386195674996755),(447,101717107744820),(450,101717040758837),(454,1396149423549374486),(457,9372085527150213128245),(458,37480832969673354212917292),(460,129359232068292832569778205),(461,855787295844065437),(465,68723436609558),(474,14020088508101261893661),(476,842263300809064500),(477,139100906020916),(478,139100905914525),(479,103915459944500),(480,139100905906228),(481,139100905775156),(483,633901773564549398249499918496),(484,6653432566578965862610439078215684),(496,1720444884026351671),(497,3468379737509561810964),(500,14093884489946221633567),(501,572010485164728342),(503,29319919473868719998050326),(507,105015575683230),(508,14093884491595690663998),(509,139650795937950),(511,227054990057503),(521,8412152194057900466201),(524,30226466255621554296102916),(528,115465919361877773749305422),(531,140195316703305),(535,65287861012938631364616325),(537,574473095154568256077478568134),(541,12617996332615961337863),(542,108202919607636518232317959),(544,3837386685925652897799),(545,2064437),(546,314470925970277394524391735344),(550,70126220946838673564442760),(556,1035942826683719814),(560,589329584920166268654061821960),(561,1032246),(566,77379554476576516424859807),(568,55313042229318597644517407),(569,1589821251701121029),(572,1950081180317679633),(573,1148538315798208669),(575,1139529467276009619),(585,12839492374438441811996),(586,224306412503116),(593,37480131907821365780660252),(598,1819630178901876765),(600,126034501605920164077404172),(604,76473450493253093336817872),(605,2292093043198753985496359578574870),(607,9445872508401713111253),(609,65289410679057909309022260),(610,70126146921143557438939268),(614,31435023117833409453522952),(615,1612345848116158543),(617,99136086636478846428848196),(619,31435871731111196889497625),(624,86869942132761),(628,1076479072627450006),(630,72241841050081336164081814),(645,33853243727977340482420752),(646,33853465129440271045066768),(651,3579082725447514112020),(653,572013781551865897),(665,8855446084306689687696),(666,1080987069898621072),(677,1013427027905290373),(680,140754468700333),(683,4685981954812741754935),(697,2089062),(704,69823015346198),(707,345764107516461582118255560279622394429576),(710,628940642055373859503874424974),(714,1139543211641372845),(720,31133049917337438513209366),(723,1736829),(726,8560320691623687143476),(731,1139540462795194525),(742,77379554481075717401731229),(743,1135030266232471708),(745,1585320401457192977),(749,1585320401323122719),(758,1153060607592996916),(760,571987391997591569),(761,1819630178901934133),(764,4685936913317500477462),(771,122610379268302),(772,69219305198682468769243342),(774,959367336950964276),(778,4685981958111746252841),(779,8855446083198989705238),(780,110510112833552),(783,12987079838376689000521),(788,1819630179841384489),(790,67103020796430335752716433),(793,42374274382318465582828876902501154869),(800,792320011858181396235859337245),(803,8597155632979574562964),(827,34155881083315909804212232),(828,125351909728297),(831,1153060607928541236),(845,1020096746554906489426570035206),(852,4169292956419257212948),(853,33853944789827131569438764),(854,37480722248671019093557292),(863,1080994217999040589),(870,38387564173825980926386238),(871,1013428127953821748),(875,7674561691126296838279),(877,8301967182756440096913),(884,67405252188283597323616392),(885,633898146196772227103906324637),(887,103366441467941),(888,345764107516461582118808967110381446242440),(889,33854018585804027250196524),(898,2089014),(899,1139511871331835956),(912,116558836572190),(929,1139536614101983396),(932,76472675441731484377055377),(934,1819630175479250973),(935,175930249420817),(939,38387453524891684802379814),(950,213856219611140),(951,139103053717710),(952,1769943792292634630),(953,279256163923689480),(954,3449113),(955,213859239911468),(956,222652312633348),(957,3318039),(958,224851335888900),(959,31435023117833409453539336),(960,1878051627853185044),(961,7464738912278545694705177598435345),(962,175938906587167),(963,34155733401264832295256072),(964,11843318661460032880688),(965,3800421132487614603286),(966,314470925933356871582451408921),(969,3318031),(970,67962582286406772106685809587392741382),(971,3481873),(972,3547409),(973,216057927548972),(974,119696643221686665119080477),(975,1585336894333083677),(976,1031445275242176564),(977,6287759921559154397826974975311876),(978,3514653),(981,111225344864159682825822285),(983,3514649),(984,3547417),(986,3318043),(989,3416349),(991,572010482547023901),(992,3547421),(993,7969961825925885845636),(994,3514655),(995,3547423),(997,3252517),(999,572025878662783007),(1001,3350823),(1003,4612122915424159653917),(1004,31434764813871285134458897),(1006,3547433),(1007,213861052039244),(1008,216060075294796),(1009,217707194990636),(1010,89464680084040120937947153),(1011,222105241501740),(1012,224854020571180),(1013,222657145061452),(1014,210023767269407),(1015,33852062992223840661471248),(1016,70125667467947569279205511),(1017,18610672678221916912980718385530798089),(1020,3449141),(1022,3547445),(1023,54500457445393728555608038809773588484),(1024,279245718563242001),(1025,231451358846998),(1026,31435650401709160040374280),(1028,3547447),(1029,3252549),(1031,37478951172067865758367772),(1032,11843278096073809510408),(1033,77380587593325485431103688),(1039,3547457),(1040,3252551),(1041,111225861386506744732450857),(1042,3318085),(1043,3318109),(1044,4169450589554852831249),(1045,2292184663154700393794777030926374),(1049,3023177),(1050,3481929),(1051,3514697),(1053,26296165957179614920155153),(1054,34155991655681863155089425),(1055,217709342736460),(1056,8892362091551219982469),(1057,100615582834820),(1058,170430141227039),(1059,197370860462102),(1060,572008833883758614),(1061,959367336615452819),(1062,1819630179841876028),(1063,2793793),(1064,29319587378408007435190284),(1066,222105442828317),(1067,4685936918815998140441),(1071,1026935627428962436),(1073,9335137994716411568180),(1074,140202833862860),(1076,15237474523479364001817),(1077,1139531116745236676),(1082,563003285104361501),(1083,77380587588825184338616521),(1085,66498779238544706425299091),(1086,1139537709519003701),(1087,3449191),(1088,3481959),(1091,15237582615368918556697),(1093,37783101155903134801010710),(1094,3468379728164115685401),(1102,3481969),(1103,1824010081726464031),(1104,8302039252997680701599),(1107,1139534415280119956),(1108,77380144799411771899838671),(1112,77380587588826833874518229),(1114,14130714927699797540944),(1115,77078356133923176916386005),(1120,725163654659670032),(1121,68010047175517984041107601),(1122,1139529467276009493),(1125,125354527137816),(1128,77078356138423477672861748),(1129,391846156621307929),(1136,12987651859855224610908),(1137,1589827299619561545),(1138,4685864846374794895368),(1139,9445881516149313994911),(1141,108202661339699891323461673),(1142,9445881516149314019487),(1143,72845344589573133771571336),(1144,124830076656737784900608025),(1149,977365238222061640),(1151,1148557009375428669),(1152,3320765255823988760617),(1154,3416405),(1156,138552828133500),(1159,314466089934835922396606816260),(1164,596749970605233053198351302801),(1169,175925887426591),(1170,1540287703718486089),(1172,34155954870293305093595158),(1173,1139540462391500853),(1174,34155733401264832295149588),(1175,2892057),(1176,29319919527911915526496276),(1177,76473450434700800018342033),(1178,3468379737509561810952),(1179,3579060201952221798408),(1180,12618009843414641926169),(1181,3383639),(1182,9335137992517186986129),(1183,3383607),(1184,2287643984011888607240),(1185,154485544902678),(1186,279253415144636436),(1187,4685855830930679390233),(1188,3416445),(1189,270242367599198228),(1190,1261055728110739476),(1191,1720444884228038718),(1194,5571380628855558709256),(1195,1031444175731146949),(1196,423386195406536724),(1197,15237834846637885743191),(1198,84121834545201),(1199,423386198627786759),(1200,3383679),(1202,12102005474083973177412),(1203,1013428127551529110),(1204,29319882571365127322697757),(1205,972894630990356532),(1206,12618144960200965808201),(1207,119307279958088),(1208,119302649348120),(1210,15237582624166085582921),(1211,990910679572750388),(1212,1153060609002799277),(1213,1153060609002873052),(1214,1148557009375502524),(1215,148989866000460),(1216,3579082729298824781846),(1217,70125556787483129102409863),(1218,4685981958111478136912),(1221,436900847076171846),(1222,3514721),(1223,2892097),(1224,176478126587984),(1225,72845455382635813050351751),(1227,101715093651496),(1229,210015244501047),(1230,9335052420825128099997),(1231,1139543212379906212),(1232,176475777458214),(1234,57429843203460139597349006),(1235,8301994212603360124980),(1236,67101249760377172994998414),(1237,163281637924902),(1238,10330505473189151449105),(1239,34155733401252737667211269),(1240,31133049867798943398961183),(1241,13614192579538177417289),(1242,84122639433780),(1243,4169401061504159547433),(1244,3320765255823988736044),(1245,959370087072161844),(1246,33249297426092078395867158),(1247,968384434159108228),(1248,855784545856987271),(1249,62870046294216368882516103),(1250,1139529467276009620),(1251,436900846270660656),(1252,4827783005190447967763901656973446),(1254,3416373),(1255,101716168220726),(1257,9445872508949925167261),(1258,1153060607123234868),(1260,1139527816062410804),(1262,572017632124321840),(1263,12101532537847171063878),(1264,1139543212245418148),(1265,8449622213886123122823),(1266,8301994186211859808392),(1267,3383655),(1268,77380661380305078804144288),(1269,9335137992517187469517),(1270,1148557008301629628),(1271,77380661308242536426627225),(1272,1445725306958438462),(1273,3210062261837581508633),(1274,64987179116064012466552977),(1275,170432825581606),(1276,3800452665382795722812),(1277,34088887443494),(1278,69823015346214),(1279,65289410679057909577621637),(1280,2629929),(1283,1031448024021803161),(1284,77078355976275195363303572),(1285,3449175),(1286,3137879),(1287,4685981958111276752969),(1288,572010484359102495),(1289,227055460081734),(1290,3449161),(1291,2892105),(1292,31435650392705809278091272),(1293,31435650401713008532832264),(1295,572008833883758630),(1299,139100905914420),(1300,3449129),(1301,227057674731575),(1302,31435539689723368883929156),(1304,391843406231576596),(1305,77379554463064067738771616),(1306,1540300898059345990),(1307,1139531116677685405),(1308,1013427027301343385),(1309,175930383720496),(1311,194072325898302),(1312,572010484359217183),(1313,69825498578975),(1314,628940642055360348704992313486),(1315,2810167),(1316,1139511871331786804),(1317,69825297047590),(1318,188570405363750),(1319,23689936956),(1320,436900847075967036),(1321,1585329197751697481),(1322,77078319244940828349309135),(1324,5132046386948807711423298992128176),(1325,1819630175009447965),(1326,257515709381291302889053274120),(1329,218254266122244),(1330,1585329197751574557),(1332,1585320400316342301),(1333,31435650392705809278074888),(1334,99135717629532080812924953),(1335,103915527053364),(1336,175930383654953),(1337,34156139369260889183748144),(1338,1139527817203261593),(1339,1441221707330674705),(1340,176480139534374),(1341,101166680801332),(1342,4219253766397522424581977686638737),(1344,103912372101158),(1345,47832782790687),(1346,9445746396066402181280),(1348,3579082725447514095624),(1349,515044718533180521813973803150),(1351,1819630179841343532),(1352,31433842382078812268707848),(1353,391851652166107144),(1354,175929444237329),(1355,132503634845841),(1356,1261038134985170951),(1357,279249566853939220),(1358,1396163716931960863),(1359,2515249074903823188994761794166790),(1360,122414069741441198682423302),(1361,1044961021926867077),(1362,1139536611417161780),(1363,270242367599198216),(1364,1261037035473543173),(1365,70125556787483128968192145),(1366,3579091736498750930966),(1367,72845455256526777952116878),(1368,8449599696438547423365),(1369,716158662482231443),(1372,8302025743298309906577),(1373,62870046267194771252543621),(1374,4868332964281059952614886513688712),(1375,9334881253798960111668),(1376,72845455238512379174199438),(1377,69824827285535),(1378,66196547783641049131622548),(1379,210015244443679),(1380,990909029164458036),(1381,175925887311889),(1382,11843278096073809510436),(1383,1720444883154165815),(1384,562997785868541983),(1386,1085493418036633764),(1387,127558718095469),(1388,175930249445405),(1389,163279154610184),(1390,34154847844943360432480276),(1391,89464347903039054343880729),(1392,8302007727800288780421),(1393,1139534415280120004),(1394,7822122132367738052740),(1395,1153060604707446836),(1396,99136086640974748803276808),(1397,62870636662092569238446216),(1398,1860056472676524126),(1400,38387564200851427920756767),(1401,5172559195142638352926123196817460),(1402,314466089861098488447522545689),(1403,1819630178901917751),(1404,1013427027301343380),(1405,38387490413869084560539692),(1406,1013430876867567812),(1407,1855545175393943625),(1408,38387564205347329960124464),(1411,11806479219254102401053),(1412,77078356079871730688172084),(1413,77380661380305079072579744),(1414,77379554463065167451390111),(1415,77380144799408473029337248),(1417,626464157218722868461999202452),(1418,1153060609002873020),(1419,972894630654976052),(1420,68010268680586249578455185),(1422,1139543212245459108),(1423,67102135271649454511538321),(1424,62871559003799304453374097),(1426,38387564200843729057480735),(1427,38387564200843729929641992),(1429,8301967165713808564359),(1430,4685864841978694729759),(1431,11806488226453222842385),(1432,10920981455022487576612),(1433,59485508672314747789346716269643661385),(1434,1499262),(1435,71939277553794800009076881),(1436,69825297104944),(1437,72846304040972138493051015),(1438,65289410679057909711839367),(1439,626470203840253964546456395924),(1440,572004985458786335),(1442,968391031027605556),(1444,4685968444013859799102),(1445,103366442131508),(1446,1013427024684064916),(1447,3579051193653321211912),(1448,1787959290313760772),(1449,905303798645293096),(1450,4685981958661636284457),(1451,1720444883154198590),(1452,15054128493344745832477),(1453,2064469),(1454,712789),(1456,2292169806060729590862042806558728),(1457,175929444237353),(1459,968376734893375635),(1460,968361341596360756),(1461,139103053660317),(1462,222854899623069639660422750229),(1463,693273625967052098187840380953),(1464,235851754471504),(1465,1736791),(1467,572010485097603134),(1468,1396149973036507155),(1469,108313439338637),(1470,1585336894333083733),(1472,972894630990520453),(1473,67102393472023290447011975),(1474,1867861),(1475,1867988),(1476,29058646076),(1477,13208337187766832390185),(1478,13208377720715449393231),(1480,1761382),(1481,118206023737455),(1482,1139529467276009524),(1483,1153060607123636412),(1484,1013428677709635731),(1485,1761334),(1486,122609976574111),(1487,1823973793681547270),(1488,233104988815454),(1489,13208440776058035019846),(1490,86321663098932),(1491,89464311009554755215458329),(1493,1761406),(1494,13577871053491706593360),(1495,1585329197751640141),(1496,1261048030589820950),(1498,67103352950436193197244548),(1499,227053312335894),(1500,14130629332913430413334),(1501,72846488539946319787450513),(1502,564567156693426008649184288820),(1503,990910129817329812),(1504,10470006845),(1505,118208171532420),(1506,1867901),(1507,210015244132399),(1508,153941627314184),(1509,140202699489439),(1510,1396146124343336982),(1511,13209454081026391023695),(1512,175924880678941),(1513,2515249074903823188992562502352900),(1516,3468379745757778141209),(1517,1720568580225638479),(1518,175930384293947),(1519,25389360799404313821626372),(1520,108312969494662),(1521,1261117849578184724),(1522,175930249535519),(1523,99135754568056224505602065),(1524,132505782591689),(1525,10920940888539839766533),(1526,8412688192242478907524),(1528,1139527816867717172),(1529,1396146123605008409),(1530,1148557009375166637),(1531,1148557009375043636),(1532,72845418376549429549342860),(1533,1148557009375428796),(1535,194065480204296),(1536,222105241526313),(1537,68916298890444174362026125),(1538,31435650401713008532815880),(1539,238052791263291),(1541,3837202013051022352392),(1542,8412688192242478899252),(1543,563009333223620637),(1544,1736805),(1545,7933005262641651941521),(1546,704566),(1547,69825297104956),(1548,5111763974927156791759565879345288),(1549,4462657506695753466978510842306568),(1550,279245718563225617),(1551,170432825581590),(1552,69825498415135),(1554,238048428613670),(1555,1824027674583752780),(1556,1783495277937418316),(1557,572019282465333279),(1560,436900847075950640),(1562,31433842382079911780335624),(1564,8855446076609772716231),(1565,1585335794821480477),(1567,981902929958609095),(1568,139653278580861),(1569,571991241227894806),(1570,117107988676660),(1573,72846340893919642727358599),(1574,572019281995685929),(1575,227061969379350),(1576,345766932328836146454681658844254324269192),(1577,20605001558681801257884886238576558084),(1578,13023869716791220813832),(1579,3800308532600855928854),(1581,31435871618512959398289416),(1583,572019281995743280),(1584,66498484090639526938181777),(1585,1148557009375371469),(1586,72845455265533977341075596),(1587,959367887377899572),(1588,53198639737299335484866695),(1589,572017632325533727),(1590,1144046262788169905),(1591,1030000267533312860022070517782),(1592,96718234938697844852711453),(1593,423368603623178265),(1594,1067478469435760772),(1595,12101960372664677203976),(1599,108203546837467422882717769),(1600,53174799185882171187923926386720563206),(1601,7674638256168252850309),(1602,119860794867909),(1603,72846562295392469364818062),(1605,12986944728738600427537),(1606,1787976884513071108),(1607,6653432566578965862614287772098630),(1608,446467747392697617418281968272941722968134),(1609,1139543212715417820),(1610,9335065929974743072916),(1611,3800421132487614472212),(1612,436899197472710678),(1614,1860043277261791305),(1615,13577312604388730871825),(1616,4169450606599229636625),(1617,65289927264466361451225140),(1618,65288783377165563873861684),(1619,14093884491596093440062),(1620,995348850271772694),(1621,1585335794821341257),(1623,62870636653085369849487496),(1624,7637744768020833730696),(1625,1085495068914458676),(1626,1585320400987488287),(1627,227055460081686),(1628,55616491367525793297211525),(1630,6004063715513162776193889242218504),(1631,1842020078028251140),(1632,70126220906301878401376392),(1635,38387564200843729929707537),(1636,34155954870289455863029782),(1637,227054990180374),(1638,792315780617812745033412419630),(1639,38387564205347329960124424),(1641,77380144848956865694474416),(1642,70125851971419304699134088),(1643,563003285842878486),(1645,120960776315013),(1646,3579051193653321211926),(1648,175925551824927),(1649,12544222866020157857817),(1650,436896997912944662),(1651,9445881516150320652447),(1652,77380661294709194334920854),(1653,436899747228737567),(1654,1013430876732858420),(1655,77380144799411771899830473),(1657,77077913344508114605678737),(1658,1842001386330562566),(1659,62569327548896197049720968),(1660,72844237712862870622011528),(1661,77078356138423477672861853),(1664,1031445275242299525),(1666,9445881514501254660255),(1667,9445881516149314142367),(1668,1139540462392541341),(1669,1139543212447015076),(1670,1139534415213011077),(1673,4685909895569302020127),(1674,65289410566464070132859025),(1676,118761551667348),(1677,1139543212245614780),(1678,34088887443478),(1679,175926021529617),(1680,1139534415078727881),(1681,210015244632119),(1682,1720444884228038711),(1683,8449622214436684669076),(1684,1080994217999245484),(1685,463910897484767239),(1687,1261048029516054545),(1688,572013783833567273),(1689,3837107434709196111889),(1690,2250709958520020836358),(1692,1139528917520589001),(1693,1139528917520195737),(1698,1139543212245655772),(1699,1261048030455603207),(1700,1148541614803345562),(1702,118761551700173),(1703,572019281391706153),(1704,8560262142083443753095),(1705,13577312605488242302993),(1706,1135039063399170237),(1707,2695489),(1708,13577312605488242360361),(1709,15680241429891399680048),(1710,170434436251703),(1711,4685968444013859700798),(1712,564565947324812459414817767476),(1713,72845344589573134576918664),(1714,1783457341564633129),(1716,77380661380308926490812592),(1718,1049465172316979241),(1719,6491064353744718101759973612765190),(1720,121510330744989),(1722,17282053273581863058021672398012874777),(1723,1585320401323089951),(1724,990910129816936500),(1725,72846340934460285912645768),(1727,7933005276386017091719),(1729,77380144799408472895103136),(1730,1148557009375502556),(1731,1148557009039925468),(1732,1148557009039925461),(1734,7969880750134456926341),(1736,716158662817661060),(1738,175933135659068),(1739,9408623198495705374772),(1740,77077913128300693647663156),(1741,1144046262788145329),(1742,3023169),(1743,1153060607593242676),(1745,5679255445799325067266598144983046),(1746,1139540462862188701),(1747,959351393092788276),(1748,123709689569481),(1749,1396163717401862169),(1750,1860034479021023257),(1751,1062975420436095028),(1752,1153060607593275566),(1753,986407079945412756),(1755,1265568126448885833),(1756,227057674674207),(1757,69218862224589580804358277),(1758,4685968447862754230310),(1759,990910679572701236),(1760,34155991763780352061521928),(1761,968391031362986036),(1762,117111142907997),(1763,101717107875892),(1764,69824827088921),(1765,4685968447312595968073),(1767,163286000001062),(1768,9335065929424986906676),(1771,1139538264442904628),(1772,101717040627753),(1774,70126147101307335622295604),(1775,1585320401322975249),(1778,8191327264458080379030),(1779,29319845718411576177057817),(1780,572010484828921878),(1781,572010484828921881),(1782,62870599741582824055120008),(1783,1139534415078301844),(1784,9445746396616225054880),(1786,77077913344504815265505433),(1787,77380144799410671918325920),(1788,7139687984254038407608435348652036),(1789,49185168203596018723410627093334376484),(1790,9335137996365679403184),(1791,77380144799411771630887057),(1792,1139534415213011092),(1793,176480139853879),(1794,1616862092798517342),(1795,1139534415078695060),(1796,38387564200849228763365438),(1798,1153060607525888052),(1799,42207877518690417524345286283314208908),(1800,1540278906014343187),(1801,12618036865012607426579),(1802,2271751207637107473949635981131780),(1803,572010482681241625),(1804,13208364209366677250121),(1805,3579082721599223398417),(1806,77380144799411771899814089),(1808,194069641347094),(1809,1013430326977044532),(1810,1396163716931960851),(1811,110628150043578852197384247),(1812,6004316231099598000573751083728900),(1813,14315123789751604518916),(1814,65289927187891973176582196),(1815,72846304058987637320040653),(1816,1787969185918369801),(1818,572010484359159839),(1819,1139534415213011140),(1820,61147003104704681136616215439278194764),(1821,279256165937184790),(1822,4685981934469159133206),(1823,999917878961823879),(1824,999917878961578119),(1825,140200551743647),(1827,38386900045993434027507756),(1830,193520556818509),(1831,119311306506264),(1832,69825498677279),(1833,1585336894333091871),(1834,38387564200851427920691238),(1835,1585329197751697425),(1836,1085491219885859020),(1837,66196547657539709675143308),(1838,1261038134314082312),(1839,119696643221686663911120925),(1840,99135754568063921825587268),(1841,8707908163813171175630),(1842,1085494519158644788),(1843,1031427681043161140),(1844,1783478785128718412),(1845,1031424930250530868),(1846,1441221703438245905),(1847,4219246330294658315468693994274948),(1848,16980295892),(1849,990909029500002437),(1851,959370087072210996),(1852,117108257235078),(1853,7969822190145161552008),(1855,1396172513494884393),(1856,1441220602986995729),(1857,72846340893921841952358536),(1858,65289853400915678338285701),(1859,72846340893926240267346056),(1860,1144037465621446861),(1861,1540282755446136851),(1862,68010047175525681025196168),(1863,224854221955118),(1864,4612091385279905505326),(1865,14610393324560448962604),(1866,3468379737509964488712),(1867,1860056472676524094),(1870,34156250045217882449068076),(1871,99135754586074471641694213),(1872,4685981958111478079561),(1873,123709890928846),(1874,13208440776058034905161),(1875,1585320400853246025),(1876,106390158108042179981795401),(1879,69826370830391),(1880,122414069660383002459521028),(1881,2693494877130267500564),(1882,4706088545755149238312969694134405),(1883,22065036237469306539098121),(1884,38387232159432809294143496),(1885,1261038133911388179),(1886,1720480069539602523),(1887,1720444883556900943),(1888,10920940921525658525704),(1889,99135754491495030840434713),(1890,1139540462392426653),(1891,13577312604388730732585),(1892,1441214007326769193),(1893,479136349937730977004430252034515147997188),(1894,118207768879236),(1895,76776124679011271674404916),(1896,30829748429675369062522886),(1897,15237582618668124790857),(1898,29059702844),(1899,222109872152620),(1900,4685909896117984157740),(1901,194067963387921),(1902,65289853400911829846261893),(1903,111225344837124888237309997),(1904,959370085729984564),(1905,77077913344504814795743385),(1906,77077913344508114606137545),(1907,13577312604388730732561),(1908,1441220607818833937),(1910,9335137994716411928752),(1911,1139511321576022068),(1912,67102135271650004401569934),(1913,99139185689483229163495449),(1914,4685909891718528180241),(1916,59847953106111429574983815),(1917,175930383761463),(1919,9961593115210722435078),(1921,31435650401716857226207240),(1923,436899747497435206),(1925,153823748441616239260686989435704327708678),(1926,807160482324201356930176049158),(1927,1441203012210237461),(1928,77077212143019243320066193),(1929,1585335794821365789),(1930,222105577119788),(1931,1585320401457242185),(1932,631425893006340742445142319156),(1933,111225344864159681416372293),(1934,812120101421570639296444309529),(1935,12617996332615759814681),(1936,38387195238940657974698025),(1937,4169401060404647936060),(1938,222105442885678),(1939,631425893485965109304874926132),(1940,2695441),(1941,7637807818416556556438),(1942,71939388270291888180371598),(1943,855785096552194183),(1944,53199193144132843315757192),(1945,1153060607593136285),(1947,783720903834050715),(1948,77380587534779238957228164),(1950,105015642783903),(1953,1540284404982276118),(1955,154489773064237),(1956,4169401061504629309457),(1957,4888516329613592096317095829078069),(1958,227057674862647),(1959,1441220607818932253),(1960,4169428084752130891798),(1961,15200535985588822810646),(1962,176480139984951),(1964,76473450434699699634307231),(1965,9335052420825329868934),(1966,77076658808251026444042385),(1967,68010047175525681025196180),(1968,85772108210197),(1969,87421443301508),(1970,123709689569425),(1971,123710025072799),(1973,77380144848943670346776751),(1974,64382900669196034236358789),(1976,4685909895568966475798),(1977,563003285842878534),(1978,111225344864159682556985361),(1979,1585320400987480137),(1980,13208377720715449131055),(1981,11807303344999421419545),(1983,4169292957517695074321),(1985,860291444220592181),(1988,1139541013222342862),(1990,102266461036689),(1991,508960090515554321),(1993,1892406),(1994,1499238),(1995,139103322218702),(1996,131406270963916),(1997,1153060608197492941),(2000,11363464594521126412293),(2002,1261055726500126740),(2004,128452537793668148296753200),(2006,1085494517682479270),(2007,837764099362381959),(2009,86867257516055),(2014,132506789404744),(2015,72845455265533977341075592),(2019,1085497268072390820),(2021,77379554481080115649912991),(2024,6456765792650860642348),(2028,29319919473868719998050324),(2031,13577871053491303743529),(2032,860210070494019601),(2036,1153060607928680605),(2038,9335083938325132976273),(2044,1261048029516038161),(2045,1148549311250399407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745295 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243208fc12f023d 0x47c22f8e710012 0xb7e35a8714823f 0x36240888df11f11) (w 0x17e2088c5bb0ebe 0x18cc67642e782da 0x44435c824710ca 0x22088c5bb1b12)) (q (w 0x246a186c5bb1a8a 0x273c461431192ea 0xce419e88e9118e 0x246c4ba891c8677) (w 0x244c1c9856d0522 0x20544b0899b0bbe 0xea449083d90806 0x1534738814711aa))) (q (q (w 0x47a148c01d136a 0x446738856d0222 0x540ff861d08d5 0x39a464680210036) (w 0x2634492835714d2 0x24ec3dd89cd142a 0x205440b8819103a 0x10e41d48d1d0806)) (q (w 0x26e412f8c8c8037 0x155449285d71cd2 0x26341ab8a691eee 0x205c40e893b139a) (w 0xf5421c83a9102a 0x1d6a12fc01b079e 0x19c4362891d0eba 0x15541b686610cca)))) (q (q (q (w 0x279c49d83cd0872 0x24ec492801b0baa 0x26e42c88f0686db 0x21b416c8a691eee) (w 0xf3c12f836d0fea 0x6e21c801b07aa 0x15ca06fc23f01bd 0x744da81150036)) (q (w 0x244c738814711aa 0x6e2a682910222 0x237411f80d10b0d 0x231c39589211842) (w 0x25744e088e91596 0x100c20483cd064e 0x3bc2088c9130a9a 0x1b5c07c80b71d12))) (q (q (w 0x13c403f823f01a2 0x23742e98625118e 0x15344908c210bbe 0x244c42188d50752) (w 0x26d440e898d0e56 0x4ec0068147003a 0x39c40a5801b11ee 0x4ec00681110a9a)) (q (w 0x26d40a388d50752 0x6c47b8843003a 0x3e62a68e710296 0xa6419383fb1e95) (w 0x205418684051382 0x6d40d983df1b72 0x117c15781b711ba 0x23541d4813b001a))))) (q (q (q (q (w 0x52c00d88f7028e 0x3e4490854d1ce2 0x43a088c01d136a 0x36746ac410f939e) (w 0x13c408788e91b2a 0x17bc46e82410c6a 0x283c36386710baa 0xe4c48d8111123a)) (q (w 0x52c09d800d1242 0x26d40a388d50752 0x16ec30d801b003a 0x153473880f90ada) (w 0x6e00d88f70e56 0x3e62a68e711bde 0x3dc056885f0a91 0x2404b83411bda))) (q (q (w 0x39c42e4874901ae 0x117c2e48d010a9a 0x3d8c00d854d1ce2 0x33e4297410f847e) (w 0x126c24c8b7b0052 0xb4c16781e90a92 0x3c446f489208223 0x8fc0c388f702b6)) (q (w 0x2f2c21585488297 0x52c2ea8f711242 0x6c738845f0222 0x23dc2a6817f02b6) (w 0x244c7b1808b030e 0x35c087823f01f2 0x185c28c89188223 0x39c4088876f0b8a)))) (q (q (q (w 0x8fc07c815b0a9a 0xb44f04111821e 0x2b040148abb0012 0x1dbc30b80d90a32) (w 0x3e42a68e7108be 0x2dec2a44029847e 0x1c34325414b815e 0x244bd842d0d5e)) (q (w 0x162424e417f869a 0x2fe411380e50a4a 0x5fc0a580f70202 0x52e0a58f6282ff) (w 0x34a43a383970465 0x10b40048f8d068e 0x2aec07b84dd0a92 0x8fc2a68e7101b2))) (q (q (w 0x3942c441b38116 0x12742978abb044e 0x6cc11f85490856 0x444014817f0296) (w 0x8fc04580f9021e 0x56c00d8e7108be 0x2e8a00dc54d1ec6 0x26400440299c0a)) (q (w 0xf9c4a24009812e 0x1de431440e582ca 0x20400640f99552 0x3dc087c8e9011a) (w 0x3db207bc3270672 0x6c486411182a2 0x29d4481401b8312 0x52e0c4801b1ce2)))))) (q (q (q (q (q (w 0x1b641f850d00d9 0xe740bfce6711d1 0x6d603c8c0a8367 0x7a60af81690ed9) (w 0x24344908a0f1235 0x1ec56d8ba6844f 0x1c45a88e5e8467 0x26340d581a514d2)) (q (w 0x3ea43d6425f8f5e 0x24b456e81ab0cb6 0xa4619c867300f6 0x3d52186c8b50ea1) (w 0x141c773436d8d8e 0xdd65dc875286e7 0x23a21bbc23f0c59 0x9bc47442c98592))) (q (q (w 0xe0e09c836484df 0x15a46bf8e2d0019 0xe2609c8362870f 0x365a1d2c5190939) (w 0xece7df8d99195e 0xf460068f631705 0x2452064c7c70191 0x21447443db8006)) (q (w 0xf9e1428a5c810b 0x23a21f9c1471699 0x3d6c61f42c5858a 0x1fa21fec44f1a72) (w 0x100c20483d30662 0x2472229ca711d1e 0x246a074c92101d2 0x15ac57044578ce2)))) (q (q (q (w 0x94c79e8cbc88eb 0x8b223ec36514f6 0x1a3c25c422d81a2 0x1d8c10444838a4e) (w 0x121634a88e88413 0x652011c19f0045 0x137430341958c1e 0x122e3358b8c8913)) (q (w 0x32e2248c5711dc5 0x8ec189449b848a 0x12be3b08b0a8627 0x38ba25ac50f1e59) (w 0x15ac51944b9892e 0x132e2b78b808983 0x328a12cc24304b1 0x14452c44d98ad2))) (q (q (w 0x13962ee8f0289c7 0x3d2202cc12d00b1 0x8ec57944e78a12 0x21e39f80868a1f) (w 0xd5228ec6c71855 0xd1c4744355866e 0xd261a488e8868f 0x23a2134c26911d1)) (q (w 0x1a44474426784ce 0x14fe34388e88a6f 0x23a22adc69311d1 0x1a3447445758d16) (w 0xd361a688e88afb 0x23a21a1c34311d1 0x25c47443418682 0x26e04d88e8812f))))) (q (q (q (q (w 0x23a204ec09d11d1 0x23447440918122 0x20604088e8811b 0x23a2044c08911d1) (w 0xe04474426d84da 0x160e6e388e88703 0x23a2149c29311d1 0xa5c4744295852a)) (q (w 0xa6e14d88e8852f 0x23a2135c26b11d1 0x254474427184e2 0xaf615e88e8812b) (w 0x23a214cc29911d1 0xafc47442c18582 0xb1e16388e8857f 0xa8a161c2c311d1))) (q (q (w 0xaa415042a38552 0x9e615482788543 0xd3a13bc2a904ed 0xaa434e434f8552) (w 0x16a615486988b0f 0x28a050c2a90141 0xaa41c240a38552 0xe162c785da8553)) (q (w 0x39da2c7c26f0c9d 0x2f1c3f745b186fe 0xe0404e82c48b6b 0x1136293844c8b7f) (w 0x2bc1a3808d0201 0x17161a688ee8b83 0x344a2e3c5370e25 0xd0c16a45d18bca)))) (q (q (q (w 0x1c9448345db8692 0x1d1c2818fde8bd3 0x3ad22fcc913123a 0x123a301c0070ade) (w 0x3c7a303c09d090a 0x185e481890d0872 0x194a140c5fb0501 0x9ba311c6b10852)) (q (w 0x193c33e86b90886 0x126425c891d0c96 0x15ac48184290cd2 0x24743588e628c53) (w 0x19a4481862908ae 0x18a62b58499092e 0x240c46381cd15d1 0x1f7412987e48c5b))) (q (q (w 0x18b42c388390ca6 0x398a319c8c70dee 0x191624c84970b0e 0x11bc2c984cf00d9) (w 0x279c41a83b103fe 0x1e9c3d6891f0f76 0xd7c0d582090f52 0x10e430d849f022a)) (q (w 0x19142a486f700f6 0x18a431f853904ee 0x15ac481856d119a 0x10a457e890d1236) (w 0x2dc46a86510b72 0x2c426380a5016a 0x148c07385b90852 0xa1c01087fe8163))))))) (q (q (q (q (q (q (w 0x28a47098adf056e 0x29b403d84391416 0x246c4118b34850f 0x285414342b7923a) (w 0xd7e44f87e6850f 0xce4143889b056d 0x2c434f86b1123a 0x23dc314863f0a72)) (q (w 0x240c2b688cd05c2 0x2bf4486891b0ad6 0xdca058c5b90852 0x10e431982b78d3e) (w 0x231c481890d1236 0x23540a98af886e7 0x82448f8e810756 0xdcc48e8acb073a))) (q (q (w 0xcdc14388191136 0x18fc29c80b1118e 0x246c2b688cd0c52 0x16e42148afd121a) (w 0x398a058c56b1206 0x126424b86b10a6e 0xe446d143738162 0x100c0b58335065e)) (q (w 0x384c0d281f90812 0x1ebc3d2881711aa 0x1fec4e680b51276 0x20f41ab88c70fea) (w 0x7e60528439119a 0x231c3168d571529 0x48c46a80b508df 0x94c13783ab03f2)))) (q (q (q (w 0x19444818439119a 0x243448d856d0c52 0xdcc48e80b10ad6 0x247c2dc842915fa) (w 0x1e6406388dc83f3 0x20e40ad8167103e 0x734316833d0efe 0x18bc3158f65118e)) (q (w 0x7ea063c90309e2 0x7240d587a90f76 0x235479e81210462 0x231c05a80b70486) (w 0x58465f8e31164e 0x20fc2ea80a502b6 0x127c2f585e7092a 0x233450785ef11ba))) (q (q (w 0x213416581b2814b 0x16940528ccb102a 0x23dc3f587df10c2 0xb9c50785eb0bce) (w 0x7e43998d871242 0x14e430d849f098e 0xdcc48e80c70162 0x2334481891b0872)) (q (w 0x10a457e890d0ada 0x12642b586290b72 0x283c5ee8e46814b 0x6ce1af82cc818f) (w 0xe2c1e5871f02fd 0xb340d98f1e8393 0x31c43488f70392 0x2b642018335065e))))) (q (q (q (q (w 0x22cc456881f1276 0x247c46a83b10872 0xf2c0bf88f6818f 0x247c1c583cf0e3e) (w 0x1bec4198c8e8367 0x1f9c74e84f5104a 0xcd419781b31372 0xec431f8ad90806)) (q (w 0x55a0d9c91f11aa 0x4841e441578d92 0x20fc4058e310356 0x1dd444e8e1302ae) (w 0x206440d893b142a 0x10e431f81b3102a 0x31c39c859311aa 0x31e48f88d50762))) (q (q (w 0x14e4063871f014d 0x2bf4486856d119a 0x1af448f856b1206 0x127c052869f0d72) (w 0x2474058891b0c52 0x2962dc842906e6 0xc9c4908b2511b9 0xdec15f872b031e)) (q (w 0x163a053c2991e5e 0x125c29f8e630096 0x12e21480a50932 0x8e46680230885) (w 0x247c0a9888b11a9 0x94c1ce874306d2 0x37640b68a91154e 0xce4011872f11ee)))) (q (q (q (w 0x2434314804b00f6 0x23342dc842915fa 0x24742b589030ada 0x12e24c80a50972) (w 0x126080804901f9 0x39ec0e2818b0019 0x2c604b81c4814b 0x19c403d833918b5)) (q (w 0x3f64f38b8a818f 0x199a0abc3270585 0x18320c5c4510536 0x25c12841b384da) (w 0x3b720e4c1c30382 0x9c455141f98122 0x1a3c74141fb8a7e 0x10b45a24271883e))) (q (q (w 0xd7e74280a4859b 0x5260a4826d06d1 0x71a1b9c26f06c9 0xa9c16243c98122) (w 0xd2416442a78592 0x7647d7800c8693 0xf2e118823503ae 0x1ab224cc93f1cfd)) (q (w 0x19d4411870109f6 0x13442a944b98d8e 0x3c541b844c78aaa 0x20463443718662) (w 0xf74369875089eb 0x154e7098e308a47 0x13416a82670591 0x17ec454404d852a)))))) (q (q (q (q (q (w 0x14dc1378d0a8aab 0x21044f1800c8b27 0xc5618a834e8b4b 0x18e2026c04d0581) (w 0x12721a7c5af0bee 0x157c5878a851b06 0x18dc2d78da88b73 0x1304432856b0c76)) (q (w 0x2cc1a382fa8983 0x244006426b84d6 0xd822fbc0850b5f 0x20415f462984ce) (w 0x1de42f942bf8532 0x160c1e086288c57 0x7ae0f584948c53 0x3b7a316ce8f0929))) (q (q (w 0x2de4315462f85b6 0x18ce6b1849c8c57 0xd0c02685af0591 0x14dc0a281590772) (w 0x56613789970706 0x3fc05a80d50939 0x127206acf650092 0xcf47ba45af81b2)) (q (w 0xe044ff80a48c73 0x2962b88247013a 0xd22135c6bb04d5 0x9f40ab426784ce) (w 0xb1402d82a682af 0xbec25b852e80b7 0xbee05981011962 0xb1a1a4c29b0585)))) (q (q (q (w 0x12de2ba8343052e 0x31822bac4bd1aa9 0x1ae46c34645848a 0xac412983b88c97) (w 0x194613e831905aa 0xd8a012c3bf0049 0x1d7c33f43bf974a 0x6843e48e288ca7)) (q (w 0x38aa0d0cbeb03d2 0x46c75d41e98eee 0x22c319411b8ef2 0x1dc3f9407580ea) (w 0x8de11b83528117 0x127400680b509e9 0x14dc16141118222 0x32046b7435384de))) (q (q (w 0x171605a85c48c67 0x1522322c1470c89 0x9146b1465b92ae 0x158c0a68d188cbf) (w 0x121404e8e868cc3 0x358c2d780fe8cc7 0x358c1d285af8476 0x114c24a4665869a)) (q (w 0x26e2338c5d909f2 0x3caa1f4cafb07d2 0x178c366467383b2 0x2cc72183ca8cff) (w 0x1ff416c4685815a 0x8ec33242d9903e 0x3092343c05f0ccb 0x1d544ee88bf05fe))))) (q (q (q (q (w 0x1a2e1ec85e30daa 0x3fe40d58687118d 0x13cc3688d5e8d0f 0x22145e7468d8bc6) (w 0x346c48a469190f2 0x49c70a4693877a 0x174c34383a70d2b 0x263446e8403080e)) (q (w 0x31cc0af881f0f62 0x38c42488bf117a 0x15ec2ec8b570afe 0x240c69583d90dee) (w 0xe9c083808a81c7 0x30840728a11180a 0x24ac20140e58bca 0x231c5f38839103e))) (q (q (w 0x127437385c70a32 0xd0c07288dd146e 0x2454357869305fa 0x128c24f84a90e46) (w 0x246c34680e302e6 0x240c37b81ed0e66 0x24841ec8d3b119a 0x162c39289070e52)) (q (w 0x18947478a4e81c7 0x178c279868b10ce 0x3961ec81730b56 0x174c1d382ff0d29) (w 0x237420184070d0e 0x5a440f87b1131a 0x22fc45e8c7302be 0x2d5c2bf8849143e)))) (q (q (q (w 0x240c37b857b0bb2 0x1cb4071457b87b2 0x7342828c1a81c7 0x2e6a2e3c903118e) (w 0xc09740e381c6 0x21b44b08ebe8d17 0x1a5627985e30c4a 0x3940b988f71f2a)) (q (w 0x206450a846a8d33 0xf644fe84030cb2 0x1c4c28c81cd1256 0x1a4c35783430dce) (w 0x233448d866d122a 0x240c39489211a76 0x28dc24e86690d16 0xf6452088dd0e5a))) (q (q (w 0x13e45cd87291242 0x38c481849f0952 0x162c39289070d16 0x1a642bd8b9a81c7) (w 0x2484345890301c6 0x23340f687330e52 0x38e39289071a76 0x209c2bdc81f0595)) (q (w 0x19660b985ab0d22 0x240c48d878d1735 0x34ec466872d0d33 0x38c48e8725120e) (w 0x1584458469d9756 0x1d2c3b4869d0006 0x162c48380e31756 0x2612001c7250c36)))))))) (q (q (q (q (q (q (q (w 0x38e28186590bb2 0x196677d825f1039 0xea448181231736 0x393c46a87291242) (w 0x94c685469d8a9a 0x24541ab85370d43 0x3bec40b8723139a 0x4541d4873111ee)) (q (w 0x1ca4490869d0a8a 0xff43e1469d91aa 0x158469c8cdb173a 0x1efc46e869d07fb) (w 0x1a7646a87291242 0x1cc447b836d1df5 0xdb6396891b0752 0x235434e891d1756))) (q (q (w 0xf6c481469d920e 0xf6e48d84570cd6 0x162c46a85990d39 0x380c77d40038006) (w 0x14fc326469d8752 0xe00184428d63 0x3412d8d011229 0x4640be80391a8e)) (q (w 0x2aa45d881ab022a 0x1ec2a68a290eea 0x209c6008a1084b7 0x16ae0b985ab09e6) (w 0x212c312825b10e1 0x3940b988f709e6 0x1ca449088d50a72 0x23742c580030e3e)))) (q (q (q (w 0x128c2548c0481cb 0x1ec407c45ab8b56 0x58c0ae86bd903e 0x15fc5ab8375117e) (w 0xf7c1cf868d0b56 0xdd633a807b1842 0x1ad42928c651b49 0x127c05a80e3123a)) (q (w 0xdd446e8b9d0476 0x175439489210b8e 0x1c7c48f85390b16 0xc481867511aa) (w 0x17941ba40e39722 0xce4281844486eb 0x13c05144458cea 0x146437385af09de))) (q (q (w 0x196c680834501c2 0x3af2292ca370e92 0x1e9c068823712c2 0x4fc0d58bc3001a) (w 0x4fe0cf811502a2 0x3920a8c525025d 0x45409f8fd909f2 0x171c222891d02a2)) (q (w 0x235448f819f0b16 0xdd446e867500f6 0x240c07187291242 0xc38f85391722) (w 0xd540a888c681cb 0x20e43d881ab022a 0x5cc48e84a91d86 0x176430e85e30d32))))) (q (q (q (q (w 0x24841ba88dd01ca 0x1ec33a80e30e52 0x247c001858b1206 0x235429c819f0e3e) (w 0x38e3458b910caa 0x207449086910c81 0x6ac3d787b10e52 0x1a2c481807b0cea)) (q (w 0xea4091872d1236 0xc071859d0b22 0x364410840e38bd2 0x1ad405a83130176) (w 0x14ac51b823b093a 0x1cc428d88f68177 0x23541d487291242 0x1cb448d891f1a76))) (q (q (w 0x233438f8003120e 0x14e42f4400381c6 0x22742fc40038006 0x26dc312839d10e6) (w 0x2474281867d0c36 0x39612289f481c7 0x9aa09fc3d91d2d 0xc417d4151878a)) (q (w 0x13d40eb810f001a 0xb3c11d87490422 0xc60598347078a 0x16e20ebc6b51925) (w 0x380414e8763040a 0xf6440a85f2840b 0x246c39888f7027e 0x248448e88270e5a)))) (q (q (q (w 0x1ccc39482050926 0xc489890703da 0x79424e42058886 0x84611e84af0ec2) (w 0x1712102c7250409 0xfec7c14237812e 0x248408688dc84d7 0xea42ea85fd0bfe)) (q (w 0x157c2f4410d91aa 0x127214ec0031226 0x1d8c4f5821d0aaa 0x43414e84430627) (w 0x162c0018913040a 0x4361b688d48007 0x2eac001891d040a 0xc4c0eb82808007))) (q (q (w 0x92c05841d78ace 0x75c1b6891c8163 0xd0479841d791aa 0xa76363830c840b) (w 0x106a186ce3511b9 0x2d440d440218042 0x73440243559c62 0x1ba21b6c903118e)) (q (w 0x17ec304437589d6 0x3de409443c58bea 0x10540388b4e8253 0x7342828a88882b) (w 0x127220dc903118e 0x3c542f9444597f2 0x69c0af80710ef2 0x140c28b82d90356)))))) (q (q (q (q (q (w 0x294c43c87b1103e 0x307c0b4862a85b3 0x20240938bab07b2 0xb645298879103e) (w 0xc489891d1206 0x124e34585e885b3 0x3ada16cc8cd05b2 0x6ac18083910212)) (q (w 0x3dec0fe84090a2e 0xc061d481230806 0x183c08883411e65 0x172451b8031032e) (w 0x57446e84430476 0xb2c3b487790206 0x294c43c881f0e96 0xc489891d1206))) (q (q (w 0x6ac01e8071166a 0xc0446a841b0a2e 0x207c3d887fd0f82 0x24742818a5310f2) (w 0x44600189131206 0x24541ed81fb0019 0x237433b8dc11096 0x1a40d48163008a)) (q (w 0xb2c23140458072 0x49c08c80450ef2 0xc0446a88f70222 0x207c3d887fd0f82) (w 0x24742818a5310f2 0x17a400189131206 0x11646682d90926 0x48c1d486591755)))) (q (q (q (w 0x3b62088c8cd11aa 0x3dec201862114d2 0x1ec44e6881d10f2 0x5761d487a90f5e) (w 0x100c20483d30b69 0x25843fc88171ef6 0x7f43dc87bd0f76 0xf4038817d0212)) (q (w 0x1efc0ae81a50356 0x2eac0918e1b0752 0x44437b80030a9a 0x11448988cd11aa) (w 0x13e4316403d9206 0x28ec313861f05fe 0x21e44fb8b570806 0x1ec449f8961103a))) (q (q (w 0x4461ec87a70f5e 0x30a44c684f90c4d 0x100c5288b51103a 0x1d220bec3d91a3a) (w 0x231c2ec84f91fa2 0x377c31086270c3e 0x2f1c0b48066832f 0x258451d8c1f13ee)) (q (w 0x21e4436881f1012 0x5f41d3839f032e 0x1a1c08a81270232 0x1c7c48f85c9146e) (w 0xc2e888dd0222 0x1a1a033c9131756 0x251c08888dd146e 0x1c7448f812b0006))))) (q (q (q (q (w 0x244c03389071756 0x11401e8b9b1206 0xfc097403d919a 0x11401e85e900cf) (w 0x1ca40ae8920807b 0xc481807b0356 0x23340918913007a 0x2482022c8d50d16)) (q (w 0x189c39484f30ce2 0x1ebc3d8881d10f2 0x240c03d89310356 0x17241fe412b8006) (w 0x4aa0aec71f123e 0xf448988cd0d16 0x7f65ff8e528257 0xe7c40e898d032d))) (q (q (w 0x5f454c80f9074e 0x19c207cc9030222 0x21c431086270c3e 0x23dc425825b1032) (w 0x1ca42e4892101f2 0x110c10a89030006 0x21e40b186bc81f3 0x23745d58e5303fa)) (q (w 0xc481807b01f2 0x5743e788dc8007 0x1ca44e28921123e 0x49c08c80030ac2) (w 0x2334022812b022a 0x2ea001c03d1226 0xc2f4403d96d6 0x24740868baa8007)))) (q (q (q (w 0x13c45d6892a808b 0x29dc4638b190806 0x1b1c09f88151132 0x1cb41ec891b08ae) (w 0xf14490873111ee 0x2474483855f0e52 0x11439280030b86 0x2ee221812f1206)) (q (w 0x157c2dd83c50625 0x2ec00185e901f3 0x138a05dc12f0886 0x1d8c10e8dfd187e) (w 0x27c219410d8aca 0x2ec02885e88223 0x4ec2fb40038006 0x107c66a8f9a8177))) (q (q (w 0x4ae2c28746824f 0xd5a093c55b024d 0x3bec40b89cd0d42 0x4b43d1412f8752) (w 0x14dc097413f823a 0x24fc09f8723122a 0x3bec4fe88150516 0x1ca449087bf07b2)) (q (w 0x114001819f0a9a 0x2482022c8d50752 0x247c39480450a36 0x11646a83a90e3e) (w 0x1ca42dd81d71241 0x244c2f484430006 0x1cb45cd891b008a 0x70409b85f6808b))))))) (q (q (q (q (q (q (w 0x34ec221412f838a 0x1c940228003120e 0x61424d800c8007 0x14442238606808b) (w 0x322c1f441378ad2 0x1b444b0898d16ae 0x347c6358815103a 0x4fe1ef85e5066e)) (q (w 0x8141de820b05a9 0xd1c13482fa82bb 0x2b4102815d077a 0x65e0ca800c82c7) (w 0xa20e2c3a91df5 0x2212014c5df087e 0xc4868ea50af6 0x240c50785eb0fd6))) (q (q (w 0x247c43e891b123a 0x75e4908003121a 0x20dc44c8f1b09a5 0x7f627d888313ce) (w 0x10e436381d70cba 0x246c4818e7107b6 0x2474490891f10fa 0x2a0ebc003121a)) (q (w 0x23742dd856b0a52 0x17542ef85ef1226 0xc3458e708017 0x240a0ebc91f03ae) (w 0x75c2f38a0f0d16 0x247c43e8e711236 0xc4868921123a 0xf9413f84ba83af)))) (q (q (q (w 0x75a105c32b02da 0x12c69341d78e3e 0xc011890c8097 0x1ec446281a484b7) (w 0x5b40b989df1072 0x388452942cb96ba 0x16842eb88d50596 0x240c2bb89290872)) (q (w 0x5b448d8f510c36 0xf6c48688cd11ee 0x2474001891f1ce2 0x247c738868b04b6) (w 0x256212dc71f0006 0x257c672849519ea 0x2434011891a8597 0x1cac12d42d98006))) (q (q (w 0x11ec7fd425b83ae 0x47c46a8fe90c96 0xc486816d0b42 0x16ec2a88e431a0a) (w 0x15ac43b42fb8ebe 0x234c46e82fb1206 0x24343af89ed073a 0x233416c84430006)) (q (w 0x96c48981d711ee 0x10220ebc1d70e56 0x75c5b9425b8f12 0x3cda0ebc003121a) (w 0x63c0068f2b01a6 0x146406c8aaf1906 0x125c28a85cc81a7 0x1c646a68f9885b3))))) (q (q (q (q (w 0x1e7217dc8130e22 0x36dc0d58e3111c6 0x16840b081230bbe 0x16840b688f7166a) (w 0xc48688cd1206 0xc7415e8d0a85ff 0xa4c06e832506f6 0x1a4c0c7800d07e2)) (q (w 0x11fc31f85371562 0x21aa06ece710b92 0x16bc0808d631806 0x35d411d84f1021e) (w 0x37448a866d06da 0x11fc48689030872 0xe6a06ec8f71ce2 0xd0c2ed83bd07da))) (q (q (w 0x215c2ef88f701ba 0x2f2c67d40dd921a 0x3744908c63057b 0x37648f8e710b92) (w 0xc0602f86650399 0xc2bb871f01b9 0x75c48982ff11aa 0x33206ec91b119a)) (q (w 0x15fc10b82190612 0x33944c08e4d02e6 0x393416542178bc2 0x21b43c8821719ae) (w 0x24ec03b87710f8e 0x257c5ec83e310ba 0x17844468939126e 0x10e406e88dd02ce)))) (q (q (q (w 0xc481890d1236 0x243401188cd1226 0x33d449840238006 0x37627c84a3092a) (w 0x3744b686bd10b9 0x257c49a8a1b02c2 0x139421c8b5d0bbe 0xbfc59a807b0cea)) (q (w 0x21f448d82e111ee 0xc481890d123e 0x1c7c0118913119a 0x1de40ea80588047) (w 0x3b5c2f383d30f6a 0x20743958f7b1242 0x1ea43d788f7139a 0x1dcc0b6816b02c2))) (q (q (w 0xea409185a1135a 0x243443e891b1206 0x24cc46381cd042a 0xc73885bb0baa) (w 0x37646681d70046 0x23544ce81e50dd5 0xc73885bb01ba 0x17540eb80230ec6)) (q (w 0x79608f88f681bb 0x17bc4908d850e56 0x240c0eb80dd11ba 0x247c0118e710b76) (w 0x1e9a06ec003121a 0xb7c7b342179426 0xd344998fbf0dea 0x17c121852d04b2)))))) (q (q (q (q (q (w 0x85c4d681ab118e 0x16840b688f70e56 0x16ec46688d50246 0x75c01187631ce2) (w 0x247c43e891b0872 0x3744818003121a 0x3d9c4ce849c84b3 0x24844408ba08597)) (q (w 0x1b1448a8c631c32 0x37f429087150a6e 0xb641a182cb0d6a 0x16ec48182591e66) (w 0x75c01187631ce2 0x243448f887d1236 0x1e1212cc0dd0006 0x1de417e88651e4a))) (q (q (w 0x24f4124834d1ac6 0x1c408c8f33103e 0x235442e805f039a 0x185c4af893507c6) (w 0x96446e8167111a 0x1d8c73885bb119a 0x246c21c81d70046 0xc486891f10fa)) (q (w 0x6aa08cc0dd1206 0x243446a8123042e 0x1d02091c8cd0006 0x16ec16c82cb0d6a) (w 0x3a5446e42178ec6 0x46403d8123042e 0x39c448d843901ba 0x75c486891f10fa)))) (q (q (q (w 0x8c46680031206 0x11ec10840238e3e 0x1d8c70e40dd8b7a 0x39c208cce710b76) (w 0x8c0eb800300ce 0x210c0de40238886 0x2cca033c0970286 0x2164556888109f2)) (q (w 0x99467284391932 0x6f2091c90d1206 0x25c06f81d79cf2 0x85e2fb81bc8423) (w 0x30635c86bb0181 0x286a124c6f10e91 0xf4212cc4390cea 0x19120a1c31f0286))) (q (q (w 0x26440e242cb9ae2 0x3be418f800c838b 0x3fc55e84db09ba 0x25c0b18341052e) (w 0x58e3a480d7047e 0x58c1548ab30089 0x71446a85c9028e 0x246c46e815b118e)) (q (w 0x140c15c8de91f1e 0x177c01189031d42 0x39c449083d906d6 0x2474001890d123e) (w 0x247c738868b0c36 0x177c34e41638006 0xb6652785d2838b 0x20c41ab813308d5))))) (q (q (q (q (w 0x4ce21c8c9d0fea 0x1f4c44486811459 0x199c21a8a4b051e 0xb0c12981331236) (w 0x102c218863f0a6e 0xc6405684f10a92 0xbf41028fbf0406 0x8dc04b824905a6)) (q (w 0xb64463834d0e92 0xf641b585df033e 0x56c0b186f716ba 0x17246f4817702e2) (w 0x8e448f8e71028e 0x237448181c511aa 0xc486861b1586 0x3b42099c0231242))) (q (q (w 0x327420389f7065a 0x21e4436881f1012 0x17dc33288c70ba6 0xe9c1cf887b158a) (w 0xf642ef8133073a 0x17246f4817702c6 0x8e448f8e71028e 0x237448181c511aa)) (q (w 0x2484001890d1586 0x9dc4cf41338046 0x1d2424d8009059e 0x8e40a381bd0b92) (w 0x231c76d85d28407 0x3c84154891b0406 0x23740e288d50266 0x240c6f48ac302b6)))) (q (q (q (w 0xdac48685df0046 0x247c738892107b2 0x39c434581630006 0x4ce38f8003123e) (w 0x24744908ea11f29 0x2ce20b1c903121a 0x58c47b41c58672 0x27e20b1c0030266)) (q (w 0x34473c42038bbe 0x8fc04b80ff037a 0x189419388c709e2 0x205443684050ba6) (w 0x240c49085df193a 0x8fc04b81d681ff 0x327443685d3118e 0x3fc1e6837b0532))) (q (q (w 0x241c0c3872f1236 0xea43df872511ba 0x243448189210bbe 0x4cc47b83810006) (w 0x212c10b40ff8046 0x51c1c081870472 0x231c122806683af 0xe7443685c90ba6)) (q (w 0x1f3c6108db9123e 0x241c0a381d711ba 0x240c49085df16ba 0x23dc1c08003121a) (w 0x3fc46a80230266 0x1e4282825880cf 0x2434769890281ff 0x12520ebc9210006))))))))) (q (q (q (q (q (q (q (q (w 0x114c534879f1eee 0x2b2a10bc81510da 0x108211bc5d3131e 0x1e7c7bb87e1111e) (w 0x85c4b085df14d2 0x108421b8a34848b 0x258422988970bbe 0x91443c881f1276)) (q (w 0x58c37b821703ae 0x2434490890300ce 0x30646b841d78006 0xd2c6b18444842f) (w 0x8c0a38e5b041a 0x9161f88c50841b 0x832124c5c90e91 0x2692106c61b042e))) (q (q (w 0x3cf416a80d103b2 0x83405680b3001a 0x212c05e82450492 0x61c5ae8907028e) (w 0x8dc46e88c71182 0x24842ef80231842 0x2434481813311ee 0x19c0b1861b0006)) (q (w 0x3e4a106c1d711aa 0xfc437842178266 0x76412480bd152e 0x61c11c887b041e) (w 0x76673881470b92 0x128c4b68a0d16ad 0x1a3443688e1196a 0x76446e83df1b72)))) (q (q (q (w 0x85c48d80ff118e 0xe741d5891f16ba 0x19c0eb88d5041a 0x186c011890302c6) (w 0xc48689210bbe 0x19e249813311ee 0x389c29f8ad70dfd 0x223c01084d31236)) (q (w 0x39a43f089151016 0xd5c534872304a6 0x273450a889d131a 0x206440d881d127e) (w 0xcf42048815102e 0x23dc1d480670e96 0xc48685dd0bae 0x1622010c9030a0a))) (q (q (w 0x341c16a849d072e 0x318c5fd8db10aa2 0x21e2099c75d19ce 0x1dbc6ef8d071daa) (w 0x58e3ae81330b16 0x39a4077806514c5 0x263472b8a6903e6 0x4b440d881d0f2e)) (q (w 0xcf40108409023a 0x24340338163123a 0x175429c83a90006 0x8622189030a0a) (w 0x37c11a83471c85 0xb52032c23f01a2 0x127429781e30b82 0x8c406b85490856))))) (q (q (q (q (w 0x37e11f8377046a 0x32c401b842b0a5d 0xd1c2e080af04d2 0xddc3b780de815f) (w 0x25c11f80af1c86 0x231c00d80651cf2 0x19c0f685d50042 0x240c5ae89070c36)) (q (w 0x2be0118003121a 0x217c1a380b70201 0x152416a849d12ae 0x1dbc06b81df03c2) (w 0x8fc1bb82350462 0x3e8423540b7812e 0x1524531840b025a 0x189c534858b1cd2))) (q (q (w 0x20744e68a15131a 0x5dc2a788171032 0x2dc1e68d1d0806 0x39e4057800d0206) (w 0x19c48e850300ca 0x17541d481ed0c36 0x8446380230036 0x240c47b8b5d120e)) (q (w 0x2fd200dc003121a 0x146406c80659516 0x318c099876f11ce 0x19c00d834d0eba) (w 0x231c11f85d503da 0x24345ae89070042 0x29f200dc0230006 0x6c22140218a32)))) (q (q (q (w 0x7542c881fe8037 0x1643e5835704c2 0x1de43f1812d0e46 0x1ed41ea83cf066a) (w 0x100c2048e8b0876 0x1ff43e0893b15ee 0x21e4437886d103e 0x1661d485030c4a)) (q (w 0x1dbc52883cd1a0d 0x318c5e581330b16 0x2be48e84430eba 0xea4033801b00b2) (w 0x23dc5ae8907042a 0x6e001890d1206 0x223c12a8b311c4d 0x74453487e10d5a))) (q (q (w 0x24fc514889d131a 0x206c40e887504b6 0xce433e88151032 0xea42818b630e46) (w 0x3641a5806480b3 0x1dbc11f88e70a32 0x318c0b18133118e 0x247422189070eba)) (q (w 0x17542eb85dd00b2 0x7b4033874b0046 0x240c47b8b5d0752 0x16600d8003121a) (w 0x6c02c89b7015d 0x240c0338b5d120e 0x1cac1d48003121a 0x109c481401b80ce)))))) (q (q (q (q (q (w 0x167c4c54059923a 0x2374082870480cb 0xc48680670036 0x12740a58f5c8037) (w 0x1fac19e849f118e 0x2be11c8af70812 0x5cc25484d30ae5 0x207450a898d0c4e)) (q (w 0x175c48e85031032 0x1bb44e440b78bba 0x2c4c00381fb01c2 0xbdc060849d0a6a) (w 0x84c59f8a090286 0x2dc057839d1256 0x17742eb82390c36 0x26742e4801d0e66))) (q (q (w 0x240c15c88dd0baa 0x51c033890d123a 0x6c46a80031ce2 0xbdc762401d8046) (w 0x51c00e8e4307ea 0x8e40338e710b92 0x247448182b911ba 0x6c46a8003121a)) (q (w 0x7647b84430046 0xc40a3868502b9 0x8e473885c90296 0x3c06040af812e) (w 0x3c541098b3f0ef2 0x3e3c1ce83a71256 0x237411c88c709ce 0x10ec745891d0572)))) (q (q (q (w 0x51c2e4890d1206 0x6c46a80031ce2 0x2d40ae40b78046 0x25c05780311796) (w 0x39c42e48147016e 0x237411c80670c36 0x247448188f70572 0x6c46a8003121a)) (q (w 0x24ec221801d0046 0x2474281862510da 0x19c395801d1206 0x29cc2548828803b) (w 0x24ac1ea869f199a 0xce42818acb1a3e 0x17742eb891d0cfa 0x235473885c901c6))) (q (q (w 0x2434481801d0036 0x1e0c48a40318006 0x2854514889d02de 0x1e401888191036) (w 0x2474481801d0cfa 0x231c0a580448063 0x38c2ea831f0062 0x235473881470b92)) (q (w 0x237415480230036 0x240c00e88f70572 0x1cac001890d123a 0x237200ec44300ce) (w 0x2fec1ce82bd1506 0x243473885c918c6 0x6c46a801d0886 0x6e47b800300ce))))) (q (q (q (q (w 0x1a2c00d872b00cd 0x31b4163401b8bd2 0x3d94298401d891e 0x16ec31e8df11a9a) (w 0x2374120846d0886 0x243446a8031820a 0x6c489856d0006 0x12ac71c40678046)) (q (w 0x18d427884d30df6 0x179c2f588311132 0x115c36389750baa 0xe4c31f891b044e) (w 0x1d9439985bb023e 0x2d74483856d00ce 0x2374120891d1206 0xc48688d5020a))) (q (q (w 0x248400d89130046 0x19c3458b7280cf 0x25e47b8003121a 0x2d74483856d0061) (w 0x6c4898003121a 0x1d7c22140318046 0x2354018c031015f 0x6c489809711ee)) (q (w 0x117c0dc8442816b 0x23741208097016a 0x67c48688d5020a 0x23dc00d89130046) (w 0x37c464240978006 0x279205ac46d0c7a 0x11fc55885f71ec6 0xc05a8765023e)))) (q (q (q (w 0x16f42b6824711ee 0x6c48980971472 0x243449083790046 0x219205bc00311ee) (w 0x30631b863d0966 0x16f451c80b7015e 0x244c04b82470ada 0x17a448180230036)) (q (w 0x6e4568891e815f 0x91c0cf8003121a 0x6c489802308be 0x211440488bf0fda) (w 0x11d44f28f6311ba 0x244c011890d120e 0x27439280030036 0x23dc0118097015e))) (q (q (w 0x360c2368e58812f 0x9042b687611bea 0x25c1578442815f 0x2de011801b1226) (w 0x243405b810511b9 0x18d205bc8f70006 0xbc7b38e5b1cb2 0x16f4123856d0a96)) (q (w 0x17da017c1471472 0xbc7b189e51732 0x8c00d89130ada 0x24843b080c0805f) (w 0x211440488bf158e 0x16f451c802f11ba 0x15b405b88d5048e 0x244c0118003121a))))))) (q (q (q (q (q (q (w 0x17a404b88f70036 0x3d7c05d835e805f 0x25e2b683810482 0x6c49083930621) (w 0x362205bc003121a 0x227405b8059056e 0x240c48e88151036 0x2cd202cc01b1226)) (q (w 0xea448e8059165e 0x241c04b88dd11aa 0x6c489802f0046 0xd7c12588c70886) (w 0x8c483856d0702 0x16600d8913005e 0x4ec19d8b411669 0x23541d480590bee))) (q (q (w 0x24741b58003121a 0x241c04b88dd0ada 0x8c00d8913005e 0xd7c0c085f680b3) (w 0x15b402c8247025e 0xe0400d8913120e 0x1663928023005e 0x231c19e847111b9)) (q (w 0x2de2b8835f0496 0xb445038571116d 0x24541d480b71242 0xc4868a07012e) (w 0x235404e891d0702 0x6c4898059014a 0x1662f48023005e 0x9ac29b82090861)))) (q (q (q (w 0xa641bd82c715c6 0x25c0fc81c31cf2 0x15b41c0835f048e 0x3c064885c814b) (w 0x2940ad884304ca 0x205420283270666 0xf7c2f7891b193a 0x243439589210726)) (q (w 0x25c46e80590006 0x23541d4824b118e 0x15b41c0835f048e 0x8c00d8913005e) (w 0x110a04bc4431206 0x25c2fb813b114e 0x8c00d89130ada 0x25e001890d16e6))) (q (q (w 0x16fc1bd83fb04f5 0x241c01f8e790532 0x3a34001890d16ba 0xbc1c08d8d0386) (w 0x8c04e85711af6 0x25c242801b1226 0xfe017872b00b2 0xfc421842516e5)) (q (w 0x15c404e84851af6 0x24340178059012e 0x6c48980230006 0xfe21c83e6805f) (w 0x19c5ae83f3120d 0x6c4898023121a 0x23da02cc00311ee 0x6c48980590062))))) (q (q (q (q (w 0xc41f988d48063 0x17a400d89130046 0x237441d88c68063 0xc48682410496) (w 0xbc00d89130046 0x19e0db844280b3 0x244c01188d500b2 0xc447b83f30036)) (q (w 0x2dcc011801b1226 0xfa018c003121a 0x42c46e403f8cea 0x8c001890d0482) (w 0x166490801b1226 0x18d427889b31ab1 0x246c11386c70baa 0xbc33e890d0726))) (q (q (w 0x8c00d89130ada 0x248400183a900b2 0x25e481891d120e 0x25c3b280b50a85) (w 0x8c00d89130ada 0x23c48383a900b2 0x166483801b1226 0xbc1ef85ef0389)) (q (w 0x23e001890d1242 0x2474047805911b9 0x2c9c1c9891a80b3 0x2d405e8765118e) (w 0x2474481890d1096 0x16f412389210ada 0x6c48980311472 0x279402f80030046)))) (q (q (q (w 0x235404788dd030e 0x6c489802300b2 0x1cac483891d0062 0x2cb202cc7250062) (w 0x231c1d483df066e 0x2434120824b11ba 0x244c01780230006 0x19c483402f8036)) (q (w 0x244c011806796ba 0xc48680590036 0xbe46a8921005e 0x39c2033c0671219) (w 0x21946ff408f8b76 0x92c3b0856d1b06 0xc4395802e812f 0xc1238066805f))) (q (q (w 0x6c4898059005e 0x1272001c4930046 0x140c0f3401b8a26 0xbe03b877e8047) (w 0x2862018c09516a5 0x206202cc59b09f2 0x383c3884067850e 0xb3c1a586b30166)) (q (w 0x121c6a8845c80ef 0x2965a887b2812b 0x343407c8c751925 0x342a05ace370b76) (w 0x16ec18940b78a6e 0x32ac1f440bb8abe 0x30675f85e5070a 0x1272064c5211cb1)))))) (q (q (q (q (q (w 0x3c5c3f540df9eb2 0x386534879f184e 0x166c23484ab0e71 0x1ca4485410589f2) (w 0x162c5df411d922e 0x4b60d28621022a 0x2baa00dc51f0035 0x92400d812f8682)) (q (w 0x4ce04d847b0476 0x3206ec60501b9 0x30fc30781950322 0x151c2d9876f084a) (w 0x4ee69c8561177e 0x2abc79e867305a9 0x12720a1c0d90a32 0x320a3cac50156))) (q (q (w 0x2cc0568f3d045a 0x2ce42581db1cb6 0x184c4ab82ef163d 0x1272059c0b31ae2) (w 0x1d844f48d83069e 0x58e001859282bb 0x534137899706c9 0x2b34670416f8006)) (q (w 0x231c28c8713064e 0xd9c09f82530c8e 0x27f41ce83ad0742 0xc4818675050a) (w 0x3ae4035817a827f 0x191c389832706de 0xe7442a83670ef6 0xc1ec8675050a)))) (q (q (q (w 0x2d9c16a82fd13fa 0x65422c800d0206 0x153409f88dd0f86 0x2a9448d8903050a) (w 0x248476688f709d2 0x67c357872911aa 0x34ec330805d029a 0x1dbc396816f0b16)) (q (w 0xc2b182cd1af2 0x1ac626891c80d7 0x5bc6e8891311ee 0x1ca4490872d1236) (w 0x1ae48f87310006 0x40e00183c31a11 0x21e4379881f14e1 0x188426483ad0742))) (q (q (w 0x162c3b78a511692 0x177c1ce8c16827f 0x235409f874707b2 0x1abc37b85df0206) (w 0x1744818f2107b2 0x17c23e413f82de 0x8fc64e81bd0faa 0xdfc10183df11ba)) (q (w 0x231c33a8e6b1086 0x177c397891b01fe 0x16c41ce817b8006 0x534481813f11ee) (w 0x4fe001816f00ba 0x3a8448d82b3138d 0x240c48e83390a06 0x177c3a5816f00ba))))) (q (q (q (q (w 0x23b446e413f827e 0x289c2c5876f19d6 0x1d744be8d8511ee 0xc09f89210e56) (w 0x52c5e586848303 0x17241e180ab0426 0x52e001823f029a 0x29cc1d683a112d1)) (q (w 0x36bc7b1418784b6 0x390c06b82350323 0x17543a383c1144e 0x8fc02e890301c6) (w 0x7a459840e38006 0x207c3ee840717a2 0x38c2c5862710f2 0x52c46a81870d3e))) (q (q (w 0x1e436486cb118e 0xa1401f882b00e6 0xce433e863f0872 0x5bc15c88dd0a06) (w 0x60448e805d1206 0x4fc490872b11ee 0x4fc49085730006 0x37bc4894073921a)) (q (w 0x1ac001814d00e6 0x224246406b923e 0x9c2b0855b089e 0xd9a013c0030846) (w 0x1ce00187470a82 0xd0c14a808106a5 0x215442640818006 0x4fe0018b9481c7)))) (q (q (q (w 0x343b7853d0329 0x52e001814102aa 0x24720c0c06b1199 0x2de001826f016e) (w 0xc1b3814b0e89 0x16740b48bd28297 0x196479185810242 0x3a42ec814b073a)) (q (w 0x1bdc396891b0d8e 0x290446e867f0e96 0x275446a850307b2 0x9bc3a587690006) (w 0x1bdc30d873111ee 0x240c48f8181016e 0x3a65d58003004e 0x190c161832705d5))) (q (q (w 0x52e001826f0d3e 0x52c039839d01f5 0x1cb448d84570d8e 0x38fc48e892107b2) (w 0x50400683c51c82 0x157c71b80f90e52 0x244c7008d0d0b76 0x1cc448188f701d2)) (q (w 0xc48f826f004e 0x8cc69a89fc804f 0x3ae4194836904a6 0xa144a081690cea) (w 0x3a6001807b07b2 0x3a408a86ef0465 0x28040d040e98006 0x3a41ce86591df6)))))))) (q (q (q (q (q (w 0x37644a089d911aa 0x18fc1b5828507b2 0x24840c0807b00d6 0x1cb448d86750e52) (w 0x9c0238903123e 0xd8a074cb9b0006 0x9fc4b440fb8006 0x2a241d083ad09a2)) (q (w 0xce4354892d15ba 0x19f4281807b16c2 0x1cb4063891a8297 0x23dc48e892107b2) (w 0x244c39880f90e52 0x247c023890301d2 0x9e0018181004e 0x5041a1804d0019))) (q (q (w 0x14dc02a8a270776 0x24742c1817f06e6 0x240c42b8ea111ee 0x136001826f008e) (w 0x23dc48e888715fd 0x13448d872f133e 0x9bc02389030bbe 0x63c18d404d8006)) (q (w 0x5fc1218055144e 0x17bc47b88dd0b06 0x283c17388c70baa 0x11c481891b198e) (w 0xc2dd8d45123a 0xc1378366818f 0x3a41ce858081d3 0x3da074c72f11ee)))) (q (q (q (w 0x2a6c262800d01a2 0x3a408a81530282 0x14fc6eb81fb04de 0xf647bf88c70486) (w 0x351448e872f11ee 0xc02389030b76 0x23dc0b68ac311ba 0x13448980c70e5e)) (q (w 0x9c486806b119a 0xeec2ed404d923e 0x14dc3ae897d05f6 0x31e00180470d5e) (w 0x102c5298a1709a5 0x140c2a285470b16 0x3a600180471206 0x145c3d7859d0731))) (q (q (w 0x1c1407bc16d129a 0x17742eb80e9022a 0x140c09f88d50046 0x11c48180c7123a) (w 0x186c2bb85730006 0x243403588cd008e 0x134490891f004e 0x332c34d40238006)) (q (w 0x246c22b84390882 0xbf447b872702da 0x289c39588d5123a 0x16ec4f686531b0a) (w 0x13449080231226 0x1ac46680471206 0xc48f8027121a 0x34d476b8c168047))))) (q (q (q (w 0x2f4453881ab1542 0x1e7443c881f0f62 0x177c4af830b06fa 0xb842b9404d80f6) (w 0x134490872b11ee 0x240c357810311aa 0xfba063c003008e 0x13415d895f1e16)) (q (w 0x140c19c807b0bbe 0x10c62940e98006 0x37043bf85d70242 0x10e412c82910f0e) (w 0x1ec33e84e50a06 0x248409f88d50ae6 0x15dc063891d01d2 0x11c48185390c36))) (w 0x9c486806b119a 0x10e0018023123e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,25389360799403214108672004),(4,76472970765273749857050711),(5,76472417308903943787241559),(8,1148550411231813822),(9,153933305790469),(12,84634842762101855451463685),(13,119860794826897),(14,345766766479617391095364105254930268356648),(16,4888573283318027548572236979077265),(17,125908376584232),(18,1031419432960950324),(19,125908511531132),(20,38387564200851428122222671),(21,66800826099900788803485832),(23,31435023117833409453539345),(24,110510717607976),(25,8560320691077555454101),(29,28412966742127634680979463),(30,5132046381810171938722732295037073),(31,255041945181172799619887079432),(32,7859218300090709098629),(33,125908376584289),(34,455609995051316395033664569489),(35,125908377215028),(36,7674638256168252833927),(37,1031448024021835924),(38,38386973832968078457282585),(40,123709488275657),(41,990912328974688415),(42,1031441425005322292),(43,7969822193993922060423),(44,37782769222615993248432136),(45,574473698805677192465142054952),(46,125908377215129),(50,4612122919274128392221),(51,53337382956514403622379862496026894361),(53,125908376821884),(54,3657474676341395199519452376469016105456287760),(57,9335115467920302899364),(58,347128061674731350176105489395230287372340),(59,348491351604542345845425298340778960199825),(62,21762140573662811898560516),(64,8892362064059671044136),(66,84121834545192),(67,626470506219318860588716105780),(68,110510113611816),(69,2271810629665761341916591599796233),(70,79723788017704),(71,139103322218710),(72,84121834528808),(73,4169459615997910106153),(74,574473699433001613256558190788),(75,9408924968811421180049),(77,110510650499112),(78,110511187370024),(79,9335065932723656401095),(80,7379346223155702169641),(81,7379382251952721133609),(82,1274548932793524228),(83,258645174815903327904499642915626735337512),(85,64382863906313925882445969),(87,9408924968811421229209),(88,68010047175509187746734120),(89,23203892232881877513544644510148334877714425217169),(90,9335137992516717682888),(91,139103589761064),(92,53175408071654344298181965372488622102),(93,9335137992517187461333),(94,84122438606985),(95,1139543212245655765),(96,63477776521384771029961732031015911455),(100,132506252427473),(101,1445703312832929799),(103,14462598659850004193286),(105,328071750443588540511586454032403175456913),(106,557138910629564697202163515527),(110,9408924968811421229213),(111,626470505961059945454511587487),(112,14943448036599069745181),(113,14906410433264648306717),(114,64987179102553213584441489),(118,1013428677709635636),(120,1720501510016475198),(123,18777313057048995076572828079206113300),(125,12617973908),(126,15237479035874883067945),(127,31133418946813199529615377),(129,139104060350621),(130,7708127775836175193176282562609212),(131,3468235600881009205267),(133,69824827326495),(134,76473450466227646342176944),(135,80274080735272),(136,42041541450294679814041758599604732105),(140,9335137992517187453129),(141,122414069795498687861932036),(142,125352782102614),(143,9335079445721493610551),(145,35560905681161973557610863283381968918),(146,1153060607593136180),(147,633901773121787002035570278440),(148,487303127007546920679125356226131735797804),(149,1139540462795194523),(150,7140101491895009824721952095543318),(151,62870599701049876713373736),(152,8781695123054638997543),(153,5172640910973770562280945175633960),(154,1261054627659587589),(155,8892299031260832145448),(156,84122639949876),(157,9335020892328396316820),(158,631416521322206814367086944308),(160,117107988783156),(161,4888573276971093154575393555136657),(162,86321931657268),(163,527424723351978585586406686865),(164,6936804518167793008680),(165,279803768023093952167723343892),(166,117108257234996),(167,66497856775238581174181940),(168,9335083920729994043432),(169,117108525670452),(170,117107988668468),(171,8560027915310200061991),(172,8892362054164602585128),(174,77077913344504815601451168),(177,139104396025896),(183,125908376821800),(185,37480131907821365579317276),(188,572010485298888759),(189,38052863439155072080121056565842640937),(190,314466089824141949906259746820),(191,1031427681042202664),(194,6789117975588439728263),(197,8781695141206379520040),(199,100615985488004),(200,71335072925403022355521588),(203,7969961827572535935108),(204,309514027546316075879368998941),(206,963870386419851397),(208,49183545462245299576906760018397945877),(209,76473450434700800018800841),(211,10330505474288394600455),(215,959350843404001413),(216,1892478),(217,7859137218253643218984),(218,3837251564191997018129),(221,1040384846075453465),(228,4543794596931363035288839541391400),(229,9298019301843981729844),(230,109960826658825),(233,314466089565865014876189204505),(238,31435023117832309941911560),(242,9335079445721494503497),(245,4169369527510876241969),(251,103365099290645),(254,888875104420059277859792461897),(256,255046177048793809618980880415),(258,52896408282395678191190056),(260,1139543211977056444),(261,314470925342952964936547246105),(264,21925022533379590251780488587443906329031113580584),(270,9445872500154771898583),(276,79167588868105),(277,5111761501465224958596606862622853),(279,59243416400319521383055493),(299,3209981193195327004680),(301,4169450606598088523824),(303,1062190940680626183650712690708),(306,12618536826695666352150),(307,72846340749789057327202344),(310,90718635196456),(311,125905154768936),(312,8892362086603686486152),(313,125905692565556),(314,125905155432500),(316,1026915284114505769),(320,123710025162956),(323,69952732903825852033677450749531201561),(326,886453928013460628651850924038),(328,34155954870281757134102548),(329,100617059360808),(330,96218475716648),(331,127005338427432),(332,100616522227752),(333,127004801294376),(334,38387564223371075929112638),(336,819750800901324841),(337,1035927981531652137),(338,176477455179807),(339,574473698252265853157117050920),(348,4169401057655868809247),(351,55617340003327623834951720),(352,8560118009300832780328),(353,8560081975006121230376),(354,8560118003803140194344),(355,8560118009300832550952),(356,8560118009300698333224),(357,64382900876378660129677457),(358,8449577176787116400692),(360,2064485),(368,3800421132487614603289),(370,126034501461787381667758092),(371,4685936913317500477465),(372,12819341489),(376,68010047175509187411091508),(380,130302598029444),(384,596752992772136077930319257609),(385,13503521126143398363185),(386,1052357243690982083009507156015),(389,119989466688488441722937369),(390,711638566623117367),(391,1013427027905683604),(394,797231701709414441),(401,72240992360238507778736264),(415,435607954910499000600521189122061157679108),(416,97318524297256),(417,132503030849576),(420,70126220726134249444401192),(422,132503030603816),(424,508960090381336593),(425,72846230033291969760231464),(426,119996218102226233984172036),(428,103916265316404),(429,103916265185332),(430,101715899752500),(432,103366442385460),(434,101166076821556),(435,103365100077108),(436,846777896022474804),(438,60451604111452380955459609),(440,14906365357681660993574),(441,1031425479670136872),(442,8228180198765087563912),(446,423386195674996755),(447,101717107744820),(449,828752501658509364),(451,64987179224154252015337524),(452,846777895284269108),(454,1396149423549374486),(458,37480832969673354212917292),(461,855787295844065437),(465,68723436609558),(466,1085487370991141009),(473,5172611198900157805622016743637044),(474,14020088508101261893661),(476,842263300809064500),(477,139100906020916),(479,846777895552598068),(480,139100905906228),(481,139100905775156),(483,633901773564549398249499918496),(484,65288783381669163501133864),(485,549702807765541161659186462852),(493,126458132308073),(496,1720444884026351671),(501,572010485164728342),(505,123709353599129),(507,105015575683230),(508,14093884491595690663998),(511,227054990057503),(521,8412152194057900466201),(522,3579051196402100281349),(524,30226466255621554296102916),(535,65287861012938631364616325),(542,108202919607636518232317959),(544,3837386685925652897799),(550,72846340961486832418758792),(555,126451421356105),(560,589329584920166268654061821960),(567,60451604151988624281796633),(569,1589821251701121029),(572,1950081180317679633),(573,1148538315798208669),(577,9335137999664482885833),(578,132506789158952),(580,14967087313),(581,13208377720165559361615),(584,9408924968810615922841),(586,224306412503116),(588,1860043275114045481),(598,1819630178901876765),(600,126034501605920164077404172),(602,8781663607213298098318),(603,8892371076208741384232),(604,4103510000577356596779294784278745861729910825),(605,2292093043198753985496359578574870),(607,9445872508401713111253),(608,9445881507353623863456),(609,65289410679057909309022260),(611,188022327468054),(613,117111478493317),(614,31435023117833409453522952),(615,1612345848116158543),(617,99136086636478846428848196),(619,31435871731111196889497625),(620,7933005276386017091636),(624,86869942132761),(626,3837359664329499680776),(630,72241841050081336164081814),(645,33853243727977340482420752),(646,33853465129440271045066768),(647,631415917375805841116434145332),(651,3579082725447514112020),(653,572013781551865897),(654,572019281995571231),(657,210015244574767),(665,8855446084306689687696),(667,132506789388328),(671,128108608659496),(681,119998505633616958197014537),(683,4685981954812741754935),(685,128108474212392),(697,2089062),(698,1135039063399112893),(702,128108608430120),(704,69823015346198),(705,101717106917416),(707,1080992019110232105),(710,628940642055373859503874424974),(711,1044961020785098792),(714,1139543211641372845),(722,72846230253995293899169938),(723,1736829),(724,1080992019110461481),(726,8560320691623687143476),(728,959370087005102132),(731,1139540462795194525),(739,544757999964808004970444734489),(742,77379554481075717401731229),(743,1135030266232471708),(744,572010485164466207),(745,1585320401457192977),(749,132503634845736),(758,1153060607592996916),(760,571987391997591569),(769,574473699359210129510244614277),(774,959367336950964276),(778,4685981958111746252841),(780,110510112833552),(783,12987079838376689000521),(785,8892375604549931081892),(788,1139511322648936488),(791,13577312602188096708653),(793,6491064353745382225088369920253958),(796,13577312605488242499601),(803,8597155632979574562964),(808,49185310210178036726575789556455833641),(812,314466089123107125559617069076),(815,72845344589571485041041544),(817,72845750584600684364242984),(828,125351909728297),(831,4685981954811802279998),(834,631416521322206814367288270989),(838,4685936918815461417022),(842,572013784035090505),(853,33853944789827131569438764),(856,1062976521021718568),(863,1080994217999040589),(871,1013428127953821748),(877,8301967182756440096913),(898,2089014),(899,1139511871331835956),(912,116558836572190),(934,1819630175479250973),(935,175930249420817),(939,38387453524891684802379814),(951,139103053717710),(953,279256163923689480),(954,3449113),(956,222652312633348),(958,224851335888900),(959,31435023117833409453539336),(960,1878051627853185044),(965,3800421132487614603286),(969,3318031),(970,67962582286406772106685809587392741382),(972,3547409),(973,216057927548972),(975,1585336894333083677),(976,1031445275242176564),(981,111225344864159682825822285),(983,3514649),(984,3547417),(993,7969961825925885845636),(994,3514655),(995,3547423),(1003,4612122915424159653917),(1004,31434764813871285134458897),(1006,3547433),(1009,217707194990636),(1011,222105241501740),(1012,224854020571180),(1013,222657145061452),(1016,70125667467947569279205511),(1024,279245718563242001),(1025,231451358846998),(1028,3547447),(1031,37478951172067865758367772),(1032,11843278096073809510408),(1039,3547457),(1040,3252551),(1041,111225861386506744732450857),(1050,3481929),(1055,217709342736460),(1057,100615582834820),(1059,197370860462102),(1060,572008833883758614),(1063,2793793),(1064,29319587378408007435190284),(1066,222105442828317),(1067,4685936918815998140441),(1073,9335137994716411568180),(1074,140202833862860),(1082,563003285104361501),(1087,3449191),(1088,3481959),(1093,37783101155903134801010710),(1102,3481969),(1104,8302039252997680701599),(1107,1139534415280119956),(1115,77078356133923176916386005),(1125,125354527137816),(1128,77078356138423477672861748),(1138,4685864846374794895368),(1139,9445881516149313994911),(1141,108202661339699891323461673),(1144,124830076656737784900608025),(1149,977365238222061640),(1151,1148557009375428669),(1152,3320765255823988760617),(1154,3416405),(1156,138552828133500),(1159,314466089934835922396606816260),(1164,596749970605233053198351302801),(1169,175925887426591),(1172,34155954870293305093595158),(1175,2892057),(1178,3468379737509561810952),(1179,3579060201952221798408),(1181,3383639),(1183,3383607),(1184,2287643984011888607240),(1185,154485544902678),(1188,3416445),(1189,270242367599198228),(1191,1720444884228038718),(1194,5571380628855558709256),(1197,15237834846637885743191),(1199,423386198627786759),(1200,3383679),(1202,12102005474083973177412),(1203,1013428127551529110),(1205,972894630990356532),(1206,12618144960200965808201),(1207,119307279958088),(1208,119302649348120),(1211,990910679572750388),(1212,1153060609002799277),(1215,148989866000460),(1217,70125556787483129102409863),(1218,4685981958111478136912),(1222,3514721),(1225,72845455382635813050351751),(1227,101715093651496),(1229,210015244501047),(1232,176475777458214),(1235,8301994212603360124980),(1236,67101249760377172994998414),(1237,163281637924902),(1239,34155733401252737667211269),(1240,31133049867798943398961183),(1242,84122639433780),(1244,3320765255823988736044),(1245,959370087072161844),(1246,33249297426092078395867158),(1247,968384434159108228),(1249,62870046294216368882516103),(1257,9445872508949925167261),(1258,1153060607123234868),(1260,1139527816062410804),(1262,572017632124321840),(1265,8449622213886123122823),(1267,3383655),(1269,9335137992517187469517),(1270,1148557008301629628),(1271,77380661308242536426627225),(1272,1445725306958438462),(1273,3210062261837581508633),(1275,170432825581606),(1276,3800452665382795722812),(1277,34088887443494),(1278,69823015346214),(1280,2629929),(1287,4685981958111276752969),(1290,3449161),(1299,139100905914420),(1300,3449129),(1301,227057674731575),(1304,391843406231576596),(1307,1139531116677685405),(1309,175930383720496),(1311,194072325898302),(1312,572010484359217183),(1313,69825498578975),(1314,628940642055360348704992313486),(1315,2810167),(1316,1139511871331786804),(1318,188570405363750),(1320,436900847075967036),(1321,1585329197751697481),(1322,77078319244940828349309135),(1325,1819630175009447965),(1329,218254266122244),(1330,1585329197751574557),(1332,1585320400316342301),(1333,31435650392705809278074888),(1334,99135717629532080812924953),(1335,103915527053364),(1336,175930383654953),(1338,1139527817203261593),(1339,1441221707330674705),(1340,176480139534374),(1341,101166680801332),(1344,103912372101158),(1348,3579082725447514095624),(1349,515044718533180521813973803150),(1351,1819630179841343532),(1352,31433842382078812268707848),(1353,391851652166107144),(1355,132503634845841),(1356,1261038134985170951),(1357,279249566853939220),(1358,1396163716931960863),(1359,2515249074903823188994761794166790),(1360,122414069741441198682423302),(1362,1139536611417161780),(1363,270242367599198216),(1365,70125556787483128968192145),(1369,716158662482231443),(1372,8302025743298309906577),(1374,4868332964281059952614886513688712),(1375,9334881253798960111668),(1377,69824827285535),(1378,66196547783641049131622548),(1380,990909029164458036),(1383,1720444883154165815),(1386,1085493418036633764),(1394,7822122132367738052740),(1395,1153060604707446836),(1398,1860056472676524126),(1400,38387564200851427920756767),(1402,314466089861098488447522545689),(1403,1819630178901917751),(1405,38387490413869084560539692),(1408,38387564205347329960124464),(1411,11806479219254102401053),(1412,77078356079871730688172084),(1414,77379554463065167451390111),(1418,1153060609002873020),(1419,972894630654976052),(1420,68010268680586249578455185),(1422,1139543212245459108),(1424,62871559003799304453374097),(1429,8301967165713808564359),(1432,10920981455022487576612),(1434,1499262),(1435,71939277553794800009076881),(1437,72846304040972138493051015),(1438,65289410679057909711839367),(1442,968391031027605556),(1444,4685968444013859799102),(1445,103366442131508),(1447,3579051193653321211912),(1448,1787959290313760772),(1450,4685981958661636284457),(1451,1720444883154198590),(1452,15054128493344745832477),(1453,2064469),(1454,712789),(1457,175929444237353),(1460,968361341596360756),(1461,139103053660317),(1462,222854899623069639660422750229),(1463,693273625967052098187840380953),(1464,235851754471504),(1465,1736791),(1467,572010485097603134),(1468,1396149973036507155),(1469,108313439338637),(1470,1585336894333083733),(1474,1867861),(1475,1867988),(1476,29058646076),(1480,1761382),(1481,118206023737455),(1483,1153060607123636412),(1485,1761334),(1486,122609976574111),(1487,1823973793681547270),(1493,1761406),(1495,1585329197751640141),(1498,67103352950436193197244548),(1499,227053312335894),(1501,72846488539946319787450513),(1502,564567156693426008649184288820),(1504,10470006845),(1506,1867901),(1507,210015244132399),(1508,153941627314184),(1509,140202699489439),(1510,1396146124343336982),(1512,175924880678941),(1513,2515249074903823188992562502352900),(1517,1720568580225638479),(1518,175930384293947),(1519,25389360799404313821626372),(1520,108312969494662),(1521,1261117849578184724),(1522,175930249535519),(1523,99135754568056224505602065),(1524,132505782591689),(1526,8412688192242478907524),(1528,1139527816867717172),(1529,1396146123605008409),(1531,1148557009375043636),(1536,222105241526313),(1539,238052791263291),(1542,8412688192242478899252),(1543,563009333223620637),(1544,1736805),(1545,7933005262641651941521),(1546,704566),(1547,69825297104956),(1550,279245718563225617),(1551,170432825581590),(1555,1824027674583752780),(1556,1783495277937418316),(1560,436900847075950640),(1562,31433842382079911780335624),(1564,8855446076609772716231),(1565,1585335794821480477),(1567,981902929958609095),(1568,139653278580861),(1569,571991241227894806),(1570,117107988676660),(1573,72846340893919642727358599),(1574,572019281995685929),(1575,227061969379350),(1578,13023869716791220813832),(1579,3800308532600855928854),(1583,572019281995743280),(1585,1148557009375371469),(1587,959367887377899572),(1591,1030000267533312860022070517782),(1592,96718234938697844852711453),(1594,1067478469435760772),(1595,12101960372664677203976),(1599,108203546837467422882717769),(1603,72846562295392469364818062),(1608,446467747392697617418281968272941722968134),(1610,9335065929974743072916),(1611,3800421132487614472212),(1612,436899197472710678),(1614,1860043277261791305),(1615,13577312604388730871825),(1616,4169450606599229636625),(1618,65288783377165563873861684),(1619,14093884491596093440062),(1620,995348850271772694),(1621,1585335794821341257),(1625,1085495068914458676),(1627,227055460081686),(1631,1842020078028251140),(1632,70126220906301878401376392),(1636,34155954870289455863029782),(1637,227054990180374),(1639,38387564205347329960124424),(1641,77380144848956865694474416),(1643,563003285842878486),(1645,120960776315013),(1646,3579051193653321211926),(1648,175925551824927),(1649,12544222866020157857817),(1650,436896997912944662),(1651,9445881516150320652447),(1652,77380661294709194334920854),(1653,436899747228737567),(1654,1013430876732858420),(1655,77380144799411771899830473),(1657,77077913344508114605678737),(1659,62569327548896197049720968),(1664,1031445275242299525),(1666,9445881514501254660255),(1669,1139543212447015076),(1670,1139534415213011077),(1674,65289410566464070132859025),(1678,34088887443478),(1679,175926021529617),(1680,1139534415078727881),(1681,210015244632119),(1682,1720444884228038711),(1683,8449622214436684669076),(1684,1080994217999245484),(1685,463910897484767239),(1687,1261048029516054545),(1688,572013783833567273),(1689,3837107434709196111889),(1690,2250709958520020836358),(1692,1139528917520589001),(1700,1148541614803345562),(1703,572019281391706153),(1704,8560262142083443753095),(1705,13577312605488242302993),(1708,13577312605488242360361),(1709,15680241429891399680048),(1710,170434436251703),(1712,564565947324812459414817767476),(1714,1783457341564633129),(1716,77380661380308926490812592),(1718,1049465172316979241),(1720,121510330744989),(1723,1585320401323089951),(1724,990910129816936500),(1734,7969880750134456926341),(1740,77077913128300693647663156),(1741,1144046262788145329),(1743,1153060607593242676),(1747,959351393092788276),(1748,123709689569481),(1749,1396163717401862169),(1750,1860034479021023257),(1751,1062975420436095028),(1753,986407079945412756),(1757,69218862224589580804358277),(1758,4685968447862754230310),(1759,990910679572701236),(1761,968391031362986036),(1762,117111142907997),(1764,69824827088921),(1765,4685968447312595968073),(1767,163286000001062),(1768,9335065929424986906676),(1772,101717040627753),(1774,70126147101307335622295604),(1775,1585320401322975249),(1778,8191327264458080379030),(1779,29319845718411576177057817),(1781,572010484828921881),(1783,1139534415078301844),(1784,9445746396616225054880),(1787,77380144799410671918325920),(1788,7139687984254038407608435348652036),(1789,49185168203596018723410627093334376484),(1790,9335137996365679403184),(1795,1139534415078695060),(1796,38387564200849228763365438),(1798,1153060607525888052),(1800,1540278906014343187),(1803,572010482681241625),(1805,3579082721599223398417),(1809,1013430326977044532),(1810,1396163716931960851),(1818,572010484359159839),(1819,1139534415213011140),(1821,279256165937184790),(1822,4685981934469159133206),(1827,38386900045993434027507756),(1830,193520556818509),(1831,119311306506264),(1832,69825498677279),(1834,38387564200851427920691238),(1835,1585329197751697425),(1838,1261038134314082312),(1839,119696643221686663911120925),(1840,99135754568063921825587268),(1842,1085494519158644788),(1846,1441221703438245905),(1847,4219246330294658315468693994274948),(1848,16980295892),(1849,990909029500002437),(1851,959370087072210996),(1856,1441220602986995729),(1864,4612091385279905505326),(1865,14610393324560448962604),(1867,1860056472676524094),(1871,99135754586074471641694213),(1873,123709890928846),(1875,1585320400853246025),(1876,106390158108042179981795401),(1879,69826370830391),(1880,122414069660383002459521028),(1881,2693494877130267500564),(1888,10920940921525658525704),(1889,99135754491495030840434713),(1891,13577312604388730732585),(1892,1441214007326769193),(1893,479136349937730977004430252034515147997188),(1894,118207768879236),(1895,76776124679011271674404916),(1899,222109872152620),(1904,959370085729984564),(1906,77077913344508114606137545),(1908,1441220607818833937),(1910,9335137994716411928752),(1911,1139511321576022068),(1913,99139185689483229163495449),(1914,4685909891718528180241),(1916,59847953106111429574983815),(1917,175930383761463),(1919,9961593115210722435078),(1926,807160482324201356930176049158),(1927,1441203012210237461),(1929,1585335794821365789),(1930,222105577119788),(1932,631425893006340742445142319156),(1934,812120101421570639296444309529),(1936,38387195238940657974698025),(1939,631425893485965109304874926132),(1940,2695441),(1943,855785096552194183),(1948,77380587534779238957228164),(1950,105015642783903),(1953,1540284404982276118),(1955,154489773064237),(1958,227057674862647),(1959,1441220607818932253),(1960,4169428084752130891798),(1961,15200535985588822810646),(1967,68010047175525681025196180),(1968,85772108210197),(1969,87421443301508),(1970,123709689569425),(1971,123710025072799),(1973,77380144848943670346776751),(1977,563003285842878534),(1979,1585320400987480137),(1980,13208377720715449131055),(1994,1499238),(1995,139103322218702),(2002,1261055726500126740),(2006,1085494517682479270),(2009,86867257516055),(2014,132506789404744),(2015,72845455265533977341075592),(2019,1085497268072390820),(2021,77379554481080115649912991),(2032,860210070494019601),(2038,9335083938325132976273),(2044,1261048029516038161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745295 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247c02180bf1225 0x12e41718b62817f 0x179c40c889b0dfa 0x246c50782870d8e) (w 0x333c19c863f0e5e 0x2a9a063c67d00f6 0x23541418a9b1a6a 0xf6410589d90976)) (q (w 0x31c47b8dd902da 0x247c013890d0a72 0x2334023890300f6 0x2fc48e833900d6) (w 0x246a063c0030046 0x2d8c3938819050e 0x31c49089ed073a 0x2fc48e83390cfa))) (q (q (w 0x18fc01180431226 0x233402389030a72 0x247c013890d00d6 0xeec58a40238006) (w 0x5bc46640278006 0x1ae1dc82d48087 0x5341b3839d0a35 0xec428d40bf8006)) (q (w 0x1c3c2448de4818f 0x35c405f86470c92 0x36f436280c711aa 0x1cb448d82850cea) (w 0x1740a689031d9a 0xb345a28d7907b2 0x2fe00180230ac6 0x247433e8b551721)))) (q (q (q (w 0x243402e80bf1206 0x1d2c30d87670086 0x235205fc0230e66 0x246c36780e9818e) (w 0xc011872d1226 0x2fe05f8043121a 0x3efc07cc65f0749 0x26a4522858d03b6)) (q (w 0x19441cd413f847e 0x11541938a970cce 0x39940a384ed06ea 0x199a0c0c0030d06) (w 0xa7c7df840b12ca 0xd64537864f0dc2 0x240c068813f0302 0x2f4022823f00ba))) (q (q (w 0xc341814d1566 0xc13a8dba8303 0x115409889f6830f 0x4c61b5814709da) (w 0x102c33384f118ed 0x1b8414f8fbf055a 0xd6453784010c9e 0x1a0c0c08131073a)) (q (w 0x240c1ec874b06d6 0x34022823f00ba 0x53455980bd030e 0x1cdc76340458006) (w 0x19f42818ea91d92 0x246c46a8045123a 0x22744c68f211876 0x207c40487dd142a))))) (q (q (q (q (w 0x240c46e88c702b6 0x22fc45c88bb117a 0xf645678ef51092 0x8c02e8ac30bbe) (w 0x3d9c7d98558808b 0x91c2de86350baa 0xa1452680e90ada 0x240c1ec891b0872)) (q (w 0xc711849d0a2a 0x94c34f8fc681d3 0xec419b87d9181e 0x291438581908263) (w 0x231c06c80211232 0x18ec31a858b0262 0x42c46e82411ece 0x39941f988d50762))) (q (q (w 0x8c3a5836b01d2 0x145402e890307b2 0x5346938e23093a 0xc02289130ada) (w 0x6fc6d780a081d3 0x1604607815b0d3e 0x1740a680e7066e 0x28600180230762)) (q (w 0x8438581910b19 0x162c05088c701b2 0x3d9c595863b0c6a 0xec408588dd0482) (w 0x246c73283f311aa 0x8c28a80e90cea 0x388c24e874b06d6 0x244c2b6814d1a4e)))) (q (q (q (w 0xc02e8903008a 0x91c2de8df08043 0x28446340e78ada 0x37c431d858b1eca) (w 0x23741208f671656 0x39c46a83b10216 0x1d2c39980210eca 0x349c711849d0046)) (q (w 0x114489856d029a 0x233402180bf0006 0x1ac42ba864e8043 0x9bc01187330a7e) (w 0x3e41d940438006 0x3d8c559800d00fe 0x8e40a68d9900ea 0x8aa022c00308f6))) (q (q (w 0x1ca44864075885a 0x3ddc480840680ff 0x20544368e4d17ca 0x244c1ff85e119ae) (w 0x2352050c3d702ea 0x3d9458c891d160e 0x15b468f88c7012e 0xf5c15280031c46)) (q (w 0x284025892110ca 0x534011805d1206 0xcdc01f40a18006 0x27ea05fc50500f2) (w 0x19d407e40e7850a 0x4144dc40e98872 0x2054456883117a2 0x39c1ea83cf01d2)))))) (q (q (q (q (q (w 0xec40328f730bba 0x2fc463804511aa 0x15cc49086750872 0x24844818023008b) (w 0x17448980a111ba 0x2ac61c8ef880cb 0x1a1453782a31386 0x193a055c00319d2)) (q (w 0x1844165842906b2 0x6f400680ab1796 0x17c0c38f631566 0x2fc01f8587118e) (w 0x1dac0a6836b0caa 0x21d446a82390e66 0x244c02e89030a06 0xc48e83390046))) (q (q (w 0x237449080650ae6 0x1e4408403f8142 0x19619c867d1dd2 0x3d8c0d6827500e9) (w 0x27bc27787590db6 0x231c7b28ca501b2 0xa142c3845b00ca 0x240c01187330caa)) (q (w 0x24747b3856d00ba 0xfcc59588d5015e 0x388c0a6804b093a 0x237401f85730006) (w 0x248403f854d0142 0x86466802102de 0x4f4287810f025d 0x90c30281530b7a)))) (q (q (q (w 0x5d4664403f8006 0x10b4046822e80bb 0x1dc16a8081001a 0x54c5b483b90476) (w 0x196001853704de 0x2e2203ac14106c9 0x2f9c53588390e6a 0x14147fc8bdf003e)) (q (w 0x237403288c7039a 0x8c3a5853902ca 0x240c69588d507b2 0x84023872d1236) (w 0x30446e40778006 0xebc032898d117e 0x34740e688071012 0x1dc0d483a3183e))) (q (q (w 0x1cb448d80471206 0xf6401080230e96 0x3a4203bc00311aa 0x2065ab84031956) (w 0x258440e8879060a 0x1ebc3d8893f13ce 0xf6403b87a70f5a 0x240c396891b0d2a)) (q (w 0x1de00180470046 0x64196879b019d 0x1e6451d8bdd0e9e 0x195c6914019903e) (w 0x6441c88bf08d6 0x14147fc8bdf003e 0x237403288c7039a 0x1d2c29c816502d2))))) (q (q (q (q (w 0x240c396891b0d2a 0x235402380210046 0xc3200cc00300ee 0x240c0e6846700ca) (w 0x1d2c39680470042 0x640d4401f8006 0x235403b801f0042 0x21e429180808033)) (q (w 0x1ebc3d88961103a 0x5f200fc6950f4e 0x167c1d886590242 0xf643b3801f0032) (w 0x11c01089030e66 0x8c3a5872d1236 0xd4a00cc0031226 0xc02f81cd069a))) (q (q (w 0x247400c8baa80cb 0x22fc60381ea8033 0x26144a786a50bb2 0x115c48d829d18be) (w 0xf6439685030cfe 0x11c48180190046 0x665d580031226 0x193434f81990e71)) (q (w 0x160430d802302ca 0x305c36888171292 0x14dc1ec8eaf0806 0x8c1d8802104de) (w 0x246c00c86cf11aa 0xc486891d0e5a 0x3aba03bc90d1756 0x235401183b11726)))) (q (q (q (w 0x645d580030d9e 0x1200cc077121a 0x28c4083895f00e2 0x1c600185e1126e) (w 0x1c446e83011525 0x14e446a81531b66 0x5b40cf854d0aee 0x1c600189131206)) (q (w 0x6a402c8f471371 0x135c13e828900ca 0x5b46728cd70746 0x1ce2032c9030872) (w 0x207c4a4833f05ba 0x3c4c43a887910de 0x4c0d28467022e 0x167c0b683a30352))) (q (q (w 0x32ac35540778762 0x3d1c4a488790e72 0x19403b87a90f62 0x10e4038859f0762) (w 0x18fc48e87271236 0x339466b8deb1242 0x8400c816d0046 0xc48980471206)) (q (w 0x21b46558c9080cb 0x10e44948ccb1062 0x1c9c28184571236 0x18fc6f5892100ca) (w 0x5b448180230a72 0x244c01080470032 0xc03a40658006 0xe74562830080e3))))))) (q (q (q (q (q (q (w 0x20543d384030352 0xf6446e8bb7047a 0xc0a9816d1586 0xf5c4a18d2e80eb) (w 0x37467988dd118e 0x16f403a892110ca 0xb5203ac16d1206 0x12746a481e31966)) (q (w 0x21940088ce71d46 0xf5c49088dd0ec2 0x1de00183cd07b2 0x5b403a8bc11a39) (w 0x8402380190046 0x14dc137862300ee 0x154a03ac00300ca 0x6a43f18dab148e))) (q (q (w 0x2edc68e87a7075e 0xd9a03bc16d0746 0xfa040c00302a6 0x2041ce846f1eca) (w 0x1dc1eb88dd08f6 0x194137802311aa 0x135c14482e71242 0x115c00c80210872)) (q (w 0x11c4818075123a 0xb9201fc0031236 0xcd41da86a703e6 0x2e7c3e687e704c6) (w 0x31bc4a48c970242 0x135c144803f0762 0x115c48d84410872 0x247402389030c7e)))) (q (q (q (w 0x5b401180750746 0xfe00180210032 0x141c19e86c51ab5 0x6a446386670f5a) (w 0xb0c02f810f009e 0x3b8417685ad0536 0x163c34f84bd0d82 0xfc29f86b10086)) (q (w 0x240c13780230e66 0x64010804702da 0x660018075123a 0x389470884c71e19) (w 0xfe0b6882114c6 0x25040d58dcf0341 0x1ec1428675003e 0x18fc5c8800307b2))) (q (q (w 0x1b3c48989030046 0xc0108019008e 0x2eaa00fc8d51756 0x7c00c8023018e) (w 0x7e4868b91121a 0x6417081bb1235 0x11c010801f1206 0x1b147a640438006)) (q (w 0x5b40d484610f4e 0x19245dd404f87b2 0x54c1b2854918ce 0x231c29680030d06) (w 0xdac1ec8dd91002 0x24842de816d033e 0x246c02189130e4e 0x64010801f05c2))))) (q (q (q (q (w 0x19600180471206 0x38f47b2839d1589 0x1d9440085cd118e 0x5b4399874b07b2) (w 0x237411e85bd02a6 0x247403d833904ae 0xb8448d81b10006 0x10c489804b00ca)) (q (w 0x8400f802302a6 0xc02389030032 0x1a0c03d804e8087 0x8400f82e11236) (w 0xc02389030032 0x7c170891b0362 0x11c48180190042 0x222c48e404f8006))) (q (q (w 0x5b402188d5009e 0x640238903003e 0x6600180210046 0xb0416282e91e5d) (w 0x7e00182990b06 0xdcc023817b1205 0x16c41ce892106fe 0x5343958731121a)) (q (w 0x86001801911ee 0x84489856d1ebd 0xe741bf810b11ba 0x1cc448689210b62) (w 0x6447b814d0e56 0xafa010c003119a 0x247423780a705d2 0x10e400f86690a6e)))) (q (q (q (w 0x154486839d001a 0x160c398817f00e2 0x246c023890304de 0x8400c88f70e5e) (w 0x6460a401f8006 0x50c1a280d28087 0x9455980b31e7a 0x23540ad823b02a6)) (q (w 0x13449a836d0d8a 0x19d43a585df1b96 0x24dc46e861b0a9a 0x23dc397891b0872) (w 0x7c03d80430032 0xc01080471206 0x248400c8704809b 0x32fc3bf404d809a))) (q (q (w 0xce41488503135e 0x16424a804d123a 0x1ec0118f7309ca 0x10e4010801f0cea) (w 0x246c02389030086 0xc00c88f70e5e 0x16f43d083ca809b 0x3d9c4aa8003047a)) (q (w 0x54c012804b1e7a 0x7c03d872f1236 0x8402380431206 0x134489801911ee) (w 0x78c24e40258006 0xcdc0338e80809f 0x1b6c02740558cea 0x13e7b382430462)))))) (q (q (q (q (q (w 0x25242d184a50e71 0x1ea42f585e70a1a 0x1660d489350efe 0x13e79e804f05a9) (w 0x4047518d010145 0x2a2c17a80d101b2 0x13c139834b06ce 0x23dc023804b1232)) (q (w 0x14b4010819f0032 0x29b2025c0030486 0x25b4267806d0822 0x24ec4f388350ef2) (w 0x1e9c3d683d31802 0x6ac3b98eb3099a 0x5840b5804b022a 0x154463805902b6))) (q (q (w 0x237401288d50762 0x8c29c863f11ca 0x8400f867500f6 0x11c48180430872) (w 0x6447b872f1236 0xc37b804d1226 0x12e00c88f7166a 0x237412981671521)) (q (w 0x23540a9802506ce 0x20645b18f4f073a 0x12c48e8339050e 0x1ec01185390c7e) (w 0x246c481801f0cea 0x10c00c88f70e5e 0x660018021008e 0x233200fc00301d9)))) (q (q (q (w 0x942010c003132e 0x312c2ed805700a6 0xb2416282a7093a 0x1cb404e8ad500b6) (w 0x56429b826f026e 0xa9a011c5690006 0x3772012c00d0122 0x640ac85cf0046)) (q (w 0xc30d853704de 0x24340108163119a 0x157407a85328047 0x16c164818d091e) (w 0x27426c8127004a 0x9bc1c1872d0ab6 0xd82021c5690006 0x2141628295144e))) (q (q (w 0xa5c51340478006 0x940488149058a 0xc1c18047001a 0x140c2cc8e08808f) (w 0x247446a890307b2 0x246c48388f71242 0x2afc02180470a7e 0x841378019123e)) (q (w 0x186c0118769121a 0x642d340238006 0x241a011c0230087 0x14fc023404b96b6) (w 0x24343948022809b 0x640254023919a 0x5141e183668097 0x14e0708a5a809f))))) (q (q (q (q (w 0x39402ac5f1118d 0xc58e82751d9a 0x30fc095811280af 0x14ac138848f137e) (w 0x1a3c2b486af0132 0xd741ac8ecd00aa 0x246c1428b1d04ea 0x15600189210e5a)) (q (w 0x14a027c003009d 0x1e0202cc81f131a 0x14c3f5886f081a 0xf645bb859914b6) (w 0x19608a8a7900b7 0x2a04033c00306cd 0x13c46a868d00ca 0xa1400c890707b2))) (q (q (w 0x162c728404f9206 0x4fa038c74700db 0x2f406885cb173a 0x23745b4800d0e8e) (w 0x3b341ac86af00e2 0x6d4463804f04ea 0x1cb448d82850cea 0x23dc49083d91206)) (q (w 0x13e425840718006 0xe5443781f1081a 0x29c402d83a10fd6 0x3bec52d8bd100a6) (w 0x14e1ec8b770b32 0x263415880e106e1 0x206440e893f1452 0x23543468053102a)))) (q (q (q (w 0x19d4027825300e2 0x1cb4481891b050a 0x23dc49083d900aa 0x18fc0258733120e) (w 0x15637b80230032 0x1e419b8c551bbd 0x156394805480b7 0xa14490814500ad)) (q (w 0xc394872d1236 0x123c1c489be80af 0x27f404c852b073a 0x15a430d821504a2) (w 0x268473640718006 0x1c446e823f118e 0x246c1c3828500ae 0x2484396827507b2))) (q (q (w 0x10c48f8729163a 0x1c1a02bc0030d1e 0x28a46fd40718006 0x231c7668819047e) (w 0x9d4029806511ba 0x1a34728805b04a6 0x18fc1428675009e 0xf6439989030dee)) (q (w 0x241c2cc87291242 0xc03888d50032 0x23dc02b804b1722 0x2334486802300aa) (w 0x1cb4626891a8097 0x23dc0118bab123a 0xb12011c04b121a 0x645b9404b852a)))))))) (q (q (q (q (q (q (q (w 0xf0c3a340238046 0xa145ed8302809f 0x28ec600837107c2 0xc2f64053912a) (w 0xac18b806a80ab 0x6c59b80d919ee 0x172c0a8823b187e 0x26c1378a3716d6)) (q (w 0xce4029402b8006 0x2df45b740539476 0x10c685891e80af 0xc48e826f0a6e) (w 0x247c357804e80b7 0x64483858b0b2e 0x2db460e404f8006 0x2c52032c5011002))) (q (q (w 0x30fc06c84ef0e12 0x231c7f6803d1642 0x189c2ea85e300ca 0x24841ec8b770c42) (w 0x2fa400c89070e52 0xc1e186af0b6e 0x2a6408d8370807b 0x207c40487b11476)) (q (w 0xa1401e887908e6 0x2374483872d1236 0x6439489210ba2 0x258440e8052807b) (w 0x309c3d387af127e 0x188430f8ea700ae 0x266c78e8c2880a7 0x46c1b88a630556)))) (q (q (q (w 0x285451d8b791532 0x207c40487b112c2 0x21e4436887108e6 0xf6401e890300a6) (w 0x24343948a491242 0x13c0218b5d123e 0x247400c89071bb2 0x8c0cf88f700b6)) (q (w 0x2c7448f403d8006 0x64483826f0e3a 0x292027c003123a 0xe3c08481d500de) (w 0x21445a78cdd03a6 0x178c28584a70942 0x16642e886210c4e 0x14e1ec8c1d16ee))) (q (q (w 0x1ec452d8b791d61 0x21e4239881f1012 0xf6422f804f00a6 0x13e00c89070b32) (w 0x2f1c3f18b51183d 0x22f41d683a11476 0x97c32c881d100e 0x241c0278903082a)) (q (w 0x2d7403f404f8032 0x14e4908019120e 0xf446a8f61009e 0x644838023033e) (w 0x15448f403d91ee 0x1d2c3b4858b0b2e 0x13e00c89070c36 0x1547f68b9d0055))))) (q (q (q (q (w 0xd4446e88c716b6 0x1d2c3b4804f0ba2 0x37ac486861b0dee 0xae00c890707b2) (w 0x2ebc671884f18e1 0x5a403e8473002e 0x16640d281ab02be 0x21e45d78c70802f)) (q (w 0x5c3d787b1103a 0x5c27b867e802f 0x23547b0859906a2 0x67c1ec8b770056) (w 0x14c22f8019120e 0x5e01188f7007a 0x2de41fc81351bf1 0x24fc4b08775131a))) (q (q (w 0x205440c881d0072 0x376451d8b77077e 0x64483833907b2 0x23dc011819f007a) (w 0x247c1e1802b8006 0x14c0218003002e 0x4d4532841880ab 0x1dd44c683f919c6)) (q (w 0x206440e8961120a 0x28ec5bb8815102e 0x18fc029833907b2 0x5c02a88d508be) (w 0x241c01188f7007a 0x38d45d540178032 0x240c28188f711ba 0x2d74486803d002e)))) (q (q (q (w 0x2eaa02ac019120e 0x241c5ae890d009e 0x2b40cb404f8032 0xb5406b8205157a) (w 0xedc203838b064e 0x203457b862f1e2a 0x2d443bc81510476 0x231c02f846502be)) (q (w 0x2a240d281a70a76 0x67c2bc86f71c36 0x7b448f85030c36 0x11cc5ae890d16d2) (w 0x1ec440f8019120e 0x2274437890510f2 0xc4818a5310e6 0xf0c02a804f03ee))) (q (q (w 0xf400b86f711ee 0xc137891f0046 0x1de440f84ac809f 0x294c034815f10f2) (w 0x166420a8a890a2e 0x67c02788d51ec2 0x23dc00c89070046 0xf400b89030a06)) (q (w 0xf0c0158baa809f 0x241c5ae890d123e 0xae001804f0032 0xac46a8f610295) (w 0x240c47b8019120e 0x67c027803d002e 0x64483871d0046 0x640198368802f)))))) (q (q (q (q (q (w 0x6448340238006 0xce00183648057 0x54a01ec00306d1 0xc09c404f8006) (w 0x15e001814080ab 0x55202dc00306b5 0xc1ae405f8006 0x1ae00183c280cb)) (q (w 0x25da038c0030781 0xc4da40758006 0x1f60018b1680ef 0x2b9a040c0031689) (w 0xc53d408d8006 0x28600181ca8137 0x2da2051c003144d 0xc5fb40a58006))) (q (q (w 0x2ae0018bbc814f 0x203a056c0031819 0xc4b540b38006 0x160018004817b) (w 0x104a05fc00317bd 0xc26140c18006 0x33e0018b4a818f 0x369a069c0031ac1)) (q (w 0xc6e140d78006 0x3760018d7881b3 0x3832072c00310c5 0xc4ea40e78006) (w 0x3b60018eee81d3 0x3c9a07ac00311a1 0xc78c40f98006 0x406001812481fb)))) (q (q (q (w 0x367a082c0031611 0xc73b41098006 0x46e0018dbe8227 0x26ea092c0031591) (w 0xc55241278006 0x4be0018c448257 0x2fc2098c0031d95 0xc76741358006)) (q (w 0x4e6001860c826f 0x276209ec003134d 0xc6e8413f8006 0x50e0018e228283) (w 0xdfa0a2c00319d9 0xc65241478006 0x52e001814c8293 0xbc20a6c003029d))) (q (q (w 0xc043414f8006 0x546001826e810f 0x9b20a9c003132d 0xc2c141558006) (w 0x57e001838282b3 0x18a20b0c0030b61 0xc133416b8006 0xe00181b282df)) (q (w 0x57c2ad89e30049 0x12a0bdc15102a6 0x8c01280a3010a 0x8e0a8815302be) (w 0xb52012c0b7123d 0x9c18b80550256 0x1d8c77684830b4a 0x14b41e3404b9226))))) (q (q (q (q (w 0x2162b387630496 0xcdc03c89ab0569 0x240c33a8085118e 0xa141ec804b1226) (w 0x5c0158b5d121a 0x24744668025123e 0x12e5d5890c804b 0x14a03cc729119d)) (q (w 0x96015871d004a 0x3d8c00680550381 0x244a02acb3d018e 0x2e444864017802e) (w 0x96015802516ba 0xae0a881530099 0x200a026c163123d 0x132042c3d902ca))) (q (q (w 0xc5c16a404d8086 0x9c2418eed011a 0x12643d340278ec6 0x3947b0802717c6) (w 0x67c00c8907123e 0x10c0298b9107b2 0x960128017009a 0x64013ce711211)) (q (w 0x96012804d8086 0x14e48682e11205 0x9647b80251239 0x2c2046c17b1199) (w 0x354c463814f1d9a 0x240c3348e971132 0x1b1c2b381530046 0x2334046891b004a)))) (q (q (q (w 0x247c46683d90056 0x3e5a011c043002e 0xc9c55c824319ee 0x29dc51d8619118e) (w 0x2fcc30c81568057 0x207c4048a7719c2 0xaa046cd25117e 0xf6404688dd13e2)) (q (w 0x241c48d871d123e 0x54401280190ab6 0x92015c023002e 0x1632046c3d901e2) (w 0x43c00680d501a2 0x28dc052814d1aba 0x90c2ff85c300d6 0x235455084ac814b))) (q (q (w 0x231c04288dd014a 0x21fc53b8b79087a 0x22e440f88090f62 0x247c1ec808d117e) (w 0x246c36380230e96 0x94015890308ae 0x5e3968043002e 0x246c00b8c4d0049)) (q (w 0x2d74025804d0e5a 0x1cc447b8019120e 0x5e0218019004e 0xd2200cc519010d) (w 0x1514006803100ca 0x1b406e40238236 0x244c48688cd11ba 0x385c47c4025920e))))))) (q (q (q (q (q (q (w 0x5c5e2402791be 0x240c03480048057 0x69409681f5020e 0x248c2e88e5d0026) (w 0x28fc51588150f4e 0x23741ec81650bca 0x385c46d404391ee 0x385c46c404d91ea)) (q (w 0x94026804311e6 0x15845da40259226 0x34c5f6404381b2 0x2042b181891b1a) (w 0x2fb2026c0170296 0x39b44638c13085e 0x1cb448d8499102a 0x52c0c4804d02a6))) (q (q (w 0x241c46683d91c9e 0xda034c01711ee 0x3d8c0618155084a 0x70c0b78239047e) (w 0x274242866300aa 0x243201bc14b0ade 0x2e74021406980d2 0xb4409d8d3900ae)) (q (w 0x2fa021c017122a 0x127c0d58431001e 0x20e40b981690f62 0x17642f18a6b03ba) (w 0x231c2e3850517ce 0x2ac180840b0476 0x7b42e48a37026a 0x3e00b891f1206)))) (q (q (q (w 0x2a840d4800116a1 0x2f1c42a808b0fc6 0xb6c40487b116f2 0xf6420183a11476) (w 0x3845e388548003 0x100c51d800110f2 0x243c5e6400187b2 0x48478788550c42)) (q (w 0x263412f80e114d2 0x445f88bd1012 0x240c48e800f11aa 0xe7451d802b0086) (w 0x2e42000c3d90806 0x240c48a80578cda 0x600080170086 0x3e48f806b001d))) (q (q (w 0x29a409083551cbd 0x3a036c98d04be 0x2de403688d500ae 0x206440e893f0eea) (w 0x240c0158001102a 0x245448e83d90086 0x9403480c111ee 0x64868907002e)) (q (w 0x5c03585c90155 0x60008912801f 0x9609380cf0019 0x17e02f81550065) (w 0x92000c7310001 0x9614982990146 0x5640b58f3d06f6 0x6000890c80d3))))) (q (q (q (q (w 0x3ea042c1530391 0xf22045c1c1040e 0x60c07d800d040e 0x3740a5808b031a) (w 0xca045c1530ac6 0x2140c6818317c2 0x52c0a9808b009a 0x2e42040c8cd0102)) (q (w 0x23dc72780810c2a 0x4a2040c017122a 0x1f1c1c6821b09aa 0x2bc442388bf1012) (w 0x246c1ed86c7194e 0x22e00b83d9122a 0x33045cb871b004d 0x158430c808b0afa))) (q (q (w 0x231c06089151206 0xe7451d833514ee 0x179451588151246 0x5c46e88f702ca) (w 0x9c2818a40804f 0x9e47b83d911ba 0x12b4319892f01c1 0x1dd45bc806c8117)) (q (w 0x205440c881d127e 0x21c40b4880280db 0x12b419780e10116 0x1b61ec806d1476) (w 0x1b446a80e905a1 0x20401380431206 0x1bdc3b488f7122a 0x241c00b80010e96)))) (q (q (q (w 0x24343988913121a 0x3ac0308efe8003 0x2e14000402781de 0x55401e4001802e) (w 0xf6093812f001a 0x32021c0171229 0x15bc03a40618896 0x12543e3879480db)) (q (w 0x21744de83070516 0x19b4100868d0a0a 0x1b448182650872 0x162c2c8859d1486) (w 0xf6446a85df0a9a 0xfac00088dd02ea 0x4fc02188dd02ea 0xf2040c0010042))) (q (q (w 0x8fc0c28fbf0146 0x174c27888c70012 0x240c64e886d0c4a 0x177c0a58081006e) (w 0x233400b80010042 0x448f8b5d120e 0x215c48e80430e36 0x28c08940378002)) (q (w 0x14140bc4081896e 0x2404e88c71206 0xdc2ef891b0102 0x233400b80010042) (w 0x45ae891f120e 0x37ac021871b123a 0x27e44b740378002 0x2374042891b07be)))))) (q (q (q (q (q (w 0x210c1ce80690e5e 0x23dc076800302c2 0x2d74466890700ee 0xdc00085df123e) (w 0x1c2c16340038056 0x40401e87470112 0xf2040c4850146 0x1c4c38b80890e76)) (q (w 0x2041a18321058e 0xd34024403d890a 0x19b40068b7b06da 0x240c05685430872) (w 0x67c1bd803d0aee 0x39c402f813f122a 0x5c0ac816b0a9a 0x960ac8024801b))) (q (q (w 0xfac278858b0019 0x237412781671486 0x4fc0cf85df00d2 0x1534738802502b2) (w 0x12042a4400d8002 0x224018812f0236 0x12140408343058e 0x220401c828c8063)) (q (w 0x38442c819b0fa2 0x99405684390cda 0x162c01885771206 0x256c0c7886d0c42) (w 0x67c2ef800d02b6 0x4fc46a805f122a 0x1534738802502b2 0x3e5400b88f70002)))) (q (q (q (w 0xdc48e891f11ee 0xe00b8bc50006 0x9e2006cdeb0001 0x21c1508067059e) (w 0x3eb422485111306 0x5c2a280bd0ede 0x34c448d8fbd004b 0xde1b5845f0ade)) (q (w 0x22f2007c239001d 0x23544cd88bf00b2 0x237401b8903001e 0x1dc48e85df1586) (w 0x32a2007c00116ba 0xde0208e7302b6 0x231c09280190edd 0x58432a80ff1ada))) (q (q (w 0xdc7ca80171206 0x4e404d8279006a 0x1dc00788f7028e 0x177c48f891d119a) (w 0x5c0008b5d0006 0x6635b8102801f 0xd613c80350a91 0x19c00b85c90032)) (q (w 0xf4c6b2401980d6 0x2bd417e8a511862 0xde2ef839d0146 0xd42ef830b0b2a) (w 0x2bd46184035802e 0xf62ef8331075a 0x29445a483a11d25 0xc2c01a858b0083))))) (q (q (q (q (w 0x1f8a01ac03d0bbe 0xd4024c3dd07a6 0xc2c01b8067007a 0x662ef801911aa) (w 0x2bec3f1832913b9 0x167457a85910742 0xf42ef80410bbe 0x2354185803d0092)) (q (w 0x3e542ef8019009e 0x247448f88f70002 0xc000800f1bd6 0xac0008b5d120e) (w 0x3e04d82788007 0x86406681cf12fd 0x231c0a488dd0436 0x227424587ab0c72))) (q (q (w 0x22e445d87c710fe 0x329c1458289117e 0x177c33586c71caa 0x107424e401987b2) (w 0x94400d8cc11556 0x15f402381551ec6 0x70c0ad80191236 0x240c4b8809d038e)) (q (w 0x52c021836b16ba 0x1bdc3b484bf119a 0x4fc46a874b0006 0x5c000891f0042) (w 0x400185df0aae 0x42ef800d1a9e 0x45ae89070006 0x40417e80e2801b)))) (q (q (q (w 0x1e7c31087eb0b16 0xa427f881510da 0x3e542ef898515da 0x1da448f80e911aa) (w 0x10c3a580030dee 0x241c000800d11ee 0x244c015800116ba 0x12140888cee8003)) (q (w 0x2ec3b185650a4e 0x3e5c0844003802e 0x43400185db0bf6 0x71c0488f628007) (w 0x14547b5400d8382 0x28c3b18f970e7e 0x40a08c108033 0x10c38d8043123e))) (q (q (w 0x28c1a280188037 0x243400d88cc8033 0xe3b180028037 0x1d8c2e180e701bd) (w 0xa60978e068043 0x3ce2001c4850005 0x1d8c6868e370b76 0x247c60880170006)) (q (w 0x274c14081a2806b 0xde3b185c300d6 0x3ec0678ae50ab9 0x1441048281187e) (w 0xdc3b18565043a 0x1b143ab403d923e 0x1ad448d8715050a 0x4342ea82810d12))))))))) (q (q (q (q (q (q (q (w 0x28c00c83450346 0xf1c01b824d007a 0x1d8c2b285271bb2 0x66000891f06d6) (w 0x85400c80b51821 0x67c48f83d9006a 0x1b9c25a40198002 0x259c06782210146)) (q (w 0x27ac7cb809f0f86 0x237458685ff19de 0x1d8c2b285271bb2 0x1c8201ec91f06d6) (w 0x3042020c91f016a 0xf402085ff0176 0x67c02180350032 0x2e6c000891f0036))) (q (q (w 0x246c079844c8033 0xf1c3378215049a 0xc01e810d006e 0x19a43b185650a4e) (w 0x15c4814003923e 0x2e6c000819f0006 0x6c021890d0032 0xe48e80430e36)) (q (w 0x9042b6814b0019 0x661d8810a801b 0x1d0466d806d18e9 0x15b43b1808f192a) (w 0x247a00dc0170296 0x235446e801b0032 0x153400083f3001a 0xc60888cd02a6)))) (q (q (q (w 0x274c010400d8086 0xc8a00cc76300d6 0x2247b3824d05f2 0x37dc6698717000e) (w 0x121469080290232 0x3a448183430a4e 0x23c738811f0202 0x5c0ac88f70ec6)) (q (w 0xd6015891e8043 0xc2a6819f0042 0xc201bc00d0002 0x1d8c0808029052a) (w 0xf60c780688063 0x20543d38aa10e99 0xf7c65b837d12be 0xf446e85ef02ce))) (q (q (w 0x240c08f88f700be 0x3a417e88d50062 0x1d8c0478e710202 0x5c2a68001123e) (w 0xc00680370056 0x6611e8018801b 0x1540e081af17d9 0x15b40a58241038e)) (q (w 0x5147384037802e 0xd42a68001011e 0x264a020c8cd0006 0x336c7b3824d018a) (w 0x348401481191bee 0x3a448185270ad6 0x39c408f810112f2 0x11e00b8763011e))))) (q (q (q (q (w 0x1534021800105a2 0xc02088f7033e 0x5c00780328093 0x1042708002801f) (w 0x34847b381188067 0xc2a6804305a2 0x152202ac0010066 0x2854397891b1de6)) (q (w 0x347c60e8819022a 0x37f43978d6c80af 0x14b412183451232 0x34ca02cc0170032) (w 0x3b5c5318b9f04ba 0x2f42034c3d30fc6 0x1a2035cec11402 0x19ec001837d12be))) (q (q (w 0x3ca401340698086 0x13f420780a91d86 0x1e4c03485eb1c8e 0x15c1e9806b1dae) (w 0x235402c88c7066e 0x23c080801905fa 0x854001854d0ec6 0x19ec02480010066)) (q (w 0x154481807b0086 0x10c168800d0082 0xc2001c00316e6 0xc48e400d811e) (w 0x66028890c8007 0x3042013c5bb00d9 0x5c48a800100a2 0x38dc63a87468063)))) (q (q (q (w 0x304400b85bb1a1a 0x448f8403073a 0x5c47b83d9122a 0x23dc1ec800313e2) (w 0x1cc401580311722 0x5144664031921a 0x231a019c0010b76 0x1e9c19e8a2b0016)) (q (w 0x3de469a81a51536 0x23540b683d9108e 0x1d2c00186f7026e 0x47c48180290072) (w 0x4018854d11ee 0x366c011400b802e 0x11440c5848f09be 0xc37b874b0afa))) (q (q (w 0x22400380010ad6 0x2e00585808047 0xa4011891b07b6 0x23dc08f816d1206) (w 0x16ec00180310a9a 0x8e00b80330002 0xc447b816d0015 0x114400e818a8017)) (q (w 0x1bdc3a5857d0536 0x2a00ec0890006 0x15ac00e891b07b6 0x23dc08f89030052) (w 0xc00080330046 0xd400b80310a9a 0x47c01389028017 0xc42a688f7119a)))))) (q (q (q (q (q (w 0x10c16880170002 0xf640b68c42803b 0x2c19c803111ee 0x5c5c3801d0006) (w 0x760a280008017 0xf446e8dc90061 0x2334005815900be 0x448f85bb003a)) (q (w 0x8e0188b5d120e 0x36a424e841d0129 0xc37b84bf1f96 0x15ac2dd80310a9a) (w 0x2f22013c0170002 0x356445188a70f62 0x1b1c000856b09e2 0x22846a840338006))) (q (q (w 0x16a42b580290c6a 0x246c28e88dd0dee 0x247c2dd80030046 0xc45ae89070002) (w 0x8a40194039802e 0x19e448d80390a52 0x7446680030046 0x241c000891f0b76)) (q (w 0xce00b803116ba 0x229c032805b00e5 0x11e201ec0010ad6 0x208c03388a3022a) (w 0x1a7c39d8d2905e6 0x5c00183390dee 0x18c44638d51007a 0xa42b580330486)))) (q (q (q (w 0x246c28e88dd004e 0x16a42dd801d119a 0x241c00186f70046 0x448f803116ba) (w 0x11e44514027802e 0x13c42948d59118e 0xc33c891b0d8e 0x4542dd801d119a)) (q (w 0xa40038027001e 0x247c0188b5d120e 0xce00b80230002 0x3f841bd8f2f0fe1) (w 0xcc01c8243118e 0x64c013800f022a 0x246c2d4851d11ba 0x74466800b0dee))) (q (q (w 0x15ac00180230b76 0x2d744838029000e 0x5c000891f0062 0x2a3a000c00b0e5e) (w 0x24c3f5881f0d46 0x10e42f3888503fa 0x24543638a0f18fe 0xce433c89031602)) (q (w 0xc400180010046 0x1cbc0054001802e 0x5c5e280011236 0x54c03c88c88003) (w 0x402540038002 0x35a43b7806c800f 0x15bc0e38251069a 0x17840918485013a))))) (q (q (q (q (w 0x4fc3ae891311aa 0x248446e801b02ea 0x247447b815300ee 0x10c003854d119a) (w 0x2e0008539123e 0x1d2007c1530225 0x36c737401b8ede 0xd0400d84970a26)) (q (w 0x67400780a300e2 0x2740e3808504a2 0x244c02e890312e2 0x237429c80770a9a) (w 0x37bc0a9813f000e 0x2c46688f700ee 0x2332005c539123e 0xe001890d009a))) (q (q (w 0x248407c8c631795 0x132c7b1401b8002 0x54c04e856f0386 0x3d8a00ec53900ee) (w 0x84410282c9005a 0xcf4463823f0012 0x6c09f8037064e 0x740a9853900ee)) (q (w 0x102c6e24009802e 0x28544c684d30c4e 0x8e2818819103a 0xe7405180090812) (w 0x744818697001e 0xdc489801b123a 0xc466815300ee 0x247c32a85390016)))) (q (q (q (w 0x30440214003802e 0x182c07a40038006 0x29c473876f093a 0x3c3a004cc630eba) (w 0x379c1ff8a31102a 0x84006400b87ae 0x237446a800b1226 0x67c3ae800901d2)) (q (w 0x42a68e711242 0x41c0098004801b 0x2c1ff8a310f4e 0x1afa002c16d0bc2) (w 0x3de40598bd305ae 0xe340d280131e86 0x20243d8893b13ce 0x327c12d88a31132))) (q (q (w 0x1a7c19e85091942 0x13c0998103118e 0x1534738892111aa 0x1446e816d1ea2) (w 0x3448e866b0882 0x1c5ae891f0086 0x400b800311ee 0x2e7c27f80f68017)) (q (w 0x4c2007c4ad18e2 0x6940098a65022e 0x206440e8775131a 0x11040058c99001e) (w 0x19ac0b68b5d1ea2 0x23dc48f800d123a 0x2e02180070006 0x2c489856b116d))))))) (q (q (q (q (q (q (w 0x23dc4908003001a 0x247c003854d1ce2 0x412005c001002e 0x8a006c0170476) (w 0x235400780f7022a 0x175c01788c7001a 0x2448e89290a06 0x244c0028ce511ba)) (q (w 0x47c33684390882 0x5b4738800b1206 0x247c003854d16ba 0x10c001892111ee) (w 0x10c38d8001002e 0x24842b98001166a 0x23fc49140038002 0x1f5c40a858b123e))) (q (q (w 0x24841eb83ff19d6 0x2854730400b8002 0x1de47bb841710e2 0x5c40bb84ad18e2) (w 0x1df2006c5910b3a 0x189424a854f1d3e 0x207450a898d1eee 0x16742c8800d1032)) (q (w 0x360b881770a06 0x4e46e800905a1 0xffc3d3803b1cb9 0x3d4a002c5e1000a) (w 0x2e200dc16d1b5a 0x21e440f88090f62 0x32c54f401d82da 0x31c41d6894b0043)))) (q (q (q (w 0x2d6427b87e903d6 0xf541e7801d0c4a 0x16740b68c990036 0x31c401080f68037) (w 0x167400d861d0bba 0x36b200dc16d1932 0x1884436801d07aa 0x5c0008c408043)) (q (w 0x9e00089208047 0xa6074875d1239 0x86449181ef1aed 0x24fc3e2898d102a) (w 0x2a740ba85e1100e 0x235400488dd07ae 0x244c142890d123a 0xb6001891f0e52))) (q (q (w 0x246c0a586890049 0x247446689711206 0x9c48f8029005a 0x1de2012c8f70006) (w 0xac012402980c6 0xf5c4d84025920e 0x1cac012402d8006 0xc542774025804e)) (q (w 0x1f436184770e2a 0x443718a5507ee 0x36a43b080970922 0x50c09e849d0c02) (w 0x52c45380170006 0x23ec481891d0e56 0x9601380250c36 0x233200fc56b003d))))) (q (q (q (q (w 0x302012c907004a 0x4a017c003002e 0x9c0178915000a 0x247447b8017004a) (w 0x4e013872b1226 0x321c06b80bd00c1 0x1b8c1118225043e 0x18147728ea30022)) (q (w 0xbe3b084c10ad6 0x3b9475180a10021 0x23c2008c30f10ca 0x3e9404187a71676) (w 0xf5c0088115025e 0x11c01788dd049a 0x376400f801911ee 0x940cf87610982))) (q (q (w 0x4c2b58051004e 0x9c395891d0006 0x3a2008c9071206 0x5c48a82d10eba) (w 0x235400580068027 0x4c48988f711ba 0x23dc022890c8017 0x2448f87291226)) (q (w 0x247c46580010006 0x9c008800b0012 0x2e013872b002e 0x30447b800511b9) (w 0x2c48980170006 0x140048034800b 0x241c013872b004e 0xec471d4005923a)))) (q (q (q (w 0xcdc0ba83d711aa 0x247c46388dd048e 0x229c064815d11ee 0x50c2b68097015e) (w 0x1fc46680030296 0x260028027120e 0x24005c72b004d 0xc4f988dc8013)) (q (w 0x341462787a68027 0x1d8448d86dd0352 0x1ec170801302da 0x4403f88f70006) (w 0x2c00280270012 0x180c7b14005923a 0xad400a80288013 0x1f742568e251662))) (q (q (w 0xa1419c881f1012 0x2468a40118006 0x1d2004c14b0132 0x4443c8e570b16) (w 0x29d446a8009118e 0x246c2d4802d11ba 0xc33c83390dee 0x244c01a8727002e)) (q (w 0x1ca447b88cd121a 0x9c00289711206 0x299401f883e8013 0x205400e893f1276) (w 0x30d400783d500de 0x15cc142844118ae 0x6c64c80210bba 0x376448f813f11aa)))))) (q (q (q (q (w 0x3040b6819f0672 0x9c01580170006 0xa004c009000a 0x23da007c0170cf2) (w 0x244c002800f0012 0x247a004c0270e56 0x5c2b58921116e 0x2448186f70002)) (q (w 0x241c00b8bc5000a 0x400b811c8013 0x5c2e480fc8023 0x220c0068b708027) (w 0x140c00788eb0f16 0x3646a85730006 0x10c15c88dd0026 0x9c03f88cd11ee))) (q (q (w 0x247c00480051226 0x30409f800c801f 0x244c48a891f11ee 0xc0cf8dd9004e) (w 0x24002800f002e 0x241c00b8bc50016 0x233c0a08910800b 0x5c0f240018002)) (q (w 0x15343948000801b 0x42000c91f001a 0xac000400f8e36 0x648380050012) (w 0x1c2a6800d123d 0x15ca006c00f000f 0x153401188f700a6 0x117c0008007001a)))) (q (w 0x2c00180050012 0xb8b870a72 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h60 h64 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2745295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,Z698,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2416⟩,⟨⟨Z173,Z3789,Z173,Z173⟩,Z943,Z1859,(R Z2669 u60 60)⟩,⟨⟨Z405,Z4110,Z405,Z405⟩,(R u21 Z1131 21),Z2026,(R Z2884 u64 64)⟩,⟨Z541,Z1428,(R (R Z2299 u41 41) u61 61),Z3331⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,Z755,Z1751,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z190,Z3831,Z190,Z190⟩,(R Z983 u81 81),(R u37 Z1906 37),Z2765⟩,⟨⟨Z470,(R (R Z4166 u60 60) u124 124),Z470,Z470⟩,(R u85 Z1170 85),Z2051,(R u58 (R u57 Z2954 57) 58)⟩,⟨Z567,(R u32 Z1503 32),Z2347,Z3424⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,Z810,Z1785,Z2560⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1037,(R u101 Z1939 101),(R Z2803 u117 117)⟩,⟨Z495,Z1214,Z2161,(R (R Z3205 u122 122) u125 125)⟩,⟨Z614,Z1544,Z2370,Z3458⟩⟩,⟨⟨⟨Z146,Z3742,Z146,Z146⟩,(R Z906 u17 17),Z1819,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,(R u21 Z1083 21),(R u101 Z1988 101),Z2839⟩,⟨Z516,(R (R Z1336 u89 89) u122 122),Z2251,Z3298⟩,⟨Z657,Z1566,Z2389,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,Z715,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2421⟩,⟨⟨Z177,Z3800,Z177,Z177⟩,Z954,Z1866,Z2679⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1143 21),Z2031,Z2894⟩,⟨Z545,(R (R Z1445 u96 96) u124 124),(R (R Z2325 u105 105) u125 125),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,Z763,Z1755,Z2462⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,Z989,(R u37 Z1910 37),(R Z2775 u53 53)⟩,⟨Z474,(R u32 Z1187 32),Z2055,(R u123 (R u121 Z3037 121) 123)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2353,Z3433⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,Z1797,Z2586⟩,⟨⟨Z305,Z3930,Z305,Z305⟩,Z1041,Z1958,Z2812⟩,⟨Z499,Z1221,(R (R Z2168 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨Z618,(R Z1548 u96 96),Z2374,Z3488⟩⟩,⟨⟨⟨Z150,Z3752,Z150,Z150⟩,Z921,(R Z1839 u44 44),Z2647⟩,⟨⟨(R Z375 u16 16),(R (R Z4031 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1104 85),(R u101 Z1998 101),Z2849⟩,⟨Z520,(R Z1340 u122 122),Z2258,(R (R Z3315 u96 96) u124 124)⟩,⟨(R Z669 u69 69),Z1573,Z2395,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,Z721,Z1725,Z2428⟩,⟨⟨Z181,Z3821,Z181,Z181⟩,(R Z962 u17 17),Z1870,Z2686⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1156 85),Z2043,Z2907⟩,⟨Z551,(R u21 Z1461 21),Z2333,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,Z773,(R Z1761 u97 97),Z2481⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,(R Z1011 u28 28),Z1931,Z2791⟩,⟨Z480,(R u32 Z1193 32),Z2060,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z601,(R u32 Z1516 32),Z2358,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z827 u96 96),Z1801,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2823⟩,⟨Z503,(R Z1230 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z625,(R u32 Z1556 32),Z2379,Z3505⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,Z925,(R Z1844 u44 44),Z2653⟩,⟨⟨Z392,Z4049,Z392,Z392⟩,(R u85 Z1108 85),Z2011,(R Z2855 u117 117)⟩,⟨Z528,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2267,Z3319⟩,⟨Z688,Z1596,Z2404,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z747 u16 16),(R Z1735 u33 33),Z2433⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,Z970,(R u101 Z1891 101),(R Z2695 u124 124)⟩,⟨⟨Z462,Z4150,Z462,Z462⟩,(R u85 Z1166 85),Z2047,Z2911⟩,⟨Z559,(R u85 Z1487 85),Z2342,Z3399⟩⟩,⟨⟨⟨Z88,Z3660,Z88,Z88⟩,Z804,Z1773,Z2485⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,Z1026,(R u101 Z1935 101),Z2796⟩,⟨Z488,(R u32 Z1200 32),Z2117,(R (R Z3182 u61 61) u64 64)⟩,⟨Z608,Z1532,Z2366,Z3451⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,Z897,(R Z1814 u97 97),Z2604⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u21 Z1077 21),Z1983,(R Z2830 u53 53)⟩,⟨Z507,Z1325,(R (R Z2196 u41 41) u59 59),Z3246⟩,⟨Z647,(R u32 Z1560 32),Z2385,Z3512⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,(R Z932 u81 81),Z1850,Z2660⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u85 Z1112 85),Z2022,Z2875⟩,⟨Z533,(R (R Z1367 u25 25) u59 59),(R Z2275 u124 124),Z3325⟩,⟨(R Z692 u16 16),(R Z1601 u96 96),Z2412,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,Z700,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2417⟩,⟨⟨Z174,Z3791,Z174,Z174⟩,Z944,Z1861,Z2674⟩,⟨⟨Z406,(R (R Z4111 u60 60) u124 124),Z406,Z406⟩,(R u21 Z1133 21),Z2028,(R Z2885 u64 64)⟩,⟨Z542,Z1434,(R u101 Z2304 101),Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,Z756,Z1752,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z191,Z3832,Z191,Z191⟩,(R Z984 u81 81),(R u37 Z1907 37),Z2766⟩,⟨Z471,(R u85 Z1171 85),Z2052,(R u58 (R u57 Z2955 57) 58)⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1504 32),Z2349,Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,Z812,(R Z1787 u33 33),Z2579⟩,⟨⟨(R Z297 u69 69),Z3897,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1038,(R u101 Z1940 101),(R Z2804 u117 117)⟩,⟨Z496,Z1215,(R (R Z2164 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨Z615,Z1545,Z2371,Z3460⟩⟩,⟨⟨⟨Z147,Z3746,Z147,Z147⟩,(R Z907 u17 17),Z1825,(R Z2619 u59 59)⟩,⟨⟨(R Z349 u69 69),Z4022,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1995 101),Z2840⟩,⟨Z517,(R (R Z1337 u89 89) u122 122),Z2253,Z3304⟩,⟨Z660,Z1569,Z2390,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,Z718,Z1712,Z2424⟩,⟨⟨Z178,Z3810,Z178,Z178⟩,Z956,Z1867,Z2680⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4125,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u21 Z1144 21),Z2034,Z2900⟩,⟨Z546,Z1447,Z2329,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,Z768,Z1756,Z2466⟩,⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,Z996,(R u37 Z1911 37),(R Z2776 u53 53)⟩,⟨Z475,Z1189,Z2056,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1513 32),Z2354,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z308,Z3932,Z308,Z308⟩,(R u21 Z1044 21),(R u37 Z1959 37),Z2813⟩,⟨Z500,Z1224,(R Z2169 u122 122),Z3211⟩,⟨Z619,(R Z1550 u96 96),Z2375,Z3491⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,Z922,(R Z1840 u44 44),Z2648⟩,⟨⟨(R Z377 u16 16),Z4034,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1105 85),(R u101 Z1999 101),Z2851⟩,⟨Z521,Z1341,Z2260,(R (R Z3316 u96 96) u124 124)⟩,⟨(R Z670 u69 69),Z1579,Z2399,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,Z723,Z1726,Z2429⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,Z967,(R u37 Z1875 37),Z2689⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z4138 u60 60) u124 124),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1157 85),Z2044,Z2908⟩,⟨Z555,(R (R Z1470 u25 25) u61 61),Z2339,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,Z774,(R Z1763 u97 97),Z2482⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,(R Z1013 u28 28),(R u101 Z1932 101),Z2792⟩,⟨Z481,(R u32 Z1196 32),Z2061,Z3158⟩,⟨Z602,Z1517,Z2361,Z3445⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,Z883,Z1809,(R Z2593 u122 122)⟩,⟨⟨Z332,Z3953,Z332,Z332⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2824⟩,⟨Z504,Z1288,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z642 u5 5),(R u32 Z1557 32),Z2381,Z3506⟩⟩,⟨⟨⟨Z157,Z3761,Z157,Z157⟩,Z927,Z1845,Z2654⟩,⟨⟨Z396,Z4054,Z396,Z396⟩,(R u85 Z1109 85),Z2016,(R Z2856 u117 117)⟩,⟨Z530,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2270 u124 124),Z3321⟩,⟨Z689,Z1598,Z2406,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z749 u16 16),(R Z1737 u33 33),Z2435⟩,⟨⟨Z186,Z3828,Z186,Z186⟩,Z972,(R u101 Z1895 101),(R Z2697 u124 124)⟩,⟨⟨Z463,(R (R Z4151 u60 60) u124 124),Z463,Z463⟩,(R u85 Z1167 85),Z2048,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z560,(R (R Z1496 u89 89) u125 125),Z2343,Z3403⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,Z805,Z1774,Z2486⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,Z1027,(R u101 Z1936 101),Z2797⟩,⟨Z489,Z1201,(R (R Z2139 u41 41) u44 44),Z3199⟩,⟨Z611,Z1533,Z2367,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,Z898,(R Z1815 u97 97),Z2613⟩,⟨⟨Z336,Z3971,Z336,Z336⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R Z2832 u53 53)⟩,⟨Z512,Z1326,(R u123 Z2215 123),(R Z3261 u125 125)⟩,⟨Z648,(R u32 Z1561 32),Z2386,Z3514⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,(R Z934 u81 81),Z1851,Z2663⟩,⟨⟨Z402,Z4103,Z402,Z402⟩,Z1128,Z2023,(R Z2880 u64 64)⟩,⟨Z534,(R Z1388 u89 89),Z2276,Z3326⟩,⟨(R Z693 u16 16),(R Z1603 u96 96),Z2413,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3577,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z709,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2418⟩,⟨⟨Z175,Z3792,Z175,Z175⟩,Z945,Z1864,Z2676⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1141 21),Z2029,Z2887⟩,⟨Z543,(R (R Z1442 u96 96) u124 124),(R u101 Z2311 101),Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,Z758,Z1753,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,(R Z986 u81 81),(R u37 Z1908 37),Z2767⟩,⟨Z472,Z1180,Z2053,(R u58 (R u57 Z2956 57) 58)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1506,Z2350,Z3428⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,(R Z1788 u33 33),Z2580⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1039,(R u101 Z1941 101),Z2806⟩,⟨Z497,Z1218,(R (R Z2166 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨Z616,Z1546,Z2372,Z3465⟩⟩,⟨⟨⟨Z148,Z3747,Z148,Z148⟩,(R Z908 u17 17),Z1834,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z352 u69 69),Z4027,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1102,(R u101 Z1996 101),Z2841⟩,⟨Z518,(R (R Z1338 u89 89) u122 122),Z2254,(R (R Z3312 u96 96) u124 124)⟩,⟨(R Z665 u69 69),Z1571,Z2392,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3601,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z719,Z1723,Z2425⟩,⟨⟨Z179,Z3816,Z179,Z179⟩,(R Z957 u17 17),Z1868,Z2683⟩,⟨⟨(R u65 Z434 65),(R (R Z4130 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1145 21),Z2035,Z2903⟩,⟨Z547,(R u21 Z1449 21),Z2330,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,Z771,Z1758,Z2478⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,Z1008,(R u37 Z1913 37),(R Z2778 u53 53)⟩,⟨Z476,(R u32 Z1190 32),Z2057,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z599,(R u32 Z1514 32),Z2355,Z3436⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z824 u96 96),Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z323 u5 5),(R (R Z3937 u60 60) u124 124),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2814⟩,⟨Z501,Z1227,Z2170,Z3231⟩,⟨Z621,Z1553,Z2377,Z3495⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z923,(R Z1842 u44 44),Z2650⟩,⟨⟨(R Z378 u16 16),Z4041,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2852⟩,⟨Z522,Z1358,Z2262,Z3317⟩,⟨Z671,Z1591,Z2400,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,Z724,Z1727,Z2431⟩,⟨⟨Z183,Z3824,Z183,Z183⟩,Z968,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2692⟩,⟨⟨Z459,(R (R Z4145 u60 60) u124 124),Z459,Z459⟩,(R u85 Z1158 85),Z2045,Z2909⟩,⟨Z556,(R u85 Z1475 85),Z2340,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,Z775,Z1765,Z2483⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,(R Z1014 u28 28),(R u101 Z1933 101),Z2793⟩,⟨Z484,(R u32 Z1197 32),Z2062,(R u58 Z3177 58)⟩,⟨Z603,Z1520,Z2362,Z3447⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,Z894,Z1810,Z2594⟩,⟨⟨Z333,(R (R Z3958 u60 60) u124 124),Z333,Z333⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),Z2826⟩,⟨Z505,Z1305,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z644 u5 5),(R u32 Z1558 32),Z2382,Z3508⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,Z929,Z1846,Z2657⟩,⟨⟨Z399,Z4055,Z399,Z399⟩,(R u85 Z1110 85),Z2017,(R Z2858 u117 117)⟩,⟨Z531,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2272 u124 124),Z3322⟩,⟨Z690,Z1599,Z2409,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,Z751,Z1749,Z2437⟩,⟨⟨Z187,Z3829,Z187,Z187⟩,Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2698 u124 124)⟩,⟨⟨Z465,(R (R Z4162 u60 60) u124 124),Z465,Z465⟩,(R u85 Z1168 85),Z2049,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z564,Z1500,Z2344,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,Z807,Z1775,Z2487⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,Z1029,(R u101 Z1937 101),Z2798⟩,⟨Z491,(R u32 Z1202 32),Z2156,Z3200⟩,⟨Z612,Z1536,Z2368,Z3454⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,Z899,(R Z1817 u97 97),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z343,(R (R Z3978 u60 60) u124 124),Z343,Z343⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z2837⟩,⟨Z513,Z1328,(R Z2218 u105 105),Z3292⟩,⟨Z651,(R u32 Z1562 32),Z2387,Z3515⟩⟩,⟨⟨⟨Z164,Z3786,Z164,Z164⟩,Z936,Z1852,Z2666⟩,⟨⟨Z403,Z4105,Z403,Z403⟩,Z1129,Z2024,(R Z2881 u64 64)⟩,⟨Z538,Z1422,(R u37 Z2278 37),Z3327⟩,⟨(R Z694 u16 16),(R u32 Z1608 32),Z2414,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,Z713,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2420⟩,⟨⟨Z176,Z3793,Z176,Z176⟩,Z946,Z1865,Z2677⟩,⟨⟨(R u1 Z411 1),(R (R Z4121 u60 60) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1142 21),Z2030,Z2890⟩,⟨Z544,(R (R Z1443 u96 96) u124 124),(R u101 Z2317 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,Z761,Z1754,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,(R Z988 u81 81),(R u37 Z1909 37),Z2768⟩,⟨Z473,Z1182,Z2054,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1511 32),Z2352,Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,Z1796,Z2583⟩,⟨⟨Z300,(R (R Z3915 u60 60) u124 124),Z300,Z300⟩,Z1040,Z1957,Z2811⟩,⟨Z498,Z1220,(R (R Z2167 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z617,(R Z1547 u96 96),Z2373,Z3467⟩⟩,⟨⟨⟨Z149,Z3749,Z149,Z149⟩,Z920,Z1837,(R Z2643 u113 113)⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z2842⟩,⟨Z519,(R (R Z1339 u89 89) u122 122),Z2256,(R (R Z3313 u96 96) u124 124)⟩,⟨(R Z666 u69 69),Z1572,Z2394,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3602,Z35,Z35⟩,Z720,Z1724,Z2426⟩,⟨⟨Z180,Z3820,Z180,Z180⟩,(R Z959 u17 17),Z1869,Z2685⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,Z2042,Z2906⟩,⟨Z550,(R u21 Z1455 21),Z2332,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,Z772,(R Z1760 u97 97),Z2479⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,(R Z1010 u28 28),(R u37 Z1914 37),Z2790⟩,⟨Z477,(R u32 Z1191 32),Z2058,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z600,(R u32 Z1515 32),Z2356,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z826 u96 96),Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z326 u5 5),Z3939,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2815⟩,⟨Z502,(R Z1229 u96 96),Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z622,(R u32 Z1554 32),Z2378,Z3500⟩⟩,⟨⟨⟨Z155,Z3759,Z155,Z155⟩,Z924,(R Z1843 u44 44),Z2651⟩,⟨⟨(R Z379 u16 16),(R (R Z4047 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1107 85),Z2009,(R Z2854 u117 117)⟩,⟨Z525,(R (R Z1362 u25 25) u28 28),Z2264,Z3318⟩,⟨Z681,Z1595,Z2401,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z746 u16 16),Z1728,Z2432⟩,⟨⟨Z184,Z3825,Z184,Z184⟩,Z969,(R u101 Z1889 101),(R Z2694 u124 124)⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R u85 Z1159 85),Z2046,Z2910⟩,⟨Z557,(R u85 Z1481 85),Z2341,Z3395⟩⟩,⟨⟨⟨Z87,Z3658,Z87,Z87⟩,Z776,Z1770,Z2484⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,(R Z1015 u28 28),(R u101 Z1934 101),Z2794⟩,⟨Z486,(R u32 Z1199 32),Z2063,Z3178⟩,⟨Z605,Z1525,Z2365,Z3449⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,Z896,(R Z1812 u97 97),Z2600⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,Z1076,(R u37 Z1972 37),(R Z2829 u53 53)⟩,⟨Z506,(R (R Z1309 u25 25) u28 28),(R (R Z2195 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨Z645,(R u32 Z1559 32),Z2383,Z3510⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,(R Z930 u81 81),Z1847,Z2659⟩,⟨⟨Z400,(R (R Z4062 u60 60) u124 124),Z400,Z400⟩,(R u85 Z1111 85),Z2019,Z2859⟩,⟨Z532,(R (R Z1366 u28 28) u59 59),(R Z2274 u124 124),Z3323⟩,⟨Z691,(R Z1600 u96 96),Z2411,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,Z753,Z1750,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z188,Z3830,Z188,Z188⟩,Z981,Z1905,Z2753⟩,⟨⟨Z466,(R (R Z4165 u60 60) u124 124),Z466,Z466⟩,(R u85 Z1169 85),Z2050,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z565,(R u32 Z1501 32),Z2345,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,Z1782,Z2541⟩,⟨⟨(R Z294 u69 69),Z3886,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1036,(R u101 Z1938 101),(R Z2802 u117 117)⟩,⟨Z492,Z1205,Z2158,Z3204⟩,⟨Z613,Z1543,Z2369,Z3456⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,Z900,Z1818,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z344,Z3979,Z344,Z344⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z2838⟩,⟨Z515,Z1331,Z2250,Z3293⟩,⟨Z656,(R u32 Z1563 32),Z2388,Z3517⟩⟩,⟨⟨⟨Z172,Z3787,Z172,Z172⟩,Z941,Z1858,(R Z2668 u60 60)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,(R u21 Z1130 21),Z2025,(R Z2883 u64 64)⟩,⟨Z539,Z1423,(R u37 Z2285 37),Z3328⟩,⟨(R Z697 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2415,Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
