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
private def s2696278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10603487262) (lf 57349) (lf 57349)) (lf 1315075282931302404) (lf 1925325) (lf 140203773255855)) (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 1925307) (lf 123709085556937) (lf 3293443)) (node (node (lf 99516339626131) (lf 1736811) (lf 99516339626131) (lf 99516339626131)) (lf 101716973625493) (lf 139103322218701) (lf 3522881)) (node (lf 87421711769747) (lf 1597507) (lf 61029808136231) (lf 3383707))) (node (node (node (lf 1597587) (lf 16912728094) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 14832771277) (lf 141303419363561)) (node (node (lf 110511187370117) (lf 13087719478) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 121510330671253) (lf 3211535)) (node (node (lf 47830433718291) (lf 15772418144) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 69825498701855) (lf 3244363)) (node (lf 10478164998020038606868) (lf 8412634141899923931268) (lf 62129453998121) (lf 14228258832))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 7449862223) (lf 139653413519542)) (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 999917878962077846) (lf 3522847)) (node (node (lf 100615985504407) (lf 16108052592) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021045) (lf 140202699612319) (lf 3375457)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 893035) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 53331750412305) (lf 1720444884026638398)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703081) (lf 14967087323) (lf 3326251)) (node (lf 153933305790472) (lf 69823216705567) (lf 9445746397716005191888) (lf 3342703)) (node (lf 88521357598865) (lf 114912455614661) (lf 69826572574823) (lf 92369446043676)))) (node (node (node (node (lf 286727) (lf 100066161770526) (lf 286727) (lf 286727)) (lf 99517145063557) (lf 1794243) (lf 9372022478413690945710)) (node (node (lf 79791760533807327459983364) (lf 13423247432) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 123709085556881) (lf 3449251)) (node (node (lf 117108525703317) (lf 17047388286) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 139103053717661) (lf 3227973)) (node (lf 120407194820755) (lf 1630403) (lf 13208364209916567142438) (lf 3539327))) (node (node (node (lf 2483101701) (lf 1474595) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 13758931085) (lf 9445818464107210014928)) (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 120960574849172) (lf 3277077)) (node (node (lf 30238247673863) (lf 15436906598) (lf 30238247673863) (lf 30238247673863)) (lf 101717040758936) (lf 69825364418591) (lf 3359055)) (node (lf 88521223397517) (lf 56630687899719) (lf 128108608659625) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 1867811) (lf 13221798021) (lf 13221798021)) (lf 57727649128457) (lf 16040730831) (lf 141304224522429)) (node (node (lf 927837190414786694) (lf 1867843) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 123709622509769) (lf 3211559)) (node (node (lf 100615985488019) (lf 17047576702) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971869) (lf 9371954918371161194702) (lf 3514795)) (node (lf 88521357615255) (lf 8486466154191170060422) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 53331750395921) (lf 141304358904033)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 1810525) (lf 3424567)) (node (lf 119309428007063) (lf 105015911309471) (lf 9445746397715736690848) (lf 3482023)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 69826572574767) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 14228373534) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 5436448837) (lf 62129856913457)) (node (node (lf 110510650499207) (lf 1867956) (lf 110510650499207) (lf 110510650499207)) (lf 4094009357) (lf 132505178546321) (lf 3547567)) (node (node (lf 117108525670533) (lf 14362173526) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 1826911) (lf 3293511)) (node (lf 981886983952629915) (lf 117111747322053) (lf 7584161895) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 548899) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 8707854109071898083468) (lf 9445818464106941382832)) (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 188022797295686) (lf 3293463)) (node (node (lf 47832447049751) (lf 2064612) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 140202833862875) (lf 3473751)) (node (lf 121506572230797) (lf 56630687883271) (lf 132506789388489) (lf 139647641436176))) (node (node (node (lf 2617319431) (lf 876579) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331913224) (lf 13893165199) (lf 140754468700348)) (node (node (lf 10035389090457605750792) (lf 876611) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1450033) (lf 123709622493337) (lf 3424553)) (node (lf 118208171532423) (lf 1564735) (lf 1585320401457348688) (lf 3457383)) (node (lf 7010483411371519295630) (lf 44535120453641) (lf 132507057823917) (lf 10201423896))) (node (node (node (lf 22541666164743) (lf 117659019165736) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 62128917192721) (lf 141304291786976)) (node (node (lf 1220629) (lf 15772221512) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 123709890978005) (lf 3277117)) (node (lf 6789122479188201341064) (lf 140200551768223) (lf 130307497435301) (lf 3424633)) (node (lf 1008894837821505680) (lf 647245) (lf 110621361574202983892762670) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 84122371432581) (lf 16107602032) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 8855446076609906966672) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 139652339056726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036613654) (lf 53332690001999) (lf 3457353)) (node (lf 51131384569877) (lf 125907571875973) (lf 7047274537) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 7449747535) (lf 2089143)) (node (node (lf 9961593105863934074886) (lf 13422362691) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 1540282755446259734) (lf 3490073)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 4094124061) (lf 140202833862863) (lf 3277149)) (node (lf 121508719730829) (lf 113812943986823) (lf 1080992019110461640) (lf 10939990040))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 1712209) (lf 69826438225983)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703017) (lf 977398781112287384) (lf 3195179)) (node (lf 1253401) (lf 4228309023) (lf 123710025212113) (lf 3211631)) (node (lf 8191210140077751713934) (lf 12101424440460528091144) (lf 139104127590573) (lf 139648178307096))) (node (node (node (lf 22541666164741) (lf 11275165736) (lf 22541666164741) (lf 22541666164741)) (lf 1433763) (lf 114912858284177) (lf 3195139)) (node (node (lf 1243008891726479364) (lf 14363033686) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1080961229026328744) (lf 139103053766813) (lf 3375425)) (node (lf 7969822190145161576584) (lf 175926021685296) (lf 129757741613220) (lf 3539321)) (node (lf 319523) (lf 12175328519692063703106) (lf 140203907735759) (lf 15771861020))))) (node (node (node (node (node (lf 286725) (lf 10940039198) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 1695939) (lf 9372026984762366017710)) (node (node (lf 40134926016521) (lf 12215287862) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430754) (lf 132505178579145) (lf 3318163)) (node (node (lf 117108525670547) (lf 1925332) (lf 117108525670547) (lf 117108525670547)) (lf 103366442524836) (lf 139103322218653) (lf 3547567)) (node (lf 102815008792731) (lf 565315) (lf 1612349146718330950) (lf 3441023))) (node (node (node (lf 873787397950718084) (lf 139648580960286) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 15906513101) (lf 141303419347177)) (node (node (lf 92919001391241) (lf 109963377180726) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 120960776315076) (lf 3440913)) (node (node (lf 17044108140551) (lf 131956428636256) (lf 17044108140551) (lf 17044108140551)) (lf 101717107875993) (lf 69825364451415) (lf 3260747)) (node (lf 10478164998020038606860) (lf 1630279) (lf 7047028777) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 100949364644900102929432590) (lf 3080296)) (node (node (lf 96217938911367) (lf 14362894422) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 123709622509781) (lf 3178789)) (node (node (lf 118208171548823) (lf 2064491) (lf 118208171548823) (lf 118208171548823)) (lf 139100906021021) (lf 122609976598687) (lf 3440993)) (node (lf 1302559) (lf 127008023044231) (lf 909419) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 17046986878) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 53331750395977) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 14832853147) (lf 3522863)) (node (lf 153933305774088) (lf 69823216672815) (lf 8302034753247350751392) (lf 3375473)) (node (lf 123705863954585) (lf 128107132035271) (lf 62129856897103) (lf 12080873500)))) (node (node (node (node (lf 548871) (lf 10603749406) (lf 548871) (lf 548871)) (lf 125906229469349) (lf 1925339) (lf 1974385)) (node (node (lf 79791760605864921497911300) (lf 1736884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 132505178579089) (lf 3482023)) (node (node (lf 99516071190661) (lf 123159664394326) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 139103053652125) (lf 3293509)) (node (lf 120409073901723) (lf 1613893) (lf 1612349146650951718) (lf 83572547584016))) (node (node (node (lf 4630585349) (lf 1474723) (lf 4630585349) (lf 4630585349)) (lf 88859811120685952352403462) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 9887797121270329483268) (lf 15302311990) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 990910679573102740) (lf 3293461)) (node (node (lf 47830433718279) (lf 1867883) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 103914654638235) (lf 47833655336967) (lf 132506789404873) (lf 15771762704))) (node (node (node (lf 7231862348606289805445) (lf 1867939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 14027448463) (lf 139104127525053)) (node (node (lf 1187857) (lf 1867971) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 123709622509721) (lf 3227943)) (node (node (lf 118208171532435) (lf 16913399920) (lf 118208171532435) (lf 118208171532435)) (lf 139100905906333) (lf 8265145767599913156766) (lf 3539297)) (node (lf 122606352326807) (lf 8486466157489704943750) (lf 1639370194860736556) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 62128917192777) (lf 141304224686305)) (node (node (lf 10403094675) (lf 15302459464) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 53332555816989) (lf 3473719)) (node (lf 101715094446217) (lf 140200551866527) (lf 9445746396616225063072) (lf 3539313)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 69826438291503) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 6241787981) (lf 62129856716849)) (node (node (lf 92919001325703) (lf 15436513382) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 132506252353681) (lf 3383707)) (node (node (lf 117110136348821) (lf 15772336214) (lf 117110136348821) (lf 117110136348821)) (lf 170428463505446) (lf 53332690034775) (lf 3342663)) (node (lf 981886983818403986) (lf 125907840344261) (lf 62129454243913) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 918828892453707908) (lf 131953610063926) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 188022797295638) (lf 3375385)) (node (node (lf 47832446984199) (lf 17047519358) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 123710025195679) (lf 3490135)) (node (lf 103914654638229) (lf 98531217785703672605851654) (lf 132506789388457) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 1925155) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 16040845519) (lf 139104060407996)) (node (node (lf 10035389090457605734408) (lf 1925187) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288719401) (lf 119311307448473) (lf 3457321)) (node (lf 118209782210711) (lf 4228341815) (lf 193520556818524) (lf 3539303)) (node (lf 8191075032088930599054) (lf 57729259986953) (lf 139104396091597) (lf 15771828248))) (node (node (node (lf 40133852209159) (lf 123156577386536) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 101553901283135817486237712) (lf 141304157569248)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 139103322218715) (lf 3211583)) (node (lf 7969714099905612644488) (lf 860289795624386718) (lf 129757943210180) (lf 3449251)) (node (lf 1008894837687255184) (lf 630851) (lf 140203907735783) (lf 15302098972)))) (node (node (node (node (lf 1335431) (lf 10604077086) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 7315628109) (lf 13577312605488242360368)) (node (node (lf 92918464454789) (lf 2064564) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 121510599237829) (lf 3326217)) (node (node (lf 1237015) (lf 15302656096) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 69825498701911) (lf 3490121)) (node (lf 51131384569869) (lf 125908377247941) (lf 57731273269289) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (lf 8486322024707362447522) (lf 6375989319) (lf 1892567)) (node (node (lf 87420906365063) (lf 13423370312) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122137102) (lf 14564384967) (lf 3522841)) (node (node (lf 100615582834835) (lf 16913317990) (lf 100615582834835) (lf 100615582834835)) (lf 4094009373) (lf 123710025097375) (lf 3211615)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 1049465172316979368) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 128104984289445) (lf 53331750412361) (lf 210015244632158)) (node (node (lf 7674638247921714299016) (lf 16107724912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702993) (lf 1008925627905540248) (lf 3244331)) (node (lf 13745439023113) (lf 8523341879) (lf 123710025212065) (lf 3244399)) (node (lf 88521357631641) (lf 12101532526851584983048) (lf 8855504637150434525356) (lf 86871887822876))) (node (node (node (lf 40133852209157) (lf 15771959336) (lf 40133852209157) (lf 40133852209157)) (lf 1532079) (lf 132506252353743) (lf 3227907)) (node (node (lf 86321931657363) (lf 15034122336) (lf 86321931657363) (lf 86321931657363)) (lf 1080961229026328720) (lf 123709890928845) (lf 3440961)) (node (lf 7969822190145161560200) (lf 21475344444) (lf 1062977070777794724) (lf 3187075)) (node (lf 1351843) (lf 1695949) (lf 140203907735727) (lf 131951865233436))))) (node (node (node (node (node (lf 548869) (lf 92369580261406) (lf 548869) (lf 548869)) (lf 95119098552453) (lf 1794255) (lf 8855513644349823500462)) (node (node (lf 40134926082057) (lf 1474627) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 114912724066449) (lf 3326211)) (node (node (lf 117110136283283) (lf 16107864176) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524820) (lf 139103053717709) (lf 3178821)) (node (lf 120407194837147) (lf 581699) (lf 1612349146718330918) (lf 3473791))) (node (node (node (lf 872488965) (lf 11274616867) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 14832738501) (lf 141303419347121)) (node (node (lf 110511187435657) (lf 14228570166) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 120960776315028) (lf 3522833)) (node (node (lf 30238650343447) (lf 16913268832) (lf 30238650343447) (lf 30238650343447)) (lf 101716973658265) (lf 52232909938719) (lf 3293515)) (node (lf 10478164998020038557708) (lf 47834058006599) (lf 132506789404901) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 57727649128487) (lf 14027448519) (lf 141304224653533)) (node (node (lf 113810124955783) (lf 15033172035) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 119311441764553) (lf 3227941)) (node (node (lf 100615582834823) (lf 2064619) (lf 100615582834823) (lf 100615582834823)) (lf 103915996946589) (lf 140202699579551) (lf 3473761)) (node (lf 10551960982613777399830) (lf 7896134315035445444742) (lf 1941739) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 12080971816) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 62127843418185) (lf 141304359002353)) (node (node (lf 1812111379) (lf 14228717640) (lf 1812111379) (lf 1812111379)) (lf 7583703057) (lf 14967070875) (lf 3178801)) (node (lf 101715631349911) (lf 69823216672799) (lf 9445746397716005191840) (lf 3441009)) (node (lf 123705863954577) (lf 8560262142083443769540) (lf 62129856897071) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 13087522846) (lf 548883) (lf 548883)) (lf 125905424130181) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 84122371432583) (lf 14362771542) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 132506252353737) (lf 3514795)) (node (node (lf 117108257235077) (lf 15302574166) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 8265136760400524181660) (lf 3342661)) (node (lf 837756402579759250) (lf 1459208065542299714) (lf 1071984270166769830) (lf 85771570872336))) (node (node (node (lf 1409392645) (lf 12214255651) (lf 1409392645) (lf 1409392645)) (lf 100617059377319) (lf 14832738445) (lf 8892402629997261095088)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 1761367) (lf 3227927)) (node (node (lf 47832447000599) (lf 1925348) (lf 47832447000599) (lf 47832447000599)) (lf 4228341787) (lf 105785658223678075989245982) (lf 3359063)) (node (lf 103914386186389) (lf 56629748359175) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 14966972615) (lf 140754468831452)) (node (node (lf 44533509398543) (lf 15435874371) (lf 44533509398543) (lf 44533509398543)) (lf 16040452239) (lf 119311441666201) (lf 3309863)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 851282596235411612) (lf 1843297) (lf 3359079)) (node (lf 105014166282383) (lf 1646665) (lf 139104396091621) (lf 15302066200))) (node (node (node (lf 7305658333200028598407) (lf 109962437656616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385059) (lf 53331750363153) (lf 141304291885296)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 53332555702301) (lf 3506487)) (node (lf 119309428072601) (lf 105015642808479) (lf 130307766132933) (lf 3252619)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 14228357148)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (lf 6641602578041397330052) (lf 7315529805) (lf 13577312605488510992464)) (node (node (lf 110511187370119) (lf 1474667) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 8855446076609906966728) (lf 3178761)) (node (node (lf 117110136283269) (lf 131955757547606) (lf 117110136283269) (lf 117110136283269)) (lf 170428463505430) (lf 69825498701915) (lf 3375433)) (node (lf 981886983952621714) (lf 125908377215173) (lf 62129454243881) (lf 92368640737296))) (node (node (node (lf 78582687194285503361908741) (lf 1335363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774343) (lf 5436465223) (lf 2089191)) (node (node (lf 1171471) (lf 16912924726) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 188022327394326) (lf 3424537)) (node (node (lf 84023517438318590189256710) (lf 15435915366) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104466222637210) (lf 123710025162959) (lf 3539287)) (node (lf 121508719763613) (lf 118211393167559) (lf 128108474212521) (lf 86871619387416))) (node (node (node (lf 2617368583) (lf 1335403) (lf 2617368583) (lf 2617368583)) (lf 128104984289447) (lf 16040714383) (lf 1153060608667254972)) (node (node (lf 114910844690577) (lf 1597547) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688745) (lf 123709622395033) (lf 3522857)) (node (lf 118209782145159) (lf 8523341883) (lf 193520556818512) (lf 3309933)) (node (lf 8191210140627843104918) (lf 57729796874249) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 40134925950983) (lf 15302197288) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 123709085573321) (lf 3162371)) (node (node (lf 15944596496389) (lf 16913072200) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 139103053766869) (lf 3326271)) (node (lf 7969822190145161576596) (lf 1144019321196298414) (lf 129757943210148) (lf 3473785)) (node (lf 1335331) (lf 647235) (lf 132507192058063) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 15771877406) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 6241755149) (lf 13577312604388730732592)) (node (node (lf 110510650499205) (lf 17047126142) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 121510599237781) (lf 3178765)) (node (node (lf 17044108140563) (lf 126458870415456) (lf 17044108140563) (lf 17044108140563)) (lf 855785096552431766) (lf 53332690001951) (lf 3162443)) (node (lf 10478020865789331144716) (lf 125908377182341) (lf 7584161865) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 1736739) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 7449731143) (lf 1892535)) (node (node (lf 113809185431687) (lf 1736771) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 14564384919) (lf 3293467)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 1423171021246398492) (lf 140202833862815) (lf 3293535)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 1080992019110232232) (lf 12080840728))) (node (node (node (lf 10134560903) (lf 2064419) (lf 10134560903) (lf 10134560903)) (lf 128105521225897) (lf 62127843434569) (lf 210015244632126)) (node (node (lf 7674638256168252850316) (lf 2064451) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703085) (lf 1794139) (lf 3260715)) (node (lf 153933305790484) (lf 8523341871) (lf 123709890961569) (lf 3285391)) (node (lf 88521357631633) (lf 12101532530700077023240) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 40134925950981) (lf 131952670539816) (lf 40134925950981) (lf 40134925950981)) (lf 1925295) (lf 123709085573265) (lf 3252619)) (node (node (lf 99516071190675) (lf 1867988) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 139103322218709) (lf 3473729)) (node (lf 1269787) (lf 21475344432) (lf 1892455) (lf 3219847)) (node (lf 1368227) (lf 1679555) (lf 132507191861423) (lf 16912711708))))) (node (node (node (node (node (lf 155655) (lf 12080889886) (lf 155655) (lf 155655)) (lf 125905692598437) (lf 1925327) (lf 9372026984762365821102)) (node (node (lf 79790579942186610048679940) (lf 1597620) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 132506252353741) (lf 3350935)) (node (node (lf 99516339658901) (lf 2064596) (lf 99516339658901) (lf 99516339658901)) (lf 101167217803412) (lf 121510330736797) (lf 3195205)) (node (lf 102815008776339) (lf 1614019) (lf 1612345848116068390) (lf 3506559))) (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (lf 88858040197222780681601030) (lf 15906480325) (lf 141303419314353)) (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 118761551593620) (lf 3227925)) (node (node (lf 47830836387863) (lf 139653010145376) (lf 47830836387863) (lf 47830836387863)) (lf 101717040857256) (lf 69825364418639) (lf 3342667)) (node (lf 88521223397525) (lf 56630151028807) (lf 128108608659657) (lf 15302000656))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (lf 57727112241161) (lf 14966989007) (lf 141304224653501)) (node (node (lf 113811198828687) (lf 15033983072) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 119311441764505) (lf 3162407)) (node (node (lf 118207768879239) (lf 17046683755) (lf 118207768879239) (lf 118207768879239)) (lf 139100905971885) (lf 140202699514015) (lf 3490145)) (node (lf 10551960982613777399822) (lf 8486430125394151096454) (lf 1958123) (lf 14228324376))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 62128917192781) (lf 141304359002337)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 122060556427418) (lf 3359031)) (node (lf 101715094462601) (lf 96114251522628260181950494) (lf 9445746397716005126304) (lf 3457393)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 69826572574799) (lf 10469531676)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961766567966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 1679437) (lf 62129856913489)) (node (node (lf 92918464454791) (lf 15033860192) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 123709085524113) (lf 3522821)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 9298167940976811278492) (lf 3227975)) (node (lf 981871590655615122) (lf 1459208065340948484) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 15906480269) (lf 9445818464107209818288)) (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 52232641372183) (lf 3277079)) (node (node (lf 47832446984211) (lf 16107995248) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 123710025195735) (lf 3424599)) (node (lf 103914386186381) (lf 56630687948871) (lf 128108608430249) (lf 16912613392))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 16040714439) (lf 140754468831420)) (node (node (lf 44533509398537) (lf 15436636262) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 123709622493385) (lf 3326247)) (node (node (lf 100615985488007) (lf 17047715966) (lf 100615985488007) (lf 100615985488007)) (lf 1135011022429847708) (lf 53332690051153) (lf 3424615)) (node (lf 122608365592731) (lf 57729796874311) (lf 132507057823949) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 14228455464) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 62127843385361) (lf 141304291885280)) (node (node (lf 84672462880915) (lf 13422649416) (lf 84672462880915) (lf 84672462880915)) (lf 97318390276241) (lf 1567303803656044572) (lf 3522871)) (node (lf 119309428007049) (lf 140200551833759) (lf 128108474179749) (lf 3375481)) (node (lf 725166411895472272) (lf 8560262142083443753096) (lf 110621361578709332567638062) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 15302115358) (lf 1597573) (lf 1597573)) (lf 8412490009117514285188) (lf 6241755205) (lf 13577312605488510992432)) (node (node (lf 110512261111943) (lf 1925300) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 16913186902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170427993604118) (lf 53332690034719) (lf 3424585)) (node (lf 1286173) (lf 117111478853765) (lf 7047274569) (lf 12080775184))) (node (node (node (lf 9463472261) (lf 1597603) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 6376005711) (lf 2089175)) (node (node (lf 9961593097067841052678) (lf 139650191573046) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 7449468967) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 84023517546408279781031942) (lf 15772467302) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548349) (lf 123710025162911) (lf 3195229)) (node (lf 121506572181645) (lf 127007486189767) (lf 132506789159081) (lf 10200834072))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 101716705222821) (lf 8781650092566125265038) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 1925315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703087) (lf 1008925627905638552) (lf 3162411)) (node (lf 6715326495144419672198) (lf 4228309039) (lf 193520556802128) (lf 3342701)) (node (lf 8191210140627843072142) (lf 12101532530700077023300) (lf 139104127590605) (lf 16912678936))) (node (node (node (lf 13745036271621) (lf 126455112319016) (lf 13745036271621) (lf 13745036271621)) (lf 1925293) (lf 132505178595529) (lf 3187075)) (node (node (lf 1243006692703223812) (lf 139651399532616) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 797232803100295312) (lf 121510733455517) (lf 3350935)) (node (lf 7969822186296669536392) (lf 4228358193) (lf 127558718357668) (lf 3506553)) (node (lf 303139) (lf 745539) (lf 132507192058031) (lf 10469859356)))) (node (node (node (node (lf 1335443) (lf 131951999451166) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 14027432133) (lf 132507192107217)) (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 119311307415701) (lf 3293453)) (node (node (lf 30238247673875) (lf 15033262176) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 69825498701903) (lf 3195211)) (node (lf 10478164980977407000588) (lf 7822338331541218279556) (lf 7584161833) (lf 109960827043856))) (node (node (node (lf 10000375941) (lf 1736867) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 5302181903) (lf 1761463)) (node (node (lf 96217938927759) (lf 1736899) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 14967038103) (lf 3522845)) (node (node (lf 87421443301511) (lf 16107044971) (lf 87421443301511) (lf 87421443301511)) (lf 103916399665309) (lf 122610245099679) (lf 3318163)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 1925227) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 2064547) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 62128917192783) (lf 210015244501054)) (node (node (lf 7674638256168252850312) (lf 2064579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288670225) (lf 6376104027) (lf 3309867)) (node (lf 1261021641035644936) (lf 8523341855) (lf 141302345441489) (lf 3309935)) (node (lf 123705863954589) (lf 12101532530700077006856) (lf 1957999) (lf 10940022812))) (node (node (node (lf 22541666230281) (lf 16912810024) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 132505178595473) (lf 3260675)) (node (node (lf 117108257235091) (lf 15436775526) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 123709890928797) (lf 3506497)) (node (lf 10404369013426501148690) (lf 21475328048) (lf 61029942616103) (lf 3359103)) (node (lf 1351717) (lf 1794253) (lf 140203773452463) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c24a8c35906f5 0x164445949538752 0x1dcc3a14955915a 0xd9432f49578d6a) (w 0x1a4c39684b692b3 0x1cb24adc1610d66 0x1c5638a895d8f02 0x1cc434587510b0d)) (q (w 0x257e3c086e68d17 0x3224b0c3150d66 0x4b40ae4963859a 0x259e2f0865c92cb) (w 0x103405980bd01b5 0x198c31c8372817b 0x173402383a092d3 0x25ae32684a3094a))) (q (q (w 0x69e0d380eb0319 0x12cc4b6c95d0d65 0x197a4b8c16112df 0x25ce39786890f06) (w 0x1dfa4bac1310629 0x4040dd49778f02 0x4fc01149798302 0x4c425a497b8272)) (q (w 0x14a44b984b292fb 0xed4260497f8262 0xe5c25349818a6a 0x17344484983822a) (w 0x261e44c89859136 0x241448385cd11f9 0x262e0f181789313 0x26361ca820b0af5)))) (q (q (q (w 0x263e44484d31115 0x26463bf87810edd 0x19324c9c10f0949 0x1df438f49958b9a) (w 0x21bc2688872932f 0x266e3c087409333 0x267e2aa899d8efe 0x268647484d311f5)) (q (w 0x268426a84d111c9 0x19742bf86429343 0x268e31b889c8aff 0xfaa4d2c5910c35) (w 0x17342b949a7872a 0x1cb24d5c3951353 0x26b6258899b9336 0x1bfc3a3c7490e8d))) (q (q (w 0xe461c884a2935f 0x80c105892d0505 0xeec26049b183f6 0x26d61ad865e9367) (w 0x19424dbc7810df1 0x257c37c49b98cce 0x26f60ed81d09377 0x26fe3f1810f0fd9)) (q (w 0x15aa4e0c1db03a5 0x172432949c3891a 0x43c43249c589d2 0x43c44449c790de) (w 0x1e043b149c991ca 0x22924e5c74d0ec7 0x19524e6c883021e 0x1a0c35849cf8b9a))))) (q (q (q (q (w 0x227408789088d07 0x226408789048d63 0x1b7c39f872493a3 0xc124e9c26f07f2) (w 0x10fc25849d5820a 0x9bc34386e0887f 0x275e119831c8dc3 0x1ab24ecc3490ca1)) (q (w 0x42444546ad8eda 0x26fe4df89db820e 0x220a4eec5090949 0x219a4efc8650646) (w 0x277e4ef83250642 0x27863f083230fc9 0x8a4f1c2970505 0x14244ec49e58302))) (q (q (w 0x27a61a4830493cf 0x8b418e49eb8226 0x26de4db877e93db 0x82c18449ef86fa) (w 0x7ec0fe826493e3 0x1dc63b9877093e7 0x14bc4d949f58df6 0x1d363c0874c93ef)) (q (w 0x216a4fcc5cd0c51 0x15824fdc9f30b6e 0x13a432849fd8a02 0x1b7e36f826e93ff) (w 0x15a2500c4fd1371 0x1dfa501c1e30a7a 0x138c2b247638ec6 0x16bc11a82668eff)))) (q (q (q (w 0x281e28189d8940b 0x8a504c20b04c5 0x4f4406c803101a 0x204a505c143028e) (w 0x282c42188c312f6 0x20fc4bd88109417 0x4ec011497b917e 0x283647188b7028a)) (q (w 0x5ca507c9bb06f5 0x26ec1884a11814a 0x284e1ad83128623 0xc4a50ac6f906f5) (w 0x1522507c35b141e 0x7442268a1789ca 0xe542bb4a1983ae 0x1a3439984b09437))) (q (q (w 0xd6c28d83130dda 0x287e3b9872e943b 0x288e2588a218f06 0x12c2512c35f06f9) (w 0x1c5a513c6930e5a 0x28a63a187178ee6 0x1ba2515c55507ba 0xc4c374c7830ee6)) (q (w 0x20c3c54a2d8cbe 0x1b6c3b6867a945f 0xd1c1414a31801e 0x1b463b986d09467) (w 0xc5a519c3411465 0x12c2373c6930dce 0x13e42734a358a36 0xd6c1be4a37830a)))))) (q (q (q (q (q (w 0x28ee2eb85749473 0xa0a51ec3370609 0x7041a1c3430696 0x74c1998374947f) (w 0x1a1c3424a4183ae 0x1a1e1c585728d0b 0xc12521c7490e65 0xd945164a458202)) (q (w 0x26b42a94a478a42 0x29262358556935b 0xc5a525c99b0aa5 0x1a36399868d0dda) (w 0x1cce3cd81dd0fcd 0x1aea38dc7490e35 0x11c42aa46bb8d22 0x293e22c8556949b))) (q (q (w 0x19ee33e867b001d 0x58233ec18303a9 0x1b843b04a5180fe 0x295622c862c94a7) (w 0x1bba36ac6910da9 0x8c414146918d22 0x11ac2d083dc8ddf 0x28c6518826e94af)) (q (w 0xf5a514ca290aad 0x1b6c1374a5988d6 0x296e04283da8db7 0xa0a390c72107f1) (w 0x1d9a1a2c345067e 0x1d163a287678ed2 0x150452ec18509cd 0x298614f830494bf)))) (q (q (q (w 0x1e5238cc7690e31 0x15d2531c0850102 0x19d40074a658bb2 0x1a3425a46758cee) (w 0x1a363b486d28cef 0x25b425a46b78d6e 0x25b609686d392ca 0x1ad2533c12902c1)) (q (w 0x57437d86b58ee6 0x146c5258a3494d3 0x29b6093880894d7 0x29be19882a50699) (w 0xae42f6835514a5 0x58a538c65b0cbe 0x1cb451a4a7380f6 0x1a4e2aa87410d26))) (q (q (w 0x1cb607884e90949 0x1cbc34487831369 0x29d628d84b70d13 0x12d253bc39d0aed) (w 0x6040df4a798236 0x6fc05689e494f7 0x279624f849b0382 0x220253ec39d0955)) (q (w 0x3ba53fc8710a36 0x1fea540c1030302 0x26bc2ab4a8385c2 0x2a1e04c80d8950b) (w 0x25fa544c0a301bd 0xd64189497f86ca 0x2a361af865e9517 0x1e0c3b9872f1469))))) (q (q (q (q (w 0xfe44cb873a8e5f 0x2a1a4cbc52d0e77 0xb140644a87815a 0x2a3e16f837e8193) (w 0x26d2544c2f51511 0xc441be4a918a36 0x2a4e22285628623 0xdfa54ac5c90c2d)) (q (w 0x14a45464a6994d2 0x2a5e042824e951b 0x13f425145a18b42 0x2a6e14e864e9533) (w 0x196a54ec0bf01bd 0x1d8c30d4a9f8bc2 0x2a863b987828ec7 0x2a8e042807f0f3d))) (q (q (w 0xc0a383c77d0e0d 0xf6a552c275042e 0x138c0c94aa78e2a 0x2aae29489589553) (w 0x1d3a556c5df0b11 0x1da43a84aa19542 0x1da6083830a8ea3 0x12cc557c95d0edd)) (q (w 0x2ace0c183349563 0x23b255aca210965 0x193a55bc5a30b32 0x178447f4ab98b9a) (w 0xafc4f14abb920a 0x2aae55a8aaa93c7 0x3a55ec10f094d 0x14bc26046858d0a)))) (q (q (q (w 0x2b0604183de957f 0x75a561c59f125d 0x2ec06f4ac5817e 0x2b2613d834e958f) (w 0x1982565c213060d 0x298418349b7936e 0x2b362f0861694c3 0x2b3e17082df0f59)) (q (w 0x75a380c7030e01 0xb161b6831d058a 0x2a32568c3a90b0d 0x1f52569c529156a) (w 0x115a56ac78b05c6 0xe5410b4ad78182 0xfb256cc307094e 0x1d3a56dc48d0b56))) (q (q (w 0x11bc3c5474f8ee6 0x2b7627e84a48ee7 0x1b0256fc03d094d 0xef456d46c18e06) (w 0x2b864fa837c95b7 0x2b8e26884fd1325 0x27be546835f13dd 0x23ca572c5c50c99)) (q (w 0x85a573c5a30b3e 0x258a020c0410542 0x194064496388aa 0x1060fd80408193) (w 0x182211dc1fd0475 0xe241e546098b8e 0x18162e386048797 0xf1a301c5c70c05))))))) (q (q (q (q (q (q (w 0xe241e243c78712 0xe7e1c3839e878b 0x26021d0c3870741 0x7f411f49818992) (w 0x8f60fe823c847f 0x181a1e4c3890791 0x17142ed46078b8e 0x17762e285dc8bb7)) (q (w 0x85210bc1fb042d 0x7ec10c421583f6 0x2ba62638abc8433 0x172a4f1c1fb13c5) (w 0x7e411345cb8b82 0x8ae0fc822a844f 0xe32114c1f90451 0xe0c1c7438d8706))) (q (q (w 0xece1c283b2871f 0x17c22f7c5c30bdd 0x170c2f645f18b86 0x8060fb82008bdb) (w 0x2832502c0971409 0x79c5434a0d90c6 0x2a6e1a38a9a950f 0x25aa552c27f1549)) (q (w 0x149c21f496b8812 0x27961c389e4887f 0x3a05ec01d0179 0x19e400746818d02) (w 0x3e33f800e8cf3 0x9ba01ac68f0069 0x1b64137467f8dae 0x9be36e826e8d1f)))) (q (q (q (w 0xfe215dc6e30575 0x1c7c1fc46d78e3a 0x1b7639183f88db3 0xfe2371c72507f1) (w 0x1ca422143f98e4e 0x1d2435c44438f02 0x1afe38186be8d73 0xd2352c7030d49)) (q (w 0x1c0c15d40358e06 0x1b1e3bd86c68577 0x1b5a33fc77b0cfd 0x1df439b46d78ef6) (w 0x19e63be86788e07 0x1b62347c77d0d1d 0x1db434c46d98efa 0x1a9e3b686a68d33))) (q (q (w 0x1b2a362c76d0d89 0x1db438446cb8eda 0x1c3e3b6870e8e13 0x9ba007c75d001d) (w 0x1d7436e426f8eba 0x1a7e39f869e8dbb 0x1af2355c73f0d55 0x1cfc38546bd8e7e)) (q (w 0x1c4639f87108e17 0x1a0238ec73f0e79 0x1cfc37146818e7e 0x1bd637b86f48dc7) (w 0x1a6a367c6f70d9d 0x235c011469b8dee 0x100e20180228def 0x8a1c3c3870045))))) (q (q (q (q (w 0x2354011471f9066 0xe061c080228e47 0x8a1c4c3890045 0x102401143fd87fa) (w 0x1c9643580228813 0x8a393c8cb0045 0x22fc01147299176 0x1cf646f80228e6f)) (q (w 0x8a39fc8e30045 0x230c011474991b6 0x1db645080228ebb 0x8a3bdc8cf0045) (w 0x231c011477d8f86 0x1f0e44380228f03 0x8a3cec79d0045 0x8420640238fd2))) (q (q (w 0x1fa641b840c8043 0x103200bc0170819 0x215c3f4401d803a 0x1bde42b86f6881b) (w 0x1c8a38fc1f50e3d 0x20d41c0472390aa 0x1c9641387248703 0x1ca2393c84b0e4d)) (q (w 0x20fc39b47299076 0x1cf642f873c8e6f 0x1d2239fc8630e7d 0x210c3ae474990b6) (w 0x1db6417876c8ebb 0x1df23bdc84f0ef5 0x211c3c0477d8f72 0x1f0e41587c28f03)))) (q (q (q (w 0x8a3c9c7930f39 0xffc4b540238fbe 0x1fa60ee89e48f3b 0x23aa05ec0110179) (w 0xe541f748338b46 0x85a41bc48d0b62 0xee1838a610076 0x215e0a2813b070d)) (q (w 0xc52435c35912e9 0x22863c488878d22 0x194245dc20b060d 0x230e2ed88bf854a) (w 0x281413282970431 0xdea10cc2350b5e 0x16dc1f6429793ea 0xea444948c7891a))) (q (q (w 0x178444948cb9112 0x82418348cf9132 0x235e2ce88ea91ab 0x1582461c8c30c99) (w 0x237e29c88db88f6 0x238e40783591145 0x193425184271185 0xe2c254496b89fa)) (q (w 0x2bae26284a693cb 0x35a576c33706fd 0xc0a577c2bf0592 0x2a965528af1808a) (w 0xf7a579c46b07bd 0x88c5184a299452 0x177c30b421f843e 0x2a941824a318b92)))))) (q (q (q (q (q (w 0x2bd608f867a954b 0xfe257bc5150cbd 0xc2257cc45f08ce 0x58a020c1c10082) (w 0x271430e4afb81ea 0xb841bf49c58aae 0x17042e1861695fb 0x7e40fb824a95ff)) (q (w 0x28de29f8a369603 0x1aba581c14b01dd 0x172a357c137001e 0x154a3aac6e30eaa) (w 0x47c18a4b05933a 0x2c263468774960f 0x92a585c5150aa5 0x7fc1844b0d8456))) (q (q (w 0x2c460378250961f 0x9be19e826f0de1 0x2c2a007c00f0d51 0x10a4059433d89d6) (w 0x1bc631f88b68d53 0xe82585c5e10b09 0x161a589c4270092 0x4541c04b158442)) (q (w 0xee41f34b17820a 0x142408984a49633 0x2c7621586509637 0x1a0258fc5050721) (w 0x17842c14b2181e6 0x1de4380837e9647 0x7439f4b258c86 0x382593c949002e)))) (q (q (q (w 0x2b1a594c0ad013a 0x2bc06b4ac78122 0xd8432f4b2b8176 0x17042e1861486c3) (w 0x2bd60948af4965b 0x26ca597c08502c1 0x90c0b049b382a2 0x2cce36081c49663)) (q (w 0xe8259ac9770cbd 0x70425484290086 0x13142524b378226 0x2cee2a184c09673) (w 0x2cf615782b30cc1 0x2cfe23986d70e55 0xc5a5a0c93f11b2 0x1aec34881610486))) (q (q (w 0x3e00780f89687 0x16125a2c0590b0d 0x160a5a3c2b3055a 0x2d125a4c43b0882) (w 0x1aec3bc4b4580ae 0x253c2a288209697 0x2d3e042824c969b 0x13ba5a8c45b0e41)) (q (w 0x1b7433d873901e6 0x170c32d4b538e42 0x2d5e1aa865e96ab 0x19325accb4b0c85) (w 0x2141ee4b5b8b92 0x155421c865a96bb 0x38c0074b5f8a3e 0x2d8e024838696c3))))) (q (q (q (q (w 0x22aa5b2c46d07bd 0x4143934b678c7e 0x7742628b3696d3 0x299a5b5c3491636) (w 0xbc1264a6780e2 0x24a40b1822116db 0x47c340863b00f2 0x2d0c53388c91092)) (q (w 0x1b54424892b0dbe 0x14245b54b6f8d76 0x49449887f3102e 0xd4c1bd8b430672) (w 0x23f431f88ab16de 0xb7c3d382d905a6 0x2d0e32187790e02 0x5c010801d0e4d))) (q (q (w 0x2dbe08a873c96d7 0x2dc634687750c85 0x1ade0b186b704a1 0x12a25b9c71b0eed) (w 0x7ec5b14b758226 0x27d64fa864296c7 0x13025bbc3371649 0x2dee08d8b798a22)) (q (w 0x197a5bcc3a316f1 0x10942874b7d8a3e 0x17543274b7f894e 0x12a5c1c3471703) (w 0x14243d74b85884a 0x19943284b878f1a 0x2e2e01083889713 0x18dc499835b16cd)))) (q (q (q (w 0x190c3bc870106fa 0x1d842f64b439686 0x166431d8928971b 0xb6436f4b439686) (w 0xd241844b8f85a6 0x19945c14b918226 0x2d0e5a1890c9707 0x8400b801d0eb9)) (q (w 0x2cd437c4b939226 0x4145308ad8972b 0x2d5c4e94ad99306 0x1ad437d837a972f) (w 0x2e6e4bb89b49733 0xdf24dbc9b706f9 0x8841264b95972a 0x2e7e4af8314973b))) (q (q (w 0x2e8608d83a30981 0x129425384250741 0x2e9600981051747 0x253a582cb050cbd) (w 0x2e025d3c8210a42 0xf6a5c0c2831466 0xd243fc4ba98716 0x2eb600e8b629757)) (q (w 0x1d4a5d7c35b0629 0x1a4418947538d22 0x147c28a86e29763 0x147c28a87209767) (w 0x25240108b26976b 0x26be4d78552964f 0x8a5dbc1fb0605 0x2e2a5dcc113022a)))))))) (q (q (q (q (q (q (q (w 0x1d225c5c3b50776 0x2eee4a08021003a 0xe225cfcb9f0df1 0x2441f64bbd820a) (w 0x2ee60828bb8977f 0x2f06048849107d9 0xd6c5cd86f906f9 0x2f1608284a69787)) (q (w 0x92a578caf10609 0x1a445094bc78442 0x2f2e02e83e69793 0x26762a9899d0cb5) (w 0x2f362e985050c99 0x2f3e17680bf01b9 0x2d925e8c1251025 0x10ec2aa4b658102))) (q (q (w 0xc7c4554bd387ae 0x116c5e94bd590ea 0x2f5e039816097a7 0x2f6609283590629) (w 0x15525edc4270741 0x1bc1314b499692 0xd5c112831297bb 0x10e421a858297bf)) (q (w 0x22e25a4cb4917c3 0x2f8e1c2838307ae 0x2f9606f803701b9 0x1dda5f3c2db06fd) (w 0x11b42aa4be98e8e 0x2fb6099822897d7 0x37406f80370165 0x2fbe08d831c806f)))) (q (q (q (w 0x2fc629d84750ad1 0xfc21681b70165 0xfe06c80df0536 0x6de050810b02f5) (w 0x12c214dc66b0c99 0x13f4255442d8a22 0x2fd62e4857a97e7 0x21da515c3a91455)) (q (w 0x2fe62cb8bf78c7a 0x154c4cdc99b0965 0x2ff65f4855497f7 0x254a5ffc06b0639) (w 0x4fc0bc4c0192ba 0x301604681e11807 0x21da603c1310965 0x85a604c86d0b2e))) (q (q (w 0x5ea605c0490ade 0x85a606c17500ba 0x1764329421794c2 0x17441088574981f) (w 0x304e2ce887c9823 0x12ca60ac95d0965 0x4ac3424c17825a 0x30661fc84b30242)) (q (w 0x179c1d2843f0885 0xe54251443f92ba 0x129260dc4cf0887 0x257425a4c1d8986) (w 0x308627e8654983f 0x2602611caa10cb9 0x13ec00e84751796 0x2f2e1dd84f10942))))) (q (q (q (q (w 0x12d2612c1f90625 0x2043cd4c27825a 0x116424983d91853 0x5821ecc383070a) (w 0x257c3b74c299852 0x30b61ad88e09857 0x30be25180470949 0xdf2618cb170949)) (q (w 0x3ac1c04c3386b2 0x1a2628d8688986b 0xe146134c37946a 0x221e44387349873) (w 0x198a61dc12d184e 0xb340eb4c3d8bf6 0x43461a4c3f8cc6 0x4c428e8bfa986b))) (q (q (w 0x310e26889929883 0x2962622cc271181 0x29661c183850b3a 0x134c4608c270f81) (w 0x296445c8c47898a 0x1dbc3bb895d0e36 0xe5445c4c49870a 0x190c2ce8c4b9192)) (q (w 0x312625284a91892 0x3124626cb171109 0xdea627c4e3117a 0x193419b8665185a) (w 0xe146234c518ca6 0x314e2e688c8988f 0x15fc62ac63b1199 0xd6c51a83131182)))) (q (q (q (w 0x257c4ae89770ee2 0x199437c86fb11c2 0x15fe1c2864d18a2 0x315e46c8c5198a6) (w 0x313e46e84e3189e 0x138c3358c530c99 0x22f4618888498b3 0x2abe55786429863)) (q (w 0x23042ce8c5b984e 0x310c26188b90f82 0x232445e88851836 0xe1462c88d91862) (w 0x313c46288dd09c6 0x22f460d88b8989f 0x3176321859d1192 0x159a62fc4d11179))) (q (q (w 0x22e2630c66b0926 0x313c44f4c63891a 0x25f61c2897c989f 0x162c632c6351199) (w 0x23841fa83850bde 0x2b405f8a3e8b17 0x236251fc8d3106a 0x198c3328c679892)) (q (w 0x258e51f896298d3 0x84c2558169060d 0x75c44288c9073a 0x14241c08c6912c6) (w 0x30d41a881db0302 0x23224b1c35b11c2 0xcc444283090426 0x31a61c08a3f8326)))))) (q (q (q (q (q (w 0x4c51f4c6b81da 0xb6c529858a947f 0x294e468883105ca 0x21a42c5859f0495) (w 0x1b8419281ff0ec2 0xcdc19d83050612 0x12d41878a5306fe 0x1c0436a895d0e9a)) (q (w 0x20c41c287790ede 0xd4c1ad835711a2 0x294e6248c568b17 0x20d43328c3d1701) (w 0x16446324c5791a6 0x162c3218c5711b2 0x28fc1c08187110a 0xd6c4708c3506a2))) (q (q (w 0x22f446e89630fce 0x842828a528b17 0x3046348a3f91a6 0x162c3cd81e103ae) (w 0x23744b18c6b06a2 0x294a2c5c8bd186a 0x162c28889ad09d2 0xe1445e8c3511ba)) (q (w 0x31e06381d68b17 0x1aac05580f7033d 0x20c45c782df0d3e 0xfcc006800511a2) (w 0x21a41928304800b 0x1f9c19c8885000a 0xa2452984e90a12 0x1afc1bd837d066e)))) (q (q (q (w 0x5640be87790e02 0x82c1854005986a 0x166463240f7864a 0x1a7e19288ba833f) (w 0x2214464819f10d2 0x1661a80050c86 0xe1451a851b12e5 0x1600288bc8d57)) (q (w 0x313c2c586ab11c2 0x1cd22c5c8dd113e 0x25f428e81311666 0x162c355c80b06b2) (w 0x9822c5c89f02fa 0x86c19288c90416 0x190c18988850b1e 0x6a419c87e692c7))) (q (q (w 0x1a8406d80df0d1e 0x3343cd80b90146 0x1ddc3a3855508b2 0x234441883f512c6) (w 0xa2416886910016 0x71c15880b506f6 0x1c041be817d0d82 0x13bc2a940cd86b2)) (q (w 0x91432187770e8e 0x1c0c34783390626 0x21a416f80b90d42 0x71c14482b1019a) (w 0x1a44360837b06fa 0x234441883f50e02 0x5f41fb83f30016 0x30d452940b986b2))))) (q (q (q (q (w 0x154c27488dd117a 0x237205cc0b90e96 0x2e429088e1000a 0x16462880b06b2) (w 0xce409a86ad0db5 0xdf418a8bdf0512 0x1de4380869106f6 0xefc46685970c86)) (q (w 0x22e401085430982 0xe741ca87e70702 0x2ba46188b1b084a 0x232445e8885098e) (w 0x234441888d311ba 0x70c0ac800d0016 0x2382005c8c10286 0x2e61ad800d8c6e))) (q (q (w 0x162c46080050016 0x16627889f118a 0x63a005c5351525 0x158a066c1e903c6) (w 0x12d209ac53508ea 0x2dcc1ed41a9870a 0xac64c98884838f 0xfce45e800509a2)) (q (w 0xfd601080170701 0xfde46e84fd1179 0x2322002c00507e6 0x11b451443f38416) (w 0xe142d183da8b17 0x166462a46ad8706 0x2a40bb470390d2 0x258e1c28b1491a3)))) (q (q (q (w 0x1ab44b9cb730c85 0x190a356c0850b46 0xe5425349ad848e 0x31e29d80c69453) (w 0x198a549c53d0cc5 0x2f7e2fc8b338a8e 0x309a61ac5090ca5 0x1942632c76f12ba)) (q (w 0xe02634c3310a0a 0x318a635c0eb0222 0xfcc19443d987b2 0xd24631c3050612) (w 0xdc462b4c6d81d6 0x31be46988351702 0xfdc4ae876f18b9 0x230262ec385184e))) (q (q (w 0x31bc46c8c5d0c6e 0x22f2638c6670a7a 0x308c2c14c738986 0x18ec46685910bc2) (w 0x31d61c28c5d1182 0x30c663983f71861 0xd6c6188c3b1181 0xe140c38c7111c2)) (q (w 0x6441988c629863 0x3ac44f8c310323 0x23740028c6d0f82 0x3ac0c84c31989e) (w 0xdec19b8c628323 0x257431b8c449877 0x286a622c3850ede 0x21a4631c8b90416))))))) (q (q (q (q (q (q (w 0x190c2c7819f0b3a 0x151c62b88d9188a 0xd441ad88e1147e 0x15ea0cfc18701d6) (w 0x192c51fc8b9072a 0x15d2325cc4914b2 0x192c46c8c458b9a 0x163c381820b0612)) (q (w 0x1c5c61386431182 0x1be437d895d0ee2 0x232445e819f1876 0x31b461888c50322) (w 0x143e08c4f070a 0x221407588dd113e 0x12a41ce88c88323 0x67e1c084fd189a))) (q (q (w 0xc1418482090651 0x23740cf88bc8c97 0x1424529419f8322 0x192a38bc7e718d6) (w 0xcc4442864b962e 0x22f462781970326 0x1c5c00281910702 0x23740cf88c5117a)) (q (w 0x13f46174005913e 0x4b44438c388323 0x1c5e28288bc833f 0x5c2443c1e11421) (w 0x1b4a508c1e10146 0x129a369c12d070a 0x1292529c4a5084a 0x17dc3164b7f96fe)))) (q (q (q (w 0x30ee16f837c9863 0x160a626c6f912a1 0xd6c32e4aa19542 0x12e609684b8989f) (w 0x12aa62bc35b12cd 0x109c2ed4c6b89f6 0x31c61e084c098db 0x63c00e8c7782a2)) (q (w 0x31e600c85030a02 0x309a61bc385186d 0x1a445d747158e2a 0x1164288856098f7) (w 0x31fe27e864c98fb 0x139422384870039 0x582640c5650ad6 0x7946144c838102))) (q (q (w 0x32161ca85729853 0x238250ec2211439 0x1ddc3214c87986e 0x29642ce89729913) (w 0x236433288dc92e7 0x321c45c8a5992e6 0x322e2698abc990f 0x167c183820b10d1)) (q (w 0x1dbc0ae864301e2 0x309c39a895d0d76 0xe5464587c1025a 0x236446488bd110a) (w 0x23841c288dd0cca 0x16d450d4c8d986e 0xca4648c20b191f 0x322c45e88c9110a))))) (q (q (q (q (w 0x232445e8885072a 0x321e44f8c87191a 0x22f4575c39515d5 0x321c4608c8d9192) (w 0x1f0435d815d01e2 0xd6c52c88e09927 0x1a4464988b9062a 0x8d44664a59913e)) (q (w 0x22e4105859704c6 0xb441248c8d10d2 0x5741be806f01e2 0x257c35c86f902c2) (w 0x23242c783150dda 0x1de432188850172 0x321c460800514b2 0x7205cc7c1113e))) (q (q (w 0x131458f42498a86 0x324e2e6857e94b3 0x31463f3850918a1 0x11fc2b9862108ad) (w 0x290426081f30936 0x7413d83c1018a 0x15fc27185050326 0x65c08d88d30b9a)) (q (w 0x202c45e867118a2 0x153432b866f024a 0x321c46087c10172 0x23240028019113e) (w 0x3664388c1001a 0x22f42e985050afd 0x151400e866f0ce2 0x202c00684e50a86)))) (q (q (q (w 0x234c3e080b9024a 0x23042a6889f000a 0x4244ee400d990e 0x741e08b3a8173) (w 0x264c52984e3031e 0x131c05c8885021e 0x51c00c88d3117a 0x131c05c45459182)) (q (w 0x15342a2866e8aff 0x1394124818e8a8b 0x641dd8a590982 0x18860a380b90493) (w 0x230400686370a89 0x2aa2006c005190e 0x188446e45458662 0x193a310c4c711a6))) (q (q (w 0x15fc2e689930a8a 0x236446e88c9110a 0x131c31088b912e6 0x3400288bd0032) (w 0x64c634801c8a8b 0x188600c84e50a8e 0x2af2554c4e30949 0xcc4184864f0ae2)) (q (w 0x232446e80190326 0x2e4442810f1552 0x31ba554c8bd11ba 0x1734310864f0662) (w 0x25cc47088d913ce 0x2214310c8d3186e 0x134c45c88dd1192 0x230435588bd1552)))))) (q (q (q (q (q (w 0x227c002817d0a8a 0x1dbc321417d801a 0xeec4d388c88a8b 0x311c32188c10b1e) (w 0x1d0c4ae87711872 0x26b433b46ab8e82 0x30e44ad895d0ede 0x128a4adc385025a)) (q (w 0x256c4d3c8c1098a 0x22f24adc55309d2 0x109c00e49ad8a12 0x65445e85430952) (w 0x19443268331035a 0x139400c88d3135a 0x7438b8650935b 0x63c0c985430662))) (q (q (w 0x6446984e5135a 0xbd423f80bc8e2f 0x25cc43488d9011e 0x7cc26288b90d5a) (w 0xf0406281d70982 0x740a882750666 0x10ac0c781930a1a 0x234c328864f09c6)) (q (w 0x10ae3e0854d0032 0x22e445e84c50491 0x193462988d912e6 0x64c0c684e302a2) (w 0x64469842b0662 0x340be88dd0e2e 0x314c6334249800a 0x1424328864d035a)))) (q (q (q (w 0x227c0068249117a 0x188463141ad91ba 0x91c405858f10d2 0x221443581610c86) (w 0x1dbc18b88c9117a 0x1cd44ae86910d76 0x6b4460812d1872 0x340be87c111ba)) (q (w 0x2362006c89f000a 0x310c3e08c5918ba 0xcc41528193069a 0x5f627e86510c9a) (w 0x231426884fd0561 0xd6c0cf87c1001a 0x640be866711c2 0x34462889f000a))) (q (q (w 0x424252417d917a 0x5f428188bd09a2 0x67a0d6c00d118a 0x22f20cfc667185a) (w 0x1f040cf888513ce 0x231444f817d035a 0x14dc0c7417d801a 0x3140eb41ad89ca)) (q (w 0x64c00e81510666 0x31e42ae8501031e 0x92600c81ad09c6 0x74215c5d71191) (w 0x31cc26086530782 0x63c0c981510662 0x234c1248019035a 0xd6c63a88d8831f))))) (q (q (q (q (w 0x63c31b88e118b2 0x31cc460418f8f82 0x92600688c502fa 0x157645e8b1b1109) (w 0x1572310c1ab0ca1 0x5f4460818f0492 0x227c002800d118a 0x9263358c80831f)) (q (w 0x140c198842b0ca5 0x14d40d68195003a 0x6446984e50a6e 0x160c4e589a4832b) (w 0x23843cd85e105ca 0x199c22c848911b2 0x742b285630492 0x234c1c280cd18f2))) (q (q (w 0x23342cb83c10032 0x13041dd88b90786 0x22f2066c1470996 0x65406684e30562) (w 0x5f4460818f0996 0x1600688c5000a 0x2362006c5371365 0x11641ec8be30b3a)) (q (w 0x165c62a40cd9172 0x1600288dc82fb 0xf9a0c7c4e50efd 0x22f20cac4810726) (w 0x14f42b341ad899e 0xd6c0cf8c2911c2 0x2f6418a88dd1016 0x1aec348812d07ee)))) (q (q (q (w 0x3341c28c270e6a 0x230461387310e32 0x33645c83850986 0x5640668c7309b1) (w 0x1f02066c1ad113e 0x2652066c0cd18be 0x6b646e819f8cd6 0x43c124c3950955)) (q (w 0x4f407e80ee8563 0x26044fb801c8787 0xfdc0d688c88857 0x234c00e83f4835b) (w 0x138e0a38c7087eb 0x51c1dd81950855 0xe5455e4195812a 0x157606688bd0857))) (q (q (w 0x230238bcbcb0945 0x3c458b871712da 0x12aa38bc8d3070a 0x22f41ca871707ee) (w 0x33444f855d0f82 0x1c5e29784e68abb 0x22f22aec55d1191 0x33646e80cd15ba)) (q (w 0x18dc470835b18e9 0x1dbc4ae8c271182 0xe1408787c10c86 0x33445e88b90b3a) (w 0x227c0d688d90aba 0x6b61ad8378819b 0x198a2aec53109cd 0x2212224c4470892))))))))) (q (q (q (q (q (q (q (q (w 0xedc1f240cd819a 0x1cc61708bc28e33 0x2eba3bfc95f17b1 0x11bc30d496d825a) (w 0x3fc1c049ad85ca 0x27de170861a9397 0xc52554c74d0b0d 0x267c3304bcb8236)) (q (w 0x30a6054803a97c7 0x2ae2616c349139d 0x11dc3184c378692 0x21a435688b898a3) (w 0x260a62ac5b30b62 0x15ea62cc89f188e 0x163c4648c5d873a 0x1bec3b88c530c86))) (q (q (w 0x18dc470835b06f6 0x564325833711ba 0x227c35688690412 0x22f44ae8c591172) (w 0x31662c786428c97 0x23241048c5318b9 0x190c2c7870311ba 0x192e45e864b0ede)) (q (w 0xcdc38183f30611 0x1be43b789510c86 0x2c0c405877f113e 0x1458b864b0702) (w 0x256a1f9c8bd113e 0x311c1ca89b30a22 0x22f444f86ad1172 0x15d2325c0cd118a)))) (q (q (q (w 0x315432588690416 0x2374464880b0b9a 0x227c3bb874717b2 0xfce4ae895f07e6) (w 0x163c105817d147d 0x23242e6870302fb 0x22f41f9864311ba 0x1ab464288b887e7)) (q (w 0x23242e6817d10d2 0x1dbc321858f11ba 0x28220bec8bd07e6 0x91c519886905d6) (w 0x5843218ab900de 0x1dbc332821b18aa 0x19dc46e88c90d76 0x1a2439a895d11c2))) (q (q (w 0x5f44608c39025a 0x227c4698835070a 0x5f644280cd118a 0xe543558a4f07cd) (w 0x2c5c1dc849d09d2 0x141427a83f5110a 0x25cc45c88bd11ba 0x231444f817d11b2)) (q (w 0x167c6444247819a 0x25c0b188690d72 0x3c458b824700de 0x5f446c89731172) (w 0x33446288bd110a 0xfa41db88cc848f 0x1bc22c858f0b22 0x1dbc0b085570c86))))) (q (q (q (q (w 0x1cd44ae86bb0e82 0x32344608c39025a 0x13d428283f5048e 0x22f41ca88dd09d2) (w 0x5f446c89731172 0x91e06688c5113e 0x5f446c8c491179 0x91c06688c5113e)) (q (w 0x3c436989a6876f 0x22f41ca8247076e 0x5f446c89731172 0x232406688c5113e) (w 0x91e574888482fb 0x25cc45c88c9072a 0x5f43e080cd118a 0x16c41ca83e4876f))) (q (q (w 0x1f021f9c3b508ee 0x21a2123c17d048e 0xd941058a2d0442 0x18ec4058575119a) (w 0x51c26085110a86 0x20d444283c30806 0x5f43e08005113e 0x18dc47088d90b9a)) (q (w 0x1dbc3a689628c97 0x16943218869119a 0x19de44f858f0b66 0xf041c083c31109) (w 0x91c1ce86770c96 0x5f43e084c7000a 0x13d41fa83b711b2 0x2322002c8c90a0a)))) (q (q (q (w 0x17e431442478cee 0xf5c47084590cca 0x1ddc4ae871b146a 0xe0c1c286430ede) (w 0x23242e680cd118a 0x15d410588848707 0x17341c185a310d2 0xe0e46c82471192)) (q (w 0x23221dbc9cb1451 0x91c1c188b91356 0x2841db424791b2 0xe5426983eb012a) (w 0x28410a8a1a8707 0x11141f78abd0152 0x17641ca84d30706 0x25cc45c88c9190a))) (q (q (w 0xfd400288c1048e 0x334462850509ea 0x221a1c1c17d0f82 0x2940f080c1007e) (w 0x155c22c84710f36 0x25f40d4880b0236 0x1dbc3bb895d0e8e 0x134c1c1858f0c86)) (q (w 0x230412389731172 0x227c06688c5000a 0xfd4274817d0f82 0x1646e850509ea) (w 0x18ba0d4c51d0aa5 0x1445e42478892 0xac626982b0800b 0x22e44b98c9311b1)))))) (q (q (q (q (q (w 0x227c46488bd0562 0x334462817d0f82 0x16002888511ba 0x33608784c70949) (w 0xfba0bec63f0009 0x18e44704383891a 0x23321dbc0050a36 0x3fc51443c38c7a)) (q (w 0x192e04a817887eb 0x2af44424677828a 0x18f400246ab917a 0x1c0e33589ce8da7) (w 0x1cd62e686650c99 0xe1455783b70961 0x23144608597076f 0x1dfe45e84d1098e))) (q (q (w 0x1dfc45c84d31179 0x1aae36988cd0d56 0x1932369c2df04a1 0x227e27e877f8cce) (w 0x310a4adc10f060d 0x11c0bb43f787ee 0x165c1e14963807a 0xfdc4424973800a)) (q (w 0x28d431f88c087ef 0xfdc462863911c2 0xe14321876f12ba 0x25cc62543f7800a) (w 0xc1a1fbc3f70d56 0x5da355c20b01fa 0xfdc45e49739852 0x25f61c28b2287ef)))) (q (q (q (w 0x26324d3c6cb0455 0x236445c88690b9a 0x163c2c885970b32 0x19ac62a89f8931b) (w 0x25f446288d907b2 0x177c31c88e10a36 0x1d3438d84b10b06 0x190c3b7877712ba)) (q (w 0x237446488bd131a 0x23041fb87c1070a 0xc121ecc005110a 0xf641e1497d863e) (w 0x22ea0bec17d000a 0x1ab43e043d9863e 0x2741f346ad87ee 0x5c0108736931b))) (q (q (w 0x2aca4e5c903003a 0x42c39b49cf86d6 0xb043034a0981fa 0x2abe1058302947f) (w 0x2c0e11882eb04cd 0xfbc22780610795 0x18ec1e24b1787ca 0x12410a4b238b1a)) (q (w 0x30e62b9829f1853 0x160c2c382b7044d 0x2b5e23c8ad6988f 0x190a624c3430ca5) (w 0x843be4c4b8b3a 0x314e3e98017003a 0x1c5a62ac10501dd 0x303c1414c5d89e6))))) (q (q (q (q (w 0x303e1b683691466 0x24e2199c3330325 0xc5262fc5970b3a 0xa0a631c95f025a) (w 0x19341528c67865e 0x5c5dd4c698ca2 0xccc0e94bbb9282 0x2a4269817a8667)) (q (w 0xe4627d839098df 0x115616684550c09 0x12ca302c4350765 0x28c4124c718a36) (w 0x31ce17282e10f22 0x2c0263ac9771519 0x2e640ae4c7985c2 0x320614c825e9733))) (q (q (w 0x2132568c1f915a1 0x169c585c8591616 0x321e2c781f90b62 0x2d3e0fb81f9169d) (w 0x20942d485b31615 0x7e46438839169e 0x1d343bc86d50b1e 0x45446a4b0b8ede)) (q (w 0x32262628982990f 0x1e42646c5b31091 0xb44172825f011e 0x28cc38f8b25045e) (w 0xf641818105066e 0x7d464388490416 0xc7c42e858f10a6 0x323641e8c8d10b2)))) (q (q (q (w 0x154c649c4e90951 0x1ddc42087470a36 0x2984605864315d2 0x163c41e810f12b6) (w 0x32363db8321191a 0x3236646863910c1 0x212264ac5df0b09 0x21843218b0b9616)) (q (w 0x32362c78c8d0c72 0x1edc64bcae31079 0x18e44308c591616 0x2c2e646884510ba) (w 0x323618f810b11a9 0x20f264cc3d91091 0x42c38f4c9b821e 0xe41324c9d81fa))) (q (q (w 0x2b4c4004c9f8412 0xc6c64f871f029e 0xc7c585811b01d2 0x18fc420863910c2) (w 0x7d4519885c8637 0x327e18f830310a6 0x8b418e82bf04c1 0xc6c18f8b0b193e)) (q (w 0x2b4e0938ad28637 0x326418d820b1091 0x326626989828637 0x57264fc48d0c59) (w 0x41438f4ca196b2 0x328e387875a8e3f 0x21725a7cb71169d 0x18b45b8c8490b9a))))))) (q (q (q (q (q (q (w 0x177c42c87910922 0x161416882e105be 0x1dbc36a874d1602 0x20f2652c1f90ef2) (w 0x2c2c4d5c85d1356 0x21642d188391092 0x329e18d88250b3e 0x32a624981ed01bd)) (q (w 0x135433785cd1091 0x1244318862d07da 0x178442c82df0f22 0x161441c83a30bbe) (w 0x21044268ad10b0e 0x18e431f863d10c2 0xb443b7874d1616 0x1b54126806f1602))) (q (q (w 0x7dc0fc86430ef2 0x32ae18d8825194e 0x2114656c51b0cb5 0x21842ef876f12ee) (w 0x1e44248862d0be6 0x7dc0fc824d00fe 0x2c04170885905a2 0x329442687790daa)) (q (w 0x1edc5a788390c86 0xc6c4128cab194e 0x19ac42e4ca59616 0x21642488633194a) (w 0x2c041688b0b05c2 0x1fc3c88b4f1072 0x1b541268cab0f6e 0x7dc0fc86430ef2)))) (q (q (q (w 0x2c2e18d8825194e 0x2c2c1708b7110b1 0x190c3bc86d51602 0xc6e18d8825194e) (w 0x2102585c5851099 0x58a18dc31b0c7e 0x18dc4304b4f80fe 0x31e62cf8c78994b)) (q (w 0x3112653c4fd0199 0x32ae2c788490416 0x7e4657ca131949 0x1bac3a885849963) (w 0x28cc64e83048ea3 0x32ce1328231046a 0x32d62ce8cab10b1 0x284c65bc95f0a89))) (q (q (w 0x82c50d883c9973 0x32f641c8cbb9092 0x32c418b812d1081 0x110c4244cb183f2) (w 0x32fe41e84cf09fa 0x32d665a85a31049 0x1dbc3218cbf1072 0x325c3db8cb112be)) (q (w 0x299264bc31b105a 0x9041944cbf8422 0x330e65b83169983 0x32ba662c58f03f2) (w 0x210432187790d22 0x7e42c78cc5025a 0x32be3db831b105a 0x331618d835b1059))))) (q (q (q (q (w 0x322451489b30e3d 0x20f44248511098a 0x190c65a88390cbe 0x257c348876f0f12) (w 0xc6c4168cc5184a 0x291c400471f9082 0xc6c41681f90e3e 0x21046528c97108a)) (q (w 0x116464985568e3f 0x584078806f07d2 0x21241d1839502ba 0x32d441c8c27107a) (w 0x32bc64b88450c86 0x1bb43a38a430d72 0x4b418b895f0ede 0xc6c41687b70e3e))) (q (q (w 0x26ac424471f83f2 0x190c2c78cb51072 0x1dbc63c8859107b 0x1a36375895f0d1a) (w 0x190c41e859f10b1 0x1d8434d80888dd7 0x93458085ef05be 0x2b442c28587075e)) (q (w 0x18d442683af8b32 0x1dbc36a874d18f2 0x18dc42086eb0ef2 0x20943468a1310c2) (w 0x7e438f8159064a 0x9b40fb80090006 0xeba346c31b105a 0x7dc004800303f2)))) (q (q (q (w 0x1d343bc86d504da 0x11642aa40038ede 0x245b886288013 0x177c25788390b6e) (w 0x7e42c2858715a2 0x1ddc3a3876f0e9a 0x4b400188251956 0x325c42286371082)) (q (w 0x1a4418b88610c16 0x7e418d882d0ef2 0x18d44264003907a 0x284a001c8610006) (w 0x20f43bc869103f2 0xe001831b105a 0x7de41c8cbb1049 0x190c2c78cb50b3e))) (q (q (w 0x32ca136c00310b2 0x213442480a90416 0x167c2c88839104a 0x214c0fa858f196a) (w 0xebe00188590d1a 0x1b540018c7910b1 0x2842375c26d0ef2 0x97c3c8822f193a)) (q (w 0x2c941688c7305ca 0x214c0fa83371466 0x46c00188590d1a 0x82c1d781f9062e) (w 0x200437588251092 0x1de43488c2506b2 0xe18d882d04da 0x20940018c9b01ed)))))) (q (q (q (q (q (w 0x2102001c8490dd6 0x32f2136c12d0c6e 0x1dbc321858f196a 0x1bac4128cb112be) (w 0xc6c41680030f6e 0x172419b86528007 0x155c30e8b2509d2 0x20921d7c2e508e2)) (q (w 0x1de436a8c79155e 0x2c2a346c6431092 0x1bae0fc85df0bfe 0x12bc26f84ed132d) (w 0x2d2430985550aae 0x8c442685850b0e 0xd4405f86eb059e 0x25441bd83171002))) (q (q (w 0x1d343a388250f22 0xb8417287010d22 0x1de43b7877705a2 0x7e432b8643164a) (w 0x2182375c8511062 0xd243ee86eb141e 0x7e434683371466 0xc6c416885303ea)) (q (w 0x1eda0facc97108a 0x31e4412832504da 0x218432187790daa 0x32dc6128317198a) (w 0xc6c41681f903ea 0x199465c886083eb 0x20b40fc81f510b2 0x19c20fac0030636)))) (q (q (q (w 0x1dbc0018c97107a 0x20b40fc8a1312be 0x7da0fcc8610636 0x199442c859f0b3a) (w 0xc0fa858f03f2 0x7d628886628007 0x1ba432e41f78bbe 0x109c1cf41f986b6)) (q (w 0xc6e1928a1084db 0x12a2001c00310b9 0x17e4628468d872a 0x1bae1d18a788dd3) (w 0x176a38fc4d51385 0x2be23c8c42f054e 0x31c23dbc08b0d36 0x1f7609686898d12))) (q (q (w 0x28c400c2e91539 0x20b6223856a904b 0x13ba418c35f06f5 0x146c2a948398826) (w 0x1234267856a907b 0x211608d84b29083 0x15a2424c049073d 0x2b72426c1ed0926)) (q (w 0x1bc1ef48518986 0xe001882890a7 0x321fbc3f70f81 0x43c504400d8992) (w 0x110e26284428f83 0x20da1fac4d307e9 0xc7c46a4829899e 0x216633488de906f))))) (q (q (q (q (w 0x30da09ac4c90269 0x16b4581485d8cca 0xfce26283f290c3 0x1e72355c3250d55) (w 0x133c56e479d89ea 0x237e00f8ad891ab 0x8620cac4cd0329 0x199c4b542198022)) (q (w 0x1d562e0875492d7 0x10fa4cbc5a317f1 0x25c10c443f8a4e 0x10fe22e843e8433) (w 0x2c824d5c5991251 0x30b24e1c00301ea 0x845d64a098a06 0x291e55b8c089423))) (q (q (w 0x28be5518a2f0f89 0xc5a3c8c7910381 0x109c32a4a798442 0x21262128848884f) (w 0xea454ec1210969 0x25be4b7815c9547 0x1612568c32b0625 0x15bc1d04ad98566)) (q (w 0xea42c14b018092 0x289e513876e9607 0x1952585c92d16d5 0x15822eac5d5068e) (w 0x12ca32ac48d099e 0x4f439f4b218242 0x30ac18a4b49828e 0x2dc61d484b496d7)))) (q (q (q (w 0x12ac1c5871507ad 0x155c60f87408e2b 0x1c56096871509d2 0x64a5d6c1151779) (w 0x2ef60eb81d903b6 0x17c25fcc12f062d 0xa1c1004c09856e 0x4f407e8174850f)) (q (w 0x43c10b895a984b 0x30ae1d084a8842f 0x30b6290851d1231 0x30b4409851b1045) (w 0x30de46b892e985b 0x314609885290965 0x31ce238846d11e5 0x194a416c82d0ac9))) (q (q (w 0x130c54c4c798a06 0x186c14587549927 0x267c54f428b8c2a 0xb241518c66933f) (w 0x7544e081bd037e 0x41445d8ba498cf 0x17403084c0992f 0x1d8e3b186609937)) (q (w 0x196a4c6c3971319 0x14942594c9d8a46 0x1c4c1d94525824e 0x148c29389d28e27) (w 0x11f400b4ca58006 0x176432644898912 0x104c2a94cab9186 0xc5384caf8aaa)))))))) (q (q (q (q (q (q (q (w 0x87e001821e94e3 0x19e233ac0030ce9 0xc34246798006 0x19ee001867a8d0b) (w 0x1b7a340c0030d01 0xc37046df8006 0x1b6e00186da8dc3 0x1a3a33fc0030cfd)) (q (w 0xc357468f8006 0x2e5e0018b968d5f 0x2e3a4e9c00313a5 0xc1374b8f8006) (w 0x2d4e0018b5284df 0x2d82007c003001d 0xc57a4b618006 0xe0018c1895eb))) (q (q (w 0x306616884590c65 0x8a2658c3951925 0x1ce2659c6810d9a 0x1ce641c86dd8dba) (w 0x39607180e50389 0xeac2f6867b0eb5 0x7164a98a35087a 0xb6e59f82db13a5)) (q (w 0x1eba3adc2d114a9 0x1a5241cc8f508da 0x32d60458a558cea 0x1e0265bc46b0c35) (w 0x24840108017003a 0x174c24186289973 0x32f634283f89977 0xdec1bf8353171d)))) (q (q (q (w 0x109e2128426998b 0x1dce3ea87730f89 0xa9615382a50381 0x1634153c1fd0ddd) (w 0x18ec1e384c08ddf 0x149c1d284b0998f 0x149e18f8302874b 0x332628c85130e41)) (q (w 0x2b2a665c2b30bd9 0x2542565c10b0642 0x33361ac83151376 0x434667c4d30955) (w 0xc7c6434cd1872e 0x335608a84a899a7 0x321266bc5c50c9d 0xf1266cc5c50b4e))) (q (q (w 0x43c18243c580c2 0x1c8438783b299b7 0x33762e28c848e1f 0x337266fc221049d) (w 0xea41eb4ce18b6a 0x339609686e699c7 0x1fe2389c6850e25 0x11c1cf4ce7986a)) (q (w 0x1714200830b0af2 0x240c66e8b0a99d3 0x33ae20584070802 0x30a62ba8c290ae5) (w 0x1bda676c12f0965 0x2ef2677c0fd0216 0x33c600c806900ca 0x33ce09e80ff02ed))))) (q (q (q (q (w 0x124c314866b1289 0xbe42e285c719eb 0x33de13e827705ee 0x64a5e1c51b1785) (w 0x7660eb81d903ba 0x25244588bc31225 0xb4431a863d0c76 0xe2267bccf71242)) (q (w 0x190a023c04701d6 0x335c4a24cf995c2 0x33ee168837f066e 0x24b267ec321042d) (w 0xbe467b8cff8b4a 0x24b267bc27d04ee 0x15d2680ccf70b52 0xa0413e892d1362))) (q (q (w 0x2f243bc49b18b8a 0x340e4d888969793 0x1de267bcd0119ee 0x18d44a44bb19762) (w 0x259c4a04d0186b6 0x24da682c7ab05ea 0xb4451c4d0792ce 0x24da684c7790e02)) (q (w 0x34164bb8cf71a0a 0x1bda685c35713a5 0x2522686c1390412 0x23c2687c35b0c6e) (w 0x33762cb892d19ba 0x344604f820904c9 0x2072689c67b1769 0x8845094d1586be)))) (q (q (q (w 0x34663bc86911a2f 0x17142e38cf51241 0x9f413b82f905ee 0xd440ec4cf59a06) (w 0x38c01786ae83b3 0x9440b081630446 0x16640428cdf049e 0x18fc68b88b08d5f)) (q (w 0x166432187790d22 0x340c67b893710f6 0x346e28d89529a2f 0x1dbc4ae8d171226) (w 0x33d467588f10c86 0x21ec67b89370b32 0xd441be4cf59a06 0x252268ec2d11a2f))) (q (q (w 0x33d667a8d1f8c72 0x7fc2e285751259 0x1de411086d50496 0xb4467a86431162) (w 0x33dc49b887b0b32 0x29540444cf59a06 0xec409984b494ab 0x348e4a989129a43)) (q (w 0x190c3bc87011a39 0x18dc2888d229a3b 0x3474691c5c70cc6 0x24dc321876f12ba) (w 0x347667a858f19ee 0x23c4692c5b11259 0x9dc12082f91a3a 0x24b268eccf504fa)))))) (q (q (q (q (q (w 0x347443d8d278b6a 0x348c49b4d1d99ea 0x190c3b7895d19ee 0x190c3bc87011a2e) (w 0x163c1688d1d11e2 0xb4467c4d1799ea 0x194a68eccf50b1e 0x15e438a83370942)) (q (w 0x19cc2dc84db164a 0x343c48983a91206 0x17143e986391162 0x163c67b893705a2) (w 0xbe468e825b0a9a 0x23c4235827704fa 0x33d468b86271282 0x33a4087830a8e2b))) (q (q (w 0x16e45928897066e 0x96c2c78cf705a2 0x9dc13e82f904ba 0x1c5467a8d170c4e) (w 0x345c31382f91a4e 0x96e67a827d04ee 0x3f408586770ded 0x1c5626889028b73)) (q (w 0x96c49086671289 0x1de43808cfa84b7 0x33a667a858f0c86 0xd6440e425b84b6) (w 0x198c31c853d1162 0x190a67dc5c706a2 0x25dc4b34d178ef2 0x96c68489489a3b)))) (q (q (q (w 0x342667a858f0c86 0x22c2691c08504a1 0x34266848d278c7e 0xc14694c10f1205) (w 0x34ae1688379066e 0x34aa696c7710c85 0x34ae67a858f13ea 0xb4418e835119f1)) (q (w 0x2bc2697ccf50b1e 0x52438086f715da 0x190c40e8779029e 0x163c16887d315a6) (w 0x244c12d894919ea 0x345237bcd2f1a12 0x252437b8d2b0282 0x33a237bcd2f04b6))) (q (q (w 0x9dc67a82f90c4e 0x33d437b825d04fa 0x1bde1a88bee84bb 0x1dba12ec25d112d) (w 0x32c17c86431a0a 0x163c13b827d05f6 0xd6c12d894919ea 0x96c4a4825d1162)) (q (w 0x33d42d9892c8197 0x346432140cb8196 0x22c4065887b05f7 0x24dc67a858f04ba) (w 0x32e12d894919ee 0x17e02f82530479 0x1dba129c63f0475 0x32c10d86431552))))) (q (q (q (q (w 0x2aa212dc3a90b2e 0xea42cb80cb0436 0x244c2a28cf7126e 0x24dc47885970c6e) (w 0x96c478425d99ee 0x22c212dccf7126e 0x1a44065821b1426 0x165c321863f0ef2)) (q (w 0x252467b893711e2 0x96e12d891304ba 0x17c1f383951259 0x9dc17c82f70922) (w 0x9f412d823d00d6 0x2e5202fccf70196 0x146c512881d03b2 0x17c26789210a92))) (q (q (w 0x102c20382810cae 0x6413b82f705a2 0x244c11e806500d2 0x9f4065825b04a6) (w 0x166432187790e02 0x347c67b893710f6 0x9f467b80cb0476 0x17c12a8cf480bf)) (q (w 0xea4478405f8196 0x19626584d51226 0x274a02fc05f1205 0x2ad465640698bca) (w 0x267a065c51b025a 0x25745b841d988d6 0x94e3a68b028477 0x146c53a85811459)))) (q (q (q (w 0x956096835b0196 0x85a12dc9af06fd 0x26d210bcc8b072e 0x288c54f425d9142) (w 0x19c1e342778752 0x267e03d8af480cf 0x21ea25cc51b0971 0xc45b049af9362)) (q (w 0x1a14386838e9363 0x14dc26185629447 0x34943164a7589fe 0x23c402f85c50b8e) (w 0x10745a94aa99282 0x93c0b18055005a 0xb7c03f80d101a6 0x15543d584df0a3e))) (q (q (w 0x2aa422c84910aae 0x1aec36a86a50e8e 0x16fc32187790eee 0x19944a4887b11a6) (w 0x25044a2866b1242 0x33aa016c8f10fa6 0xb6478802d0b1e 0xdec19b833919cd)) (q (w 0x155a02ac5c506aa 0x107623183df082e 0x14845d98b8f0d5d 0x4da357c8d30b7e) (w 0x2e3c1ad83ad0d06 0x20c41bf837b07b6 0x194c25483370716 0x154357855309d2))))))) (q (q (q (q (q (q (w 0x17142df8d1b1206 0x1b5438086651292 0x38c078876f12ba 0x1de435d816102c6) (w 0x1ddc38d8747083a 0x21ec04285a30c86 0x19ac49087d3005a 0x24da02ac941128a)) (q (w 0x1564a0805519fe 0x155402c80311a25 0x18b422c8b5d07be 0x58c071841d00aa) (w 0x1aec38d874702c2 0x168c32187790eee 0x2524490802d010a 0x16fc2e386650cd6))) (q (q (w 0x250402f88d30b8a 0xb643d89450fa6 0x251402acc7f1205 0x193209bc5c5005a) (w 0x1ddc3a3855709d2 0x116409b89210c86 0xb4315862f0b1e 0x250402f85c50b8e)) (q (w 0x16cc681402d928a 0xb60168941125a 0x12c209bc3550cb9 0xd2463c4683886a) (w 0x13f448146af8b8a 0xcdc2e28aa98ca6 0x1de4380892106fe 0x21ec170859f0c86)))) (q (q (q (w 0x24b255ac945005a 0x1e43404af199b2 0x2141ef4b6182c6 0x31fe3708af897df) (w 0x154c274867115c9 0xb4656c6570c16 0x24da673c9450a9a 0x186c2f08ce98c76)) (q (w 0x167c32187750ece 0x6943fc4ceb805a 0xa5414980f10a12 0x1d542628a290886) (w 0x11ac233854f11e2 0x1afc469892d19d6 0x147c28a89450ef2 0x1d1c673851b1226))) (q (q (w 0xb42cf86430eee 0x21ec55a82e11206 0x153465641a5805a 0x167c32187770e8e) (w 0x33a214ac945005a 0x146c48982e1159a 0x1dd43b381a5052a 0x21ec2cf8ab50c86)) (q (w 0xb8430e41a5805a 0x17143338054852b 0x244c60b88b080ab 0x29e255ac6370c72) (w 0x305e4588937025a 0x32b6090812b0d09 0x18e431a8c171225 0x1a440d289490c6e))))) (q (q (q (q (w 0x167c3e986430ef2 0x24da0d2c02d10f6 0xb454f8c178c7a 0x190c3b78ce792ee) (w 0x305a675c35b1162 0xd6c4588ceb0b22 0x199c67d4ceb805a 0x2b92675cceb1292)) (q (w 0x343c6934ae589fa 0x316662c8d0299eb 0x22c267bc3a30961 0x31643b78c6319ce) (w 0x2522673c7d3034a 0x25746758ce7156a 0x1f4c0d28c590ede 0x2cd43b74ab5928a))) (q (q (w 0x252467a81a518b2 0x248455a89130c6e 0x2cd631f8912956b 0x31664818ce11259) (w 0x155423588f1034a 0xb432187770e8e 0x2ac43214ab5956a 0x340a670c12d1563)) (q (w 0x1b6a673c1a50b1e 0x339c55a4ceb8d32 0x23c466c8902956b 0x16442ce8937125a) (w 0x104c20d861499b3 0xd541bf82dd194a 0x234c2df865906ba 0x1d9c3bc8701005a)))) (q (q (q (w 0xdec55a86430eea 0x252432187790e02 0x171432983370c72 0x24844a2890309fa) (w 0x12a426783a08827 0x334c27e83d915ba 0x574073817e8743 0x1fe41d080f10342)) (q (w 0x1b7c35e88970d5e 0xd741aa837f05ba 0x69401685bf0802 0x1de435f86bb0e02) (w 0x14a429187d30c86 0xcdc55a86391292 0xdec27e85c50ca6 0x13f432983370826))) (q (q (w 0x24844a285c51206 0x39e32187790e02 0x2b94333896d1291 0x1a4407388b11206) (w 0x25143e986430ef2 0xb5c36f40e79242 0x18ec62b893682ff 0xd6c1bd86f912ee)) (q (w 0x194c19b863f1162 0x18dc4a4890309fa 0xb42e280e71226 0x347a073c921128a) (w 0x14418b41a18a36 0x292404543a1825a 0x16fc664869916a6 0x90401687d311a6)))))) (q (q (q (q (q (w 0x2ad42898519034a 0x2eac32941a5804e 0x119c2ab84e909da 0xe840d244018b8a) (w 0x4b40ae8161075e 0x1a4455a81a11162 0x1dd43b387790d76 0x190c3bb87470802)) (q (w 0xb44a280e70fa6 0x335c31b86708343 0x182c687837b066e 0x18fc458802d0a9a) (w 0x1de438081a11226 0x225c07389450c86 0x1362016c02d19b2 0x39e2b38565091e))) (q (q (w 0x686114868f0d91 0x6961ae83550dbd 0x33bc0ba44139766 0xea403288f10cee) (w 0x1512032c02d0642 0x17842c486778e9a 0x156406481d68d33 0x19ac14d862f0926)) (q (w 0x244c03286991282 0x18f431f821b126e 0x20740a081e3063a 0x101c2e3835106be) (w 0xb4190805f0b8a 0x25dc31e8d0680cb 0x1dba2acc6430ede 0x156234cc64318ea)))) (q (q (q (w 0xcdc1bd455980ca 0x15644a0866b19ae 0x19432187790e02 0xde419b8aa880cb) (w 0x1c544c545598b8a 0x2f2c01680a3064a 0xb84172887b0f56 0x251438086910ab2)) (q (w 0x1abe57888f08ab3 0x1a442ac89751039 0x194458835b1a2e 0x2b944814065928a) (w 0x251403289410cd6 0x244c653890280cb 0x1964a2802d00ca 0x324677831b0479))) (q (q (w 0xc740eb863d19e2 0x102c203828104fa 0x32601681410642 0x1964908065112d) (w 0x251211ec11114f9 0x1944a4892100aa 0x163c2d189ae80ab 0x17142e38c9e80cb)) (q (w 0x1542c7892100be 0x25042cf89ae84fb 0x163c03288f104fa 0x1dba02ac89700aa) (w 0x134c481427d9736 0x7840644281805a 0x29345ca87ab06a2 0x9f44588055005a))))) (q (q (q (q (w 0x1c041708a25103a 0x190c3bb87470ef2 0x101c2a685491292 0x252428d84ad0816) (w 0x16e44b940c980aa 0x50419085b10502 0x2402a4281805a 0x16c410b8902880f)) (q (w 0x17142e384070c5a 0x1ddc3a3851b00be 0xc844a080550c86 0xec0b84217805a) (w 0x146c4a98c168077 0x23c44ae80551292 0x2524321876f042e 0x22c2064c87b0192))) (q (q (w 0x146c06482179736 0x1544a486430ede 0x102e4bb8a9e8193 0x16e632185598ede) (w 0x23c414084070c59 0x17c2e285c712a6 0x1ddc3a3876f12ba 0x24dc2dc89410c86)) (q (w 0x1544a4851b0c7a 0x18b42db88f08503 0x15543d5845908da 0x1a6440e828103c2) (w 0x18f449b85b91282 0x146c02f85c50b8e 0x252432187770e8e 0x85c01680c900aa)))) (q (q (w 0x2524321876f0a36 0x274a064c89700aa 0x18e406442178872 0x24dc1468bc68503) (w 0x154c2898d0113a6 0x194c4e284e908be 0xd5c5928401066e 0x234c2e285bf06a6)) (q (w 0x1ddc3a387790daa 0x22c432187750ece 0xb8444b80550502 0x1de438082e106fa) (w 0x4078c86 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,1491011),(4,193528073035870),(5,68010194893611054185111712),(6,1013428127148531847),(7,2435096330065307287556),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(22,1925272),(26,130868728892618215167950853),(27,515044718053547161499015979150),(29,564556275180313725687492165780),(31,66800826099900788803485832),(32,564567155771003225575670390932),(35,7342691439533838475398),(42,1925216),(47,1925297),(50,129204763828297),(51,1035941177416278159),(52,18777597050402363529304283675741339692),(92,1139529467276009625),(94,38884340957047103400135936313234882695),(99,68009715161149554038136982),(100,139653748162647),(101,4685968444013389733913),(102,990910129817165977),(114,10551960982613777358867),(115,5192853998656006569545431562518673),(123,8449455562006065258644),(154,8302025743298712903840),(155,210015244632123),(190,67),(191,14905478176593219559468),(199,9445746396066468855963),(200,1139534415280119941),(202,70730610069669692843434119),(207,1139543212245655772),(208,262474118076930293647676858374),(210,1819524075560099884),(211,837758051981418645),(212,1585320401323089951),(214,1441221703773904944),(219,65289410679069454651039877),(226,3813600311002575922585655363180787145858236420),(227,13909313446075121041416),(236,4685981958111478136905),(250,1153061708312854623),(251,1153061705090981983),(252,170982581846071),(256,160531650748420),(266,810742502202318980),(267,2251609936497483573855380341899308),(268,69823878703367138647023751),(271,2150190453584585897409895756611588),(275,10846928735012546469894),(276,10847144907794660253702),(277,10847144912193109417990),(285,1860043276791914518),(286,8449599696438547423365),(287,1035927981531652230),(291,633902378027517763353822347440),(292,8449599696438547783828),(297,15237506058024617959497),(298,4685936918815998140441),(301,436900847075950640),(302,572008833883758614),(310,1067469673342738564),(311,3910984495092619116572),(315,4685981958111276752969),(318,207266465431607),(320,129204898037847),(323,160531986292740),(325,7464206541841990579492301730054210),(330,13577312604388730732585),(331,25300549692),(333,1139543212715417820),(338,8744747577974843482260),(339,8634116660276118233255),(344,8449599694788474871961),(349,130870278536229392593764366),(354,67102172214685994126139542),(365,152464114477142015958780081212700852887598),(381,572014334193360937),(392,279253416688271382),(397,54710129053215347442876561),(409,4503234731599910820776388678795406),(414,1585336894333083677),(417,9335106447525364908189),(418,8633927506343123763357),(432,1720444882952609823),(448,80273342496835),(449,72846340934460285912645768),(451,887298196832829572),(452,896305396087570564),(454,178125984563269),(455,178125984538628),(456,1013428677710029001),(463,954875284611965060),(464,11437373169105750794247),(466,1540300897388191817),(471,111234163051846610709127185),(473,12027736546106405347334),(475,57181114916931),(481,12281757763),(482,963883583378350217),(483,1035941177416278150),(484,1035945575462789254),(485,1035945575865442438),(492,1031424932129874068),(505,8892362086054467592393),(506,1031441426146336915),(507,548888),(508,15053020595190753755202),(510,923326993851793540),(512,106394807237034090225737805),(513,932334193106534532),(515,9335110909338852188201),(516,986377388634980484),(517,1860056472676524126),(518,119860593524899),(521,314468810091802611547632033836),(526,106397573658627413568462856),(531,1153060606586691772),(533,8449581680389965389977),(534,188031454339142),(543,15237582624165011775561),(545,1031445275377049801),(548,1153061706366836926),(554,131957436235919),(580,8634089656273022886021),(604,103367843486942513972305945),(625,8191327264457945718919),(658,1540281106178498585),(659,846777347407683748),(674,3375208),(684,1697926886091186270),(686,1148541614803345562),(703,1139528917520195737),(709,31435650392701960651415560),(720,89464679944432381115809817),(741,200118431744044),(746,9445872508950931742893),(749,1080994217999302828),(750,1135037413527748780),(758,13503521126143398363182),(759,13503584177088541343790),(760,13503584176538181550126),(769,1144046262788341934),(770,12027736547755672788998),(771,1144046262788145326),(772,1144045712428351662),(784,9445872497402100031643),(805,65289410679057909309161607),(810,77380144799411771899814089),(826,1751936540138848260),(827,2941032),(828,1769950938648330244),(829,1787965337157812228),(830,67102393593621030745907350),(831,1751958533056086060),(832,1823994134176776196),(833,1540282755446349903),(834,1842008532686258180),(835,129757943210053),(836,572010484828921878),(837,1544791853705510950),(838,1031445275242733716),(839,1769972931565568044),(840,3547447),(841,4685909895568966680646),(845,3350793),(847,1031423831812808852),(850,3547409),(851,3252501),(852,887303695062114436),(853,1031423831812808851),(854,4899495977),(855,129208120156232),(856,139648245604478),(858,3449113),(859,31433842382078812268691464),(860,3514649),(861,3547417),(863,3547421),(864,3547423),(866,3252517),(867,3186983),(869,3252519),(871,3350823),(872,3449129),(873,10920940888539705516040),(874,3547433),(875,14352044320389790793794),(876,14499618272979467206722),(877,1783483730447679532),(878,12876304794493026664514),(879,1819512527466643500),(880,1842030525603495980),(881,14942340130748496445506),(883,227052842434582),(884,77380661380308926490812592),(885,188029844250711),(887,589330189420618157237992784041),(888,139652406165558),(890,3350847),(891,828762947890700311),(896,3547457),(897,9335137994716412084412),(899,3219781),(900,3252549),(901,3318085),(903,2150187984958800258232302042628102),(904,3318087),(905,252563344724350999821138575364),(907,1013430877136019610),(908,70126220906302428560302276),(909,3514697),(910,3318111),(911,77380144799410671112683673),(912,14610298737421724516418),(913,80273342496875),(914,756685010740740136),(915,125354124558468),(916,900800198816596040),(918,118761550749717),(919,1724948482781536326),(920,572019281391706153),(921,725166955677581328),(922,1148557009375502556),(923,116558031536260),(924,262471399174585426130516852764),(925,12950091770787864870978),(926,138548264091780),(927,1143994578694602878),(930,3023201),(931,3514721),(932,1080944183911415920),(934,3383655),(935,3449191),(936,1400679964231917606),(937,2941239),(938,4021795574921199894572),(941,8892402629997260054577),(942,963850593599782998),(945,314470926191642825358326612016),(947,3481969),(948,6936804533563037032601),(950,819735405523927094),(952,3449209),(953,8855337958878606925848),(957,1035908187637710950),(958,684627416702812184),(959,1148557009039925468),(960,1008886589873487968),(968,594282856124500891624589729940),(969,657604719426961424),(974,77380587593325485431103688),(987,1260136399559269751729759626670037723579990020),(992,99516071190662),(993,98965845491844),(1006,572010484828921881),(1012,4401810305995681375456423547379846),(1024,62870599741582824055120008),(1030,711649014467035166),(1042,62870599741582824055185553),(1044,8892362091552025682056),(1046,9445746396616225054880),(1048,175930383761439),(1049,125357748199465),(1051,824258248953725061),(1052,1135017066924613713),(1054,1585336894333091927),(1056,77380144799410671918325920),(1058,188026622558295),(1060,995412079304810661),(1062,77380144799411771630887057),(1064,1139534415213011092),(1065,12101681162682389569604),(1067,7268841412844082880644),(1068,9408924968811891458255),(1070,9408979020804116619421),(1072,8892371076208741654664),(1077,170430141227039),(1091,65289410566464070132859025),(1103,1148557009039925461),(1104,210560637919254),(1117,1031425481885687956),(1119,1153060608734363821),(1121,9445872508401713119436),(1123,72846082639502610793832584),(1125,1035937877538299975),(1127,1080990366486749295),(1128,65289410679062857111486612),(1130,1139534415078695060),(1131,125357748265065),(1133,77380144799411771899838671),(1135,65289853477490068022427795),(1137,900819991636017215),(1192,175925887426591),(1193,1540287703718486089),(1194,1080990366620786742),(1195,2892057),(1196,1720444882952577055),(1197,959367887847719065),(1198,3383639),(1199,3383607),(1200,154485544902678),(1201,7969880750134456926341),(1202,1261055728110739476),(1203,1720444884228038718),(1204,77380661366792628641054878),(1205,77078356133923176916386005),(1207,423386195406536724),(1208,423386195406536712),(1209,564565947324812474808181899412),(1211,3383679),(1212,56826191963905616159858828),(1213,954847243776589854),(1214,846777347407683732),(1215,69824827285535),(1216,1013428127551529110),(1217,972894630990749829),(1218,16175177908),(1219,15906275440),(1220,15906537584),(1221,68010047175512486482985096),(1222,65289853509024612403519621),(1223,119309092462664),(1224,3137913),(1225,990910679572979865),(1226,1153060609002873052),(1227,100616589090889),(1228,977373488384573480),(1229,194070111248406),(1230,572017632325910620),(1231,119988581118654520838250505),(1232,119307280056392),(1233,14429880446),(1234,13577312605488175251504),(1235,14647174191377277050886),(1236,1139543212447015108),(1237,126459138875433),(1238,13577312605488242302993),(1240,2545947935142031040518),(1241,8191327264457543114887),(1242,210015244501047),(1243,572017632124321840),(1244,1148557008301686972),(1245,2629943),(1246,57429843203460139597349006),(1247,10268876828),(1248,67101249760377172994998414),(1249,14942159953224739758086),(1250,7464798320402966199087066556006448),(1251,92369245610024),(1252,109961431654472),(1253,119860996194508),(1254,100065827004470),(1255,1148521271623147677),(1256,131951664210032),(1257,262470492037476332793191841836),(1258,959370087072440467),(1259,7010591510957722353799),(1260,1153060607593193629),(1261,10537345173),(1262,1139529467276009620),(1263,101715093667880),(1264,6825997952930667626524),(1265,1053947328648847525),(1266,120960574455877),(1267,1153060607123431581),(1268,1139511872942481556),(1269,1139527816062607517),(1270,7010591510958125162646),(1271,69824827228191),(1272,1031427680908943508),(1273,1044936279962443912),(1274,2629736),(1275,13577312605488242360361),(1276,77380587593335931865440464),(1277,7416419872882348327024),(1278,77380587521269540660576461),(1279,140754468438109),(1280,1148557008301629628),(1281,77380661308242536426627225),(1282,8523301086745796616327),(1283,1153060607928737949),(1284,77380587593330983592960157),(1285,689133764974657566),(1286,9371635123209427206198),(1287,69823015346214),(1288,8634058124478226407589),(1289,170432825581606),(1290,27649359932),(1291,9371954918370892693659),(1292,5152286701149998147341654684778638),(1293,1044961021927170212),(1294,38387195238940657773371433),(1295,3449175),(1296,3137879),(1297,2804215883863232135172),(1299,207264250781766),(1300,1031443076219478164),(1301,257522661590305910379017478152),(1302,572008833883758630),(1303,900803498021822473),(1304,13577880128860883583024),(1305,9335106447525834768546),(1306,1540300898059345990),(1307,1139531116677685405),(1308,175930383720496),(1309,1139538264443166884),(1310,101167217672253),(1311,1144046262788145329),(1312,628940642055360348704992313486),(1313,3514711),(1314,846777897163399315),(1315,126457260343401),(1316,1585329197751697481),(1317,188572754493532),(1318,1585329197751713809),(1319,193528073035868),(1320,1261030437330010129),(1321,118761551667348),(1322,178283313818643190094904737796),(1323,99136086609449551411879944),(1324,1139528917520589001),(1325,99135754459968184181399577),(1326,999920078253449373),(1327,1148538865956675741),(1328,101167217877140),(1329,756683907134595081),(1330,1139538264442904740),(1331,1261038134985170951),(1332,270242367599198228),(1333,572010485164728390),(1334,6715326459403781218327),(1335,1067457027616506011),(1336,945824577541351404652070551596),(1337,1261048029516038149),(1338,68010010412655666762342557),(1339,1044961021926867077),(1340,1396172513025007638),(1341,66497856775239681491239059),(1343,9371909852130196578344),(1344,959354142341644435),(1345,1080949675764555804),(1346,176478126571600),(1347,7674552683927042113669),(1348,72845455238512379174199438),(1349,170427993604127),(1350,210015244443679),(1351,175925887311889),(1352,1720444883154165815),(1353,9445881514501254660255),(1354,13577871053491706593328),(1355,89464347903039054343880729),(1356,1139534415280120004),(1357,1153060604975915181),(1358,1540278906014343187),(1359,1720444884228038750),(1360,1724939137402593350),(1361,12618036865012607426579),(1362,8412562077158187901096),(1363,12654934849062871531528),(1365,4685896380919645986838),(1366,13208945174268497936422),(1367,1031427681110368425),(1368,57180913590294),(1369,855787295844065437),(1371,126457259827241),(1372,1153060609002873020),(1373,1080990368634232943),(1374,972894630655205529),(1375,8302021240249378193558),(1376,99135754491495030840434705),(1377,131956697014313),(1378,67102393539577835217404049),(1379,62871559003799854343397511),(1380,1135011021691650204),(1381,1031424932129742981),(1382,111225861386506744800010288),(1383,131951059410985),(1384,1396149423549374502),(1385,69824827088921),(1386,8855121781692070961176),(1387,71939277553794800009076881),(1388,13208337187765423038502),(1389,72846304040972138493051015),(1390,1139534415280119956),(1391,972894627433619589),(1392,25300549680),(1393,1139534415078531225),(1395,131954817966121),(1396,968391031027835033),(1397,1031442526463664276),(1398,21476384816),(1399,7047444454062500708488),(1401,99136086640987943144554504),(1402,14647012062339038109700),(1403,1720444883154198590),(1404,123314603042287727034376258),(1405,1261023840260128773),(1406,175929444237353),(1407,1657386792460812336),(1408,1049450876786745509),(1409,13208364209916567281737),(1410,572010485298987070),(1411,1396149973036507155),(1412,3088681),(1413,125358956986572),(1414,49187399129987718660769329979488239622),(1415,103366240927781),(1416,10921089541962830520356),(1417,1067478469435760805),(1418,13208337187766832390185),(1419,591805464962424588981524570308),(1420,65289669037080275546341511),(1421,1139529467276206237),(1422,1153060608734240956),(1423,1139529467276402889),(1424,1540282755445891091),(1425,71939646596765414170345606),(1426,6979813424),(1427,1144034165945630846),(1428,62871559003799854209179781),(1429,435807185773826451725500874887),(1430,1657386792460812368),(1431,1261048030589820950),(1432,10330397380201695879190),(1433,9445881514500046700703),(1434,15772082262),(1435,564567156693426008650593599645),(1436,990910129817329812),(1437,7969961827575153287318),(1438,1720444882952527919),(1439,2271892346101135253292025345753104),(1440,594245072100710509292062048272),(1441,1026920226614485017),(1442,1612345848115683335),(1443,1612345848115896367),(1444,9371914347487110922366),(1445,3088665),(1446,1135029716073299998),(1447,1261030437329993745),(1448,980480551227314684194674253890),(1449,17614157431096058850378155918396276740),(1450,210015244607582),(1451,210015244501051),(1452,2302056),(1453,140754468700269),(1454,99135754491495030974652441),(1455,1720568580225638479),(1456,1002816059063685925770140729350),(1457,108312969494662),(1458,99135754568056224505602065),(1459,15302582326),(1460,8412674663847988084868),(1461,207262103035926),(1462,89464347758918367367462917),(1463,9298118379386046660742),(1464,1540287703248609302),(1465,3088713),(1466,990909029164687517),(1467,12684427312),(1468,972895727079120967),(1469,972895730300346391),(1470,1720444883154100286),(1471,76170591758970140203647124),(1472,633901773564589914151189856418),(1473,1148557009375109293),(1474,66800715437450194964250757),(1475,995412625301143568),(1476,1148557009375428796),(1477,579421832775745762476176982148),(1478,15053047628335000698926),(1479,1819512527466668073),(1480,1139527815861141661),(1481,981902380337037398),(1482,69825297104944),(1483,63473212927221098099327446318045315116),(1484,279256163923705876),(1485,227057674731575),(1486,89464348038150891455676424),(1487,176475777458198),(1488,999917878961037335),(1489,8412688192242478907524),(1490,8412688192242479177875),(1491,1144052854421200991),(1492,12101951378659562012680),(1493,1139539911026057244),(1494,7859209291242790887558),(1495,170432825581590),(1496,207262103035942),(1497,122408425186410819356295234),(1498,119688342092277903713206338),(1499,103366442524835),(1500,959366236432547868),(1501,1080983771162443888),(1502,4503234731298638596562915014361230),(1503,70125667467947571359654023),(1504,72846340893919642727358599),(1505,572010484828921904),(1506,972894630655205523),(1508,207266465112102),(1510,1153060609002741965),(1511,72845455265533977341075596),(1512,7895918079571503816727),(1513,106397573658627413702680644),(1514,1026922432013189160),(1515,1261048029516054535),(1516,170427993546777),(1517,1067478469435760772),(1518,8560081976655523119113),(1519,9445881516149314142367),(1520,1612345848116158543),(1521,4685968444013859700798),(1522,7674638256168252850309),(1523,175925887344657),(1524,3088737),(1525,1585320401457192977),(1526,727939573918184966781059522583),(1527,99135754491495030840434713),(1528,77379554463060768935116959),(1529,9335065929974743072916),(1530,1044961020786016365),(1531,100616589066280),(1532,1396163716931960851),(1533,436900847076171798),(1534,207264452165712),(1535,7342659926432953843847),(1536,1860043277261791305),(1537,65288783381672462371586183),(1538,7969822189595405721735),(1539,1540282755446136863),(1540,13503584176538181550119),(1541,1049447026616762533),(1542,7969822190145161560199),(1543,5132029054881378775845406109876383),(1544,1085495068914524333),(1545,1080956276592681000),(1546,227055460081686),(1548,9445818463007428714545),(1549,1031448024491663561),(1550,1013430876867567764),(1551,227054990180374),(1552,9445872506202488479932),(1553,197370860912702),(1554,65289927187903518518485139),(1555,1540278906014588953),(1556,8707908163810620702888),(1557,68916889244805179399897220),(1558,1144031963700273247),(1559,120960776315013),(1560,72846488539946319787458735),(1561,175925551824927),(1562,1139540462392541341),(1563,131956697792617),(1564,71335183677941553137254565),(1565,175926021529617),(1566,9445881516150320775343),(1567,633902377326325282232486584470),(1568,436899747228737567),(1569,1013430876733087897),(1570,1139543212447015076),(1571,886453928013460628651850924038),(1572,76473266007791356970549405),(1573,25233858633),(1574,226503422304287),(1575,210015244632119),(1576,1540300897387995167),(1577,981897982155882520),(1578,959366236768223379),(1579,1720444884228038711),(1580,15772229801),(1581,468422194700410905),(1582,1139534415481462938),(1583,131956831232073),(1584,76473450434700800018350225),(1585,1860034479021023257),(1586,1697904892972556313),(1587,318541185977412686956187226029941211709588),(1588,77380587561800836117282978),(1589,8302007727800557535380),(1590,1080994217999245484),(1591,64382716314351885700243604),(1592,1540300898059345942),(1593,1080973868241920017),(1594,227057674674207),(1595,8191327264457945768071),(1596,1139540463197847709),(1597,238052790689814),(1598,9445746396616224137297),(1599,2292174757820739162940200808988716),(1600,57128534157826009028919432),(1601,1261048029516054545),(1602,1062977070777934025),(1603,959367887847760005),(1604,968391031363379333),(1605,959377234703327385),(1606,824258248953766021),(1607,1031441426146468004),(1608,1031441426146566313),(1609,1139534415213011140),(1610,1612420065218322470),(1611,65289853472986468395065491),(1612,959377233696465029),(1613,999917878961578119),(1614,1720444884026613847),(1616,57176282546196),(1617,3006791),(1619,9335065929424987136153),(1620,72846082459332233862955144),(1621,9445872508401176117421),(1622,15089828501747556081668),(1623,193520556818509),(1624,9335083949321189236937),(1625,252559716987521837668862312452),(1626,178283314408939000453610389508),(1627,111225344864159682557190192),(1628,1008926177124515936),(1629,77380587593335931865243849),(1630,262470492037476332790507159556),(1631,1139538264442970285),(1632,101717040627753),(1633,57178295943190),(1634,14906410421716219519017),(1635,67103352950438944727810182),(1636,119687567288493311217205314),(1637,13503521126143398363185),(1638,32989040074774),(1639,8117526769666905809044),(1640,990909029500002437),(1641,959367338091946117),(1642,990909029164687493),(1645,959370087072440473),(1646,1058473470075936871),(1647,89464348038150891925479432),(1648,468426044131958809),(1649,99135754595085519656919108),(1650,1860034478551121945),(1652,15772344422),(1653,1193512179262144556),(1654,1540282755446136851),(1655,1058445428503257222),(1657,65289927318509556509859976),(1659,188029843783767),(1660,6979829808),(1662,68916630855267512113897604),(1669,2150158270771006118244577152786476),(1670,581886528593208969446531719302),(1671,129207045185591),(1672,70124486754712069675884677),(1676,1697926885419704361),(1678,1860056472676524094),(1680,1540287703248461831),(1681,89464347903039054343864345),(1684,129204764221589),(1686,3448936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193422c84e90aad 0x250421cc6650c5e 0x17c2e285c7080e 0x190c3bb87470192) (w 0x13ac5d5440780aa 0x117c27489d30ca6 0x17142df85550aa6 0x16e602a840111a6)) (q (w 0x16e428c851313a5 0xdec15782dd06a6 0x1c0446985bf164a 0x1ddc3a384010ef2) (w 0x15414088b10c86 0xc6c686830a8803 0x116406f80bb19de 0xcdc32984e90aae))) (q (q (w 0xc940f080a30802 0x101c1d7887b0f56 0x225c016805f0b8a 0x1dd43b387770e8e) (w 0x1de4348886b103a 0x15414088b10c86 0x10e2140c941128a 0x15402f85c50b8e)) (q (w 0x1ddc3a38281128a 0x7d202ac0c90c86 0xa5c321405f86a2 0x7d602a8b348193) (w 0x1544898d0f0191 0x33a20fac1f51162 0xa0602a89130442 0x21ea14bcd290059)))) (q (q (q (w 0x244c31f88b10502 0x1de4348831300aa 0x244c31f88b11a1e 0x24b202ac64300aa) (w 0x7d419b829701ee 0xb6016889700aa 0x187202ac45907cd 0x168c35740f78526)) (q (w 0x163c4818cdd126e 0x316443d41f5805a 0x19444b41f583ea 0xb601681f511e2) (w 0x196038812b02bd 0x7d622084370c35 0x12d2140c33b0349 0xa5e65686850762))) (q (q (w 0x24743fa8a071275 0x22ac31c89328637 0x12c421e865a8803 0x10e60f2856a880f) (w 0x198a2dcc6050961 0x1fc12845bf8cd2 0x171e3358a088b8b 0x22d4302c639129d)) (q (w 0x1abe1a489b88d33 0xa1e1268287049d 0xc6235ec28d04a1 0xb9430e43198b02) (w 0x18f431c893c8e2b 0x220c31c889c8f57 0x1fe63338a068fa7 0x2076451863911ed))))) (q (q (q (q (w 0x1cf243dc6391145 0x16c43194897812a 0xc844f448b18b9a 0x18e445448d3820e) (w 0x240e1708afe91e3 0x22ca489c9a70db5 0x9c5b649218c72 0x9c0178250925b)) (q (w 0x1f5c19088b4805f 0x22a43fc87e4926f 0x250605d806c8ff3 0x22624a2c33906f5) (w 0x2274448889b0e6a 0x25b64ca89209293 0x17344bac5b10ae5 0x26be09784b4934f))) (q (q (w 0xeae1d5807507b5 0x1cf2504c2210b11 0x16942b94a25828a 0x4be097831494fb) (w 0x2262554c5d90429 0x2244449898714fa 0xa0e0168282956b 0xd0a05ec02d0179)) (q (w 0xb41a24343805a 0x278e01689e2868b 0x5a519c02d1465 0xb400e4017805a) (w 0x860168020803b 0x2e2a572c02d1701 0xb40ca4af1805a 0x2cd60168c0e832b)))) (q (q (q (w 0x31225b6c02d18d1 0xb42444b81805a 0x2e2e0168c668913 0x1bba508c02d1421) (w 0xb415346ef805a 0xa9e1468b0c805b 0x18542f882d50c39 0x2c3609c873c85ab)) (q (w 0x1f0a5d5c8f1124d 0x53c18e4bc7802e 0x1f9431c87fe9797 0x22a41908304981f) (w 0x31261ab86de982f 0x194c21782a50bb5 0x1cf2152c1c11712 0xd24152442f8042))) (q (q (w 0x120423a8b26854b 0x8400e877a8bb7 0x10dc1eb4c59802e 0x16cc2bb4c678876) (w 0x745e34c698416 0x7ec1834bc78042 0x5c0108724993f 0x30f61b88c3c994b)) (q (w 0x33661828cd79466 0x75a66ec3710505 0x31609f80c50666 0x15da199cb45188d) (w 0x742174b458b52 0x524393442f802e 0x135405488c6988f 0x16cc2e6857a99cf)))))) (q (q (q (q (q (w 0x33663328cd899d3 0xdac331845503ad 0x30fa677c2830c6a 0xdc43314c3f86e2) (w 0x33d62ef866299e3 0x1e3261fcc3f19dd 0x1e3a677c1db03c2 0x33be67787db03ce)) (q (w 0x335e3328cd71711 0x99a67dc3370191 0x2d1267fc2f50b6e 0xd0c3284b458416) (w 0x275e0a289d69a03 0xbc617582f10505 0xa0a681c5b704c6 0x6fc0578d058306))) (q (q (w 0x219a683c3430382 0x82c2934d098c72 0xdb41b482829a1b 0x1554037805486d3) (w 0xb04519405582c6 0x120c65d864f0c66 0x17ec3174cbb8ba6 0x10841a08a3305e2)) (q (w 0x343e2e9864d0c9e 0x219c3f088d310c9 0x8bc061806c9a27 0x8400e80229a2b) (w 0x15042a38d17802e 0x1f7c3328d0f19ae 0x70417483428fbf 0x38624280b101c2)))) (q (q (q (w 0x1e4a687c1811715 0x28c04f87a70d56 0x16dc3184d1b8126 0x289445a4d1f891a) (w 0x329600e8ca4944b 0x2fe409782b50451 0x2f2e1198bca9a4b 0x1e02687c1391a1d)) (q (w 0x1df2693c149029e 0xda45e589ed0292 0x20dc4be8a611466 0x20de3da87b90fae) (w 0x343a694c5e90cb9 0x80c1b44d0f803e 0xdb44f64d2b8a4e 0x34ae5198d2a9a5f))) (q (q (w 0x15da698c9ed1465 0x11ec2b34d338416 0x19f41414d358cd6 0x17a430b467d86d2) (w 0xea455384b09a6f 0x34e60498728954f 0x50469dc1e302e9 0x1d163a2861a9a7b)) (q (w 0x32061018c810605 0x33fa532c20714c9 0x273c1414cff814e 0x16dc1758268939f) (w 0x1a2e3458c269a7f 0x3506175822f04cd 0x2caa2dfc53d0b7d 0x16cc2ba4b2b811e))))) (q (q (q (q (w 0xd243b44d438b9a 0xaf45198aae8ed3 0x16d4557c26504d2 0x1db26a2c20b0152) (w 0x24c39e4d478272 0x4e440b4d49813e 0x9b42ba4d4b8e4e 0x41c1a2830a84db)) (q (w 0x1dae380876a9a9b 0x2abe10589f3155d 0x1f92595c2ef1655 0xdf2080c76d0202) (w 0x1ae44b2476b8ed6 0xdf26a7c3150dda 0x82c6a14d5185ae 0x99c16186629aa7))) (q (q (w 0xd0451982f10bf6 0xbc2161c325060a 0x24c3a44d5586d6 0x34de16b8d369aaf) (w 0x2c326acc07302bd 0x177c2c64b0d827e 0x2fd61c58bf49ab7 0x16126a3c13f1a8d)) (q (w 0xd4c68545859846 0x8fe15e823e9847 0x342e22c82d10c35 0x155a6aec13f0e91) (w 0x121c2b54d5f88e2 0x1bc1d183e89ac3 0x6f60c281bc9ac7 0x356a581c5e11605)))) (q (q (q (w 0xb941be4d5b8746 0x359e06080de9acb 0x3826b4c45907ad 0xd4c62440e18a16) (w 0x35ae19b81c09893 0x29326b6c5d70c99 0x1d1623882e50e8a 0x216a093c12702b9)) (q (w 0x20026b7c1fb1a86 0x2aa42bb4d71814e 0x84c2bb4aa98ae6 0x183c32d43998732) (w 0x35ce2ef862a8c1f 0x163c0fd8c451095 0x2b0e56188749aeb 0x25326bbcae710d9))) (q (q (w 0x27ca6bcc8810b3e 0x24e24f9c83b0152 0xc5a6bdc8770b3e 0x123445843178ea2) (w 0x167c6ba885a8ea3 0x5c00e87289163 0x16444944d758042 0xbac3164d7d925e)) (q (w 0x36061b582829aff 0x2f1a559cab30505 0x13e43294d8388ee 0x356e10d8d5a9b0b) (w 0x287266ec36b19b9 0x86c2c64a1d8752 0x19841d18a130bbe 0x361e4ae8977146a))))))) (q (q (q (q (q (q (w 0x15826c4c5a50ae9 0x363623a8d8b8a76 0x2aca35bc07f0d6d 0x2ace32985d906d2) (w 0x363e2a085471ae9 0x5826c8c4150ea9 0x150462c4d9380e2 0x108e21188c29b2b)) (q (w 0x19326cbc32f0699 0x36444fb44238846 0x36660f381709b23 0x1a26cdc6590c35) (w 0x2c421840698bc6 0x175c1c9850b090a 0x36763b382948bc7 0x1aa203ac075049d))) (q (q (w 0x130c0c846a98086 0x275e19189d68323 0x33ca6a3c1411a8d 0xc946884cf3898e) (w 0x240e2cf89029a23 0x1d4253ac1df14e9 0x164456647518cd6 0x337e2cc8cde9b3f)) (q (w 0x1c4a52ac3f714a9 0xd144e74713870a 0x35161928d44939f 0x312387c3850e1d) (w 0xc7c41b40c58032 0x1a62e18068906f 0x2b625c5c1db1715 0x1c6924ad9844a)))) (q (q (q (w 0x38605380e0800f 0x29c2692c4370d05 0x7745954a7196aa 0x31620280c49657) (w 0x2aca07dc0fb1a1d 0x15046294ab38686 0x36861b58ae49a1f 0x368e425881706e2)) (q (w 0x369629984f30ac1 0x28ca5f8c1e317e1 0x17f431841fd83fa 0x2040b14da788ee) (w 0x2c5e58b86289b53 0x17e43748d550cc5 0x163422586069aab 0x8d40368d1507da))) (q (q (w 0xa4c30b406d877a 0xda4562867c8897 0x19f61ad8d4e8c0f 0x328c2f64ac5825a) (w 0x18a42fb8a329a9f 0x84c1cf8487084e 0x19ac2d28d890ae6 0x1d4c2c344278b9a)) (q (w 0x335a3a9c2210626 0x2c743274dab8a7a 0x36b62ca824a963b 0xdf24cdc99b0aa9) (w 0x2a926d7c339171e 0x2a146b24aa58682 0x13843314a8588e2 0x32ec315850d057e))))) (q (q (q (q (w 0x21744ca85cd0b62 0x199455c8a330bf6 0x8841d4868a8a1b 0x32ee23e856690bb) (w 0x36c65b682bf0c61 0x31e22f4c5e9136d 0x19ac1a485030f22 0x50401d4503940e)) (q (w 0xafc331403b8642 0xdf463186f8936f 0x36ce1d0816098f3 0x99a6b8c4911ae1) (w 0xd0451982f1045a 0xb5c3704db592fa 0x28cc1824db785ba 0x26ae4d588749b73))) (q (q (w 0x36ee43985991239 0x36f62c8859910f9 0x36fe439859f1245 0x24f26e0c83310e9) (w 0x35da6e1c8810b32 0x209a573cae71826 0x168c43a4c139162 0x2f246ad86609aef)) (q (w 0x25dc4ae851b146a 0x36945854d5b8ede 0x28cc2fd86289b4b 0x19942868ab9091a) (w 0xd6c6ad450d8b9a 0x30e661c8d889b8b 0x32ca6e3c3bd0711 0x53c39f4cb3856e)))) (q (q (q (w 0xc346468a0c9b93 0x2a44308db8941b 0x372e5198650991b 0x373647585971251) (w 0x1bba6e7c63510c5 0x9ec2fb8861078a 0x22642c8889290c3 0x1f5405488f29ba3)) (q (w 0x23cc2c888ec9ba7 0xf4c1ea86929bab 0x25dc53843d58a36 0x6942f486de8d27) (w 0x25be090896e8bd3 0x12ca2dcc7110b71 0x375e2dc87118256 0xdfc6ecc3370ca1))) (q (q (w 0x1b24028822a9bb7 0x3292028c2510d1e 0x2772115c4f50a0a 0x2444a04ddd8206) (w 0x37862fb86309bbf 0x58a6f1c6391299 0x2142d18de596b2 0x22fe45f864c9bcf)) (q (w 0x2ad444583951111 0xf4451a4ab59122 0x190c2cf8ab49bd3 0x37b631e88829bd7) (w 0x37ae32185a31bd5 0x377e11c83bd1bbd 0x10e2306c60d0cb5 0x1ec427e84cf091e)))))) (q (q (q (q (q (w 0x10e6493882311ee 0x37be3358665124d 0x7026f8cdeb10c9 0x75a6f9c0ad0222) (w 0x272a6fac53b0182 0x286a280c4f30a02 0x111c06f4df78b4e 0xa0a6fcc0c103ae)) (q (w 0x146c4cd4dfb857e 0x37f622d80029337 0x345e27a85051a2d 0x14243f8883d0ffd) (w 0xb445ee4dff89d2 0x6925eec37f02c6 0x83453b4e0185ba 0xcec0bf837c841b))) (q (q (w 0xcec36f417f8672 0x38041bf4e038672 0x23c4a04e0186f6 0x381e31e87be9c0b) (w 0x2b14704c6351139 0x40c3e14e0b9bda 0x40e0818a7a9c1b 0x242253dc12d1829)) (q (w 0x146c53d4c158c6a 0x2a4654887d894f7 0x195c33885ad1b89 0x382e70587bc9b8b) (w 0x284e5d78bed1425 0x228a5f6c5091a01 0x133c1244d018c7a 0x31860f28c608493)))) (q (q (q (w 0xe1a707c63d10cd 0xe6c206801d0042 0x136c4ee4e11873a 0x384e31e88a893bb) (w 0x277270ac3850961 0xd740e249dd8a9a 0x116c0018c9d15ee 0x67c44841c58a36)) (q (w 0x11ac5fe4e1789fa 0x4ac6c94bfd9896 0x38663a080089b27 0x31c270dc50914b9) (w 0x318c3b74e1d825a 0x190a70fc35b1896 0x356c0658bc30c22 0x235444740cb86b6))) (q (q (w 0x387c44485af0196 0x2b82065c88b01e2 0x32c4328df105c2 0x32e1ad857d1132) (w 0x223c5e1c4fd033d 0xc543768a431c3a 0xd6c445812d1122 0x32e6f68e0b0196)) (q (w 0x17a2705c3851469 0x3804170833b0672 0x387e1aa8b8e8bd3 0x18f4710c635116d) (w 0x38964f283da9c47 0x1ffa54ac2b91529 0xdc41674e278c6a 0x17fc11882e9017e))))) (q (q (q (q (w 0x32d22ffc1dd1a0e 0x38a600288670742 0x2922536c12d14d9 0x3822715cc4b17d2) (w 0x14145e340cb8196 0x38b631c88829c13 0xd32704c4f51c11 0xf406c4e2f8662)) (q (w 0xa3c3aa4e318086 0x1b6c3658a129c67 0x38d60ee8d069427 0x32bc2aa833d16a1) (w 0x38de06587bc96a3 0xd6c28d895f1b0d 0x38e626884a49b0f 0x38ee17082e50f29))) (q (q (w 0x38f60a08a8d1029 0xf5c24b83a31c09 0x3142b18459083e 0x1b2062c38b079a) (w 0x314251406d8b5e 0x38141d1842d09a2 0x3146b28796818b 0x1ddc380895d0e36)) (q (w 0x312c2ce87790ede 0x2264268806d1112 0x4c455540c5846a 0x5ac0628326885b) (w 0x3fc08687c30212 0x220c4bf880706b6 0x2b846f840c5913a 0x5e460280931c76)))) (q (q (q (w 0x134427e857d018a 0x3fc08687c31132 0x25fc403835b1c6e 0x201c0f1889d1106) (w 0x220c44e8e3712fe 0x38dc2688add0c7a 0x5ae1ce8890818b 0x4fc3e1810d17e6)) (q (w 0x13444bf88070272 0x38dc062889d1106 0x2a62062c88f0c7a 0x5c010840d070e) (w 0x20b43ce8487003a 0x134427e871f0ad6 0x1b845c6456b8cd6 0x201c4bf8dec8e3f))) (q (q (w 0x223c71b856b03c6 0x222c062c0c5113a 0x2aae27a84a28ad7 0x2b862e685a51871) (w 0x37e40e88a1703ad 0x4b45284a17817e 0xdae1b58bde971b 0x2f2602c95f10d5)) (q (w 0x2f6c2544ded80c2 0x9c413a83729be3 0x2db61b88b6c86e7 0x45a6fcc4f518a5) (w 0x36c2702c0170042 0x133c31a86630b76 0x13f442c85390bf2 0x151c61e45bb88f6)))))))) (q (q (q (q (q (q (q (w 0x38fe23f87a49b63 0x390616882df0c5e 0x63400981051be1 0x314c298855d0caa) (w 0x2f3444f8dab0b76 0xca43ec87b9154a 0xc3427e89e715c6 0x37c6024895a98a7)) (q (w 0x1f64721c6390f7d 0x37c45f94e4595c6 0x43c268832119fa 0x12a4589830697e7) (w 0x227c27e8add099e 0x6342ae8b0a9627 0x13f44f38dab0b76 0x2c4c082884b179a))) (q (q (w 0x24cc0ac8329154a 0x100620085bb861a 0x2a9627a85051971 0x2b7429881b31c09) (w 0x6ce27e8bcd1372 0x63400981051855 0x2f346d58b0b0aba 0x13f46e5827b13ce)) (q (w 0x17ec49940139266 0x372c17580131a3e 0x37b41e4401389fa 0x34d40f782c908ae) (w 0xfec29c8dab0cc6 0x372c2fe847b080a 0x18c42d689330baa 0x12b46e582eb0bfa)))) (q (q (q (w 0xf2422b42c988f6 0x18d44b48d35039a 0x218c2fc85390cc6 0xb2400d827904fe) (w 0x12b444889e715c6 0x7ba0e6c47b09fa 0xbac17a86510686 0x11344318d1f19ce)) (q (w 0x195442c8d8d08a6 0x13f40e684cf1082 0xb262698b1e839b 0x38ba1a1c2210d15) (w 0x26e42ae8c430172 0x365a05cc4d109fa 0x15840f484491886 0xf2629c84d1105a))) (q (q (w 0x9422aecc5f1ba9 0x362a345cacf145e 0x13f44ca482d88f6 0x25a631c88a490b3) (w 0x3602517c59b10b9 0x2c2a589cbdf1b62 0x18d440c4c2b8a82 0x339e2a38d949973)) (q (w 0x13d4572836b18b1 0x224c6738cd7187a 0x335a1b5cbcd109e 0x2c2c27a8c598a82) (w 0x301440b8da317be 0x22446bb86430ede 0x339e5e6884b11d6 0x339c68fc6391155))))) (q (q (q (q (w 0x9c4176803699cf 0x220453f8b9a9a6b 0x380a6c0c76f095a 0x380c6624d8b8556) (w 0x365e27685569b2b 0xb4c1be4da388c6 0x36566ca83571b57 0xee08781e10075)) (q (w 0x1b4a6eac0f51959 0x256c3d281ff0106 0xee43983210076 0x2c92369c3551289) (w 0x2e3c15589459c06 0x116c27486e31b96 0x32bc2aa8553067a 0x1ddc4bb874716ae))) (q (q (w 0x146c3f986430ede 0x22444998d7713ce 0x212c46488eb10ea 0x339e673891b1256) (w 0xda6f6c4d30949 0x37545a74df18182 0x2f7c6d88da09bab 0x32941158c589b43)) (q (w 0x21944028bcd1b42 0xeca62cc8271102 0x160415b843d1a9e 0x4cc3308313146a) (w 0x4ce28d8c7106b6 0x2f9a15bc1091bd9 0x10f659f89d30676 0x14246f64d4f96be)))) (q (q (q (w 0x30ac66b4e058212 0x3132615c84b1b42 0x22ac6158817180a 0x30ae5c483370c72) (w 0x18e440b8c411155 0x13a427a8b0b1b42 0x212c5e688911856 0x25744bb81329883)) (q (w 0x9145164c4d92be 0x2e54626876f0c86 0x353a717c51b06b6 0x1d1c2aa8caf067a) (w 0x2d5c3bc87770e02 0x26aa6a7c51b12ee 0x353c723c6430c7a 0x1dbc7234e498556))) (q (q (w 0x212c4958dcb1c92 0x22ac4f387f31192 0x182c1e688751c5e 0x328c1d94e479122) (w 0x2fec15c85ed00b2 0x16644ce865f14d6 0x10cc4bb87710c86 0x154c58587410e86)) (q (w 0x391c27484f50a0a 0x21d462089330a36 0xece67383cd0c16 0x29ae4e1896f16c1) (w 0x246a5b0c35d1b55 0xa8c01b43b38766 0x243174bfb81ba 0x2c943bb82d10e8e)))))) (q (q (q (q (q (w 0x30143a040098c86 0x316431c81a910ce 0x91a620c4e91102 0x2c9406482d106a2) (w 0x2b842fc88930b32 0xcdc2e6889d178e 0x32402f8008848f 0x28cc2b985fb0b1e)) (q (w 0x17347088b27081a 0x218c5194009866e 0x18ba02fc5fd0bf2 0x1ddc1688747149e) (w 0x370a527c643164a 0xaf422284490b1a 0x18ac3148a33057e 0x17c527858f1826))) (q (q (w 0x13a42e682470012 0x310419b850509ea 0x196a004cab9132a 0x1dc4321858f1ae6) (w 0x1d043a182d112ee 0xcdc28d855304b6 0x26540048ab909d2 0xa0a004c3b30b9a)) (q (w 0x26541d9405f85da 0x18a423b88e8848f 0x3904592858f0b46 0x2a944478a330bfa) (w 0xecc2e68337048e 0x2ae40048873108e 0x180433140098766 0x22cc628881e848f)))) (q (q (q (w 0x29467b83e684b7 0xb8444c43b389a6 0x1b8c6248d088893 0x1f8416e845f09d6) (w 0x21a443c887d1102 0xb84497462b93ce 0x1554657862b149f 0xdec3bb87470aa6)) (q (w 0x190c3bc870106fe 0x2419b88911586 0x219c2078c228c57 0x220416e86391186) (w 0x293c434887910fa 0xdec31585190a26 0x190c3bc870106fe 0x18ae19b80091586))) (q (q (w 0x219a570c3a9144d 0x119c31c89d306a6 0x21e443e888105ba 0x28ca157c2af10d2) (w 0x216c4a68bbb048e 0x144c15782e10892 0x155c1a885110a32 0x1c041bf837b0aa6)) (q (w 0x1ddc3a383370ef2 0x13d42828ac30c86 0x91e004862b09d2 0x38043098c9d0dc5) (w 0x2d7c497844986fe 0x1de43808555195e 0x257470587770e8e 0x1dbc4bb851b16aa))))) (q (q (q (q (w 0x91c315cac30c86 0x154a123c009066e 0x1ddc3a38c2393fe 0xae430b4c418c86) (w 0x328e3aa89d318b3 0x1d9c481833b1192 0xcac17086430eea 0x339e23385130a32)) (q (w 0x1ffc3278a310cc5 0x13a4284855719ce 0xd4462085110ca2 0x24bc1708b2506fa) (w 0x1ddc3a387790e02 0x2b0c32187750ece 0xcf43714a3190ea 0xa9a2f4ccaf0bd2))) (q (q (w 0x1642dc826f0d9a 0x17a4153ca350966 0xddc4978bfd153e 0x15545af865f136a) (w 0x1b54380862b16c2 0x21d43bb87470ef2 0x2d5c5aa895d1c16 0x1dbc4bb8a310a36)) (q (w 0x241238ac30c86 0x16e631a87f4848f 0xda24ac49517f5 0x2941f7462b83c2) (w 0x9c7144a3189a6 0x5844b28ced149a 0x1a4435d895d0e8e 0x146c3bc876f0eee)))) (q (q (q (w 0x266a5fdc12d061a 0x12cc52187870c1e 0x2ff40968bfb0c86 0x128a307c51b10fa) (w 0x20aa3c3c39509a6 0x3314490499b976e 0x32bc275845b0dc6 0x1c043a385530aaa)) (q (w 0x23cc32187790eee 0x279c15887fb15ce 0x236419b82471132 0x2ede004887d127e) (w 0x18d43218dbd1271 0x13a42a987430ee2 0x30fa5dbc009176e 0xc5c567811b03c2))) (q (q (w 0x24e46de8221164a 0x2db433186350bbe 0x22fe43e885b117e 0x2264519860119e1) (w 0x22fc27a85051776 0x14746f1881f1166 0x216c19b8bb70a22 0xdfa45fc009129a)) (q (w 0x1c0435d86e71662 0x2cc609687790ede 0x36f45dbc6351af5 0x2484598864317f7) (w 0x253445f87d510fa 0xc5a45fc009066e 0x168c0644b318442 0x1b8a620c35b1c5e))))))) (q (q (q (q (q (q (w 0x1d1c657833d16be 0x6943b7877712ee 0x2c94064864305b2 0x18f46bd4ce78a36) (w 0x1fec6738cf19b7a 0x3104459889913ce 0x21f449f88d9066e 0xeca45fc009117e)) (q (w 0x15544368459072a 0xe5464543b397fa 0x1252620cbfd10da 0x193415881e10bae) (w 0x1804592822b1c76 0x198c6de84550582 0x201431a837110ee 0x28cc62085110a3a))) (q (q (w 0x91c004886513ce 0x220441388bf066e 0x12dc02d89c288ab 0x1aec4ae86e712ca) (w 0xb7462487790ede 0x4b459280c90c86 0x279c3f08bfb1a12 0x21e4434833710ca)) (q (w 0x1d1c6cb405b8f76 0xabc1a9877713a6 0x2c94064864305ba 0x28cc3f082ab17f6) (w 0x18e4433886513ce 0x115402d85190a26 0x21a441388791102 0x16e45f83370012)))) (q (q (q (w 0xabe170859f1649 0xe542698abd10c9 0x146c5fe845590da 0x219224ac337055e) (w 0xb7463f4601855e 0xdfc5ab8555067a 0x1ddc38089770e8e 0x190a373c7790ede)) (q (w 0x183c43386e719e2 0x279c51987e10556 0x146c24a87bb0c02 0x21a4413887900b6) (w 0xcdc1238009055e 0x304315405b917e 0x28a224ac2d1159e 0x118c479860189a6))) (q (q (w 0xce44e8835713a6 0x1254592837d0676 0x10cc3fd893f11b2 0x116432187790e02) (w 0x25940788304892b 0x12543ea83291132 0x207c2898de31166 0x1d1c2ab81a90aa6)) (q (w 0x190c3bc87770d76 0x2eec27485d910fa 0x142432785d709ea 0x12564a68bfb0ca2) (w 0x16c24a851b1845 0x1ddc3a38009048e 0x18f4459460f8c86 0x168c6bd8e2f0c57))))) (q (q (q (q (w 0x21f424a860f1b7a 0x125602d82470012 0x183e17c82c1136d 0x58407a80f31c51) (w 0x7843dd812d12ca 0x11ac433860f006e 0x3042ab863908b2 0x6a43f088050a8e)) (q (w 0x13a4284822b0f2a 0x19441d785d90bae 0x1aec34888810c9e 0x1d9c3bb87470ef2) (w 0x154a01bc6430eea 0x1724274861703ee 0x328a0d4c64f0ca2 0x155c28c851308ce))) (q (q (w 0xcec32884e90aa6 0xabc470832b1206 0x1c041be83510352 0x1dd43b382e10ef2) (w 0x7de32187770e8e 0x7dc3ff89e71139 0x1c041be83510352 0xb843bb87470ef2)) (q (w 0xdc32187750ece 0x125402d82470012 0xdc5fd8d78806f 0x375c70140378012) (w 0x34dc4f38a9f0fc2 0x183443287bb0892 0x32bc2aa83b308be 0x1c0443c886917fa)))) (q (q (q (w 0x1dbc4bb895d0ef2 0x29343ca87750ece 0x146c32187770e8e 0x1d046c38e0e8353) (w 0x1944274855303ef 0x163c6de8d7b0a36 0x367c15341a98352 0xd6c22f860d0bd2)) (q (w 0x2d845fe8b950aaa 0x1b5438082e1055e 0x1d9c3bb87470ef2 0x2d5c4ae8e0b0eea) (w 0x190c3b7897716aa 0xdc0d4851b0b3e 0x24123805b092a 0x1fc44f3888e806f))) (q (q (w 0x6a61708b7680b7 0xdc4918dbf10e6 0x2d6c6cf42478012 0xd445998814854f) (w 0x8021d9c37912a2 0x1b6c12586c50052 0x8062f2822119be 0xce410086351239)) (q (w 0x18e445483b30676 0x1b543b386170bbe 0x247c3bc87750e02 0x36fc439864305c2) (w 0x193c2e480091246 0x194428487f1154a 0xece01b8247124e 0x33e224ac5e11661)))))) (q (q (q (q (q (w 0x305a2f4c35b05c2 0x1c44535460f821e 0xdfc30b8e030cb2 0x25743b3837d16c2) (w 0x1dbc3ba87010d76 0x183c3e586430ef2 0x247c46285c90bd2 0x36fc447864f05c2)) (q (w 0x2449183b3048e 0xdc02d803710e6 0xdec16e8c488013 0xb5c4e2403786fe) (w 0x1b8c01b83371c06 0x368c28c8513048f 0x37b4436846b17fa 0xdf21d9c87910d2))) (q (q (w 0xa140cb250502 0xdf2307cde915f6 0x183c6a7835d167a 0xcf4657855516be) (w 0x182c332888114fe 0x1c0443c8869095a 0x25dc4ae87790d76 0x1b163bb87470ede)) (q (w 0xcdc7018a950ca5 0x672373cb2506fa 0x1aec07a8163004a 0x119c4e240258d7e) (w 0x2c9437383370dc6 0x68c01280aa833b 0x119c6cb40ab865a 0x2ca456387248347)))) (q (q (q (w 0x8dc4a0471183ba 0xa7439282f90122 0x2c9419b8c351be6 0x219c540871105a2) (w 0xe8c08d812d03ba 0x149425884b3100a 0x21b422c845f0e72 0x2ff465785530aaa)) (q (w 0x1f84284887910d2 0x44c152423790fa 0x1b74277429d8a12 0x31c46ea8b3e85f3) (w 0x15545af860f07f2 0x13be28d833d195e 0x30d236ec08d02e1 0x2bea388c5090f22))) (q (q (w 0x25dc5af479180f2 0x1ddc3a3876f117f 0x29366f68888936f 0x24fa535cb55128d) (w 0x2fc69a4a959206 0x2b3e1768c30958f 0x171257dccad0969 0xd2402045c585be)) (q (w 0x2e5a020c5090226 0x25dc3a38b61067a 0x1ddc4db833b0e02 0x190c67387790ede) (w 0x326467e4b298a36 0x20cc71788ab1122 0x24ac43a8b291aee 0x1994499860b1192))))) (q (q (q (q (w 0x2242419c54d0012 0x146c4da88ab11a6 0x153400486651266 0x1dbc4bb88330fe6) (w 0x22aa599c6431663 0x2cc47178deb11a6 0x1fcc5998d770b32 0x24cc30588751066)) (q (w 0x20ce2a680090cca 0x25744bb86b509dd 0xd7421e86f90df6 0x2cfc16f8b9506aa) (w 0x10f628d833d0aaa 0x12cc2f68cad0ec1 0x25dc5b087910cb6 0x1d0438086bb12ba))) (q (q (w 0x166428d843d0e96 0x10d4397443d9652 0x13be28d855516be 0x1d044ae8977080d) (w 0x10f2203c51b09de 0x13be2038b291aee 0x254c01782d914e1 0x1b542038de7038a)) (q (w 0x1d1c2aa89770ef2 0x146c25981210eee 0x716321876f12ba 0x7740ff85c50f4d) (w 0x44c1a480410612 0x190c3bc86d51122 0x13bc3f98ad3102e 0x199449988330f9a)))) (q (q (q (w 0x2324305854d0012 0x22aa020c8751256 0x35dc71784ef8c7a 0x21d402085c59356) (w 0x2433289330c16 0xb641bf40418a9a 0x1664538872f8676 0x1c044bb87710c86)) (q (w 0x32bc3a587410e86 0x190a1f8c3f10a36 0x32bc3a187710b8a 0x1994499851b0082) (w 0x21d42a680090c16 0x13a4275819c8083 0x1ddc3a387790e02 0x67632187750ece))) (q (q (w 0x6742a985131945 0xcec19c89c508be 0x24ac157837d066e 0x21d449782e11192) (w 0x1ddc3a387790e02 0x2b0c32187750ece 0x79c38845c58082 0xa7444847438212)) (q (w 0x149414ec81703ba 0x2324495855305f2 0x147414e48338fe6 0x117c3a187cd1066) (w 0xb841578337138a 0xebc3d3876f12ba 0x1d1c49787750ece 0x17143f986430eee))))))))) (q (q (q (q (q (q (q (q (w 0x1534004867110ea 0x155a14ec0411586 0xa7423382950836 0x1ddc3ba87470ece) (w 0x104561892f0c86 0x3344554404190ea 0xe3a14ec3950562 0x11ac52b83d700fa)) (q (w 0x17c413587548b8b 0x1d642e283a905aa 0x170c36b86d90e0a 0x28c216ac46b0516) (w 0x1ab416a45c5872a 0x1dd43b387770e36 0xa5c38942d58c86 0x5740b080f300e2))) (q (q (w 0x1dbc4ae8cad096a 0x1c63bc86bb0f22 0x169c0ff8b1107d1 0x2b5a14bc3951bee) (w 0xe8c71a80df0582 0x58425a80f100de 0x25743bc86bb02ba 0x12aa2f8c0c10ede)) (q (w 0x11e42f847138212 0x15cc322829c8be3 0x1d0e2c78ae7072a 0xe2c2e481ff0af1) (w 0x20c560861d04a2 0x19d438242e385c6 0x121423c8ca48c3b 0x134c28487128e0b)))) (q (q (q (w 0x1c4e47b87ff072a 0x1b8c419cd951241 0x295e43e893f1463 0x1de438080410e6a) (w 0x2ff46d1815907ee 0x155422d855309d6 0x2aa632187770e8e 0x2fda199c333096d)) (q (w 0x25746c0886712a6 0x18f449e4ac18ede 0x3004598c8b71623 0x1b8c5608b291b2a) (w 0x13ac22d8aa914d6 0x1de438085530aaa 0x5641fb876f12ee 0x190c3bb87471b46))) (q (q (w 0x219c4e383b29553 0x1de4380887d0c72 0x1dd43b387770e8e 0xece02087350c86) (w 0xecc16a8a951461 0x1de438080410e6a 0x5641fb87750ece 0x190c3bb87471b46)) (q (w 0x2aa428985190a36 0x86c2f7858885ab 0x2cd4519831d0556 0x1ac444e8321060a) (w 0x5043af88630752 0x1b8c6ca88b71622 0x29fc61689470c16 0x146428982d50ce2))))) (q (q (q (q (w 0x242568aa90a36 0x1de438080410a9a 0x5641fb876f0e9a 0x190c3bb87471b46) (w 0xfdc3328a5685ab 0x36bc06443b382b2 0x22dc0a081d706a2 0x1b8c06081e11b2a)) (q (w 0x30b44a38b270f62 0x146c28983b314fe 0x11ac236845b0a22 0x13d428285570aa6) (w 0x12b46d182d509d2 0x1de4380854d0012 0xfdc32187770e8e 0x13ac2a942d582b2))) (q (q (w 0x1d5462c4a318a26 0xcec19c86e114af 0xabc57c845f06fa 0x1d9c3bc870105c2) (w 0x1d1c65785550eea 0x23da554c6430eee 0x2aa44798b290cca 0x1ddc3a38a31195e)) (q (w 0x21ea560c8ef0c86 0x23cc0d186e31b2a 0x146c28c88f70cca 0xb5443688ef1582) (w 0x1de4380854d0012 0x1d1c518815907ee 0x1e1a16ac6430eee 0x1ddc3a3855309d2)))) (q (q (q (w 0xac615888989623 0xfc1f386eb110d 0x1eb405281e10182 0x2eec22c83b308d2) (w 0xac427485050aae 0x15340048665103e 0x1dbc4ae87790e02 0x2aac3bb87471462)) (q (w 0x147428c839509a6 0x10432182d51622 0x134c3588a288563 0xb5c11282ba8767) (w 0xce47018c4900d2 0x348401b80b70676 0x169c31c887710ce 0x29438286a107de))) (q (q (w 0x21e43ca86e30db2 0x2de0ac83f70e02 0xdf419d8a571c05 0xb8415786e30577) (w 0x68c1d780b7152a 0x14741d986650562 0x2aac588851b0a32 0x28c416a839509a6)) (q (w 0x1c04020854d0012 0x1d1c3b7895d0ef2 0x190c3ba87670eee 0x24e205bc15907ee) (w 0x25744a982b18c6a 0xb5633288f30ede 0x2fc5438d5d03ad 0x11b43d68e3506e2)))))) (q (q (q (q (q (w 0x76c07d885b08b2 0xf5c1d482b08767 0xecc2ab82f9082e 0x1464289851d103e) (w 0x142408482d50a22 0x1994479893f0ff6 0x1d1c38d854d0012 0x5641fb86430eee)) (q (w 0x26d468942d5816e 0x2a3459843b39102 0x2b3a350c977180a 0x24f40848e350b4a) (w 0x1ffc43188230f62 0x1af459246d98b9a 0x1a8436c8a7105b2 0x12c44a983d10766))) (q (q (w 0x1b54020846d08b6 0x19c405b895d0ef2 0x1dbc4bb854d0012 0x155422c855309d2) (w 0x1a8632187770e8e 0x228c35ec8d31111 0x1a8438987eb189a 0x2dc321876f0082)) (q (w 0x23439f46a185aa 0xbb405f8be501be 0x116423687b11c6a 0x1b62375c1db10c6) (w 0xf5c3d883a908fe 0x107420b8b270106 0x1bac2ab82f9081e 0x386c284810901f6)))) (q (q (q (w 0x23dc3ff894703b6 0x144c28e8a7f185a 0x1a84288851b0a32 0x2425682d50ce2) (w 0x1d1c38d80410a9a 0x5641fb86430eee 0x1af447142d5816e 0x3045de46a18386)) (q (w 0x203c08181831b1e 0x175c08d8d750d42 0xd4461a81bf0966 0x79c1be833709ba) (w 0xb8415787390212 0x21b447787eb0f3e 0x32bc5fe84e908be 0x1c0402085530aaa))) (q (q (w 0xfdc3b7895d0ef2 0x19c41d780b702b2 0xb542a680090c16 0x1dd43b387770e8e) (w 0x18d443b46a18c86 0xa5435ec3d70752 0xa2a36cc41b082e 0x155c36c82f90b86)) (q (w 0xa2e0ac83f708d6 0x37cc0eb813f0e51 0x38d419b8371017e 0xabc284810901f6) (w 0x20ec3f5879f101e 0x1474677828b10da 0x1a8428885190a26 0xb543058671075e))))) (q (q (q (q (w 0x1d1c38d854d0012 0x190c3ba87670eee 0x38143fd40fb816e 0x29401f84a68517) (w 0x2e1c3ed84790182 0x33bc3c385091a2e 0x1c4c332828b075e 0x134c588851b0a3a)) (q (w 0x2dc07d83cd072a 0x1d1c020854d0012 0x190c3ba87670eee 0x116c3c88002816f) (w 0x23cc43e893f0faa 0x257470a87790d76 0x1b143dd40038ede 0x1e446fe8ac081f7))) (q (q (w 0x29ac07d8b290fb2 0x1de435d80030cca 0x32bc2aa8a3112ee 0x257470a87770e8e) (w 0x2942001c6430ede 0x24fc1fc8b41195a 0x1f543c8868305ab 0x28c43bc86bb10fa)) (q (w 0x257470a8caf0aaa 0x190c3bb87470ede 0xc1ca89a7079a 0x2dc020854d0012) (w 0xfe465681608007 0x1a866d180850f22 0x23dc47087d9128e 0x1de435d866501f6)))) (q (q (q (w 0x146c3bb87471462 0x1a843ea40fb8a32 0x23cc46c887d127e 0x28c43bc86bb01f6) (w 0x3ee28c87770e8e 0x20ca350c643134e 0x12bc1d8815d1386 0x236433886bb0e02)) (q (w 0x243ea893f10fa 0xd0c49043b18a9a 0x1f5433887790762 0x3ec1ca86a110fa) (w 0x10405b80030c86 0x19c4158854d0012 0xc07d83950d42 0x2dc020854d0012))) (q (q (w 0x14c5a940038c86 0x32b40ae8161096e 0x274c064832d004a 0x1b9c16b82dd1c06) (w 0x21e43dd8af90dc6 0x1d9c3bc86bb0e02 0x38540d18a310eea 0x154c274876f12ba)) (q (w 0x1ddc3a3855508be 0x2a5455440258c86 0x1dbc4ae8e15004a 0x1d1c51887750ece) (w 0x9630586430eee 0x18e4701803710cd 0x1c042ab819d05ae 0x21a443c86e30ef2))))))) (q (q (q (q (q (q (w 0x190c3bb87470346 0x274c05580c880a7 0x1afc16b82dd1c06 0x1b5c34e86e30ef2) (w 0x190c3bb87470346 0x2ac15d8b248157 0x1eec37180530a9e 0x1de4380886910f2)) (q (w 0x1ddc3a383af0346 0x14e32187750ece 0xce465186390009 0xb84157837d0676) (w 0x9428c8053152a 0xc30581a30ce2 0x1c042a680091462 0x1d9c3bb87470ef2))) (q (q (w 0xe05b86430eea 0x962d282390b19 0x8f44a9872510ee 0x153425684db10da) (w 0x2ae1ca897480a7 0x46c1d18a8100a6 0x327425984b10bbe 0x387439c880510ce)) (q (w 0x1734440840715a6 0x1eec43e87e10cca 0x1042a6800910f2 0x13a44ae8e1512ee) (w 0x155434182f880a7 0x38543bb8747195e 0x1dbc4bb8a6b12ba 0x943be40fb8c86)))) (q (q (q (w 0x8f43e785df0f7e 0x254c64e89b51bba 0x25743e287d90f66 0x714598402592ee) (w 0x1d1c70a8caf12a6 0x4b44bb8a6b0eee 0x190c3b7895d0966 0x1fac58d8888838b)) (q (w 0x12b426d8025038a 0x12c41d184e90a9a 0x1ddc3a3855301f6 0x2ac321876f12ba) (w 0x2482012c6650b9a 0x1f5425980fb825a 0x2402980250ce2 0xc05b80410a9a))) (q (q (w 0x154c3b7895d195e 0x190c3bb87470aaa 0x1eec11b8794804b 0xc05b876f12ba) (w 0x155401284710c16 0x14e32187770e8e 0xa41468ceb0111 0x1f3c2c0824f0496)) (q (w 0x2261d187c5052e 0xa3403c802f0069 0x1a3c33c838d0522 0x4b41b386f30e0e) (w 0xae404485250242 0x12c42e480590c2e 0xcdc19586530966 0x240c157837d0e72))))) (q (q (q (q (w 0x19c432b805305c2 0x182c5fe847108be 0x38542748459004a 0x242a98555195e) (w 0x1b5438080410a9a 0x1d1c3b7895d0ef2 0x190c3ba87670eee 0x219a012c003016e)) (q (w 0x46c09681d706de 0x178c65280c10be2 0x386c28488270c86 0x1af201ac1dd0a22) (w 0x38ac23582f9082e 0xebc3ca803510da 0x1f84402866510fa 0x21a443c87bb14fe))) (q (q (w 0x1042a68009095a 0x1d9c3bb87470e36 0xc05b86430eea 0x9428e85130a32) (w 0x12bc5d484aa806b 0x2146f3816101e2 0x12b426d88f700a7 0x1c6c3bc86bb0a9a)) (q (w 0x146c3ec86430eee 0x17343ff85090156 0x23ca044c51b0cca 0x153425684db00a6) (w 0x1ddc38d87790d76 0x2d3a029c7d50c86 0x11cc16a82df005e 0x1b5c17c872b0aae)))) (q (q (q (w 0x17c20e2c93f11b2 0x1aec52887ad03ba 0x2eec07d885b0ef2 0x14c1e681c5081e) (w 0x1f5440f85091c36 0x153404486710ff6 0x1d1c3bc86d50d76 0x146428886430eee)) (q (w 0x3022029c51d0a26 0xd9c12586170442 0xa3414986f50ebe 0x328c57c86e304d6) (w 0x181a044c4670656 0x12d461a811b0bb2 0x1f9c405879b0e66 0x2241c28005106a))) (q (q (w 0xdf419b89c5075e 0x14c1708903055e 0x1464289851d006a 0xc01285110a36) (w 0x1042a68009016e 0x25743bc86d50e02 0x1d9c3bb87470ede 0x333a001c6430eea)) (q (w 0x25fc7074025872a 0x86c5914035900a 0x219c06b8a0f011a 0x2fc17685f708fe) (w 0x1aa45198bcf0c7a 0x362419b829f1872 0x194c0f085cd0ae6 0x13a423687950b9a)))))) (q (q (q (q (q (w 0xd40fb85530aaa 0x304c2c783cd148e 0x199444080410006 0x10422a854d0012) (w 0x23dc7178d00806b 0x37aa029c5a3148e 0x1042698b110856 0x182c02980030b32)) (q (w 0xd42a680090cca 0x28841d940358006 0x7dc2aa83cf0962 0x24332888110da) (w 0x9452381970a9a 0x163c01a85090212 0x1a4a029c0410006 0x37ac614876f050a))) (q (q (w 0x101c71788a311a6 0x15f42e6860b0b1e 0x14240848025148e 0xc02985a30e26) (w 0x65c2a680090cca 0x243a18041006a 0x9600180410a9a 0x291c4b8812d1c1d)) (q (w 0x21b201ac3cd07aa 0x1eec4408035190a 0x199401280030b1e 0x1042e6854d0012) (w 0xfc4203843c806b 0x1f143f588ef11ee 0x168c2c78c851172 0x182c0128003006a)))) (q (q (q (w 0x17342a680090cca 0x2c6c71b40358082 0x32142568a4709b6 0x1042a685cd006a) (w 0x9601280030b1e 0xd66de8bb70ce1 0xc2a68009004a 0x168c64288f6804b)) (q (w 0x163c33285cd14fe 0xc012851b006a 0x153400484ad0082 0x154c2758af88007) (w 0x178464e40258aaa 0x22ac31e8928806b 0x14e65c88228083 0x2002044c63506d5))) (q (q (w 0x372c05180b783c2 0x22444e88630f62 0x11b46008c0500a6 0x155422c876f0006) (w 0x1ddc3a3855309d2 0x134c4c940538c86 0x3ee403880f0113 0x222441d8d8f19ad)) (q (w 0x16dc67b83ec838b 0x2f340e284d30152 0x23da0e2c76f12ba 0x3ec0e2889d0112) (w 0x1dbc0018053180a 0x154c274855508b2 0x14e32187770e8e 0x24ca044c3251b71))))) (q (q (q (q (w 0x341a029c0530cca 0x190a07dc109104a 0x380a029c05304fa 0x300402041c5967a) (w 0x10602986430ede 0x18e431885b71145 0x7de17586650bf6 0x23dc50684d312e5)) (q (w 0x327c6dc81f7116e 0x155422c87d3021e 0x9044ef87770e8e 0x10402986430006) (w 0x8de0878db483ef 0xfb444983a30665 0x220c05485b70c7a 0x25741208889131e))) (q (q (w 0xb6c4a242398e9a 0x43c64f8db90556 0x1c8437186cb0472 0x182c0ac83f7067a) (w 0x116465789b716aa 0x277c3bb87470aaa 0x14c0208b570482 0x190c3b789770006)) (q (w 0x46c4f6423983ee 0x36e425983510fca 0x293457b8c9f13d6 0x277c11c89bf05f2) (w 0x26dc2a98caf09d2 0x5641fb80030482 0x14c3bb874712ba 0x25dc0fb8b550082)))) (q (q (q (w 0x1f6a020c6430ede 0x222029c80f056e 0x7de42d889913a2 0x28c40f81e11002) (w 0x11b43d68c050473 0x1043b7800317fa 0x1ddc3a3855508b2 0xa2c479423d8c86)) (q (w 0x1e7c07d87ea849f 0x362c01b40fb9076 0xc94371826b9b72 0x200c403845f021e) (w 0x5641fb881f1036 0x23cc4e88dec8517 0x28c40080888523 0x37b441d879f1112))) (q (q (w 0x380c1ab8d50852f 0x2254158c6e3006e 0x117c2388297021e 0x11640ac83f70522) (w 0x1b8c64f826a856f 0x1e5c3d4810f064a 0x784148845f08e2 0xc518828b056e)) (q (w 0x32bc2aa815907ee 0xa5a135c55309d2 0x14c127847119de 0x8f4602826b137e) (w 0x1dbc3bc87010006 0x13a42aa84590082 0x190c3bb87470aa6 0x1045fe892e80a7)))))))) (q (q (q (q (q (q (w 0x2a44228176847b 0x1dbc4ae88eb09a6 0x14c11e824113be 0x380a127c6430006) (w 0x224c064837d168e 0x1b8c4eb821906a2 0x27344e488950f86 0x93c087810d01fe)) (q (w 0x28c44ef829108be 0x1c040ac83f70482 0x32bc3b7874d0ef2 0x154c2748053047a) (w 0x1043bb87470aaa 0x5da10cc0030c86 0x334408484ab10ae 0x23cc3fd832309a6))) (q (q (w 0x56442d88b31ba6 0xc8c0518d988213 0x93e451879f0fd6 0xc8c4f081e70f31) (w 0x134c054817302ee 0x904259811b049e 0x25740848471137e 0x154c27485550ede)) (q (w 0x86432187770e8e 0x1040018053047a 0x200406086088083 0x18b40f080a31512) (w 0x1e5c44e82f51b8a 0x354c39a8995100e 0x190c2a685b30b9a 0x14c11c87ac80a7)))) (q (q (q (w 0x116423684e9180a 0xc2aa855317fa 0x190c3bb87470ede 0xc944f440538082) (w 0xc942d48aae8213 0x1f8c3fa82198146 0x18f444942398f1a 0x1dbc4ae89531106)) (q (w 0x1040018d530c86 0x18f449c423d80a6 0x25745fe88b312a6 0x14c11e86430ede) (w 0x2a42da83ee80a7 0x23da11ec39509a6 0x4ce30587350266 0x13a411e8c0504d6))) (q (q (w 0xc2aa855308b2 0x25743bc86910e02 0x1ddc3a3876f12ee 0x93e02980410c86) (w 0x4ce001823d0265 0x79c07d8c07101d 0x1fac0998c730f3e 0x154c22c84e9047a)) (q (w 0x1a4412780030aaa 0x1dbc4bb895d0ef2 0x10432187770e8e 0xf6444440fb80a6) (w 0x116411e88a31392 0x1ddc3a3855501f6 0xc321804100a6 0x14e4f587f28083))))) (q (q (q (q (w 0x22cc44c89d107b1 0x4ce26988d081f7 0x222127c3d91145 0x201c4018089821e) (w 0xa2e28e881684d7 0x30f442580891121 0xc14589330cca 0x226020851b0a22)) (q (w 0x1b8c01bce03006d 0xaac3ed8da30517 0x207c135832513d6 0x5641fb88071036) (w 0x11ac6d182468523 0x91c1928052848f 0xc4958891125e 0x144c28c815907ee))) (q (q (w 0x1d1c3bc87010082 0x190c3ba87670eee 0x306459240538112 0x13a419b85570113) (w 0x173439a86651572 0xade5b68662852f 0xf741eb802b071d 0xb565f486428577)) (q (w 0x354c44e8297852e 0xc9418342db8b66 0x22644e8869e865b 0x1e5c2ff88ca8667) (w 0xea411c81091056 0x26fc17c841707ae 0xf340ac83f7048e 0xebc596855709d2)))) (q (q (q (w 0x1dd43b3871b0666 0xb6c3bb87470522 0x14c32187790e02 0x1464289851d0a36) (w 0x2da084c0030082 0x22640fb87ad1a36 0x2de22c846b08da 0x42444e86b10d3d)) (q (w 0x1c043a38291016e 0xb6c32187790eee 0x146428d800300a6 0x14e020851d0a26) (w 0x347a05bc6391011 0x10428d893300a6 0x7de2d982968213 0x105c15d87091991))) (q (q (w 0x273445d423987ae 0x18e412089df1106 0x91e08480530006 0x22dc44e86b107b1) (w 0xc0298109048e 0x19e2029c0410a36 0xac0438697135e 0xea469083d707ba)) (q (w 0x43c161402b87ee 0x200c40380a90b6e 0x3362043c665101e 0x20ec44489c9064a) (w 0xfb41d185828213 0xd4433185df0c3e 0x2e24326833706f6 0x2f1a123c4d30cca)))))) (q (q (q (q (q (w 0x2a433282c31aaa 0xc944fd42918b6e 0xfbc25082911056 0x13a427a855708b2) (w 0x134c05485b7048e 0x2f34043836b0212 0x21e30586650c6a 0x1f6c084c1a30515)) (q (w 0x207c19289eb0556 0xfdc40d880704d6 0xaac084424782b2 0xc944f58db90fd6) (w 0x20ec47988891392 0x4260ac83f711de 0x4e409f8c870e91 0x22644e8832502ee))) (q (q (w 0xc940f08c6e84d7 0xa2e44a87a9021e 0x1f8a148c1a30561 0x33bc63783251c0a) (w 0xebc1458291137e 0x42426980a904d6 0xfdc0018087048e 0x144c28c851102b2)) (q (w 0x1c0402980410a3a 0x1d1c3b7874d0ef2 0x190c3ba87670eee 0x25341048d3e810f) (w 0x4e409f82910e7e 0x36e40bb87010e8e 0x190c19287790eee 0x38143ff889d0d62)))) (q (q (q (w 0x23dc43184d30152 0x12b40438c2d128e 0x146c0ac83f70006 0x14c02085130a32) (w 0x1f0c1b789d6810f 0x43c08680ff139a 0xe5c55e88828213 0x4240bb8d470282)) (q (w 0x2dc43d84d30152 0x1474001824113be 0x2de04380530082 0xc8c0a086b102ed) (w 0x23dc45b84d30152 0x14c04380b7185a 0xc25680410a36 0x14e1d48c648083))) (q (q (w 0x21e30a841b05f1 0x2de2aa83d1096d 0x2d4a084cda31992 0x32bc25b843509d6) (w 0x365a123c5550aa6 0x22c1238cc908d2 0x19ec33c86970212 0x190a123c02701e6)) (q (w 0x11e46b3426b95c2 0x335c6d08d0e8517 0xa5e3dc8665179a 0xc340028a310521) (w 0x7744f882a485b7 0x1ecc152c1130692 0x11c422f878b05b6 0x154c27482970faa))))) (w 0x1de438080030aaa 0x1ed43e887770e8e 0x1ef4321876f180a 0x2978082)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139527814988177495),(2,1491011),(3,93702598165064096694992915),(4,9445872499604613038167),(5,68010194893611054185111712),(6,1013428127148531847),(7,2435096330065307287556),(9,348491185451032967698879480624385304576126),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,1010265461698437987236542169117),(21,465560778405296640293640415946263891214352),(22,1040433780048076967),(23,10920940892388331790341),(26,14093884491596093415511),(27,122113314206249756458860573),(29,3300820664123868609189951619709741537883324489),(31,66800826099900788803485832),(32,9335011852137282674775),(35,7342691439533838475398),(40,3300654586388139597456640420081773209022947364),(41,13909308950172276285465),(42,58491711424076173674999541803715338260),(45,9445872499604612448284),(47,8892168410377017901201),(50,10330568516986596392967),(51,1035941177416278159),(52,279808000370424893023302664236),(54,42207857216469542926054811872546324615),(56,8296438960980168973110842761650201),(58,89464347903039054343880711),(67,500914421684389411280307245412786205376540),(68,77380144848956857573318716),(85,1085497267938042057),(91,871613154393576500821701607433),(92,77078356066364233897836697),(94,4422080338314117699579800034803847),(98,76776124638478873618284631),(99,68009715161149554038136982),(100,6979829820),(101,9335092931777203462169),(102,990910129817165977),(112,5131957245894737787974504175272081),(114,10551960982613777358867),(115,5192853998656006569545431562518673),(123,111225344837124888237309997),(125,8855468572614253740086),(128,55012803184930330922893340),(129,66498779238544706425299091),(132,539065762171427619481254119213453312966665),(147,1261055726500126740),(151,1396163717401862163),(153,64382716314351885230456980),(154,8302025743298712903840),(155,210015244632123),(181,117111210279045),(190,67),(191,122113314206249756928745501),(199,9445746396066468855963),(200,1139534415213011077),(202,8449622213886123122823),(206,42039127541457901098238630908299444253),(207,1139543212245655772),(208,262474118076930293647676858374),(209,1585329197751574557),(210,1819524075560099884),(211,837758051981418645),(212,103911432978473),(214,1441221703773904944),(217,2854842515467903103902172376971099351297564824),(219,65289410679069454651039877),(222,66499000473372251483439244),(226,1000371008844310887168544743453),(227,13909313446075121041416),(230,42540427911503047814804624648606564439),(236,4685981958111478136905),(250,13577312602189103489072),(251,77078356138427322540556385),(252,170982581846071),(254,1139514621721690279),(256,402913100031441543406875819648924418146345),(262,1044961021926908037),(266,810742502202318980),(267,2251609936497483573855380341899308),(268,76473081517811180925821073),(271,2150190453584585897409895756611588),(275,10846928735012546469894),(276,10847144907794660253702),(277,9335047913926496157736),(283,344405803023409191736869466109881592520840),(284,446468079780826202062078250360178993578050),(285,1860043276791914518),(286,8449568166842304110745),(287,1035927981732978822),(291,32156849593004655165698125234221858498274828296198),(292,8449622216635707891860),(295,69218382685811455291883574),(297,15237506058024617959497),(298,4685936918815998140441),(301,103372012833948177145921623),(302,572008833883758614),(309,468430992404308041),(310,70126147101307336494710916),(311,3910984495092619116572),(315,4685981958111276752969),(318,207266465431607),(320,122113314269300154530398237),(321,102266259734690),(323,89471284018418509091504132),(325,62569327548896197049720968),(328,58492522465415955934092620724577951773),(330,13577312604388730732585),(331,5172640910970191614672829914996760),(333,1139543212715417820),(334,626467786025539762379564581017),(338,5172640913089833567550104870822033),(339,911201249501538581634563760176),(343,7583793193),(344,6490650879657268016648745268994077),(347,633902378470239613427142377631),(349,99143871166977702927867974),(353,2854842515467903121233029404041251808250855560),(354,67102172214685994126139542),(356,1139527817472057497),(362,2891880),(365,7140200496266596183359266348261405),(369,61151141169385846331024818736820723729),(376,1085469776657326242),(380,32039965719552235623956508),(381,572014334193360937),(392,279253416688271382),(395,4058752127205888016406),(396,93695846661227923003334678),(397,9445768893166233845788),(406,815244452293714068),(414,1585336894333083677),(418,851279847053607069),(432,1720444882952609823),(436,860288145685758111),(441,105015575683230),(448,80273342496835),(449,72846340934460285912645768),(451,887298196832829572),(452,896305396087570564),(455,178125984538628),(456,1013428677710029001),(460,1044961021121699973),(463,954875284611965060),(464,11437373169105750794247),(466,1540300897388191817),(469,99135754523020228232028167),(471,111234163051846610709127185),(475,57181114916931),(481,12281757763),(482,963883583378350217),(483,1035941177416278150),(484,5192928275965058052566550930882713),(485,1035945575865442438),(492,1031424932129874068),(505,8892362086054467592393),(506,1031441426146336915),(507,548888),(508,15053020595190753755202),(510,923326993851793540),(512,42540427911503047814804610354888294425),(513,932334193106534532),(515,69825498636367),(516,986377388634980484),(517,1860056472676524126),(518,119860593524899),(521,314468810091802611547632033836),(526,106397573658627413568462856),(529,9445872508401713119441),(531,5132046386646723875508227581321378),(534,572008835561480223),(535,138553096519884),(540,5192925808547201572817175092379664),(543,15237582624165011775561),(545,1031445275377049801),(548,520004628351171194959337510312535619289148),(549,111225344864159680141066285),(580,1013429776952729733),(586,38387564205356124442271766),(604,103367843486942513972305945),(625,8191327264457945718919),(631,15504015414),(640,1139534415615656142),(641,76472970819332339555082388),(646,5172640919437395312998133433540770),(659,846777347407683748),(674,3375208),(684,1697926886091186270),(686,131956832010345),(693,9372085527155850346583),(703,1139528917520195737),(706,4685968447862754230310),(709,31435650392701960651415560),(720,89464679944432381115809817),(732,140198202359836),(733,348491185451032967698879368027244908175385),(735,9408924975959052370079),(738,70126147105815334436937873),(739,9335137994716411764893),(741,200118431744044),(746,9445872508950931742893),(749,9371959419221405409406),(750,1135037413527748780),(756,572019282062794793),(758,13503521126143398363182),(759,13503584177088541343790),(760,282128004514482699703383307880925462890598733931814934),(768,1031441426146336916),(769,1144046262788341934),(770,16912932990),(771,4503148070054836992469201363058833),(772,1144045712428351662),(774,14093884491596496093265),(775,2096663432381115034331315069574377886685923150332495634457),(782,1463706163987136516),(784,9445872497402100031643),(789,131956898398262),(805,65289410679057909309161607),(810,77380144799411771899814089),(826,1751936540138848260),(827,2941032),(828,1769950938648330244),(829,1787965337157812228),(830,4685864838128055009300),(831,1751958533056086060),(832,1823994134176776196),(834,1842008532686258180),(835,129757943210053),(836,572010484828921878),(837,732933046185504256289761730596),(838,1031445275242733716),(839,1769972931565568044),(840,3547447),(844,16912465974),(845,3350793),(850,3547409),(851,3252501),(852,108313439338637),(853,1031423831812808851),(854,4899495977),(855,9408979012007419617437),(856,139648245604478),(858,3449113),(859,31433842382078812268691473),(860,3514649),(861,3547417),(864,3547423),(867,3186983),(869,3252519),(871,3350823),(872,3449129),(873,175930383753245),(874,3547433),(877,1783483730447679532),(878,55616491349509745386070151),(879,1819512527466643500),(880,1842030525603495980),(881,14942340130748496445506),(884,77380661380308926490812592),(887,71939646596761015184359593),(888,139652406165558),(891,828762947890700311),(896,3547457),(897,9335137994716412084412),(900,3252549),(901,3318085),(903,262474119257666047147497807878),(904,626470203840253964546456395924),(906,13577312604388730732561),(907,1013430877136019610),(908,70126220906302428560302276),(909,3514697),(910,3318111),(911,277332120402588641210264829996),(912,14610298737421724516418),(913,80273342496875),(914,756685010740740136),(915,125354124558468),(916,900800198816596040),(918,118761550749717),(919,175924880678941),(920,572019281391706153),(922,1148557009375502556),(923,116558031536260),(924,262471399174585426130516852764),(925,12950091770787864870978),(926,138548264091780),(927,1143994578694602878),(930,4169459613798484394001),(931,3514721),(932,1080944183911415920),(934,3383655),(935,3449191),(936,9335137994716411928752),(937,3837386676580274069545),(938,4021795574921199894572),(941,8892402629997260054577),(942,963850593599782998),(945,314470926191642825358326612016),(947,3481969),(948,9334881263145278742681),(949,24763678768),(950,819735405523927094),(952,3449209),(953,8855337958878606925848),(957,1035908187637710950),(958,684627416702812184),(959,1148557009039925468),(960,1008886589873487968),(968,1261030437598470149),(969,657604719426961424),(974,77380587593325485431103688),(981,12281954406),(987,1260136399559269751729759626670037723579990020),(992,99516071190662),(993,98965845491844),(1001,12080627766),(1006,572010484828921881),(1007,5172640919436952374943939971743772),(1012,4401810305995681375456423547379846),(1020,77078355872688551347273756),(1030,711649014467035166),(1038,109959619084342),(1044,8892362091552025682056),(1046,77380144799410672119701663),(1048,175930383761439),(1051,55315034729915877442175000),(1052,1135017066924613713),(1054,1585336894333091927),(1056,77380144799410671918325920),(1060,995412079304810661),(1062,77380144799411771630887057),(1064,1139534415213011092),(1065,12101681162682389569604),(1068,9445872508951536083157),(1070,31435871731112846156963865),(1072,40047699464041621140919992578110488745),(1077,170430141227039),(1091,65289410566464070132859025),(1099,9298064320797154025604),(1103,1148557009039925461),(1104,210560637919254),(1112,139099160518697),(1117,1031425481885687956),(1119,1860180168674123855),(1121,9445872508401713119436),(1123,72846082639502610793832584),(1125,1035937877538299975),(1127,1080990366486749295),(1129,1139511323186667673),(1130,1139534415078695060),(1131,125357748265065),(1133,77380144799411771899838671),(1135,65289853477490068022427795),(1144,140202765713462),(1161,262474118076966323544475885574),(1168,140203839586358),(1174,10920940888539839766533),(1179,1135008823070081048),(1184,59847953106111429574983815),(1188,120958359683184),(1192,175925887426591),(1193,1540287703718486089),(1194,1080990366620786742),(1195,2892057),(1196,1720444882952577055),(1197,959367887847719065),(1198,3383639),(1199,3383607),(1200,154485544902678),(1201,7969880750134456926341),(1202,1261055728110739476),(1203,1720444884228038718),(1204,17114497078),(1205,77078356133923176916386005),(1206,77380661434350473623502902),(1207,423386195406520339),(1209,564565947324812474808181899412),(1211,3383679),(1212,56826191963905616159858828),(1213,954847243776589854),(1214,846777347407683732),(1215,69824827285535),(1216,1013428127551529110),(1217,972894630990749829),(1218,16175177908),(1219,15906275440),(1220,15906537584),(1221,68010047175512486482985096),(1222,65289853509024612403519621),(1224,3137913),(1225,990910679572979865),(1226,1153060609002873052),(1227,100616589090889),(1228,977373488384573480),(1229,12617973923),(1230,572017632325910620),(1231,119988581118654520838250505),(1232,119307280056392),(1233,14429880446),(1234,13577312605488175251504),(1235,1139543212245459140),(1236,1139543212447015108),(1237,126459139391593),(1238,13577312605488242302993),(1240,2545947935142031040518),(1241,8191327264457543114887),(1242,210015244501047),(1244,1148557008301686972),(1245,2629943),(1246,57429843203460139597349006),(1248,67101249760377172994998414),(1249,14942159953224739758086),(1250,7464798320402966199087066556006448),(1251,92369245610024),(1253,119860996194508),(1255,77075699505508196780597405),(1256,131951664210032),(1257,262470492037476332793191841836),(1258,959370087072440467),(1260,1153060607593193629),(1261,10537345173),(1262,626462345268965583407411265633),(1265,105015844151461),(1266,120960574455877),(1267,1153060607123431581),(1269,1139527816062607517),(1270,7010591510958125162646),(1271,69824827228191),(1272,1031427680908943508),(1273,8560118005452340666440),(1274,2629736),(1275,13577312605488242360361),(1276,77380587593335931865440464),(1278,77380587521269540660576461),(1279,140754468438109),(1280,1148557008301629628),(1281,77380661308242536426627225),(1282,8523301086745796616327),(1283,1153060607928737949),(1284,108202919607636518030991401),(1285,689133764974657566),(1287,69823015346214),(1288,981897982156251301),(1289,51510160965159272984061864052852621352),(1290,27649359932),(1291,345764107516461582118808967110381446242440),(1292,5152286701149998147341654684778638),(1293,1044961021927170212),(1294,38387195238940657974698025),(1295,3449175),(1297,2804215883863232135172),(1298,9297848146915528572982),(1299,207264250781766),(1300,1031443076219478164),(1301,257522661590305910379017478152),(1302,572008833883758630),(1303,3800421132487614603289),(1304,1585320401255981085),(1305,1139514621721690274),(1306,1540300898059345990),(1307,1139531116677685405),(1308,175930383720496),(1309,1139538264443166884),(1310,101167217672253),(1311,1144046262788145329),(1312,628940642055360348704992313486),(1313,3514711),(1314,846777897163399315),(1315,126457260343401),(1316,1585329197751697481),(1317,188572754493532),(1319,131956696555561),(1321,118761551667348),(1322,21761550277852453192908804),(1324,1139528917520589001),(1325,99135754459968184181399577),(1326,999920078253449373),(1327,1148538865956675741),(1328,101167217877140),(1329,756683907134595081),(1330,1139538264442904745),(1331,1261038134985170951),(1332,270242367599198228),(1333,210023767433310),(1334,819741999438700567),(1335,1067457027616506011),(1337,1261048029516038149),(1338,8302003224201131188381),(1339,1044961021926867077),(1340,1396172513025007638),(1341,15237582615368918556697),(1342,1085497268072390852),(1344,959354142341644435),(1345,1080949675764555804),(1346,508960090381336593),(1349,170427993604127),(1350,210015244443679),(1351,175925887311889),(1352,115461787403787006149845016),(1353,9445881514501254660255),(1354,202326246514729),(1355,89464347903039054343880729),(1356,1139534415280120004),(1357,1153060604975915181),(1358,1540278906014343187),(1359,1720444884228038750),(1360,1724939137402593350),(1361,12618036865012607426579),(1362,9335061429123894853728),(1363,31435871762645741338132488),(1365,1139531116745236676),(1366,13208945174268497936422),(1367,76473118411300978417803400),(1368,57180913590294),(1369,626466878998967003451604852893),(1370,98963563528264),(1371,126457259827241),(1372,1153060609002873020),(1373,1080990368634232943),(1374,972894630655205529),(1375,8302021240249378193558),(1377,131956697530473),(1378,572004985123053588),(1379,596749970605233053198351302801),(1380,1135011021691650204),(1381,1031424932129742981),(1382,111225861386506744800010288),(1384,1396149423549374502),(1385,69824827088921),(1386,8855121781692070961176),(1387,71939277553794800009076881),(1388,13208337187765825708079),(1389,72846304040972138493051015),(1390,1139534415280119956),(1391,972894627433619589),(1393,1139534415078531225),(1394,77380587593307341140115618),(1395,131954818482281),(1396,968391031027835033),(1397,1031442526463664276),(1398,21476384816),(1399,7047444454062500708488),(1400,65894390187793823386845316),(1401,99136086640987943144554504),(1402,14647012062339038109700),(1403,1720444883154198590),(1404,123314603042287727034376258),(1405,123625283020393905364606980),(1406,175929444237353),(1407,1657386792460812336),(1408,1049450876786745509),(1409,108203546837467972772749385),(1410,572010485298987070),(1411,1396149973036507155),(1412,3088681),(1413,125358956986572),(1414,1134994527540666500),(1415,103366240927781),(1417,77380661380295180246335647),(1418,13208337187766832390185),(1419,42540184510209612712206304548660781252),(1420,65289669037080275546341511),(1421,1139529467276206237),(1422,140754468577468),(1423,1139529467276402889),(1424,1540282755445891091),(1426,6979813424),(1427,1144034165945630846),(1429,6383334645262242160775),(1430,1657386792460812368),(1431,1261048030589820950),(1435,564567156693426008650593599645),(1436,990910129817329812),(1437,7969961827575153287318),(1438,1720444882952527919),(1441,1026920226614485017),(1442,1040457421158785193),(1444,9371914347487110922366),(1445,3088665),(1446,1135029716073299998),(1447,1261030437329993745),(1448,8032705751221024315005589015511069),(1451,210015244501051),(1452,2302056),(1454,99135754491495030974652441),(1456,175930383654953),(1457,108312969494662),(1458,99135754568056224505602065),(1459,15302582326),(1460,8412674663847988084868),(1461,207262103035926),(1463,9298118379386046660742),(1464,1540287703248609302),(1465,3088713),(1466,990909029164687517),(1468,972895727079120967),(1469,972895730300346391),(1470,1720444883154100286),(1471,76170591758970140203647124),(1472,9335115471767049879709),(1473,1148557009375109293),(1474,66800715437450194964250757),(1477,4503239674595318867594980774559892),(1478,10330568524684251570193),(1479,1819512527466668073),(1480,1139527815861141661),(1481,981902380337037398),(1482,69825297104944),(1483,63473212927221098099327446318045315116),(1484,279256163923705876),(1485,227057674731575),(1486,89464348038150891455676424),(1487,176475777458198),(1488,999917878961037335),(1489,8412688192242478907524),(1490,8412688192242479177875),(1491,1144052854421200991),(1493,123153758814262),(1494,7859209291242790887558),(1495,170432825581590),(1496,207262103035942),(1497,122408425186410819356295234),(1498,119688342092277903713206338),(1500,959366236432547868),(1503,70125667467947571359654023),(1504,72846340893919642727358599),(1505,1139543212245655765),(1506,972894630655205523),(1507,119860593524916),(1508,207266465112102),(1509,7010591510957722427527),(1510,1153060609002741965),(1511,72845455265533977341075596),(1512,7895918079571503816727),(1513,106397573658627413702680644),(1514,1026922432013189160),(1515,1261048029516054535),(1516,170427993546777),(1517,1067478469435760772),(1518,6491064389714467633450172006211604),(1519,9445881516149314142367),(1520,1612345848116158543),(1521,4685968444013859700798),(1523,175925887344657),(1524,3088737),(1525,1585320401457192977),(1526,9445872493554681790621),(1527,99135754491495030840434713),(1528,77379554463060768935108761),(1529,626466576952114653469305274521),(1530,1044961018638082117),(1532,1396163716931960851),(1534,62128917299273),(1535,7342659926432953843847),(1536,1860043277261791305),(1537,65288783381672462371586183),(1538,227054990057503),(1541,1049447026616762533),(1542,7969822190145161560199),(1543,85770363125788),(1544,1085495068914524333),(1545,139099496538217),(1546,15503884414),(1548,9445818463007428714545),(1549,1031448024491663561),(1550,1013430876867567764),(1551,227054990180374),(1552,9445872506202488479932),(1554,65289927187903518518485139),(1555,1540278906014588953),(1557,5192928284428313620681193197838423),(1558,1144031963700273247),(1559,120960776315013),(1560,72846488539946319787458735),(1561,175925551824927),(1562,1139540462392541341),(1563,131956697792617),(1565,175926021529617),(1566,9445881516150320652447),(1567,5192928280498603478425379494158486),(1569,1013430876733087897),(1570,1139543212447015076),(1571,8412539543764673282180),(1573,25233858633),(1574,124826276852661674933026871),(1575,210015244632119),(1576,1540300897387995167),(1577,348491185451032967698879368027244908175384),(1578,959366236768223379),(1579,1720444884228038711),(1581,468422194700410905),(1582,1139534415481462938),(1583,131956831232073),(1584,76473450434700800018342033),(1585,1860034479021023257),(1586,1697904892972556313),(1587,12101532538946816909380),(1588,1085493417432490153),(1589,8302007727800557535380),(1590,1080994217999245484),(1591,64382716314351885700243604),(1594,227057674674207),(1595,8191327264457945768071),(1596,391847256133074969),(1597,238052790689814),(1598,9445746396616224137297),(1600,6789217065776767615112),(1601,1261048029516054545),(1602,1062977070777934025),(1604,968391031363379333),(1606,42041723999401497994653455265624694932),(1607,1031441426146468004),(1608,1031441426146566313),(1609,1139534415213011140),(1610,1612420065218322470),(1611,65289853472986468395065491),(1612,959377233696465029),(1613,999917878961578119),(1614,1720444884026613847),(1616,57176282546196),(1619,9335065929424987136153),(1620,72846082459332233862955144),(1621,9445872508401176117421),(1622,15089828501747556081668),(1623,193520556818509),(1624,9335083949321189236937),(1625,274853518764904977228000968708),(1626,178283314408939000453610389508),(1627,111225344864159682557190192),(1629,77379554490089513927573649),(1630,262470492037476332790507159556),(1631,1139538264442970285),(1632,101717040627753),(1633,57178295943190),(1634,14906410421716219519017),(1635,67103352950438944727810182),(1636,119687567288493311217205314),(1637,13503521126143398363185),(1638,32989040074774),(1640,990909029500002437),(1641,959367338091946117),(1642,990909029164687493),(1643,631425893485965129097560735903),(1645,959370087072440473),(1646,1148522919883980959),(1647,10920936392637465042952),(1648,468426044131958809),(1649,99135754595085519656919108),(1650,1860034478551121945),(1652,9335137994714465509540),(1654,1540282755446136851),(1657,7933059319581075726472),(1658,1153061707239112815),(1661,12684427326),(1663,8892235968219517862033),(1664,127007015370806),(1665,596747854320938922644857962632),(1666,6420241645857945133211),(1668,140199007273000),(1669,13577744987886713684072),(1670,1031427681043259561),(1672,8560104494653659881605),(1674,59848285192545700758487175),(1675,9335047913926496059420),(1676,1697926885419704361),(1677,815244451555385360),(1678,1860056472676524094),(1680,1540287703248461831),(1681,89464347903039054343864345),(1682,188022327484495),(1683,8264965591174996852832),(1684,1720444884227702831),(1685,626455392838612595821153370271),(1686,3448936),(1687,6789226074075533926550),(1688,5131920104067335264631718816268438),(1689,1044961020786155689),(1691,13577375657532561621039),(1692,60452526669359389095264328),(1693,68010047175512486482985108),(1694,68010047175525681025196180),(1695,72845197051657589062140040),(1696,72846340749790159054110855),(1697,1139543212245196964),(1698,76473007604734096521314457),(1700,1135000025098764425),(1701,8412404431376664789022),(1702,55617266207344130883035289),(1703,562209112598835056074680792398602325835805),(1705,1139543212245295273),(1707,72541784865505680842326128),(1708,10330505457795518857223),(1709,933476915841682148304714448951),(1711,1585329197751697425),(1712,77380144799410672119685280),(1713,8560226109437797523465),(1714,175929444253713),(1716,12102005421855090458692),(1717,8117288054694178029629),(1718,1153060608197492941),(1719,1139536611148849264),(1720,72845197011121893276901521),(1722,981897982156275784),(1724,1144046258022760553),(1725,1080990365681262694),(1726,131956832239721),(1727,72846562344937562890952873),(1729,8892312543159427604660),(1730,1139540462795194525),(1731,124830151204862002941583415),(1732,1085497268072390820),(1734,77379554481080115649912991),(1736,61146779990771098501029324118542352425),(1737,1261055727171215367),(1738,14906410421715883859997),(1741,911162256478245234053829091376),(1742,15680241428791619616809),(1743,13577375657532561612848),(1744,633902378470253115977070035103),(1745,1585320400316342301),(1746,5192923325111779756708510089969823),(1747,77380144830928721678827695),(1748,1261048029516038161),(1750,89464680079540369936924708),(1752,9445881516149314019487),(1753,93702081588658444217532423),(1755,1842034377115516977),(1756,9334881263145949872276),(1757,1035951070872674400),(1758,131952670482535),(1759,1080987067146379360),(1760,125357748715625),(1763,8523301094991194112132),(1764,76773541770015293968515198),(1765,9445872497403442348194),(1766,126459139653737),(1767,15503483006),(1768,131956831846505),(1771,1002834798742294250698641571865),(1772,140754468700221),(1773,1441292635227258928),(1775,69822882498108619129757831),(1776,77380144830941916288123055),(1778,57176282529800),(1779,40134926082068),(1783,1157564208629399648),(1784,4219253766397522424581977686638737),(1785,66498779238544706290983045),(1786,68009715161141307633746065),(1787,1040457422299799716),(1788,76472712510885858941009944),(1789,860289795288826018),(1791,871586563781514671605471174684),(1792,14906410433264648798268),(1793,1819512527667970077),(1795,127003793997848),(1796,1139532216055480500),(1798,7859123709654858776708),(1799,127004867739688),(1800,1031444175731146949),(1801,127008626180150),(1802,188022797295683),(1803,1139543211977121972),(1804,226513421869150),(1805,9335052420825128099997),(1806,12618144956902162227225),(1807,14905541226988338290729),(1808,127005807853622),(1809,15503179830),(1810,812155164550267830263058317320),(1811,127004063023132),(1813,62128917282889),(1814,17114234934),(1816,7674732831760427630725),(1817,4021795574921199894565),(1818,626464157218677831915835392145),(1819,1139537711398584407),(1820,1013430876732858516),(1822,945853896612126413999049539671),(1823,8892339564757392293904),(1825,140197933531160),(1826,76472860084824699486781464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3466b8da11bf1 0xa92199c7b90cca 0xb6c3c587b30a12 0x146419987d5075e) (w 0x1ed43de82970a22 0x1de438080030fa2 0x1ddc3a3876f180a 0x10432187750ece)) (q (w 0x6640678b24852f 0x154c05b800f196a 0xc340028ced0aaa 0x1ddc3a3876f12ba) (w 0x24aa05bc0270c86 0x904123893f03ee 0x1d1c3b7895d0006 0x1de435d81610eee))) (q (q (w 0x19944f340cf8c86 0x666403881f0fb6 0xb6e4158bed0fc5 0xb6c4f38d170fbd) (w 0xb6e3328c3d17be 0x1fec1a489f1125d 0xd440cc82db1132 0x14067800f160e)) (q (w 0x144401380f1180a 0x1dbc34883a1016e 0x1de435d815d02c2 0xc3414b812d0c86) (w 0x2cb2067c0030482 0x3cc1238cb508d6 0x1ddc3a3876f12ba 0x66601387750ece)))) (q (q (q (w 0x1a3c57c82dd1389 0xf3404586970d36 0x1f6c1a48b1b09b6 0x153425688071036) (w 0x3845e342db8482 0x142470d81dd0be2 0x20ac3f188cb0f2e 0x1dbc4ae84b51c6e)) (q (w 0xcce2c085b881c3 0x1ddc3a380870aad 0x1eda043c7750ece 0x1fdc199808708d6) (w 0x160416e89a48667 0x1ea4003868f15f2 0x1a5434d81dd0d8e 0x27c404587110d2e))) (q (q (w 0xd2458d84db079a 0xd4c16d80e10666 0x2fe458384b5056a 0x182c1d78199001e) (w 0x144428c8513019e 0x3c41d08027016e 0xa5c096815d02c2 0xc120854d095a)) (q (w 0x1de435d8691000a 0x1d1c3b78c0512ba 0x190c3ba87670eee 0x2a44003c041061a) (w 0x104321876f12ee 0xd244f889328117 0xe8412387ff113a 0x38740b080f1128e))))) (q (q (q (q (w 0x1d1c045812d02ba 0x1ddc34886bb12ba 0x1c32187790ede 0xc120830d000a) (w 0x16d41ca83e8800f 0x2de2da8aae8117 0x33e00380411c85 0x1f12070c1050ef9)) (q (w 0xe2c1ca806f154e 0x82c2d98ce9155e 0xc3de831f0f9a 0x1043ea80070f7e) (w 0x91e31e87ce8333 0x10400387bf0332 0x29c05b87cc8333 0x17843e287450f16))) (q (q (w 0x664123831f04ee 0xc3de80cf0fb2 0x2de00380410f7e 0x382067c0410f79) (w 0xc7c66988371796 0x1f643da836f019e 0xc05b851b0a3a 0x2de00380410f7e)) (q (w 0x27aa067c49f1c69 0x1c71640e1863e 0x1b8c59e82808333 0x1de43808a311a9e) (w 0x1dbc4ae8e1512ee 0x190c3bb8747195e 0x35fc5594247880e 0x22644158891130e)))) (q (q (q (w 0x1f8c39c8c9d0bbe 0x116444c85b7048e 0x220c2a984e90aaa 0x2b4c4038977080e) (w 0x1d1c6578c011112 0x1dbc4ae8e150eee 0x29ac44e85590c86 0x25dc00380030332)) (q (w 0x224c05b86430ede 0x1f4a0ccc0411c6e 0x6660cc851b000e 0x2f340fb86651855) (w 0x248400181990cca 0x1ddc3a3855309d2 0x1622140c0070c86 0xb5c04582270746))) (q (q (w 0x67436788ab0c26 0x1dbc3a68241004a 0x155422f84590aa6 0x1d9c1d78799014e) (w 0x190c3bb87470eea 0x1f92012cbfd1146 0x29b43cc8025054a 0xa043ba8767075e)) (q (w 0x12cc095855309d2 0x1ddc3a3876f12ba 0xc0cc80070c86 0x22ba012c639016e) (w 0x9600380250c72 0x44c1a489f11155 0x22dc60082470fca 0x1dbc4bb8a6b000e)))))) (q (q (q (q (q (w 0xc0cc80250c86 0x27b40fe831c8117 0xc7c19b80c906a2 0x8cc6868726833b) (w 0x19c4311862504ce 0x58c328865300de 0x6744be80f1020a 0x1aec2a6831f19a6)) (q (w 0x22a0fec6430ef2 0x46c0fe88b7153e 0x1d1c2a98ab109d2 0x190c3b7877712ee) (w 0x2dc0038003004a 0x7dc45540258332 0x38aa045c0070006 0x1c6c23583a90472))) (q (q (w 0x228a0fbc6430eee 0x22ac10581f7191e 0x94457808b1166 0x18e400180070332) (w 0x7de0a48dc88117 0x100c11cc3691795 0xc0c59381050406 0x67427a850512fa)) (q (w 0xc7c66981f703fa 0x22c6168863116e 0xc25680250a36 0xedc0cc80b7000e) (w 0x1c31a88ac804b 0x183c123408b804a 0x1de435d84071462 0x32bc2aa876f12ba)))) (q (q (q (w 0x7de32187770e8e 0x17b41e68dd70ebd 0x2bdc64e89dd0572 0x7dc3f287390226) (w 0x22bc0cc8041095a 0x25dc4ae8407004a 0x32bc2a985550ede 0x22dc32187770e8e)) (q (w 0x10605b80070116 0x18343f28d371c05 0x11243388dd713ce 0x32bc020860b08d6) (w 0x25dc3a387670aaa 0x1ddc3ba870112ba 0x101c32187790ede 0x2dc2a6808b116e))) (q (q (w 0x1c45780250332 0x9471088ac8083 0x1e00380410a36 0x18f43fa81f71279) (w 0x1dbc4bb863914d6 0x67432840418c86 0x18e43388ab10236 0x154c27480410c16)) (q (w 0x153432187770e8e 0x1c0708025016e 0x1eaa020c0030332 0x9400380410a36) (w 0x1c1e18004800f 0x164444c4007804a 0x10671b87ce804b 0xfd41ca8dc707d5))))) (q (q (q (q (w 0x22e10684d30152 0xcdc2ab8c1906fd 0x173439a8ab909d2 0x1d1c3bc87010cca) (w 0x360c11e40b78eee 0x22444a4888909ea 0x165c2c886570006 0x1ef43328bcd000e)) (q (w 0x224a012c007004a 0x167445141998c6a 0x7ec045419d9166 0x167444441f79bee) (w 0x20ac44888990116 0x940cc408b9126 0x313470c823c804b 0x224444e88890a36))) (q (q (w 0x165c2c880031106 0x66601287bd000e 0x155450f83cf1469 0x361c4da87410f06) (w 0x2274449851b156a 0x1c2c7860b1106 0x1040458199004a 0x1c2c780030332)) (q (w 0x261c6428888804b 0x165c305858f1122 0x224c2c88899000e 0x1c01281590196) (w 0x369c0e5854a804b 0x5dc16184f505d6 0x2a46158db902f6 0x3734087832509a6)))) (q (q (q (w 0x163c25687cd1096 0x153400180070afa 0x352a020c665179a 0x24cc104851b085a) (w 0x1040bb8d3f1a82 0xc9426980a91b72 0x212c4558dcd021e 0x163c0018d530f9a)) (q (w 0x31e2020c0070afa 0x1ba440b82d106b2 0x30ac27a8b0b1b42 0x1c2c7884b1b9a) (w 0x354c4558665179a 0x22e020857d0006 0x66609686891265 0x33a41ca825511ed))) (q (q (w 0x165c00181990416 0x940458041000e 0x82c1ca8ce88083 0x165c02088ab1146) (w 0x10601280070006 0x22e08789f31919 0x22a0cccc050edd 0x24a2045c325079a)) (q (w 0x72e0018d530c6a 0x346a0fecd531251 0x86c2aa826708da 0x361c51683250e82) (w 0x2e5416887cd11d6 0x163c499851b06b6 0x91c04587cc848f 0x354c003858f0006))))))) (q (q (q (q (q (q (w 0x9400181cb03fa 0x354c455408b8082 0x94001808b0397 0x7f60fe80028117) (w 0x18d43ee8d531265 0x22c0e5800303fa 0x10601280030082 0x7c41de81390711)) (q (w 0x99c16082e90b1a 0x36e40bb82311a22 0x134c0548c6f13d6 0x24ca045c10f064a) (w 0x22c3e687dd0c6a 0x15346be8c371096 0x22e003858f0006 0x72e3e785910fa9))) (q (q (w 0x82c0038c8f0ab9 0x2aba0fec0030116 0x1f5419286ab1aae 0x1aac69c8aae848f) (w 0x91c2ce87c5064a 0x18d44a642818b1e 0x167431a88f6852f 0x37dc14087dd052e)) (q (w 0x22c10581fd041a 0x22e003858f0006 0x2d142ce83951145 0x22c4aa88b31156) (w 0x1c00180250082 0xf2c164801c804b 0x8f455583eb088a 0x1061ca84d30152)))) (q (q (q (w 0x163c6be855d0396 0x372c1758de08117 0x2a411b88908397 0x942c780030646) (w 0x7f6003884b1b9a 0x27b411bcbcb188d 0xc7c2ea8dcb06d2 0x27b40e782c4847b)) (q (w 0x4140a480ef1b72 0x32041b44297863e 0xa5c3938bcb012e 0x334c18f8cff03e6) (w 0x2da46dc41f381c2 0x334c18f822d0466 0x2b4c40b81f3052f 0x1f3444886391266))) (q (q (w 0x15346e6884b03fa 0x7ce01280070006 0x7f649e859711ed 0xa9644985971111) (w 0x1c2c78c85000e 0x98215cc1f30b9a 0xd0451982f1045a 0xae418f820b1a1a)) (q (w 0x163c00181f31ade 0x18f43058025000e 0x7ec64741f3804a 0xe546998dd08573) (w 0x163c0018d7d0aba 0x9431e81f3000e 0x7dc1058e368007 0xbec6f740079bee))))) (q (q (q (q (w 0xd6c06440259152 0x7de001891a83e7 0x314a161c82d1b49 0x1f3c110866b141e) (w 0x7cc2dd42c98f76 0x22ac33589ab0592 0x13f45718651066e 0xb260fb866b1122)) (q (w 0x244398dbb0049 0x296a012c003123a 0x13f414d42db8752 0x9616485cd004a) (w 0x18b2164c003111d 0xb1c1c58c0b1ad2 0x28cc18e84a9057a 0xc142e683690c92))) (q (q (w 0x256c71e803b14c2 0x37bc4238321021e 0x1dbc4bb87790daa 0x2432187770e36) (w 0x3c46f3403b8006 0x4ac3c88cbc85d7 0xe944a98b710a46 0xe2c17584ab1bfe)) (q (w 0x2a8c5ae83db0822 0xec3e584db010a 0x31d438d8747102a 0x1dbc3bb86bb12ba) (w 0x23a432183a90ef2 0x21cc48f88c5095a 0xc0048def0cca 0x270c70f403b8592)))) (q (q (q (w 0x1c040b180c906fe 0xbae32187790d76 0x246c055c5cd0155 0x4840ae43238006) (w 0xd545c789c30d02 0x1aec38080c906fe 0x380a199c6430ef2 0xc8c01d43438d02)) (q (w 0x94001891d1b76 0x1f3201dce17004b 0xc8e012803b15c6 0x5841c7812b0c39) (w 0x2d7420887f30f22 0xea40428aa305b6 0x25743bc86bb0d5a 0x190c3bb871b0ede))) (q (q (w 0x21d4191892911d6 0x9401d866b13ce 0x9427e819f148e 0xe542d88b168077) (w 0x133c58f43238b9a 0xb0c569881686cf 0x2b8c1b387cd0802 0x133c24683231122)) (q (w 0x9427e866b0076 0xea458a4025895a 0x1dbc3a680031756 0x23a433886570c86) (w 0xc48e800910e6 0x94a01dc02515ce 0x190c3b782538bc2 0xc8e0f285668587)))))) (q (q (q (q (q (w 0xb841b5caed1371 0xdbc153889c86df 0x1c0427e889905c2 0x190c3ba87670ef2) (w 0x3422153cae710ca 0x2c0c440438598ca 0x1d3443e8385071b 0xea1c2c3a90ede)) (q (w 0x1eea153c025054e 0x1f521d2c4fd1886 0x1f621d8c4fd1886 0x1c0427e8ae306d6) (w 0xdfa1b5c2e10ef2 0x10541d9c7550526 0x10fc6cf89f7193a 0xb841b583b78bc2))) (q (q (w 0x1c041fb83a50762 0x1d9c3b789770ef2 0x1c321d2c6430eea 0x5841c783b1995a) (w 0x327471943c38f22 0x11742f08d9f04a2 0xf0c3fd8c0f05c2 0x21416d8b5d0822)) (q (w 0xe941c286ad10ba 0x1b544bb871b0ece 0x1dbc3bb87750d76 0x279c1d486430ef2) (w 0x17246cf88f6870b 0xdfc19b8c211372 0x1de43ba87010ece 0x21b447982e10c86)))) (q (q (q (w 0x9457382a7070a 0x24ca153c03b09fa 0xe1601d82a70cce 0x2fcc1478d230f99) (w 0x327445584150eaa 0x178421f8d9f13ee 0x24bc17083851a32 0x25dc3b388750d5a)) (q (w 0x1de43b787750daa 0xec0128ae70c86 0x21f2147c8eb1122 0x1a1a1c2c74d071a) (w 0xe3614a83d70b92 0x119411180331445 0xb6c5ae85a104a2 0xce1d48aa3010a))) (q (q (w 0x1ec428881ed0ac5 0xe3422c846f12a6 0xb8401987d909a2 0x1b541d484fd129a) (w 0x1c6c3b7895d0ef2 0x190c3ba87670eee 0xc8469e40338d5a 0x1f542688899021e)) (q (w 0x1fea1c6c8b3103e 0x104444c83c316ea 0x21416d8b5d0716 0x1aec1d484fd071a) (w 0x1ab43bb871b0ef2 0xe140198d1918ea 0x2b9c32186670ede 0xe3417083b6871b))))) (q (q (q (q (w 0x1d9c1c286ad0066 0x1dbc3ba870112ee 0x199c57386430ef2 0x105469283b28067) (w 0x1d9c64e8d9f13ee 0x1dd4380895d12ee 0xb8432187790ede 0x23cc47b83858bc2)) (q (w 0xa3c019886d1172 0x16f457382a70cce 0x24a4019c03b004a 0xa9e27e836e851f) (w 0x1f3c62180331125 0xe3601d803309fa 0xe9614a8bf517dd 0xeac1d9c9c31c05))) (q (q (w 0xf0c6f3837f16c2 0x11944498b910fea 0x21412881ff074a 0xa3c153893d071a) (w 0x1aec36a871b0ece 0x1de43bb87750e02 0x24e447682e10c86 0xcc43b88cd126a)) (q (w 0x9457385bd0076 0x13f460d88748067 0xee019800310e6 0x7dc1ca8abd111d) (w 0xc01987cb09a6 0x80610088f0851f 0xcec32985c90c2e 0x247c1bf83370672)))) (q (q (q (w 0x1d9c3bc86d50e02 0xa9e17086430eea 0xa9c3f881130d19 0x248c0048671111e) (w 0x1d5a153cdbd0006 0x185c20a85cb00e2 0xcec3ba876713ee 0x1de438082e106fe)) (q (w 0xdfc19c833b0402 0x1fc421982e10ce2 0x7dc1538509154a 0x190c3bc87010daa) (w 0x247c0048923051e 0xcc1e68003118a 0x1c601d80251b7a 0x1f34100cc431121))) (q (q (w 0xa9e038828f89fa 0x1d9c2ac8c7d0c35 0xf921c6c5e10eea 0x10e21d2c3ef00c2) (w 0xb841b7838d169e 0x2b740788127125e 0x133c27e83cd0006 0x190c3bc86bb0e02)) (q (w 0xe36012892e86df 0xe3446483851265 0xcc153836f0cce 0x1c401d80251b7a) (w 0xee35887d8804b 0x92153c4fd1835 0xcc03884fd1836 0x13f460d8929004b)))))))) (q (q (q (q (q (q (q (w 0xc0198025123a 0x19ac0e68012804b 0x2e6a019c8910027 0x13f410040718a52) (w 0xa3e14781f68403 0xd6c63283190cb9 0x25dc3bc8691025a 0x4146dc43198ede)) (q (w 0x2f2c693878113da 0xdbe423831f19a6 0xdbc1c2c36d1a55 0x18e4431436f908e) (w 0x212c019438d905e 0x1ca2019c02503ee 0x372c5e589ed0292 0x20ec407831f19a6))) (q (q (w 0x20ec40783691146 0x36346d241499146 0x13f42678367091a 0x334c11e43678cd6) (w 0x205c45588911096 0x19ac0198ad30632 0x9432181f709fa 0x4c0d94033851e)) (q (w 0x205c5698933039a 0x133c32a884106ce 0x373442584fd0cd6 0x9400180331236) (w 0xda019c28f02b2 0x34840d9c15d1386 0xaac45581cd825a 0x279c6e586390fe6)))) (q (q (q (w 0x24cc27e86671122 0x2324425892b125e 0x1aec38080031236 0x190c3b7895d0ef2) (w 0x8f614780331afa 0x41410182390e91 0x32419b897d0a4e 0x226440f831f19a6)) (q (w 0xc721b3c85b1166 0x334c14b8385046e 0x205c455889117aa 0x8f456983191096) (w 0xa3c0198d7d0c86 0x102019c0250482 0x384454c42378b6a 0x199c26883c90172))) (q (q (w 0x227c2ec84fd1372 0x307c18785888173 0x1043e5423d8e9a 0x22c2cb8bc311d2) (w 0x43c19640418b1e 0x1f2c447820b0117 0xa5e00180250066 0xcb6268803b15b9)) (q (w 0x274412d83251a75 0x2dc408d8b031132 0x310c444425b861a 0x25743a6825a870b) (w 0x3ea12dc6430ede 0xcb41c2825b0586 0x10426882370172 0x2f0c27e84ad0006))))) (q (q (q (q (w 0x3ee0128033052e 0x185422c83230ee5 0xdc429e86630bbe 0x1c043b389510f6a) (w 0xf3462587790eea 0x17246e583370faa 0x1f6444f86671372 0x8de3de87b909fa)) (q (w 0x1f54321876f04a6 0x14a411c87b484b7 0x18e43be87d904ee 0x343418f8105068e) (w 0x96c3df83d919a6 0x1f543de8c1b0f8a 0x13f45e180fb0f72 0xc2568041052e))) (q (q (w 0x316a020c033004a 0x323c47440fb8752 0x82c31c88a901f6 0x22a207dc003111e) (w 0xc6412dc81506de 0x223c07d892715a6 0x223a07dc0030c86 0x23a41ca8ce90416)) (q (w 0x3ec2c885971246 0x199c4b640fb8006 0x2dc213bc4fd129a 0x29ca14bc95d025a) (w 0x1b2436686791386 0xb5c15a837c8587 0x1aec38082c3044e 0x3843fc88b6844f)))) (q (q (q (w 0xe3469842c3981e 0xc7c19b837b06a2 0x2ab415b43239a1a 0x29b411386670a7a) (w 0xc8c002882f116e 0x8ec08d812b0586 0x2a8c14b82770fa6 0x13f412080030752)) (q (w 0x1de438080fb1786 0x190c3b7874d12ba 0x8ee60d88f2844f 0x2bfc07982e51969) (w 0x7340ae80f502c2 0xc340028d21025a 0x23dc35787ea84ef 0x9dc161cc1b1112))) (q (q (w 0x1c041208317044a 0x1d9c3b7895d0d76 0x13f45e1823b0eea 0x190c3bc8227025a) (w 0x734161422581f6 0x1411285c30bca 0x1de435d8701061a 0x8ec321876f12ba)) (q (w 0x3ec27e8bc3044e 0x9241278888839b 0x73460d881c844b 0x73607d84fd044e) (w 0xf640828bcb0e91 0x22641a88cd3063e 0x89e1b388b3103e 0x102a11dc0f102b9)))))) (q (q (q (q (q (w 0x89411d8583095e 0xc6411385e104a6 0x1aec3a681cd15a6 0x13f432187790ede) (w 0x9401980fb1786 0x306c2ae41cd8082 0x13f45e181cd044f 0x94019804101f6)) (q (w 0x224a020c9290067 0x247427e87cf1886 0x1dea07dc0030066 0x149c08282030472) (w 0xc7c6978a331b72 0x46c09688ad19a6 0x3c446a41cd909e 0x36cc0d9420382ba))) (q (q (w 0x22b4155812d0473 0x224c18d86391466 0x233449e86671372 0x24e427e884f126a) (w 0xc48e80411786 0x1de435d86910e02 0x8ee07d80330c86 0x22b41ad8d290365)) (q (w 0x584078807307b2 0x93e49a88cd02ba 0x1fd40708baf1159 0x73460d88ed049e) (w 0x8ec56988191126 0x1c0434886bb12ee 0x24e432187790ede 0x9407d80411786)))) (q (q (q (w 0xc019891d09fa 0x1045e18226804b 0xcc48e84fd004a 0xce406440258006) (w 0x30c4519403386aa 0xd6c63140418c8e 0x15ac31a802481c3 0x7da07dc0250006)) (q (w 0x100472241cd8402 0x582100c1f70cd6 0xcdc113c2eb0256 0x228c3f28651010a) (w 0x1aec3df8867115e 0x314a11dc6430ef2 0x7cc0fb866b0802 0x19ac27e8651066e))) (q (q (w 0x8ea127c89103ee 0x279c12782010c7a 0x224427e80250cd6 0x2202100c1f7039a) (w 0x1a04662423b8c6a 0x57407980f514ce 0x93e11d8a951c4e 0x22040ff82e11a45)) (q (w 0x26e4185894d11ee 0x1c0427e824f066e 0x1d9c3bc86d50d76 0x93e4f586430eea) (w 0xca4147812d01c2 0x1dbc4488025061a 0x8040fb81cd0c86 0x18e4440427782fa))))) (q (q (q (q (w 0xb846ed42c390ce 0x1c0431e82eb9166 0x5f410086430ef2 0x7dc27e82770586) (w 0x2c3c1284317804a 0x23dc170808515da 0xb0c18b8667129a 0x1de436a87011122)) (q (w 0x5f410081f70c86 0x1a02161c28f04ee 0x89a18bc9c314e6 0x89e32187790d76) (w 0x1d9c54a80850fe6 0xd2419b86430eea 0xc6e57e88f28633 0x1de438083370632))) (q (q (w 0x293c12843198c86 0x190c3bc86d5010a 0x2d84028824a8647 0xc6c170833b0672) (w 0x1c0419187eb11e6 0x1d9c54a87790daa 0x140a028c6430eea 0x7fc345805103d6)) (q (w 0xb0c43a83190612 0x942be8277051e 0x190c3bc86d51122 0x5f410081f7039a) (w 0x1eec1b587d480a3 0x25946f3881c83d7 0x1aec01281eb0476 0x28e20f5c6430ef2)))) (q (q (q (w 0x381c17087790e02 0x9de32187bb0faa 0x3c435d89651c1d 0x25946f38d008587) (w 0x3c40f582770586 0x940be820100a2 0x190c3bc86bb1122 0x1c9a028c1f7039a)) (q (w 0x4540b1806f15b6 0x1aec46a80f1020a 0x9414786430ef2 0x7dc02884cf1122) (w 0x22dc33382ea82fb 0x13f4012823b0c7a 0xcca100c1f70e02 0x377c3c642779c06))) (q (q (w 0x9dc5dc87e50fb6 0x1e408d81210d02 0x2d840b1815d00fe 0x19409381130e02) (w 0x190c3bc86bb01e2 0x25941008e0f152a 0x1aec3b388d501e2 0x1f3432187790eea)) (q (w 0x734448802502fa 0x14646481f700a2 0x19613f827b1b95 0x940288dcf0025) (w 0x72a009c1f71122 0x1e62d7866b091a 0x21841e282fd04c5 0xbc42fb847b0b1a))))))) (q (q (q (q (q (q (w 0x1ee40becdcb0396 0xb42d6865115c6 0x19ac27e85d500ca 0xb42d6817c8397) (w 0x19633585d500ca 0x19420bec63d105d 0x3840be806580ca 0x4c0e586430ede)) (q (w 0x13f401284ad0cd6 0x4e028889103ee 0x73613182fd04cd 0x1ffa009c013125d) (w 0x1409689470472 0xd5c31a8201861a 0x1c0419b83490192 0x190c3bc86bb0d22))) (q (q (w 0x8e44dc89328473 0x7dc27e80250026 0x1dbc070828f1122 0xc5a009c28f0c86) (w 0x4c27742398242 0x8e47014013804a 0xc5c36f423982ba 0x18f400288a3115e)) (q (w 0x4ac090833b05ae 0x57401980c906fa 0x190c3bc86bb0e02 0x281418082628067) (w 0x163423a896b147e 0xef411a809707da 0x4543dc877d00f2 0x13f446a810f020a)))) (q (q (q (w 0x1e2133c4cf0b5e 0x1b213bc4fd02fa 0x1db410180970236 0x3c409384cf1012) (w 0x18f432b802511aa 0x4544b28e2304ee 0x1aec46a80f1020a 0x4c13386430ef2)) (q (w 0x7dc012889100a2 0x12b40e580fa8027 0x370461b81f7004a 0x212c03240518026) (w 0x370402881590196 0x942568c370cd6 0x14600981f709fa 0xaf42c683bd1759))) (q (q (w 0x372c2fb88d50c62 0x304c561866b091a 0x1e2032c58f09fa 0x224403284fd1096) (w 0x940fb80510026 0x3844b5893280db 0x3c426789650d66 0x19413388d500da)) (q (w 0x7dc44880510026 0x4e01284ef004a 0x14632985710611 0x2fc22c885301ad) (w 0x7843298a330082 0x211c16882df0f4a 0x1f41a1404190e6 0x9441bc8065843a))))) (q (q (q (q (w 0x1aa41d580410496 0x205409781ff0716 0xd6c65f85750ae6 0x37bc2d285cd18a2) (w 0x247c46280250026 0x1a4438082c90012 0x1dbc4ae87790daa 0x168c32187770e36)) (q (w 0x1060cb800310e6 0x104036c6350ce1 0xc4748009004a 0x4c2e68c348083) (w 0x1b400187f10692 0x241648e130082 0x942020c003004a 0x168c0d6824b00ca))) (q (q (w 0xb7c71f862c80cb 0xe2c1d5806505a2 0xd6c2b981ff025e 0x37bc2d285f51b12) (w 0x1a44380891f118a 0x1ddc38d87790daa 0x1fc403685a30c86 0x1042848aa50c8a)) (q (w 0x2401280131c26 0x10600188e910e6 0xc3e5812d02c1 0x1043e580851c26) (w 0x190c3bc86bb004a 0xc47488730b46 0x2abc04987808083 0x96a036c3250d56)))) (q (q (q (w 0x18d44938ad301c2 0x1b43e586430ede 0xb246a989230b3a 0x23a402085a9041a) (w 0x10601280130006 0x312036c39d0af1 0x940018e370172 0x7cc12740798026)) (q (w 0x4b4186800515ce 0x2b8c18683290f76 0x2e60208079004a 0x8dc3ea82e10359) (w 0x89c54181ac818b 0x314042812d049e 0x1c043b380b9152a 0x2b9c32187790eea))) (q (q (w 0xc3419489eb000a 0x10403c802515c6 0x13f40098337033e 0xc3419483050082) (w 0x2e6020807915c6 0x10403c8ae31c0d 0x89c45b40cb804a 0xcdc01287e50c6a)) (q (w 0x21431e80790692 0x383c3568a950196 0x2b9c32187750ece 0x9400984fd033e) (w 0x1b2065c0410172 0x381c012406d8426 0x49e707802481f7 0x21412882e10c55)))))) (q (q (q (q (q (w 0x1de436a812701f6 0xc2457381ff0c86 0x13f405c80cb0e06 0x4c020807915c6) (w 0xd6c11d40b9804a 0x32e3dd812d1732 0x1aec4b2819f0189 0x168c32187790e02)) (q (w 0x2b8c27e83370196 0x2e407880250026 0x1eea062c04100f2 0x2b9c32187790586) (w 0x1940ff83028197 0x1ecc3ea804d05c2 0x32c4b28a950efa 0x1aec36a8767025e))) (q (q (w 0x1de43ba87010d22 0x2b9c0f5864306b6 0x1419480c50e06 0x4c57184fd061a) (w 0x45408280f1004a 0x10403c80b90226 0x49c6f38e0680cb 0x2e403280f1004a)) (q (w 0x196020807915c6 0x67c57389f50635 0x23da05cc86d066e 0x26e457388f30bd2) (w 0x21b427e80b90e06 0x4c01280651a02 0x1e402040658082 0xa040f987d880f3)))) (q (q (q (w 0x1aec10040b9866e 0x312c3bc87010d22 0x38450a40c5929a 0x2e406280cb86b6) (w 0x2e61558349066e 0x38044e1812b17ad 0x1de438086bb17ba 0x22bc45988b71896)) (q (w 0xb405c87bf0fca 0xcdc1a083491466 0x1410585a914ca 0x13f41ec8051005b) (w 0x1045e1863515c6 0x16a41068079168a 0x2e6012801300ca 0x284a016c63d0059))) (q (q (w 0x34dc064833b0672 0x1de43ba86910ece 0xec3d9864306b6 0x9043e88281048e) (w 0x312c5a5815c818b 0x314096867d129a 0x31607885a90afa 0x1c0435d823917b9)) (q (w 0x312c019877906ba 0x22bc45988b70b3a 0x1406287bf0fca 0x13411a802d1a1a) (w 0x3c40828113070e 0x8345e186350172 0x82c2ba85c9168a 0x19403c8ae30b52))))) (q (q (q (q (w 0xb601280130082 0x190c3b780e11b9d 0x35bc3dc817d0b3a 0x19403c8ae3005a) (w 0xb601280130082 0xd6c07083371429 0x2b8c3e2822500a2 0x10431a88f709fa)) (q (w 0x4c0328079168a 0x29a2019c02d004a 0x524130812d05a2 0x3c419b864705fe) (w 0x343456288a2809b 0x4143948235009a 0x23dc569803301e2 0x2b8c01687c50c6a))) (q (q (w 0x299403c820b0aea 0x13f403285a9041a 0xb601280130082 0xa9c14e86450011) (w 0x169c00383950ae6 0xce0168013004a 0x3c431e89651151 0x190c3bc86bb0d1a)) (q (w 0x246df87cb0c8a 0x15cc2e680070006 0x9401685a7072a 0xb415380330026) (w 0xd544e940038026 0x22041ad8866800f 0x22bc31f89108013 0x9616f8b248027)))) (q (q (q (w 0x158a016c35f0cc1 0x23d2019c53309e2 0x249448389311052 0x13617982828083) (w 0x3b419881ab0319 0x1e7424b40518392 0x108a032c3ff080a 0x13cc032848d1836)) (q (w 0x1bbc1f08b4480f3 0x167c2ef88ff10de 0x190c30c858f0b22 0x222c3b887670682) (w 0xcdc1bf86fb0dfa 0x116432884231956 0xb9432685c9120a 0x23f205cc48d120a))) (q (q (w 0x2e424b80c5833e 0xffc20280030f42 0x19406240b989e6 0xffc2028065892e) (w 0x15842b281e501db 0xe6444540fb89e6 0x102426083e30846 0x317400681890392)) (q (w 0x79405c883f11f2 0x158407d848d0aca 0x15840f2807909e6 0x63207dc4f30aca) (w 0x7bc2b2411584fe 0xf1a093c561091e 0x1440c684c10032 0x3172028c6510662))))))))) (q (q (q (q (q (q (q (q (w 0x4ae27985650c42 0x1594202863b00a1 0x4ac62e80fb09e6 0x10140f6806480a3) (w 0x13cc2b0856507fe 0x3b627980ec80cb 0x22342738341034d 0x4ae279800315ba)) (q (w 0x2424097c35912d1 0x2414569859d0192 0x20443e388f911ca 0x124c32883370256) (w 0x158407d806501da 0x14602884f30aca 0x21bc37e859f1b39 0xd341728d4506fe))) (q (q (w 0xcdc41f87a103de 0x159427383310356 0x1e448280fb08b2 0xffc6558423091e) (w 0x19442b08051091a 0x146279864d0b92 0x1a12032c9d91115 0x1e61fc811d0246)) (q (w 0x2412032c4f300c9 0x3b62c880c5818a 0x23f42ce89951209 0x130c44640fb91ca) (w 0x13cc4ec80650006 0x67c486406580a2 0x5262ce89150257 0x19443268a6f09cd)))) (q (q (q (w 0x2e20bec06509e6 0x139a05cc56701ce 0xc7c1b489ed0392 0x69e07086f881cf) (w 0xb1c16085b50399 0x242461e82b71186 0x21bc07388a50196 0xcdc1ff806f00fe)) (q (w 0x194441f8a33068e 0xc0f287a109e6 0x23fc07686428357 0x242435c86350eee) (w 0xc09680cb02c2 0x89c2cf89888197 0x18e4073890910de 0x19340d580cb114a))) (q (q (w 0x22f44808347066e 0x1944001883f1466 0x4bc06440cb89e6 0x242431a88ff01da) (w 0x2e2076c00315a6 0x136407688110196 0x14400187c70fda 0x5f4328833700ca)) (q (w 0x4ac24b40b989e6 0x14426783ff080a 0x6cc45340cb89e6 0x5841678073045a) (w 0x46c16885df10e2 0x75c1bf8615052a 0xd4438086bb0ece 0x312c06487790eea))))) (q (q (q (q (w 0x32c63080bf122a 0x194419b856708b2 0x2444460864d0b92 0x133c47381490556) (w 0x229a065c4f300a2 0x30f4073891906b6 0xb9416f891510e2 0x3243bc870106fe)) (q (w 0x7943d188430c86 0x28cc1a383370196 0x239c0a486511086 0x32e2798051099e) (w 0x229c073c6391231 0x3b6064835906be 0x239c0a480cb1026 0x23e43f787c9099e))) (q (q (w 0x5f432883370172 0x196032805109e6 0x24241ad863f1149 0x376407d80c90c6e) (w 0x13cc03284c90986 0x1854482406580a2 0xadc66b85c90bbe 0x1d9c41f888b0c9a)) (q (w 0x134407d86430eea 0x159c22c805109aa 0x2e6279806503c6 0x172414a82191331) (w 0x23fc2b5864d0846 0x10143058253092e 0x268426a84f307fe 0x1dbc26588f90a9a)))) (q (q (q (w 0x242422c87750ece 0x159c05c80c509a2 0x134407d864303c6 0x13cc028806509aa) (w 0x31631a88fe8173 0x25fc098890916e2 0x1dbc4ae80b91022 0x3ec2a689a10c86)) (q (w 0x134447c84f309aa 0x2e602880650996 0x3ec1af8cfb0ca1 0xb1451940cb9212) (w 0x222c0a083210ca2 0x18e4065881103c6 0x135441f80b9114a 0x144279806509a2))) (q (q (w 0x2e6165837480cb 0x32e4118951116d 0x1cda07dc01f0229 0x6c42181158006) (w 0x34a095c01f002a 0x14bc028412f8336 0x147c2f386608293 0x6ae27b8a5e82fb)) (q (w 0xe1a0e4c59319c5 0x5720a6c155029a 0x3072013c161004e 0xab418941558226) (w 0xd6c31b873e8397 0x1cf46a98724839b 0x312c3e185a30e92 0x150c0ea41eb8c86)))))) (q (q (q (q (q (w 0x13d41ba8193081a 0x9cc1a787370c6e 0x10941c3827f04f2 0xd2439e41938286) (w 0x22c432141938326 0xdec37d87710e7a 0x7de392838706b2 0xd3c3c988b10049)) (q (w 0xcdc0c981b503c2 0x961c3827f04e6 0x203401280cd0e6d 0x1c943ae833703ee) (w 0x11bc17140258eda 0x19629980648327 0x7de37087570b95 0x253a100c00311f5))) (q (q (w 0xc44542038c6a 0x17843bd420d911a 0x8762e68d888433 0x210c112c11510bd) (w 0x8d639d852a844f 0x5400f801b0449 0x22e0fd808a844b 0x22c18483210049)) (q (w 0x20ac3e0895b157a 0x1d740fd8737098e 0x9600d8015003e 0x15e2045c6651571) (w 0x9211bc1fb0b9a 0x286a012c7b9044a 0x32da112c1fb0b62 0x18dc3ae42398ed6)))) (q (q (q (w 0x218c3318673022a 0x7c00a85df0cb2 0x8ee1a885110036 0x1d74120c63710c5) (w 0x6c00f8015022a 0x215441a8412848f 0x92c123885e8497 0x32dc30a82dd0836)) (q (w 0x11ac2a6860b0476 0x1dd43b38e2b17fa 0x58a11dc59d0c86 0x3c4080815d133e) (w 0x380c41583090a4e 0x6c00a86e30e42 0x9442a883503f6 0x147c1204101866e))) (q (q (w 0x18ec10c88628483 0x40427680870c6e 0x217c08a875d0482 0xdf417082d7104e) (w 0x1de426f87010d76 0x3243218bfd1c56 0x6c00a801f0b3a 0x8ec2358855106a)) (q (w 0x13a42218726810f 0x1dec2f08511133a 0x7c043883b0c76 0x1c9a080c01b002a) (w 0x1db424a88270572 0x404260863f0236 0xed431d877b0b22 0x218c043883b098a))))) (q (q (q (q (w 0x5408a875d0c6e 0x230a080c01b003e 0x103427a84430ce2 0x182c52c86370202) (w 0x1d74043883b0a9a 0x6c00f8015022a 0x322043c85f107e 0x18ec3ae4101839a)) (q (w 0x6c00f8015022a 0x1a040bf837a8433 0x13c03d81cd023e 0x1aec18f81630eda) (w 0x32843bc88270e02 0x1ca42ce81eb1bce 0x1d7442a88350886 0x6c00f8015022a))) (q (q (w 0x1c9c043884709fa 0x266c18480f10232 0x8c012815903f6 0x46600a801f0036) (w 0x1d7431f81010ed9 0x6c00f8015022a 0x8643bd8591066e 0x5400f801b0232)) (q (w 0xb941bf410190be 0x55627f81548233 0x4040438847107e 0x6c00f8015044e) (w 0x7c00a801b0f86 0x4060a98606810f 0x5fe4b3863b0ef5 0x18ec3bd85910c85)))) (q (q (q (w 0x1dbc4bb817e839b 0x18dc39f835b039a 0x5fc31f876c82ff 0x73626184a682ff) (w 0x2e4c08ac1150e79 0x102420183fd02fe 0x26c40b1417f810e 0x199c02841eb82c2)) (q (w 0x24c04f875c80a3 0x294c58084a68433 0x8ee28c86e2844f 0x1cfa120c2e11b59) (w 0x55a123c14b02a2 0x91c074863f00ba 0x2c9c2ed898107ce 0x218c1c884f115e2))) (q (q (w 0x18ec0fe424b898a 0x253c653889c849f 0x2204105889c84b7 0x23dc139c5a304cf) (w 0x2c9c1f98d7884ef 0x227455585050416 0x13141ca8443129e 0x9de484864304ee)) (q (w 0x15602a8b7b02b9 0xee484803b15d5 0x41439f83bb00a9 0x5641258927113a) (w 0x1ddc35d87470076 0xe5426282770ef2 0x2bac02280f10886 0x379c47b403b9212))))))) (q (q (q (q (q (q (w 0x3c410588810076 0x15635887d9113a 0x274a125c25b1211 0xcec28b837d15b2) (w 0x208c3ff83590672 0x22dc065893d03fa 0x18fc31d81e103ce 0x10dc23684630f62)) (q (w 0x1d343a385570aa6 0x1de43b787770e02 0x23844a3817304ee 0x1245a484a509d2) (w 0x15447b84c7094e 0x92c49389090076 0x114c2708a108197 0x11641d1862d0982))) (q (q (w 0xf7c1ed82d1129a 0x1b5438d825115e6 0x220413b87790eee 0x89c52984a503fe) (w 0x1245a485710716 0x15447b84c7094e 0x92c49389090076 0x1ec20f3c0cb00de)) (q (w 0xe2c0f380a30b16 0x131c25384a509d2 0x242401d805511ee 0x32c037824b124e) (w 0x99a065c03b049e 0x1aec0b081e7810a 0xec47b82770ef2 0x7f606587d90236)))) (q (q (q (w 0x2202125cadd129d 0xf6c316808505ea 0x253426083a3089e 0x154c52484590a22) (w 0x13a427a8e110aae 0x96e1c58b650f62 0x1302133c66f0c51 0x154213cc44f08a6)) (q (w 0x36a13fc3d716f2 0xb3466380b31936 0x13dc270827105da 0x99c13c8a110c12) (w 0x9fc22c846b129a 0x1d1c5b287b104b6 0x153413b87770e36 0x294c06587d911ee))) (q (q (w 0x93c27485710716 0x7f431d803b044e 0x15425384a50092 0x92c49340499212) (w 0x12602a89090092 0x18b20fec0851739 0x1d34168830f192a 0x1dbc0648b2502c2)) (q (w 0x194c45b8277066e 0xf7c4a684590c7e 0x126c2b8838b15e6 0x130c493863b127a) (w 0x23dc06587d90092 0x253c35c89090076 0x23dc06587d903ce 0x1ddc13b41e78076))))) (q (q (q (q (w 0x1ddc38d827303ce 0x79e01d88f704ee 0x79c2b985cd129d 0x89c715894c844f) (w 0x1540f384a909d2 0x130c493803b11ee 0x25320f3c9090092 0x7f444085b31492)) (q (w 0x1de43bb86d50e8e 0x24f445b82770b1e 0x23dc0ff863b0c7e 0x249c06587d90076) (w 0x12a427480490986 0x15448481e70ade 0x13c4252403b9266 0x15627d8d608093))) (q (q (w 0x12441de809107d1 0x79e2d18d228197 0x253a0fec4cf0ac5 0x242401d89190006) (w 0x89e15086a88077 0x2502125c411071d 0x2ec50c8a17057a 0x7f627f81fc849f)) (q (w 0x139a12dc1050949 0x45c024852f01d6 0x13c426184a5185e 0x3ae106889a8093) (w 0x99e1fd84050a1d 0x5a139c4470931 0x374213bcaf1076a 0xe6c635427f8c76)))) (q (q (q (w 0x51c09e87c28503 0xa7621083ee851f 0x220a008c011022d 0x6145e341178c7e) (w 0xa9631d82a48543 0x226a153c5cf14f9 0x110c1f982b79c12 0x2244152863b1ba2)) (q (w 0xb0e59e89d28573 0xae431f82fb1105 0x2274432863b1126 0xcdc41842c58c6e) (w 0x1de4380889b0ca6 0x29e444142c78c86 0x1304415811b029a 0x1a4438d83db0746))) (q (q (w 0xae432187790eee 0x33ca0a6c0850716 0x15d4316825904ae 0x138c22287c3130e) (w 0x1304162860b04f2 0x95e1ce828f098e 0xae47048cfb0ca5 0x18dc44e835b1136)) (q (w 0x9664c2863f1106 0x261c31682d11729 0x111c441880706ca 0x95c31f85110a86) (w 0x18dc44e825904f2 0xe7430584c7051e 0x966627888284af 0x11fc31685df0c7e)))))) (q (q (q (q (q (w 0x22745b2879705ea 0x1ddc05b89770e36 0x2f0c44786430ede 0xe5444487bd0716) (w 0x2de15c85b304ae 0xb1603d80730cf5 0x13a4164c2d50aad 0x11dc447827f0597)) (q (w 0x9fe106845908ea 0x222c27e82c9111d 0x13a422c827f054a 0x3824445427f841a) (w 0x29f213fc89b04fe 0x2a8462b42cd8ba2 0x148401642e38746 0x14fc2a18bc6805b))) (q (q (w 0xbd60a587c285d7 0xbfe10682b91115 0x83422183f31c11 0x18ec467430f9116) (w 0x13040a988068633 0x110a18dc5110a42 0x1552191c20d1c12 0x1314445432d8a42)) (q (w 0x18dc1064333841a 0x83418c889d0687 0xc8c445430f861e 0x96218cc20d076a) (w 0x25dc32d820d0636 0x223c18c86430ede 0x2274187833305fe 0x32c444542598686)))) (q (q (q (w 0x836448820d04b2 0x27040eb818313c5 0xd64064425983b6 0x4060ee810085ff) (w 0xa92059c2a30165 0x261c05b42a3879a 0x19ec5a840b79132 0xd8457b82c2854b)) (q (w 0x3243b7828912ee 0x14841af8b950c86 0x225444282a30587 0xcb422d8521195e) (w 0x2224106889a8547 0xc6656e889a861f 0x129a18dc10d15bd 0xa3c08684c702d6))) (q (q (w 0x5ae15c8642821b 0x38245fe8987058d 0x201c44d820d1112 0x144429782eb111e) (w 0xe6c31b889d0572 0x382444884a31c22 0x95a147c4c71136 0x88446788650b66)) (q (w 0x224c15c85870b06 0x19dc12bc8910c76 0x18fc26088830746 0x131c70484a3051e) (w 0x18dc44e82b9021a 0x764447428f9136 0x13020ecc5110a6a 0x226446781d905c6))))) (q (q (q (q (w 0x16cc43241d99126 0x161c12b82210ae6 0x173431d88930572 0xe8c33b88911136) (w 0x18fc44181d90982 0x226c1068889051e 0xae431b889d0c76 0x190a086c4c7021a)) (q (w 0x201c1b2865f1322 0x220c08685110a86 0x227415c828f0c7e 0x2284627410d8c6e) (w 0x4460888e0c83b3 0x154a12bc5211609 0x13a428882b905aa 0x14d427d8bc6851f))) (q (q (w 0xa3e270828f111e 0x1292163c15105e9 0x292405b428f851e 0x224c444814d10ca) (w 0x18ec1ca839d1c12 0x4343de88911136 0x5ac3bb874709d2 0x129c252828f111e)) (q (w 0x141444d40b78632 0x5ae1cd8890829b 0x29720a6c14d0946 0xf04147cbc709ee) (w 0x201c17581510982 0x2dc088830f0546 0x190c3bb8747029a 0x6400842e38572)))) (q (q (q (w 0x6657a87208023 0x10cc4448da300f6 0x22544428bc704ee 0x101415b42f59056) (w 0x130431f888305ea 0x1de435d81630236 0xcf405b80f11942 0x1ddc3a382e30fc6)) (q (w 0x1ef40a682b90c86 0x11c27342b7821a 0x220c17a82b70946 0x53441584c10c7e) (w 0x58c3bb8747067a 0x46c32187790d76 0xae43de87e31942 0x2dc171801101e2))) (q (q (w 0x1ec1524011821a 0x226c08e820d1112 0x4428882eb100e 0x1f8c6508163009e) (w 0x1ddc35d874705c6 0x225444286430ef2 0x3c415c810d0f7a 0x2f1a008c14d016e)) (q (w 0x45a023c52f0a6a 0x328408687bd024a 0x3c415c87bd023b 0x32843de420d821a) (w 0xa9615c80f1021a 0x1e5c0f2803f0015 0x1144222806f0102 0x13044c0888902c6)))))))) (q (q (q (q (w 0x1de435d82a50236 0x1ef410688070c86 0x2f1c07882b9021a 0x444478047016e) (w 0x4340cb8049029a 0x201a005c011111e 0x4343de8a75023a 0xd944b340498572)) (q (w 0x124c0a88899100e 0x2041d187970982 0x25dc38d83df07ae 0x1164321876f0eee) (w 0x224c441838b0092 0xc3c31d863f0946 0x2c3f184ff0222 0x534008888f008e))) (q (q (w 0x1ef415c80b701e2 0x34140e9400b821a 0x54405d8b2b1a2a 0xcdc0f9401183ba) (w 0xae441584a90fd2 0x44431f88830016 0x464158011008f 0x1d1c19688070596)) (q (w 0xf7c0378b650f2e 0x2fbc43283d70746 0x223c32187770e36 0x4343de82b90986) (w 0x12600584c51112 0x32846d18bd30031 0x220c02487e3067a 0x22141ef807b0c7e)))) (q (q (w 0x1c6c2628889112a 0xae432187770e8e 0x130c447810d0f7a 0x2bd408b40198016) (w 0x2ed405bc07b0093 0x32846d181630aaa 0x13144448895110a 0x1ddc3a387790d76)) (w 0x4343de82b90c86 0x47600584c3111e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980287575),(2,1491011),(3,2576128490155799620174094440710188),(4,1144014372185038888),(5,972895731307675775),(6,1013428127148531847),(7,2435096330065307287556),(8,2475682201247112624802167842617526341638094975),(9,7181353014),(11,119860593524869),(12,549710365064636821530904920084),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,1335320),(19,153933305790469),(21,465560778405296640293640415946263891214352),(22,1720444884026662943),(23,10920940892388331790341),(25,68010158000121807321170079),(26,14093884491596093415511),(27,122113314206249756458860573),(29,17047003262),(31,66800826099900788803485832),(32,1135039606376104008),(35,4462662491402201645290803044597887),(36,119993820507387859185098756),(38,8892168410377152118929),(40,9408979012007554146520),(41,13909308950172276285465),(42,77380144799408472895103136),(45,9445872499604612448284),(47,8892168410377017901201),(50,1153060607929049247),(51,1035941177416278159),(52,279808000370424893023302664236),(54,1062975420436488325),(56,1860056470931300383),(58,89464347903039054343880711),(60,2150158270771006118226982751887364),(67,1335409),(68,77380144848956857573318716),(69,1148557009375502524),(85,1139543212245557449),(89,918838238302544004),(91,982989377596552890181843345417),(92,1144045709810942134),(94,4422080338314117699579800034803847),(98,17114497126),(99,68009715161149554038136982),(100,6979829820),(101,72846340961473637003698311),(102,990910129817165977),(103,42041298034141127466626565434261086353),(112,1860056470931300377),(114,10551960982613777358867),(115,117660026126422),(117,1753268),(118,963827500633784351),(123,111225344837124888237309997),(125,89620802142363),(128,549710363957796167558068674705),(129,66498779238544706425299091),(132,539065762171427619481254119213453312966665),(134,118211795648665),(136,959365687213727878),(138,80273342496855),(139,14429880374),(140,175929444237329),(142,64987621927979475693445140),(147,5192853998656006578546583369121944),(149,16980295843),(151,673467491848306707434458718216),(153,64382716314351885230456980),(154,8302025743298712903840),(155,210015244632123),(164,9445872500154771898583),(170,1013428127954018461),(181,117111747289268),(190,14093884491595690663998),(191,80273342496881),(199,9445746396066468855963),(200,1139534415213011077),(201,7464738912278545694705177598435345),(202,8449622213886123122823),(204,207263780757535),(206,1080973873946370102),(207,1139543212245655772),(208,262474118076930293647676858374),(209,1585329197751574557),(210,1819524075560099884),(211,1445725305213214745),(212,103911432978473),(213,1148538315798208669),(214,1441221703773904944),(217,435607954930828453738943761955108021256198),(219,65289410679069454651039877),(222,66499000473372251483439244),(226,1000371008844310887168544743453),(227,13909313446075121041416),(228,99136086636478846428848196),(229,1396149973036703791),(230,1013428127954141332),(236,572017629976780822),(243,10920801280799883427865),(245,84627353320959184394584070),(249,69825968177207),(250,13577312602189103489072),(251,4021867631414518071340),(252,170982581846071),(254,68010268667072701447536797),(256,139103254085719),(257,16913326206),(266,810742502202318980),(267,2251609936497483573855380341899308),(268,7895967656007152246870),(270,1139543212379906212),(271,2150190453584585897409895756611588),(274,1085493418573504675),(275,108312969576589),(276,10847144907794660253702),(277,9335047913926496157736),(282,2150173131189928875084353894891550),(283,1139543212245418147),(284,34156213156237182746738736),(285,1002763471934474052089535889474),(286,1022571721747150195295640870967),(287,1035927981732978822),(288,10920981455021548027940),(291,9371914350785645805694),(292,8449622216635707891860),(293,178126320082948),(295,345764107516461581816024105375965100703879),(297,124826276857169123924959305),(298,4685936918815998140441),(299,572010485164523551),(300,549698878498368492383027511438),(301,990910679572979859),(302,572008833883758614),(307,1135030266232430748),(309,468430992404308041),(310,70126147101307336494710916),(311,3910984495092619116572),(313,8855446084306689687696),(315,8043748802220925706402),(316,1076479072627450006),(318,207266465431607),(319,14832771252),(320,8449622214436684669076),(321,102266259734690),(323,89471284018418509091504132),(325,62569327548896197049720968),(327,67103242229441004970434717),(328,58492522465415955934092620724577951773),(330,13577312604388730732585),(331,15237474523479364001817),(333,1139543212715417820),(334,70125851971419304699134088),(336,7600977391659036942491),(337,106393405036756820906549279),(339,1085494519158907076),(343,7583793193),(344,6490650879657268016648745268994077),(348,118211795648617),(349,99143871166977702927867974),(353,314468810350066036879003238431),(354,14647043593583743614985),(355,968372886602702980),(356,57181114957904),(358,1085494519158833325),(362,2891880),(365,812120101642940573180854870041),(373,1004420928095289503),(376,1085469776657326242),(380,32039965719552235623956508),(381,572014334193360937),(383,57178631626783),(392,279253416688271382),(395,1002816059322052934992117514246),(397,972894627769163909),(406,1585336894332993567),(414,1585336894333083677),(418,851279847053607069),(432,1720444882952609823),(436,860288145685758111),(441,105015575683230),(448,80273342496835),(449,72846340934460285912645768),(451,887298196832829572),(452,896305396087570564),(455,178125984538628),(456,1013428677710029001),(460,1044961021121699973),(463,954875284611965060),(464,11437373169105750794247),(466,8560262142083443753095),(471,111234163051846610709127185),(472,11990775497364351410180),(473,262463237855234218180017823750),(492,1031424932129874068),(505,8892362086054467592393),(506,1031441426146336915),(507,548888),(508,15053020595190753755202),(510,923326993851793540),(513,932334193106534532),(516,986377388634980484),(518,119860593524899),(526,106397573658627413568462856),(531,5132046386646723875508227581321378),(535,138553096519884),(545,1031445275377049801),(549,111225344864159680141066285),(580,1013429776952729733),(604,103367843486942513972305945),(640,1139534415615656142),(646,5172640919437395312998133433540770),(674,3375208),(684,1697926886091186270),(686,131956832010345),(703,1139528917520195737),(706,4685968447862754230310),(720,89464679944432381115809817),(735,9408924975959052370079),(738,70126147105815334436937873),(739,9335137994716411764893),(750,1135037413527748780),(756,572019282062794793),(759,13503584177088541343790),(768,1031441426146336916),(769,1144046262788341934),(770,16912932990),(805,65289410679057909309161607),(810,77380144799411771899814089),(826,1751936540138848260),(828,1769950938648330244),(829,1787965337157812228),(831,1751958533056086060),(832,1823994134176776196),(838,1031445275242733716),(839,1769972931565568044),(840,3547447),(844,16912465974),(850,3547409),(851,3252501),(853,1031423831812808851),(854,4899495977),(858,3449113),(859,31433842382078812268691473),(860,3514649),(861,3547417),(864,3547423),(869,3252519),(871,3350823),(872,3449129),(873,175930383753245),(874,3547433),(877,1783483730447679532),(878,55616491349509745386070151),(879,1819512527466643500),(881,14942340130748496445506),(888,139652406165558),(891,828762947890700311),(896,3547457),(900,3252549),(901,3318085),(903,262474119257666047147497807878),(906,13577312604388730732561),(907,1013430877136019610),(908,70126220906302428560302276),(909,3514697),(910,3318111),(911,277332120402588641210264829996),(912,14610298737421724516418),(913,80273342496875),(915,125354124558468),(916,900800198816596040),(918,118761550749717),(919,175924880678941),(920,572019281391706153),(922,1148557009375502556),(923,116558031536260),(924,262471399174585426130516852764),(926,138548264091780),(927,1143994578694602878),(931,3514721),(932,1080944183911415920),(934,3383655),(935,3449191),(936,9335137994716411928752),(937,3837386676580274069545),(941,8892402629997260054577),(942,963850593599782998),(945,314470926191642825358326612016),(947,3481969),(948,9334881263145278742681),(950,819735405523927094),(957,1035908187637710950),(958,684627416702812184),(959,1148557009039925468),(960,1008886589873487968),(968,1261030437598470149),(992,99516071190662),(993,98965845491844),(1006,572010484828921881),(1048,175930383761439),(1052,1135017066924613713),(1054,1585336894333091927),(1060,995412079304810661),(1062,77380144799411771630887057),(1064,1139534415213011092),(1068,9445872508951536083157),(1077,170430141227039),(1091,65289410566464070132859025),(1099,9298064320797154025604),(1117,1031425481885687956),(1119,1860180168674123855),(1123,72846082639502610793832584),(1129,1139511323186667673),(1131,125357748265065),(1133,77380144799411771899838671),(1135,65289853477490068022427795),(1161,262474118076966323544475885574),(1174,10920940888539839766533),(1179,1135008823070081048),(1184,59847953106111429574983815),(1192,175925887426591),(1195,2892057),(1196,1720444882952577055),(1197,959367887847719065),(1198,3383639),(1199,3383607),(1200,154485544902678),(1201,7969880750134456926341),(1202,1261055728110739476),(1203,1720444884228038718),(1204,17114497078),(1207,423386195406520339),(1209,564565947324812474808181899412),(1211,3383679),(1212,56826191963905616159858828),(1213,954847243776589854),(1215,69824827285535),(1216,1013428127551529110),(1217,972894630990749829),(1220,15906537584),(1221,68010047175512486482985096),(1222,65289853509024612403519621),(1225,990910679572979865),(1226,1153060609002873052),(1227,100616589090889),(1232,119307280056392),(1233,14429880446),(1234,13577312605488175251504),(1235,1139543212245459140),(1236,1139543212447015108),(1238,13577312605488242302993),(1241,8191327264457543114887),(1245,2629943),(1246,57429843203460139597349006),(1249,14942159953224739758086),(1251,92369245610024),(1253,119860996194508),(1255,77075699505508196780597405),(1257,262470492037476332793191841836),(1258,959370087072440467),(1260,1153060607593193629),(1261,10537345173),(1266,120960574455877),(1267,1153060607123431581),(1269,1139527816062607517),(1271,69824827228191),(1275,13577312605488242360361),(1276,77380587593335931865440464),(1278,77380587521269540660576461),(1279,140754468438109),(1280,1148557008301629628),(1281,77380661308242536426627225),(1283,1153060607928737949),(1284,108202919607636518030991401),(1285,689133764974657566),(1293,1044961021927170212),(1294,38387195238940657974698025),(1298,9297848146915528572982),(1299,207264250781766),(1300,1031443076219478164),(1301,257522661590305910379017478152),(1302,572008833883758630),(1303,3800421132487614603289),(1304,1585320401255981085),(1305,1139514621721690274),(1307,1139531116677685405),(1308,175930383720496),(1309,1139538264443166884),(1310,101167217672253),(1312,628940642055360348704992313486),(1313,3514711),(1314,846777897163399315),(1315,126457260343401),(1317,188572754493532),(1322,21761550277852453192908804),(1324,1139528917520589001),(1328,101167217877140),(1329,756683907134595081),(1331,1261038134985170951),(1334,819741999438700567),(1339,1044961021926867077),(1341,15237582615368918556697),(1342,1085497268072390852),(1344,959354142341644435),(1346,508960090381336593),(1349,170427993604127),(1350,210015244443679),(1351,175925887311889),(1353,9445881514501254660255),(1355,89464347903039054343880729),(1357,1153060604975915181),(1358,1540278906014343187),(1359,1720444884228038750),(1361,12618036865012607426579),(1365,1139531116745236676),(1367,76473118411300978417803400),(1371,126457259827241),(1372,1153060609002873020),(1373,1080990368634232943),(1374,972894630655205529),(1375,8302021240249378193558),(1379,596749970605233053198351302801),(1380,1135011021691650204),(1381,1031424932129742981),(1382,111225861386506744800010288),(1384,1396149423549374502),(1385,69824827088921),(1386,8855121781692070961176),(1387,71939277553794800009076881),(1390,1139534415280119956),(1394,77380587593307341140115618),(1396,968391031027835033),(1397,1031442526463664276),(1399,7047444454062500708488),(1402,14647012062339038109700),(1403,1720444883154198590),(1404,123314603042287727034376258),(1405,123625283020393905364606980),(1406,175929444237353),(1410,572010485298987070),(1411,1396149973036507155),(1412,3088681),(1414,1134994527540666500),(1417,77380661380295180246335647),(1420,65289669037080275546341511),(1421,1139529467276206237),(1422,140754468577468),(1424,1540282755445891091),(1426,6979813424),(1429,6383334645262242160775),(1431,1261048030589820950),(1435,564567156693426008650593599645),(1436,990910129817329812),(1437,7969961827575153287318),(1438,1720444882952527919),(1441,1026920226614485017),(1442,1040457421158785193),(1444,9371914347487110922366),(1446,1135029716073299998),(1447,1261030437329993745),(1448,8032705751221024315005589015511069),(1451,210015244501051),(1452,2302056),(1456,175930383654953),(1457,108312969494662),(1458,99135754568056224505602065),(1459,15302582326),(1461,207262103035926),(1463,9298118379386046660742),(1464,1540287703248609302),(1465,3088713),(1466,990909029164687517),(1470,1720444883154100286),(1471,76170591758970140203647124),(1472,9335115471767049879709),(1473,1148557009375109293),(1474,66800715437450194964250757),(1477,4503239674595318867594980774559892),(1478,10330568524684251570193),(1479,1819512527466668073),(1481,981902380337037398),(1482,69825297104944),(1483,63473212927221098099327446318045315116),(1487,176475777458198),(1488,999917878961037335),(1489,8412688192242478907524),(1490,8412688192242479177875),(1491,1144052854421200991),(1494,7859209291242790887558),(1495,170432825581590),(1496,207262103035942),(1497,122408425186410819356295234),(1498,119688342092277903713206338),(1503,70125667467947571359654023),(1504,72846340893919642727358599),(1506,972894630655205523),(1507,119860593524916),(1508,207266465112102),(1509,7010591510957722427527),(1510,1153060609002741965),(1511,72845455265533977341075596),(1512,7895918079571503816727),(1513,106397573658627413702680644),(1516,170427993546777),(1517,1067478469435760772),(1519,9445881516149314142367),(1520,1612345848116158543),(1521,4685968444013859700798),(1523,175925887344657),(1524,3088737),(1525,1585320401457192977),(1527,99135754491495030840434713),(1528,77379554463060768935108761),(1532,1396163716931960851),(1534,62128917299273),(1535,7342659926432953843847),(1536,1860043277261791305),(1537,65288783381672462371586183),(1538,227054990057503),(1541,1049447026616762533),(1542,7969822190145161560199),(1544,1085495068914524333),(1546,15503884414),(1549,1031448024491663561),(1554,65289927187903518518485139),(1555,1540278906014588953),(1559,120960776315013),(1561,175925551824927),(1562,1139540462392541341),(1563,131956697792617),(1565,175926021529617),(1566,9445881516150320652447),(1567,5192928280498603478425379494158486),(1569,1013430876733087897),(1570,1139543212447015076),(1573,25233858633),(1575,210015244632119),(1578,959366236768223379),(1579,1720444884228038711),(1581,468422194700410905),(1583,131956831232073),(1586,1697904892972556313),(1587,12101532538946816909380),(1588,1085493417432490153),(1590,1080994217999245484),(1591,64382716314351885700243604),(1595,8191327264457945768071),(1597,238052790689814),(1601,1261048029516054545),(1604,968391031363379333),(1608,1031441426146566313),(1609,1139534415213011140),(1611,65289853472986468395065491),(1612,959377233696465029),(1613,999917878961578119),(1616,57176282546196),(1619,9335065929424987136153),(1620,72846082459332233862955144),(1623,193520556818509),(1624,9335083949321189236937),(1625,274853518764904977228000968708),(1626,178283314408939000453610389508),(1629,77379554490089513927573649),(1632,101717040627753),(1633,57178295943190),(1635,67103352950438944727810182),(1636,119687567288493311217205314),(1637,13503521126143398363185),(1638,32989040074774),(1640,990909029500002437),(1642,990909029164687493),(1645,959370087072440473),(1646,1148522919883980959),(1647,10920936392637465042952),(1648,468426044131958809),(1650,1860034478551121945),(1658,1153061707239112815),(1665,596747854320938922644857962632),(1669,13577744987886713684072),(1670,1031427681043259561),(1676,1697926885419704361),(1678,1860056472676524094),(1680,1540287703248461831),(1686,3448936),(1697,1139543212245196964),(1700,1135000025098764425),(1702,55617266207344130883035289),(1705,1139543212245295273),(1708,10330505457795518857223),(1709,933476915841682148304714448951),(1711,1585329197751697425),(1713,8560226109437797523465),(1714,175929444253713),(1717,8117288054694178029629),(1718,1153060608197492941),(1720,72845197011121893276901521),(1722,981897982156275784),(1725,1080990365681262694),(1730,1139540462795194525),(1736,61146779990771098501029324118542352425),(1737,1261055727171215367),(1738,14906410421715883859997),(1741,911162256478245234053829091376),(1745,1585320400316342301),(1748,1261048029516038161),(1752,9445881516149314019487),(1755,1842034377115516977),(1758,131952670482535),(1766,126459139653737),(1778,57176282529800),(1779,40134926082068),(1784,4219253766397522424581977686638737),(1785,66498779238544706290983045),(1786,68009715161141307633746065),(1787,1040457422299799716),(1789,860289795288826018),(1792,14906410433264648798268),(1793,1819512527667970077),(1800,1031444175731146949),(1806,12618144956902162227225),(1810,812155164550267830263058317320),(1813,62128917282889),(1816,7674732831760427630725),(1818,626464157218677831915835392145),(1819,1139537711398584407),(1820,1013430876732858516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696278 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4443e182050095 0x54c5408b2b015e 0x6f20a6c82b0202 0x1114008415389ee) (w 0x2f1c06080d904fe 0x1e5c0ee806f02a6 0x201c26288890102 0x190c3bb8747065a)) (q (w 0x223c08687bd0572 0x4743f1800b0986 0x1f0c1e0801082a7 0x3040e981810362) (w 0x2b416381dd00de 0x131444480810f2e 0x6f608687bd0016 0x6f45e384f70951))) (q (q (w 0x1d1c196880702a6 0x223c15c86430eee 0x641c5800b0986 0x74a00cc11d0fc6) (w 0x54405d83c10542 0x6424e81110022 0x1bc040879703ba 0xcb440384c51112)) (q (w 0xae432187770e8e 0x130c447810d0f7a 0x58c08e87e30016 0xae432187790d76) (w 0x2192008c10d0f7a 0x4343de80111bce 0x4600584c51112 0x75c22b81830171)))) (q (q (q (w 0x18fc25e84bb03a6 0x13200cc0c103ba 0x195c00c404d979e 0x1e5c22c828f0016) (w 0x130c447801108da 0x2e600584c51112 0x32840b180b70e41 0x221405c87e3067a)) (q (w 0x1aec08687bd112a 0x190c3bb87470ef2 0x4422d84630572 0x131444484c3111e) (w 0xb0c40340b78016 0x44231845b016e 0x13144448895110a 0x2c261888f0572))) (q (q (w 0x32bc22d82c28023 0x31ec3bc40b7865a 0x18fc44180b98c86 0xa82088c2b90236) (w 0x4760eb81d50182 0x126c0578d6b0191 0x2c1c441814d0202 0x1a44415811d06a2)) (q (w 0x1f8c0378b2f10ca 0x5840398885001e 0x22246418797004e 0x1aec0788111098a) (w 0x2c15c86430ef2 0x406008810d0f7a 0x1d1c08082a3100d 0x190c26288890eee))))) (q (q (q (q (w 0x2c15c84c3111e 0x14841af80e48203 0x3c08081dd100e 0x9c36088850fc6) (w 0x320c3cb816100e6 0x4432187790d76 0x222415c84c3111e 0x4343de800b098a)) (q (w 0x4065da8b5081cb 0x3940798da30cf6 0x2214013816100e6 0x222408687bd112a) (w 0x1d1c3bc86bb098a 0x223c00886430eee 0x39600582b90986 0x225444280491769))) (q (q (w 0x1ef4072815b083a 0x1ddc38d8747021a 0x130c44780110c86 0x2c26288890572) (w 0x19ec02c8e248093 0x22142a98b5109d2 0xae42628889112a 0x12400584c3111e)) (q (w 0x56c07180f101ea 0x1d1c08687bd01ca 0x4432187770e36 0x1640f540498572) (w 0x5362368b6507ba 0x116c1a88af70e41 0xf7435381dd023a 0x48c02c80f9100e)))) (q (q (q (w 0x56c44a88850002 0xa3a000c7e301c6 0x220c09288070032 0x7ac1ef84590c7e) (w 0x1f8c0a687970002 0x3940ad841d0092 0x25dc38d87470222 0x1de43b787770d76)) (q (w 0x1ef444280110c86 0x13144448657021a 0x2c261888f0572 0x3c40b584a88003) (w 0x4600087e30a0e 0x58402c838f07b5 0x404384867b00e6 0x1d1c00880f301ea))) (q (q (w 0x1de43bb86bb0e36 0x1ef444a88850c86 0xae42628889021a 0x103c00584c3111e) (w 0x37943de40118002 0xb1400cc2b9021a 0x1ef444a8885176a 0x223c2628889021a)) (q (w 0x4207800b0986 0x16615c82d48093 0x221402482c516a2 0x642628889112a) (w 0x1ef400584c3111e 0x45a024c011021a 0x1ef40248ca1023e 0x4600882b9021a)))))) (q (q (q (q (q (w 0x222440382d50545 0x130c44782b9098a 0x259c44c40498016 0x13406e40739126) (w 0x60c1a880730916 0x54405d81d303ae 0x11c0ee80b11056 0xae4321876f12ee)) (q (w 0x400887e30a0e 0x2d92000c0490c76 0x1ddc274871b13ca 0x6407886430592) (w 0x43cb808108da 0x1314444810d0f7a 0x2c261888f0572 0x225444280b68003))) (q (q (w 0xae4000851100b2 0x131444484c3111e 0x1b8c0e240118016 0x2bdc5ca80c90e72) (w 0x66321876f12ee 0x11e3718e030e71 0x16cc024ce110ae5 0x219444d85d31122)) (q (w 0x1b8c023837f171e 0x150c29f87790e02 0x25dc5ab846b1132 0x641ae86430ede) (w 0x201c175840f08b6 0x144426288890022 0x130c44782b90002 0x6644288950016)))) (q (q (q (w 0x174c5e780cf0861 0x1f8c44d81dd0162 0x64274882b067a 0x144402c8beb0f2e) (w 0x4008880705d6 0x223c235889908b2 0x2c26288890986 0x2c261888f0aa6)) (q (w 0x155400080590a22 0x223c000851100b2 0x190a000c00b0986 0x19945e6400b96d6) (w 0x600089a28023 0xe7a00cc35b1875 0x23e2021c0430852 0x4ec39b404795a6))) (q (q (w 0xa646fd404d828a 0x168c3214059865e 0xd7c1ac869880e7 0x21ac54686988103) (w 0x2de37c895f12ee 0xb8405b808106f9 0x33e001894b10fe 0x7ec043821d10b5)) (q (w 0x29dc1c340dd90be 0x5fc3a440e58aee 0x396072821301f3 0x2142d181c700e5) (w 0x21e043885a821b 0x446060847d01b5 0x109a08bc3950599 0x28e416888fd0ea2))))) (q (q (q (q (w 0x38dc001883f034e 0x4760018c1502b2 0x48e3c88d930cf5 0x173453e88490439) (w 0x4fe09f86dc829b 0x21a0a8c237010d 0x36f46bd4153844a 0x69e27e850082d7)) (q (w 0x2fc2028c53100a1 0x7946fa41bd89aa 0x71e2678390838b 0x7da065c5ab0195) (w 0x166c16d41eb8b82 0x7ee2e1871e83ef 0x1432102c087187d 0x164c129420d8b62))) (q (q (w 0x8de16f86b6844b 0x24ea0e5c3630395 0x252a129c8f50b2e 0x24ea13fc87f0b3e) (w 0x253a147c94b0b22 0xe4c153429981c2 0x23d42ce894a8543 0xa9600b80f88547)) (q (w 0x9b65a2820b04d9 0xa9e47a85a310fd 0xade47f859910dd 0x280a15cc2711591) (w 0xcac18a42c38cd2 0xb2e00188fe858f 0xb3647f81551125 0x243a16ac63f1159)))) (q (q (q (w 0xb3616682db8596 0xb8e43f800310dd 0x92e1ee824b07b5 0x2f7c02a818f085d) (w 0x78c268866903aa 0x146417c40558a7a 0x1344483418f8a26 0xbae1728a3883ab)) (q (w 0x245a17acc9b198d 0x1654566430f8c76 0x241c1ce81cc8633 0x2bac48341cd9262) (w 0x13c460d43239262 0x884648887e865b 0x241c498889b1986 0x82c681894a865f))) (q (q (w 0x24c447a887f0c2e 0x217c55182210b02 0x257425a87750ece 0x2fe410d812d0ede) (w 0xcce32187790d22 0xccc1a1c6351275 0x1ff400789cf04f6 0xa1419d82931136)) (q (w 0x9ba13dc85f11ba 0xddc13d86df1386 0xd4c1ab88dd1286 0x23d213dc3591042) (w 0x90c1148aa3065e 0x1b6c34086cb17f2 0xdfc1a983570dbe 0x257434883a104f6))))))) (q (q (q (q (q (q (w 0x9c0b0806f0ede 0x328405c894f0d76 0x250c46e812d0016 0x90e32187790e02) (w 0x24ec6b88aa311e9 0x226c31a89cf03ba 0xcbe42f80f30ffa 0x19ec65a8109001d)) (q (w 0x21fc3d7894b065e 0xa1416c8be705ba 0xe8413d837f0486 0x20840b0802700de) (w 0x1a4435d895d0e8e 0x1dbc3bb83590e02 0x2c650894f0ef2 0x23744a180b90c86))) (q (q (w 0xc60a400b825a 0xd0c4a741098596 0x4260968b710212 0x90e0ea81e302f5) (w 0x9ee44d82131261 0x9ee13d895b120d 0x1cf40c1813901dd 0x217c05f80bb0506)) (q (w 0x9f2142c0af020e 0x2e2c1b8894f0a22 0x217c0d781b9137a 0xe8c51341af817e) (w 0x2d3439e89171282 0x75c0d681810a22 0x2bbc16882bd03a2 0xd1405f81af01ae)))) (q (q (q (w 0x1de4380885f066e 0x20840f08107161a 0x41c17e804a820f 0x784210841f0382) (w 0x164184404b9042 0x10bc22381d704b2 0x26f20d6c1e110be 0x6b40c281bb00b2)) (q (w 0x217c0b883270096 0x78406c80d7061a 0x12e4ed86431042 0xa0c217820f1709) (w 0x70439e8183030a 0x217c1a289790376 0x30405f81e11136 0x226a06bc8210176))) (q (q (w 0x1cf40c081bb068a 0x78442f80d70132 0x2ee41080bb017e 0x1acc35d874b117d) (w 0x286050889681af 0x289206cc6391169 0x22ec49841858276 0xa0a0d7c325035b)) (q (w 0x275453083310572 0xc6c58641b981de 0x6160c288b48377 0x237c0db8c0d0e79) (w 0xbfc41041c189a6 0x336c5868185066e 0x6bc153890702ea 0x2a3c09782c883a3))))) (q (q (q (q (w 0x20e438086a505be 0x190c04687790f5e 0x6e443f82a70e7a 0x1bc42f87fd035e) (w 0xb2420e818e825f 0x23744a188390aaa 0x1ddc3a3871b11ea 0x3220c7c2a70c86)) (q (w 0xcdc0c088210102 0x23439e8a4501de 0x65c03782a7031e 0x1aac4984081825e) (w 0x1cf2040c0811a92 0x582046c099011a 0x4b44a78a7b0d66 0x22d448b89250c6a))) (q (q (w 0x28a431e8aeb099e 0x27439e8215020a 0x32c08b8df700de 0x9fc1538931072a) (w 0x26643f85991276 0x253c28d8a4b0971 0x12a445a84e90c6a 0xe5442f863d175a)) (q (w 0x131448b889b0746 0x2641f7804107d2 0x24c42c783950196 0x12442cc893b0b46) (w 0x241c43f827f054e 0x171448340418fae 0x9fc2c784910082 0x28a2020c2a71262)))) (q (q (q (w 0xfac1de873d008a 0x37dc26983f50142 0x29ec1014045872a 0x18f445a8b8d0d66) (w 0x1043d7848d124a 0x24ec48380450fae 0x24c4153887f0b32 0xd0a04cc58f04fe)) (q (w 0x1aca04ec87f0b32 0x2744a78b8d14f6 0x1143eb80410f5e 0x24ec483863d116a) (w 0x24c4153887f0b32 0x1c6421740418b1e 0x104492832d099e 0x241c1ca82a10132))) (q (q (w 0xa9c498827f0b1e 0xc3c43f85991276 0x10643f85991276 0x1160a3813d0e79) (w 0x26602081990c85 0x245c0d78b0d1042 0x18b204ec185008a 0x10bc2b7894f0bf2)) (q (w 0x13c4184857112fe 0x2e944c98bc50502 0x124c0b980a5011a 0xcdc3d782d103da) (w 0x33c4a88c3b06fa 0x21fc4838359016e 0x712052c159126e 0x10bc0c38ac706ea)))))) (q (q (q (q (q (w 0xb0c01980ef0502 0x221c249808d174a 0x32e0f181730642 0xd441ad8055129d) (w 0x2841fa893080ab 0x2d4068846f11ea 0xd6c4a7853d03ae 0x1a8c37d8c3b06a2)) (q (w 0x1bc4a582e11a5a 0x43c0ea81e302e6 0x24dc192887f0082 0x84418440b582b2) (w 0x19b41bc8cdd066e 0x14ec0e2856906a2 0x3bc0c48e1108fa 0x221c0468ba5178a))) (q (q (w 0x34b437d80b50f5e 0x21fc42f894b05c2 0x78c0b983250082 0x96a05ac10f03aa) (w 0x5cc04680cb09fe 0x32e08781e303aa 0x34669686fb1875 0x24dc02a80cb0f5e)) (q (w 0xc94020887f02b2 0x253c2f985be80ab 0x24ec61d835106b6 0x24dc04182df19be) (w 0x1b54380887f02b2 0x10447a86430ef2 0x2ebc4a74117864a 0x45c3d784930586)))) (q (q (q (w 0x46c32187790d22 0x1040ac893700aa 0x32a202ac1d5064a 0xe0c22881bd0c4e) (w 0x13ec1cb898d085e 0x2c340b38e3900aa 0x43c24980cb0066 0x342019c1e303aa)) (q (w 0x1234161894f06b6 0xcc3d7805503aa 0x10443f8159126e 0x64c4984033864a) (w 0x1de43bb86d50e36 0x252c69686430eca 0x2c340ea898280ab 0x129a065c033016a))) (q (q (w 0x10bc24480c11c62 0x1ebc71c84fb09e2 0x2c3406588f500aa 0x21fc0f18033016a) (w 0x75408783250082 0x1562788c428067 0x134408782811261 0x27604e80a4816b)) (q (w 0x253a052cc431249 0xafc17b40cb92fe 0xe742ee862f022f 0x21343318373094e) (w 0x32c33485390bf2 0x32e23d882109a2 0x18bc318856d0bb9 0x198c1b984a7022e))))) (q (q (q (q (w 0x19a429c85f9109a 0x27208bc47b09a2 0x134408780cf0196 0xc8402a80b5085e) (w 0x20841928159126e 0x11204ec9250066 0x1d4c1d184c1039a 0x18ec29a80459276)) (q (w 0x20841ac809d122e 0xc94019887f0082 0x13440878159126e 0x249402a80b5085e) (w 0x27631b89168067 0x43c1868117019e 0x70c02a80b5085e 0x5d202ac92501b2))) (q (q (w 0x43c0f182430376 0x2d6019892509a2 0x15605a80551041 0x5ec0e0831b03a1) (w 0x249426880cb821e 0x11445a40cf8066 0x2dc48b863f0c76 0x156c3d7835f1876)) (q (w 0x1544a780cf03da 0x1344087887f0082 0x2d441080a5124a 0xce0878033035a) (w 0x31bc0bd8c971a91 0x32c022c10f064a 0x154c31b8ba680ab 0x245c06680a589d2)))) (q (q (q (w 0x56449b81c30132 0x21fc03987770e8e 0x2d602a8033008a 0x2c34253839d1261) (w 0x23d405a8821021e 0x6240c08b7e816f 0x66c17c40cb81de 0x34c20e843b09be)) (q (w 0x2a3c2aa83dd0aae 0x2343d7883905be 0x2dc0b9806f0196 0x1c6c3a380b51042) (w 0x1de43bb87010d4a 0x23744a188f500e6 0xcc43f854d021e 0x28205ac0450082))) (q (q (w 0x153408781730196 0x2c3205bc0b50066 0x2de05a80b71932 0x208404c8323122d) (w 0x15449b80b5016e 0x1160878159008a 0x28202ac10f0645 0x43c0bb813311be)) (q (w 0x26402a89168143 0x5640508937064a 0x3343a380a480ab 0x26403989170eee) (w 0x208402a88f50066 0x6d40dc40a590fe 0x5da05ac25b13aa 0x43c1928c971a92)))))))) (q (q (q (q (q (q (q (w 0x245c4cb8a2a816f 0x18fc5d3893b1072 0x2d431c863d011a 0x22d449b817700de) (w 0x15447a80b7014a 0xcc087815910be 0x129a02ac821008a 0x4ec0a2895b16c6)) (q (w 0x1540b2810f116a 0x28f41bd408d808a 0xd6408d810f173e 0x11402a81651042) (w 0x9ec5864055811a 0x236022805502ca 0x155426f84ed0475 0x190c3bb87470592))) (q (q (w 0x2d651889d2814b 0xd5c052846908c2 0x1c043a38c3b1b2a 0xcec19c87790eee) (w 0x250c0208b250c86 0xb7c3fe803311ba 0x76c08781af10fe 0x11402a81e10f5e)) (q (w 0x28418d8080816f 0x56405b893702ee 0x2de0468033021e 0x2340bb80a105e9) (w 0x15345bf84e104ce 0x1540ed810f0066 0x2dc48b80cd008a 0x21fc02087528143)))) (q (q (q (w 0x24ec1ad80a1064a 0x130431d88b50746 0x2dfc4a784e10c7e 0x2dc48b80cd0c6e) (w 0x11402a81db011a 0x116019854d021e 0x294169845b0169 0x36546d1837d0672)) (q (w 0x1de4380837b0e5e 0x15603987770e8e 0x12e02080bb0095 0x253c3208c0b1ab5) (w 0xc240d88cdd0952 0xa1408381d303ae 0x1ff402580ad015e 0x250c61d87af00aa))) (q (q (w 0xc84087885f11ba 0x1040b6816f02d2 0x56449b80991042 0x1de438084c7122e) (w 0x134c47a803300e6 0x236022832510fe 0x1a3c03e82d919bd 0x182c2f787590cf2)) (q (w 0x177c22086630ce6 0x348411e8c0117f2 0x18d449d83a90442 0xd6c1ab8353129e) (w 0x23744a1808d06a2 0x24dc26389170a9a 0x1b54348804102b2 0x1cc3b7895d0ef2))))) (q (q (q (q (w 0x21fc26988f50066 0x250203ec045064a 0x2f24217821b089a 0x6fc4a7873d09ee) (w 0x217c0e78cdd18aa 0xa0c2a3824e811b 0x6040c1842f0e7a 0x41c04689bd09ca)) (q (w 0x2c405680af050a 0x1543d787fd0096 0x217c46e89431876 0x5bc0b4854d021e) (w 0x264410804102da 0x131c48b8159126e 0xcc03987790e02 0xc9443f84d311ea))) (q (q (w 0x12a02ac07d008a 0x13ac4e9404b8162 0x294397855308b6 0x20c0c7408d9b2a) (w 0x2343fe804b0f5e 0x151c2a0842f081e 0xd6c1ab8353129e 0x1d1c03e851100aa)) (q (w 0x1de43bb88210e02 0x21fc02080730132 0x24dc192816902de 0x43c0ac88dd1286) (w 0x245c26988f50066 0x5c2025c045098e 0x9ec0ed8b0d0102 0x134c08780991042)))) (q (q (q (w 0xcc02584c7122e 0x78441c4055808a 0x2046ca8171014a 0x1de413d8b0d0e02) (w 0x10404c80731042 0x250c3fe81af10fe 0x134c47a810f11ba 0xcc02584c7122e)) (q (w 0x6b402a407d808a 0x12e025810f00fa 0x151402ac51b1801 0x253c31e893b04a6) (w 0x131c48b84d311ea 0x114019804b116a 0xce483804b01b2 0x12e0a384cd0c95))) (q (q (w 0x1f64e1811f1941 0x1e443808d950d02 0x20632187790d76 0x1dc173817d0521) (w 0x1a044e186e51bca 0x2bdc0e58e030cfe 0x1a444bb87471472 0xcec094811f0e02)) (q (w 0x1de43b787770672 0xd6c32181f30172 0x23631d893a8107 0x245a040c0810105) (w 0x1dbc4ae8e1d011a 0x4a404040838c86 0x20618680050172 0x2be433889ff0591)))))) (q (q (q (q (q (w 0x1b3c3b08ccb0c16 0x2b4409b8b7d0452 0x195c2a6808304de 0x1dbc4bb8af7066e) (w 0x1405c81290512 0x1c0451c81cb061a 0x190c3bc835b0d22 0x2dd2041c08103e6)) (q (w 0xef45df408d8a12 0x28611085848133 0x95a02fc2f300bd 0x1d1c45f40a586be) (w 0x1552056c6f90dfe 0x407540b188b6 0xacc2c440019116 0x4a46ac40b5855a))) (q (q (w 0x14f40ef81fc816f 0x32e672876e8177 0x27e2033c45100cd 0xa2410b40cf8cd6) (w 0x2bdc1b08caf0aaa 0x1d1c418802d167a 0x1dbc3bb870112ee 0xb61af8b950ef2)) (q (w 0xfb2050c35b0141 0x4145b740d39a16 0x3ae23582c881b3 0x1c6c3a3841d0201) (w 0x2cba083c6430eee 0x304208bc12d16b2 0x2bd4597412f8b4a 0x379c3bc80f50d76)))) (q (q (q (w 0x41e042810700e6 0x27f2099c00311f9 0x4cc498413b8cd6 0x25604a8c02828b) (w 0x25604a813901f1 0x241203fc07f1bc9 0x12c07c41398006 0xf92025c1b7184a)) (q (w 0x148412e41658772 0x115a0b3c12506ca 0x20b4c3b50a6a 0xcc3eb416d95ca) (w 0xe601c840282df 0x24320bec2011215 0x5344ca41338266 0x37cc081817e829b))) (q (q (w 0x48e590812282ff 0x272a0c0cb430001 0x12ca0c1c4f90a16 0x1aac10c41858a26) (w 0x50c59d4187955e 0x64e00c87a0831f 0xa920ccc12d17a1 0x2f8a0cdc021003a)) (q (w 0x4a418b41ad8bce 0x142c0cd41af9c06 0x12040cd41b189f2 0x2d3c4ab8d5e8373) (w 0x6f611082408377 0x20dfce110945 0x52c26041c199b6 0x70e31d8a468297))))) (q (q (q (q (w 0xca40e2c9eb0001 0xdf405a8e02839b 0x148401640b586f6 0x7461718870839f) (w 0x21c20e9c6371101 0x2043dd41d58c6e 0x14244e388730fc2 0x21d42218aeb1962)) (q (w 0x18ec433816b10fe 0x182c43c88810c7e 0x8ac43f416b8c6e 0xfcc0b5887c83b7) (w 0x74443a844303b6 0x76e56e887e82d7 0x20aac1550001 0x121c09d41138226))) (q (q (w 0x1c046cd837c8277 0x7ce3ba87670ef2 0x7f64a180031201 0x8061d4859718b5) (w 0x25dc62785810195 0x23fc3218c5b0ede 0x2ae41a080008407 0x19ac3a882f1041f)) (q (w 0x4cc256825502fa 0x80c2c882b7120a 0x80e41f84ad11fe 0x241410d86110621) (w 0xe8c2ef811d0b1a 0x38746138c4f02fa 0x1bb43488a430f12 0x12b42c7835b062a)))) (q (q (q (w 0x1dba08ec203025a 0x474101c64301c2 0x8561818000823b 0x210bc3070001) (w 0x43c0004229860a 0x8ee1848000821f 0x2120c30b0001 0x41400040fd81fa)) (q (w 0x42e0858000820b 0x2121c3010001 0x824000424f864a 0x95e18f80008413) (w 0x212cc3210001 0x82c000425d867e 0x84610880008417 0x2109c2130001))) (q (q (w 0xd24000426785fa 0x9f64c9800084f7 0x213fc9d90001 0x2ba40004281957a) (w 0xa4654d8000850b 0x2150ca330001 0x22ec00042a59636 0xab65c18000854f)) (q (w 0x215bcb370001 0x6dc00042b9940e 0xaf66218000836f 0x2161cca70001) (w 0x25cc00042d38f82 0xb76644800085b3 0x2173c3d90001 0x1aac00040cd819a))))))) (q (q (q (q (q (q (w 0xbce2e3800085e3 0x217ac9e70001 0x2b2c00042f799aa 0xbf6469800085f3) (w 0x2180cb450001 0x3434000430398d2 0xc1e6a68000860b 0x2184c7690001)) (q (w 0xe64000430b9aa6 0x8361068000861f 0x2036c06d0001 0x2f14000425b84b6) (w 0x39607280008637 0x2136c26d0001 0x11400040338066 0x2360468000808b))) (q (q (w 0x20b7c16f0001 0x364000404b8096 0x4be097800081b3 0x6e2000c1870001) (w 0x97411d418788ea 0x6fe26181be8373 0xf941f7806101c9 0x16413040618636)) (q (w 0x82c11983051796 0x48a02cc5b304ae 0x1be437d895d0d6a 0xdec39781a481cb) (w 0x146c371872101ca 0x25ba072c4ed09d6 0x1b6c6c9867b1386 0x2d843c88355034a)))) (q (q (q (w 0x2b406b837b0e5e 0x2e5a056c51b01ca 0x110c49440d7995e 0x89c10a40e58c76) (w 0xca431380db0166 0x13044638bc100c6 0x123426483bb1936 0x3ec38b840c8167)) (q (w 0x36e0ab83871302 0x13244c08abf0039 0x2cc0f740fb8776 0x18fc24686550ac6) (w 0x13242518c2f038e 0x194c33681268167 0x63413a833118da 0xb0405e81ee8247))) (q (q (w 0x4d40b4860304e2 0x48c273819b030e 0x12fc02e80630166 0x30bc25180db01f6) (w 0x18fc22184c90c6e 0x1760e380e50afa 0x362031c4c904b5 0x30bc07c86550cd6)) (q (w 0x17429b800d0992 0x51c07d400d80c6 0x3fc01284a3070e 0x71c264815919a2) (w 0x1740aa800c80bb 0x24c2006c4c9094a 0x3a4575805d89fa 0x13ec27880211302))))) (q (q (q (q (w 0x326c01c4063801a 0x24c41ca8a2907ce 0x61c13b8535010e 0x13f426480870336) (w 0x18c00684fb09e2 0xfcc02e800c8073 0x13c427d842f0072 0x241a006c00d09fa)) (q (w 0x4744724039823a 0x18e1ad8c1480bb 0x21e085824f0481 0x22d2059c5970c85) (w 0x36e48b80bd8c7e 0x2ec2072c2ed0c5d 0x33d450440e98442 0x1dbc074874d06a2))) (q (q (w 0x57c078821681d3 0x15ea07dc4c10236 0x2a2a07fc5b50416 0x1a091c9511376) (w 0x1e1bd8b610e5e 0x282c274839d05ed 0x11ac17f81710592 0xbc42c788e70432)) (q (w 0xabc438800118de 0x13f413e4001821e 0x48c409412789a2 0x243c5c982211b62) (w 0xc2c31a84f510e2 0x245433287350022 0xa84093890b0002 0x243448b81c1066e)))) (q (q (q (w 0x3b2000c8f91086 0xcdc11440118b46 0x168c51488e681db 0xb7c37d86d104a2) (w 0x78403787a3151e 0xcdc087817502ee 0x17f42a441238382 0x229c16781d70002)) (q (w 0xa0c48a831d017e 0xb44170821b06a2 0x9341bd83310312 0x1d7403780ef04a2) (w 0x1e8c0f0813f02e2 0x1de438086d5151e 0x134c47385a300e6 0x84c505812309a2))) (q (q (w 0x43c42181ff053e 0x85c40981c1066e 0xa9c4384001821e 0xa9a000c10f0002) (w 0x4400040bf821e 0x239a000c0bf10e2 0x43c19b80010c02 0x5ea000c10f0452)) (q (w 0x447c401193b6 0xcdc04589168003 0x3be2d18106817f 0x2c62083c1310621) (w 0x134c140412388f2 0x17340244131872a 0x13f40be40498a1e 0x7423b8164826b)))))) (q (q (q (q (q (w 0x55e0898a28827f 0xf94251848d0091 0x54c1c483fd0806 0x55c1ca831b0b62) (w 0x4fc24183a482af 0x16c4187839502ae 0x55e02082c8827f 0x57e5368199114d)) (q (w 0x21fa0b2c0411bc9 0x5bc3d78041046e 0x124450d820b03fe 0x102451480f1074a) (w 0xc6c187813f1556 0x4fe2d8839502a6 0x5bc020807f10fd 0x13a425480f10f5e))) (q (q (w 0x124422c839502ae 0x55e2d883951352 0x12628484f50091 0x55c0b4c3950605) (w 0x5c60be892482af 0x133c0ab8189898a 0x133c0c44157827e 0x8442bd4189827e)) (q (w 0x104670418d8ba2 0x6243eb851b0b9a 0x245a0ccc1310b9a 0x66e09f84c50b9a) (w 0x4fc2628199122d 0x95449d41998b9a 0x6640cd87d70602 0x62409883950b9a)))) (q (q (q (w 0x3fe1ca80ff0333 0x1d341268d630b0d 0x190c3bc876f0daa 0x21c448785990442) (w 0x88406586428337 0x21da065c93b0b32 0x1f5c00180cb04aa 0x7fc07f819b0006)) (q (w 0xe540cc8a7d0af6 0x4fc26285b10262 0x2a065c18902ae 0x62409887d70082) (w 0x2ac48b400b8006 0x5a4005813f098a 0x229c00188b48017 0x3fe09f800b098a))) (q (q (w 0x1043218be91079 0x26a44a784e9122e 0x62426280ff05ce 0xe542d8813f093a) (w 0x2ac45a40418c72 0x2e346800b0082 0x1bc1218bff07d1 0x53c02c81650aee)) (q (w 0x6340ab815306d2 0x3fc07883950b62 0x2b4c30240418016 0x245c06c80411042) (w 0x4fc26281310fae 0x2e055800b01fe 0x3e2020c0910245 0x2c57582dd020a))))) (q (q (q (q (w 0x130c161804480b3 0x24600681c2808b 0x46c0ae80f103b5 0x24432187790d76) (w 0x2ae26180450f76 0x116440281e50ac5 0xf6c1eb812514c6 0x128c078838b02ba)) (q (w 0x21fa07fc86d094a 0x18fc43380ff09fa 0x1aec26184c10746 0x190c3bb871b0ef2) (w 0x3402287bb0122 0x256443340458156 0x144429b88050c7e 0x25dc31b8881008a))) (q (q (w 0x11604886430ede 0x742048c63f10cd 0x2dcc5b24045808a 0x70c43840ab8c86) (w 0xb8c0ea40ff85c6 0xb8c31f88708247 0x21fc2bf81cc827f 0x4fe09f82e310e2)) (q (w 0x1f8443c80810121 0x3fc1718871027e 0x11443981231102 0x2405a88768123) (w 0x1b8c31f863b0746 0xe2c1158bd3031e 0x131c43f8285019a 0x1dbc3a687790e02)))) (q (q (q (w 0xcf432b8da30e36 0x1ddc3a3813f0fc2 0x21e432181cf100a 0x21a4022887310da) (w 0xb8c43880910f76 0x3fc171887103a6 0xc52004c86f02d6 0x1d2022c31300ae)) (q (w 0x14ec65d40758b46 0x2d61558a408123 0x169416d83a91411 0x124c31786330bbe) (w 0x4e44c487a10cd6 0x4cc16882e105be 0x1dbc3a685a30006 0xea407440ff80e6))) (q (q (w 0x204416d86670a7a 0xd6c1ac80631212 0xdf403985a30006 0x1cc3bc870101fe) (w 0x9b404387c681d3 0x21e48480e10416 0x18c1bc83370c6a 0x1c043b780030b52)) (q (w 0x2ae207fc6430ef2 0x176410241238cd6 0x2424333853d0c9e 0x177c3338a92827f) (w 0xd441ad823d1212 0x4e4335814c829f 0xf342cb859d05b6 0x4444e541578006))))))))) (q (q (q (q (q (q (q (q (w 0x28ec021803d00ca 0x82c180826d1022 0x1e8431a890900e2 0x16a40a6890505ca) (w 0x21a01ec2d10006 0xf41bd8667066e 0xc2d4806301fe 0x190c3bc87010ede)) (q (w 0x1dbc001814e807b 0x89409f40438c86 0x1f1c09181e3120a 0x2dc463283370236) (w 0x21ac408804306f6 0x257401e82db0752 0x1de43b787010d22 0x3a400481570c86))) (q (q (w 0xf609983cd0006 0x10e3eb80030f8d 0x19d2031c3050011 0x402043c11f0252) (w 0x5746d1807b15ea 0x3a635c874702c6 0x23e207fc46f0e29 0x229a080c66b10b2)) (q (w 0x2432088c00104b2 0x9a4004411f8202 0x4a610580088247 0x23a207ec0fd042d) (w 0x249c45488fb0196 0x2560db80948197 0x228a049c0930011 0x22099c8ab0262)))) (q (q (q (w 0x47c48a413f84ca 0x10540f5414d8b3a 0x55e68e876e829f 0x5963f780030fd9) (w 0x1c9a0b4c6371045 0xb4321416b8616 0x16c4067402d8a42 0x1ab445c40cf891a)) (q (w 0x229c00188a48313 0x60e2848182831b 0x66629785350819 0xe6c0cc832901f5) (w 0x5641868b630986 0x666006873681f7 0x2d8c07c8c450e79 0x18fc07d876c8337))) (q (q (w 0x4343bc83a30d76 0x2143bd838b0166 0x169401285b30012 0x1ca407c83870336) (w 0x3ee39387370332 0x3ee07d81150eb9 0x4562c7819b0e4d 0x9ec011833d000d)) (q (w 0x1d1c11d841d066e 0xe9c07887010e36 0x4346f387790eee 0x18dc042873f00e6) (w 0x4ac012877b0012 0x1ca442f80dd1a86 0x1c9c08a873702a6 0x2d8c1c380fb0f02))))) (q (q (q (q (w 0xe0439180f90716 0x940a88726804b 0xc3ae40dd8e7a 0x3ee39e8025050a) (w 0x35d2086c0030e79 0x4560c08de7134e 0x45608a816b0011 0x1cfc31f80810ed9)) (q (w 0x452095c7230c6e 0x1df41fe84090806 0x9407c80dd01f6 0x1e0208ac10d0e7a) (w 0x3ec3be8c930256 0x4343ae808d0046 0x1c9a011c0250e7a 0x12a4011858f0092))) (q (q (w 0xff4201811501e2 0x374086875d1926 0x8e07c80250e7a 0x31da012c48d030d) (w 0x79404840498a86 0x376005820c8123 0x472025c4cd0095 0x7740bf40fb8006)) (q (w 0x2862cc80a0821b 0x2208ac2ef0011 0x16a4004411d8b66 0x5462da80088257) (w 0x220a9c2e90011 0x29c00440a38146 0x2a60548008814f 0x2204fc09f0011)))) (q (q (q (w 0x23c004409b8136 0x25e04b8008811f 0x220b5c2090011 0x8b4004417f84ae) (w 0x6661178008830f 0x220cdc2310011 0x8cc00441b7840e 0x70e12780088383)) (q (w 0x220e3c25f0011 0x8c39b400984c6 0x12b401e817c8047 0x61c15f831c82fb) (w 0x23e429b8810839b 0x74e00188e483a3 0x7c20bcc0a302f1 0x28e0bb81750146))) (q (q (w 0x4961b2812503b1 0x9020bbc39d0509 0x85a085c10b02d6 0x27c0bd416b8252) (w 0x48c11f813e82f7 0xd742f5865c83ab 0x24c4005825283af 0x74010802283b3)) (q (w 0x14d446d4017802e 0x4740948c44803b 0x24ec51788b48043 0x2bc08a82a883b7) (w 0x36dc1fc40af836e 0x3de14480f6822b 0x144c149835300d1 0x26b46b28419164a)))))) (q (q (q (q (q (w 0x7241728beb01fe 0x11ac31b88f90056 0x1d9c47288ff120a 0x1c044ae871b0e8e) (w 0x1de43b787770eea 0xc34002855d0c86 0xae47d815912d2 0x195c31b810911f1)) (q (w 0x1f1c321876f12ba 0xac4b4855d11ca 0xcdc04482c88057 0x1cd42e6808b09d2) (w 0x165c47e8665023a 0x239447f802b120e 0x70c000402b91f6 0x23e401e896880d3))) (q (q (w 0xac4728637120e 0x2262ec80ae8057 0x8a008c1e90021 0x5600f80150036) (w 0xc1c09f819903a9 0x4a431c80a90386 0x20fc01588fd02a2 0x160406980088037)) (q (w 0x2fe454e821b0746 0x9c0b0800f00de 0x1a440968d2112ca 0x1dbc4ae87790d76) (w 0x164432187750ece 0x22f44b4812902a2 0x135c3e388fd032e 0x18dc47c802b0036)))) (q (q (q (w 0x4200dc8ff120a 0x4626a80a90386 0xdfc00fc3370475 0x2fe410d800905a2) (w 0x584078800f00de 0x1a443808965004e 0x4b409487790d76 0x190c3b7895d1a42)) (q (w 0x22f40a889690b22 0x443e38197120a 0x23e4015801b11fa 0x852004c8ff0c6e) (w 0x48c1688b25066e 0x24142c881510252 0x70c01580a911fe 0x2544c5400f91fa))) (q (q (w 0xc52008c4d503c6 0x4b469081b306ae 0x257404ac9690037 0x1dbc38086910d76) (w 0x3c3e386430ef2 0x24142c880090fda 0x23e447f88bd1202 0x37448340098c6e)) (q (w 0x4fc03581d4801f 0x23f441f800e80d7 0x1552004c02b0012 0x68c158845f0a32) (w 0x94501400f9462 0x23944d0881100a2 0x22015c03d10d6 0x2bd40d940098c6a))))) (q (q (q (q (w 0x88c03a40518db6 0x2be2eb877e80eb 0xa1a069c6670571 0x24b4043815b0d86) (w 0xa5420c8cc8810f 0x19ec2358c010392 0x337c5fc802914aa 0xb841108d21037a)) (q (w 0x25743bc86d50d22 0x1d9c3bb871b0ede 0x3142cf86430eea 0x1d9c1d78639114a) (w 0x190c3bb87470eea 0x23ec0ac89070b3e 0x22f4482863711f2 0x8a2014c0091202))) (q (q (w 0x574660833701e2 0x1de435d82e1164a 0x190c31c88a5025a 0x24142cf80290f8e) (w 0xa631b88f90012 0x119c57c870f15f5 0xac45240ff88be 0x153431b88f90c72)) (q (w 0x190c3bc86910cce 0x24482859f0052 0x18d404a88fe8057 0xac3e380d30fda) (w 0x1c0434886bb12ba 0x240432187790ede 0x18dc47c859f117a 0x244828029120e)))) (q (q (q (w 0x2c740c580168053 0xa8466e8b13066a 0x199461e82ad02da 0x30144088029002a) (w 0x23e4321876f12d2 0x23f2015c9070c6e 0x241c014801501ba 0xac2888c0111ca)) (q (w 0x18dc47c86430ede 0x312014c63511fe 0x2600480290b32 0xa6047809b01f1) (w 0xc5a015c4f5002d 0x87c489407d80fa 0xbc195828d056a 0x2bf454b81e706fa))) (q (q (w 0xbe6f385a305c2 0x23e3eb8a590f89 0x2562e18c4f0025 0x7ea04dc51f0359) (w 0x14fc00b40c58566 0x376166891c81a7 0x5a044c34b0111 0x19ac09d8149003a)) (q (w 0x3e60f68178803b 0x6fa084c2211279 0xa0a09dc52f0a6a 0x541504149802a) (w 0x5b600a816c82f3 0x2e020c5c01504ed 0x5471a4197802a 0x17e00a805e835b))))))) (q (q (q (q (q (q (w 0x2c4a030c01500c1 0x4ec00e4015802a 0x35b200ec4c309fa 0x6ce0a88393053a) (w 0x2ea0dbc63f1145 0xdb406340bb804a 0x1de03b8680818f 0x37c20d6c5090359)) (q (w 0x364418c41bf88fe 0xd617085e1006a 0x1065558041002d 0x1efa0e4c479002d) (w 0x2c49941e98266 0x2c3e641ed91ee 0x1407441ef8f8a 0x1140d040e9861a))) (q (q (w 0x686144844a808b 0x1fba0f8c2db1275 0xb520fdc7fd0006 0x313c4a342058c76) (w 0x92a103c5c30026 0x22da0adc15b0762 0xa6a104c8a70c6e 0x13f40c8801d17b6)) (q (w 0x5361e6814d1926 0x204a04ec09d129d 0x474622416982d2 0xb141d6824a823b) (w 0x1b7c36d870b0d02 0x2cc3bb871b0b2e 0x244431b89468417 0x6360c688b4841b)))) (q (q (q (w 0xcf45d980b10dc5 0x141401540b19b46 0x24ec06e87f48057 0x5740278de481bb) (w 0x13e32187790d76 0x23fa03cc0790469 0x23b40f8892915d6 0x24cc31b890c8423)) (q (w 0x7c400688fe8427 0x18dc4a6421991da 0x6ac05d421f922a 0x6ae24281c88177) (w 0x2442009c1fd0025 0x2448441c983fa 0x13c090807683fb 0x2452027c15d02c6))) (q (q (w 0x74c47340778202 0x249c00689088243 0xa3a0b1c63711ee 0x150c06941d383b2) (w 0x239c31b88f681a7 0x1ffc31b87ee83b3 0x1240a580228447 0xac1cb818b0a86)) (q (w 0x131459c84a709ea 0x5c408f89168297 0x64e0c988a4844b 0x63a0a5ca590295) (w 0x4c440b4227877e 0x4c4499422b901e 0xbec3fa422d91ee 0x28b2117cab70fca))))) (q (q (q (q (w 0xe8c0c7822b0a42 0x8441ad82210ea6 0xac263810f0266 0x1a099c033019a) (w 0x25419e80b11c06 0x1c044bb874716c2 0x1de43b7877708c6 0x8bc09986430592)) (q (w 0x15fc256815907ee 0x334015843309d2 0x5e2003cab70066 0x1ec411d864901ca) (w 0xb2413c845908da 0x1c116803b1692 0xac27484c7021e 0x2adc31b8033019a))) (q (q (w 0x4c42e6863b0042 0x85a01dc03302ee 0x39608781290386 0x22a449382fb1239) (w 0x4c431d803b156e 0xcc07286370586 0x8b4075894c8077 0x18dc06684e9000e)) (q (w 0x17840504177956e 0x22a44938923123a 0xb0c098803b02ee 0x18dc019863b01ca) (w 0x168c17d403b8c7e 0xac16881be81cb 0x1bc13e82510a12 0x1be0f0810f02e6)))) (q (q (q (w 0x282c037849b0ca5 0x1b40ff82670736 0x7c4097821d14fa 0x6440987a301ca) (w 0x7240ac83f7039e 0x1c042e68225031a 0x96432187790daa 0x4c409085a30002)) (q (w 0xec019800300d2 0xac6d888128033 0x22c39a82ff02f2 0x6448c8665017e) (w 0x1a409881210b46 0xc0008259031a 0x30d200cc03b0066 0x7d4296406d84f6))) (q (q (w 0x2ff4164871d09be 0x28e403687ef1b2a 0x1d9c61982950b92 0x190c3bc87750e02) (w 0xb8409085a308d6 0xaf2037c003122a 0x640378171026a 0x1a40008259031a)) (q (w 0x4c401980030392 0xa3c04040018076 0x18fc3fe863b116a 0x1f5c0058aeb0226) (w 0x245c04e89430002 0x165c00f80c88033 0x2741ad801911ea 0x44c3fe401f8252)))))) (q (q (q (q (q (w 0x94c49d8081003e 0x250c00087d70c76 0x7e00c809d122e 0x168c07880ed0191) (w 0xd6c00f8de71982 0x27400087d7061a 0x245c05e801911ea 0xd6c4b380828033)) (q (w 0x2cc02a876e803f 0xce25681f111ea 0x2c32185591295 0x18f40f8803303a6) (w 0x1f5c28d87dd031a 0xce00c84ad0002 0x80401dc63503e1 0x12b400087d700ab))) (q (q (w 0x23d4019894f0032 0x18e40c6406f8016 0x64256806f0107 0x286a037c033129e) (w 0x14c47a808b82a2 0x1bc4a585910c86 0x4a400087d70032 0x38ac3968ca080a7)) (q (w 0x37dc26d88f50546 0x1534094805303e2 0x4b4037894b095a 0x14e00087d70032) (w 0x9bc0de80ff01ed 0x61400781ff06ae 0xdf4163802714ce 0x25743a387670482)))) (q (q (q (w 0x1c0434886bb0daa 0x1dbc3bb877501e2 0x190c08b8ca10ef2 0x167c1708cc1066e) (w 0xc340968053055e 0x43eb894311ba 0x20c037894b0032 0x642568033129e)) (q (w 0xc5458381ae801f 0x1a4435d8a390396 0x190c06487790e02 0x18ec0e9401986b6) (w 0x9c00c80da804f 0x55400687fd11ea 0x23743eb8917013a 0x3c49280011286))) (q (q (w 0x309c1e98160804f 0xc5432186ed1486 0x2c47a80e10ede 0x9c096835b12c2) (w 0x2e2019c0010fae 0x1dbc62540538b22 0x7c46fb80e111ea 0x12b4019894b00a6)) (q (w 0x43eb8027025a 0x15447a40338252 0x1f5c01384ad0016 0x14e019894f0002) (w 0x20840fd80bb11e9 0x25745ec801b052e 0x1dbc38086910d76 0x23742c886430ef2))))) (q (q (q (q (w 0x253c25689251286 0x14c4a5801b8076 0x43eb8033129e 0xce01384ad001e) (w 0x1cc31a82990edd 0x9c00588f503b6 0xcc18680010fae 0x14e2cf82028077)) (q (w 0x252c029801b129d 0x12b400780330076 0x3e00087d7004e 0xdec65081c10ded) (w 0x5ac19b80f101b2 0x1de4380817f00c6 0x63431e81d30c86 0x1f5c01384ad001e))) (q (q (w 0xc40ad401b8002 0x7dc6f383a902c2 0x1c6c3bc86bb010a 0xd2018c6430eee) (w 0x1784149861b17c2 0x2bf434c82e10632 0xc447a800b1296 0x1d344bb87670036)) (q (w 0x1de43b787750e02 0x18f40f881d30c86 0x9c256800f031a 0x3e46e80010fae) (w 0x5441dd809707d5 0x6e1ca8059098a 0x160a013c35b02ad 0x1a443a783151742)))) (q (q (q (w 0x1f3a019c7890f06 0x18dc3ec80270c76 0x1f5462580030f92 0x1f2400d87c50042) (w 0xd6000800f0006 0xd401dc63f0f7d 0x3c00180010f92 0x14e010800e806b)) (q (w 0x23b402ac0270c85 0xc0ec863b0aba 0x3c029801b11e6 0xbd400f87fa80df) (w 0x25dc04a854d0ce2 0x20e00186430ede 0x1fd202dc67100b5 0x5543fd863b004e))) (q (q (w 0x25400c808300b6 0xc321876f12ee 0x16e18680050c6e 0xda041c63b18bd) (w 0x10ec16b82bb0e16 0x25e0d182b103ea 0x19c426f82f50446 0x1534715846b17fa)) (q (w 0x1de4380830d000a 0x1d9c3bb87470e36 0x87c10686430eea 0x79405a409d8006) (w 0x1f43d88067006e 0x88c05b8da90982 0x18ec29b80f1048e 0x21440c881550986)))))))) (q (q (q (q (q (q (w 0x2f640b4809d124e 0xc02d820d043e 0xc34002801b0c6e 0x1de435d86910e02) (w 0x3c01080830c86 0x380201bc03500de 0x1f9416b80b11c06 0x19c42aa82f503e6)) (q (w 0x22cc002854d08d6 0x1ddc3a387790e02 0x119426e807880cf 0x2a7c1eb8e1118ce) (w 0x81403d83a30782 0x8c08d8de50982 0x41409d838b02ba 0x13f42618c9301e2))) (q (q (w 0x19c45488510322 0xc10480050c6e 0x1dbc4bb87790d76 0x22cc62587770e36) (w 0x18fc451819d00df 0x6c01b80130042 0x48200dc035001e 0x3c00d81290116)) (q (w 0xa9404b87ee806f 0x38ac26d855509be 0xc460854d08d6 0x1de4380859d079a) (w 0x1d9c3bb87470e36 0x37a03ccc4b0eea 0xa42af81530186 0x77c081810d054a)))) (q (q (q (w 0x44c13d82f5035a 0x6417581650f46 0x1de4380859d1182 0xa600189151896) (w 0x46400b80910f45 0x199c057833700ca 0x4d401489191402 0x2f6440980791216)) (q (w 0x312c3bc86910e02 0xdc0298003122a 0x72401a800f0002 0x4a404540178036) (w 0x32437b8ca08053 0xa40908597006f 0xcdc0bc80f1030e 0x5fc031816b03e2))) (q (q (w 0x6c00b818d0c7a 0x1d8a00bc00f006a 0x11c42f083650a42 0x2b543c587cf0f6a) (w 0x1042cf863b0092 0x13143ea87cb0056 0x34221839500b2 0x1f643e281ef011e)) (q (w 0x6e31b800f0002 0x20466081c50fd5 0x2adc014c8ef061a 0x2c0f680cb0c76) (w 0xd61868637003a 0x1040248b4f0f1d 0x16426280f10056 0x2bac52c8443072a))))) (q (q (q (q (w 0x12401481d88093 0x1de434886bb17b2 0x24e2014c0030c86 0x1262cf85990c76) (w 0x1e92014c0350052 0x1314078804100fe 0x2bac52c839500b2 0x18ec10c4053801a)) (q (w 0x23cc4748643004e 0x124014816300a6 0x3c000801b006a 0x18fc0f4401b802e) (w 0x22cc0dd8798804f 0x13a431f804100a6 0x164262804901e2 0x2bac52c8443072a))) (q (q (w 0x6c01381b70016 0x7aa00dc00f002e 0xabc18c84670342 0xb8409b89f716c2) (w 0x1dbc4bb87790e02 0x178432187750ece 0x18ec07287ce804f 0x6c01d86370fb2)) (q (w 0x1fd2014c001002e 0x3bc0e280870442 0x2546608de7165e 0x1aec1e681890006) (w 0x1dbc4bb87790daa 0xd618685a30c86 0x6246f38087165d 0x1de436a86bb079a)))) (q (q (q (w 0x88401dc5a30c86 0x32201ac035127a 0x2c43978e03034a 0x1ddc3a383cd0312) (w 0x190c3bc870116c2 0x7143f240418b46 0x4c020863f1982 0x6c014863b006a)) (q (w 0x400780170c6e 0x431d80350de2 0x6c0148637001e 0x18fc0374013802e) (w 0x33040e287f0806b 0xf340c485a30032 0x1d6c0f34049861a 0x17f40ff856f17de))) (q (q (w 0x65c11d838b1c22 0x142413d808d1b0a 0x82a029c5cd0b46 0x1fc43c8872f0da6) (w 0x58407880e300a6 0xf340c480851bce 0x1de436a86bb0e02 0x168c32187770e36)) (q (w 0x18ec48e8637124e 0x249c48e81d7003a 0x4c103801d0c76 0xa4321876f12ee) (w 0x18dc00b801b0b46 0x37200ec00f0006 0x55431d87fb1a3a 0x6241ad80190092)))))) (q (q (w 0x1dbc4bb8207079a 0xc31b85a30c86 0x6c014800f0002 0x4e00e8013002e) (w 0x81c00985a30069 0xa4321876f12ee 0x18dc00b801b0b46 0x4e00e800f0006)) (q (w 0x18ec2d081090411 0x4c10f82e10c7e 0x190c3bc86d5003a 0x18dc00d85a30052) (w 0x4e00b800f0006 0xc020806d0fdd 0x4842e681c9002e 0x6e009800b001e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15369674905),(1,16980287575),(2,1491011),(3,4665486587439456322873815137525801),(4,2089172),(5,132506520821961),(6,123709488275657),(7,16913309909),(8,72543851117035610623385736),(9,15369691349),(10,9445881516149313994911),(11,15369674792),(12,314468810349957943889466990617),(13,1085493418572898401),(15,7748194939520982170822266230997017),(16,139104396025896),(17,9798992004),(18,123709689569481),(19,4685981958661636628521),(21,139103053717710),(22,4685950433463842127903),(23,435610613386820025686715618299845336514566),(24,31435871731112846895161369),(25,7768712588865959335808663523147831),(27,55617339958258636507258900),(28,7822324780602778640409),(29,328793012119584793),(30,9335065928866774720567),(31,66800826099900788803485832),(33,10201260056),(34,51509735024641985656579100647662878759),(35,963886877012910105),(37,8855405539813737365657),(38,954863736585379972),(39,1002816060465845663495249625105),(40,29233155004771096109304498785639799589104949182468),(42,572019282063188023),(45,42041703677381437760034052051189432345),(46,76472380082117534414200857),(47,132503634845841),(48,594281345004101860834147901636),(49,125906699345960),(51,4204036238849517808078670110794908640372924470),(52,1031441972680376360),(53,574473698805677192465142054952),(56,1860056470931300383),(57,25233530921),(58,10920936402533069692935),(59,9335083949321121300566),(64,38387305950935793973567513),(68,9335083920729994043432),(70,139102516707485),(73,84121834545192),(74,210015244607574),(76,70126220906302428157190279),(77,4685981954811802279998),(79,84121834528808),(80,572017632728244265),(81,4543794596931363035288839541391400),(82,69825498677279),(83,110510650499112),(84,110511187370024),(85,3837359656632179695633),(86,21103644608692004916113428338297774105),(98,33854018585804027250221100),(99,68009715129624356646543510),(100,6979829820),(102,120960709206169),(103,9335137999664482885833),(104,57178765729809),(105,122609976574111),(107,520009945263137000742454331033440418644012),(114,572013782424281129),(115,117660026126422),(116,8701468188776658315394179276152852),(117,508963939007823945),(124,68010047175509187746734120),(125,9334957794646961872921),(126,101166076862611),(128,9335137994716412035158),(130,14295408787),(131,3210012722242150252575),(133,846777895284154408),(135,14295441557),(136,1031441972680376374),(137,14295474325),(138,279806488733480985624857493553),(142,1139543212245155880),(143,1139543211977130070),(144,139102583849032),(145,8560118009300698333224),(146,572017629506822169),(147,139103322153113),(148,15369281576),(149,128108608659496),(151,132506655170733),(153,38219666124298584960765765265476091945),(154,1139532216122646624),(155,210015244632123),(156,139104327958615),(159,8560118003803140194344),(162,1867863),(164,12483674284),(165,9335020892328396316820),(166,76473450434695844497899593),(167,490936893496999980),(168,128108474212392),(175,963870386418819095),(179,572010482681241625),(181,125906430623784),(182,1153060609002520750),(183,2064408),(184,15034138720),(188,16980091054),(189,65288783381669163501133864),(190,1139463488121937975),(191,12416639016),(192,125350097264665),(193,139103053660317),(195,100617059360808),(197,981902929958609095),(198,14362787894),(201,11806871070360338423849),(202,8449622213886123122823),(204,96218475716648),(205,127005338427432),(207,1139543212245655772),(208,13577312605488242204717),(211,139103322218702),(212,103911432978473),(213,119860794826897),(216,1139542661952815261),(217,633901773121787002035570278440),(220,102815344337044),(225,12416393256),(226,139102516609181),(227,6789194543930004275240),(228,1753195),(229,1396185707164606511),(230,6789226075175448133672),(232,1013432525932642334),(234,574473698252265853157117050920),(243,10920801280799883427865),(248,15436791910),(252,170982581846071),(254,1736830),(263,1153060609002873019),(265,15301853270),(266,12617973924),(275,8523368657784717697177),(276,12617973908),(284,34156213156237182746738736),(285,12617810068),(292,8449622216635707891860),(309,468430992404308041),(313,8855446084306689687696),(317,16980091037),(319,140754468700317),(322,118211795779737),(325,62569327548896197049720968),(328,140754468348077),(342,140204713058477),(343,7583793193),(347,68916889244802979571433629),(353,1139534415213011097),(356,57181114957904),(357,139103656788055),(361,10268876934),(364,68916741616798395924660372),(365,139103657705574),(366,118211795820677),(377,1139543212245655709),(378,140754468642973),(380,125906363555973),(381,572014334193360937),(382,139100503122073),(388,1139511871801630873),(391,127558718398597),(396,111225861386506744732450857),(406,1031448024424554697),(473,262463237855234218180017823750),(507,548888),(686,131956832010345),(756,572019282062794793),(840,3547447),(861,3547417),(874,3547433),(879,1819512527466643500),(896,3547457),(919,175924880678941),(920,572019281391706153),(922,1148557009375502556),(931,3514721),(936,9335137994716411928752),(937,3837386676580274069545),(947,3481969),(968,1261030437598470149),(1006,572010484828921881),(1054,1585336894333091927),(1091,65289410566464070132859025),(1119,1860180168674123855),(1131,125357748265065),(1199,3383607),(1201,7969880750134456926341),(1211,3383679),(1213,954847243776589854),(1215,69824827285535),(1220,15906537584),(1232,119307280056392),(1234,13577312605488175251504),(1238,13577312605488242302993),(1241,8191327264457543114887),(1271,69824827228191),(1280,1148557008301629628),(1294,38387195238940657974698025),(1302,572008833883758630),(1304,1585320401255981085),(1307,1139531116677685405),(1308,175930383720496),(1324,1139528917520589001),(1331,1261038134985170951),(1346,508960090381336593),(1373,1080990368634232943),(1387,71939277553794800009076881),(1406,175929444237353),(1410,572010485298987070),(1411,1396149973036507155),(1412,3088681),(1431,1261048030589820950),(1456,175930383654953),(1459,15302582326),(1470,1720444883154100286),(1482,69825297104944),(1489,8412688192242478907524),(1521,4685968444013859700798),(1549,1031448024491663561),(1563,131956697792617),(1565,175926021529617),(1573,25233858633),(1575,210015244632119),(1579,1720444884228038711),(1625,274853518764904977228000968708),(1632,101717040627753),(1638,32989040074774),(1676,1697926885419704361),(1709,933476915841682148304714448951),(1737,1261055727171215367),(1766,126459139653737),(1779,40134926082068),(1813,62128917282889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696278 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2cbc31c801502bd 0x1cd433282ad0056 0x1de435d801b1232 0x5c005812100e6) (w 0x3c00180130f92 0xb8451c400b8002 0x1de43808003122a 0x2c48a859f0c86)) (q (w 0x3c0018013002e 0x18f401381f0802b 0x5c00589150b3e 0x6e00780030026) (w 0x4c00d80150319 0xd5c3c88050802b 0xdf43f7832b0676 0xb840e282af14ce))) (q (q (w 0x1aec38088c11982 0x1f242cf86430ef2 0x24540e4830d0006 0xc00080170016) (w 0x39a005c013001e 0x54005818d0006 0x7c2005c013001e 0x315c01280610b4e)) (q (w 0x25dc1ca832d099e 0x28e400c86f90242 0xb8408088c10392 0x7143f780770b3e) (w 0x242c00b830d1982 0xc00987c90016 0x280200ac001001e 0x167c00a89190352)))) (q (q (q (w 0xc005890b00ee 0x5600b8013001e 0x7fc3218b0903cd 0x9ec124823b0242) (w 0xc03b859f0226 0x1b5403a802e8037 0x379c3bc80f30e02 0xb8446081210c86)) (q (w 0x6c3f78c1b0b3e 0x540c6863d03e2 0x242c09a807705c2 0x4c3e481c90016) (w 0x3c0018001002e 0xe03487c88003 0x1f22005c1b90291 0x70c3e3400f8222))) (q (q (w 0x27c0ea40138002 0x840b740158046 0x130406a8272802f 0x1ac091814707da) (w 0x2a402581b3002a 0x4a407e863b02a2 0x5e410a401b899a 0x76049813f0332)) (q (w 0x42c09f819b02f1 0x740118015013e 0xce408a401d81fa 0x8e4064851509da) (w 0xd6c5f1809b0592 0x22943f68abb08d6 0x1448088e5120a 0x44848001004b))))) (q (q (q (q (w 0x6c00e858f0256 0x4c094816f0612 0x153400b86710006 0x5e095801c8027) (w 0x1f1c00186370025 0x39447f40038002 0x2042009c90911ca 0x144429084c10286)) (q (w 0x8843a983a3145a 0x242447f835b0b32 0x229431d84cd0002 0x18ec009401b8002) (w 0x400d88a50002 0x6e27480a48027 0x23e431b80130005 0xe00087c70002))) (q (q (w 0x4e0008021120d 0x190c68c8d5b0595 0x9145ca402186b6 0x146c2d88021145a) (w 0x9e000890706b6 0x168c16585a50041 0x241c01388e5143a 0x7f400088a50002)) (q (w 0x8600180010026 0x163c09581510049 0x4483801d0612 0x2448481c30252) (w 0x1cc409c401d8002 0x242428d8001120e 0xc010801d114a 0xc02180010012)))) (q (q (q (w 0x243ee89088007 0x9ec329401d914a 0x9631d88fe8043 0x9e3f680810b32) (w 0x262448389010042 0x400489090c16 0x1c0456b81928043 0x177c3bc83a311ca)) (q (w 0x28432187530076 0x18ec47f85990442 0x2c1428881671022 0x4c47c802109d2) (w 0x24484835b003a 0x9a014c0030002 0x241c01080290306 0x2447c89091202))) (q (q (w 0xc000801d0026 0x92010c001114a 0x9e3f680810b22 0x24042a6867104fe) (w 0x244848907120a 0xb0400540298002 0x2b5c060828b007e 0x2240ee818b0356)) (q (w 0x4a451b81b10a16 0x1e842888027014e 0x38ac5428b0511ca 0x2414480802909d2) (w 0x59c408890706b6 0x2e00080091212 0x2c013c59f0bd1 0x2447c8909120a)))))) (q (q (q (q (q (w 0x7401088a50002 0xbea001c0010006 0x7f4009800b8b32 0xf4472401d8002) (w 0x17dc31d80cf023e 0x5bc335820f0292 0x7447f812f0002 0xc000890511f6)) (q (w 0x5440ca8014803b 0x5609481c301fa 0x5e09481c3002d 0x86000800311f5) (w 0x1d4414882c10291 0xa6335820f019e 0x2e00580010049 0x2c012c00103f9))) (q (q (w 0xf402e400b8026 0x400489090202 0x740108001120e 0x229400089050016) (w 0x3e43d040098002 0x1d9c18a89ad0236 0x315c3c487850d22 0x542ae8abb11ca)) (q (w 0x84265860b11fe 0x41ad80090386 0x5bc00087c7002e 0x315c0e880328017) (w 0x12b42f08591024a 0x426488ff06b6 0x2e00580210012 0x182c2ae80550011)))) (q (q (q (w 0x447f800b0012 0x2aec050400b8c76 0x4305801391fe 0x2e31d800b0012) (w 0x2044168821b020d 0xd6c0088123027e 0x4a43e381c30152 0x4472815111f2)) (q (w 0x447c88e50072 0x2c01080090c16 0x221c04c82d28023 0x30ec3d08015891e) (w 0x1be44bf881112f6 0x23e407d87c706b6 0x5406887a0802f 0x5c038881112f6))) (q (q (w 0x1f1c2d389a1061e 0x241c07d835b0026 0x167c010860b0006 0x2c47c80110012) (w 0x23e2004c00111ca 0x241a005c0010016 0xc000800b02fa 0x447c40038012)) (q (w 0xe00180248013 0xe00180011149 0x4482811d120d 0x18fc001400b8252) (w 0xbe407e80228023 0x4e001817f0252 0x13404981cd038d 0x4a400082f90026))))) (q (q (q (q (w 0x4e001818702fe 0x164400980370f8d 0x18c19b8179030e 0x2c0bf816b01e2) (w 0x4001863d11fe 0x53a005c001120e 0x4dc4d283190342 0x25dc3b38afd16c2)) (q (w 0x1de43b787750e02 0x1784005859505c2 0x7f42cc802c8027 0x448382db1202) (w 0xc1fb800b0c7a 0x239200ac01102e2 0x1664294802904d6 0x241c16d890503fa))) (q (q (w 0x44007863d0002 0x2c00a8003061a 0x444f7800e802b 0x541708003061a) (w 0x4402380250016 0x3e00081fd0002 0x35a004c0110011 0x25dc28d88bf1462)) (q (w 0x5b406381a68023 0x19ac1078003033e 0x1cbc00888fb03c6 0x1ddc380874716c2) (w 0x1fb432187790ede 0x2414480800905fa 0x18f447f800b0b32 0x400788110282)))) (q (q (q (w 0x1f1c0fe89070006 0x1fb2007c3f70002 0x194c19b827b015a 0x22f4480883d09d2) (w 0x166432187770e8e 0xc31e800111fe 0xecc02740118016 0x4dc1bf87a10dbe)) (q (w 0x177c168805f0e5e 0x33c3a887ed041e 0x4447d82f30cd6 0x241448089071312) (w 0x25dc45e803111ca 0x7f43808b610ede 0x190c3bc86bb1b26 0x431e88ff0b32))) (q (q (w 0x2c00780030012 0x165432180130013 0x18f400088ff03fa 0x6004800b0006) (w 0x440b801b0199 0x448680010f9a 0x447e80011236 0x40b388aa8007)) (q (w 0x2e00088168013 0xc0008009102d 0x8a001c0011236 0x3e16e84c51366) (w 0x1a008c0011261 0x70c0a5802b044e 0x1f3408780cd098e 0x2e8a003c0010022))))))) (q (q (q (q (q (w 0x131c0a1896305b2 0x4e000810f050a 0x23f400080070f9a 0x448640078002) (w 0x34c0074007800e 0x440a58a59020a 0x23ac05587a6801f 0x18ec6e640158002)) (q (w 0x41c5800f002a 0x9ec04682b703ba 0x56000800f0a12 0x25dc04a80810fe5) (w 0x5e00086430ede 0xd6c0e580450625 0x1e245be80c48037 0xce400d869103f2))) (q (q (w 0xd6c51c837b0512 0x32ca00dc0011256 0xc5462780f500ae 0x25dc0748b070626) (w 0x6c37c86ff12be 0x1fcc2be892b11d6 0x4400a80171b9a 0x40c0835b001e)) (q (w 0x1c00080051156 0x243400088fd0006 0x18fc000891b0002 0x28a001c001121a) (w 0x333440740058386 0x8c19b82dd1146 0x46c0a3813d0452 0x4c263810f000a)))) (q (q (q (w 0x6d411440078386 0x6d40bd401182ea 0x51c09e82290046 0x131c066810f0022) (w 0x3ac00380118386 0x4f401182dd186e 0x4c0088005028e 0x33426381c309d2)) (q (w 0x16000860b021e 0x4ca003c0010f99 0x1c002863b0b3e 0x13a42cf80eb0006) (w 0xc00380cd000a 0x400788ea800b 0x22d2004c0090016 0x25dc04a801f00ce))) (q (q (w 0x24625859d0ede 0x182c32b80050302 0x447e80010006 0x448d8001121a) (w 0xe000890d0c7e 0x512002c00111f9 0xe00180098002 0x2e00082c311f9)) (q (w 0x1fcc475814d0031 0x24ac46482f5001a 0x4001890d0cd6 0xc00587cd11fa) (w 0x2e000890d125e 0x2c486800116cd 0x2e00480011262 0x5bc00181270009))))) (q (q (w 0x3447e4005800e 0x23f2001c0010006 0xc46b88eb00b6 0x2c30588ab1262) (w 0x2a001c0050002 0x44558003004e 0x24000890d0c7e 0x40a282128007)) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h60 h64 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3961,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z908 u26 26) u50 50),(R u101 Z1892 101),Z2852⟩,⟨⟨Z159,Z4033,Z159,Z159⟩,(R u85 Z1073 85),Z2048,Z3325⟩,⟨⟨Z491,(R Z4118 u42 42),Z491,Z491⟩,Z1328,Z2369,Z3619⟩,⟨Z645,Z1659,Z2613,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3979 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1933 101),Z2890⟩,⟨⟨Z182,Z4052,Z182,Z182⟩,(R u85 Z1108 85),Z2161,Z3384⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,Z1423,Z2392,Z3665⟩,⟨(R Z694 u16 16),Z1761,Z2666,(R Z3907 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u37 Z1972 37),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z335,Z4083,Z335,Z335⟩,(R u85 Z1159 85),(R Z2218 u105 105),Z3467⟩,⟨⟨Z544,Z4155,Z544,Z544⟩,Z1533,Z2424,Z3758⟩,⟨Z723,Z1809,(R u37 (R u21 Z2710 21) 37),Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z2020,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,(R u32 Z1200 32),(R u101 Z2304 101),Z3525⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1569,Z2482,Z3825⟩,⟨Z808,Z1845,Z2811,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,Z923,(R u101 Z1898 101),Z2858⟩,⟨⟨Z163,(R Z4038 u26 26),Z163,Z163⟩,(R u21 Z1078 21),Z2052,Z3333⟩,⟨⟨Z498,(R Z4123 u42 42),Z498,Z498⟩,(R (R Z1339 u89 89) u122 122),Z2374,Z3635⟩,⟨Z657,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3983 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z959,(R u101 Z1938 101),Z2906⟩,⟨⟨Z187,Z4056,Z187,Z187⟩,Z1128,(R (R Z2168 u105 105) u122 122),Z3417⟩,⟨⟨Z520,(R Z4141 u50 50),Z520,Z520⟩,(R (R Z1445 u96 96) u124 124),Z2401,Z3680⟩,⟨Z699,Z1773,Z2677,Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4001 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1008,(R u101 Z1987 101),Z3200⟩,⟨⟨(R Z349 u69 69),(R Z4087 u50 50),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2254,Z3500⟩,⟨⟨Z550,Z4161,Z550,Z550⟩,Z1545,Z2429,Z3763⟩,⟨Z751,Z1815,Z2753,Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,Z2026,Z3298⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2329,Z3575⟩,⟨Z601,Z1591,Z2486,Z3830⟩,⟨Z816,Z1867,Z2815,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3970 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,(R u37 Z1906 37),Z2866⟩,⟨⟨Z174,(R (R Z4042 u26 26) u50 50),Z174,Z174⟩,(R u21 Z1084 21),Z2056,Z3339⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,(R (R Z1362 u25 25) u28 28),Z2382,Z3649⟩,⟨(R Z668 u69 69),Z1749,(R u60 Z2652 60),Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,Z1957,Z2910⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,(R u21 Z1132 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3428⟩,⟨⟨Z531,(R (R Z4146 u50 50) u62 62),Z531,Z531⟩,(R u85 Z1481 85),Z2411,Z3721⟩,⟨Z706,Z1785,Z2685,Z3917⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u28 28),(R u101 Z1997 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4091,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1182,Z2262,Z3510⟩,⟨Z556,Z1553,(R (R Z2456 u44 44) u64 64),Z3789⟩,⟨Z771,Z1825,Z2792,Z3934⟩⟩,⟨⟨⟨Z149,Z4024,Z149,Z149⟩,(R u85 Z1060 85),Z2031,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1221,Z2356,Z3602⟩,⟨Z612,Z1599,Z2586,Z3860⟩,⟨(R Z827 u96 96),(R u37 Z1873 37),Z2832,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u37 Z1911 37),(R Z2883 u64 64)⟩,⟨⟨Z178,(R Z4046 u26 26),Z178,Z178⟩,(R u85 Z1104 85),Z2061,Z3353⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,(R (R Z1366 u28 28) u59 59),Z2387,Z3656⟩,⟨Z690,Z1754,(R u60 Z2656 60),Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u37 Z1961 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R Z323 u5 5),Z4079,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),(R (R Z2196 u41 41) u59 59),Z3437⟩,⟨⟨Z539,Z4150,Z539,Z539⟩,(R u32 Z1503 32),Z2416,Z3746⟩,⟨Z717,Z1798,(R Z2694 u124 124),Z3921⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z2011,Z3231⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,(R u32 Z1193 32),(R Z2273 u124 124),Z3519⟩,⟨Z565,(R u32 Z1559 32),Z2463,Z3820⟩,⟨Z776,(R Z1840 u44 44),Z2797,Z3939⟩⟩,⟨⟨⟨Z155,Z4028,Z155,Z155⟩,(R u85 Z1065 85),Z2044,Z3319⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4114 u42 42),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R Z1230 u96 96),Z2365,Z3614⟩,⟨Z616,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3864⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z2840,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3962,(R u1 Z6 1),(R u1 Z6 1)⟩,Z920,(R u101 Z1894 101),Z2854⟩,⟨⟨Z160,(R Z4034 u26 26),Z160,Z160⟩,(R u85 (R Z1075 u69 69) 85),Z2049,Z3326⟩,⟨⟨Z492,(R Z4119 u42 42),Z492,Z492⟩,(R (R Z1336 u89 89) u122 122),Z2371,Z3620⟩,⟨Z647,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u49 49) u59 59),Z3883⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R u101 Z1934 101),Z2896⟩,⟨⟨Z184,Z4053,Z184,Z184⟩,(R u85 Z1110 85),(R (R Z2164 u105 105) u122 122),Z3394⟩,⟨⟨Z517,Z4137,Z517,Z517⟩,Z1428,Z2394,Z3666⟩,⟨(R Z695 u16 16),Z1765,(R u60 Z2667 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,Z1983,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z343,Z4084,Z343,Z343⟩,(R u85 Z1166 85),Z2250,Z3488⟩,⟨⟨Z545,(R Z4158 u62 62),Z545,Z545⟩,Z1536,Z2426,Z3760⟩,⟨Z724,Z1811,(R u37 (R u21 Z2716 21) 37),Z3927⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z2022,(R Z3261 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4102,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,(R u101 Z2311 101),Z3543⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1571,Z2483,Z3826⟩,⟨Z810,Z1850,Z2812,(R Z3944 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3967,(R u1 Z11 1),(R u1 Z11 1)⟩,Z924,(R u101 Z1901 101),Z2859⟩,⟨⟨Z164,(R (R Z4039 u26 26) u42 42),Z164,Z164⟩,(R u21 Z1080 21),Z2053,Z3335⟩,⟨⟨Z499,Z4124,Z499,Z499⟩,(R Z1340 u122 122),Z2375,Z3639⟩,⟨Z660,Z1712,(R (R Z2620 u49 49) u59 59),Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,Z962,(R u101 Z1939 101),Z2907⟩,⟨⟨(R Z270 u5 5),(R Z4057 u50 50),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R Z2169 u122 122),Z3418⟩,⟨⟨Z521,(R Z4142 u50 50),Z521,Z521⟩,(R u21 Z1449 21),Z2404,Z3689⟩,⟨Z700,Z1774,Z2679,Z3913⟩⟩,⟨⟨⟨Z87,(R Z4002 u50 50),Z87,Z87⟩,(R Z1011 u28 28),(R u101 Z1988 101),Z3204⟩,⟨⟨Z353,(R Z4088 u50 50),Z353,Z353⟩,(R u85 Z1170 85),Z2256,Z3501⟩,⟨⟨Z551,(R Z4163 u62 62),Z551,Z551⟩,Z1546,Z2430,Z3764⟩,⟨Z757,Z1817,(R (R Z2778 u50 50) u62 62),Z3931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z2028,Z3304⟩,⟨⟨(R u65 Z437 65),(R Z4106 u50 50),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2333,Z3577⟩,⟨Z605,Z1595,Z2487,Z3832⟩,⟨Z818,Z1868,Z2824,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,(R u37 Z1907 37),Z2869⟩,⟨⟨Z175,(R Z4043 u26 26),Z175,Z175⟩,(R u21 Z1085 21),Z2057,Z3341⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2383,Z3651⟩,⟨(R Z669 u69 69),Z1750,Z2653,Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1958,Z2911⟩,⟨⟨(R Z298 u69 69),Z4061,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3432⟩,⟨⟨Z532,(R Z4147 u50 50),Z532,Z532⟩,(R u85 Z1487 85),Z2412,Z3722⟩,⟨Z709,Z1788,Z2686,Z3918⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R u101 Z1998 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z379 u16 16),Z4092,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1187 32),Z2264,Z3512⟩,⟨Z557,(R u32 Z1554 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3792⟩,⟨Z772,Z1828,Z2793,Z3935⟩⟩,⟨⟨⟨Z150,Z4025,Z150,Z150⟩,(R u85 Z1061 85),Z2034,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1224,Z2358,Z3608⟩,⟨Z613,(R Z1600 u96 96),(R (R Z2588 u113 113) u122 122),Z3861⟩,⟨(R Z829 u96 96),(R u37 Z1874 37),Z2837,(R Z3953 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u37 Z1913 37),(R Z2884 u64 64)⟩,⟨⟨Z179,(R (R Z4048 u26 26) u62 62),Z179,Z179⟩,(R u85 Z1105 85),Z2154,Z3359⟩,⟨⟨Z512,(R Z4133 u50 50),Z512,Z512⟩,(R u123 Z1387 123),Z2388,Z3658⟩,⟨Z691,Z1755,Z2657,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z984,(R u37 Z1969 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,Z1154,(R u123 Z2204 123),Z3439⟩,⟨⟨Z541,(R Z4152 u62 62),Z541,Z541⟩,(R u32 Z1514 32),Z2417,Z3752⟩,⟨Z718,Z1800,(R Z2697 u124 124),Z3922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1028,Z2016,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z402,Z4096,Z402,Z402⟩,(R u32 Z1196 32),(R Z2274 u124 124),Z3521⟩,⟨Z567,(R u32 Z1560 32),Z2465,Z3821⟩,⟨Z804,(R Z1842 u44 44),Z2802,Z3940⟩⟩,⟨⟨⟨Z156,Z4029,Z156,Z156⟩,(R u85 Z1066 85),Z2045,Z3321⟩,⟨⟨Z486,(R Z4115 u42 42),Z486,Z486⟩,(R Z1232 u96 96),Z2366,Z3616⟩,⟨Z617,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2593 u122 122),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2841,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3963,(R u1 Z7 1),(R u1 Z7 1)⟩,Z921,(R u101 Z1895 101),Z2855⟩,⟨⟨Z161,(R Z4036 u26 26),Z161,Z161⟩,Z1076,Z2050,Z3327⟩,⟨⟨Z495,(R Z4120 u42 42),Z495,Z495⟩,(R (R Z1337 u89 89) u122 122),Z2372,Z3632⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u49 49) u59 59),Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3981,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u101 Z1936 101),Z2900⟩,⟨⟨Z185,(R Z4054 u42 42),Z185,Z185⟩,(R u85 Z1111 85),(R (R Z2166 u105 105) u122 122),Z3399⟩,⟨⟨Z518,(R Z4139 u62 62),Z518,Z518⟩,Z1434,Z2395,Z3668⟩,⟨(R Z697 u16 16),Z1770,Z2674,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,Z996,(R u101 Z1985 101),Z3198⟩,⟨⟨Z344,Z4085,Z344,Z344⟩,(R u85 Z1167 85),Z2251,Z3491⟩,⟨⟨Z546,(R Z4159 u62 62),Z546,Z546⟩,Z1543,Z2427,Z3761⟩,⟨(R Z747 u16 16),Z1813,(R u101 (R u85 Z2736 85) 101),Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4017 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z2023,Z3292⟩,⟨⟨(R u1 Z411 1),(R Z4103 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1202 32),(R u101 Z2317 101),Z3545⟩,⟨Z597,Z1572,Z2484,Z3828⟩,⟨Z812,Z1865,Z2813,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3968,(R u1 Z16 1),(R u1 Z16 1)⟩,Z925,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨Z172,(R Z4040 u26 26),Z172,Z172⟩,(R u21 Z1081 21),Z2054,Z3337⟩,⟨⟨Z500,(R Z4125 u50 50),Z500,Z500⟩,Z1341,Z2377,Z3641⟩,⟨(R Z665 u69 69),(R (R Z1733 u42 42) u50 50),(R Z2643 u113 113),Z3896⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,Z967,(R u101 Z1940 101),Z2908⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,(R u21 Z1130 21),Z2170,Z3425⟩,⟨⟨Z522,(R Z4143 u50 50),Z522,Z522⟩,(R u21 Z1461 21),Z2408,Z3716⟩,⟨Z703,Z1775,Z2680,Z3914⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R Z1013 u28 28),(R u101 Z1995 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z363,Z4089,Z363,Z363⟩,(R u85 Z1171 85),Z2258,Z3505⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,(R Z1547 u96 96),Z2435,Z3784⟩,⟨Z758,Z1818,Z2790,(R Z3932 u50 50)⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,(R u21 Z1049 21),Z2029,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2344,Z3578⟩,⟨Z610,Z1596,Z2579,Z3854⟩,⟨Z821,Z1869,Z2829,(R Z3950 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3972,(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u37 Z1908 37),(R Z2880 u64 64)⟩,⟨⟨Z176,(R Z4044 u26 26),Z176,Z176⟩,(R u21 Z1086 21),Z2058,Z3351⟩,⟨⟨Z505,Z4129,Z505,Z505⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2385,Z3652⟩,⟨(R Z670 u69 69),Z1752,Z2654,Z3900⟩⟩,⟨⟨⟨Z61,Z3991,Z61,Z61⟩,Z972,(R u37 Z1959 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z300,(R Z4063 u62 62),Z300,Z300⟩,(R u21 Z1140 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3434⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,(R (R Z1496 u89 89) u125 125),Z2413,Z3724⟩,⟨Z713,Z1796,Z2689,Z3919⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1022,(R u101 Z2000 101),(R Z3210 u122 122)⟩,⟨⟨Z399,Z4093,Z399,Z399⟩,Z1189,Z2267,Z3515⟩,⟨Z558,(R u32 Z1557 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3816⟩,⟨Z773,Z1837,Z2794,Z3936⟩⟩,⟨⟨⟨Z151,(R Z4026 u50 50),Z151,Z151⟩,(R u85 Z1062 85),Z2042,Z3317⟩,⟨⟨Z470,(R Z4112 u62 62),Z470,Z470⟩,Z1227,Z2361,Z3612⟩,⟨Z614,(R Z1601 u96 96),(R (R Z2589 u113 113) u122 122),Z3862⟩,⟨Z830,(R u37 Z1878 37),Z2838,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R u37 Z1914 37),(R Z2885 u64 64)⟩,⟨⟨Z180,(R Z4049 u26 26),Z180,Z180⟩,(R u85 Z1106 85),Z2156,Z3372⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,(R Z1388 u89 89),Z2389,Z3661⟩,⟨(R Z692 u16 16),Z1758,(R u60 Z2664 60),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3995 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,Z985,(R u37 Z1970 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z333,(R Z4081 u42 42),Z333,Z333⟩,(R u85 Z1156 85),(R u123 Z2206 123),Z3447⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R (R Z1525 u26 26) u62 62),Z2418,Z3755⟩,⟨Z719,Z1801,(R Z2698 u124 124),(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4013 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1033,Z2017,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z403,(R Z4099 u62 62),Z403,Z403⟩,(R u32 Z1197 32),Z2276,Z3522⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1562 32),Z2474,Z3823⟩,⟨Z805,(R Z1843 u44 44),Z2804,Z3941⟩⟩,⟨⟨⟨Z157,Z4030,Z157,Z157⟩,(R u85 Z1068 85),Z2046,Z3322⟩,⟨⟨Z488,(R (R Z4116 u42 42) u50 50),Z488,Z488⟩,Z1325,Z2367,Z3617⟩,⟨Z618,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2594,Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z2842,(R Z3959 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,(R u101 Z1896 101),Z2856⟩,⟨⟨Z162,(R Z4037 u26 26),Z162,Z162⟩,(R u21 Z1077 21),Z2051,Z3328⟩,⟨⟨Z497,(R (R Z4122 u42 42) u62 62),Z497,Z497⟩,(R (R Z1338 u89 89) u122 122),Z2373,Z3633⟩,⟨Z656,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u49 49) u59 59),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,Z957,(R u101 Z1937 101),Z2903⟩,⟨⟨Z186,Z4055,Z186,Z186⟩,(R u85 Z1112 85),(R (R Z2167 u105 105) u122 122),Z3415⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R (R Z1442 u96 96) u124 124),Z2399,Z3670⟩,⟨Z698,Z1771,Z2676,(R Z3910 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z999,(R u101 Z1986 101),Z3199⟩,⟨⟨Z346,Z4086,Z346,Z346⟩,(R u85 Z1168 85),Z2253,Z3498⟩,⟨⟨Z547,Z4160,Z547,Z547⟩,Z1544,Z2428,Z3762⟩,⟨(R Z748 u16 16),Z1814,(R u101 (R u85 Z2742 85) 101),(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1040,Z2025,Z3293⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1205,(R (R Z2325 u105 105) u125 125),Z3572⟩,⟨Z599,Z1579,Z2485,Z3829⟩,⟨Z814,Z1866,Z2814,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1905,Z2865⟩,⟨⟨Z173,(R Z4041 u26 26),Z173,Z173⟩,(R u21 Z1083 21),Z2055,Z3338⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,Z1358,Z2379,Z3645⟩,⟨(R Z666 u69 69),(R (R Z1737 u42 42) u50 50),Z2647,Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u101 Z1941 101),Z2909⟩,⟨⟨Z287,Z4059,Z287,Z287⟩,(R u21 Z1131 21),Z2188,Z3427⟩,⟨⟨Z528,(R Z4144 u50 50),Z528,Z528⟩,(R u85 Z1475 85),Z2409,Z3719⟩,⟨Z705,Z1782,Z2683,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u101 Z1996 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z372,Z4090,Z372,Z372⟩,Z1180,Z2260,Z3506⟩,⟨⟨Z555,(R Z4167 u62 62),Z555,Z555⟩,(R Z1550 u96 96),Z2437,Z3787⟩,⟨Z766,Z1824,Z2791,Z3933⟩⟩,⟨⟨⟨Z141,(R Z4023 u42 42),Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),Z2030,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4108,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1220,(R (R Z2354 u42 42) u62 62),Z3579⟩,⟨Z611,Z1598,Z2583,Z3858⟩,⟨(R Z824 u96 96),Z1870,Z2830,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3973 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u37 Z1910 37),(R Z2881 u64 64)⟩,⟨⟨Z177,(R Z4045 u26 26),Z177,Z177⟩,(R u85 Z1103 85),Z2060,Z3352⟩,⟨⟨Z506,(R Z4131 u62 62),Z506,Z506⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2386,Z3654⟩,⟨Z671,Z1753,(R u60 Z2655 60),(R Z3901 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3992,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u37 Z1960 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R Z322 u5 5),Z4064,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨⟨Z538,Z4149,Z538,Z538⟩,Z1500,Z2415,Z3743⟩,⟨Z715,Z1797,Z2692,Z3920⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,Z2009,Z3211⟩,⟨⟨Z400,Z4094,Z400,Z400⟩,(R u32 Z1191 32),(R Z2272 u124 124),Z3517⟩,⟨Z559,(R u32 Z1558 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3817⟩,⟨Z775,(R Z1839 u44 44),Z2796,(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z152,Z4027,Z152,Z152⟩,(R u85 Z1064 85),Z2043,Z3318⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4113,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,(R Z1229 u96 96),Z2362,Z3613⟩,⟨Z615,(R u32 Z1608 32),(R (R Z2591 u113 113) u122 122),Z3863⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1882 37),Z2839,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u101 Z1932 101),Z2888⟩,⟨⟨Z181,Z4051,Z181,Z181⟩,(R u85 Z1107 85),Z2158,Z3378⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,Z1422,Z2390,Z3663⟩,⟨(R Z693 u16 16),Z1760,(R u60 Z2665 60),Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,Z988,(R u37 Z1971 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z334,(R Z4082 u42 42),Z334,Z334⟩,(R u85 Z1157 85),(R u123 Z2215 123),Z3458⟩,⟨⟨Z543,Z4154,Z543,Z543⟩,Z1532,Z2421,Z3756⟩,⟨Z720,Z1808,Z2700,Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4014 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,Z2019,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z404,(R Z4100 u62 62),Z404,Z404⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3524⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1563 32),Z2478,Z3824⟩,⟨Z807,(R Z1844 u44 44),Z2806,Z3942⟩⟩,⟨⟨⟨Z158,(R Z4032 u62 62),Z158,Z158⟩,(R u85 Z1069 85),Z2047,Z3323⟩,⟨⟨Z489,(R Z4117 u42 42),Z489,Z489⟩,Z1326,Z2368,Z3618⟩,⟨(R Z644 u5 5),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2601,Z3880⟩,⟨Z883,(R u101 Z1891 101),Z2850,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
