import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1885779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 105564995911824) (lf 121510599237843) (lf 16577650871)) (node (node (lf 46732801122323) (lf 1490998) (lf 46732801122323) (lf 46732801122323)) (lf 4228341787) (lf 51133398294557) (lf 8389402689)) (node (node (lf 85837127663780156267462668) (lf 138552693194836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 869299194305118368) (lf 123710025212121) (lf 3244331)) (node (lf 10773348923201055662084) (lf 1794255) (lf 15638241481) (lf 3424597))) (node (node (node (lf 22541666164743) (lf 126453501706256) (lf 22541666164743) (lf 22541666164743)) (lf 103916265447573) (lf 122610110882003) (lf 8389615707)) (node (node (lf 98966516727957) (lf 117659019165736) (lf 98966516727957) (lf 98966516727957)) (lf 68723570810925) (lf 139103322218709) (lf 3383707)) (node (node (lf 105014166282383) (lf 139653278580836) (lf 105014166282383) (lf 105014166282383)) (lf 125908377215173) (lf 59930162274341) (lf 3408183)) (node (lf 26940786663433) (lf 13758931085) (lf 1957999) (lf 3244383))) (node (node (node (lf 109961364504713) (lf 136349643374616) (lf 109961364504713) (lf 109961364504713)) (lf 104465954168982) (lf 123709622509769) (lf 68726792364093)) (node (node (lf 1261025489527668744) (lf 139650057355316) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356211743) (lf 69825364451415) (lf 3408153)) (node (lf 53328528777233) (lf 118211393167559) (lf 13208364209916567371846) (lf 3506497)) (node (lf 483375) (lf 16040714383) (lf 130857454665904) (lf 3539301))) (node (node (node (lf 44533509529617) (lf 139648446742556) (lf 44533509529617) (lf 44533509529617)) (lf 106115288703129) (lf 8265118743802991411352) (lf 14093884496544365527102)) (node (node (lf 50029859676187) (lf 136352327729216) (lf 50029859676187) (lf 50029859676187)) (lf 139650863194270) (lf 122610245099679) (lf 3195173)) (node (lf 106113677893785) (lf 114912455614661) (lf 66527500754985) (lf 3457353)) (node (lf 7449468967) (lf 14027432081) (lf 16712114357) (lf 3506547)))) (node (node (node (node (lf 872488965) (lf 3342721) (lf 872488965) (lf 872488965)) (lf 3959873587) (lf 121510330671253) (lf 136905775325369)) (node (node (lf 46730922074117) (lf 1753174) (lf 46730922074117) (lf 46730922074117)) (lf 1548349) (lf 68725718556749) (lf 3187075)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 1613893) (lf 8302034753247350751392) (lf 3457325)) (node (lf 56628003282983) (lf 6241787981) (lf 16712016073) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 86871619387416) (lf 40133852209157) (lf 40133852209157)) (lf 134152768102548) (lf 122609976631447) (lf 8255135803)) (node (node (lf 100615985504407) (lf 136350717116456) (lf 100615985504407) (lf 100615985504407)) (lf 95509714830349899919687708) (lf 139103322218653) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 139654889193596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 125358554284229) (lf 13134568226422339960868) (lf 3359035)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 16040911055) (lf 3342687))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (lf 135252682399894) (lf 119311441666201) (lf 1139548161054703804)) (node (node (lf 119307817394327) (lf 117659958689846) (lf 119307817394327) (lf 119307817394327)) (lf 34638576148511) (lf 69825364418591) (lf 3195163)) (node (lf 87046201075363972919820312) (lf 117661570236615) (lf 131407277777095) (lf 3227973)) (node (lf 7315267629) (lf 53331750395977) (lf 811059) (lf 3506535))) (node (node (node (lf 97316511015049) (lf 100066161770526) (lf 97316511015049) (lf 97316511015049)) (lf 136901614280857) (lf 6376104027) (lf 1148555360443547838)) (node (node (lf 10404369013426501148690) (lf 117661166649416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592305) (lf 140202699579551) (lf 3211559)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 57731139051561) (lf 3244363)) (node (lf 1450033) (lf 15101206673) (lf 16443547861) (lf 3408249)))) (node (node (node (node (lf 2483200005) (lf 1179664) (lf 2483200005) (lf 2483200005)) (lf 33538661834773) (lf 9002984002601856041108) (lf 1121531563521933528)) (node (node (lf 46732801187861) (lf 2031736) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 46734143692805) (lf 1013430876934635680) (lf 3309875)) (node (lf 56628540203047) (lf 5167947789) (lf 1941613) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 100065759117336) (lf 40134926016521) (lf 40134926016521)) (lf 34638307680295) (lf 9076798002144061571222) (lf 17114816731)) (node (node (lf 100066162573463) (lf 105565196386356) (lf 100066162573463) (lf 100066162573463)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3326223)) (node (lf 35736342749213) (lf 56630151028807) (lf 129757943210180) (lf 3326269)) (node (lf 101166882300040) (lf 7449862223) (lf 16040960209) (lf 3195235))) (node (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 136901614297269) (lf 123709622493337) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 138550679928886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823216672799) (lf 140202833862875) (lf 3522845)) (node (lf 106113677910173) (lf 1646665) (lf 135255501365446) (lf 3162439)) (node (lf 4094009357) (lf 12396644407632502259728) (lf 2007251) (lf 3342701))) (node (node (node (lf 3422724115) (lf 117658348077086) (lf 3422724115) (lf 3422724115)) (lf 136901614182553) (lf 14832853203) (lf 8523849849)) (node (node (lf 1286173) (lf 136352864600136) (lf 1286173) (lf 1286173)) (lf 106115691389089) (lf 1843297) (lf 3326247)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 128108608659657) (lf 3457357)) (node (lf 35737416605737) (lf 119861130461395) (lf 16712130791) (lf 3539321)))) (node (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 1387141674136125460) (lf 188022797295686) (lf 1121531562716496056)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 68723839311925) (lf 139103053766869) (lf 3416479)) (node (node (lf 10551960982613844549658) (lf 139653010145376) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 55531042021381) (lf 57731139264549) (lf 3473717)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 15906676941) (lf 3293533))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 170428463505446) (lf 123709622509781) (lf 68727731888189)) (node (node (lf 1261025489527668744) (lf 125356405981236) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1564735) (lf 53332690001999) (lf 3195157)) (node (lf 18143888220177) (lf 56630687948871) (lf 57731273482311) (lf 3326271)) (node (lf 1044936280432255112) (lf 14966972615) (lf 15906709681) (lf 3375461))) (node (node (node (lf 13825605775) (lf 123155772080156) (lf 13825605775) (lf 13825605775)) (lf 101717107875993) (lf 136904298930377) (lf 8523604031)) (node (node (lf 7969822190145161576584) (lf 117660629778496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200686117023) (lf 140202833862863) (lf 3211553)) (node (lf 123705863954585) (lf 12101532530700077023300) (lf 66527500755045) (lf 3293511)) (node (lf 3288719399) (lf 14027448465) (lf 137455464251602) (lf 3342703))) (node (node (node (lf 29138736029715) (lf 138549069316126) (lf 29138736029715) (lf 29138736029715)) (lf 9150449853405299277976) (lf 1810525) (lf 8523817025)) (node (node (lf 51131384602653) (lf 123159530176596) (lf 51131384602653) (lf 51131384602653)) (lf 106115557105825) (lf 6510338081) (lf 3506473)) (node (lf 29139809902597) (lf 745551) (lf 15638257833) (lf 3260753)) (node (lf 11215908654132681342992) (lf 186923151433748) (lf 17114783959) (lf 3309947))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 3691421747) (lf 121510599237829) (lf 2039929)) (node (node (lf 29139004497941) (lf 1572928) (lf 29139004497941) (lf 29139004497941)) (lf 8254906427) (lf 53332555767885) (lf 8120967233)) (node (node (lf 85837127663781805736230924) (lf 139652204838996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 869299194305052832) (lf 123710025212065) (lf 3260715)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 15638241449) (lf 3473749))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 103366442524820) (lf 122610110881991) (lf 8389615675)) (node (node (lf 116558702772373) (lf 123156577386536) (lf 116558702772373) (lf 116558702772373)) (lf 68723570810909) (lf 123709890928797) (lf 3178761)) (node (node (lf 7010483411371519295630) (lf 136354877866086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 125908377247941) (lf 13134568226422340206660) (lf 3473719)) (node (lf 57727112241161) (lf 15906611405) (lf 69826438291535) (lf 3277151))) (node (node (node (lf 109962438312073) (lf 138548666662936) (lf 109962438312073) (lf 109962438312073)) (lf 135252682408119) (lf 136904298930391) (lf 14020088513050138345532)) (node (node (lf 88520954929301) (lf 105565330604086) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956087) (lf 52232909938719) (lf 3473689)) (node (lf 35736342700049) (lf 127007486189767) (lf 13208364209916567371814) (lf 3522881)) (node (lf 163831125229612) (lf 8781650092566125265038) (lf 129757943038128) (lf 3359079))) (node (node (node (lf 82209907356971112272592904) (lf 1294366) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 136902151184565) (lf 9150593986187843240088) (lf 140204578693311)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581121) (lf 140202699612319) (lf 3227941)) (node (lf 123705863938201) (lf 119310502125705) (lf 57731273269289) (lf 3490121)) (node (lf 4228243471) (lf 15101206729) (lf 16980549861) (lf 3539315)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 3691405331) (lf 9003002018649834406084) (lf 136905641238713)) (node (node (lf 46732801155093) (lf 1835104) (lf 46732801155093) (lf 46732801155093)) (lf 35738222026805) (lf 51132995575837) (lf 3195139)) (node (node (lf 103914654638229) (lf 136353804124246) (lf 103914654638229) (lf 103914654638229)) (lf 46734412161093) (lf 1013431976714764448) (lf 3522863)) (node (lf 30239321546759) (lf 7315529805) (lf 16712016041) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 1245208) (lf 40134925950981) (lf 40134925950981)) (lf 134153036538004) (lf 135804653068487) (lf 13946306041455445753914)) (node (node (lf 118208171548823) (lf 138549740404776) (lf 118208171548823) (lf 118208171548823)) (lf 95509714830349899919622172) (lf 139103053717709) (lf 3244301)) (node (lf 1318945) (lf 125358554316997) (lf 130307766132933) (lf 3178813)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 17114718415) (lf 3514795))) (node (node (node (lf 13691388045) (lf 92369446043676) (lf 13691388045) (lf 13691388045)) (lf 106115288719541) (lf 136903762043033) (lf 1139548161054572732)) (node (node (lf 101715631349909) (lf 123157516910646) (lf 101715631349909) (lf 101715631349909)) (lf 69823216705591) (lf 69825364353055) (lf 3277083)) (node (lf 87046201075363972919820304) (lf 126457663258823) (lf 1108016365787996358) (lf 3260741)) (node (lf 4094009381) (lf 53331750363153) (lf 203417839222834) (lf 3539303))) (node (node (node (lf 97317584773257) (lf 105563719991326) (lf 97317584773257) (lf 97317584773257)) (lf 106115288604825) (lf 8255152219) (lf 1148555359906676926)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 4362592289) (lf 140202699514015) (lf 3227943)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 66527500509225) (lf 3260747)) (node (lf 35737416622121) (lf 14430150867) (lf 16443547829) (lf 3449251)))) (node (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 29140480991253) (lf 9003002017000365523092) (lf 1121531563521933496)) (node (node (lf 46732801122309) (lf 2064508) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860061) (lf 123709890978005) (lf 3293443)) (node (node (lf 52231030448159) (lf 126458870415456) (lf 52231030448159) (lf 52231030448159)) (lf 55530236715013) (lf 6913040483) (lf 3375413)) (node (lf 56628540137479) (lf 7315628109) (lf 68726792429613) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 1396149973036711974) (lf 9076770979996205891734) (lf 139654890217690)) (node (node (lf 117658348617879) (lf 109963242962996) (lf 117658348617879) (lf 117658348617879)) (lf 139100905971869) (lf 9298154428528259072156) (lf 3522833)) (node (lf 18144022437905) (lf 56630687899719) (lf 134155989721284) (lf 3211583)) (node (lf 127555698294953) (lf 6375989263) (lf 16040960177) (lf 3228003))) (node (node (node (lf 25840603750407) (lf 109961632350236) (lf 25840603750407) (lf 25840603750407)) (lf 106115288719529) (lf 136903762026697) (lf 8523833439)) (node (node (lf 7969714099905612644488) (lf 139650191573046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 96114251527134608856825886) (lf 123710025162959) (lf 3490079)) (node (lf 123705863954589) (lf 44535120453701) (lf 1108016365787996358) (lf 3211591)) (node (lf 7315365933) (lf 123709085573321) (lf 2056439) (lf 3211631))) (node (node (node (lf 1234013787435204627) (lf 123155906297886) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 7084382990303170461848) (lf 14967070931) (lf 8523849825)) (node (node (lf 33537051025429) (lf 138551887888456) (lf 33537051025429) (lf 33537051025429)) (lf 106115691323553) (lf 6510338141) (lf 3375401)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 128108608659625) (lf 3178833)) (node (lf 26941055115281) (lf 1744981) (lf 16712130775) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 116557896908816) (lf 4764852231) (lf 4764852231)) (lf 1387137825643986964) (lf 22952001623) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 105564391079976) (lf 117108525703317) (lf 117108525703317)) (lf 35738221912093) (lf 121510733455517) (lf 3482023)) (node (node (lf 10551960982613844549646) (lf 126459138850916) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 11953940561512800755716) (lf 59930162520133) (lf 3506485)) (node (lf 1384489) (lf 14832771277) (lf 16980484301) (lf 3342685))) (node (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (lf 1396149973036711974) (lf 119311441764553) (lf 8389501021)) (node (node (lf 153933775577108) (lf 126455917625396) (lf 153933775577108) (lf 153933775577108)) (lf 35738356244535) (lf 69825498701911) (lf 3227925)) (node (lf 35736342732825) (lf 56630687883271) (lf 57731273482279) (lf 3350935)) (node (lf 1044936280432255112) (lf 16040714439) (lf 15906513073) (lf 3391845))) (node (node (node (lf 13825720463) (lf 125354795368476) (lf 13825720463) (lf 13825720463)) (lf 136901614297257) (lf 123709622395033) (lf 69827243663455)) (node (node (lf 7969822190145161560200) (lf 123158187999296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551833759) (lf 123710025097375) (lf 3244321)) (node (lf 106113677910161) (lf 12101532526851584983048) (lf 57731273498697) (lf 3342663)) (node (lf 4228259887) (lf 123709085556937) (lf 16980582645) (lf 3482023))) (node (node (node (lf 46730922074131) (lf 139648580960286) (lf 46730922074131) (lf 46730922074131)) (lf 4228358203) (lf 53332555817045) (lf 8523620417)) (node (node (lf 33537050976269) (lf 125358553464916) (lf 33537050976269) (lf 33537050976269)) (lf 106115288670369) (lf 6510321745) (lf 3522857)) (node (lf 55528894308389) (lf 181425459019852) (lf 136904835915977) (lf 3342673)) (node (lf 12953460905) (lf 186922681532436) (lf 17114783927) (lf 3342715))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 3959857203) (lf 121510599237781) (lf 25233924200)) (node (node (lf 46731190542357) (lf 1638472) (lf 46731190542357) (lf 46731190542357)) (lf 3959840795) (lf 68725987057749) (lf 1729451534465302624)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 869299194036617376) (lf 123709890961569) (lf 3309867)) (node (lf 30239724216359) (lf 1679437) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 40134925950983) (lf 139647641436176) (lf 40134925950983) (lf 40134925950983)) (lf 134153036562613) (lf 122610110881943) (lf 8523833435)) (node (node (lf 116560313385109) (lf 125355600674856) (lf 116560313385109) (lf 116560313385109)) (lf 68723570745373) (lf 139103322218701) (lf 3227913)) (node (node (lf 8191075032088930599054) (lf 138553901154406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 116561924391109) (lf 13134568226422340206628) (lf 3506487)) (node (lf 26940786647049) (lf 14832738445) (lf 1648386740299874350) (lf 3293535))) (node (node (node (lf 42333143965709) (lf 139648178307096) (lf 42333143965709) (lf 42333143965709)) (lf 1107989974287310998) (lf 123709622509721) (lf 139104127525053)) (node (node (lf 101715094462613) (lf 109963377180726) (lf 101715094462613) (lf 101715094462613)) (lf 35738356146207) (lf 69825364418639) (lf 3490073)) (node (lf 53328528744465) (lf 127008023060679) (lf 13208337187768711561254) (lf 3547567)) (node (lf 3288703013) (lf 1712209) (lf 1007715) (lf 3408231))) (node (node (node (lf 82209907429028706310520840) (lf 92369580261406) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 101716973658265) (lf 9150562459341049888920) (lf 1148555360443678942)) (node (node (lf 10404369013426501156891) (lf 139650862661696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356260897) (lf 140202699579599) (lf 3309861)) (node (lf 106113677893777) (lf 128106595147913) (lf 66527500738633) (lf 3162443)) (node (lf 7449600047) (lf 123709085524113) (lf 16980549845) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 11289668611578937106450) (lf 8117540287063797563540) (lf 136905641107641)) (node (node (lf 29139004465157) (lf 1867876) (lf 29139004465157) (lf 29139004465157)) (lf 35738222026781) (lf 68725718556701) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55530505183301) (lf 1013431976714698912) (lf 3178801)) (node (lf 56628540153895) (lf 6241755205) (lf 15638012073) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 1098981675520925844) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 118209782161559) (lf 139649252048936) (lf 118209782161559) (lf 118209782161559)) (lf 106115557138589) (lf 139103053717661) (lf 3211535)) (node (lf 18144022470681) (lf 1630279) (lf 1099008067021611204) (lf 3244349)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 139654017630414) (lf 3539297))) (node (node (node (lf 13691486349) (lf 98966515908636) (lf 13691486349) (lf 13691486349)) (lf 101717107974313) (lf 123709622493385) (lf 1139548160517701820)) (node (node (lf 119307817394325) (lf 125356540198966) (lf 119307817394325) (lf 119307817394325)) (lf 34638307647519) (lf 105785658228184424664121374) (lf 3326235)) (node (lf 87046201075363972785569808) (lf 126458200129735) (lf 135255904026855) (lf 3293509)) (node (lf 3020201997) (lf 12396644407632502292552) (lf 2023669) (lf 3178861))) (node (node (node (lf 7674638256168252850312) (lf 109961766567966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136902151184553) (lf 8255168603) (lf 1148553160883421374)) (node (node (lf 10604478619) (lf 125357748158536) (lf 10604478619) (lf 10604478619)) (lf 4362477601) (lf 8265145767599913156766) (lf 3260711)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 15638257893) (lf 3293515)) (node (lf 26941189333009) (lf 14698586323) (lf 16443416757) (lf 3473785)))) (node (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 33538661720085) (lf 9003002018649834291348) (lf 1121531563521802424)) (node (node (lf 83417800140907063963435012) (lf 2080894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35738221977645) (lf 139103322218715) (lf 3326211)) (node (node (lf 52231030431759) (lf 136354475212896) (lf 52231030431759) (lf 52231030431759)) (lf 55531042086981) (lf 194620404039779) (lf 3391797)) (node (lf 10846928735012546469894) (lf 6241755149) (lf 1639378441399271468) (lf 3244381))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 170428463505458) (lf 9076798002144061472918) (lf 2072701)) (node (node (lf 117659959279767) (lf 117659824472116) (lf 117659959279767) (lf 117659959279767)) (lf 105565801316508) (lf 1826911) (lf 3490067)) (node (lf 35736342749209) (lf 47833655336967) (lf 134156258156740) (lf 3244351)) (node (lf 127555161366664) (lf 14027448519) (lf 16040927409) (lf 3309923))) (node (node (node (lf 9961593105864873598982) (lf 116558702215196) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106115288719513) (lf 119311307448473) (lf 8523735135)) (node (node (lf 7969822190145161576596) (lf 109964048269376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115691372703) (lf 140202833862871) (lf 3522847)) (node (lf 88521357598865) (lf 40136939708425) (lf 135255904018630) (lf 3227975)) (node (lf 7315234829) (lf 14027448521) (lf 2023635) (lf 3244399))) (node (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 9150418326558640242840) (lf 14698569883) (lf 8523849793)) (node (node (lf 51131384569883) (lf 139651399532616) (lf 51131384569883) (lf 51131384569883)) (lf 106115557171377) (lf 53332690051105) (lf 3408169)) (node (lf 29140078370853) (lf 647245) (lf 16712016103) (lf 3211601)) (node (lf 35737416605713) (lf 51132995510293) (lf 16712130743) (lf 3219847)))) (node (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (lf 11363464594523139899412) (lf 22951944262) (lf 2056315)) (node (node (lf 117110136316053) (lf 109962437656616) (lf 117110136316053) (lf 117110136316053)) (lf 68723839311901) (lf 139103053766813) (lf 3514795)) (node (node (lf 88521357615255) (lf 136354743648356) (lf 88521357615255) (lf 88521357615255)) (lf 117111747322053) (lf 55531981545509) (lf 3522869)) (node (lf 22542605918217) (lf 14832738501) (lf 139104127590605) (lf 3162463))) (node (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 105015777091735) (lf 136903762043093) (lf 8389500989)) (node (node (lf 153933305774088) (lf 136351522422836) (lf 153933305774088) (lf 153933305774088)) (lf 69823350956091) (lf 53332690001951) (lf 3277077)) (node (lf 53328528777241) (lf 12027664488512367419398) (lf 57731273252903) (lf 3375425)) (node (lf 385069) (lf 13893165199) (lf 130857723298000) (lf 3457381))) (node (node (node (lf 26939175837705) (lf 126454307012636) (lf 26939175837705) (lf 26939175837705)) (lf 136901614297241) (lf 136904298930329) (lf 69827243532351)) (node (node (lf 17044376608787) (lf 125357211287616) (lf 17044376608787) (lf 17044376608787)) (lf 105565935550622) (lf 140202833862815) (lf 3326241)) (node (lf 123705863954577) (lf 12101532530700077023240) (lf 57731273498665) (lf 3375433)) (node (lf 7449485359) (lf 14027432137) (lf 16712114405) (lf 3359091))) (node (node (node (lf 29139004465171) (lf 1376296) (lf 29139004465171) (lf 29139004465171)) (lf 4094124083) (lf 53332555816989) (lf 8389599329)) (node (node (lf 85835946946058649289785356) (lf 126458065109076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7121298999747529801888) (lf 6510321697) (lf 3162411)) (node (lf 55528088969221) (lf 1695949) (lf 136904835915945) (lf 3375445)) (node (lf 11879653521) (lf 1531274456545656852) (lf 16577781975) (lf 3391869))))) (node (node (node (node (node (lf 141838207991812) (lf 3506559) (lf 141838207991812) (lf 141838207991812)) (lf 3557187603) (lf 134705007206597) (lf 136905775456441)) (node (node (lf 29138736029701) (lf 1736788) (lf 29138736029701) (lf 29138736029701)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3162371)) (node (node (lf 103914386186389) (lf 125358687682646) (lf 103914386186389) (lf 103914386186389)) (lf 869298094524989600) (lf 1013431976714764496) (lf 3326251)) (node (lf 25841275035655) (lf 5436448837) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 1098981675520925844) (lf 119311441649815) (lf 8523833403)) (node (node (lf 116560313417877) (lf 126455112319016) (lf 116560313417877) (lf 116560313417877)) (lf 95507501207548606221221916) (lf 123709890863261) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 139653412798566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125358017413317) (lf 13134550210374361710628) (lf 3522871)) (node (lf 10920940892388331929636) (lf 1695823) (lf 17114718439) (lf 3318163))) (node (node (node (lf 9887797121271134789636) (lf 86871887822876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 135252279746710) (lf 136903762043081) (lf 1139548161054703836)) (node (node (lf 119307280507029) (lf 116560447045686) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956079) (lf 52232641437727) (lf 3522841)) (node (lf 53330676293657) (lf 127008023109831) (lf 13208364209916567142438) (lf 3178821)) (node (lf 4094042157) (lf 53331750412361) (lf 1007667) (lf 3457383))) (node (node (node (lf 82209907429036952849072140) (lf 98966650126366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 136901614280873) (lf 1794139) (lf 1148555360443678910)) (node (node (lf 10404369013426366930962) (lf 116561655005256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356162593) (lf 122609976598687) (lf 3326245)) (node (lf 123705863938193) (lf 119311039013061) (lf 66527500738601) (lf 3195211)) (node (lf 91277957943850287122137102) (lf 14027399313) (lf 16980549813) (lf 3375481)))) (node (node (node (node (lf 4630618117) (lf 86871082516496) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 9003002018649834406036) (lf 136904835801273)) (node (node (lf 46731190509573) (lf 1884262) (lf 46731190509573) (lf 46731190509573)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 139652339056726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 55531042054213) (lf 1013431976446263456) (lf 3162419)) (node (lf 56627600613383) (lf 7315497029) (lf 136904835670185) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (lf 1499191) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472885) (lf 139103053652125) (lf 3244303)) (node (lf 18144022470673) (lf 47834058006599) (lf 134156258181349) (lf 3277117)) (node (lf 101716705222793) (lf 7449731143) (lf 16040960233) (lf 3162467))) (node (node (node (lf 25840603766799) (lf 100066027552796) (lf 25840603766799) (lf 25840603766799)) (lf 101717107974297) (lf 136904298930389) (lf 1139544861982818492)) (node (node (lf 119309428007061) (lf 126456051843126) (lf 119309428007061) (lf 119309428007061)) (lf 69823216672815) (lf 123710025195735) (lf 3440925)) (node (lf 88521357631641) (lf 126458200178887) (lf 130857454854342) (lf 3342661)) (node (lf 7315234853) (lf 12396644407632502292496) (lf 2056437) (lf 3309933))) (node (node (node (lf 7674638256168252833928) (lf 116558836432926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136902151184537) (lf 14967087323) (lf 9408965512754617893054)) (node (node (lf 14631010459) (lf 126457259802696) (lf 14631010459) (lf 14631010459)) (lf 11806208975238779502624) (lf 9371950412022486253726) (lf 3309863)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 136904835916005) (lf 3342667)) (node (lf 35737416622097) (lf 14698602707) (lf 17114800375) (lf 3506553)))) (node (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (lf 1387141674136125476) (lf 1761367) (lf 9187586568371679461560)) (node (node (lf 83418980840616371454885892) (lf 98967321215016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35738221977629) (lf 123709890977949) (lf 3350935)) (node (node (lf 10551816850933027127310) (lf 138553498501216) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 46734412128261) (lf 1876069) (lf 3424565)) (node (lf 10847144907794660253702) (lf 100344827939109294114897932) (lf 16980484325) (lf 3277149))) (node (node (node (lf 79791760605864921497911300) (lf 116558433779736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 170427993702438) (lf 9076798001593970114710) (lf 68727732019293)) (node (node (lf 1253401) (lf 123157382692916) (lf 1253401) (lf 1253401)) (lf 138551351550108) (lf 53332690034775) (lf 3178773)) (node (lf 53328528793625) (lf 56629748359175) (lf 1892455) (lf 3277119)) (node (lf 127555698237576) (lf 14966989007) (lf 15906709713) (lf 3342691))) (node (node (node (lf 113260302041231) (lf 117658213859356) (lf 113260302041231) (lf 113260302041231)) (lf 136902151184567) (lf 136903762026649) (lf 8523735103)) (node (node (lf 7969822186296669536392) (lf 116561118134336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200686117047) (lf 123710025162911) (lf 3178785)) (node (lf 106113677910169) (lf 57729259986953) (lf 1908841) (lf 3260743)) (node (lf 90673421238059478307602444) (lf 15101206735) (lf 2056403) (lf 3285391))) (node (node (node (lf 15944596496403) (lf 126454441230366) (lf 15944596496403) (lf 15944596496403)) (lf 9150449853405433495704) (lf 9224371956933029675162) (lf 8523817057)) (node (node (lf 33537319477269) (lf 117661971955796) (lf 33537319477269) (lf 33537319477269)) (lf 106115557171361) (lf 6510338129) (lf 3457321)) (node (lf 55528357437477) (lf 745549) (lf 15638257865) (lf 3244369)) (node (lf 35737416572945) (lf 186923151433796) (lf 17114783975) (lf 3277179)))) (node (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 1387141674136010772) (lf 188022797295686) (lf 8523849851)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 33538661785629) (lf 123709890928845) (lf 3547567)) (node (node (lf 122606352326807) (lf 138553766936676) (lf 122606352326807) (lf 122606352326807)) (lf 125907840344261) (lf 57731139018789) (lf 3359031)) (node (lf 57727112241189) (lf 15906480325) (lf 138554371768524) (lf 3211615))) (node (node (node (lf 92369178460297) (lf 126454038577176) (lf 92369178460297) (lf 92369178460297)) (lf 135802102669463) (lf 119311441764505) (lf 8389369917)) (node (node (lf 153933775577096) (lf 138550545711156) (lf 153933775577096) (lf 153933775577096)) (lf 35738356211759) (lf 69825498701855) (lf 3375385)) (node (lf 35736342732817) (lf 12027736546106405347334) (lf 56631493189671) (lf 3408193)) (node (lf 483373) (lf 16040845519) (lf 130857723101360) (lf 3506533))) (node (node (node (lf 26940249612297) (lf 138548935098396) (lf 26940249612297) (lf 26940249612297)) (lf 106115288703145) (lf 136903761928345) (lf 69826438225983)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 139650863194294) (lf 140202699612375) (lf 3178789)) (node (lf 123708011454623) (lf 12101532530700077006856) (lf 66527500755017) (lf 3408201)) (node (lf 4228243495) (lf 15101206733) (lf 16712114389) (lf 3391859))) (node (node (node (lf 46731190509587) (lf 1474612) (lf 46731190509587) (lf 46731190509587)) (lf 8254890043) (lf 68725718605909) (lf 8389599297)) (node (node (lf 85837127663781805736280076) (lf 136353669906516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 869299194305118384) (lf 12986944728738600452128) (lf 3195179)) (node (lf 55528894341157) (lf 1794253) (lf 16712016101) (lf 3391829)) (node (lf 12953460881) (lf 1531274456545656852) (lf 16577781943) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13b2495c3330831 0x11ce23982490852 0x107a3ddc7ff0f75 0x2fc35f86a10f12) (w 0xcaa497c4bd125b 0x1932498c5eb0bda 0x862326c64f0b9e 0x24ce101864f8116)) (q (w 0x24d61568261044d 0x24de2fc84e50859 0x1d7449cc8030f11 0x15142e482369277) (w 0x1a6c34e87c70e4a 0x63420f878d0f1e 0x1c7a34dc3330ac6 0x24f635f869d9006))) (q (q (w 0x22c10180bb046a 0x1ff63ff87fc927f 0x70c16781850465 0x1a3c36f87010302) (w 0x1c343868d0d12 0x19ac2fd82dc9283 0x175c33249438cca 0x165c19349458baa)) (q (w 0x179431786470816 0x24e435f494787da 0x10324a5c41b1293 0x103a206c4150ba2) (w 0x10562f286470bae 0x191a4a6c2030469 0x25462f2894f8c5a 0x2ac4a9c5f90861)))) (q (q (q (w 0x10bc2ea843492ab 0x10d62698341085f 0x8fe2e6823f044d 0x1bb24abc0830431) (w 0x9c444d46ed8fae 0x176c4a7495991c2 0x22fc2cb88b8929f 0x24042cb88fa92b7)) (q (w 0x257e2e9864692bb 0x245c471815f10f1 0x994130889a92c3 0x2596289854092c7) (w 0x238446a845311ad 0x117c22e88ea92cf 0x245422d88f092d3 0x116441d491592d2))) (q (q (w 0x245648a8841106a 0x103a4b5c62d0c95 0x200c3be496d813a 0x1924494496f8f12) (w 0x25c630a85d30bde 0x23d24b9c26f12b1 0x185430d85ef0b12 0x186c2e6861892eb)) (q (w 0x25cc13588a88c33 0x55c439461b92b2 0xf8c28348a982de 0x25ce2f3896a92b3) (w 0x25bc1fd4977855e 0x1a843ee85ca92f3 0x25ee2ed86108fbb 0x142a4bec5df0c21))))) (q (q (q (q (w 0x15ec308497f89ba 0x1fac38b49818be2 0x1f1c3ed878c8e2f 0x261634e87129307) (w 0x18624c3c2db0481 0x1ffc3bf49898b1e 0x23842c388dc9317 0x161442048e19136)) (q (w 0x21024c6c835107a 0x186c416883304da 0x21062ed86148c37 0x1b3c3c0c7eb0f01) (w 0x102a1fec10307fa 0x116c46d46cf863a 0x18b432447eb91aa 0x25b62f6896c931f))) (q (q (w 0x1b224c8c2671311 0x58442346c98fea 0x48e0a781229327 0x22f24cac5890c31) (w 0x184a45ec8b308be 0xc7420649978bde 0x266e0fd83069333 0x14424cec71f0465)) (q (w 0x80c10d499f87c6 0x17bc2f9890e9343 0x2696274842e9347 0x23fa4d3c5970c99) (w 0x225a4d4c5db0bca 0x26ae4b188b104d6 0xdec38287a70ed9 0x17cc30a49ad8386)))) (q (q (q (w 0x26c62fa8614935f 0xbfa4d9c58f0c2d 0xabc32549b583f6 0xc124dcc5e7136f) (w 0x192a4ddc15705b2 0x1c1a4dec4790512 0x1fa2383c1c30d2e 0x103a4dfc7150ffe)) (q (w 0x25dc43049c187d6 0x17ec12249c390be 0x271e2e48526938b 0x272615985e70c95) (w 0x103a4aac4e912a9 0x1c524e5c4ad0bca 0x166c32649cd8ffe 0x1eac38d49cf895e))) (q (q (w 0x274e10d89d18f0a 0x1f6c3c149d587f6 0x149c1fd89d78f7a 0x276e31689c893b3) (w 0x25ea4eec2b3044d 0x1eac3c2497b8bde 0x2786133861293bf 0x278e45b816f1161)) (q (w 0x236a4f2c1fb0375 0x21ca4f3c16302c2 0x19320a7c163029e 0x262c3f449e98b22) (w 0x1f0a4f6c3fb13d7 0x27be3dc87c39006 0x6da4f8c62f08ed 0x129428349f38b1a)))))) (q (q (q (q (q (w 0x27de2fd824693eb 0x1852382c7050385 0x11e428849f98bde 0x27f625489c893f7) (w 0x16f24ffc3bb0b59 0xe741c14a01873e 0x143c28883b908de 0x28160fd83049407)) (q (w 0x1c82503c5d30c95 0x80c38a82350d32 0x2ac4314a099342 0x18041234a0b9112) (w 0x179c4ee4a0d9102 0x28462c689e4941f 0x284e0b082b1060d 0x34a38bc7171001))) (q (q (w 0x94441840398072 0x9a445740d3905e 0x8ca069c0d304ba 0xc842994a158586) (w 0x28662298610942f 0x199250dc5f10c21 0x1f943464a1d8c5a 0x28860038701143f)) (q (w 0xdec0038a1f0ed1 0x288e00a81a8943f 0x1da2512c203042d 0x12ec20c4a278fca) (w 0x1dfc3ff875e9453 0x28b610182329457 0x1a52517c17b0a4d 0x1dfc1fb46958d2e)))) (q (q (q (w 0x1eac3c746978d32 0x69a519c7251463 0x18bc2ec4a3582f6 0x28e604883f8946f) (w 0xc3c46a4a3b890e 0xa241814a3d91ba 0x177c21e8610947f 0x290e519841e9483)) (q (w 0x8da522c59f0b79 0x1eac3b14a479466 0x1b1e34f86c68ec7 0x19cc4814a498182) (w 0x293618783f69497 0x2782527c0851099 0x1e0440049e18bc2 0x20060a883008f03))) (q (q (w 0x1a36347868d000d 0x14b2347c6a11339 0x25bc514499d8bba 0xf142de4a5187f2) (w 0x29562b4835a94a7 0x2fa52bc6731159 0xcc52a4a59805a 0x22cc18788b894ab)) (q (w 0x233418788c494b7 0x1bee34f86fa94bb 0x2682393c69f0e4d 0x1a7c38e4a5f8116) (w 0x1c7651081c28d3f 0x70a510c2510451 0x172411947018e02 0x298e019835a94c3))))) (q (q (q (q (w 0x14ba3b4c76906f5 0x1ffc3604a658b2e 0x1eec3af47158e2a 0x29a6045821a94cf) (w 0x1d82535c2d1127d 0x29b636187618fb6 0x302527c08b149d 0x28ac1fd4a6f94da)) (q (w 0x29c612882449457 0x2fa539c5f10c25 0x262c360493d927a 0x1a24343800694eb) (w 0x1a643bf83f88d0f 0x1a6624383f88d13 0x1c4a53bc2510c25 0x1f6c37b4a799272))) (q (q (w 0x107253dc6c30def 0x29f605d89499292 0x29a253fca470839 0x29d405d4a818d3e) (w 0xfe2542c3f91507 0x2145424a8794ea 0x24be09b892e9513 0x199a545c2c10471)) (q (w 0xae411c4a8d8c5a 0x236412b88c8951f 0x2a4e22983489523 0x2a560bd85690351) (w 0x1a86350871f046d 0x22b238fca6d017d 0x2a4a536c8a10976 0x2a4e2ef86111482)))) (q (q (q (w 0x2946048848714a1 0x2a5e3d587bf0a51 0x2a6622b85df0c2d 0x184254dc45f0c31) (w 0xb045164a9d88be 0x2a8601e80da953f 0x8ee11d8a330839 0x28ce13485e10c2d)) (q (w 0x862551c45712f9 0x178453b4aa5930a 0x2a9e26b850894ef 0x2aa6299839f0a5d) (w 0x1032519c45d1465 0x4ec53e4aab8612 0x1bec0d34aad810a 0x2ac61f58410955f))) (q (q (w 0x1492559c8030f71 0x2a6255ac21b0b92 0x17143304a9984de 0x132420f4ab78a82) (w 0x12341fc4ab98666 0x184a55ec0851577 0x110c4d74abf8afe 0x2b060ff8304935f)) (q (w 0x37e06f80e11359 0x38622083e306d5 0xdae2ef844f0c29 0x17c4561c5750c25) (w 0x17c42b78550958b 0x2b262f089ae958f 0xfe2565c4d50cd1 0x19a2566c41b12de))))))) (q (q (q (q (q (q (w 0x2a1c05c4acf89ba 0x2a1e51e83fa8173 0x2312568c7ff0f89 0xf8c1b94ad38b12) (w 0x2b5e22c899495ab 0x186256cc4790a0d 0x24ec1ad4adb8aea 0xfe44b7841c95bb)) (q (w 0x1f242a24adf8666 0x8ec3c785c90f56 0xf6c288423b883a 0x190a3e4c4a50f1f) (w 0x1eac3df47818f02 0x2b8e4eb852295c3 0x2332572c5910c91 0x1f6c3e34ae78afe))) (q (q (w 0x2ba62468ade8f8f 0xfea3bfcad10efd 0x2bae1a88ad194b6 0x2832576c4d70a1d) (w 0x134c2874aef815a 0x13c06f4af187ae 0x24a42648878809f 0x2a5c3c24af3921a)) (q (w 0x2a5e31d85288f0b 0x15423dec7db0f79 0x24e43f34af5865a 0x2be616b824295ef) (w 0x15844774afb8bf6 0x165c3244afd8ad6 0x1e26559878895ff 0xccc187841d0a4e)))) (q (q (q (w 0x169c3324ab38a26 0x2c0e2fe85549603 0x2c162c083e30b81 0x153234ac695000d) (w 0x13542174b078bee 0x2c2e2fe85509613 0xc41af4b0d8ada 0xa2415c8300961f)) (q (w 0x2c4e28985429623 0x254a58ac2e10489 0x28ac1ad4b1789aa 0x1d0e3a287429457) (w 0xccc58cc5130a89 0x271616b89c49637 0x1b12574c08515d1 0x8bc5774ae195c2))) (q (q (w 0x2c76250840e95df 0x90258fc0911575 0x1d1436a4b2185aa 0x1e163c283f68dab) (w 0xc6c1bd8a270e91 0x261e05489868e93 0x19ae33585d30cd9 0x19b6479830f123d)) (q (w 0x29c221ac4410869 0x17cc5204a278bea 0x28862f08a209483 0x2712538c5f514ed) (w 0x93c4c349c58496 0x24d604c893494ef 0x2c6a50bc5e9142d 0x178c29a4b1b8ab6))))) (q (q (q (q (w 0x11ce2ea84729647 0x1a116c5e70459 0x1a2c00346938d26 0x1e34880068d17) (w 0x70a039c6b500e5 0x1bfc0e146918dfa 0x70e38181c28d6b 0x79a0ebc70903ad)) (q (w 0x1c4410641e78e16 0x836387820c8dfb 0xdea143c729050d 0x1d9c1bd46ff8eca) (w 0x1c263b5837a8e07 0xdea385c76d06f5 0x1dc41cb437b8ede 0x1c3e3d98514872f))) (q (q (w 0x1452388c7b70a29 0x1ed428a47298f62 0x14563d785148ecb 0x172a3b3c7df0b95) (w 0x1f842e5476b8fc6 0x1db63fb862a8b97 0x18aa3b7c7fb0c55 0x200c143462b8ff2)) (q (w 0x1d9e3ff8766850f 0xe5a0ebc7db03ad 0x1eac36243978fb6 0x1b4e3d586d28d8b) (w 0x1b42039c7ab00e5 0x1d1435946d18e8a 0x79e3a281e68d67 0x1e723a2c7f30ea1)))) (q (q (q (w 0x1fcc34847518fe6 0x8363f9820c8d23 0x145237fc7f30dfd 0x1fd435c45158fe6) (w 0x1b863fa86e08d73 0x1ad2345c7f50d15 0x1fd438146b58fea 0x1ca63fa87288e07)) (q (w 0x1aea352c7e50d49 0x1f9437146bb8fca 0x1bae3f286ea8dc7 0x1c3a3aac7e50ea9) (w 0x1f5c3a5470f8fca 0x1d5e3eb87568e97 0x1a3b8c7d70ef1 0x1f5c0e140078fae))) (q (q (w 0x1c263eb87088387 0x1d623a6c7a70e99 0x1e9c3cc47598f4e 0x1e663d387a48ef3) (w 0x1c2a349c7a70d25 0x1cec39c470b8f4e 0x1ac639d86b08e73 0x1b32373c73b0dcd)) (q (w 0x1cec37846cd8e76 0x1a9e39d86a68de3 0x1b72398c73b0e61 0xdfc4a346dd8e76) (w 0x1e762ad8ab28e77 0x14a23d2c17b1569 0x271c10b47a782f6 0x159c47647ab82f6)))))) (q (q (q (q (q (w 0x1eec3d547af8ad6 0xb0411a47ab939a 0x1ece2ff85508f63 0x8a23dac7270469) (w 0xb444a647b78bd6 0x1f6e4df82188faf 0x2443efc9ed0c09 0xf8c2c683708fc3)) (q (w 0x7241c789ac8fc7 0x22ea3f2c5250a4e 0x19a23f9c8b30666 0x1c2a3fac62d05ba) (w 0x23d23fbc4c70986 0x239a3fcc921061e 0x141a3fdc8fb0aca 0x23123ffc4d907ae))) (q (q (w 0x46a401c86d0582 0x46c0288119009e 0x80c552894c809f 0x153208cc2c100a3) (w 0xc24209411b8b4e 0x26fe21d8410928f 0xd7a4e3c08507fd 0x29d41ff49ed94de)) (q (w 0x121c04280c114df 0x2ace4c583fa954b 0x17cc2ef843d0c29 0x6240c7871c956b) (w 0x2c9e3168668964b 0x1992594c18d1625 0x1c72595c5a1096a 0x1b1c05f4b2d8412)))) (q (q (q (w 0x2cc627a83f8965f 0x8d2599c07b0175 0x1d41fd4b358416 0x2ce609580ba966f) (w 0x2c9a59dc47b07ed 0x11e44f44b3d8bf2 0x234c16c8868967f 0xb5416b887a9683)) (q (w 0xb6459e4b419682 0x1c35e4b4389d2 0x179c04f822a8d7b 0x2d1e0c68544968b) (w 0x1b3a5a4c341126d 0xc3c1af4b4b8956 0x62c11b4b4d8066 0x2d4616c8302969f))) (q (q (w 0x2fa5a9c24b0489 0x1cac1534b558042 0xb4c0e1873696af 0x1a4c372473784f6) (w 0x2d4444a4b598306 0x1f342ca4b518566 0x1a443864b5b8dfe 0x4c2944b5d83f2)) (q (w 0x2d8637f877296bf 0x16525b1c2cb0465 0x8245b14b658392 0x2d9e125822696c7) (w 0x2c9a5b4c5a71439 0x2ca446f4b6b85b6 0x17e450e85a10b4e 0x76411c4b6d91ca))))) (q (q (q (q (w 0x76c1194b6f83b6 0x2dce18a869696e3 0x239204bc6bd012d 0x2c4a35ec86b09d2) (w 0x2d420eec1dd03b2 0x24a4412886102b6 0x2d46157822a82b7 0x2db44714b758bce)) (q (w 0x9c04480c096db 0x14943de87ec96ef 0x224a5bcc5130c0a 0xec42a04b7b855e) (w 0xabc156885e96fb 0x179c1578b6696ff 0x2e0e15782249703 0x2e1e4498b858bce))) (q (q (w 0x2cbc3f84b898496 0x1fa43024b2f8c0a 0x18125c6c6971717 0x2e463628b8f8fde) (w 0x19a25c9c6c70fe1 0x18b416d85f909d2 0x238c43588e51186 0x56e0ad887a972b)) (q (w 0x21e25cbc4e910c5 0x19f44494b9989d2 0x2cf416c88629737 0x2e665cc8928973b) (w 0x8ca5cfc5e70455 0xd145854ba18572 0xb4a5d1c5771617 0x169c2e04ba58506)))) (q (q (q (w 0x2ea62898522974f 0x2e125afc17d16bd 0xe4c2944bab8496 0x1dc2484bad871a) (w 0x1c24346879700f6 0x92c43540778ed2 0x18041248243015e 0x2ebe2e485228923)) (q (w 0x92c5d8cb7f0445 0x2ed61c985229767 0x2e645dbc5a70cd5 0x2ca25dcc929124a) (w 0xb645dc866b0b42 0x2e6649488791732 0x152a480c5ed1201 0x2ee62d38577068a))) (q (q (w 0x3f25ddc3eb0825 0x16443234bbd851a 0x2f062c98528977f 0x6a25e1c6410a51) (w 0x169c3374bc58022 0x24062f38900978f 0x2d125e4c6c50175 0x29ec0d64b458566)) (q (w 0x1d8c3f74a7b8182 0x17e42d385529797 0x2f3e33b8894979b 0x220a5e8c1471105) (w 0xe1c34b4bd38d06 0x1a0c33e88e28d2f 0x56c0ff882497ab 0x2f5e1d1838282b7)))))))) (q (q (q (q (q (q (q (w 0x2ec03a8b511125 0x2f4c30287f10d8e 0x2872480c67d1202 0x2d042484bd98b56) (w 0x1f1c3f644919102 0x2e5435e8b6d0c0a 0x2db61d1898e8d7b 0x224a5cacb971739)) (q (w 0x1d40428b7f173e 0x18143f886c70176 0x24064808bd30cfa 0x51c33e86770d79) (w 0x56a35ec901026e 0x1f9c3e18b99172a 0x4f433e84910c0a 0x24040a28137028e))) (q (q (w 0x1da20adc6770d7a 0x56c44644918eaa 0x56c2b3888c82b7 0x7ac0f8870482b7) (w 0x22440ad888883d7 0x1af6189835a82b7 0x1512480c93d0471 0x144c2ae8b29075e)) (q (w 0xcc44243af831a 0x10441ce8326927b 0xacc4244b95881e 0x224c50e85af131e) (w 0x94455a8886972f 0x2a943408b969733 0x1bdc17481aa972f 0x17cc1214b9d8d86)))) (q (q (q (w 0x29c45cb82e104a2 0x17cc2f08b99061e 0x2bc5064b97911a 0x22041288b971733) (w 0x2ddc3464b9782b6 0x234a5bbcb551666 0x2e5c4424bdb8cf6 0x19cc4724b97927a)) (q (w 0x2e5e5cb888297bb 0x109451386630bb1 0x17cc2f086150842 0x109458a442184a2) (w 0x9442f985e10c2a 0x22041288b990842 0x223a210c15b172e 0x19ac15c8239031a))) (q (q (w 0x29042ba834b0b56 0x2fc35f869d085a 0x10961f585f3087a 0x1096212867b1129) (w 0x1f2a331c5750235 0x10944434a278e4e 0x108449e888302b6 0xf2459d870a884b)) (q (w 0x6ac5a681eb078e 0x1b0c4c586f70ec2 0x2fc18785690d82 0x198c4474b158576) (w 0x1a3c3794b978be6 0x2e5e5cb88948d1f 0x2e7a58acb151201 0xd1c2a94b9f8566))))) (q (q (q (q (w 0x19ec5cb45538b52 0x22344428b15031a 0x24f4212888302b6 0x13a447a44258842) (w 0x1b1405f48039006 0x200c2b481ab0df2 0x21b2174c22f05d2 0x240237cc8f509d2)) (q (w 0x21d2174c67b05d2 0xb0c160892109d2 0xba617489011007 0x15d45e684230c21) (w 0x17cc48188fd0847 0x249431685d8962b 0xfac5208575124e 0x634340867b162a))) (q (q (w 0x56c2f985e105d2 0x1094210893d1106 0x2c5659d837a85d3 0x2cee1af84fb07ed) (w 0x1b04361898b0ec2 0x1be41878569017e 0x23d421188ee8df3 0x15a459d4b978be6)) (q (w 0x262c3b08b97061e 0x240436086c3031a 0x178437c82c1017e 0x634211891a8df3) (w 0x1be440189211202 0x19ec0ad85f30bc2 0x1be615989ce8847 0x109417484231105)))) (q (q (q (w 0x2202174c93d0842 0x98c112442185ae 0xab442444238bc2 0xc3c5528423084b) (w 0x98c55a8033110e 0x56c1748885111a 0x108e212822485d3 0x148a401c09f1091)) (q (w 0x7fc1834ab58f76 0x98c09e84229677 0x56c2f082e917a2 0x2e5e51b838285d3) (w 0x2b925e6c32b06d1 0x16243084ae58512 0x111c2f985e117a3 0x29120adc15b05d2))) (q (q (w 0x12ac4a842e98b56 0x56c4444bdf8b36 0x2f862f7861082b7 0x2f8e3258221081d) (w 0x2df25f2c58908c1 0xe7c1934be78662 0x1efc4ef83f697d3 0x2fb60c9823697d7)) (q (w 0x10b25f7c7d30b49 0x17e45dc4bf189be 0x46e2bc811a9773 0x2fce18c808907fd) (w 0x15262a483bb0695 0x2fd62f9844b0c29 0x26525fbc57f1149 0xf4c2874bf988a6)))))) (q (q (q (q (q (w 0x2ff602c812497f7 0x10425ffc3b9069d 0x140c3254c018bbe 0xfc61f885d88a07) (w 0x300e22e85f51081 0x191a602c4a10819 0x30262f18c078b2e 0xccc605c30f06b5)) (q (w 0x303e2cc85c2981b 0x304622e85dd13f1 0x2102034c0690609 0x157c4534c138be6) (w 0x2cac2a04c15913a 0xc6a595c3331256 0x229a60bc6870e8e 0xc3c3c24c19958a))) (q (q (w 0x306e2d786648f0b 0x271a60ec7c31635 0x177455f49c7861e 0x25aa610c5ef183f) (w 0x184a611c2b1095a 0xbfa612c5f10ade 0x177c23042ff8b72 0x184a613c6130c32)) (q (w 0x257c55f4c298bb6 0x184a4afc5dd0b2e 0x260c2a24abf8b12 0x161422386169857) (w 0x30be2f78b26985b 0x156c618c30f13b1 0x25dc4554c338a26 0x1134190840a986b)))) (q (q (q (w 0x270621c89c0986f 0x193261cc9390839 0xf8c2e14c3b8942 0x30fe57183fa987b) (w 0x271a620c4b50835 0xc3c1ff49c7891a 0x2cd40c88b2c9887 0x141a596c239046a)) (q (w 0x143a622c4d307a6 0x31262208c4787c6 0x266a625c46907f1 0x1a743f3499b84be) (w 0x313e1018218989b 0x8645e4cbc90e35 0x2a9609e8aa498a3 0x142a537ca6f0175))) (q (q (w 0x20c05d4c5382de 0x315e0a380ba98ab 0x25b262cc9d10431 0x1f9c302496d88a2) (w 0xf8c220850698b7 0x317e1f4850c98bb 0x2c025e3c5f7178d 0x10fc4aa4b018bee)) (q (w 0x13643354c6187d6 0x178c57f4c638b56 0x319e130830098cb 0x1812634c0910431) (w 0x1eec5c54c6b9796 0x31be158864c98db 0x26ea638c1fb1425 0xf406b4c7383f6))))) (q (q (q (q (w 0x31d6158864a81af 0x25aa4dac26b1369 0x97c1114c778b9a 0x97c2c681b298f3) (w 0x13ac3354c7b83f6 0x18b44fe4c7d8b56 0x32063da879098ff 0x191a641c5e51639)) (q (w 0x321e23c8c858b36 0x1f024d9c2711365 0x10f42184c898d3e 0x55401c4c8b8be6) (w 0x5562c48be08073 0x862646c08514f9 0x89a647c7dd0e26 0x9bc5fa4c9184c6))) (q (q (w 0x3256393894c9927 0x325e2ed844f1639 0x18520dcc1fd0371 0x186264cc4570bbe) (w 0x327622e8c9b84de 0x184264fc2030ecd 0x328e2f88ca18aea 0x1432652c56f1435)) (q (w 0x15fc3084ca782d2 0x32ae0ae850e9953 0x1842656c2991265 0x1842657c5db0be6) (w 0x1442658c5f30886 0x17c43314cb387be 0x32d60a9850a8cc7 0xc9a65bc08b07f5)))) (q (q (q (w 0x2fa65cc5970b36 0x17846484cbb805e 0x26ce22f89b29923 0x2d2a4dfc3eb137d) (w 0x2d2e1f5843b0bca 0xc0a65ec2a30431 0x16ce335898f0b66 0x1b265fc56b0c09)) (q (w 0x11e44b54cc182d6 0x33162eb864a9987 0x31e2663c4d51891 0x13742864cc9855a) (w 0x333615789a69997 0x301a667c2af1335 0x159c3024c078c5a 0x27c626789f099a3))) (q (q (w 0xfea4f5c9eb0c09 0x17946114cd398b2 0x33562c586189847 0x1f7266bc2c30469) (w 0x13746554cd98c3e 0xd142f985509957 0x1240374cdb8af6 0x29d653a80bc8093)) (q (w 0x33762f082630c25 0x319266fc2b3134d 0x1702670c62d0566 0x80c4ab43d587aa) (w 0x3396190836899c7 0x10c2673c34b0859 0x178c6034ce987de 0x148c23c8bbe980f))))))) (q (q (q (q (q (q (w 0x33ae1098766977f 0x102a676c45f1311 0x8a2677c4a10bca 0x2daa678c09d0bda) (w 0x15d46144b6b8bf6 0x33d62ee861299e7 0x2f6267bc03d01b1 0xb6c1244bd989b2)) (q (w 0xacc1154cf98bf6 0xda41cf832a99f7 0x33fe04580ba99fb 0xba61be83d705d1) (w 0x185a680c5ff0485 0x340e2f8845f0bb6 0x34161b483bb069d 0x152a204c4090655))) (q (q (w 0x17f41a4454b8bee 0xd6a683c54d0a9e 0x342658d8333033a 0x342e1c9846906f5) (w 0x26b22a5c5a70a95 0x25f2686c2cb059e 0x2724458497d889e 0x343e042808b10a2)) (q (w 0x1a52688c2b310a1 0x27c2689c0810126 0x106a4f8c49507de 0x4b462a4d159272) (w 0x904054805698ab 0xfbc5f8405784aa 0x115406d4bf18bf2 0x127c3674d17807a)))) (q (q (q (w 0x1b8c5a781808d9f 0x346638287010d26 0x24e411b801d0839 0x346e3f887e70e4e) (w 0x34763928a310835 0x1c2c3154d1f929a 0x2e465c880ba9a43 0x24ba691c57519b9)) (q (w 0x184a497c0330666 0x17d42f08d258b16 0x11744fc4d2784a2 0x34ae18785269a53) (w 0x302696c0af048d 0x12d43354b939726 0x34c62c885249a5f 0xfe2699c3451619))) (q (q (w 0xb40604d3593d6 0x34e62cd898e9a6f 0x34ee2fc84d5164d 0x8da69ec69d18b5) (w 0x34fe3028c4d989a 0xc02523ca470835 0x350e1578d4182ae 0x35162d385f71519)) (q (w 0x351e2f0826917e9 0xc92697c5a11a5d 0x175c21b4d49873e 0x12141fc466f8cde) (w 0x153c1da8d069a97 0x15341dd83489a9b 0x128c0b485109a9f 0xf526a8c3e3089a))))) (q (q (q (q (w 0x114c5f043d58b56 0x114c0aa4d538bbe 0x355e196841c9aab 0x184a6acc45d0c31) (w 0x18426adc5f504b6 0x116c4cf4d5d88b2 0x27a614489e89abf 0x2932550c45b1541)) (q (w 0x97460149d793ae 0x3586254864a9807 0x104a6b1c289042d 0x1d45554d658bae) (w 0x359e34f87ca9557 0x25fa6a0c26b1a81 0x331458e497f82b2 0x33162f284510942))) (q (q (w 0x14421dbc3b70a21 0xfe26b4c3e3089a 0x162c5204d6b93a2 0x35be13788409adb) (w 0x2bb26b8c289167d 0xf7c2e14d7387d2 0xac46324d758b36 0x35e61f4850e9aef)) (q (w 0x10e458e4d7b82da 0x273a58ec3eb0bca 0xe7420449cf8562 0x35f62ed898e8813) (w 0x221a645c3eb1915 0x17bc4204d7f813a 0x360e2f78cdc9b03 0x153258cc5591631)))) (q (q (q (w 0x17dc08d4d858be2 0x30de2f48c368237 0x26da6c3c5ef0cd1 0x15ec68149b78bc2) (w 0x1cee24c873a9a07 0x31125bcc55916f1 0x15a45a64c458882 0x36262e68224969b)) (q (w 0x91a6c5c5dd14c9 0x15745944d8d8bfe 0x2dce2448b729653 0x362a34bc3890d2d) (w 0x344c58a4d8f8afe 0xd6c1e483c7004a 0x120c1bd43c986b2 0x144c517447b88f6))) (q (q (w 0x2c562548cde945f 0x28ba57ecafd1829 0xfea60ac55918da 0x17345954cdf99d6) (w 0x2cae3e2878b0b9e 0x1eac5268d710f4d 0x18143f4898b0f76 0x1f6c3024ceb8aca)) (q (w 0x80c39382368fb7 0x1a3c0d34d91831a 0x6342ae81dd03ca 0x1a8437941dd9652) (w 0x364e0c682030d1f 0xe3c5b286210ed5 0x1f0429385250fca 0x1f346c981a71b22)))))) (q (q (q (q (q (w 0x6342ae83af0d22 0x5ec10181dd0a26 0x1f36314876a83bb 0xe3c5ad86230ed5) (w 0x14940e481dd0f9a 0xebc6c887c10a4e 0x144c0c6855d034e 0x1f363ea85a48ed7)) (q (w 0x218446089351089 0x1f723eac5ef11ca 0x274410f4b658e22 0x11e414483f91b27) (w 0x8da6cac6470c92 0x9a41144d97831a 0x366e2c58c289b33 0x149a3bfc77f1635))) (q (q (w 0x1d843de8d099a12 0x29343be87830f86 0xe7c3264d9d8a26 0xccc4a480bc9b3f) (w 0x11ea6d0c0331293 0x368e52683fb1a26 0x356a6d2c3330839 0xf8c2324da78b16)) (q (w 0x2ea6d4c50b0a1a 0x9f41194dab9296 0xccc2a04dad84f6 0x2f1a6d8c5131b5f) (w 0x17ec2ec4bc78c5a 0x11342834db38c5a 0x29dc43c4db587c6 0x22fc42188d11252)))) (q (q (q (w 0x36e62b388ac9b6f 0x1c0c6ddc79f0999 0x2c6c51382369b7b 0x17e41f784369b7f) (w 0x370623f83f6886f 0x370e34a8c1706f6 0x2526e2c20b046d 0x60a6e3c6870d6e)) (q (w 0x1ec5ac4dc9838a 0x2f40e280890116 0x2d6601981ab0352 0x372e6688d150fcd) (w 0x2bde20d8af70c09 0x6c26e6c6711129 0x12f44874dcf83f6 0x12ec43d44bf897e))) (q (q (w 0x24a225fc4bf10e2 0x9846784dd18cee 0x374633e8dd09ba7 0x245a6eac6711231) (w 0xedc2854dd78ce2 0xf7c253850c876f 0xb5412982409bb3 0x377621c8cee9bb7)) (q (w 0x2bea6efc2d9159d 0x1eec3d24de184a6 0x1fc43f4869f1bc7 0x379e0458de58c0a) (w 0x106a6f4c2d10471 0x1d6c19f4deb8986 0x640448ded8d2a 0x37be59980bf0176))))) (q (q (q (q (w 0x1a2c044831707f5 0x7419f87530e06 0x37bc0898239166a 0x1b1c4c58939083a) (w 0x1fa43f384c30e4e 0xc5e3028af70fe2 0x37be26084c51359 0x2fa327c2050c9d)) (q (w 0xf142e14df1826a 0x37d62f888ce9be7 0x37de421825911a1 0x32ba6fcc581142d) (w 0x5ec4504dfb8b0a 0x1a1c3514dfd920e 0x37fe2ee8da68d47 0x356c30985ef11a5))) (q (q (w 0x380e2f78a1c9c03 0x2102702c5db1b4d 0x11ac6904e078886 0x34864c5876707f2) (w 0x249a704c5131861 0x36aa705c5ef0be2 0xcbc1ac4e0d810a 0xe746cf4e0f878e)) (q (w 0x38460bd821a9b3f 0x1442709c08310a9 0x3ba70ac16f088a 0x344c388447588ea) (w 0x36aa70bc333066a 0x12dc3b44e19826a 0xa5c6344e1b8972 0x348e2f88d2298d3)))) (q (q (q (w 0x153270ec6890fd1 0x5ec0d64e1f8ada 0x17b404e82269c43 0x1da43aa833e9c47) (w 0x334455787f09c4b 0x389e0c68dbe955f 0x8e2714c18d1459 0x1d45c84e2b831a)) (q (w 0x38be09980be9c5b 0x2f2718c08b0179 0x38d63f88e338d8e 0x30b62f985dd1859) (w 0x339e2f983eb19cd 0x6aa6d7c5c91b5d 0x74c0ee4e37831a 0x80c71482170596))) (q (q (w 0x1bcc3e1869d139a 0x5ec37a87bb0a4a 0x3672379c55d0a26 0x1b1462a4e39861e) (w 0x38f637981a69c77 0x8aa71fc1710a21 0x93c1144e418512 0x33c2722c5e71c87)) (q (w 0x122c3b44e47849e 0x39263468dc70902 0x3772725cc390fcd 0x74c2924ddd87d6) (w 0x26415b4e4d8396 0x38f2727c2250452 0x38f62ae818d02f6 0x28ba728c5e90a5d))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c01a4e53861e 0x395619d841c8d47 0x395e2fd82db159d 0x39663f887271c55) (w 0x24aa72dc0330359 0x11343f14e5d9272 0x39862b18d9c9cbf 0xd62556c3331559)) (q (w 0x352533c52314ce 0x5ec10b4e638136 0x399e18783fa9ccb 0x2aca635cc6b06b9) (w 0x39ae0458e69861e 0x39b626b84390a11 0xf3a737c30f1b81 0x1ec05e4b6196c2))) (q (q (w 0x5f418c85269ce3 0x39ce19d8b1882fb 0x22c3ef418f831e 0x2a9e2208aa69ceb) (w 0x142273bc03306bd 0x62c346450987ca 0xae43354e798e02 0x39f624189ac9cf7)) (q (w 0x1a5273fc0190839 0xa040724e81803a 0x3a0e35a86e881cb 0xaf43824e85832e) (w 0x17fc2aa42bd858e 0x3a1e2548c6e858f 0x16fa744c9cd1715 0xc41ae4e8b87d2)))) (q (q (q (w 0x77c0f285429d1b 0x3a462248cf69d1f 0x14ba731c1611cc5 0x8405e4e938bc6) (w 0x3a5e00e81aa9d2b 0x2daa74cc33f0032 0x4d45c84e9b89ba 0x3a7e1d6841c9d3b)) (q (w 0x1a52750cc1707ed 0x11a41fb4ea39caa 0x3a963a7837b0636 0x2ed618a8bb507ed) (w 0x3a9e2e485a50a85 0x123c26687510f25 0x106c20e8c4b075a 0x3a743f389390cf2))) (q (q (w 0x262c1fd83f9071a 0x1f723a8c6050fd2 0xce45be4ea988d6 0x4ec5c84b7d8836) (w 0x1d4633f87511d57 0x22b2756c143006d 0x2df43b44eaf8cf2 0x2df63e189390d1a)) (q (w 0x3ac63848797091d 0xdbc1b683e308c5 0x169c2fb8a1c9d67 0x2da62ff8b689d6b) (w 0x123a75bc32d1c95 0xeb437f4eb986f2 0x1e4c33f848e9d77 0xfec1fc838d1d76))))) (q (q (q (q (w 0x1fa44c58c4b0d06 0x1a0c3a84ebd8c0a 0x3afe33f88aa8ea3 0x224a760c4dd18bd) (w 0x2182761c67f173e 0x3b0c427885f16d6 0x21e2761c6790cfe 0x19fc7618847173e)) (q (w 0x37ac03a8d15096a 0x63c03d808516fa 0x2ed43a880890f86 0x144c3f4898b0f76) (w 0x3b0e30287e71272 0x3a5a606c0331819 0x3a5e34a841d0042 0x3b1620e83ad067d))) (q (q (w 0x106c20e83ad1d31 0x1fc437d8e970eb6 0x22430287e71272 0x11a420d4ec780f6) (w 0x1a5c52a832f06f6 0x3b1c5a6830f149a 0x262c3f886fb1d2e 0x1d8c3f389390fd2)) (q (w 0x1ec04486050fde 0x1d6c7628af69d8f 0x18143f389390d2a 0x2fa762c07b0112) (w 0x1b1c762802105da 0x3b1676386050fe2 0xf3a764c7a30999 0xcd419786950ef6)))) (q (q (q (w 0x2d34187869714aa 0x1fbc3b187e91d8a 0x7dc03d80890c0a 0x11a403b4ec59d8e) (w 0x2d3452683350d2e 0x1fbc3b187e91316 0x3b1203bc3ad0112 0x3b0e34187511d86)) (q (w 0x1d6c1bd8e6f067d 0x12a44b58eae9cdf 0x39ba757c5e70566 0x3abc75f4ec58d2a) (w 0x1d44042884b1146 0xc541fb47519d86 0x11ec75fc37b1d5f 0x1a0c3a84ec38d2a))) (q (q (w 0x6346e28a1e8ea3 0xc6473f8e251d8f 0x2f4625838d061e 0x1b1c39383f907f6) (w 0xeb43f4898b0fe2 0x1f9c49c841b083a 0xb0c3e64ecb8c0a 0x3964594868d057e)) (q (w 0x1f363f387c3031e 0x2d3403b86971d89 0x1d8c3f4898b1bda 0x1ec04483ad0fde) (w 0x8e417381aa80ef 0x1dc5aa818b0042 0x3b2c044807b0f9a 0x1fc437d86c70e4e)))))) (q (q (q (q (q (w 0x24e420d841d075a 0x1d4443e86050fce 0x21e41258b2085cf 0x1d461578d108d2f) (w 0x218442789c510a1 0x179c3a8822a8f9b 0x25ce4b988e496ab 0x230c4358e9b11c9)) (q (w 0xb545a94d1191b6 0x234447188790bfe 0x7640cc4b53924a 0x236a766c1a9035a) (w 0x1432767c81718be 0x20544658ed187ca 0x3b3c5d58ed3918a 0x3b4446d4ecf88f2))) (q (q (w 0xfe423c8a87102e 0x271444a4ed58256 0x4443388ed30166 0x12d420b848f0296) (w 0x3b4e27a812b08f2 0x23cc4118ed1122d 0x3b3c76a8ed31576 0xdec37f86dd0f26)) (q (w 0xb41d6812b09ea 0x2df4738841d1722 0x2dc1fc8c4b08f2 0x1fc436382e70a2e) (w 0x63c57b84b51272 0x1d8c60687e70f86 0x144c5da817d0fde 0x18143f4898b0f76)))) (q (q (q (w 0x2184156823e981b 0x92c57d82410486 0x13044418b411102 0x21403d8b7d1bd6) (w 0x5f45da8c0d00ea 0x262c1738513031e 0x1f0c49c87e90f76 0x8fe57b86050fce)) (q (w 0x123c7258ebb0f25 0xfe41fd838d1896 0x2e42120c7e91316 0x1fa44c583f909ea) (w 0x3a5434a4b7d8c0a 0x1074002833e981b 0xdec3818c0d0ea6 0x1f9c49c8e9e9ce3))) (q (q (w 0xc3c18c8e711d2b 0xfe41fd8c4b071a 0x1fa44c587f10d8e 0x39c630287e71272) (w 0x107475dc01d0351 0x1dc20e4ecf8042 0x24e43f886fb1d9e 0x8345ab4ed38fce)) (q (w 0x147432187dd04fa 0x11a423683f70a42 0x1fa43fe898b0fce 0x2d5e1738882841b) (w 0x234276ac671091d 0x2cc3e64bb39766 0x92c11182ad1daf 0x1e8c26681111102))))) (q (q (q (q (w 0x3a7c05b84170e12 0x2dcc3f389390ce2 0x2d545d9820d0fd2 0x1ec769817700ea) (w 0x83c3028e71010a 0x2d5c5aa8bb30cfa 0x8fc7388075010a 0xb4a106c2e715ee)) (q (w 0xdec10487331bd6 0x8dc34581e50cbe 0x39645948ea3176a 0x1c9c289818d031e) (w 0x1fa43dd898b0fe2 0x106c20e83ad0f86 0x22430287e71272 0xb4a11fcecb00f6))) (q (q (w 0x2ed435a8def0e66 0x6ac0bb831703b6 0xcd411c85c90412 0x62c68d80211d9e) (w 0x1bec393823f00ee 0x1fa43dd898b0fe2 0x106c20e83ad1d96 0x83430287e71272)) (q (w 0x1ca010c87d05ce 0x4e4099807781ca 0x1a5401b8b350416 0x39fc1bd86cd0d4e) (w 0x312c1c6830f0632 0xfe41fd80bb017a 0x39620d841d075a 0x8360b484a91b51)))) (q (q (q (w 0x1bf211fc2d9178d 0x238a0dfc183037e 0x2c5448c42e78ce2 0x6f40cc4b159242) (w 0x3b346e481830356 0x66634b88d08307 0x1d2234bc6710999 0x2f41d68033004e)) (q (w 0xfec625838d083a 0x1fc4363802107f2 0x1f9c49c87e91316 0x220a5aacaf70c0a) (w 0x2ece2668b578cf2 0x2f1e0a8816910e5 0x3a5c34a8dc91d9d 0x1ea45d94e598dce))) (q (q (w 0x1bec044807b1cb2 0xeb410780210fe2 0x11a43f38939083a 0x11ec3028b5515ee) (w 0x396457b841d075a 0x24e45aa808900f6 0x18143f886fb0fce 0x25aa5d9c20f0042)) (q (w 0x238c47285eb0566 0x2182738c8dd10a2 0x269c60482b30c5a 0x208c0b38da89d2f) (w 0x223474b885f122e 0x18ac3ee4ecb8c06 0x37c40168eca9d9f 0xfcc1bd84891ce2))))))) (q (q (q (q (q (q (w 0x21436380b7082e 0x24e4044807b1cb2 0x18143f886fb0fce 0x12f42648479041e) (w 0xeb425a84691766 0x24e45aa8af7083a 0x2ece01086050fce 0x1a4c37486e50305)) (q (w 0xccc19a8ecb8d16 0x13341bb8ea50066 0xeb43f4898b0cf2 0x1ec72c87a9083a) (w 0x1bec3f389390112 0x19b2769c6050fe2 0x8a432185e70bd6 0x7ac0d681cf0396))) (q (q (w 0x1f740c282090e0a 0xcd4388869316b2 0x3a941a880330666 0x19e4266837708da) (w 0x220c769822f04ee 0x1ff436380b70c06 0x2bdc20e83ad00ea 0x22403d8e590f52)) (q (w 0x1bec3f3893916aa 0xfdc10780210fe2 0x18143f4898b1766 0x3b4e27c80be839f) (w 0xdbe00f858106dd 0x63471b8dc90351 0x3b663498ded0dca 0xc2c46a836f1da5)))) (q (q (q (w 0xcb436388dd06f6 0x1ec72c841d075a 0x1f9c49c8b550112 0x83c01087f10df6) (w 0x262c5d983f70612 0x2bdc25b86050fd2 0x105c0e784f108c6 0x1a0c05b83f30c06)) (q (w 0x2c5443041cf839e 0x3384424436f9252 0x2c562c08eb288c7 0xdbc58a846311e5) (w 0xfcc301867f111a 0xcb404280b7082e 0x262c1fb801f0612 0x1f9c49c841d0fd2))) (q (q (w 0x1fc43638df10066 0x12f426488830c0a 0x2d540108bb3039e 0x83448f41cf95ee) (w 0x3b52231c85b1222 0x17ac1154b158f36 0x33865bf84631767 0xfcc3018b150912)) (q (w 0x133425a80b7082e 0x1ea420e83ad08d2 0x1bec3f389391cb2 0x1d410786050fe2) (w 0x2c56044807b010a 0xddc266867119c1 0x105c1f986030636 0x10741d684b5016e))))) (q (q (q (q (w 0x24e472c87a90e9e 0x83c3f886fb0fce 0x18143f4898b07ee 0x3ace260837a99c3) (w 0x7cc0d681cd00c9 0x11b43ee82090e0a 0x61402a8eb3099a 0x1ba4372814b0306)) (q (w 0x1a4c5ac86ad0db2 0xcd405f87110d16 0xcc199830b06a6 0x1b1c58a83f719c2) (w 0x1d43f4898b0d66 0x1ea420e83ad010a 0x24e4044807b1cb2 0x18143f886fb0fce))) (q (q (w 0x234a032c2e3041e 0x3a9a0a5c8d112ee 0x6347158237059a 0x2d9c0a581cd862e) (w 0x12245bf84630bd6 0x105c1f9860306f6 0x1f643e18727016e 0x83c3f886fb1cb2)) (q (w 0x18143f389391bd6 0xe243b4435388f2 0xd4c19a8e770d1a 0x1d43f7876307ea) (w 0x107403d8089010a 0x18143f389391bd6 0x5a416b830086a7 0x244449082ad0496)))) (q (q (q (w 0x6aa231c85b119a 0x3b5a36cc1a91b92 0x2d9c4404b1585c6 0x118c2f58b15055a) (w 0x73408880b7082e 0x39643ec87c30e4e 0x1fc437d87e71272 0xdea0e6c605041e)) (q (w 0xfdc0e684638616 0x1942648deb06a6 0x1d425a87e91316 0x396420e83ad010a) (w 0x1f9c49c808900f6 0x83c30287f10df6 0xb642f385b280cb 0x21d4490891f02a2))) (q (q (w 0xb4a0e6cb7f10b6 0x2ecc0e6435383ca 0x12f403a867d16fe 0x2140e780650976) (w 0x8457b84b516aa 0xd5460b402190fa 0xd543a44065801a 0x107405e83ad001a)) (q (w 0xe3420d8c4b039f 0x13322d9c3f907f6 0xeb4345879f0cf2 0x1906320821e96ab) (w 0x2c8a5accde702f6 0x3a6c4604b678b2e 0x22bc43388bf116e 0x5ec14b821e9767)))))) (q (q (q (q (q (w 0xaac0e1872e99c3 0x87c0e985948e5f 0x22c4755824083a7 0x3e45c84deb8c0a) (w 0x1a7c0bd821f0482 0x1fa44c583f90fe2 0x73a07ccdeb0c0a 0x1f9c07c81cf9272)) (q (w 0xe3462587f10d8e 0x1fa44c583f907f6 0x3af420e40f98c0a 0x1fc434f8b591162) (w 0x2aec1fc87e71272 0x1fa44c58af701f2 0x73a07cc0210c0a 0xfe41fd838d1896))) (q (q (w 0x37ae7688812839f 0x2f45c8802d0256 0x11e425a88b714b6 0x73c28b83f907f6) (w 0x1fc436387e91316 0x165272cc6050fce 0x81c7268c0d0fa2 0x5ec28d8a69043e)) (q (w 0x1eec34f8e591bce 0x73c1fc83fb071a 0x1fc436387e91316 0x37aa606c6050fce) (w 0x296c0b480bd005a 0x2aec5ac884d116e 0x73c28b80f9181a 0x1b1c1fc83fb08f2)))) (q (q (q (w 0x1fa44c587f10d3e 0x12d401086050fce 0x1a4c37e40f995ee 0x2d662fd8248839f) (w 0x204a606c08b10fd 0x846064de798be 0xf9402540f981f2 0x43c285859d08ca)) (q (w 0x12a474382b10a1a 0x1504766459d82d2 0x26b435a83b10dd2 0x37ae0d481ad03b2) (w 0x3e404480270179 0x3e630287f10d8e 0xac41808b6b04e9 0x22fa72cc2d902a2))) (q (q (w 0x22c472c8ea78cfa 0x23045be8a4f0d06 0x12ec25e84b510ce 0x8430180b715ee) (w 0x22c5be402181f2 0x8607c8af70042 0x3e614a817f043d 0x3ab272cc02110f9)) (q (w 0x33641204ead8032 0xcfc09c82070a26 0x2e4400c80370d2a 0x1a9c3aa841d017a) (w 0x1b1c262837b0ed2 0xe343f389390fe2 0xc3c18c8c4b07f2 0x1fa44c5808b07f6))))) (q (q (q (q (w 0x57c6d44eb38c0a 0x3b460ac8d5e9d7b 0x21144138c7f1085 0x20a263fc82f1076) (w 0x20aa76ac8311d36 0x29dc4394ed79cb2 0x3b761f183689db7 0x25fc4354edf8aee)) (q (w 0x21ea4bfc7eb11ca 0x2c4a768c7f91da2 0x9845c34ee183ca 0x26415682229dc7) (w 0xe0a773c2611dcb 0x93c5074ee989a2 0x1bc40c14eeb8132 0x1bc628a87110dbe))) (q (q (w 0x3bb612385d31811 0x27da76dcedb1195 0x301c45c4eef849e 0x220a778c8bf1182) (w 0x288c60b4ef38cfe 0x1960328333031a 0x288e188832f143d 0xc1a01cc45b0071)) (q (w 0x3bd6130816f16f6 0x3bd44888ccd122d 0x3bde2f584229deb 0x238c4288eeb1185) (w 0xce40c489ac9df3 0x218477588d29df7 0x238c3a889729dd7 0x3bf613f87dc92e7)))) (q (q (q (w 0x18b460389c910b5 0x270e77389c29dff 0x20aa77ccef91065 0x3c0677c89c39386) (w 0x287a781cee710b5 0x120604784810916 0x2f12782cb9f10a1 0x93c4684bc58016)) (q (w 0x27f44274f079086 0xd2784c62d1196 0x2e7c430403580ce 0x3c360ac8ec09e17) (w 0x202c41481671d81 0x202e41d8845104e 0x21e448b8f0d1045 0x5640b6880e9e1b))) (q (q (w 0x3bae7758844901f 0x28f628b8d5f1479 0x892173c67905cd 0x179c4188f0f84c2) (w 0x1c02788cb81055e 0xa5410f4f1383da 0x71c10f4f1582ea 0x18943ee4f1782ea)) (q (w 0xc3c1858a231c2e 0xc3c76546258102 0x16041b44ecb8026 0x1e9278cc45b07c6) (w 0x22320e9c17b03a6 0x35c43d54f1b934e 0x3bb26b8c3f70f4e 0x3c6c158884f04aa)))))))) (q (q (q (q (q (q (q (w 0xccc7664eed911a 0x19c3514f1b86aa 0x74478ec1ad00cf 0xc3c67541d1838e) (w 0x5d40e8821699d7 0xb3c165870100aa 0xdd41c38ded1c52 0x344c3a786250636)) (q (w 0x204049868d0d5e 0x5d44a046258406 0x224a357c17b0406 0x3be44584f1f8ce2) (w 0x3bec3758ecc9df3 0x2972375c1a90e02 0x2232790c8d3180e 0x3c961848f2396ce))) (q (q (w 0x24444908e9b10e9 0x3c644794f27919a 0x1d2c197831a9e53 0x123c3c987970dfe) (w 0x1c2c3b2474b871a 0x14523c9c32f0666 0xc6c3a487470672 0x1d2c31c87dd0f26)) (q (w 0x1c2c7674f2b871a 0x23b2767c32f0f26 0x58c488883d1abe 0x3cb6488883d10b6) (w 0x3cb4797cc071129 0x3cce0b18d5e9e63 0x3cd642782b11185 0x220a79bc25501a9)))) (q (q (q (w 0x11fc3b44f3985ae 0x3ce45ac4f3b8912 0x7ce0f98f1296b3 0x3c4e48884a910b5) (w 0x12a44294f3d96ce 0x16042984f3f91d6 0x3c4c79f8f418b2e 0x301a798cf311e87)) (q (w 0x1a8c0d44f458952 0x1a3438081f303b2 0x237478c88d49e8f 0x3b2a7a4c8db1066) (w 0x190a765c33306aa 0x3b7a149c6230526 0x20cc46a88df0fd6 0xdd475c4f4b91b6))) (q (q (w 0x18e03181f89d73 0x19c0d541f9879a 0x2c947a381a680cf 0x288c3b28ea89e9b) (w 0xfe41fd817b071a 0x3aa619982031342 0x3d3e516819d06bd 0x3d460d381850e01)) (q (w 0xfe41fd838d182d 0xdd475c8ea09ea7 0x3d5613f876e9d43 0x25fc4194f5788d6) (w 0xac4180497f91b6 0x238c254897e9eb3 0x14d24bfc8db10a2 0x211a7adc5e30c8a))))) (q (q (q (q (w 0x26827aec8790952 0x3d427afc09302f2 0x85c14a828b03d6 0x6745164f518406) (w 0xe241418f4e9ec3 0xfd4235848f0ede 0x6aa235c0910f36 0x34640c28a2d03b6)) (q (w 0xd54185837b0c52 0x80c0ba846b07ee 0xd540d6446b865e 0x3d5c15583f7038e) (w 0x80c235821704fe 0x118c1fb446b8122 0x1f742358f3b0c42 0xcbc39682031c2e))) (q (q (w 0x1a543cd8ea088c7 0x7e602381f888d7 0x3d1a310c1e300a9 0x18a0e3c1c71b5a) (w 0x1c02031cf1d0342 0x3d6c632462983b6 0x22dc4bb89168e5b 0xa0c3ee4ea19232)) (q (w 0x3fa7abc2331e9f 0x8246d682330502 0x634351805f03e6 0xdd41c88ded1db2) (w 0x17e34683f5182e 0x3fe4718c0711b9 0x81c7678efd0431 0x2352140c7931446)))) (q (q (q (w 0x3fc4724ed99e82 0x213207fcef11372 0x35dc42647cd8f9a 0x31927adc8b91dfb) (w 0x2e044694f63855e 0x1f440e94f659182 0xc64103869503a7 0x9845bd82228fa3)) (q (w 0x3d967b289289ecf 0x208c47983c51d19 0x3a3662f8d5f0a1a 0x4c4177820503d5) (w 0x123c15c829718d2 0x1c242fd8797164e 0x301c79388cd0e16 0xcd41404f6988f2))) (q (q (w 0x3c647b5c8f30503 0x3da448b8843123e 0x12d420e832d075a 0x24e43f8869f0e86) (w 0xfe41c68c4b0fce 0x1fa44c583fb0612 0x2dac43a4f6d8c0a 0x3dc66038f6f919a)) (q (w 0x12f423c84b51126 0x1fa44c583f91eda 0x2d9c4904f6d8c0a 0xfec1848f6d1252) (w 0x3db630287e91316 0x58c0188c5f103d 0x20f4796885b06be 0x3da41c48c071222)))))) (q (q (q (q (q (w 0x11a47b884bd098e 0x24425a847907ea 0xc2c19a8a229ed3 0x3dd61848b669ee7) (w 0x3dde4368b6b1189 0x3da67b48f2507ed 0x3de60408f730839 0x3de27bdc45b188d)) (q (w 0x2a467c4f7d8986 0x208c1e28b0e9eff 0xfdc23c8c5f0a1a 0x23cc7bf88791efa) (w 0x217c25a81631ef6 0x1a0c48b4f818122 0x3da442188d11f02 0x262c3f8869f0e86))) (q (q (w 0x1d8c3f389390fd2 0x2bdc7b686050fde 0x3ae27b4c8951cb2 0xa5c3e784b90ef2) (w 0x87c5d6859516b6 0xfe43d28c4b1e2a 0x12a4799459582f6 0x232c5b588728ef3)) (q (w 0x3c560ac88468f9f 0x3ddc3e78f7b0ef2 0x107400c8eba8f9f 0x130c1bd8d131d77) (w 0x2dac4144f33898e 0xc5479987cf1062 0x2440bd84b5061e 0x1eec4c58d709e67)))) (q (q (q (w 0x21da799cf331ae3 0x233a5b4c86916d2 0x2da45b58f6d9d6a 0xc5470d868d031e) (w 0x1f9c3e184b51ae2 0x3ccc25e86050fd2 0x24e43f886fb0fd2 0x20404986050fce)) (q (w 0x169c2bb854c9e67 0x386c346818f124a 0x1f9c3e183150cda 0x3dde48b86050a2e) (w 0x1eac5d6829516b5 0x12dc7bb83f70f4e 0x17ec7c089170972 0x24e4799884311a2))) (q (q (w 0x5ec3f787630fce 0x1eec2ca80810126 0x1fc434f87e91316 0x2d6e72c8af70c0a) (w 0x145c6b887790ff1 0x12dc75d8ec29ae3 0x21846b889190972 0x2045ad88451252)) (q (w 0x5ec2ca80910126 0x1bec57b8e591ed2 0x1eec4c587f10d3e 0x18143f389390fd2) (w 0x203c62f88108b2b 0x2d6e0a98da8901f 0x3aba2cac6790b29 0x3a326b8c37b175a))))) (q (q (q (q (w 0x245c0b78f7b1ed6 0xc2479188e31086 0x2d9c7b889209d87 0x23447bf88789ed3) (w 0x3da44948f6b9086 0xc241c68ec3097a 0xfe41fd8c4b08f2 0x17ec79a4ec3896a)) (q (w 0x178c2cb8b27131e 0x34447938b41112a 0x34447be8f309a23 0x34461848091096a) (w 0x210c4688f81122d 0x344668889291e63 0x3cc47b4cc071119 0x225468883f708f2))) (q (q (w 0x11e47ba83f69a23 0x3dac25a8f711ede 0x3b0c44a8d11097a 0x15c0944d119272) (w 0xb5405483e907ae 0x245c4b088790a1a 0x3c8c471884311a2 0xfe41fd84790612)) (q (w 0x3b0e15889a680af 0x3c8e4358875108e 0x3cd444180a91dd9 0x2162776c88d134e) (w 0x3b0e48888db1d86 0x20cc413859d1079 0x16767918ec31dda 0x1d420b83f31e7a)))) (q (q (q (w 0x11e41fb83090122 0x1d420b83f30b3a 0x954590459d8122 0x234443c8b218152) (w 0x15c2ce88e31086 0x12d468884bb0992 0x86c5d687d080af 0x16760bd83f907f6)) (q (w 0x245c7bf84bd10f1 0x3ccc42188d11f02 0x5ec75d859d112a 0x1d8c2ca80571272) (w 0x2bdc3f386fb0fde 0x1fa44c587bb0c06 0x396430287f10d3e 0x13042628d708fa3))) (q (q (w 0x3aec2ce8d130fa2 0x180c2ca805702f6 0x1a7c37d8af71cb2 0x1fa43dd898b0fe2) (w 0x1fbc3b187e71272 0xb5c59340578c0a 0x12a428545958bf6 0x9542fd82428b3b)) (q (w 0x210c46887d185ae 0xd72688c92911c6 0x116c6294d71804a 0x3bb610386949d87) (w 0x1e9410d83191a16 0x3a7c0bd83f907f6 0x3c8e1028f4c9a17 0x1d92798c74b0839))))))) (q (q (q (q (q (q (w 0x6143ee83b10a8e 0x34643b68ea906f6 0x1a4c7a986950d5e 0xa3c07a8073000e) (w 0x3d7c3e187270fde 0x8646258d1b0fce 0xfe41fd838d0406 0x26840ba87e91316)) (q (w 0x1db630287f10d3e 0x12ec3a482810839 0xe343b68f310972 0x262c1fc83fb1896) (w 0x1a7c7af89390fd2 0xa0630287e70fe2 0x11ac15d8f6106b9 0x13343b783ad0756))) (q (q (w 0x1f7433c846d0f52 0x1ec47a88d970e22 0x1fa44c586fb0e4e 0x2443f387ef0ec6) (w 0x20434686931a26 0x3d7c1018d1b0502 0x1db630287f10d3e 0x8dc754c18d1bd9)) (q (w 0x131c7be8f33883a 0x169279ec0810406 0x634714854703ca 0x3a943ee8e170eca) (w 0x1f0c1bc837708da 0x1dba7b0c7d90406 0x151c38887dd0506 0xa0e10187c3145a)))) (q (q (q (w 0x1c4410b8f550fb9 0xd74141818d033a 0xeb41d583b108d6 0xa0e3d48203099a) (w 0xa0a235c5e30a65 0x1a4c68980911ec2 0xa0e49c8f3d0102 0x25041658627050d)) (q (w 0xa1e1018175042a 0x634714865f0a8d 0x6f402a81d08cbf 0x1c443ee827f0556) (w 0xe1c14382170cbe 0x1314071837b0616 0x52414186250982 0x80c3e189391e7a))) (q (q (w 0x1cac36b8d130122 0x1ab400386cb0d0e 0x3aa2071c0810d16 0x24e420e823708c6) (w 0x2043468d130406 0x63432e8b64837b 0x6f413fc237046a 0x1db407183f71d72)) (q (w 0x262c35986fb0e4e 0x1f9c3f787630fd2 0xa04689879b0122 0x1fc434f8f5f15ee) (w 0x15c30282031a36 0x3b6446e40e39cb2 0xfdc1858f32837b 0x38c25c8e1b08f6))))) (q (q (q (q (w 0xa040408d130d1a 0x1fa44c5872715ee 0x1fc434f8f5f1272 0x18141018d1b0fce) (w 0x6840fc40e380ae 0xf340e880471e3a 0x7e6343870d0d52 0x192c42e84a91225)) (q (w 0x61402a81f88503 0xc5434586ad02f6 0x1a1c36b8149061e 0x5ec0e38a3483f3) (w 0x71c3bd81f8838f 0x11c03141f9861e 0x7e41d583b303a2 0x3cf40a481c7030a))) (q (q (w 0x5ec49c830f062a 0x1b5c3548d130122 0x18e04086870e1a 0x71e5d68469091d) (w 0x5ec0e3806307ed 0x18e689879b0122 0x12e470d847b1d5d 0x1a4c3468f5100c6)) (q (w 0x268410b80811a26 0x3d7c68d80e302f6 0x2bdc72c80570406 0x1a7c37d87270fce) (w 0x1eec4c587f10d66 0x107202bc6050fd2 0x18e1038c171446 0x864071cf2b0839)))) (q (q (q (w 0x121458f806303a3 0xfec62583f90912 0x1fa43f389391316 0x18e30287f10d3e) (w 0xd740d581ed079d 0xcd40128775030e 0x3a7c3a48703135a 0x74475d8175040a)) (q (w 0x2c7c3f7876300c6 0x312c1fc8489090a 0x1f9c49c898b07f6 0x1fc437d869f0fd2) (w 0x1bac6f540638c0a 0x172410282a103b2 0x86c10f81a9035a 0x18c0008179001a))) (q (q (w 0xfe41fd8c4b0912 0x1f0c3f8869f0df6 0x18143f4898b0fce 0x305c78d841c80c7) (w 0x171c1fa8643071e 0x3aec34586e90422 0x61e04080930426 0x3aec3468e9f1e75)) (q (w 0xfdc0e8c0810126 0x1fc437d8213030e 0x262c3f389390ffa 0x61e03186050fd2) (w 0x3dcc70b846d0fb9 0x7e60408939083a 0x150c2d084210cd5 0xcb46f68f49164a)))))) (q (q (q (q (q (w 0xa0e4f38f7a8423 0x20cc42888db11aa 0x17dc2d38e1e850f 0x19a2231c88f0843) (w 0x1072312c5fb05ae 0x171431188950422 0x12d40ba82150c86 0x197e19f841c8423)) (q (w 0x85c14882a11e9a 0xdd41c7867d0422 0x19c433f81f90636 0x1bec689874f0eb6) (w 0x24e43fe87f10d3e 0x20404987e90f86 0xc2430287e7030e 0x220a0fcc06307ea))) (q (q (w 0x17342e786691682 0x190c2c888950a6a 0x84625a84c308da 0x1d243818f7d1b75) (w 0x1b2e49c8e9f0126 0x213c46582831189 0x225414386251062 0xc2c1c786430c3a)) (q (w 0x12d444682110d96 0x1fa44c58b1f0ffa 0x85433f86710612 0x1fc437d89391d76) (w 0x18143f383f503f2 0x396457b805700c6 0xdea0fcc0570cfa 0xd6a108cd131d3e)))) (q (q (q (w 0x45a012c335004a 0x39c0f681db029a 0x1c3c3ee8623135a 0x7419d801b0356) (w 0x1b3449c841d0032 0x1e7c34b837b0dba 0x1b5437d8f3b0e06 0x121430287e70fe2)) (q (w 0x19fc74f848908d2 0x12240e881750422 0x61c0fc83f708d2 0x2bdc72c80630102) (w 0x1f9c49c87f10df6 0x1fa44c58057163e 0x164c791401b8c0a 0x37b42898b790fba))) (q (q (w 0x29341bc846d083a 0x24c04081d10422 0x5ec5b98ebb1a16 0x1bec57b8e590036) (w 0x1eec4c587f10d3e 0x18143f389390fd2 0x1214071401b80ae 0xfe41fd8c4b0432)) (q (w 0x1fa44c58b1f1272 0x1f9c3f8869f1ebe 0x151a031c6050406 0x76c03340e3831a) (w 0x11c68c8185145a 0x1a1c354820302ea 0x39c31c821681cf 0x38c38887dd0c46))))) (q (q (q (q (w 0x131c1ac867f0292 0xeb41d583b30762 0x12141fa84891e76 0x1f0c35986fb0e4e) (w 0x262c58f87ef0ec6 0x1a3468987e70fd2 0x18c04086870dae 0x1a7c7af82031a36)) (q (w 0x3d82073c6050fe2 0x204349898b0e4e 0x19c43f8869f1ebe 0x80c68d80631a26) (w 0x53630287e90fce 0x61e3d4867d0999 0x19a40e8c5f7111d 0x34640f382b9112a))) (q (q (w 0x85c0ba81a5033a 0x80c34f8727096a 0x69a0d2c3b10766 0x1c140c28a2d03b6) (w 0x188c0d282150542 0x38c38887dd0c3a 0xeac1d8831b06ba 0x5340c38375075a)) (q (w 0x19c407383f71e7a 0x20468986930e9e 0x1c9c57b8e5900c6 0x1d8c3e189390df6) (w 0x1fa44c580570fde 0x1f9c3f8869f1ebe 0x6c30282031a36 0x28d40ed8a2c80c7)))) (q (q (q (w 0xa843498705030a 0x268410b80810522 0x3d7c68d806302f6 0x1a7c02b801b0406) (w 0x18143f887270df6 0x36941aa81828037 0x18e18d8057883a 0x22543e8814b115d)) (q (w 0x1fca073c8831056 0xcb477a88b71e32 0x5366d4883a8297 0xcb47a4888d0296) (w 0x6b40f484170c06 0x1c2c3778ecd0a6e 0x3f409582ed083a 0x11e449c84b5091e))) (q (q (w 0x13cc0d687090f2e 0x3c37e828504fa 0xc00a8311001a 0x1b94377874700c6) (w 0x24e41f9870b0dfe 0x312c3f886d10df6 0xfe41fd838d0612 0x3a7c30287e91316)) (q (w 0x1b940df40639272 0xeb41d58d7081fb 0x3f43a6870b0636 0x18c00280011d76) (w 0xfe41fd8c4b071a 0x1fbc37d898b0ec6 0x24e430287f10fd2 0x236c5d588b680c7)))))))))) (q (q (q (w 0x18a0a5c9171196 0x316c00d8af71cb2 0x37606e807280c7 0x7c40f580df1779) (w 0x3b340d481ad0312 0x1a5400a800d001e 0x1e7c266813101ba 0x1c0c1bd8eb10dde)) (q (w 0x3c9a007c38d0e16 0x131c6db80df9e5e 0x396433c8479001e 0x1b4437d87ef0036) (w 0x2bdc62580630fe2 0x1fa44c583f907f6 0xcd420e400f8c0a 0x474f874900c7))) (q (q (w 0x9542e982448307 0x178c32382d50152 0x22bc4ad88671162 0x23720c3c82f1172) (w 0x230a0d2cbab1eea 0x61c0d288cd199a 0xfe423c80e70992 0x18143f4898b07f6)) (q (w 0x6660548198830f 0x210c468887911c6 0x39c2648187117e 0xe340c1800f08f2) (w 0x262c1fd8c4b07f2 0x18143f389390fd2 0x3e72c8af70036 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,228690356059234397440128882686161058078740),(13,50779349004302458756177961),(16,50779349004302458756079641),(18,99135754523020228232028167),(26,3033260698473373668458812721434415871169708036),(28,68009493660596985775947921),(36,62871706577752443885592712),(39,5801001902343641559859667077931025),(40,279256165937225748),(43,255941823762088057563682456636336873280411958916464644),(47,8559163104883030401602798135341377234769066050884227069865916654392754180),(49,188022327418887),(50,3300651863963010237463783144844842611832406022),(51,1814678264449886429628391664237996152915349817181549412356),(52,58337681387904169407537289),(57,1932071729677631507),(59,8701851945351879022627333664309267),(75,25389360799403214108672004),(92,3394583733124747919368),(105,1121498015665127448),(107,65289410679062857111486612),(110,15827531612268540362771),(111,76472675225526262575841310),(112,8302003217603390636168),(113,108202919607636518030991401),(114,4783975407861244568790436669063792274973073428),(124,11363649248705133256724),(126,1000285776880560203029144551428),(127,626473225859263247584059719732),(140,2398346975800010727444),(141,17114652841),(145,57429843203460139597349006),(165,8264699844156526608436),(166,5030587293581873214100217961119768),(167,725165861937872926),(170,1148554810553467081),(173,8412530502476195242009),(190,107598235323386772274356229),(193,846781213521977219565503422471),(199,108203325431501441642864647),(204,5111645120290419788501247699894302),(220,1044936279962296456),(222,9334935312383825477696),(225,220455974060076),(227,59157704398011392666285937046048768028),(230,4624939093347372650784298522361884),(231,17531416866987303042596868),(232,17114783846),(233,67797849085458154250345060816981925908),(235,128452353101016640017170444),(238,886396201694690895436865437737),(249,1783457341564592145),(262,5132063715993626837453504102244504),(264,6936819320260376564887925991579654),(278,1139514072167260308),(285,31435871731111197359398950),(287,9408979015306088816799),(288,933444269863787532729649954836),(319,8377645419076633698935208963096617),(320,626473226745175372667871297564),(323,67102466970721374605377560),(329,14020088505352482938909),(350,1819524072808636460),(355,130857387475127),(371,138551351042169),(372,9408974512256620175567),(383,8744806135767129096376),(395,20106683059411697638486179452513673241),(425,96114251738804341434695710),(437,1121531562246709432),(439,76773467834405364932804636),(445,224306412503116),(459,128452353245149422426816524),(471,13208332683068297371689),(475,1013430876934627488),(484,462838519469914276700740816795513250979861),(490,1148545462221480112),(504,9224480056518159024340),(510,227806659411204209047674978316),(516,125359158239381),(518,990910679573102740),(522,9335115471769868869780),(528,17114652901),(529,1098984424299995164),(530,106115557138460),(535,999917878962077846),(538,1013428127551529110),(539,9408839397120100843670),(561,17114636390),(565,139103792046276),(569,67708074096648892068585630),(570,14161248411),(573,1837521980522930254),(576,28110661603829374198628358),(584,179776191578188),(607,1144031963700273247),(641,76473782561664169179316385),(644,68010268698602296885641361),(650,213861857525859),(676,131407277523143),(677,140203303690438),(681,1108013067185873103),(714,1148557008100139191),(718,9335065933273478987933),(729,846853755896494440585397215252),(741,235303676428338),(780,136904768684216),(781,833231906056503320),(784,9961593115210722435078),(786,1148555358832697527),(788,1783460090947706924),(789,14905536733288342437946),(800,93091900287288364071419924),(806,139104060407996),(807,11363577188362718978073),(815,103375185313601849047711750),(817,17114800359),(821,140203706269886),(822,9298185943824139460677),(823,631423777755100336306609701014),(835,213856219611140),(836,229254349103124),(837,216055242866692),(838,218254266122244),(839,163281168121894),(840,213858904293420),(841,222652312633348),(842,224851335888900),(844,1531277205324406804),(845,3800452665382795665449),(846,3383607),(847,3547445),(848,227052842532902),(849,21761550277852453192908804),(850,3252489),(851,3350793),(855,51510160846302823079829717666335080452),(856,3350799),(857,3547409),(858,216057927548972),(860,3219733),(861,3252501),(862,99135754586070623149162501),(866,3514649),(867,3547417),(868,3219739),(870,3350811),(871,73752777004220180550230217),(872,3547421),(873,3514655),(874,3547423),(876,6004316231099598000573751083728900),(878,3350817),(880,3219749),(881,3252517),(883,3350821),(886,3285287),(888,402911604467389742150217262020350516969476),(889,89767428043307229095829545),(891,3481897),(892,139101979713693),(893,3547433),(895,213861052039244),(896,217707194990636),(897,216060075294796),(898,222105241501740),(899,224854020571180),(901,222657145061452),(903,218259904036963),(906,2531609),(907,3121461),(910,2140029502323630850052),(911,180871810457608),(915,3547447),(916,216060880781411),(918,1139548160047947972),(919,37479061866046405432672284),(920,3350845),(923,38083524784862568542208030),(924,3350847),(925,1139531116745236680),(929,3547457),(930,3187015),(932,30226466255621554296102916),(933,20605062413339159585956242541011763204),(934,3318085),(936,1139514621720789020),(938,3252551),(939,3285319),(940,3318087),(944,3481929),(945,3514697),(946,222108194734179),(947,229256362475570),(948,217709342736460),(949,7261835529744121302002566739337252),(951,15053110685878018850874),(952,3285329),(956,1139534414273028249),(959,12581143384562709635110),(960,12581242475300793319484),(962,32644834507276464907952164),(964,2924887),(967,8302025743848334500000),(969,30226798351064124178899015),(972,3318111),(974,3800484190580992712740),(978,881506399244266231986032812052),(979,107598382910851808959569961),(981,126034354072493372836585513),(983,1026930674324283433),(984,1396151622304153631),(985,127558852591799),(986,238048428613682),(987,125906430894228),(989,3416421),(990,3481957),(993,3383655),(995,3481959),(996,9335065929974206242976),(998,47153641555681391724101660),(999,5172640913692082485209272624070684),(1000,140200686051481),(1002,616568799736059176962473820184),(1003,1396185707164639263),(1005,4464580473187864035348),(1006,227057339220018),(1007,544992735221284884),(1008,4464580486932766040093),(1009,8302007721203017785480),(1010,59152755433121046056936124568792580132),(1013,8006751703237483102272),(1017,8486403092793753395252),(1018,77078356160941473930854558),(1019,1824010081726464031),(1020,9371972920119111884869),(1021,8412670170691841892436),(1022,3416445),(1023,1148541614803321039),(1024,7121298999747529662621),(1025,117110136283164),(1029,544739561115724545497841729552),(1031,8302034753243121434640),(1056,1139547611432943800),(1108,869283249036984350),(1118,8006697660043565269044),(1136,8597047495454515265576),(1152,2287643984012358393864),(1162,977347096280104984),(1173,1540287703718486089),(1174,3468379737510031597576),(1175,31133418915280303409061913),(1176,134703866224821),(1177,11363577188362450542617),(1178,1098984424098472089),(1179,9408812373322977894598),(1180,3383639),(1181,2810185),(1182,109953914445833),(1183,3136225745947647541273),(1185,9408965508355497394334),(1186,140203706269907),(1187,9003002017000365129797),(1188,3800421132485601165320),(1189,18858360919),(1190,170428463505461),(1191,1148557009912430812),(1192,1148557009039884501),(1193,9408839395470833500310),(1194,9408812373322977501337),(1195,11363464594523139842073),(1196,1013431976714764489),(1197,1067452076055625780),(1198,1067469668241670228),(1199,1139547610292125880),(1200,9297884160865784561694),(1201,833265447134036008),(1202,13208364209916567396422),(1203,8006751685094735937600),(1204,1121515614495309896),(1205,1148557009576755388),(1206,8302025742199402438809),(1207,2810197),(1208,616567892746951952956283404412),(1209,66498004443749719185293340),(1210,9187577545776039968840),(1211,1148557007965921461),(1212,188571948974100),(1213,1148557009912398040),(1214,1121531562716569813),(1215,3894534642271263144437163032281112),(1216,1121530463137759433),(1217,2941271),(1218,2548021),(1219,1148519072331456665),(1220,1121515067961442473),(1221,3416405),(1222,8596867351469420511256),(1223,1148557009576886460),(1224,1121515067961417897),(1225,7121168378863580069916),(1226,136903694819512),(1227,1148554810553598136),(1228,8117540287063462060180),(1229,869298094323605664),(1230,1121526065158463684),(1231,1013430876934578336),(1232,1387138925356941332),(1233,136905774579798),(1234,9408812373322172194966),(1235,139103590645948),(1236,139104663568468),(1237,833250047998459944),(1238,3320765255823988736044),(1239,1121530462735098040),(1240,1121530462130864311),(1241,9187586568369598701721),(1242,869299194304995481),(1243,9335178538107838931125),(1244,1139548159443738805),(1245,9408708773486836048025),(1246,1139548161053532221),(1247,9002979499001624690836),(1248,9003024538847128756372),(1249,66498041337237866604101656),(1250,1148524020133961878),(1251,102763306808172203745714201),(1252,1139548159443640477),(1253,9335025395928627650708),(1254,3416373),(1255,139101979811997),(1256,2793781),(1257,1535756613347213332),(1258,3136252766445698842644),(1259,1607840598483181641),(1260,31435797993682745161973780),(1261,1148557007965823133),(1262,9335151480773329264788),(1263,3514709),(1264,1121531562716209321),(1265,6641553030194527731764),(1266,1044941228771451016),(1267,725165861937872960),(1268,139102985756733),(1269,22885113960),(1270,257515709381282286892631621640),(1271,2941285),(1272,1139534415481462938),(1273,110513268007048),(1274,9335065933273479381197),(1275,140200082071702),(1276,1148554810553467064),(1277,1013428677374115933),(1278,1139548159779184797),(1279,139654017630407),(1280,1071984268623323333),(1281,8302007725051375820960),(1282,869299194036560032),(1283,1139546511787131068),(1284,279253417023799316),(1285,84122773667870),(1286,118209849245750),(1287,1139511872942481556),(1288,905329640322965640),(1289,9334921797191997825177),(1290,11437553318590417354790),(1291,127558718496969),(1292,9187586568371679437001),(1293,1121530463204991192),(1294,1148557009711120606),(1295,3320765255821304053764),(1296,136901480063124),(1297,1825632291587963895034968969199622),(1298,1387141674270367780),(1299,2941239),(1300,1540300898059345990),(1301,31435207585274149434720264),(1302,1396149973036736550),(1303,107598235332395619655786537),(1304,3514711),(1305,9187586561774139646105),(1307,1139545962031309010),(1308,1531274456545533981),(1309,1531277205324603421),(1310,4564086912473254401421148626133056),(1311,869299193499615293),(1312,136904768676053),(1313,170980367065158),(1314,9298230997419579539660),(1315,423386197420032038),(1316,1950076232515354632),(1317,1144030861974052948),(1318,1531279404817883209),(1319,810733700538114069),(1320,38386973832974677473402909),(1321,130857723297873),(1322,99135643779503741924089881),(1323,1144006672718241832),(1324,1261030437799796753),(1325,8412616116498780954676),(1326,8412616117598292582454),(1327,11363577185613537116185),(1328,1396170314471628838),(1329,99135754459968184181399577),(1330,139104597377253),(1331,267426484283635819374929559620),(1332,11363577184513824161817),(1333,38386530966984125631946777),(1334,9371909852130196578344),(1335,3394583752916427022356),(1336,136904768413877),(1337,1121530463204991160),(1338,187468410421256),(1339,1148518522441425049),(1340,2810165),(1341,257506036793989633953746812936),(1342,391851652635893780),(1343,391851654179602470),(1344,15975263202941212065817),(1345,187468880224276),(1346,414377897109954580),(1347,102767107283366575700705300),(1348,414377897109987353),(1349,1396151622304055327),(1350,1148557009711120574),(1351,170437120548902),(1352,9187442420738211446838),(1353,9187586561773334544583),(1354,89464237222577360865640456),(1355,107599010100150316762169380),(1356,9187586561773334438041),(1357,1121523864054464665),(1358,9187586568371679338649),(1359,11437274089915827929119),(1360,68009493773195773224362132),(1361,1121531562716471449),(1362,3579051193653321211912),(1363,68010194889103605864071327),(1364,134155989721293),(1365,990910679572062229),(1366,31133049971391631573884953),(1367,36573843420999817516859428),(1368,9002984003701568995476),(1369,229253879201812),(1370,15385071003414905503812),(1371,7748766872050519959116362566647870),(1372,12618144960200697258015),(1373,1531292598487195668),(1374,1531292598487195673),(1375,1121531563521679544),(1376,869299194036486289),(1377,1121531563521925304),(1378,136905574113464),(1379,136904701681862),(1380,1121520016703291573),(1381,9408965512753745420478),(1382,423388948346871828),(1383,9408965512753745215647),(1384,102767107283359978630840340),(1385,1121524412534292534),(1386,8560302678878136598664),(1387,136904298799288),(1388,1013431976446263389),(1389,136904701575352),(1390,12654934849062871531528),(1391,3800443658184346378260),(1392,2924825),(1393,12581165904211053658180),(1394,1139548161053663293),(1395,1121524412534521910),(1396,37782732284096247601799193),(1397,102767107193235758475804692),(1398,8302007728900270194847),(1399,118209849516185),(1400,1013428677844263072),(1401,9372081014208897974367),(1402,135255501365319),(1403,66527433572439),(1404,1148553157863211191),(1405,140200686059703),(1406,1035937876733272169),(1407,1139548161054646460),(1408,140204511650014),(1409,130857387614406),(1410,1071982620496699568),(1411,140203706351847),(1412,9408852906269715513494),(1413,127558852731081),(1414,127008962699462),(1415,99135754491495030840434705),(1416,869295893890195517),(1417,13208364209916567396390),(1418,4340913554746344838845198420590620),(1419,9408852906269715611798),(1420,13208413748962578186278),(1421,13208332683068834390054),(1422,1139534415213011092),(1423,1531292598487392285),(1424,106115154305177),(1425,139104060481732),(1427,1148557009710989502),(1428,13208364209366676987945),(1429,1030043190745809848436311908425),(1430,93695551328666361626935300),(1431,544992731664162824),(1432,12544222871518856880148),(1433,1261054627055607827),(1434,170428463505427),(1435,186926976639044),(1436,153942432620564),(1437,869298094524858513),(1438,1148557008100319422),(1439,139100838273117),(1440,869299739899117598),(1441,1148557007630377119),(1442,139102516584605),(1443,108202698242201285109932073),(1444,9408812373322977894601),(1445,1139528917520589001),(1446,99135643833552435346219033),(1447,1396146124410396679),(1448,1139544859096817812),(1449,623976489227750945065361915934),(1450,20106520782804614052924771046545997828),(1451,12885942393),(1452,140200014692416),(1453,5030594721826793206153853485162648),(1454,2361444477154332344336),(1455,107598382910851807147368453),(1456,3542180230654153293840),(1457,1396185707433091110),(1459,16980418756),(1460,77078356052819892461027358),(1461,1148557008100057247),(1462,9408979022452847386812),(1463,170427993694255),(1464,11437229051170506792998),(1465,1878069770868924493),(1466,139101174407316),(1467,14647975849153043628057),(1468,544994935452770340),(1469,106115557138556),(1470,36573843403011260483313684),(1471,869298644079050780),(1472,1139516820879220884),(1473,1139544859096842421),(1474,139101174431925),(1475,106115221594236),(1476,106115154485372),(1477,27918278760),(1478,544992735691186244),(1479,28723585128),(1480,544992731664162836),(1481,1697874653382606856),(1482,73752887684684622807498900),(1483,9335160520959879397580),(1484,968375087236636726),(1485,16912425057),(1486,84930876043463644256976904),(1487,139100368904340),(1488,1396220891536703526),(1489,15503909065),(1490,96114251792847536963043358),(1491,1148545463832150192),(1492,13134568226422474448964),(1493,139101174423733),(1494,13134550210374026240036),(1495,13134568226422339960883),(1496,7121271974299058536476),(1497,54406311020664021645164574),(1498,107606942200102012205047885),(1499,140203236507838),(1500,140203236450505),(1501,9003002018100078477460),(1503,7221164292126739278796507256168516),(1504,107599010100150315084259364),(1505,881451090740431394915691765796),(1506,10920940888539839766533),(1507,869283249305419806),(1508,169876694179860),(1509,3088713),(1510,574473094970082798742581878982),(1511,17046642785),(1512,1121531563521802441),(1513,12885893217),(1514,138551350992993),(1515,130306960736462),(1516,1148557009711014095),(1517,1144014367420325942),(1518,1144019866857775168),(1519,140204712829133),(1520,1148554810553598168),(1521,5132068673496107844175547592024245),(1522,75264229462674642682151064),(1523,108202698242201286787850313),(1524,130307430351045),(1525,196269000269892),(1526,1396172513025081351),(1527,1765480330611507246),(1528,1148538315999994054),(1529,12544240884268098854917),(1530,1121530462063755417),(1531,1121524411594997800),(1532,136903493492920),(1533,8302034751047723458720),(1534,67102983767833649421140112),(1535,126458804224199),(1536,9187451443338951557268),(1537,1139547610023387289),(1538,9335065929974743072916),(1539,140204712960220),(1540,139105000005852),(1541,99135754586077220420763656),(1542,98961750958101),(1543,1044961021591658672),(1544,9408960999808268959897),(1545,1139547609419669688),(1546,4464575992129231691817),(1548,9187577528182779985960),(1549,9408965512754550874334),(1550,15237474531176885067814),(1551,136905708314808),(1552,140204444524728),(1553,1148557007496159389),(1554,1121530463137865912),(1555,616568497062323850772938686616),(1556,1139547611433074872),(1557,12654934865557425012774),(1558,1121522215726686392),(1559,1148557009912316094),(1560,31435797993682745497518100),(1561,3800484189480675475476),(1562,77077138437119287250354216),(1563,8449622216635707965641),(1564,27716673606),(1565,1139540463198052540),(1566,1062977070509400240),(1567,32644834507279763442794516),(1568,22953058391),(1569,12544240884268099248148),(1570,1013430876867518665),(1571,1013431976446206112),(1572,1013431976379097248),(1573,1531276106215890964),(1574,207261633232934),(1575,1387141674270367764),(1576,2213848007115335213076),(1577,8302034753247350628505),(1578,1261037034802487321),(1579,1261061226339966996),(1580,1535760461839351828),(1582,1013431976714756297),(1583,1013431976714305681),(1584,1148536116774953113),(1585,140202833731774),(1586,139105000005820),(1587,7121298999747328344217),(1588,11363577191111095369757),(1589,4464580484184322654216),(1590,23958855784),(1591,1139540462862344349),(1592,9334921797191528063129),(1593,9408708773486366285977),(1594,9335178535359059861661),(1595,1148557009778081980),(1596,869298094323605652),(1597,110513872085161),(1598,140201625632927),(1599,45943830283361617287807000),(1600,188570405363762),(1601,9335065929974743187604),(1602,1139548161054572749),(1603,1139548161054449757),(1604,2924853),(1605,1121518367436087446),(1606,3210116313278843166745),(1607,4501446939737518915604),(1608,1121502422705283220),(1609,1121530462063829145),(1610,238048428613685),(1611,9335174021313602404500),(1612,1121531561441165465),(1613,1121523865061171353),(1614,1121523865665151129),(1615,1878068121399910453),(1616,1121531563521925336),(1617,136905574113496),(1618,1121530463137865944),(1619,8302034753246813757597),(1620,1121531563521908952),(1621,9408852906269245431953),(1622,93091900179186579986096153),(1623,1139547610493419735),(1624,1121530463204942039),(1625,1013430876934611104),(1626,8302034753247350349981),(1627,1531270607113986073),(1628,139104127353029),(1629,1261048029985841169),(1630,11363757328498918924308),(1631,206716306792489),(1632,62871263855890825760325768),(1633,1148557009576493149),(1634,9335065928323797557396),(1635,1148541614467653792),(1636,869294245227503764),(1637,9408852908468268695711),(1639,1139516820744904864),(1640,206716307021865),(1641,3136252770294190981140),(1642,136903694680233),(1643,1396185707835744306),(1644,1860056473481789490),(1645,136904701567177),(1646,1121531562716307637),(1647,1032544755960121346228140548133),(1648,93091014645392451370721300),(1649,11363464595622852796441),(1650,70126147119328882568274118),(1651,616563660990074482535658275016),(1652,9076798003793396162710),(1653,76469022657601429519638569),(1654,1121506820483260569),(1655,9335065929974743187652),(1656,117110337872025),(1657,1139547611433066680),(1658,1121531562716602552),(1659,65289410679062857581273238),(1660,140200014766230),(1661,1139544858291314836),(1662,586853704731496090487578239174),(1663,1261054628464951321),(1664,127006345199799),(1665,9335174024611331768473),(1666,591805464962424588981524570308),(1667,1071984270166835400),(1668,487343506729484181095382454188539709521961),(1670,38386715538020300621275180),(1671,626473225859560463716573192213),(1672,9297726534876679028760),(1673,1842018980395655174),(1674,27716730967),(1675,64382716314351885700243604),(1677,1697904891965882375),(1678,20871626839),(1679,423386197889835061),(1680,69288565170937551547237042047431360532),(1681,136904701386933),(1682,1121531563521540265),(1683,136901480063145),(1684,9408961008054606168217),(1685,107598235323386772274618404),(1686,1108003718182658207),(1687,140200484135007),(1688,13135149190774271000612),(1689,127008962699465),(1690,544992735691186196),(1691,10330361346455935025169),(1692,1148557009576632508),(1693,1148557008301646014),(1694,20871848040),(1695,544992733207871526),(1696,7121298999746523029657),(1697,76471679389622843605246105),(1698,140204712976574),(1699,136903627546777),(1700,130306356609221),(1701,1531292599292960788),(1702,1071984270166859976),(1703,9076843046386605293767),(1704,1013427027637182621),(1705,1148554809748136137),(1706,1148554810553442505),(1707,22952861783),(1708,1121523865665077401),(1709,1121530463204597929),(1710,9187586568371679535305),(1711,1013430875927609497),(1712,9335178535359395365021),(1713,1387212592636117028),(1714,9261364524271848161428),(1715,2941237),(1716,1013430876733251744),(1717,169880721203220),(1718,136903627808937),(1719,9335174032858675683481),(1721,8302007728897048961169),(1722,1139538264174731440),(1723,1139548160047718557),(1724,1013431976445870225),(1725,1013431976445812881),(1726,1148557009912430780),(1727,99516071190612),(1728,1148557009912266936),(1729,1148554809747972277),(1730,136905171468519),(1731,1148555360644874430),(1732,135802304004277),(1733,139104932921573),(1734,127005942538390),(1735,16980582629),(1736,1950115267191676969),(1737,1535760461839237140),(1738,626473226745202337637497864212),(1739,1396172513025081385),(1740,1121530459781800084),(1741,1139547611432681641),(1742,2109625644956638050465994297081897),(1743,139101979844796),(1744,3800421132486674948116),(1745,6896269358449091014425790843887622),(1746,188023401275465),(1747,136905573720233),(1748,614086269754247217548077826200),(1749,423386195876323348),(1750,1396149423549374502),(1751,108202919607636519171989555),(1752,108202919607636520111628361),(1753,1148557009576673463),(1754,1013431976714739913),(1755,76166975773704256911294488),(1756,9371702663459204046949),(1758,38084705520614419095715870),(1759,31133566489232894025154598),(1760,1531292598890307652),(1761,56494725369673081465992047972109565956),(1762,170427993604115),(1763,15717068780756244143063044),(1764,10773348927599706152964),(1765,544991086557978665),(1766,17046675577),(1767,106115221495944),(1768,139654889152609),(1769,117110941851801),(1770,1144037459044016224),(1771,1135030259923492960),(1772,1013431975707672733),(1773,869295344739147926),(1774,1139534415213011140),(1775,9408965512753745240223),(1776,140200686051497),(1777,1032535084037082625523725967380),(1778,36573991008492343938850836),(1779,68010268698582502923993104),(1780,1396185707164516383),(1782,30830486416546749686530052),(1783,38386900045993434027507756),(1784,1261043631872221192),(1785,129757942775889),(1786,1121532109115932726),(1787,9297992271997732044824),(1788,15369674953),(1789,9335174023512827027657),(1790,8412679160296561352741),(1791,136904567087273),(1792,75264635327054916348788790),(1793,1148557009912447198),(1794,139104932520105),(1795,9335174032859279843512),(1796,31435871794169839217836052),(1797,136905774579814),(1798,3468379745756368838681),(1799,99135754568063921825587268),(1800,11363649242107862130708),(1801,7822122094977765023765),(1802,8302025743298779947161),(1804,3468379734761185419284),(1805,1783478785128718412),(1806,207264116547604),(1808,89464348029142593159110664),(1809,959370087072440473),(1810,30830929165428868883472390),(1811,31133566489232894025154601),(1812,11437445230550093045801),(1813,1396172513494884393),(1814,671102871911268377),(1815,1261024939771830280),(1816,1261054628464893960),(1817,238045945298952),(1818,207259619721224),(1819,89464348038150891925479432),(1820,257522661737870855769774694441),(1821,1932073379280691225),(1822,38387195256937462955900969),(1823,8302025743848535761041),(1824,134152566505533),(1825,1098978926540300436),(1826,1139511323186634900),(1827,117110270763161),(1828,1886474566522255916040699057848324),(1829,25300754502),(1830,13134550210374361653293),(1831,9298257997024158195865),(1832,129757943210197),(1833,881444743842984925567394422825),(1834,188023401275399),(1835,1148555359033942175),(1836,6198651001501764984857),(1837,89464347903039054343864345),(1838,1860043277261791305),(1839,8301994210404135673992),(1840,255046176864326375480163336233),(1841,65289853441461269392728214),(1842,11363649245956354228265),(1843,1531279404348022804),(1844,1878056575655550996),(1845,15385039467770274029593),(1846,68010194889106355112902815),(1847,67797524113811792242408695652181139462),(1848,544751652403197699568339255324),(1849,108203325431501441642840071),(1850,4464580486932766040089),(1851,99135754491495030840434713),(1852,143617668984422448746939432964),(1853,140203706269759),(1854,240188478467466595579633975340),(1855,188022326894599),(1856,1842011282874712068),(1857,162181857787948),(1858,30829748429675369062522886),(1859,1139540463197888669),(1860,20737630312),(1861,1071986468787191953),(1862,446492340646230361609836235130176828653609),(1863,13208337187768711503919),(1864,64987179224159200287596694),(1865,139104060506341),(1866,207264317890639),(1867,9335083946570127753244),(1868,6612798422729536300421297610293289),(1869,1148557008301383839),(1870,4464580475935166504980),(1871,188022864404559),(1872,67707963335075671623598132),(1873,15090976939997661380612),(1874,8276064947743246346145998492467204),(1875,1135006070264832052),(1877,4464580475935032287252),(1878,5354734420190529641733038620614660),(1880,37480242601799905253621788),(1881,172883549078893677977406285548174138736665),(1882,140204712976606),(1883,25301672023),(1884,12839492374438441771036),(1885,103374078517964623246032903),(1886,5030594721826793206153855766880408),(1887,123322977841576444254920782),(1888,9408852908465047462033),(1889,8302034753246343995545),(1890,462804790268966318773661319349645105741828),(1891,6287802019983819595468743240630276),(1892,120897230973367289347948574),(1893,27038940047804415795905038687118715783924815118342),(1894,6004321182859828938078344638955526),(1895,562167408009590360131198312174609997709362),(1896,5152296607995633030923297032282142),(1897,1261061228353232904),(1898,77078356066327389586833432),(1899,6198790622437203173461),(1901,77077285957013283403120670),(1902,8560302678878136615108),(1903,8523409190730717511876),(1904,108202698242202933907546150),(1905,106115020038268),(1906,869295895300251801),(1907,106115020071065),(1908,1148541615004565708),(1909,76776124413251055037677592),(1910,1842001388075270148),(1911,1148518522441375894),(1912,8117378109642684268596),(1913,12885926009),(1915,1031430429889437724),(1916,58033014422292546810249240),(1917,2089311044680134223620899460161575),(1918,76473782494092579695919132),(1919,9408979009256022638620),(1920,544748325828042871042367258648),(1921,8412584591855708831772),(1922,9334917291941223202844),(1923,9297992278594801811480),(1924,77078355872688551347273756),(1925,9372085499665912414236),(1926,631425590479436173187913859088),(1927,1098984424568430745),(1928,9334921795540850491416),(1929,9335079443514820132892),(1930,8301759998481479745564),(1931,11363433067126389547028),(1935,16912474233),(1936,626464158177998577594505142326),(1938,16979361861),(1939,76472970373431441928667166),(1940,623990999104931249727336317000),(1942,68916888735839039288213528),(1943,139103590645886),(1944,56827012086213031882016896875988484100),(1946,9334903781686459678748),(1947,65289115526649130328965268),(1948,140200551833664),(1949,1783494178157273166),(1951,9335047906772287815708),(1952,139103590490308),(1953,76472712434266383911026716),(1954,1148557008570163357),(1955,3300651858811399798500765267985686288710811652),(1956,490283500006171842738209161240),(1957,490283500006180849937463902232),(1959,1860040526402117682),(1961,841829452995819715360890863620),(1963,124833028297921364977139750),(1964,9334921800491069603997),(1965,76473782331955840916291612),(1966,8302030215556687446044),(1969,1139548160047718581),(1970,76773910655343426886090804),(1971,869294244153688188),(1972,140204712886372),(1974,9408979010355601391670),(1976,77078356052853977187270686),(1977,27204041057644087159070738),(1980,846778190912257752118025691157),(1981,1013431975439237273),(1982,6936819319353608359153615453282325),(1983,140200014766233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885779,get4 s1885779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c7788f711dd5 0x1fa44c583f908f2 0x12f46db84b50c0a 0x2bdc72c800f0976) (w 0x11e4778400f8036 0x107419d8e9881cf 0x120475d80251b92 0x1b943a9807f011e)) (q (w 0xfd438587031d62 0x6967b4836e830f 0x11e40d2848b030d 0x24e437d84c708d2) (w 0x39c3f787630fce 0x11e406f86050fe2 0x247c78387b681cf 0x60c50f41bf917e))) (q (q (w 0x15a0f3c4c3098e 0x1d2402bc6e50dde 0x131c00987f70306 0x3d0444241eb8986) (w 0x6fc0f5830b111a 0x1fc437d830900ea 0x39c1fb87e71272 0x1fa44c58075037e)) (q (w 0x16ac1c141ed8c0a 0x3b2c20e41f9943a 0xc24316872c842b 0x1d40df80df1e4e) (w 0x234c12787b681bf 0x37c03a8245908a 0x1d40df8f271766 0xa0e76d883a81bf)))) (q (q (q (w 0x39c1fb81ed01bd 0x6fc30287e91316 0x165445840df80ea 0x15a073c8c1115e) (w 0x4c18581830e16 0x3dea02bc0130e92 0x211c42981ed82b2 0xbb67bd88c4850b)) (q (w 0x37a1c7c07f0901 0x2c84458448f8cf2 0x151e41788af10ce 0x3c444618e431065) (w 0x1d424785470bce 0x1d40df80df0992 0x3c00d8af71cb2 0x22bc5b5886681bf))) (q (q (w 0x12ec25e84b51182 0x239453b886a837f 0x151e5c0848f9066 0x230c1308b411a85) (w 0x151e2a3883110d2 0x12f403a81bf0d06 0x12f425d8db70976 0x2bdc72c800f01be)) (q (w 0x288c712400f8036 0x1ec420e818d0416 0x3bc206fc4c71516 0x262c1fc84790cf2) (w 0x3720dfc6050fd2 0x38a06ec1e70416 0x19ac45d87f30b42 0x18b46ef82d90bee))))) (q (q (q (q (w 0x1a5e32e87dc8c73 0x82c20e82350f26 0x2304262837b0d2a 0x3cc406e88670c72) (w 0x314c22d88b30622 0x20bc0c181bf1162 0x1fc439384b5116e 0x1fbc3f387c31272)) (q (w 0xfec1c684791896 0x18143f4898b07f2 0xc44032833e837f 0x1c0c06e87530006) (w 0x131c20e81831d62 0x1f9c49c87f10df6 0xfec1c68c4b0fde 0x18143f4898b07f2))) (q (q (w 0x165c2b6852c80cb 0x179c7b48921124e 0x36f41d683b101c6 0x14b64bb888281bb) (w 0x82e10586971669 0x82c34a83110cbd 0x18e626289390eca 0x1a5400a800d0351)) (q (w 0x63431c400d9b8a 0x1c0c1bd8753001a 0x24e40c186398e16 0x1c9c0df80dd098a) (w 0x1f9c3e187f10df6 0xe3418484791896 0x1fa44c583f907f6 0x3a3206ec0650c0a)))) (q (q (q (w 0x1d8c25a8dbd075a 0x245c43c81590fde 0x6fc2628638837f 0x19406e88430306) (w 0xfec6258479071a 0x1fc437d872707f2 0x1f9c49c87e91316 0x108445d40658c0a)) (q (w 0x37b206ec8b91182 0xd7a31cc0131ee6 0xe3c0d246978016 0x37431c83f708f2) (w 0x2a2c59a818b031a 0x262c3f887270582 0x1f9c49c841d0fd2 0xb2476740dd8c0a))) (q (q (w 0x79c3a48071166a 0x107426184c70992 0x3c3a0d2c0131272 0x179c7a4882b055e) (w 0xcb439381a50616 0x1f9c49c841d10fe 0x130c06e86050fe2 0xc2403284c9098e)) (q (w 0x25dc2458e708d53 0x1aa41fb8479030e 0x1bec06e887f112a 0x1d8c3f4898b0fe2) (w 0x131c26480650fde 0x18143f389390986 0x634210892481bb 0xc2c79446a99516)))))) (q (q (q (q (q (w 0x1fc43938309034a 0x1f9c49c841d065a 0x108a0d2c91f0c0a 0x6941fb81870916) (w 0x17ac35488e304c2 0x210c48f891715e6 0x131c26180dd117e 0x1bec39384170222)) (q (w 0x24e43f4898b0fe2 0x18143f787630fce 0x6436c40dd80ca 0x10720d2c18b030f) (w 0x1b84345818b030e 0x1aa600d887e830f 0x343a2818d067d 0xc6c3738747034a))) (q (q (w 0x19aa365c3771d4a 0x15142d085c91742 0x223236bc18d01c6 0x3da411586450a6a) (w 0x225418485e700ea 0x1bae185833e8dcb 0x6c00786e500c9 0x1b963548e5915ee)) (q (w 0x3da46de848b06dd 0x10742348479075a 0x3743f4898b07ee 0x1b9430287e71272) (w 0x396457b801b001e 0x1084494436f8d52 0x1b2c5aa46e5923e 0x63419d8da51b8a)))) (q (q (q (w 0x1bec39386e5124a 0x24e43f4898b0fe2 0x14ca372c6050fce 0x17ac49286fd8ada) (w 0x1b5c384c8bf123e 0x1fc439384b50dca 0x37430287e70f86 0xc2433c836f1252)) (q (w 0x6c00780650026 0x1c22372ce5915ee 0x1b941d683b101c6 0x18143f387c30612) (w 0x6c007867906de 0x2c3c47946e595ee 0x6fc1c48f0d1abe 0x1b941fb847908d2))) (q (q (w 0x245c43c892902b2 0x262c33c836f1086 0x18143f787630fd2 0x2bdc00d800f01ba) (w 0x118c446436f9cb2 0x1b2c7644463912a 0xcec6d28dc5000e 0x4c49c8463031a)) (q (w 0x1b5c75a888e800f 0x22543e184b5000e 0x2d72003c9391d3e 0x1b8c5b781f3038a) (w 0x3aec0d28e990412 0x1d4c31c8f731a36 0x1fc437d8727030e 0x18e600987e71272))))) (q (q (q (q (w 0x1d943ac86eb0e15 0x1f9c31c80050416 0x131426087f10e4e 0x262c03280dd000e) (w 0x1fc439386fb0fd2 0x3fa36bc6050fce 0x1c31683f708f2 0x1fc437d8727112a)) (q (w 0x18143f387e91316 0x3c032836f01ba 0x8457b801b0c6a 0xe2434b40078336) (w 0x1a5e4d38f2c81ff 0x1f72372ce4b0c09 0x3fc6e346eb8412 0x3fe012838f1d62))) (q (q (w 0x1a5e04787510d2d 0x1b8c5b781c50e01 0x3aec0d28e990412 0x61c6f687531a36) (w 0x1bec39380ff0d2e 0x1d8c3f389390fe2 0x1c26284c10fde 0x1fa44c583f708f2)) (q (w 0x1941b786e50c0a 0x2bdc00d8635001e 0x75a0d2c19b0042 0xcfc1af81a1033a) (w 0x1cc438387590552 0x1d941ca83930712 0x3ac413f81850596 0x1c46e28b350416)))) (q (q (q (w 0x1f9c0d2800500fe 0x1d8c3f887270fda 0x6c032836f0fde 0x1c26284c10042) (w 0x18143f4898b07ee 0x2bdc3728635001e 0x2c3c40741a58336 0x143422d83c51166)) (q (w 0x20bc45889e318a6 0xfdc23c81a5116e 0x1d8c3f4898b096a 0x3c06e86050fde) (w 0x18d41b780210036 0x7ca0d2c19b15ee 0x1a3435181a116c6 0x179c5a881bc8343))) (q (q (w 0x10720dec37b0616 0x1f9c49c81a50dae 0x8400d800f0c0a 0x66c57b863506de) (w 0x1d41b781bc834b 0xc2400384c50982 0x1f9c49c8e55001a 0x1940d2818d0e4e)) (q (w 0x1bec0108af70036 0x18d400786050fe2 0x3dec45941bd8336 0x278c1bd830b038b) (w 0x340de88b7105e 0x8400d86fb096a 0x1c26284c106de 0x39543f8872715ee))))))) (q (q (q (q (q (q (w 0x1f9c49c81a5031a 0x66c31a800f0c0a 0xfdc5e28e48837b 0x6346e28e55037a) (w 0x19400384c5034a 0x1c9c010801b15ee 0x1fa44c587f10df6 0x3c30287e71272)) (q (w 0x3d5a003c19b0c6a 0x18e420e41a58412 0x18143f389390036 0x12dc25c8635001e) (w 0x6f60cd8af7000e 0x22c4460823f1175 0x2e943ee41d790ce 0x1d6c3948739047f))) (q (q (w 0x3d3c76742a98ea6 0xaa419f830b0f26 0x371459a841d030a 0x1c9c0de800500e2) (w 0x18143f389390fe2 0x12e425e8635001e 0x2bdc00384b70976 0x79411941bd8336)) (q (w 0x38c2a285a50b92 0x188403341e5831a 0x5040f2805f0472 0xe1c18583910d46) (w 0x12f435986d106f6 0x1c25b84bb0972 0x343ec8dc715ee 0x1b7c36c81870d5a)))) (q (q (q (w 0x24e43e18e550d0e 0x843938dc50fce 0x1bec009818d0036 0x18d400786050fe2) (w 0x7320a0c1bd0336 0x6f631a89731d2e 0x7366e28bc50129 0x6f60c681bd03ad)) (q (w 0x120c37f86b7039a 0x5041fb8479090e 0x1c9c25a80210036 0x1fa44c587f10df6) (w 0x12f431a800f0c0a 0x1c25b84bb0972 0x320a0c19b15ee 0x120c0c1847b037a))) (q (q (w 0xfe41fd8479090e 0x1c9c25a801b0282 0x1fa44c587f10df6 0x3c30287e71272) (w 0x12ec25c84bd0c6a 0x66c57b8007096e 0x14ca003c0070d06 0xc2418588f30ae2)) (q (w 0x8fc59a41418bd6 0x3434a818500e2 0x60c006c7390026 0x12f41bd8e1b0e1e) (w 0x24e425b84bb0972 0x247c0a08924837b 0x1c00d867d117e 0x1f9c57b81bd0336))))) (q (q (q (q (w 0x18143f886fb0e4e 0x50433e800e8283 0x121c21141418336 0x18143f4898b07ee) (w 0x247c47182610bd6 0x50433e88bf1086 0x1c0cd80210036 0x6f649c80628283)) (q (w 0x1d3428a80fd0fb9 0x4c0de831b0e8e 0x3f649c8ebb000a 0x3a7c07e846d00ad) (w 0x1bec0cd801b15ee 0x18143f389390fe2 0x1f741aa86f081fb 0x6c10a8071083a))) (q (q (w 0x24e43f886fb0336 0x6f600986050fce 0x1c43a385150fb9 0x11b40de8dc30636) (w 0x3c00d8af700ae 0x262c3f886fb0336 0x18143f389390fd2 0x2bdc74f80fd0026)) (q (w 0x15e30287e71272 0x3aec6e48e990839 0x1b843ab865f01fb 0x19c4266879f0f46) (w 0x15c1ba83770616 0x66c007801b15ee 0x1f9c49c87f10df6 0x45a02bc0130c0a)))) (q (q (q (w 0x20c2079c0f301ee 0x71208bc24b04c2 0x6f645b882f13c6 0x15c0e2c4c908c5) (w 0x1bfa02bc14115ee 0x73604a86b71d3e 0x649c80050002 0x38943c98cd91b79)) (q (w 0x371c20e8071075a 0x3a7c38142159272 0x2c0088ecd0dd2 0x60008939042a) (w 0x85641789e31bcd 0x11a424481c50001 0x262c02b83f7091a 0x1fc43f487e70df6))) (q (q (w 0x8400d800f0c0a 0x60a0819b15ee 0x118a02bc67108c5 0x2dec180423f898a) (w 0x1c3c10542a985b2 0x60c1bd87690d2a 0xaa449484c1098a 0x238c43c896104c2)) (q (w 0x6c02b88bf1086 0x1c0cd8af70042 0x24e43f887270282 0x4c00086050fce) (w 0x1d5c07e800c8307 0x1e8c3d486e10e52 0x4c49c84cd0f3e 0xdd41bb830b1e3e)))))) (q (q (q (q (q (w 0x66c00d8af70306 0x1c9c3f38141000e 0x430287f10df6 0x60e15683008003) (w 0x600081c515ed 0x258449482610551 0x31fc45f88e310f2 0x11a46de848b0912)) (q (w 0xe3c07f80fc8637 0x1b9c3aa807f011e 0x6c1bd87691d62 0x24e43f886fb0042) (w 0x11a43f787630fce 0x18143f4898b07ee 0x3bda07ec19b15ee 0x3f424588bf04c2))) (q (q (w 0x19c4421891f11c6 0x6c57b80210636 0xfdc0a080070336 0x18143f4898b0002) (w 0x1baa000caf7047e 0x71400040fd8c46 0x3d9c471400195ee 0x6c33e88bf1086)) (q (w 0x1d4003819b0042 0x71624788c28283 0x91433585b50a65 0x12d444683050bd6) (w 0x66c010811715ee 0xc2403a88a91682 0x1fa44c5848d07ee 0x66c010882b0c0a)))) (q (q (q (w 0x20ec0af8828847f 0x8fc0e242459152 0x8fe0cd80210282 0x22bc4338f7f1181) (w 0x6c010823f105e 0x2bec176423f8336 0x45c44a888b02de 0x6f4441831b9056)) (q (w 0x6c11f81eb0616 0x66c57b84b50042 0x24e43f886fb0282 0x262c24683f70fce) (w 0x6f633886050fd2 0x7ae0b0816f10b1 0x220c2f581170845 0x1f44460423f911a))) (q (q (w 0x8fc41788af1162 0x6c01081bd0ce2 0xec40f241bd8336 0x1b2c26641e581c6) (w 0x5040f283ad0666 0x19c40c387d30f3e 0x371c24683f715ee 0x6c01086fb178a)) (q (w 0x24e43e18e550336 0x40c68dc50fce 0x262c0de87f10e4e 0x19a0c3c6050fd2) (w 0xe44089811500be 0x8e46d2841d070e 0x1acc3688af703ce 0x8437d8bc51b8e))))) (q (q (q (q (w 0x24e472a819b0036 0x1c9c0c68dc50fce 0xfdc0c386050fe2 0x39545e28dc7091a) (w 0x6c0de818d1b8a 0x1c9c000819b0042 0x1fa44c587f10df6 0x17e30287e71272)) (q (w 0x36c22d8da511e5 0x1a1c36f86d9003e 0x24e46e28bc51caa 0x1fc43f387270df6) (w 0x25840c682610c0a 0x210c471891701ba 0x50402f800f117e 0x6c57b80750002))) (q (q (w 0x6003819b0042 0x17e45b82831231 0x220c1308ef71e05 0x18143f4898b1576) (w 0x5a40a640dd8002 0xfcc06e883b104e 0x12d40108603082e 0x19f4441819b15ee)) (q (w 0x262c1fc84791576 0x37600086050fd2 0x37606e819b0d51 0xfe42438b7f0601) (w 0x21e44c5815705b2 0x98430284bd0fd2 0x22fc421892900ca 0x6c57b80dd001e)))) (q (q (q (w 0x4003819b0042 0x19400741159106 0x408a84bb01ba 0x66c00d8af70042) (w 0xdba007c67f0003 0xb8c0cd800f17aa 0x2202000c0070002 0x76c74c40078fa2)) (q (w 0x14c0c780f3083a 0x36f44d687550d1a 0x278c7bd400f8ed2 0x3d2a029c82f14b6) (w 0x63c20e832d0636 0x24e45b987690d1a 0xc2452687e70f86 0x1fa44c583f700a6))) (q (q (w 0x428b888b0c0a 0x8400d8af7096a 0xc6c0e240658336 0x23c03f80650986) (w 0x262c1fb8053149a 0x19c444586050fd2 0x12d400085170cfa 0x66c010801b15ee)) (q (w 0x18143f389391d3e 0x3934153406595ee 0xa1c18d805281bb 0x1fa44c58a4d07ee) (w 0x19f4338888b0c0a 0x12d400d802100ca 0x428b819b15ee 0x3b9c42c40659a6a)))))))) (q (q (q (q (q (q (q (w 0x3ce41d88b711b6 0x45608b84250445 0x230c46f85a7058d 0x1f3208ac215022a) (w 0x143423280c913ce 0x45458783c50a0e 0xcb41d68e2506a2 0x105c1f98005083a)) (q (w 0x2bdc23484b50c06 0x1d8c3f389390912 0x19c444a80750fde 0xfd431d85230a26) (w 0x3cc30287e90f76 0x19423c8485091a 0x66c010801b0002 0x11a431d8b5f039a))) (q (q (w 0x1fa43dd848915ee 0x123430287e71272 0x8400d800100ca 0x3b9c42940c98336) (w 0xa1c41581eb1ef6 0x2bdc25a80f300a6 0x262c06483fb061e 0x121424686050fd2)) (q (w 0x8400d851700ca 0x20c2032c0010336 0x19fc03240c985da 0x146c13d864280cb) (w 0x130439c800d05a6 0x389473784c308da 0x371459a8185031a 0x1bec39387e7000a)))) (q (q (q (w 0xfe45b987fd0fe2 0x1fa44c583f7149a 0xeb4000806519a2 0x18a40d5400d95ee) (w 0x64104823902ee 0x1aec68d818b1d76 0x107400680951b8e 0x6c1fc83f70632)) (q (w 0x1bec393819b0042 0x24e43f4898b0fe2 0x40328cd10fce 0x26b41648dbc801b) (w 0x5dc5e041159a1a 0xeb4712830f022a 0x2cd420e8185031a 0x1fc439380051b8a))) (q (q (w 0x24e43f48b730f76 0x40328cd10fce 0x50657b8469090a 0x5340c3cee70509) (w 0x131c0298287048a 0xfcc75d868d1e76 0x2bdc25a8603082e 0x1f9c49c87f10df6)) (q (w 0x121423c80f319a2 0x66c010801b0a2e 0xc3c18c800d0282 0x61c14341bd8002) (w 0x19c0f9880b00a6 0xecc26381850292 0x1c0433880470756 0x1a3435586db1e76))))) (q (q (q (q (w 0x1acc37d8af7096a 0x3cc3f48b730fe2 0x6c28b848508f2 0x340a0819b0042) (w 0x3f40bb830f0632 0x33443f381bd0a3a 0x36f2023c0650002 0xeb43388115059a)) (q (w 0x11c0c5841d0472 0x1fc439381bd02ee 0x1f9c49c87e916e6 0x1214000806519a2) (w 0x11e57b800d08d2 0x11c00687bb152d 0x14e0008cd10fd2 0xfec02980110399))) (q (q (w 0x342348141008e 0x66c010801b15ee 0x24e43f48b731316 0x360008cd10fce) (w 0x3d1c3808185155d 0x146c2c980fd0023 0x33443f886fb0fce 0x1bec00840478d1a)) (q (w 0x463468cd10fe2 0x442e282a50c85 0x3aec02382930a4a 0x1ff43dd87f10df6) (w 0x33443f389390fd2 0x8e40f180668023 0x3ec1e6818516de 0x1da4236864301ee)))) (q (q (q (w 0x1fc435986fb0e4e 0x386c3bb87fd0a42 0x1a343808af716e6 0x5dc3f3851d01fa) (w 0x2aec03f808f0022 0x1fa44c58a4d07ee 0x84006848d19a2 0x3a7c03280010336)) (q (w 0x33443f3893915ee 0x130c39b40478002 0x6ac33e8b6f001e 0x171c1d680190c86) (w 0x346c0c5841d0472 0x148407e8671008e 0x23c00881770a3a 0x2aec52683f700fe))) (q (q (w 0x8457b800d091a 0x1b5437d87270336 0x2dcc3fe898b0fe2 0x1f9c3e189390fd2) (w 0x19fc000806519a2 0x39c3a88d88801b 0x3be45a08db7164e 0x3d9441580e704c2)) (q (w 0x12d425e84bb1b6e 0x3c4407340119df2 0x14e77c80479a22 0x7541e680350359) (w 0x1540bb8b790fca 0x189c58981891df6 0x144c0a487670cb6 0x1a9435886dd0ee6)))))) (q (q (q (q (q (w 0x1da41bd86ff1c4a 0x4402984c90982 0x1fc038841d075a 0x24e43e183f900ea) (w 0x1bec359898b0f76 0x18143f887e90fce 0x12d4010801b000a 0xc64006819b15ee)) (q (w 0x460008315061e 0x39a01ac2af0445 0x12f425d8db70a8e 0x39c45f4053896a) (w 0x238c72288c280ab 0x12d402388b11066 0x2bcc0548b52808f 0x196788884311a2))) (q (q (w 0x219c22d80a91e6d 0x19441788af14b6 0x63c0a58883048a 0x130426287690d1a) (w 0x14c02386510992 0x105c18c83150022 0x66c010801b15ee 0x1f0c00680010a2e)) (q (w 0x262c1fc80750fce 0x262c1fb86050fd2 0x197a008c6050fd2 0x1c12023c0051d8e) (w 0x8e40bb8e9903b6 0x3aec0c7841d0412 0x11c3468d1b0316 0x12dc70d870b0eaa)))) (q (q (q (w 0x1fc437d87270972 0x33443f387c31272 0x14e5bf8c66808f 0x14c032c1d7117d) (w 0x13044bf8c7f048a 0xae41d68e250986 0x2cd403f841d031a 0x14e25a80051b8a)) (q (w 0x6340d283530471 0x19e3e185131652 0x2e1443c82a91251 0x194415824504c2) (w 0x1f9c25a80671106 0x3ce66887f10e4e 0x3cc26384c30ed1 0x3ca07bc3150e6a))) (q (q (w 0x45435a84c30e66 0x5dc1d68e9903b6 0x63c20e82090472 0x1a3468d818b1d76) (w 0x1f0c37d80f70eaa 0xc5418c804700a6 0x262c1fc8a4d07ee 0x1c9c3f389390fd2)) (q (w 0x440008cd10fe2 0x8457b801b001a 0xb3c6f740f38336 0x3aec104823902ee) (w 0x1a3407bcd1b0316 0x3cc26084c50ed2 0xc6418a804700a6 0x24e41fc8a4d07ee))))) (q (q (q (q (w 0x1f9c39386fb1316 0x4466887f10fd2 0x66c010801b15ee 0x39a008c00d0002) (w 0x12ec2438db71e02 0x11e23c84b5097a 0x20aa029cea111b5 0x12d402a88831dc6)) (q (w 0x8457b801b001a 0x3b8c42140558336 0x3ce08b8b8501cf 0x22dc4178ec314b5) (w 0x3ce28b888301e6 0x210c468819910f1 0x219a07dc117170a 0x3ec41788af1642))) (q (q (w 0x45e03a822881f7 0x18143f4898b07f6 0x238c46185e7049e 0x3cc07d88b11066) (w 0x8402380550992 0x66c57b84b50036 0x4423c800d0002 0x1944e18972808f)) (q (w 0x121c23d873900ce 0x6c25e84b90976 0x11e400684b50042 0x1f9c0cd8af70022) (w 0x11c66887f10e4e 0xe3c1fd40558002 0x116c479866d066a 0x6fc263850b083a)))) (q (q (q (w 0x270c130848b170a 0x2bdc2348517096a 0x1f9c49c87e91316 0x20ac0b7800119a2) (w 0x11e402a80530042 0x66c00d800d0022 0x296c587821480cb 0x143422d83c51166)) (q (w 0x20ac0b7806518a6 0x145c57b84b50042 0x466887ef0ec6 0x4423c805500a6) (w 0x14e0cd801b001a 0x63c5da817d1d8d 0x1fc43938513075e 0x1f0c3f487bb1316))) (q (q (w 0x1960008cd10fce 0x22c4471852d11c9 0x11e4006801b00a6 0xe3a029c19b0022) (w 0x34073406781ee 0x20aa073c19b0042 0x39c079cb8504c2 0x2eb2073c19b0042)) (q (w 0xe3c6e28eb1033a 0x941af8aeb01fe 0x116c1e288b314b6 0x22dc4178c530a1a) (w 0x8400d824501ce 0x11e40068517096a 0x1fc4393801108d2 0x1d8c3f487bb1316))))))) (q (q (q (q (q (q (w 0x40238cd10fde 0x14c26284c900aa 0x28f2073c19b15ee 0x564000801108f2) (w 0x2bdc02984c910d6 0x236c0cd80211066 0x3ac207bc05501ce 0x44234800d00ce)) (q (w 0x24e43f886fb0e4e 0x14c26280550fce 0x262c07b83fb15ee 0x40238cd10fd2) (w 0x11c2458f04808f 0x238c07b83fb00ea 0x1fa44c580e71162 0x66c00d801119a2))) (q (q (w 0x1a0c008c00d0002 0x14e0068892808f 0x234a02aced51089 0x390c44040679c86) (w 0x17e2f3805f00aa 0x1fc346818f1ed9 0x1f9c3e184b51e12 0x1da418c83f9008e)) (q (w 0x262c1fb8315098e 0x130c00086050fd2 0xfe403a8e4315ee 0x179c30287e91316) (w 0x179c02f882b00ce 0x1d402380210036 0x18143f4898b07f2 0x3a02fc0530336)))) (q (q (q (w 0x1fc177829b051a 0x58c409884d03ee 0xf8c287812b02da 0x130c22d8b270572) (w 0x2ecc45985fb098e 0x22dc41788af1182 0x8400d805300be 0x1d0c0068af7096a)) (q (w 0x24e43f886d50df6 0xfe402387e70f86 0xfdc18a8319149a 0x4430287e91316) (w 0x4433c80010336 0x3241878358801f 0x21a41d683ab02b2 0x256202fc4b51b7a))) (q (q (w 0x148c52e806788b6 0x1fd42fb88cf0a26 0x191c2c8805f0222 0x234c784862d0916) (w 0x11e41718517096a 0x142a02fc5e708d2 0x8a477780c3018e 0x2254061c24f0bce)) (q (w 0x4029888b00be 0x1fbc3b187e90f76 0x11e441580110c0a 0x2bdc25a8047001e) (w 0x22ea02fc19b0042 0x2ed428980c98b4e 0x2baa073c7bb1316 0x22cc52d8025071e))))) (q (q (q (q (w 0x28740738eb100ce 0x23045d985fb098e 0x17c45b88bf115e 0x12d4010801b1056) (w 0x262c00680010a2e 0x18143f787630fd2 0x3c2348479008e 0x4433c819b15ee)) (q (w 0x17e0ae8c5e801f 0x39e62f8d5f1031 0x36f4712818b1515 0x11c3f8872700ca) (w 0xfdc18a8a4d001e 0x4430287e91316 0x3de57b83ad0002 0xafc15d81c30f45))) (q (q (w 0x17243d88235099a 0x3ac45d68bb502ee 0x1fc4393800d0002 0x18143f487bb1316) (w 0x11a400780470022 0x84415400d95ee 0x11c44540fb8336 0x50622d859c81ff)) (q (w 0x52643d81ed11e9 0x6342d08e7b0471 0x23ba0a5c4b51652 0x61e0ac8eb51ef6) (w 0x52c0c38eb510ed 0x2bdc25a8149096a 0x1f9c3e187f10e4e 0x45268053001e)))) (q (q (q (w 0x1fa44c580ff01f6 0x3dc20e40fb8c0a 0x24e457b80fb0986 0xfea07bc6050fce) (w 0x62c245848101be 0xb04545800d166a 0x262c3f88727098e 0x18143f389390fd2)) (q (w 0x3dc234800f0022 0x74450e400d95ee 0x191c0ac850d0b62 0x1fd206fc62d0bce) (w 0x37e06f88770bee 0x37c43080991e15 0x84023888b1056 0x11e42348065001a))) (q (q (w 0x3c117805301ee 0x2bdc25a801105c6 0xd640a440fb8336 0x36f41d683ab1da2) (w 0xb8c06f80fb0916 0x20ac11787ef0ec6 0x3428b80471116 0x3dc23c846900ca)) (q (w 0x44302800f00a6 0x8457b84b50002 0x3ad445d40018336 0x11a403280011182) (w 0x12d400d805301ee 0x19e4007819b15ee 0x19f442140018022 0xc54751837a801b)))))) (q (q (q (q (q (w 0x2fcc1fc83f700f6 0x4633e8928801f 0xc5471280191da5 0x29341fb800f083a) (w 0x1f9c363898b1272 0x20ac30287f10fd2 0x60a00dc4b9096e 0x860a9825f05b2)) (q (w 0x3402023cb41176d 0x3a7c6de405385b6 0x24e41fb831500cb 0x18143f487e71316) (w 0x1bbc0e0819481bf 0x150c19d8693039e 0x73a07bc51312ca 0x16940e081e11ce6))) (q (q (w 0x1c475187d901ee 0x1d9c3e18bf307f2 0x43f487e71316 0x18143f389390a26) (w 0x93402940f7841e 0x223c023886b1186 0x37c1bc846d01ee 0x3b5c4158895096a)) (q (w 0x8442f40478036 0x3b82010c879122e 0x164c59687050462 0x82439580dd0c86) (w 0xcec3b386870d26 0x14e3fe87bb0a26 0x8e409582b91409 0x3b1473f801d017e)))) (q (q (q (w 0x83c12f802100a6 0x1f0c3f886c70e4e 0x1f9c49c841d17e6 0xc541fc807b010a) (w 0x18143f4898b07ee 0x8447140dd9106 0x11b406e88948043 0x107418a83ad1b7a)) (q (w 0x1f9c4c5893907ee 0x11c41586050fd2 0x170200dced70036 0xe7c2cf40478b42) (w 0xf8c2c685c306da 0x2cc4e240dd83f6 0xab40b4899a81bf 0x3ee0b88d7881ef))) (q (q (w 0x2314232802f102a 0x24e420e832d01ba 0xfe405c877d003e 0x3dc58a8085025a) (w 0x105c1f9888b01be 0x3a05cc1110c06 0x1fa43f3898b1272 0x20ac28b80b881bb)) (q (w 0x3c18b40b99dae 0x1f9c4c58939149a 0x152a06fc6050fd2 0x2e444140ff8af2) (w 0x12f425a882b01be 0x225400d84c3098e 0x2df40458ea68037 0x22ba006c01b001a))))) (q (q (q (q (w 0x2e669a808b1bc2 0x3220a4ced71056 0xb64236866b00a6 0xeb445f88671b7a) (w 0x22c042807b062a 0x2fcc1fc83f7083a 0x1c9c4c589390f86 0x18143f887e90fce)) (q (w 0x6c25a81491056 0x22c69a400d801a 0x326458883300a7 0x14e46080531089) (w 0x130c41580df0171 0x324029800d098e 0x21f2006ced70036 0x80c68d401b8002))) (q (q (w 0x21e41358c728173 0x34000867d1156 0x37e4c58a4c8193 0x2a84302886d0fd2) (w 0x9140fd89bb10e6 0x443e8075016e 0x22720a4c00d0192 0x1fa44c58a4d1ef6)) (q (w 0x413586051146 0x52e05b8245096a 0x3240a581491a69 0x27ac52640c9801a) (w 0x32606488828293 0x23d20a5c0b91a25 0x9ac03a8aa10292 0x246469a8001115a)))) (q (q (q (w 0x21ec47281570cfa 0x32600680c91252 0x223a0c1c16f1115 0x15e40c3c9391b4a) (w 0x7ec52681b30efa 0x60c4458aa1110a 0x1d400089630036 0x15e456f888e8307)) (q (w 0x7ec7bd81b3110a 0x6c0c1888b02de 0x2c7a0c1c00112c6 0x12f44f181eb13d6) (w 0x63e4b78da48313 0x65655081491109 0x62469a888b00ea 0x5244794189897a))) (q (q (w 0x34d448b80751542 0x6c0c4891702de 0x32425e84b50306 0x3400d826b001a) (w 0xf46ab87e2801b 0x102428340c988b6 0x5262c683e315aa 0x2dfa006c00d1105)) (q (w 0x19f44218c79010a 0x210a0c1ced700ea 0x60e0c1867d16fa 0x2f1c42c815f108d) (w 0x21466488588313 0x216a0ccc0751076 0x3dc41580850f6e 0x3b5c0cc807504be))))))))) (q (q (q (q (q (q (q (q (w 0x31e415688608333 0x69603a8845010a 0x34d40c1800d0331 0x666606882a8307) (w 0x22320c1cd350306 0x2440f541bd8f6e 0x160c0d941bf93c6 0x6c13581fb111a)) (q (w 0x36441800d0306 0x60e1ba83770999 0x2d044348f351001 0xd40eb41c1909e) (w 0x1f9c4c58939001e 0x3e03a86050fd2 0x97c30280dd03ad 0x3e76b882b001e))) (q (q (w 0x1fa4689898b1d7d 0x20c406ec6050172 0x18b4312800f0116 0x12f425c84b71a6a) (w 0x108a007c4b5001a 0x21443f81c38bce 0x22dc1068a4e838b 0x97c0e241cd87e6)) (q (w 0x180c20b882b039a 0x209a0e2ced7096a 0x22c048883b041a 0x180c20b83f3038a) (w 0x340078d35096a 0x97c0de400f912a 0x20ac042808b1eb6 0x34d43168ed700ea)))) (q (q (q (w 0x34d2007c00d001e 0x3b5c0078053034a 0x225c4d581c2801f 0xdec3468d1300fe) (w 0xc6418a833b1c36 0x16841fb88a712ca 0x19ac4c587c30bee 0xb643f487e7164e)) (q (w 0x12d400088650c0a 0x1fe25b84b9097a 0x21fc04880dd0381 0x3c03f826b170a) (w 0x12d4006862d0c4a 0x34d425b84b9097a 0x6fc0ca888a80ff 0x3761358075170a))) (q (q (w 0x34d20cac26b1709 0x3c03f801b01ba 0x55c4c9407f801a 0xac416c8d4081bb) (w 0x28ea0d2c84910c6 0x65443f81a513d6 0x3400784bd0036 0xac4254896a834b)) (q (w 0x222c44688490bc6 0x65469a887f0122 0x3403f81a50036 0x1492006c895001e) (w 0x34441400f8a26 0x1fe2e68226801b 0x656457808b1061 0x696414808b10cd))))) (q (q (q (q (w 0x3b5a0e0ce7f0d29 0x320e1c24f049a 0x7046f841c58d06 0x3a0420e41cf80f6) (w 0xdec1608a8b166a 0x15cc29941d19b7a 0x75e33f889283ab 0x14fc0cb41db801a)) (q (w 0x8d411b82bf03c7 0x36f40e7837a83cb 0x20ec04588b6839f 0x7ae16d824283cf) (w 0x2a3c56741f38bf6 0x21746f685f7003a 0x2fc0a1880c841b 0xf8c1b6801f0076))) (q (q (w 0x222c4fe88530b1a 0x3b5c316841d065a 0x1f9c49c87f10d8e 0xc241fc8085149a) (w 0x18143f4898b07ee 0x33ec43042158d06 0xfe403a8085042a 0x20ac30287e91316)) (q (w 0x8560ed85e7001a 0xc24118c58308d5 0x18143f4898b07ee 0x85476b81db107a) (w 0x179c67d8858847f 0x3a94751820c848b 0x75442e424d883a 0x216c423824d0666)))) (q (q (q (w 0xddc261824513fa 0x1074316898b0bce 0x3dcc7a18efe83ab 0x76c784841d03aa) (w 0x24e43f887270d06 0x21400980750fce 0xfdc18483f900f6 0x3430287e91316)) (q (w 0x1d40428f0b1d3e 0x1f9c4c5893907f2 0x85411f86050fd2 0xfe20eaced703b6) (w 0x18143f4898b022e 0x76c2f381d50386 0xaec315876683ab 0x1c459a841d03ca))) (q (q (w 0x742002c095000a 0x2a82038c4c70986 0x256423885302b2 0x76c2f38265022d) (w 0x45e69a81d50036 0x8a20a4c45b0291 0x75613281d18bce 0x293c4138091105d)) (q (w 0x1c45ad81a4842b 0x180c20b83f3062a 0x8542548013096a 0x22c41e423f83ce) (w 0x1c9c11f8c071172 0xfdc3f389390fe2 0x79c10a84a9032a 0x262c1fc80530d06)))))) (q (q (q (q (q (w 0x3408b86050fd2 0x116c790405383b6 0x58c254823f8a16 0x22bc4658091109e) (w 0x262c1fc83f7096a 0x14c08b86050fd2 0x502122c1c503b6 0x22dc52d814182c6)) (q (w 0x228c0a0889c849b 0x1d9c0f2841c8283 0x1ec474f8dbd08da 0x60c3f389390002) (w 0x1a4c377814b0f52 0x2041fb80130172 0x1ec43f4898b07f2 0x1fc439382450406))) (q (q (w 0x9340e2800d0c0a 0x1fa44c583f7096a 0x76c02981170c0a 0x29341424013838a) (w 0x2443d8885b10b2 0x12d4009887f0406 0x262c1fc87f10e4e 0x3408b86050fd2)) (q (w 0x4e12281c500a6 0x2162029c11710fd 0x212a0a7c14f1e2a 0x8c400088a31e8a) (w 0x71400980530122 0xfe41fb830903b6 0x225430287e91316 0x14e045882a8027)))) (q (q (q (w 0x18143f4898b07f2 0x30f20e2c87f0307 0x32442941e58b1a 0x3df444581631096) (w 0x3dc2122c091029e 0x18d47ae87cf149a 0x259419d8210849b 0x23bc79f8f69062a)) (q (w 0x130c7be85a71ef6 0x244122888b049a 0x24e43e183f907ee 0x18143f487e71316) (w 0x2dac50e85a110fe 0x7142fd822f0002 0x76c08b80130d06 0x218a006c4b5001a))) (q (q (w 0x50442540139d36 0x360068894822f 0x5064bb89db10a1 0x5320e2c4f30019) (w 0xeb437241db82a6 0x11a4126cdbd048b 0xa1600684890507 0x2243638939039d)) (q (w 0x181474e87f10fce 0x73e263800d08d2 0x2fc59980890381 0x3942d941c18176) (w 0x74346808901cb 0x7040898b350472 0x1c9c363898b1272 0x1fc43f487e70fde))))) (q (q (q (q (w 0x70600086e50c0a 0x5340b4867f1065 0xfcc44081c11076 0x11e425a8603082e) (w 0x1224263837b0ed2 0x209a0a6c00d08d2 0xdec0a6884f0382 0x122414284c70ed2)) (q (w 0x21e20a6c00d08d2 0x12d4301841716b6 0xa1642f891708f2 0x247c17785eb1c81) (w 0x17245968bb503ea 0xbc16087b11bda 0x2fc47188231cfe 0x1b94095816902ce))) (q (q (w 0x1fc436387270e86 0x24e43f487bb1316 0xa146d486050fce 0xfec03a808900f6) (w 0x3ac43f4838d1316 0x217c37283ad0c0a 0x5344688843122e 0x12d4301841707e6)) (q (w 0x536006846908f2 0x2e441d6812d1b79 0x122c42180850dca 0x34234814d091a) (w 0xa1623c89c8829b 0x832143c62d001a 0x1ec3468ea300c6 0x262c49c83fb0112)))) (q (q (q (w 0xe343d487a10e4e 0x13343f887e90fce 0x1b941d686051d62 0x11a463f8859108e) (w 0x8363168635001a 0x834126c48b0499 0x342348881050e 0x73a106c1c5029a)) (q (w 0x20c478488c30916 0x3423c814d12ee 0x17245da8efe839f 0x1eec1fd8d0f0f62) (w 0x1fc43f487271316 0x31fc758838d0c0a 0x18b431a81c508d2 0x131c006847912ee))) (q (q (w 0x20f418c83fa850f 0x24e40388c07011e 0x1fa43f387271316 0x70441986050fe2) (w 0xa1c245876906f6 0x25dc10684c7039e 0x342348479029a 0x84455414d838a)) (q (w 0x99455040218282 0x506455891711e6 0x276c132809510b1 0x2c1af8141022e) (w 0x1d8c1fd8075000a 0x1fbc393898b1272 0x18143f887e90fce 0x1e6435c86ed0042))))))) (q (q (q (q (q (q (w 0xe241c6879f0f46 0x46de84cd0912 0x342348479096a 0x7140a78881016e) (w 0x3b944414005829a 0x1612280048043 0x224a04acc351135 0x93400241178a5a)) (q (w 0x160e2800d08d2 0x21420a0c1c51115 0x99401041c18cfe 0x21240a6801b0cfe) (w 0x2292010c00d091a 0xe3c1fd8c070632 0x1074245801d00e2 0x262c49c884b1516))) (q (q (w 0x1fa43f389c90e4e 0x254302862d0fe2 0x3423c80011156 0x17243d84095898e) (w 0x1c9c4c587bb176a 0x18143f887e91dfe 0x11e4758885110be 0x8360b78882839f)) (q (w 0x7d44118c07103d 0x6444d6829b05de 0xfec7b983191c4a 0x107400e8209011e) (w 0x2a2c3d88b3500e2 0x1d0c393898b1272 0x18143f887e90fce 0x73c245820d0582)))) (q (q (q (w 0x4ac0b7816302da 0x131c006846908f2 0x3b944ed88e2839f 0x25dc428424584ca) (w 0x23ca122c24510be 0x2c550835f03aa 0x107400e8dc700ea 0x1d8c5458b3507f6)) (q (w 0x1fbc393898b1272 0x18143f887e90fce 0xe241c682450582 0x99405b84791d62) (w 0xbbc0fa80e68017 0x38940c889ad0536 0x82404783fb1ee6 0x1c459a841d003a))) (q (q (w 0x262c49c8a8b0f62 0x1fa43f387430e4e 0xb0409886050fe2 0x73c005848b022e) (w 0x5040108881012a 0x12d40a68005098e 0x714006846908f2 0x2e33f886a800b)) (q (w 0x62400581530381 0xfcc6d4800d091a 0x3423c8603082e 0x2cc123400b896a) (w 0x50400581110043 0x140e185fb038a 0x46c447400b882e 0x70c7728ef280e3))))) (q (q (q (q (w 0x34246800b1092 0x7cc010400b800a 0x23e0e185fb082e 0x2c04780c31125) (w 0x12d400684790282 0x262c5954005800a 0x16002887e8017 0xc3c18c8019006d)) (q (w 0x16cc20e80bd0266 0x3cec6de86a50176 0xfec244848508d2 0x23e1508114806f) (w 0x5434680771669 0x80c0a5821b07f6 0x1a7c39387ef0172 0x1b343f4898b0fe2))) (q (q (w 0x8641458d2080ef 0xc64289868d040e 0x261a04ac98b07f6 0x2dc45588791bee) (w 0x1ea468983fa8187 0x11a46de84cd071a 0x1e6c03b879481cf 0x2e423480e71d72)) (q (w 0x36f203bc7e91316 0x3423484891d2a 0x39e302814109e2 0x1404582410c09) (w 0x210a08ac14109e2 0x504073811500aa 0x24e401b824080ab 0x1fa43f386c71316)))) (q (q (q (w 0x404586050fe2 0x5042788005001a 0x15602a882b098e 0x122c0a084f10505) (w 0x20ca08ac00d00aa 0x45e41888430b2a 0x2592098c12d1721 0x20f441f80950676)) (q (w 0x301c34f87c31602 0x18143f887e90fce 0x17ec3168a1d0b42 0x20c442181170ed2) (w 0x122c08a84c70262 0x12d402a8091091a 0x14006846908f2 0x1fac67b88d480ab))) (q (q (w 0x21f46f08882812b 0x220a08ac0011102 0x58c42441178b2a 0x45633f8114829b) (w 0x3bb20e0c45b0a11 0x8441fd82190622 0x716263837b00c6 0x1c2009c0130185)) (q (w 0x2a8444283590666 0xfec03a887d04b2 0x131c7588389071a 0x444081150026) (w 0x1fa44c584f108d2 0x53430287ef0ec6 0x4e006814100aa 0x1c602a820d0281)))))) (q (q (q (q (q (w 0x21940e280671139 0x1a7c14b84b50002 0x24e43f4898b0fe2 0x2da2033c6050fce) (w 0x36f41d683b10a82 0x56427884b510f2 0x7bc06488188187 0x3e44d682c505de)) (q (w 0x30c26381c50e92 0x1724102801500ce 0x24e43e18c69043e 0x1f9c3a1869f1316) (w 0x1f8430287f10fd2 0x5640b68071052e 0x50423484790256 0x1234002809100aa))) (q (q (w 0x19e00680130916 0x12d444081171125 0x1c60068013091a 0x23ba061c23f11a1) (w 0x23cc19d8a1d0b4e 0x1a34285845b083a 0x19426381c50ed2 0x81c00a80c30bf6)) (q (w 0x262c49c8c69043e 0x1fc43f487e70d3e 0x1c414b87e10c0a 0x244246848b00ce) (w 0x11e425a80550026 0x13c4002800d08d2 0x52c10c40138282 0x11a4263837b0c7e)))) (q (q (q (w 0x18143f8869f0406 0x4c00680e70912 0x78c3ee4055800a 0x52c345876f0dd2) (w 0xe341fd80930102 0x8dc20e82cd0592 0x1dc263894d1d62 0x34234800100aa)) (q (w 0x80c05c814109e2 0x1fa44c587f10e4e 0x4c30287e71272 0x14740c04055800a) (w 0x1a1c3b786df0fba 0x3d414f80730d2a 0x8641fd8015051e 0x154048848d1342))) (q (q (w 0x1f9c3f7869f1316 0x2e410187f10fd2 0x400280130c0a 0x1644a800d08d2) (w 0x360e1825f1185 0x3445782531161 0x160028af6801b 0xd3c1dc83bb0cc9)) (q (w 0x2a341df84ec8027 0x27dc4404055964e 0x19e580888e80cb 0x1c61f1858d0b81) (w 0x218203bc389079d 0x77c0cb40b9890e 0x32633b80048187 0x20aa073c6710009))))) (q (q (q (q (w 0x45603a8bb1010a 0x2142f38751044d 0x1d408a883311c6 0x45e6678842822b) (w 0x1b1c4c5893901c9 0x1fa43f387ef0e4e 0x25820a0c6050fe2 0x333c468414b970a)) (q (w 0x1324073814b1712 0x50400d80c9000a 0x454000814b022e 0x6c06484c901ce) (w 0x40a04115800a 0x45608a8882822f 0x21fa0a0c1cd105d 0x97c4414115822a))) (q (q (w 0x22fc0a081168297 0x340a588b1105e 0x105c25a80e7022a 0x2bdc064801b0c06) (w 0x26ac0738b86801b 0x21fc4418001001a 0x6e33b888a801b 0x1ee03d80890d29)) (q (w 0x1eec4c585131769 0x1433c800c8113 0x9646c6888e801b 0x30e43ae40c98152) (w 0x143419983c506b2 0x218c44581590192 0x1426484bb096a 0x76c0d240c988f2)))) (q (q (q (w 0xfcc045821503ce 0x180c20b87df041e 0x132425d84b5001a 0x45e23c8115800a) (w 0x2e3408b80c91101 0x96455088848193 0x45e03a8091029e 0x1f7a04acddb0129)) (q (w 0x132425d800d022e 0x34208bc0050192 0x1f7c03a8091029e 0x23ac439803d0152) (w 0x132425d800d022e 0x45412c80c9000a 0x7b2068cb8d08f2 0x45646288cb096a))) (q (q (w 0x21a408a81950fbd 0x3410780c901a2 0x32600284c90976 0x21f2068c3d70a19) (w 0x2232064c0010192 0x39c18488930462 0x252073c0c9061e 0x56405480e70cf2)) (q (w 0x218c12c80050976 0x12ec44580050992 0x16ca04ac881000a 0x12ec00680011d66) (w 0x1fc4363800507ea 0x1f9c49c87e91316 0x254064882b0c0a 0x21f404a800d0306)))))))) (q (w 0x1a3479d40018002 0xfec1fb80810126 0xccc56e8418812b 0x60008af68193) (w 0x1c9c10186590469 0x400686050fe2 0xcaf7000a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,140200685805622),(5,844352184853002807201443274825),(7,13134568226422474448932),(8,1144052852273913953),(9,9408965512754080956615),(13,15033426041),(16,9076761955752708653208),(18,99135754523020228232028167),(26,1139516820946329748),(27,31243389005768988910458953050053142654824369823764),(28,68009493660596985775947921),(35,127557308907631),(36,62871706577752443885592712),(39,5801001902343641559859667077931025),(40,279256165937225748),(41,83568588398613),(42,631425893670441575936614187166),(43,68727597744228),(47,1013431976714297489),(49,188022327418887),(50,140200081801270),(51,140204511576166),(52,58337681387904169407537289),(56,1071980419862626473),(57,1932071729677631507),(59,12396644414229773402128),(61,1842018978516606982),(63,1112492474403037332),(68,15385052988466640101453),(71,170157136123470415852999879469866263420974),(74,102763306736110761081741318),(75,25389360799403214108672004),(92,9371648620262064889941),(97,10847144917140509089798),(100,31435871762645741338132488),(104,1013431976714690720),(105,1121498015665127448),(107,65289410679062857111486612),(110,869283249036443676),(111,1878056576125411401),(112,8302003217603390636168),(113,108202919607636518030991401),(114,583981373029937081150659833346319402082324),(121,139101174407192),(123,1013416031178530973),(124,11363649248705133256724),(125,1013431976446140561),(126,1860055372157902903),(127,140203236311209),(140,2398346975800010727444),(141,17114652841),(145,57429843203460139597349006),(152,4464580457243334615060),(160,344406965895083886101792406486083472621589),(164,564568668182746413416221679752),(167,725163659088871452),(170,1148554810553467081),(173,8412530502476195242009),(190,107598235323386772274356229),(195,227064586887241),(196,869283245211238428),(199,187473645461577),(204,98966247743509),(208,421971237936866459912162554896454367887364),(220,1044936279962296456),(222,101167217672292),(223,477899262766580139683649945621),(224,68010268698594047796912273),(227,59157704398011392666285937046048768028),(232,139100570427540),(233,67797849085458154250345060816981925908),(235,16912425025),(238,886396201694690895436865437737),(242,1062973220607885481),(243,8264952076524132671509),(245,1148553157259223199),(252,9408979023552426229964),(261,124833028428547197332021267),(266,810733705034899477),(278,1139514072167260308),(285,31435871731111197359398950),(319,8377645419076633698935208963096617),(320,626473226745175372667871297564),(322,1139548156826198109),(350,1819524072808636460),(371,138551351042169),(372,9408974512256620175567),(383,8744806135767129096376),(437,1121531562246709432),(445,224306412503116),(455,3431477246561202905094),(459,128452353245149422426816524),(471,13208332683068297371689),(475,1013430876934627488),(484,462838519469914276700740816795513250979861),(490,1148545462221480112),(504,9224480056518159024340),(510,227806659411204209047674978316),(518,990910679573102740),(522,9335115471769868869780),(528,17114652901),(529,1098984424299995164),(535,999917878962077846),(538,1013428127551529110),(539,9408839397120100843670),(561,8456552548),(569,67708074096648892068585630),(570,14161248411),(573,1837521980522930254),(584,179776191578188),(607,1144031963700273247),(641,76473782561664169179316385),(676,131407277523143),(677,140203303690438),(681,1108013067185873103),(714,1148557008100139191),(729,846853755896494440585397215252),(741,235303676428338),(780,136904768684216),(781,833231906056503320),(786,1148555358832697527),(800,93091900287288364071419924),(806,139104060407996),(807,11363577188362718978073),(817,17114800359),(821,140203706269886),(822,9298185943824139460677),(823,631423777755100336306609701014),(836,229254349103124),(837,216055242866692),(839,163281168121894),(840,213858904293420),(841,222652312633348),(842,224851335888900),(844,1531277205324406804),(845,3800452665382795665449),(846,3383607),(847,3547445),(848,227052842532902),(851,3350793),(855,51510160846302823079829717666335080452),(862,99135754586070623149162501),(866,3514649),(867,3547417),(868,3219739),(871,73752777004220180550230217),(872,3547421),(873,3514655),(882,66527433515078),(889,89767428043307229095829545),(891,3481897),(892,139101979713693),(893,3547433),(894,134155922612420),(897,216060075294796),(898,222105241501740),(899,224854020571180),(901,222657145061452),(906,2531609),(907,3121461),(910,2140029502323630850052),(911,180871810457608),(915,3547447),(919,37479061866046405432672284),(920,3350845),(923,38083524784862568542208030),(925,1139531116745236680),(929,3547457),(932,30226466255621554296102916),(933,20605062413339159585956242541011763204),(944,3481929),(945,3514697),(947,229256362475570),(949,7261835529744121302002566739337252),(952,3285329),(956,1139534414273028249),(959,12581143384562709635110),(960,12581242475300793319484),(962,32644834507276464907952164),(964,2924887),(967,8302025743848334500000),(974,3800484190580992712740),(978,881506399244266231986032812052),(979,107598382910851808959569961),(981,126034354072493372836585513),(983,1026930674324283433),(984,1396151622304153631),(985,127558852591799),(986,238048428613682),(989,3416421),(990,3481957),(993,3383655),(995,3481959),(996,9335065929974206242976),(1002,616568799736059176962473820184),(1003,1396185707164639263),(1005,4464580473187864035348),(1008,4464580486932766040093),(1009,8302007721203017785480),(1019,1824010081726464031),(1020,9371972920119111884869),(1021,8412670170691841892436),(1022,3416445),(1023,1148541614803321039),(1025,117110136283164),(1056,1139547611432943800),(1118,8006697660043565269044),(1136,8597047495454515265576),(1152,2287643984012358393864),(1162,977347096280104984),(1173,1540287703718486089),(1174,3468379737510031597576),(1175,31133418915280303409061913),(1176,134703866224821),(1177,11363577188362450542617),(1178,1098984424098472089),(1179,9408812373322977894598),(1180,3383639),(1181,2810185),(1182,109953914445833),(1183,3136225745947647541273),(1185,9408965508355497394334),(1186,140203706269907),(1187,9003002017000365129797),(1188,3800421132485601165320),(1189,18858360919),(1190,170428463505461),(1191,1148557009912430812),(1192,1148557009039884501),(1193,9408839395470833500310),(1194,9408812373322977501337),(1195,11363464594523139842073),(1196,1013431976714764489),(1197,1067452076055625780),(1198,1067469668241670228),(1199,1139547610292125880),(1202,13208364209916567396422),(1203,8006751685094735937600),(1204,1121515614495309896),(1205,1148557009576755388),(1206,8302025742199402438809),(1208,616567892746951952956283404412),(1210,9187577545776039968840),(1211,1148557007965921461),(1212,188571948974100),(1213,1148557009912398040),(1214,1121531562716569813),(1216,1121530463137759433),(1217,2941271),(1218,2548021),(1220,1121515067961442473),(1221,3416405),(1222,8596867351469420511256),(1223,1148557009576886460),(1224,1121515067961417897),(1226,136903694819512),(1227,1148554810553598136),(1228,8117540287063462060180),(1229,869298094323605664),(1230,1121526065158463684),(1231,1013430876934578336),(1232,1387138925356941332),(1233,136905774579798),(1234,9408812373322172194966),(1235,139103590645948),(1236,139104663568468),(1238,3320765255823988736044),(1239,1121530462735098040),(1240,1121530462130864311),(1241,9187586568369598701721),(1242,869299194304995481),(1243,9335178538107838931125),(1244,1139548159443738805),(1246,1139548161053532221),(1247,9002979499001624690836),(1248,9003024538847128756372),(1250,1148524020133961878),(1251,102763306808172203745714201),(1253,9335025395928627650708),(1254,3416373),(1255,139101979811997),(1256,2793781),(1257,1535756613347213332),(1258,3136252766445698842644),(1259,1607840598483181641),(1260,31435797993682745161973780),(1262,9335151480773329264788),(1263,3514709),(1264,1121531562716209321),(1266,1044941228771451016),(1268,139102985756733),(1270,257515709381282286892631621640),(1271,2941285),(1272,1139534415481462938),(1273,110513268007048),(1274,9335065933273479381197),(1276,1148554810553467064),(1277,1013428677374115933),(1278,1139548159779184797),(1279,139654017630407),(1280,1071984268623323333),(1281,8302007725051375820960),(1283,1139546511787131068),(1284,279253417023799316),(1285,84122773667870),(1286,118209849245750),(1287,1139511872942481556),(1288,905329640322965640),(1289,9334921797191997825177),(1290,11437553318590417354790),(1291,127558718496969),(1292,9187586568371679437001),(1293,1121530463204991192),(1294,1148557009711120606),(1295,3320765255821304053764),(1296,136901480063124),(1298,1387141674270367780),(1299,2941239),(1300,1540300898059345990),(1301,31435207585274149434720264),(1302,1396149973036736550),(1303,107598235332395619655786537),(1304,3514711),(1305,9187586561774139646105),(1307,1139545962031309010),(1308,1531274456545533981),(1309,1531277205324603421),(1311,869299193499615293),(1312,136904768676053),(1313,170980367065158),(1314,9298230997419579539660),(1315,423386197420032038),(1316,1950076232515354632),(1317,1144030861974052948),(1318,1531279404817883209),(1319,810733700538114069),(1320,38386973832974677473402909),(1321,130857723297873),(1322,99135643779503741924089881),(1323,1144006672718241832),(1324,1261030437799796753),(1325,8412616116498780954676),(1326,8412616117598292582454),(1327,11363577185613537116185),(1328,1396170314471628838),(1329,99135754459968184181399577),(1330,139104597377253),(1331,267426484283635819374929559620),(1332,11363577184513824161817),(1333,38386530966984125631946777),(1334,9371909852130196578344),(1335,3394583752916427022356),(1336,136904768413877),(1337,1121530463204991160),(1338,187468410421256),(1340,2810165),(1341,257506036793989633953746812936),(1342,391851652635893780),(1343,391851654179602470),(1344,15975263202941212065817),(1345,187468880224276),(1346,414377897109954580),(1347,102767107283366575700705300),(1348,414377897109987353),(1351,170437120548902),(1352,9187442420738211446838),(1353,9187586561773334544583),(1354,89464237222577360865640456),(1356,9187586561773334438041),(1357,1121523864054464665),(1358,9187586568371679338649),(1359,11437274089915827929119),(1361,1121531562716471449),(1362,3579051193653321211912),(1363,68010194889103605864071327),(1364,134155989721293),(1365,990910679572062229),(1366,31133049971391631573884953),(1368,9002984003701568995476),(1369,229253879201812),(1370,15385071003414905503812),(1371,7748766872050519959116362566647870),(1372,12618144960200697258015),(1374,1531292598487195673),(1375,1121531563521679544),(1376,869299194036486289),(1377,1121531563521925304),(1378,136905574113464),(1379,136904701681862),(1380,1121520016703291573),(1381,9408965512753745420478),(1382,423388948346871828),(1383,9408965512753745215647),(1384,102767107283359978630840340),(1385,1121524412534292534),(1386,8560302678878136598664),(1387,136904298799288),(1388,1013431976446263389),(1389,136904701575352),(1390,12654934849062871531528),(1391,3800443658184346378260),(1392,2924825),(1393,12581165904211053658180),(1394,1139548161053663293),(1395,1121524412534521910),(1396,37782732284096247601799193),(1397,102767107193235758475804692),(1398,8302007728900270194847),(1399,118209849516185),(1400,1013428677844263072),(1402,135255501365319),(1403,66527433572439),(1404,1148553157863211191),(1405,140200686059703),(1406,1035937876733272169),(1407,1139548161054646460),(1408,140204511650014),(1409,130857387614406),(1410,1071982620496699568),(1411,140203706351847),(1412,9408852906269715513494),(1413,127558852731081),(1414,127008962699462),(1415,99135754491495030840434705),(1416,869295893890195517),(1419,9408852906269715611798),(1420,13208413748962578186278),(1421,13208332683068834390054),(1422,1139534415213011092),(1423,1531292598487392285),(1425,139104060481732),(1427,1148557009710989502),(1428,13208364209366676987945),(1429,1030043190745809848436311908425),(1431,544992731664162824),(1432,12544222871518856880148),(1434,170428463505427),(1435,186926976639044),(1436,153942432620564),(1437,869298094524858513),(1438,1148557008100319422),(1439,139100838273117),(1440,869299739899117598),(1441,1148557007630377119),(1442,139102516584605),(1443,108202698242201285109932073),(1444,9408812373322977894601),(1445,1139528917520589001),(1446,99135643833552435346219033),(1447,1396146124410396679),(1451,12885942393),(1452,140200014692416),(1454,2361444477154332344336),(1456,3542180230654153293840),(1459,16980418756),(1462,9408979022452847386812),(1464,11437229051170506792998),(1465,1878069770868924493),(1466,139101174407316),(1467,14647975849153043628057),(1468,544994935452770340),(1473,1139544859096842421),(1474,139101174431925),(1476,106115154485372),(1477,27918278760),(1479,28723585128),(1480,544992731664162836),(1481,1697874653382606856),(1482,73752887684684622807498900),(1483,9335160520959879397580),(1484,968375087236636726),(1485,16912425057),(1486,84930876043463644256976904),(1487,139100368904340),(1489,15503909065),(1491,1148545463832150192),(1492,13134568226422474448964),(1493,139101174423733),(1495,13134568226422339960883),(1499,140203236507838),(1500,140203236450505),(1501,9003002018100078477460),(1503,7221164292126739278796507256168516),(1505,881451090740431394915691765796),(1508,169876694179860),(1509,3088713),(1510,574473094970082798742581878982),(1511,17046642785),(1512,1121531563521802441),(1513,12885893217),(1514,138551350992993),(1515,130306960736462),(1516,1148557009711014095),(1517,1144014367420325942),(1518,1144019866857775168),(1519,140204712829133),(1520,1148554810553598168),(1521,5132068673496107844175547592024245),(1522,75264229462674642682151064),(1523,108202698242201286787850313),(1524,130307430351045),(1525,196269000269892),(1526,1396172513025081351),(1527,1765480330611507246),(1528,1148538315999994054),(1530,1121530462063755417),(1531,1121524411594997800),(1532,136903493492920),(1533,8302034751047723458720),(1534,67102983767833649421140112),(1535,126458804224199),(1536,9187451443338951557268),(1537,1139547610023387289),(1538,9335065929974743072916),(1539,140204712960220),(1540,139105000005852),(1541,99135754586077220420763656),(1542,98961750958101),(1543,1044961021591658672),(1544,9408960999808268959897),(1545,1139547609419669688),(1546,4464575992129231691817),(1548,9187577528182779985960),(1549,9408965512754550874334),(1550,15237474531176885067814),(1551,136905708314808),(1552,140204444524728),(1553,1148557007496159389),(1554,1121530463137865912),(1555,616568497062323850772938686616),(1556,1139547611433074872),(1557,12654934865557425012774),(1558,1121522215726686392),(1559,1148557009912316094),(1560,31435797993682745497518100),(1561,3800484189480675475476),(1563,8449622216635707965641),(1564,27716673606),(1565,1139540463198052540),(1566,1062977070509400240),(1567,32644834507279763442794516),(1568,22953058391),(1569,12544240884268099248148),(1570,1013430876867518665),(1571,1013431976446206112),(1572,1013431976379097248),(1573,1531276106215890964),(1574,207261633232934),(1575,1387141674270367764),(1576,2213848007115335213076),(1577,8302034753247350628505),(1578,1261037034802487321),(1579,1261061226339966996),(1580,1535760461839351828),(1582,1013431976714756297),(1583,1013431976714305681),(1584,1148536116774953113),(1585,140202833731774),(1586,139105000005820),(1588,11363577191111095369757),(1589,4464580484184322654216),(1590,23958855784),(1591,1139540462862344349),(1592,9334921797191528063129),(1594,9335178535359059861661),(1595,1148557009778081980),(1597,110513872085161),(1598,140201625632927),(1600,188570405363762),(1601,9335065929974743187604),(1602,1139548161054572749),(1603,1139548161054449757),(1604,2924853),(1605,1121518367436087446),(1606,3210116313278843166745),(1607,4501446939737518915604),(1608,1121502422705283220),(1609,1121530462063829145),(1610,238048428613685),(1611,9335174021313602404500),(1612,1121531561441165465),(1613,1121523865061171353),(1614,1121523865665151129),(1615,1878068121399910453),(1616,1121531563521925336),(1617,136905574113496),(1618,1121530463137865944),(1619,8302034753246813757597),(1620,1121531563521908952),(1621,9408852906269245431953),(1622,93091900179186579986096153),(1623,1139547610493419735),(1624,1121530463204942039),(1625,1013430876934611104),(1626,8302034753247350349981),(1627,1531270607113986073),(1628,139104127353029),(1629,1261048029985841169),(1630,11363757328498918924308),(1631,206716306792489),(1632,62871263855890825760325768),(1633,1148557009576493149),(1634,9335065928323797557396),(1635,1148541614467653792),(1637,9408852908468268695711),(1639,1139516820744904864),(1640,206716307021865),(1641,3136252770294190981140),(1642,136903694680233),(1643,1396185707835744306),(1645,136904701567177),(1646,1121531562716307637),(1647,1032544755960121346228140548133),(1648,93091014645392451370721300),(1649,11363464595622852796441),(1650,70126147119328882568274118),(1651,616563660990074482535658275016),(1652,9076798003793396162710),(1653,76469022657601429519638569),(1654,1121506820483260569),(1655,9335065929974743187652),(1656,117110337872025),(1657,1139547611433066680),(1658,1121531562716602552),(1660,140200014766230),(1661,1139544858291314836),(1662,586853704731496090487578239174),(1663,1261054628464951321),(1665,9335174024611331768473),(1666,591805464962424588981524570308),(1667,1071984270166835400),(1668,487343506729484181095382454188539709521961),(1673,1842018980395655174),(1674,27716730967),(1675,64382716314351885700243604),(1678,20871626839),(1679,423386197889835061),(1681,136904701386933),(1682,1121531563521540265),(1683,136901480063145),(1684,9408961008054606168217),(1685,107598235323386772274618404),(1686,1108003718182658207),(1687,140200484135007),(1688,13135149190774271000612),(1689,127008962699465),(1690,544992735691186196),(1691,10330361346455935025169),(1692,1148557009576632508),(1693,1148557008301646014),(1694,20871848040),(1695,544992733207871526),(1698,140204712976574),(1699,136903627546777),(1700,130306356609221),(1701,1531292599292960788),(1702,1071984270166859976),(1703,9076843046386605293767),(1704,1013427027637182621),(1705,1148554809748136137),(1706,1148554810553442505),(1708,1121523865665077401),(1709,1121530463204597929),(1710,9187586568371679535305),(1711,1013430875927609497),(1712,9335178535359395365021),(1713,1387212592636117028),(1714,9261364524271848161428),(1715,2941237),(1716,1013430876733251744),(1717,169880721203220),(1718,136903627808937),(1719,9335174032858675683481),(1721,8302007728897048961169),(1722,1139538264174731440),(1723,1139548160047718557),(1725,1013431976445812881),(1726,1148557009912430780),(1727,99516071190612),(1728,1148557009912266936),(1729,1148554809747972277),(1730,136905171468519),(1731,1148555360644874430),(1732,135802304004277),(1733,139104932921573),(1735,16980582629),(1736,1950115267191676969),(1737,1535760461839237140),(1738,626473226745202337637497864212),(1739,1396172513025081385),(1740,1121530459781800084),(1741,1139547611432681641),(1742,2109625644956638050465994297081897),(1743,139101979844796),(1744,3800421132486674948116),(1745,6896269358449091014425790843887622),(1746,188023401275465),(1747,136905573720233),(1749,423386195876323348),(1750,1396149423549374502),(1751,108202919607636519171989555),(1752,108202919607636520111628361),(1753,1148557009576673463),(1754,1013431976714739913),(1756,9371702663459204046949),(1758,38084705520614419095715870),(1759,31133566489232894025154598),(1760,1531292598890307652),(1762,170427993604115),(1765,544991086557978665),(1766,17046675577),(1767,106115221495944),(1768,139654889152609),(1769,117110941851801),(1770,1144037459044016224),(1771,1135030259923492960),(1772,1013431975707672733),(1774,1139534415213011140),(1775,9408965512753745240223),(1776,140200686051497),(1777,1032535084037082625523725967380),(1778,36573991008492343938850836),(1780,1396185707164516383),(1782,30830486416546749686530052),(1784,1261043631872221192),(1785,129757942775889),(1786,1121532109115932726),(1788,15369674953),(1789,9335174023512827027657),(1790,8412679160296561352741),(1791,136904567087273),(1792,75264635327054916348788790),(1793,1148557009912447198),(1794,139104932520105),(1795,9335174032859279843512),(1796,31435871794169839217836052),(1797,136905774579814),(1798,3468379745756368838681),(1799,99135754568063921825587268),(1800,11363649242107862130708),(1801,7822122094977765023765),(1802,8302025743298779947161),(1804,3468379734761185419284),(1806,207264116547604),(1808,89464348029142593159110664),(1809,959370087072440473),(1810,30830929165428868883472390),(1811,31133566489232894025154601),(1812,11437445230550093045801),(1813,1396172513494884393),(1814,671102871911268377),(1815,1261024939771830280),(1816,1261054628464893960),(1817,238045945298952),(1818,207259619721224),(1819,89464348038150891925479432),(1820,257522661737870855769774694441),(1821,1932073379280691225),(1822,38387195256937462955900969),(1823,8302025743848535761041),(1827,117110270763161),(1829,25300754502),(1831,9298257997024158195865),(1832,129757943210197),(1833,881444743842984925567394422825),(1835,1148555359033942175),(1837,89464347903039054343864345),(1838,1860043277261791305),(1839,8301994210404135673992),(1840,255046176864326375480163336233),(1841,65289853441461269392728214),(1842,11363649245956354228265),(1843,1531279404348022804),(1844,1878056575655550996),(1845,15385039467770274029593),(1846,68010194889106355112902815),(1850,4464580486932766040089),(1851,99135754491495030840434713),(1852,143617668984422448746939432964),(1854,240188478467466595579633975340),(1857,162181857787948),(1858,30829748429675369062522886),(1859,1139540463197888669),(1860,20737630312),(1861,1071986468787191953),(1863,13208337187768711503919),(1864,64987179224159200287596694),(1865,139104060506341),(1869,1148557008301383839),(1873,15090976939997661380612),(1877,4464580475935032287252),(1878,5354734420190529641733038620614660),(1880,37480242601799905253621788),(1883,25301672023),(1884,12839492374438441771036),(1886,5030594721826793206153855766880408),(1888,9408852908465047462033),(1891,6287802019983819595468743240630276),(1902,8560302678878136615108),(1903,8523409190730717511876),(1908,1148541615004565708),(1913,12885926009),(1918,76473782494092579695919132),(1929,9335079443514820132892),(1931,11363433067126389547028),(1935,16912474233),(1938,16979361861),(1939,76472970373431441928667166),(1943,139103590645886),(1946,9334903781686459678748),(1948,140200551833664),(1949,1783494178157273166),(1951,9335047906772287815708),(1961,841829452995819715360890863620),(1964,9334921800491069603997),(1969,1139548160047718581),(1977,27204041057644087159070738),(1980,846778190912257752118025691157),(1981,1013431975439237273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7c24682a30f01 0x21fc5108890800b 0x36944c18b1a801b 0x45656b88b281cf) (w 0x15f408bcd4f0aa1 0x53622c89888297 0x60e2c385dd132d 0x20ea0cacc031125)) (q (w 0x29320d2c859010a 0xe34758400b8016 0xc5402283fc8387 0x108c44140458916) (w 0x22e43bf8aea838b 0x73e2be8a72839b 0x10720eaca7507f5 0x7c1ad41db8f16))) (q (q (w 0xfea0f6c76103c7 0x30ac20e41f39506 0x8361f4851083eb 0x342108c3151d61) (w 0x16a42a7422789b6 0x8fe0c78a4c8463 0x262c3628a310b65 0x14ba120c7210e4a)) (q (w 0x29f2122c5970b06 0x117466a424d8666 0xa1e2c58e008507 0x24a4146c5ef1a49) (w 0xa6e22e88408527 0x8d2152cbeb0a4d 0x168452942a7975e 0xaa61998db106b2)))) (q (q (q (w 0x1072162c7210469 0x28c405d80bd1d5a 0x38cc3c842c78d8a 0xbb62308cd485a7) (w 0xc2e042813b03e5 0x1d404289dd10a5 0xabc46a43178bc2 0x1a5218dc2250616)) (q (w 0xcec1bd869d0416 0x2a1423484c50d7e 0x4ec6d580bb14fa 0x333c28289b68417) (w 0xc5418c820b11aa 0x23d44fe88530636 0x33546cd89970ba6 0x73c47785130b16))) (q (q (w 0x14ba18bc3170bc2 0x8ea18dc5331a92 0x278211dc33b0326 0x1c9459a433f8bde) (w 0x2a121a9c695058e 0xabc6c44355890a 0x178446d861306df 0x26dc2e9861286eb)) (q (w 0x2b8c1fb43778bc2 0xe1e16c8d8686f3 0x176c4cb438990ce 0xe4e5df83f68723) (w 0xd4c00e87250471 0x1a9c09d8c8d058e 0xc641fa837b1d62 0x7411c42c7862a))))) (q (q (q (q (w 0x18c19a8adc86a7 0xeae0b38c5e872b 0x2ada1d8c4a91969 0x1e3451887c7100e) (w 0xce426285a30832 0x2e289800a8767 0xf366d382831195 0x349c1e7c0011121)) (q (w 0x2e2444143f59102 0x10262c3831a87fb 0xde2212c63b1569 0xc3c28982a90b22) (w 0x1e0c3b0877d0f86 0xc7c2984379949a 0x26450744658b32 0x11b612f8b8488d7))) (q (q (w 0x19b40f1c1e3036d 0x36943c687610666 0x162c18d848191e6 0x19d448b8925029a) (w 0x99c2f081cf07e6 0x122e31d85228907 0x24843fc8a4d0a26 0x262c3dd831b11ea)) (q (w 0x53447a8da50f16 0x17bc70589291232 0x178413383f313c2 0x1096212878a891f) (w 0x120e241858b091d 0x99c66a845d1115 0xe3c559448f879e 0xde46d2823b0f16)))) (q (q (q (w 0xc3c41f88270766 0x6dc0f6878c8477 0xc2c42e83331b4a 0x7b618782c30476) (w 0x73c0f683171069 0x11844fe858b0bc2 0x174c66a83f3082e 0x216a0f6c2671b36)) (q (w 0x23b441e891b155a 0xfcc23089fd03da 0x33542f081cf082e 0x7b61338d9b0ba6) (w 0xb1a11dc2b31b11 0x36ac54282c78982 0x21640d2813b0616 0x244c48883b30476))) (q (q (w 0x7b41a8814d122a 0x17840e7819b0002 0x33546cd82c30c6a 0x123c2f0824504ce) (w 0x6961fa83cf0906 0x23d20f6c13b0499 0x27f40a68861155a 0x174c70588451232)) (q (w 0x162c6cd848f067e 0x6941e7848304ce 0x249c0c1891a834b 0xe3e2f08408862f) (w 0x21621fac58f08c1 0x24d44888379091a 0x244c48b88db071e 0xfcc4b4845d08be)))))) (q (q (q (q (q (w 0x162c30c85e1039e 0x1094240440984ce 0xccc2898379083a 0x216a240c30f111e) (w 0x20f448d80f715d2 0x3de240891f11ba 0x2212240c1391509 0xfcc0a6838f01ee)) (q (w 0x99c2c585e1039e 0x6941e784091116 0x266c282837481ef 0x335444182af06ee) (w 0x69407b82670b16 0x19cc44940f7879e 0xa4a1bac0f7034b 0x121c1bc42938d02))) (q (q (w 0x382c3ea88f51242 0x17842c589e10bde 0x99c676838f016e 0x99c2f0829307e6) (w 0x105c1f982ec8813 0x17bc44a448384ce 0x120c2c789e1091f 0x13c41e783750812)) (q (w 0x33403f437581ee 0x366c44182af1336 0x220a066c26719aa 0x102613385e11706) (w 0x2e41bc44838cf6 0x382c47a892108d6 0xe3c2c58d9b067e 0x120c1f9826719da)))) (q (q (q (w 0x2e61e780f706ea 0x2a22235c26705d9 0x51c11d8861090e 0xcfc42282670812) (w 0x2e4235858f13c2 0x3dc27883750906 0x2e620b83f3079e 0x3de25a84bd0711)) (q (w 0x369211dc0b910fd 0xdd6289823f084a 0x1c9c3e38daf0469 0xe266d287910f1a) (w 0xd9e2e183671339 0x287415c85a10711 0x337a1c4c5ef185e 0x36943ce878b1316))) (q (q (w 0x149a212c513061e 0x1eec3b383fb0426 0x1d7c0f142139316 0x8ec28983330426) (w 0x6471241e3861e 0x2f420d841d098a 0x287a235c6c10f16 0x277c2d94483866a)) (q (w 0x1c4c38d89390d8a 0x14ca284c93309db 0x19d448c45158b9a 0xde1d680368a37) (w 0xcd41ca801714fd 0xe564e88c68866b 0x149e18789791255 0xafc4e680f91359))))) (q (q (q (q (w 0x24ec1ac452d8576 0x122423f89ac8a7f 0x151e28e83fa8a83 0x148a2b8c1df0e6d) (w 0x109411f85738c6e 0x1e2c3dd8513061e 0x18c04a459d9b4a 0x130c4c58a311ef2)) (q (w 0x347c3908725098e 0xa6408c82c1129a 0x80c1ca8b1e812b 0x169601e8a10872b) (w 0x32522d9c2891265 0x2b3454287870226 0x52a2dac08b07f2 0x19d444145c58bea))) (q (q (w 0xa0a311c8950c43 0x105c0a5428384e2 0x11644cf414b8be2 0xb6c2e78ace8c4f) (w 0x152a314c5ef1b4e 0xa0c415454b865a 0x152c467462b879e 0x22022a5cda5083a)) (q (w 0xc3c27646378c52 0x80c31cc93319a6 0x8ec04583cf0c6e 0x18ee22c8c468c6f) (w 0x107420d803707f1 0x1c6c49c86c513be 0x231401bc9330e26 0x19440cd82990c6e)))) (q (q (q (w 0x18ec11d808b0c52 0x18e231bc3cf09ba 0x220a31cc2030116 0x18ae311862b0c6e) (w 0x2cac0f187bb0ae5 0x20fc18783790a26 0x534331883d106a 0x162c6d3825b0bba)) (q (w 0x18ea0f1c3cf0506 0x1c9441a8a311882 0x20c410187b1012a 0x8ec419882903c6) (w 0x18ac31183cf0506 0x196e09a80ba8c6f 0x39ac2ce86c110ee 0x4d4126465f8116))) (q (q (w 0x22c32f8875062e 0x81c751424d84b6 0x24e41bd82190632 0x11fc26389cd1566) (w 0x36ac36086bf0912 0xc5e09a80bb150a 0x93443688ed11de 0x93611d808b0532)) (q (w 0x235432fc59d11bd 0x198c126866d91ba 0x369c12d85dd029a 0xf3c31186510476) (w 0x152a343c6370c56 0x4d405d86bf1272 0x152e045863910d2 0x3864346c4b50c75))))))) (q (q (q (q (q (q (w 0x310234bc869118a 0x21b4389863b1272 0x22c34b81191266 0x237a08cc2990a96) (w 0x1a5e46e859d0cc6 0x60401483110191 0x108436f87f711be 0x253416686910e0a)) (q (w 0x145c276824114be 0x18e414882a10d2e 0x16d4244808b0336 0x189c46a41818476) (w 0x21ac2da84790302 0x18dc34381191186 0x162c11d86230c56 0x19d444a4119879e))) (q (q (w 0x7a467e8c3c8623 0x177420e82ef065a 0xf8c5f08a310e7a 0x20d448a87250d3a) (w 0x20a404a87b10582 0x80c1ca882702a6 0x20cc0f182991062 0x13c411d800107e6)) (q (w 0x4ac1e782830b16 0x1e1a04ac6230232 0x205458f802f1492 0x78e0458639109e) (w 0x2b3c02e82b905dd 0x1b442e780c10206 0x1e1c5f087430d8e 0x231458f848d08b2)))) (q (q (q (w 0x22c2f7884f102a 0x1c54499405d8532 0x78c02e810399fe 0x1234542405d8532) (w 0x54c0ae805d10a2 0x22c095858b0c52 0x534331824c80bb 0x19446d3825b0bba)) (q (w 0x310428341e3879e 0x2a1435f84791272 0x231422c83e30176 0x152c081c1030116) (w 0x162c11d829903c6 0x198c33641e3879e 0x369c12d85dd029a 0x131c0478102849b))) (q (q (w 0x604244847f059a 0x230c542893f1b56 0x1740f1886b049a 0x4ac31180950116) (w 0x13c41e7823b0232 0x23e10187b080bb 0x43202ec05d1125 0x22c284409581d6)) (q (w 0x1e1c1728c9481d7 0xc3c31c83fb03e6 0xb0449f41038116 0x12141bc410d826a) (w 0x46633a8919124e 0x84a0c0c6811225 0x144c59587bb0ae6 0x171408c818106f2))))) (q (q (q (q (w 0x8ec20b8351061e 0x4661e78da70b16 0x408c86811229 0xf3c12d858b0c32) (w 0x46434089108233 0x197a08cc3cf1bfe 0x237467688d50b8a 0x8ec20b81191066)) (q (w 0xf3c6ff825b00ba 0xd442c58c268233 0xf3c2fa825b082e 0x1a0428d4181816e) (w 0x7ac18b887283c7 0x22c2fa825b03c6 0xf3c11d86810532 0x1ecc1b181b683c7))) (q (q (w 0x163c4c481e31226 0xf3c12d818111d6 0x37fc34089110d02 0x12f44354181879e) (w 0x19cc47281eb159a 0x236c24285f504b6 0x8ec08c808b0302 0x244a08cc05d079e)) (q (w 0x60611d88eb0b3a 0x6020f1c58b0551 0x9c467641818d02 0x934340883a849b) (w 0x146a0c0c3cf0302 0xf3c0c086810cc6 0x184c2f7851a8303 0x20ec2c385dd04e2)))) (q (q (q (w 0x161c67a42a99222 0xc5e2ee8be0859b 0x6041e786810551 0x232c33a80368303) (w 0xa640c0808b0d02 0x46402e823b0336 0x19cc33188e4806f 0x8ec2ce88df0233)) (q (w 0x33b446a805d11b6 0x20cc000819b0c36 0x2f720c0c037079e 0x23742ee86130bde) (w 0x430d818111c2 0xdc46d83cf0336 0x13e4566418180ba 0x12140c0808b06aa))) (q (q (w 0x17411d803711b6 0x13ec29f892a806f 0xa4c494800b09e6 0x17448b83330cf6) (w 0x23cc187827111c6 0xdc1e78843049a 0x60633189288017 0x245c00589250cf6)) (q (w 0xf3c01b88e300ba 0xa4e33d89288017 0x161c2ee86130bde 0x210c138800b123e) (w 0x238c02e8917079e 0x12f470c400b806e 0x21e40f582928553 0x22c02e89170552)))))) (q (q (q (q (q (w 0x96c11d88e30016 0x7ae1e780370bea 0xc541d684b70a59 0x29f46d5893f0d82) (w 0x7ac4688cff03e6 0x2c0a3823b0116 0x17401b891711c6 0xa2c15f8e7c83d7)) (q (w 0x2a141d684b7052a 0x29f46d580eb127e 0x7ac48f8dff11a2 0x238c005808b028e) (w 0x8ec02e8037122e 0x245466a400b879e 0x233c33188d2806f 0x7ae2c88df280bb))) (q (q (w 0x6ca149c6631129 0xe562c582a983f6 0xf3c00584b784da 0x131e2c581b28017) (w 0x20f2279c12b060d 0x20f227cc9110506 0x23b227dc911193a 0x2312284c911029a)) (q (w 0xc02296c8cb029a 0x1cda29fc2b90256 0x152e11b81df0396 0x15ce0a984dd0c75) (w 0x86c7a9801507f5 0xfe22cec9cd1316 0x262c63483fb0422 0x543a54211939a)))) (q (q (q (w 0x86c1fd83f9083a 0x27344c58a3118d2 0x80c11a87210e4a 0x1716640841a802b) (w 0x8764ec85c90439 0x130416182110589 0x872108c203098a 0x29fa10ec3fb13a2)) (q (w 0x335a0c9c1930676 0xb0c00a42c58406 0x178c12240158982 0x18a66b58c688c4f) (w 0xbba315c4c91c31 0x193c15e870703de 0x1b144e6874101f2 0x4ec14b808b0d82))) (q (q (w 0x1141bd870b0176 0x131409d82970116 0xeb40e140458982 0x1e4434f893281f3) (w 0x36ac20d85c505ca 0x33fa0e1c2030116 0x4ec63481ef8e2a 0xa5449942bd8406)) (q (w 0xaec15f89cd0e0e 0x24fc54286c108f6 0xa560a38c570972 0x1cba15fc2b9147d) (w 0x4f454244b98396 0x84400a4637890e 0x8463448720802b 0x193e46582831061))))) (q (q (q (q (w 0x73c30c845d1225 0x19b6415865f84e2 0x1c945188da50b16 0x381432785db058a) (w 0x8ec25d800b0116 0xec44144687879e 0x33520f3c1e7104e 0x24540f3868984e2)) (q (w 0x2c10780010d0e 0x8ec048808b079e 0x79e26484bb096a 0x1a1e4678c031225) (w 0x80c0f382c30b89 0x2c1e78e050c9e 0x233a0f3c23b0116 0x79a327c58b1ab6))) (q (q (w 0x5411d41e78cf6 0x1a460f3800b0c6a 0x171232fc58b0cbd 0xf3410182c30d22) (w 0xf3c2ed823b04e2 0x356c44043cd8016 0xf3c348c5db0b16 0x8ec00a86978016)) (q (w 0x79e00581e70c6a 0x1a421e6c3cd1055 0x8ec0f383cd0386 0x209a0f3c3cf0016) (w 0x20a40a984790c52 0x12d4264863b0a0e 0x35d419543cd87c6 0x1f8c1b481af048a)))) (q (q (q (w 0x3574462462987c6 0x193c6ad85f11196 0x914466464f8b16 0x5744278815008a) (w 0x21a425a863b0762 0x1162ed84590c56 0xdcc68281af0b81 0x1e2c4c583fb0612)) (q (w 0x18a419680450832 0x23142c583e308b2 0x193c29b88cb0a5a 0x38142ed841707e6) (w 0x5600a81c2808b 0x79a315c271039d 0x96c4d841e78cf6 0x262c3dd83928c9f))) (q (q (w 0x3694212878b0c3a 0xe4a212c513061e 0x262c3dd82130c3a 0xe4e138829a8427) (w 0x2112351c58f1109 0x244a1c9c9190726 0x20ac1388d29039e 0xe4e2ed8e0b0726)) (q (w 0x2872352c2831089 0x10646d884b50b42 0xc3c109878b0f8a 0xccc2f785db0a26) (w 0x9c42c788348833 0x1a9e48a86150c22 0x18ae422862b124d 0x1aa6138858b0721)))))))) (q (q (q (q (q (q (q (w 0x2252355c2711055 0x16440f146ad83ce 0x84c61f875f0f8a 0x78e2ed8513061e) (w 0x20aa358c9bd0431 0xf3c00586ad0d52 0x14cc18481f28d53 0x9042c3894d05ca)) (q (w 0x23d408186391242 0x22c2ed83b108b2 0xaf443081c3096a 0xa52081c10d10f6) (w 0x246214ac1c30116 0x1072081c2950206 0xfec1fc8c4b01f2 0x1c84392898b1462))) (q (q (w 0x17bc59382b9129a 0xaf425a82950206 0x1a5c354808b0386 0x2c31a823b03ce) (w 0xc3c109400b879e 0x31c442d40f98a26 0x3e412281c391ba 0x176c5288a290f16)) (q (w 0x8ec301819b0c36 0x123c16641e78666 0x223420c88948427 0x186c11d81e70426) (w 0x73c44786030336 0x176c301819b0c36 0x105c1f9835105da 0x13c4301819b0c36)))) (q (q (q (w 0x84e676888483cf 0x20cc41a858f0551 0x66c30d81e70426 0x186c01b41e78c06) (w 0x13e2122c6030336 0x222a172c5db084a 0x8ec1728587193a 0xb9414188da85cb)) (q (w 0x9160f382451056 0x73c12282831225 0x176c301819b0c36 0x2a1a0f3c82b03ce) (w 0x6dc18085870b1e 0x2f4499801f0512 0xae4363869f1316 0x171409587910f16))) (q (q (w 0x80c0458dab0836 0x21842c78390848b 0xfd41c842e590a6 0x13c42ed889513f2) (w 0x105c1f982450976 0x193a122c691016e 0x2b32176cd5b07ea 0xec625d8dab09fa)) (q (w 0x1e44325869f0b65 0x22c566841b08f2 0x253427a821087eb 0x12d433482b9127e) (w 0x176c31685ef07ea 0xec447242118116 0x91413688c30422 0x105c1f984f105da))))) (q (q (q (q (w 0x91604580b70bb6 0x222c176c4591109 0x13d635186190833 0x29f4144853f1299) (w 0x78c19986390482 0x13f611d808b09ea 0x11e41448a070599 0x78c56f863911ba)) (q (w 0x13f446d814d11aa 0x79c122808b0bb6 0x176c0e7888f0476 0xb36702852c83c7) (w 0x10944408dff1119 0x9140f182cd0bb6 0x223a0f1c1e70476 0xa1a0f3c5db039e))) (q (q (w 0x78c0f342458bb6 0x78c136888283c7 0x79e22f899483c7 0x1daa143c89d105a) (w 0x86c38982cd8f86 0x13f6101817b0de6 0x6820bcc1790d5d 0x1bcc0d4876b144e)) (q (w 0x634101817b1c7a 0x14fe2e98d768343 0x12ec143818d148d 0x2b5c45142878406) (w 0x1d222d9c287113a 0xfe41fd8003071a 0xce4260898b0b3a 0x8dc53f8a470e42)))) (q (q (q (w 0x63410184fd0326 0x7a450988488007 0x8dc39186f70356 0x26340df80db003e) (w 0x24c04081930342 0x63400180750122 0xa1c48a86190b66 0x80c10781e30c06)) (q (w 0x229429f8c1e8007 0x195c71440db9096 0x3e43e380db01c6 0x1e443c5878d0e4e) (w 0xccc2ed8a511452 0x6862ed842481b7 0x2fda0dfc6b115bd 0x20b44518c9d0342))) (q (q (w 0x14fe22e882a850f 0x36c143818d14fd 0x80c0f180030666 0x228c2f8829a8007) (w 0x223a06dc8a7105a 0x16ce14d82878be2 0x195e0bd830f13a9 0x1a464898c251221)) (q (w 0x16cc41e8c25107d 0x80c2ed86570d22 0xac46b040db81b6 0x174c2f8885d0b67) (w 0x244a348c5db0536 0x2442ed8691158a 0x1a44562883e8d23 0x86a06dc5db01b6)))))) (q (q (q (q (q (w 0x1e4434f82190972 0x106c24382cb059e 0x12ec1018acd0b8a 0x20fc2f886148d23) (w 0x5e46b1469788c2 0x374393869f0602 0xb2c16887910316 0x171420d8a470572)) (q (w 0x1a4404880810d2e 0x36c27884bb1832 0x18d420b83f306a2 0xc10181e30bb6) (w 0x5e64e983f881b7 0x17c44898ad711dd 0x176c30189150c2a 0x214c681885c8d23))) (q (q (w 0x20fc2bd8a728d2f 0x3d6434b46a3906a 0x121c15c82d101ba 0x12ec1018acd0b8a) (w 0x121e22f888481bb 0x58418082b90b89 0x37404886970562 0x36c34884bb0d46)) (q (w 0xe10185db0006 0xc06dc26f1055 0x3762308ca08007 0x1a461dc83b50a19) (w 0x220a34bcd8f1079 0x15d441f40038006 0x17d42ed82570c26 0x1aa60bd8e088d47)))) (q (q (q (w 0x184c53985f5119d 0x1ab42ba888e8d5b 0x2332357c5db04de 0x20aa358c8cf0ade) (w 0x2c3a357c0030d5e 0x15fc48d46b38796 0x17d446246b58aea 0x2b4c30c861308be)) (q (w 0x35ba35bc5db04de 0x1adc2fa86b9890e 0x24ac07c878a8d6f 0x233235dc5db0d6e) (w 0x174c2fa8f3515fe 0x15fc44646cb8bb6 0x1b2e36586130d9b 0x9bc2ed84bb0d76))) (q (q (w 0x24435780031056 0x213c79a8d608d77 0x176c2e985f51196 0x1b5414d888a8dab) (w 0x20ac13780910d76 0x161446646bb8006 0x294436546d5918a 0x12ec35b83330a4e)) (q (w 0xc415826f0bb6 0x2312293c6bb0d5e 0x21042fa88cb15ae 0x1ade1378603122a) (w 0x232c3548ae71939 0x2442365c6b71132 0x228c30986a90afe 0x1adc3658c030bea))))) (q (q (q (q (w 0x9bc35786bb0a4e 0xc0f185db1056 0x3e42bf88dc8a4f 0x12ec2ed892b0f16) (w 0x1abc2ba88de8d5f 0x184c30a845f11aa 0x97460185f511b6 0xc29388331186)) (q (w 0x1bec16640038bb6 0x5ec29287c10f72 0x1862166c2030a26 0xac450989710b72) (w 0x17bc47a886108be 0x9bc2ed86350d72 0x1abe60f89208a4f 0x149c2ba8927084a))) (q (q (w 0x9bc2ed86130122 0x11e44eb87a68d6f 0xc3c4c7896b0b22 0x1b2e15888488d77) (w 0x1ad236bc663114d 0x1b2c2ed86d70d76 0x1aee13785db0c26 0xfc22dcc5b91425)) (q (w 0x25ac31683f1893a 0x216a24ec5db1092 0x68424e82b1183e 0x105c1f986b70d76) (w 0x78c048852704de 0x11bc60d41a1891e 0x263c69c896b0962 0xb3224ec62d0bb6)))) (q (q (q (w 0x5ec6ca85278b22 0x117c30c85851242 0x382c45688f511a6 0x1ae42e985ef0bea) (w 0x1aba35bc26f0bb6 0x22b42ba89270d52 0x9bc2ed86130d6e 0xc3c0bd821c8d53)) (q (w 0x263c2dc849c843b 0x9bc14d85db0c26 0x16e660f888c893b 0x1274144826f043a) (w 0x1adc354887d07e6 0x20ac24781e30342 0xefc59340038006 0x220a0d0c62d0cce))) (q (q (w 0x22f44ca40038006 0x123e157821d9166 0x20d4354c5db157d 0x98c1578d8904c6) (w 0x362410e46af905e 0x161430c421d8c06 0x9bc10e46b788be 0x1abc137848f0d72)) (q (w 0x22ea10ec0030c06 0x3422116c575045a 0x1e343dd87610f8e 0x296c51485130f16) (w 0xd4444b88b71172 0x8b4114848f8666 0x9bc14d85db0c26 0x2302116c26f183e))))))) (q (q (q (q (q (q (w 0x88e137822d0446 0x8b624785751175 0x123e15788c1183e 0x176c309829b0446) (w 0x296c6ce422384de 0x256a357c3511172 0x22ec23c86af0a2e 0x1fc324864b112e)) (q (w 0x174c13785db0c6a 0x22e203fc2230be2 0x256c29746af81ce 0x1aee2bf85170d73) (w 0x22ec457818d0d5e 0x17d403f82af112e 0x18d441582230be2 0x8b4460407f8bb6))) (q (q (w 0x184c60f85db044a 0x184c14d848f0bb6 0x22ea111c26f0bb6 0x22e452d88971b3a) (w 0x11e463283511b12 0x174c13785db0c96 0x732116c2230be2 0x22ec457818d0d76)) (q (w 0x17d411682af112e 0x1d441582230be2 0x176c31a821d00fe 0x127203fc00303c6) (w 0x21fa0e6c3f30bde 0x20ac0e6821d855e 0xe441800300fe 0x296203fc08b0761)))) (q (q (q (w 0x4dc6d541cd828a 0x8b62bd8d8a8447 0x3374001807f10fd 0x147445243b18af6) (w 0x2f452f83fb033a 0x172c363869f1316 0x18743c8878b1462 0x80c1fa841b148e)) (q (w 0xec406e448f8116 0x2dc2ed841707e6 0x34da06ec4f10006 0xf9c2e143b1828a) (w 0x233224ec61108c2 0x1fc001451d9b1e 0x18545f286128b97 0x2f9430a46af84ae))) (q (q (w 0x11a35dc26319ba 0x204c2a181ff07ce 0x172445981cd0b12 0x3454523869b0d7e) (w 0x1e343e38897031a 0x1aec45d88af0836 0x13c405b841707e6 0x2e0a023c4bb0bb6)) (q (w 0x11a2a1c2570bb6 0x13c406e85cb0d5e 0x78c2ed841707e6 0x232a023c003016e) (w 0x176c22c822d091e 0x195c2e489d881bb 0x2974462817b0b97 0x22c24786cb919a))))) (q (q (q (q (w 0x3762ed80dd1b1e 0x277c235831507f5 0x11ae52f871b139a 0x8b4465891102f6) (w 0x14dc045835108b2 0x27340bd8a5e845b 0x253436bc7210482 0x195c23546d98116)) (q (w 0x11ae101808b02f6 0x5d435f870704fd 0x13b40198a5f017a 0xb3c23588ed0482) (w 0x22c10186d90596 0x363c04586cb0982 0x14dc06e84c1045a 0x65c0bf8e8281bb))) (q (q (w 0x8dc52f82cb059e 0x1e1c393869f129a 0x22c18783fb066a 0x299445241978406) (w 0x116444e8197045b 0x184406e88a31132 0x37629b85db0aea 0x297c363819d0179)) (q (w 0x106c2768a470f22 0x106a0cbc08b0406 0x9fc35f42d385a6 0x5d40ce8707017a) (w 0xb2c167823714be 0x80c36c824109da 0x15ec6ae427f8116 0x5ec18785ca8597)))) (q (q (q (w 0x37412b8ac2866b 0x9fc0cb40dd8bb6 0x232c48984fd04ff 0x13f423545cb8116) (w 0x11645e846578116 0x3742e585db0d97 0x231427e88ee8b97 0x368446244fd866a)) (q (w 0x172c27e827f119e 0x37643e80dd0116 0x13f62ed8257157d 0x22122e5c4c905a5) (w 0x22c27e85b9066a 0x37643e80dd04ae 0x15ec1658cdd116d 0xfcc35d88b68b73))) (q (q (w 0x1b2c2ed80b7082e 0x2102365c0dd0bb6 0x1b6e45b846104c6 0x2b1436ec26310fd) (w 0x29d457546df8bb6 0x1b8628b88b30066 0x1b84371c2631705 0x63407346e18bb6)) (q (w 0x39e45d88af1166 0x1d407382630069 0x293c4ad8e86806b 0x176c01a86e30c6a) (w 0x22ec6d088b2806b 0x1b6c36f80350dc6 0x176c20b83f30d96 0xd643e80dd016e)))))) (q (q (q (q (q (w 0x2b12073c543116d 0x322a1c5db04ae 0x90a365c60300ea 0x2eac43386db85aa) (w 0x185422c893d0b96 0x21f436585db04ae 0x11c06e803501ce 0x233201ac00303c6)) (q (w 0x98c1b7404794ca 0x123c260865681bb 0x26f41fc40e784fe 0x1efc34f89df043e) (w 0x36542c885250f82 0x233c466817b0a26 0x36aa073c08b01ce 0x22021b7c4c9025a))) (q (q (w 0x176c073851704fe 0xd42fa85f10ba6 0x78c43e81e30006 0x172e06e887e81cf) (w 0x171626482d10b89 0xd607385cb0069 0x1b144ef8b3119fd 0x24840bd8a5f0e36)) (q (w 0x22c2ed848f0422 0x1a7c3de87a481cf 0x25aa2e5c7870f06 0x28ec1fc84791e6a) (w 0x5ec6ca85910b96 0x195e46988cd0c5a 0x195a111c4bd0445 0x105c1f980e70d5e)))) (q (q (q (w 0x13c401a80b70bb6 0x195e0f180030116 0x297c0c281750e6d 0x13b411b823501d6) (w 0x22c10182230482 0x1abe28b88810447 0x1854309858508c1 0xfcc32b86af04ae)) (q (w 0xd405b85db082e 0x78c43e800309e2 0x184c2bd84608caf 0x105c1f986dd0c2a) (w 0x1abe27880b70bb6 0x176c1f986bb10fd 0xc2788417016e 0x145c11146578cae))) (q (q (w 0x374460422381ce 0x22b446982230d77 0x78c32b85ef0bea 0x249a32bc0350006) (w 0x1c4c165869d1b2e 0x5ec19a8a5f11ea 0x12d459389191242 0x80c04585db091e)) (q (w 0x44c1968a7c891f 0x6144938737158e 0x8dc5938175031a 0x13b412084b514be) (w 0x123c28b80eb032e 0xd410186d90572 0x78c001808b0cae 0x23d422c8614832f))))) (q (q (q (q (w 0x2484469833504ae 0x95c440448f9232 0x116419a88c48d97 0x185457c88cb119a) (w 0x22c2ed848f0d96 0x1b546d086b0891f 0x2254365861315f2 0x22c0cb848f0a2e)) (q (w 0x195c01a80030bb6 0x123e2ed85b2832f 0x22ec34e833b1d8d 0xeb426183150632) (w 0x36ac0f985b90d7e 0x4b437080bb14fa 0x219c247884d149e 0x176c45b88b91bbe))) (q (q (w 0x176c44a86e30c5a 0x176c371887e83e7 0x8da0cbc1970677 0x1aec261c2030dae) (w 0x6342478861010a 0x17d4705891911a6 0xc0cb85d30bde 0x78c43e8657006a)) (q (w 0x1eec2c887a48007 0x1e443c5864d0d3e 0xd6566841b08f2 0x2372001c0031105) (w 0x1a7c10f41979b1e 0x106c144879103c7 0x1e9201ac17b006a 0x35722d9c21f13d2)))) (q (q (q (w 0x22c26145b98b0a 0x195e1878c3e8987 0x155c2ed80db0c25 0x21fa06dc07f0006) (w 0xc06d855719ba 0x95c111888081b7 0x9b413780db1056 0xc2ab85db0c26)) (q (w 0x226410888ac8447 0x36c41582570446 0x176c309826d04de 0x22ea108c0030aae) (w 0xc2ab8cdd0d5e 0x256c0ff849c8447 0x73440982230aba 0x3dc20d87910d8e))) (q (q (w 0x84444b88c10c5a 0x9b413780db1056 0x105c1f98cdd0c26 0xc2ab85db0c6a) (w 0xfea06dc88309e2 0x1a7c4c58a5f0a3e 0x22c20d87910f16 0x186c2b4869681ef)) (q (w 0x11aa0e6c603122a 0x2312108c0f70982 0x844111c8cb08b2 0xd5c20e446b8ad2) (w 0x1df43638939017a 0xc3c1fd849d8f0e 0x228c22c889d0d5f 0x22ea235c08b08d6))))))))) (q (q (q (q (q (q (q (q (w 0x9fc28e46b18dbe 0x1ac4235822d08d6 0x9b466e8611039a 0x36c309825704de) (w 0x8b600185570bb6 0x11ae48a85630c35 0x156c45184591139 0x116445946b18aba)) (q (w 0x158c111827f116e 0x187429d8c9e84ff 0x36940df82370f16 0x80c44e824109da) (w 0x225c44c84590116 0x11ac358827f1146 0x33743088603045a 0x36c309825704da))) (q (q (w 0x8b600185570bb6 0x297c13fc7150179 0x22c261817b0346 0x18442b4822303e6) (w 0x176c06d861304ae 0x145c11680030aae 0x13b40cf8a5e8347 0x22040cfc08b0986)) (q (w 0x73443e81a304ae 0x184c308826d04de 0xc06d85570bb6 0xc2ab8cdd10fe) (w 0x22c24e8a868347 0x15a444d89e11162 0x65c46a85570a2e 0x236c22c845d1066)))) (q (q (q (w 0xc06d85570c22 0x227206dc1a30bb6 0x20aa0cbc82d08be 0x186c30c81970426) (w 0x156c2ae85570c06 0x65e06d8003050e 0x17c42ab8d8b1235 0x736532883c8347)) (q (w 0x7ce2ab85db04de 0x23b20e6c5db0399 0x158c0e6845f1b16 0x2292109c5570c32) (w 0xd9a111c5571b16 0x118441e859703f6 0x1864278841707e6 0x33452888b8845b))) (q (q (w 0x23b449081c30666 0x155c30c845f0bde 0x84c111822d1b16 0xc2ab81a303e6) (w 0x13ea066c19701b6 0x155c0cb80cd1b16 0x37445d40cd8006 0x65e2f88e0b00fe)) (q (w 0x9b445d8211114d 0x1abc47741c384c6 0x2140e1861908b2 0x65c489848f10ba) (w 0xc2ab8e0b119e 0x36c2fa85f10ba6 0x57c4324197819a 0x1324451863b0387))))) (q (q (q (q (w 0x227407b807f096a 0x9b44568899112e 0x7ce2fa85ef04c6 0x22b406e807f112d) (w 0x155c0d9407f8bde 0x15740f9807f03f6 0x36c06681970ab6 0x156c27a407f8006)) (q (w 0x8462ab86190d62 0x84208ac115116d 0x156c2ae81f300fe 0x33406d8003032e) (w 0x65e2ed804680ff 0x1ae445c41f38bea 0x176c31a81f3033e 0x76a0f9c2630aae))) (q (q (w 0x197429e853b193e 0xfd4120894d046e 0x226444b808b0406 0x98c13681f3115a) (w 0x17d42f785d30bb6 0x67c02341db8346 0x3832023c5570bb6 0x230477e84bb027a)) (q (w 0x17bc2e988b9022a 0x17d42b1804701ba 0x29f2023c1db0346 0xae429e83010256) (w 0x8644a682370512 0x22c101824109da 0x76c0d185f5032e 0x36c066807f0aae)))) (q (q (q (w 0x3d8c44b40dd8006 0x22e208ac5d3114a 0x155c08a8d8b0812 0x1fc02380dd0006) (w 0x220c06d8003019a 0x11e2d485c08007 0x299203fc003079d 0x15b429740cd8bc6)) (q (w 0x178c06ec59701b7 0x65e0018890822b 0x22320cfc2030b89 0x155c43e8567019a) (w 0x76e0cb807f0347 0x76c0f9c26b0551 0x1fe415807f0aae 0x6da0edcdb91241))) (q (q (w 0x9ac0dbc885007a 0x20ac13581b28423 0x846108882a8427 0x167410c80f500e5) (w 0x262c101809107f2 0x1bdc3e3876a80e7 0x3d6101817b0e46 0x1e92111c21110f9)) (q (w 0x262c3dd83f9167e 0x178c48e422d939a 0xd9e0c684c2850f 0xf3e000819b0345) (w 0x7c43f808b05a5 0x7ec0d981b504be 0xf3c000855710fa 0x2dc045814087eb)))))) (q (q (q (q (q (w 0x1c8428c87668283 0x1964329894d1412 0x1b6a204c0010406 0x223c44085ff04a6) (w 0x42ac840908d7 0x2232204c4c910c6 0x504204848f8c4e 0x12ec25a841710fe)) (q (w 0x102612f82248283 0xf3c43e81410bce 0x152c4a6449d87ea 0x13b412080eb14be) (w 0x31dc33440eb8406 0x25342da82b908f2 0x3ae12080eb0c5a 0x2204075855900cd))) (q (q (w 0x21fc31685950116 0xfd425a8001112a 0xc03f8197093a 0x179c204887c80cf) (w 0x19e0cb83cf00ce 0x11aa075c715043d 0x123c000855901ee 0x21240a0836f10c6)) (q (w 0x293c1e7887d10fe 0x39207bc2af0562 0x1a7449c86c513be 0x39649987130e36) (w 0x21fc0728de11101 0x293c07b889510fa 0x19c14482b1055e 0x65c03f8003079e)))) (q (q (q (w 0x19e2b483348007 0x1fe2b2855f08c5 0x220a072c3430461 0x147c10f40038006) (w 0x166c2e140f79566 0x65e33d80028283 0x18bc6c285a90705 0x65c44542318b36)) (q (w 0xd0e44885f10596 0x36141b7c5a71129 0xd0e1a18891079f 0x3cfc1fc82971b25) (w 0xd0c44243f588f2 0x15d42bb88f08687 0x176c44843438686 0x1b0405d43438686))) (q (q (w 0x22c0a3855d045a 0xc4228921124e 0x192c2fa83f0845b 0x17621f8c5db0c5a) (w 0xfc469c84b108e2 0x974116862d0c96 0x105c1f985f50c26 0x19221f8c4f10bb6)) (q (w 0x117c30885d30a4e 0x249c11688d30aba 0x8b62ed88f51242 0x2314235c55d0599) (w 0x164422f88ed11de 0xe445f08d7d04e6 0x176c17183f1045a 0x1624442422d8006))))) (q (q (q (q (w 0x23d422c891887e3 0x123e22c891288e3 0x5ec3d283f50aba 0x1a7c3de865b1e4e) (w 0xfe43c387830d8e 0x35f4325859108f2 0x245404584710c5a 0x176c11785f50c22)) (q (w 0x25a413943f58006 0x22541c88be1093b 0xb8c1f8822d07ea 0x21fc2ed83430006) (w 0x1ef475181d2845b 0x1e1c3c182070d3e 0xc5418c83f902f2 0x22c0bd851313b2))) (q (q (w 0x65c20c41d38aba 0xfc42fa85db0c22 0x3d471443f5845a 0x20fc258c2c30833) (w 0x157446744c39062 0xfe40bc85cb0406 0x117c139417982f6 0x23bc25888c489eb)) (q (w 0x176c14044fb91da 0x213c3bc88ca8503 0xa042ae82cd0a33 0x5e404580910986) (w 0x1924325859108f2 0x127430841798bb6 0x261471442cd8c26 0x80c1618c69093b)))) (q (q (q (w 0x5e448d88cd1e26 0x65c16685d30c96 0xb8c1fa84fb0b12 0x8b42ed83430006) (w 0x14c6ca417990fe 0x14c10f422d8c8a 0x144c29287c10d3e 0xa242c8888f0aba)) (q (w 0x8b4323405382f6 0x51c5e4821e845b 0x8b431688450116 0xc144817b00a6) (w 0x176c309825d111a 0x3a029c3f10bea 0x123c477400f8aba 0xfd63de800e845b))) (q (q (w 0x87c6ca87190b22 0x8b4446848f82f6 0x11c448a862d0116 0x18b4247451f8bb6) (w 0x23b447788f50116 0x184412e8589106a 0xd0c029851f12ea 0x17d40bc82890bb6)) (q (w 0x3c40e3803480a7 0x74c751879b056a 0x323c49c87bd040e 0x187438987190632) (w 0x144c247821f13b2 0xb8c31a817b0aba 0xd604580030512 0xd447684591221))))))) (q (q (q (q (q (q (w 0x71e2ed8915045a 0x23b447780351069 0x184430a858904ba 0x17d40298197038e) (w 0xd60bc85db0686 0x249c1c884f517c1 0x234a029c5db11de 0x2dc07382730722)) (q (w 0x2112073c00305c6 0x8da0e3c2730722 0x80c0e9c18d01ea 0x176c5f088d3045b) (w 0x2f8227ac4870633 0x13d4476892108be 0xb8c02980e7038e 0x39e1f885db0006))) (q (q (w 0x17bc49084710631 0xc1718053059a 0x14e07383f10bb6 0x357c42e84791471) (w 0x1c6c0ac877913be 0x1b6410b88770986 0x244c10182c3033e 0x39e0bd8003119e)) (q (w 0x24426184b10a31 0xc073848f0116 0x216c4e6807281cf 0x38a43bc87210e4a) (w 0x80c161883d0326 0x246c466891106ce 0x65c16685d301ce 0xd402984fb0b12)))) (q (q (q (w 0x176c1a1800305c6 0x224443f81790512 0xd643e88911b1e 0xf22029c0671119) (w 0xccc3df875f13be 0x249c3fc8e5301f2 0x216a033c3511242 0x1e12039c85d1c72)) (q (w 0x19a073c56902f6 0x22342b480e71986 0x3e602985db0b22 0x263c490856900cd) (w 0x14c2ed83cf01f2 0xa942e4821682f3 0x1a543c3847b0d3e 0x1d7c70780251b46))) (q (q (w 0x15a40bd830f0f56 0xa2444680810126 0x3e46be408180a6 0x5e42ab857500ce) (w 0x65c2ed80530102 0x20fa029c03510fe 0x300c44540678d0e 0xc403b40819056)) (q (w 0x36741ad83591d72 0x22c04040778666 0x2064468569066a 0x192c2c8847901cd) (w 0x24e2ed862d1afa 0xb8c1398a730985 0xa0423c837881cf 0x286c30885d30c96))))) (q (q (q (q (w 0x22542ed80e708ba 0xcd404580910126 0x3e644580030ad2 0x1ce23c84a900e5) (w 0x53c0b1819f109d 0x1cc32685b70a22 0x3e42ba84c308ba 0x20404988951116)) (q (w 0x15a419a80910116 0x18d434240938006 0x1d7c0128d131012 0xc3c04982890f56) (w 0xd42b4833500a6 0x80c21288ce81f3 0x1e9c3e0869f042e 0x1cc2e986470b22))) (q (q (w 0x39c22e8a1b0c22 0x244045817b0bb6 0xc2b48335061e 0x1dc16288ce81cf) (w 0x3e444580e70aea 0x94689877b0f36 0xa243d587210ebe 0xcd418780910126)) (q (w 0x20400186350ad2 0x21fc446803500a6 0x96448887d1b1e 0xd62fa825d0c29) (w 0xb2a029c28903c5 0x50c53d40778be2 0x51c6d54081805a 0x39e0ba82168127)))) (q (q (q (w 0x221a07cc5db1a71 0x137c21b414f8136 0x5e62f98e0682eb 0x1192054c0a91101) (w 0x15dc07241938b02 0x67e2ee8ca481cb 0x3b020e3c55d145d 0x5b40e041e382ba)) (q (w 0x85e13183768383 0x38da152c5dd0b71 0x10f467342c58ac2 0xb362b48e528597) (w 0x1a9a118c5750461 0x20c09843198c06 0xf601e8148866b 0x13a0a4c17b0ed5))) (q (q (w 0x2fe4193404f825e 0x102c1cf86190a56 0x1284323844f0baa 0x4be2ed836b0ba6) (w 0x39821a1c55b1b61 0x16343144367861e 0xde62f88cf286ef 0x2f21e4c5db00ed)) (q (w 0x1aa447a43cf8066 0x821f8c5f504a2 0x8bc0068065018e 0x83c6c0824305b6) (w 0x3072006c5f504a2 0x30cc515877d033a 0x24843fc80659cce 0x307c2b1833306a2)))))) (q (q (q (q (q (w 0x3449388ad07e2 0x9420b82510bea 0x1a7454740c78526 0x315c25a86bf164e) (w 0x222c049c0030126 0xb6e2f7888f031a 0x22142ed845902a9 0x21f4415888105b6)) (q (w 0xb6e14980c7112a 0xb6c13484871b01 0x223a16dc025112a 0x1dfc73343f19b42) (w 0x10de610888c884b 0x634212882b04d2 0x225444083f1111e 0xa4c06382db10fa))) (q (q (w 0x94435440c7804a 0xb6e01288850bea 0x222a1f8c58514c9 0xd4c712445f8792) (w 0xc5435f84c10d3a 0xc2c05d8dab075a 0xc56161813b191a 0xd4e001867b08bd)) (q (w 0x82c20d84691d61 0x22451883f902fa 0x1c84392898b0f76 0x144c2ae82390766) (w 0xb0c4898911031a 0xc5442e40898cf6 0x4ac346417d9236 0x1b1451880bb0836)))) (q (q (q (w 0x5f40c682390e4a 0x162430885d313fa 0x116400182c30bb6 0x22600186350112) (w 0x2220bec67b1115 0x22042ed835307e2 0x19ec41d4089910a 0xc5633d89128417)) (q (w 0x20ac1a9c2691535 0x31c16d80890b12 0xd4a044c885004a 0x22443e42db8b12) (w 0x9441bc888e8113 0x297451543539292 0xd4c44043b386a2 0x3dcc1fd43538066))) (q (q (w 0x1a7449c8b35083a 0x1b0435f84c11316 0xd4c16183cf05a6 0x1092169c0030066) (w 0x24421a9cc33033a 0xc3c03243f18cf6 0x155c18a833307e2 0xde46c7800314e2)) (q (w 0x15a41a980c880cb 0x233452e88cf0976 0x363c1bc80651196 0xb4c10780d306a2) (w 0xd4c1998a2a80cb 0xde441e8067061e 0x300c53885571b1e 0x13c4169820f01a6))))) (q (q (q (q (w 0xd4c1d9406780ca 0xccc2ab8d8f15ce 0x11742f88619119e 0x19403388310536) (w 0x196169820f01a6 0xc540c6842507e1 0x82c1348d8f06f2 0x19e03282d30006)) (q (w 0x14a42e4819d1429 0x1a541bd838b0cae 0xc3c51583590056 0x1d843c387270ad2) (w 0xae73387830f7a 0x15d42f88a331055 0x20f40c684248193 0x24ac44740d3907e))) (q (q (w 0x208409f807286a7 0x19546bd850b0686 0xbbc0958353096a 0xccc41040738006) (w 0x13042628d7b0056 0x1cc0fb841b096a 0x24e43e18b3500c6 0x1e1c3be87430e4e)) (q (w 0xa2400182c31cce 0x362430c8557111a 0x34c134829b08ba 0xb4c03280670192) (w 0x31c044887d1b1e 0x96c440402b804a 0x196015824500c7 0x29f2033c1031181)))) (q (q (q (w 0xc445814715ea 0x20ac015857d0be2 0x8ea039c02b04e2 0x22ec2f780930a7a) (w 0x51c53e82951182 0x20ac044c88b0006 0x194015827100e6 0x24e2ab800a80e7)) (q (w 0x2f82033c0670005 0x24c2ed806705da 0x17bc18c40c78006 0x1cc27880c7108a) (w 0x19401585db04e2 0x1941c8889480cb 0x196001802b0126 0x20c445781970089))) (q (q (w 0x116001827104b6 0x1ce0cb8e051195 0x176c2788d5b0a59 0x24c0228073018f) (w 0x116032802b0006 0x21fc00ac67b0029 0x347a064c0030c6a 0x9c441a883b079a)) (q (w 0x65c00182030586 0x3240cb891519aa 0x34e0158065008a 0x20bc13888bd19a9) (w 0x19402280c901a6 0x99c12240458056 0x24c13380c700e6 0x19601580450006)))))))) (q (q (q (q (q (q (w 0x18dc542828505c9 0x53448c89e10ba6 0x51c19f826711ea 0x99c47a814d1232) (w 0xc0498045067e 0xb6c42240738056 0x24c19f88f500e6 0x1ce01580450006)) (q (w 0x36ac54283ad058d 0x31e09d830b191a 0x19ec133814d1115 0x31c42940c98006) (w 0xe3c28485d313fa 0x19ec06488eb13c2 0x24c0cd83f30c6a 0x31e00182c304ce))) (q (q (w 0x1cc0638197006d 0xac022826700ca 0x96c0498e00806f 0x11600185db1102) (w 0x1184044857d1435 0x176c20b83f309e2 0xd5c0054065816e 0x7543be8939083a)) (q (w 0xa02039c30f1cce 0x52c2768289037e 0x176c1018639057a 0x21fc001807306a2) (w 0xd4403280670c5a 0x13c41c94045808a 0x2c308855b08c2 0x105c1f988450bde)))) (q (q (q (w 0x1961a880030bb6 0x18ac033c55b0015 0x176c03282710722 0xac01b80450006) (w 0x19601580030126 0x1aac1c88d8f1241 0x1940158037008a 0x11601580030126)) (q (w 0x1960a1802f0181 0x176c2ad80630d59 0x1472031c0030016 0x18e2ed80631ab6) (w 0x540398d8f1171 0xc049863500c6 0x156c33d865e802b 0xc00a820b0bb6))) (q (q (w 0x13e2031c0030016 0x18c0018d8f0cf6 0xac01b8045002a 0x176c2ad866c80c7) (w 0x13c400a80030126 0x31e1388d588113 0x31c00580890d2d 0x24c022801500c6)) (q (w 0x56001802b006e 0x2c2ad8e0b1b35 0x244a022c9210006 0x1142ad819706f2) (w 0x99c1f98351071e 0x2c0018093067e 0xe3c02283f10006 0xcfc13383f306a2))))) (q (q (q (q (w 0x20fa031c0030126 0x2c001855b00e6 0x7b442d40738006 0x27f4039883d1236) (w 0x278406381cf0ba6 0x54133838f00c6 0xac01b83510126 0x562ed83f30006)) (q (w 0x522015c3f50e31 0x224201bc7c30dee 0x4ec05d4015802a 0x1ce35086be80c7) (w 0x2260fa85c914fd 0x2122064c5ef03f1 0x2e7c069c82b010a 0x40e012801500ea))) (q (q (w 0x40c134807503a1 0x964488025002a 0x37a2081c5db1b31 0x34a09fc4c91a3a) (w 0x5403a8b9f0206 0x560cc80148207 0x23d20a4c025049a 0x52e00180930722)) (q (w 0x9c40a58d8f0089 0x1140498390808b 0x9400a82710006 0x19ec47540458292) (w 0xc03380248127 0x19c6c783f080cf 0x73c04983150006 0x9400a82710bb6)))) (q (q (q (w 0xa0c02281490006 0x22440818025002a 0x963d7889c802b 0x1ebc01285651149) (w 0x42ab852e804b 0x1162f18597002a 0x19e1b083990649 0x4446856710f9)) (q (w 0x222a022c045002a 0x46c44a40938d06 0x15644474103808a 0x223400a80010237) (w 0x46e08d888c8293 0x19e4081c1030291 0x11431380150006 0x22542d38b068007))) (q (q (w 0x3945498550808b 0x3962bb8891110e 0x5ec4e687bb0b65 0x81c5e4821a8293) (w 0x65e4e68de28297 0x31ba0dfc25714e5 0x12b444341d1895a 0x159c0cb41d59092)) (q (w 0x7d61d68dec83db 0x192a0fcc0a1081d 0x9b40e742078462 0xa3c14f87048417) (w 0x9161cc83268463 0x2862140c6db0041 0x396a142c5f10af6 0xc8c1c1428f82f6)))))) (q (q (q (q (q (w 0xd741868482852b 0x62c04b429b86be 0xac410381d0812f 0x2fa103c5db095a) (w 0x61451642bd8d7e 0xf7c1c142c7859e 0x14441db873b059f 0x11442508d5f05a7)) (q (w 0x1eac03a894685b7 0x87a172c5e50292 0x1a4a176c7ab1556 0x33ba03ec07d011a) (w 0x1f4118408d864e 0x8c61018e6480fb 0x772185c3ed1b65 0x1eec007430d93de))) (q (q (w 0xfb420543158b22 0x2ea18cc5e50932 0x1ce101818d00e6 0x253411b829f0ae1) (w 0x1afc4e6869d189e 0x20c10180bb0d82 0xcfe4a58c54853f 0x20c70c4353897a)) (q (w 0x2ec38a8c4e86af 0x68c313811a86c3 0x218c42483350717 0xa7a1c7cc231056) (w 0x63469f429f827a 0x80c1c9c5610723 0x194414f88488767 0xe3c41581111846)))) (q (q (q (w 0x221472e87e6871f 0x6cc08d858d0c0a 0x223c13581fb0c4e 0xf340d18af6879b) (w 0x88a1f8c863097a 0xc2444685af182a 0x301c4a8866b06a2 0x1264271873b0632)) (q (w 0xb6463e8383111e 0x2f7c1c780b707e2 0x2cc5ac438f9106 0xe3c00384171102) (w 0x2204185838287e3 0x17941f882d918fa 0xc2e441838f17be 0x15542bb83b90691))) (q (q (w 0x169c580838f808a 0x1a0c18585f707e3 0x105c328862d1122 0xfd613585a48617) (w 0x80c09e808318a1 0xcbc23e829a884b 0x1acc1ae84ff0626 0xa6e2b480310796)) (q (w 0x36aa189c2d11a3d 0x2f3c448432f8106 0x38ec392430b8616 0x4f403943cb929a) (w 0xd4c41540738106 0xf3222fc86306a7 0xf3622f8863097a 0x21221eac3d50705))))) (q (q (q (w 0xf34424445f9846 0x68c19a43cd9846 0xf3422f88631056 0x218c25e8d1488bf) (w 0x115457e86050fce 0xfc21e6c3cd08be 0xfc62fb862d0ca2 0xb921e6c417079a)) (q (w 0x301c4b5888d0512 0x181424c83ed0fd2 0x179443e81a30706 0x117e16c8c7d17be) (w 0x22042d7829f0425 0x138c4a88db30cd6 0x21241c1849907da 0x2f7c63e845f03f6))) (w 0x308c32882e30bca 0x22441e682d90222 0x109cbcf0616 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,4612235516961259692061),(3,140200685805622),(5,761165517469425729),(6,77078356174447874162466936),(7,13134568225872583925796),(8,1144052852273913953),(9,9408965512754080956615),(10,139096274690133),(13,15033426041),(16,9076761955752708653208),(18,1026930677478531177),(21,11400574282943886073892),(26,1121530462130856089),(27,1052373858783932617113202999337),(28,68009493660596985775947921),(30,68917073752776661793972373),(34,15571148926),(35,1044962121103302832),(36,62871706577752443885592712),(39,708130115032182807599989891089),(40,279256165937225748),(41,1950162546057314324),(42,631425893670441575936614187166),(43,68727597744228),(46,1121496371229933622),(47,1013431976714297489),(49,1261043631738003476),(50,10330505479785952739345),(51,116562259927237),(52,58337681387904169407537289),(56,1071980419862626473),(57,31133418771154120216911897),(59,1121530463137833161),(61,1842018978516606982),(62,2250741493063529701382),(63,69277353582665),(64,257511174986999933356833144849),(68,3837386685926659776550),(70,626466576952128180762808254664),(71,1396151622304178207),(73,15033376833),(74,66499000473372251483439244),(75,1703858595828610171101811505774596),(84,87421443301430),(92,6678482520200327110708),(97,10847144917140509089798),(99,1121523865664954521),(100,9408979025201693671628),(102,16980443365),(104,1013431976714690720),(105,85772108210197),(107,65289410679062857111486612),(109,134156258173157),(110,139104597369061),(111,1878056576125411401),(112,8302003217603390636168),(113,108202919607636518030991401),(114,1108012515416014932),(115,11363464594523139973161),(117,1265544484197007380),(121,139101174407192),(122,11474338740137988890665),(123,1032535083926388641486963384340),(124,1148557009912176828),(125,1013431976446140561),(126,1860055372157902903),(127,140203236311209),(129,1139536058506731605),(134,3136239256746529644569),(138,16980435173),(139,1108013067185864904),(140,9187518985782784958528),(141,126459139006569),(145,57429843203460139597349006),(151,1139547610023633080),(152,4464580457243334615060),(159,572004985123160095),(160,1139538263033880752),(164,1032518465439133596883513319444),(165,1955517018993661739027),(166,1121520015763767465),(167,86321931657300),(170,1148554810553467081),(173,8412530502476195242009),(186,1148538315932745878),(188,1139547610023649464),(190,15033425985),(192,1135044010798203004),(193,1148554809546571945),(195,227064586887241),(196,869283245211238428),(199,187473645461577),(201,15369609417),(202,1121520014555553916),(203,126034501659974902867107860),(204,98966247743509),(207,136904701681880),(208,1148557009710866622),(209,139099496194153),(210,16912474209),(219,1044936279962361928),(220,1044936279962296456),(222,101167217672292),(223,9187577554575287656631),(224,8302034753246343667857),(225,8301904120267162320926),(226,1098979476295385116),(227,13134545706772720951337),(230,9335174025157798559768),(231,1121530463137497257),(232,1139540462392582301),(233,3800484172986658996265),(234,139103052660764),(235,16912425025),(237,9371972902526926135401),(238,886396201694690895436865437737),(241,1148541614802854033),(242,1062973220607885481),(243,136902688047257),(245,127555160875089),(246,126034981293335217824931860),(247,1391659017658695705),(249,127556302217369),(250,30831113605845255811284996),(252,604181238061297200779339464856),(259,9335174024612137148573),(261,1121530463137570985),(262,1013430876934242449),(264,1044941227764023320),(265,626472621138400762763103887413),(266,810733705034899477),(267,9335174025162362724533),(270,139101174472756),(273,1044941221254201368),(275,1013430876330262687),(278,463926290647785513),(280,11363649245956488470569),(285,761165517469425716),(287,3800484193329906098249),(288,11474325221644538421268),(290,125358352957637),(294,136902687924377),(319,169876224376840),(320,9076761960700578291864),(321,136904298537113),(322,1121530463137734857),(323,1139547061609234532),(326,1148554810553204905),(327,732891939054826197901231071257),(329,16711999614),(330,1031444175731146949),(333,3925377622190261017449491686550158930394365969),(338,1121531562515243209),(339,881507003707176039301626970167),(340,127556302340265),(350,226501543010312),(351,869291495843684413),(354,89464975227449398050234376),(355,11437553313092724973609),(357,75264118773201901591314632),(358,107598198429891477224464425),(359,123709689569486),(361,76472860116369144171528352),(365,1139534415078359193),(370,69291141274676464081290942479478464553),(371,138551351042169),(372,9408974512256620175567),(374,567642167764628043597491691458048284762148),(383,8744806135767129096376),(390,883920321616120134887067189289),(392,17046675521),(393,4685896380919646167071),(394,15385651967217080016932),(395,1148554809748267224),(396,1139531116745236676),(397,1099005867796889800),(407,3468379728164182794265),(410,4464580469338096771097),(413,139104932601908),(415,3468379728164115685401),(417,13208364209366677250121),(425,5608247095403871461405),(426,4612122914322634711060),(427,28412966787175725985407001),(432,2213857015963857395732),(435,31133566511758590756855849),(437,1121531562246709432),(439,16040910974),(442,309516445693139239664316129348),(443,5132053812473091184469174161711273),(444,139104932913336),(445,224306412503116),(451,9408965514402811355295),(452,5172640921854877454336033135599671),(453,139103656943721),(455,9076870067984973611134),(456,4464580496827498250281),(457,544992183452057641),(458,136902151176361),(459,128452353245149422426816524),(469,1013431976714281105),(471,13208332683068297371689),(472,10330613552982870097937),(473,544992183452082217),(475,1013430876934627488),(484,1139547610426384585),(485,2287643992258628526105),(487,1261048030589820948),(490,9408884432565880561840),(504,140204712976598),(506,110513871986841),(510,100617461661760),(516,1098984424568430761),(518,990910679573102740),(522,9335115471769868869780),(524,3800484176835083935785),(528,17114652901),(529,1098984424299995164),(530,3578938596517422014489),(535,999917878962077846),(538,1013428127551529110),(539,140204444156004),(561,8456552548),(565,3984960646211910934569),(566,139101174407337),(569,67708074096648892068585630),(570,14161248411),(573,1837521980522930254),(576,3394583731475480477713),(581,107599010100150317097918532),(584,179776191578188),(590,11400551742402673942569),(603,16711688361),(604,37479061866046405432614940),(607,1144031963700273247),(611,136901547131049),(633,869298094524989473),(638,9335174032857669050551),(641,76473782561664169179316385),(650,135805257162948),(653,1144037459043811393),(671,136904298930200),(672,37782363340203724858834988),(673,1139547610426122423),(675,12544240888116389650452),(676,131407277523143),(681,1108013067185873103),(696,38083524784862568407949342),(697,9408960997607634886813),(780,136904768684216),(781,833231906056503320),(784,12885942397),(785,17047224445),(786,1148555358832697527),(787,16980418729),(797,1121520017173192864),(800,93091900287288364071419924),(806,139104060407996),(807,1121530462130856105),(813,1261043631872221204),(817,17114800359),(821,140203706269886),(823,631423777755100336306609701014),(836,136903694557337),(837,216055242866692),(839,163281168121894),(840,1013430876330582176),(844,1531277205324406804),(845,3800452665382795665449),(846,3383607),(847,3547445),(849,76473745438469346254700568),(850,9372067509458068029464),(852,1139547611432820920),(857,99135754568056224505733137),(858,136904834859108),(859,1121522214787023001),(862,99135754586070623149162501),(866,3514649),(867,3547417),(868,3219739),(870,16712015972),(871,73752777004220180550230217),(872,3547421),(873,3514655),(877,1107991623554752671),(881,1139547611298537653),(882,66527433515078),(889,89767428043307229095829545),(891,3481897),(892,139101979713693),(893,3547433),(894,134155922612420),(897,216060075294796),(899,224854020571180),(906,2531609),(907,3121461),(910,2140029502323630850052),(911,180871810457608),(915,3547447),(920,3350845),(925,1139531116745236680),(929,3547457),(944,3481929),(945,3514697),(952,3285329),(964,2924887),(967,8302025743848334500000),(979,107598382910851808959569961),(981,126034354072493372836585513),(984,1396151622304153631),(985,127558852591799),(986,238048428613682),(989,3416421),(990,3481957),(993,3383655),(995,3481959),(996,9335065929974206242976),(1003,1396185707164639263),(1005,4464580473187864035348),(1008,4464580486932766040093),(1009,8302007721203017785480),(1021,8412670170691841892436),(1022,3416445),(1023,1148541614803321039),(1025,117110136283164),(1056,1139547611432943800),(1152,2287643984012358393864),(1162,977347096280104984),(1173,1540287703718486089),(1174,3468379737510031597576),(1175,31133418915280303409061913),(1176,134703866224821),(1177,11363577188362450542617),(1178,1098984424098472089),(1179,9408812373322977894598),(1180,3383639),(1185,9408965508355497394334),(1186,140203706269907),(1190,170428463505461),(1191,1148557009912430812),(1192,1148557009039884501),(1193,9408839395470833500310),(1194,9408812373322977501337),(1195,11363464594523139842073),(1196,1013431976714764489),(1198,1067469668241670228),(1199,1139547610292125880),(1202,13208364209916567396422),(1203,8006751685094735937600),(1205,1148557009576755388),(1206,8302025742199402438809),(1211,1148557007965921461),(1213,1148557009912398040),(1214,1121531562716569813),(1216,1121530463137759433),(1218,2548021),(1220,1121515067961442473),(1221,3416405),(1224,1121515067961417897),(1226,136903694819512),(1227,1148554810553598136),(1228,8117540287063462060180),(1230,1121526065158463684),(1232,1387138925356941332),(1233,136905774579798),(1234,9408812373322172194966),(1235,139103590645948),(1236,139104663568468),(1239,1121530462735098040),(1241,9187586568369598701721),(1242,869299194304995481),(1244,1139548159443738805),(1247,9002979499001624690836),(1248,9003024538847128756372),(1250,1148524020133961878),(1251,102763306808172203745714201),(1253,9335025395928627650708),(1254,3416373),(1255,139101979811997),(1258,3136252766445698842644),(1263,3514709),(1264,1121531562716209321),(1266,1044941228771451016),(1270,257515709381282286892631621640),(1271,2941285),(1272,1139534415481462938),(1273,110513268007048),(1274,9335065933273479381197),(1276,1148554810553467064),(1277,1013428677374115933),(1278,1139548159779184797),(1279,139654017630407),(1280,1071984268623323333),(1281,8302007725051375820960),(1285,84122773667870),(1286,118209849245750),(1291,127558718496969),(1292,9187586568371679437001),(1294,1148557009711120606),(1298,1387141674270367780),(1299,2941239),(1300,1540300898059345990),(1302,1396149973036736550),(1304,3514711),(1307,1139545962031309010),(1309,1531277205324603421),(1312,136904768676053),(1313,170980367065158),(1314,9298230997419579539660),(1315,423386197420032038),(1317,1144030861974052948),(1318,1531279404817883209),(1319,810733700538114069),(1322,99135643779503741924089881),(1323,1144006672718241832),(1327,11363577185613537116185),(1328,1396170314471628838),(1329,99135754459968184181399577),(1330,139104597377253),(1331,267426484283635819374929559620),(1332,11363577184513824161817),(1333,38386530966984125631946777),(1334,9371909852130196578344),(1335,3394583752916427022356),(1336,136904768413877),(1340,2810165),(1341,257506036793989633953746812936),(1342,391851652635893780),(1343,391851654179602470),(1344,15975263202941212065817),(1346,414377897109954580),(1352,9187442420738211446838),(1354,89464237222577360865640456),(1356,9187586561773334438041),(1358,9187586568371679338649),(1359,11437274089915827929119),(1361,1121531562716471449),(1362,3579051193653321211912),(1363,68010194889103605864071327),(1364,134155989721293),(1368,9002984003701568995476),(1372,12618144960200697258015),(1374,1531292598487195673),(1376,869299194036486289),(1378,136905574113464),(1380,1121520016703291573),(1381,9408965512753745420478),(1382,423388948346871828),(1383,9408965512753745215647),(1384,102767107283359978630840340),(1386,8560302678878136598664),(1387,136904298799288),(1388,1013431976446263389),(1389,136904701575352),(1392,2924825),(1394,1139548161053663293),(1398,8302007728900270194847),(1399,118209849516185),(1400,1013428677844263072),(1402,135255501365319),(1403,66527433572439),(1404,1148553157863211191),(1405,140200686059703),(1406,1035937876733272169),(1408,140204511650014),(1409,130857387614406),(1410,1071982620496699568),(1412,9408852906269715513494),(1413,127558852731081),(1414,127008962699462),(1416,869295893890195517),(1419,9408852906269715611798),(1420,13208413748962578186278),(1421,13208332683068834390054),(1422,1139534415213011092),(1423,1531292598487392285),(1425,139104060481732),(1428,13208364209366676987945),(1431,544992731664162824),(1434,170428463505427),(1435,186926976639044),(1436,153942432620564),(1437,869298094524858513),(1438,1148557008100319422),(1440,869299739899117598),(1441,1148557007630377119),(1442,139102516584605),(1443,108202698242201285109932073),(1444,9408812373322977894601),(1445,1139528917520589001),(1446,99135643833552435346219033),(1447,1396146124410396679),(1451,12885942393),(1452,140200014692416),(1454,2361444477154332344336),(1456,3542180230654153293840),(1459,16980418756),(1462,9408979022452847386812),(1464,11437229051170506792998),(1465,1878069770868924493),(1466,139101174407316),(1467,14647975849153043628057),(1468,544994935452770340),(1477,27918278760),(1479,28723585128),(1480,544992731664162836),(1481,1697874653382606856),(1482,73752887684684622807498900),(1483,9335160520959879397580),(1484,968375087236636726),(1485,16912425057),(1486,84930876043463644256976904),(1489,15503909065),(1491,1148545463832150192),(1492,13134568226422474448964),(1493,139101174423733),(1499,140203236507838),(1500,140203236450505),(1501,9003002018100078477460),(1505,881451090740431394915691765796),(1508,169876694179860),(1509,3088713),(1510,574473094970082798742581878982),(1511,17046642785),(1513,12885893217),(1514,138551350992993),(1515,130306960736462),(1516,1148557009711014095),(1517,1144014367420325942),(1519,140204712829133),(1520,1148554810553598168),(1521,5132068673496107844175547592024245),(1523,108202698242201286787850313),(1524,130307430351045),(1526,1396172513025081351),(1527,1765480330611507246),(1528,1148538315999994054),(1530,1121530462063755417),(1532,136903493492920),(1533,8302034751047723458720),(1534,67102983767833649421140112),(1535,126458804224199),(1536,9187451443338951557268),(1538,9335065929974743072916),(1539,140204712960220),(1540,139105000005852),(1541,99135754586077220420763656),(1542,98961750958101),(1543,1044961021591658672),(1544,9408960999808268959897),(1545,1139547609419669688),(1546,4464575992129231691817),(1551,136905708314808),(1552,140204444524728),(1553,1148557007496159389),(1554,1121530463137865912),(1555,616568497062323850772938686616),(1556,1139547611433074872),(1558,1121522215726686392),(1560,31435797993682745497518100),(1563,8449622216635707965641),(1564,27716673606),(1565,1139540463198052540),(1566,1062977070509400240),(1568,22953058391),(1569,12544240884268099248148),(1570,1013430876867518665),(1572,1013431976379097248),(1573,1531276106215890964),(1574,207261633232934),(1575,1387141674270367764),(1576,2213848007115335213076),(1577,8302034753247350628505),(1578,1261037034802487321),(1580,1535760461839351828),(1582,1013431976714756297),(1583,1013431976714305681),(1584,1148536116774953113),(1585,140202833731774),(1586,139105000005820),(1589,4464580484184322654216),(1590,23958855784),(1591,1139540462862344349),(1594,9335178535359059861661),(1597,110513872085161),(1598,140201625632927),(1601,9335065929974743187604),(1602,1139548161054572749),(1603,1139548161054449757),(1604,2924853),(1605,1121518367436087446),(1608,1121502422705283220),(1609,1121530462063829145),(1611,9335174021313602404500),(1612,1121531561441165465),(1613,1121523865061171353),(1614,1121523865665151129),(1617,136905574113496),(1619,8302034753246813757597),(1620,1121531563521908952),(1621,9408852906269245431953),(1622,93091900179186579986096153),(1623,1139547610493419735),(1624,1121530463204942039),(1625,1013430876934611104),(1627,1531270607113986073),(1628,139104127353029),(1629,1261048029985841169),(1630,11363757328498918924308),(1631,206716306792489),(1632,62871263855890825760325768),(1634,9335065928323797557396),(1635,1148541614467653792),(1637,9408852908468268695711),(1640,206716307021865),(1642,136903694680233),(1645,136904701567177),(1648,93091014645392451370721300),(1649,11363464595622852796441),(1650,70126147119328882568274118),(1652,9076798003793396162710),(1653,76469022657601429519638569),(1655,9335065929974743187652),(1656,117110337872025),(1660,140200014766230),(1661,1139544858291314836),(1662,586853704731496090487578239174),(1663,1261054628464951321),(1666,591805464962424588981524570308),(1667,1071984270166835400),(1674,27716730967),(1675,64382716314351885700243604),(1681,136904701386933),(1682,1121531563521540265),(1684,9408961008054606168217),(1685,107598235323386772274618404),(1686,1108003718182658207),(1687,140200484135007),(1688,13135149190774271000612),(1689,127008962699465),(1690,544992735691186196),(1691,10330361346455935025169),(1693,1148557008301646014),(1694,20871848040),(1698,140204712976574),(1699,136903627546777),(1701,1531292599292960788),(1702,1071984270166859976),(1704,1013427027637182621),(1705,1148554809748136137),(1706,1148554810553442505),(1714,9261364524271848161428),(1715,2941237),(1716,1013430876733251744),(1718,136903627808937),(1719,9335174032858675683481),(1721,8302007728897048961169),(1722,1139538264174731440),(1727,99516071190612),(1728,1148557009912266936),(1729,1148554809747972277),(1735,16980582629),(1736,1950115267191676969),(1739,1396172513025081385),(1741,1139547611432681641),(1743,139101979844796),(1746,188023401275465),(1747,136905573720233),(1749,423386195876323348),(1750,1396149423549374502),(1754,1013431976714739913),(1758,38084705520614419095715870),(1759,31133566489232894025154598),(1760,1531292598890307652),(1762,170427993604115),(1765,544991086557978665),(1766,17046675577),(1767,106115221495944),(1768,139654889152609),(1769,117110941851801),(1770,1144037459044016224),(1771,1135030259923492960),(1772,1013431975707672733),(1774,1139534415213011140),(1775,9408965512753745240223),(1778,36573991008492343938850836),(1780,1396185707164516383),(1784,1261043631872221192),(1786,1121532109115932726),(1788,15369674953),(1789,9335174023512827027657),(1790,8412679160296561352741),(1793,1148557009912447198),(1797,136905774579814),(1800,11363649242107862130708),(1801,7822122094977765023765),(1802,8302025743298779947161),(1806,207264116547604),(1808,89464348029142593159110664),(1809,959370087072440473),(1810,30830929165428868883472390),(1811,31133566489232894025154601),(1812,11437445230550093045801),(1813,1396172513494884393),(1814,671102871911268377),(1815,1261024939771830280),(1816,1261054628464893960),(1818,207259619721224),(1822,38387195256937462955900969),(1823,8302025743848535761041),(1827,117110270763161),(1829,25300754502),(1831,9298257997024158195865),(1832,129757943210197),(1835,1148555359033942175),(1839,8301994210404135673992),(1841,65289853441461269392728214),(1842,11363649245956354228265),(1843,1531279404348022804),(1844,1878056575655550996),(1845,15385039467770274029593),(1846,68010194889106355112902815),(1850,4464580486932766040089),(1851,99135754491495030840434713),(1852,143617668984422448746939432964),(1858,30829748429675369062522886),(1860,20737630312),(1861,1071986468787191953),(1863,13208337187768711503919),(1864,64987179224159200287596694),(1865,139104060506341),(1869,1148557008301383839),(1873,15090976939997661380612),(1877,4464580475935032287252),(1883,25301672023),(1886,5030594721826793206153855766880408),(1902,8560302678878136615108),(1903,8523409190730717511876),(1908,1148541615004565708),(1913,12885926009),(1931,11363433067126389547028),(1935,16912474233),(1938,16979361861),(1943,139103590645886),(1946,9334903781686459678748),(1948,140200551833664),(1949,1783494178157273166),(1981,1013431975439237273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1885779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7e1688a431299 0x2242185c4bb0625 0x84e4488bd30426 0x21f2189c22b10fd) (w 0x21fc446846d1b96 0xf36316821d18ca 0x84c1e684bd10c5 0x1a0c4418677112a)) (q (w 0x25ac24c8382879b 0x17945ef8c7d043a 0x19dc109889505b2 0x84e3418883079a) (w 0x224209fc18d027d 0x115c6b742138426 0xe0c1f685d8879b 0x17bc31685e508bf))) (q (q (w 0xd4c424446597be 0x308c1e6887f10c6 0xb721a9c2130bde 0x11a62f28457006a) (w 0x152238c7131cc9 0x2a8c2c4873b08d2 0x17bc278841708ae 0x11a65f4841280ab)) (q (w 0x5ec00787890835 0x21f41c7888d111e 0x25442c882dd1b4e 0x105c15a84ad180e) (w 0x17bc0d086510bca 0x11942d58e03096a 0x360420085d8871f 0xe3c32585ef04e6)))) (q (q (q (w 0x84c02a85e50c5a 0xd5c415440186a6 0x100479c88631092 0x12d42f781a100aa) (w 0x12b423285ab1c06 0x84c1a9838f0c96 0xb7202ac5e50c5a 0x11940d080551b4e)) (q (w 0xd4c10985ef0bca 0x1094416405590fe 0x109441441a19096 0x109441f4353908e) (w 0x65c360435790ba 0xaf668a82bc832f 0x117c1c084eb0191 0x17bc5ef862d0bca))) (q (q (w 0x11c202ac0550426 0x109442d80c99a2a 0x102a1c7c2030342 0x10062f2864717d2) (w 0x227414fc333053d 0x322212c8ad10ca 0xc2c43b40c98406 0x23b2238ce0b08cb)) (q (w 0xa7e4908875053e 0xa7a17fc2ff0c91 0x12fc23884250192 0xa2444080c9882e) (w 0xbfe2e9826f05fe 0x5ec32483150e41 0x109414f82891c52 0x12fc2e984710192))))) (q (q (q (q (w 0xd444040c9882e 0x32418ac4570bca 0xd465182ff0572 0x2fe41e686190bca) (w 0x223a064c45704de 0x225443e888d1c7a 0x106444742ff83d2 0xae443e83cd911a)) (q (w 0x55c44082ff060a 0x328c01a8d8f0192 0x3262f2845704de 0x20f417fc0f51bd1) (w 0xd4c1c7818d108a 0xa2415883570342 0xf2a0d0c417097e 0x212c30d835385a2))) (q (q (w 0x216a1abc8ad10ca 0xd5c23581cd00e6 0x11c417186030c0e 0x11ac14f41cd8be2) (w 0x11c40e68bf9084a 0x192c32484ad0b22 0x105c25f85e50342 0x3cd20d0c5f10ba6)) (q (w 0x2b8462a41cd865e 0x12b42c8884f001e 0x5ec0e6864b0c92 0x23344678899026e) (w 0x17c40d088691062 0xb8c2f285d30bea 0x20b20d0c417097e 0x22b4432884b06a6)))) (q (q (q (w 0x211417f8828839b 0x4fc423429f831a 0x20f2039c07310c2 0x249a039c073053e) (w 0xc2c414429f88ca 0x1c5470842ff908a 0xd4e0418c55065f 0xd4c42980330579)) (q (w 0x2fa15ec203026e 0xcc041813d065e 0x12fc15e886d108e 0x21d215ec203082e) (w 0xbfc15e89210616 0x734039829f050a 0x248409f887480e7 0x164443e888f08d6))) (q (q (w 0x1cc256820718de 0x2ae444e40738bca 0xde43548939114e 0x20b462a82570d7e) (w 0x22b4432884b1132 0x218419f887a827f 0x214c12b8bf8839b 0xa7e497833f109e)) (q (w 0x30435f89391451 0x21b415ec3330066 0x95c041813d0d52 0x73414f8869108e) (w 0x4fc4158417097e 0x20c209fc1a100e6 0xcfc42741cd8d46 0xcfc42e429f90d2)))))) (q (q (q (q (q (w 0xa7c12b837910ee 0x105c25f813f039a 0x162450c413f80e6 0x21a449788c4853f) (w 0x8612b802085ff 0xa7c01082ff119d 0x4fc103887d1056 0x179420b81a100e6)) (q (w 0x36aa010c0c91b1e 0x20b4039c083027a 0x4fe20b8a6d1096 0x20c09e8bc91c21) (w 0x1ca17fc8490343 0xbfc490885b0976 0x1ce101813f1056 0x21f4446846b111d))) (q (q (w 0x12b41038c6f0b22 0x17d4440407380e6 0x81e12b8280827f 0x20c46982bd1189) (w 0x95c36d42bd827a 0xaf62f2829f057a 0x212217fc69f1cc9 0x20ac43e813f057a)) (q (w 0x17d46fa413f80e6 0x8140ec8b5c857b 0x384478b81a90536 0x273437b87610f5a) (w 0x29ec36086c30d8e 0x12ec2b480330182 0x20c0a588d3118a 0x105c103817b027a)))) (q (q (q (w 0x73615e81cd05c6 0x816427854310b9 0x1ad448d81bf1199 0xaf414f8205039a) (w 0x1cc43e85e5027e 0x22042e98206827f 0x4fc25682b10c96 0x842f2841700e6)) (q (w 0x84c43f8d8f0192 0x2b94732402180aa 0x230a039c20308d6 0x19ec44140c997b6) (w 0x15602a8895027f 0x3ac06040218042 0x6fe14b808301d7 0x7362f284ad18e9))) (q (q (w 0x165c4af84031339 0x81e13682a8840b 0x100214bc4570d11 0xa6e2e985d50c12) (w 0x152185c71f06b9 0x861098021096e 0xe2202ac4531311 0x21f434d8563096a)) (q (w 0x17942f7829f110a 0xd4e331888e865f 0x34440432f865e 0x361978603082e) (w 0x2402197c4f70615 0x24b21abc0bf173a 0x3444a432f865e 0x1b8a006c2130042))))) (q (q (q (q (w 0x3433d88830bca 0x3242006c0210426 0x85e1578217080a 0x7c01781b91049) (w 0xccc09e855b065e 0x23d443088451242 0x85c09f858b124e 0xa5c1468cd5040a)) (q (w 0x17940e78b450b16 0x34010826700aa 0x35a45f4400d8426 0x191c3258cef05ee) (w 0x12842f285d30baa 0x1560b782da8043 0x164420983090f4d 0x34c432341b98bae))) (q (q (w 0xb9473285d70b92 0x5ec3dd84a10bca 0x30ec0dc864a839f 0x52403a81cf0512) (w 0x6e63dd84a10bca 0x1fc43f4869f111a 0x35a416941cf8c0a 0x2e2a102c4a105ee)) (q (w 0x175c20542138292 0xa5e006888a842f 0x21f444881a3039d 0x16fa0e7c29710fe) (w 0xb4e1eb80d1077e 0x20ac172c33510c5 0xb4c0af832f9092 0xbe4113832e85a7)))) (q (q (q (w 0xa54448887f05a6 0x18bc29785570a6a 0x128402a8c3b0c8e 0x73c2cb81d11116) (w 0x2c02006c00d0bca 0x27340dc422789a2 0xb4e0b682da8373 0xcc0188845104a)) (q (w 0x1d8c5b3830906b6 0x23d419986050fde 0x2bf460388ad124e 0x175c61b85e501ba) (w 0x205a17cc4a11812 0xcc018883305a6 0x1d8c5b3830906b6 0x235419986050fde))) (q (q (w 0xbe433c889b11be 0x30dc2f280dd15fa 0x22442508c090bae 0x360068297039e) (w 0x2bda06ec18d1635 0x4ac71641cf8992 0x12842268d691906 0xb4c1e7888485a7)) (q (w 0x1d430287f10d8e 0x175c2b380f316ea 0x2234250887d1372 0x3ce4488297001a) (w 0x12842f287ff08bd 0x1f0434e82a685a7 0xb0417787430e7a 0x76c412887b03ee))))))) (q (q (q (q (q (q (w 0x164416988e51242 0x175c184839f0512 0x4ac0b681590baa 0x25b46028cc5082a) (w 0x128404e845105b6 0x21aa0edc87d1056 0x159c16d8159039e 0x19e444d88dd1066)) (q (w 0x3cc14b800d03b6 0xb4c72388d283b7 0x10542ea85d7073e 0x274228896d180a) (w 0x230a04ec82b0942 0x27433c88331c8e 0x3cc14b800d03b6 0x76e2f28228813b))) (q (q (w 0x220c0d18eab1091 0x9dc5a281db00ea 0x117a0edc22f016e 0x18b42f285fb17b2) (w 0x22540ed888117be 0x3414b809d16ae 0x3cba04ec89101e6 0x269c1578b570942)) (q (w 0xa5c250800d013a 0xb6463e400d9122 0x3ce09c8cba813b 0x20c3ed82031101) (w 0x2124144811b0bf6 0x25ac1f8845f10fe 0x18b45ef846d1846 0x15441584a10bca)))) (q (q (q (w 0x1f6c041884883b7 0x57c18182890562 0x80c4a688630572 0x18143f88727039e) (w 0x191c0508468839f 0x174c2ea858d039a 0x179412982810366 0xa9e02a81fb0942)) (q (w 0x11346a883ed03f1 0x15946ba88850706 0xa9c44081cf0aae 0x7ec25085e510fe) (w 0x20ac0ed8895111a 0x10220edc41700aa 0x46c17241f9855e 0x308c1f8809d1092))) (q (q (w 0x11c08d409d882e 0x27444a81cf0aae 0xa9c0ed888107ae 0x105c41581f910fe) (w 0x15400681fb0bca 0x392a023c891052e 0x36d444286050666 0x17dc268888f0236)) (q (w 0x18b45ef845f0706 0x2d5c25085e5112a 0x73e3ff8894813b 0x344090834d0785) (w 0x136433585f71286 0x22543168bd90b56 0x3461eb84a1082e 0x1284068844d039d))))) (q (q (q (q (w 0x11c448809d16ae 0x360068627052e 0x11e228816f0a21 0x2260c683330111) (w 0x27622683db0a0d 0x34609d817b037d 0x1852090c4571935 0x2f8a0e7c5f504ae)) (q (w 0x98c44141db8bca 0x166c2eb808c83f3 0x814153cc3b0c96 0x3692102c4a10bca) (w 0x6e446f82d38f16 0xa5c22785e51946 0x226c45888d5001a 0xa5c227812f040a))) (q (q (w 0x88415342e5801a 0x4bc0fc82e485f3 0x30120fcc00d052e 0x32c172c41517d2) (w 0x1284117827305b6 0xb6e22782e3025e 0x1c6418487bd038d 0xc54415432f8816)) (q (w 0x7e4006829705b6 0xb9625082e485b7 0x14c2814315889e 0x141c28887c10bae) (w 0x166c2db800f011a 0x5ec25085e50b22 0x175c197821e80a7 0x14c61d86470512)))) (q (q (q (w 0x21f40bd831500ea 0x4bc250829b0c22 0x2082029c5e5089e 0x21dc0fb8153041a) (w 0x1bd442e8df1035a 0x5ec0dc80d10d82 0x14c47788a70066 0x17942278ca30942)) (q (w 0xa5c0fc82db10fe 0x179417c4053801a 0x4bc02982e50942 0x22340068297089e) (w 0x179414d86110b16 0xa5c097844f0942 0x174c4be4053801a 0x14c250857f1812))) (q (q (w 0xa6a029c00d052e 0x155c4be85d31812 0xa5c09784a100a6 0x32c1394053801a) (w 0x325c0ed8d690042 0x12842e985d50bea 0x14c14f812f089e 0x8600682970bca)) (q (w 0x325c6b4810b0141 0x25f42e985d50c96 0x84126858f1322 0xa5c22784a10bca) (w 0xa92010c053001a 0x14c0108c370baa 0x221c00682970942 0xbfc3e5400d8006)))))) (q (q (q (q (q (w 0x14e00188868043 0x13f2044c5630111 0x1274039408d8bea 0x6e615c8d2e80e7) (w 0x192a0edc13d0175 0x21fa0fcc5e5042e 0x984711420d844a 0x9361fa8884842f)) (q (w 0x2fba06bc45501ad 0xd0c58d870303c2 0xa5e1998a6283c3 0x2c8a0e1c1c31135) (w 0xa435e42db8612 0xb9625a892a8053 0xbe644685651109 0x1f6708807d1cc9))) (q (q (w 0x19a217fc9391b49 0x110c26a8619047a 0x15a4618423d8c02 0x110c5f0431582f6) (w 0xcd62ef829e865f 0x10b21a1c58912f5 0x2fd21aec3eb0872 0x2e4c30243898bb6)) (q (w 0xf0e2e8842c871f 0x1862089c1130175 0x61473c43cb84ae 0x1006056824887e3) (w 0x10c421984e70695 0x16a421383488813 0x104e2a68551048e 0x123410c87170c85)))) (q (q (q (w 0x122a20ac2a30122 0x10961878a4d0ad2 0x109e0488c59163d 0x256222ac3e30e75) (w 0x115447f4457892a 0x144c2c88a6688cb 0x191c491830f0ab6 0x17342fe832d123a)) (q (w 0x23c4674842f1812 0x242c4f88457023a 0xf1431784650006 0x119624a850b0a0e) (w 0x156c5d48ae100c9 0x24244838085061e 0x215c474881d1072 0x30242db8caf11b2))) (q (q (w 0x176c32385911946 0x23da234c62f092a 0x11a42db8caf0e76 0x12542ed864707c6) (w 0xccc18544698c5e 0xbc4ae88fd0ab6 0x239c65188371036 0x176c1e286350e76)) (q (w 0x191c234801507c6 0x4ac31784650bb6 0x5640af81530a0e 0xc2e24a850b02ba) (w 0x474217832d18d5 0x23dc01787fb13e2 0x239c60488371036 0x341e2862f0e76))))) (q (q (q (q (w 0x142c0ac815d0616 0x141c1f184950a0e 0x15941c74465892a 0x23a44838085005e) (w 0xd2a238c8571072 0xe04674842f0bfa 0x11f4238881c88fb 0x3408e84571812)) (q (w 0x4ac0a981590616 0x1254285815d08ca 0x27c4444411d8c5e 0x27c208ec00d023a) (w 0xc2e08e815381da 0x119624a850b02c6 0x2c044848c6d1751 0x191c2c88c09120e))) (q (q (w 0x19e448744718bce 0x1f8445a847108fb 0x215c4838565061e 0x302423288d911d2) (w 0x142c3178c5302c6 0x119622b8003092a 0x16c42168d4d0695 0x192c32685cd0b6e)) (q (w 0xe041f789f1020a 0x125431785070a16 0x120e001888888e3 0x474285817308e2) (w 0x141c1f4846508ae 0x11944154487892a 0x142c0b4830a8917 0xc3c4f6430b892a)))) (q (q (q (w 0x241c474802f0aca 0x854245830b103a 0xfa424389b902d2 0x142c095862f1812) (w 0xc24a8507078a 0x5ca22bc45708ca 0x141c28583e90616 0xc2e238811d092a)) (q (w 0x11dc2db85d50c21 0x416283850b020a 0x16dc23482f70c31 0x176c323864b07d2) (w 0x191c082862f092a 0xc2c48585db0c96 0x1254283850b0c5e 0x141c1f184570006))) (q (q (w 0x9a445a4105892a 0x16442db846b0c32 0x191c46488a11212 0x176c01a82831946) (w 0x54c604890b120e 0xc22b810502c6 0x1254283850b0c5e 0x58c0764105823a)) (q (w 0x125428589f10616 0x3447b411d823a 0x1254283845502a7 0x141c1f1811d020a) (w 0x10e44444105892a 0x4760828887001a 0x22220b1c00d1111 0x4740018105088a)))))))) (q (q (q (q (q (q (q (w 0xc74d847c8617 0x3af446c4455823a 0xfcc301849508aa 0x1156185811d0006) (w 0x21fc22bc30f1ce9 0x178c2f3888d05f2 0x20ac4428b9708cb 0x115422083ef0c02)) (q (w 0x474082837f0702 0xb41c7411d8616 0x57c0b480ec8617 0xeac025445593e2) (w 0x47407682b1021e 0x26e41bf8891014a 0x110c4f8862f092a 0x133c0828439088a))) (q (q (w 0x544d440a588aa 0x134431240159216 0x296052816281db 0x320a029c0531111) (w 0x4761f584390142 0x5a46cf83b70705 0x377408e84a10562 0x115644488870872)) (q (w 0xcc54a81d90359 0x95c4d741ad82f6 0x11a6095838e83b3 0x340528bab08a9) (w 0x11c61878ba888ab 0x155c00f8e350c09 0x22c0fd81b30362 0x18d41fe887f1122)))) (q (q (q (w 0x94c0bc845505c6 0x115400188891056 0x11de241845487fb 0x11dc44885db03b1) (w 0x2eac5278d3483b3 0x115423c84a91056 0x11f61fe81d9004a 0x20b441e8213105d)) (q (w 0x227422b88a48427 0x2b4222bc025112e 0x22345c5898b0292 0x9422a821308ae) (w 0xff423e8bab03b2 0x9622a8bab0332 0x14bc2ab82db1ce9 0x76441585970bc6))) (q (q (w 0x2eac43f8455004a 0x6661858810804b 0xff45d5821510fa 0x5c409581d908aa) (w 0x134c5fd421382d2 0xb471742db8882 0x1f2416d83828617 0x9422080a50426)) (q (w 0xff40d1402588ee 0x9441540a583b2 0x2bbc4444025814a 0x960128255001a) (w 0xd2a052c5f91439 0x24442441a3876a 0x176c64941d9989e 0x12941ef8e148427))))) (q (q (q (q (w 0x4162678104876b 0x111408283b50705 0xf0e2e683c2876b 0x11140b78af10769) (w 0x135c0af8c48876b 0x10d40af80b087fb 0xed4012838305b6 0x13a21ac441020a)) (q (w 0x1b4c53489330396 0x1f5c3908725139a 0xb445ba887f0406 0x221c43188111092) (w 0x28c4158881112a 0x57c0b88169096a 0x2d2c3e483db0a0e 0x9421a8385094a))) (q (q (w 0xb6a027c441076a 0xa8c67143db9672 0x11560b8806c886b 0x2702073c2a101cd) (w 0x225222bc5ed013e 0x11de15c82c31a76 0x34ec23ec6791129 0x14ca243c88305ba)) (q (w 0xbfc35f448b8ade 0x110c66a448f817e 0x12662c589e4892b 0x14ca258cb0b1111) (w 0xe0a25ec57f0bba 0x2bc428584bf892e 0x5e402944c19bb2 0xab40514053825e)))) (q (q (q (w 0x220c0278892825f 0x19dc33c86711116 0x7240d344c38ca2 0x1fc437d8177001e) (w 0x8e2007c7e90f76 0x5de393818d1d1e 0x32bc271c6751125 0x13b6225858909d7)) (q (w 0x1744333895505b9 0x17cc2c48be10b9e 0x13de12e84f58896 0x13d227cc5e11c9d) (w 0x225227ac4f715de 0x220c2d084f509da 0x2ca46fd888c89db 0x223c71487230f8e))) (q (q (w 0x21fc4408cdb0586 0x21f4225826904ba 0x1aa42f985db1366 0x220c44a86211126) (w 0xd0a27ac4ed0be6 0x16145f043438896 0x8459444f78bba 0xa6444784f7111a)) (q (w 0x21fc4408cdb0406 0x9c4134825d10fa 0x79c1a188930896 0x8644184ed09ea) (w 0x39944438c891a55 0x3264289855d02f6 0x30841a9887d111a 0x161c446434399aa)))))) (q (q (q (q (q (w 0x80c14c834289db 0x13e4440889310fe 0x17cc4418aef1b02 0xd0e01088850896) (w 0x380c27ac549085d 0x112c4bd84e90156 0xb0403986cc89ef 0x176c4bd84f710c6)) (q (w 0x8422588830c5a 0x9a443f827110fa 0xd4c1a1825d1102 0x273473286cc80e7) (w 0xa641018a9f0e42 0x175c27a866489ef 0x218c505895509d2 0x112c2f9841709ee))) (q (q (w 0x9a443f827110fa 0x2f8227ac25d1102 0x13de22589550ba2 0x273473283171119) (w 0x13dc4318a9f0e42 0x1cc449829909ea 0x22041018353031a 0x9a412e887d10fe)) (q (w 0x112c441834304e2 0x97450640218042 0x8431140739102 0xb0c24e8a24862f) (w 0x220405680728687 0x17cc134884080e7 0x15fc1e6449d8896 0x9c443e8caf1946)))) (q (q (q (w 0x176c24e887f0712 0x1cc16183171126 0x220c2258021112a 0x38a451380dc8043) (w 0x21f4141817c80e7 0xb82039c2c300e6 0x97412182470152 0x221206ec8810bea)) (q (w 0x1f1c0ee417d83ce 0xd0c39181f10516 0x21f40bd8e291c7a 0xb0c039817d04e2) (w 0x13e40018d7e80e7 0x22242f082690452 0x1cc06e41f18042 0x844448883112a))) (q (q (w 0x24aa039c1f110fe 0x1e2c3e281e117ce 0xd9c3d5848908fe 0x156c187800b10fa) (w 0x79c64c8885110e 0x21fc00688930532 0x3762f786510a26 0x164c5128d6703b9)) (q (w 0x106444982bb0532 0x11ac0bd85170206 0x36fc442410390fe 0x40c44385df053e) (w 0x21f44408203031a 0x17bc06e827104ba 0x222444180730ca2 0x1ce0f8887f0042))))) (q (q (q (q (w 0x223c44885f101c9 0x39600184e281bb 0x15342d4834901ba 0x17c42ba88950aa2) (w 0x220c039888f06a6 0x8644880211112 0x1ce2ee857f1539 0xe7c0398aa30649)) (q (w 0x17742bf85330a5e 0x1cc2f7831080e7 0x15fc29785971126 0x220c010888d0bba) (w 0x1ce41580219122 0x2bba06ec24f15dd 0x17942ec410384b2 0x129c25f41dd87d6))) (q (q (w 0x7c600681d683c3 0x966441824f9112 0x2920eec62d03b9 0x75c049826989aa) (w 0x220c12c8b57112a 0x9c623e888284b3 0x143c285839b0705 0x11140b681050517)) (q (w 0x9642d3827082db 0x18c422f4259911e 0x218c50589a484e3 0x34ec445429f9112) (w 0xc5e2bb84b08577 0xd0e03981f11105 0x224c1c4c5f903b9 0xf3633c867f112a)))) (q (q (q (w 0x155c2af8a171109 0x22241e6888688bf 0x5b45fe449d9106 0x9a44aa83bb08ea) (w 0x5642178679112a 0x111424380ab09ae 0x220c15b80931106 0x5b415981d682db)) (q (w 0xd0c44188890456 0x9a643f80731056 0x49c2a282b914c1 0x218c14f84e9065a) (w 0x1a64445429f9112 0xa7c08882dd1a76 0x1fa43f3898b0f86 0x220433f88931112))) (q (q (w 0x18144418259093a 0x17e431685d908ea 0x212433f88931112 0x19e444a8d3d1106) (w 0x83406780c50196 0x222412c818d02da 0x26403a88811106 0xf41a540c590fe)) (q (w 0x189c26a8b0917b2 0xf62fc86831116 0x2ac21482dd1679 0x111404940ab9112) (w 0x1764055803c8197 0x32c29b85f90c5a 0x11f444182591112 0x21f4132820d056e))))))) (q (q (q (q (q (q (w 0x21fc04c8883018a 0x21f413281b6807b 0x2662ab855f0ac2 0xf4055c5e703ad) (w 0x96443f80991106 0xf40558268807b 0x1cc43f83431106 0x20ac43f80dd1056)) (q (w 0xb8201ec3431112 0xd0421784e509ce 0x12942e88c848133 0x18b4341888b162e) (w 0x220c33f847d1126 0x2ae44480ad0892 0x33a426f84e105c1 0x112404c80ab0706))) (q (q (w 0x222405686010802 0x137c27283828133 0x175c1dd89428157 0x32c21789530696) (w 0x220c29b82e10156 0x2d9c78f40c584b2 0xc940628cf9112a 0x180420080ad07e6)) (q (w 0x1fa43dd82cd111a 0x26444285610c0a 0x40c43e849d04b2 0x301c23e40ad9112) (w 0x3bcc4498b67073a 0x1eec166888d015a 0x26444286050fd2 0x964081887d0ac2)))) (q (q (q (w 0x26624e88831112 0x1a0c44a82bb1125 0x142a056c6790cfe 0x222c2228159094a) (w 0x13a433f86831126 0x220c44482df05ba 0x1cc1a1803d0132 0x64c442403d9056)) (q (w 0x26629b855f0236 0x220c444803d0159 0x19ba01ec0730686 0x2b62fc83bd0782) (w 0x33a40ba84490695 0x31605585f90706 0xe0a056c0ad0251 0x17e4222810517b2))) (q (q (w 0x1a0c44a88931116 0x222401e86790cfe 0x20ac44180730686 0x139c0568bce807b) (w 0xae401e882b02ae 0x1cc0628bce80e7 0xaaa039c82b0a6e 0xfe4242847b0e62)) (q (w 0x86c13d81cb1476 0x1fc434f8203189e 0x2b630287e91316 0x21245cd89cf0079) (w 0x1cc04c80ad0122 0x218c444882b1416 0x29a039c03d05c6 0xd2c01c81c10212))))) (q (q (q (q (w 0x49c21783bd00b2 0xe622284d70252 0x48a048c1ff05f9 0x364048810700d2) (w 0x55c13780d5014e 0x83c1f9882b007a 0x49c273805880d3 0x41c18040598246)) (q (w 0x354053806900b2 0x1cc448826f0896 0x14dc15c80391116 0xf44318157041e) (w 0xfcc4158a0b1112 0x1662af8c6a8073 0x2532034c4d70035 0x7ec01e40398072))) (q (q (w 0x1814263889080e7 0x9ac03981b30aae 0x324a039c82b007a 0x24601e882b0bba) (w 0x2242053c5610c09 0x3d444680a70122 0x1a743f3807310fa 0xd2a01cc8890072)) (q (w 0x36421984e706ca 0x9bc2f98a991916 0x1ce21f83eb02ae 0x24629b845f0235) (w 0xe041de80ef0249 0x10ba056c42b0696 0x398c20480ad00d2 0x364443e826b1d22)))) (q (q (q (w 0xfac0ab86050fe2 0x2446308895087e 0xf429b80731122 0x282c01c88871056) (w 0xe6431882b1112 0x222a034ccbd1091 0x53c03440738cfa 0x34449406980ea)) (q (w 0xf2062c673015b 0x2212065c58b0552 0x1624446887d1c4e 0x33e101857f0b16) (w 0x21f468b82ff1109 0x1a7c11b8069031a 0x224c3f887e70e4e 0x33c448800d0c0a))) (q (q (w 0x55c01c83f30406 0x155c01e882b10c6 0x22441c8887c81ab 0x155c06a826f04d6) (w 0x35601e882b0406 0x224443e80910721 0xf4415826f04d6 0x634154887c81b3)) (q (w 0x18143f88727046e 0x37606c803d0122 0x35406e81211121 0x35601e882b0406) (w 0xccc44686b71109 0x20ac11b8a7f01ea 0x225206ec18d0406 0x12143398367086e)))))) (q (q (q (q (q (w 0x21f2077c0031126 0x32c01c80dd81ba 0x41e2b082228207 0xf400085570abe) (w 0x224413781028213 0xe406a88870212 0x37201cc03d1056 0x32c415803d04de)) (q (w 0x356415803d04de 0x112c01e826f19a9 0x37606a88891056 0x40e4158c930079) (w 0x106416682c90619 0x2234235859302fa 0x37443e81030bba 0x17cc22588411126))) (q (q (w 0x9bc01c80d51112 0x48206ac82b007a 0x177c0818889019e 0x354443882b007a) (w 0xccc06b8884819f 0x634034887d1872 0x3406c82371126 0x8bc4158889016a)) (q (w 0x1c9c3f381110406 0x24430287f10d3e 0x93443e4069910e 0x20ac06acd91016b) (w 0xd2c1ae40d7807a 0x10fc0b784d515e2 0x14dc01e80730bf2 0x17e40ee88931056)))) (q (q (q (w 0x18143f880d706a2 0x24644380690122 0x19c444983b50035 0x24444a882b007a) (w 0x33c448803900d2 0xfd41c9887c8037 0x2244101803d1056 0x5840ec4039819e)) (q (w 0x7ec4da83050512 0x8dc0c6887d04d6 0x80c01e882b0572 0x1fc434f87270036) (w 0xe4442855f0c0a 0x80c11a80cf1122 0x157c30287f10e4e 0x33c4488039110a))) (q (q (w 0xf42ab81068037 0x127c1e983828073 0x1a6285850f0926 0xe0c048c49f0f1d) (w 0x1a603484d909a2 0x2214067c26f03cd 0x21f4289842481af 0x221c2ee80cb111a)) (q (w 0x11740ca836b006a 0x107c3c587bb1316 0x2bbc44483330bea 0xd6415803d04aa) (w 0x221c11f84851125 0x307c64c888d001a 0x2bbc44480351116 0x20ac01e82550bea))))) (q (q (q (q (w 0x2a443184c901ae 0x1c44a85f5048e 0xf412a8aef1112 0x373201ac82b1102) (w 0x3444980a9800e 0xf412a8aef1112 0x3c7a065c82b1102 0x32c44840d9801a)) (q (w 0x36444840cb806a 0x22545778889006a 0x6c440800704aa 0x12ca00dc03d1056) (w 0x68c5f883c3126a 0x1354287850b0736 0x984678844502de 0xd44039882b007a))) (q (q (w 0x331a06ec89310fe 0x22145cd888b02de 0x224c338889501ba 0x221c08488890a6e) (w 0x20ac01e826119e2 0x832081c01b10fe 0x41e43f82af0bce 0x40c088c0cf1121)) (q (w 0x6c43f8261020e 0x1b32090c82b007a 0x21f4090888506ce 0x351c2ab88890476) (w 0x221c211848d193a 0x22442f0889319e2 0x21fc13081070206 0x486415803d0036)))) (q (q (q (w 0x222411d80ef10f9 0x22546c18d470aae 0x22446788887034a 0xf413081070206) (w 0x222c00d887f1056 0x40c44880d70242 0x6c43f8261020e 0x20aa00dc03d1056)) (q (w 0x33e442803d019e 0x33c077c6771121 0xf40838b9a819f 0x181406a87f08207) (w 0x225400380390206 0x44401e882b019e 0x33e01e882b110a 0x3561d789ef0599))) (q (q (w 0x1c067801b086e 0x20ac2f78c99110e 0xe5443e4103807a 0x2b02081c03d0206) (w 0x38a440882b902d6 0x1c9c6e7887d0062 0x181402c87f1003e 0xf1c08188910abe)) (q (w 0x1c00d80cf0662 0x2222003c03d1056 0x16629b80dd0212 0x222461083671119) (w 0x33c02c88911a8e 0xf40838893090a 0x1c43f8cf1110e 0x2e444440dd9056))))))))) (q (q (q (q (q (q (q (q (w 0x20ac6c18d470aae 0x224205cc87f007a 0x37443e80b900b2 0x21fc0838cf1110e) (w 0x33c01e882b000e 0x222202ccbcf000f 0x19cc449800d0426 0x164448803d1056)) (q (w 0x2042003c007112a 0x7fc0c681ab0062 0xa0c182887d03d2 0x1bec40286610572) (w 0x155c0b787cb0f8e 0x168c01e882b193a 0x14c449861f0036 0x21f2029c0071116))) (q (q (w 0x155c071896509da 0x2224505842e80b3 0x2e625a84c50996 0xf464e805300b1) (w 0xd2c05c85a30662 0x117429b83a706a2 0x20ac00d80071116 0x354141887c80a7)) (q (w 0x1784446888710fe 0x22546948c110bbe 0x20ac01a801b00a6 0x221201ac0071116) (w 0x1c445803515ae 0xce42618888806b 0x1f0c05a85a301c6 0x6c06586050fce)))) (q (q (q (w 0xe4442882b007a 0x3dea01cc0351122 0x221c084888909aa 0x116c01c889500d2) (w 0x1c445816f110a 0xd4448882b007a 0x13545f8828a8073 0x1b944444053888a)) (q (w 0x1c445816f00a6 0x157c198882b007a 0xd441a580351122 0x14dc00d83a70072) (w 0x22241da8f1e8037 0x224400d889501b2 0x20ac003888b006a 0x6346264007807a))) (q (q (w 0x2204101826b10fa 0x1c130887f04aa 0x1584302882b007a 0x9bc448826b10fa) (w 0x1e415803d000e 0x8aa00dc25515dd 0x9c201ac87f1006 0x18ca01cc38106fe)) (q (w 0x17cc16585d90702 0x22c733405387d6 0x34c67d887e80b3 0x2d605b80750116) (w 0x21fa05cc4910679 0x22c05a80cb8bce 0x21fc1308106816b 0x1c4c01b8718819f))))) (q (q (q (q (w 0x9b40a640378406 0x36653c841c81ab 0xa4404380790e39 0x289470880e70316) (w 0x1bec34f81ad152a 0x376101803302f6 0x18ca071c4a30819 0xfac2ec8053099e)) (q (w 0x57c57640538be6 0x10b405881a30207 0x27c15b41098862 0x27e43f820d0452) (w 0xa2414c829d0069 0x4460a18d36806b 0x1a2090c4a308ad 0x1a441a44069889a))) (q (q (w 0x127c24983828247 0xeec16b866a824b 0x13542fc834b0212 0x2bc16a82488213) (w 0xf9455340af8c02 0x17cc221842c824f 0x53e21e8c008253 0x102a0abc0331c61)) (q (w 0x135409441598bda 0x177c251840a8253 0x5b6229840a82c3 0x20420bac44f13f1) (w 0x114407140f381e6 0x5f61f48e3e81c7 0x6562b685150aa1 0x24ca0d5c0790d15)))) (q (q (q (w 0xa8c21341ad81b2 0x1e40bd814a836f 0x7061338cd48297 0x72e00686811251) (w 0x6fa0ecc5df1945 0xa6407541bf8276 0x95c60f40eb828e 0xfac0a741dd8bea)) (q (w 0x79e74489a0829f 0x32ca106c033071d 0xa8c10f4213893e 0xa441f842238106) (w 0x39c03c80870457 0x1a7c11b89a1144a 0x389203cc2030e4e 0x177424540e7875a))) (q (q (w 0x8fe12f82a88477 0x38a124c3451dbd 0x171c00240e38136 0x16246574005836e) (w 0x176c143424d888e 0x986705854c84ab 0x173c2e8823d162d 0x1614672423d865e)) (q (w 0x2c04174834a84cb 0x9a62e7860b0786 0x192138c0331549 0xf840a0406580f6) (w 0xa1e0b28b3a8283 0x1442145c58b12f9 0x1774134416782ce 0x177465442699962)))))) (q (q (q (q (q (w 0xa7e22185f3053b 0x16f2155c3e90205 0x12ec56642af8b5a 0xa162ef82848567) (w 0x303a15bc5dd1849 0x17f42a942bb87ba 0xb2e1e0805a8593 0x32aa166c945126d)) (q (w 0x139405242dd87ca 0x15b416440a58b56 0xba60ff8e8a85bf 0x25a04ac49b0129) (w 0x5b204bc239166a 0x21c0d5416d8bbe 0xbf66e688908357 0x224217fc1151125))) (q (q (w 0x19cc445430d8ce2 0xce61f78a36865f 0xcf641b80031071 0xd0e44f80031141) (w 0x3302130c56f04c1 0xc41e2881103fe 0x1d8c6058359003e 0x16c1878cd10fde)) (q (w 0xcb41a3888510fa 0x2c0c5dc85570af2 0x223c23180450b4e 0xc6328882b000e) (w 0x181443e8bcb14a9 0x155c2bc832d061e 0x1142d38b0308c6 0x15021a3c6510a6e)))) (q (q (q (w 0x11c452683310b26 0x160c00f888d1816 0x97c11f88930362 0x64443e846d03f6) (w 0x8e4715820910fe 0x1eec3b18235129a 0x1fa43f787271316 0x223c2af86050fe2)) (q (w 0x31ec43e4191868e 0x6c64a68e2b10fe 0xbc44498c4900e5 0x21f415480ab0c4e) (w 0x29c2ab80990236 0x6c434e87e70c0a 0x6444428bb9111e 0x220416c82b90062))) (q (q (w 0x34f40d8403185ae 0x37e4055c88f0236 0x4b405d41919772 0x97c11481c500ea) (w 0x38ac43f887d0bda 0x1fc439386c7129a 0x716171855f0c0a 0x2f4014812d012d)) (q (w 0x1c9c3638763017e 0x1fc43f780dd0066 0x15e4196860510fa 0x1142d38b030aca) (w 0x22140e2888f08c6 0x19441c481911126 0x155475b86048053 0x118c2fb85a70aca))))) (q (q (q (q (w 0x25e32881c5111e 0x2ac0c8c5770089 0x222404b88851bf2 0x1fc2014c6510052) (w 0x80c2ab86050f6a 0x374c447887f008a 0x221c014882b000e 0xb6443182b90ca2)) (q (w 0x902014c2d71102 0x21f40d8823f181a 0x157c2ac8561110a 0x155c022888f000e) (w 0xa401888890002 0xb5c44082b90ca2 0xc62f6887e8053 0x93a01ac0350532))) (q (q (w 0xb3204bc883079a 0x141c0f085ab0682 0x2ae1f184d50882 0x6c62cb85811d25) (w 0xce41c18c8707f1 0x2b620e2c0031112 0xfe41f184d50882 0x1fa44c586831116)) (q (w 0x2d4444838b0c0a 0x221c77988930006 0x220c3288191012e 0x11940e24097807a) (w 0xe2a0e2c0b5110a 0x1fa43028557008a 0x29444381c51316 0x3444485f90712)))) (q (q (q (w 0x21220e2c6510c5a 0x7140eb424f8982 0x25e01e8883012e 0x30e11a80c3046d) (w 0x5212cc2590041 0x84401e40158bb6 0x82e2ed820a8423 0x82166c5db1945)) (q (w 0x14dc1304021893a 0x72e33d81ca84c3 0x272198c2631591 0x1134367409d893e) (w 0x3b631880ec868f 0x49a1acc26d0931 0x113c0b0412782ba 0xaee2c082ba82c3))) (q (q (w 0x922132c45304c9 0x158c14b42498882 0x3e2ae800e852f 0x14a040c1f70101) (w 0x17fc20940538bbe 0x426084834c83ef 0x9061018241046d 0x3dea1a6c0031e3d)) (q (w 0xc449436582de 0xe2e1a681908703 0x2252113c631044d 0x125c653434d869a) (w 0x18f41cb8dbc8723 0x2407483d10202 0x1ea475186c90ee2 0x3f4184879f0f46))))))) (q (q (q (q (q (q (w 0x14e41b684cd1b8a 0x7c19683ad0a7a 0x1b4449c80bd083a 0x4e409687270d8e) (w 0x2a143c3877d0f06 0x123455e8085159a 0x42ab84f11092 0x223c32883e306a2)) (q (w 0x119c1c583e30722 0x19fc441834d09a2 0x13441b2882a8013 0x224c1a680091de6) (w 0x25a004c8810006 0xf54004834d01da 0x225400085570576 0xe040fd8ef28013))) (q (q (w 0xe04338887d0012 0x242b0888e8013 0x25a004c38b0002 0x46c00040e98052) (w 0x280452240098012 0x3c7c0c8800881fb 0x1fc44240098006 0x24000867100ff)) (q (w 0x2ea080c0031126 0x8e05f802300f6 0x255a03dcb71034d 0x9ec11a40bf8546) (w 0xdc512419184fa 0x63407341a782f6 0x107420d848908fe 0x24e41fc8b4f046e)))) (q (q (q (w 0x1b0435f898b0d3a 0x106a13dc08b0406 0x22aa073c41d01ce 0x2c4410c427d801a) (w 0x79210cc203046a 0x9940d782bb8b3e 0x177c1a383e31cbe 0xd1e2c5897d0baa)) (q (w 0x8f21a6c5891961 0x2bd420e423d8886 0x32c21b6c93906cb 0x15a4710438b8b16) (w 0xe4e251850a8723 0xe561b4839d1799 0x2a02190c3210979 0x16418a87870b92))) (q (q (w 0xb7202cc08b02f6 0x63412042dd88b2 0x2f40ce8a5e8483 0x291c3c886c70d3e) (w 0x676101808b0836 0x167a18ac2510c2d 0xe5e2df85c10a56 0x4ec0608e690d81)) (q (w 0x12245b0439b8066 0x1a0444943a788fe 0xeee0998b76875b 0x14321dec1af03c9) (w 0xef456a42e585ca 0x2f821dec39d0746 0x17a406d43c78b16 0xf460af8d6881b7))))) (q (q (q (q (w 0xf4e0fd8579174d 0xf560178133165d 0x61439386fb00f5 0x17946b281cc80f7) (w 0xfbe00688e8830b 0xa020d2c0030349 0x114c09743f1888e 0x22141128229132a)) (q (w 0x4be43f85e104c6 0xdc708422581ae 0xb45ae40378406 0x10062c4820687eb) (w 0x86444085f50501 0x352c3c387270d3e 0x222404580031126 0x2fe44ca8447110e))) (q (q (w 0xacc12084628433 0x21f444082031c22 0x15c2204c4850116 0xacc11b841b0226) (w 0x80c627894d0542 0x1a7c3638727090a 0x352c3be89390f0e 0x1a7c20441138116)) (q (w 0x22240458d4b0f0e 0x224a159c2570802 0x23da159c2b30906 0xacc44340c5818a) (w 0x3d449042b38432 0x80c0c68a17046e 0x10264698927115a 0x104e339800d123d)))) (q (q (q (w 0x272c20fc6731249 0x68407a807510ba 0x273419084131c22 0x175414284530e42) (w 0x107a209c203066a 0x80c0d0885d039a 0x80c2098d96883f 0xa14466891b0827)) (q (w 0x3446844238642 0x10242098673084b 0xacc2c482851aa6 0x100406b821904ae) (w 0x107c15e4413844a 0x10242e984230826 0xacc1428d53066a 0x100406b821904ae))) (q (q (w 0x9f215ec2250b12 0x102415e827d8ce6 0x86412b82851aa6 0x100406b82b30b12) (w 0xafc0d342bd844a 0x38f407a8a2d03d2 0x22845488909031a 0x102419082bd120e)) (q (w 0xb8c15982851aa6 0x86412b84010b12 0xfd2159c0d7044a 0x6a40e482c71b5a) (w 0x38f437980f5034e 0x6340bd855d08d6 0x6a60458036834f 0x72648188d31242)))))) (q (q (q (q (q (w 0x221c44681a91101 0x17cc2c4829d1482 0x86412b81a9888e 0x1c6c4ef8d4a857b) (w 0x249404582031c22 0xaf447e88cf1236 0x336c14e8a41049a 0x95c2f98589088e)) (q (w 0x13a41c342198432 0x22c09b8a84857b 0xaf452b42bf890a 0x227c45582bf10ca) (w 0x18442e78219057b 0x17cc223824d1482 0x35c2c484010566 0x23da10cc885044a))) (q (q (w 0xace2ef88fd19b6 0x260430885f31211 0x290445042b38566 0x86441542bf913e) (w 0x22c120421981ae 0x268c48188ad0483 0x17741528be11c16 0x67448742c78a2e)) (q (w 0x2ffc3318903115a 0xb1c1ca863b096a 0xe1e2c483e30a22 0x135445681c9124d) (w 0xb1c1ca8387068a 0x8bc1f1863b0a22 0xdc48841c98b12 0x198c045829d1226)))) (q (q (q (w 0x246447c88a30bde 0x222a0e4c4010392 0x20ac44281c908b2 0x23b40e9889c8393) (w 0x17bc14e83c711de 0x23ac47a844f1946 0x8640e485df0406 0x10220e9c0d7044a)) (q (w 0x162420082851aa6 0x86411781c903a6 0x2be20e4c0d7044a 0x74e44085ef04ae) (w 0x2464469825715ad 0x8640e4888503a6 0x95c56b888a8393 0x223a0e9c2191102))) (q (q (w 0x99443e888d034e 0x18ec1f1828517fe 0xb1e0458acc84cb 0x144423c84b5110e) (w 0x99431d845907c6 0x996444840105c6 0xb6c66d8bd7055d 0x18ec288846f04ca)) (q (w 0x1624328845907c6 0x69c66d891284cb 0xb8c2f9829d1222 0x90447c429d9146) (w 0x8dc07a89110642 0x3d64518203031a 0x22c19680d91c21 0x67c47c89110aa2))))) (q (q (q (q (w 0x3d448982850be2 0x80c2c4829d120a 0x99444540d99146 0x89410c882b03a6) (w 0x3d644281c901ae 0x21720e4c24d0905 0x80c06c846b0342 0x6840068a908343)) (q (w 0x241a0d0c24d05c6 0x2fe40d089110846 0xa146a9840908a6 0x7342c4808d049a) (w 0xafa0d0c3350ba6 0x12840d088a304fa 0x1024324864b0b22 0xcd46a982f70ba6))) (q (q (w 0x7240a98bf9050a 0x2342ed824d0b12 0x44c44f408d8362 0x54e45188a11132) (w 0x4ac0d0c08b06a9 0x74e19a88870393 0x232c10cc27b19fd 0x77409581d311f2)) (q (w 0x24120e9c2a5066a 0x54c0e988f70342 0xa9430884471126 0x162409582e3066a) (w 0x10520d0c1dd0bba 0x5a461e88570b22 0x80c30f8673120a 0x162446488f71346)))) (q (q (q (w 0x132446941d38be6 0x2a14246818904f6 0x4ac0458dab0176 0xa8c16880508313) (w 0x57c42a886f0106 0x23e4463890302d2 0x72452541898312 0x74e2f781d30312)) (q (w 0x22b453581c302a5 0x224c0e98899113e 0x6842f985ef0642 0x77409582e305f6) (w 0x72406289028343 0x2412062c0f50312 0x3144d181898ce6 0x3084616889302a6))) (q (q (w 0x6845fc8ad70c26 0x162417181dd0bba 0x31607a8885011a 0x1f5c438815f0311) (w 0x624331890e8313 0x1c4c01b869d1212 0x23dc1018a690116 0x6264648dfd120e)) (q (w 0x6240958219110d 0x314442808d1126 0x1234427418981ea 0x7244658a8502d2) (w 0x224c0c488c70116 0x3d4442808d0256 0x164401582228313 0x5ec0b48c3d109e)))))))) (q (q (q (q (q (q (w 0x6860d488ce8057 0x246c04581ef1c21 0x105c09581a90566 0x80c223858919b6) (w 0x2fc4c282368353 0x6820e4c16910b6 0x22140c48cdb0352 0xaf20c4c0c501ea)) (q (w 0x16242f986110b9e 0x2b2c45641a1888e 0x212c2c884150c3e 0x6844518169187a) (w 0x26542e782fb05e2 0x16242f984470c22 0x68610188ab113e 0x54c0db81691095))) (q (q (w 0x2264101889f05c6 0x62444c88ab0342 0x54e07a8885011a 0x95c2fa83f10795) (w 0x35c442858902a6 0x36606c88ca82a7 0x212c42781a710b9 0x19cc06c418990b6)) (q (w 0x6260c481690343 0x102422982e30546 0x2fe412b82851aa6 0x69c46841a98b12) (w 0x74e455891f124a 0x21dc339815f01b1 0x3994389869d0fae 0x69e10182e3034e)))) (q (q (q (w 0x108c0c681c901b1 0x80c0d389071236 0xa146a9840908a6 0x16245fc82571482) (w 0xac0d041a78352 0x114c0d388cd119e 0xa146a9840905f6 0xae2c48bf904ae)) (q (w 0x102422982e30311 0x95c2c482851aa6 0x76c06c418997f2 0x1c6c16886c50386) (w 0x62404180bf00a2 0x6a401588990406 0x354c12b840903a6 0x54c5fc8453050a))) (q (q (w 0x3d4171808d018a 0x162410388850b12 0x4bc06b882b110a 0x5ec03c402b81ae) (w 0x2360b4839280f3 0x8d40c881df0971 0x127c4cc40c5846e 0x366125887e81af)) (q (w 0x384a07ac3a30b3d 0x1442097c87f149e 0x38720a9c50f08de 0x2444441898116) (w 0x318c1c14009910e 0x224a0c8c2d701da 0x64401281a19b9a 0x69e0fd82ba8323))))) (q (q (q (q (w 0x37320a9c1530705 0x34c0cc41a989aa 0x20ac095816902e2 0x70e0d48c488333) (w 0x223443e85670332 0x163415441938326 0x564050419984a6 0x354424f831d081a)) (q (w 0x6640c9888707d6 0x1104012801b1126 0x35e22680d682b3 0x2441e8816f0165) (w 0x11520c9c44d093e 0x64c004419983fe 0x13bc4e280a08327 0x24406b83d102de))) (q (q (w 0x11346a8809d093e 0xdfc0ac81930012 0x246442819106fa 0x375a04ec0031735) (w 0x222a06bc0910cee 0x35c57d80910022 0x92c083887f0496 0x2f3c445401190fe)) (q (w 0x41e006890681af 0x238a06bc09101ad 0xadc12b81191b1e 0x363c0c041199102) (w 0x46608c86810cf6 0x6fa0acc51b11b5 0x110c08b41818066 0x15bc2f884590323)))) (q (q (q (w 0x224c33181dd02b2 0x464440819f1b1e 0x97412b88328233 0x113c2ef81ce82b3) (w 0x23dc02c88e88327 0x6fe1a18907067a 0x237446b805911a9 0x5ec4e682ec8393)) (q (w 0x76e1df854e83a7 0x20ca0adc15b10fd 0x12020e4c6750392 0x21440ac8817091a) (w 0x95c12e82150cea 0x9cc02c802a82b3 0x7be43f819b1062 0x226210ac6751135))) (q (q (w 0x7be136826303de 0x221c0f0815d02b1 0x29c431d85070166 0x5661a483e304ba) (w 0x20ac08f89fb058d 0x12d444480b3110e 0x21fc1a483e302b2 0x221208fc25d14e2)) (q (w 0x21f4443882b00b2 0x16a408f8345111a 0x18343d9854d1126 0x17c44be81190bb6) (w 0x15d4538887f0526 0x85208fc25b04ba 0x29c443f82930392 0x1dc12d825704ba)))))) (q (q (q (q (w 0x17c42ba897d023e 0x340df41598232 0x564449415d90fe 0x47c658807702ba) (w 0x25f408c825d04b6 0x1de2ba8a710be2 0x1dc56d8ad70321 0x17c444585751102)) (q (w 0x224a03bc5f1048e 0x22141e4811f8c42 0x2234022888700b2 0x95c12d803d10fa) (w 0x464538887f00ee 0x17c4445857512fa 0x17433980779102 0x566212805d8a6e))) (q (q (w 0x23340f786630191 0x15d4614811900ee 0x10f4463844b0be2 0x234416681591192) (w 0xd8c4f9405d80ba 0x96c30c855103ee 0x3262ba805d0be2 0x198c0acc6731129)) (q (w 0x224c03bc07702bb 0x16443e41918bb6 0x32401e888d037f 0x21fc0c88ac504ae) (w 0x4642ba805d14e2 0x644651843d110e 0xfbc479405d910a 0x17c402e81168193)))) (q (q (q (w 0x58c449405d8aea 0x644651805d088e 0x178418a405d80ee 0x44e340811280ef) (w 0xfec08cc36d0ef9 0x7262f08ca28323 0xc6a0f0c36f04c1 0x12a40b341ef8ade)) (q (w 0x7de4f0887e82cf 0x328a10ac3510055 0x10f42054219887a 0x39a111c5df07d6) (w 0x198c18840198032 0x8d60ae8892844b 0x224a120c57d040d 0x9bc56d424786f2))) (q (q (w 0xf4445853f1056 0x97611288928497 0x1f20e4c1c910fd 0x1c9c34f807b169e) (w 0x8aa03dc17b0406 0x564471407d8542 0x8ae22582cd0cc6 0x8ac46c80030469)) (q (w 0x2a8c46b422b8496 0x8ae2ba85f10456 0x8ae115826f048d 0x20ac115815d0495) (w 0x8ac171803c8457 0x8d6042839a8457 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,563009332753899549),(3,843800),(4,1013427578131259513),(5,761165517469425729),(6,2072663),(7,13909308957866978517030),(8,869295341517209652),(9,9408965512754080956615),(10,139104664338552),(12,846781817800406069296530776073),(13,118210453495961),(16,105563384627284),(17,15090697706924220350489),(18,139103321989303),(20,140200686116985),(21,16711688264),(24,16443416628),(26,117106377498685),(27,3800484172986658922516),(28,1148553161286050005),(30,1572888),(34,15571148926),(35,8302025742199268319385),(36,62871706577752443885592712),(39,9372085523859665133761),(40,279256165937225748),(41,628949711471123401617901789384),(42,1139534415078629529),(43,68727597744228),(44,3726625148993387438105),(46,16711999542),(47,1013431976714297489),(49,1261043631738003476),(50,1012719580079089379948940632070),(51,116562259927237),(52,1148541614333436064),(56,1071980419862626473),(57,15033409657),(59,9187586561773535682741),(60,130870832114195838041137177),(61,130870057350944742239969309),(62,309503447969474753250602401796),(63,109959619485801),(64,31434469571377318393446417),(68,463918595274367017),(70,8302034751048126046365),(71,1396151622304178207),(72,1013416031312355400),(73,15033376833),(74,66196547657539709675143308),(75,17114333305),(76,112708062879847),(78,66526963753045),(79,9298258008569567182900),(82,140204712845519),(83,206716307038249),(84,869278849111629878),(85,1148541614467653789),(86,1015895),(87,118210453495967),(90,139093925371925),(92,27204004132632391682940934),(95,11363757328498918924313),(97,93702598165046504173404166),(98,767560303418801815193890627612),(99,1121523865664954521),(100,117661166960712),(101,16980549684),(102,16980443365),(103,139101174177844),(104,30527775260712291088408584),(105,85772108210197),(106,1121520015763841193),(107,1144020420506099784),(108,106115288719412),(109,129757876101333),(110,8782592874826792519714145384603673),(111,1878056576125411401),(112,8302003217603390636168),(113,1013427027301343385),(114,69824827531329),(115,103366921118213631505924102),(116,17114325113),(117,309514328670786163637647212552),(118,1148541614736023735),(119,16644038753),(121,1261087065400123417),(122,138554371768541),(123,1032535083926388641486963384340),(124,1148557009912176828),(125,1013431976446140561),(126,9298230997419579539653),(127,140203236311209),(128,123703179010133),(129,8302007728900270465183),(130,1139534415481471191),(131,139103523487844),(132,5172583969359294525661622545424536),(134,3136239256746529644569),(136,10330469437794794242065),(137,37782510923167361879416857),(138,16980435173),(139,1108013067185864904),(140,1535862728434704471),(141,126459139006569),(142,76472860093849494552281240),(143,16913006719),(144,1013428127954018461),(145,8302025742748487311520),(146,123709890928846),(147,8302025743298309906577),(148,9408960997608574828742),(151,954862087518232597),(152,4464580457243334615060),(159,12885942369),(160,1139538262832316561),(164,1032518465439133596883513319444),(165,3726481016211716120595),(166,1121520015763767465),(167,1121514519011033236),(169,8302007725051845640352),(170,1148554810553467081),(171,10330559527381406916633),(172,17046675553),(173,8412152194057900466201),(174,136904700829793),(176,9187491975735597891741),(177,2072790),(179,9335065929974407209105),(182,9187469457737461080260),(186,9408961008054606405816),(187,1072164276719381519346744811561),(188,1139547610023649464),(190,1013430876934512785),(192,22065294523409887335260185),(193,1148554809546571945),(194,76472675617392213225611412),(195,227064586887241),(196,1697907642758242329),(199,187473645461577),(200,74357498235929243859582996),(201,1121520016569147575),(202,127008962560196),(203,84931023793077510927097876),(204,8301971688004395319432),(206,28412966877248819520938009),(207,136904701681880),(208,17047715961),(209,126457864585415),(210,69825498636373),(211,76170739364441329396883625),(212,1013432526134288505),(213,1769943792292634630),(214,26297272838395678129823769),(216,16980418761),(219,562996686222671901),(220,140195182403647),(222,101167217672292),(223,6198560919062917324825),(224,136903694655657),(225,8302003217600839917689),(226,1148557006623154201),(227,13134545706772720951337),(228,136904701575220),(229,139644487000129),(230,1139548158973976733),(231,1121530462130938039),(232,1139540462392582301),(233,8458309563629885174702225714749481),(234,139103052660764),(235,16912425025),(236,136904701575381),(237,1044962122109935814),(238,136904567169207),(240,136904701681790),(241,1148541614802854033),(242,1062973220607885481),(243,4464580470439084851220),(245,127555160875089),(246,126034981293335217824931860),(247,9187577554025397780680),(248,8120885313),(249,127556302217369),(250,30831113605845255811284996),(251,1121531562716110900),(252,9335043411976606220476),(258,626466576952128180762137075897),(259,136904768495785),(261,1139547610426122409),(262,36573843294895179055702036),(264,127554690809880),(265,1013428677710028960),(266,16711753921),(267,959372836119945369),(268,1121530463137751253),(270,139101174472756),(273,1121517267924459716),(274,136904700829761),(275,140203236532443),(277,16711999512),(278,463926290647785513),(280,11363649245956488470569),(282,30528513220560426962755609),(285,136904701681860),(286,9408961001457536655543),(287,127556302315689),(288,136904701386921),(290,125358352957637),(292,1040455223410761924),(294,139104932782281),(295,8302034751048259993628),(298,139104663568484),(300,12886155366),(302,138555177099329),(308,42374254149428579233447461193917202617),(312,29319587400947447055491097),(319,169876224376840),(320,9076761960700578291864),(321,136904298537113),(323,869298094524833937),(325,1121531562246709417),(326,1148554810553204905),(327,732891939054826197901231071257),(329,16711999614),(330,1031444175731146949),(331,99135717629532080812924953),(333,626472924624391943853216170169),(335,136904567431383),(338,1121531562515243209),(339,5132053813380117626610517177598140),(340,127556302340265),(341,8302007728899263553681),(343,9372008966515297222862),(354,89464975227449398050234376),(356,127558852731087),(357,16040312975),(358,139104932913368),(359,123709689569486),(361,228705331503177),(366,9408960997607634886801),(367,127008962699471),(370,846818997066057660044617113673),(371,138551351042169),(372,1071986468787331217),(380,125357748330601),(382,17047683197),(383,15504023676),(389,1261030437732687889),(390,16644038781),(392,17046675521),(393,134153036267572),(395,15503794262),(396,1139531116745236676),(407,15033426045),(408,1121520016703365301),(410,136905708183753),(412,1139545962031309015),(413,139104932601908),(414,1139528367697231896),(415,3468379728164115685401),(419,623997043734096879619419873449),(422,1121530462735098057),(425,17114800230),(427,257511175245254351488748298248),(428,136902151053448),(430,9076811516241478590662),(432,2213857015963857395732),(434,1540366328062074967),(435,31133566511758590756855849),(437,1121531562246709432),(442,309516445693139239664316129348),(443,5132053812473091184469174161711273),(445,224306412503116),(448,8322211925),(452,140204712845525),(453,1121530462735098025),(455,4464580457792821952520),(456,89464237222577361335427080),(459,9298230984223829303472),(467,37782474056700813969571856),(469,1013431976714281105),(470,16912228417),(471,13208332683068297371689),(472,10330613552982870097937),(473,544992183452082217),(474,1139534415212847257),(475,1013430876934627488),(477,119996218156261733333934097),(478,574472188460203541256836948137),(481,1103503968993730758),(486,118211795165249),(487,1261048030589820948),(489,1148544912532709545),(490,4464580480333213016081),(493,84633109376244944354877460),(510,1013428127148810399),(518,990910679573102740),(524,3800484176835083935785),(528,17114652901),(535,999917878962077846),(538,11363757329598631878681),(561,8456552548),(564,5940396584465669980168),(566,139101174407337),(568,107598382910852910686052425),(569,67708074096648892068585630),(571,9335065929415054057527),(574,17046642753),(577,16980295765),(583,3800421132486070968328),(586,1121520016703291561),(600,127558852616278),(603,16711688361),(606,16711983300),(625,16912474177),(629,9187523502582591905857),(633,869298094524989473),(650,135805257162948),(675,12544240888116389650452),(697,9408960997607634886813),(780,136904768684216),(784,12885942397),(786,1148555358832697527),(787,16980418729),(797,1121520017173192864),(800,93091900287288364071419924),(806,139104060407996),(807,1121530462130856105),(813,1261043631872221204),(817,17114800359),(821,140203706269886),(839,163281168121894),(846,3383607),(847,3547445),(850,9372067509458068029464),(857,99135754568056224505733137),(866,3514649),(867,3547417),(882,66527433515078),(892,139101979713693),(893,3547433),(894,134155922612420),(899,224854020571180),(915,3547447),(945,3514697),(981,126034354072493372836585513),(984,1396151622304153631),(989,3416421),(990,3481957),(993,3383655),(996,9335065929974206242976),(1005,4464580473187864035348),(1009,8302007721203017785480),(1022,3416445),(1023,1148541614803321039),(1152,2287643984012358393864),(1162,977347096280104984),(1175,31133418915280303409061913),(1176,134703866224821),(1177,11363577188362450542617),(1180,3383639),(1190,170428463505461),(1191,1148557009912430812),(1203,8006751685094735937600),(1211,1148557007965921461),(1213,1148557009912398040),(1214,1121531562716569813),(1221,3416405),(1227,1148554810553598136),(1235,139103590645948),(1239,1121530462735098040),(1247,9002979499001624690836),(1251,102763306808172203745714201),(1254,3416373),(1255,139101979811997),(1258,3136252766445698842644),(1263,3514709),(1264,1121531562716209321),(1274,9335065933273479381197),(1278,1139548159779184797),(1279,139654017630407),(1281,8302007725051375820960),(1304,3514711),(1312,136904768676053),(1314,9298230997419579539660),(1315,423386197420032038),(1327,11363577185613537116185),(1330,139104597377253),(1332,11363577184513824161817),(1335,3394583752916427022356),(1342,391851652635893780),(1343,391851654179602470),(1346,414377897109954580),(1354,89464237222577360865640456),(1364,134155989721293),(1368,9002984003701568995476),(1383,9408965512753745215647),(1386,8560302678878136598664),(1387,136904298799288),(1402,135255501365319),(1404,1148553157863211191),(1408,140204511650014),(1410,1071982620496699568),(1414,127008962699462),(1420,13208413748962578186278),(1422,1139534415213011092),(1428,13208364209366676987945),(1431,544992731664162824),(1435,186926976639044),(1438,1148557008100319422),(1440,869299739899117598),(1441,1148557007630377119),(1442,139102516584605),(1443,108202698242201285109932073),(1444,9408812373322977894601),(1445,1139528917520589001),(1446,99135643833552435346219033),(1447,1396146124410396679),(1452,140200014692416),(1456,3542180230654153293840),(1459,16980418756),(1462,9408979022452847386812),(1465,1878069770868924493),(1466,139101174407316),(1468,544994935452770340),(1479,28723585128),(1480,544992731664162836),(1482,73752887684684622807498900),(1484,968375087236636726),(1485,16912425057),(1489,15503909065),(1499,140203236507838),(1500,140203236450505),(1501,9003002018100078477460),(1505,881451090740431394915691765796),(1508,169876694179860),(1510,574473094970082798742581878982),(1511,17046642785),(1514,138551350992993),(1520,1148554810553598168),(1524,130307430351045),(1526,1396172513025081351),(1535,126458804224199),(1536,9187451443338951557268),(1545,1139547609419669688),(1546,4464575992129231691817),(1551,136905708314808),(1555,616568497062323850772938686616),(1565,1139540463198052540),(1566,1062977070509400240),(1568,22953058391),(1569,12544240884268099248148),(1570,1013430876867518665),(1572,1013431976379097248),(1573,1531276106215890964),(1575,1387141674270367764),(1576,2213848007115335213076),(1578,1261037034802487321),(1582,1013431976714756297),(1583,1013431976714305681),(1585,140202833731774),(1591,1139540462862344349),(1601,9335065929974743187604),(1619,8302034753246813757597),(1622,93091900179186579986096153),(1623,1139547610493419735),(1624,1121530463204942039),(1627,1531270607113986073),(1628,139104127353029),(1631,206716306792489),(1635,1148541614467653792),(1637,9408852908468268695711),(1640,206716307021865),(1642,136903694680233),(1645,136904701567177),(1648,93091014645392451370721300),(1652,9076798003793396162710),(1653,76469022657601429519638569),(1662,586853704731496090487578239174),(1666,591805464962424588981524570308),(1667,1071984270166835400),(1681,136904701386933),(1682,1121531563521540265),(1686,1108003718182658207),(1689,127008962699465),(1693,1148557008301646014),(1698,140204712976574),(1699,136903627546777),(1702,1071984270166859976),(1704,1013427027637182621),(1706,1148554810553442505),(1716,1013430876733251744),(1718,136903627808937),(1721,8302007728897048961169),(1735,16980582629),(1736,1950115267191676969),(1739,1396172513025081385),(1741,1139547611432681641),(1743,139101979844796),(1754,1013431976714739913),(1760,1531292598890307652),(1765,544991086557978665),(1766,17046675577),(1768,139654889152609),(1769,117110941851801),(1770,1144037459044016224),(1774,1139534415213011140),(1775,9408965512753745240223),(1778,36573991008492343938850836),(1788,15369674953),(1800,11363649242107862130708),(1829,25300754502),(1832,129757943210197),(1835,1148555359033942175),(1839,8301994210404135673992),(1842,11363649245956354228265),(1843,1531279404348022804),(1845,15385039467770274029593),(1846,68010194889106355112902815),(1850,4464580486932766040089),(1851,99135754491495030840434713),(1858,30829748429675369062522886),(1902,8560302678878136615108),(1908,1148541615004565708),(1913,12885926009),(1935,16912474233),(1938,16979361861),(1949,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1885779 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222a112c2251105 0x224c00688890886 0x21fc69181c9044a 0x896691887e8393) (w 0xa4c112813f0391 0x114c21e88e88393 0x239c22388f6844b 0x11644824225844a)) (q (w 0x32600686350192 0xa4c015867b11a9 0x91e221844711d6 0x19ec125c02b11b1) (w 0x3414982470192 0x58c21e88868193 0x6fc08a888c848f 0x72411582470192))) (q (q (w 0x4fc44540c98416 0x3260b184430192 0x14dc06483531129 0x80c3478a948193) (w 0x9fc70841bf8066 0x32606482cc8417 0x38440ef80171d09 0x1b1c34f894d017a)) (q (w 0xa8414887910e4e 0x22c0d6841d14fe 0x80c482891111f2 0x2414340824a802f) (w 0x92e0648892848f 0x6b212ec0c904b9 0x4641fc426195ea 0x236404582610c7e)))) (q (q (q (w 0x1742f8825d11ae 0x324449857b0456 0x85466d81d90392 0xfe41c680e68233) (w 0x6745a78c4b13aa 0x24e434e808b0406 0x297c38d89df0e26 0x8ac02e8537048e)) (q (w 0x464449844708b2 0x7240bd83510192 0x676015896681cf 0x291c10ac4bb0525) (w 0x114c47c81c90406 0x464073822508b2 0x106a12ec05d06a2 0x1c4c49c841d03ea))) (q (q (w 0x1f60c5807d0462 0x9e04380270415 0x1f40a581470339 0x89447c825d004e) (w 0x80c29b860301ce 0x114c22c822b00ba 0xd4406481191126 0x17c41b240278392)) (q (w 0xa44742407d8af6 0x6ac10d8c4f02fe 0x253406181df0dd2 0x1f43c887270d3e) (w 0x32444982030a6e 0x17411580270392 0x14dc0ae8016804f 0x111c22984590456))))) (q (q (q (q (w 0x72406481191126 0x9a00bc05d0a2e 0x91a00ec017003a 0x464449844708b2) (w 0x62013c3510192 0xfe462580bd0912 0x23e200cc98b0116 0x1b145188019042a)) (q (w 0x8dc52387210e4a 0x14dc0138017003a 0x8ac02e81c90406 0x464449845308b2) (w 0x64200bc3510192 0x44c488823b0612 0x1740e485f10116 0x224c22c857b0456))) (q (q (w 0x9c00b80c90232 0x23ec33981e08033 0x114c22c801911f2 0x5c06481191126) (w 0x80c5e480be802f 0x4f40e4808300ba 0x6dc44340198456 0x72410180c91126)) (q (w 0x9e0ec801d80ba 0x9c227843d1209 0x644864027803a 0x177c10c80270192) (w 0x177c10c4019803a 0x9e14484f2803b 0x17633181590495 0x8ac0e480591119)))) (q (q (q (w 0x1f6120802b10fa 0x17741f9801703dd 0x110c0cf407d80fa 0x7447c40879116) (w 0x914288401d80fa 0x5c1f584a302c2 0x30e0b488870886 0x110c06181d910a9)) (q (w 0x7603e8087003a 0xa4c00e80c9023d 0x66444801900ba 0x2fa00ec1e90721) (w 0x45a02ec08304fe 0x6420b80170be2 0x4c67e40178aea 0x1cf417781e9187a))) (q (q (w 0x4d404782c10d3a 0x142009c3e3082e 0x15cc567812f0572 0x173c14c801310de) (w 0xa944bd8be11126 0x5c47388d708b2 0x17bc4f0887f12fa 0xbac1b040138056)) (q (w 0x224c045829900a2 0x4c44180198006 0x17bc4f0887f0056 0x1f601588828027) (w 0xbbc0f480f51879 0x141c334812b0572 0x21fc14c86350c76 0xf8c2f782a513c2)))))) (q (q (q (q (q (w 0x21e22c8be10b9e 0x135426e87b110e1 0x23a42218268811f 0x1a7439f808f010e) (w 0xa644998713139a 0x4c101863500fa 0x1f62f789e110fe 0x25ec658845911d1)) (q (w 0x1f444340878bb6 0x25f400980871126 0x84412d88810bde 0x1b044e680f680fb) (w 0x231472b886d0cb6 0x2c14c808b0026 0x235447485cf11da 0x60c449891511ce))) (q (q (w 0x33546cd814d1a4a 0x180c015807d092a 0x278443f897d09e2 0x21fa005c58b0bde) (w 0x136c2d6401384ce 0xec0d7817300e2 0x35a40858bff1cbe 0xee250840f0c96)) (q (w 0x175401d8bff06ed 0x176c65786110ba6 0x2b5c2c58283002e 0x16b4038403b88b2) (w 0x5c5ff87e3035e 0x162c6588ad70016 0x6bc582407188b2 0xee41df8bcd0fc6)))) (q (q (q (w 0x1c403ec3e306fa 0x1c62c5845915ae 0xf8c5e689ff1489 0x3f40d78ad4810f) (w 0x17742d683e30b82 0x162c00b807d00e2 0xac01d8ad708b2 0x2ffc1a340718016)) (q (w 0x2b5c01d80711482 0xac2c5800b002e 0x1284313829a8077 0x25f466a86751126) (w 0x2c47a858b089e 0x1c6015803b11aa 0x21fc00c84eb11d1 0x335412d8267118a))) (q (q (w 0x20d400588f50b16 0x239c01588d50506 0x23a200cc03b00e2 0x239c00c844301ca) (w 0xec47a88d500e2 0xcf200cc00b0056 0x176c06386110be6 0x1c614188328077)) (q (w 0x138a01dc03b09c5 0xf8c283803b0942 0x116406a801900e2 0x2c35288850b1e) (w 0x31741de80868077 0x5c66a824d053e 0x21fa038c4590b1e 0x2c44a407d8382))))) (q (q (q (q (w 0x141c23c8a84810f 0x22c31d83e30256 0xec44284590032 0xee442845900fa) (w 0x35446b86750159 0x1f403888f680fb 0x221400c800b0076 0x354310400b810e)) (q (w 0x36d201dc885010e 0x2c01d88930942 0x21fa005c8850032 0x363c1024019855a) (w 0xee0158351089e 0x1260b281ff0091 0x1c62e785d70821 0xdfc0a8804b0129))) (q (q (w 0x17242a38a688097 0x1fa44c587f10d3e 0x10c036407d8116 0x21e090887e80db) (w 0x21fa047c5cf0a69 0x21fa04ac2a3042e 0x94443f40c38452 0x28610780a0818f)) (q (w 0x21fa064c93110fd 0x178443f40d58442 0x39e2f5887e81cb 0xad207ac25f10fd) (w 0x83c13c40f7841e 0x45e10782748227 0x21fa08cc20f04e5 0x25dc43f411f8df2)))) (q (q (q (w 0x4be5ba887e8243 0x21fa0a5c9fd10fd 0x374c43f414d9a8e 0x5765a2887e82a3) (w 0x21fa0b9c46d10fd 0x83c08e417f837a 0x60e198887e823b 0x21fa0c5c23f10fd)) (q (w 0x125c1d5407780ee 0x10ec5a4419189a2 0x133c6da419d87d6 0x6ae26a8db4833f) (w 0xe0a0d7c5df0699 0x6820cfcc45033e 0x5b444881ab1696 0x5b60cf831d07d6))) (q (q (w 0x30a0cfc1fb03c9 0x3c7a0d0c50f05ee 0x2254448816d0942 0x5b4092819d035e) (w 0x8cc2e48b4682db 0x1fc43f387270f86 0x6ae072834c833b 0x5b461d8cb91bb9)) (q (w 0x6760c6819c835f 0xecc05e80750185 0x27444541b78786 0x37a0dec101013b) (w 0x37e18787bb1786 0x706287806b0b81 0x7266e88dd5122d 0x2e6a0ecc3ed0705))))))) (q (q (q (q (q (q (w 0x3448541df801a 0x256144809483c3 0x62203bc5f500ed 0x1fc434f808b0c82) (w 0x10b40d185068313 0xc3c79241a38bae 0x4b439380c483cb 0x79c5c887db0fe2)) (q (w 0xe0a062c2030c0a 0x225426a80a513ea 0x58c220810507c6 0x7bc328804e83df) (w 0x9ac43e404f82c6 0x7d61da816283df 0x2222102c29f1121 0x16443e826d02f2))) (q (q (w 0xc945b3420b8006 0x8460278884841f 0x223c027811505f1 0x223a08ac2110abe) (w 0x4542ad8891002e 0x32c448e42158422 0x4542ab821504aa 0x2992102c115040a)) (q (w 0x78200ac557002a 0x78608a8205096e 0x78443e8569020d 0x84408a8205002a) (w 0x20ac105888c802b 0x5e414f803b110e 0x58c1da88910056 0x18d406288628077)))) (q (q (q (w 0x22c01d801505c6 0xffc0f28884818b 0x1040da410788f2 0x16dc2dd8307022e) (w 0x41c326850d18be 0xa24062815f09ae 0x13c11789330116 0x262c3f8869f0c06)) (q (w 0xec00a86050fd2 0x7d444384831056 0x320c15880a0802b 0x1541f58439035e) (w 0x5600a800d1112 0x6bc0b1403b819e 0x1564438015043a 0x2242062c01502e5))) (q (q (w 0xffa083c0150306 0x2143f4898b03ca 0x2214424856b0c0a 0xec23c84a91056) (w 0x41c062887d009e 0x2cdc097403b80aa 0x8744d3888d061e 0x1fa44c580150076)) (q (w 0x21f42b580550c0a 0x13c4428107018a 0xe02a80031112 0x562f284a1054d) (w 0x11c201dc0df0f55 0x22c628404f8ab6 0x3160dd887c80ab 0x155c2b5818b10f9))))) (q (q (q (q (w 0x41e003888e81bf 0x2dc26a8029176e 0x22446e681831122 0x222c0c183b51126) (w 0x2db409041159112 0x21f208bc0cb043a 0x19f408a412f83f6 0x4540678892822b)) (q (w 0x33e444814d1122 0x223444385670001 0x45606f88848003 0x221a0a6c017020d) (w 0x404039417382a2 0x22440de80ce82f3 0x33e05b814d02e6 0x5320b9c58b10f9))) (q (q (w 0x6c44041af816e 0x786675887c8377 0x5d601880c702e9 0xb820f2c3e51109) (w 0x17620fac243012e 0x3a459e8d3b08e6 0x32c23e80a50c5a 0x79a102c1630c02)) (q (w 0x36440ad41e780ea 0x1104668888b0fe2 0x56a105c88d082e 0x11a43e442118766) (w 0x22445a58887016a 0x28c0614215849a 0x9dc070803f02ce 0x82c1f1816d045e)))) (q (q (q (w 0x220c23b84190196 0x2244108888b0006 0x22344478417049a 0x672065c82b10fa) (w 0x11dc30280cb065a 0x84444580031106 0x159c4158417111e 0x21f41268891111a)) (q (w 0x1f240958b908197 0x5b4443832b016a 0x32c10582111116 0x105c43e888d0ace) (w 0x22445d1888f1056 0xe0a065c1b1049a 0x2252070c4cf09a6 0xffc33880d30156))) (q (q (w 0x67423c8c5c833b 0x18143f4898b01c2 0x37e4443829f1122 0x56a0cec31f0612) (w 0x39a105c88d045a 0xc242c0852f196e 0x1c1c1048bec8423 0x2c641bd81770172)) (q (w 0x2dcc289800f075e 0x1f0c6e08211111a 0x1fa43f387271316 0xc242b086050fe2) (w 0xc5c447818d06a2 0x3e0b68887082e 0xac56b81190355 0x21f41a8800f1122)))))) (q (q (q (q (q (w 0x4a2007c0b7045e 0x14c1f5837d0696 0x5c14f8329064e 0x218c0958e6c80a7) (w 0x212403a8131071e 0x127c0438031172a 0xc9c06e83eb0872 0x1fc4019888d0652)) (q (w 0x1fbc3b18e77078a 0x22442b583090c0a 0x2e6442863500a6 0x6dc058810304ed) (w 0x10e419180e1085e 0x40e05b822f10fa 0xdec5b080610045 0x221c1928dc1070a))) (q (q (w 0x2c3444782c50206 0xf141d4832d0172 0x262c3b18e7706b6 0x1fa43f786c70df6) (w 0x22442b586050fe2 0x3c442803300a6 0x18d4278830910fa 0x8e28b8056801f)) (q (w 0xbd4424806f01e5 0x30c18982770032 0xc9c06e83a10062 0x1d41e28023111a) (w 0x1b1c3b183cf1cee 0x221c3f887ef0256 0x4042b58605165e 0xcc44780171122)))) (q (q (q (w 0x21f444280430112 0x15e05b822f0612 0x16fc030c3bf0249 0x9dc17a81a11ad2) (w 0x4ac03a80c30626 0x2dc1178b2f017a 0x2e6226860307c6 0xba407d806102f9)) (q (w 0x18413b809e80c3 0x32405c802d1022 0x33443f886c700f2 0x1134446859f0ace) (w 0x180c0048df9063a 0x18d405b822f10fa 0xc42004c88900ae 0x464072807982aa))) (q (q (w 0xac22c8ad71106 0x15c1a880091122 0x2605b822f1112 0x3c1cf819d0b3d) (w 0x41c05b80cb1126 0xfea02bc417062e 0x3bcc05cc893016a 0x21f405387e91316)) (q (w 0x5b4443888f0612 0x29e20b8317020e 0xdf44fa84d5055d 0x16340cf888303ae) (w 0xcac1cf83e30882 0x30e20b831702da 0x15c60a80111101 0x46c061887d014e))))) (q (q (q (q (w 0xc5c44783510612 0x16b2008c88d082e 0x162407e850709aa 0xe740088891049a) (w 0x105c18b832b06fa 0x461f1844102da 0x4ac069847914dd 0xc2466380ab0a0e)) (q (w 0x38405b83e30882 0x373420b8317020e 0xc7c14f88931122 0x5b444380110362) (w 0x15e14f82fc8023 0x39c095808b1721 0xc8c554850d110e 0x22142af839d0732))) (q (q (w 0xa7c448888f0022 0x42404b40a789aa 0xc941f5843906ba 0x442fc84d5014e) (w 0x29e05b829f1122 0x15e06680571125 0x15e02b8421014d 0x280c03385b101b5)) (q (w 0x5bc2fe8b0d0a9a 0x20ac01e8107088a 0x155c597405780ae 0x41c2c1887d0066) (w 0x15c2b68011110a 0x212409c829f1122 0x14ac030808d1022 0x10e402b856d020e)))) (q (q (q (w 0x220a030c32301c2 0xa7c4488061079a 0xe9c032837a80c3 0x19605c83f71b82) (w 0xe01280031101 0x22041dd80af10c5 0x224c00783a71e76 0xfdc03288830006)) (q (w 0x39dc1ad83a9066e 0x1fbc363898b0ec6 0x18141c287f10fd2 0xcc0308887064a) (w 0x14ac43e8107111e 0x15c2ab85830ada 0x13c4184829f1122 0x141a007c011110a))) (q (q (w 0x224424f84390352 0xca4193863500a6 0x96008800f048a 0x35460983cd1121) (w 0x42c4418021023a 0x5458e80030426 0xfcc21c80251126 0x440078329064e)) (q (w 0x162c2de400f882e 0x5c08385ad0012 0xdf4440830d001e 0x34449839f0732) (w 0x46328800f1112 0x19c444881930c41 0x222400688930022 0x1d7c14b4011801e)))))))) (q (q (q (q (q (q (q (w 0xd4c43e855b03a6 0x177c0ba844f0c9e 0xe74184867f1122 0xf40088895111a) (w 0x344498883006a 0x222418e8323110a 0x17bc1454015801e 0xccc72586051122)) (q (w 0x2407f888f0ab6 0xd2401e80151102 0x2214006889306fa 0x22340078889063a) (w 0x5600888950646 0xccc2c586e51121 0x7ec44785c30ab6 0x3c444800907a6))) (q (q (w 0x960af8cca8043 0x844408b590166 0x5417180471056 0x344498011112a) (w 0xe7c1918885111a 0x22241ce831d0732 0x6444244011801e 0x7c020829500ba)) (q (w 0x17040da82030b56 0xd4419385830316 0x220400481fb0022 0xb8c01280b316b2) (w 0x20ac0018893001e 0x37e40d34015808e 0x22040048015110a 0x11c059882b16b2)))) (q (q (q (w 0xb8c008800f004a 0xe5a00ac0031126 0x318c2d5850f05e6 0x54201812509b2) (w 0x6d200ac0030022 0x2402081fb0b06 0x3b40838881016e 0xfa41c18327044e)) (q (w 0x3c00a83d707c6 0x5600188930022 0x220433881dd1121 0x1040da80218012) (w 0x16ec6a68107016e 0x224c0078e510b62 0xc9c00a88950006 0xd61f4801107c6))) (q (q (w 0xd4020c57f0619 0x224c00883e3064e 0xd600a88950006 0x3c00180211125) (w 0xaa4136830c8043 0xc44980410042 0x280c0ed81248043 0x11440b785110a1e)) (q (w 0x104010882b020e 0x5444a80031126 0xac1864021806a 0x2254010832706a2) (w 0x440018893002a 0x2242010c621002b 0x542038155012e 0x1ffc7744035889a))))) (q (q (q (q (w 0x113400880351b6a 0x225401080ac806b 0x3c4448327006a 0x33427140118022) (w 0x4400a88830afe 0xd600682e68043 0x222401a80211121 0x25f2010c015001e)) (q (w 0x224201ac57f0bde 0x8444a803503e2 0x222400a88830022 0x244404011801e) (w 0xd44152800b0bea 0x15fc2ee8aa9064a 0x224400b81070702 0x222400888870202))) (q (q (w 0x1ac1b84009801e 0x170c1a785110402 0xe741cf802b0016 0xf8c22c858906fa) (w 0x24194832b06a2 0x221c0808891002e 0x2600788890022 0x16f42d6894f0759)) (q (w 0x5c2c480091116 0xf741a8802b1106 0xe7c1ce837d0652 0x2404e400b8656) (w 0x3e0058891110e 0x22544498e750241 0x1a0c33b867d1106 0x3c18b81070236)))) (q (q (q (w 0xcac1ce800b1122 0x222c18488870652 0x1eac43e400b8012 0x504144821d0af2) (w 0x3e18481ff1b3e 0x2c008c389179d 0x224c004888b1112 0xbe4258811a802b)) (q (w 0x19f400a40218aae 0x220a00ac0091116 0x22040e780358d02 0x222c6b6887d0416) (w 0x5c447843d0012 0x54448800b0bbe 0x1bd400e40419112 0x16b43d580330b7e))) (q (q (w 0xdf414480d510fa 0x2fa45ca8d9f0b16 0x32bc4428327048a 0x224c12683891826) (w 0xfac44683090082 0x224421e85df002e 0x76444800b002a 0x1574020cd6d10f9)) (q (w 0x224400b888f003a 0x2224005888d002a 0x20ac2bc81f2802b 0x212200ec107007a) (w 0x5ac449810f012a 0xa2403a8811001e 0x21f47328e110d66 0x1fbc34f8763003a)))))) (q (q (q (q (q (w 0xe8430287f10fd2 0x221419382f9073a 0x6bc18b82031122 0xf408381510376) (w 0xc2444480151056 0x2c44680091116 0x560ef8890801f 0x24445882b035e)) (q (w 0xac00a4047801e 0xd4400780091116 0x3c0068bd4802b 0x14e00a80091116) (w 0x177c22981550395 0x5444180531122 0x3c004888b0016 0x31c140809e802b))) (q (q (w 0x22043dd85f5038e 0x223c14b80890ebe 0x223418480170bbe 0x2dc00784170016) (w 0x19f44484053808e 0x2214006889300a6 0x3c004888b002a 0x240ef888a802b)) (q (w 0x355444a4053801e 0x2044017867b110a 0x6d41ac81fd1106 0x11c004888b003e) (w 0x21f42c5800b0bbe 0x15e0298891002a 0x17bc19a848f1109 0x2c023800f112a)))) (q (q (q (w 0x14c4488017111e 0xdf4157400f80ae 0x162c193824517d2 0x224400b801510fa) (w 0x4fa02bc65100a6 0x222c02b83510056 0x15e02988910012 0x9b44418147001d)) (q (w 0x177c02b8895051a 0x5443e80531122 0x11c00580091116 0x224c004832e8017) (w 0x3e0058557019a 0x224c00ac00900e5 0x11e2ab800b019a 0xd44029c02b0069))) (q (q (w 0x244458057864a 0x177455480cd1126 0x155c00580471122 0x21f4103803480bb) (w 0x1746fc88850ac6 0x3c23180471122 0x222c2ab80cd1126 0x3e00585170012)) (q (w 0x81c440808910f9 0x2224340888303ba 0x222c6fc88851482 0x224c00b888f0012) (w 0x15c005857f019a 0x17740668aa91126 0x2c004888b0afe 0x51c6378882806b))))) (q (q (q (q (w 0x2d4138820d1092 0x41c442887d073a 0x6c43138597041e 0x222c184889305fe) (w 0x221c005800f0012 0x222c33e80351122 0x2e01a88910012 0x3e01a80151121)) (q (w 0x3c449801102c5 0x2244004888b0016 0x8344484009806a 0x7545dd822300ea) (w 0x17941f9803301a2 0x3774445815b028e 0x223401e84171106 0x7d2005c00916ce))) (q (q (w 0x224408986011a5a 0x2214065824d1102 0x3774445815b0016 0x157401e80b7082e) (w 0x245b3888d10fa 0x2214010800a801f 0x223c00b83171122 0x2d9c0b18417001e)) (q (w 0x11f2005c87d0012 0xf4441800f838a 0x47c07081a28023 0x8d442484a90296) (w 0x224400b85f30886 0x1640ad888b0022 0x245b3888d110a 0x46444803d1106)))) (q (q (q (w 0x129467081270409 0x59c08283831092 0x2d9c446844107b6 0xf9c12688910012) (w 0x220c01e81111022 0x1fc4363869f0126 0x2204448855d0c0a 0xc5c065824d111e)) (q (w 0xe0405a88890022 0x223443e800b110e 0x220c449800916ce 0xe0a005c03d016e) (w 0xda400f8341042a 0x11041f18ad5020a 0x224401086831116 0x245b3858d049a))) (q (q (w 0x220c005800f082e 0x3da007c03d1126 0x166c07c8647095e 0x225431680a50706) (w 0xce40fb888b027e 0x176c2f9858b0716 0x2c449800f1122 0x3ba005c89302c6)) (q (w 0xc445800f896e 0x2242008c8930016 0x3040a786c5171e 0x3c400480830142) (w 0x56c43e8033016e 0x245b3800d1112 0xc445813d10fa 0xecc06b8880802b))))))) (q (q (q (q (q (q (w 0x2244447800d02b6 0x54442802b0aee 0xc445800916ce 0xd62ab887d0ca2) (w 0x10fc44081e71561 0x5ec44881630036 0xd44158151035e 0x245b3888d0aae)) (q (w 0xe0a00dc87d0bca 0x58c21f82c90632 0xd6004882b020e 0x5405089bf1109) (w 0x159c006816302b6 0x222c0048b67111a 0x3c443e85e50006 0x15a400a400d816e))) (q (q (w 0x3600688910056 0x223400d8141006a 0x7fc43e800916ce 0x2de42298890802b) (w 0x16a41e0888f00da 0x3794448404787b2 0x11c2e085570c1e 0x1d404d838307b2)) (q (w 0x7e4317817b0b22 0x7440b28185050e 0xac44e781cd02ba 0x7fc00a884903aa) (w 0x221c0048b67111a 0x65c1d8401590fa 0x164403a809b1056 0x7540ae81d1030a)))) (q (q (q (w 0x22342ab801b1092 0xc445800916ce 0x54408887d110e 0x15a401588908037) (w 0x1b042c8814903da 0x28420280c103a2 0x12b40c2404780ea 0x2d9c006888c80af)) (q (w 0x7e2006c87d0012 0xac40ae8057008e 0xb4006884903aa 0x2d9c446882b028a) (w 0x221c001888b0012 0x10fc205400d90fa 0xd4255816307d6 0x204400d800d016e))) (q (q (w 0x221c2f28011002a 0x3600588930012 0x224418b81e11109 0x33c0d78107003a) (w 0x245b3888d016e 0xac02c833a8023 0x21f200ac6771122 0x444158015001e)) (q (w 0x2d9c446800d0702 0x2c001888b0012 0x845c8400d9126 0x4dc05a800916ce) (w 0x2d0c43180031116 0x16408b40039112 0x12dc19c887d0706 0xc44885db0056))))) (q (q (q (q (w 0x2940048b67111a 0x2242001c8890bf2 0x41c0d78d450052 0xe04001400f9056) (w 0x2c0068895001e 0xe240b140039126 0x3444a8003110e 0x163443e40039126)) (q (w 0x360ad888a8017 0x122007c3e90331 0xfa40e0401187c2 0xe042ad8374802b) (w 0x160c43e401b861e 0xb62bc887c803b 0x21f201ac25b10f9 0x94c43e404784da))) (q (q (w 0x15e07a887c8093 0x21f2009c01310f9 0x66c01f405d8366 0x10e0cd8042807f) (w 0xa030c19b0225 0x19fc00140658cfa 0xa035c89100cf 0x39c299406d8ce2)) (q (w 0x25634080028127 0x3bca04bc67f1121 0xb402e409b819e 0x1c12c810703de) (w 0x1944454007816e 0xf4097800680bb 0x37e44424007816e 0x2762b3856b111a)))) (q (q (q (w 0x41a04fcef30005 0x242f485330ada 0x1ec05440a5816e 0x1c04e86050fe2) (w 0x212404f80a5111a 0x1cc001800901c6 0x1ee001809b0006 0x27a049c01d0125)) (q (w 0x16c40a9409b819e 0x5bc2988d070b32 0xf4699856d05be 0x4044448445020e) (w 0x2444680651116 0xf603d8887016e 0xc3c65f803b0fd1 0xc0838249110a))) (q (q (w 0x159c44380b70012 0x4444809b02f6 0x1cc03d803d0a2e 0x2242000c0070006) (w 0x605b8001029a 0x1a04445823d0621 0xc01585891106 0x18144484007910a)) (q (w 0x1e4e687e9000e 0x2244302818916f1 0x87c14c88830056 0x16401b8881000e) (w 0x22c001855d02f6 0x242003c0011056 0x220433e888b02ae 0x1fc436388830006)))))) (q (q (q (q (q (w 0xde000882b0c0a 0x1c9c01b82031b2d 0x22442b086050fe2 0x7d201dc0030532) (w 0x180417180611732 0x1f6c1018881006e 0x12f4448803b0ac2 0x22c0048007111a)) (q (w 0xa003c0011056 0x223c00b88910046 0x9245dc81c88047 0x18d40048059110a) (w 0x223c00b88910006 0xde000882b000e 0x1c01b80231119 0x3840148668800f))) (q (q (w 0x19c4441888b112a 0x2244001867f0cfa 0x14c42e785dd0b32 0x2400e85150a66) (w 0x105c0104023800e 0xde01186050043 0xee0c485211ce9 0x222c44280ab1b99)) (q (w 0x148c424867d061e 0x1f43dd803b000a 0xc01080370fd2 0x8c44680011056) (w 0x13c0f5835e800b 0x1e0c06287bd003e 0xc3c7358c430ebe 0x4bc01580470ab6)))) (q (q (q (w 0xc34084851106 0x5cc000882b0116 0x93a01bc017111e 0x1b1402a80630256) (w 0x32b4431871b09ae 0x220414c8203021a 0x186402380351106 0xc01b888b0886)) (q (w 0x2234000882b0116 0x224400381730046 0x1044434005800a 0x29044434007800a) (w 0x6340df4023800a 0x3ac44181cf1102 0x8c2c488850066 0x1c25e888d02f6))) (q (q (w 0x1d405081611116 0x10f42ef814f111e 0x20ac0048003002e 0x1444383eb0002) (w 0x8e0168044800f 0xb600380651121 0x224201bc00700d5 0x1c201dc00700da)) (q (w 0x1354580808d0142 0x4004803b112a 0x220c00288870872 0xee016888b006e) (w 0x17e426a810906b9 0x373421c816d07d6 0x222c01b88830076 0x40028887005a))))) (q (q (q (q (w 0x1600388910006 0x4cc4318ddf1b99 0x17a44468565071e 0x102c44885cd0b9e) (w 0x1d40ec802f02c2 0x84c1db88851022 0x5a46a8817d081a 0x441580090946)) (q (w 0xcfc43140078006 0x2224338889509ba 0x441584b5000a 0x2240b9402d8006) (w 0x223c2ea88810c22 0x177c600802b0326 0x224201bc009002e 0x2844248037005a))) (q (q (w 0x144448001000e 0x143c0f28810800f 0x1f6c09581390abe 0x223c440820306c2) (w 0x19c444a8b010c4a 0xdc04182a31122 0x234050884900e2 0x20ac0048003000e)) (q (w 0x1e00288890002 0x2214446817b0301 0x184419a857f02e6 0x22442ef8c010baa) (w 0xc05088490cfe 0x220c000882b0012 0x74c169402d800e 0x15fc0b98885111a)))) (q (q (q (w 0x175430883350aae 0x5c2ef8161111e 0xc14c80051112 0xb425180071106) (w 0x1c44180970012 0x12418240078006 0x22040bd82d5025e 0x2202016cc4f043e)) (q (w 0xde15c82d5129a 0xc0c0f4828f025d 0x20ac2b2802d0512 0xdc34f86fb0002) (w 0x9444a402d8e4e 0x14d42db80378ce2 0xb444685e90a66 0x220c0af80030012))) (q (q (w 0x2214227889100ce 0x223a01dc007089a 0x157c26e82d9176e 0x1fc43388605112a) (w 0x19c44180030076 0x1134442844f1122 0x1fc302403b800e 0x167a01ec0030ce2)) (q (w 0xb2c2e085bf003a 0x4409783e9001e 0x4cc00f80331022 0x315405d80bd1092) (w 0x218c01e87f10d8e 0x18d403388830076 0x224422688850006 0x44158007089e))))))))) (q (q (q (q (q (q (w 0x204462083aa8023 0x2224000882b07aa 0x373200ec565000a 0xa01dc00303c6) (w 0xf5c1674037806e 0x218c01d804b006e 0x1d4442888d003a 0x20ac00880831092)) (q (w 0xf43f389390002 0x1c226844f1122 0x16dc172888e803b 0x17a42998535032a) (w 0x1f9c0918939003a 0x2224004803d02d2 0x22442268885000a 0x20c4248007089e))) (q (q (w 0x3bcc000882b0022 0x1c22788910006 0x22342c8808e8023 0x171c01686250c86) (w 0x10d405f88631102 0x1b1c34f87fd18aa 0x225401e87f10fd2 0xa8c33f86711106)) (q (w 0x128c28088490106 0x224400884790a0a 0x1c226844f110a 0xc000882b0012) (w 0xa008c05d000f 0x11c613401d8ce6 0x95c121402d82e6 0x24bc04488811682)))) (q (q (q (w 0x7444a85ef005a 0x5c015888f06a2 0x20ac44180111122 0x222c00288890002) (w 0x222c0018681000e 0x6c4464007800e 0x1444481dd0023 0x5c4478007110e)) (q (w 0x9c0d6401b8056 0xccc00d888114fa 0x222409780470056 0x1c443808b000a) (w 0x5c44780011056 0x221416e88948037 0x50c19982c31022 0xd840d6805110c6))) (q (q (w 0x5c447808b021a 0x222c14c80051112 0x20ac00388870d02 0x399a00ec0030002) (w 0x2b5c4468885031e 0x22042fa8035183e 0x220c340888b003a 0xc00b888f0036)) (q (w 0x222400388870116 0x6e000882b000a 0x221c00281bd1111 0x2ffc00a401d800e) (w 0xdcc6828369002b 0x222c40883e308b2 0x162444186810102 0x5ec2ae88850056))))) (q (q (q (q (w 0x223c25e888d00b2 0x7444880170036 0x1400388870116 0x441580090006) (w 0xda400a803e800b 0x116400983731a0a 0x242c48ad707c6 0x1e00b80050002)) (q (w 0x17d40638c1f0021 0x221400280891102 0x5c4478417000e 0x540498010802b) (w 0x140048007110a 0x4620b8017111e 0x4c4cb81a51129 0x222c00280e502e6))) (q (q (w 0x15fc03b40158022 0x2241b38881111a 0x41a88461002a 0x105c00b888f000a) (w 0x44445848507e6 0x4444580530006 0x265c0ac40118006 0x39400181730026)) (q (w 0x1e44414015800a 0x224442802b08a6 0x140728003002a 0x444438017111e) (w 0x5cc0098618802b 0x113c00388850112 0x223c00280151116 0x444438417002e)))) (q (q (q (w 0xdac04a888a800f 0x4444380c70bea 0x4600280071102 0x105c00882811105) (w 0x22042fa8005018e 0x1e4488001000e 0x3940b980130c25 0x1c44485f3000a)) (q (w 0x15fc29940119122 0x1444880e50012 0x31c4d7800c8027 0x441580e51112) (w 0x4c0088007000a 0x35cc431400d9122 0x4ac0a181351022 0x222c0c188830886))) (q (q (w 0x20ac009801102b6 0x224400388890002 0x22140198357000a 0x222c0c181ab1106) (w 0x34440815b031a 0x44009888d0aba 0x5c44780071112 0x14000882b1122)) (q (w 0x33a404c8382800f 0xff4220888f0162 0x17e426a8c630492 0x19c44418895022a) (w 0x20ac0048b2f0cfe 0x8bc00180050002 0x20aa006c2b9000e 0x3600680011202)))))) (q (q (q (q (q (w 0x2cba008c06d000d 0x1c000882b0abe 0x169c074866a8027 0x225426a8013111e) (w 0x2cba009c0070022 0x223c0c680930042 0x3400988850492 0x14000882b0012)) (q (w 0x36457c400d800e 0x19c444a867f1106 0x180400380050006 0x2e42006c00d1102) (w 0xdcc0b4855701a6 0xf8c2208c49110e 0x20ac004888502da 0x220c006801f0002))) (q (q (w 0x19c444a84d50cfe 0xc12009c0070006 0x4bc40881710052 0x4c019802f00ae) (w 0x19fc3388883112a 0x44158003001a 0x3732006c007000a 0x1c00183010052)) (q (w 0x21244e3817e8027 0x262c00980190146 0x20ac00186050fd2 0xfcc006812b0002) (w 0x4e003800501be 0x6442480850179 0x441580570066 0x37c30287f10d8e)))) (q (q (q (w 0x560098007000a 0x1bc02f83a50099 0x204426b83e903fe 0x2124096813910c6) (w 0x10c006812b1056 0x14000835100ae 0x11e41fc40178026 0xc4c2db8075194e)) (q (w 0x6607385330a6a 0xf14653847907ed 0x1fa44c5830f169a 0x6e30287ef0ec6) (w 0x2400d80191119 0x262c02b80011056 0x1406f86050fd2 0x5c00a8013000e))) (q (q (w 0x4e00380030352 0xc00981c31109 0x3bcc006812b000e 0x2042009c003000e) (w 0x4e444188630556 0x21c424813b025a 0x3400988870872 0x1cc00280011056)) (q (w 0x1a006c003000e 0x34444800302f2 0x4600880228027 0x1c04e8559111e) (w 0x61a00ac013110e 0x5430287e70022 0x46003800d1112 0xcb4039844d1db9))))) (q (q (q (q (w 0x2c00988870012 0x1c0018011110a 0x222400a86051c96 0xa02005c007001a) (w 0x220c44a80d90bf6 0xc440867f0ce2 0x3400380050002 0x3c03480428023)) (q (w 0x16c185881102e2 0xe0c1ef802510c6 0xe40148c63024a 0x221c01880011056) (w 0x19fc44180050026 0x19c444a867d1116 0x1b1c000c0070006 0x2c00a86050fe2))) (q (q (w 0x8e2007c007111a 0x6345948dcb0372 0x225400785f7111e 0x1f0c3f887270ce2) (w 0xc00a86050fce 0x44446800b000e 0x2005c00d1112 0x1b1c33888950bf6)) (q (w 0x221c04e86050fe2 0x2c04980030026 0x60038009000a 0x220404486fd111d) (w 0x37e404988850002 0x4c44380310016 0x24002800d1112 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h41 h44 h58 h59 h64 h81 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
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
  have good : Claims4 f s1885779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1229 u86 86) u87 87),Z2144,(R u121 Z3041 121)⟩,⟨⟨Z469,(R u81 Z3986 81),Z469,Z469⟩,(R u21 Z1461 21),Z2336,(R u64 Z3280 64)⟩,⟨⟨Z696,Z4122,Z696,Z696⟩,(R Z1655 u128 128),Z2462,Z3521⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),(R u120 Z2685 120),Z3710⟩⟩,⟨⟨⟨Z149,Z3911,Z149,Z149⟩,Z1326,Z2197,(R u57 Z3111 57)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4024,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1518,Z2367,Z3341⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,Z1752,Z2560,Z3574⟩,⟨Z995,(R u101 Z1938 101),Z2806,Z3753⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3937,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1388 u83 83) u89 89),Z2254,Z3178⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4049,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1559,Z2394,Z3433⟩,⟨Z792,Z1796,(R Z2615 u59 59),Z3618⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R (R u120 Z2910 120) u128 128),Z3783⟩⟩,⟨⟨⟨Z373,Z3960,Z373,Z373⟩,Z1432,Z2271,(R Z3237 u59 59)⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,(R (R Z1603 u87 87) u93 93),Z2421,Z3489⟩,⟨Z815,Z1845,Z2656,Z3656⟩,⟨(R u21 Z1142 21),(R u120 Z2053 120),(R u121 Z2976 121),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3892,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1248 57),Z2161,Z3088⟩,⟨⟨Z474,(R u81 Z3998 81),Z474,Z474⟩,Z1500,Z2346,Z3318⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,Z1712,Z2483,Z3531⟩,⟨Z943,(R u37 Z1907 37),(R u120 Z2690 120),Z3716⟩⟩,⟨⟨⟨Z156,Z3919,Z156,Z156⟩,(R (R Z1338 u82 82) u89 89),Z2209,(R u57 Z3124 57)⟩,⟨⟨Z544,Z4031,Z544,Z544⟩,Z1523,Z2371,Z3372⟩,⟨⟨Z775,Z4167,Z775,Z775⟩,(R (R Z1762 u66 66) u97 97),(R Z2567 u58 58),Z3589⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),(R u120 Z2838 120),Z3757⟩⟩,⟨⟨⟨Z288,(R u81 Z3942 81),Z288,Z288⟩,(R (R Z1393 u83 83) u89 89),Z2258,(R Z3206 u128 128)⟩,⟨⟨Z598,Z4055,Z598,Z598⟩,Z1565,Z2401,Z3443⟩,⟨Z800,(R (R Z1813 u67 67) u97 97),Z2626,Z3635⟩,⟨(R u21 Z1080 21),Z2022,(R u57 Z2927 57),Z3791⟩⟩,⟨⟨⟨Z385,Z3965,Z385,Z385⟩,Z1436,(R u37 Z2278 37),(R Z3260 u128 128)⟩,⟨⟨(R Z644 u5 5),Z4104,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u64 Z1615 64),Z2427,Z3500⟩,⟨Z819,Z1865,Z2663,Z3665⟩,⟨Z1182,(R u120 Z2057 120),(R u121 Z2980 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u81 Z3899 81),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1294,Z2167,(R Z3099 u128 128)⟩,⟨⟨Z478,(R u81 Z4012 81),Z478,Z478⟩,Z1507,Z2354,Z3323⟩,⟨⟨Z724,Z4133,Z724,Z724⟩,Z1727,(R Z2487 u128 128),Z3560⟩,⟨Z954,(R u37 Z1912 37),Z2753,Z3724⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,Z1352,Z2219,(R u121 Z3143 121)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4035,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1542,Z2377,Z3390⟩,⟨Z780,Z1771,(R (R Z2590 u82 82) u113 113),Z3604⟩,⟨(R (R Z1036 u82 82) u83 83),(R u37 Z1972 37),(R u120 Z2888 120),Z3767⟩⟩,⟨⟨⟨Z309,Z3946,Z309,Z309⟩,Z1424,Z2262,Z3211⟩,⟨⟨Z612,Z4063,Z612,Z612⟩,Z1572,Z2411,Z3458⟩,⟨Z806,Z1818,(R (R Z2644 u83 83) u113 113),Z3642⟩,⟨(R u21 Z1084 21),(R Z2036 u56 56),(R u121 Z2933 121),Z3817⟩⟩,⟨⟨⟨(R u1 Z414 1),Z3971,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1440,(R u101 Z2307 101),(R u64 Z3265 64)⟩,⟨⟨Z671,Z4111,Z671,Z671⟩,Z1638,Z2435,Z3506⟩,⟨Z823,Z1869,Z2676,Z3675⟩,⟨Z1193,(R (R Z2112 u73 73) u97 97),(R u121 Z3027 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3103 u128 128)⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,Z1513,Z2361,Z3331⟩,⟨⟨(R Z747 u11 11),Z4140,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1732,Z2545,Z3568⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),(R u120 Z2791 120),Z3747⟩⟩,⟨⟨⟨Z185,Z3930,Z185,Z185⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2250,Z3168⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4042,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1553,Z2387,Z3413⟩,⟨Z788,Z1782,Z2597,Z3612⟩,⟨(R Z1040 u83 83),(R u101 Z1995 101),(R u120 Z2898 120),Z3775⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z3952,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1428,Z2266,(R u64 Z3221 64)⟩,⟨⟨Z616,Z4069,Z616,Z616⟩,Z1589,Z2416,Z3470⟩,⟨Z810,(R Z1839 u44 44),Z2649,Z3649⟩,⟨(R u21 Z1130 21),(R u120 Z2047 120),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3825⟩⟩,⟨⟨⟨Z462,Z3979,Z462,Z462⟩,Z1446,Z2329,(R u64 Z3271 64)⟩,⟨⟨Z687,Z4115,Z687,Z687⟩,Z1646,(R u64 Z2445 64),Z3514⟩,⟨Z897,(R u37 Z1879 37),(R u120 Z2680 120),Z3692⟩,⟨(R Z1206 u56 56),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z3037 121),Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1239 57),Z2154,Z3052⟩,⟨⟨Z471,(R u81 Z3988 81),Z471,Z471⟩,(R u21 Z1462 21),Z2340,(R u64 Z3283 64)⟩,⟨⟨Z697,Z4123,Z697,Z697⟩,(R Z1656 u128 128),Z2465,Z3522⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2686 120),Z3712⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,(R (R Z1335 u82 82) u89 89),Z2201,(R u57 Z3112 57)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4025,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1519,Z2368,Z3351⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1755,(R Z2562 u58 58),Z3577⟩,⟨Z999,(R u101 Z1939 101),Z2823,Z3754⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3938,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1389 u83 83) u89 89),Z2255,(R Z3183 u58 58)⟩,⟨⟨Z592,Z4050,Z592,Z592⟩,Z1560,Z2395,Z3436⟩,⟨Z794,Z1797,(R Z2616 u59 59),Z3619⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,(R (R u120 Z2911 120) u128 128),Z3784⟩⟩,⟨⟨⟨Z375,(R u81 Z3962 81),Z375,Z375⟩,Z1433,Z2272,Z3253⟩,⟨⟨(R Z640 u5 5),Z4077,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1606,Z2424,Z3491⟩,⟨Z816,Z1853,Z2657,Z3658⟩,⟨(R u21 Z1143 21),(R u120 Z2054 120),(R u121 Z2977 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1251 57),Z2164,Z3093⟩,⟨⟨Z475,(R u81 Z4000 81),Z475,Z475⟩,Z1501,Z2347,Z3319⟩,⟨⟨Z709,Z4130,Z709,Z709⟩,Z1723,(R Z2484 u128 128),Z3543⟩,⟨Z944,(R u37 Z1908 37),(R u120 Z2691 120),Z3718⟩⟩,⟨⟨⟨Z157,(R u81 Z3921 81),Z157,Z157⟩,(R (R Z1339 u82 82) u89 89),Z2213,(R Z3129 u53 53)⟩,⟨⟨Z545,Z4032,Z545,Z545⟩,Z1524,Z2372,Z3375⟩,⟨Z777,(R (R Z1763 u66 66) u97 97),Z2579,Z3598⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),(R u120 Z2840 120),Z3763⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3943,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1421,Z2259,(R Z3207 u128 128)⟩,⟨⟨Z603,Z4056,Z603,Z603⟩,Z1566,Z2402,Z3446⟩,⟨Z801,(R (R Z1814 u67 67) u97 97),(R Z2641 u113 113),Z3637⟩,⟨(R u21 Z1081 21),Z2029,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3792⟩⟩,⟨⟨⟨Z396,Z3966,Z396,Z396⟩,Z1437,(R u37 Z2284 37),(R Z3261 u128 128)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,(R u64 Z1616 64),Z2428,Z3501⟩,⟨Z820,Z1866,Z2667,Z3666⟩,⟨Z1187,(R u121 Z2093 121),(R u121 Z2981 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1296,Z2168,(R Z3100 u128 128)⟩,⟨⟨Z479,(R u81 Z4014 81),Z479,Z479⟩,Z1510,Z2356,Z3325⟩,⟨⟨Z734,Z4134,Z734,Z734⟩,Z1728,(R u57 Z2490 57),Z3563⟩,⟨Z956,(R u37 Z1913 37),Z2771,Z3742⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,(R (R Z1363 u28 28) u59 59),Z2220,(R (R Z3155 u93 93) u117 117)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4038,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1545,Z2380,Z3399⟩,⟨Z782,Z1773,(R (R Z2591 u82 82) u113 113),Z3608⟩,⟨(R (R Z1037 u82 82) u83 83),(R u37 Z1973 37),(R u120 Z2889 120),Z3769⟩⟩,⟨⟨⟨Z317,Z3949,Z317,Z317⟩,Z1425,Z2263,(R u64 Z3214 64)⟩,⟨⟨Z613,Z4064,Z613,Z613⟩,Z1577,Z2413,Z3465⟩,⟨Z807,Z1819,(R Z2645 u83 83),Z3644⟩,⟨(R u21 Z1085 21),Z2042,(R u121 Z2935 121),Z3820⟩⟩,⟨⟨⟨(R (R Z429 u11 11) u41 41),Z3972,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,Z1441,(R u101 Z2313 101),(R u64 Z3267 64)⟩,⟨⟨Z677,Z4112,Z677,Z677⟩,Z1640,(R u64 Z2438 64),Z3508⟩,⟨Z824,Z1870,Z2677,Z3689⟩,⟨Z1194,Z2117,(R u121 Z3028 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),(R Z3104 u128 128)⟩,⟨⟨Z498,Z4019,Z498,Z498⟩,Z1514,Z2362,Z3335⟩,⟨⟨(R Z749 u11 11),Z4141,(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1735 u33 33),Z2547,Z3569⟩,⟨Z989,(R u101 Z1933 101),(R u120 Z2793 120),Z3749⟩⟩,⟨⟨⟨Z186,Z3931,Z186,Z186⟩,(R (R Z1367 u11 11) u59 59),Z2251,(R u64 Z3172 64)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4043,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1554,Z2388,Z3415⟩,⟨Z789,Z1785,Z2598,Z3613⟩,⟨(R Z1041 u82 82),(R u101 Z1996 101),(R u120 Z2901 120),Z3776⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z3953,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,Z1429,Z2267,Z3225⟩,⟨⟨Z617,Z4070,Z617,Z617⟩,Z1598,Z2417,Z3471⟩,⟨Z811,(R Z1842 u44 44),Z2650,Z3651⟩,⟨(R u21 Z1131 21),Z2048,(R u121 Z2973 121),Z3830⟩⟩,⟨⟨⟨Z463,Z3980,Z463,Z463⟩,(R u21 Z1449 21),Z2330,(R u64 Z3274 64)⟩,⟨⟨Z688,Z4116,Z688,Z688⟩,Z1649,(R u64 Z2449 64),Z3515⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2681,Z3696⟩,⟨(R u120 Z1226 120),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3038 121),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 Z1242 57),Z2156,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z472,(R u81 Z3994 81),Z472,Z472⟩,(R u21 Z1464 21),Z2341,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,(R Z1657 u128 128),Z2474,Z3524⟩,⟨Z941,Z1905,Z2687,Z3713⟩⟩,⟨⟨⟨Z151,Z3917,Z151,Z151⟩,(R (R Z1336 u82 82) u89 89),Z2203,(R u57 Z3117 57)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4026,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1520,Z2369,Z3353⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,(R (R Z1760 u66 66) u97 97),(R Z2563 u58 58),Z3578⟩,⟨Z1001,(R u101 Z1940 101),(R (R Z2830 u53 53) u56 56),Z3755⟩⟩,⟨⟨⟨Z262,Z3939,Z262,Z262⟩,(R Z1390 u89 89),Z2256,Z3204⟩,⟨⟨Z594,Z4053,Z594,Z594⟩,Z1561,Z2399,Z3437⟩,⟨Z795,Z1799,(R Z2618 u59 59),Z3620⟩,⟨(R u21 Z1077 21),Z2011,(R u57 Z2923 57),Z3786⟩⟩,⟨⟨⟨Z376,Z3963,Z376,Z376⟩,Z1434,Z2273,(R Z3258 u128 128)⟩,⟨⟨(R Z642 u5 5),Z4078,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1609,Z2425,Z3495⟩,⟨Z817,Z1854,Z2661,Z3661⟩,⟨(R u21 Z1144 21),Z2055,(R u121 Z2978 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1256 u17 17),Z2165,Z3094⟩,⟨⟨Z476,(R u81 Z4002 81),Z476,Z476⟩,Z1503,Z2348,Z3321⟩,⟨⟨Z719,Z4131,Z719,Z719⟩,Z1724,(R Z2485 u128 128),Z3545⟩,⟨Z945,(R u37 Z1910 37),(R u120 Z2692 120),Z3721⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R Z1340 u82 82),Z2217,(R u121 Z3132 121)⟩,⟨⟨Z548,Z4033,Z548,Z548⟩,Z1538,Z2374,Z3384⟩,⟨Z778,Z1765,(R Z2588 u113 113),Z3601⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),(R (R Z2858 u87 87) u117 117),Z3764⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3944,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1422,Z2260,(R Z3208 u128 128)⟩,⟨⟨Z604,Z4057,Z604,Z604⟩,Z1570,Z2406,Z3449⟩,⟨Z803,(R (R Z1815 u67 67) u97 97),(R (R Z2642 u83 83) u113 113),Z3639⟩,⟨(R u21 Z1082 21),(R Z2032 u56 56),(R u121 Z2930 121),Z3810⟩⟩,⟨⟨⟨Z404,Z3969,Z404,Z404⟩,Z1438,(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z4106,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,(R u64 Z1626 64),Z2430,Z3503⟩,⟨Z821,Z1867,(R u120 Z2674 120),Z3668⟩,⟨Z1188,(R u121 Z2096 121),(R u121 Z2982 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1305,Z2169,(R Z3101 u128 128)⟩,⟨⟨Z480,(R u81 Z4016 81),Z480,Z480⟩,Z1511,Z2358,Z3327⟩,⟨⟨Z744,Z4138,Z744,Z744⟩,Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3564⟩,⟨(R Z957 u17 17),(R u37 Z1914 37),(R (R Z2777 u53 53) u56 56),Z3745⟩⟩,⟨⟨⟨Z163,Z3928,Z163,Z163⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2221,Z3158⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4040,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1547 u86 86) u93 93),Z2382,Z3408⟩,⟨Z783,Z1774,(R (R Z2592 u82 82) u113 113),Z3609⟩,⟨(R (R Z1038 u82 82) u83 83),(R u101 Z1985 101),(R u120 Z2892 120),Z3773⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3950,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1426,Z2264,(R u64 Z3219 64)⟩,⟨⟨Z614,Z4067,Z614,Z614⟩,Z1585,Z2414,Z3467⟩,⟨Z808,Z1822,(R (R Z2646 u83 83) u113 113),Z3645⟩,⟨(R u21 Z1086 21),(R u120 Z2043 120),(R u121 Z2937 121),Z3821⟩⟩,⟨⟨⟨Z459,Z3973,Z459,Z459⟩,Z1444,(R u101 Z2320 101),(R u64 Z3268 64)⟩,⟨⟨Z681,Z4113,Z681,Z681⟩,Z1643,Z2439,Z3509⟩,⟨Z894,(R u37 Z1873 37),(R u120 Z2678 120),Z3690⟩,⟨Z1196,Z2135,(R u121 Z3029 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3908,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1313 u58 58),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3105⟩,⟨⟨Z501,Z4022,Z501,Z501⟩,Z1516,Z2365,Z3337⟩,⟨⟨Z751,Z4145,Z751,Z751⟩,Z1749,Z2551,Z3570⟩,⟨Z992,(R u101 Z1936 101),Z2796,Z3750⟩⟩,⟨⟨⟨Z187,Z3932,Z187,Z187⟩,Z1373,Z2252,(R u64 Z3173 64)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4047,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1557,Z2389,Z3417⟩,⟨Z790,(R Z1787 u33 33),Z2604,Z3614⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),(R (R u120 Z2906 120) u128 128),Z3780⟩⟩,⟨⟨⟨Z365,Z3954,Z365,Z365⟩,Z1430,Z2268,Z3227⟩,⟨⟨Z619,Z4071,Z619,Z619⟩,(R (R Z1600 u87 87) u93 93),Z2418,Z3475⟩,⟨Z812,(R Z1843 u44 44),Z2651,Z3652⟩,⟨(R u21 Z1133 21),(R u120 Z2049 120),(R u121 Z2974 121),Z3833⟩⟩,⟨⟨⟨Z465,(R u81 Z3982 81),Z465,Z465⟩,(R u21 Z1452 21),Z2333,(R u64 Z3276 64)⟩,⟨⟨Z692,Z4117,Z692,Z692⟩,Z1653,(R u64 Z2451 64),Z3517⟩,⟨Z899,(R u101 Z1889 101),Z2682,Z3707⟩,⟨(R u120 Z1227 120),(R (R Z2142 u41 41) u58 58),(R u121 Z3039 121),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3885,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u57 Z1245 57),Z2160,Z3087⟩,⟨⟨Z473,(R u81 Z3996 81),Z473,Z473⟩,Z1470,Z2342,Z3317⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,(R Z1658 u128 128),(R Z2482 u128 128),Z3525⟩,⟨Z942,(R u37 Z1906 37),Z2688,Z3715⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,(R Z1337 u89 89),Z2205,(R u57 Z3118 57)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4027,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1521,Z2370,Z3359⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,(R (R Z1761 u66 66) u97 97),(R Z2565 u58 58),Z3579⟩,⟨(R Z1011 u28 28),Z1958,(R u120 Z2837 120),Z3756⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3940,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1391 u83 83) u89 89),Z2257,(R Z3205 u128 128)⟩,⟨⟨Z595,Z4054,Z595,Z595⟩,Z1562,Z2400,Z3439⟩,⟨Z796,Z1808,(R Z2619 u59 59),Z3632⟩,⟨(R u21 Z1078 21),Z2016,(R u57 Z2925 57),Z3789⟩⟩,⟨⟨⟨Z377,Z3964,Z377,Z377⟩,Z1435,Z2276,(R Z3259 u128 128)⟩,⟨⟨(R Z643 u5 5),Z4103,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1614,Z2426,Z3496⟩,⟨Z818,Z1855,Z2662,Z3663⟩,⟨Z1154,(R u120 Z2056 120),(R u121 Z2979 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3897,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1288,Z2166,Z3098⟩,⟨⟨Z477,(R u81 Z4004 81),Z477,Z477⟩,Z1506,Z2353,Z3322⟩,⟨⟨Z723,Z4132,Z723,Z723⟩,Z1726,(R Z2486 u128 128),Z3553⟩,⟨Z946,(R u37 Z1911 37),Z2693,Z3722⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,Z1341,Z2218,(R u121 Z3137 121)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1539,Z2375,Z3385⟩,⟨Z779,Z1770,(R (R Z2589 u82 82) u113 113),Z3602⟩,⟨Z1032,(R u37 Z1970 37),(R u120 Z2886 120),Z3765⟩⟩,⟨⟨⟨Z308,Z3945,Z308,Z308⟩,Z1423,Z2261,(R Z3210 u128 128)⟩,⟨⟨Z607,Z4058,Z607,Z607⟩,Z1571,Z2409,Z3454⟩,⟨Z804,(R (R Z1817 u67 67) u97 97),(R (R Z2643 u83 83) u113 113),Z3641⟩,⟨(R u21 Z1083 21),(R Z2035 u56 56),(R u121 Z2931 121),Z3816⟩⟩,⟨⟨⟨Z405,Z3970,Z405,Z405⟩,Z1439,(R u101 Z2304 101),Z3263⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z4107,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,(R Z1627 u28 28),Z2434,Z3505⟩,⟨Z822,Z1868,Z2675,Z3670⟩,⟨Z1190,(R u121 Z2102 121),(R u121 Z3026 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3903,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1310 u28 28) u58 58),Z2170,Z3102⟩,⟨⟨Z484,Z4017,Z484,Z484⟩,Z1512,Z2359,Z3328⟩,⟨⟨(R Z745 u11 11),Z4139,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1730,Z2541,Z3566⟩,⟨(R Z959 u17 17),Z1931,(R u120 Z2790 120),Z3746⟩⟩,⟨⟨⟨Z164,Z3929,Z164,Z164⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2222,Z3166⟩,⟨⟨Z565,Z4041,Z565,Z565⟩,(R (R Z1550 u86 86) u93 93),Z2383,Z3412⟩,⟨Z784,Z1775,Z2594,Z3610⟩,⟨(R (R Z1039 u82 82) u83 83),(R u101 Z1986 101),(R u120 Z2897 120),Z3774⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3951,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1427,Z2265,(R u64 Z3220 64)⟩,⟨⟨Z615,Z4068,Z615,Z615⟩,Z1586,Z2415,Z3469⟩,⟨Z809,Z1828,Z2647,Z3647⟩,⟨Z1102,(R u120 Z2045 120),(R u121 Z2940 121),Z3823⟩⟩,⟨⟨⟨Z460,Z3974,Z460,Z460⟩,Z1445,Z2325,(R u64 Z3270 64)⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,Z1644,(R u64 Z2443 64),Z3512⟩,⟨Z896,(R u37 Z1875 37),(R u120 Z2679 120),Z3691⟩,⟨Z1199,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3036 121),Z3870⟩⟩⟩,⟨⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z504,Z4023,Z504,Z504⟩,Z1517,Z2366,Z3339⟩,⟨⟨Z757,Z4146,Z757,Z757⟩,Z1750,Z2557,Z3572⟩,⟨Z993,(R u101 Z1937 101),(R (R Z2804 u86 86) u117 117),Z3752⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3933,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1377,Z2253,(R u64 Z3174 64)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4048,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1558,Z2392,Z3432⟩,⟨Z791,(R Z1788 u33 33),Z2610,Z3615⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),(R (R u120 Z2909 120) u128 128),Z3782⟩⟩,⟨⟨⟨Z370,Z3959,Z370,Z370⟩,Z1431,Z2269,Z3231⟩,⟨⟨Z621,Z4072,Z621,Z621⟩,(R (R Z1601 u87 87) u93 93),Z2420,Z3488⟩,⟨Z813,(R Z1844 u44 44),Z2655,Z3653⟩,⟨(R u21 Z1140 21),(R u120 Z2051 120),(R u121 Z2975 121),Z3835⟩⟩,⟨⟨⟨Z466,(R u81 Z3984 81),Z466,Z466⟩,(R u21 Z1456 21),Z2335,(R u64 Z3277 64)⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,(R Z1654 u128 128),(R Z2457 u44 44),Z3519⟩,⟨Z901,(R u101 Z1891 101),(R u120 Z2684 120),Z3708⟩,⟨(R u120 Z1228 120),(R (R Z2143 u44 44) u58 58),(R u121 Z3040 121),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
