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
private def s1885349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (lf 90673421238059478307602444) (lf 53331750363153) (lf 2007251)) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (lf 136901614297241) (lf 123709622395033) (lf 8523833439)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 96114251527134608856891422) (lf 123710025162911) (lf 3326235)) (node (lf 123705863954585) (lf 126458200129735) (lf 66527500755017) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 14430150867) (lf 16712130791)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 4094124083) (lf 9224371956933029675162) (lf 8523817025)) (node (node (lf 85837127663781805736230924) (lf 123158187999296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4362477601) (lf 6510321745) (lf 3211559)) (node (lf 29139809902597) (lf 8560262142083443769480) (lf 128108608430249) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (lf 33538661720085) (lf 8117540287063797563540) (lf 1121531563521802424)) (node (node (lf 5838921753) (lf 139648580960286) (lf 5838921753) (lf 5838921753)) (lf 35738221912093) (lf 123709890977949) (lf 3318163)) (node (node (lf 105014166282383) (lf 125358553464916) (lf 105014166282383) (lf 105014166282383)) (lf 55531042054213) (lf 55531981545509) (lf 3522861)) (node (lf 10847144907794660253702) (lf 5167947789) (lf 16980484325) (lf 3473751))) (node (node (node (lf 9961593105864873598982) (lf 117657408552976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228309031) (lf 119311441764553) (lf 2072701)) (node (node (lf 119307817394325) (lf 105564391079976) (lf 119307817394325) (lf 119307817394325)) (lf 1564735) (lf 1826911) (lf 3522833)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (lf 47834058006599) (lf 56631493189671) (lf 3359035)) (node (lf 127555161366664) (lf 5302181903) (lf 16040960209) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 123709085573321) (lf 137455464251602)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 101716973658265) (lf 8265118743802991411352) (lf 69826438225983)) (node (node (lf 33537051025429) (lf 105565330604086) (lf 33537051025429) (lf 33537051025429)) (lf 140200686117047) (lf 140202699612375) (lf 3522847)) (node (lf 106113677893785) (lf 40136939708425) (lf 66527500738601) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 3506553) (lf 40134925950983) (lf 40134925950983)) (lf 106114751733905) (lf 1744981) (lf 17114783959)) (node (node (lf 98966516727957) (lf 1294366) (lf 98966516727957) (lf 98966516727957)) (lf 3959840795) (lf 68725718605909) (lf 8389402689)) (node (node (lf 103914654638229) (lf 138551351017536) (lf 103914654638229) (lf 103914654638229)) (lf 106115557171361) (lf 123710025212065) (lf 3375401)) (node (lf 55528894275589) (lf 745551) (lf 136904835899593) (lf 3178833))) (node (node (node (lf 92369178460297) (lf 3506559) (lf 92369178460297) (lf 92369178460297)) (lf 11363464594523139899412) (lf 9003002018649834291348) (lf 2056315)) (node (node (lf 3691241479) (lf 1572928) (lf 3691241479) (lf 3691241479)) (lf 68723570810909) (lf 123709890928845) (lf 3514795)) (node (node (lf 999903581619609754) (lf 123159664394326) (lf 999903581619609754) (lf 999903581619609754)) (lf 55531042021381) (lf 13134568226422340206628) (lf 3277107)) (node (lf 26940786663461) (lf 14832771277) (lf 138554371768524) (lf 3391835))) (node (node (node (lf 44531361898505) (lf 138548129792016) (lf 44531361898505) (lf 44531361898505)) (lf 135252682408119) (lf 136904298930391) (lf 68727731888189)) (node (node (lf 828750302635262088) (lf 123156577386536) (lf 828750302635262088) (lf 828750302635262088)) (lf 35738356211759) (lf 53332690001951) (lf 3293461)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 56629748359175) (lf 13208364209916567142438) (lf 3309885)) (node (lf 483373) (lf 14966989007) (lf 15906709681) (lf 3162467)))) (node (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (lf 4228243471) (lf 123709085556937) (lf 16712114357)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 136902151184553) (lf 8255152219) (lf 1148555360443547838)) (node (node (lf 51131384602653) (lf 123157516910646) (lf 51131384602653) (lf 51131384602653)) (lf 139650863194294) (lf 122609976598687) (lf 3326241)) (node (lf 123708011454621) (lf 12101532530700077023240) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 40134925950981) (lf 40134925950981)) (lf 3691421747) (lf 186922681532436) (lf 16577650871)) (node (node (lf 2080579603) (lf 105563719991326) (lf 2080579603) (lf 2080579603)) (lf 35738222026805) (lf 53332555767837) (lf 1729450434685042752)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 869299194305118384) (lf 1013431976714764448) (lf 3506473)) (node (lf 25841275035655) (lf 1794255) (lf 16712016041) (lf 3375445))) (node (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 134153036562613) (lf 135804653068487) (lf 8523833435)) (node (node (lf 10256632915856673882118) (lf 1835104) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 95509714830349899516968988) (lf 123709890863261) (lf 3211529)) (node (node (lf 18144022470673) (lf 138552827412566) (lf 18144022470673) (lf 18144022470673)) (lf 125907840344261) (lf 1099008067021611204) (lf 3424565)) (node (lf 10920940892388331929636) (lf 15906611405) (lf 1648386740300070990) (lf 3277149))) (node (node (node (lf 82209907429036952849072140) (lf 1245208) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107974313) (lf 136903762043033) (lf 14020088513050138345532)) (node (node (lf 972878685320454280) (lf 138549740404776) (lf 972878685320454280) (lf 972878685320454280)) (lf 69823350956079) (lf 69825364418639) (lf 3375385)) (node (lf 87046201075363972919820304) (lf 12027736546106405347334) (lf 130857454854342) (lf 3244351)) (node (lf 4094042157) (lf 16040845519) (lf 130857454665904) (lf 3375461)))) (node (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 1450033) (lf 15101206729) (lf 16443547861)) (node (node (lf 46731190509573) (lf 109961632350236) (lf 46731190509573) (lf 46731190509573)) (lf 9150418326558640242840) (lf 12765696389844770185242) (lf 8523849849)) (node (node (lf 51131384569869) (lf 139650191573046) (lf 51131384569869) (lf 51131384569869)) (lf 4362592305) (lf 9371950412022486253726) (lf 3260709)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 15638257865) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 11289668611578937106450) (lf 121510599237781) (lf 136905641238713)) (node (node (lf 3691241497) (lf 123155906297886) (lf 3691241497) (lf 3691241497)) (lf 68723570860061) (lf 68725718556701) (lf 3227907)) (node (node (lf 4228112399) (lf 138551887888456) (lf 4228112399) (lf 4228112399)) (lf 869298094524989600) (lf 6913040483) (lf 3244331)) (node (lf 56627600613383) (lf 6241787981) (lf 68726792429645) (lf 3490133))) (node (node (node (lf 9887797121271134789636) (lf 100065222246416) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1098981675520925844) (lf 1108004270019068102) (lf 17114833147)) (node (node (lf 1677893641) (lf 2064508) (lf 1677893641) (lf 1677893641)) (lf 139100905971869) (lf 139103053717661) (lf 3260685)) (node (node (lf 35736342749201) (lf 136354475212896) (lf 35736342749201) (lf 35736342749201)) (lf 125358017413317) (lf 134156258156740) (lf 3359031)) (node (lf 101716705222793) (lf 6376005711) (lf 16040911055) (lf 3277151))) (node (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106115288719513) (lf 136903762026697) (lf 1139548161054572732)) (node (node (lf 50029859676187) (lf 109963242962996) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672799) (lf 123710025195735) (lf 3522841)) (node (lf 106113677910173) (lf 127008023060679) (lf 1908841) (lf 3440961)) (node (lf 7315234853) (lf 1712209) (lf 811059) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (lf 3288719399) (lf 12396644407632502292552) (lf 2056439)) (node (node (lf 29138736029715) (lf 125354526933016) (lf 29138736029715) (lf 29138736029715)) (lf 106115288703145) (lf 136904298930329) (lf 8523833407)) (node (node (lf 10604478619) (lf 136351522422836) (lf 10604478619) (lf 10604478619)) (lf 96114251527134608588390430) (lf 140202833862863) (lf 3440925)) (node (lf 106113677910161) (lf 126458200178887) (lf 66527500754985) (lf 3227973))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 14698586323) (lf 16712130775)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 8254890043) (lf 1810525) (lf 8523620417)) (node (node (lf 103914654638235) (lf 125357211287616) (lf 103914654638235) (lf 103914654638235)) (lf 11806208975238779502624) (lf 6510321697) (lf 3227943)) (node (lf 55528894308389) (lf 8560262142083443753096) (lf 16712016101) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 1387141674136125476) (lf 9003002018649834406036) (lf 9187586568371679461560)) (node (node (lf 3691241491) (lf 1376296) (lf 3691241491) (lf 3691241491)) (lf 68723839311901) (lf 139103053766869) (lf 3326211)) (node (node (lf 122608365592731) (lf 126458065109076) (lf 122608365592731) (lf 122608365592731)) (lf 46734143692805) (lf 57731139018789) (lf 3522863)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 15906676941) (lf 3490135))) (node (node (node (lf 13825605775) (lf 123154966773776) (lf 13825605775) (lf 13825605775)) (lf 1396149973036711974) (lf 136903762043093) (lf 8389615709)) (node (node (lf 119307280490633) (lf 109962437656616) (lf 119307280490633) (lf 119307280490633)) (lf 35738356244535) (lf 53332690034775) (lf 3178773)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 56630151028807) (lf 13208364209916567371846) (lf 3178813)) (node (lf 127555698237576) (lf 7449862223) (lf 16040960177) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 14027448521) (lf 16980582645)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 136901614280873) (lf 9150593986187843240088) (lf 14093884496544365527102)) (node (node (lf 51129237069845) (lf 109963377180726) (lf 51129237069845) (lf 51129237069845)) (lf 140200686117023) (lf 122610245099679) (lf 3178785)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 57731139051561) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (lf 12953460905) (lf 51132995510293) (lf 17114783927)) (node (node (lf 116558702772373) (lf 92369580261406) (lf 116558702772373) (lf 116558702772373)) (lf 8254873627) (lf 51133398294557) (lf 8120967233)) (node (node (lf 6936696433977169445004) (lf 139650862661696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557105825) (lf 123709890961569) (lf 3408169)) (node (lf 10773348923201055662084) (lf 181425459019852) (lf 136904835899561) (lf 3211601))) (node (node (node (lf 109961364504713) (lf 3211649) (lf 109961364504713) (lf 109961364504713)) (lf 1387141674136010772) (lf 1761367) (lf 8523849851)) (node (node (lf 5838725127) (lf 1638472) (lf 5838725127) (lf 5838725127)) (lf 68723570745373) (lf 139103322218709) (lf 3547567)) (node (node (lf 999903581619609742) (lf 125358687682646) (lf 999903581619609742) (lf 999903581619609742)) (lf 11953868503918762827780) (lf 13134550210374361710628) (lf 3309875)) (node (lf 22542605918217) (lf 14832738501) (lf 1957999) (lf 3178845))) (node (node (node (lf 44533509529617) (lf 139647641436176) (lf 44533509529617) (lf 44533509529617)) (lf 16510288055) (lf 123709622509721) (lf 8389501021)) (node (node (lf 972865490711117960) (lf 125355600674856) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356211743) (lf 69825498701855) (lf 3227927)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 56630687948871) (lf 131407277777095) (lf 3326269)) (node (lf 483375) (lf 14966972615) (lf 15906513073) (lf 3228003)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 14027432137) (lf 16980549861)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 136902151184537) (lf 6241869851) (lf 1148555359906676926)) (node (node (lf 33537050976269) (lf 125356540198966) (lf 33537050976269) (lf 33537050976269)) (lf 139650863194270) (lf 140202699579551) (lf 3178789)) (node (lf 106113677861009) (lf 12101532530700077006856) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (lf 3959857203) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 3691192339) (lf 109961766567966) (lf 3691192339) (lf 3691192339)) (lf 35738222026781) (lf 68725987057693) (lf 3162371)) (node (node (lf 6375612447) (lf 125357748158536) (lf 6375612447) (lf 6375612447)) (lf 869299194305118368) (lf 1013431976714698912) (lf 3522857)) (node (lf 56628003282983) (lf 14631420108) (lf 15638012073) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 86871082516496) (lf 24740957921293) (lf 24740957921293)) (lf 1098981675520925844) (lf 9076798002144061571270) (lf 8523833403)) (node (node (lf 10256777031044749737990) (lf 1867876) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 106115557138589) (lf 139103322218653) (lf 3326217)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 125908377215173) (lf 134156258181349) (lf 3473717)) (node (lf 10920940888539839889416) (lf 15906480269) (lf 1648378493358686254) (lf 3293533))) (node (node (node (lf 82209907429036952849055752) (lf 92369177608216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101717107974297) (lf 123709622493385) (lf 139104127525053)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576148511) (lf 52232641437727) (lf 3408153)) (node (lf 87046201075363972919787536) (lf 12027736550504854511622) (lf 135255501365446) (lf 3326271)) (node (lf 7315267629) (lf 14966972559) (lf 129757943038128) (lf 3391845)))) (node (node (node (node (lf 4764803079) (lf 3506547) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 123709085524113) (lf 16443547829)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (lf 9150449853405433495704) (lf 14967087323) (lf 8523849825)) (node (node (lf 85835946946058649289785356) (lf 109964048269376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221944865) (lf 1843297) (lf 3309861)) (node (lf 7084274890716363292816) (lf 7969930299079227113608) (lf 15638257833) (lf 3539273))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482805) (lf 134705007206597) (lf 136904835801273)) (node (node (lf 5838725145) (lf 125354929586206) (lf 5838725145) (lf 5838725145)) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3252619)) (node (node (lf 6375596047) (lf 139651399532616) (lf 6375596047) (lf 6375596047)) (lf 1613893) (lf 194620404039779) (lf 3260715)) (node (lf 56628540203047) (lf 7315529805) (lf 68726792429613) (lf 3539285))) (node (node (node (lf 13691388045) (lf 105562780467216) (lf 13691388045) (lf 13691388045)) (lf 1499191) (lf 1108007568621101254) (lf 16980599003)) (node (node (lf 2214797321) (lf 2080894) (lf 2214797321) (lf 2214797321)) (lf 105565801316508) (lf 139103053652125) (lf 3211535)) (node (node (lf 53328528793617) (lf 138553498501216) (lf 53328528793617) (lf 53328528793617)) (lf 125358554284229) (lf 1892455) (lf 3408183)) (node (lf 128104984289417) (lf 7449747535) (lf 17114718415) (lf 3318163))) (node (node (node (lf 172051) (lf 109961363914776) (lf 172051) (lf 172051)) (lf 136902151184567) (lf 119311307448473) (lf 1139548160517701820)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216607263) (lf 140202833862875) (lf 3162395)) (node (lf 123705863954589) (lf 127008023109831) (lf 66527500755045) (lf 3506497)) (node (lf 4094009357) (lf 53331750412361) (lf 203417839222834) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 4228259887) (lf 12396576851988690042896) (lf 2023635)) (node (node (lf 46730922074131) (lf 126454038577176) (lf 46730922074131) (lf 46730922074131)) (lf 106115288703129) (lf 136903761928345) (lf 8523735135)) (node (node (lf 14631010459) (lf 138550545711156) (lf 14631010459) (lf 14631010459)) (lf 96114251522628260181950494) (lf 123710025097375) (lf 3490077)) (node (lf 123705863954577) (lf 1646665) (lf 57731273269289) (lf 3260741))) (node (node (node (lf 22541666164743) (lf 3449251) (lf 22541666164743) (lf 22541666164743)) (lf 35737416572945) (lf 14698602707) (lf 16712130743)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 53332555817045) (lf 8389599329)) (node (node (lf 103914386186389) (lf 126456722931776) (lf 103914386186389) (lf 103914386186389)) (lf 106115691389089) (lf 12986944728738600452128) (lf 3309863)) (node (lf 55528088969221) (lf 647245) (lf 15638241481) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136125460) (lf 9002984002601856041108) (lf 1121531562716496056)) (node (node (lf 5838725139) (lf 1474612) (lf 5838725139) (lf 5838725139)) (lf 33538661785629) (lf 121510733455517) (lf 3350935)) (node (node (lf 855771900802187406) (lf 136353669906516) (lf 855771900802187406) (lf 855771900802187406)) (lf 55530236715013) (lf 59930162274341) (lf 3178801)) (node (lf 10847144912193109417990) (lf 7315496973) (lf 16980484301) (lf 3539287))) (node (node (node (lf 13825720463) (lf 125353990062096) (lf 13825720463) (lf 13825720463)) (lf 12752191671) (lf 119311441764505) (lf 8389615677)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 35738356244511) (lf 53332690001999) (lf 3227925)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 56630687899719) (lf 13208364209916567371814) (lf 3244349)) (node (lf 1044936280432255112) (lf 6375989263) (lf 16040927409) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 15101206735) (lf 16712114405)) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280857) (lf 9150562459341049888920) (lf 1148555360443678942)) (node (node (lf 33537319477269) (lf 116560447045686) (lf 33537319477269) (lf 33537319477269)) (lf 140200551833759) (lf 140202699612319) (lf 3211553)) (node (lf 106113677893777) (lf 12101424440460528091144) (lf 66527500509225) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 3162491) (lf 22541666164741) (lf 22541666164741)) (lf 12953460881) (lf 186923151433796) (lf 16577781975)) (node (node (lf 116560313385109) (lf 98966650126366) (lf 116560313385109) (lf 116560313385109)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 1729451534465302624)) (node (node (lf 8117288054694580748428) (lf 116561655005256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288670369) (lf 1013431976714764496) (lf 3424553)) (node (lf 10773348927599370608644) (lf 1695949) (lf 128108474212521) (lf 3293521))) (node (node (node (lf 109962438246537) (lf 3342721) (lf 109962438246537) (lf 109962438246537)) (lf 103916265447573) (lf 6376054855) (lf 8389615707)) (node (node (lf 5838921759) (lf 1736788) (lf 5838921759) (lf 5838921759)) (lf 95509714830349899919622172) (lf 123709890928797) (lf 3383707)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 11953940561512800755716) (lf 13134568226422339960868) (lf 3375413)) (node (lf 26940786663433) (lf 15906480325) (lf 69826438291535) (lf 3195229))) (node (node (node (lf 82209907356971112272592904) (lf 85772107743256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 16510337207) (lf 136903762043081) (lf 8389369917)) (node (node (lf 972878685320454292) (lf 126455112319016) (lf 972878685320454292) (lf 972878685320454292)) (lf 69823350956087) (lf 69825364451415) (lf 3277079)) (node (node (lf 87045020344130017658339344) (lf 139654889193596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 56630687883271) (lf 1108016365787996358) (lf 3162431)) (node (lf 163831125229612) (lf 16040714439) (lf 130857723298000) (lf 3309923)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 7449468943) (lf 15101206733) (lf 16980549845)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (lf 136901614182553) (lf 8255168603) (lf 1148553160883421374)) (node (node (lf 51129237020685) (lf 126456051843126) (lf 51129237020685) (lf 51129237020685)) (lf 1581121) (lf 140202699514015) (lf 3195173)) (node (lf 123705863905425) (lf 128106595147913) (lf 128108608659625) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 3309947) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 1531274456545656852) (lf 25233924200)) (node (node (lf 5838675987) (lf 116558836432926) (lf 5838675987) (lf 5838675987)) (lf 33539064504349) (lf 68725718556749) (lf 3187075)) (node (node (lf 2080595983) (lf 126457259802696) (lf 2080595983) (lf 2080595983)) (lf 869299194305052832) (lf 1013431976446263456) (lf 3162411)) (node (lf 30239321546759) (lf 1679437) (lf 136904835670185) (lf 3424597))) (node (node (node (lf 42333143965709) (lf 1179664) (lf 42333143965709) (lf 42333143965709)) (lf 134152768102548) (lf 999917878962176198) (lf 8255135803)) (node (node (lf 1253401) (lf 1884262) (lf 1253401) (lf 1253401)) (lf 139101174472885) (lf 139103053717709) (lf 3178765)) (node (node (lf 53328528793629) (lf 125359358771296) (lf 53328528793629) (lf 53328528793629)) (lf 125908377247941) (lf 129757943210180) (lf 3506485)) (node (lf 10920940892388331929608) (lf 1695823) (lf 1648386740299874350) (lf 3342685))) (node (node (node (lf 97316511015049) (lf 98966247473176) (lf 97316511015049) (lf 97316511015049)) (lf 136901614297269) (lf 136904298930389) (lf 1139548161054703836)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 69825364418591) (lf 3473689)) (node (lf 87046201075363972785569808) (lf 118211393167559) (lf 1108016365787996358) (lf 3350935)) (node (lf 4094009381) (lf 16040714383) (lf 1007715) (lf 3457381)))) (node (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 26941189333009) (lf 14027399313) (lf 16443416757)) (node (node (lf 46732801122309) (lf 117658213859356) (lf 46732801122309) (lf 46732801122309)) (lf 9150449853405299277976) (lf 14832853203) (lf 8523849793)) (node (node (lf 85837127663781805736280084) (lf 116561118134336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362575921) (lf 6510338141) (lf 3326245)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 136904835915977) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538661834773) (lf 121510330671253) (lf 1121531563521933528)) (node (node (lf 3691192327) (lf 126454441230366) (lf 3691192327) (lf 3691192327)) (lf 35738221977629) (lf 123709890978005) (lf 3260675)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 1876069) (lf 3309867)) (node (lf 56628540137479) (lf 6241755205) (lf 1639370194458083372) (lf 3359063))) (node (node (node (lf 25840603766799) (lf 109960827043856) (lf 25840603766799) (lf 25840603766799)) (lf 4228309043) (lf 1108007568553951430) (lf 17114816731)) (node (node (lf 1261025489527668744) (lf 98967321215016) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 138551351550108) (lf 8265136760400524181660) (lf 3244303)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 125358554316997) (lf 61029808365639) (lf 3473719)) (node (lf 101166882300040) (lf 6375989319) (lf 139654017630414) (lf 3342687))) (node (node (node (lf 221203) (lf 116558433779736) (lf 221203) (lf 221203)) (lf 101717107875993) (lf 136903762026649) (lf 1139544861982818492)) (node (node (lf 10404369013426366930962) (lf 123157382692916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 96111964126363120197550110) (lf 123710025162959) (lf 3244315)) (node (lf 88521357598865) (lf 117661570236615) (lf 57731273498697) (lf 3522881)) (node (lf 7315365933) (lf 53331750395977) (lf 2023669) (lf 3408231))))) (node (node (node (node (node (lf 141838207991812) (lf 3244397) (lf 141838207991812) (lf 141838207991812)) (lf 3288719375) (lf 12396644407632502292496) (lf 2056403)) (node (node (lf 29139004465171) (lf 136349643374616) (lf 29139004465171) (lf 29139004465171)) (lf 136902151184565) (lf 9150593986187843240136) (lf 8523735103)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 140202833862815) (lf 3522845)) (node (lf 123708011454623) (lf 44535120453701) (lf 66527500738633) (lf 3293509))) (node (node (node (lf 40133852209159) (lf 3473785) (lf 40133852209159) (lf 40133852209159)) (lf 11215908654132681342992) (lf 119861130461395) (lf 17114783975)) (node (node (lf 117110136348821) (lf 139648446742556) (lf 117110136348821) (lf 117110136348821)) (lf 8254906427) (lf 53332555816989) (lf 8389599297)) (node (node (lf 121506572230805) (lf 136352327729216) (lf 121506572230805) (lf 121506572230805)) (lf 106115691323553) (lf 123710025212121) (lf 3326247)) (node (lf 55528894341157) (lf 745549) (lf 15638241449) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 1387137825643986964) (lf 9003002017000365523092) (lf 1121530463204868280)) (node (node (lf 5838921747) (lf 1490998) (lf 5838921747) (lf 5838921747)) (lf 68723570810925) (lf 139103053766813) (lf 3416479)) (node (node (lf 999887088878043278) (lf 139652204838996) (lf 999887088878043278) (lf 999887088878043278)) (lf 55531042086981) (lf 13134568226422340206660) (lf 3244337)) (node (lf 1384489) (lf 14027432133) (lf 139104127590605) (lf 3359067))) (node (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 135252682408119) (lf 123709622509769) (lf 68727732019293)) (node (node (lf 119309428007049) (lf 117659019165736) (lf 119309428007049) (lf 119309428007049)) (lf 69823350956091) (lf 69825498701911) (lf 3277077)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 47833655336967) (lf 13208337187768711561254) (lf 3277117)) (node (lf 385069) (lf 14027448519) (lf 15906709713) (lf 3539297)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 14027448465) (lf 16712114389)) (node (node (lf 46731190542357) (lf 1277980) (lf 46731190542357) (lf 46731190542357)) (lf 106115288604825) (lf 6376104027) (lf 1148555360443678910)) (node (node (lf 51129505521685) (lf 117659958689846) (lf 51129505521685) (lf 51129505521685)) (lf 105565935550622) (lf 140202699579599) (lf 3244321)) (node (lf 123705863938193) (lf 12101532526851584983048) (lf 15638257893) (lf 3293511))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 105564995911824) (lf 186923151433748) (lf 16577781943)) (node (node (lf 116560313417877) (lf 100066161770526) (lf 116560313417877) (lf 116560313417877)) (lf 1548349) (lf 68725987057749) (lf 1729451534465105984)) (node (node (lf 8117414157133615890572) (lf 117661166649416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3457321)) (node (lf 30239724216359) (lf 1794253) (lf 16712016073) (lf 3342673))) (node (node (node (lf 109962438312073) (lf 83572547584016) (lf 109962438312073) (lf 109962438312073)) (lf 103366442524820) (lf 188022797295686) (lf 8389615675)) (node (node (lf 5838921735) (lf 1753174) (lf 5838921735) (lf 5838921735)) (lf 95509714816837451367415836) (lf 139103322218701) (lf 3178761)) (node (node (lf 18144022470681) (lf 136353804124246) (lf 18144022470681) (lf 18144022470681)) (lf 117111747322053) (lf 130307766132933) (lf 3391797)) (node (lf 26940786647049) (lf 13758931085) (lf 69826438291503) (lf 3244381))) (node (node (node (lf 82209907429028706310520840) (lf 86871619387416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106115288719541) (lf 119311441666201) (lf 68726792364093)) (node (node (lf 972878684850651272) (lf 136350717116456) (lf 972878684850651272) (lf 972878684850651272)) (lf 35738356146207) (lf 52232909938719) (lf 3293463)) (node (lf 87046201075363972919820312) (lf 12027664488512367419398) (lf 135255904026855) (lf 3211583)) (node (lf 3288703013) (lf 13893165199) (lf 130857723101360) (lf 3342691)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122137102) (lf 14027432081) (lf 16980549813)) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (lf 7084382990303170461848) (lf 8255135771) (lf 9408965512754617893054)) (node (node (lf 51131384569877) (lf 138550679928886) (lf 51131384569877) (lf 51131384569877)) (lf 35738356260897) (lf 8265145767599913156766) (lf 3227941)) (node (lf 123708011454617) (lf 119311039013061) (lf 16712016103) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 3342715) (lf 40134926016521) (lf 40134926016521)) (lf 3959873587) (lf 121510599237829) (lf 136905775325369)) (node (node (lf 2080579591) (lf 117658348077086) (lf 2080579591) (lf 2080579591)) (lf 68723570860085) (lf 51132995575837) (lf 3195139)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (lf 869299194036617376) (lf 1013430876934635680) (lf 3195179)) (node (lf 56628540153895) (lf 5436448837) (lf 1941613) (lf 3473749))) (node (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 134153036538004) (lf 1108007568621101266) (lf 13946306041455445753914)) (node (node (lf 2214797333) (lf 2031736) (lf 2214797333) (lf 2214797333)) (lf 139101174472861) (lf 121510330736797) (lf 3244301)) (node (node (lf 18144022437905) (lf 126458870415456) (lf 18144022437905) (lf 18144022437905)) (lf 116561924391109) (lf 134155989721284) (lf 3522869)) (node (lf 10920940892388331913224) (lf 5436465223) (lf 17114718439) (lf 3211615))) (node (node (node (lf 97317584773257) (lf 100065759117336) (lf 97317584773257) (lf 97317584773257)) (lf 106115288719529) (lf 123709622493337) (lf 1139548161054703804)) (node (node (lf 32437673631771) (lf 105565196386356) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 88521357631641) (lf 127007486189767) (lf 135255904018630) (lf 3408193)) (node (lf 3020201997) (lf 8781650092566125265038) (lf 1007667) (lf 3506533)))) (node (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 35737416622097) (lf 15101206673) (lf 17114800375)) (node (node (lf 83417800140907063963435012) (lf 123155772080156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228358203) (lf 14698569883) (lf 8523817057)) (node (node (lf 85837127663781805736280076) (lf 117660629778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362575905) (lf 53332690051105) (lf 3162407)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 136904835915945) (lf 3195211))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 29140480991253) (lf 9003002018649834406084) (lf 1121531563521933496)) (node (node (lf 5838675975) (lf 138549069316126) (lf 5838675975) (lf 5838675975)) (lf 68723839311925) (lf 139103322218715) (lf 3293443)) (node (node (lf 86441664369572614550798350) (lf 123159530176596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 55530505183301) (lf 59930162520133) (lf 3326251)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 1639378441399271468) (lf 3408215))) (node (node (node (lf 9961593105863934074886) (lf 116557896908816) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691405351) (lf 123709622509781) (lf 139654890217690)) (node (node (lf 101715631349909) (lf 100066832859176) (lf 101715631349909) (lf 101715631349909)) (lf 138551150149788) (lf 9298154428528259072156) (lf 3326223)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 1630279) (lf 61029808365607) (lf 3522871)) (node (lf 127555698294953) (lf 7449731143) (lf 16040960233) (lf 3408225))) (node (node (node (lf 417811) (lf 117657945423896) (lf 417811) (lf 417811)) (lf 136901614297257) (lf 136904298930377) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 125356405981236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 96114251527134608856891438) (lf 140202833862871) (lf 3277083)) (node (lf 106113677910169) (lf 126457663258823) (lf 57731273498665) (lf 3547567)) (node (lf 7315234829) (lf 44535388905489) (lf 2056437) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a4b7c365089d 0x1fca4b8c36b09ca 0x17fc33d47f39076 0x254122467b8cfa) (w 0x94a4b9c2310cfb 0x25de1698975850a 0x25e6314850f08a5 0x1e4c4bdc8430f79)) (q (w 0x25fe421875892fb 0x98a41cc83b1071 0x6ac0f682f7035e 0x1ad435d87130e72) (w 0x260600386b30d72 0x1a34349862b061d 0x1814303868c9307 0x10fc2e08358930b))) (q (q (w 0x108c30a865b0cea 0x11243008440930f 0x19d430384428883 0x196433a44498c2a) (w 0x115a4c5c6151313 0x210c420498d8c52 0x1154302845a9083 0x116e27e837508ab)) (q (w 0x23824c7c08d0489 0x26224c8c927052a 0x170447f49898c16 0x61c45f4993920a) (w 0x3c24cac95b1252 0xa1447049978302 0x5fc07849998512 0x2676324868a9337)))) (q (q (q (w 0x24c24cfc5390ac5 0x24da4d0c4850906 0x25664d089590902 0x221c43d847f1101) (w 0x196433c495992b2 0x269605284429347 0x1ef63de88430f61 0x180c30f867712d9)) (q (w 0xa4c4c849a78c82 0x187c2d7893a9353 0x19124d5c6410c8e 0x23ba322c6470bfa) (w 0x191e4c889a9051e 0x23be0cb817f1171 0x5124c8c4190a59 0x185c4d149a98616))) (q (q (w 0x10c24d7c2d5135b 0x26ce22789b18f7a 0x205e36688170bf5 0x18f24dac60b0c79) (w 0x141c29849b78c1e 0x18842ce863c9373 0x1d4641287509377 0x1a3a4dec97f0e99)) (q (w 0x18bc32c83090bae 0x22bc45e88bf1182 0x27061868264937f 0x1eca4e1c5b50c89) (w 0x16ac49149c59076 0x221a493c8e1124e 0x271e43d88830b52 0x238448d85ad1245))))) (q (q (q (q (w 0x238413e89088b5b 0x9e414788de9393 0x9dc43c49c99392 0x272e4e4887710e6) (w 0x3fa3f1c7e50fc5 0x3fa24bc4970556 0x270448449cd83d6 0xa4444349cf9256)) (q (w 0x191e323887310f2 0x1ed2443c60b0c81 0x10cc38187b5904a 0x140422b44338242) (w 0x26a60bf89a88e07 0x24824e8c34f087d 0x25724e9c91b0902 0x19da4eac93b0902))) (q (q (w 0x18744d249d78cb2 0x276614589c2934b 0x5124edc1891119 0x1d44125414582ee) (w 0x19124eec3230ef2 0x121448149df8b5e 0x187c31f490391f2 0x844106826293c3)) (q (w 0x278e1a784408423 0x98a4f2c22b0671 0x106429b49e78eb2 0x2264240889e93d3) (w 0x27b6118824693d7 0x27be30f862312a5 0x19ea4f8c51308a9 0x1b0437749f38b82)))) (q (q (q (w 0x1b2636487048d83 0x1bbe30586151289 0x266447b828f11b9 0x1cf43ed87a48e0b) (w 0x19024ccc1ed0756 0x189432049f58c46 0x27e62da864293ef 0x185c4fdc2d50cf1)) (q (w 0x5fc185833693fb 0x7b4362873e93ff 0x1d3c41d88228e7f 0x280e21084429403) (w 0x281645289af114d 0x52a503c62b04d1 0x17e42a54a098616 0xb6430b86789417))) (q (q (w 0x283e289898c941b 0x22aa375c81f0dd5 0x9f447a4a1182ee 0x9cc46f4a1391ba) (w 0x2252509ca130512 0x1d3a50ac89104fa 0x171433d4a179076 0x1f943aa4a1989b6)) (q (w 0x28761238a1b8f72 0x28861188a1f8862 0x288e3fa88150f6d 0x2832512c54b0862) (w 0xb641294a278cb2 0x26d630f89b49453 0x18fa515c7e50f71 0x65c47b4a2d8516)))))) (q (q (q (q (q (w 0x8ac0f24a2f91fa 0x62c0c489209463 0x62c0bb88b89467 0x28d62db867a82ef) (w 0x10c451bc9c51045 0x28ee42187fa9473 0x196c2504a3d8fe2 0x29062d981e2947f)) (q (w 0x9aa521c4cf0a59 0x1cf40f64a458c56 0x291e30f86408e7b 0x1772524c4d31419) (w 0xf342f64a4b87da 0x126c1e583b2949b 0x293e29a853707d6 0x2822528c22b066d))) (q (q (w 0x482504c1870a0e 0x18c413541218966 0x28a252ac8c714a7 0x16cc5184a298c2e) (w 0x62416b83389463 0x1d463a8883c94af 0x21da021c04301d5 0x23d252cc87504ea)) (q (w 0x296652c8281051a 0x1caa52dc2ed04c5 0x1de252ec74f1076 0x155a396c72d104a) (w 0x11e431e477986a6 0x297e310863c904b 0x1ae2530c6590d19 0x1c39c8a63903e)))) (q (q (q (w 0x1c53187a094cb 0x5c0e94a638756 0x29a6118824294cf 0x113a535c81f0f41) (w 0x20ec3ca4a6d89ce 0x8c41314a6f8f66 0x29ce0d1854a94e3 0x10b2361c6c50d85)) (q (w 0x1e54362c6c70f66 0x1f0e3f287c294eb 0x29c253bc1a303a1 0x196c3044a7985da) (w 0x29f604d842e94f7 0xd0448d4a7f8962 0x118c31e4a819246 0x17242f64a838c1e))) (q (q (w 0x1e663f28798950b 0x1b2c37c4a878e62 0x2a2634d89468df3 0x224a545c3410859) (w 0x18445164a8d811e 0x1ed63da883c945b 0x1a41ec1790665 0x279a35cc6bb0d72)) (q (w 0x18342a846bb8d9a 0x10d4537838c8d9b 0x10bc3de8a6c871b 0x2a3e1fc85ec93cf) (w 0x23ca548c58b071d 0xe45484a938d36 0x23e41a088fe9523 0x244c1a0890a952b))))) (q (q (q (q (w 0x1cce3658732952f 0x1d7a54cc79b03aa 0x1b2c3ab475f8d96 0xd241a189328d97) (w 0x299653281ec8eaf 0x98a39cc73903d9 0xe41c74a9b8bf2 0x1e863d083aa953b)) (q (w 0x1bca54fc5c10aa5 0x1e523a7c74f1076 0x1fcc3954aa18fe6 0x2a9604a82469547) (w 0x1bd43cbc8150f2d 0x2a3604a8a8c954f 0x10c2553caa701b9 0x188431f4a6f94de))) (q (q (w 0x2aae4e286f29553 0x1a556c4ad0859 0x10ba359c6b50d66 0x10ba35ac6c70f66) (w 0x9d431f46c78962 0x1cbe40a872e955f 0x1b2c5524ab18dea 0x2ad6555842e9567)) (q (w 0x243a55bc6590d1d 0x22ba55cc91f04f6 0x11e41be4abb8176 0x2afe04880dc957b) (w 0x2b060d1858b03a5 0x10fa37dc82f0df5 0x2a0c55e4ac387a2 0x279a55ec60f0c7a)))) (q (q (q (w 0x15324f3c09b0962 0x190a562c7e50fee 0x1912563c47d0c1e 0x210c3944ac9890a) (w 0x18f23acc7591597 0xbac5384acd890a 0x3ce02380f2959f 0x2b4614686110c85)) (q (w 0x2aba569c47d136d 0xf342a94aaf8c22 0x120c5684ad58aae 0x754543838e95a3) (w 0x1102543c0390682 0xf9c2974ad78676 0x2b6e39981d095b3 0x152256ec4210889))) (q (q (w 0x2b1a56fc2470bf2 0x2ac406e4ac78526 0x158c2fa868a95c3 0x2b9625c842e95c7) (w 0x27d2573c5a30c7d 0x8b419b49f588d2 0x3dc07c899895d3 0x119c20c839a95d7)) (q (w 0x183c23a86408737 0x2bbe2cb863e95db 0x18444fa4af18c42 0x2bd627f869095e7) (w 0x2bde01c803310b9 0x22c257cc5070d21 0x1ff24e7c0bb139e 0x16bc4854afb9076))))))) (q (q (q (q (q (q (w 0x17342e7899895fb 0x2bfe20c83a28b9f 0x14b2580c47f13bd 0x165c3224b038946) (w 0x2c1e4be838e960b 0x133c584c4110a6d 0x1ed63da86709617 0x151a586c7e50fed)) (q (w 0x16dc33b4b0f9446 0x2c4e2d189129623 0x1eca3ffc8150ffd 0x2a5421847b395f6) (w 0x14d258ac38515f7 0x1fea58bc40d09fa 0x2b143dc47fb9596 0x2b16335854c8f73))) (q (q (w 0x190a3fac8150fe9 0x205631085910c1a 0x2b2e218808104a5 0x99a58cc97b1041) (w 0x2c763158b1b8612 0x2c7e2c685831269 0x15da590c5c10ced 0x2c963138b238bae)) (q (w 0x15da593c5d70d19 0x10642f845778c5a 0x1b0c0034b298b4a 0x2cae313856e8d87) (w 0x15ca596c4ff08a9 0x2cc62c78b2f8c5a 0x1592599c0370725 0x13fc4c64b358a72)))) (q (q (q (w 0x29be537838e966f 0x159a3bec77f0ef9 0x2cee1b28b398a72 0xe3a59ec6730bdd) (w 0x16641d04b3f86ca 0x2c3437b4b418832 0x2d0e2658442961b 0xe425a2c09b15c9)) (q (w 0xc1c1324b4792fa 0x1c263bf87089693 0x19d23dcc7b90859 0x1a9c45f4b4b8a9e) (w 0x1a3432e83b2969b 0xeac5358782969f 0x33448b4a6b869a 0x180c34a4b51917e))) (q (q (w 0x33448a46938d26 0xd044b14695917a 0xfd40314b539272 0x116e233845a96ab) (w 0x2aba541c6231505 0x9bc58e4aaf8c4a 0x2d6613989c096af 0x1de24bbc0a112ed)) (q (w 0x15f459d47798c32 0x2d6e30985589677 0x273a5aec60504d9 0x162c54349cf8182) (w 0x2b2e30b8aca950f 0x1a12cc61704b1 0x1adc00346bf8d7e 0x1e35e80068d6f))))) (q (q (q (q (w 0x7b235ec73503d9 0x1cec0f647358e6e 0x8063a0820083db 0x8e210bc743042d) (w 0x1d2c11c47378e92 0xab63b082ac8473 0xeaa39dc79d0755 0x1e8c1d547418f3e)) (q (w 0x1d263d283aa8e87 0x12621d5c7a70755 0x1f2424c474b8f8e 0x1d863f5853a8933) (w 0x14ea3cec7ef0a75 0x1fa429d479f8fda 0x1e8e40c85fa8a77 0x17ea3d2c81d0bf5))) (q (q (w 0x20cc32b45fb9036 0x1f1e41b86568f4f 0x195a3e4c8350cad 0x210c1564657905a) (w 0x1d2e421874a855b 0x1e8a24cc83b0931 0x1f9437b47a39076 0x1c1e3bf87068def)) (q (w 0x802370c77f0dc1 0x1dfc10b42018efe 0x1db6417876c842f 0x1e2a38fc82f0e3d) (w 0x20bc35e477f905e 0x1cee417873a8d7b 0x195a29dc82f0a75 0x20c438a4657905e)))) (q (q (q (w 0x1e2e41887cc8e2b 0x1cd235bc8310d6d 0x20c43a047359062 0x1b9640f86e48e83) (w 0x1c8a38bc81f0e2d 0x207c3c14723903e 0x1e3640f878c8f07 0x1c623b0c81f0ec1)) (q (w 0x20443c247199022 0x1b6640886d88f0b 0x7b2003c811000d 0x20443a141ed9022) (w 0x1ba63ed86e88e87 0x1e3a3c3c7db0f0d 0x1f6c3d6478f8fb6 0x1f363ed87d28f5b))) (q (q (w 0x1d2235fc7db0d7d 0x1dd43b947498fb6 0x1b7e3ba86de8ee7 0x1c0238ec7750e39) (w 0x1dd439347018eea 0x1b4e3ba86d28e4f 0x1c423b5c7750ed5 0xebc4c347118eea)) (q (w 0x1f4e2fc82468eeb 0x15323edc1a315bd 0x282c12147e58346 0xafc45247e98346) (w 0x162449947eb857a 0x8cc53247ed8b1a 0x1fcc3f447ef846a 0x18bc2b947e9942e)))))) (q (q (q (q (q (w 0x206630d82549023 0x18d240dca010489 0x207e04d881d9472 0x20b620c85b30741) (w 0x152c0f983bf1331 0xd94480482f8a92 0xc3c348483191f2 0xd0449d48338cb2)) (q (w 0x161c496483592ca 0x1a844b648379282 0x1034296483b8d4e 0x175c2b748438a06) (w 0x261e19d84469283 0xe4a500c4610889 0x2aac21a4a0b954e 0x28e6258808f01ba))) (q (q (w 0x1902553c9c50861 0x2aae311860f08c6 0x2b7e0d981b914c9 0x1ae25afc6590d21) (w 0x1f407d4b618166 0x2d8e0db8b3480fb 0x1a325b2c26103a9 0x29925b3c5cb09c2)) (q (w 0x74c13181a5046e 0x2d963998b6496d3 0x22525b5c0070dd9 0x1b0a5b6c859031a) (w 0x3740498085017a 0x2dc6183826896df 0x2042184b7384de 0x2dde252842c96eb)))) (q (q (q (w 0x2d7a5bcc1c503a1 0x128c51a4b7b8c52 0xc040f5830296fb 0x246418588ae8603) (w 0xc1c18488c08607 0x14fc40b43038606 0x144c1858b7a96ff 0x185c05382569703)) (q (w 0x2e160db85669707 0x27425c3c37512f1 0xd041c94b8989aa 0xc2c19a4b8b8072) (w 0x2e3e137832e971b 0x2e3a5c8c26f04d1 0x2f45b04b8f860e 0x6340bc885296c3))) (q (q (w 0x2e5617083349727 0x1c6a5cbc3cf06b1 0x5e45c64b998d7e 0x1cec40285be9737) (w 0x2e7e0f983bb173b 0x2e8611386bd0e89 0x1ea25d1c0150a99 0xbd413147a98e76)) (q (w 0x2e9e0f985be974b 0x1e225d2c2371749 0xd2e00a834b0d86 0x29825d4c26f04a5) (w 0xc345af4bab8bae 0x2ebe2fc8566975b 0x9bc48c8b8d115d 0x2ec618182d3065e))))) (q (q (q (q (w 0x1b125d9c20504c5 0x60c5c64bb5868e 0x2ee600f8566976f 0x2eee10482031669) (w 0x185c5dec2d504ad 0xb404980dc977f 0x15243fa88269783 0x2362413c5390c6a)) (q (w 0xf8c2b14bc385aa 0xb5416988a4978b 0x2ea25e4c331178f 0x9425e5c61705aa) (w 0x2f3e30b8bcd85aa 0x2f4e1378bd191b2 0x18d25dcc01d1771 0x1b163628bd59046))) (q (q (w 0x20aa5ebc8290c69 0x144c4544bd98df2 0x2f7628988be97b7 0x23625efc3bb174d) (w 0xc2c4544be18d4a 0x2f744b64b7b96f6 0x2f8e30b825697bb 0x2cba5f2c2e104c5)) (q (w 0x2f9e2cc8b2f86f2 0x4fa5f4c5390a8d 0x6945d14beb81fa 0x2fb61378bce9747) (w 0x2fbe1de83c30a99 0x2fc65d3873f1015 0x93a5f9c42b0695 0x151a5fac26f178e)))) (q (q (q (w 0x175c3494bf78786 0x25b44b48bdd17f3 0x1a4c2e58b6297f7 0x22fc5ee830b17f6) (w 0x268c46d4bfb92da 0x16641bc856c97fb 0x14e45dc4bff8bae 0x300e21084469803)) (q (w 0x46a602cba70a99 0x16dc33a4c078566 0x302e01c83909813 0x74a606c66f0a99) (w 0x175c34b4c0f8026 0x2e0e16c8b829823 0x2ac606e8ab103ad 0x236a609c7991051))) (q (q (w 0x2f4c4634c158d3e 0x305e0b588c897a7 0x232260cc057023d 0x268c49d4c1b8d56) (w 0x2fb458e896c983b 0x24a260fc8c704de 0x2162610c6ab0d4a 0xf441d94c23845a)) (q (w 0x309e2ed8a60984b 0x2fec46d8bdb16f5 0x2e431a88211476 0x306c352869f183e) (w 0x2f6e3c687a096f7 0x234a5bdcb7b11a5 0x1cf25bdcb7b0b12 0x233a5fdc21b0442)))))))) (q (q (q (q (q (q (q (w 0x4243a54b7b96f6 0x2dee5bd88d6983f 0x7c42a485f50ce1 0x20e43f981f303de) (w 0x30ae1a2838e9853 0x6dc2a58aa303a5 0x6dc0e94aa38a72 0x2d8c1ef8566985b)) (q (w 0x30be0db85390afe 0xd62618c0391195 0x30ce22184450796 0x2dec463827514a9) (w 0x2c45e086b8986b 0x1a8c48c40b1816e 0x30de34d892a816f 0x30e6311846308ad))) (q (q (w 0x165c4a04c3b8842 0x30fe3af8802987b 0x31065bd8c3b1199 0xfec1fe8b770e91) (w 0x1e5c0ea8b8b17f6 0x1bcc37a89c50e5e 0x2e2a621c3410b16 0x2a8c3cd837307f6)) (q (w 0xc640cf8a8716ca 0x2dbc5b087910e72 0x162c62180bd1782 0x2a1e17482e30682) (w 0x1e5c2a38bdf1715 0x98c3ad875d0fe6 0x2d844038739046e 0x162c29c8aa3034a)))) (q (q (q (w 0x30f446a48078682 0x1aec3944b658c46 0x1ce40ea82370d77 0x6945b0819f100e) (w 0x201e1a0858b1546 0xb3c0ea872d0645 0x1d9440381eb0436 0x2a8c0d2819f16c2)) (q (w 0x236a396c3410b16 0x1aa4396880796ca 0x1a8c1a08a390476 0xb645f14b61950e) (w 0x17641bd857496cb 0x6dc35188068aeb 0x2dec46988cb16c2 0x30d46188c411192))) (q (q (w 0x251c28988b4900f 0x165c1bf48b58d46 0x118c22c83eb1506 0x188c05c88b50842) (w 0x24ec28988b2916b 0x232445a8b7a96c3 0x2a4245ac807186a 0xeac1b984a514ea)) (q (w 0x2da253ac3410f22 0x1d7c39981d50442 0x162c1fd8b8b0f36 0xff43f0852496d3) (w 0x2a4453a8797095a 0x1e441a0837386e6 0x2e2c10d8a988fc3 0x162c3f083fb16d2))))) (q (q (q (q (w 0x74a3f0c0bd0166 0x1b0c37a81a50e5e 0x2cc05e87e116de 0x28e43548a870e5a) (w 0x3012396c3410b16 0xabc5f147e18392 0x1df43f987e10646 0xfec5c5879b0f2a)) (q (w 0x162c1a086a9074a 0x1f865bb83aa8f37 0x1e44405879b06e5 0xd0406e8b6f0102) (w 0x1cb413081b5036e 0x148421643738476 0x1bd44e287970726 0xd042c583730de6))) (q (q (w 0x1aa42708b6117ba 0x2e445d43738172 0xdcc4b285130e5b 0xb6450c43738d46) (w 0x22d41b988c88f37 0xdce6188c35100e 0x942403c309118d 0x223a45ac611050e)) (q (w 0x28e445a8a7585a6 0x2aac01c88cd0682 0xdcc46588d3050e 0x29d4128437396f6) (w 0x29d6053888e916b 0x22d2543c22d0671 0xdcc60b828702c2 0xeca1b9cb7b0c22)))) (q (q (q (w 0xd741cc4a9994f6 0x2c461578b109557 0x18445b4c5af0c79 0x2dec1b9846d0c46) (w 0x2dee2ed8a8486e7 0x2e2e2e284d51315 0x18f21b9c373119d 0x9342214bdd8c3e)) (q (w 0x16bc2444bdf8cf2 0x30161b18bc497c7 0x16e619f85b90a8d 0x10b260bc3cd06b1) (w 0x98a618c7f71456 0x175261ac2e90376 0x14242294c41901a 0x175c2cc856c9887))) (q (q (w 0x2ffe3148bfe988b 0x10d24a0c59b1281 0xdfa623c3490126 0x19022b5c56b07da) (w 0x23aa624c62308e2 0x1bb40684c4b8b46 0x11e44ef46ed800e 0x313e2048534989b)) (q (w 0xe0a628c063028d 0x183c2224c5387d6 0x14a6294867898ab 0x221a213c4270c11) (w 0x110262bc4830c4a 0x170433a4c598996 0xe3a62ec61318b7 0x31861b28c5f8682)))))) (q (q (q (q (q (w 0x17ca631c41f0099 0x18345234c658b86 0x1d419b4c678906 0x31a6311888680eb) (w 0x31ae471858111d9 0xd944b78b670ac5 0x1acc3c0834c96cf 0x31be57888ec98db)) (q (w 0x1a323dcc3410f71 0x1ef45454c718bbe 0x28ec59d47bd92de 0x2b9e3068ae698e7) (w 0x164431f4c758c3e 0x17a41984c778c42 0x2d405f86c298f3 0x18fa63ec3ab18f7))) (q (q (w 0x16bc31f4c7f8c16 0x16a423686429903 0x32161a08a249907 0x10fa643c5390afa) (w 0x280a644c47306a6 0x132c33d4a0388be 0x323620c85f29917 0x10d2647cb0f0861)) (q (w 0x10242964c918682 0x106429a4c9389fa 0x10ba64bc467192b 0xa0c4f24c99891e) (w 0x326e118824493cb 0x14c251cc1611471 0x286c1224c9d832e 0x269623b89a4993f)))) (q (q (q (w 0x14b2650c8210c69 0x14ca651c41908ce 0x10642974ca5883e 0x30463138c10994f) (w 0x283a654c627164d 0x2b62655c42108ca 0x140c3494ad989fa 0x184c5904cad8bb6)) (q (w 0x32c604d8244995f 0x2f52609cc130c69 0xb5c33d4cb38fe6 0x32de1158a56996b) (w 0x3b265cc22b13fd 0x19e265dc28f02fe 0xa0c1274cbd85ae 0x33061a98444997f))) (q (q (w 0x1a4a661c5930ae5 0x2922662c5db0a2a 0x18545a14cc78cb2 0x332e2e286749993) (w 0xa544fc4ccd8946 0x333e36587f893f3 0xa4c241819701d9 0x10e0be804299a3)) (q (w 0x912669c5af17b9 0x1c0a66ac8170e9a 0xa4c624470388d2 0x5f402080e899af) (w 0x182c23a8b4282fb 0x11f4307864099b3 0x30e62878c3899b7 0x3b266ec5db0d25))))) (q (q (q (q (w 0x191266fc2930312 0x2a42670c4830526 0x18f2400c8010f32 0x33963108ce38b2e) (w 0x18f2673c59114bd 0x188c31e4ce98b46 0x18f2676c60b19d7 0x14da677c62308d2)) (q (w 0x188461e4cf1882a 0x33ce0bd8530987b 0xd6267ac0950861 0x27e267bc5c10b8a) (w 0x108450049f9890a 0x330630c8cc09403 0x108423086151711 0x33e616482449713))) (q (q (w 0x1a4c4eb85e30669 0x33f62c6863499f7 0x1e267fc28f01d1 0x128c4d14d018326) (w 0x341627f8c969a07 0x14ca683c2d3197d 0xb544f94d098a0e 0x343616a89e49a17)) (q (w 0x18d262dc65918b5 0x2040754d0f8b12 0x28fe27c8a3e9a23 0x3aa51bca370c69) (w 0x327c2184d138046 0x13ec32e84a09a2b 0x34662d886449a2f 0x16741bc86230ae5)))) (q (q (q (w 0x347605080ec9a37 0x347e30882870c7d 0x32ba690c2d913e5 0x17c2691c65905b2) (w 0x8c44c7440b8816 0x349e1a983989a4b 0x115a694c37f08a5 0x184c62d4d2b884a)) (q (w 0x151c2518c0898b7 0x34be24289c29a5b 0x34c62658615087d 0x34ce052861d04a9) (w 0x31fa5d6c62b1759 0x183431f4d358b2e 0x34e611283229a6f 0x120469dc04701e1))) (q (q (w 0x309e2818c269a7b 0x34fe315830d04d9 0x2dea6a0c2d904ad 0x29925bdc3ad081a) (w 0x98c61a82e300f6 0x350e1b58a6c986b 0x1884242860b0c85 0xe641f683829a8b)) (q (w 0x10f621e835c9a8f 0xdf22b6c6270ad9 0x35262b785710c5a 0x2cec1b281cb071d) (w 0xf0c24783aa9a97 0x15b62eb856c8787 0x225a4dbc475136d 0x83c0df4d4d85b2))))))) (q (q (q (q (q (q (w 0x270a0dfc5630ace 0x61c5c64d4f84fe 0x22c04e86c29aa3 0x12fc2128a3e9aa7) (w 0x355613c8264947f 0x310a3f7c7ef0489 0x1bb2621c629084a 0x92c1188235002e)) (q (w 0x20426abc42b048a 0x13244e848118b2a 0x1cf406786be93a3 0x356e1eb83709ab3) (w 0x347a6aec7490f91 0x16c431f4d5f8b2e 0x9d431286111ac3 0x35962418a469ac7))) (q (q (w 0x3726b3c3410a95 0x10741d14bd997b2 0x35ae2db85489ad3 0x10ba6b6c3791661) (w 0xcc06e4d6f946e 0x35ce2e289d69ae3 0x35d631484ff16bd 0xcca650c97f1941)) (q (w 0x35e616a8d7782fe 0x330621084611981 0x35ee2eb8627156d 0x35f6308828d1891) (w 0x11726bfc3cd06ad 0x336a34bc6970c0e 0x12bc2174d81851a 0x15c41f38d489b07)))) (q (q (q (w 0x29461848a509b0b 0x361e2b783ed06f9 0x11cc26681910a6d 0x176c2054d898832) (w 0x183c23c8bdc8817 0x363624186449b17 0x363e312827f0c7d 0x27a26c8c47f0c79)) (q (w 0xabc51a49e98902 0x3ce24080f2946b 0x3b40748047090d 0x288e5118a8a9b27) (w 0x19e262bc28118ad 0x181c2234d9589a6 0x2b5e0408ad69b2f 0x35da6ccc6cb1005))) (q (q (w 0x11c0754d77851e 0xfa61f485369b37 0x14da6cec6510f45 0x10ba6cfc41908e6) (w 0x16c45414da19436 0x369614988869b47 0x17ca6d3c2af16f9 0x295a6d4c5c5082a)) (q (w 0xb5c6574dab8432 0x36be20f85349b5b 0x117c5a14db1832a 0x28625a1c4210c2a) (w 0x18645cb4db385ae 0x2e5e221812f0882 0x275a21ec3cb0879 0x2944664db58c16))))) (q (q (q (q (w 0x36e630f88869b6f 0x2ce26ddc61f1a3d 0x15ec6004b398af6 0x2ede1168bb69803) (w 0x25026dec6210add 0x108461c49418c4e 0x322630c8c889873 0x1a42381c6230e05)) (q (w 0x18444fd4dbf8c3e 0x35162ce8d4493f7 0x1dd26e0c28d1a65 0x15ec41347758986) (w 0x324e2338c92904f 0x2a7a6e1c5fd04a1 0x18bc1354dc58c1a 0x2a8e2bf8aa29b8f))) (q (q (w 0x2ed25b1c57f16c5 0x10646314bb5896a 0x37262d18dc498c7 0xfec0148d530fc1) (w 0x1f861c5838f07fa 0x372e25284ad0755 0x3482539c53914e5 0x2c7c6354d2189a6)) (q (w 0x15ec6598a72963f 0x17fc2fe8b6698d7 0x1f925b3c7fd0f7e 0x1fcc3f48a8b1b4e) (w 0x161c31a8823138a 0x206e40d86349b9b 0xa7c03d8bb914c9 0x7441238243040a)))) (q (q (q (w 0x1d7c39986cb14e2 0x90a6e7c1b70462 0x1b2c6e781d103e2 0x373e0db82310e66) (w 0x2eec10986bb03a1 0x1aee5b181b70afe 0x545dc807b0d7d 0x285c3f982470a96)) (q (w 0x68c29c82310e56 0x2c1234dd18afe 0x373e11886cb1b9e 0xefc5d3864d0f49) (w 0x1fe42a58549105e 0x37440e981d11b9e 0x30bc39e86bd100a 0x1aec29c81b70afe))) (q (q (w 0x1e9235dc1a30462 0x193c3d2482f8caa 0x1aec41783bf173a 0x1fe42a5854903e6) (w 0x74c0e88c2f1b9e 0x1e9629c81b70afe 0x229c48389771115 0x91a417c61f1256)) (q (w 0x940e94dd18352 0x286c12540258372 0x128c157842f1ba7 0x9526eac6750cee) (w 0x131c5064dd7851a 0x16c463f4a0d8cb6 0x1ece3d98b3a9bb3 0x1fd46a5cd4b0a95)))))) (q (q (q (q (q (w 0x1ec43db8a3b0f2e 0x19ea6edc5391516 0x354c6e54ddd879a 0x37865458ddf8862) (w 0x152a6f1c5b11b1d 0x12326f2c247199e 0x379e29885330832 0x37a614f82a104c5)) (q (w 0x23a26f5c3650ac5 0x37b6488895716c6 0x30426f5c5391bd5 0x18ac3044c118cb2) (w 0x11cc2964def8cb2 0x2d6445f4df18832 0x2414444891712da 0x2d41b58a629be7))) (q (q (w 0x1f5c27b4df5889e 0x11726fcc7411bef 0x10b26fdc629084a 0x37fe1d58dfd8952) (w 0x27a700c6c318da 0x364a701c6b30dc6 0xf641c84e058512 0x6b2703c361089e)) (q (w 0x88c2034e0983de 0x383634c88da9c17 0x111a707c22b03b9 0x13a44a94e1186b2) (w 0x139c46044eb89d6 0x25b2275c4eb116e 0xa146994e138d3e 0x384e3528e129c2b)))) (q (q (q (w 0x256a70bc69912b9 0xfa42984e198d32 0x31c0678e0287d3 0x13442994e1b8182) (w 0x9dc1324e1d882a 0x117c6984e1f860e 0x102428185329c43 0x38961858af89c47)) (q (w 0x1f6a713c2771639 0x208c3658e298fe6 0x254715c6351056 0x98c00e80d29c5b) (w 0x1b0c3c8837081a7 0x13b427889989c5f 0x19f6119867c9c63 0x2452719c3f90be5))) (q (q (w 0x9f448b4e358c42 0x16943bc4e379112 0x38ee2d48cec9c73 0x77271ec05f027d) (w 0x11442740418082 0x15241df85be9c7f 0x39060d1853914e6 0x1cf437e821517d5)) (q (w 0x1b3a5f5c6bf0d72 0x2e640d54e438d66 0x39163068de29733 0x363c31f861f1231) (w 0x392630f8a609c8f 0x221a725c60b1bc5 0x12446ae4e4d88d2 0x35764e287a3085e))))) (q (q (q (q (w 0x25aa727c5391909 0xe2a728c61f0c42 0x3772729c3fb06c2 0x68c1234ddd8796) (w 0x65c23585369cab 0x127e24f81049caf 0x39662788361089d 0xd941b38d530f39)) (q (w 0x397603d8e029cb7 0x397e27284e30f41 0x298a658c2bd1961 0x2640448e61867a) (w 0xd9c1b08ae5085a 0x11ee23d84409cc7 0x208a6afc6211abd 0x163c2b746b58d6a))) (q (q (w 0x399e0d181d69ccb 0x39a630e80a504a5 0x39ae3d0878d06e1 0x2b6e6878adb1055) (w 0x320a736c1b714e1 0x34a2641c6230c1a 0x752694c6230842 0x7f435d4e6f836e)) (q (w 0x8c4736824305ea 0x1ca451d897f142e 0x68c39587f30a92 0x376a738c57f0a72) (w 0x39c40e84e738682 0x39de0cc85369ceb 0x95273cc6270d1d 0x39f630b8e7b84e6)))) (q (q (q (w 0x1e8273fc2731a65 0x1ae470184ab096e 0x38862108e209d03 0x1522741c44d1671) (w 0xb72742c1f503fa 0x3a1e12882550142 0x15fc0db81a31ce9 0x8cc11a8ade9ceb)) (q (w 0x3a2e30c85529d13 0x29ca746c31304d9 0x6840eb4e8f8682 0x390e721803c9d23) (w 0x3a4e315830d15f1 0x1d7c51d8baf04c5 0x18d458c844e975f 0x3446688842e9633))) (q (q (w 0x25ba74ac03903ad 0x11cc4164e9792f6 0x3a6e2c28dda9d33 0x3a760df86bf0e49) (w 0x2a862a38aa10715 0x90a74fc0a301d9 0xd042184ea18346 0x304e60983909d47)) (q (w 0x2a9a752c2330485 0x3a9e04a8aa78682 0x3aa6280845f0a5d 0x75a755c3411bf9) (w 0x101a756c19f0442 0xd242a547a98f52 0xdb459c4eaf834a 0x25440e41b98372))))))))) (q (q (q (q (q (q (q (q (w 0x3ace01c83929d63 0x1cf2297c41b0a5d 0x4ba173c2f105ce 0x134c65a42f180b6) (w 0x3ade50b8bd49d6b 0x17ba75cc0471059 0x17d42b24ebb883e 0x3afe01b83909d7b)) (q (w 0x3b0653881c90485 0x74a069cb6b01a5 0x2dae0d185391b9e 0x3a7a6e7c46f1a75) (w 0x184c2a94e9f8312 0x3b160cf873c9d87 0xdc400d802103a9 0x113c00f8e5c8043))) (q (q (w 0x3b1e31a882112f6 0x69600581a503ad 0x10b2764c5071759 0x123c2164ecb98da) (w 0x3b363c483ab069a 0x228c4b48cc712d5 0xaa43a54ecf92ae 0x151c40b8bf30553)) (q (w 0x14e46fa85bf0caa 0x2140498c7b1016 0x2fdc2164bf392f6 0x2fcc56f4bf7868e) (w 0x24c06c8ead03aa 0x34fc45f4bf3810a 0x229c69f888c9da3 0xf7c2ea4ed3912a)))) (q (q (q (w 0x209c0e48b351672 0x2eec4058813174e 0x28ec63d86a11dab 0x2fdc0498ed79042) (w 0x208c4e287f30a72 0xd346ff4ed98c6a 0x141c41d4dff8f12 0xb645fe4edb917e)) (q (w 0x14cc76d8bfd8c2e 0x22e276dc6a10832 0x3b6c6f6895d1a7e 0xc8c2ea814d1da6) (w 0x8e415282a103d6 0x12ec1d48491102e 0x31ec35f87d51026 0x14e4251823b1476))) (q (q (w 0x20ac3be80b50d42 0x10bc1de80bb1042 0x208c4e284310692 0x124440b4edd8c6a) (w 0x28ec0dc8edc9dbf 0x2f1276ec6351042 0xeac5e2cdf506d6 0x1a9c76e84ab18f6)) (q (w 0x28ec4bd85390372 0xd2421783bd1042 0x18d441189c50862 0x286428283b29dbb) (w 0x5ec16c8a0d1bce 0x28343538968941b 0x283625184290c66 0x286628386a112d5))))) (q (q (q (q (w 0xcc4338185194a 0x2834451815f01ba 0x1be476e8957117a 0x10bc25180bb1056) (w 0x283631a8823138a 0x34fc76ec6a111e5 0x283446f80bb1156 0x10bc1de8ed6941b)) (q (w 0x208c4e284310692 0x2f143d04ed78c6a 0x2f1651d897b0d72 0x3b5c2548ee1816a) (w 0x208451d85390372 0x10c41a4842f077a 0x3b5e31a8823138a 0x3b8e3a187d10975))) (q (q (w 0x283606a844b1419 0x22f40c28a191bcd 0x89476b886712ae 0x112c2148633141a) (w 0x10bc25180bb01aa 0x283631a8823138a 0x31ec64c87d50975 0xef4410897b089e)) (q (w 0x208c4e2842f0862 0xe7420c848a9433 0x189c530439d873e 0x21ac4348ed78bae) (w 0x2eae3178baa9dcb 0x61445788bf1182 0x18cc3508de71dca 0x3b9e22584291dcb)))) (q (q (q (w 0x3b9c2458d6910c5 0x13840af80dd0066 0xe741af844f1432 0x35422584290c66) (w 0x20844bd882b0df2 0xcec21784a30176 0x18d441189c50862 0xea425d48638b32)) (q (w 0x2864010c0211ad3 0x31ec0af87910faa 0x1be4431802301ba 0x10c41de882b0e66) (w 0x18d441189c5085e 0xd241a086a70ab6 0x18d441189c50862 0x1e443ea802090c7))) (q (q (w 0x138477288d08043 0x8c1ce835f089e 0x112c319832101ba 0x1be4214859901aa) (w 0x2ec410897b1056 0x10c4217833b0946 0x89431a8823138a 0x218e50688630d4e)) (q (w 0x57c3508bfd1131 0x128c41586f901ba 0x18d441189c5085e 0x107c0c28536941b) (w 0x1a9c5a98a0d15ee 0x123421784a30a7a 0x10a406a86330896 0xd0449880bb1166)))))) (q (q (q (q (q (w 0x18d441189c50862 0xf7439d486390c6 0x218e3558862941b 0x230a57bc6a711e1) (w 0x141c652486390c6 0x1a9c5b288d897fb 0x22945d688a69dcb 0x1a843538ee5112a)) (q (w 0x22345b288be9dcb 0x2fcc27086a71dca 0x2ec040882b0e66 0x28ec0dc808f0d4e) (w 0x27143f98bf710c6 0x18d441085391046 0x318601c8c6097e7 0x218c5f986a71db1))) (q (q (w 0x18d4414879918c2 0x228c5b2896897e7 0x141c186869298c3 0x245c45f896d0bae) (w 0x3b961868d7a9db3 0x2d9444a888d114e 0x255a630cc611db2 0x22e44ad895d1dca)) (q (w 0x2ec3508c611222 0x2fcc353808f0102 0xdc25f9c6ab10c6 0x31863c883ab1d56) (w 0xb6426989a31db9 0x1b0c6304edd8c2e 0x23a476e8af69dcb 0x2fcc431808f1122)))) (q (q (q (w 0x2bde1a3842c90c7 0x1b0c6e58bf38756 0x218e35588629dbb 0x218a773c0c714c5) (w 0x9bc5a448638182 0x245c4948b49917e 0x23245f688c69dd3 0x218c21784a91dd2)) (q (w 0x18d441189c50176 0x353616a8d4c9dd7 0xaa62fb82a90471 0x229c44a8b57112d) (w 0x185c6a682569ddb 0x205a778c0811ddf 0x12a4779c64d0552 0x3bac0478ef11dd2))) (q (q (w 0x3abc5fb86bf178a 0x2084431823b0a72 0x18d441187f3138a 0x3bae05d80bf016a) (w 0x24aa4d6c9ad1255 0x248448488b11d92 0xa9615282389de3 0x19ec32d85c50765)) (q (w 0x3bd646482d513fa 0x3bd25b9c62f16e5 0xf5421784a310c6 0x10c41a083491c5e) (w 0x2d405f8823138a 0x20844bd844f1dd6 0x18bc4b54ef58c6a 0x2d525c8cb571722))))) (q (q (q (q (w 0x282429986930836 0x22fa77bc1870a0e 0x25a448b892916e6 0x246477b891096e7) (w 0xc0c5c888af1216 0x12bc34c88c91df3 0x128c1a08ef516e6 0x2714431842f0862)) (q (w 0x3bac05d86351046 0x75c10181c49deb 0x218c7774efb83a6 0x3bf677a808f0102) (w 0x22bc42c8bb71231 0xc0c1698b91176f 0x1b434c8eed1192 0x3b9402c83d707c2))) (q (q (w 0x67c77e8b73176a 0x1acc39086d51df6 0x24c06b80d90d6e 0x2ec7758ef5011e) (w 0x218c22780b5017e 0x271441586e10e66 0x18d4410897b1046 0x216c65289209723)) (q (w 0x244420d85329dcb 0x3b82775c90b10b2 0x28ec0dc8b911932 0x14e45fb8eaf1042) (w 0x18d441189c50fe6 0x246466389109dc3 0x35347788ba9112a 0x9bc1324ba98c2e)))) (q (q (q (w 0x13b44648303118e 0x3b840428bc50176 0x14e40dc8eaf17ee 0x208c3f989c510c6) (w 0x2e4431a88211476 0x286450687ca978b 0x10c41de8c990976 0x283641189c5085e)) (q (w 0x139450ccc7b1b95 0x18d441189c5085e 0x13c42798ef09dc3 0x13c42798ef89deb) (w 0x208c4e2842f0946 0xd244648ee118fa 0x10c464c83bd0682 0x18d441189c5085e))) (q (q (w 0x2ec2768ba89df3 0x218c4644ba989c6 0x2fd65fa89169dfb 0x9bc12782d31dd9) (w 0x3bbc5fa8699118e 0x3bf477c808f0102 0x3044318b91178a 0x134c6f348639186)) (q (w 0xc2c6084b918322 0x6b40f48238978b 0x124477d881717eb 0xd8463e87210e36) (w 0x1adc35f879d0072 0x2d40608c7b18da 0xef44bd844f017e 0x2594690895c9823))))))) (q (q (q (q (q (q (w 0x185c76989a31a43 0x225469189189df3 0xc840eb4d239226 0x3bf600780171782) (w 0x25b277fc36518da 0x3c0648b88bf1a7e 0x304277fc3bd1dfd 0x10c44648eff1dfa)) (q (w 0x1ccc37c823b085e 0x113c41189c51056 0x2d431a882112f6 0x34fc4954efd817e) (w 0x712781c6991dff 0x38240d681d503ce 0x3c0c4944f059df6 0x24244588eef1e07))) (q (q (w 0x7d418283229e0f 0x38240d681e903ce 0x34fc26988b8860b 0x3b4c16c8d211df2) (w 0x1a9c7804ed39a46 0x3c1c35586a11da6 0x218c77e8081011e 0xce2769c0bb0182)) (q (w 0x244a77cc2d504de 0x128c33d8ef90b82 0x2e3c48c4efd85aa 0x86477e4b8f9182) (w 0x5c5e081d7029a 0x1be41b28c6d001e 0x2d4060882b0e66 0x20844bd844f017e)))) (q (q (q (w 0x27142178431077a 0x15ca77ec6351046 0x24542c989fd0c06 0x86477c89131216) (w 0x5c5e081d7029a 0x3bf46088343001e 0x20ac39986f90476 0x25ec227835f0182)) (q (w 0x10bc21884a31042 0x3bf631a8823138a 0x2d4608836518d9 0xef44bd844f017e) (w 0x2ec65d88eec9823 0x3c1e18a8ee90d32 0x3c1a5a4cb49122d 0x53410c8b4915ca))) (q (q (w 0x3c00b8bc103ae 0x10bc2188efd1822 0x20ac39986f90476 0x2ec0608823138a) (w 0x2eda77ec6351042 0x3824127807304de 0x2e4c19a4bb78476 0x80c10c806100da)) (q (w 0xb4c5db81d303ae 0xf0434c8eed0606 0x380425a842d076e 0xd941b58bbf1dd2) (w 0x1b6c390871b1e0a 0x35c06c86b70d7e 0x3bf4040808f0126 0x2fc05d8ed3062a))))) (q (q (q (q (w 0x8ec22780c1016a 0x20ac370873310c6 0x20844bd8823138a 0xf641d54b938c6a) (w 0x2d463d8c6d1816 0x3bd439d4bb7889a 0x198425d87cb0642 0x3c0c4584e018a3e)) (q (w 0xab2700ce011212 0xc847004ed380fa 0x57c0ae8ee49c03 0x30425184e11c02) (w 0x1ccc00b81d70176 0x2f0428f814d001e 0x326405f83bd176e 0x218c41487990862))) (q (q (w 0x2714217882b0df2 0x38065c986351046 0x3b964848eff1161 0x2e3c3e584f10e75) (w 0x198416a89af0976 0x1a6427b4b8f8946 0x147c3a187d91deb 0x2ec618a8bb08fb3)) (q (w 0x2d245d884f10fb1 0x86428f814d171e 0x18d4415873303ae 0x2d2477c8eea8fb3) (w 0x38043ec8ae502ba 0x75c0a6851f0432 0xd0c00780171782 0x218c06080bb176e)))) (q (q (q (w 0x138441487990e66 0x1be405f8b931932 0x10c41de84a31056 0x18d441189c5085e) (w 0x13c43538ee48fb3 0x271472f8ecd0976 0x1b0c05d808f1046 0x21435987cb0d72)) (q (w 0x123c06080bf0126 0x20a43cc842b071e 0x2e3e22680d90c6a 0x13dc700c6a11191) (w 0x2e3c1d284ad1dd7 0x1f5c05d8b93091e 0x1f6404980850d6e 0x101a5c7c863017e))) (q (q (w 0x3b9418281d7044a 0x31b41d484ed1816 0x113405d8bb71cbe 0x1c6c3d5876f0d72) (w 0x30405f86b70d7e 0x2ec775476f8476 0x302e05f86b70fae 0x24244588bad1255)) (q (w 0x302c27386ab1842 0x10b43b783a5074e 0x1ccc3be8863171e 0x1e6441189c51056) (w 0x2e4c27086351052 0x2ec06080850126 0x1dbe3ec80d901ae 0x2e3e0bc81911171)))))) (q (q (q (q (q (w 0x1cc127826f1845 0x2ec4097821900a2 0x13c477682d3171e 0x128c24783ab07b2) (w 0x7d43384051862a 0x8640eb81ad03f2 0x3bb47748b8f1762 0x2edc24a84ed1752)) (q (w 0x8ec72f8051085a 0xc5405d80bf0182 0xc547778ee880a3 0xe9c1d284f70d32) (w 0x3ba45e58d2280e7 0x14403984e70d4a 0x1f5c38d876f062a 0x1adc35f86c30d72))) (q (q (w 0x20ac370873310c6 0x1e644118839138a 0x2045c986351052 0x3040428093011e) (w 0x36406b80bb017e 0x196445340518fb2 0x1ce4f98c5d05b2 0x3c123b7c7c9102d)) (q (w 0x1adc35f87210e36 0x39bc70481d28fb3 0x1afc717871b036e 0x25b469088a690c7) (w 0x2ea62d2839c9727 0x2ec648b89af1231 0x302e35c83b90f41 0x308e0e98e0903a9)))) (q (q (q (w 0x33ea690cd23122d 0x258c0bc830b0c2e 0x2f1c45088bb12ca 0x14602888c299f7) (w 0x348e007838918d9 0x3b8428f800f01b9 0x10c4217882b0df2 0x147e31a8823138a)) (q (w 0xb32661c6271985 0x68c12582331d0a 0xaec7204ee191ee 0x241a775c1a30496) (w 0x23d4777c8ad1382 0x205c77086a11dd6 0xea42488e2f0a72 0x3b8635f87690976))) (q (q (w 0x68c775c66f0495 0x141c6f34ef99c5a 0x5ec34c89071dfb 0x3b8477c88ad11fa) (w 0x112c21486330682 0x3043f986cb01aa 0xef425180bb017e 0x208c4e2842f0862)) (q (w 0x113c63d880b0faa 0x20ac05a882112f6 0x75277fc1070c6a 0x18ac4b54f03841e) (w 0x2d6a783c26b0c5e 0x244c48b8f098b82 0x23243508f071e17 0x2d463683650676))))) (q (q (q (q (w 0xef44bd844f017e 0x2714218842f0182 0x3c3631a88211046 0xd8478684a918f9) (w 0x2fc05a8eff18da 0xef4410897b089e 0x208c4e2842f0862 0xb843454eff8c6a)) (q (w 0x2a9431785f704d2 0x68c77883df124a 0x242449483ab1bea 0x241a317c44f11ee) (w 0x22b448288fd1d92 0xaf41254f0d91ea 0x3c34788c1a31e1f 0x3b84255862f0d42))) (q (q (w 0x30442087f30d96 0x2fc21783bd0176 0x113c63d880b0faa 0x20ac05a882112f6) (w 0x208c4e284310682 0x3be4449462f8c6a 0x20ac365862f15ca 0x18d441189c5085e)) (q (w 0x1a84453462f9dfe 0x2234452889f1d92 0x31f2770c895112e 0x113c1b08f138956) (w 0x3b8425483aa9e2b 0x18bc63683611e2a 0x2d40608c7b1dfe 0x25ec22780bb017e)))) (q (q (q (w 0x10bc21883bd1042 0x18be31a8823138a 0x7c416681ed0ecd 0x2a94125823303db) (w 0x444125476791ee 0xc8447b87671dff 0x2714217882b0d96 0x1d9e10186351046)) (q (w 0x23dc78ac66d0495 0x23f45fe88569e2f 0x1a641258907115a 0x1d9c78b81670636) (w 0x2f040e981d7029a 0x128c317800f002e 0x1ccc37c842f0862 0x208c4e2882b0d96))) (q (q (w 0x3bba317c0bb0c6a 0x25447b88f50d42 0x2ec060829d0c5e 0x18be31980d500a2) (w 0x92c0fec1fd0b7d 0x231471681a30ecf 0x31ec405882b0d96 0x27142178431077a)) (q (w 0x1ba78bc6351046 0x1cf410e81d5041a 0x5c424888170466 0x67478984bb00b2) (w 0xe1c1b0879f1df6 0x348c63680dd06ca 0x1ccc37c8f171822 0x2ec060882b0dc2)))))))) (q (q (q (q (q (q (q (w 0x31ec3ea86bf062a 0x1b5435b87210e1a 0x25ec22780b50d66 0x10c41de80bf1042) (w 0x18d441189c5085e 0x3bdc34c89069823 0x23f454a8f13860e 0x14f477c88f5115a)) (q (w 0xd8463e4f178946 0x30442548f1718da 0x1b2c2178431077a 0x30441189c51056) (w 0x113c05d80bf016a 0x304631a882112f6 0x4bc1e9822d00b5 0x134c75a82d7066a))) (q (q (w 0xc1c5c788fd120a 0x241a78bc8ad11ea 0x34fc4834f199dee 0x22b478b86991e37) (w 0x20404a8a8d11ea 0x304605d80c11822 0x92c119811103d9 0x7b618a88c5154a)) (q (w 0x22b447e8f1311f1 0x7b478a84a311ea 0x5c0e981d70406 0x2f0421784310686) (w 0x18bc6088093005a 0x1ccc37c80c10176 0x208c4e2882b0d96 0x31f20f6c0510c6a)))) (q (q (q (w 0xef464c8f0d09e2 0x208c4e28431085e 0x273a317c0c10c6a 0x31ec15e83ab09e2) (w 0x1b2c0d1824b141a 0x10c41de8c991056 0x18d441189c5085e 0x18be05d862e9823)) (q (w 0x2fc5db4c119822 0x20a43cc8c11176f 0x10bc21883bd1932 0x304631a8823138a) (w 0x31ec1d584f11ddd 0x3be406088f50176 0xef464c882b0d96 0xa74608842f0862))) (q (q (w 0x18d441189c503da 0x304631980d500a2 0x10c41de8c99176d 0x202c2df4bb7885e) (w 0x14fc1258e8518f6 0x1b2c3178e2d0346 0x10bc21883bd0fe6 0x27144148799176e)) (q (w 0x18be31a882b1046 0xeac18384f11e31 0x23d405d8c7b115a 0x18bc77c88fd152a) (w 0x2edc29e80c11822 0x10c464c84a3077a 0x271441586cb085e 0x18d441487991046))))) (q (q (q (q (w 0x9b2317c1ed00a2 0x2544624bb78c56 0x3bbe65288569823 0x18be31780511821) (w 0x171c246841b00b5 0xb5c299812f0a62 0x106e0c884d31d6a 0x3bea77cc0511189)) (q (w 0x1cd41f187210ac6 0x74c0eb82031332 0x17e411981f11e27 0x75c77c8aa50496) (w 0x3041de8017089a 0xb421784311932 0x7b431780010126 0x271441586cb0e66))) (q (q (w 0x18d44108a3b1046 0x18be6bd890683db 0x240447b83070d3e 0x25ec05f8df50d56) (w 0x22b406088f51042 0x241425684a50176 0x208c4e2842f095e 0xb5c19a4ef98c6a)) (q (w 0x75c47b8219060e 0x2f0400b814d02d6 0x24144498ef9005a 0x10bc21884af0962) (w 0x271441587330df2 0x30447a86351046 0x2e32016c0bb115a 0xb5c3158ab70bca)))) (q (q (q (w 0x1a7c1cc8905120e 0xcec54a83f90d4a 0x5e42528b770a4a 0x18bc4824b77860e) (w 0xf5c29284af0d3e 0x31ec6fa83ab1202 0x35c35588f7060e 0x113c05f802d0126)) (q (w 0x20844bd88290fc6 0x22b406088f50c6a 0xd1c556462f8176 0x271429e8b770c5e) (w 0x112c28d848b1046 0xd7c06a84290c66 0x2ec45680c111ea 0x35c35588f7151a))) (q (q (w 0x20a43f1844f005a 0x18be31a882112f6 0x10b429283b718d9 0x3c141b2836b1b96) (w 0x1afc390871b0c5e 0x35c06c8c7b0d6e 0x20ac399802d0126 0x20a43f18823138a)) (q (w 0x113c05f80b50182 0xb631a882112f6 0x8cc74286ab0599 0x14fc552824b0ed2) (w 0xd2471681a30d7e 0x2d43f9882b0d96 0x12bc2188a7f017e 0x208c4e28095085e)))))) (q (q (q (q (q (w 0x148c06e462f8c6a 0x10c4256862f1a46 0x2fc0168095085e 0x20ac37c844f016a) (w 0x20844bd8823138a 0x2eb414c402d8c6a 0xc2c0bc82d70666 0x18bc35289048c5f)) (q (w 0x147c54686ab11ee 0x13a427088ad120e 0x18cc06a802d09ce 0x147a317c1ed00a2) (w 0x7b4016862f012a 0x69c125402d80a2 0x16641ce40518576 0xe7601688c283db))) (q (q (w 0x27a2317c1871bcd 0x331c4444aad8302 0x21d4440888b10da 0x24e40508b6496ef) (w 0x5345e0c9e91132 0x8e476a82a10646 0x1fc35f86c3054a 0x8e651d8539102e)) (q (w 0x62c16c8edb1839 0x31476c86171dc2 0x128c11c8e2f1d9e 0x25ec227801f077a) (w 0x289c4ad423996ee 0x8e4150c89f12ba 0x2f0415042398946 0x67c1678323029a)))) (q (q (q (w 0x97411b8bfb03a2 0x1da429c81b7102e 0x8e406386bf1c5e 0x113c00f84a31192) (w 0x12a44628b7712f6 0xe741d484910956 0x20ac399877d1042 0x8e61a083490c6a)) (q (w 0xa8643b8ec910dd 0x21c2152c17b1df9 0x3b2449d42cf873a 0xc8a3b4c90b1166) (w 0x2cd4413814d0392 0x1da42ea85bf13d2 0x30765ac88b89783 0x2f04663c91112ba))) (q (q (w 0x7a40f582b3054e 0x14e477888171aba 0x3141b884bb1be6 0x201440680c700fe) (w 0x1d04361878d0f96 0x1df41d587a10e76 0x128c4108a3b1056 0xd2400f842f077a)) (q (w 0x208c4e284310682 0x9cc783478d8c6a 0x166420c83989783 0x2454767c4811c5b) (w 0x3b6e5e08ed9952e 0x229c0c082731a39 0x225268ec8c11232 0x347432c8a491782))))) (q (q (q (q (w 0x1acc06287690902 0x3b6a770c4bb0f96 0x25ec227835f0676 0x3b6e29e86351042) (w 0x3be641a8aad1181 0x6041cc85991179 0x3c1e24089e90832 0x189c2eb850714c1)) (q (w 0x3c5678389351166 0xd0429e833b1df2 0x6042838ca69e2f 0x2d4c4b68b510902) (w 0x3b6c12d80cd1e2e 0xdac29e835f0946 0x10c411c82cf0f1a 0x380441189c5085e))) (q (q (w 0x20844bd844f073a 0x24023c6c8d10c6a 0x329e1af836b1c5a 0x1b0c06380c51e19) (w 0x2a542408ca70756 0xef419d878d11fa 0x20844bd844f003e 0x380411c83490a7a)) (q (w 0x208c4e2842f0862 0x205a3c6c2cf0c6a 0xeac361807f0cc6 0x3b6e00f853906d6) (w 0x275441a8e2d12d5 0x3c5e1a0853d0676 0x27a4716818b1145 0x2f044854f198902)))) (q (q (q (w 0x18d44108edb1e32 0xd7c1de833b0946 0x2d3a5e0c3410692 0x189c2eb85071c3a) (w 0x226449a88b30316 0xf541b58f171e0e 0x33406386c30756 0xef419d84a31782)) (q (w 0x25ec227801f06be 0xd041a486351042 0x3144dc88ac969f 0x62c65383ab0d86) (w 0x2a5448388930902 0xef419d84a3169e 0x20844bd844f003e 0x8e41a4853d0c6a))) (q (q (w 0x2d3e3138c449373 0x24c44ae8edb12ae 0xb3c3c68ae51372 0x10bc1de8e010472) (w 0x20844bd844f06be 0x271421883410692 0x2f4211cc6351046 0x28bc4f4478d850a)) (q (w 0x1e3447e8a951373 0xc5429e839d10e2 0x31161858ef69783 0x2d5c43b80cd10de) (w 0x21ec43a88811116 0x284169824e994f 0x223276dc2851c3b 0x27ac06685310a0e))))))) (q (q (q (q (q (q (w 0x65c76d88a71dda 0x387444f4f19862a 0xeca78cc2851e32 0x14c42088f1d89f6) (w 0x241c2408e230a6e 0x3c6447e8a95145e 0x2f045728699194e 0x128c1ce8239062a)) (q (w 0x10c41a0853d085e 0x8e631a8823138a 0x1e8438987231e09 0x1a644444bc18e76) (w 0x3bdc24685309c47 0x28a278fc30b030e 0x308a790c0a104e6 0x3c12791c81704be))) (q (q (w 0x14ec3ce87130e4e 0x9ac3018c5c9e4b 0x223413989969e4f 0x308c16c8023112a) (w 0x205c68e85611346 0xdac53584910956 0xd343c4871d0946 0x1da42408617077a)) (q (w 0xc140f58b788ed3 0x3b8411281630cae 0x1e7c1d4803d102e 0x1fc3b483711e0a) (w 0x3146f98f0d0f0e 0x1db400f8c6d018e 0x1c743c0877f0e3e 0xef41a687890da6)))) (q (q (q (w 0x195e60e8910860b 0x3147868305198d 0x7c1de8c6d018e 0x205c2488bc0860b) (w 0x1b4e3ec807f1e4a 0x1e7438d84911e45 0x1b0c35f83ab0ed3 0xe241b286d3018e)) (q (w 0xef4464830506c2 0x9cc5224305803e 0x2f065c98d2116f3 0x24144838c5b11fd) (w 0x2f062558bc0983b 0x54c57582e5027d 0x1b7c25d80d100be 0xeac4cc87cb0dd6))) (q (q (w 0x4fa02fc73b0f42 0x3440a982e501ee 0x1e2c39a86c10976 0xdac77d87210e4a) (w 0x7c5e0805f07c2 0x88411281d30406 0x1e3c3cf405f83ae 0xea42488371102e)) (q (w 0x24ec4ea8e2c8dbf 0x3c1c49c46eb92d6 0x255a375c6eb1e2a 0x2554498895d1986) (w 0x3340db86eb0e6b 0x74c4648c1d00be 0xc1a1800f002e 0x1c24399877d060a))))) (q (q (q (q (w 0xef419d84a31056 0x20844bd844f06be 0x232202fce010c6a 0x299c63643058d4e) (w 0x1bae6918365036e 0x1e2e1a1836114c5 0x17a3c7c4810085 0x27142178431060a)) (q (w 0x8e443886351046 0x1584611405f873a 0x12443c488170e3a 0x31b4535834d00fe) (w 0x2f22533c01f077a 0x26e447c4bc1850a 0xb845e089b991fa 0x128c24884ab0d16))) (q (q (w 0x2f0c19c4bc1862a 0x256a5e4c285032e 0x26e45e489551a16 0x26e600b81d70432) (w 0x128c415873314ce 0x113c1b58365062a 0x299e31a882112f6 0x6b40f481e705f9)) (q (w 0x2f04345821903a2 0x1db438e85610aba 0x12443c08789102e 0x29ac1a6807f018a) (w 0xdac533800f1a46 0x2104415873306ca 0x25ec227801f077a 0xbf618a86351042)))) (q (q (q (w 0x1e2438f871d1e09 0xc544dc834d0f02 0xd0c1b086d28abb 0x20ac39988210aba) (w 0x7c1de84a30c6a 0xc544fe8b728abb 0x120413c899a8da7 0x23f447c88f5115a)) (q (w 0x14ec40b86490da6 0xd3403f80c50f02 0x8c00783891a46 0xef425182fd0aba) (w 0x20844bd844f003e 0x26544f4407f8c6a 0x19244fe893912b6 0x1b7c73583df0d16))) (q (q (w 0x5c0e9826104be 0xc54251884118da 0x7c06386eb1a46 0x1afc3b442fd877a) (w 0x348c1a1878b0d86 0xef400f80c70dd6 0x23f478388f88abb 0x31c375855d05fa)) (q (w 0x20ac399807f019a 0xd7c1de833b0946 0x20844bd844f003e 0x180c4fe407f8c6a) (w 0x2ec45ab826b12da 0x9e458e42fd850a 0x1b7e48388f50da7 0x1da625182fd85fa)))))) (q (q (q (q (q (w 0x22fa3b6c2d50671 0x65c3b6896d13fe 0x26bc4ae476d850a 0x32723b6c76d12b6) (w 0x241c45684810a0e 0x8643b688fd11f2 0x348c636801703ae 0x1da406680c70aba)) (q (w 0x128c415873300fe 0x25ec227801f077a 0x3bb203fc6351042 0x1b7c18a82851c3a) (w 0x1da630d88b48dbf 0x241c4568c4511f1 0x15744cdcf1911fa 0x1ccc34c86df019a))) (q (q (w 0x25ec22784a31056 0x2b9403f86351042 0xe74438805f00fe 0x208c4e2842f0862) (w 0x242202fc2390c6a 0x1fe49488971e42 0x8e61b581b31331 0x15764538f211231)) (q (w 0x26b64948d4d1359 0x26b24dcc2a3102d 0x12c425784a30d56 0x1aac47b4a678d3e) (w 0x330c4b44a6794ce 0x3b6c4524bb19272 0x2f2613c8b1a9783 0xc2c5cd85e3156d)))) (q (q (q (w 0x2f2447a80cd115a 0x32d416b86790bfa 0x281676d8a048bc7 0x241c44986590bc5) (w 0x1a7c4388a05120a 0x12c425784a3073a 0x2714217805f14ce 0x21e202fc6351046)) (q (w 0x2814438407f80fe 0x2282502c07f0bc7 0x12dc5314a679db6 0x225a5e4c0990956) (w 0xd845e44c4596ca 0x303e0058c0e9987 0x331e005801303ad 0x34764448273122d))) (q (q (w 0x19644888a491129 0x2ddc2ae8b791a43 0x2de448b4ee18cc2 0xe4a41dc6a71076) (w 0x21c2782c3610f52 0xf241dcee11076 0x7145fd81d500e2 0xdac09f82ef05ca)) (q (w 0x2f241eb83e106c2 0x1adc35f86d10e42 0x43c08a810b0dda 0x1ccc03d883b0132) (w 0x7c41586e10e12 0x18d4410897b089e 0x1b465b288a6822b 0x214441dc18117f9))))) (q (q (q (q (w 0x289c770c89f111a 0x3c1e3308b770da2 0x213c437818f17f9 0x213e440888b10da) (w 0x3c144ea80431275 0x21ac46084b50952 0x20ec434404392da 0x217278ac8bf12b6)) (q (w 0x3c664f488b317fa 0x2d3c4984f218316 0x3c1479089571e47 0x3b8478a84b50952) (w 0x6dc783884f0086 0x4c66381d3044a 0x128c0408ec70016 0x1e6441587330856))) (q (q (w 0x334227835f1052 0x18d4410897b022a 0xd844f4893a8087 0x25744608bc90302) (w 0x6544294f058946 0x330c78c48538302 0x1ec11288530946 0xdac3ce4cc3803e)) (q (w 0x205c5e48739033e 0x97413087c903a2 0x43c19182e305d2 0x1b0c25c84ab022e) (w 0x1ec04c86bf0d72 0x330c4684117803e 0x1ec06688711e0a 0x25ec2278117003e)))) (q (q (w 0x2084415877d0e66 0x232408a80430c6a 0x45602f839d1c02 0x2f022aec55d1115) (w 0x2efc1ce8e230d32 0x8ec08a805f0102 0x330e0408bbe9783 0x3b41b084811271)) (q (w 0x22240cb82851792 0x2f0425c8cc312b6 0x1ec4bd844f003e 0xe7431a81151042) (w 0x2f0611d805f0102 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,37271592431024742972193084475093835429611324121116),(18,89464348038143194538647559),(22,50779349004302458756079641),(32,828759099802067089),(33,1109621067034296926409828528161841576512651550786240839701),(40,11363649248705133256724),(47,3407744426338527382975780057587732),(57,9335083946570127753244),(58,58337681387904169407537289),(62,1270064574955225115),(63,58035117621338425033719832),(88,119996218156261733401092121),(91,1144014367420325942),(105,51509329277412593564895366843241381892),(121,68009493773195773224362132),(138,2141117931408832921600797479927885924464492585),(139,2531922112977894068284237875942896395642317760700457656341),(144,703187724824897537175839735820),(162,7010478906672380321934),(187,725165861937872926),(190,6789163014883583885457),(210,89464348029139843910115333),(220,108203325431501441642864647),(223,7261830578286269596025549368918022),(246,5030609574689117785028225318191240),(254,1639378441399271485),(256,130870204740245898366582796),(264,1396146124410445839),(267,130870278536229392593764366),(284,2089311044680134223620899460161575),(300,1139514072167260308),(336,77078356066327389586833432),(338,5172628535200856391325101484908696),(340,8377635450273033844062937831333906),(342,124826092160020613624643610),(359,6198790622437203173461),(371,1819524072808636460),(376,66498447197151379519078544),(382,66498041211137077037940788),(384,11732696719620923899934),(385,869299739899117598),(386,12885926009),(421,25390246441303524251942918),(441,8412530502476195242009),(454,227806659853984634505198206984),(461,8302003217603390636168),(462,6198651001501764984857),(469,224306412503116),(481,1837528577726980174),(500,1013430876934627488),(517,1148545462221480112),(525,344406966037087996774185218892144567320724),(531,9224480056518159024340),(537,227806659411204209047674978316),(542,125359158239381),(544,990910679573102740),(548,9335115471769868869780),(554,122060287959238),(557,123709488226505),(573,8117526769666905809044),(587,1270082716897075218),(588,15385134048311526514714),(591,14161248411),(629,1144031963700273247),(655,299612925157468246982843899924),(660,76473782561664169179316385),(663,68010268698602296885641361),(669,213861857525859),(686,76776124413251055037677592),(693,131407277523143),(694,140203303690438),(698,1108013067185873103),(699,130857387614406),(726,8597047484457519939624),(732,107599010100150317097787465),(743,38387490413869084560539692),(753,66498041337237866604101656),(765,235303676428338),(791,5030594721826793206153855766880408),(802,136904768684216),(803,833231906056503320),(811,77077285957013283403120670),(829,139104060407996),(830,11363577188362718978073),(841,140203706269886),(842,1035927980457377879),(843,77078097870495646521802942),(857,213856219611140),(858,207264116547604),(859,216055242866692),(860,218254266122244),(861,886396201694690895436865437737),(862,213858904293420),(863,222652312633348),(864,3318039),(865,224851335888900),(866,544992735691186244),(867,1531277205324406804),(868,3514653),(869,3547445),(870,1121526065158463684),(872,9372085499665912414236),(873,140200686051481),(876,3285261),(879,7121132332467731464220),(880,3547409),(882,3252501),(884,3318037),(885,3300651863963010237463783144844842611832406022),(886,1992383481144800231428),(887,139104663568468),(891,3514649),(892,3547417),(893,3186971),(896,3350811),(897,1121520016703504543),(898,833250047998459944),(899,3547421),(900,3547423),(904,3350817),(906,3219749),(907,3252517),(908,3285285),(910,3350821),(911,3186983),(913,3252519),(915,3350823),(918,1026907583170404377),(919,3481897),(921,3547433),(922,67707151376582057619357768),(923,14757656497436332810258),(924,217707194990636),(925,213861052039244),(926,222105241501740),(927,224854020571180),(928,216060075294796),(929,220458121805900),(932,222657145061452),(933,15237560095721850101786),(935,2531609),(936,3121461),(939,1026930671908069381),(940,2548009),(943,3547447),(944,218259904036963),(947,901313440463150630997365915668),(948,1031430429889437724),(949,3350845),(950,4462608012368918930650442805018654),(951,1022660578606643191424032915506),(953,3350847),(954,1139531116745236680),(956,127558718496969),(958,3547457),(959,3187015),(961,3252549),(962,3285317),(963,3318085),(965,1825632291587963895034968969199622),(966,106115020038268),(967,8301940144115842973841),(971,3481929),(972,3514697),(973,139101979713693),(974,224307217989731),(975,222108194734179),(976,217709342736460),(977,229256362475570),(978,7261835529744121302002566739337252),(979,14757962780698666025018),(980,3542180230654153293840),(982,3318097),(985,12581143384562709635110),(986,12581242475300793319484),(988,32644834507276464907952164),(990,31133566520768538924982345),(993,3514711),(995,15053110685878018850874),(996,14905536733288342437946),(998,3318109),(1001,1387163114612752404),(1004,402911604467389728549727954827237178523652),(1005,881506399244266231986032812052),(1008,462838519469914276700740816795513250979861),(1009,3514721),(1010,107598382910851808959569961),(1012,126034354072493372836585513),(1013,1134992872366907445),(1014,1026930674324283433),(1015,762589200042650530362150666244),(1017,3416421),(1018,3481957),(1021,2941225),(1023,3481959),(1024,108504818881517118028062745),(1027,140200686116918),(1032,1040457421293019305),(1034,1121523316177961144),(1035,227057339220018),(1036,125906430894228),(1037,4464580473187864035348),(1038,544992735221284884),(1039,4464580486932766040093),(1042,9187586568371679437001),(1043,544994935452770340),(1046,8302007721203017785480),(1047,616568799736059176962473820184),(1048,8486403092793753395252),(1049,77078356160941473930854558),(1050,9371972920119111884869),(1051,8412670170691841892436),(1052,3416445),(1053,9408852908464980304017),(1054,7121298999747529662621),(1056,3383679),(1057,1148541614803321039),(1063,544739561115724545497841729552),(1065,1013398437112299536),(1073,27038940065497935781015113150859528935513658540036),(1091,1139547611432943800),(1114,1098984424299995164),(1143,869283249036984350),(1153,8006697660043565269044),(1171,8597047495454515265576),(1184,17114652841),(1196,977347096280104984),(1207,1540287703718486089),(1208,1540287703919812687),(1209,11363577188362450542617),(1210,9002880406064584663188),(1211,1098984424098472089),(1212,9408812373322977894598),(1213,3383639),(1214,2810185),(1215,3383607),(1216,421971238504781358268365899946335844483076),(1217,9408965508355497394334),(1218,140203706269907),(1219,9003002017000365129797),(1220,1148557009912430812),(1221,1148557009039884501),(1222,1148539965267435730),(1223,11363464594523139842073),(1224,1013431976714764489),(1225,1067452076055625780),(1226,9297884160865784561694),(1227,8302007711854551572616),(1228,3320765255823988736044),(1229,36557684767986428004057455821066584092),(1230,14094442945646938538046),(1231,13208364209916567396422),(1232,1121515614495309896),(1233,1148557009576755388),(1234,8302025742199402438809),(1235,616567892746951952956283404412),(1236,9408708759741464256654),(1237,9187577545776039968840),(1238,66498004443749719185293340),(1239,1148557007965921461),(1240,188571948974100),(1241,3468379745758919294996),(1242,1148557009912398040),(1243,1121531562716569813),(1244,1860040526267899954),(1245,1121530463137759433),(1246,2548021),(1247,58336500535054879513034782),(1248,140200082071711),(1249,1121515067961442473),(1250,3416405),(1251,8596867351469420511256),(1252,833250047998476328),(1253,833201119059836952),(1254,10404369007379187195922),(1255,7084378455910975537177),(1256,73752777004220180550230217),(1257,8006751703237483102272),(1258,9371923354684687646792),(1259,1148557009576886460),(1260,1121515067961417897),(1261,7121168378863580069916),(1262,160950945671151468505186172948),(1263,136903694819512),(1264,1148554810553598136),(1265,8117540287063462060180),(1266,869298094323605664),(1267,38386973832974677473402909),(1268,1013430875927609497),(1269,8006589573650897764380),(1270,1387138925356941332),(1271,136905774579798),(1272,1148536666665304223),(1273,139103590645948),(1274,1121530462735098040),(1275,1121530462130864311),(1276,9187586568369598701721),(1277,9335178538107838931125),(1278,1139548159443738805),(1279,9408708773486836048025),(1280,9002979499001624690836),(1281,9003024538847128756372),(1282,544748325828042871042367258648),(1283,140200484733111),(1284,1148541612990914702),(1285,257515709381282286892631621640),(1286,62642384557868216058849627587030974468),(1287,1148536666665402527),(1288,6198831174628346757150),(1289,833250047327371304),(1290,6825997952930667626524),(1291,3416373),(1292,29319882611912369523335172),(1293,2793781),(1294,1535756613347213332),(1295,3136252766445698842644),(1296,3136252767545411797012),(1297,1607840598483181641),(1298,31435797993682745161973780),(1299,1148557007965823133),(1300,1139511872942481556),(1301,3514709),(1302,1121531562716209321),(1303,6641553030194527731764),(1304,905329640322965640),(1305,725165861937872960),(1306,139102985756733),(1307,22885113960),(1308,3579051193653321211912),(1309,3383655),(1310,2941285),(1311,1139534415481462938),(1312,110513268007048),(1313,9335065933273479381197),(1314,17114267831),(1315,1148554810553467064),(1316,1139548159779184797),(1317,139654017630407),(1318,1071984268623323333),(1319,8302007725051375820960),(1320,9408708773487305892000),(1321,14429913271),(1322,14429913142),(1323,9334921797191997825177),(1324,1121498015665127448),(1325,11437553318590417354790),(1326,2531625),(1327,1121530463204991192),(1328,1148557009711120606),(1329,3320765255821304053764),(1330,2140029502323630850052),(1331,8412584591855708831772),(1332,1387141674270367780),(1333,30226466255621554296102916),(1334,1540300898059345990),(1335,31435207585274149434720264),(1336,1396149973036736550),(1337,107598235332395619655786537),(1338,117110136283164),(1339,89464348029142593159110694),(1340,11437553318590417379366),(1341,1139545962031309010),(1342,1531274456545533981),(1343,1531277205324603421),(1344,8412616123095850721344),(1345,136904768676053),(1346,9298230997419579539660),(1347,869298094524858513),(1348,1144030861974052948),(1349,1531279404817883209),(1350,810733700538114069),(1351,130857723297873),(1352,99135643779503741924089881),(1353,1144006672718241832),(1354,8412616116498780954676),(1355,8412616117598292582454),(1356,9335160520959879397580),(1357,1396170314471628838),(1358,99135754459968184181399577),(1359,139104597377253),(1360,267426484283635819374929559620),(1361,31133566403654604560826376),(1362,11363577184513824161817),(1363,1878056575655550996),(1364,1121530463204991160),(1365,574473094970082798742581878982),(1366,1013430875927601305),(1367,136904768413877),(1368,257506036793989633953746812936),(1369,15975263202941212065817),(1370,154487558414356),(1371,1148557009711120574),(1372,9187442420738211446838),(1373,819741999438938137),(1374,9187586561773334544583),(1375,10330415389651463372805),(1376,89464237222577360865640456),(1377,73753219726077949579468996),(1378,107599010100150316762169380),(1379,9187586561773334438041),(1380,1121523864054464665),(1381,102768029566522674045952068),(1382,9187586568371679338649),(1383,11437274089915827929119),(1384,9187586561774139646105),(1385,1121531562716471449),(1386,134155989721293),(1387,990910679572062229),(1388,68010194893611054185111712),(1389,36573843420999817516859428),(1390,9002984003701568995476),(1391,31131979875570177766735876),(1392,1337586683192967176),(1393,7748766872050519959116362566647870),(1394,1531292598487195668),(1395,136905708314808),(1396,869299194036486289),(1397,23576857594774246954082331),(1398,1121531562246709432),(1399,1121531563521925304),(1400,136905574113464),(1401,1121520016703291573),(1402,9408965512753745420478),(1403,1531279404817883213),(1404,9408965512753745215647),(1405,102767107283359978630840340),(1406,1121524412534292534),(1407,8560302678878136598664),(1408,136904298799288),(1409,1013431976446263389),(1410,136904701575352),(1411,12654934849062871531528),(1412,8302025743848334500000),(1413,9335065929974206242976),(1414,2924825),(1415,12581165904211053658180),(1416,1139548161053663293),(1417,1121524412534521910),(1418,102767107193235758475804692),(1419,1013428677844263072),(1420,544992735825420358),(1421,1148553157863211191),(1422,140200686059703),(1423,1035937876733272169),(1424,1139548161054646460),(1425,140204243214534),(1426,17114652870),(1427,1148555360443621598),(1428,1071982620496699568),(1429,140203706351847),(1430,1148541614534877382),(1431,127558852731081),(1432,127008962699462),(1433,99135754491495030840434705),(1434,13208364209916567396390),(1435,1148541614534877394),(1436,13208413748962578186278),(1437,13208332683068834390054),(1438,9335124479518342357168),(1439,99135754595085519187116040),(1440,8523409190730717511816),(1441,1139534415213011092),(1442,1531292598487392285),(1443,12654934852911363571720),(1444,9298028307391820775454),(1445,76473782561668567628742853),(1446,1134993975636664350),(1447,140203236335814),(1448,1135007172259709015),(1449,9298185943824139460677),(1450,16040198287),(1451,140200686051509),(1452,1148518522441425049),(1453,139104060481732),(1454,14161526967),(1455,1148557009710989502),(1456,8228216240753963761694),(1457,13208364209366676987945),(1458,139100368904340),(1459,1030043190745809848436311908425),(1460,1121531563521802441),(1461,71951727107388618047669606339116867622),(1462,7121262956098378498064),(1463,123622995615113317506555912),(1464,1107991623554752671),(1465,76169004915578754046541854),(1466,186926976639044),(1467,45943830283361617287807000),(1468,140200014946457),(1469,9408974512256620175567),(1470,139100838273117),(1471,15237560103968791109682),(1472,1148557007630377119),(1473,139102516584605),(1474,108202698242201285109932073),(1475,9408812373322977894601),(1476,1139528917520589001),(1477,140204712829133),(1478,9408708775685859311775),(1479,869283249305419806),(1480,5132063715993626837453504102244504),(1481,76773467834405364932804636),(1482,869298093987987519),(1483,4462664967283387205360403575185556),(1484,30224768984008543076139012),(1485,9408708775685859303581),(1486,4575283472122610548780),(1487,4575283472122811891761),(1488,2361444477154332344336),(1489,107598382910851807147368453),(1490,1396185707433091110),(1491,1639378441399271473),(1492,5030604622928960643507125721694344),(1493,1148557008704356535),(1494,1148557008100057247),(1495,1072180899449401205105204060198),(1496,77078319190878934142861384),(1497,11437229051170506792998),(1498,1878069770868924493),(1499,17114316983),(1500,1612345848116297735),(1501,13208337187768912715823),(1502,1139544859096817812),(1503,139101174407316),(1504,246392350014836563369696909828701452673065),(1505,106115557138556),(1506,9408979015306088816799),(1507,869298644079050780),(1508,28110661603829374198628358),(1509,1139516820879220884),(1510,1139544859096842421),(1511,139101174431925),(1512,106115221594236),(1513,106115019800630),(1514,27918278760),(1515,28723585128),(1516,1697874653382606856),(1517,179776191578188),(1518,1148554810553598168),(1519,5132068673496107844175547592024245),(1520,16912425057),(1521,75264229462674642682151064),(1522,1396220891536703526),(1523,15503909065),(1524,13134568226422474448964),(1525,26125579586609533147353673953292128589425408000004),(1526,139101174423733),(1527,13134550210374026240036),(1528,37480722140567033904218156),(1529,123322977841576444254920782),(1530,8194816467083355486296141260275716),(1531,107606942200102012205047885),(1532,140203236507838),(1533,1819489987478298665),(1534,9408852908465047462033),(1535,140203236450505),(1536,1612355193965158407),(1537,9003002018100078477460),(1538,108202698242201286787850313),(1539,703169589535524665697258078220),(1540,1139548161054572653),(1541,28110846084807848009711620),(1542,881451090740431394915691765796),(1543,10920940888539839766533),(1544,98961750958101),(1545,4464580484184322654216),(1546,17046642785),(1547,130307430351045),(1548,386605299826214757733571640212996665507844),(1549,12885893217),(1550,8117378109642684268596),(1551,1022575348155624620311491878933),(1552,138551350992993),(1553,6004316231099598000573751083728900),(1554,130306960736462),(1555,1148557009711014095),(1556,126035128849273411609174061),(1557,99135754586070623149162501),(1558,89464348038150891455676424),(1559,13208332683068297371689),(1560,196269000269892),(1561,73752887684684622807498900),(1562,51509674085803495879067913687473897476),(1563,1144019866857775168),(1564,1148554808607285455),(1565,136904097587413),(1566,17114800359),(1567,2941239),(1568,1765480330611507246),(1569,1148538315999994054),(1570,9334917291941223202844),(1571,12544240884268098854917),(1572,1121530462063755417),(1573,1121524411594997800),(1574,136903493492920),(1575,8302034751047723458720),(1576,8191282198221881032848),(1577,126458804224199),(1578,9187451443338951557268),(1579,1139547610023387289),(1580,9335065929974743072916),(1581,140204712960220),(1582,139105000005852),(1583,99135754586077220420763656),(1584,67797524113811792242408695652181139462),(1585,123709085253769),(1586,1044961021591658672),(1587,9408960999808268959897),(1588,1139547609419669688),(1589,4464575992129231691817),(1590,30225949719762040749342724),(1591,9187577528182779985960),(1592,9408965512754550874334),(1593,15237474531176885067814),(1594,140204444524728),(1595,1121530463137865912),(1596,8744806135767129096376),(1597,224855966556164),(1598,3320805789321354485764),(1599,1139547611433074872),(1600,1121531563521679544),(1601,1121522215726686392),(1602,31435797993682745497518100),(1603,3800484189480675475476),(1604,8449622216635707965641),(1605,1139540463198052540),(1606,1062977070509400240),(1607,32644834507279763442794516),(1608,12544240884268099248148),(1609,1013430876867518665),(1610,1013431976446206112),(1611,1013431976379097248),(1612,1531276106215890964),(1613,1387141674270367764),(1614,8302034753247350628505),(1615,1535760461839351828),(1616,20871848040),(1617,1013431976714756297),(1618,1013431976714305681),(1619,4462608003602361807310387606355992),(1620,140204511650014),(1621,1148536116774953113),(1622,140202833731774),(1623,139105000005820),(1624,11363577191111095369757),(1625,23958855784),(1626,1139540462862344349),(1627,9334921797191528063129),(1628,9408708773486366285977),(1629,7969862727490012913812),(1630,9335178535359059861661),(1631,869298094323605652),(1632,1031442526463664276),(1634,140201625632927),(1635,10920940892388331790341),(1636,9335065929974743187604),(1637,1139548161054572749),(1638,1139548161054449757),(1639,2924853),(1640,1121520015226642580),(1641,1148554810553467081),(1642,4501446939737518915604),(1643,1121530462063829145),(1644,9335174021313602404500),(1645,1121531561441165465),(1646,140202632405182),(1647,9187451432340278157460),(1648,1121523865665151129),(1649,1121531563521925336),(1650,136905574113496),(1651,1121530463137865944),(1652,1121531563521908952),(1653,1121530463204868311),(1654,1139547610493419735),(1655,1121530463204942039),(1656,1013430876934611104),(1657,8302034753247350349981),(1658,1531270607113986073),(1659,139104127353029),(1660,11363757328498918924308),(1661,4624939093347372650784298522361884),(1662,206716306792489),(1663,7121204408760111628424),(1664,62871263855890825760325768),(1665,1148557009576493149),(1666,1148541614467653792),(1667,869294245227503764),(1668,9408852908468268695711),(1669,1139536614571647157),(1670,1139516820744904864),(1671,206716307021865),(1672,102766664381343384522686549),(1673,972865490711117833),(1674,3136252770294190981140),(1675,9408852908469007302810),(1676,136903694680233),(1677,136904701567177),(1678,9297992278594801811480),(1679,1121531562716307637),(1680,77078355872688551347273756),(1681,30225949715258441121996806),(1682,11363464595622852796441),(1683,70126147119328882568274118),(1684,616563660990074482535658275016),(1685,1108007568822436055),(1686,7221164292126739278796507256168516),(1687,1121506820483260569),(1688,9335065929974743187652),(1689,117110337872025),(1690,1139547611433066680),(1691,1121531562716602552),(1692,96716463925156081215733777),(1693,7969898764534040232089),(1694,8301940157860812161177),(1695,17114259615),(1696,1139544858291314836),(1697,12618144960201368461391),(1698,9335174024611331768473),(1699,591805464962424588981524570308),(1700,1071984270166835400),(1701,487343506729484181095382454188539709521961),(1702,1139514621720789020),(1703,1121515067961434281),(1704,9408852893623519674527),(1705,1842018980395655174),(1706,106115624263833),(1707,6247212440464241159045043227656198),(1708,26296276646654006083600388),(1709,12027736547755672788998),(1710,69288565170937551547237042047431360532),(1711,136904701386933),(1712,1121531563521540265),(1713,136901480063145),(1714,9408961008054606168217),(1715,107598235323386772274618404),(1716,105181121531399714988720156),(1717,13135149190774271000612),(1718,127008962699465),(1719,544992735691186196),(1720,10330361346455935025169),(1721,1148557009576632508),(1722,1148557008301646014),(1723,7121298999746523029657),(1724,76471679389622843605246105),(1725,140204712976574),(1726,136903627546777),(1727,130306356609221),(1728,1121531561441140889),(1729,1531292599292960788),(1730,1071984270166859976),(1731,9076843046386605293767),(1732,1013427027637182621),(1733,1148554809748136137),(1734,1121523865665077401),(1735,1121530463204597929),(1736,9187586568371679535305),(1737,5030592243528567713127237730640020),(1738,9335178535359395365021),(1739,9261364524271848161428),(1740,2941237),(1741,7969898756287098986644),(1742,1878070870179274802),(1743,1013430876733251744),(1744,169880721203220),(1745,136903627808937),(1746,9335174032858675683481),(1747,139095536541757),(1748,1139538264174731440),(1749,9334921797190722723889),(1750,1139548160047718557),(1751,1013431976445870225),(1752,1013431976445812881),(1753,139101979811997),(1754,1148557009912430780),(1755,99516071190612),(1756,1148557009912266936),(1757,1148554809747972277),(1758,136905171468519),(1759,1148555360644874430),(1760,136903493329049),(1761,135802304004277),(1762,139104932921573),(1763,15503655095),(1764,16980582629),(1765,1837521980522930254),(1766,626434233611070910625885888553),(1767,7933005276386621128857),(1768,11363649242107861958661),(1769,1535760461839237140),(1770,626473226745202337637497864212),(1771,1121530459781800084),(1772,1139547611432681641),(1773,2109625644956638050465994297081897),(1774,139101979844796),(1775,841828546596661488252711510022),(1776,6896269358449091014425790843887622),(1777,136905573720233),(1778,257522057164172478927826354196),(1779,614086269754247217548077826200),(1780,1396149423549374502),(1781,108202919607636520111628361),(1782,886434589627921210525738639456),(1783,1148557009576673463),(1784,1013431976714739913),(1785,76166975773704256911294488),(1786,6936839128510041640058593185153028),(1787,118479379334138030998536222),(1788,38084705520614419095715870),(1789,1148539965468762310),(1790,1531292598890307652),(1791,8276064955299217186178167929896964),(1792,12885942393),(1793,15717068780756244143063044),(1794,5030592243528567699616438848528532),(1795,103375259109585343207776264),(1796,10773348927599706152964),(1797,831924723608170158329017245737),(1798,17046675577),(1799,106115221495944),(1800,604183656060510382628976263316),(1801,139654889152609),(1802,117110941851801),(1803,1144037459044016224),(1804,1135030259923492960),(1805,3209981195394148900868),(1806,869295895300251801),(1807,106115154387103),(1808,1139534415213011140),(1809,1134990677504892952),(1810,9408965512753745240223),(1811,140200686051497),(1812,1032535084037082625523725967380),(1813,36573991008492343938850836),(1814,8523409190730717511876),(1815,30830486416546749686530052),(1816,38386900045993434027507756),(1817,129757942775889),(1818,1121532109115932726),(1819,9297992271997732044824),(1820,15369674953),(1821,9335174023512827027657),(1822,389327891109150983242244042177918917541894),(1823,7416352309540343185424),(1824,7383678546517717019819654160678953),(1825,21761550277852453192908804),(1826,136904567087273),(1827,75264635327054916348788790),(1828,1148557009912447198),(1829,139104932520105),(1830,9335174032859279843512),(1831,31435871794169839217836052),(1832,136905774579814),(1833,99135754568063921825587268),(1834,11363649242107862130708),(1835,8302025743298779947161),(1836,1540300897388191817),(1837,247617931981227831982626873365),(1838,1918587497650908610564),(1839,1783478785128718412),(1840,222854899623056136557652131844),(1841,6896328778060003946140430680776733),(1842,135255904018661),(1843,89464348029142593159110664),(1844,959370087072440473),(1845,30830929165428868883472390),(1846,11437445230550093045801),(1847,89464348038150891925479432),(1848,89767428043307229095829545),(1849,257522661737870855769774694441),(1850,38387195256937462955900969),(1851,8302025743848535761041),(1852,1148555359906750654),(1853,1098978926540300436),(1854,1139511323186634900),(1855,117110270763161),(1856,1886474566522255916040699057848324),(1857,108203325431501442180112422),(1858,13134550210374361653293),(1859,9298257997024158195865),(1860,31131795439656287464644612),(1861,129757943210197),(1862,1144049558168723614),(1863,881444743842984925567394422825),(1864,89464347812967061796225029),(1865,1148555359033942175),(1866,89464347903039054343864345),(1867,1860043277261791305),(1868,8301994210404135673992),(1869,255046176864326375480163336233),(1870,59485062437019034444325738196334854148),(1871,7969952812678377611417),(1872,11363649245956354228265),(1873,1531279404348022804),(1874,1387141674538803236),(1875,15385039467770274029593),(1876,68010194889106355112902815),(1877,12544348975607361216585),(1878,89464348029149190027550728),(1879,107598235323386772274356229),(1880,4464580486932766040089),(1881,99135754491495030840434713),(1882,1139540463197888669),(1883,20737630312),(1884,8302007721203017785497),(1885,1071986468787191953),(1886,13208422760010325221414),(1887,99135754491495030974652433),(1888,6288309566936781686715703032684585),(1889,139104060506341),(1890,14905424107008606674981),(1891,2454429081982990209009982887862276),(1892,1148557008301383839),(1893,6896266881057855160139202210873348),(1894,8276064947743246346145998492467204),(1895,8523409182484178960537),(1896,1148556455726514206),(1897,68627115223989084413959222400227983388),(1898,555400308323673603121236482456278089998377),(1899,140204712976606),(1900,37887561912314423641079544693205278774),(1901,106115020071065),(1902,6896269358449275513394470754238468),(1903,1860040528415645746),(1904,631415916711695999322101612560),(1905,37480242601799905253621788),(1906,864760401983094814),(1907,27204041026120537960660996),(1908,9297974232856184406046),(1909,93091900287288364071419924),(1910,6678423985498255441948),(1911,68010268698582502923993104),(1912,76471642207855933670211614),(1913,68629589685390789185838208370570854418),(1914,866595810896173613225878339614),(1915,77077323026168211079413919),(1916,5152296607995633030923297032282142),(1917,6004321182859828938078344638955526),(1918,5172628535200856391325101552033944),(1919,93090719443434730103742484),(1920,1134976383651856414),(1921,89464606297067675128766472),(1923,344402312765356416808726103637576177090576),(1924,16980418756),(1925,882805590845063222),(1926,54406311020664021645164574),(1927,11363487112520337170452),(1928,93091014645392451370721300),(1929,2194755117516947126656064303126552666013683781319748812806),(1930,631425590479436173187913859088),(1931,42207552898602402209191039990005145669),(1932,631417430230185315579684175888),(1933,824257698526642228),(1934,1148541615004565708),(1935,42374172960366020242015003902202863768),(1937,9408879932264384561224),(1939,1139536614571573431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885349,get4 s1885349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330e29e89e91501 0x8c1c489d31a21 0x113c41189c5085a 0x1a2a688c82112f6) (w 0x3c161d486510ba6 0x21dc790c28504a1 0x3c965e582d50c2e 0x25d2794c21d0e71)) (q (w 0xb3a4bac61705aa 0x380430b82d51e42 0x1a6440c8b529e43 0xa140cb80ed0902) (w 0x388c4e2842d1c32 0x380479086351046 0x8ec02f8081073a 0xaec1254bc19782))) (q (q (w 0x7c41254e23833a 0xbd47824f21833a 0x1bac4c0878b03d6 0x68c0ce881318da) (w 0x8c406389ed0d86 0x20ac36587330ebe 0x25ec227801f1082 0x10bc21883bd1042)) (q (w 0x3c1631a8823138a 0x1e2c72d8651102d 0x3cae0458341067a 0x1f6600a83410fb1) (w 0x3b1c4498dab198d 0xd943ec842d1792 0x120401188f906c2 0x23d413c80ed01d2)))) (q (q (q (w 0x208c4e2882b0e66 0x20844bd844f003e 0x1ec04088750c6a 0x6dc1ef85d29e5b) (w 0x8dc32982630d16 0xe62797c1eb05ea 0x3cc624084190b4a 0x1f6a5e0cbc11189)) (q (w 0x3c123b3c1a30ece 0x3c0a782c9ed0342 0x1ce417d868b0412 0x12440ce88170466) (w 0xd943c58efb0f3a 0x1ccc3b38c6d1a46 0x21043f9882b0d96 0x27142178431077a))) (q (q (w 0x1b0c40586b91046 0x113c00f86b70e42 0x1bb431a882112f6 0x20844bd844f003e) (w 0x27cc46942fb8c6a 0x68c799c2af1e07 0xbec11a8247048a 0x128c330882b0d96)) (q (w 0x18d441189c5085e 0xd24799824a85f7 0x20ac36582fb0342 0x271421784a30862) (w 0x1b2c78286351046 0x2a5a17dc6351056 0x3a407582790902 0x2e9c4134f05832e))))) (q (q (q (q (w 0x3c140118efb03ae 0x18d44158733068e 0x1fa2799c53d1016 0x369e21687e51b4e) (w 0x1fcc4e281a31e66 0x3cce33086351046 0x3c0a79acf311131 0x234c79a82d709a6)) (q (w 0xd7c19d8f2b1e6b 0x9e47934f378136 0x234c78182d7112a 0x3c9e21684a31e07) (w 0x208c4e2823f1e6e 0x1adc3908f330136 0x2046a9808b013a 0x20844bd844f003e))) (q (q (w 0xd9477d4f378c6a 0x3cd479dc3891e73 0xd7c41587330676 0x1adc3908f330136) (w 0x2046a9808b013a 0x20844bd844f003e 0x3ccc79b8f270c6a 0x26c0408823138a)) (q (w 0x27435b87211aa6 0x20844bd844f003e 0x3c9e17d808b0c6a 0x75c799c0711c85) (w 0x7ee0f881fb1e6b 0xb3417a86530d15 0x38bc1ef83e103f6 0x3cde35c87651ab6)))) (q (q (q (w 0x3cdc6e6c3411b99 0x19840d187a50486 0x7ec1214f378462 0xbd439c8061033a) (w 0xedc7178e6d05ee 0x1e24795834d074a 0x27435c86dd1aa6 0x260279ec2310116)) (q (w 0x234a79fc231033a 0x205c32486790c26 0x7c40e881b70f3a 0x3cfc12182af059a) (w 0x3cf421684a31e5e 0x334118816f1e6e 0x204c38787651e4e 0x22c6a986b90f22))) (q (q (w 0xb3c17d809b013a 0x1b2c399875f073a 0x208c4e2882b0dc2 0x113c00f88411476) (w 0x198431a882112f6 0xbee5e08e01062a 0x23423b2c1a31e7d 0x12ac16642fb85f6)) (q (w 0x8c79c89389783 0x9e407680e90902 0x256c4448917032e 0x3cbe34c88d89e4f) (w 0x1fc47b42fb85f6 0x8e43918efa80ff 0x29aa11cc1d30e72 0xbea79bc97112de)))))) (q (q (q (q (q (w 0x316c54b42fb8d3e 0x3c244694f399232 0x15b27a0c33b1e7f 0x25b44b189690b1e) (w 0x1e2c2548f410adb 0xef40d18c6d06ca 0x1d9c6364f4386be 0x3d0c1258f3b0cda)) (q (w 0x1b0c35b880b0e42 0x1fcc41586cb0e66 0x27142178431077a 0x25ec227801f1046) (w 0x22ea7a1c6351042 0x244c4aa89651d92 0x18a7a3c9f31e8b 0x14cc0a5840d083e))) (q (q (w 0x22fc283830d0302 0x25b44ad89171112 0x68c157866d1e8e 0x8d40628247048a) (w 0x1d8c5e04f478946 0x80c18e86bd0472 0x75c119866d1e42 0x3c123824b03a6)) (q (w 0x7c1de8f430342 0x20844bd844f1e8e 0x208c4e2842f0862 0x18d441587330d96) (w 0x3d0e79889389783 0x1cec3c283610699 0xef425d87cb0fa2 0xd943a4879e8f0b)))) (q (q (q (w 0xdac29d4f4786c2 0x3d1c1a68a6b0f02 0xef43c28669102e 0x3d1c3a4876e8f0b) (w 0x2f0402f476f86c2 0x234a5e0c2fb073a 0x205c324856d18ba 0x1a9c1af83651cb6)) (q (w 0x220c4f489328adb 0x220c450818b12aa 0x316c46d4f4992aa 0x27a27a6cf491e97) (w 0x229449c8f4f8316 0x15b47a6895b1112 0x208404d81a3047e 0x15b635384a30c6a))) (q (q (w 0x316c3018e8d1231 0x3a3618a88d318ba 0x25b47a8cb2512d1 0xd7c1b286a71d1a) (w 0x9b448c4e8d8946 0x3d2462e8c5b0c06 0x25b45db89169ea7 0x56419182e11ea6)) (q (w 0x8f45fd81d71c86 0x1afc399877d0466 0xe940104f538d4e 0xac40e88adf1c5e) (w 0x3d4c121831d0576 0x22c04e809b1d1a 0x18d441586cb0e66 0x1a9c25181311aa6))))) (q (q (q (q (w 0x7f60fe87e88043 0x15b40108bef0a9a 0x1bb431a88230fe6 0x354c405808b013a) (w 0x86353842b003e 0x396c40b86630d5d 0x1e7a2b6c23f109a 0x198c6ff881706d6)) (q (w 0xb5c4844e8d896a 0x9e40764f53912a 0x24644ea81971eab 0x2756445892b12ba) (w 0x1aba7abc3091191 0x8fc2b68e8d9d1a 0x18d441189c51042 0x213404e808b0d7e))) (q (q (w 0x12a43d0456d9aa6 0x3d6e3578f59896a 0x354c42686b906c2 0x2eda7aec08b013a) (w 0x274c5a04f5f9eae 0x1cd443c89251236 0x2d06315826d0612 0x2452794c2231e51)) (q (w 0x3bec0118b41164a 0x1abc25a8dff06d6 0x21341af8823138a 0x27435b87211aa6) (w 0x15b47ae89d50116 0x20431a882b0e66 0x1fa433786ae8adb 0x842b681a30a9a)))) (q (q (q (w 0x18d441187f30856 0x8600f8d53109a 0x25a4315858f0ae5 0x15b6353891712c6) (w 0x2c964aa84d31141 0x15b44b64b419e12 0x1a9c1af83651e82 0x24c426988988adb)) (q (w 0x17042d285549bff 0x3d345928dff1ebb 0x22247a189629e9b 0x26c2b68f4d12b6) (w 0x84216833b06be 0x1a9c31a8823138a 0x3d0e2698c5a8adb 0xc8c1d581370931))) (q (q (w 0x390c0e2815906d6 0x16fc0eb81d103ce 0x8cc11e854917f6 0x1ccc3be85f70bf2) (w 0x202c35f86ed1056 0x68c00f86b70e42 0x1c20acc8230fe6 0x1ce47218d5b041a)) (q (w 0x75c0e88e4100b2 0xc7418f82bb0562 0xd041a381590486 0x26c353856d0346) (w 0x20ac37086cb0e66 0x354c40587910fe6 0x22c00f86b90dae 0x113c010842d013a))))))) (q (q (q (q (q (q (w 0x208c4e2882112f6 0x193435741598c6a 0x396c19e87a1102e 0x248a18fc23f06c2) (w 0x15b64aa88831e0a 0x242c48d827901d1 0x9e44884f6190f6 0x2ea468880e91e62)) (q (w 0xd7c22584290c66 0xcec410897b089e 0x8c41189c5085a 0x534011856d1ec2) (w 0x84c1048beb03aa 0x17d439c8adf0aca 0x1ccc35786710c9e 0x28ec41c882b0e12))) (q (q (w 0xefc1d386b90dda 0x10b463683a51c5e 0x113c00f8823138a 0x82631a882112f6) (w 0x2040ce8241063e 0x213404e808b0d72 0x84216801f1aa6 0x2714410897b089e)) (q (w 0x26c0ac86351046 0x82415b8ade8adb 0x10b463683a51c5e 0x113c00f8823138a) (w 0x1abc31a882112f6 0x2ea416382009753 0x31b41e083bf03a2 0x1ccc35b87211e76)))) (q (q (q (w 0x25ec227801f1056 0x208c4e2842d1042 0x390a100c6af0c6a 0x2ea415b81d31e52) (w 0x1c8479d86b90412 0x208c4e2842d0d6e 0x20844bd844f003e 0x1abc31a882b0e66)) (q (w 0x5d471e42098402 0x79c11180fd05fe 0x1c24100820903d2 0x1bf436e87710dda) (w 0xe9c1d286b90e1e 0x1adc3908f3b18da 0x113c00f882b0e66 0x2714216882112f6))) (q (q (w 0x2042b686351046 0x27400f8d53109a 0x25ec22780210116 0x26c0ac86351042) (w 0xc24688829c82eb 0x18cc3158bb704d6 0x244478289088403 0x28cc44b420990ee)) (q (w 0x9b4184820110f2 0x1ccc0eb823b073a 0x82431586351056 0x20ac39981d70046) (w 0x27540d1853d0136 0x8421681750682 0x5640408823138a 0x18d4410897b089e))))) (q (q (q (q (w 0x80617d8bc1073a 0x3ca41018e4303a5 0x3a92104c6b90e72 0x8046148209056e) (w 0x1ccc045809d0d5e 0x354c426882b0d96 0xd040d18159003e 0x113c010842d02ea)) (q (w 0xbec5e0882112f6 0x18d441189c5073a 0x5667218efa8043 0xbec25181151839) (w 0xc8c09b811e82eb 0x382416081f70403 0x2b7a2b6c153035a 0x4e419182c10566))) (q (q (w 0x75c0e88e4300e2 0x3dc08f413982a6 0x38bc09c831d17f6 0x31b41d283b70782) (w 0x1c8438d856d1e76 0x1bb435b86bf02a6 0x5d421680151cba 0x1a9c18a8021073a)) (q (w 0x1ccc3be8bc100f6 0x271441586e10e0e 0x25ec227801f1046 0x35ea09cc6351042) (w 0xdac09f890105c2 0x2f24483890507c2 0x1ec17d81150216 0x113c00f882b0e12)))) (q (q (q (w 0x15b631a882112f6 0xb9617282ef0e71 0x1741068e4303a9 0xacc0848739027e) (w 0x1ae417281530646 0x89407b8c1880bb 0xd1c02e831d17f6 0x1b5c2b6842d1516)) (q (w 0x1bb435c86bf02a6 0xe74009819f1cba 0x1ec35383150042 0x1c24399877d1782) (w 0x208c4e2882b0e0e 0x20844bd844f003e 0x240207bc1390c6a 0x152c31585391646))) (q (q (w 0x454215890711ea 0xc540108bc105f6 0x113c1af88230fe6 0x4e431a882112f6) (w 0x14c100411581ee 0x75c02e8e430582 0x56202ec15300f6 0x1c8402e82251daa)) (q (w 0x397437686c30d6e 0x10b45458015068e 0x7c09c80f7022a 0x27144bd8a3b089e) (w 0x1df439987090e0e 0x20ac411882100f6 0xbec1ce86a70c6a 0x4fa02ec0211782)))))) (q (q (q (q (q (w 0x43c0858bc907c2 0x248c798891a81ef 0x21d2085c92110f2 0x3d5c5ab826504f2) (w 0x242c7988912821f 0x42c08788771222 0x19c43268e6313aa 0x1b0c426835f0d5e)) (q (w 0x1f62085c42d0676 0x42a087c3650712 0x7d40fc82ff01ee 0x1c6c0d681e903ce) (w 0x1bb435c86bf0ee2 0x1ec04080131cba 0x20e44e2882b0e12 0x25ec227801f1046))) (q (q (w 0x3d6a07bc6351042 0x1c9c3918115909a 0x4e61b083651df6 0x1fe03f82fd16ed) (w 0x2c09c86df194d 0x7c41587331d8e 0x18d4410897b089e 0x4e646484a301ee)) (q (w 0x3c9447e8a2f1e59 0x1adc43887211e4e 0x232409c80990972 0x20ac399807b0102) (w 0x20844bd844f003e 0x1aba09cc0f70c6a 0x80636181f9909a 0x271409c842d002a)))) (q (q (q (w 0x25ec227801f1046 0x99603d86351042 0x47c16582b90e71 0x6cc0a88071026a) (w 0x1ae40eb81d11c86 0x193c15c8670826b 0x1ce4165810a8573 0x822085c2b90d72)) (q (w 0x4d415c810b03ce 0xefc1e08e2f04ca 0x1bb463683a5076e 0x10b400a810f1cba) (w 0x1ec04080f70272 0x20ac37087070e66 0x7c4118839138a 0x18d4410897b089e))) (q (q (w 0x1b0c25c81f881ef 0x113c00f807b1cba 0x42e31a882112f6 0x2645d1866b00fd) (w 0x208c3f984a30216 0x38b203fc0f70c6a 0x21e448d892513a6 0x3b3c480410b9242)) (q (w 0x4d619d88fd152a 0x4d45ab8ed91221 0x2d5c43b41398676 0xcec085813910ea) (w 0x14e477983aa8273 0x2134357813906d6 0xd1c4ea86c30d7e 0x1fc2168a8b002a))))) (q (q (q (q (w 0xd7c00f80f70a7a 0x1ec4e2897b089e 0xe7431a88231042 0x845e0808105f6) (w 0xe946b4402180ba 0x82c106813e80bb 0x81c102813e80ff 0x1c24399807f03a2)) (q (w 0x3de036822680ff 0x3ccc0ea41398806 0x2b7c10481d083f3 0x8540a8813e840f) (w 0x75459a8e430426 0xea407c8e2f15be 0x7120a8c6b90e72 0xd841b283ab0e4e))) (q (q (w 0x1e2c3cf8ede8417 0x10bc21881a3077a 0x8561b2823113da 0xee453881cb0725) (w 0x12443e384bb05c6 0x8c40d18e5b102e 0x1ce2132c42b0faa 0xac4172c1d1035e)) (q (w 0x8c4121831d0576 0x6bc10882168adb 0x19546ac8bfb05d2 0x10b440b833d0f16) (w 0x174410a82651cb6 0x27143af836106ca 0x208441487991046 0x32c436188130d7e)))) (q (q (q (w 0x8c431a882b0d96 0x31b2132c19d0346 0x17462178431077a 0x3b2a36fc1b71869) (w 0x38bc393c3a500ba 0x67413285d10dbe 0x1a9c658856d0346 0x20ac36587330ebe)) (q (w 0x18d41188823138a 0x99636187d50d72 0x12442b6c2a30f8d 0x4561b081148923) (w 0x6bc0f882a30e71 0x74c0eb8243102e 0x2a2c1c4831f0f3e 0xd9410a8115085a))) (q (q (w 0x271441586cb0e66 0x18d441082311046 0x1b0c42686bf0d72 0x68c2e8411584ca) (w 0x8c4746431f93da 0x1b0c42686bf1042 0x208c4e2811504ca 0x15623ecc1a30c6a)) (q (w 0x3562591c6130ce6 0x17d432785650426 0x6dc73682010ce2 0x31b41d283bf1c5e) (w 0x67412087d9085a 0x28ec41c875f0346 0x45418f82651042 0x20ac3658823138a)))))))) (q (q (q (q (q (q (q (w 0x159606380cf0c6a 0xb1c40b82070f3d 0x8c41008665056e 0x134c44642018d7e) (w 0x8241724665917e 0xf840fd86af056e 0x8043d28e2f1ab6 0x26c0b785650486)) (q (w 0x1c3c1328115063e 0x1b0c35c8791109a 0x33c06680c7073a 0x20ac37086cb0e66) (w 0x8c451d8823138a 0x27b208ac6351042 0xb92100c09d0342 0x90c15d82b117f6))) (q (q (w 0x72c53842658462 0x1b0c3ea872685cb 0x4e602c8138863f 0x15960f88de90411) (w 0x3de79a81cd01ed 0x20ac36582010229 0x2ff443241158c6a 0x22fa393c9651176)) (q (w 0x316c78a47d998b6 0x1f642838531091a 0x123462e896c891b 0x2552246c6330e4e) (w 0x12344ae895b18b6 0xd7c7848f50891b 0x2c8e5918cae8e4f 0x1234469872712da)))) (q (q (q (w 0x205c1918649029a 0x754130825f0d5e 0xcec1c4838700de 0x7dc0308bc9085a) (w 0x6b470481e703ea 0x334410844b0852 0x20ac37087330efa 0x213431a8823138a)) (q (w 0x1c6c35c86dd0d86 0x1afc3cf8361070a 0x12361b280cf018e 0x75c1c48bc90859) (w 0x47c24b88168dbb 0xcf40e9805704be 0xc840ba842d0712 0x33418a831d044a))) (q (q (w 0x1ae437e86d70e0e 0x1b741b286bf0f3e 0x17c7638361091a 0x25ec22782fb022a) (w 0x20ac3998823138a 0x18d441080c7019e 0x2134357839d0042 0x31c06782fb0d86)) (q (w 0x884357431d8042 0x1ccc24686dd063a 0x3b1c41189c51056 0x213417d811500be) (w 0x31c1ce80cf0d86 0x20844bd844f06c2 0x398a18ec0210c6a 0x308c12f88170c9a))))) (q (q (q (q (w 0xc7425c842d0712 0x271441587330f3e 0x45402f8ec71046 0x31c35f871b05f6) (w 0x113c1b280cf073a 0x8431a882112f6 0xc745e48a8a863b 0x271406780c706c2)) (q (w 0x17c1ce8ec71046 0x20844bd844f022a 0xc7601082fb0c6a 0x31b421681170d5d) (w 0x7440db8e2f074a 0x1c6c361884d035a 0xc8606780c70d7e 0x3fc7218163023d))) (q (q (w 0x31b41d283a710c6 0x3344108117085a 0x20ac38387330efa 0x1bf431a8823138a) (w 0x1abc06780c70d72 0x1b0c42681f503ee 0xc840f480c7019e 0x27144bd844f1d8e)) (q (w 0x20ac3be87331046 0x205a246c6351042 0x38bc3cf83a90f8e 0x12340e881b704be) (w 0x1ccc3be832103d2 0x113c41189c51056 0x3b1c31a882112f6 0x33c06386bf0d86)))) (q (q (q (w 0x123611286ae8643 0x4540bac31502e9 0x18d4410897b089e 0x389236ec2fb0042) (w 0x23f445689010c4e 0x2324438876d120e 0x10b432484a30dba 0xe943cf8c6d102e)) (q (w 0x308c43181b704be 0xc8410c848d1c86 0x27144158733019a 0x113c08a805f1046) (w 0xbec31a882112f6 0x1afc38d86c3109a 0x84067839d018e 0x175475e4321863a))) (q (q (w 0x6b40fa81e70ce2 0x6dc7218f2903a2 0xefc71788630572 0x12e42168c6d074a) (w 0x271441587330642 0x3b1c51d88231072 0x25ec227811500be 0x1ae417d86351042)) (q (w 0x1afc38d86c31026 0x84067839d018e 0x42419141ad863a 0x58c2fb825d0e96) (w 0x2f241d586af0dbe 0x2b6c5fb8e43033e 0x38bc0db85391cde 0x1ce2084c6c3109a)))))) (q (q (q (q (q (w 0x8dc12e825f042e 0xc8678c887084bb 0x1b7625f84cf0765 0x24e4444878f10d1) (w 0x1b741904b3596a2 0x3c5c4454ba987aa 0xd7c59a8ba9176f 0x37b25d4c44f06d6)) (q (w 0x2ea45e0c95d1e46 0xa8c191814d02c6 0x33412d87c7054e 0x31c06786c306be) (w 0x2ea622783df0752 0x58c39c82b30645 0x74472181af04c2 0x2ea440b854103ae))) (q (q (w 0x1ae40408a3b04ba 0x6b408483e107be 0x33c3af87f3063a 0x1ccc08b842d018e) (w 0x17c763882b0efa 0x20844bd844f022a 0x208c4e2839d05f6 0xc8a084c0210c6a)) (q (w 0x744721826102c6 0x4240cf82c11d5a 0x1ccc3be80cf018e 0x17c1ce8ec71056) (w 0x20844bd844f022a 0xc7401082fb0c6a 0x26bc4ad4109835a 0x1aba08bc95d11fa)))) (q (q (q (w 0x1b0c42682fb0212 0x42601080c7019e 0x204c71785d516c5 0x214c438425d8d86) (w 0x2cd45db86dd0642 0x113c1b583d506be 0x98c0e4854d1782 0xf7c5d38bfb046e)) (q (w 0xc6410d825d074a 0x20ac3af80cd04b6 0xd7c51d88230fe6 0x113c08a805f0102) (w 0x1afc31a882112f6 0x12340d6831d1016 0x33c361884d0212 0xbec01080c7073a))) (q (q (w 0x98c15388168213 0x23f44ba895a8393 0x1aba10dc8811242 0x1b0c42682fb0212) (w 0x42601080c7019e 0x19342a28c1f0ce1 0x38bc0db8ee715b6 0x1ce2159c97b089e)) (q (w 0x67c2a281af0572 0x3a2160c1d703aa 0xc664778135050a 0xc6443d81ed1109) (w 0xdac08582c10046 0x112c21486330566 0x20e44158733019a 0x20844bd844f06be))))) (q (q (q (q (w 0x33c06386b90102 0x10b419d8bb50a7a 0x208c4e28ec70972 0x2eec12e42b38c6a) (w 0x23bc78c43199c5e 0x12366a8886e8643 0x23bc09a82850671 0x2204246888a826b)) (q (w 0x273408f4135826a 0x12360b98057044e 0x8dc15c864f16fd 0x4d4157848d1e52) (w 0xc641d4836b0216 0xcec15982191852 0x1a9c25c8bb5085a 0xc740d6853d0212))) (q (q (w 0x27144158707019a 0xd7c51d88231072 0x113c08a805f1d8e 0xbec31a882112f6) (w 0x1d1c38786fd0dae 0x8406780c70d72 0x5d42164109873a 0x45402f8109002a)) (q (w 0xbec410897b089e 0x8431a8823138a 0x241c68488ac826b 0x232410d88ef0eda) (w 0x3341ce8b77026a 0x331c10c80990102 0x10b4251882b0e66 0x45402f8109002a)))) (q (q (q (w 0xbec410897b089e 0x8431a8823138a 0x193c705873e826b 0xeac3a088170f56) (w 0x4d47ac84a90ec2 0xd841c983f90772 0x10b466388290f32 0x6bc41189c5002a)) (q (w 0x2c0e9825f036e 0x424009882b0e66 0x25ec227811500be 0x8431a882105f6) (w 0x5d641d88ac826b 0x215c4278735120e 0x113c1af82250086 0x128c31a882112f6))) (q (q (w 0x23244cd8ca6835b 0xe7409a81ad0437 0x6dc6638099019a 0x20ac399800b03a6) (w 0x5421684a30026 0x113c08a805f0212 0x271417d882112f6 0x4d601086351046)) (q (w 0xab4203822505a1 0x2024249876b0f5a 0x16fc5f88b9f1016 0x1c0476941ad83e6) (w 0x3aac630866f1332 0x10b41b08393035a 0x5d447e41ad83e6 0x8940218857120e))))))) (q (q (q (q (q (q (w 0x128c112884f0946 0x2fbc2fa81ad0436 0x128c09a8eaf1746 0x6bc13081b704be) (w 0x331c04c81d3085a 0x42400580150026 0x1e64227811500be 0x1ccc4e287f312f6)) (q (w 0x208441480cd019e 0x8431a882b1046 0x1dba010c2fb073a 0x1e2c105823503d6) (w 0x31c3c54043867a 0x10e19e801f0086 0x4264948f091245 0x3d544448f091105))) (q (q (w 0x6bc084c1091e16 0x1ae440b86550e72 0x1ec72d823f029a 0x129421785250102) (w 0x7540eb819d0086 0xcec1a18389070e 0x20a43f1882b0e66 0x113c00f8823138a)) (q (w 0x121c31a882112f6 0x18cc225851b070a 0x10b2021c6ab0852 0x208c4e280431bbe) (w 0x25ec2278361003e 0x912021c6351042 0x1e2c11a876f1372 0x354c21881159e8e)))) (q (q (q (w 0xd8425284ad1b96 0x5340408108826b 0x5b432a8f288213 0x42411880cd102e) (w 0x1adc35c85250e1a 0xcec1c3833d0f16 0x10b403d809d1cb6 0x10c3558135085e)) (q (w 0x20a43f1882b0d96 0x7c41189c514fe 0x18d4410897b089e 0x112c28d8385090e) (w 0x10e35284290c66 0x4266368d231d21 0xa8c40b8f370f3d 0x1e1c0ce876b059a))) (q (q (w 0xd3412282470f12 0x4d64bd8003046a 0x74c11982030471 0x6841008f21048e) (w 0x4d46368d230212 0x1b2c399842b0d56 0x208c4e28a7f1056 0x20844bd844f003e)) (q (w 0x12b425280430c6a 0x74403f81c48213 0x1ccc119823f01fa 0xaac153813e80ff) (w 0x1c2403f88170f8e 0x1ae437e86ed0a46 0x1fe03d86b70e42 0x3f64998b4f12bd))))) (q (q (q (q (w 0x3f607e8c5d1761 0x3f44b68c5d12c9 0x1fc11888170c92 0xd7c4b883e10f3e) (w 0x7c03d86bf0946 0x56203fc97b089e 0x1ae4119823f1e52 0x89a07ec6b70e42)) (q (w 0x7a40f5813f02b6 0x205c3e382ab054e 0x1ae43a386ed01fa 0x3f603d86bf0f3e) (w 0x1f1c24882a71d81 0x1e7c07e8231102e 0x372c4b883e100fe 0x2746a986bf0d56))) (q (q (w 0x1294084843100f6 0x1b2c38487330ebe 0x208c4e28a7f1056 0x20844bd844f003e) (w 0x246a03fc0430c6a 0xb5c44c40fd9eba 0x3f4084cf5d195e 0x1964084413591a6)) (q (w 0x4247ae893a8213 0x29fc46c88d301fa 0x10b402186ab0676 0x1fc31a8823138a) (w 0x1a941ce82fb0042 0x1aac01040438042 0x2b2c0c488a480ff 0x2f1c43882850672)))) (q (q (q (w 0x208c4e28c1d1192 0x1ccc00981d70432 0x3b1c00586351056 0x10c02f842b073a) (w 0x12c425784a300fe 0x149203fc2fb0042 0x1bb46368155076e 0x7c00a807b021e)) (q (w 0x43e39389228213 0x3b4142872711fd 0x236c040810f10e2 0xe1c2438525029a) (w 0x10a4319838512de 0x1aac28d82fb0896 0x20844bd844f0676 0x1f8c41189c5085a))) (q (q (w 0x17c03f86351052 0x43e1ce80210086 0x218c29281651c85 0x56663683a5076e) (w 0x4240ac86a5021d 0x113c00a801f1d8e 0x27144bd87e3085a 0x2084414807b0e66)) (q (w 0xe7431a882b1046 0x1fc021805f0042 0x1fe77688928087 0x42647f8dad1125) (w 0x8d4361880b0ecd 0x12b4257810f8692 0x68c2178431048e 0x10ac0fe87e482b3)))))) (q (q (q (q (q (w 0x5646a9880b095a 0x20844bd844f003e 0x1fcc41586cb138a 0x3bea0b2c6351046) (w 0x24220b6c1d71daa 0x16a0bac92b1ebe 0x3d4c0c4812b1b66 0x245c7af8877112a)) (q (w 0x4fc07a88db1ebe 0x7a40f382ff02ea 0x14946ad80691c82 0x5b4721806702b6) (w 0x68c38487330dda 0x1ae43b8880b0f22 0x1a600f86b70e42 0x24ac5408b4f1249))) (q (q (w 0x4fe5a788d48257 0x22cc0adc30b1af5 0x4fe46d813f126a 0x25b45a98b4f12d1) (w 0x3343d2812b027e 0x14f417d80690462 0x29fc41487e31476 0x1aac6a9808106be)) (q (w 0x7c0ac809d0116 0x1b2c410897b089e 0x68c3f9882b0e66 0x59421683471516) (w 0x208c4e2839d0042 0x8435280430c6a 0xab435582d080d3 0x714066826100fa)))) (q (q (q (w 0x202c37d871f0ed6 0x7c5d38bf1100a 0x17d429c81f30406 0x3abc5d181d30bf2) (w 0x3b1c0058013034a 0xe7425284ad0962 0x1a402f80430042 0x208c3f9882b0e66)) (q (w 0x18d4410897b089e 0x14c742811e80fb 0x3e440b865502a2 0x101429c8ed50552) (w 0x14941eb8d5b0756 0x1afc51d86ed02aa 0x7c36187af0f22 0x24040ad88ac80a7))) (q (q (w 0x2d3c49c40f992ea 0x21c446d80f912d2 0xd7c040853d0256 0x3b1c02980cd0d56) (w 0x2a2c2168349068e 0x25ec227807d138a 0x208c3f988290fc6 0x20ac39987090e0e)) (q (w 0x18d4410805f00f6 0xbec010804300d2 0xfcc03140f9873a 0x22b418589a90d26) (w 0xa145e1824e823f 0x4fc08f8906827f 0x23243a5887101ea 0x390c13180670bee))))) (q (q (q (q (w 0x97473785cb0426 0x3b547738b63036e 0x14c06680f912e2 0x1ccc3af808105f6) (w 0x1fcc41587070e12 0x2a2c41487e31476 0x3b1c1a380210d56 0x1f421683490d86)) (q (w 0x7c0218823138a 0x18d4410897b089e 0x1a402f807b073a 0x12ea010c0210d4a) (w 0x1b0c3e881a11e1e 0x31406583ab0e86 0x128c62d8f4509e6 0x24e41fc8ebe8087))) (q (q (w 0x32944f4853310d2 0x21a409e8d3880a7 0x6540c08b4d0fd6 0x2224029814d0316) (w 0x1384226804312b6 0x8cc5fd40438946 0xaf465881530646 0x1f445af84bb05c2)) (q (w 0x244c3a487430c56 0x17e2518c5b1e8a 0x1a649c83670229 0x20ac365877d0085) (w 0xef464c88290f32 0x208c4e28431085e 0x2eb445d40438c6a 0x3d662d807d9226)))) (q (q (q (w 0x13a425184e111b2 0x208c4e2842f0086 0x3c244b240438c6a 0x10c419d804312da) (w 0x10e31a8823138a 0x62c01b8ca510c9 0x220c7a488a10726 0x17c1dc8c5b12aa)) (q (w 0x123c07a84e909e6 0x26c27084a30856 0xcf41b3878a80bf 0x45619d8f0881f3) (w 0x47e4598bad1215 0x17e02f8f410859 0x5461d580cb1aa5 0x120464a4155867a))) (q (q (w 0x13cc277815482b3 0x21a41fc8b3282ab 0x10b42518ca50a66 0x24e469f88bf02aa) (w 0x2294270818b02b2 0x1aac4ad415b8136 0x17c444891702b6 0x271441586cb0efa)) (q (w 0x18d441487991046 0x236c1ce80210086 0x13943e6805c8087 0x16fc5ce82bd1012) (w 0x3264711824b17de 0x17e0d1842f0fb6 0x22e20b2c4d31e9d 0x22320b6c911175a))))))))) (q (q (q (q (q (q (q (w 0x5640b281758302 0x54208fc11f02da 0x21ba0a8c4f309de 0x54408f8877175a) (w 0x26c2708341068e 0x1fcc4e28da682db 0x22f20b6c16d034b 0x24520d6c8af1756)) (q (w 0x6b45d681c59dae 0xd1c72f86b90372 0x208451d84e1034a 0x5b427486351046) (w 0x22c04e86351046 0x7a600c81d282db 0x25a42eb85990add 0x2d4c72f86b90372))) (q (q (w 0x14f44108a3b068e 0x2e720fec95b0c6a 0x1f943f48bef0576 0x139427181fd085a) (w 0x245c315815b12b6 0x20a43cc816d1112 0x17c045809d0346 0x1b2c41189c50fe6)) (q (w 0xe7401086351056 0x6940b2883483fb 0x740f441a58a7a 0x13942718edd03d3) (w 0x25b445381a512ba 0x27404581fd1116 0x10c0d1805f0136 0x1b2c3998021073a)))) (q (q (q (w 0x208c3f989c51056 0x5ec6f340438c6a 0x10e350804280bf 0x6961d58bef15ed) (w 0x65c0ac806900a5 0x3cfc494888912b6 0x3d44b240698676 0x3b4448b41fd9e12)) (q (w 0x13a40fe8f008417 0x128c19d83bd00d2 0x138421784311932 0x275c3158f5280d3) (w 0x236c30985c116be 0x7f67788f450606 0x13840fe81551e99 0x256a0fec33b0136))) (q (q (w 0x86e444891702b6 0x234a0fec1fd12da 0x128c10d822798b6 0x7f646d81fd085a) (w 0x1f425181150859 0x13a410584e101ea 0x1a603488db03fa 0x22fc03ec3071aa9)) (q (w 0x7f64948889122e 0x82e218833b1e7e 0x232210dc2d713e5 0x86c44f425d9e06) (w 0x220a10dc9551242 0x97443c886d0836 0x10a45a0821b8436 0xcec04d80810896))))) (q (q (q (q (w 0x10a410d84a3085a 0x7f404d80810896 0x1a427384f50416 0x2fbc087406989c2) (w 0x68c2178431048e 0x34fc27488be821f 0x222448b815b12b6 0x7a408788db02da)) (q (w 0x1e6402180690346 0x8441087331052 0x208c4e287f30c66 0xe7431a882b0d96) (w 0x13b427881a482b7 0x7a40878d5302b6 0x18cc02180690346 0x1b2c3998021073a))) (q (q (w 0x208c3f989c51056 0x18d441487991042 0x18ac1848b5e8087 0x43e269853080d3) (w 0x24a444486d3122d 0x120464e415b92da 0x69611a86c282db 0x1f6c12383490786)) (q (w 0x7f60d1842f0862 0x8d4105c4f30dd9 0x10c412381fd0692 0x31c35941fd8346) (w 0x86e1de84bb0f96 0x205c1f185690f3d 0x1e9c10a83ab035e 0x174436187651ab2)))) (q (q (q (w 0xad406380070d7e 0x20841008a3b0ebe 0x8c41228c99019e 0x27142178431077a) (w 0x1b2c4f6819d1046 0x1ae210ac6351056 0x86c72f825d818e 0x10c464c83bd042a)) (q (w 0x80441189c5085e 0x18d4067882b0d96 0xb8c1728390842b 0x1f1c1ee83d9063e) (w 0x1a8424a87dd09ee 0x67436f879d102e 0x1ccc3af80cd04ca 0x20a43cc8823138a))) (q (q (w 0x1afc6a9809b1042 0x33c10a808b0d72 0x20ac36582010462 0x84c2ea421b8c6a) (w 0x9860db8e6d0ad2 0x3b3440b8e5b0f3e 0x28ec1d483a7092a 0x1f1a154c8130462)) (q (w 0x15a43ce8817054e 0xa9e1188a3b14e2 0x1e74121856d102d 0xe4415381b70396) (w 0xf741ec83e3063e 0xa9e3ee823109ee 0xa9a155c6130aad 0x1afc6a9809b0552)))))) (q (q (q (q (q (w 0xab2159c0cd0116 0x9044c082f50ca6 0x15a2156c231033a 0xb460db8e6d0d12) (w 0xb340f3806103f5 0xb443ce88170546 0xedc156824303cf 0x13c407d83ab067a)) (q (w 0x5bc1598f3d09da 0x26c1188a3b019a 0x1acc3b1870b1aa6 0x1adc36d80070dfe) (w 0x33415342a38116 0xa9e0458d530136 0x90c226838b03cd 0x13d40b780fb055a))) (q (q (w 0x12ec02e83b9054e 0x86c151842d091e 0x271437087330ebe 0x20a43cc8a3b1046) (w 0x354c3ea809b1042 0x1bfc35987630e16 0x22c35b86db000e 0x1b2c1008021042a)) (q (w 0x18d411880cf1056 0x248a07dc39d0086 0x175c73c40fd81fa 0x2d444b4830b03cf) (w 0x192409a896d1252 0x8c412d879d102e 0xcf4355844d04c2 0x397c6e5842d0676)))) (q (q (q (w 0x204c07d84e509ce 0x26c0458d530d72 0x27143af8021042a 0x1b2c1008a3b1046) (w 0x18d406788211056 0x73409c40fb8086 0x100c0fd80591e6a 0x4d635987450daa)) (q (w 0x19e445184d312ad 0x6bc03081348273 0xd1c35b86db0346 0x1acc385816f0682) (w 0x68c2b28a7680c3 0x4d43d78060826b 0x16407b40618682 0x1841ec83e503f6))) (q (q (w 0x3340b78135035e 0x26c0d18341068e 0x1d1438586d51aa6 0x12ea030c08b0d66) (w 0x10b207bcbef091e 0x26c0d180f700c2 0x2bda030cd530faa 0x1842728e5f1b96)) (q (w 0x354c35f86b904ca 0x68c4f682430116 0x8c410080cf01f6 0x1d7c010839d0086) (w 0x20ac37086cb0e66 0x18d441187f3138a 0x18610583aa8087 0x15a207bc2350d86))))) (q (q (q (q (w 0x3140d984f70b9e 0x266436187610fae 0x3ee1d587a10e82 0xd342b481cb0721) (w 0x208451d87890f3a 0x85a09ac8290f32 0x15a20fdc1cf0396 0xd343c0853b0366)) (q (w 0x1cfc18081fb0722 0x13c427981350ee6 0x3ec1ec83e507c6 0xadc3348785102e) (w 0x3dc1238245033a 0x2d1441487991476 0x10bc25a86a7095e 0x20844e284311932))) (q (q (w 0x18d441586cb1046 0x75410e840681ef 0xa43d581b10722 0x29ac3a0899906ce) (w 0x244436989208363 0x236c7708a331e32 0xd343c18f29109e 0x6400e839103aa)) (q (w 0xf741ec84f109e6 0x7a40ce82330362 0xd343c3879e83f7 0x6400e83910ad2) (w 0x6c440b83d907c6 0x91415b86690f0a 0x3dc0f4819d03f6 0x2d1441487991476)))) (q (q (q (w 0x12d435384af0946 0x27142188c99085e 0x1ccc36588231042 0x3c4a07bc6351056) (w 0x8cc16382030472 0x92c0e981d70bf2 0x40d0800f048e 0x10c464c84b501ee)) (q (w 0x20ac3658733085e 0x208c4e288211476 0x54437640f78c6a 0x10ac33883bf02a3) (w 0x8fc0f4823d0bee 0x5420d8c08b013a 0x12d4045809d03d2 0x8fc0d8842d03f7))) (q (q (w 0x271441c882b0e66 0x6c607b86351046 0x22c04e81550dd9 0x85651981588417) (w 0x21e444b89211236 0x189c2eb8e648437 0x2b7c11cc8d5043b 0x18ac1848690847b)) (q (w 0x242c5b6815884c3 0x3ca413088771222 0x4ec10d823d03f2 0x192432788db0266) (w 0x13840ce82410ce2 0x1c209dc8d30d72 0x74401e820d0266 0x1cf410382091df6))))))) (q (q (q (q (q (q (w 0x4ec12182b7058e 0x1acc36786bf09ee 0xf0435286b70e42 0xe941d383b7077e) (w 0x1a64353820b069a 0x1ccc6a987890fba 0x20e441586e10d96 0x27441189c5168a)) (q (w 0x10ac31a81b10116 0xc0c464403d81ee 0x15642fe85ff0d22 0x125433885b711b6) (w 0x37da038c4e109de 0x274535874102aa 0x1a4431389148267 0x192410d830304c2))) (q (q (w 0x27543c0853b102e 0x741c88569069a 0xf641f184f30032 0x28ec270813307ba) (w 0x242a099c09d0102 0x21dc44a8911042a 0x192446d821b04c2 0x4cc19e83bf0ce2)) (q (w 0x20e427088d300e2 0x27145a288290f32 0x1a9c34c833b1046 0x20ac39981e90482) (w 0x20840d8842b007a 0x8402180f70c6a 0xf602186a5073a 0x22c04e8d5300c1)))) (q (q (q (w 0xd9c014838e80c3 0x1f5c0658ef480e3 0x12d424784af0e82 0x221419089568267) (w 0x1640b785d700da 0xc0c36b870f0d26 0x198c40b821b0ec2 0x744ea85690946)) (q (w 0xf8c27884f30032 0x4cc1ee83d907ca 0x67403080710d4e 0x12bc24784b503f6) (w 0x2740d8803d085a 0x13841ce80f70102 0x20ac37087330042 0x20a43cc88211476))) (q (q (w 0x208c4e28043168a 0x22c0a8403d8c6a 0x2ed40f481fd013a 0x841ce803d0346) (w 0x271441586cb0e66 0x10c31a88230fe6 0xf8c3618134807b 0x205c07d80c707b2)) (q (w 0x67415b86690f0a 0x326412284af096a 0x28ec217843113da 0x80441189c5168a) (w 0x33c410882b0d96 0x15a207bc6350462 0x8140fc40fb836e 0x1646ac81af14e2))))) (q (q (q (q (w 0x4ce35986d5033a 0x193c09986690485 0x5bc07d879d102e 0xf8c279838b0d4e) (w 0x3d641ee83d907ca 0x1d7c257842b096a 0x1e6451d86e10e66 0x208c4e28b451052)) (q (w 0x1c2c35c8d531042 0x33c07b808b0d66 0x20ac36582010462 0x1d7c15441338c6a) (w 0x80404586bf138a 0x354c34c882b0d96 0x208c41080cf01ee 0x1a9427b41358c6a))) (q (q (w 0x189c46a413b8fba 0xb8446d869102a3 0x73c0e58d59042e 0x1b2c2708243033a) (w 0x6c61f183e50462 0x6bc538820503a1 0x6c412082c70e7a 0x1e7440b86490c9e)) (q (w 0xf8c1a6839101f6 0x4ec1d283dd07b2 0x4cc21680cd026a 0x354c35f87890d32) (w 0x841ce80f70116 0x1e6451d87330ebe 0x208c4e280431052 0x208441586cb0402)))) (q (q (q (w 0xf431a8231019e 0x29dc1028a7081ef 0xb1c35f873d035e 0x27b4121808b056e) (w 0x80406780f70346 0x1b2c021803d0462 0x18d4415875f0e66 0x232417e8870807b)) (q (w 0x3de6f388808087 0x23f2099c71b17e9 0x256c488892117da 0x2fec5758c06826b) (w 0x74c0eb81b30442 0x5c00780111df6 0x13dc0a980c50d86 0xeac77187250fae))) (q (q (w 0x4ee1de87490e82 0x37cc0a9cf4b1e89 0x1a84251813b09e6 0x1c1c399803d073a) (w 0x10c40108c991056 0x18d441189c5085e 0xd343c3871a8277 0x6400e83911846)) (q (w 0x6c600083dd07b2 0x1c6c014801d1845 0x40d8874914d6 0x9e430182688367) (w 0x23dc3098675060e 0x23fc47a8993115a 0x45449141cf90ea 0x342c484411597da)))))) (q (q (q (q (q (w 0x13d40e781151226 0x10c421784a30086 0x45631a8823138a 0x13d408a8ee91209) (w 0x6cc09d84a30086 0x10c464c842f077a 0x20a43cc8823138a 0xf431a882b0e66)) (q (w 0x1572021c39d0042 0x128c2588c1d01ea 0x18d441189c5085e 0x139c2748df309c2) (w 0xf4010839d0086 0x4562518c1c8087 0x3b8c04480cb1791 0x73e1138b928277))) (q (q (w 0x128c0e784b70275 0x54c08a84f3091e 0x347440c41158946 0x298a09dc90512c6) (w 0x73e27784f30366 0x232a0fdc01500f6 0x7ec19e88d31eba 0x1ccc19d80810276)) (q (w 0x10b441487991056 0x2714040813b022a 0xeca0fec6351046 0x1bb2100ca610bb6) (w 0x19645914207802a 0x4ec0a98f450676 0x9cc40c41538102 0x204105c88b1232)))) (q (q (q (w 0x4ec7a28f0d02a6 0x195c44041538102 0x10b40fe8152841b 0x18d441189c5022a) (w 0x23da08ac0810276 0x54e48388f500d2 0x6cc0fec07b040d 0x81e00a8a6b067a)) (q (w 0x226410ac18102b1 0x564485423d911a 0x9960448bc88483 0x23da134c6a10229) (w 0x21d447a88ad00fa 0x242473d88788547 0x9a415186171e4a 0x4ec08a84f50102))) (q (q (w 0xf4010839d0102 0x2eb445641158086 0x13a4270890711ea 0x2d64458413b89ce) (w 0x2f2c134c8791256 0xa141818d788547 0xa8c43b88af1212 0x20409d86ab0547)) (q (w 0x139c6f984e709d2 0xe74021811509d2 0x3072021c03d0042 0x271421784a30d42) (w 0x73a08ac6351046 0x3ea062c799018a 0x1a4c48088310b96 0x1964712830b0c4e))))) (q (q (q (q (w 0x73e06386c28277 0x4ec48384f11dcd 0x23e41a180c5115a 0x45447b8c9d0902) (w 0x138447e88750366 0x208451d882b0e66 0x128c64c88290f32 0x27142178431077a)) (q (w 0x1542062c6351046 0x25ac2e081158b1e 0x3ec30b822712ca 0x4ee6fc83dd07c6) (w 0xcec4108a3b0d42 0xaa64d788c8854f 0x27f433a85c11245 0x97c0e942ad8c2e))) (q (q (w 0x205c3618017001e 0x74a12fc79f018e 0x31c3618017001e 0x97c32482ac8567) (w 0x1d241d582b3036e 0xa9c09d84f10366 0x28ec4158733018a 0x326441487991042)) (q (w 0x10c41de833b0946 0x18d441189c5085e 0xf7402940c5819a 0x20a43cc84e11bf2) (w 0x14e4ad88bf0302 0x7c411181730235 0x5c007801103ae 0x125c35086c31c62)))) (q (q (w 0x6dc12f80c70ca6 0x1c3437f82b3035e 0x1d243a087430756 0x6cc02984f11dc6) (w 0xef406680c51112 0x10bc2188c990946 0x271441587070e66 0x20a43cc88211046)) (q (w 0x2c1c940c58c6a 0x6d400d8c228277 0x88e06786b682e7 0xdc212fc03d1189) (w 0x5cc159877f036e 0x3b341a6871d0f02 0x173874e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(16,50779349004306307181355049),(18,89464348038143194538647559),(22,50779349004302458756079641),(30,50779349004302458756177961),(32,828759099802067089),(33,3407751859117066822048974518009897),(40,11363649248705133256724),(41,34439442522978321800426042360685472653663696920606),(46,12839492374438441771036),(47,5030594721826793206153853485162648),(48,15786408082237463954542165518253727750),(52,1148557008100139191),(56,99135754523020228232028167),(57,9335083946570127753244),(58,58337681387904169407537289),(62,106115154305177),(63,5755951639738425180188),(88,119996218156261733401092121),(91,1144014367420325942),(98,11327987025973090655182889468979176696525359349780),(105,51509329277412593564895366843241381892),(121,68009493773195773224362132),(122,77078356052853977187270686),(123,5030587293581873214100217961119768),(124,27204041057644087159070738),(125,108202919607636518030991401),(126,9334935312383825477696),(132,76473782331955840916291612),(133,490283500006180849937463902232),(135,9335065933273478987933),(138,1099008066954502340),(139,67707963335075671623598132),(143,5172640913692082485209272624070684),(144,703187724824897537175839735820),(149,564560506826321563436462940224),(153,1000285776880560203029144551428),(154,8264699844156526608436),(156,626473226745175372667871297564),(157,99135754491495030840270853),(159,869294244153688188),(162,7010478906672380321934),(168,17114783846),(169,76472749255711228795732020),(170,235234904737074163655513464853),(172,1013431975439237273),(173,9297726534876679028760),(178,1139534414273028249),(182,8302034753246343995545),(185,17075531272803331519280154414596054561880135539237707470675972),(186,8301759998481479745564),(187,725165861937872926),(190,6789163014883583885457),(210,1842001388075270148),(214,77078356052819892461027358),(216,446499648945733521453778869679801554509831),(217,446499648945733521454184698049423164645383),(220,108203325431501441642864647),(223,7261830578286269596025549368918022),(226,9408979010355601391670),(228,124833028297921364977139750),(231,1842020080041377796),(243,140204511649982),(244,1333122667058069511),(246,5030609574689117785028225318191240),(252,1814678264449886429628391664237996152915349817181549412356),(253,3657725124163449007751774352056163592894144533),(254,2545893893046081331206),(256,9408979023552426229964),(259,16472929506206210165950557168051454065958447227120567929995285),(260,3300651858811399798500765267985686288710811652),(261,76775238969547616439156760),(262,77077285956981944502960152),(264,1396146124410445839),(266,1013431975439229081),(267,130870278536229392593764366),(269,67102466970721374605377560),(270,17114652901),(273,1769962486003548164),(275,140204712886372),(284,17114636390),(286,68010268410337277459546140),(288,68010268527434721498038326),(300,1139514072167260308),(302,1787976884512931844),(303,54407860533659814626762793),(304,1148555358832697527),(306,3431477246561202905094),(308,58035191665053984163610648),(336,77078356066327389586833432),(337,626452369232543715628184485912),(338,5172628535200856391325101484908696),(340,1148557007965823040),(341,139103792046276),(345,8296238419832071502744963671965702),(348,14020088505352482938909),(352,36176403068442661775384061922898585558758138814472),(359,6198790622437203173461),(360,59489240672820323180530519413730222121),(371,1819524072808636460),(376,66498447197151379519078544),(385,869299739899117598),(386,12885926009),(400,5172571588446895590350834557501456),(421,25390246441303524251942918),(441,8412530502476195242009),(454,227806659853984634505198206984),(461,8302003217603390636168),(462,6198651001501764984857),(469,224306412503116),(500,1013430876934627488),(517,1148545462221480112),(531,9224480056518159024340),(537,227806659411204209047674978316),(542,125359158239381),(544,990910679573102740),(548,9335115471769868869780),(554,122060287959238),(557,123709488226505),(573,8117526769666905809044),(584,15053110685878018875453),(587,1270082716897075218),(588,15385134048311526514714),(591,14161248411),(629,1144031963700273247),(655,299612925157468246982843899924),(660,76473782561664169179316385),(663,68010268698602296885641361),(669,213861857525859),(693,131407277523143),(698,1108013067185873103),(699,130857387614406),(726,8597047484457519939624),(732,107599010100150317097787465),(744,841829452995819715360890863620),(753,66498041337237866604101656),(765,235303676428338),(791,5030594721826793206153855766880408),(802,136904768684216),(803,833231906056503320),(818,8302030215556687446044),(829,139104060407996),(830,11363577188362718978073),(841,140203706269886),(842,1035927980457377879),(843,77078097870495646521802942),(857,213856219611140),(858,207264116547604),(859,216055242866692),(860,218254266122244),(861,886396201694690895436865437737),(862,213858904293420),(863,222652312633348),(864,3318039),(865,224851335888900),(866,544992735691186244),(867,1531277205324406804),(868,3514653),(869,3547445),(870,1121526065158463684),(872,9372085499665912414236),(873,140200686051481),(876,3285261),(880,3547409),(882,3252501),(884,3318037),(885,3300651863963010237463783144844842611832406022),(886,1992383481144800231428),(887,139104663568468),(891,3514649),(892,3547417),(897,1121520016703504543),(898,833250047998459944),(899,3547421),(904,3350817),(906,3219749),(907,3252517),(908,3285285),(910,3350821),(911,3186983),(913,3252519),(918,1026907583170404377),(919,3481897),(921,3547433),(923,14757656497436332810258),(924,217707194990636),(925,213861052039244),(926,222105241501740),(927,224854020571180),(928,216060075294796),(932,222657145061452),(935,2531609),(936,3121461),(939,1026930671908069381),(940,2548009),(943,3547447),(946,51510160846302823079829717666335080452),(947,60487095108641116949374121985440030740),(948,1031430429889437724),(949,3350845),(954,1139531116745236680),(956,127558718496969),(958,3547457),(962,4605240012395964490480145081033479221900705796),(963,3318085),(966,106115020038268),(967,8301940144115842973841),(971,3481929),(972,3514697),(973,139101979713693),(974,224307217989731),(976,217709342736460),(977,229256362475570),(978,7261835529744121302002566739337252),(980,3542180230654153293840),(985,12581143384562709635110),(986,12581242475300793319484),(988,32644834507276464907952164),(990,31133566520768538924982345),(993,3514711),(995,15053110685878018850874),(996,14905536733288342437946),(1001,1387163114612752404),(1004,9408870922863422439454),(1005,881506399244266231986032812052),(1008,462838519469914276700740816795513250979861),(1010,107598382910851808959569961),(1012,126034354072493372836585513),(1014,1026930674324283433),(1015,762589200042650530362150666244),(1017,3416421),(1018,3481957),(1021,2941225),(1023,3481959),(1024,108504818881517118028062745),(1027,140200686116918),(1032,1040457421293019305),(1034,1121523316177961144),(1035,227057339220018),(1036,125906430894228),(1037,4464580473187864035348),(1038,544992735221284884),(1039,4464580486932766040093),(1042,9187586568371679437001),(1043,544994935452770340),(1046,8302007721203017785480),(1047,616568799736059176962473820184),(1049,77078356160941473930854558),(1050,9371972920119111884869),(1051,8412670170691841892436),(1052,3416445),(1054,7121298999747529662621),(1056,3383679),(1057,1148541614803321039),(1063,544739561115724545497841729552),(1091,1139547611432943800),(1114,1098984424299995164),(1143,869283249036984350),(1153,8006697660043565269044),(1171,8597047495454515265576),(1184,17114652841),(1196,977347096280104984),(1207,1540287703718486089),(1208,1540287703919812687),(1209,11363577188362450542617),(1211,1098984424098472089),(1212,9408812373322977894598),(1213,3383639),(1214,2810185),(1215,3383607),(1216,421971238504781358268365899946335844483076),(1217,9408965508355497394334),(1218,140203706269907),(1219,9003002017000365129797),(1220,1148557009912430812),(1221,1148557009039884501),(1222,1148539965267435730),(1223,11363464594523139842073),(1224,1013431976714764489),(1225,1067452076055625780),(1226,9297884160865784561694),(1227,8302007711854551572616),(1228,3320765255823988736044),(1230,14094442945646938538046),(1231,13208364209916567396422),(1232,1121515614495309896),(1233,1148557009576755388),(1234,8302025742199402438809),(1235,616567892746951952956283404412),(1237,9187577545776039968840),(1238,66498004443749719185293340),(1239,1148557007965921461),(1240,188571948974100),(1241,3468379745758919294996),(1242,1148557009912398040),(1243,1121531562716569813),(1244,1860040526267899954),(1245,1121530463137759433),(1246,2548021),(1247,58336500535054879513034782),(1248,140200082071711),(1249,1121515067961442473),(1250,3416405),(1251,8596867351469420511256),(1252,833250047998476328),(1253,833201119059836952),(1255,7084378455910975537177),(1256,73752777004220180550230217),(1257,8006751703237483102272),(1259,1148557009576886460),(1260,1121515067961417897),(1261,7121168378863580069916),(1262,160950945671151468505186172948),(1263,136903694819512),(1264,1148554810553598136),(1265,8117540287063462060180),(1266,869298094323605664),(1267,38386973832974677473402909),(1268,1013430875927609497),(1269,8006589573650897764380),(1270,1387138925356941332),(1271,136905774579798),(1272,1148536666665304223),(1273,139103590645948),(1274,1121530462735098040),(1275,1121530462130864311),(1276,9187586568369598701721),(1277,9335178538107838931125),(1278,1139548159443738805),(1279,9408708773486836048025),(1280,9002979499001624690836),(1281,9003024538847128756372),(1282,544748325828042871042367258648),(1283,140200484733111),(1284,1148541612990914702),(1285,257515709381282286892631621640),(1286,62642384557868216058849627587030974468),(1287,1148536666665402527),(1288,6198831174628346757150),(1289,833250047327371304),(1290,6825997952930667626524),(1291,3416373),(1292,29319882611912369523335172),(1293,2793781),(1294,1535756613347213332),(1295,3136252766445698842644),(1296,3136252767545411797012),(1297,1607840598483181641),(1298,31435797993682745161973780),(1299,1148557007965823133),(1300,1139511872942481556),(1301,3514709),(1302,1121531562716209321),(1303,6641553030194527731764),(1304,905329640322965640),(1306,139102985756733),(1307,22885113960),(1308,3579051193653321211912),(1309,3383655),(1310,2941285),(1311,1139534415481462938),(1312,110513268007048),(1313,9335065933273479381197),(1314,17114267831),(1315,1148554810553467064),(1316,1139548159779184797),(1317,139654017630407),(1318,1071984268623323333),(1319,8302007725051375820960),(1320,9408708773487305892000),(1321,14429913271),(1322,14429913142),(1323,9334921797191997825177),(1324,1121498015665127448),(1325,11437553318590417354790),(1326,2531625),(1327,1121530463204991192),(1328,1148557009711120606),(1329,3320765255821304053764),(1330,2140029502323630850052),(1331,8412584591855708831772),(1332,1387141674270367780),(1333,30226466255621554296102916),(1334,1540300898059345990),(1335,31435207585274149434720264),(1336,1396149973036736550),(1337,107598235332395619655786537),(1338,117110136283164),(1340,11437553318590417379366),(1341,1139545962031309010),(1342,1531274456545533981),(1343,1531277205324603421),(1345,136904768676053),(1346,9298230997419579539660),(1347,869298094524858513),(1348,1144030861974052948),(1349,1531279404817883209),(1350,810733700538114069),(1351,130857723297873),(1352,99135643779503741924089881),(1353,1144006672718241832),(1354,8412616116498780954676),(1355,8412616117598292582454),(1356,9335160520959879397580),(1357,1396170314471628838),(1358,99135754459968184181399577),(1359,139104597377253),(1360,267426484283635819374929559620),(1361,31133566403654604560826376),(1362,11363577184513824161817),(1363,1878056575655550996),(1364,1121530463204991160),(1365,574473094970082798742581878982),(1366,1013430875927601305),(1367,136904768413877),(1368,257506036793989633953746812936),(1369,15975263202941212065817),(1370,154487558414356),(1371,1148557009711120574),(1372,9187442420738211446838),(1373,819741999438938137),(1374,9187586561773334544583),(1375,10330415389651463372805),(1376,89464237222577360865640456),(1377,73753219726077949579468996),(1378,107599010100150316762169380),(1379,9187586561773334438041),(1380,1121523864054464665),(1382,9187586568371679338649),(1383,11437274089915827929119),(1384,9187586561774139646105),(1385,1121531562716471449),(1386,134155989721293),(1387,990910679572062229),(1388,68010194893611054185111712),(1389,36573843420999817516859428),(1390,9002984003701568995476),(1391,31131979875570177766735876),(1392,1337586683192967176),(1393,7748766872050519959116362566647870),(1394,1531292598487195668),(1395,136905708314808),(1396,869299194036486289),(1398,1121531562246709432),(1399,1121531563521925304),(1400,136905574113464),(1401,1121520016703291573),(1402,9408965512753745420478),(1404,9408965512753745215647),(1405,102767107283359978630840340),(1406,1121524412534292534),(1407,8560302678878136598664),(1408,136904298799288),(1409,1013431976446263389),(1410,136904701575352),(1411,12654934849062871531528),(1412,8302025743848334500000),(1413,9335065929974206242976),(1414,2924825),(1415,12581165904211053658180),(1416,1139548161053663293),(1417,1121524412534521910),(1418,102767107193235758475804692),(1419,1013428677844263072),(1420,544992735825420358),(1421,1148553157863211191),(1422,140200686059703),(1423,1035937876733272169),(1424,1139548161054646460),(1426,9335079443514820132892),(1427,1148555360443621598),(1428,1071982620496699568),(1429,140203706351847),(1430,1148541614534877382),(1431,127558852731081),(1432,127008962699462),(1433,99135754491495030840434705),(1435,1148541614534877394),(1436,13208413748962578186278),(1437,13208332683068834390054),(1438,9335124479518342357168),(1439,99135754595085519187116040),(1441,1139534415213011092),(1442,1531292598487392285),(1443,12654934852911363571720),(1444,9298028307391820775454),(1445,76473782561668567628742853),(1448,1135007172259709015),(1449,9298185943824139460677),(1450,16040198287),(1451,140200686051509),(1453,139104060481732),(1454,14161526967),(1455,1148557009710989502),(1456,8228216240753963761694),(1457,13208364209366676987945),(1458,139100368904340),(1459,1030043190745809848436311908425),(1460,1121531563521802441),(1461,71951727107388618047669606339116867622),(1463,123622995615113317506555912),(1464,1107991623554752671),(1465,76169004915578754046541854),(1466,186926976639044),(1467,45943830283361617287807000),(1468,140200014946457),(1469,9408974512256620175567),(1470,139100838273117),(1472,1148557007630377119),(1473,139102516584605),(1474,108202698242201285109932073),(1475,9408812373322977894601),(1476,1139528917520589001),(1477,140204712829133),(1478,9408708775685859311775),(1479,869283249305419806),(1480,5132063715993626837453504102244504),(1481,76773467834405364932804636),(1482,869298093987987519),(1483,4462664967283387205360403575185556),(1484,30224768984008543076139012),(1485,9408708775685859303581),(1488,2361444477154332344336),(1489,107598382910851807147368453),(1490,1396185707433091110),(1494,1148557008100057247),(1495,1072180899449401205105204060198),(1497,11437229051170506792998),(1498,1878069770868924493),(1500,1612345848116297735),(1502,1139544859096817812),(1503,139101174407316),(1505,106115557138556),(1506,9408979015306088816799),(1507,869298644079050780),(1508,28110661603829374198628358),(1510,1139544859096842421),(1511,139101174431925),(1512,106115221594236),(1513,106115019800630),(1514,27918278760),(1515,28723585128),(1516,1697874653382606856),(1517,179776191578188),(1518,1148554810553598168),(1519,5132068673496107844175547592024245),(1520,16912425057),(1521,75264229462674642682151064),(1522,1396220891536703526),(1523,15503909065),(1524,13134568226422474448964),(1526,139101174423733),(1529,123322977841576444254920782),(1531,107606942200102012205047885),(1532,140203236507838),(1533,1819489987478298665),(1534,9408852908465047462033),(1535,140203236450505),(1536,1612355193965158407),(1537,9003002018100078477460),(1538,108202698242201286787850313),(1540,1139548161054572653),(1541,28110846084807848009711620),(1542,881451090740431394915691765796),(1543,10920940888539839766533),(1544,98961750958101),(1545,4464580484184322654216),(1546,17046642785),(1547,130307430351045),(1549,12885893217),(1552,138551350992993),(1553,6004316231099598000573751083728900),(1554,130306960736462),(1555,1148557009711014095),(1557,99135754586070623149162501),(1558,89464348038150891455676424),(1559,13208332683068297371689),(1560,196269000269892),(1561,73752887684684622807498900),(1562,51509674085803495879067913687473897476),(1563,1144019866857775168),(1564,1148554808607285455),(1565,136904097587413),(1566,17114800359),(1567,2941239),(1568,1765480330611507246),(1569,1148538315999994054),(1570,9334917291941223202844),(1571,12544240884268098854917),(1572,1121530462063755417),(1573,1121524411594997800),(1574,136903493492920),(1575,8302034751047723458720),(1576,8191282198221881032848),(1577,126458804224199),(1578,9187451443338951557268),(1579,1139547610023387289),(1580,9335065929974743072916),(1581,140204712960220),(1582,139105000005852),(1583,99135754586077220420763656),(1585,123709085253769),(1586,1044961021591658672),(1587,9408960999808268959897),(1588,1139547609419669688),(1589,4464575992129231691817),(1590,30225949719762040749342724),(1591,9187577528182779985960),(1592,9408965512754550874334),(1593,15237474531176885067814),(1594,140204444524728),(1595,1121530463137865912),(1596,8744806135767129096376),(1597,224855966556164),(1598,3320805789321354485764),(1599,1139547611433074872),(1600,1121531563521679544),(1601,1121522215726686392),(1602,31435797993682745497518100),(1603,3800484189480675475476),(1604,8449622216635707965641),(1605,1139540463198052540),(1606,1062977070509400240),(1607,32644834507279763442794516),(1608,12544240884268099248148),(1609,1013430876867518665),(1610,1013431976446206112),(1611,1013431976379097248),(1613,1387141674270367764),(1614,8302034753247350628505),(1615,1535760461839351828),(1616,20871848040),(1617,1013431976714756297),(1618,1013431976714305681),(1620,140204511650014),(1621,1148536116774953113),(1622,140202833731774),(1623,139105000005820),(1624,11363577191111095369757),(1625,23958855784),(1626,1139540462862344349),(1627,9334921797191528063129),(1628,9408708773486366285977),(1629,7969862727490012913812),(1630,9335178535359059861661),(1631,869298094323605652),(1632,1031442526463664276),(1633,4564086912473254401421148626133056),(1634,140201625632927),(1635,10920940892388331790341),(1636,9335065929974743187604),(1637,1139548161054572749),(1638,1139548161054449757),(1639,2924853),(1640,1121520015226642580),(1641,1148554810553467081),(1642,4501446939737518915604),(1643,1121530462063829145),(1644,9335174021313602404500),(1645,1121531561441165465),(1646,140202632405182),(1647,9187451432340278157460),(1648,1121523865665151129),(1649,1121531563521925336),(1650,136905574113496),(1651,1121530463137865944),(1652,1121531563521908952),(1653,1121530463204868311),(1654,1139547610493419735),(1655,1121530463204942039),(1656,1013430876934611104),(1657,8302034753247350349981),(1658,1531270607113986073),(1659,139104127353029),(1660,11363757328498918924308),(1661,4624939093347372650784298522361884),(1662,206716306792489),(1663,7121204408760111628424),(1664,62871263855890825760325768),(1665,1148557009576493149),(1666,1148541614467653792),(1667,869294245227503764),(1668,9408852908468268695711),(1670,1139516820744904864),(1671,206716307021865),(1673,972865490711117833),(1674,3136252770294190981140),(1675,9408852908469007302810),(1676,136903694680233),(1677,136904701567177),(1679,1121531562716307637),(1680,77078355872688551347273756),(1681,30225949715258441121996806),(1682,11363464595622852796441),(1683,70126147119328882568274118),(1684,616563660990074482535658275016),(1685,1108007568822436055),(1686,7221164292126739278796507256168516),(1687,1121506820483260569),(1688,9335065929974743187652),(1689,117110337872025),(1690,1139547611433066680),(1691,1121531562716602552),(1693,7969898764534040232089),(1694,8301940157860812161177),(1695,17114259615),(1696,1139544858291314836),(1697,12618144960201368461391),(1698,9335174024611331768473),(1699,591805464962424588981524570308),(1700,1071984270166835400),(1701,487343506729484181095382454188539709521961),(1702,1139514621720789020),(1703,1121515067961434281),(1705,1842018980395655174),(1707,6247212440464241159045043227656198),(1708,26296276646654006083600388),(1709,12027736547755672788998),(1710,69288565170937551547237042047431360532),(1711,136904701386933),(1712,1121531563521540265),(1713,136901480063145),(1714,9408961008054606168217),(1715,107598235323386772274618404),(1717,13135149190774271000612),(1718,127008962699465),(1719,544992735691186196),(1720,10330361346455935025169),(1721,1148557009576632508),(1722,1148557008301646014),(1723,7121298999746523029657),(1725,140204712976574),(1726,136903627546777),(1727,130306356609221),(1728,1121531561441140889),(1729,1531292599292960788),(1730,1071984270166859976),(1731,9076843046386605293767),(1732,1013427027637182621),(1733,1148554809748136137),(1734,1121523865665077401),(1735,1121530463204597929),(1736,9187586568371679535305),(1737,5030592243528567713127237730640020),(1738,9335178535359395365021),(1739,9261364524271848161428),(1740,2941237),(1741,7969898756287098986644),(1742,1878070870179274802),(1743,1013430876733251744),(1744,169880721203220),(1745,136903627808937),(1746,9335174032858675683481),(1748,1139538264174731440),(1749,9334921797190722723889),(1750,1139548160047718557),(1751,1013431976445870225),(1752,1013431976445812881),(1753,139101979811997),(1754,1148557009912430780),(1755,99516071190612),(1756,1148557009912266936),(1757,1148554809747972277),(1758,136905171468519),(1759,1148555360644874430),(1760,136903493329049),(1761,135802304004277),(1762,139104932921573),(1763,15503655095),(1764,16980582629),(1765,1837521980522930254),(1766,76469022657601429519638569),(1767,7933005276386621128857),(1768,11363649242107861958661),(1769,1535760461839237140),(1770,626473226745202337637497864212),(1771,1121530459781800084),(1772,1139547611432681641),(1773,2109625644956638050465994297081897),(1774,139101979844796),(1776,6896269358449091014425790843887622),(1777,136905573720233),(1778,257522057164172478927826354196),(1779,614086269754247217548077826200),(1780,1396149423549374502),(1781,108202919607636520111628361),(1783,1148557009576673463),(1784,1013431976714739913),(1785,76166975773704256911294488),(1786,6936839128510041640058593185153028),(1788,38084705520614419095715870),(1789,1148539965468762310),(1790,1531292598890307652),(1791,9335047906772287815708),(1792,12885942393),(1793,15717068780756244143063044),(1794,5030592243528567699616438848528532),(1795,103375259109585343207776264),(1798,17046675577),(1799,106115221495944),(1800,604183656060510382628976263316),(1801,139654889152609),(1802,117110941851801),(1803,1144037459044016224),(1804,1135030259923492960),(1805,3209981195394148900868),(1806,869295895300251801),(1807,106115154387103),(1808,1139534415213011140),(1810,9408965512753745240223),(1811,140200686051497),(1812,1032535084037082625523725967380),(1813,36573991008492343938850836),(1814,8523409190730717511876),(1817,129757942775889),(1818,1121532109115932726),(1819,9297992271997732044824),(1820,15369674953),(1821,9335174023512827027657),(1823,7416352309540343185424),(1825,21761550277852453192908804),(1826,136904567087273),(1827,75264635327054916348788790),(1828,1148557009912447198),(1829,139104932520105),(1830,9335174032859279843512),(1831,31435871794169839217836052),(1832,136905774579814),(1833,99135754568063921825587268),(1834,11363649242107862130708),(1835,8302025743298779947161),(1836,1540300897388191817),(1837,247617931981227831982626873365),(1839,1783478785128718412),(1840,222854899623056136557652131844),(1843,89464348029142593159110664),(1844,959370087072440473),(1845,30830929165428868883472390),(1846,11437445230550093045801),(1847,89464348038150891925479432),(1848,89767428043307229095829545),(1849,257522661737870855769774694441),(1850,38387195256937462955900969),(1851,8302025743848535761041),(1853,1098978926540300436),(1854,1139511323186634900),(1855,117110270763161),(1856,1886474566522255916040699057848324),(1857,108203325431501442180112422),(1859,9298257997024158195865),(1860,31131795439656287464644612),(1861,129757943210197),(1863,881444743842984925567394422825),(1865,1148555359033942175),(1866,89464347903039054343864345),(1867,1860043277261791305),(1868,8301994210404135673992),(1869,255046176864326375480163336233),(1870,59485062437019034444325738196334854148),(1871,7969952812678377611417),(1872,11363649245956354228265),(1873,1531279404348022804),(1875,15385039467770274029593),(1876,68010194889106355112902815),(1879,107598235323386772274356229),(1880,4464580486932766040089),(1881,99135754491495030840434713),(1882,1139540463197888669),(1883,20737630312),(1884,8302007721203017785497),(1885,1071986468787191953),(1889,139104060506341),(1890,14905424107008606674981),(1892,1148557008301383839),(1896,1148556455726514206),(1899,140204712976606),(1901,106115020071065),(1905,37480242601799905253621788),(1906,864760401983094814),(1907,27204041026120537960660996),(1909,93091900287288364071419924),(1911,68010268698582502923993104),(1912,76471642207855933670211614),(1915,77077323026168211079413919),(1916,5152296607995633030923297032282142),(1917,6004321182859828938078344638955526),(1918,5172628535200856391325101552033944),(1919,93090719443434730103742484),(1923,344402312765356416808726103637576177090576),(1924,16980418756),(1926,54406311020664021645164574),(1928,93091014645392451370721300),(1930,631425590479436173187913859088),(1933,824257698526642228),(1934,1148541615004565708),(1935,42374172960366020242015003902202863768),(1936,11363433067126389547028),(1938,9334921795540850491416),(1940,1783457341564592145),(1941,562167573412603534570866997347470645829638),(1943,16912474233),(1948,626464158177998577594505142326),(1952,16979361861),(1953,1148557008570163357),(1954,76472970373431441928667166),(1956,68916888735839039288213528),(1961,9334903781686459678748),(1962,7969862735186661417108),(1964,1783494178157273166),(1967,17114259520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c2fc8be50d25 0xa9e0db80fb0ace 0x95c339855911a5 0xcec30b8081044e) (w 0xf402180c511b6 0xab612f839d0042 0x89c6fc84b71725 0xb9624784a307ba)) (q (w 0x26466382251e0d 0x1ccc27b87d70446 0x123c25180811056 0x208c4e2842d00f6) (w 0xbee0628635019a 0x25744608aad1275 0xf641c582271116 0x10b425182e505f6))) (q (q (w 0x1e6441189c5055a 0x10c06686351052 0x97c1ce8021007a 0x25a42c78556855b) (w 0xa9c48289630c36 0x20ac3af84e1089a 0x25b431a88211476 0x10c19d86a1055a)) (q (w 0x24e2172c021007a 0xee478a89e91666 0x10b4251848f00a6 0x22fc4b6818105ca) (w 0x1a84156888912b6 0x20a43cc8823138a 0x8402180cd0c6a 0x8e446942ad873a)))) (q (q (q (w 0x3b5c46a423991b6 0x28ec270844d054e 0x184c08a42a791b6 0x45647f89011326) (w 0x2084415875f054d 0x8433080430c6a 0xee409d42a7838e 0x3b8c70d88f90277)) (q (w 0x23dc64e8bc90902 0x128c33088fd10ea 0x3d22172c0cf00f6 0x35341dc838b13e6) (w 0x33c1728bc91dc6 0x20a43cc84e100f6 0xb401e80c5055a 0x8415384f109da))) (q (q (w 0x208c4e2842d0946 0x71c33080430c6a 0xbee11b881685cb 0x994771813b1c05) (w 0x1134172413b80e2 0x3ca2172c1c70042 0x1ae472181cd174a 0x185c5de80fc839b)) (q (w 0x20407ec3ab067a 0x5403d86c30676 0xb9419d80cf022a 0xb401e8043018a) (w 0x13c42768661055a 0x4560e38021054e 0x13b404082ad01f9 0xacc19d82a709e2))))) (q (q (q (q (w 0x31408a81b7019e 0x1ccc0168021007a 0x198402186351056 0x56447c42e5838e) (w 0x28bc1d5833d05fb 0xacc17288fd10ea 0xb401e873309c2 0xa9c27884ed055a)) (q (w 0x6dc067882b0042 0x19840218635022a 0x303c74042e5838e 0x31c06782e5085a) (w 0xa9c2788115036e 0xb401e8021018a 0x208c4e2882b0e66 0x71c33080430c6a))) (q (q (w 0x72611b81c8822b 0x138c27286c301f9 0xcec0408021022a 0x10c06781c7002a) (w 0x240207ec1c70cc2 0x22b447b8907178a 0xa9c06380fc854f 0x198402184e1007a)) (q (w 0x8408a84e709d2 0x84c13140fd838e 0x3ec2b385d50bf2 0x13942268213836e) (w 0x204c010811509ce 0x208451d80cf0566 0x20ac39981b70ebe 0x71c33080430c6a)))) (q (q (q (w 0x1cc67d40fd81fa 0x27a039c661135a 0xa9a172c0c7181e 0xb94039c1b700e6) (w 0x12c4256873b0dc6 0xf407e842d0946 0x20ac39984e1005a 0x10c31a8823138a)) (q (w 0x139c27284e90cc2 0x71c010811509c6 0x372c03982b281fb 0x128c25884ad0366) (w 0xf407e842f0862 0x2714415873309c2 0x18d441487991046 0x139427486610086))) (q (q (w 0x8408a84e309ce 0x8dc4dc4073838e 0x454355807281fb 0x24e42c9855680e7) (w 0x45630d833b067a 0x6cc0e7c015039d 0x8de27184e50756 0x24144b1811512d1)) (q (w 0x71c039803d0d4a 0x71c01e8021046e 0x20a43cc882b0e66 0x1a9402141158c6a) (w 0x22d208ac1c7022a 0x208c4e2842d0962 0x24a4142861b0c6a 0x1a94482888912c6)))))) (q (q (q (q (q (w 0x71c016803d022a 0xae439b411580e6 0x202c40b809f0b7a 0x1c640f7853b0dd2) (w 0x754389871b0e3a 0x14014801d1846 0x4cc40b402983d2 0xd343c087870a76)) (q (w 0x7a400280150052 0xa424a82068053 0xf4010802d0362 0x20ac39981c70086) (w 0x1e6441088231072 0xa621586351052 0xa40e3802d03f9 0x4ce03d86ec8053))) (q (q (w 0x6c600e80191845 0x13dc3eb87150266 0xa41d283a70d32 0x10c01e8021005a) (w 0x18d44158733038e 0xa1443b4029802a 0x28bc17e41fd84de 0x8e2103c8fd10ea)) (q (w 0x84014823789ea 0x6c2014c1c7022a 0x404f86e70e32 0x1b040684005800a) (w 0x2c0098efb0e4a 0xe00281330006 0x1643a8a2f1ddd 0x10b425c82370005)))) (q (q (q (w 0x208c39989c50052 0xf402186351056 0xe0e38021005a 0xa614288ef01d1) (w 0x8e2068c6990471 0x2f0c19942b389e2 0x6cc77342e58616 0xb944b684ed09e2)) (q (w 0x24a445f8995050a 0xf406889051112 0x1cc0e38021005a 0x1e644158733022a) (w 0x5400186351052 0x1c540d881ce8367 0x5427b87d70fba 0x6cc1d283a71e5e))) (q (q (w 0x1cc0e3803d0042 0x18d44158733022a 0xb4c19940038006 0x71c11b80208367) (w 0xa1417240038006 0x24a445f899512da 0x12dc25a8b77120a 0x9920e7c48f1bf2)) (q (w 0x3b8c38e80990362 0x20ac399803d0756 0x208c4e2842d091e 0x6c60e380210c6a) (w 0x12dc48282850ed1 0x22244b189290362 0x8401681cf0d32 0x45403981c7007a))))) (q (q (q (q (w 0x208c4e28003085a 0x71c01082b30c6a 0x45632782fa8007 0x71c01082370005) (w 0x222409f89288007 0xb401e86a5120a 0x4fe0408073038e 0x155a0d8c2691211)) (q (w 0x186c10586930bca 0x8427088d3066e 0xc0c0e3802d03fa 0x10b419d808111de) (w 0x18d441189c50972 0x73e0e3802d10e2 0x23bc440818710dd 0x4fc0e781b08417))) (q (q (w 0x22b20e7c1c7005a 0xf40e788f51e36 0x2c7412041cf838e 0x7f446d88d1032e) (w 0x81c464823790e2 0xf40e781fb067a 0x71c01084e1005a 0x1e644158733027e)) (q (w 0x271425c842d1052 0x73e34c86351046 0x7ee0c48197113d 0x232430d81fd1169) (w 0x1b4c483420791a6 0x81c43a88f511ee 0xf401681cf0d32 0xf8c10941cf838e)))) (q (q (q (w 0x5cc27b420781f6 0x4fc10383dd06ca 0x1a64111880d0fae 0x380c25c842d0042) (w 0xf40168733181e 0x208451d80cf038e 0x1d7c00181b7018e 0x208c4e281cf1056)) (q (w 0x5ce0e780cd0c6a 0x1c4c611802301d1 0x31c60780cf0d66 0xa1431a882b0e66) (w 0x24a40668995036e 0x5cc02189051112 0xf40408003027e 0xe03981c7005a))) (q (q (w 0x4fe47e820d12b9 0x2324142876914cd 0x18d441189c515ca 0x64407b41738006) (w 0x5cc440886d039f 0xb4319844b0852 0x23240e3802109c2 0x10bc2518ae50d4a)) (q (w 0xc31a8823138a 0x5cc0e3825e82e7 0x12c45e3833282e7 0x27140bf830b085e) (w 0x18d42748823117e 0x22244b680c5050a 0x840b98043120a 0x1cc0e3802d007a))))))) (q (q (q (q (q (q (w 0x10a103c8c90006 0x81c2738173018a 0xf4010802d0006 0x10e3538003838e) (w 0x71c0218c210559 0xe0398003062a 0x1ae2021c6d3118d 0x1e846fc80738196)) (q (w 0x2a545178158818b 0x2ed4062417390ea 0x8400186351046 0x8dc0d84207838e) (w 0x264044820709de 0x271421681731516 0x1a6446886351046 0x1384001853d0d4a))) (q (q (w 0x71c016803d0042 0x75410c8336840f 0x64181820b03fa 0x13cc0d88133003a) (w 0x27142168173040e 0x18d441588230e66 0x264352869911a2 0x84270803d005a)) (q (w 0x6c6001853d038e 0x10b410d823702e5 0x18d441189c51516 0x6c4352869911a2) (w 0x84270803d005a 0x35bc001853d038e 0x248476d889e8363 0xc82103c88111fa)))) (q (q (q (w 0x82c6f3801900da 0xf94279805902de 0x1b64387821b07b2 0x1b9c37280710e76) (w 0x1ec04f8e030dc6 0x236c5d1854d033e 0x10a421586990cd6 0x123c27086330896)) (q (w 0x20ac37084b50042 0x20a43cc88230fe6 0x12bc25c82070c6a 0xf400181b10946) (w 0x226200cc1c7005a 0x21c40fd81591db6 0x138410381730436 0x6421883410042))) (q (q (w 0x12e431a8823138a 0xf429e81b1095e 0x6600181c7005a 0x6204fc24110ed) (w 0xd2470d40198d4e 0x71c01e842f085a 0x646878823138a 0x31c00c41b18006)) (q (w 0x88e76d823c841b 0x5cc10d820b01ee 0x7a435c8f5909e6 0x1384319844b0852) (w 0x343c41587330042 0x14f425784a3040e 0x8340e3802d007a 0xc1a083490362))))) (q (q (q (q (w 0x5cc111821a846f 0x5bc0fc8f29109e 0xf641f284f3035e 0x3d6439c869900b2) (w 0x138435c86d70e1e 0x20ac37087330042 0x128c1038823176a 0xb401e853d095e)) (q (w 0xd240d8820d038e 0x150408a819f0682 0xc6878821046e 0x16600c80cf0032) (w 0x1640d887f31589 0x5be0018d0f1046 0x10c40b780131c35 0x27140e3803d00b2))) (q (q (w 0xc00c8d0f1046 0x1ce40d78ada8027 0x16ec08a80598412 0x20ac39988210a7e) (w 0x1620b7c6b91a1e 0x1ae4687882b0e66 0x17d4165867080b3 0x5bc15c854900b2)) (q (w 0x1fcc415873303d2 0x16668788231072 0x5be47e80291241 0x17fc4928b271255) (w 0x5cc12b80290bfa 0x2e320d8c87102de 0x24844ae88b90416 0x39c6d8885a83d3)))) (q (q (q (w 0x5cc073c24f050a 0x75410c8f2903d2 0x84c43881b10046 0x125433882af089a) (w 0x138401e87a109de 0x20ac399875f0a7a 0x151434c80811476 0x2ed472f880f1072)) (q (w 0x1ae439c81af0042 0x67c4108541022a 0x2b94044809900b2 0x208c4e28a8b085a) (w 0xb400984b91a1e 0x81e00c8003038e 0x24aa0b7c16f1101 0x21c4014892503ce))) (q (q (w 0xb04011816f02e6 0x192413182e1040a 0x1a6429e86710bee 0x6c2014c1af0972) (w 0x7a4438817301ce 0x44c0fc82191e52 0x30bc01482af021a 0x81c1ec83e509e6)) (q (w 0x1ae472f8739035e 0x14f401084e1007a 0x20ac37087330ebe 0x67c0408a3b176a) (w 0x1a644108541022a 0x22404c80590a8a 0x71c0168a8b15ca 0x4c25c89c5085a)))))) (q (q (q (q (q (w 0x6468788231072 0x1a9c00c80cf0006 0x56c79281528027 0x271403d842e8033) (w 0x54a014c6351046 0x13a42738df30546 0x54c482405989c2 0x24a473e890880f7)) (q (w 0x138400c88f710f2 0x2667928b728033 0x23d454a84811ea9 0x2324105809910ea) (w 0x1e8435c81b9026a 0x6427a84ed09e2 0xd241a3802900b2 0x71c016803d0042))) (q (q (w 0x28ec00980030a7a 0x271421780811042 0x271421686351046 0x1ae200cc6351046) (w 0x397c0638029819e 0x266153890480b3 0x28ec073c1b71d05 0x22fc172896c821b)) (q (w 0x21c41058285179e 0x138408688c90132 0x1e82089cd0f1042 0xd1c08984f309de) (w 0xd2402c80c70052 0x208c4e2842d068e 0x4c00c80031a1e 0x71c0168021007a)))) (q (q (q (w 0x13c401487a080b3 0xd1c063805909da 0x208c4e2842d0692 0x71c01080191a1e) (w 0x28140a940198006 0x13a427384b11be6 0x2482014c4a309c2 0x1e344384059822e)) (q (w 0x4c270807b1192 0x71c0168021007a 0x44e3c6888880f7 0x2a5208bc1fd179e) (w 0x45c47e887502da 0x2d2208bc53d1192 0x22b209ac1fd179e 0x4d443a88f500fa))) (q (q (w 0x4d6040825480fb 0x18d441189c50862 0x24a4484861704e6 0x45c03e88f710f2) (w 0xb4014807b09ea 0x71c01084e1007a 0x6425180130006 0x2642f189ac8053)) (q (w 0x13a427384b1021a 0x4c270802d007a 0x71c01080190946 0xc0148d0f1042) (w 0x1f6132843080f7 0x12dc5e780cd00a5 0x8424785e3050a 0x21c400180291a1e))))) (q (q (q (q (w 0x64251807b005a 0x12029c1c70026 0xfe447c8a951666 0x14c64e85330902) (w 0x13840168871032e 0x20a43cc853d0042 0x1ec02c80031a1e 0xf400980190946)) (q (w 0x3abc7734005838e 0x14e461781b917ee 0x28ec41187f3138a 0x14e0018d0f1042) (w 0x23dc49482a91255 0x128c009803d000a 0x992002c1c70032 0x4c0894059819e))) (q (q (w 0x21c204cc1c7005a 0x264086cbcf050a 0x4ea04cc1c7005a 0x23e454a8b15018e) (w 0x23f443a8c9d0902 0x1384016803d0132 0x123c25180130a7a 0x1e6441189c50032)) (q (w 0xc0148d0f1052 0x8400284f100f6 0x128c6614099838e 0x22c40c080030032) (w 0x21e4010800509ea 0x26449081c7005a 0x164771411380f6 0x1ec00c848f0026)))) (q (q (q (w 0x71c010800509e2 0x208c4e281130862 0x1600180291a1e 0x20400284b71889) (w 0x23dc49481130862 0x343c41189c50132 0xc0e3803d0032 0x6635580058026)) (q (w 0x222a014c01311b1 0x39ec48c40598542 0x16473d88c680f7 0x71204cc617027e) (w 0x348404486b90372 0x644108a3b09c2 0x13cc3d08349085e 0x208c4e2842d068e))) (q (q (w 0x8427780030c6a 0x10bc0408e7b038e 0x185c31a8823138a 0x185c04c887100f6) (w 0x20400c802d007a 0x18d441189c5085e 0x31203dc029038e 0x14d40c588930112)) (q (w 0x13cc27784810832 0x23f443a8f0d11f2 0x1384016803d00f6 0x10bc00c80130042) (w 0x10b41a383491516 0x71c31a8823138a 0x1ee00286a10006 0x60404f83410715)))))))) (q (q (q (q (q (q (q (w 0x37e445783dd07b2 0x12044c8409989c2 0x14e42a38a97013f 0x4c44198627122a) (w 0x12dc33a85b70132 0x138448c8d210cb2 0x123c25183150a7a 0x2de446d40998c2e)) (q (w 0xc01488d10132 0x20a43cc88230fe6 0x1ec43880050c6a 0x71c01680210032) (w 0x14e42eb89008133 0x3163f989c517ee 0x2a5403882651629 0x314771809f11f2))) (q (q (w 0x3c3431584f314c2 0x23f448288f5120e 0xb401e88710132 0x4c001853d09c2) (w 0x20a43cc8823138a 0x123c25180190c6a 0x1a840e3802100f6 0xb44384013800a)) (q (w 0x1afc762407b838e 0x31600c88d08133 0x24ea087c481021d 0x24d2089c8c1042a) (w 0x45e0c08ed702b2 0x39c08b8ed71179 0x84270811309c2 0xa400988211476)))) (q (q (q (w 0x31403d80031516 0x71c31a8823138a 0x4a03dc013019a 0x54453040c5819a) (w 0x19d40c085330bc2 0x20ca073c6590c2e 0x45e07388bd0c4e 0x45c45380a10da1)) (q (w 0xb400c88d110e2 0x128c2478053018a 0x4c12d802900f6 0x842708005062a) (w 0xe2c089413b838e 0x37e41ee83d91df2 0xc5408b813b096e 0x21c412d88290f32))) (q (q (w 0x31429e801911a2 0x1ec251848f00a6 0x1431a80130052 0xb401084e10006) (w 0x3b5c4804003838e 0x123c0298003120e 0x138401e802900f6 0x1a8400981c70042)) (q (w 0x1a944444003800a 0x10b41a38c7c800b 0x18d441189c5188e 0x1427184e50027) (w 0x66352896c800b 0x6ca010c0c110e1 0x3b941418303171e 0x10bc047823b00fe))))) (q (q (q (q (w 0x21c431a8823138a 0x160108005059e 0xa6169819113c9 0x21c2016c1991b5d) (w 0x16002803d8176 0x35bc04a8e2711e9 0x1401082cf10e2 0x1ee04a8d6e80a7)) (q (w 0x222a03fc8f710f2 0x14c03dc90700f6 0x230a002c00500fe 0x27fc45440538006) (w 0xa3c65c40c58456 0xc35288f1117e 0x27145454113800a 0x18d44598823022f))) (q (q (w 0x8ac4ff88b901e6 0x230c04080d50416 0x4ee00281130006 0x2714545815911c5) (w 0xa3c31a88e91046 0x35410584e10006 0x54665c88ac827f 0x44c09f813b1add)) (q (w 0xf641c54113800a 0x28dc545413b87ba 0x44e08988c8827f 0x24ea0a9c0cf1aa5) (w 0xa3c04080f3027e 0x56e6b7800311e6 0x24ac0bf86a512ba 0x14089896d1182)))) (q (q (q (w 0x5b606688c68227 0x28dc5a2416f8da6 0x3cc09f88ca82e7 0x140b78112827f) (w 0x25740cb815a833f 0x44c2748005033e 0x11c2d98afe800b 0x120402380ee8227)) (q (w 0x2bfc21e852c81df 0x23220adc5b30832 0x23c5e34005800a 0x2043528889197e) (w 0x147c444419f859e 0x227a0cfc19f0d4a 0x204440808f1a0e 0x23c40c88a08363))) (q (q (w 0x204141802910e2 0x229a0d8c2cf0362 0x222c0478cbf05a6 0x140d841b38102) (w 0x21c20cfcd6f033e 0x35bc0cf81b19822 0x6e640c88d2833f 0x716517809b03f5)) (q (w 0x8ac46985a703bd 0x140cf8053051e 0x12546028df8800b 0x14464419f8bea) (w 0xe941d384f6800b 0x22bc7a9883c83cf 0x21c20f4c8950606 0x27145f940138026)))))) (q (q (q (q (q (w 0x18d406788231aa6 0x1394271801283f3 0x7ee30b88b48027 0x2a32102c08f118a) (w 0x81e21488fd1722 0x21c410382830409 0xb3c27086330896 0x22045c8886c840b)) (q (w 0x10a410280950136 0x35bc27086330896 0x6e2009c0050026 0x23c04a81090506) (w 0x1964167808110e2 0x4e00280131ade 0x4c03d81b31add 0x1c140fd4013859e))) (q (q (w 0x1ae46a9808911ba 0xd1c1b68e5f0756 0x10b4476899f0692 0x271451d86270b96) (w 0x208c4108b5f0d26 0xc45586350616 0x138c27284e909c2 0x26c0fc81e88113)) (q (w 0x2241478bcf118a 0x1432c82610026 0x138c27284e909c2 0x4fc46840899ade) (w 0xa3c0408bcf038a 0x4fe1478bce8213 0x22402981091add 0x276a044c0050026)))) (q (q (q (w 0xc2c6bb410982fe 0x6ce44788a905ae 0x6cc0dcca3714fd 0x13a4029813f118a) (w 0x268a0f4c0050026 0x223c30982d709a6 0x231404d88d111a6 0x7a4029813f1ade)) (q (w 0x236c00980050112 0x4e29c8548800b 0x19ec2fe85e114c1 0x22629986590cf2) (w 0x94a002c0051191 0x25443b413f8bfa 0x25445641e991ea 0x2ee40df41f990de))) (q (q (w 0x9cc13882ce837f 0x816355800483f7 0x24e2103c0cd1bf1 0x3a407980231c0e) (w 0x23c427988bf0302 0x16542ab42098006 0x84e35388d8841b 0x12046cd4223800a)) (q (w 0x220404a88fc846f 0x94e18682668483 0x348212fc4811d71 0x2714217808f0182) (w 0x99635586351046 0x23c1328d41114d 0x208c4e2842f0102 0x185c00288710c6a))))) (q (q (q (q (w 0x169c15542658446 0x271409a842e84d3 0x9940fd86351046 0x81a132c2230c2e) (w 0x3ca103c4f309de 0x9c644688990302 0x88c30b82890269 0x44a09ac26500a6)) (q (w 0x4d46b741138902 0x56e240815a826b 0xa24132c61704a9 0x21b404d88748543) (w 0x17c0fc42a3951a 0x112c2148347040e 0xa8c26984e10c66 0x254441405f8482))) (q (q (w 0x10b402f8c5b11fe 0x90415184d303d2 0x2714217807b0d56 0x1409a86351046) (w 0x120479c405f8446 0x62c269807b8a62 0x23d4488809b112a 0x2714217842d09c2)) (q (w 0x17c09a86351046 0x43a103c2050446 0x23f454a810f8316 0x23a408788e2854f) (w 0x8dc76b8956821f 0xf741f1899f0553 0x14e415442ab89c2 0xaac6fc84950f46)))) (q (q (q (w 0x702154c0cd09c2 0x7241ee83e3133e 0x12543e48df903d6 0x7263928a3b102e) (w 0xaa44988dff0111 0x7242a08243055e 0x13840018a8b021e 0x28ec36582230cc2)) (q (w 0x79c08380811042 0x33c35f81530fba 0x10bc045842d002a 0x3340bb8823138a) (w 0x20ac3af82070462 0x234c02f82050c6a 0x271421684e1054e 0x17c09a86351046))) (q (q (w 0x8f200ac2050446 0x334450889f1516 0x138400a88c50136 0x18d441189c5085e) (w 0x81c102805f026a 0x17e09a88c4802b 0x2260bb8175113d 0xc4748f431121)) (q (w 0x5402f809b04d2 0x10b419d8223040a 0x18d441189c5085e 0x254438401591b6) (w 0x208c4e2842f00bf 0x5de46281758c6a 0x22620e4c5b31919 0x62c50a889101de))))))) (q (q (q (q (q (q (w 0x96c044815511a2 0x3d20f5c09b0102 0x1984332811f1516 0x267c1b6806081eb) (w 0x24d46ff8227068e 0x13bc0aa85d702b2 0x26c0f588d101ea 0x271451d842f085a)) (q (w 0x231431a88231042 0xc5d68a610b96 0x5dc06a862b04b6 0x88c09a80150d56) (w 0x22a2002c4e1000a 0x43c44840159d92 0x1600288da81eb 0x43e4d78a27112d))) (q (q (w 0x1208fca111121 0x5ec07b41358a3a 0x556066889481ef 0x231a0bbc0c11111) (w 0x2ec43b41eb8042 0x24e414480f2840b 0x227a103c8f112b6 0x3d4513828904e2)) (q (w 0x386c0058393040e 0x27143cc84310102 0xef431a88231052 0xc6fc84b50772) (w 0x1424784a309c2 0x7ac09a8089118e 0x31606288c881eb 0xc3828e1d1191)))) (q (q (q (w 0x38144744207911e 0x81e35382068447 0x230c1448a270411 0x112c21480a10446) (w 0xe2a111c0030c66 0x227c29889eb0686 0x33c06386b30446 0x2084414897b0f32)) (q (w 0x81c02e87cb0c6a 0x22407a83dd07b2 0x4d400284a309c2 0x22ea07ac8c703d6) (w 0x189c45e899f0fb2 0x18d441088331476 0x81e0cb8181117e 0x230c14482650411))) (q (q (w 0x179c0f142098006 0x19d4299853101c6 0x82446c86590c2e 0x25ec3cc88c30512) (w 0x81c31a88211052 0x37e41ee83e311a2 0xc07a84b9096e 0x1424784a309c2)) (q (w 0x234207ac1eb026a 0x65c4644135826a 0x3d60b680f4840f 0x3d607a81fb1489) (w 0x2d9a0b6c94111a9 0x3d44624209938a 0x10c400b825c81eb 0x33c1188153048e))))) (q (q (q (q (w 0x208c4e2882b0d96 0x9141588d5c8447 0xd2429c86b9046a 0x2702113c9c50862) (w 0x35447888bf1c6e 0x1f746a98430847b 0x123c6fc84f7077a 0x1f5411187ce84bb)) (q (w 0x2714067825d00ba 0x3c7c48442239046 0x6444584271915e 0x10a46f382a782f6) (w 0x128c27086330896 0x2702154c005026a 0xaa4446889704ee 0x18cc225842904e2))) (q (q (w 0x1416784a309c2 0x1c4c0d54271826a 0x9c635382708553 0x8cc03781f10599) (w 0x92c3b5871102e2 0x443ea80dd048e 0xf9402e800f002e 0x271412e843107b2)) (q (w 0x437c86cb0dc2 0x18d4506882b1046 0x146c07a8005012a 0x1644444011826a) (w 0x1af40e1821680b3 0xc6c18b82bb0e3e 0xf8c3e582330ac6 0x1f4c12583dd07ca)))) (q (q (q (w 0x3b8c25d80dd048e 0xef400780170002 0x28ec2188011141a 0x208437c86cb138a) (w 0x25431a882b1046 0x123c001827100b2 0x4d428d80f5000a 0x61c4574001807a)) (q (w 0x196477882610023 0x1be6f3851b132a 0x175c48a8ec912d1 0xb846f386930336) (w 0x15c10f80670646 0x3fc08d81f70fde 0x158c35c86d70dfa 0x19f412585f9002e))) (q (q (w 0xc5415e8cb102be 0xf8c05f80b500de 0x28ec2188df907ba 0x1df43658707138a) (w 0x18d441588231042 0x18cc225842900b2 0x146c24784a309c2 0x3d404d8107026a)) (q (w 0x1400084b70972 0x2224034887880b3 0xdb44cf40ff90ee 0x32a44418885044e) (w 0x208462d86cb1476 0x172c31a882b1046 0x1e84315865914c2 0x2ec43b888901fe)))))) (q (q (q (q (q (w 0x12e425b805909e6 0x128c27080010136 0x607a8005091e 0x1660cb818b112d) (w 0x3fe4e98d3b1235 0x231c4618e271191 0x1a4464411b8006 0x5c60c5888e80d3)) (q (w 0x97208dc6a70235 0x4ec1c9838b0036 0x20a43cc8823138a 0x4ee240852e8037) (w 0x10c412283430349 0x13cc1d580cb00c2 0x32e00a823c80c3 0x232c1c5836502d9))) (q (q (w 0x204461827d01e6 0x3b8c1dc83bd0862 0x231c08d80cb09e6 0x271428d848f0006) (w 0x18d441487991046 0x1409a800102e2 0x410381348197 0x18404f88e28237)) (q (w 0x35427080031156 0x271441586cb057a 0x6b204fc6351046 0x37e41ee83e30ac6) (w 0x60428d84e1117e 0x11c0ad80ee82db 0x87c42c885d04fa 0x1444cc82ef0646)))) (q (q (q (w 0x13cc0308a6b0a7a 0x8cc00b809f02da 0x28ec658824b0bf2 0x20843be86cb138a) (w 0x207c31a882b1046 0x6040ca811b057a 0x123c25184e1029a 0x26c00080d5026a)) (q (w 0x32c25b84b901ea 0x1a446c4061800a 0x32c25c84e1118e 0x3b2404f4069800a) (w 0x27e00188f111be 0x22f203dc07b122d 0xf741f185631b8e 0x1cc3d0411b9bf2))) (q (q (w 0x9f44e0811b09e6 0x8d400b809f00f6 0x28ec658824b0bf2 0x18d441588210d96) (w 0x18403482bd103e 0x32c04d84b9096e 0x123c25184e10002 0x4d428d80f5000a)) (q (w 0x21b40e788788003 0x128c319844b0852 0x120429840618a36 0x8a45aa406989c2) (w 0x282418589ff0d26 0x1ce48d88b3051e 0x27b435982c70551 0x10ac1a083431aae))))) (q (q (q (q (w 0x18d441586cb0036 0x12d42478df907b2 0xc063806900e6 0x164067851b0946) (w 0x3d400080c100c2 0x14c09a84e1000a 0x19b40a982448037 0x8c424784f30756)) (q (w 0x12d431a882b0d96 0x184353801a80c3 0x6e07a8001000a 0x1400d80cd0445) (w 0x431a81350a36 0x15040d5401b81ea 0x1acc3e38713102e 0xad416280c70d86))) (q (q (w 0x27b41228431002e 0x271400d809b0972 0x20ac41188210d96 0x431a80cf0462) (w 0x14247800301ea 0x161e9805a8003 0x2422000c00111b5 0x1fa00dc1fb0506)) (q (w 0xb3c00d88f504ee 0x231c5ab89ce80c3 0x184034c871118a 0x9dc47b40618d56) (w 0x236200dc01b11ea 0x12c425784a3021e 0x1863558061118a 0x1ee4e78303140d)))) (q (q (q (w 0x21c403fc0bb118e 0x26fc5cd8894813f 0x4ac13b8329065a 0x348c007853d1bea) (w 0x2fc05d814d01ba 0x113c1af89cb016a 0xb5c11583348197 0xc0c13b8895122e)) (q (w 0xd246fa892481eb 0x43e48d85ad0b42 0x11406e816910b5 0x246c087839f0046) (w 0x3e41af80cb01ea 0x25ec218844f0676 0x2fc05a86f9138a 0x20ac41188210176))) (q (q (w 0x27c4e58635012a 0x129425784b1095a 0xb3c000800302ea 0x10a4319844b0916) (w 0x4ca030c0610a36 0x1aac030409f813a 0x10c46440618042 0x2adc1f885168197)) (q (w 0x32e45a840f596be 0x542087c6a5051e 0x43c5e781b30372 0x43e147825b019a) (w 0x1b0c2a08491102d 0x18408780ca8237 0x374408d406180a6 0x43e2188247048a))))))))) (q (q (q (q (q (q (q (q (w 0x18635580611191 0x84167801b00d1 0x1c1406680c48037 0x6c06580530006) (w 0x1a652288c68037 0x225405d82a5115d 0x3c32062c44b10ee 0x126208dc0bb0d4e)) (q (w 0x7ec463412b8c9a 0x4cc08d88748267 0x8400d806100d2 0xc50980688237) (w 0xd9410689688267 0xcec5a989390c36 0x230c14480ef04ca 0x10bc216844f0102))) (q (q (w 0x208c41089c512f6 0x1a9c00188d10c6a 0x4030801b0236 0x16cc2f840ef918a) (w 0x1f0c22741358832 0x4ce099811a82a3 0x39c255836b0f41 0x19645248507111e)) (q (w 0x12ac07c40e78946 0x1ae4073888d1166 0x128c62e81130eae 0xef419d86591492) (w 0x236415080810862 0x27144bd844f1186 0x208406680c7019e 0x234409986351046)))) (q (q (q (w 0x6c08d86a70006 0x6e077800100c2 0x12ac1b080f900f9 0x6e00d88c480fb) (w 0x1e12073c06111a1 0x19a425488170a82 0x10bc218844f002e 0x3be4f68245168a)) (q (w 0x1ea089c1a70485 0xc0c77b407b8176 0x3bf208dc909115e 0x9dc44b88b1054e) (w 0x46e22584290236 0x46c48d82771215 0x2ec05a80f900fe 0x18cc5a284a910e2))) (q (q (w 0x2714218842f0946 0xb3c02f86351046 0x22ba03fc01b01ce 0x1bc28388b11c4e) (w 0x1fc22588710176 0x208c4e2842f0946 0x17c31984290c6a 0x2c6400d80e7059e)) (q (w 0x6a037c0210002 0x18cc062407f80be 0x37d40f68914818b 0x242c06e80170046) (w 0x12ac03e815f0496 0x112c21480c5057a 0x20ac36586f90c66 0x25ec227801f06be))))) (q (q (q (q (w 0x10bc1de84a31042 0x208c4e284310676 0x3b42062c0b50c6a 0x31405d86a7002a) (w 0x39c037807f10e2 0x5601080010036 0x2352037ce271235 0x3d6454588d31022)) (q (w 0xd941b083670d72 0x3cc0378b1906be 0xc4e488c71186 0x27404580810002) (w 0x5400d809b00b2 0x141c039406f81ce 0x19343d140739166 0x10b454580f91cb6))) (q (q (w 0x8dc03983611eb2 0x3344bd844f1186 0x33c41188210d72 0xc03782310c6a) (w 0x27404580810002 0x5400d809b00b2 0x2362037ca3701ce 0x33446188c90366)) (q (w 0xc04d806f0196 0x2322037c0150036 0x230c02c89c914a2 0x246a039c003118e) (w 0x5cc039407f84be 0x1ce00a80e70036 0x1b2c4e2897b01dd 0x18d441588231042)))) (q (q (q (w 0x18400080730462 0x2e62039c06f0036 0x10c400b81f5021e 0x27144f68245085e) (w 0x208c41080c70d96 0x8c431a80cf1056 0xc03780730196 0x101a037c0150036)) (q (w 0x9f403440738772 0x1a600188c3118e 0x22a446a85071951 0x236432c88cb06ca) (w 0xc35388c3046e 0x1a406680890102 0x18d4410897b089e 0x26c000806f01ce))) (q (q (w 0x18600a80610036 0x2e6200ac0690029 0x91408780170576 0x5411880c713da) (w 0x1a9c030842f0862 0x27144bd844f003e 0x20ac41188210d96 0xc00d806f0c6a)) (q (w 0x12c445340018002 0x600088da802b 0x1a64000401b8d3e 0x460088910803f) (w 0x2f4a030cd0d1111 0x3341054069803e 0x7c03480c100c2 0x2314464801b00a6)))))) (q (q (q (q (q (w 0x1c1400f8bd08037 0x231446480030036 0x14e34f88d08037 0xe3a030c20f0381) (w 0x2e1a184310016 0x1b0a034c3431cc1 0x2a037c0850126 0x20a43cc8823138a)) (q (w 0x2163ce8d9c8017 0x6e00086a10035 0x9f4049cdc711a9 0x15a400e809e818b) (w 0x1e4c4e28a3b0862 0xd941fc838b0f2a 0x23440c080c50a66 0x6c06a86851152))) (q (q (w 0x427a84e709c2 0x3dc0fc401d8946 0x10a404a82a30482 0x112c40e809f8476) (w 0x139c270801b0c66 0x128c062c00109ea 0x32c00e88c68197 0x32e1b28092803b)) (q (w 0x232a00ec01d0d89 0x26c044827d01e6 0x387c07f40e78102 0x6c073881c81df) (w 0x400e84f509ce 0x26c04480e881cf 0x11c40e80f78102 0x139c00d80e71262)))) (q (q (q (w 0x9f400e800109ea 0x31636284a3018a 0x242c48884e10429 0x39c0f4881c81cf) (w 0x8ec00e80c5115e 0x427a84e70036 0x3162068532803b 0x76001801d1185)) (q (w 0x39e46c826911a5 0x741a0801f0676 0xcec1a080e681ff 0x3fc35080ee81cf) (w 0x9f400084e70302 0x234400084f51152 0x3be463800109ce 0x3c00b8eff157d))) (q (q (w 0xeac215801b18f6 0x427884ed077a 0x18d441586cb0df2 0x139c1de8ee310e2) (w 0x7400084f109da 0x6c0ba801f01de 0x7600188c301de 0x3be1b28b07089d)) (q (w 0x3a401180931196 0x20404d805901e6 0x1a8413e801d0036 0x9f406540598002) (w 0x9f469e88ca8127 0x32c0cb807e8197 0x1644d9835f0126 0x14c00e80010d42))))) (q (q (q (q (w 0x207200ec8c70002 0x7600e801b00be 0x39c46580471481 0x7600e801f04fa) (w 0x7e05d8e1f1151 0x232400f801d10e1 0x1e8200ec0010d42 0x32dc48b401f8e46)) (q (w 0x7446340599212 0x21200ec0031186 0xd0c1a080690d86 0x2241478d9280ff) (w 0x1409740859242 0x37fc75a82d702fa 0x22cc48d8939051e 0x22404282371132))) (q (q (w 0x16040842910e2 0x1e3c2698b0b05e1 0x21616b817f0902 0x1a40058c0b0715) (w 0x31b2005c8290f32 0x91c1de80170a82 0x27a447440938862 0x27c00288e3023e)) (q (w 0x128c00580930136 0x33c00186330896 0x1a8406689c50d96 0x13b4270869f0d32) (w 0x208c34087a309e2 0x422680c1018e 0x7431a882b0462 0x214474400b8036)))) (q (q (q (w 0x86c16788ab11e2 0x26c00288e31122 0x10b421780690102 0x13c406380c10016) (w 0x18cc22584e109da 0x208c4e280cf0006 0x7400d8635019a 0x434f86990d42)) (q (w 0x29c4030868a8017 0x1ce4157811280c3 0xb8417b82f50666 0x19443d180610f3a) (w 0x8c1c983b91dc6 0x1c84700828f01ee 0x54c21586b90d6e 0x1b2c1188003013a))) (q (q (w 0x1a6441487991082 0x1f404483651cb2 0x25ec2278823138a 0x2c06380cf1042) (w 0x20ac3af80cd0d3e 0x7400d80010c6a 0x1fc21888711186 0x8c40018e5906ca)) (q (w 0x441189c5019e 0x20844bd844f0182 0x6c00580c70c6a 0x26c0024061803a) (w 0x7841478e3e800b 0x232c11585b30672 0x44408c820b00da 0x356c25d803f0216))))))) (q (q (q (q (q (q (w 0x1b3c53881bb0422 0x1a0c39c87910faa 0x1b0c35c86b30ca2 0xabc0fa87a301fa) (w 0x24c19d83bd002e 0x142188247048a 0xd7c4e282310896 0x238c0bf89e8807f)) (q (w 0xb3c45588e111d2 0x18cc2518061007e 0x1b2c41180cf0006 0x20ac3af80cd0dc2) (w 0x434f86990d42 0x20844bd844f0182 0x6c00580c70c6a 0x594471403f803a))) (q (q (w 0x224416788f111d2 0x10bc04d8f2b000a 0x304227803f085a 0x1a8434c869f0016) (w 0x20844e2897b019a 0x8c431a80cf1046 0x112c000801b003a 0x1ed2000c0030c66)) (q (w 0xe5a284b90592 0x167c002cd870ae5 0x6e3ca838e8017 0x278200ec47f1385) (w 0x824545403f8c1a 0xd1c02a843280c3 0x1ecc58a4055896e 0x167c554406d91fe)))) (q (q (q (w 0x216011838e80fb 0x3b8a049c41f0a6d 0x1414062409f868e 0x39e2ec85708197) (w 0x3ce2e085a70aa5 0x391a07fc4831a31 0x187c6b0410b8b62 0x120c443410f92da)) (q (w 0x44e618854a8223 0x37ac1c585cb151d 0x122468c411986ca 0x155c6bf85528237) (w 0x4ce30f8a2c823f 0x248431f82d51b85 0x180c31f41538c22 0x10b20b6c61113f6))) (q (q (w 0xc2c6df4171961e 0x5d630589e082e7 0x32920becd2d0859 0x134c67941a5831e) (w 0x1ffc4248ae2835b 0x173422787c10f86 0x1820d9c36b09e2 0x3fc48840618a72)) (q (w 0x446b41b99bc6 0x70e4638d630383 0x5c20e7c5ab023d 0xd0429c81190b6e) (w 0x1edc3cb87b11476 0xd442aa41199516 0x28451441718b86 0x7b61418bce83d3))))) (q (q (q (q (w 0x7c634e80ff12b5 0x191430f848312b9 0x7c42d8828b145a 0x2140f141f18516) (w 0x7c434e817683ef 0x187c060888a82ef 0x5dc2d881f9945a 0x120c468417783e2)) (q (w 0x7041458d1903e3 0x128c6048c8e83f7 0x6cc29c81191792 0x31c067888510da) (w 0x81e17683410182 0x1f410380c110f5 0x122452485b10c22 0x180c68c84290896))) (q (q (w 0x220a103c28b1bb2 0x81e10382098182 0x81c1c280c112b1 0x3cc1458d190002) (w 0x7040bb81fb0c22 0x7ec0fc41778386 0x5dc0e181c10b62 0x73e30881ce82ef)) (q (w 0x255408c84b9113d 0x256c49081cf12ee 0x2684241848512ae 0x1914308807d0852) (w 0x21b20fdc28b0b62 0x222443c84b90052 0x82446a81190182 0x10a400e81cf1196)))) (q (q (q (w 0xa2c2d8861100fa 0x291a014c1fb11a2 0x70a0fdc95d0912 0xa60bb81c10052) (w 0x5b44f2852b02a5 0x16c468c88c905aa 0x7040bb80290516 0x54e34d88d88053)) (q (w 0x1aa4087416d8052 0x25942588118821f 0x187c728882f1276 0x35430885b1145a) (w 0x10a41458d2f039e 0x5de1458611021e 0xa2c22584290235 0x82630f88da840f))) (q (q (w 0x5dc10385b5145a 0xa428d81c102da 0x2794070813e82db 0x34646ec88c905aa) (w 0x2f3446440e18516 0x5de351828b0c22 0x25940f480150231 0x37640998e511276)) (q (w 0xa2c69781cf0b62 0xa40b681770852 0xa2c08d40158382 0x73c2da81f8839f) (w 0x146c0b68177002a 0x10a40e181c10052 0xa646280158896 0x5b62f983970d99)))))) (q (q (q (q (q (w 0x1e8c218823f0a95 0x7da0bbc9c50fe6 0x14e41b281770f2a 0x28820e1c3410052) (w 0xd9c53141cf8352 0x7de2fe855683d3 0x25ba0fcc69d12b9 0xe2a103c3411362)) (q (w 0x372c216420b92fa 0x8462a08430841b 0x28c210ac6670a8d 0x18940054217808e) (w 0x86e34e88c88017 0xa5407f422391b6 0xc342ff8af881ff 0x21c2113c61f1bc6))) (q (q (w 0x231a11bc1c101fe 0x89e0e080c1044e 0x8da11ec47f1929 0x852113c223044e) (w 0x14e45b381c30fe6 0x21ec44283410232 0x183400e8c3d1106 0x3fc2d88de304fe)) (q (w 0x33443b41c38382 0x70407f886f0386 0x9aa0e1c2270446 0x2ec459423784fe) (w 0x88c30f8236847f 0x30455d42378382 0x89c0e182370483 0x89e34e88da8387)))) (q (q (q (w 0x4b20e1c1c311b1 0x12bc08c41018202 0x4b634e895d12d6 0x5da11bc6a912ad) (w 0x14e45b387f3042a 0x2c09682370232 0xa422583850682 0x4b60e08de30b62)) (q (w 0x409686a912b1 0x70413f85b10c8a 0x4b43548954825b 0x7a096c1c11c8a) (w 0x139427181bf0b72 0xd943de8a3b0fea 0x24943d887b70a72 0x12bc48d800b1516))) (q (q (w 0x21e449089231a5e 0x70c0e3844b025a 0x704722827f04b6 0x7e35481f88017) (w 0x7c12980bb1171 0x704354862504fe 0x96c03d892a803f 0x7c490827f0d36)) (q (w 0x2e0e181c10016 0x79c0bb8a3b033d 0xe3c07787950f26 0x354c07b87dd0046) (w 0x14e434e80cf1a2a 0xd041b28231019a 0x24c44888957052a 0x1aa401482bf1102))))) (q (q (q (q (w 0xa54697401f8382 0x1ec354888080f7 0x7e200fc1c1003e 0x70400f86a9187a) (w 0x18fc30f81f8803f 0x22042d5860d052a 0x16ac69b412d92aa 0x6fe3068bdc833f)) (q (w 0x7c0e086a90259 0x4b60608910803f 0x2c0e1801f0d52 0x397c0d486b8803f) (w 0x1ef42dc8113018e 0x1fd406783410a72 0x79e2578a8b0f6e 0x85634d8c3d1255))) (q (q (w 0x242401481e7124a 0x246c0e189210016 0x40e386471a5e 0x79e00f81c110f2) (w 0x183431f861f186d 0x191c0f389271246 0x24840e081c70002 0x242406081c3003e)) (q (w 0x25ba005c00b003e 0x18428e85210416 0xd94351810f12da 0xa5449481c312b6) (w 0x222403d89390682 0x25b200fc00b0382 0x25a43518061987a 0x24a40e1895b003e)))) (q (q (q (w 0x25b200fc1c10016 0x18fc30f810f8d46 0x7c4b185ab0c1a 0x256c0e08889052a) (w 0x7e00589290386 0x2ec45f8253021d 0x24a400f81c312b6 0x704005862504fe)) (q (w 0x43c0608916821f 0x3462005c00b003e 0x8c537401f92b2 0x65c66880f10102) (w 0x30f448c410f8906 0x16dc71941c3922a 0x82e61e88da83cf 0x16c411bc22b03bd))) (q (q (w 0x2c12ec29104a7 0x16c40ef400b8382 0x255407f888284bf 0x2554670888284d3) (w 0x244400e890a84e3 0x2604006838e8543 0xaec158875f0f2e 0x10c468a87bb0f6e)) (q (w 0x10c2006c2311442 0x271412385d1002e 0x129407c42a5942e 0x10c404f842e854f) (w 0x27e50b89c51962 0x28620e7c349039d 0xaa6218842f0692 0x286c51285f90491)))))))) (q (q (q (q (q (w 0x184c07942498862 0xab66d08cb08557 0xb9c39f821f0645 0x285c3bd80510cfa) (w 0xaf404a86f30dee 0xac63d405182be 0xeac3a4805101ba 0x57c15e809500aa)) (q (w 0x21da015c4ed09e2 0x255a028c91101fe 0xa5403e86450906 0x3b210fc87100ab) (w 0x20414a808903e2 0x255a0f8c8710136 0x7c2159c91518ae 0x7047258051019a))) (q (q (w 0x7c601480950016 0xae62d88d8f1229 0xea0f8c6a303e1 0xeac1c7838b07fe) (w 0x1acc36187950d9e 0x1a400681cf013e 0x31c226800d8462 0x71c27884ed019e)) (q (w 0x7c400586610052 0x1562d880548077 0x1e8c345855f14f1 0x1f0c328875f1092) (w 0x113c00687c50f7e 0x31c02a83650366 0xbb400f803b019e 0x35414a81b90462)))) (q (q (q (w 0x198401481c70002 0x7c400581c10c16 0xcec7848a96801b 0x231a01dc9c50862) (w 0x27e30585b11b1e 0x1e720d9c00b0382 0xd0c1a081b98d86 0x21c20e7cd1519aa)) (q (w 0x30404f400d801a 0x704005800d013f 0x128c156886c801b 0x8f4296886f02f6) (w 0x7c620c84e109ea 0x7640798da906b9 0xab620c882d0732 0x18844888d911215))) (q (q (w 0xaee2d882b91b1e 0x216401580f31225 0x8f40d68185112a 0x11fc05d88af09c2) (w 0x7642f8402b8c16 0x10c419d83a31a8e 0xac22787bf138a 0x106423f82ad06be)) (q (w 0x2444150890b0b62 0x112c21482bb0ab6 0x32015ce4b0c16 0x1ec43b400d8d46) (w 0x9fc4fb41ad9216 0x14672580508577 0x1fcc0bb864902f9 0x3fc4454177938a))))) (q (q (q (w 0x13842e58a6082fb 0x1efc3fe844f1bd6 0x182c29c834102ee 0x5d2160c3650c3e) (w 0x3a2165c2950b62 0xd040bb8795010a 0x236a042c3650a72 0xb2c438400d801a)) (q (w 0x3040e0800b001a 0x122415d400b8366 0xd040bb400d90ee 0x16444a41778a72) (w 0x1efc0bb88d31c8a 0x19841b2896f13ce 0x1f415c84e70c16 0xe14006810b0c16))) (q (w 0x71c323844b0852 0x14428d860b0c66 0x378c0d6400d8052 0x2282006c60b001a) (w 0x3cc028c923196e 0x279c53687bf02ee 0x18cc0e386470c16 0x2cc3650052))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,4612235516961259692061),(2,1108013067185864904),(3,220453289377796),(5,761165517469425729),(6,5132066174944389929980869678120984),(8,7121262956101197283358),(9,13134568226422474448932),(10,6678482520200327110708),(12,1144052852273913953),(13,15348159483824466067464),(14,1121520015763767465),(15,75262421434004105406775320),(16,10201260087),(18,89464348038143194538647559),(20,761165517469425716),(21,23112771313124102936991123664701060118193048330260),(22,1013431976446140561),(29,126039851648146375233159188),(30,10201260063),(31,1148554809748267192),(32,828759099802067089),(33,140200685805622),(40,626466575439283464543406653468),(41,15033426041),(42,9187577519935436144736),(44,23112771313128423556774217756914108128602658177048),(46,12839492374438441771036),(47,83568588398613),(48,1135044010798203004),(52,27203967239142594794635270),(54,4624835079179773564950567679475732),(55,1842018978516606982),(56,99135754523020228232028167),(57,12396644414229773402128),(58,58337681387904169407537289),(61,136902687924377),(62,1121530463137497257),(63,69288585398873864203160047475404980230),(66,23112715581683532847420572247663117155639296073781),(68,725163659088871452),(73,1013430876934242449),(76,250081419057316350360830394372),(79,1139547606264504345),(88,119996218156261733401092121),(91,1144014367420325942),(98,1013431976714690720),(101,1013430876330262687),(104,68727597744228),(105,51509329277412593564895366843241381892),(112,9335173997121393336384),(115,127558852665542),(119,31435871762645741338132488),(122,631425893670441575936614187166),(123,455608180887566981074837028885),(124,27204041057644087159070738),(125,108202919607636518030991401),(126,1860040526267899959),(127,136904298537113),(128,66499000473372251483439244),(132,869283249036443676),(133,9187577528182847291446),(134,139101174407192),(135,41376785388866799567007549586376540228),(136,9335174032859279589529),(137,31435797993686594593783844),(138,1860055372157902903),(139,1878056576125411401),(140,574435614100210621241642098761),(141,616561847306179132765750239384),(143,1099005867796889800),(144,703187724824897537175839735820),(149,15385147559110408626202),(150,1008906378532282393),(153,1148554809747873961),(154,1071980419862626473),(156,626473226745175372667871297564),(157,68010268698594047796912273),(159,1112492474403037332),(162,7010478906672380321934),(168,235851553103942),(169,16912474209),(170,819740899927121948),(172,1013431975439237273),(173,564568668182746413416221679752),(178,1139534414273028249),(182,75264340179174479229427888),(183,1148524018119925791),(184,127558718431433),(185,9408965514402811355295),(186,1148557009912398008),(187,8458391276130937352391106648154165),(190,9372067509458068029464),(207,1121531562514907305),(210,1013431976714281105),(216,98966247743509),(220,3763586205426519162884),(223,1148554809748267224),(224,136346421878869),(225,1121496371229933622),(226,477899262766580139683649945621),(228,1062973220607885481),(230,421971237936866459912162554896454367887364),(231,20272795951971411320736921118725783558),(243,127555160875089),(244,222855504085979456873701720068),(245,12215058519),(246,139101174407337),(248,186344475515571210780458366249745773324559132318171156),(251,135805257162948),(252,1144037459043811393),(253,41377170831410620505234492039789264992),(254,869296445055221784),(256,9408979023552426229964),(258,819738700904054815),(259,31133566520765790011596820),(260,16712130686),(261,16711999614),(262,15054074441352318926916),(264,12544240888116389650452),(265,16912425025),(266,9187518985782784958528),(267,905329640322965657),(269,12885942397),(270,17114652901),(271,75264635327046665515040792),(273,17047224445),(275,17046675521),(283,127556302340265),(284,8456552548),(286,1121520017173192864),(287,900806792731754521),(288,100066162040857),(292,257522056684557136859870035988),(297,136902151176361),(300,1139514072167260308),(302,16711688361),(303,136901547131049),(304,1148555358832697527),(306,139100570427540),(308,9187505462337841397784),(312,75264192587187691981635608),(336,75262421492577838597472310),(337,810733705034899477),(338,8458012418422933879516737132707846),(339,240188478356786128389470199826),(340,841829755670064066519778926612),(341,16980418729),(342,42041784849113443763884425332687052969),(345,76473745605086036437499958),(349,1121530462130856105),(352,42374274431799492757339656540310282293),(360,59489240672820323180530519413730222121),(385,869299739899117598),(386,12885926009),(421,25390246441303524251942918),(441,8412530502476195242009),(454,227806659853984634505198206984),(461,8302003217603390636168),(469,224306412503116),(500,1013430876934627488),(517,1148545462221480112),(531,9224480056518159024340),(544,990910679573102740),(548,9335115471769868869780),(554,122060287959238),(557,123709488226505),(573,8117526769666905809044),(587,1270082716897075218),(591,14161248411),(629,1144031963700273247),(660,76473782561664169179316385),(693,131407277523143),(698,1108013067185873103),(699,130857387614406),(744,841829452995819715360890863620),(765,235303676428338),(791,5030594721826793206153855766880408),(802,136904768684216),(803,833231906056503320),(829,139104060407996),(841,140203706269886),(842,1035927980457377879),(843,77078097870495646521802942),(857,213856219611140),(858,207264116547604),(859,216055242866692),(860,218254266122244),(861,886396201694690895436865437737),(862,213858904293420),(863,222652312633348),(865,224851335888900),(867,1531277205324406804),(868,3514653),(869,3547445),(885,3300651863963010237463783144844842611832406022),(887,139104663568468),(891,3514649),(892,3547417),(897,1121520016703504543),(907,3252517),(918,1026907583170404377),(919,3481897),(921,3547433),(924,217707194990636),(926,222105241501740),(928,216060075294796),(935,2531609),(936,3121461),(940,2548009),(943,3547447),(946,51510160846302823079829717666335080452),(947,60487095108641116949374121985440030740),(949,3350845),(954,1139531116745236680),(956,127558718496969),(958,3547457),(967,8301940144115842973841),(971,3481929),(972,3514697),(973,139101979713693),(974,224307217989731),(978,7261835529744121302002566739337252),(980,3542180230654153293840),(985,12581143384562709635110),(988,32644834507276464907952164),(1005,881506399244266231986032812052),(1008,462838519469914276700740816795513250979861),(1010,107598382910851808959569961),(1012,126034354072493372836585513),(1014,1026930674324283433),(1017,3416421),(1018,3481957),(1021,2941225),(1023,3481959),(1024,108504818881517118028062745),(1027,140200686116918),(1034,1121523316177961144),(1035,227057339220018),(1037,4464580473187864035348),(1039,4464580486932766040093),(1042,9187586568371679437001),(1043,544994935452770340),(1046,8302007721203017785480),(1050,9371972920119111884869),(1051,8412670170691841892436),(1052,3416445),(1054,7121298999747529662621),(1056,3383679),(1057,1148541614803321039),(1091,1139547611432943800),(1114,1098984424299995164),(1143,869283249036984350),(1153,8006697660043565269044),(1184,17114652841),(1196,977347096280104984),(1207,1540287703718486089),(1208,1540287703919812687),(1209,11363577188362450542617),(1211,1098984424098472089),(1212,9408812373322977894598),(1213,3383639),(1215,3383607),(1216,421971238504781358268365899946335844483076),(1217,9408965508355497394334),(1218,140203706269907),(1219,9003002017000365129797),(1220,1148557009912430812),(1221,1148557009039884501),(1222,1148539965267435730),(1223,11363464594523139842073),(1224,1013431976714764489),(1225,1067452076055625780),(1227,8302007711854551572616),(1230,14094442945646938538046),(1231,13208364209916567396422),(1232,1121515614495309896),(1233,1148557009576755388),(1234,8302025742199402438809),(1235,616567892746951952956283404412),(1237,9187577545776039968840),(1239,1148557007965921461),(1242,1148557009912398040),(1243,1121531562716569813),(1245,1121530463137759433),(1246,2548021),(1250,3416405),(1251,8596867351469420511256),(1256,73752777004220180550230217),(1259,1148557009576886460),(1260,1121515067961417897),(1262,160950945671151468505186172948),(1263,136903694819512),(1265,8117540287063462060180),(1267,38386973832974677473402909),(1268,1013430875927609497),(1270,1387138925356941332),(1271,136905774579798),(1272,1148536666665304223),(1273,139103590645948),(1274,1121530462735098040),(1276,9187586568369598701721),(1278,1139548159443738805),(1280,9002979499001624690836),(1281,9003024538847128756372),(1285,257515709381282286892631621640),(1287,1148536666665402527),(1291,3416373),(1294,1535756613347213332),(1295,3136252766445698842644),(1297,1607840598483181641),(1298,31435797993682745161973780),(1301,3514709),(1302,1121531562716209321),(1306,139102985756733),(1308,3579051193653321211912),(1309,3383655),(1310,2941285),(1311,1139534415481462938),(1313,9335065933273479381197),(1314,17114267831),(1315,1148554810553467064),(1316,1139548159779184797),(1317,139654017630407),(1318,1071984268623323333),(1319,8302007725051375820960),(1321,14429913271),(1322,14429913142),(1323,9334921797191997825177),(1324,1121498015665127448),(1325,11437553318590417354790),(1326,2531625),(1327,1121530463204991192),(1328,1148557009711120606),(1330,2140029502323630850052),(1332,1387141674270367780),(1334,1540300898059345990),(1335,31435207585274149434720264),(1336,1396149973036736550),(1337,107598235332395619655786537),(1338,117110136283164),(1341,1139545962031309010),(1342,1531274456545533981),(1343,1531277205324603421),(1345,136904768676053),(1346,9298230997419579539660),(1347,869298094524858513),(1348,1144030861974052948),(1350,810733700538114069),(1352,99135643779503741924089881),(1353,1144006672718241832),(1354,8412616116498780954676),(1355,8412616117598292582454),(1356,9335160520959879397580),(1357,1396170314471628838),(1358,99135754459968184181399577),(1359,139104597377253),(1360,267426484283635819374929559620),(1361,31133566403654604560826376),(1362,11363577184513824161817),(1363,1878056575655550996),(1364,1121530463204991160),(1365,574473094970082798742581878982),(1367,136904768413877),(1368,257506036793989633953746812936),(1369,15975263202941212065817),(1370,154487558414356),(1372,9187442420738211446838),(1373,819741999438938137),(1374,9187586561773334544583),(1376,89464237222577360865640456),(1377,73753219726077949579468996),(1379,9187586561773334438041),(1380,1121523864054464665),(1382,9187586568371679338649),(1383,11437274089915827929119),(1384,9187586561774139646105),(1385,1121531562716471449),(1386,134155989721293),(1387,990910679572062229),(1388,68010194893611054185111712),(1390,9002984003701568995476),(1391,31131979875570177766735876),(1392,1337586683192967176),(1395,136905708314808),(1396,869299194036486289),(1398,1121531562246709432),(1399,1121531563521925304),(1400,136905574113464),(1401,1121520016703291573),(1402,9408965512753745420478),(1405,102767107283359978630840340),(1406,1121524412534292534),(1407,8560302678878136598664),(1408,136904298799288),(1409,1013431976446263389),(1410,136904701575352),(1412,8302025743848334500000),(1413,9335065929974206242976),(1414,2924825),(1416,1139548161053663293),(1417,1121524412534521910),(1419,1013428677844263072),(1421,1148553157863211191),(1422,140200686059703),(1423,1035937876733272169),(1424,1139548161054646460),(1426,9335079443514820132892),(1428,1071982620496699568),(1429,140203706351847),(1430,1148541614534877382),(1431,127558852731081),(1432,127008962699462),(1433,99135754491495030840434705),(1435,1148541614534877394),(1436,13208413748962578186278),(1437,13208332683068834390054),(1438,9335124479518342357168),(1439,99135754595085519187116040),(1441,1139534415213011092),(1442,1531292598487392285),(1443,12654934852911363571720),(1445,76473782561668567628742853),(1451,140200686051509),(1453,139104060481732),(1454,14161526967),(1455,1148557009710989502),(1456,8228216240753963761694),(1457,13208364209366676987945),(1458,139100368904340),(1460,1121531563521802441),(1461,71951727107388618047669606339116867622),(1463,123622995615113317506555912),(1464,1107991623554752671),(1466,186926976639044),(1469,9408974512256620175567),(1470,139100838273117),(1472,1148557007630377119),(1473,139102516584605),(1474,108202698242201285109932073),(1475,9408812373322977894601),(1476,1139528917520589001),(1477,140204712829133),(1482,869298093987987519),(1483,4462664967283387205360403575185556),(1488,2361444477154332344336),(1495,1072180899449401205105204060198),(1497,11437229051170506792998),(1498,1878069770868924493),(1500,1612345848116297735),(1503,139101174407316),(1510,1139544859096842421),(1514,27918278760),(1515,28723585128),(1516,1697874653382606856),(1517,179776191578188),(1518,1148554810553598168),(1519,5132068673496107844175547592024245),(1520,16912425057),(1521,75264229462674642682151064),(1523,15503909065),(1524,13134568226422474448964),(1526,139101174423733),(1532,140203236507838),(1533,1819489987478298665),(1534,9408852908465047462033),(1535,140203236450505),(1536,1612355193965158407),(1537,9003002018100078477460),(1538,108202698242201286787850313),(1542,881451090740431394915691765796),(1545,4464580484184322654216),(1546,17046642785),(1547,130307430351045),(1549,12885893217),(1552,138551350992993),(1554,130306960736462),(1555,1148557009711014095),(1557,99135754586070623149162501),(1558,89464348038150891455676424),(1559,13208332683068297371689),(1561,73752887684684622807498900),(1562,51509674085803495879067913687473897476),(1564,1148554808607285455),(1565,136904097587413),(1566,17114800359),(1567,2941239),(1568,1765480330611507246),(1569,1148538315999994054),(1572,1121530462063755417),(1573,1121524411594997800),(1574,136903493492920),(1575,8302034751047723458720),(1576,8191282198221881032848),(1577,126458804224199),(1578,9187451443338951557268),(1579,1139547610023387289),(1580,9335065929974743072916),(1581,140204712960220),(1582,139105000005852),(1583,99135754586077220420763656),(1585,123709085253769),(1586,1044961021591658672),(1587,9408960999808268959897),(1588,1139547609419669688),(1589,4464575992129231691817),(1591,9187577528182779985960),(1592,9408965512754550874334),(1593,15237474531176885067814),(1594,140204444524728),(1595,1121530463137865912),(1596,8744806135767129096376),(1597,224855966556164),(1599,1139547611433074872),(1600,1121531563521679544),(1601,1121522215726686392),(1602,31435797993682745497518100),(1603,3800484189480675475476),(1604,8449622216635707965641),(1605,1139540463198052540),(1606,1062977070509400240),(1607,32644834507279763442794516),(1608,12544240884268099248148),(1609,1013430876867518665),(1611,1013431976379097248),(1613,1387141674270367764),(1614,8302034753247350628505),(1615,1535760461839351828),(1616,20871848040),(1617,1013431976714756297),(1618,1013431976714305681),(1620,140204511650014),(1621,1148536116774953113),(1622,140202833731774),(1623,139105000005820),(1624,11363577191111095369757),(1625,23958855784),(1626,1139540462862344349),(1627,9334921797191528063129),(1629,7969862727490012913812),(1630,9335178535359059861661),(1632,1031442526463664276),(1634,140201625632927),(1636,9335065929974743187604),(1637,1139548161054572749),(1638,1139548161054449757),(1639,2924853),(1640,1121520015226642580),(1641,1148554810553467081),(1642,4501446939737518915604),(1643,1121530462063829145),(1644,9335174021313602404500),(1645,1121531561441165465),(1646,140202632405182),(1647,9187451432340278157460),(1648,1121523865665151129),(1649,1121531563521925336),(1650,136905574113496),(1651,1121530463137865944),(1652,1121531563521908952),(1653,1121530463204868311),(1654,1139547610493419735),(1655,1121530463204942039),(1656,1013430876934611104),(1658,1531270607113986073),(1659,139104127353029),(1660,11363757328498918924308),(1662,206716306792489),(1663,7121204408760111628424),(1664,62871263855890825760325768),(1665,1148557009576493149),(1666,1148541614467653792),(1668,9408852908468268695711),(1671,206716307021865),(1673,972865490711117833),(1674,3136252770294190981140),(1675,9408852908469007302810),(1676,136903694680233),(1677,136904701567177),(1679,1121531562716307637),(1682,11363464595622852796441),(1683,70126147119328882568274118),(1684,616563660990074482535658275016),(1685,1108007568822436055),(1687,1121506820483260569),(1688,9335065929974743187652),(1689,117110337872025),(1690,1139547611433066680),(1695,17114259615),(1696,1139544858291314836),(1697,12618144960201368461391),(1698,9335174024611331768473),(1699,591805464962424588981524570308),(1700,1071984270166835400),(1701,487343506729484181095382454188539709521961),(1703,1121515067961434281),(1705,1842018980395655174),(1708,26296276646654006083600388),(1711,136904701386933),(1712,1121531563521540265),(1714,9408961008054606168217),(1715,107598235323386772274618404),(1717,13135149190774271000612),(1718,127008962699465),(1719,544992735691186196),(1720,10330361346455935025169),(1721,1148557009576632508),(1722,1148557008301646014),(1723,7121298999746523029657),(1725,140204712976574),(1726,136903627546777),(1728,1121531561441140889),(1729,1531292599292960788),(1730,1071984270166859976),(1732,1013427027637182621),(1733,1148554809748136137),(1734,1121523865665077401),(1735,1121530463204597929),(1736,9187586568371679535305),(1738,9335178535359395365021),(1739,9261364524271848161428),(1740,2941237),(1743,1013430876733251744),(1745,136903627808937),(1746,9335174032858675683481),(1749,9334921797190722723889),(1750,1139548160047718557),(1752,1013431976445812881),(1753,139101979811997),(1754,1148557009912430780),(1755,99516071190612),(1756,1148557009912266936),(1757,1148554809747972277),(1758,136905171468519),(1760,136903493329049),(1761,135802304004277),(1762,139104932921573),(1763,15503655095),(1764,16980582629),(1765,1837521980522930254),(1766,76469022657601429519638569),(1767,7933005276386621128857),(1769,1535760461839237140),(1770,626473226745202337637497864212),(1771,1121530459781800084),(1772,1139547611432681641),(1773,2109625644956638050465994297081897),(1774,139101979844796),(1776,6896269358449091014425790843887622),(1777,136905573720233),(1778,257522057164172478927826354196),(1780,1396149423549374502),(1781,108202919607636520111628361),(1783,1148557009576673463),(1784,1013431976714739913),(1789,1148539965468762310),(1790,1531292598890307652),(1791,9335047906772287815708),(1792,12885942393),(1795,103375259109585343207776264),(1798,17046675577),(1799,106115221495944),(1800,604183656060510382628976263316),(1801,139654889152609),(1802,117110941851801),(1803,1144037459044016224),(1804,1135030259923492960),(1808,1139534415213011140),(1810,9408965512753745240223),(1812,1032535084037082625523725967380),(1813,36573991008492343938850836),(1814,8523409190730717511876),(1818,1121532109115932726),(1820,15369674953),(1821,9335174023512827027657),(1828,1148557009912447198),(1829,139104932520105),(1830,9335174032859279843512),(1831,31435871794169839217836052),(1832,136905774579814),(1833,99135754568063921825587268),(1834,11363649242107862130708),(1835,8302025743298779947161),(1843,89464348029142593159110664),(1844,959370087072440473),(1845,30830929165428868883472390),(1846,11437445230550093045801),(1847,89464348038150891925479432),(1848,89767428043307229095829545),(1849,257522661737870855769774694441),(1850,38387195256937462955900969),(1851,8302025743848535761041),(1855,117110270763161),(1859,9298257997024158195865),(1860,31131795439656287464644612),(1861,129757943210197),(1863,881444743842984925567394422825),(1865,1148555359033942175),(1866,89464347903039054343864345),(1867,1860043277261791305),(1868,8301994210404135673992),(1869,255046176864326375480163336233),(1870,59485062437019034444325738196334854148),(1871,7969952812678377611417),(1872,11363649245956354228265),(1873,1531279404348022804),(1875,15385039467770274029593),(1876,68010194889106355112902815),(1879,107598235323386772274356229),(1880,4464580486932766040089),(1881,99135754491495030840434713),(1883,20737630312),(1885,1071986468787191953),(1889,139104060506341),(1892,1148557008301383839),(1909,93091900287288364071419924),(1924,16980418756),(1928,93091014645392451370721300),(1934,1148541615004565708),(1936,11363433067126389547028),(1941,562167573412603534570866997347470645829638),(1943,16912474233),(1952,16979361861),(1954,76472970373431441928667166),(1961,9334903781686459678748),(1964,1783494178157273166),(1967,17114259520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1885349 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a079c209033d 0x16407988d30582 0x18cc0e386470052 0x71c323807d11aa) (w 0xe1408d860b0c66 0x71c323844b0852 0x232a02cc51b0c66 0x16d411b40f39a5e)) (q (w 0x164079887910f6 0x16631981c70c8e 0x18cc0e38647003d 0x3fc06688b88237) (w 0x234c0578084833f 0x182c214819f02fe 0x3384468419f8476 0x67e014819f0b56))) (q (q (w 0x67c0d6c0ff1241 0x21c431981c70c8e 0x3600680590236 0x191c0068cb70359) (w 0x21c402c8633038e 0x3407f8956801b 0x18cc0e3864700fa 0x3643880590c16)) (q (w 0x166468847f1195 0x42a006c09f0019 0x12144ef409f8c16 0x46e47188730217) (w 0x1d340cfca3b0f49 0x8c40d18e71048e 0x28ac256842e835b 0x91468a87550dd6)))) (q (q (q (w 0x6843b241b38462 0xcc410c81d10573 0xb8417a81b3055e 0x1cac3df8e6d14da) (w 0x31c06782a50eb6 0x6ce0d681b70462 0x74c3d28c3f0399 0x8c40d18e751ce2)) (q (w 0x42407641cd836e 0x2041518899090a 0xb2e3018dac8583 0x18cc44189c70c7e) (w 0x1d6473642cf8c16 0xccc01182e103aa 0x295c0c480e90432 0x73416082d7059e))) (q (q (w 0x6cc040809b013a 0x6dc06380cd019e 0x23a208dc23b0236 0x6ce08d88e31602) (w 0xbd40f781a11301 0x8c73681d503a6 0xa94078875b0e56 0x31c06680cf11de)) (q (w 0x271c0d681b70462 0x3b20d6c959035a 0x33c0e689c7038a 0x6b4040809d0116) (w 0x46c4ac86450366 0x46e11d800d0c66 0x224447582cb15cd 0x3ec3438e6c835b))))) (q (q (q (q (w 0x1d7c0bb87ff035a 0x29b43e287bf0f82 0x6b61b2860b13ce 0x312c1b28341021d) (w 0x43e43988e919c2 0x25ec51d82d1089d 0x120c43841b392fe 0x180c44388d1039b)) (q (w 0x10bc15784a30cf2 0x7520f7c60b048a 0x3344011889f1b56 0x21c404d808101ee) (w 0x1ca43a687b103de 0x43c0db80cd0366 0x3408d8365035a 0x188408840f78462))) (q (q (w 0x43e476887311d2 0x44408dc62111a9 0x68c1a08a1e835b 0x255c63b89548367) (w 0x220c63b888483df 0x182c0d981ef035a 0x3652087c10f0462 0x180c31088a305ae)) (q (w 0x255a0d6c60b0222 0x26c30581ad15e2 0x6b45788884835b 0x29b2087c60b021e) (w 0x1d34328897b01f2 0x6b61228d15039e 0x29b421782a70861 0x1d343aa897b1456)))) (q (q (q (w 0x1d7c07e82b8839f 0x17ea0f7c7bb0f62 0x129432980f902a2 0x29fc2178431059a) (w 0x1acc3ce876303de 0x91c0fa81a10d86 0x31c06781ad039e 0x3e611881b309ce)) (q (w 0x29b47038f2b0419 0x1d544bd87971456 0x354c118874d0ea6 0xeac1fe839282a3) (w 0x29b470386511e56 0x1edc4bd88170f2e 0x6b66a982310f62 0x73e4518c771141))) (q (q (w 0x98c34581af0ba5 0x1a43ad88450ca2 0x204c6e5842d00fe 0xfec5a3844e80ff) (w 0xccc170807f06c2 0x4240748023035a 0x26c04084e70462 0x33c6a980cd0116)) (q (w 0x221440a888280ff 0x73c16b807f0912 0x182c22584290f3a 0x354c04d851b070a) (w 0x381c6f0407f819e 0x1cc44e2897b0f32 0x8640eb872b0e52 0x54412182af0672)))))) (q (q (q (q (q (w 0x8c408480e90046 0xd040d1809b0102 0x2214310864082a3 0x54403f41ad8912) (w 0x146c0d680cd019e 0x10a4225860b070a 0x19840878c6f01f2 0x1fe07b800d0c16)) (q (w 0x24d207cca1d085d 0x190431089571602 0x43e305863312b2 0x23b44718d4510e5) (w 0x1d545158a7e82a3 0xabc16b8245039e 0x6e40f741ad8c16 0x1b2c12282470342))) (q (q (w 0x75a0dcc2310f76 0x3c00b83390432 0x29fc2e884310212 0xa9439581ad0372) (w 0x3514451400f8462 0xb844ce40179132 0x5c16b83330cf2 0x12942568e6b07be)) (q (w 0x29fc21781090946 0x25ec4208a2b14da 0x68c123874d0eaa 0x139c118860b001e) (w 0x3e06780cd018e 0x21ec442859d1551 0x6b624288ca8213 0x20404d801719be)))) (q (q (q (w 0x43c0a88109001e 0x3430580f700fe 0x5e1498870801f 0x1224671400f801e) (w 0x3de6e4888280ff 0x2212007c00f1191 0x182c13d863f0b2e 0x68c72741098c4a)) (q (w 0x2aa43128914821f 0x165c46a41518c7e 0x21c4305829302a2 0x100459941b9801e) (w 0x165c2d1895e839f 0x1214312890a83df 0xa4c57e86450c7e 0x6b46d2420d8c16))) (q (q (w 0x8361068625054f 0x8344b781770f7d 0x2c8448942c18c16 0x182c30186251ea6) (w 0xb3e2d188d28597 0xb04165c2cb0c7e 0x21c4149860b09ce 0xb0604d81b9001e)) (q (w 0x244444a8f531b29 0xb4630586030c4a 0xb04168811111a1 0x3c43882930136) (w 0x81c4f382ca8583 0x182c273820d06ca 0x6e400788710526 0x2c0448542078582))))) (q (q (q (q (w 0x256444386251222 0x3382106c2930c66 0x237c488810f1626 0x168c4aa42cb841a) (w 0x1894474863f021e 0x81c10682cb18ae 0x21c414981b90582 0x6e6007800d0c16)) (q (w 0x1efc0bb85a31245 0x81e273860b12de 0x246c10385971249 0x248431f8641090a) (w 0x24241408c570c4a 0x182c00781b910f2 0x1fc4399819e801f 0x14e40d185490ff2))) (q (q (w 0x17a4322419f8462 0x121416b8a57134e 0xa9c30f893b114e 0x6e6149860b0cc2) (w 0x214103cae712c9 0x229c0c4859712d6 0x18fc04d81b90102 0x1f92106c2930c16)) (q (w 0x268c2db84a31446 0x223a160c34113ae 0x30f447642cb85ae 0xb4416081ee85a3) (w 0x182c31f82cb0c16 0x73c42842c18526 0x7140c481930f2a 0x2141a081771186)))) (q (q (q (w 0x204149823b0c16 0x17a452b40858136 0xb2e2638426838b 0x182c44789a30cb2) (w 0xb5c57388a085a3 0x834160808505a2 0x6e4149844b0852 0x216104800d0136)) (q (w 0x268c26e849b18e1 0x196430589d71ae6 0x8362db819e8373 0x16a44b281a31baa) (w 0x24ec48c84850c8a 0x187c3128e5111e6 0xa4c30582a70c06 0x25ac08782068583))) (q (q (w 0x18fc16088f30b2e 0x922087c2930c16 0x6e2103c3410346 0x182c31f89d7038a) (w 0x234a0dcc2930222 0xa4c10381c595ce 0x230c21481b9055e 0x3404282c1021e)) (q (w 0x232400788710412 0x23e448189de801f 0x3202087c2d5010b 0xa1c43d82078c16) (w 0x21d414382d51b86 0x18cc6e180848413 0xa4c08782a70526 0x21600786330412))))))) (q (q (q (q (q (q (w 0x43e2cb82591201 0x1fcc3cb87ff1a95 0x29b429c87bf0f82 0x237447e88ff152a) (w 0x954104c365070a 0x444305863f021e 0x43e1498ae70526 0xa4c087824f120d)) (q (w 0x8242cb8900821f 0xb544838ae70493 0x18fc088810f049f 0x376a087c2930c16) (w 0x9661c288ff152a 0x128c12c853d1325 0x19dc33c88dd1202 0xa4c3058661027e))) (q (q (w 0x4fe08786210c06 0x154a104ccd10411 0x9662d1853d1326 0xb5448389010412) (w 0x21c40878621027e 0x241a087c60b0cc2 0x2b9c30582510492 0x444127860b0c7e)) (q (w 0x4fe149860b0c7e 0x2a5446e8ddb1201 0x32bc1c28dc311fe 0xa4c30586790946) (w 0x82609f86210c06 0x23d40db825900d9 0x82416a88dd1202 0x21c409f86210c4a)))) (q (q (q (w 0x1984042810f0102 0x1b6007800d0c16 0x216214861f0371 0x214087c2d51189) (w 0x2324007806d10e2 0x1b606088c6801f 0x182c31f827b001e 0x112c214807f0b3a)) (q (w 0x146c00780d50c16 0x285c3f9876680ff 0x1b2c3fa8766810b 0x350c15487bb0f6e) (w 0x31ec40580850f7e 0x68c51283470692 0x35c2042c0950a72 0x3724489413f82d2))) (q (q (w 0x237c33080850373 0x1fc060800d122a 0x2f8c31f407f801e 0x1fc042c27b0c82) (w 0x354305844b0852 0x190203fc51b001e 0x8261438d1f17c6 0x824124c0c111e9)) (q (w 0x146c06a844b0852 0x146c03f80850c16 0x354305844b0852 0x11fc096407f801e) (w 0x6cc2fc8a24849f 0x2a5c48581a30367 0x372404a80c11226 0x30446f424f849e))))) (q (q (q (q (w 0x165c31e824f04b3 0x16746c8424f8c16 0x68c1a081b2854f 0x93c13d8aee8367) (w 0x11fc5b4424f8c16 0x1efa160c12d0c16 0xd9404a844f0076 0x1a201dc0c11216)) (q (w 0x29bc01d84f109da 0xd9401c80bf016a 0xb0406089151216 0xee461824f012a) (w 0x1a6305827b1901 0x1a40e281b31195 0x230c01d827b012a 0x7161438bcc8077))) (q (q (w 0x92601d860b0492 0x93e305827b15e1 0x2ec5f68b711159 0x1fc01d824904f6) (w 0x244a01dc00f001a 0x1894036407f953e 0x1f6a01dc00f0076 0x1eec3db86cb0fea)) (q (w 0x128c7a989a28493 0x16dc1248a7f085e 0x244c32c81a31baa 0x10a406080851232) (w 0xec06a860b0896 0x21600780950a36 0x190431f85a90911 0x10a4042806d04f6)))) (q (q (q (w 0x146c06a860b0896 0x21600688c3001e 0x182c21482091189 0x3c28d844b01aa) (w 0x30448c4085810a 0x214104c61f0c4a 0x3a042c03b001e 0x11fc32042c18182)) (q (w 0x24640d9827b1276 0x231a168c95d12ca 0x6cc48542e584f6 0x2c6c488891308fe) (w 0x182c16882e50c82 0x2c6c55d42d1812a 0x18fc2d481fb1c4a 0xb4446d865905ca))) (q (q (w 0x182c22584290582 0x21401d800f01aa 0x182c0e288c4810b 0x3c104808503f7) (w 0x232400688c30076 0x3e365824a801b 0xee1258a350fb5 0x323a042c5a91b21)) (q (w 0x120c6d242098682 0x182c00b863e8583 0x1b200bc00d0af2 0x15e4305863f04f6) (w 0x5e4648017001a 0x238a168c5430861 0x21c2172c873090a 0x191c32282e501e6)))))) (q (q (q (q (q (w 0x15f42bf85790c66 0x3ce00b800d0236 0x18842bc8dc512bd 0xb9654f88828237) (w 0xb9e2bc860b0526 0x24ca172c60b05c9 0x161417284851b8a 0x23aa172c5790c8a)) (q (w 0x5b2177c5791b8a 0x122444185c10456 0x191428d844b0852 0x3844f388fe82db) (w 0x24cc4b2805106ca 0x15e432284850c3e 0xb94177816d1b8a 0x342bc811b05ce))) (q (q (w 0x9c2028c0f3002e 0x15e407980511b8a 0x30448a4051801a 0x14400b86250c42) (w 0x1894148825881c3 0x46e312825881e7 0x46c115857903bd 0x144070857f01e6)) (q (w 0x1fa070c00d002e 0x15e406086250c16 0x3400b805101c2 0x5e0e0800d9192) (w 0x154a028c613153d 0x184c03fc5c10b1e 0x3600688d681c3 0x230c2c4805111a5)))) (q (q (q (w 0x3400b80f38af2 0x5b614782368237 0x21c400b85790236 0x232c02381e2802f) (w 0x77a0e0c28f0237 0x21c20f1c871051e 0x31c15241c18382 0x1e92138c2310136)) (q (w 0x68c3ae872f0ffe 0x70446142e58462 0x10bc5be87da85cf 0xbbe50b89c50fe6) (w 0x3ca178c61312c1 0x4217dc001038e 0x1b2008c0c10176 0x230c11581df04ee))) (q (q (w 0xbee17d80010af2 0x32141c28304a1 0x92a006c01705f6 0x162c0d940178e9e) (w 0x161c2c0823885f7 0x39e1bb80e685fb 0x17ca006c00d1191 0x1a8c00642ff8b8a)) (q (w 0x188415388d10603 0x175c46d430d91ae 0xc3446b83179b7a 0x10bc15e8dd2861b) (w 0x232a18cc4a31bfe 0x166449b430d861a 0x235a186c30d0b2e 0x1492186c30d0c16))))) (q (q (q (q (w 0x372c1d5840509c6 0x4fc4b88c7b0f5e 0x1efc3ef8349068e 0x14e41778a250de6) (w 0x2540b581a30afe 0x34445896512d6 0x19e431282ca85df 0x1822165c60b0cb2)) (q (w 0xb2c6b984dd093a 0xa0417786590cf2 0x112c21486250c7e 0x19da165c51b0c16) (w 0x121431e8603041a 0x25ac17789190afe 0x836305893b12ca 0x242c177c57f033d))) (q (q (w 0x16dc2428933126a 0x5d45ee8db5052e 0x182c18a82cb041a 0x16bc465420d801a) (w 0x24ec23f895c8597 0xc7623f89568637 0x68c3ed83190afe 0x1b2c3fa80bb1e8a)) (q (w 0x128c21787bb0f6e 0x19646da86790b6e 0x18f44ac80950636 0x34305825b0c4a) (w 0xc7e4d082968633 0xc6446d817517ba 0x3418a82cb041a 0x836462860b061a)))) (q (q (q (w 0x182c31e830100b1 0x16610682cb0c4a 0xbb418cc2e51cd9 0xcc643b88850643) (w 0x924118857f1229 0x3e60d1842f01f2 0x242a124c485052d 0xcf649989350642)) (q (w 0x244209cc60b0271 0x67c1a3c89502ca 0x26c19881390afe 0x16dc25180f9012a) (w 0x3e630586770cf2 0x67e31f831f0c79 0x32c418fc9bd1cd9 0x244c592823105da))) (q (q (w 0x180c33c80f912be 0xcf42d78301033e 0xc34006831500b2 0x166462820d0c16) (w 0x3e6339805f1ba9 0x1fe4365805f0495 0x23542bf85390a92 0x17e0d182af0b6e)) (q (w 0xaa207cc0f90ce9 0x1d544bd8a2b12e2 0x222c04a824b0e9a 0x17c07c865912d6) (w 0xa0446982af0346 0xb2c312860b0c7e 0x4e2bf801280bf 0x4a07cc31d1269)))))))) (q (q (q (q (q (q (q (w 0x1d4c2db820d8fea 0xaa60d1824b1baa 0x196404a80f911a6 0xc6e305831b12b2) (w 0x24ec04a86590551 0x16bc43d8933126a 0xc6c4d5863d0502 0xabc305830d00be)) (q (w 0x277202fc62500b2 0x75c06d826d05c2 0x8d411986bf17f6 0xd2466a872f017e) (w 0x92c51286490ea6 0x68c2bf85390552 0x2fe04a800d055e 0x2fc499847f12a9))) (q (q (w 0x1894305895901f2 0x24d405f887a81b7 0x19042d782811266 0x17c18080db0c7a) (w 0x164305830d0c4a 0x5d41248bdc80bf 0x2fe305893512d6 0x30414b81751231)) (q (w 0x36e006831501aa 0x3e614b81751115 0x1d4c110872f03a1 0x2740678243186a) (w 0xaa411881b705ca 0x18f45ee86031232 0x15fc0d1800d0c16 0x2f7211ac2af035a)))) (q (q (q (w 0x8d44998965090a 0xc5405f80db01f2 0x2fe165860b001a 0x27a445184a314f9) (w 0x1d540c081651456 0x30412188bd0662 0x24544ab8231019a 0xd1a06dc1a3001a)) (q (w 0x25404d83310642 0x36e00680db0552 0x5943ad82711141 0xbb444180cf1cda) (w 0x257c48989550182 0xc040cf860301b6 0x17c05f833d0b5e 0x182c186800d062a))) (q (q (w 0x235c4628059055e 0x16646188d71b92 0x1f8202fc2fb11a5 0xd943fb87951456) (w 0x25ac41a8e8f02ee 0x228205fc38512ca 0x1ee206dc8a31ce6 0x2fa07cc58b0346)) (q (w 0x234c2c580f91a06 0x59602f860b0b6e 0x275c4b2858b017d 0x17c305831702ca) (w 0x44c2fc824282ef 0x1b0c3dd8dcb0d96 0x1e5472980711bc2 0x162c0d183410fd2))))) (q (q (q (q (w 0xabc469808b013a 0x5946da411380be 0x5dc2bc8597017e 0xc04305805f0226) (w 0x221202fc059118a 0x315c46840bf8566 0xdc039411390e2 0x376c1c7838b00ba)) (q (w 0x254089405d86ca 0x1ce469858b0366 0x19e42db84a301f1 0x3e630586591b6a) (w 0xc5414b8aa90661 0x4e425181188227 0x297c31e86030cf2 0x236c30581130906))) (q (q (w 0x6cc04a809b01f2 0x466468800d0b16 0x36e25184d301b5 0x14dc044818b02a9) (w 0x120c06d867b0bce 0x234408c85970662 0x25403980f911b6 0x342c581b30136)) (q (w 0x213433086ac8113 0x1fa43ca80711aa6 0x17c1a08089055e 0x3e602c858b0366) (w 0x22540eb818b1a25 0x90c119823117f6 0x16dc3f287f90d96 0x18f406d86030cea)))) (q (q (q (w 0x182c089848314be 0x26c04a80810346 0x27404586bf0e56 0xd043f4879500e2) (w 0x44e006858b0366 0x62c29b8c6301d5 0x36c241805d1146 0x234408985970662)) (q (w 0x354c3d787d501f2 0xabc3f4879500e2 0x20404a809b0112 0x19842c581b30682) (w 0x16402f8073001a 0x230c6e488c511a6 0xa04320405991ae 0xabc007405d8c4a))) (q (q (w 0x17e31082a6801f 0x1c601981671561 0x35ca039c19d0485 0x28c46640898c16) (w 0x44e2848dfa81f3 0x5c208cc6231c99 0x166407341398b4a 0x5563068ce681cf)) (q (w 0x2ff20b2c57f14e5 0x65409d4171830a 0x21630680848277 0x34a20bbc5831cdd) (w 0x162c747419f88c6 0x56e023815a8367 0xd6211ac1a30f49 0xf34322854f189a)))))) (q (q (q (q (q (w 0x19d423a8605087e 0x182c57686030996 0x9c62be8dea8493 0xab2153c3411d35) (w 0x188469a42a98b66 0x17e305805e855b 0x189413a82071275 0xb2e13a8a448567)) (q (w 0x29bc3d881cb18e5 0x20d417dcea3190e 0x16141b2838512ca 0x25ac47982b315ce) (w 0x16413a86250596 0x7ae0f582b38416 0x7ac14681ad1b71 0x3a8a0d6c05911b6))) (q (q (w 0x31d446941eb8f66 0x7ac438828d061b 0x231c03688d5036e 0xacc0d688c311b6) (w 0x81a0d6c0590416 0x164465862504ea 0xc5e35188d08567 0x255a18dc6a31101)) (q (w 0xa34564431d8d46 0x1b42d788710643 0xace46580590566 0x9aa190c5af0641) (w 0xcf613a83318c4a 0xd1e1c28a9714dd 0xcf6060833d118d 0xd2664381cb03d5)))) (q (q (q (w 0xbea1a6c6a312a9 0xc741b2834d0682 0x37240068aaf0af2 0xd2407742fb855a) (w 0x2a5c48a84e70b16 0xab417d89111226 0x8ec52c83851b92 0xd9453740ef867a)) (q (w 0x220c05f83410692 0x2abc2bc8dc9055a 0xcf411d8a5918ae 0xd1a05fc0ef0a36) (w 0x15e46e48b130692 0x1884322891506ca 0x2fc43b81110906 0xcf411d8a5901de))) (q (q (w 0x6dc0f5834c817f 0xa346e482ad063a 0x2fc19e800d0636 0x28940d7809881df) (w 0x17d43298a5b1d5e 0x72c52d40998bee 0xeec104854d0bf2 0xe2c01886c30756)) (q (w 0x1d7c2c5834114de 0x1edc3fa87970f76 0x2b4443841cb9d46 0x7aa104c5970c42) (w 0x7ae4428883036e 0x36a17dc96f11a9 0x14c4138886702c6 0xbec27086851b62))))) (q (q (q (q (w 0x36e0068323029a 0x60420f8b3d0125 0x1a2c34a88670b96 0xd94433416392de) (w 0x13b42788db10396 0x864112816309c2 0x31c067809901b6 0x25ec51d88410fea)) (q (w 0x1ec43db877d0ebe 0x96c1a08ea30f76 0x234c157800d05da 0x120c6e186450af2) (w 0x8240f5828d0222 0x372419e80bf01de 0x1640d682b31186 0x2fe13f88c68133))) (q (q (w 0x21c40608099013e 0x2a06dc099052a 0x5d446d40ef8af2 0x3404c80ef01b6) (w 0x23d4180802a81b7 0x3414a827f10ee 0xc0472589108057 0x146c6c782a08223)) (q (w 0xac08881638c16 0x36c04c800d01de 0xa9416882468057 0x1f143df86cb138a) (w 0x113c1af82a8835b 0x21ec21480c7035a 0x3411880cf0016 0xa5443d888103e2)))) (q (q (q (w 0xc0400682310c16 0x30418089591a32 0x6b604c80db0056 0x21d414a89031a31) (w 0x26401580c1035a 0x444145809e8057 0x34077828b02c6 0x30404fc0990056)) (q (w 0x444190888a8223 0x3407781331276 0x7a088c0990056 0x27c08880c10602) (w 0x7e04c802b0516 0x372015c57d0015 0x54204fc167006a 0x2c305857d017e))) (q (q (w 0x363c0dc40bf801a 0x3bc060860b017e 0x1a8c02a40bf801a 0x2fc18d860b0afa) (w 0x156006800b001a 0x346e486a304d1 0x7c06d80bf00aa 0x15f410f40558132)) (q (w 0x2fc00680ef0c16 0xa546c640db8a36 0x2c06d80f68223 0x3bc05f80550222) (w 0x7e0068099003e 0x2c2be8e511bb1 0x1d4a02ac965001a 0x1cbc11a4099841a))))))) (q (q (q (q (q (q (w 0x7c46b40bf9476 0x1eec5d787b0803f 0x3de30f820081b7 0x4ce438808f111d) (w 0x16400f808116ca 0xa34040826482a3 0x235c02c801f02a2 0x4cc3058dd680b3)) (q (w 0x54600f808116ca 0x1ec00fc1b1003d 0x5d449d416380b2 0x1520d6c00d01de) (w 0x15614a81ad1b92 0x3402a80ef02e9 0x58c02c801f052a 0x3be351893080ab))) (q (q (w 0xae006802b00b1 0x340158dc90699 0x182c03e80ef063a 0x3402c801f052a) (w 0x7c07f805502c6 0x7e46b815100b2 0x23aa015c7ed11c5 0xae3f6802b0b0e)) (q (w 0x7c00085790aa5 0x230a02ac6130b82 0x7c00088d30b12 0x1aac468405580aa) (w 0x1544a088da80b3 0x5462bd88d481df 0x58e469801f0002 0x58a0a8c15111a5)))) (q (q (q (w 0x3435080ef81de 0x3602a82ab003e 0x15646d85d71655 0x23340738abd0ae5) (w 0xea073c59911ae 0xee0d18a170fe6 0x2aa20b1ca171c51 0x136465a417584f6)) (q (w 0x223c26c88cc835b 0x72e2c481628373 0x18542e383550ab1 0x1f6148807c83d7) (w 0x7c615a82c50e79 0x2092100c3c706b1 0x3a52104c6210b3a 0xd541d9420d8346))) (q (q (w 0xe4419f81e8843f 0x6746ac41e98726 0xbdc0d78a70833b 0x99620a83b2846b) (w 0x9a629b83e90eea 0xa8623b84cb13d2 0xec3f48081130d 0x2b5c12542a58c2a)) (q (w 0x25c35f42b38fd2 0xd646984087810e 0xad652e824a812f 0x1aea043c08703e1) (w 0x1fcc00941f1947a 0x108c21f42c58b6e 0x542168c6150986 0x22a217bc0f30556))))) (q (q (q (q (w 0xc0643882fb8176 0x231a18dc0cd1151 0xa3c10b431d9ebe 0xd8425381e8842f) (w 0x73c1c88525068a 0x7a62c580370802 0x5be180816f1151 0xa92190c40b0765)) (q (w 0x316c4d188d3055e 0x18d426184231046 0x185446180f30766 0xcf61858cc51716) (w 0x231c2ef80c103c5 0x14344c58def0d26 0x8ac1d984c30846 0x18545c58cc5067a))) (q (q (w 0x305446b816f0616 0x1d320b7cc1b11ae 0x78e1188ea11d2e 0x7f20b7c16f11ad) (w 0x18ac47a8dc30482 0x7f440380f483fb 0x43c4d184c30636 0x5bc28d86150896)) (q (w 0x1ada0fec69f11b6 0x7f4464431b868a 0x130c1d941fd8d56 0x2e2c662810f1346) (w 0x5bc46d830b0c2a 0x1aac46481fd0d3e 0x11f46d2416f91ae 0xecc211860883fb)))) (q (q (q (w 0x187c0fe8300867b 0x174187433f82de 0x1dd407a861508fa 0x112c23e8ad30b5e) (w 0x111a07ac61f0a36 0x3d41804345982e 0x21ba07ac33f02de 0x58c379433f8182)) (q (w 0xec428a80f682c7 0x2e2c32c8615067a 0x3d607a816f0c3e 0x185433a8c17087d) (w 0xd1e06688aa81ef 0x78e0f180cd1165 0x22ea1a4c0cd1179 0x31e433b434d819a))) (q (q (w 0xd1c0f1834c86c3 0x78e22584eb0692 0xa4c1b082af118e 0xb143ad43618c06) (w 0xabc73681a30cee 0xd240f18347069a 0x17446341e38c06 0x78c162c47d0c2a)) (q (w 0x174672836105c2 0x31340fe86450c2a 0x23520f1c47d0526 0x236c46188d31cea) (w 0xc6446a41fd8432 0xb84461834791a6 0x5fc46381fd066e 0x339402e8dc903c6)))))) (q (q (q (q (q (w 0x78e30a847d0526 0x22ba0fec0cd067d 0x81631281fd040a 0x374378897b14d9) (w 0x21da19fc3650072 0x16bc41241098212 0xd3613d826a8693 0x8140fe88711576)) (q (w 0x189446341fd83c6 0x246419f890a840b 0x2dc219fc161011a 0xd2419f836184f6) (w 0x1b2c750433f8c2a 0x81419f888e86cf 0x81601088711186 0x2e8219fc6251c69))) (q (q (w 0x74c0f482330406 0x1e5c3f38e551e42 0x1bd437c8a170e5e 0xe406e8ab10de6) (w 0x246448584e70b16 0x68c0b0808d016a 0xcfc0848315069a 0x225412788a28213)) (q (w 0x257c0ba891283d3 0xd240f4810903de 0x230c30a8205067e 0x180c1a641098042) (w 0x136416b8679118e 0x7f430a80210212 0x5bc4628dc903c6 0x2c44750410981ea)))) (q (q (q (w 0x24220bac23105de 0x1fec56040b7816e 0x1a8c46441e39676 0x3d607a88db03d3) (w 0x5c06e41098212 0x7be15e808d002f 0x7f630a84d91979 0x3da102c291046d)) (q (w 0x3de30186050c6e 0x5bc084825d01e9 0x187c6c0887081eb 0x4260608dc11116) (w 0x231a119cc3d11a9 0x3d446d81090596 0x18540e2410982de 0x5bc08486a31192))) (q (q (w 0x367c60b40f581ea 0x19d433c8d310652 0x132c30a86030c0a 0x5be0cb82a08213) (w 0x16dc223833b0fc9 0x35ac33a41c58c0e 0xa9475086070bf2 0x68c3f984cb0c2a)) (q (w 0x322c0e28678849f 0xec040824f055e 0x7163f984cb0c2a 0x20ac41186cb11a6) (w 0x367c134424f8c6a 0x2f52134c4cb0652 0x181c21f42a58076 0xb2e07a88d0857b))))) (q (q (q (q (w 0x230c46b80f3049d 0x17ba127c2cb118a 0xcfe20680c507e2 0xcfe19f81870601) (w 0xcfc19580cb0601 0x19d432d8559043e 0x2344265816f1916 0x3d430a824f0b82)) (q (w 0xc066508a708197 0x712195c4fb1951 0x65415041c5942e 0xdc445886b067f) (w 0x3c2419d838f0072 0xd9431a88290f32 0x316c479896b1276 0x322430a807f163e))) (q (q (w 0xd362658c5d0c0e 0xdc43c833f10b5 0x3c2419d838f0072 0xd9431a88290f32) (w 0x1a8447089251236 0x185403f8b1f069a 0x132c62e86071912 0x32c165824f11ae)) (q (w 0x32e0db8b3a80ff 0x1fc5f6806d0219 0x1854421833c821b 0x334460424f8996) (w 0x181430383cd049e 0x269462c84490302 0x132c05284770542 0x334458433f90e2)))) (q (q (q (w 0x1a8443c82a10302 0x434165807f067e 0x93c73f8918867f 0x11243028607079a) (w 0x29423b89a518b2 0x2422052c8710996 0x29435088791cfe 0x434165807f067e)) (q (w 0x18ac613833c80ff 0x2965c586590c2a 0x380446d80c1118e 0x235c08682cb00fe) (w 0x19d4054834480ff 0x180c30285b303fa 0x185413b826b03be 0x1b40b7822b0996))) (q (q (w 0xa0a086c16f10e2 0x1fc30a810d05aa 0x37c4708410d8596 0x181427d8d17024a) (w 0x268c19e83b305b6 0x185446d86591716 0x2694010424f8996 0x29419e88c70c0a)) (q (w 0x93c46d86591716 0x8670084cb0c2a 0xfda052c84311b5 0x260c06281410702) (w 0x176c28186930c4e 0x112c46d8659184e 0x292062c40d0996 0x380426580c508e6))))))))) (q (q (q (q (q (q (q (q (w 0xb2c08688d70042 0x14da010c07f0556 0x14b203fc477032e 0x172052c4730822) (w 0x68c0f740c588fa 0x9ec320410d82be 0x18545ef41418c4a 0xa0e1608870849f)) (q (w 0x246c0e287fd0195 0x924323828311ee 0x5bc49242838c66 0x50443b433d910a) (w 0x31448442c18582 0x11d430a82c110f2 0xb0614388c8818b 0x1854672833d0506))) (q (q (w 0x3dc062824908ea 0x25a062c2490996 0x322c33c85c50c0e 0x132c30a82690507) (w 0x9418d8a9084d3 0x1e544258365016a 0x71435889250e56 0x3d430a866119ca)) (q (w 0x8416584750c66 0x238447b891b0346 0x31423a824904d2 0xa0a012c0210596) (w 0xb0401240c5849a 0x9601082cb0492 0x3d62248c1718b1 0x96c14b82a101be)))) (q (q (q (w 0x11d418a82490996 0xcec3fa81648543 0x21c2160c43f0ea6 0x8416582a1058a) (w 0x132c07a42a1804a 0x14a2162c47501eb 0x14dc3fc8607001e 0x179c00980970a5a)) (q (w 0x132c30a85b70b8a 0xb04125400f8346 0x322c33a82af0c0e 0x68c1628081001e) (w 0x132c07b863d1186 0x3e30a84750492 0x8940bd809310cd 0x228c05d81d7117a))) (q (q (w 0x68c0e2810d0e56 0x3c49a88ed0072 0x185423a8ce50996 0xb2c01282a1118a) (w 0x1854062400f8042 0x92400780f50996 0x234c01082cb08ea 0x185407b863d0b62)) (q (w 0xb2c12484750996 0x180c4db400f8042 0x4e26585a318ba 0x185432d8b4b05a1) (w 0xb2c009800e804b 0x317407b400f8042 0x3c2bc89b70c06 0x8416582490996))))) (q (q (q (q (w 0x42406f8296801f 0x189466c824f1b3e 0x11d426586030c0a 0x185400783490492) (w 0x2a2009c0210596 0x19e466c8d9f0252 0x27644db86030c0a 0x1854009807b0b6a)) (q (w 0x8416584750996 0x18140424013801e 0x132c00780131912 0x3446680210596) (w 0x4e1b38802801f 0x2daa010c00d1199 0x1a203dc733036e 0xc7c0ba40698c4a))) (q (q (w 0x185415e86788127 0x31610c8b94812f 0x39a207ac2511189 0xd4c23d4109850a) (w 0x71610b88ca82eb 0x3102020c04110a9 0x9c459d8741041e 0x93e1b28a9c841f)) (q (w 0x30aa138c33b16b5 0x2d474e42a1805e 0x161c46542bd86ca 0x21c75042c191a6) (w 0x28ec15e40879caa 0x68c2c58c84857b 0xb2e2348bdc858b 0x26d218dc60f0691)))) (q (q (q (w 0x117c229433d8b5e 0x182c624433f8842 0xd365ec8634868b 0x90a1b3c60108a5) (w 0x67611886cb033a 0xdfa02bc3c500ad 0x90e22b84590a22 0x12e412287510ce1)) (q (w 0x2d121b6c2c90136 0x287a1b8c09b193e 0x1dd20d0c1a10686 0x12fc4c843778832) (w 0xe261bb8944870f 0x15f429c85b71541 0x258433a89670682 0x31742fe862d06be))) (q (q (w 0xe1c49b8d2b08aa 0x196c1c4800d129e 0xe2625f852d07f2 0x15f45f48b0d013d) (w 0x25344a5808f0682 0x2274497886110fe 0x31742f38ced123e 0x182c33a85b719ca)) (q (w 0x24f21cbc65b097e 0xe5c2f38ced0eea 0x12fc30586750832 0x30448643978cb6) (w 0x179c43e863d0c4a 0x7c20c860b0eea 0xe243058675072e 0x61c0bd852d0cb6)))))) (q (q (q (q (q (w 0x12fc29881850302 0x11541af8c128713 0x217c49e8035106e 0x1dd44968c5d10fa) (w 0xe2400783f90cb6 0x14b42988181030a 0x12fc2968419097e 0xd42c3834c873b)) (q (w 0x21fc497894b011e 0x18b41bf439f913a 0xe961d88d2b08aa 0x31741d2839f10c1) (w 0x6041c4800f070e 0x6141ce814d02f6 0x5ee32d84bf0a62 0x5ec0c2c103147d))) (q (q (w 0x12fc298818b0713 0x25346598be8873b 0x16dc62e894b1952 0x254a1cfc6170cea) (w 0x23ec1cf83a58d42 0x252c2c38341103e 0xe7448f892f113a 0x196c64e818b18ba)) (q (w 0xe1c00684bf0a62 0x114c6c2837e873b 0x19ec2fe85e70bc2 0x109451f81230cf2) (w 0x196c29685310762 0x34467439f897e 0x14c40cd839f074f 0x107c1ce838702f6)))) (q (q (q (w 0x21c21d4c4bf0a5a 0x6441c443b7873a 0x282a1c4c4bf0a62 0x24bc01a85870682) (w 0xedc1c488611296 0xea44fe81910546 0x53432d8c5d083e 0x12fc29683f90a62)) (q (w 0xe1e1c3839d001a 0x14c420f83890335 0xe7c0bd84bf0a5a 0x179c302863c8713) (w 0x14b429881230942 0xe5c19486448247 0x19d433c841f0bce 0x48c32d84bf0c16))) (q (q (w 0x253c30586790cea 0x14b4298865b0712 0x10641c3800d097e 0x23ea091c4bf0a5a) (w 0x179c1778645051a 0x243c473894d0b6e 0x17407f8ce50cea 0x31744a7894b0c16)) (q (w 0xe1c091818b030a 0x14b4298865b001a 0x40a02ec17b097e 0x14c451f83890316) (w 0x24f2091c17b097e 0x14b41bb817b801e 0x1064091805d097e 0x233a02ec4bf0a5a))))) (q (q (q (q (w 0x174466800f08be 0x61600788ce8247 0x3402e846b119d 0x3b241d2418b8246) (w 0x247a1bbc123001a 0x18cc25f83770c5e 0x62c091800d0852 0xe1e1a08eb086ef)) (q (w 0x185c46982c1118a 0x232c54c83898c26 0x119c212863110e2 0x1741d783b106ee) (w 0xd32091c18b0246 0x644081418b8066 0x16a1bbca3f030e 0x40c16b812f034a))) (q (q (w 0xebc46b80ad0246 0x28fc32d84bf13fa 0x17422f846b08d2 0x1bba056c37709f2) (w 0x98200fc94f003e 0x2b40c2410389f6 0x8601088ce815b 0x108422f80a91991)) (q (w 0x37741f483b28247 0x48c26582d70322 0x233c466845f1c42 0x2b0410181d6834b) (w 0x2d6a0ebc1a30072 0x27d2101c3510b8e 0x5341a6437784f6 0x2b45f681a4872f)))) (q (q (q (w 0xd045f4439d801e 0x233c13b8a52873f 0xe721d2c39d001a 0x182c1bb43a9874e) (w 0x35ba1bbc3a911ae 0x134c4388bed151a 0xddc015839d0946 0xa9443a43b7874a)) (q (w 0x23aa152c8731106 0xac46e88e3070e 0x271401d8afa870f 0xa941c388d317aa) (w 0x2fb41bb802b073a 0x2fb40d883a5076e 0x9c4758402b873a 0x170430985530af2))) (q (q (w 0xe74015837710e2 0x2152015cbed118a 0xa8c461818b8316 0xddc1ce83a517da) (w 0x6c60c88199029a 0x9c623384fd189d 0x2b40d88b0b0766 0xae1d4802b08ce)) (q (w 0x2b61bb83a501e5 0xae056802b10e1 0x9e40078a53119d 0x18a4530402b8056) (w 0x3ce1f3837e815b 0x335a0d8c34111a5 0x105472b42a38c16 0x13e402e42a5899e))))))) (q (q (q (q (q (q (w 0x17415283b280bb 0x17f41b342a588d6 0x65c58b82a486cf 0x61c64b42a588d6) (w 0x116c1d943778a02 0x22a21c3c46700ba 0x21c4463839d8172 0xac1c38b0b030e)) (q (w 0x34921c3c467054a 0xb1c03943a58592 0x18740538a0280e7 0xbb46ba88da814f) (w 0x1a8446d42c785c2 0x23241878d750753 0xee62348d18876f 0x155a1decb2f119d))) (q (q (w 0xeca1e0c5a30c1a 0x46401043c38982 0xb4c05542498492 0x23241c388d885a7) (w 0x1a7c350869911a2 0xf4e34e88d8878b 0x11c42d783d999da 0x1a3c507830e87bb)) (q (w 0x16bc5ee85ff0c02 0xa041efc4710c46 0xf963088e8687c3 0xf7e1f08a5307bd) (w 0x172c1ef83dd11b5 0x38ec46943dd9192 0x39b43ae87ff16c6 0x231c68d82ed11aa)))) (q (q (q (w 0x11c41468281118a 0x188c30589f91186 0x236c10d88d9040e 0x81e1ee86231192) (w 0x2f7219ec4710679 0x2d8a1efc60d0b52 0x23541ef88d30026 0x231c68d8231057e)) (q (w 0xa3414088c3118a 0xcf446c8471052a 0x23241ee82070216 0x23346678d668027) (w 0x14e42bf81a31d42 0x8cc46188d319b6 0x234a103cd1918ea 0xafc103433d8b56))) (q (q (w 0x231c46c88c50462 0x23245298db907ca 0x4c46584710c46 0xf762b58454840f) (w 0x11c44da85131c92 0xbac04982ce87bf 0x182c4da83df1152 0x4c23888c90cb2)) (q (w 0xa3446282951186 0x8cc1038281118e 0x285c75082ce8127 0xafc1188acf0eb6) (w 0x181c1ee868c85d7 0xbac4548a0f0a26 0xa5446184710c46 0xa04463828d118a))))) (q (q (q (q (w 0x283c3008bdc85d7 0x6fc46943dd88e2 0x2b3c3ad8a171d42 0xafc17583dd1152) (w 0x8cc0db809311b2 0x230c46288c70462 0x81c14a828d0502 0x4e00984711192)) (q (w 0x24e463828114a9 0x29a20dfc0130445 0x221a103c2ed063e 0x88e2388623051a) (w 0x33b467285a3068d 0x23141a282951186 0x6fc46c860b0446 0x4c46d809305da))) (q (q (w 0x32a009c8c908e2 0xc5a049ce6d187e 0xbb404988c301fe 0x1894140826a837f) (w 0x42c4654223918e 0xac43ff86ba85d7 0x39d4103875d0442 0xa5446181a31cda)) (q (w 0x6fe17681bf05d6 0x9541f2800d1b6d 0x4c4678611051a 0x236c0df8222840f) (w 0x231400988cf1192 0x30144b741bf840e 0x12a43df87fd041e 0x230c15387e9096a)))) (q (q (q (w 0x23342be83410016 0xafc0858cdb1196 0x14e4462800f11b2 0x1aea005c61f0cfe) (w 0xafc2dd8a691b32 0x3bc18c88d905c6 0x231417781a30a7a 0xc415f819c81df)) (q (w 0xba41718803018e 0x24c06581e311b2 0x183c1a488cb001e 0x231c0db80ef119a) (w 0x2c14a82811186 0x23240df867f0c3e 0x81c4628013119e 0x235c31080e68017))) (q (q (w 0x341e9403191aa 0x17641be80310127 0x165c46d85730ade 0x2c46a82330c42) (w 0x235c00988cf1192 0x18342d18acc8017 0x4c56983568027 0x168c2ab8553079a)) (q (w 0x187c11340138c1a 0x154c2e088d90026 0x2c469860d0b46 0x21c4005c8d71192) (w 0xc61398a528027 0x1822065c27d14a5 0x14d2073c4210c2a 0x13441e140ef88d6)))))) (q (q (q (q (q (w 0x6fe0078212833b 0x83e4648207919e 0x2b2073c65901cd 0x84c02c822389fe) (w 0x23241078e0111b6 0x9ce1d488c8841f 0x14d429883c90765 0x11ac0ca805d04fb)) (q (w 0x83c2eb8272832b 0x27c4454420f91aa 0x35d44684273919e 0xa362cc83bc8503) (w 0xa5600981bf1191 0x2364158c62901cd 0xb8e35086a711b6 0x15e42c087791195))) (q (q (w 0x233c17188cc85d3 0x65462842ed9192 0x88c50783ed093e 0x60422a86a111b6) (w 0x232423583b70a02 0x65646482dd00b2 0x95c0ca82d90425 0x21c414a88c9119e)) (q (w 0x2a6a111c8c50026 0xd7c0a4856705c2 0x233c45482730a26 0x35d436388d084e7) (w 0x28ec1398131061e 0x233c4118821138a 0xbb446386a711b2 0x127c31a88c9041e)))) (q (q (q (w 0x233c31486590c12 0x232444786a711b2 0x37c35088db1942 0x6dc0ca80f501ca) (w 0x231c46488cf041e 0x37e46280a10102 0x2cb4613815b06fd 0x1aac46882ab09fe)) (q (w 0x11ac02c40e58c52 0x4c42ad80e48263 0xea4464820f119e 0x230c14480f505ba) (w 0x231405088c901be 0x230c144811a8143 0x37e2bc85810b06 0x284072c6170425))) (q (q (w 0x83c46280df1192 0x28407282228143 0x4c46282951192 0x21c4462803110e2) (w 0xc4a018c295119e 0xdd422a850f0a22 0x133c3008cca8143 0x196435588d1166e)) (q (w 0x232435383a911b2 0xc4a06fc8cf08de 0xecc69585090a16 0x9b423780a101be) (w 0xeca050c8cf0c62 0x260a06fc5090a1e 0x26341bf860707da 0xc4c06f813108aa))))) (q (q (q (q (w 0x39610788c90ab6 0x34fc46d8f091e5d 0x9b4214835701ca 0x1fcc0d988d30c62) (w 0x232c2c186351046 0x230c176820f0142 0xea2072c8cf0196 0x236478483cb18b6)) (q (w 0x6cc46980e5060a 0x232c31a88230fe6 0x32c46185830142 0xbb446488cf041e) (w 0x236c14088d88143 0x32e35086a70d56 0x11ac0c084cf0a61 0x1a9c35588d911a2))) (q (q (w 0x22c04e80d281cb 0x144c072408b8462 0x23244678311061e 0x4c14a80310142) (w 0x4e4465403190e2 0x2762ad858102a2 0x1c5c35c8c010355 0xc406540a18e72)) (q (w 0x4c14a88c9119e 0xfbc1fa86968063 0x11bc1bf40cb8c52 0x18a41d98d2b0226) (w 0x32c0a540d381be 0x17461383b28197 0x2364468862908d6 0x1a8435386ab11b6)))) (q (q (q (w 0x4c14a88cf0062 0x33fa009c8711192 0x73c1c988c30046 0xc6200801310e2) (w 0x5fc28880cb1829 0x32e170801310e2 0x156c06580d31829 0x1dac16640cb90e2)) (q (w 0x29fc21784af1b96 0x326c123829f03ea 0x271441586cb0462 0x4a072c6351046) (w 0x26c4478be11b66 0x233c065809d01ca 0x27600983151152 0x1e3c09d8127015d))) (q (q (w 0x11541f7806306fe 0x11ac280814b0292 0x44e116832e8197 0x44c09280750289) (w 0xa4c07680af01e2 0x10a4438801302fe 0x144403140758476 0xcca031c1450292)) (q (w 0x2bc03a8063024a 0x235c149847101da 0xb8406588d1013a 0x22a40bf823b0ab6) (w 0x10a443888cf0026 0x4c6bb8870813b 0x44e2c08c128197 0x190c1c685ab0361)))))))) (q (q (q (q (q (q (w 0x115c46c8601095e 0x44c46b8623110e 0xdfc56c88d10802 0x32c0a1845506be) (w 0x232c2ad8127024a 0x8c21480af1b9e 0x21c40bf828f01e2 0x180438140cb8026)) (q (w 0x236434d88d113ea 0x233c4548623110e 0x31441f781468237 0x1404029412588aa) (w 0x46c46b8125024f 0x32c031830b11b6 0x22a40bf88cf051e 0x2bc42a88710026))) (q (q (w 0x383a031c23b0852 0x4c147806301c6 0x3f435e406390e2 0xd0c1a081ab0e26) (w 0x326c123803103ea 0x44c36587990ac2 0x100441588211052 0x235c46885810c6a)) (q (w 0x3a4238846b0046 0x8c442a80631976 0xa3c6e788cb0376 0x22a40bf88cf1186) (w 0x102018c8710026 0x22c01880670452 0x29c446181bd051e 0x4c438809d1cda)))) (q (q (q (w 0x10611580128063 0x15e431a825f11ad 0x4c147804103be 0x183466b404190e2) (w 0x18d2031c01310e2 0x18c46b40678b06 0x230c17288d300ce 0xc44bf88210082)) (q (w 0xe541bf4031919e 0x30ec07884590a22 0x5fc1498623158e 0x542020c4650842) (w 0x51a031c55b05d2 0xdfc1d883ef020a 0x14441d9408b88a2 0xe543bc409d8a16))) (q (q (w 0x27422a84570116 0x91416488d903d6 0x3b4078888f0102 0x1084009817f1d3e) (w 0x52a057c87108ca 0x90c1bf845107de 0x32e210855b1c72 0x27410f8ac30ab1)) (q (w 0x32c22a850b0a22 0xa3c4618e6d05c2 0x5fc1188619015e 0x4c2ad84650842) (w 0x49c22a409d90e2 0x373c74f82430116 0x234c03d88c3051e 0x1d7c3658a3b013a))))) (q (q (q (q (w 0x5fc31a882b1042 0x32ac46d84650842 0x156c02088d700c6 0xc446688710026) (w 0x223a018c8a9119e 0x3a7c040804199f2 0x21c4009828f1976 0x27635288d08117)) (q (w 0x1ec461808b08ee 0x3c46c88710462 0x208451d882b0d96 0x102045c0630c6a) (w 0x5da020c08101f2 0x230c0118e6d018a 0x234423b8cbb01d6 0x5fc11d82df0d4a))) (q (q (w 0x104399875f0026 0x18c31a882b0d96 0x21c4118842911b2 0xcec59f88ca815f) (w 0x3ac22081750046 0x2bc04e8477099a 0x1e6404588d30082 0x18d441588290d96)) (q (w 0x8c4007806311b2 0x4c43888a902fe 0x3c46c408b8852 0x291c46d80af8d36) (w 0x4c149847d0c1e 0x39b446140c590e2 0x1d3417081db12fe 0xb7c02083330672)))) (q (q (q (w 0x23441248ce111b2 0x3a7c07680f1018a 0x22c46b829308fa 0x22a40bf82310476) (w 0x22e214801310e2 0x3162d882370025 0x236a065c08b0061 0xa9c34d88d3007e)) (q (w 0x12bc32284851196 0x4c4388ce111a2 0x236a01fc00d11b2 0x12bc34d82a7061a) (w 0x36a071c00d11b2 0x3d64217807505c2 0x20402681a10d72 0x23646688483132e))) (q (q (w 0x6dc11880cf001a 0x230c01f8579018e 0x21c445480cb119a 0xc446583650026) (w 0x13407188d0809b 0x32c46688c31196 0x230c01f85af0062 0x31401880cb119a)) (q (w 0x1362c182e6807f 0x4c00085790b02 0x235c149803e80eb 0xc406588cd00ea) (w 0x3462018c01310e2 0x21c423880130526 0xfe01880cd119e 0x3164388cd70025)))))) (q (q (q (w 0xc640d982f303e1 0x234c17785bb05d6 0xfc46180c50c1a 0x188c238888711b2) (w 0xa4c01880cd119e 0x233a01fc8710026 0x183c06280c7819a 0xfe018803f119a)) (q (w 0x1ec062c1c51185 0x21c44658cc111a6 0xcfa065c0630026 0x65c27f8b1706fe) (w 0x4c04e862908ca 0x39c46c88710ab6 0x28ec06583850c52 0x18c31a882b1042))) (q (q (w 0x18a407388d90082 0x18d441586cb0462 0x233443880c700c6 0x236415280528083) (w 0x236c43880130d32 0xc4020c0c70082 0x3372029c03f11ae 0x236c09c80d301be)) (q (w 0x1ec17082f911a6 0x20843af8a3b1cda 0x230c03385831056 0x156c0098871042e) (w 0x14c03a88cf0062 0x31c03f11ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,4612235516961259692061),(2,1108013067185864904),(3,220453289377796),(5,12886155384),(6,16979255381),(7,2072663),(8,7121262956101197553689),(9,1572888),(10,6678482520200327110708),(11,18135842811238431282331656),(12,1144052852273913953),(13,15348159483824466067464),(14,1121520015763767465),(15,1139547061610004600),(16,16980295892),(18,76473155304808919596728533),(20,761165517469425716),(21,139103321989303),(22,1013431976446140561),(24,3800380590195229311000),(29,1032518465439133596883513319444),(30,10201260063),(31,9186942462353620770840),(32,36573806450954325528403992),(33,140200685805622),(38,70124818525854230204973080),(40,16980443365),(41,3800407624437511659544),(42,15571148926),(43,9887945740058032709636),(44,15033376833),(46,1139534415481471191),(47,1139547610426384585),(48,1135044010798203004),(49,7416055031277503815704),(51,206716307038249),(52,1139547608412856503),(54,12214525977),(55,1842018978516606982),(56,257511174986999933356833144849),(57,11363757328498919055401),(58,544992185599827992),(61,1072164276719381520996012302377),(62,1121530463137570985),(63,8302025742199268319385),(66,1121531562515243209),(67,762601591532319595810621988870),(68,1148557009912176828),(69,64379100315601595428749336),(73,69824827531329),(75,9335043411976606220476),(76,11400574282943886073892),(78,15033409657),(79,10330505479785952739345),(80,59485407237970206379038047474802638852),(82,8302034753247149400265),(83,8302025743299115393181),(86,1148557009174118615),(87,8523620439),(88,119996218156261733401092121),(91,1144019870682980406),(95,1052373858783932617113202999337),(98,106113140326440),(99,14361747487),(104,68727597744228),(105,9408875423717492621465),(111,140202699579596),(112,16980435173),(113,616549753952287826024283578409),(114,20106683047031692524405097014416023572),(119,8302034750498034417817),(121,126457864585415),(122,134153036562484),(123,626472924624391943853216170169),(125,108202919607636518030991401),(127,136904298537113),(128,66499000473372251483439244),(129,9408965501208470495415),(132,959372836119945369),(133,136902688047257),(134,30527775260712291088408584),(135,139101174472756),(136,1121523865664954521),(137,4464575980584695283720),(138,1860055372157902903),(139,1878056576125411401),(140,1139547610023649464),(143,1099005867796889800),(144,703187724824897537175839735820),(145,76472860093849494552281240),(149,15385147559110408626202),(150,1008906378532282393),(153,85772108210197),(154,1071980419862626473),(156,15369609417),(159,10330613552982870097937),(160,1121530462130938039),(168,126459139006569),(169,16912474209),(170,136904701681880),(172,1013431975439237273),(177,84931023793077510927097876),(178,13134545706772720951337),(182,127556302217369),(183,1139534415078629529),(184,1148541614802854033),(185,9408965514402811355295),(187,89464975227449398050234376),(189,139102583947348),(190,9372067509458068029464),(194,2072790),(197,43525794086589391383502868),(206,123709890871453),(207,75264118773201901591314632),(210,626465669999405451821728841812),(214,1139540462392582301),(217,107598198429891477224464425),(220,139103052660764),(223,8120885313),(224,1044941227764023320),(225,1121496371229933622),(226,106114214731848),(228,1062973220607885481),(229,126034981293335217824931860),(230,136904298930200),(231,99135754568056224505733137),(235,732891939054826197901163962393),(241,255046176679795866753950859272),(243,127555160875089),(244,12885942369),(246,139101174407337),(247,19647000085756718019190792),(251,135805257162948),(252,1144037459043811393),(253,139104932601908),(254,1139548158973976733),(256,125358352957637),(257,139103590523081),(258,136904768495785),(259,14362288193),(260,1121530463137734857),(261,16711999614),(262,732891939054826197901231071257),(263,12885893222),(264,12544240888116389650452),(265,16912425025),(266,9187518985782784958528),(269,12885942397),(270,17114652901),(275,17046675521),(281,17114800230),(282,11437553313092724973609),(283,127556302340265),(284,8456552548),(286,1121520017173192864),(287,900806792731754521),(288,100066162040857),(292,139104932864184),(295,812120101642940573180854870041),(297,136902151176361),(300,819747496996962329),(302,16711688361),(304,1148555358832697527),(306,123709689569486),(308,626466576952128180762137075897),(312,1013428127551529120),(318,8302034752147839107232),(321,5132053813380117626610517177598140),(326,15503794262),(336,99135754586070623149301765),(337,1139547609352380569),(338,1139534415212847257),(339,31133566511758590756855849),(340,5132053812473091184469174161711273),(341,16980418729),(342,139104932913336),(344,140204712845525),(345,567642167764628043597491691458048284762148),(346,1337602078234935316),(348,6287861431433450082987026082316294),(349,1121530462130856105),(350,562163752206666397268494633638829773340676),(352,125357748330601),(354,30528992889953937791459348),(355,9335065929415054057527),(357,9408961008055076266199),(359,16712015972),(360,1139531116745236676),(361,7822288785896929165461),(369,118211795165249),(370,11474338740137988890665),(374,105561237143636),(375,3984960646211910934569),(376,1139547061609234532),(379,139103656943721),(381,10603913241),(382,69277353582665),(383,1139538263033880752),(384,4464580474287509905446),(385,869299739899117598),(386,12885926009),(390,140204444156004),(396,3800484176835083935785),(397,136905708183753),(398,17113284662),(400,9408884432565880561840),(405,1148555359436939483),(408,16711614647),(414,136904835407972),(415,9076811516241478590662),(421,25390246441303524251942918),(422,4464580457792821952520),(432,1121531560098979999),(435,1103503968993730758),(438,37783433354946639397535773),(440,4612068857384620408861),(441,8412530502476195242009),(443,1013428127148810399),(451,1139534415212912833),(452,76473597896007864612888601),(459,5940396584465669980168),(461,8302003217603390636168),(462,10603651097),(463,107598382910852910686052425),(466,11363757329598631878681),(467,16980295765),(468,17046642753),(469,224306412503116),(476,1121520016703291561),(478,127558852616278),(480,16711983300),(482,118210989908089),(489,16912474177),(492,9187523502582591905857),(544,990910679573102740),(554,122060287959238),(557,123709488226505),(587,1270082716897075218),(698,1108013067185873103),(699,130857387614406),(802,136904768684216),(829,139104060407996),(841,140203706269886),(857,213856219611140),(858,207264116547604),(863,222652312633348),(865,224851335888900),(868,3514653),(869,3547445),(891,3514649),(892,3547417),(897,1121520016703504543),(918,1026907583170404377),(921,3547433),(943,3547447),(972,3514697),(973,139101979713693),(980,3542180230654153293840),(1012,126034354072493372836585513),(1017,3416421),(1018,3481957),(1023,3481959),(1024,108504818881517118028062745),(1037,4464580473187864035348),(1043,544994935452770340),(1046,8302007721203017785480),(1052,3416445),(1054,7121298999747529662621),(1057,1148541614803321039),(1114,1098984424299995164),(1196,977347096280104984),(1209,11363577188362450542617),(1211,1098984424098472089),(1212,9408812373322977894598),(1213,3383639),(1218,140203706269907),(1220,1148557009912430812),(1223,11363464594523139842073),(1231,13208364209916567396422),(1239,1148557007965921461),(1242,1148557009912398040),(1243,1121531562716569813),(1245,1121530463137759433),(1250,3416405),(1256,73752777004220180550230217),(1263,136903694819512),(1265,8117540287063462060180),(1270,1387138925356941332),(1271,136905774579798),(1273,139103590645948),(1274,1121530462735098040),(1280,9002979499001624690836),(1291,3416373),(1301,3514709),(1302,1121531562716209321),(1308,3579051193653321211912),(1309,3383655),(1310,2941285),(1313,9335065933273479381197),(1314,17114267831),(1315,1148554810553467064),(1316,1139548159779184797),(1317,139654017630407),(1318,1071984268623323333),(1319,8302007725051375820960),(1321,14429913271),(1322,14429913142),(1330,2140029502323630850052),(1332,1387141674270367780),(1336,1396149973036736550),(1338,117110136283164),(1341,1139545962031309010),(1345,136904768676053),(1346,9298230997419579539660),(1347,869298094524858513),(1348,1144030861974052948),(1353,1144006672718241832),(1359,139104597377253),(1361,31133566403654604560826376),(1362,11363577184513824161817),(1363,1878056575655550996),(1365,574473094970082798742581878982),(1367,136904768413877),(1369,15975263202941212065817),(1370,154487558414356),(1372,9187442420738211446838),(1376,89464237222577360865640456),(1385,1121531562716471449),(1386,134155989721293),(1390,9002984003701568995476),(1391,31131979875570177766735876),(1392,1337586683192967176),(1395,136905708314808),(1396,869299194036486289),(1400,136905574113464),(1401,1121520016703291573),(1402,9408965512753745420478),(1407,8560302678878136598664),(1408,136904298799288),(1409,1013431976446263389),(1410,136904701575352),(1412,8302025743848334500000),(1413,9335065929974206242976),(1419,1013428677844263072),(1421,1148553157863211191),(1422,140200686059703),(1428,1071982620496699568),(1432,127008962699462),(1435,1148541614534877394),(1436,13208413748962578186278),(1441,1139534415213011092),(1451,140200686051509),(1454,14161526967),(1455,1148557009710989502),(1456,8228216240753963761694),(1463,123622995615113317506555912),(1466,186926976639044),(1469,9408974512256620175567),(1472,1148557007630377119),(1473,139102516584605),(1474,108202698242201285109932073),(1475,9408812373322977894601),(1476,1139528917520589001),(1483,4462664967283387205360403575185556),(1488,2361444477154332344336),(1497,11437229051170506792998),(1498,1878069770868924493),(1500,1612345848116297735),(1503,139101174407316),(1515,28723585128),(1517,179776191578188),(1518,1148554810553598168),(1520,16912425057),(1523,15503909065),(1532,140203236507838),(1535,140203236450505),(1537,9003002018100078477460),(1542,881451090740431394915691765796),(1546,17046642785),(1547,130307430351045),(1552,138551350992993),(1554,130306960736462),(1558,89464348038150891455676424),(1559,13208332683068297371689),(1561,73752887684684622807498900),(1564,1148554808607285455),(1566,17114800359),(1569,1148538315999994054),(1574,136903493492920),(1577,126458804224199),(1578,9187451443338951557268),(1583,99135754586077220420763656),(1586,1044961021591658672),(1587,9408960999808268959897),(1588,1139547609419669688),(1589,4464575992129231691817),(1594,140204444524728),(1595,1121530463137865912),(1599,1139547611433074872),(1601,1121522215726686392),(1605,1139540463198052540),(1606,1062977070509400240),(1608,12544240884268099248148),(1609,1013430876867518665),(1611,1013431976379097248),(1613,1387141674270367764),(1614,8302034753247350628505),(1617,1013431976714756297),(1618,1013431976714305681),(1620,140204511650014),(1622,140202833731774),(1626,1139540462862344349),(1636,9335065929974743187604),(1638,1139548161054449757),(1641,1148554810553467081),(1642,4501446939737518915604),(1645,1121531561441165465),(1648,1121523865665151129),(1650,136905574113496),(1652,1121531563521908952),(1653,1121530463204868311),(1654,1139547610493419735),(1655,1121530463204942039),(1656,1013430876934611104),(1658,1531270607113986073),(1659,139104127353029),(1662,206716306792489),(1664,62871263855890825760325768),(1666,1148541614467653792),(1668,9408852908468268695711),(1671,206716307021865),(1676,136903694680233),(1677,136904701567177),(1683,70126147119328882568274118),(1685,1108007568822436055),(1689,117110337872025),(1696,1139544858291314836),(1699,591805464962424588981524570308),(1700,1071984270166835400),(1703,1121515067961434281),(1705,1842018980395655174),(1711,136904701386933),(1712,1121531563521540265),(1714,9408961008054606168217),(1715,107598235323386772274618404),(1718,127008962699465),(1720,10330361346455935025169),(1725,140204712976574),(1726,136903627546777),(1729,1531292599292960788),(1730,1071984270166859976),(1732,1013427027637182621),(1733,1148554809748136137),(1739,9261364524271848161428),(1743,1013430876733251744),(1745,136903627808937),(1753,139101979811997),(1757,1148554809747972277),(1763,15503655095),(1764,16980582629),(1765,1837521980522930254),(1766,76469022657601429519638569),(1767,7933005276386621128857),(1774,139101979844796),(1777,136905573720233),(1778,257522057164172478927826354196),(1780,1396149423549374502),(1784,1013431976714739913),(1790,1531292598890307652),(1798,17046675577),(1799,106115221495944),(1801,139654889152609),(1802,117110941851801),(1803,1144037459044016224),(1804,1135030259923492960),(1808,1139534415213011140),(1813,36573991008492343938850836),(1814,8523409190730717511876),(1820,15369674953),(1834,11363649242107862130708),(1843,89464348029142593159110664),(1846,11437445230550093045801),(1848,89767428043307229095829545),(1850,38387195256937462955900969),(1851,8302025743848535761041),(1860,31131795439656287464644612),(1861,129757943210197),(1865,1148555359033942175),(1868,8301994210404135673992),(1872,11363649245956354228265),(1873,1531279404348022804),(1875,15385039467770274029593),(1876,68010194889106355112902815),(1880,4464580486932766040089),(1881,99135754491495030840434713),(1883,20737630312),(1885,1071986468787191953),(1889,139104060506341),(1909,93091900287288364071419924),(1924,16980418756),(1928,93091014645392451370721300),(1934,1148541615004565708),(1943,16912474233),(1952,16979361861),(1964,1783494178157273166),(1967,17114259520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1885349 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c2ed837f08b9 0x32e31486910d26 0xeac6d9812b11b1 0x26c6a9888f1b96) (w 0x37c46883b501ca 0x4dc09e80cb09fe 0x208c2ad83150192 0xb8446585810c6a)) (q (w 0xc400982f911b6 0x18c0298075119e 0x16fa04dc03f11ae 0x28435f8809022a) (w 0xe4c1dd81a70352 0x14e41a0839f1ace 0x169c0ee88d30046 0x6ec14782370456))) (q (q (w 0x29c446180c30192 0x4c438809b1cda 0x20ac3af80530062 0x208451d88230fe6) (w 0x160431a88290f32 0xfc46b80631196 0x4c2bc804c8063 0x132420483b2807f)) (q (w 0x1362988535097a 0xecc029c4c91611 0x136026850309f6 0x232c031c2930215) (w 0x4c13c83308137 0x3832050c871118e 0x3c46c80c38086 0x4c13c8a53119e)))) (q (q (q (w 0x3cba064c871118e 0x32446b40db801e 0x36c46b40c98142 0x236c52988cf0142) (w 0xc4463804304f2 0x137a018c01310e2 0x3cc621836712ee 0x13fc29a85310792)) (q (w 0xa14699846b032e 0xe1404e88710026 0x3412072c8d9118a 0x232c5f088d1032e) (w 0x236434c88db01ca 0x233403a88cf0ab6 0x21c400982851a66 0x3d2073c031118a))) (q (q (w 0x3a646282d50c2e 0x39c075c06311ad 0xc4462828501d2 0xb3a076c8710026) (w 0x230c07688cb054e 0x35f42bc88cf0052 0x233445a84b919c2 0x235c30888d91a66)) (q (w 0x231414280e901ce 0x3b643880130062 0x233c01480e31185 0x236c6dd8d7d0af2) (w 0x235c69988cd02a6 0x4c14280e901ce 0x234401888c510e2 0x39c46b809b01da))))) (q (q (q (q (w 0xc4462828501d2 0x21c2014c01310e2 0xc6465801300c6 0xc4031c69f11ad) (w 0x4c0748be08063 0x373c19381dc81c7 0xb8473688c3008e 0x234a023c01310e2)) (q (w 0x71410188c300f6 0x28ec0238b5f01be 0x18a441588210ebe 0x236400788cf0c6a) (w 0x232c01f80e30d4a 0x21c401888db0086 0x21c446580eb0026 0x28f40d940318026))) (q (q (w 0xa41868047985e 0x336c46680430062 0x38e00988710c3e 0x4c07182531185) (w 0xb840c98ae881c7 0x230c01b8e6d10aa 0x20ac011875f1c1e 0x235c2c086350226)) (q (w 0xc41b183fb01c6 0x4c43880430052 0x39e03a88ce81c7 0x234a072c55b01ca) (w 0x35f44678c75054e 0x12bc01880e511ae 0x233400980e911b2 0x21c407188c51a66)))) (q (q (q (w 0x15e400a88ce81d7 0x4c4388dbb1afa 0x39446b4015918a 0x233407588c3002a) (w 0x38c46280e91a66 0x56018801310e2 0xa8c4674031982a 0x21c434d88d9001e)) (q (w 0x236c01888d70026 0xdc42a4015802a 0x86411681b703aa 0xb8407f83371186) (w 0x1ffc39988470d16 0x33842bc81971006 0xa42e6801310e2 0x234412488d90c96))) (q (q (w 0xcf44614031802a 0x38e2bc80fb133e 0x13842788455119d 0x338401880e281cb) (w 0x3942e683630026 0x156c1ea838506fe 0xa400a88d10906 0x3fc461403190e2)) (q (w 0x234c46688c5008e 0x3594633860f0c22 0x284014803111b6 0xc600a88d110e2) (w 0x23440188b011195 0xf144674031802a 0x11e2e680fb06d6 0x18d44108a3b018a)))))) (q (q (q (q (q (w 0x21c400980290192 0xc446b803f1196 0x233c27f8158807f 0x236c02688cd00ea) (w 0x65c4658481007e 0x21c4009801511a2 0x9f201fc03111ae 0x13623584ff1886)) (q (w 0x34cc46280410115 0x1344678075119a 0x5446881970086 0xc446b88710026) (w 0xf5401f838506fe 0x3cba01fc55b0052 0x236c06d88cf054a 0x234401888d7007e))) (q (q (w 0x560098871002a 0x3ec02383631195 0x173431a88211476 0x160c13c88c70052) (w 0xa4c46b828f1186 0xc64388013002a 0x38e406980e71199 0x28ec61788d30272)) (q (w 0xa41ea855b1042 0xa4c46b828f1186 0x4c00a8279118e 0x232c01888db10e2) (w 0xa3c46185830c6a 0x4c00a829311ae 0x170c2f7403f90e2 0x2154069822d082e)))) (q (q (q (w 0xe442278037119e 0x234c2e583db07c6 0x28ec3cc8c2f0ad2 0x19c410882912f6) (w 0xc446d803f06c6 0x230c46381b70b06 0xa4c147827911ae 0x156c01483d5002a)) (q (w 0x3ba00ac01310e2 0x9e4529402989fe 0x231453a82568063 0x18241d8865e807f) (w 0x1062108623033e 0x2312021c0951d45 0x20404a81331a82 0x2f6c1b7404781aa))) (q (q (w 0x1d630b88c4809b 0x3a2023c095008e 0x1d4a045c8c5050a 0x286118874d017e) (w 0x299205fc2910039 0x6d415b80910106 0x2b045348e5500e6 0x68c39986cb03ae)) (q (w 0x1102039c2310072 0x13e432f4083899a 0x188c21086090082 0xafc161803e8083) (w 0x12f4298403f855e 0x59c6b8409189f2 0x29e26680a6818b 0x32626484bd0765))))) (q (q (q (q (w 0x19ec2ac84cf06ad 0xc1c13640d38c26 0x11a422940db8c62 0x140445440e38c46) (w 0x39e2318c5481cb 0x38a075c61d087d 0x133421f40e389fe 0x11e421f40ed8c1e)) (q (w 0x3c623a8a4681df 0x39da041c4770105 0xb241b840f5883e 0xbc01382bc81f3) (w 0x3c354896c81f7 0x4163078ce481fb 0x5a085c15f03dd 0x2b9a00bc16b057e))) (q (q (w 0x39a089c62504f6 0x3adc4f640e78842 0x46e01c8c2c822b 0x3792092c0390699) (w 0x132467841278a72 0x234164824a8257 0x49e0d181268263 0x38b209bc4f91a55)) (q (w 0x28c041413b86f2 0x3e42fb80028107 0x11b42d78cec8007 0x50e30582f0827b) (w 0x5161658601166d 0xdfa0a3c5a91a4d 0x18e41b38ca916f6 0xe451c41498bfe)))) (q (q (q (w 0x1be037809e8297 0x2a1a04fc41705fd 0x20042b34153831a 0x14da0adc5390b0a) (w 0x18340a44167831e 0x1834674414999de 0x5fe234862302eb 0x8220c0c5dd0bd9)) (q (w 0x183463b418f8c1e 0x6862098c64832b 0x25e20d3c62d0ae9 0x143c05641a9930a) (w 0x163c0d340ad8bb6 0x6c61168eba8357 0x3ba080c4c50201 0x383446b40ef8c1e))) (q (q (w 0x6d607088d88367 0x23420ddc69911ad 0x109453d41bd8d36 0x21f4006887e838b) (w 0x21541168d0083ab 0xe2c011803707f2 0x343c414879918be 0x232c46180650682)) (q (w 0x15e42cd835f06f6 0x1542eb857717fe 0x21c400a88d50472 0xc2c45480b90cfe) (w 0x15201bc309118e 0x135c5cb40658b32 0x115c44780df0312 0x236404082af0592))))))) (q (q (q (q (q (q (w 0xac423289ed14d2 0x233c0d186cb0842 0x18d406688c31056 0x15403285790b36) (w 0x235411c88c50c4e 0x2e443880151c2a 0xc2c454867f119a 0x31a066c309118e)) (q (w 0xc2c45480cd006e 0x231201bc309118e 0xfc15f80c78c3a 0x23241718206807f) (w 0x176c1ba81a8819b 0x13fc233852d033a 0x169476140df8832 0x333421741898b82))) (q (q (w 0x3446781c50766 0x13fc2338b02833b 0x1aac468842f0832 0xbdc31a8823138a) (w 0x23640068047119e 0x19406688cd060a 0x33600988c90cfe 0x11c46583890339)) (q (w 0x15e402a82f6833b 0x6744e288230c6a 0x18a415880ad119a 0x19fc32c800f119e) (w 0x23240668213033b 0x83c00540cd8026 0x7e305801e8353 0x1f20e0c1c10025)))) (q (q (q (w 0x182c672407d8c16 0x15e0ff805683af 0x3f2005c2ed0015 0xa1c57940fd8d46) (w 0x29626480a483b7 0xa20eec47313a1 0x19740814029832e 0x7ae31283608207)) (q (w 0x682076c47501d9 0x11e40a341a18b4a 0x4ee233813a828f 0x93a012c4c30049) (w 0x161408d41ef8b0a 0x49e2bf81268237 0x102038c22500e1 0x15fc03d40418c1e))) (q (q (w 0x34e64580d280f7 0xe0207dc03901f5 0x3479741f1966e 0x5660cb815883eb) (w 0x1920ffc00d11b1 0x1974195420383ea 0x7d60fa88da840f 0xc1427d815910e1)) (q (w 0x3446c81f50182 0x40c0664159918e 0x684190815903ea 0x56646d80010af2) (w 0x5640ff822b0609 0x5660ff86991186 0x40ac858311a9 0xdc06641598406))))) (q (q (q (q (w 0x5640a880008343 0x7d65268a8482b3 0x34797806502b1 0x56617e88ca80cb) (w 0x236403280010d32 0x7ac4894203801a 0x82605d80c11176 0xbc01380b30d85)) (q (w 0x2ecc0e8402796de 0x746164898e805f 0x83e0d180a114d1 0x72210bc00f11e1) (w 0x3a640a381d90b92 0x181430781dd0832 0x33ba0a3c5b1136e 0x11a40a241dd8b5e))) (q (q (w 0x87e2d88cee828b 0x14c2111c58b1ccd 0xf2c5554225899a 0xd4c1e042298732) (w 0x1eec2fc8ab28487 0x2540d18043058a 0x17c42a785c88087 0x2a9c37942458bde)) (q (w 0x57e01c815f01ba 0x91e25484b50f51 0x2c2124c6a911b1 0x7640e440b182ae) (w 0x55e1e583d115fe 0xba127c1871b3d 0xbe0d7875f0e66 0x6be30a8d9703f9)))) (q (q (q (w 0x24ba048c45f0121 0x11e41694253801e 0x232c128825513be 0x9464628611050e) (w 0x28472a42578136 0xcc5d040a18462 0x9b62d7820484bf 0x233c0608331118d)) (q (w 0x233a139c9df08da 0x9f613d827980da 0x9ca057c0af1279 0x3044a9427d84fa) (w 0x822142c9190503 0x3c48b42898486 0x85e34d8216852b 0x7cc11a8de904bd))) (q (q (w 0x39c4172820f03a6 0x68c2bf82ef1cea 0x25405041f3836e 0x251c48c8965041f) (w 0x234c10788c6846b 0x16bc0ba8a83119a 0x9ec107c46d0c46 0x28ac6c1425f84e6)) (q (w 0x2541188e550eaa 0x250c48a895f12d2 0x5d4541813d04be 0x188c2d7846d1a36) (w 0x5ca12fc27304f6 0x22ac54981738a26 0x237c14fc8f10172 0x4f431e85ff04be)))))) (q (q (q (q (q (w 0x9ec13e862308da 0x95c2d7826d04e6 0x24d40f9893284bf 0x232a139c5970b46) (w 0x30e40cf425f84be 0x9cc05c893b16c2 0x33942d8890b11c6 0x24bc3078a830282)) (q (w 0x67e12b8315125a 0x183c4a18d1b1279 0x18f4311894c84e7 0x239a139c2731376) (w 0x21c213ec8e51506 0x27ba12fc09b04be 0xa02151c0850182 0x8a411e8c53187a))) (q (q (w 0x16bc20c85370546 0x23cc11a896a8503 0x8a4140837909fe 0x106411e85370546) (w 0x2552114c5af04b6 0x2540ba89570142 0x24fc474861f187a 0x8a6136822912ba)) (q (w 0x232c114847f11a1 0x3040cf422990e2 0x10a4438893108ea 0x26c12b825f0452) (w 0x362c5418284833f 0x96c114819f0b5e 0x26c12b825f10e2 0x187c13d8b1a833f)))) (q (q (q (w 0x9ec5804229918e 0x232c114895d1232 0x23420cfc25f033e 0x97c463827b1602) (w 0x95e06088ce8453 0x9c468d8c250301 0x8f429b849b04ae 0x16bc33f847f0832)) (q (w 0x7cc68d895684db 0xc54311817512aa 0x3044a4417591d2 0x9b4468417582ea) (w 0x26c12f88710452 0xe9a0cfc8cb033e 0x3044a64229827a 0x2ae212fc13d05de))) (q (q (w 0x4f418a825f001e 0x97c144894a84bf 0x97e09e818f189a 0x97c474821704f9) (w 0x19dc33c85b70996 0x362c1948603050a 0x8a40bd8c4d0636 0x1a4305813d0b5e)) (q (w 0x96447340698312 0x4fc0c1885882f7 0x360c3dd86f90482 0x233410bc0950182) (w 0x44c096831b0226 0x25455a412d810a 0x21840c188b68453 0x12bc114813f0172))))) (q (q (q (q (w 0x243c49e8949012a 0x11b446c817b025a 0x16bc18d80850c7a 0xdb2096c1130c1a) (w 0x644646889d0b6e 0x8c4325869b1292 0x16bc487893d13de 0x85c54442298c46)) (q (w 0x5ec30f82290022 0x4b4311824311b2 0x251a096c113065a 0x67c0088217015e) (w 0x8a634d8948815f 0x23640bd80af13de 0x2c0431f8c751906 0x44c306812d189a))) (q (q (w 0x67c46580690b5e 0x22dc0c38228815f 0x30f44a9412d8172 0x254050894d025a) (w 0x286487894b127a 0x232c03488d90182 0x42096c19f015e 0x284096890d042e)) (q (w 0x67c465806911b2 0x2640984011815e 0x64464688950b6e 0x83c48a40998346) (w 0x219c0c188bc8143 0x1d5437b813f0172 0x9cc4af80951caa 0x16bc68d844b041e)))) (q (q (q (w 0x22f2096c23108da 0x4c64ab81870172 0x2e464681731171 0xbbc0f985b7046a) (w 0x188c31e85ff062a 0x1cb20b9c46d0b5e 0x4c40b98955030e 0x346c4ef832d025a)) (q (w 0x4468d80a108da 0x46057819f1196 0x188c31e85ff053d 0x23ca050c46d0b5e) (w 0x16dc1b6864b15ea 0x23a40c88c8d1122 0x17fc19683250142 0x188c236863d13be))) (q (q (w 0x8c447888e50b5e 0x1a400888df02f6 0xcc2008c19f1196 0x2442008c01104f6) (w 0x4b634d80a182ea 0x258c4b481f3122d 0x61c050413191e2 0x7cc05c88bd0d36)) (q (w 0x8244a540a1862a 0x362c14284790142 0x313413d8a83031e 0x26409640a18b5e) (w 0x11e40508913122a 0x63c6c58285065a 0x16bc626827b1506 0x9ec142813102f6)))))))) (q (q (q (q (q (q (q (w 0x31340c78d8b1506 0xc5403480af0022 0x81446585af033e 0x26c43888cb0b5e) (w 0x74a008c09b04a2 0x1b2c15c89ed01b2 0x2cc05e875f0e66 0x18d4180882b05ea)) (q (w 0x6441124069836e 0x26e26489e28133 0x294a050c26f1189 0xf442e440af84de) (w 0x14d424d8536825b 0x5ce04a86b48263 0x1964668065119d 0xc240818cad0765))) (q (q (w 0x5ee70688d882eb 0xeca0bac1750056 0x4dc1d941318262 0x60e27f8e0c826f) (w 0x6440cc81330315 0x325a0c5c871029a 0x230c2c4818b0306 0x8da09cc13911a6)) (q (w 0x2a20c5c2770b66 0x13241a7844101d6 0x4e446684211b12 0xac01888d90316) (w 0x11cc04d40eb88ce 0x14645ab80a88137 0x14c04d824f032e 0x11cc6c480a50992)))) (q (q (q (w 0xeb41d780eb00ca 0x2f82029c8cb02ea 0x1a7c70c4065801a 0x64468409b80a6) (w 0x9bc04d8b1d00a6 0x231413780e9118a 0x26e60a88d08033 0x26a052c00f1295)) (q (w 0x3724494405380a6 0x231c0ca827b042a 0x1a8c6e480608137 0x2482030c09b0d52) (w 0xe4085409b83f2 0x11fc234800481d3 0x44c04d85910c42 0x5546e488d9187a))) (q (q (w 0x502030c061118e 0xaca04dc4750c1e 0x15c2075c1a3142e 0xdcc462410b87e2) (w 0xa5c02180108273 0x237c46281c710ee 0x9aa0bac291050e 0x86c46c418b8c42)) (q (w 0x10c465805f031f 0x230c4698055119a 0x62c13d827f0026 0x26dc0308aaf118a) (w 0x231c31088d10b2e 0x156c0e1869b00ab 0x2da0c5c29500bf 0x1544898175187a))))) (q (q (q (q (w 0x18842cb8c7f00c2 0x243c231890d08e2 0x17c48b81d70316 0x17c13f8dc680bf) (w 0x5d634d88da816f 0x15602a818b987a 0x230a0cac60b11b2 0x4c46981998086)) (q (w 0x654578827b016e 0x165c02f8aaf118a 0x339423188cd00c2 0x24e202fc8cb032a) (w 0x17c002406184a6 0x236202fc5970c42 0x339402f846d030a 0x339202ac055032a))) (q (q (w 0x164408f405f8c22 0x47e2698166816f 0x420b3ca2d1189 0x118c6724195870a) (w 0x1084231843e833f 0x30f411341c38c1e 0x7ce0c588d883a7 0x23620fcc59f0409)) (q (w 0xa4c5824209855a 0x4c46881cd10e2 0x83e0e988d8839b 0x21a02fc05f1189) (w 0x8c4365802f019e 0x5d4494402f8346 0x21e23881d7187a 0x21c48f800d03e5)))) (q (q (q (w 0x2b4c48e4087839a 0x21e2cb8621010e 0x21e04382930411 0x21c4043818b0399) (w 0x21c18a8012810f 0x33e047815e810f 0x57e48e800d123d 0x23420c5c1d31191)) (q (w 0x236400788cf08d2 0x23146af805f0316 0x62e6af88c480bf 0x82c0c581e900bd) (w 0x18423f894880bf 0x246a030c00f0cc2 0x24c410580110d46 0x247a0c5c46908da))) (q (q (w 0x62c03086a30022 0x2332030c00f0416 0x234a0c5c18508c6 0x62c030819901c2) (w 0x18603e805f010e 0x11a403081e911a1 0x8cc46d4061830a 0x3952030c55b00c2)) (q (w 0x2b043958a1701ae 0x75a03ec0390462 0x35e46c806180c2 0x247a0c5c061041d) (w 0x1540c581998182 0x62e0ca8d1b010e 0x15c01a80111235 0x1b5424b86710d52)))))) (q (q (q (q (q (w 0x2400386b30dfe 0x47405c80b3017a 0x1b2441f80dd0242 0x12cc3aa86cb0dee) (w 0x15411881d10592 0x58402f808d0316 0x3e44664007810e 0x17c118806111b2)) (q (w 0xd6082800980aa 0xd423a84631291 0x1c4a840358012 0x183c0cf803500c2) (w 0x183c0cf40078012 0x30f40ba80d68013 0x17c02188d2806b 0x7e400888c3010e))) (q (q (w 0x10a40c580b680ab 0x55202ac0550c1a 0x24fa02bc8d108d2 0x14da004c0550012) (w 0x108426680ed0402 0x64446684690316 0x17c082889a80bf 0x15402b800908d2)) (q (w 0x24030818e8013 0x233c00380350416 0x2610c8222800f 0x112c0c586210009) (w 0x2322002c597000e 0x4b464640078022 0x53417083230432 0x198411e852d0d22)))) (q (q (q (w 0x21451688c5057e 0x2f742ff84190c3e 0x2e445b403588fe 0x52202ac4ff0a0e) (w 0x15401a892f08d2 0xafc4b98a170eee 0x23140608661000e 0x24ba003c61f145a)) (q (w 0x182c4da8cef08fe 0x236400388cc806b 0x187c4db80c1006a 0x1e0e0827f118e) (w 0x3044858e93047d 0x35844ac892f0bfe 0x1c1dc8d19003a 0x16c430f851b0c66))) (q (q (w 0x7614588c4800f 0x66c09a85050bb9 0x314c74c804503b2 0x110c33c8d9f0252) (w 0x314c15440358996 0x18f43018605006a 0x3fc002860b19da 0xd623f8b010b62)) (q (w 0x20b40ec85dd0269 0x2c04003800518a6 0x11623f85b119de 0x2aac41681d91651) (w 0x10641d683eb07e2 0x11fc580804500ab 0x292c54240458b62 0x2bfa02bc4191556))))) (q (q (q (q (w 0x10642f881f503b2 0x154022860d0bba 0x2c0423f85b1000a 0x1160038011006a) (w 0x1145418c53028d 0x1c0028b01006a 0x3da01ac0110b62 0x1a7446c84cb0556)) (q (w 0x16c423a89b71a32 0xd448d80071276 0xf6449740458022 0x346413f890b0182) (w 0x21ec003893b0b62 0xd4008891b01fe 0x11a4049892e80ab 0x246c022892d00aa))) (q (q (w 0x1c00880351276 0x18f431181d4806b 0x21e2022c60b0222 0x1141e9405581fe) (w 0x11426583d2808b 0xd402a84190a5a 0x232c2da847f017e 0x236a022c00702fa)) (q (w 0x55c2964055800e 0x1468c841900ae 0x15202bc47f0b6a 0x188c010405f87a6) (w 0x11fc30585b50c7a 0x57a010c8cb00be 0x242202fc60b19d6 0x15c6a7817f0332)))) (q (q (q (w 0xd4003802100be 0x232c23f80bf0b6a 0x2fc10d4007808a 0x37c2010c8cb00aa) (w 0x1c01088d90996 0x9a2003c8cb006a 0x441c284751b92 0x17fc30384448043)) (q (w 0x5e402d8100806b 0x8445524045875e 0x271441586cb0bf2 0x1e202ac0951046) (w 0x29c462404f809e 0x16e2ff855880af 0x17e16481091189 0x2312030c2551189))) (q (q (w 0x8ec054407984ea 0x24e12688c4810f 0x2312053c6111189 0x8ec16d40a98c36) (w 0x2fe11d829c816f 0xa5a06bc23b0531 0x1e6c46240f78476 0x3fe4d788c481f3)) (q (w 0x2312080cbbf1189 0x35f446241059492 0x44670a88c48213 0x231208ecb831189) (w 0x8ec0d2412183da 0x48e11d8122825b 0x231209ac1db1189 0x11845c340af815e))))))) (q (q (q (q (q (q (w 0x13e46f841478842 0x55627f8df08293 0xeca0abc60f03b9 0x5ea0a4cc930292) (w 0x3bc46b81551712 0x3be0a4834f0842 0x3cba0a4c22b0391 0x236c46b80ef0996)) (q (w 0x3bc064814702ae 0x98c2fc8b8481df 0x20ac410875f1476 0x55605381dc828f) (w 0x3bc6458cf71c41 0x51e0db814682af 0x80c032c06511a1 0xa41e48c9c82bf))) (q (q (w 0x303408b402989fe 0x17c208bc3410fe6 0x256a0bac53500ee 0x2f820bcce131c2e) (w 0x3c4a7417b801e 0x17e157805e82fb 0x1b2c04a8eeb02e5 0x3cc29641739056)) (q (w 0x242a079c60708a6 0x53c1a680b90072 0x62e1a08f40829f 0x230a0c7c3870309) (w 0xa940c24191851e 0x6660bf88d6832b 0x230c1488119119d 0x3c220cdc00d0086)))) (q (q (q (w 0x63c465419f86ae 0x63c07082c0834b 0x3860d2858111aa 0x15f446b800511a9) (w 0x25820e0c1a501c2 0x15e40e0814319de 0x50e070819901c2 0x7e2bc801f153d)) (q (w 0x3840a1825d02f9 0x230c2c580a482fb 0x3840a1801f02fa 0x66c469401f834a) (w 0x5fc01088cd10e2 0xa9446b80110232 0x62c4654021830a 0x782052c4a3086a))) (q (q (w 0x17ac19c80d70096 0x19ec2998ca50bce 0xe740c38501014a 0x96c4b98095055e) (w 0x20ac3658633031e 0x7c31a8823138a 0x23341d388710042 0xb5c043401f832a)) (q (w 0x108422f81571992 0x7c00788cf02de 0x612010c08b003f 0x233400f810f02ae) (w 0x29600f81208097 0x38600f813511ad 0x208c4e2818b0869 0x223c2c68635011e))))) (q (q (q (q (w 0x128c26988711196 0x294461818f0042 0x402010c04b01c2 0x27cc469834116ea) (w 0x271400f8021021e 0x163402586351046 0x232c07080a51186 0x12c00688cf031e)) (q (w 0x18542658282801b 0x8608b87e8803f 0x46a025c57d073d 0x230a047c03915c2) (w 0x5446a40a583ca 0x13fc01b8bf901c3 0x383409a88d701aa 0x4d415288d911ae))) (q (q (w 0x230a080c8cf11a2 0x1a9408041178456 0x40404588d88203 0x22e467810911ae) (w 0x234c46685890001 0x40600280e08003 0x22a084c1111199 0x40408488d702be)) (q (w 0x16c4461408b81aa 0x46606a81008213 0x88a03dca3b00f5 0x231a08dc1a3056a) (w 0x373446141218062 0x31c03c80f08287 0x6845ae860881e3 0x18c403a83a90cb2)))) (q (q (q (w 0x20408a4157830a 0x208403d813882df 0x119c68788d11056 0xd2a03dc8d30896) (w 0x2cc05e83bf012a 0x68c1778c6b022a 0x2c2a059c5890272 0x2e244668047072e)) (q (w 0x18205ec13d11ae 0xe6c024811f0156 0x1064077825b0536 0xb1c18c807500f6) (w 0x2cc468800d1192 0x112c1c2813d11ae 0x21c446188d311aa 0x1241af81468093))) (q (q (w 0x3446482c70c6a 0x112c46a80b311a2 0x234c2c48871070a 0x126461813d11ae) (w 0xd7452185010739 0x2cc46880ef0832 0x230c469804900f6 0x235443883850896)) (q (w 0x62409e88d717ce 0x13e427e83b28093 0x4cc06f88da80c3 0x328a03ac4350d32) (w 0x271403080750946 0x5fc46b86351046 0xd4419d8e39119a 0x49c06c8aa280eb)))))) (q (q (q (q (q (w 0x234c09c81a30462 0x154c67a80a880f7 0x132054c33b0b4a 0x14e46178b391772) (w 0x37f405488d3176a 0x208c41089c51476 0xe1419d85830c6a 0x112c14688d5036e)) (q (w 0x552026c0ef119a 0x235c0088b0101ee 0x96c4618385009a 0xdfc071404d81aa) (w 0xd640208421075a 0x106002817f06b6 0xd34454814d1d51 0x30cc4478081029e))) (q (q (w 0x117c2648057018e 0xd6c1ac80730842 0x20ac01c825b11a6 0x20a43cc8eb307f2) (w 0x235c2c6833b0c6a 0x15e46586610082 0x117c1aa806108a9 0x1ea4035802680e7)) (q (w 0xd5c6fe83b50756 0x23540bb8073119a 0xf5c1af80571662 0x27143cc8eb3071e) (w 0x208c41486f90e66 0x235c2c686351056 0x13446580390082 0x198428d833b1186)))) (q (q (q (w 0x13629e80d0804f 0xb407a83f10191 0x1d42e4402d8362 0x12446c8027079a) (w 0x112c14680e101aa 0x119c22d813680af 0x2364023843080d7 0x208c4e2830500e7)) (q (w 0x235419d88c300ce 0xa3407080ef119a 0x13fc0c040678896 0x232410983ad1486) (w 0x106423385b30292 0xa34077835d079a 0x6446340758896 0x230c033805718d6))) (q (q (w 0xe1419d815100ea 0x234c225828d11aa 0x14b427f85dc8033 0x235c09e85af03ea) (w 0xd741d683cb0032 0x119c077844b051a 0x18a403540198832 0x5fc46c88d71c1a)) (q (w 0x6600c818906a2 0x117202bc17f0365 0xeb456a837f0c02 0x19e27f86290032) (w 0x117c035c1f1067d 0x13fc03383570842 0x2362033c0190c52 0x19a02bc05100ae))))) (q (q (q (q (w 0x2ba02bc057043a 0x9c09288c7011a 0x169c461854f0af2 0x163c00c88cb01c2) (w 0x19e0bf88d700ae 0x34c012812d021d 0x223c0ae806711b2 0x112c016809910aa)) (q (w 0x38406a854f0032 0x117c21480570b1e 0x2322012c35500c2 0x5fc46b802505c6) (w 0x91c03783aa804b 0xb6039842d1bfa 0x36015800d118d 0x231c05880db1151))) (q (q (w 0x236401382471eb2 0x10b401688c9001a 0x3acc1c783d706d2 0x20a437c89c50f32) (w 0x18d41da882b1046 0xe401288cd06ae 0x153c46180e111aa 0x15c2bc85a70b1e)) (q (w 0x146c19d817f11ae 0x14b2012c0191196 0x235c264845f0306 0xd6c1ac86610082) (w 0x9e00c80250402 0x24c63482e311ad 0x4a4464800b0246 0x7c5a1800d0256)))) (q (q (q (w 0x10a422f802711b2 0x64012835b06b2 0x95c070400b8896 0x231c0dd800b000a) (w 0x2c467800f11b2 0x235c04d821a8033 0x3c46c80190d32 0x7e00588cf0033)) (q (w 0x15f4075879503dd 0x11d415d82331186 0x1a9c46b860f01e2 0x236c46983cb0676) (w 0x232401f8013003e 0xd54465800f11b2 0x9e400588cf069e 0x95a012c00b0026))) (q (q (w 0x61c68440278016 0x21c4013831c8057 0x94013c31500fe 0xf2c1e3801f11b6) (w 0x14d41938244804b 0x3242818cad0bb6 0x340128027086e 0x40c13c80e0804f)) (q (w 0x9c20683b3040e 0x235a013c0250016 0x95c46386990226 0x17846c280e1005b) (w 0x3446c800b1d16 0x10641ac802711b6 0x168c0dd403f804a 0x10641ac803f0083))))))))) (q (q (q (q (q (q (q (w 0x236c00688d9004a 0xb446c403f804e 0x322016c00b001a 0x14dc29a8a4f0216) (w 0x21c40708477032e 0x3446c8041005a 0xb601f802711b6 0xd641c280110375)) (q (w 0x236401388db005a 0x235a013c025001a 0x9c21d8cd3019a 0x210c78e402d88e6) (w 0x11cc012802d1be2 0xb400c88da805b 0x9400588cf06b2 0x168c30f89b68033))) (q (q (w 0x940df88d6804b 0x232400c801f11b6 0x6600588cf004e 0xd5c042862504f1) (w 0x3842d1860d15aa 0x233410188d7000a 0x7e00588cf0032 0x14dc11780770741)) (q (w 0x4400385f30706 0x16bc1d683cb079a 0xd741c2841908fe 0x235c002801f06b6) (w 0x233c00c88cd0406 0x262412440078016 0x1c46885ed0bba 0x4446480050b5e)))) (q (q (q (w 0xeb41ad8413070a 0x2e1ae83cd0796 0x235c466800700c9 0x3ac407f40198016) (w 0x1a9446488db11b2 0x3840a886ab0d3e 0x2c46b8019051a 0x23341ad835d0796)) (q (w 0x2e00388d10676 0x43c2cd87e91185 0x8b46ee809f055e 0xac460a40198676) (w 0x2344467800b003f 0x542012c8d9000e 0x9e2bc82c1077a 0x1c46886a50049))) (q (q (w 0xb635488c8804b 0x230c03d88c70282 0x1c468833b1b46 0x183c00288d508c6) (w 0x233c01288d70016 0x17bc3958008807f 0x230c2ee87e90072 0x16c41d682af0126)) (q (w 0x80460b8c331bba 0x31a467688cb06b2 0xfc46c813d0562 0x1421088d30676) (w 0x9446b84630c1e 0x230a004c8cf0016 0x242bf803f9b46 0x9446b800511aa))))) (q (q (q (q (w 0x26467800b11a6 0x4c438859b02d9 0x17c447402581c2 0x640c988d9025e) (w 0x73c157808110aa 0x944618ea11caa 0x208c41486cb0f32 0xf2c1e786351056)) (q (w 0x235c46583590582 0x48408c828d0462 0x21c400980e10222 0x234419d88cf0012) (w 0x2600588d3000e 0x46400cc17b11ad 0x2400388d110e2 0x234400880188083))) (q (q (w 0x661c28009000e 0x2344004800f1841 0x3f202bc019000e 0x235c307847919a6) (w 0x2c00c88c900ae 0x66004800711a2 0x59402bc07904d5 0x1e5446387f30c4a)) (q (w 0x1446a81ef0182 0x10400488d30676 0x17c35288d680bf 0x64465800f11b2) (w 0x66004800711a2 0x24003817b11a1 0x246f1806c80bf 0x230c005860f0082)))) (q (q (q (w 0x2602f88d70032 0x14446c80070379 0x272005c0090af2 0x14446c8019800e) (w 0xb2020c5790012 0x17e1ab83850022 0x14446c800711a2 0x10446b860d15aa)) (q (w 0xb2032c5790012 0x232c2c288c3040a 0x10446b80651c72 0x14446c800b0472) (w 0x14f400388d10af2 0x44c036400b8012 0x2a0c46786a91192 0x14070800711a2))) (q (q (w 0x242d1805111b2 0x14456a88d900be 0x1c46885a30c1a 0x32d4464402d8012) (w 0x52c092888f02d6 0x232c46183cb008e 0xaac2e0819f01c2 0xcec46c81b50312)) (q (w 0x24005800711a2 0x1a9401688d7119a 0xb446b800711a2 0xb400c88d68013) (w 0x236400f81848017 0x1c46880090016 0x235a003c02d11ae 0x300c0e18081024a)))))) (q (q (q (q (q (w 0x10a401c810d0372 0x234409c816b0c2a 0x4c22588c91c42 0x260038f0911a6) (w 0x4f446380bf14a5 0x4e400488cb0092 0x3542258e2111a2 0x234c461857f0026)) (q (w 0x22005c0071e12 0xa3446b88cb004e 0x112c00588d5000a 0x230c0038f09030a) (w 0x2e0ce83a88013 0x3ca00cc0131192 0x134c08280f900c2 0x188c23480cf111e))) (q (q (w 0x234400c88d7000a 0x234c46580430272 0x4c46480071e12 0x3c440ab4019919e) (w 0x234c233811f111e 0x4f446b80071e12 0x4c0628855083a 0x1be436580591192)) (q (w 0x235c2bf86351056 0x12409e88d5118e 0x11c4678019051a 0x230c00488cd03fe) (w 0x23640038f0911a6 0x2600980d51192 0x8c1ba80bd0765 0x106457f805d0732)))) (q (q (q (w 0x9c35588d108ce 0x3c242d9813d11ae 0x24005844b000e 0x2e00988d91192) (w 0x22433a84db016d 0x196405683b30b8a 0x59c46881e911b6 0x188c2d8821f038a)) (q (w 0x236400588d70c16 0x2646c81850012 0x2344005c25d00c5 0x6646c8009001a) (w 0x39c37b8bd711ad 0x1c046808701ba 0x230c01c80d5020e 0x3c2400788cf0272))) (q (q (w 0x23440b088c3000e 0x14c463401f801a 0x2354007813900d2 0x232c008859911ae) (w 0x23440038f09003e 0x15e4461867f001a 0x231c0b78adc805b 0x235c0c2803108ca)) (q (w 0x21c408881190346 0x3c244698579005a 0xb64618615000e 0x11940d382d10765) (w 0x1c43880e1030a 0x21c50088ca8063 0x3c0c28139003e 0x1c78488d30b12))))) (q (q (q (q (w 0x230c30a800d11a2 0x7a007c0d5020e 0x3c46b80110b16 0xb404f8031001f) (w 0x230c0038f0911a6 0x11e446b401f845a 0xfd446a804f104e 0x235a020c40f0bb2)) (q (w 0x17c42bc863b1c56 0x28c1d9840f0082 0x196c0d185b70102 0x6340d78153012e) (w 0x36cc0fe811d035a 0x7c44781b905ae 0x1c78488d3045a 0x4fa00fc8c3119a))) (q (q (w 0x204051887102c6 0x4740d681af0b6e 0x15e4016888f0372 0x23440038f0911a6) (w 0x215446188cd001a 0x4446b402d803e 0x16dc01d81cb0b16 0x10e406e81ad0de6)) (q (w 0x6ba01dc081010e 0x3c469404189b2 0x3e46180071e12 0x474020803b012d) (w 0x3c44781b905ae 0x234c43881690066 0x3446880071e12 0x10fa007c8c3119a)))) (q (q (q (w 0x13540c2842108ca 0xb400780d50062 0x185400c801f10aa 0x2446c8007119a) (w 0xa340a188ca801f 0x464070802511ae 0x3c2446980d50116 0x10c0fd4019800e)) (q (w 0x7e34f88d70022 0x21c400f800b1185 0x234c00781ff0032 0x3446880071e12) (w 0xc72005c8d90012 0x2e0445483150172 0xdc46b400d919e 0x21c407081191af6))) (q (q (w 0x3c0ff800c801f 0x2364004800b11b6 0x233415881848013 0x236400588db0012) (w 0x2e09c88d08013 0x5d2006c46b0051 0x169c461400f883e 0x7e2cd88c28033)) (q (w 0x230a012c27f1185 0x9dc46140298522 0x7600e88c2805b 0x2fa018c1df1185) (w 0x71c06b4033838e 0x10635280088077 0x235c023c6a70011 0x13e34c80088093))))))) (q (q (q (q (q (q (w 0xc12028c6a711ad 0x7c01840538116 0x540d480e10322 0x104468401581aa) (w 0x4c08b8014803f 0x65c04e401581aa 0x2441d940318012 0x233c232800d162e)) (q (w 0x247068009013a 0x38e4465400d8062 0xc62c4858d11a6 0x36004800d0609) (w 0x38202cc3050011 0x1c30c85570b1e 0xbc061405d81aa 0x5401886351056))) (q (q (w 0x16402e88d3001a 0x240038083111e 0x240298009013a 0xbe0458058801b) (w 0x35242e185e10261 0x163c0d581970aaa 0x11ac07080131ada 0x1044688203119e)) (q (w 0x233406a800711a6 0x844114013801a 0x4ec465834119fa 0x354003800901c2) (w 0xbc0d18589119a 0x4c29e8001119e 0x54004809d001a 0x408088d68003)))) (q (q (q (w 0x514113400181aa 0x16bc46486a911a2 0x3646580090022 0x208c006863511ad) (w 0x5cc413400d942e 0x232400888d70c6a 0x10c006824b057e 0x254004857f0346)) (q (w 0x236a006c00110e2 0x2446386991ebe 0xb8441e88a88027 0x96c736803b0172) (w 0x18d4415875f0026 0x443888d70b06 0x223c15f88c9055e 0x295200ac0090592))) (q (q (w 0x8c400983150066 0x235c00a85831036 0x1c00688d30782 0x360008871012a) (w 0x1446b804d0011 0x2ffc0bc401391aa 0x1c02188cb0276 0x1446b80090cc2)) (q (w 0x4438800d11aa 0x5400988d2802b 0xdc348400d801a 0x232446888db00c2) (w 0x2435386a50d32 0x17fc30685c311ae 0x640fb85570aaa 0x9a009c00d000e))))) (q (q (q (q (w 0x4c31a80158896 0x5cc2a28eb08033 0x232c06f8e0c8043 0x223c352834111a2) (w 0x1fcc01080030a8e 0x5400c882300aa 0x234c00088710012 0x79c1c940038026)) (q (w 0x2943fa80230096 0x3a9c64887950f6e 0x44014857d0682 0x1aa425788c9022e) (w 0x443880950012 0x5600288d50212 0x231c05c87031151 0x33bc3228601004a))) (q (q (w 0x21c400a88d108d2 0x42400988d30002 0xe00188d7001a 0x36001803f1199) (w 0x4e0018a831199 0x231c0db807d011d 0xe400b88c90282 0x68c00985af1196)) (q (w 0x234400683c111a6 0x2354040808701da 0x14231860f01ce 0x443880070012) (w 0x3600188cd0842 0x4e006804111ad 0x235a00ac00d0091 0xd200bc00d009e)))) (q (q (q (w 0x13fc6548099010e 0x4003801711b6 0x232400188cd08be 0x5600988d1002a) (w 0x108431484ff00d5 0x54706845f01de 0xc466801311a2 0xe00688d70012)) (q (w 0x1a6446d850705f5 0x44388003119e 0x26c036400d8012 0x235a009c00110e2) (w 0xc4678013001a 0x236c130806c801b 0xd400988d70d32 0x240068099010e))) (q (q (w 0x233c0008871000e 0x68c074400d8006 0x168c08488cb11a6 0x3154302863d0636) (w 0x223c35388d70c1e 0x21c40038009010e 0x4e00688c90002 0x3a2456f864f19a9)) (q (w 0x14e43ca80b50542 0x46c110836503c6 0x232c469803901d6 0xc6c2bc85a30212) (w 0x3b446a86050c7a 0xc46780050c1e 0x344648009057e 0x1104040800110e2)))))) (q (q (q (q (q (w 0x1440038013099a 0x36004800d1192 0xc1c08b802d066d 0x326c12588c70346) (w 0x21c4183806c8027 0x5600188cf0002 0xcd410c820d022d 0x21c42c38013055e)) (q (w 0x5436587330002 0x1a6401588da8027 0x155c2ac85e7002b 0x1c00988d30c32) (w 0x11c46481870012 0x11cc465847511ae 0x2fe446a4017801a 0x236c2c085070616))) (q (q (w 0x5c41586990c6a 0x235c02388c90012 0x3423988cb08ea 0x1a640ac8634802f) (w 0x5c17d40198012 0x44388003119e 0x233c000803c802f 0x5c470640218006)) (q (w 0x5400440238012 0x542068264802b 0x844548023008a 0x5c046888f0102) (w 0x11d446b800110e2 0x235c0048305001a 0x16a00ac00d08ea 0x98433888d30b6e)))) (q (q (q (w 0x22a446385f70026 0x20e405d83a503a2 0x6441588230d96 0x1a9c34c88c911b6) (w 0x149c447808d0592 0x54251852b099a 0x11cc23a88cb11ae 0x44388007001a)) (q (w 0x3600188cf0012 0x1a6c0044013803e 0xc0c13d8266802b 0x187c05d80c1118e) (w 0x4c46b801511b6 0x233c00088711192 0x1aa400688d10006 0x3600688d10012))) (q (q (w 0x21c405d81eb1151 0x1b400188cf0002 0x44388003119e 0x21c400182568027) (w 0x3ec00d40158002 0xd0475383650f62 0x232c2be8ea30a72 0x945738b0111a6)) (q (w 0x234400a88c70c4a 0x235400988c90d52 0x233404a8009000a 0x21c400188cf001a) (w 0x57c46740138002 0x5600688cd0006 0x351c1cc8c53001d 0x215420c847f0746))))) (q (q (q (q (w 0x2324354807111a2 0x15fc46580110b5e 0xf0446980430346 0x235c002801311aa) (w 0x344668095002a 0x21c400380090006 0x189402b40038002 0x21c400180c1118e)) (q (w 0x18fa006c8d70002 0xc0538109003a 0x235c00688cf0c46 0x1c2d18556801f) (w 0x1e00188d7014e 0x233c03c89f50015 0xc0008871014e 0x235c003800f001a))) (q (q (w 0x1a7459b88da8017 0x232423480090842 0x3c09c88d1026a 0x233c0008871000e) (w 0x4600188d7001a 0x11a405c80e508a9 0x23341a0815b06be 0x23440aa88cb0022)) (q (w 0xc00688cf0272 0x231c0db800711a6 0x235c00288d50016 0x16007800110e2) (w 0x2fe40654007808e 0x23241bb8e0d0616 0x2e44548501000e 0x14004800110e2)))) (q (q (w 0x23240508b1a800f 0x2434c88db0d4e 0x231c31880050006 0x24002809d000e) (w 0x236c0508a44800f 0x231c35386991192 0x30400280030012 0x44388007119e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s1885349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1102,Z2029,(R u121 Z2933 121)⟩,⟨⟨Z459,Z3931,Z459,Z459⟩,Z1430,Z2267,(R u64 Z3214 64)⟩,⟨⟨Z648,Z4043,Z648,Z648⟩,Z1576,Z2415,Z3449⟩,⟨Z810,(R (R Z1815 u67 67) u97 97),Z2655,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,(R u21 Z1452 21),Z2325,(R u64 Z3271 64)⟩,⟨⟨Z697,Z4070,Z697,Z697⟩,(R u64 Z1626 64),(R u64 Z2449 64),Z3500⟩,⟨Z897,Z1869,Z2683,Z3665⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,Z1305,Z2165,(R Z3101 u128 128)⟩,⟨⟨(R u11 Z522 11),Z3980,(R u11 Z522 11),(R u11 Z522 11)⟩,Z1514,Z2359,Z3326⟩,⟨⟨Z758,Z4116,Z758,Z758⟩,Z1726,Z2551,Z3534⟩,⟨(R Z959 u17 17),(R u37 Z1912 37),(R u120 Z2790 120),Z3721⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3908,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u11 Z1358 11),Z2251,Z3158⟩,⟨⟨Z604,Z4019,Z604,Z604⟩,Z1553,Z2382,Z3399⟩,⟨⟨Z790,Z4145,Z790,Z790⟩,Z1770,Z2610,Z3589⟩,⟨(R (R Z1038 u82 82) u83 83),(R u37 Z1971 37),(R u120 Z2888 120),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),Z2042,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨Z466,Z3938,Z466,Z466⟩,Z1434,Z2271,Z3231⟩,⟨⟨Z677,Z4050,Z677,Z677⟩,Z1586,Z2420,Z3467⟩,⟨Z815,Z1822,Z2662,Z3641⟩⟩,⟨⟨⟨Z151,Z3863,Z151,Z151⟩,Z1225,Z2117,(R u121 Z3037 121)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u81 Z3962 81),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u21 Z1464 21),Z2335,(R u64 Z3280 64)⟩,⟨⟨Z709,Z4077,Z709,Z709⟩,Z1644,Z2465,Z3508⟩,⟨Z903,(R u37 Z1879 37),Z2687,Z3689⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3885,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R Z1313 u58 58),Z2169,Z3105⟩,⟨⟨(R u11 Z529 11),(R u81 Z3988 81),(R u11 Z529 11),(R u11 Z529 11)⟩,Z1519,Z2366,Z3337⟩,⟨⟨(R Z773 u75 75),Z4124,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1732,(R Z2563 u58 58),Z3559⟩,⟨Z990,(R u101 Z1933 101),(R (R Z2804 u86 86) u117 117),Z3735⟩⟩,⟨⟨⟨Z360,Z3916,Z360,Z360⟩,(R (R Z1390 u75 75) u89 89),Z2255,Z3168⟩,⟨⟨(R Z612 u75 75),Z4025,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1558,Z2389,Z3418⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1775,(R Z2619 u59 59),Z3603⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u120 Z2898 120),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1143 21),Z2048,(R u121 Z2976 121)⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,Z1438,(R u37 Z2284 37),(R Z3260 u128 128)⟩,⟨⟨Z687,Z4056,Z687,Z687⟩,(R (R Z1601 u87 87) u93 93),Z2426,Z3475⟩,⟨Z819,(R Z1843 u44 44),Z2675,Z3651⟩⟩,⟨⟨⟨Z157,Z3868,Z157,Z157⟩,(R u57 Z1239 57),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨(R u11 Z513 11),Z3966,(R u11 Z513 11),(R u11 Z513 11)⟩,Z1501,Z2342,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z724,Z4105,Z724,Z724⟩,(R Z1654 u128 128),(R Z2484 u128 128),Z3514⟩,⟨Z942,(R u101 Z1895 101),(R u120 Z2691 120),Z3707⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R (R Z1336 u82 82) u89 89),Z2213,(R u57 Z3117 57)⟩,⟨⟨(R u11 Z533 11),(R u81 Z4000 81),(R u11 Z533 11),(R u11 Z533 11)⟩,Z1526,Z2370,Z3352⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,Z1750,(R Z2588 u113 113),Z3566⟩,⟨(R Z1011 u28 28),(R u101 Z1939 101),(R (R Z2827 u53 53) u56 56),Z3746⟩⟩,⟨⟨⟨Z377,(R u81 Z3921 81),Z377,Z377⟩,Z1422,Z2259,(R Z3183 u58 58)⟩,⟨⟨(R Z616 u75 75),Z4032,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1562,Z2399,Z3432⟩,⟨Z801,(R Z1788 u33 33),(R (R Z2643 u83 83) u113 113),Z3609⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R (R u120 Z2910 120) u128 128),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3835,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1182,(R u120 Z2054 120),(R u121 Z2980 121)⟩,⟨⟨Z477,Z3949,Z477,Z477⟩,Z1444,(R Z2299 u41 41),(R u64 Z3265 64)⟩,⟨⟨Z691,Z4064,Z691,Z691⟩,(R u64 Z1615 64),Z2434,Z3493⟩,⟨Z823,Z1865,(R u120 Z2679 120),Z3658⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R Z1256 u17 17),Z2156,Z3093⟩,⟨⟨(R u11 Z518 11),Z3972,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1510,Z2348,Z3321⟩,⟨⟨(R u11 Z741 11),Z4112,(R u11 Z741 11),(R u11 Z741 11)⟩,(R Z1658 u128 128),(R u57 Z2490 57),Z3521⟩,⟨Z946,(R u37 Z1907 37),Z2770,Z3713⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3902,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1340 u82 82),(R Z2220 u75 75),(R u121 Z3132 121)⟩,⟨⟨(R u11 Z567 11),(R u81 Z4014 81),(R u11 Z567 11),(R u11 Z567 11)⟩,Z1545,Z2374,Z3376⟩,⟨⟨Z785,Z4138,Z785,Z785⟩,(R (R Z1761 u66 66) u97 97),(R (R Z2592 u82 82) u113 113),Z3572⟩,⟨Z1032,(R u37 Z1960 37),(R u120 Z2838 120),Z3754⟩⟩,⟨⟨⟨Z404,Z3925,Z404,Z404⟩,Z1426,Z2263,(R Z3207 u128 128)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1572,Z2409,Z3439⟩,⟨Z806,Z1799,Z2647,Z3616⟩,⟨(R u21 Z1083 21),Z2011,(R u57 Z2927 57),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R Z2032 u56 56),(R u121 Z2935 121)⟩,⟨⟨Z462,Z3932,Z462,Z462⟩,Z1431,Z2268,(R u64 Z3215 64)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z4047,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,Z1578,Z2416,Z3454⟩,⟨Z811,(R (R Z1817 u67 67) u97 97),Z2656,Z3635⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,Z1194,(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨Z498,Z3954,Z498,Z498⟩,(R u21 Z1456 21),Z2329,(R u64 Z3274 64)⟩,⟨⟨Z700,Z4071,Z700,Z700⟩,(R Z1627 u28 28),(R u64 Z2451 64),Z3501⟩,⟨Z898,Z1870,(R u120 Z2684 120),Z3666⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,(R (R Z1310 u28 28) u58 58),Z2166,Z3102⟩,⟨⟨(R u11 Z524 11),(R u81 Z3982 81),(R u11 Z524 11),(R u11 Z524 11)⟩,Z1516,Z2361,Z3327⟩,⟨⟨Z766,Z4117,Z766,Z766⟩,Z1727,Z2557,Z3543⟩,⟨(R Z960 u17 17),(R u37 Z1913 37),(R u120 Z2791 120),Z3722⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z3909,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,(R (R Z1363 u28 28) u59 59),Z2252,(R u64 Z3161 64)⟩,⟨⟨Z606,Z4022,Z606,Z606⟩,Z1554,Z2383,Z3412⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,Z1771,(R Z2615 u59 59),Z3598⟩,⟨(R (R Z1039 u82 82) u83 83),(R u37 Z1972 37),(R u120 Z2889 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u121 Z2973 121)⟩,⟨⟨Z469,Z3939,Z469,Z469⟩,Z1435,Z2272,(R Z3237 u59 59)⟩,⟨⟨Z678,Z4053,Z678,Z678⟩,Z1589,Z2421,Z3469⟩,⟨Z816,(R Z1839 u44 44),Z2663,Z3642⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,(R u120 Z1226 120),Z2135,(R u121 Z3038 121)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3963,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u21 Z1467 21),Z2336,(R u64 Z3283 64)⟩,⟨⟨Z718,Z4078,Z718,Z718⟩,Z1646,Z2474,Z3509⟩,⟨(R Z906 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2688,Z3690⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3888,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1314 u28 28) u58 58),Z2170,(R u57 Z3106 57)⟩,⟨⟨(R u11 Z530 11),(R u81 Z3994 81),(R u11 Z530 11),(R u11 Z530 11)⟩,Z1520,Z2367,Z3339⟩,⟨⟨(R Z775 u75 75),Z4125,(R Z775 u75 75),(R Z775 u75 75)⟩,(R Z1734 u33 33),(R Z2565 u58 58),Z3560⟩,⟨Z992,(R u101 Z1936 101),Z2806,Z3742⟩⟩,⟨⟨⟨Z373,Z3917,Z373,Z373⟩,(R (R (R Z1391 u75 75) u83 83) u89 89),Z2256,(R u64 Z3172 64)⟩,⟨⟨(R Z613 u75 75),Z4026,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1559,Z2392,Z3425⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,Z1782,Z2626,Z3604⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),(R u120 Z2901 120),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R u121 Z2977 121)⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1439,(R u37 Z2285 37),(R Z3261 u128 128)⟩,⟨⟨Z688,Z4057,Z688,Z688⟩,(R (R Z1603 u87 87) u93 93),Z2427,Z3488⟩,⟨Z820,(R Z1844 u44 44),Z2676,Z3652⟩⟩,⟨⟨⟨Z158,Z3870,Z158,Z158⟩,(R u57 Z1242 57),(R (R Z2142 u41 41) u58 58),Z3052⟩,⟨⟨(R u11 Z515 11),Z3969,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1503,Z2345,Z3317⟩,⟨⟨(R u11 Z731 11),Z4106,(R u11 Z731 11),(R u11 Z731 11)⟩,(R Z1655 u128 128),(R Z2485 u128 128),Z3515⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2692 120),Z3708⟩⟩,⟨⟨⟨Z261,Z3897,Z261,Z261⟩,(R Z1337 u89 89),Z2217,(R u57 Z3118 57)⟩,⟨⟨(R u11 Z534 11),(R u81 Z4002 81),(R u11 Z534 11),(R u11 Z534 11)⟩,Z1538,Z2371,Z3359⟩,⟨⟨Z780,Z4132,Z780,Z780⟩,Z1752,(R (R Z2589 u82 82) u113 113),Z3568⟩,⟨(R Z1013 u28 28),(R u101 Z1941 101),(R (R Z2829 u53 53) u56 56),Z3747⟩⟩,⟨⟨⟨Z379,Z3922,Z379,Z379⟩,Z1423,Z2260,Z3204⟩,⟨⟨Z617,Z4033,Z617,Z617⟩,Z1565,Z2400,Z3433⟩,⟨Z802,(R Z1791 u33 33),(R (R Z2644 u83 83) u113 113),Z3612⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),(R (R u120 Z2911 120) u128 128),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3840,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,Z2055,(R u121 Z2981 121)⟩,⟨⟨Z478,Z3950,Z478,Z478⟩,Z1445,(R u101 Z2304 101),(R u64 Z3267 64)⟩,⟨⟨Z692,Z4067,Z692,Z692⟩,Z1620,Z2435,Z3495⟩,⟨Z824,Z1866,(R u120 Z2680 120),Z3660⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,Z1288,Z2160,Z3098⟩,⟨⟨(R u11 Z519 11),Z3973,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1511,Z2353,Z3322⟩,⟨⟨(R u11 Z742 11),Z4113,(R u11 Z742 11),(R u11 Z742 11)⟩,Z1712,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩,⟨Z954,(R u37 Z1908 37),Z2771,Z3715⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3903,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1341,(R Z2221 u75 75),(R u121 Z3137 121)⟩,⟨⟨(R u11 Z570 11),(R u81 Z4016 81),(R u11 Z570 11),(R u11 Z570 11)⟩,(R (R Z1547 u86 86) u93 93),Z2375,Z3384⟩,⟨⟨Z786,Z4139,Z786,Z786⟩,(R (R Z1762 u66 66) u97 97),Z2594,Z3574⟩,⟨Z1034,(R u37 Z1961 37),(R u120 Z2840 120),Z3756⟩⟩,⟨⟨⟨(R u11 (R u1 Z408 1) 11),Z3928,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1427,Z2264,(R Z3208 u128 128)⟩,⟨⟨(R Z640 u5 5),Z4040,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1573,Z2411,Z3441⟩,⟨Z807,Z1808,Z2649,Z3618⟩,⟨(R u21 Z1084 21),Z2016,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨⟨Z463,Z3933,Z463,Z463⟩,Z1432,Z2269,(R u64 Z3219 64)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z4048,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,Z1579,Z2417,Z3456⟩,⟨Z812,Z1818,Z2657,Z3637⟩⟩,⟨⟨⟨Z149,Z3861,Z149,Z149⟩,Z1199,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z501,Z3959,Z501,Z501⟩,(R u21 Z1458 21),Z2330,(R u64 Z3276 64)⟩,⟨⟨Z703,Z4072,Z703,Z703⟩,Z1638,(R Z2457 u44 44),Z3505⟩,⟨Z899,(R u37 Z1873 37),(R u120 Z2685 120),Z3668⟩⟩,⟨⟨⟨Z186,Z3882,Z186,Z186⟩,(R (R Z1311 u28 28) u58 58),Z2167,(R Z3103 u128 128)⟩,⟨⟨(R u11 Z525 11),(R u81 Z3984 81),(R u11 Z525 11),(R u11 Z525 11)⟩,Z1517,Z2362,Z3328⟩,⟨⟨(R Z771 u75 75),Z4121,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1728,Z2560,Z3545⟩,⟨(R Z962 u17 17),(R u37 Z1915 37),(R u120 Z2793 120),Z3724⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z3910,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,(R (R (R Z1388 u75 75) u83 83) u89 89),Z2253,(R u64 Z3162 64)⟩,⟨⟨Z607,Z4023,Z607,Z607⟩,Z1556,Z2387,Z3415⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,Z1773,(R Z2616 u59 59),Z3601⟩,⟨(R Z1041 u82 82),(R u37 Z1973 37),(R u120 Z2892 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R u120 Z2045 120),(R u121 Z2974 121)⟩,⟨⟨Z471,Z3940,Z471,Z471⟩,Z1436,Z2273,(R Z3258 u128 128)⟩,⟨⟨Z683,Z4054,Z683,Z683⟩,Z1598,Z2424,Z3470⟩,⟨Z817,(R Z1840 u44 44),Z2667,Z3645⟩⟩,⟨⟨⟨Z155,Z3865,Z155,Z155⟩,(R u120 Z1228 120),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3964,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1470,Z2340,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z719,Z4103,Z719,Z719⟩,Z1649,(R Z2482 u128 128),Z3510⟩,⟨(R Z908 u17 17),(R u101 Z1889 101),Z2689,Z3694⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3892,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1326,(R u11 Z2188 11),(R u57 Z3111 57)⟩,⟨⟨(R u11 Z531 11),(R u81 Z3996 81),(R u11 Z531 11),(R u11 Z531 11)⟩,Z1524,Z2368,Z3341⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,(R Z1735 u33 33),(R Z2567 u58 58),Z3563⟩,⟨Z995,(R u101 Z1937 101),Z2823,Z3743⟩⟩,⟨⟨⟨Z375,Z3918,Z375,Z375⟩,(R (R (R Z1393 u75 75) u83 83) u89 89),Z2257,(R u64 Z3174 64)⟩,⟨⟨(R Z614 u75 75),Z4027,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1560,Z2394,Z3427⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,Z1785,(R Z2641 u113 113),Z3606⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R (R u120 Z2906 120) u128 128),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1145 21),(R u120 Z2051 120),(R u121 Z2978 121)⟩,⟨⟨Z475,Z3945,Z475,Z475⟩,Z1440,(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨⟨Z689,Z4058,Z689,Z689⟩,Z1606,Z2428,Z3489⟩,⟨Z821,Z1854,Z2677,Z3653⟩⟩,⟨⟨⟨Z159,Z3871,Z159,Z159⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u11 Z516 11),Z3970,(R u11 Z516 11),(R u11 Z516 11)⟩,Z1506,Z2346,Z3318⟩,⟨⟨(R u11 Z735 11),Z4107,(R u11 Z735 11),(R u11 Z735 11)⟩,(R Z1656 u128 128),(R Z2486 u128 128),Z3517⟩,⟨Z944,Z1905,Z2693,Z3710⟩⟩,⟨⟨⟨Z262,(R u81 Z3899 81),Z262,Z262⟩,(R (R Z1338 u82 82) u89 89),(R Z2218 u75 75),(R u57 Z3124 57)⟩,⟨⟨Z565,(R u81 Z4004 81),Z565,Z565⟩,Z1539,Z2372,Z3372⟩,⟨⟨Z781,Z4133,Z781,Z781⟩,Z1755,(R (R Z2590 u82 82) u113 113),Z3569⟩,⟨(R Z1014 u28 28),Z1958,(R (R Z2830 u53 53) u56 56),Z3749⟩⟩,⟨⟨⟨Z385,Z3923,Z385,Z385⟩,Z1424,Z2261,(R Z3205 u128 128)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1566,Z2401,Z3436⟩,⟨Z803,Z1796,(R Z2645 u83 83),Z3613⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R u57 Z2923 57),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3841,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1188,(R u120 Z2056 120),(R u121 Z2982 121)⟩,⟨⟨Z479,Z3951,Z479,Z479⟩,Z1446,(R u101 Z2307 101),(R u64 Z3268 64)⟩,⟨⟨Z694,Z4068,Z694,Z694⟩,(R u64 Z1621 64),(R u64 Z2438 64),Z3496⟩,⟨Z894,Z1867,Z2681,Z3661⟩⟩,⟨⟨⟨Z163,Z3876,Z163,Z163⟩,Z1294,Z2161,(R Z3099 u128 128)⟩,⟨⟨(R u11 Z520 11),Z3974,(R u11 Z520 11),(R u11 Z520 11)⟩,Z1512,Z2356,Z3323⟩,⟨⟨(R u11 Z743 11),Z4114,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1723,Z2541,Z3524⟩,⟨Z956,(R u37 Z1910 37),(R (R Z2776 u53 53) u56 56),Z3716⟩⟩,⟨⟨⟨Z308,Z3906,Z308,Z308⟩,(R u11 Z1353 11),(R Z2222 u75 75),(R u121 Z3143 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4017,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1550 u86 86) u93 93),Z2377,Z3385⟩,⟨⟨Z788,Z4140,Z788,Z788⟩,(R (R Z1763 u66 66) u97 97),Z2606,Z3577⟩,⟨(R (R Z1036 u82 82) u83 83),(R u37 Z1969 37),(R (R Z2858 u87 87) u117 117),Z3757⟩⟩,⟨⟨⟨(R u11 (R u1 Z417 1) 11),Z3929,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1428,Z2265,(R Z3210 u128 128)⟩,⟨⟨(R Z643 u5 5),Z4041,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1574,Z2413,Z3445⟩,⟨Z808,(R (R Z1813 u67 67) u97 97),Z2650,Z3619⟩,⟨(R u21 Z1085 21),Z2022,(R u121 Z2930 121),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3813,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1132 21),(R Z2035 u56 56),(R u121 Z2940 121)⟩,⟨⟨Z465,Z3937,Z465,Z465⟩,Z1433,Z2270,(R u64 Z3220 64)⟩,⟨⟨Z671,Z4049,Z671,Z671⟩,Z1585,Z2418,Z3458⟩,⟨Z813,Z1819,Z2661,Z3639⟩⟩,⟨⟨⟨Z150,Z3862,Z150,Z150⟩,(R Z1206 u56 56),(R (R Z2112 u73 73) u97 97),(R u121 Z3036 121)⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,(R u21 Z1462 21),Z2333,(R u64 Z3277 64)⟩,⟨⟨Z704,Z4076,Z704,Z704⟩,Z1640,Z2462,Z3506⟩,⟨Z901,(R u37 Z1875 37),(R u120 Z2686 120),Z3670⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,(R (R Z1312 u28 28) u58 58),Z2168,(R Z3104 u128 128)⟩,⟨⟨(R u11 Z528 11),(R u81 Z3986 81),(R u11 Z528 11),(R u11 Z528 11)⟩,Z1518,Z2365,Z3331⟩,⟨⟨(R Z772 u75 75),Z4123,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1729,(R Z2562 u58 58),Z3547⟩,⟨Z989,(R u101 Z1932 101),Z2796,Z3733⟩⟩,⟨⟨⟨Z353,Z3911,Z353,Z353⟩,(R (R Z1389 u83 83) u89 89),Z2254,Z3166⟩,⟨⟨Z611,Z4024,Z611,Z611⟩,Z1557,Z2388,Z3417⟩,⟨⟨Z794,Z4151,Z794,Z794⟩,Z1774,(R Z2618 u59 59),Z3602⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),(R u120 Z2897 120),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u121 Z2975 121)⟩,⟨⟨Z472,(R u81 Z3942 81),Z472,Z472⟩,Z1437,(R u37 Z2278 37),(R Z3259 u128 128)⟩,⟨⟨Z684,Z4055,Z684,Z684⟩,(R (R Z1600 u87 87) u93 93),Z2425,Z3471⟩,⟨Z818,(R Z1842 u44 44),(R u120 Z2674 120),Z3649⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R (R Z1229 u86 86) u87 87),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3965,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1500,Z2341,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z723,Z4104,Z723,Z723⟩,Z1653,Z2483,Z3512⟩,⟨Z941,(R u101 Z1891 101),(R u120 Z2690 120),Z3696⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3895,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1335 u82 82) u89 89),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u11 Z532 11),(R u81 Z3998 81),(R u11 Z532 11),(R u11 Z532 11)⟩,Z1525,Z2369,Z3351⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,Z1749,Z2579,Z3564⟩,⟨Z1001,(R u101 Z1938 101),Z2824,Z3745⟩⟩,⟨⟨⟨Z376,Z3919,Z376,Z376⟩,Z1421,Z2258,Z3178⟩,⟨⟨(R Z615 u75 75),Z4031,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1561,Z2395,Z3428⟩,⟨Z800,(R Z1787 u33 33),(R (R Z2642 u83 83) u113 113),Z3608⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R (R u120 Z2909 120) u128 128),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1154,(R u120 Z2053 120),(R u121 Z2979 121)⟩,⟨⟨Z476,Z3946,Z476,Z476⟩,Z1441,(R u37 Z2296 37),Z3263⟩,⟨⟨Z690,Z4063,Z690,Z690⟩,Z1609,Z2430,Z3491⟩,⟨Z822,Z1855,(R u120 Z2678 120),Z3656⟩⟩,⟨⟨⟨Z160,Z3872,Z160,Z160⟩,(R u57 Z1248 57),Z2154,Z3088⟩,⟨⟨(R u11 Z517 11),Z3971,(R u11 Z517 11),(R u11 Z517 11)⟩,Z1507,Z2347,Z3319⟩,⟨⟨(R u11 Z736 11),Z4111,(R u11 Z736 11),(R u11 Z736 11)⟩,(R Z1657 u128 128),(R Z2487 u128 128),Z3519⟩,⟨Z945,(R u37 Z1906 37),Z2753,Z3712⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1339 u82 82) u89 89),(R Z2219 u75 75),(R Z3129 u53 53)⟩,⟨⟨(R u11 Z566 11),(R u81 Z4012 81),(R u11 Z566 11),(R u11 Z566 11)⟩,Z1542,Z2373,Z3375⟩,⟨⟨Z782,Z4134,Z782,Z782⟩,(R (R Z1760 u66 66) u97 97),(R (R Z2591 u82 82) u113 113),Z3570⟩,⟨(R Z1015 u28 28),(R u37 Z1959 37),(R u120 Z2837 120),Z3752⟩⟩,⟨⟨⟨Z396,Z3924,Z396,Z396⟩,Z1425,Z2262,(R Z3206 u128 128)⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,Z1571,Z2406,Z3437⟩,⟨Z804,Z1797,(R (R Z2646 u83 83) u113 113),Z3615⟩,⟨(R u21 Z1082 21),Z2009,(R u57 Z2925 57),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3854,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1190,(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨⟨Z480,Z3952,Z480,Z480⟩,(R u21 Z1449 21),(R u101 Z2320 101),(R u64 Z3270 64)⟩,⟨⟨Z695,Z4069,Z695,Z695⟩,(R u64 Z1622 64),Z2439,Z3498⟩,⟨Z896,Z1868,Z2682,Z3663⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,Z1296,Z2164,(R Z3100 u128 128)⟩,⟨⟨(R u11 Z521 11),Z3979,(R u11 Z521 11),(R u11 Z521 11)⟩,Z1513,Z2358,Z3325⟩,⟨⟨Z748,Z4115,Z748,Z748⟩,Z1724,Z2547,Z3525⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),(R (R Z2777 u53 53) u56 56),Z3718⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3907,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u11 Z1355 11),Z2250,(R (R Z3155 u93 93) u117 117)⟩,⟨⟨Z603,Z4018,Z603,Z603⟩,(R (R Z1551 u86 86) u93 93),Z2380,Z3390⟩,⟨⟨Z789,Z4141,Z789,Z789⟩,Z1765,Z2607,Z3579⟩,⟨(R (R Z1037 u82 82) u83 83),(R u37 Z1970 37),(R u120 Z2886 120),Z3759⟩⟩,⟨⟨⟨(R u11 (R u1 Z420 1) 11),Z3930,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1429,Z2266,Z3211⟩,⟨⟨(R Z644 u5 5),Z4042,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1575,Z2414,Z3446⟩,⟨Z809,(R (R Z1814 u67 67) u97 97),Z2651,Z3620⟩,⟨(R u21 Z1086 21),Z2024,(R u121 Z2931 121),Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
