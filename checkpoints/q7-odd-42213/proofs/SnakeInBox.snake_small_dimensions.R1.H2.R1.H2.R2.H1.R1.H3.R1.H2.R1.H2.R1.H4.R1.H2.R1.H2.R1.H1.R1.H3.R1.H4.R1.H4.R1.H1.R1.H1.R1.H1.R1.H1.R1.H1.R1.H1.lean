import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2702983 : Store4 := (node (node (node (node (node (lf 1106053) (lf 3154436111) (lf 12617969311018801217558) (lf 141304224555201)) (node (lf 10134659219) (lf 1107986125593821334) (lf 123710025212065) (lf 3441009)) (node (lf 981886983952629915) (lf 140200686117047) (lf 69826572574823) (lf 2064508)) (node (lf 1351717) (lf 8560226109437932765320) (lf 8389566565) (lf 1351717))) (node (node (lf 11208302727) (lf 62126769446929) (lf 6376104027) (lf 3178789)) (node (lf 99516339626117) (lf 4228358203) (lf 130307497435301) (lf 3441023)) (node (lf 86441664369572614550765582) (lf 35738356228145) (lf 1144045712428351662) (lf 86441664369572614550765582)) (node (lf 1026919682631049348) (lf 14027432077) (lf 720952) (lf 1026919682631049348))) (node (node (lf 84122371432581) (lf 12282405043) (lf 1135028616763637916) (lf 3375425)) (node (lf 100615985488019) (lf 106115557187765) (lf 8781695141208057757862) (lf 105563719991326)) (node (lf 53328528793625) (lf 1153027620096835744) (lf 9445818464106941382832) (lf 53328528793625)) (node (lf 1035927981531652230) (lf 16040714383) (lf 14020088513050138345532) (lf 1035927981531652230))) (node (node (lf 25840603766799) (lf 1098977826827436180) (lf 123710025097375) (lf 3318163)) (node (lf 720660063086346376) (lf 7084401006900703232156) (lf 1941613) (lf 109964048269376)) (node (lf 123705863954585) (lf 127008023060679) (lf 2007219) (lf 123705863954585)) (node (lf 1532079) (lf 132506252353737) (lf 141304358756543) (lf 1532079)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 1108007568553951382) (lf 1157563658807279808)) (node (lf 10403111059) (lf 3825655861) (lf 1153045214564941984) (lf 3252619)) (node (lf 51131384602653) (lf 105015911309471) (lf 132507192058063) (lf 131955757547606)) (node (lf 99517413531813) (lf 181425459019852) (lf 16980549813) (lf 99517413531813))) (node (node (lf 11208417415) (lf 132504104607919) (lf 1810525) (lf 3408169)) (node (lf 30238650343447) (lf 16845873339) (lf 9003056068993060733092) (lf 85771570872336)) (node (lf 122606218076311) (lf 11806208975238511067168) (lf 1657386792661942320) (lf 122606218076311)) (node (lf 10846928735012546469894) (lf 15906611405) (lf 8523833435) (lf 10846928735012546469894))) (node (node (lf 110512261111941) (lf 12282388627) (lf 69825498701911) (lf 3178821)) (node (lf 118208171532423) (lf 139100906021045) (lf 132506789404901) (lf 1376296)) (node (lf 35736342732825) (lf 112713432342661) (lf 958547) (lf 35736342732825)) (node (lf 31339370061863) (lf 53331750363153) (lf 139104127525053) (lf 31339370061863))) (node (node (lf 113809185431687) (lf 31339772698647) (lf 140202699612319) (lf 3490145)) (node (lf 87971199107208) (lf 9298023808193998979228) (lf 139104396091621) (lf 125357211287616)) (node (lf 106113677893785) (lf 118211393151111) (lf 2023603) (lf 106113677893785)) (node (lf 11879686309) (lf 8855446076609906966728) (lf 9445881521099733975230) (lf 11879686309)))) (node (node (node (lf 10000375941) (lf 16040583343) (lf 53332287348809) (lf 3383707)) (node (lf 1220629) (lf 3825655849) (lf 6913040483) (lf 3375485)) (node (lf 121506840682645) (lf 140200551833775) (lf 132507191861423) (lf 138553766936676)) (node (lf 125906229469349) (lf 14631420108) (lf 17114783927) (lf 125906229469349))) (node (node (lf 1122313) (lf 106114751766673) (lf 123709890977949) (lf 3309867)) (node (lf 100615582834835) (lf 1548349) (lf 1612349146651181126) (lf 138548129792016)) (node (lf 8191210140627843104910) (lf 141300197744829) (lf 132507192107185) (lf 8191210140627843104910)) (node (lf 100616656707719) (lf 6375989319) (lf 16980598971) (lf 100616656707719))) (node (node (lf 6198790635083801870468) (lf 93091568025198314593337380) (lf 69825364418591) (lf 3162443)) (node (lf 7895918115861830975622) (lf 139101174472885) (lf 132506789404841) (lf 109963377180726)) (node (lf 35736342700049) (lf 125358017388676) (lf 1007667) (lf 35736342700049)) (node (lf 792726454291169416) (lf 132505178595529) (lf 9445872513899808129212) (lf 792726454291169416))) (node (node (lf 927837191354310790) (lf 11437260579666835849238) (lf 8265145767599913156766) (lf 3359079)) (node (lf 87421711769747) (lf 69823350956063) (lf 139104396091565) (lf 123158724870216)) (node (lf 123708011454621) (lf 1035945575865442438) (lf 1859795) (lf 123708011454621)) (node (lf 12684992677) (lf 14430134419) (lf 141304359002353) (lf 12684992677)))) (node (node (node (lf 13221666949) (lf 62125695672337) (lf 5973401625) (lf 3473689)) (node (lf 99516339626131) (lf 3825639449) (lf 13134604257418382426180) (lf 3473789)) (node (lf 8117414157133615939732) (lf 9371806279240076607646) (lf 140203773255855) (lf 139654889193596)) (node (lf 125905692565637) (lf 7315628109) (lf 950360) (lf 125905692565637))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 139103322218653) (lf 3408183)) (node (lf 118208171548823) (lf 68723839311901) (lf 128108608413863) (lf 117657945423896)) (node (lf 18144022470673) (lf 869299194305052832) (lf 9445818464107210014928) (lf 18144022470673)) (node (lf 127005875364007) (lf 14966972615) (lf 2072701) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 123710025162959) (lf 3359063)) (node (lf 84628054144109948558278664) (lf 103915996946589) (lf 128108474212521) (lf 126456051843126)) (node (lf 106113677910173) (lf 12027664488512367419398) (lf 2023669) (lf 106113677910173)) (node (lf 1044931881915941000) (lf 132505178579145) (lf 1720444884832075870) (lf 1044931881915941000))) (node (node (lf 7674566190327676371080) (lf 135801968320663) (lf 53332690051153) (lf 3506535)) (node (lf 120409073885339) (lf 106115691405471) (lf 1080994217999302828) (lf 1835104)) (node (lf 123708011454609) (lf 128107132035271) (lf 2007157) (lf 123708011454609)) (node (lf 15906218125) (lf 52232775720983) (lf 141304358904001) (lf 15906218125))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 12617996333166656798742) (lf 141303419248833)) (node (lf 10403094675) (lf 1107989974220062870) (lf 141302345490593) (lf 3457393)) (node (lf 981886983818403986) (lf 106115691307167) (lf 69826572574767) (lf 2080894)) (node (lf 55528894308389) (lf 1044945627757707400) (lf 8389566517) (lf 55528894308389))) (node (node (lf 13355786375) (lf 106114751783081) (lf 14967087323) (lf 3227941)) (node (lf 702645114753925252) (lf 12819341499) (lf 9003074085041039229124) (lf 3473791)) (node (lf 88521357615255) (lf 35738222010417) (lf 1974385) (lf 88521357615255)) (node (lf 1368103) (lf 14832738501) (lf 2056315) (lf 1368103))) (node (node (lf 110510650499205) (lf 12550840499) (lf 1135030266232406172) (lf 3473729)) (node (lf 118208171532435) (lf 106115557187741) (lf 9076843046387410583718) (lf 1294366)) (node (lf 35736342749201) (lf 1613893) (lf 9445818463007429755056) (lf 35736342749201)) (node (lf 1384489) (lf 1712209) (lf 14020088509751603462204) (lf 1384489))) (node (node (lf 43432789811215) (lf 9002857884217955877012) (lf 140202833862815) (lf 3375457)) (node (lf 720660063086346376) (lf 9298023808194401697948) (lf 68727060930661) (lf 1572928)) (node (lf 123705863954577) (lf 118210990497927) (lf 2056439) (lf 123705863954577)) (node (lf 12483674284) (lf 123709085524113) (lf 140203773386943) (lf 12483674284)))) (node (node (node (lf 10000343173) (lf 11745419407) (lf 1108003719927611542) (lf 3449251)) (node (lf 12013723795) (lf 35737953558553) (lf 9445746397716005126304) (lf 3449251)) (node (lf 88521223397525) (lf 140200551866551) (lf 132507192058031) (lf 138552827412566)) (node (lf 95119098552453) (lf 1695949) (lf 16443547829) (lf 95119098552453))) (node (node (lf 13355901063) (lf 132503030849681) (lf 68725987057741) (lf 3457321)) (node (lf 47830836387863) (lf 12819325083) (lf 9003074083391570215076) (lf 86871082516496)) (node (lf 122606218043535) (lf 11806208974138999439392) (lf 1657386792527724592) (lf 122606218043535)) (node (lf 100617059377319) (lf 14832738445) (lf 8523833403) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 12550824083) (lf 53332690001951) (lf 3293509)) (node (lf 118209782210711) (lf 139100906021021) (lf 128108608659657) (lf 105565196386356)) (node (lf 35736342732817) (lf 125907571875973) (lf 958515) (lf 35736342732817)) (node (lf 10920724719606218145800) (lf 62127843385361) (lf 9445872513900345131228) (lf 10920724719606218145800))) (node (node (lf 96217938927759) (lf 11437260579666835947558) (lf 140202699579599) (lf 3514795)) (node (lf 87971199090824) (lf 1564735) (lf 132507057823949) (lf 126456722931776)) (node (lf 123705863938201) (lf 127008023044231) (lf 2056419) (lf 123705863938201)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 9445881521099197104318) (lf 12685025453)))) (node (node (node (lf 11074117765) (lf 16040452239) (lf 6510288983) (lf 3457297)) (node (lf 29139004497941) (lf 3825655833) (lf 15504023779) (lf 3391869)) (node (lf 121506572181645) (lf 140200551833759) (lf 140203773452495) (lf 138553901154406)) (node (lf 125905424130181) (lf 1679437) (lf 16577781975) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 139103053766813) (lf 3375413)) (node (lf 118207768879251) (lf 68723570860085) (lf 1612349146651181094) (lf 139647641436176)) (node (lf 8191210140627843072142) (lf 141300197744801) (lf 132507192074417) (lf 8191210140627843072142)) (node (lf 127005875314855) (lf 14027448519) (lf 17114816731) (lf 127005875314855))) (node (node (lf 7379454313395251101828) (lf 93091568025198314593337364) (lf 123710025195735) (lf 3195211)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 128108608430249) (lf 1490998)) (node (lf 53330676293657) (lf 1630279) (lf 811091) (lf 53330676293657)) (node (lf 1044931881915957412) (lf 132506252353743) (lf 9335178535360133824700) (lf 1044931881915957412))) (node (node (lf 82209907429036952849055752) (lf 100617327796375) (lf 9371954918371161129118) (lf 3408231)) (node (lf 102815008792731) (lf 69823216672815) (lf 132507057627309) (lf 138551887888456)) (node (lf 106113677861009) (lf 1646665) (lf 1859763) (lf 106113677861009)) (node (lf 11611185293) (lf 14698569875) (lf 141304359002337) (lf 11611185293)))) (node (node (node (lf 13221798021) (lf 35737416572945) (lf 6510288969) (lf 3522841)) (node (lf 86321931657349) (lf 4362543145) (lf 13134604257418382426148) (lf 3359103)) (node (lf 8117414157133615939724) (lf 1581121) (lf 1144046262788341966) (lf 8117414157133615939724)) (node (lf 125906229436549) (lf 14027432133) (lf 950328) (lf 125906229436549))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 139103053652125) (lf 3424567)) (node (lf 100615582834823) (lf 33538661785629) (lf 131407143297191) (lf 86871887822876)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 9445818464107210014896) (lf 35736342749213)) (node (lf 127005875298439) (lf 16040714439) (lf 14020088513050675347548) (lf 127005875298439))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 140202833862871) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 139100905971885) (lf 132506789159081) (lf 131953610063926)) (node (lf 123705863954589) (lf 118211393167559) (lf 2056437) (lf 123705863954589)) (node (lf 163831125229612) (lf 114912724066449) (lf 1720444884832075838) (lf 163831125229612))) (node (node (lf 7674638247921714299016) (lf 855784546461073558) (lf 12986944728738600517664) (lf 3539303)) (node (lf 120407194820755) (lf 140200686117051) (lf 1135039063399170220) (lf 1867876)) (node (lf 7084274890716363292816) (lf 128106595147913) (lf 1024117) (lf 7084274890716363292816)) (node (lf 8707709976289488437388) (lf 48934106488855) (lf 141304358772929) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204359) (lf 12819243183) (lf 1108007568553951430) (lf 1157564759124345056)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 1153045214564942032) (lf 3482023)) (node (lf 1286173) (lf 140200686117039) (lf 69826438291535) (lf 125358687682646)) (node (lf 55528894275589) (lf 1044949476249747592) (lf 7852564533) (lf 55528894275589))) (node (node (lf 10134610055) (lf 132503030849705) (lf 14967070931) (lf 3227943)) (node (lf 810733704834072708) (lf 12685107379) (lf 9003074085041039229092) (lf 3506559)) (node (lf 105014166282391) (lf 11806208975238779568160) (lf 1657386792662171728) (lf 105014166282391)) (node (lf 56628540153895) (lf 15906480325) (lf 8523849851) (lf 56628540153895))) (node (node (lf 92919001325701) (lf 12148170899) (lf 1826911) (lf 3522881)) (node (lf 118209782145171) (lf 139101174472891) (lf 9076870068535266164902) (lf 123155906297886)) (node (lf 53328528793617) (lf 1459208065542299652) (lf 1007733) (lf 53328528793617)) (node (lf 26940786663461) (lf 62128917192781) (lf 141304224653501) (lf 26940786663461))) (node (node (lf 87420906365063) (lf 1098981675319459988) (lf 140202699612375) (lf 3408225)) (node (lf 87971199107220) (lf 9298023808194401632412) (lf 62129722662957) (lf 117660629778496)) (node (lf 123708011454623) (lf 127007083520135) (lf 2023651) (lf 123708011454623)) (node (lf 3288703013) (lf 132505178546321) (lf 9445881521099734106334) (lf 3288703013)))) (node (node (node (lf 11074084997) (lf 16040452263) (lf 1108007568553853078) (lf 3514795)) (node (lf 14161207443) (lf 4362543159) (lf 1153045214564843680) (lf 3187075)) (node (lf 103914654638235) (lf 140200551866527) (lf 140203907735759) (lf 139652339056726)) (node (lf 125905692598437) (lf 1794253) (lf 17114783975) (lf 125905692598437))) (node (node (lf 13356032135) (lf 106114751766697) (lf 68725987057693) (lf 3162411)) (node (lf 47832447049751) (lf 16845889723) (lf 9003074085041038983332) (lf 1179664)) (node (lf 7010483411371519295630) (lf 106115691421873) (lf 132507192107241) (lf 7010483411371519295630)) (node (lf 96218610196615) (lf 15906480269) (lf 17114833147) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 1482805) (lf 69825498701903) (lf 3211591)) (node (lf 118209782145159) (lf 106115557138605) (lf 128108608659625) (lf 1474612)) (node (lf 53328528777233) (lf 125907840311429) (lf 1007715) (lf 53328528777233)) (node (lf 10920724719606218129416) (lf 62128917192721) (lf 9445872513900345131196) (lf 10920724719606218129416))) (node (node (lf 113810124972175) (lf 11437260579666835947542) (lf 122609976598687) (lf 3391845)) (node (lf 32437673631771) (lf 35738356211743) (lf 132507057823917) (lf 131954281152576)) (node (lf 106113677893777) (lf 963883583378350214) (lf 2056403) (lf 106113677893777)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 9445881518900173848766) (lf 11879686285)))) (node (node (node (lf 13221601413) (lf 1450033) (lf 53332287348761) (lf 3375385)) (node (lf 86321931657363) (lf 4362543157) (lf 15436906723) (lf 3416479)) (node (lf 6936696433977169445004) (lf 7084410014100092207262) (lf 140203773452463) (lf 138554572243056)) (node (lf 99517413499013) (lf 5436448837) (lf 16577781943) (lf 99517413499013))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 139103322218701) (lf 3391797)) (node (lf 87421443301511) (lf 68723570860061) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 1318945) (lf 106115557105825) (lf 132507057856721) (lf 1318945)) (node (lf 127004935774343) (lf 14966989007) (lf 17114816699) (lf 127004935774343))) (node (node (lf 1155085) (lf 93091568007182266614972436) (lf 140202833862875) (lf 3244363)) (node (lf 1253401) (lf 139101174472877) (lf 132506789388489) (lf 123157516910646)) (node (lf 53330676293649) (lf 56630687899719) (lf 811059) (lf 53330676293649)) (node (lf 1044928033423917192) (lf 123709085573265) (lf 9445872510601273245884) (lf 1044928033423917192))) (node (node (lf 114910844690577) (lf 105015642742935) (lf 9371950412022486253726) (lf 3424615)) (node (lf 120407194837147) (lf 69823216672799) (lf 139104127590605) (lf 139651399532616)) (node (lf 123705863905425) (lf 114912455614661) (lf 1728691) (lf 123705863905425)) (node (lf 15906218149) (lf 1761367) (lf 141304359002305) (lf 15906218149)))) (node (node (node (lf 4765048839) (lf 62126769446953) (lf 6510288921) (lf 3490079)) (node (lf 99516339658901) (lf 4362543129) (lf 130307766132933) (lf 3383707)) (node (lf 8117414157133615890572) (lf 35738356260921) (lf 1080995317645164718) (lf 8117414157133615890572)) (node (lf 810742502202318980) (lf 14832771277) (lf 7785349176) (lf 810742502202318980))) (node (node (lf 110511187370119) (lf 8855301943827497320592) (lf 1008927827197264028) (lf 3506487)) (node (lf 118207768879239) (lf 68723570810925) (lf 9076870068535266394310) (lf 1277980)) (node (lf 53328528793629) (lf 1153027620231151776) (lf 8892402629997261095088) (lf 53328528793629)) (node (lf 819750800968704134) (lf 16040845519) (lf 14020088513050675347516) (lf 819750800968704134))) (node (node (lf 918828891648401540) (lf 1098981675319574692) (lf 123710025162911) (lf 3473751)) (node (lf 88520954929301) (lf 139100905971869) (lf 1080992019110461640) (lf 138550679928886)) (node (lf 88521357598865) (lf 127007486189767) (lf 2007267) (lf 88521357598865)) (node (lf 1433773) (lf 132506252353741) (lf 1720444884831944766) (lf 1433773))) (node (node (lf 7674638256168252850316) (lf 1107989974220161190) (lf 12986944728738600452128) (lf 3375473)) (node (lf 120409073901723) (lf 106115691372719) (lf 1135037413527748780) (lf 1884262)) (node (lf 8264866511433774596240) (lf 1044949476249747652) (lf 958565) (lf 8264866511433774596240)) (node (lf 4228259887) (lf 12617996333166656897094) (lf 141304224686305) (lf 4228259887))))) (node (node (node (node (lf 9798992004) (lf 16040468655) (lf 999917328870719638) (lf 1157564758318907584)) (node (lf 14161191059) (lf 31339772813337) (lf 1013431976714698912) (lf 3539313)) (node (lf 51131384569883) (lf 140200686117023) (lf 140203907735783) (lf 126458199326806)) (node (lf 10773132750418941878276) (lf 1044949476249731208) (lf 16980549861) (lf 10773132750418941878276))) (node (node (lf 11208351879) (lf 106114751783057) (lf 9224371956933029675162) (lf 3375401)) (node (lf 1237015) (lf 12685107355) (lf 8707908163813707907236) (lf 3539327)) (node (lf 122606352326807) (lf 11806208975238779502624) (lf 1657386792662171696) (lf 122606352326807)) (node (lf 56628540203047) (lf 13758931085) (lf 8389615675) (lf 56628540203047))) (node (node (lf 110511187370117) (lf 12550856883) (lf 69825498701915) (lf 3547567)) (node (lf 100615985488007) (lf 103916399665309) (lf 9076870067985174806694) (lf 138549069316126)) (node (lf 53330676293663) (lf 125907840344261) (lf 958563) (lf 53330676293663)) (node (lf 31338833174565) (lf 62128917192777) (lf 141304224522429) (lf 31338833174565))) (node (node (lf 96216999387271) (lf 1499191) (lf 122610245099679) (lf 3473761)) (node (lf 84122707067016) (lf 9298010295745849426076) (lf 68727060930605) (lf 123158187999296)) (node (lf 88521223381137) (lf 127008023109831) (lf 2023635) (lf 88521223381137)) (node (lf 4094042157) (lf 132506252353681) (lf 9445881521099734106302) (lf 4094042157)))) (node (node (node (lf 13221568645) (lf 12819226767) (lf 9076798001593970114710) (lf 3547567)) (node (lf 7748434236364146507923) (lf 31339772715033) (lf 1153045214430625952) (lf 3219847)) (node (lf 86322065875085) (lf 105015642808479) (lf 140203907735727) (lf 125359358771296)) (node (lf 99517145063557) (lf 1794255) (lf 17114783959) (lf 99517145063557))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 139103322218715) (lf 3244331)) (node (lf 87421443301523) (lf 9224227824150620029082) (lf 1892455) (lf 123154966773776)) (node (lf 8191075032088930599054) (lf 106115691421857) (lf 132507192107217) (lf 8191075032088930599054)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 16980599003) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 93089501971846011145191444) (lf 69825498701855) (lf 3227975)) (node (lf 6715326495144419672198) (lf 106115557138589) (lf 132506789404873) (lf 105565330604086)) (node (lf 53330676293661) (lf 112163609419908) (lf 1007699) (lf 53330676293661)) (node (lf 128104984289417) (lf 123709085573321) (lf 9445872513900345000124) (lf 128104984289417))) (node (node (lf 113810124955783) (lf 11437233557518980268054) (lf 140202699579551) (lf 3424613)) (node (lf 50029859676187) (lf 69823350956087) (lf 139104396091597) (lf 1638472)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 2056371) (lf 123705863938193)) (node (lf 15906250925) (lf 14698602707) (lf 9408965512754617893054) (lf 15906250925)))) (node (node (node (lf 11074183301) (lf 62125695688721) (lf 5973401673) (lf 3408153)) (node (lf 99516071190675) (lf 3825639465) (lf 1876069) (lf 3441021)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 131407143362735) (lf 139654083887216)) (node (lf 125906229502117) (lf 6241755205) (lf 16577650871) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 132504104607913) (lf 123709890863261) (lf 3359031)) (node (lf 100615985504407) (lf 68723839311925) (lf 1612349146650951718) (lf 1245208)) (node (lf 18144022470681) (lf 141300197728417) (lf 132507057660081) (lf 18144022470681)) (node (lf 100617059360903) (lf 16040730831) (lf 16846119099) (lf 100617059360903))) (node (node (lf 86321394720901) (lf 93091568025198314593222676) (lf 123710025195679) (lf 3293515)) (node (lf 84626873552489231146975240) (lf 139101174472861) (lf 132506789388457) (lf 125356540198966)) (node (lf 88521357631633) (lf 56630687883271) (lf 679987) (lf 88521357631633)) (node (lf 1044931881915957384) (lf 123709085556937) (lf 2089087) (lf 1044931881915957384))) (node (node (lf 6493974569610265067656) (lf 135802505322663) (lf 1843297) (lf 3457383)) (node (lf 120407060603027) (lf 106115691405495) (lf 139104127590573) (lf 1753174)) (node (lf 123708011454617) (lf 110514274869385) (lf 9224480056518695862450) (lf 123708011454617)) (node (lf 15906349229) (lf 52232775721031) (lf 141304358904033) (lf 15906349229)))) (node (node (node (lf 10134560903) (lf 62125695639569) (lf 5973286937) (lf 3522847)) (node (lf 99516071190661) (lf 3825541145) (lf 130307766132901) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 35738356260913) (lf 1144046262788145326) (lf 86441664369572614550798358)) (node (lf 1026915284316102788) (lf 15906513101) (lf 7785349176) (lf 1026915284316102788))) (node (node (lf 110512261111943) (lf 3691421747) (lf 1135030266232520860) (lf 3522871)) (node (lf 118209782161559) (lf 68723570810909) (lf 9076870068535266394278) (lf 123155772080156)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 9445818464107209818288) (lf 35736342749209)) (node (lf 1035923583082487942) (lf 14966972559) (lf 14020088513050675216444) (lf 1035923583082487942))) (node (node (lf 918828892453707908) (lf 1098981675319574676) (lf 140202833862863) (lf 3490135)) (node (lf 88520954912905) (lf 139100905906333) (lf 1080992019110461608) (lf 139650191573046)) (node (lf 106113677910169) (lf 113812943986823) (lf 2007251) (lf 106113677910169)) (node (lf 1532077) (lf 123709085556881) (lf 1720444884026638398) (lf 1532077))) (node (node (lf 7674638256168252850312) (lf 1107989974220161174) (lf 12986944728738332016672) (lf 3408241)) (node (lf 837756402579759250) (lf 106115691372703) (lf 1957999) (lf 1966192)) (node (lf 8265006124671624773776) (lf 936859236700815496) (lf 958517) (lf 8265006124671624773776)) (node (lf 7449485359) (lf 12617996333166656897046) (lf 141304224686273) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c6e09d82ed0649 0x1be238ec41b0ddd 0x1a38fc6f70826 0xa0a390c0370082) (w 0x99213dc27b0ad2 0xb6412dc25b0ac2 0x9fa141c0a1032a 0x16942ee47238482)) (q (w 0xc140f1472585ea 0x153c2ee42fb85f6 0xf402380068e4f 0x19b634a866c8e53) (w 0x156c2e8472b8cfe 0xb3c12f45d18baa 0x163c23584048bab 0x1cbe34e86588e5b))) (q (q (w 0x1a4a398c69d0c6d 0x1cce33286938d2a 0x129e253855d0959 0x12b62b48573097d) (w 0x179239ac5010bb5 0x3fa39bc5670ada 0x9b2041c10b0106 0x1a8431e85dd0aa2)) (q (w 0x196c32f860b0c1a 0x182e2ab83fe8217 0x1a306c23f04d9 0x1a6a39cc097013e) (w 0x1cf6348873b8d3a 0x1cfe05780b5000d 0x101e20385670819 0x19fa206c45906b6)))) (q (q (q (w 0x14942dd87418d26 0x1c0427486fa8e87 0x158c2e547458dfe 0x1d260b080e88e8f) (w 0xbe617c830303c5 0x12c2181c15f01d1 0x15ec2ce474b8922 0x16b42fa85ce8e9b)) (q (w 0x5dc0af86c48e9f 0x16b42e7475181d2 0xb442c4874e8ea7 0x1d5e34e86628eab) (w 0x12223acc47f0d36 0x1d44373475b8bf6 0x5dc0b086c08dcf 0xba360c0e90dce))) (q (q (w 0x1a1432e46e786c6 0x15fc2ce465d8cee 0x1644189827e8ea3 0x1d7e209859c8ebb) (w 0x130a3abc7570cb1 0x19ac334476186c2 0x1d8e1b0840a8cd3 0x101a3b2c5ad0b99)) (q (w 0xbbc2ee476786c6 0x1dae34e86408ed3 0x1a423a9c5f30ea5 0x1cc4320476d8d3a) (w 0x1dc62b4825e8edf 0x1c0a3b9c22d03c5 0xa242ce477585f6 0x1de611b83408eef))))) (q (q (q (q (w 0x93a3bdc3e1091d 0x19f2127c2570a96 0x1df633882578d3a 0x1b323bfc4e90ba1) (w 0x198432b47818b12 0x195e0ed83890c62 0xcea3c1c24504bd 0xd8c0034785846e)) (q (w 0x1e262be859c8f0f 0x16243c5c2d10b9d 0x1e3e2af840a8f1b 0xcea3c8c59104fd) (w 0x1e4e168818905f6 0x1e5616e85890b9d 0x1dda3cbc5b103c5 0x27436647778afe))) (q (q (w 0xe123cdc6bd0f33 0x78a3cec3830736 0x1a5431a479f83d2 0x10ec27785d08f43) (w 0x1e9612480068f47 0x1e9e2bf82950b39 0x9ea3d4c2dd04bd 0xc2c0f147ab8356)) (q (w 0x1dae3b5869a8f5b 0x5dc37147af8652 0x8dc0ec47b18df2 0x1ed627085d08f67) (w 0x101a3dbc4530ecd 0x1a7433847b988ba 0x1ef627485388f77 0x1efe2b385750501)))) (q (q (q (w 0x9fa3e0c5af084d 0x10d424247c38666 0x1f1e2c882808f8b 0x1232318c63103b5) (w 0x1a6a3e4c16108c6 0x177c294825784ae 0x176a3e6c5010f97 0x10e43ca47cf84ae)) (q (w 0x1f4e30185408fa3 0xa023eac3a50a71 0x6cc2ca83650f4a 0x108c1d183908faf) (w 0x1f66246848f0772 0x3de1f980f7084d 0x1f6e116818903b1 0x1a6c3eec72707fd))) (q (q (w 0x11fc33186110cb2 0x27407546598826 0x1cfc361469b82d2 0x1f862cb82808fbf) (w 0x1ea612085890f51 0x1f8e05d80b1000d 0x75a32cc4490cb1 0xd023f2c4db046e)) (q (w 0x1a5a3f3c16905ae 0x10b42df47e98d16 0x38e02680e28fd7 0x3a23f6c14d08f9) (w 0x80c19c404d809a 0x1a5431447ef8412 0x26c07546298c6a 0x1a562db85768c6b)))))) (q (q (q (q (q (w 0x196a3f8c081000d 0x196e1fe86a10d16 0x17923f9c2f10651 0x1a2c31d47f58b5a) (w 0x1774135863b8d42 0xb2416d81e28fef 0x1cce39985be8ff3 0x1fee07a8433084d)) (q (w 0x9aa3fec4f50945 0xb7c0f147ff847e 0x7c40f142cb8596 0x1c8c130825f0612) (w 0x91c2bb42df8482 0x197e335865e9003 0x78a3c1c0990f05 0x2843d44803848e))) (q (q (w 0x201e2d78576900b 0x11ea404c2f70679 0x7bc29c47338e66 0x14e427e880b8a82) (w 0x203e2da81e2901b 0xcea30dc60f0c35 0x13f2408c2090406 0x204e29d8541073e)) (q (w 0x6e440ac80304fd 0x2066120825c902f 0x9ac307c60f0c7d 0x206e0d781e28c7f) (w 0x76a40ec1971031 0x1554135462f8c5e 0x20862a68498903f 0x78a32ac6550711)))) (q (q (q (w 0xb1c0f148238582 0x1a14341482585b2 0x97a333c6670d07 0x15c08e41f183e2) (w 0x20a627b84a4904f 0x179a315c6850c55 0x155c200482b8b5a 0x184431b826e8803)) (q (w 0x16602c807c84df 0x189a2abc0f1011d 0x16ea308c6370d3a 0xaf42de463789c6) (w 0x13c07542bd89ce 0x1a76166882289cf 0xb8e17181df05d1 0xba62ec82570a4d))) (q (q (w 0x9c6194876f04e1 0x177622882f10bb9 0x95612a85550935 0x1dbe2a0839f0a75) (w 0x149a411c1e9033d 0x20405147cf8f9e 0xcf427b82fa905b 0x20be2d682d10b9a)) (q (w 0x17342b781e904b9 0x14042ec483183de 0x3b407786569067 0x195e34586a081df) (w 0x20d60ee81df062d 0x8ea41bc51503c5 0xcfc19e820703d6 0x1fa63f4866e9073))))) (q (q (q (q (w 0x101241dc4590809 0x102a41ec3ef08a6 0x165c062883f87e2 0xd040f4825a9083) (w 0xc0422d85e89087 0xf7c1c848458b2e 0x1b0a424c3d5108f 0xb4c0f1484b8156)) (q (w 0x1db4338484d8586 0x138c25985bd0ce3 0x9723b6c5810922 0x213e0ef8243033e) (w 0x2146015802d0501 0x147a429c4410909 0x124c25f48558776 0x149c345868090af))) (q (q (w 0x8240df46818cea 0x1a0634084b290b3 0x216242dc02101d1 0x102c140827f10a2) (w 0x14043b64859817e 0x138c340485d8b4a 0x98242fc4910a02 0x218604f80eb001a)) (q (w 0x149a392c4510e49 0xcfa431c49b0e56 0xbf442648658452 0x2022433c33f0682) (w 0x8cc11481e3109a 0x1534258480990ce 0x10d41eb848e90d3 0x19be345866e90d7)))) (q (q (q (w 0x160427181c710c5 0x71e280849110be 0x12aa32bc6570ce9 0x8cc17c425984b2) (w 0x19da431c33d0682 0x117424646778d0a 0xf4c22c848c90db 0x114c218848890df)) (q (w 0x21ce023863490e3 0x16f2030c06101dd 0x114436340ef89c6 0x14a363c70b0e32) (w 0x39414080210016 0x2c072405381d2 0x25c390487581d2 0x21de0ba80e901ca))) (q (q (w 0x78a43cc203067d 0xd0417b82fd0466 0x6e413e487b867a 0x21fe2bd859890fb) (w 0x28a440c4170b31 0x220e30085cf0872 0xaba442c2f703c5 0xd0c1bf40f381e6)) (q (w 0x1644180827c855f 0x221e2b684088687 0x96a444c851000d 0x2112445c00b001a) (w 0x20439148458bf6 0xa7c35b488d8b2a 0x6fc05d8876911f 0x6ec39c48918476))))))) (q (q (q (q (q (q (w 0x206412f81e91122 0x216a448c1c30482 0x22440de88938052 0x1fbc19c833d0c06) (w 0x1a723f7c1770386 0x1ce2448c739036e 0x2244369489590b6 0x1f8a3f7c7ef0522)) (q (w 0x2246120817710c2 0x166444bc57b0e01 0x22440bb80e49133 0x1fbe3f782910da6) (w 0x38412080210379 0xa40de489184be 0x173244dc20904ea 0x216c0de489d89d2))) (q (q (w 0x70c44d820902ee 0x20643cf834090b7 0x227a450c69d113f 0x1bf244fc69d02ee) (w 0x1f32451c6ff0a02 0x1ac436386f30796 0x1b1e38c87150e26 0x227c19888951121)) (q (w 0x82444d885b05ee 0x1bce0bb81c30fde 0x180c38581c70e11 0x65c1a087050c02) (w 0x78c34e881903d2 0x1e7a384c2f705fa 0x8c261470b840a 0x994121870a8f3f)))) (q (q (q (w 0x1c1a132c34104be 0x165c38687090b2a 0x5dc3f1827b0502 0x2282383c2410686) (w 0x1c2617e82f70c02 0xbac45086030d8d 0x1c2417e82f705fe 0x1c2644086ee8d8f)) (q (w 0x1ca4363870d8af6 0x25c07483f510ee 0xa042ca817701ca 0x90443087070686) (w 0x90443087e302ee 0x1f8c13d46c782ee 0x5dc12088610d8e 0x15742b9825c8d8f))) (q (q (w 0x15742b982608e0f 0x216e10385e68fdf 0x1502448c39f091d 0x101a44ac4d507c2) (w 0x8a434e489f88b6 0x229614886d29143 0x21e617e887904f9 0x22942ac82790d8d)) (q (w 0x96c17b870a914f 0x21e434e833d0682 0x9040bb80e5114e 0x1bcc36348a7914a) (w 0x1ca402946c7914a 0x78c11887e301d2 0x25c19e834105ee 0x70c453869d013e))))) (q (q (q (q (w 0x904363855910f2 0x1a72029c177114a 0x222c37e833110fa 0x1bec37f87e3038e) (w 0x90407280eb0e06 0xa040108738838f 0x90404f87e301d2 0x180c2fd81c70de7)) (q (w 0x1b1c2ac858b00a6 0xa020e3c8a502ee 0x180438046c78376 0x3aa029c1c700a6) (w 0x2ec05887390e42 0xbf434e41c790ee 0x5dc43bc341067e 0x1c5c10f86b2914f))) (q (q (w 0x1bfc42e86fc8d67 0x6e434e47178df6 0xcc413e86b30e2e 0x1f8c44580410562) (w 0x162c37980e501d6 0x1ab2198c2410ab2 0x25c37f8721043e 0x21843f180e501d2)) (q (w 0x9040e481770662 0x85445385fb0c06 0x71c35841c980a6 0x180c0e48715043e) (w 0x8540bb88a70c02 0xc5a029c8a500a6 0x141c0df41c78546 0x16442f3827d0a1e)))) (q (q (q (w 0xcc618887ac8393 0x1ac62c5819b04c1 0x179c359c20d04f9 0x1bce2c885ad0622) (w 0x90439182090501 0x1c563b585de8413 0x158c2d8820903c5 0x1c8624884b28e2f)) (q (w 0x1b8a3d6c59510f9 0x1c8a029c29b00a6 0x8240e3485d8b2a 0xd941c2487d8e46) (w 0x7c60f88260914f 0x22a60d182eb04f5 0x1b3a455c5010a4d 0x1912456c29b0522))) (q (q (w 0x1a9c19386458c8e 0x22be101827a864f 0x12d2458c3310e45 0x22d61aa88b38922) (w 0x97c10482df10f9 0x164445842df8482 0xc042c8872290fb 0x14e029888e9163)) (q (w 0x1bce12086f30ff1 0x1bfa447c80f0bcd 0xe1245bc6ad043e 0x1da45cc3e1099e) (w 0xcfa013c021004e 0x19d245dc16505f2 0xa5c36646758d16 0xb140f1405380a6)))))) (q (q (q (q (q (w 0x784173468b85aa 0x124c25e48bd83ba 0xbf4457833e917f 0x23061aa83fc915f) (w 0xbc42d283270bb9 0x187e323861e864f 0x1772323c3651171 0x143c40748b98b4a)) (q (w 0x1d72461c5ed0bd2 0x21ea3aec241016e 0xd0243bc8771142 0x12aa43dc2cd0466) (w 0x17a2462c5cb0ad6 0x231e40781e3061a 0x99616882650679 0x17ae2f585630bd9))) (q (q (w 0x34e120824501a5 0x7ce00981f3033d 0x20a22eac09d0ba9 0x161c46245ed8b0e) (w 0x20c616d88309053 0x20ba40bc595102d 0x18b40ed482f8b0e 0x18b6328838883b7)) (q (w 0x184a1c4c6530711 0x19ac30e46138d0a 0x76e34681da8c3b 0xe22316c68d0c59) (w 0x1a2431143898d1e 0x189634486248c47 0x192a327c6890c9d 0x1624418464b8cc2)))) (q (q (q (w 0x194e40b827a8ca3 0x2162330c5f5105d 0x60c12a466b8b2e 0x191e01e864684ab) (w 0x13541f0834b070d 0xbb4056826c8d0b 0x3be2c080ee8d13 0x6cc346c5950985)) (q (w 0x1a9c307826c8d1f 0xbd43928289102f 0x173a417c0ad047e 0x8f2418c4f903ee) (w 0x41c2dd423d840a 0x187c349811f01de 0xbd439286a70d3e 0x41e27185a508a2))) (q (q (w 0x16d40f882e504bd 0xa242cd45b58ade 0x2316198879090b3 0xe12464c2950b35) (w 0x1bba465c3e109b6 0x15f437d48cd882e 0x17a41088314919f 0x166a468c5ad0fea)) (q (w 0x156c2da48d3851a 0x20c641885ca8b6b 0x23562bd857d0e21 0x482083c581020d) (w 0x484031811f00c2 0x89c118888480c3 0xcfa031c341067a 0x1a2c113888585fa))))) (q (q (q (q (w 0x9c14048d780c6 0x1da013c597019a 0x972107c205041e 0x213c12188d9802e) (w 0x194410281e3109f 0x236e1328341067a 0x16ea324c6490689 0x19b4349849b0a9a)) (q (w 0x7d427c45bb8b02 0x173c12e88dd8752 0x237e2b185690b9a 0x17442e781ef0f2d) (w 0x23862d685e88f2f 0x236e168858911b5 0x97c00b81f5033d 0x17442e7856f04ba))) (q (q (w 0x90c427825e91c7 0x8c411381e2909f 0x23962b6840a8463 0x1672079c24301e5) (w 0xfbc3fd48e7919e 0x23a3fdc5af08ce 0x3c412283f10186 0xbfc13f48e98132)) (q (w 0x23ae2cb82410196 0x13e2476c58f11c1 0x16c42e748ef8752 0x23ce20e85a091e3) (w 0x1cb247ac3a90b9d 0x140425848f786b6 0x3243b348f98922 0x23ee27184988ecf)))) (q (q (q (w 0x1bec47ec5a501dd 0x11b420348ff8e02 0xad42d385be88db 0x16fe2c785ee856b) (w 0x7f60fe81ff0bb5 0x10120ffc5f50ec9 0x97a480c59306c2 0x17c43fa49038482)) (q (w 0x241e18988e0920b 0xc0419d82cd1185 0xb4448149098bf2 0xe541a2490b8b12) (w 0xe562838540868b 0x2062486c4910931 0xcea487c58905a2 0xd8425e49118602))) (q (q (w 0x245628384cf1227 0x1c0200dc01b000d 0x165c39149178b12 0x246e06582849233) (w 0x24761a98445080d 0x1fd22d5c5ab0bb5 0x13c43b2491f8a1a 0x12fa490c58905b6)) (q (w 0x2482491c50b0372 0x8cc46149258be2 0x17e42c883011212 0x248419885e89213) (w 0xca2493c5ad0be2 0x195c2ef47158e2a 0x9b42a887689253 0x230a2a8c7310e76)))))))) (q (q (q (q (q (q (q (w 0x223a461c5f905f6 0x17e4119822905f6 0x133c283876e911f 0x24ae2fc8507111e) (w 0x29c496c353080d 0x24c61b08384925f 0x231a499c5b10b99 0x248447687f50422)) (q (w 0x1fe427885cc918f 0x183c33d493583c6 0x113422386548cf7 0x1c0c23786c2888f) (w 0x24de1dd85ee8cab 0x24e6119822903c5 0x982490c92105f5 0x5b41a0493b8ade))) (q (q (w 0x24f61ad839082db 0x199e295866708f9 0xe1249fc349070d 0xd441c149418072) (w 0xbbc2a849438f3a 0x12f410681bc8aa3 0xf941c249458986 0x1e741f649478072)) (q (w 0x3c1be4949870a 0xd441be400f870a 0x236646c825e9297 0x1fd44a6c2110a39) (w 0x714293494f91da 0x2546341849b0e42 0x254e1b180cd080d 0x4724aac3f1000d)))) (q (q (q (w 0x1ac03e495780b6 0xbc438a407d8456 0x741ac422b889e 0xd660d5827c803b) (w 0x24524acc4650809 0xe3421f49158b1e 0x104c2cc443f8886 0x256e1e7848c8887)) (q (w 0x1694174495d88c2 0x2b408342e98a02 0xefc0128070820f 0xeac089805e804b) (w 0x1e403f81ed0022 0x138c2d287ce8023 0x44e01e800680e3 0x7b6023809f01d5))) (q (q (w 0x17ec17d82cd1085 0x18042c48264877f 0x1f3e27485ca84cb 0x392363c5950d8d) (w 0x141c4474843817e 0x8c1b7495f8b1a 0x2586204840b08b2 0x150a3cfc0210f3d)) (q (w 0x1d5c1ff496389d6 0x2fc204447b88f6 0x25962bf85988eaf 0x1a2c19d853103fd) (w 0x1c82298c82b0a1e 0x17d441549678a02 0x25ae02080ea92d3 0x25b605f87bf0815))))) (q (q (q (q (w 0x5744b7c0b501d1 0x14042ef4971806e 0x25d617d833c92e7 0x1fa42e1497790f6) (w 0x39400f80ea8fd3 0x9840f8819e92f3 0x25f627b85d292f7 0x25fe27681970949)) (q (w 0x12924c0c57d0b31 0x84435949838926 0x14c649085308d67 0xcea490c029037d) (w 0x1974258498583de 0x12442c088fa930f 0x95e12b852491f7 0x203a4c4c5011066))) (q (q (w 0xcc42f585e90d66 0x263610181be9317 0x176a4c7c3e10a85 0x5e446b49918cae) (w 0x264e248849a91af 0x45e0938129022d 0x16724cac3e10919 0xa642ce49978526)) (q (w 0xcf4155870a9333 0x143c2f5499b8682 0x267e14985a0933b 0x16724d0c57f10b1) (w 0x16824d1c57f083a 0xa342cf49a5851a 0x26a62be859a934f 0x234a4d5c57911a5)))) (q (q (q (w 0x15ec4d349ad8af6 0x144c1ae84bc934f 0x64412d435d8b1a 0x163428385e4935f) (w 0x26ce2be88d29363 0x3924dac34b06fd 0x164c20549b782be 0x26ee16b85d09373)) (q (w 0x1d8a4dec04f01cd 0x266c12d47638b26 0x252e007894a9337 0x161c2d682d50b99) (w 0x15ec2cd49bf89ee 0x16824e1c2931383 0x271e14989c58832 0x12324e4c41d133d))) (q (q (w 0x57407149cb87aa 0x2a4143826c81c7 0x86c194415d847e 0x57617a815c8437) (w 0x2736202802b0811 0x273e17681470651 0x102a4e8c4e90949 0x1cac29249d38052)) (q (w 0x25342f444998932 0x15ec3af472b8bca 0x275617c8338929b 0x1f3a4ebc41b0b41) (w 0x180424447cf8b0e 0x15fc2cd49d982ee 0x158c2b689cc93b7 0x224644885d093bb)))))) (q (q (q (q (q (w 0x1cd44efc5450b35 0x1d9a4f0c28d05de 0x8fc129476788ba 0xf5c1a3837e93c7) (w 0x279e20f85a093cb 0x23a4f4c2910b35 0x2cc04b824507e2 0x10343db8390811f)) (q (w 0x24ce27489328f6f 0x1a124f5c2050a7d 0x27943db49ed808e 0x1ede01e80bd06c6) (w 0x1f024f2c461090d 0x18043c549ef88a6 0x22762c3889c8f17 0x27c62c983610989))) (q (q (w 0x14a611083cb0a51 0x1d8a4f9c3ef1399 0x1d642ef49f587e2 0x16b416e889c8eb3) (w 0x27e61e8854093ef 0xdfa463c5f1118d 0x2f4203803d076a 0x27f61b7840493f7)) (q (w 0x27fe0b4809d0231 0x1022500c41b0b31 0xf841c34a0387de 0x281e01e80e8940b) (w 0xa5c2cd4a098176 0x17f43bf4a0b8afe 0x283e2be8442941b 0x2202508c30104f5)))) (q (q (q (w 0x6cc1404a138afa 0x285e02985a0942b 0x165c010802312d9 0x286e1c684729433) (w 0x168250ec29b0b41 0x26143b24a1f852e 0x9042c58260930b 0x64404b82609443)) (q (w 0x13c0744a238b16 0x247e22f891e944b 0x1d42513c29f0b41 0xa742d04a298532) (w 0x3c1d283509457 0xc340794a2d86fa 0x10241b5895481e7 0x1a186c593080e))) (q (q (w 0x147a4aac0950136 0x90c12e4a2f840e 0x88c3b94a318322 0x28ce2ca827c8ee7) (w 0xe1c1dd802306e1 0x641a84a3586fa 0x28e62c684bc946f 0x1aaa400c5951001)) (q (w 0x9b251dc155028e 0xfbc4f74a3d8a96 0x25f40f149ef885e 0x25f618783090ff2) (w 0xe42081c2ab0205 0x174a51fc3cf07ae 0x15c42af856d04b2 0x7dc15181e284b3))))) (q (q (q (q (w 0x2562520c5cf0b96 0x4ba4acc58f07de 0xafc3f541038206 0x51423f412f8b4a) (w 0xa742ce43c98792 0x1fae05f840688ff 0x84e10983c10a39 0x177243cc56f10f1)) (q (w 0x197c352859d0a8a 0x290e2a4859c8cbf 0x106414e865f07fe 0x1974201465f88a2) (w 0x1ac2201c355116a 0xbf41ac465d813e 0x22d620f859886b3 0x1faa522c29b0b35))) (q (q (w 0x10742cc4a4788b6 0x292e17e87aa9493 0x21fa32fc0ab0cbd 0x6e442b4a4d8832) (w 0x286650c80e890af 0x293e21a84f90b99 0x20aa528c1970bd9 0x244a529c5070b1a)) (q (w 0x19d425949138926 0x24a649484b294ab 0xd3a52bc63b0bb5 0x11144194a59874a) (w 0x29760bb833e94b7 0x275252fc4190b39 0xb0451849d582be 0xbec4324a618b16)))) (q (q (q (w 0x21964bb887b0d3a 0x27e24bbc03b01c1 0x9bc31349f98a1a 0x189e0c581d884df) (w 0x13e23dac2b10f69 0x19e2531c3ad03f2 0xed424746798cd2 0x215e2ca885694cb)) (q (w 0x3aa533c1ef09f1 0x2cc4fa4a69808a 0x150c1db852093eb 0xa644ed4a6b8a76) (w 0x268e14c89a294db 0x1232448c4351121 0x276a537c17507ce 0xccc13d4a71852a))) (q (q (w 0x4ac0124a7381d2 0x4ae1d18a36804b 0x294a4dfc5f5137d 0x161c4994a378be2) (w 0x1e2e2c4878a9267 0x27fa4fbc5f113ed 0x162c51849ff859e 0x16d62d685b49463)) (q (w 0x4ba4b6c59712d9 0x17d43c9412f8b06 0x237e2ac88de8f27 0x24aa493c591124d) (w 0x163c4a7492b8b1a 0x238e2c488e2929f 0x2192115c1470455 0x180446b48658bf2))))))) (q (q (q (q (q (q (w 0x9562c2825491af 0x262a49ac5891269 0x17e4298498b8b22 0x13042b284c48a63) (w 0x131614d86c88983 0x231a511c2451445 0x162429848c78b1e 0xe0c00c89428a63)) (q (w 0x20fe040883e94a7 0x1fd253ac189121d 0xe942e84a778be6 0x241e2c8890694f3) (w 0x12c240fc81f0965 0xb6c2e84a7b86aa 0x1c7c2cc4a7d89e2 0x1400080a494ff))) (q (q (w 0x163c1f7840e9503 0x25ae04f896a9507 0x2a16059809701c9 0x264a543c20d03a1) (w 0x53435d47e98fd2 0x514354414d8d56 0x131a0a2c14d027a 0x12220a6c58d106e)) (q (w 0xb42034a6594ca 0x8c2034a898052 0xd8441e4a8b803e 0x2894364483d8b26) (w 0x17cc4834a8d80a6 0x2a3e2118472920f 0x14f2489c4cb1225 0x24a2548c1f503d2)))) (q (q (q (w 0x6a2549c4910a02 0x14e20d4c62f0c4a 0xe42312c4ef07b2 0x168254ac43b0866) (w 0x11ac1c84a978522 0x165c06284089533 0xe8c53c4a9b87e2 0x17442d7843c94f3)) (q (w 0x24c35e4a9d8b9a 0x2a860bb848e953f 0x2f45448a8b0dcd 0x159c05f827e8dcf) (w 0x6642534aa38aea 0x7740f082e08333 0x23140d5880285c3 0xcc42f74aa584f6))) (q (q (w 0x2aa646686f6954f 0xdb250ac5951429 0x2fc1404aab8046 0x3a404080ea955b) (w 0x1ffc30881ca955f 0x1ffe2d287348c23 0x12da038c50100e1 0x6940e5492d925a)) (q (w 0x248413f41cb8522 0xa642cd492184fa 0x94631482509563 0x16140c1823f039a) (w 0x134c267823a8c53 0x2ad604d80e09567 0x1b224b4c58d12d1 0x2fc0744ab780a6))))) (q (q (q (q (w 0x2aee3df84089573 0x13c55ec0b70e91 0x2b0614e859a957f 0x18ba4fec9cd13f9) (w 0x9ea311c1870c46 0x15a412e462f817e 0x15143fb4ac38ab2 0x274a3fbc59b0a96)) (q (w 0x16942de49d3805a 0x1eec3378950958b 0x124434886970d32 0x149c18f87348d33) (w 0x1a4c33e86a301de 0x138c33987bb0cee 0x205a18fc5a50a02 0x196c41948178c16))) (q (q (w 0x2e443a830c8cb7 0x19d453d495182c2 0x20cc32d86a10aa6 0x29222a9c3550a02) (w 0x14142ec4a498af6 0xf8c243444d889a 0x169c15985bc8a0b 0x169e14e89c48567)) (q (w 0xcfa2dec5a51065 0x21a439a45d985fe 0x21a651e859a8e6b 0x26ee30084391375) (w 0xdde1bd8377094d 0x12ca1bdc1a3096d 0x12de28088330a9a 0x155a53dc8cf0b31)))) (q (q (q (w 0x161c25245578492 0x241e2318906958f 0x28a564c5f311c1 0x2b2e485890f002e) (w 0x238a566c0330399 0x1c82567c2d10c02 0xf841be41c5838a 0x13542a1437d899e)) (q (w 0x2743d44ad189d2 0xb44300834095a7 0x2b5e180827e95ab 0x12de25b88a912e5) (w 0x78a454c1bb0985 0x9fc56cc2f705fa 0x1f1e12087c695b7 0x2b5a56ec17715a9))) (q (q (w 0xc042f44ad78b22 0x15ac2514adf8b22 0x163428a8a7695c3 0x2b9626484a295c7) (w 0xefe0bb83bf0679 0x2b92295c21d0a55 0x180c43b4ae58926 0x2b9e063827a90ef)) (q (w 0x17622eac58b0ba9 0xb3417d45d9846e 0x25d2574c33f0682 0x2ba4111822d0d3a) (w 0x13c26d8a0492eb 0xd0411682fa95d3 0x13b42524aeb867a 0x1dca576c4d7031a)))))) (q (q (q (q (q (w 0x96c12f87930486 0xcfa3c9c58905a2 0xb14577c2fb0ee6 0x2bc62fa8aeb05aa) (w 0x1e5c53085b1149d 0x1de411186510ee6 0x293e2c482d115aa 0xd0419e82f70ee5)) (q (w 0x1a2c3b9888495e7 0x2342162caf3058a 0x4ca442c5690486 0x1be05a806f0206) (w 0x232a081c5590ee1 0x136c4c74771809e 0xa7414686b495eb 0xb0c1698aee8d6b))) (q (q (w 0x2062161c5fb15d6 0x78a169c58b0322 0x1792575c30f0612 0xdc41dc8aef8776) (w 0x2a961988aa495ef 0x17342a182070ff1 0x162427783d90c4a 0x16243fc85ce8c4b)) (q (w 0x264050800695f3 0xf8426d85408133 0xdfc26d83ec95f7 0x1ac03c4afd8706) (w 0x28542b9868e80d7 0x1804527468f89a6 0x13643b981d8942b 0x382527c19114c2)))) (q (q (q (w 0x206205ac03b016a 0xf4c2454aff8ff2 0x180c4044b018bfa 0x140e28185269013) (w 0x2132347c7d70d1d 0x1f5e57988670446 0x2bce05b816101c9 0xdfa42ac855097d)) (q (w 0xb7a581c3d70692 0x2c1612081f115b6 0x28a1acc3590d39 0x28e04080010176) (w 0xe021acc24106b1 0x6342f64b0786e2 0x3be3a080ee9613 0x3ca3a0c50b097d))) (q (q (w 0x2c02079c1e3101e 0x17f43e74b0188c2 0x13a426b84a49617 0x17b62f681e2961b) (w 0x294a587c1771429 0x17b2588c4d306ca 0x80c3fc8a310e0e 0x13642f6c1d503b2)) (q (w 0x18da518c191009e 0x209412d48219042 0x6442f64b13813a 0x7f60fe85028bdb) (w 0x29620f2c1e50a4d 0x140e25484a50032 0x29662b2856904c2 0x1a3ebc1710fad))))) (q (q (q (q (w 0x135c2f680450076 0x163453b4a239446 0xd1c2534b158a26 0x108c21e4b1789d6) (w 0x2c6e0c88ac29633 0x2c7621784350721 0xe0c1c383b306e1 0x2c86289836c963f)) (q (w 0x7024c8c9910e41 0x15344c34b238406 0x1dc43ec8ae88a9b 0xf642a1477187c2) (w 0xb0e0b882c2930f 0x28cc12388370959 0x10e41658752895b 0x2c961788972906f))) (q (q (w 0x13d41a38ae10b95 0x15341fe4ae18b0e 0xd5628083550cb6 0xbea1fec2050f2d) (w 0x196e2f4854d937e 0x16b42f383bd11c1 0xcf432882f88f2f 0x204449042f995aa)) (q (w 0x83413d49bf84fa 0x93c3da825495ab 0xcf40f782fa849f 0xb5c0b487e70eca) (w 0xb5e1a8838084ab 0x173a1c0c4f105f5 0xe0429d47b58b5e 0xe064af8507146e)))) (q (q (q (w 0x28de1a5819b0951 0x150a593c0290985 0x24e41a3839107a2 0x1b22251c4a30b5e) (w 0x161c4e84b29852e 0x2cae1238a3293a3 0x128a596c77303ad 0x161c44e89330ad6)) (q (w 0x14544b444a389d2 0x1dcc40d81d292d3 0x124c53081911612 0x2b6405886529613) (w 0x13c40d8b2c8ca7 0x2cbe103851c9037 0x22be0af80b7115d 0x130a42bc20710ad))) (q (q (w 0xbec4b4485590aa 0x128a4b4c68b05aa 0x29d456c44a389aa 0x2b461f08ad09663) (w 0x278a599c9331271 0xd1c3fe49e38512 0x2c4601f8b108ffb 0x174a288c5110a71)) (q (w 0x260a219c5af0866 0x147441549838992 0x20c61cf88309057 0x20aa59ac16b091d) (w 0x20c42e5482b8f2e 0xf6c02d83ae9063 0xebe27a83470876 0x14aa04dc09b104d))))))))) (q (q (q (q (q (q (q (q (w 0x119454143db8d06 0x14ae2c989128877 0x2c5a32ec2410cb9 0x17cc48f482789aa) (w 0x14160ba85049227 0x28da48fc5871619 0x17f45684a378b16 0x278e2bf89e29507)) (q (w 0x231a491c5951245 0x1644553446f88de 0x2a9e2cb8aba918f 0x18da15ec5830579) (w 0x209407946378afa 0x20260b8880881e7 0x206a1c0c5f90701 0x11744a8481b89a6))) (q (q (w 0xefe2fd83be92a3 0x1ba442c2411109 0x17d412a406f800a 0x29662ac8a5884ab) (w 0x25f255dc4cd1611 0x4e4030497d8b0e 0x162416e878280c3 0x1be1c7806e8273)) (q (w 0x29023c1c4191331 0x238a4ccc8e115c6 0x2572568c2dd0872 0x155431f4ae382c2) (w 0x14044b989290d4e 0x13842a386808aab 0x247e0c8891e8c7f 0xd02494c4511649)))) (q (q (q (w 0x1c5a533c5cd14ce 0x162444e825d032e 0x19ec25a47178482 0x23d43b244b584d6) (w 0x1cc30986428cf7 0x184e1d2838680e7 0x23d6075812b06fd 0x17aa584c45f12b5)) (q (w 0x14ec21e82050846 0x1f3c27484d50c4a 0x22743fc850f13ee 0x122a29dc5f10b5a) (w 0xa8c18a415b82b6 0x236a170c2e11056 0xe6c1a7448b82ee 0x143c29c437586ea))) (q (q (w 0x14ec44e83e10ff2 0x14e627485ad0be2 0x174282812901c5 0xb7421c8119023a) (w 0x122204ec161013a 0x2792094c42f08ae 0x15cc13f4505879e 0x3f4213453b8aca)) (q (w 0x1896063800681fb 0x78a415c29d0f11 0x23c62c487f911e2 0x27962b5855d0b9d) (w 0x60c3d0866d049d 0x93e1ea84868307 0x78a3a7c9690e9d 0x1b409949f78372))))) (q (q (q (q (w 0xff41a0406d88c2 0x8140f14133867a 0x2c361eb838687fb 0x1b3258bc4390d79) (w 0x1b3259bc4190ea2 0x266259bcb370532 0x16b42c685f308c6 0x266659b86b688c7)) (q (w 0x1a59cc4130eed 0x46408e805701e2 0xe2c1c6847081e3 0x8f641a823c88e3) (w 0x4ca03cc06500f1 0xedc1c84b3b8c02 0x1e9c3664b3d8736 0x2d063bb86d2967f))) (q (q (w 0x260a5a1c601058a 0x2ca42d04b458b0e 0x1be459f86e31686 0x1e9c3d84b298d9a) (w 0x2ca636689991652 0x94a3f2c04f0fc9 0x1cbc1ff860b0a92 0x36c30b86150f42)) (q (w 0x36e14c80ab0126 0xc62129c18904b9 0xc521ffc1dd03be 0x100a2a4c1dd03be) (w 0x9f413f81a3014e 0x182e2b5889c8807 0x36e228813701b5 0x1e2209bc4551361)))) (q (q (q (w 0x106406d46178832 0xa6414e86ca81b7 0x1e261688b1a8d97 0x14fa58dc3cf0909) (w 0x117c58a4b3f8a42 0x23c653e88f0962b 0x1f723b8c1770ee1 0xbd4056810b102e)) (q (w 0x154c2a783548217 0x153e0dd8a3286ab 0x1cbc39d87271181 0x17b626c85ec8aa7) (w 0xb4459885ff0f09 0x189606086248e4f 0x2caa3eec191121d 0x232240bcb2d05ee))) (q (q (w 0x2b42a848c18afa 0xf641c8455188a2 0x2692595c3d114fb 0x87c5664b2d882e) (w 0x2cc655b859a959b 0x5560a781550d51 0x1472085c4510215 0x2fc3b1451d8776)) (q (w 0x2d1e22d84049687 0x2a9c17584450bbd 0xfc44b045df84f6 0x2d2620f8a2a92c3) (w 0x1012284c509117d 0x3c00348bf8abe 0xf642908a909697 0x93a548c1dd0716)))))) (q (q (q (q (q (w 0x180c2ec424f88c2 0xbcc0d3899088c3 0x12f401681bc834f 0x228445d41bd897e) (w 0x253a179c87b10c6 0x43407f45d98be6 0x218e0918089054e 0x169e35b85a70dc5)) (q (w 0x1b8c20f88cf08fd 0xfac3778b0b0d6e 0x58c2d7838d071e 0x1214244816502c2) (w 0x28dc366447f885e 0xde4538883110f7 0x280c20385590aca 0x1d9c07d8123000e))) (q (q (w 0x16bc37186f713de 0x12240b281610b4e 0x10bc242847f07c2 0x101c002836e81f7) (w 0x48e153886301fe 0x27f21bcc9cd06dd 0x48e09185cf0ab2 0x33c1b7892303c5)) (q (w 0x14d45018405139a 0x173c2e8855909e2 0x27bc07c810d13ca 0x1214244838f07de) (w 0x10bc2d780f701f6 0xbdc29b833a81ef 0x218c06780ff0ba2 0x164c50189cd0112)))) (q (q (q (w 0xe3c1f789ef0246 0x5c407d84850b5e 0xf9c0bd842f0912 0x17440ef858709f2) (w 0x22443180ff0b9e 0xe3c09185931406 0x121424485af071a 0x27bc1f780fb085e)) (q (w 0x5bc07b83ea8113 0x12241c6838f0112 0x1b4a044c42f090a 0x218c05f85cf1356) (w 0x48c2c986e31406 0x27bc04489d902d6 0x12242d7838f07de 0x29ea044c0fb085e))) (q (q (w 0x3de1f58aa91616 0x16bc1c6838f02ea 0x22421784850912 0xe341c780f681f3) (w 0x28aa07bc42f0b5e 0x5e437186b71552 0x122424280f901ee 0x20a044c089085e)) (q (w 0xf6c3214083854e 0x3de55b832b0d92 0x5ec37189bd0442 0x1b4a07cc6ad026a) (w 0x1e0c4d086f71536 0x276435b86cd0afe 0x20c07f80f90f1a 0x109c43182a7021a))))) (q (q (q (q (w 0x1bfc07d83c30912 0x121404483e107c6 0x172c27085cf0562 0x1c0a041c5af085e) (w 0xcbc36688e101b6 0x1b0c35e817b0f1a 0x1d4206dc6b70562 0x5c43ca86cd0d96)) (q (w 0x36e35b841901b6 0x3da07cca710d99 0x1ec411080f91462 0x159c1f786f701b6) (w 0x20c415884e10106 0x11dc2d785cf0b96 0x1ab41e18489026a 0xf841f186ff01f6))) (q (q (w 0x20e21784850112 0x122423b8a710f61 0x22621780830f02 0x22406dcab10d6d) (w 0x20e04185790f02 0x115456f408988a6 0x15fc1628b3081ef 0x3ee14c861681f3)) (q (w 0x236a07fc6170d6d 0x3fc37d410d858a 0x3fe30082c5156e 0x3e2091cab713b5) (w 0xcf207cc6cd0c02 0x243c168819715b2 0x180407f80f9054f 0x1a840d18a5481f3)))) (q (q (q (w 0x29d446f8ada81ff 0xf6e12082d10e4e 0xf6c55b88cf14bd 0x18044858acb0102) (w 0xf6e07c81710d6e 0x1bec1ed80fb0d99 0x1f7459b40fb8d6e 0x2b321edc0fb0d6e)) (q (w 0x35c37f86190c56 0x24404081810e2e 0x242c565890f05a2 0x2adc36480331332) (w 0x1ab405580fb07b6 0x5e40b886b70d86 0x180407c813502ca 0x158c04088828067))) (q (q (w 0x8ec408827d04f6 0x65c56c833b1666 0x5c12082d10c02 0x2ae46b890b121e) (w 0x120437b8a9b1595 0x2ac0868ad1159e 0xcc30085b9122e 0x3e61ad84048157)) (q (w 0x1b3207dc4591635 0x2ae055810d8246 0x1742091ca6d0d99 0xf6e1c88b1d09ea) (w 0x29d456580c515b5 0x165c3eb81230482 0xcc05586f70d6e 0x2adc2cf40338c02))))))) (q (q (q (q (q (q (w 0x3e622c80f88157 0xd6c4a98a9b1695 0x131a091c459079e 0x256a1f5c49313ee) (w 0xa9c086447f88b2 0x43601981770c02 0x2adc153c8cf0b35 0x5dc30082c5021a)) (q (w 0x2aa42ce40338066 0x10142b884c6821b 0x163c53b42c58b26 0x14de1d983908a6b) (w 0x8fc45b826f0395 0x1b4c4378035034a 0x1b2435686cd0dfa 0x101c0538b1d0dde))) (q (q (w 0xcc300848d0a6e 0x10bc21a8177156e 0x72c22c8b1c8397 0xbd401a86108397) (w 0x1b3436986c3116e 0x1c0c37786c90d5a 0xedc05c82c50346 0xd9c58a848d080e)) (q (w 0x72c58e886f08b2 0x5dc55b80330c02 0x7342bf82508397 0x18a437d88290302) (w 0xd411f82b1116e 0x22441ee839f0736 0x1b2435686cd0da6 0x2adc01986ef0722)))) (q (q (q (w 0x12242298a651542 0x72c0e6c60102ee 0x180458e84591396 0x211c0e641cb82ee) (w 0x2a842448a6508a6 0x72e0bb86010396 0xdc0348369005d 0xf6c00380bd1126)) (q (w 0x1a622c89ca805f 0x10bc04f802f0475 0xcf40998265040a 0xb4454286511666) (w 0x72c2c48add0916 0x1d1a017c60102ee 0x216436941338ab2 0x22fa0e6c57f0397))) (q (q (w 0x734366423f8ab2 0xbc50a82518066 0x21ac1c8402f82ee 0xbc23f808904df) (w 0x9ba017c60102ee 0x163c5a3426f88fe 0x1804044839086d3 0xe7e2bf86cc8737)) (q (w 0x12742e682d104a1 0x2a2c1bf838506a2 0xe4422c823f13ba 0x22449e8007147e) (w 0x60c31c42518c02 0x1af437d809302ba 0x1b3436486d30d86 0x2adc38180938d6e))))) (q (q (q (q (w 0xb4419a81a103a2 0xdfc53c834705aa 0xbc019801f0052 0x5c40b283d7086a) (w 0x60e1b1860110d6 0x172a1edc56311c9 0x4ce1ed81330f1e 0x59401780330125)) (q (w 0xf6c3c5886b02e2 0xdfc01f8ab709ea 0x180421a8133074a 0x60c381836307ae) (w 0x33a049c251000e 0x60e04981338002 0x9462e085450b85 0x101c205842508e5))) (q (q (w 0x144c1b38a38874b 0x122e0628006884b 0x116c5644537819a 0x71424d45658b1e) (w 0x1a7c350866d0cea 0x12442de850105d2 0x10120e2c4e30b02 0x21a2174c5690aea)) (q (w 0x97a2cfc6410e62 0x93415882b90f36 0xd5622483548b4f 0xcfc2e0c2471271) (w 0x10441aa45c39242 0x34604080d086ab 0x2b62230c16508c1 0x2464120835904a6)))) (q (q (q (w 0x27d44e98b4a84a7 0x2d12308c3610b26 0x116c29a461789d2 0x186627a84aa8a6b) (w 0x18a62d685f11139 0x18ae2fd845b0919 0x8aa306c2890c19 0x74258422b8a02)) (q (w 0x594436401d8966 0x190e1ce84888967 0x14042d280ef0a4d 0x107c51340ef89c6) (w 0x1b2e05c87b88a4f 0x130c25e820d0a3d 0x1d1e14f88f28e2f 0x1d4619e870b0681))) (q (q (w 0xb4a3b3cab71381 0x114c4e6435986b2 0x1d6e0bb875a8f07 0xa8c0ee830505c9) (w 0x1e2e2f9808285cb 0x90445880290685 0x1e5638f887e8f1f 0x1c123dcc0bb000d)) (q (w 0xe403c47059302 0x14261b385088073 0x7740f481f514d5 0x20a6113884c8fbb) (w 0x2b6a418c4671405 0xef420348039006 0x2c9c4a248478776 0x164c1b3883a909b)))))) (q (q (q (q (q (w 0x94e2cb82529077 0x110a346c4930d19 0x114c50148638af6 0xdf61b0837c90d3) (w 0x5e00b8085000d 0xe52042c1430435 0x13cc4c343958bee 0x13ac26b85429107)) (q (w 0xfb61da83ec8a87 0x179a448c2a30631 0xe741c348399072 0x22de092848c9143) (w 0xe2422385a91065 0x1a1c4c64d0c9e 0x30e18680c90186 0x3263078675103d))) (q (q (w 0x123a223c3dd0721 0x4fc3f9416f82de 0x179c597833a8b53 0x17062e0833a8c9b) (w 0x176c35380c90d41 0x761c4801c8193 0x18a1c4c7bb0e76 0x258a031c8671052)) (q (w 0x1a2c599464f87b2 0x164c28447f38452 0x13ae2758ae48a13 0x207e4ac89f306dd) (w 0x26c23abc5970ead 0x1cdc39648298bf2 0x1cd21d9c3b70766 0x1cd628087bb0e76)))) (q (q (q (w 0x1fca39bc3cd0fd9 0x15343cb47ed8bfe 0x163c32d47f38b1e 0x9cc207465b8bea) (w 0x83426142738aea 0x164c1b084930996 0x176228dc51b0a3e 0xe2c50d45d988b6)) (q (w 0x11ac2c7890490cf 0x1324284450d8a1a 0x22ee2c788c28a13 0xa0245fc36b1371) (w 0x230e2cb8249018a 0x2b123bec77d0a49 0x16cc39548d78af6 0x290410887f491b7))) (q (q (w 0x147a2f4c5ad0bd2 0xe9c1a7451f8422 0x134c4a14015802a 0x23e21a7c04f06c2) (w 0xc921d3cb250cae 0x7c00343258ed6 0xc0a32bc0810016 0x7ac1fe43038172)) (q (w 0x107c35b43fd8546 0x227c1f880ce8ed7 0x33e2c7845b080a 0x15d41a9837b1235) (w 0xdee0658409080e 0xee61b683b9126d 0x22a62ca83651151 0x65c25281f704b9))))) (q (q (q (q (w 0xfce1f9869491bf 0x217234ac2a31205 0x162c0438695011a 0xab44468902810f) (w 0x165404385770552 0x21e2c582410926 0x78a046c71f0b41 0x90424981b911be)) (q (w 0xa02156c0870b16 0x165415682410102 0x12940fb82628d2b 0x78a252c58b032e) (w 0x12fc34a84a50d66 0x124c2ca8087055a 0x140c35840878482 0xab62c5819b146e))) (q (q (w 0x222426181bb000d 0x9042498595055a 0x162c4bf4087810e 0x12961f78806855b) (w 0x66c1c8834d0c31 0x149c35b434d8b16 0x19743f182808c33 0x165436486ef0c32)) (q (w 0x12e426684cb0482 0x2aa42d044b9810e 0xfae35983ea8c33 0x240c0f882c10d3a) (w 0x12e42c582410b2a 0x2b6434e881c8d2b 0x114438a46b18b16 0x201e05d86c68e2b)))) (q (q (q (w 0x9042a786b30d61 0x124c2ca81bb098e 0x824358454f8972 0xfaa40ec59510ba) (w 0x2364160869d059a 0x153c40e8081000e 0x162c12085950d2a 0x33436340818972)) (q (w 0x153e403800687d7 0xb7a34ac2410cba 0xb7e12081f1118a 0x1a54363c9e70d6d) (w 0x133426586ef098a 0x314086481d810e 0x132c26684c5103a 0x1c0416f857b010e))) (q (q (w 0x436040858b0b2a 0x1a52363c6c70ddd 0x132c3634695812e 0x1a5404384cd098a) (w 0x204371410d821a 0x54255410d821a 0x12ae0dc8afe802b 0x131c28b87f904b9)) (q (w 0x1c0cd834d0956 0x124c2ca84a5019a 0x43425c858b0482 0x1b8c26286188957) (w 0x133426584ab098b 0x1312255c081010e 0x133426584ab018a 0x1312255c081010e)))))))) (q (q (q (q (q (q (q (w 0x133425c80811082 0xa1228bc0870996 0x1c0dd84c70a3e 0x12ac26284a5069a) (w 0x132426684b90102 0x162c08680870996 0x145c2ca84930482 0x131422c84068a3f)) (q (w 0x133425c80810956 0x1a5628f80870996 0x10f40cd809904c5 0x6ec3fc8af9000e) (w 0xf6c42384c70372 0x147c1c586950c0e 0x20425584c5094a 0x132c26484cd0972))) (q (q (w 0x9042c5810d010e 0x6e628b85950926 0x6ec26385e30509 0x1294235834d000e) (w 0x12e404084ab098a 0x43404384cb099a 0x165424982410b16 0x131420381b90a2e)) (q (w 0x133425c80810956 0x1b12040c0870996 0x1c2a043c6af0286 0x233c4cb410d848e) (w 0x1a60bc80688373 0x594168860105f1 0xbe622a878a850b 0x1ff204dc1670135)))) (q (q (q (w 0x58c03644558b0e 0x2d60af80b480db 0x18aa255c6030ee1 0x16cc07b44b982ee) (w 0xace2c182b281ef 0x193a262c3ef0f05 0x11ac1d944c789aa 0x145e17e86b08767)) (q (w 0x2862251c5ff0945 0x135429c451f8176 0xbce30182f28a73 0xb8a078c15701e1) (w 0x5dc4ca415785c2 0xd1c27542e18c06 0x12fc10181bc85c7 0x16cc09b41bd8a7a))) (q (q (w 0x108c3bd41378bee 0x56a211c17705c2 0x20320adc43108ae 0x257c1ca44eb8faa) (w 0x203c10184be8a7b 0x21fa2f1c58d0ad6 0xd1c1c8462b8e3a 0xdf61be8509107a)) (q (w 0x142622782f50eb1 0x193e41e8a3f0965 0x116c2f9823f0bd1 0x10e416e811c8d2b) (w 0x1d6656c827c8d63 0x12a23b8c5a50c6d 0x1d82254c4cb0696 0x1d862c984930996))))) (q (q (q (q (w 0x6f23c1c09f04b5 0x12f40cd819106ea 0x2b944c184930b26 0x86a0dec58b0992) (w 0x190c436421b8296 0x165c36c437588ba 0xf5422c8486897b 0x1eac57681e287ab)) (q (w 0xbc438a453b8a76 0x1c561d9848c8c87 0x28121bcc379047d 0x10c4213478b8fb2) (w 0x1dcc0e9442781ea 0x189a218c19114c2 0x64c0ec46278092 0x1f6645e88108fab))) (q (q (w 0x7ac41c88790475 0x8ee180833f067a 0x12d23fec4cf06e1 0x6942cd854b0a8e) (w 0x27c04b8888896b 0x156c49d480d8482 0x207605e8a069023 0xe123f0c2410fc1)) (q (w 0x6043f4435f86be 0x138c12f82610562 0xb5616a89848303 0x205a3f4c4d511e9) (w 0xeb427e48178366 0x5cc02641f983f2 0xeb63168648809b 0xd12316c3651281)))) (q (q (q (w 0x9b21a2c6310c96 0x9b6398872f0802 0xde2200c6b31241 0x12449f43798abe) (w 0x19260e187668c63 0x200207bc5fb01ed 0x17ba325c1e3101e 0x67225dc40f0976)) (q (w 0xd1c4f68a9115d2 0x174a0cec4d5104e 0x2a8c3ab46b38ac2 0x1f5602487d48e5f) (w 0x17ec16180630475 0x8ee01081c080c7 0x236a161c41f132d 0xed4037441f871e))) (q (q (w 0x1fc03b83a107d2 0x17a037c065006e 0x89c107807f0742 0x213c49c405f83ba) (w 0x8dc16885890fda 0x1fe3bf88e280ef 0x28d2107c5fd0f79 0x164419f888f0a66)) (q (w 0x1fb454142278602 0xbe458483908743 0x219436643b590d6 0x14ce34e86cc87d3) (w 0x14f61f084cf0a79 0x1b323bfca610d99 0x277c06447bd85a2 0xab2064c2ef034a)))))) (q (q (q (q (q (w 0x1f12156c4930992 0x159c16f44c98bfa 0xaa40f147c58abe 0x1fb645f80068553) (w 0x25ba2dac5b50d99 0x2bc0034801807a 0x1a41cc801015f 0xd02427c97b012e)) (q (w 0x107a42ec2d100ee 0x69437e486d88ca 0x109e22b842690f3 0x22362c784651405) (w 0x7b4542881d000d 0x22fe4bc8006911f 0x63c4db80b5015d 0xa444a640af84b6))) (q (q (w 0x236e0af888e816b 0x237e04b80b31379 0x7fc3aa88dd04b5 0x13c52748dd85a2) (w 0x27d41f8866a91c7 0x289443a80070492 0xdfa335c0bf103a 0x205a40ec02d0042)) (q (w 0x189c27e481789a6 0x136c4c787d50c62 0x180c55b8627846e 0xcc313463187c2) (w 0x200a313c3e10c06 0x165c48c827b0fb2 0xa9449047d595b2 0x26fa152c8bd05ce)))) (q (q (q (w 0x18c42cd42e78b82 0x100412082a48b83 0xcd44c7853f099e 0x1f661f086030066) (w 0x23962678361001d 0xf8409185210a81 0xe3c22080fa8247 0x1702479c5210716)) (q (w 0x14fa2e0c03311aa 0xbf419681f711e6 0xf84301803315b2 0x8a419a85c2865b) (w 0x1f640ee88f28b87 0x165c1f080330a7e 0xcb42e18603067e 0xcb640485970c06))) (q (q (w 0x21142f5856f0801 0x10062cb830108b6 0x66c342800b1441 0xcb40fb85c1054a) (w 0x20242cb803305ce 0x189c1f088e50802 0x13542e042a58c06 0xbdc17e89390246)) (q (w 0x189c3018401054a 0x220a091c3e111ca 0x205c58342a58466 0xe2c00084db0092) (w 0x1ff458142e78692 0xe2c0008047140a 0x106437b432d8692 0x1adc2e0c59d0693))))) (q (q (q (q (w 0xcc380857b0b87 0xf841738ab70bd7 0x170a173c123065a 0xcb62bd86030846) (w 0x170e2bd81770b85 0x170c24788090881 0xf843018631065a 0x48c17380330e02)) (q (w 0xd243a641238dfe 0xcb6019870105cf 0x202421184410ef5 0x17ac301803302ee) (w 0x8400f827a8b87 0x170e2e186fe8bd7 0x186c06c884b0ded 0xbac2d285db0d4e))) (q (q (w 0x1e1401880910e06 0x7dc3ed825b1222 0x1c04230823703ea 0x4d41a486030066) (w 0x9e429d409190ee 0xd6453084310b16 0x1b340488ad909fa 0x2bd427f86b70532)) (q (w 0x8dc26d84ab15f6 0x180c01985c3156e 0x21a41c840918dfe 0x2104434893c81b3) (w 0xe420fbc597018a 0x165c06684c5081a 0x9e40fb800684f3 0x2cfa048c1230122)))) (q (q (q (w 0x2b6417e893909e6 0x1f520fbc38b05ee 0x136c3eb82a50a6e 0x148213cc6030066) (w 0x13cc267853f0802 0x1f540ee82331106 0xf8430180331012 0x9e629b82790716)) (q (w 0x2aa14ccab70659 0x1c042bd83491196 0xac00f86b70066 0x150c53d40ab8176) (w 0x1adc1a48299046e 0x180c05580070162 0x2a9429040ab87c2 0x1a3c5258afb054a))) (q (q (w 0xe2c301823709b6 0x2ac14cc29905ef 0xe8c4958226865b 0x5dc170877b08ea) (w 0xf84301832d0d6e 0x6fa113c38d0716 0x9ec00382330ca6 0x180c50488af067e)) (q (w 0x8ce0b282ff05ee 0x1ada17bc74d0e01 0x2ac11382330532 0x1bfc091809104f2) (w 0x24d436640918dde 0x1c9c168807e8157 0x2924380407f8bfe 0x89e4fa81be8247))))))) (q (q (q (q (q (q (w 0x8ce39c8007137a 0x254c40e886706a1 0x2fc14082090466 0x1e0a13cc2410b2e) (w 0xf441d24195832a 0x824119827906c6 0x9042cb80bf0502 0x200c34e8517032a)) (q (w 0x2fc47582090e46 0x1adc3ca85d70b2e 0x24437786ff0d9a 0x9e621686bc8467) (w 0x48e09182330e01 0x1be2113c227000d 0x2632091c0910246 0x8ce19d878512be))) (q (q (w 0x1ec23880430915 0x14fc26a81f909fa 0x1cca03dc3e50a82 0x2fc2bd871f04f2) (w 0x5f20fcc1350e02 0x49c2d181f900f6 0x242445881c9088a 0xac412085f910ca)) (q (w 0x24e41668ad9059e 0x82c0db81ab0582 0x1be4381869d041a 0x9041a1870280f7) (w 0x8cc1a1407b80f6 0x1c0c18085f90f1e 0x24437f812300f6 0x1ee36682410dde)))) (q (q (q (w 0xf6444184cf03ed 0x67c2788a9d0602 0x2364251833b0222 0x242c42e807700fe) (w 0x162439382d1121e 0x1b34120807b0bfe 0x1ee37780910dfe 0x1ada03fc41d0d6d)) (q (w 0xfcc1c841119452 0x27c04b854e8247 0x5c403141278482 0x72629b87ec80c7) (w 0x72400381bb0f7d 0x72618082d48377 0x1bea0fbc3e10f15 0x26435e41f98b02))) (q (q (w 0x5be21c816e8417 0x160433686931041 0x2cf41c2423389c6 0x1a14cc3830982) (w 0xb5618682d1817a 0xb5616a80b30619 0x229a17fc0b908d9 0x28fc007432d8f3e)) (q (w 0x7c0148298867f 0xd9c42688468053 0x144c23587f48533 0x212458e848e86b3) (w 0xdd20bcc17900d2 0x92c091437582ca 0x5b611a816c8247 0x14d41d988b7108d))))) (q (q (q (q (w 0xde211ac45b0bb2 0x92e2ad823f15de 0x17941c583b710a5 0x23f21bcc41f0e56) (w 0xe8e2de838d8e7a 0x243415981850689 0x138c4c981a71312 0xaf42c1866d0a02)) (q (w 0x16f434f86930b4a 0x12340b58440830b 0x69e1c7838b090a 0xace1c88a3f06bd) (w 0x1d0c34883c50711 0x124428084e30c6e 0x1df400e42bd8b4a 0x113415e842b08f2))) (q (q (w 0x138c2d284910b7a 0xd4c157401d8a02 0x6660f78198855f 0x3f20f7c58f083d) (w 0x1b3207ec3ef08ce 0x116c39542bd859e 0xb3e2af855b11ee 0xd160cb82cd04b9)) (q (w 0x160400e873d0ee1 0x1cb41dd87f4803b 0x18321afc58f08d6 0x236436643898c1e) (w 0xf661ad82fe878b 0x27ea1f9c4cf13e1 0x79424d440186b6 0xf7426441e589ca)))) (q (q (q (w 0x143c4f585e6883f 0x6060c086cc8857 0x10b61c78465103d 0x4ba122c2450d99) (w 0x1b22097c5bd0e7a 0x233c55d8081114a 0x105c2d08881073e 0x2aa41d082a6873f)) (q (w 0x1b2414885a10e3e 0x1c7c53d43a187ea 0x1b2458788e30863 0xfd414482910d9a) (w 0xb2a226c9c70d6e 0xe443d1805b00fa 0xf9c2fe8b0102b6 0x1f60828b1702c6))) (q (q (w 0x1af4105806500b1 0x56e4e386d280b3 0x1b8a04cc09901e1 0x45c07140f18f4e) (w 0xd24415411792aa 0xebc37d81170d6e 0x93c1c8805b0072 0x11740b18105162e)) (q (w 0x21240b786010dc6 0x2d2435b403988ae 0x934358879b022f 0xe43778aa91652) (w 0x5bc02d86010dc6 0x117442483910dee 0x2c5c127847708ae 0x56a01cc163020a)))))) (q (q (q (q (q (w 0x298c09886b712fa 0x46c21980650f36 0x1b3416e80990232 0x1fec37b85af00fa) (w 0x212407a87c10abe 0x58c0828b17090e 0x15fc440405b8072 0x1fec37b805b00fb)) (q (w 0x121c1f188490dde 0x4140b18b170072 0x12e42fd83b28073 0x26616c86cc80b7) (w 0x1b3207ac1890d99 0x984366411984ba 0x4c614186cc8237 0x1b320adc7230d99))) (q (q (w 0xb04366416384be 0x62616686cc82df 0x1b32127c2630d99 0x284366425b84b6) (w 0x29612680a48143 0x1b3204bc0970d99 0x162c366409f813e 0x63e0c786cc84bb)) (q (w 0x1b32120c2410d99 0xb1c36642438486 0x98616486cc84bf 0x1b320c8c1910d99) (w 0x66c3664197832e 0x68612681a08337 0x1b32131c2dd0d99 0x1ea4366428385b6)))) (q (q (q (w 0xb1e34d86cc8583 0x1b32164c7db0d99 0x201436642cb9032 0xb6641286cc859b) (w 0x1b3216dc6610d99 0x1d7436642dd9116 0xf9e32886cc875f 0x1b320f8c1f10d99)) (q (w 0x1bcc36644338ff2 0x119e43e86cc88c3 0x1b32104c2090d99 0x1c1c366446d90c2) (w 0x11e63f786cc88e3 0x1b32245c24d1179 0x34c366449b91d2 0x131648b86cc81a7))) (q (q (w 0x1b32272c9190d99 0x243c36644f19216 0x13f649386cc89e7 0x1b32290c9250d99) (w 0x240c366446f88de 0x14fe47586cc8a77 0x1b322a1c7550d99 0x14c4366454f8fa2)) (q (w 0x7b60f686cc8a63 0x1b322c0c9af0d99 0x1e3436645839336 0x23e04786cc8b13) (w 0x1b322c5c7390d99 0x27fc366425984b2 0x16f651086cc8b47 0x1b322e1ca850d99))))) (q (q (q (q (w 0x934540460d92d6 0x189e56186cc8c37 0x1b32318c65d0d99 0x2b4c366465195ba) (w 0xefe1df86cc8ca7 0x1b3232ec7c70d99 0x22143664661960a 0x17562ea86cc8d0b)) (q (w 0x1b32347ca4f0d99 0xb4c36640f381e6 0x1a6e4ba86cc85a7 0x1b3234eca150d99) (w 0x40c366426584ca 0x1ac63c986cc8207 0x1b32379cb0f0d99 0x296436647079626))) (q (q (w 0x1c9e51186cc8e47 0x1b32395cabb0d99 0x4e4366472d94a2 0x55e12681568273) (w 0x1b3239cc91f0d99 0x27436647558f12 0x14e629c86cc813b 0x1b322f6c5ed0d99)) (q (w 0x169c366475d91e2 0x94e12986cc8b4f 0x1b32179c2f30d99 0x1e3c366477d95f2) (w 0x145e28b86cc8f0b 0x1b32142c2850d99 0xd3436642df85be 0x20604086cc869b)))) (q (q (q (w 0x1b320cec24d0339 0x1f8436641bd837a 0x1e2640886cc849b 0x1b323c1c7830d99) (w 0x49c366478b901a 0x2be05786cc824f 0x1b323c6c88f0d99 0x236c366478f90ba)) (q (w 0x1e7e3e286cc8f27 0x1b320cac1950d99 0x82c36647a3909e 0x1de03b86cc8417) (w 0x1b323d4c8df0d99 0xab436647c191c6 0x1f1646e86cc855b 0x1b321a2c3450d99))) (q (q (w 0x42c3ba405980b2 0xe12366c6f70d86 0xf84301877b0fd2 0xa2434e477582ee) (w 0x124c254469d956e 0xf0c12b89728953 0x1404244848f088a 0x14041fb874a84af)) (q (w 0x55c21943a38746 0xd4424e87f30eca 0x454582b306fe 0x8d4044845b019e) (w 0x17641dd83cf0716 0x17cc2c782cf106e 0x33e2b285350422 0x55e121825f049d)))))))))) (q (q (q (q (q (q (w 0x265451f883d03dd 0x17ba0f7c45b091a 0x144c26982c51136 0x15c42b6840706ba) (w 0x8d61b08593080a 0x24f212fc17703d9 0xe42162c42f086a 0xa9a0cec19d0a0a)) (q (w 0x115c371819d052a 0xf843bd84870c06 0x6760b084af0bae 0x6143648abf0da5) (w 0x1b8a0c2c373038a 0x1c040e2c6011182 0x123c2438445030a 0x67437f8161147e))) (q (q (w 0xb3e46486e2833b 0x25721fbc58513b2 0x6143808161038a 0x115c1fb41c58dfe) (w 0x1c040e28b1d033a 0xb3a0c2c6ff030a 0xfdc58e895d0c02 0x614222858502c2)) (q (w 0x13c157419d8df6 0x19bc364874b11f6 0x1a5c34c83c30f76 0x228c3b887430d22) (w 0x1bfc27185a5095e 0x241d883ac838b 0x19b43dd89930e96 0x126433f867d072e)))) (q (q (q (w 0x108424383c30a4a 0x1c0427181c50852 0x16140c28445033a 0x5841b986fb0922) (w 0x61625788a30dfe 0x1ada0cec4ab0741 0x9400841c5938e 0x3a41598ab3091a)) (q (w 0x10bc1028a3f007a 0x2cec19e83e70b16 0x1e043de865104ca 0x11dc18d87b110d6) (w 0x1ec434e89db0c02 0x1bdc1cf86ef038a 0x4618d86fd08ee 0x20ec20683f10305))) (q (q (w 0xa9a012c02f162a 0xd841eb800f0996 0x278c15d80608307 0x18e431e87a10c3a) (w 0x1af40548a9f02ba 0x1ef40b142af85ea 0x22c15782b38f02 0x24c1f8883f0ec6)) (q (w 0x1c0c24284450306 0xe4434a839307ae 0x9bc0b88025163a 0x20f436181790d5a) (w 0x1804133864f06c2 0x1adc14986fd0b26 0x1682012c011005e 0x5e6149808b8692))))) (q (q (q (q (w 0x1ada0c1c8cf0885 0x1f04369826f82f2 0x1ef438f8a7b05a6 0x71436942af88ee) (w 0x1bdc37c86f30066 0x227453d41c5855e 0x1ce454b86c8855f 0xabc2b589810df6)) (q (w 0x1682157c5ff0f7a 0x1b2215dc6f7089a 0x1d3437d82910f82 0x1e4c15d87011302) (w 0x6942aa42bb8d86 0x1144085871f004a 0xb3e22683f505ea 0x1b0c142871f0575))) (q (q (w 0xfd40e286c9059e 0x63c3c141c58dfe 0xa444d442bb869e 0xaee37d82bb0d92) (w 0x124c29582990e2d 0x164c15d87c10996 0x1ef42eb826706c2 0x26a214cc1c50dee)) (q (w 0x1bec0308a9304d2 0x149439b87c10732 0x187c34186690d92 0x1a8c3528219043e) (w 0x228c4b987cd0d4e 0x1ab41e682990dfa 0x5cc17a844f0d7a 0x1e3436187b102d2)))) (q (q (q (w 0xc6c0e286f70f26 0x2431140618dfe 0x1a4c2dd8233056a 0x199c3328219042e) (w 0x7161e684e30e6e 0x85e2f283330bdd 0x15bc4ee858b0301 0xac412d41818ab6)) (q (w 0x1c349818f04a2 0x1494373867f0b16 0x60410b84ff0426 0x1c0c2c781c5088a) (w 0x9e4356801d079a 0x138c09a87b102e6 0xc6c1b986ff0f1a 0x70c0fc84af07ea))) (q (q (w 0x13c16386bd0f52 0xd8c4a1401d8df6 0x7640c0c18f000e 0x1ea400e823709b6) (w 0x1c742d0401d809e 0x84e14889c0838b 0x163c2d984650bc9 0x8661bb8404842f)) (q (w 0x46a119c51b0a55 0x1e7a128c23f05d2 0x1832134c757017e 0x15a408d429982ea) (w 0x116c38a42b58ab2 0x7262fa81c88577 0xe2c1c7844114c9 0x12e41ce875a858f)))))) (q (q (q (q (q (w 0x8a419d42cf88b6 0xe343ff42298bf2 0xf3410f87ca85d3 0x9140b1421f8a02) (w 0xe363cc80ea86ef 0xbca1c9c67908f9 0x44c1c3416582ca 0x171c28884328227)) (q (w 0xe5e28b827a85e7 0xc921ccca3f0909 0xdea192c8b905e2 0xbe41cc437b8b2e) (w 0xe421ccc45b0be6 0x14d406784350a26 0x13241c843a18732 0xf84381845b0a1a))) (q (q (w 0x1c0a1d6c6010112 0x99c04483ad0742 0x35413780d50c02 0x1adc0bb83b48113) (w 0x22604487030c02 0x5dc30082570021 0x172c36184e105ea 0x1bfc51f85af0252)) (q (w 0x224300877b091e 0xe24353412982ee 0x67437f806112e6 0x1b0c22282f5015a) (w 0x2c741e78ae3091a 0x180437b80110252 0x166a008c1770112 0x5dc00885790d3a)))) (q (q (q (w 0x120420240118d6e 0x17342e885630ada 0x4401786b68253 0x4414982a68023) (w 0xffc19d419d89ea 0x14426d81cf09f2 0x24c1a8800506fe 0x3ec2e484b300d2)) (q (w 0xf3c1ad8a2d0c02 0xc09940fb8736 0x1cc40ae86c28007 0xc406b86150267) (w 0x13641438a9f070a 0x12741c240318eaa 0x3e4018805106fe 0x24c07d800507e2))) (q (q (w 0x29c09a81710006 0x103423f80690966 0x6741cd835b079e 0x2242eb860104ce) (w 0x1ef2001c01101aa 0x11fc11f81291342 0xc300835b08b2 0x278c09986328063)) (q (w 0x174415887bd153e 0xc41cd8375086a 0x22430080031376 0x5e400840038022) (w 0x1dac37740038006 0xf9c55486cc8023 0x194455b8285067a 0x180401781770de6))))) (q (q (q (w 0xc64d087bd0006 0xa4c028c9e70ddd 0xc01886b700d3 0x2260c7825a8007) (w 0x96c122818f000d 0x24e3c0858b02c6 0x35e58a8b1d0ea5 0x3ee0018b2d0dc5)) (q (w 0x4a62e688ef0b9d 0x4ce47e873d1171 0x1b220aec07f0b31 0x9e4380419d85a6) (w 0x12fc59084c2839f 0x99e1b0836884af 0x10f2137c17714d1 0x1f12142c38b071e))) (w 0x143c7810a62 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139103321989175),(7,1044949476249747589),(8,13423018073),(10,73753182891143743470338189),(11,98417364869254),(13,108312969494662),(14,4624921764605117210218205887127604),(18,9335065921727062917175),(19,532369531816794499237045960839),(20,70126220915305778919956615),(23,1139534415212847257),(24,1139534413736124471),(25,139103321989303),(28,1139534411454455953),(38,905329638242435217),(40,13422231577),(41,15099961385),(44,4219177004745321274628355721166876),(45,9408852905719422787737),(47,3914977999496187675971710406951044),(48,626470202844039693329924284468),(49,77078097879504493567467677),(52,13422223385),(53,62870599701049876713406600),(54,8301967182756440096913),(55,39881383628527908515178591336019402887),(56,38388006967746293205024816),(57,97019248719316160239206408),(59,1139543209829343284),(60,62870046294216368882516103),(61,869295340913229876),(62,5839069237),(63,10201342041),(64,127008962437172),(65,1153060607929073883),(66,96716463925153882192470033),(67,8264852992934283845665),(68,846769648611401780),(69,14361755673),(70,15034138680),(71,968358592548855860),(72,1013416031312281672),(73,9334899270945980071988),(75,84122639949876),(76,103915459944500),(77,8117414155484079988869),(78,42041399413999077003695193706546102324),(79,84122639835188),(80,86321663090740),(81,824244503850426503),(82,702643465285042229),(85,77380587633869974691758132),(87,58337607533373330939871284),(90,563003285574180905),(97,1040453574142976132),(100,38387453520367191903887401),(103,5172640919135090053105432059625624),(104,7895918115861831000198),(105,7896012694752540540980),(107,9408979022453518639292),(108,9076811512392583839894),(109,10201497653),(113,7416307274094698725521),(119,38388006967746293205008432),(120,12885622837),(121,9408623198495705374772),(122,95119098552372),(123,1148541614736023735),(124,9076811512392852299977),(125,1139534406621929527),(126,9224362949183750496415),(127,1724970473886638178),(129,135802303709236),(131,2576175538829464527169595507990557),(133,4685869359321949069343),(134,860288146155643045),(136,10201268277),(137,70125372288514442816274564),(139,10201145409),(140,1098981675118133300),(141,1098976176620339252),(145,74357940935334443680751763),(147,1040432129505402932),(148,633901773896676373164203671724),(149,125359158239381),(151,314474553079777631738687561757),(152,95118292983860),(153,314474553079768619039928582175),(155,1148550411634614491),(156,139098758209588),(162,711654512695975969),(166,77077544414117043620905126),(170,702640713217089569),(171,9002853371271070253108),(173,1107989974219931700),(174,10201497697),(177,1098981675118002228),(178,1085491218207727668),(182,9445602263832808628369),(183,106115557187636),(188,14361747481),(192,4706083593692280828364122213122100),(193,15301615703),(194,4868342873543808695749678541365301),(196,106115557072948),(199,92919806599220),(200,125905424130100),(202,846771847970201652),(203,125905692565556),(204,8560320682279919001733),(205,125905155432500),(206,1031427681042202664),(208,1026915284114505781),(211,77380550627781392704594073),(212,17531416839961858464342022),(220,125350231597081),(221,8523364136589078970500),(222,596759038729724023150615117876),(226,13422567480),(227,9371810785588952809630),(228,9408979022450968158381),(229,12214763573),(230,1490997),(231,138548934877277),(237,213858904293420),(242,911231467592139176660731445293),(246,905311496300437556),(247,9445881507353758081184),(248,1098976177224319028),(249,125355601207437),(251,633898146455049152787792527496),(252,15301845109),(254,115465993148859566883962927),(255,9408979022453853921468),(260,1107986125392363572),(261,81922609283100),(263,76473450493253093336817872),(265,8389058601),(267,1153061708313092311),(268,4990057139416048119476405591638153),(269,96716463925153882192453649),(271,314470925933356883127793164305),(275,532374971835372787530464280708),(276,9408924951217691918511),(277,314470925933356867184471965727),(280,106115355779217),(281,76775645023141755612676297),(282,9408879931166014693577),(285,1035927981531652233),(286,76775644847480476873769104),(287,134705074331846),(288,12282388532),(289,12550823988),(290,12013690932),(293,633902378212016725990781411528),(294,968374536339898420),(295,9002857882567748780084),(296,8191322751509583790132),(297,73752407965739419503345716),(298,9408979022450967945369),(299,5172623585556725316543522345894022),(300,626468994951359375908891959348),(301,103365100077108),(302,16443547700),(303,8301940162807540523060),(304,139100906020916),(305,139100905775156),(306,9335065917326802190388),(307,9408879932815282159817),(308,67103315953355358341333044),(310,1022565072027804383796517068822),(311,8301904120816382148741),(312,160950945523586523114898718742),(313,74357129229051205103542439),(316,85770296369245),(317,104465886920854),(321,139100905906228),(322,123160135065756),(323,77078356160944772532568116),(332,1013394038529761332),(338,77380144830927622167339181),(339,1867832),(340,138001394286764),(342,1085494519158644788),(343,9335137974916007518260),(345,1139516820543406132),(346,135800693096500),(349,9445881507353758130336),(350,106115556941876),(352,1139511321575981108),(353,63776573808665),(354,9335065932723656401095),(355,9445867996554338762908),(356,8560158540048412770356),(357,1098981675453677620),(358,1139511321575858228),(359,9408852905719288570009),(360,968358042658816132),(362,1040453574142926980),(363,574473094674898860917516206212),(364,103915527053364),(365,9408979014204630761524),(366,103363288014900),(367,74357940782199408342237236),(368,8892344075503443386521),(369,9003096602489420095689),(370,9408974489714014150812),(371,117656133238809),(372,38388006967746293205024828),(377,5132046388157991812474359244103732),(379,16912154680),(380,140204712927451),(381,140200686117036),(383,968387732626989209),(385,968380033428299912),(390,1040453574142902404),(399,108505778346419773397311553),(402,314474552120375782776435376159),(403,314474552120375782775898505247),(406,74357498236005668173193351),(408,140200551833772),(415,8560302679977648242821),(417,1148524020133937318),(418,9003042538399747907636),(420,14362026009),(422,76473007717344430653481012),(423,69823878766426878540718212),(426,4685981958111478079561),(428,77380661434359820211380431),(430,9408884439714182586569),(431,9445881522746920943823),(443,1098981673104728116),(444,42540468503563585849316579985233526940),(445,886432171444276624987261878375),(446,8892371100951109099721),(448,9408979020804318355649),(454,720662262310830132),(457,13245199145770534174752),(458,77077913376038260135559344),(459,8449478081103512387636),(460,9408979012007419896009),(463,1139537712270467145),(465,7261417112660377789407053335945276),(466,628947897159989211547749826710),(467,314470925933374897526839713823),(471,1148518520964980788),(473,1153061706769506511),(474,9445881522747591958688),(476,631424986976031819071848169606),(479,77077322904563871630131252),(482,1098981675117879348),(484,106389051217824415410806801),(490,8302025743298712567953),(492,968387732828315801),(493,138003139313814),(499,1153060604707446836),(500,1148550409083945012),(501,1040449723704950919),(502,8855446084306689687696),(505,8892402627247341117606),(510,12819341489),(511,1144019320927789214),(512,7933032307332046069895),(513,40877614981350712287078843122203680841),(515,122060220711062),(518,1013428127551529110),(527,1139543211977195725),(529,77380144799410121357140121),(530,9408884439714182652111),(531,9224385467181551575197),(533,633902378359595188228338614447),(534,9408947489558740263112),(536,15302656214),(537,139100905914420),(541,1148538315932745878),(543,138553499295900),(545,7785422935),(547,1085491219885859022),(554,9335097462319832735945),(560,9445881522745175892020),(561,77078356151939224693342367),(563,1148518521837371444),(566,9002812836675132104756),(567,9408979020803176914996),(568,124807187562548),(572,124805576818740),(573,240188780772721991280060792854),(581,1135011021691519029),(589,968361341596360756),(593,9335137994714801250492),(594,76473634987712128990503090),(595,1062977070777794724),(596,9003051565391755378821),(598,77077581330118790929023142),(602,3800344565246702575657),(603,945894395627069980082441085022),(605,42374213577181429352227435052864430230),(606,1112515566226948150),(608,1071984270166769830),(610,16442687540),(611,9445818459157327061168),(626,968378385771446324),(627,905316444572688532),(629,633901471333153050184327495877),(632,1139516820878950452),(633,1139516820879081524),(638,9408979020803646873652),(641,73753035317191153793925269),(644,314470019017590703177699950623),(646,1148557009375387855),(651,1031430430359216180),(653,76775645059170552631640265),(654,1080995317645107374),(655,968374535937269895),(656,1148557009375043636),(659,4899282969),(660,13577312605486161862673),(661,1071983720276877513),(664,9408979023553701093428),(665,106115557081140),(666,1148557009174143191),(667,118209782145156),(668,9408979020804116783156),(669,1098981675453546548),(670,9408924972110761763009),(671,968380035038961716),(673,1148557007965921332),(676,864796144030818462),(678,1148557008569901247),(679,9445872513899069415476),(680,124826276740054089982205983),(681,1022576859644949537476464681022),(683,63475357754257671850197139),(690,1148557008301646014),(704,1031427680103465012),(705,77378373745313420347080756),(708,9445872513898734166068),(709,84122639843380),(719,1445689569004937238),(721,8117436673482284015668),(723,73751042726502087084449844),(724,96718751334929821528743961),(725,1720444884026376251),(730,9408969986661927780404),(734,1031424930988851252),(735,9408965508355497582782),(736,117655529259033),(737,968361891083739188),(744,1153060608667254972),(746,8449478078354129362996),(748,77078356133924276428005582),(750,14093884496542821785631),(751,115460348697398782632910958),(753,77078282337941882249027756),(756,77380661434359821083853020),(757,104465886683271),(758,9335083936123962064948),(773,9445872508951536099516),(774,720660062750679092),(775,3547447),(776,574474001627545014367587459225),(777,8744801640414845673608),(779,1139543212379906212),(780,14362935352),(781,85771907293237),(783,3547423),(786,100615985488004),(787,135802303840308),(788,1148557009375502524),(789,13422796897),(790,8560329696077853892743),(791,968378385771577497),(792,1031424930250530868),(794,720662262310830213),(795,14020088513050473963612),(797,3137847),(799,71633171859247264581419046),(801,314470018648552225717470101535),(802,3547457),(803,8892371098750474723463),(804,15100518441),(805,631423173033954123608812273836),(806,42540468498610616544949466179386720444),(809,1139511321576022068),(810,122609975935006),(811,10134659209),(812,38386973832971928157290518),(813,77078356178959722744570049),(814,1148518521434718260),(815,572004985794191385),(816,76775866442592142153121844),(819,279807093454717276362448961568),(821,968384433085481113),(822,3416421),(824,3121511),(826,3449191),(827,3481959),(829,77380661434362020106969276),(832,34156213174254881468710950),(833,3481969),(834,633902378470167539337678536756),(836,93694961046367352297766943),(837,139101174472878),(838,8560329707622524969126),(839,8449514115398290702388),(845,9445881489758484693044),(856,9408978994411810750516),(857,9335178530961013309619),(858,100065759207481),(864,5645379301272462032926),(867,13423018040),(869,1013428126947205273),(883,8191322753158112985223),(898,125358687584342),(899,783716505653289012),(900,13422723159),(901,105015844151461),(902,13422796887),(909,96716463916146683877253149),(910,13422567513),(911,15034138713),(912,1612349146651205670),(913,9113736533433572950068),(914,14093884498192089145375),(915,9335137994712653439028),(916,110511187443849),(917,9335092958717990477876),(918,9335097462319832473652),(919,999917327528419481),(920,3383607),(921,2535603292888472296343975930331168),(922,15237582624166085443646),(925,3383679),(927,87421443301508),(928,74357830281905344559308966),(930,130300450308196),(931,6509895705),(932,1013397337601654920),(934,8389328952),(935,9408979022453518598337),(936,9445602263833949544608),(939,999917328870596761),(940,9076667379610442629286),(942,9445872508950931685428),(943,63778184683576),(944,1040457422434017446),(946,9445881522748867313852),(947,15100870781),(948,14093884496543291547703),(949,10201276489),(950,309521886228302928163606331430),(951,9445818464106941358256),(953,106115355779241),(954,72846082571946966780158088),(955,5906030645),(956,9445818439364976648352),(958,9445872513898734010420),(959,1031430430090666036),(960,16980549684),(961,846766900167876660),(962,1148524020133584948),(963,968384434159108228),(964,137999716352052),(965,9076694401206528942132),(966,968384431541919796),(967,9445872508949119631412),(968,1148522370866495638),(970,15034138749),(971,9445881522749001294014),(972,86321931657268),(973,84122639171612),(974,1044947826982305928),(975,7785390790849267400756),(977,604183654510781187113362686004),(978,100617327526020),(979,5906112565),(980,7933005268139210072116),(981,855784546259771542),(982,1040435979809603759),(983,14130498728525914570784),(984,88520954478656),(985,8892375584755768656008),(986,9445872510600199495868),(987,8449622213886123122823),(988,824242854582960260),(989,3383655),(990,139101174472756),(991,116010759012502),(992,8449514115398290841652),(993,77682560577619534917410966),(996,9445881507353287975065),(999,9445872513900143747292),(1001,72846562326919316090921136),(1006,77380624486820780614983845),(1007,84122774044702),(1009,100615582834820),(1010,8892235973167320187033),(1011,9445872482559699689625),(1013,999917328065290393),(1016,83023128215684),(1018,9445881522749001547998),(1019,4685896367175817945126),(1024,905311496703254663),(1025,9076667379610174193814),(1027,1040432131183157383),(1029,9445818464106941382829),(1031,140204578291884),(1033,633901471333153050184327233708),(1034,9076653868811292082326),(1037,69822882543159460287029401),(1041,1026918033095172228),(1043,1085493418036633764),(1044,9408965510005369061569),(1046,702645114888167556),(1047,4686035992508094652447),(1048,1108005919286091926),(1049,14093884496544566927454),(1050,1144019871287582878),(1052,7416311780993062330500),(1054,1040455223679312073),(1057,968374535937269908),(1058,9408965501208202059959),(1059,131406069620886),(1060,123709689569425),(1064,1107994922022486151),(1066,628947897750361596845895303334),(1067,8560329707621518287023),(1068,7785078837),(1069,77380661420849018577494191),(1071,38388006967746293204910118),(1073,8389402711),(1075,1144037465621373086),(1076,1108009218089869462),(1078,77380661402831324217827543),(1079,9445818456958974943392),(1080,9445746396066401747101),(1081,905311496569036933),(1082,87971199107205),(1084,126447528517671),(1085,8560320698774203703348),(1087,1024088),(1088,7785341001),(1091,1130538761300140182),(1092,9076694401208206639236),(1094,140202431144086),(1096,9371806280889344049310),(1097,91819959591047),(1098,77380144857962415681773744),(1099,2064501),(1100,2064472),(1103,1148541614467629206),(1104,8560284658432313163912),(1105,131956831412335),(1108,8560329705973458854023),(1109,13577375657532561612848),(1110,105565330546729),(1113,1612345298226036774),(1114,7785226265),(1116,14093884498192089227295),(1117,9408924967162288283820),(1119,720660062952112260),(1121,118209782268051),(1122,1148518522240204950),(1123,9408965508355497320620),(1126,13422501975),(1127,1867893),(1128,5192928284428498061084938158391454),(1129,7785160759),(1131,1711437685778645052),(1136,9445881522749001416894),(1139,15301541944),(1142,9445881522747390746814),(1146,564567458740417980666567925896),(1149,13134644792563942072388),(1151,14020660528478205911100),(1152,1040453574143393993),(1155,1148557008301383839),(1161,9408979023553701355727),(1162,9408924972110828986569),(1166,118207567093831),(1172,115457101755155196991250463),(1174,108207052178234428816678950),(1175,122060219670551),(1176,8560329699926614810760),(1177,9445872508951535780027),(1185,8560316181430479683716),(1187,8892375589155761168519),(1188,594281344819589377503037358216),(1189,8560316185279173566662),(1190,68725987008568),(1191,633902378470248625024578281678),(1192,1040455223410417817),(1193,999917328266616967),(1195,66498484090639526938181777),(1196,140202431144134),(1200,609136020865038153478327918729),(1202,720949),(1203,13208440776058035019814),(1204,1148557008704118973),(1206,968382783818088601),(1208,87421443252359),(1209,14093884491596093440062),(1211,6235720156976914792583),(1212,87971199090823),(1216,827480),(1221,9445881505702342967468),(1223,77380144848956865694474416),(1225,13134604257418516668452),(1227,63777580441625),(1230,9445881516150320775343),(1231,5906030617),(1232,450613),(1233,6509994009),(1234,5906112567),(1235,68725382848567),(1236,827448),(1238,8389140535),(1240,9445881521099398504670),(1241,6778527799),(1242,8449545644995674964101),(1246,905316444102901908),(1248,1024056),(1249,8389058585),(1250,5838929945),(1251,5838921753),(1252,6510010393),(1255,96717644530285399425548319),(1256,9335137996365948010660),(1258,7121289985950399848601),(1259,6510157880),(1261,458805),(1262,138003609215111),(1264,14093884491596093202487),(1268,7785078825),(1270,8892362091551219982469),(1274,1040449724912705683),(1276,77380661380308926490812592),(1280,7785422921),(1281,1108007568822427798),(1282,8892375602350102446216),(1284,905324141154082951),(1285,434217),(1286,9335137994716412084412),(1287,6778789975),(1288,1148524020133838998),(1289,6778708041),(1291,15100215337),(1294,5906112553),(1295,5906014249),(1299,5905915929),(1303,1144046262788145329),(1305,1040435979809603750),(1309,711647912471830561),(1310,11437508280944943357974),(1311,123709689569481),(1313,5906260024),(1314,7785160745),(1315,9408852905718818726041),(1316,8389402649),(1318,8389320729),(1321,8560316181430479790216),(1323,1400689311288770622),(1325,14094316844858177626215),(1326,9445746381771072995481),(1331,42540427933790804778689802671530410144),(1334,434201),(1335,9445818456959444263057),(1336,532533),(1337,77680605177702377904586888),(1341,1867864),(1342,1085487370991157449),(1343,15034138740),(1345,9335137994716411928752),(1347,8818336396986193051784),(1348,122060220457095),(1350,8301940144665598804025),(1351,9371954918371362455710),(1353,38387564200851427920691238),(1354,139103053660317),(1355,5906030633),(1356,1148540515157467340),(1357,122060220588179),(1360,9445746396615688069273),(1361,968389931113570457),(1363,999917327058518166),(1364,14362935385),(1365,963883583378350217),(1366,9076766458802244731033),(1367,87971199082632),(1370,5903665252851260653701),(1371,15100870713),(1372,968374535937269896),(1374,1013410532143865992),(1376,7785160729),(1379,9335115478367811158180),(1386,1076464776828543126),(1387,1148524020133937302),(1388,106115691372716),(1389,9076667379610442629270),(1392,77380587552798586611278025),(1395,855784545655709831),(1397,105015642783903),(1400,1148557006153785504),(1401,1013410532143866004),(1403,633902378359595182179548192902),(1406,4543769844176793034921651578470536),(1414,8560302672830822645896),(1416,8523422693281114529927),(1418,1148557008704381135),(1419,139103322218524),(1420,1008928926910218396),(1422,139103322218702),(1423,70126184003803232857030790),(1425,1035927981732978822),(1429,132505782591689),(1434,9445746396615687774361),(1436,53332152868917),(1440,12214534197),(1441,8523364151435908800665),(1445,8560226109437932355718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2702983,get4 s2702983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2702983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b22109c2130d91 0x270438041d983b2 0x5dc1328ab705a7 0x27c37c826f06d3) (w 0x5dc2e1800684df 0xdfe15e825a86eb 0x9bc37b83750df1 0x219c58c858884df)) (q (w 0x2bf21bac40707b6 0x42f683510802 0x7fa1c4c03d06c6 0x1e043de85430752) (w 0x6460c886c8871f 0x1c04074803b0ecd 0x2f437c8177005e 0xdfa137c6f704de))) (q (q (w 0x91408d437f8f32 0x1c742cc439b812e 0x139417e82268743 0xf436980bf049a) (w 0x1bdc109862b008e 0x137c4a1422784de 0x148c04f878b024e 0x139403d80e70a2e)) (q (w 0x1bdc1b98597017e 0x6560c48194824f 0x89c09382130da5 0xdd2093c26f0c56) (w 0x1e2c05f84e50666 0x165c3c087bd0a76 0x89e56c84e48427 0xaca1bac5ff0f1d)))) (q (q (q (w 0x1e0a1d4c097048a 0x9c3d143ad8336 0x90416583c503e6 0xc64033805e804f) (w 0x5cc000803700de 0x19e54b86d280bf 0x1be36486530e3a 0xbac37e844f043d)) (q (w 0x14fc27283eb0d86 0x1ab454b86d30482 0x145c013421f8dfe 0x9e118833900be) (w 0x1b240ef822700cd 0x9a02fc71d017a 0x1c0c10f805f02e6 0x1b2423b80bd0e3a))) (q (q (w 0x1c0403787bd0f02 0x9e37b826f024e 0x66c02fc8cf0741 0x9c2c5800704b6) (w 0x1c041d487bd04de 0x84c0334027824e 0x1f9c0af84770e3a 0x9c2ff807706ea)) (q (w 0x49c38086c904de 0x128c15340278dee 0x84c369829100c2 0x1c0c364847702be) (w 0x1e340b4878d0f7a 0x1c0413786f7004e 0x65416a4027824e 0x2c6443688ed05f6))))) (q (q (q (q (w 0xe3c12a82850722 0x163c29885f50a86 0x49c3808781004e 0x9e13784770dee) (w 0xa141c88b191405 0x150c1c7825501ba 0x163c3c086b115e2 0x1e3438e889900cf)) (q (w 0x7437e406f88ee 0x49e347834f003b 0x18ac02782fb032a 0x65623b80670e02) (w 0x49e027809f024d 0xcdc19a8a870bcd 0x63c04487890a66 0x49c4de80bd000e))) (q (q (w 0x18ac3d4804f032a 0x11dc033870100de 0x1a3c0c040678b1e 0x1ea402784db0f66) (w 0x9c03386f680df 0x1bc315406784de 0x60613780270dee 0x1c04393806f00bd)) (q (w 0x9c13786f70302 0x1c05e897680bf 0x1be1d487bd0112 0x1424467872b1145) (w 0x1b0c1e38a01027a 0x60638186ff0d7a 0xb240e881b509b9 0x65601d89d501ea)))) (q (q (q (w 0x22604482d11379 0x1e1c1c48867080d 0x5cc04f80dd000e 0x1e3402783030112) (w 0x1b4a10fc3a90f7a 0x60638e86ef0302 0x87c0b4815f0426 0x1e640c0421388ee)) (q (w 0x89e3bf8a7a8303 0x13dc238801503f5 0x1e044ea819501ea 0x89c3b940158f7a) (w 0x2f41298181002a 0x84c037809f000e 0x1e041d4821f0e3a 0x18ac380401588ee))) (q (q (w 0x720c0c01500df 0x2240c4816f1036 0x1ea4027868f024e 0x17c00a87010302) (w 0x9bc37b802700ce 0xcf4121870a802b 0x5a41bf85d50682 0x9e04b8376803b)) (q (w 0x102a02fc0bf0411 0x57c45f40678f0e 0x1c0443186f88113 0x22600a80890752) (w 0x57c04482dd01d5 0x156c2b781628113 0x5be1fa8430824f 0x541fa871f1301)))))) (q (q (q (q (q (w 0x9741df81818df6 0xfd453f419582c6 0x216c19d41fb802a 0x1b5a109c2fb03c6) (w 0x1b5205ac70f016a 0x2d4507821f93d2 0x15ec0cb80f50d92 0xefc2c0816e816b)) (q (w 0x218c10f4227802a 0xefc120857b043f 0x89c3648195002a 0x112c36142278e02) (w 0x17d411342318df2 0x90c09381030426 0x2d43804213832a 0x541098197050e))) (q (q (w 0x90412d83bf0206 0xf1c32c40b5832a 0x184056813d0dde 0x1bfc36986bd05ea) (w 0x1c0c00a86f90d86 0x4f605a870109e2 0x5429d825d02dd 0x160410f86c882df)) (q (w 0x5be2bd816f0302 0x17209ec015027a 0x4c0f983ab02da 0x160c0ef85a3022a) (w 0x5a412d801d0ea2 0x4c05a86048027 0x24c3644013827a 0x1c7c085829112f2)))) (q (q (q (w 0x13c438186d30d86 0xfd409e81690026 0xce2009c0b5002a 0x974411819f07fe) (w 0x34c00381630162 0x25e407580e5001a 0x2d412d801507ea 0x5200ec01302ee)) (q (w 0x99402ec7010e1a 0x74273809382ee 0x2bc009c01302ee 0x2adc15982d2803b) (w 0x2be00e80130112 0x1c0455b81f90b35 0x4c0af801d04ca 0x9141d688be803b))) (q (q (w 0x74009815f015e 0x52009c0130112 0x1c7c157401d82de 0x7438084f10da6) (w 0x76009801507ea 0x24c12e825f1045 0xd043bc824302c6 0x740bb86030ea2)) (q (w 0x11d2009c25b0026 0x139c1b4401d858e 0x1ef402e408982ee 0x17637c80890026) (w 0x1743de88630e01 0x20e2009c013002a 0x1c34380405d83da 0x162c0bb80331412))))) (q (q (q (q (w 0x1c22044c013002a 0x1c943ef89c1151a 0x24e2bd809f0e76 0x1f7c31b8109020d) (w 0x1a3c54688ff0df6 0x166c440803b0dde 0x27c04986910ece 0x162c3cc86bd02ee)) (q (w 0xc438085a50af6 0x4c00a80890da6 0xb84211801c8127 0x180c0b288810dde) (w 0xfd42eb80930dfe 0x1c042bd81770f32 0x5404486d30062 0x1a6c3b3401d8026))) (q (q (w 0x1c0400e87030bf6 0x5dc04486d30062 0x1b4c38f8a96803b 0x7400a83f50f0a) (w 0x4c04f8097000e 0xa4417b40318d92 0xfd4369871f00c2 0xe5a044c523002a)) (q (w 0x151c467883301fe 0x112405185990a8a 0x140437c80890e3e 0xfd400380310e06) (w 0x4c04b8799013e 0xc6364801d002a 0xa44157894d0e01 0x1ec37c86d30e3e)))) (q (q (q (w 0xfd436480310dfe 0xc61b9801d002a 0xfd401887c10861 0x52018c01d002a) (w 0x22601886ef1426 0x8541e382310ccd 0x13843a2813502be 0xb6c2a6833b0852)) (q (w 0x1ef42fa854303fe 0x5400e86f90e02 0x1bec12e80310dde 0x1be4208808910fe) (w 0xc43778015003a 0xf242a986628113 0xcec36186ad05d6 0xdd403b815f02e6))) (q (q (w 0x218c38087bd0bfe 0x1c0c1aa84490dfe 0xc437784110112 0x7600a801d0df2) (w 0x1b22018c1b50fc9 0x904403403b8076 0x22647a848e80ef 0x1bf42c587c11621)) (q (w 0x1c043b3801d0026 0x162c03b86d3004a 0x9600e80130dfa 0x299a049c57b03f5) (w 0x17d42d6838f05b6 0x13143de80610e06 0x1b4c01280930e02 0x162c00e86fd00ee))))))) (q (q (q (q (q (q (w 0x2522012c5230026 0x124c265870306ba 0x24c380818300c2 0x940bb81730f62) (w 0x5418d803d06ca 0x7437e80770da6 0x9629180130b16 0x1bbc554839f1131)) (q (w 0x541fa802500c3 0x182012c01d0dfa 0x7437e801507ea 0xa4415782f680c3) (w 0xc432386c90e3e 0x1b4c01286ff00c2 0xfd42c586fd00ee 0x4e00e8013002a))) (q (q (w 0x5621b83dd1541 0x1a00ec1d50d91 0x15ac414402593ea 0xc61c8846b084a) (w 0x119a030c2a10b55 0x4ec3554093817e 0x111420140af8296 0x1adc0a986f8816b)) (q (w 0x3fe3cc80e481a7 0x1c0a580410d55 0x10435441078d76 0x41c09d8143000e) (w 0x3944bc80eb0162 0x2bc35e4107826a 0x162c05180e9006e 0x1ab2051c135020e)))) (q (q (q (w 0x3a401b86bd0296 0xde05180b7026a 0x28c01b858b15e5 0xdc3cc8af2806f) (w 0xa042ac81f08147 0x9042f5802115d6 0x1ab40a186c2815f 0x4d407f8036820f)) (q (w 0x1f8c02081068213 0x4d407580a30212 0x21a01bc0370f32 0x2c4003860d1476) (w 0x4d401b80b70176 0x1abc0a586be810f 0xad4104870702aa 0x27c0708041001a))) (q (q (w 0x1060438037026a 0x1e7c0578557000d 0x392051c79901c2 0x1a057c135010e) (w 0x1abc057809712e2 0x1b1405186bf0296 0x21c01b831b026a 0x53c3cd40418082)) (q (w 0x28c09a80e48147 0x1afa020c0870082 0x10409d814701fe 0xde09a8037010e) (w 0x106361813f0d6e 0x212402b800d00d5 0x1adc0a880070d5a 0x3040638037026a))))) (q (q (q (q (w 0x343d58766801b 0x7c438082d915d6 0x9041608103056a 0x159c2b184270ab2) (w 0xf7c03c400d8082 0x1b40968391021e 0x158c21382770042 0x16202bc0650ace)) (q (w 0x264313870b1092 0x15c13d8aeb0612 0x82c35b81510d5a 0x109c00680a10c4a) (w 0xdc09a85630ace 0xbda006c041020a 0x10435683490072 0xdc35b829d02a2))) (q (q (w 0x4c444484068073 0x117424d815b15d6 0x10400680390196 0x3601b80d30482) (w 0x1adc00681490d79 0x7d4165400d806e 0xf8426a820e806f 0x11cc54787b48073)) (q (w 0x15e2d6867a8083 0x1b2202cc4651531 0x4c35b406589b6 0x1b62db80fc80d7) (w 0x21b203cc56904e5 0x16341ac40878b1e 0x2862c7842c8133 0x8d2051c25d0689)))) (q (q (q (w 0xc1411440af88d6 0x31e2d6865a8183 0x9a2069c2410eb1 0xadc2d340e18026) (w 0x3f62ac824a81d7 0x12ea07fc58d04ad 0x14dc0dd41038b1a 0x41e2e482f2820b)) (q (w 0x49a084c29b0969 0x15bc2ad81f10552 0x43e11686c88217 0x1b2208ac22f0d91) (w 0x3d436441278316 0x4b611186c881eb 0x1b22098c2370d91 0x1334364413d89ae))) (q (q (w 0x51e26c86c8827f 0x1b220a4c4d10d91 0x8e4364414b89a6 0x54611286c8829f) (w 0x1b22025c04b0d91 0x114364404f809e 0xfe01f86c8808b 0x1b220a9c18f0d91)) (q (w 0x6b4364415f8356 0x5be0d786c882db 0x1b220c0c1b50d91 0x634364418b8366) (w 0x63e0c986c8831b 0x1b22024c0490d91 0x74c36441938362 0x6ae0e886c8832b)))))) (q (q (q (q (q (w 0x6fa0d6c1d70d91 0x70c0cf41af8386 0x6c60e184de833f 0xe0a0d9c1310359) (w 0x1941c141b5809e 0x37c0ec41bb809e 0x6fe07d86f881bf 0x70e02288c3000d)) (q (w 0x720e8c04f0359 0x49c56c41d3809e 0x2ab20eac01d1466 0x64c00341d78b2e) (w 0x2b5c2b7810283e3 0x78a081caa31422 0x9ea0f9c11502a2 0xe120fcc15f040a))) (q (q (w 0xd0a0fdc04f00ca 0x117436141ff8316 0x276c00942058dee 0x83e554887e8417) (w 0x84e55787b901d1 0x1bba10fc03b000d 0x87c109407d80fa 0x89609381aa8447)) (q (w 0x4405f87b110e9 0x1b4c0c588c3020a 0x106c14a8289052e 0x64c066827a820b) (w 0x12e02580e8844f 0x146c1db832d1695 0x164c29584cb0926 0xc440d7422986c2)))) (q (q (q (w 0x27d412488c30f22 0x11c027803d000e 0x75a01ec0bf01ce 0x282c00940478316) (w 0xd940c084c0845b 0x3742ba8066845f 0x9c12d8119013e 0x2ec0c98a10804f)) (q (w 0x151452b8a3c80cf 0xa4c17a80a90b36 0x8c602786c08153 0x177c22281a31259) (w 0x14043dd873b096e 0x78c12381d4846b 0x74087812d0342 0x6860a5818b035a))) (q (q (w 0x2fc5a1818b0f7d 0x6b412381f283ab 0x247439a423783ae 0x8a211cc73b12e6) (w 0x54c12d424593ea 0x1ebc2ed424b813e 0x8e611c864084a7 0x720e1c18b0385)) (q (w 0x6b212ac1d91646 0x43613d8281021a 0x91c13d815f03c5 0x762123c8c50662) (w 0x6442de4115822a 0x62c0a481ac84af 0x9961248ad684bf 0x1c08780450449))))) (q (q (q (q (w 0x15cc2ba82490c96 0x7fc033818b0ac2 0x12fc0a583b8844b 0x14542b78573029a) (w 0x19c0c581dd03c2 0xc042c6822503fe 0x7860588264829b 0x8960c5813f0d19)) (q (w 0x652132c10d0039 0x34a134c27d07fa 0x9be0c4853302be 0x172c219839d0855) (w 0x1e042d684ef00ae 0x9de314849484e7 0xb5a143c0f505f5 0x10ec45d801f09da))) (q (q (w 0x43c3839108ca 0x16297852d000a 0x6ca00fc301044d 0x89e01f80650326) (w 0x8be0328507045d 0x840f180f503b1 0x3d40ca402182da 0xaa607a81188543)) (q (w 0xabe0a4816f0e81 0xbec3a385750551 0x1e042c7879706be 0xa2403542a98f7a) (w 0xa8c09442b38526 0x1a15ac3150a92 0xfc43738729136a 0x3863c580e0856f)))) (q (q (q (w 0x1b8c00180330da5 0x291c15b82b48583 0xecc10885ad00b6 0x14d458e83c106be) (w 0x227c092845b047e 0x7bc2b28399058a 0x41c30589d0824b 0x6f2083c13d0322)) (q (w 0x69a0dec4e90102 0x64425341a787a6 0x202c2f1423f827a 0xe4215bc507072a) (w 0x21e02d8087059e 0xe42164c1770681 0x16e167805b0142 0xe42010c0210329))) (q (q (w 0x5dc4378871002a 0x140e08194802b 0x116c45d82a503ea 0x143c4fc898f0a7a) (w 0x1941f081310a82 0x7d60228006800b 0x1c7437c42a58076 0x7c2168c965059f)) (q (w 0xa92086c10d024e 0x3d416541278492 0x824233843305af 0xb663c0858f017e) (w 0x2c6058809705bd 0x88e120846d0445 0xb7c32e809f03e1 0x46a0f8c5910162)))))))) (q (q (q (q (q (q (q (w 0x2ec06e800702a6 0x1644058822303e2 0xb443c086d30482 0x44216ec60905b7) (w 0x93216ec2dd059e 0xb5a16fc193019a 0x58a16bc7810506 0x10cc0c983c50fe2)) (q (w 0x91c198827d02be 0xb74120878105ae 0xb7630486d30b22 0x118416b819d0251) (w 0x225c167859885c3 0x7ac0ec42db85b6 0x23c00380450496 0x97438384dd0202))) (q (q (w 0xb7c0f881df01ea 0xebc05f809300be 0xb6c08841018b1e 0x1e0417041df859e) (w 0xa7435b41eb8b5a 0x2262170c5a105b7 0x1b4c0ef82cf03d6 0xb3c4d241df85ba)) (q (w 0x9da0efc6e303be 0x1a14468857704c2 0x9cc1c8846507de 0x1e0416c85f108de) (w 0x9de2c785ad0a1a 0x7c405880dd0445 0x7c62c8825d04ae 0x9da111c2730721)))) (q (q (q (w 0x9de0ef82cf0f4e 0x54401081f503b1 0x4f43cc870702ae 0x55e0c8825d0736) (w 0x7d616782771131 0x90419880b50df5 0x14842c881f109fa 0x9de4d286d2816b)) (q (w 0x226437b87a7016a 0x77c16781f5016b 0xb3c17086ef0dfa 0x58415a41df8dc6) (w 0x14d407e85190576 0x17cc2d685d90aca 0x37412841f588b6 0xaec1dd88470322))) (q (q (w 0x17cc2ec853503ea 0x116c05087010202 0x7d6008859881bb 0x15ec128c8d30da5) (w 0x29c405080dd0202 0xb8206ec1df0dc6 0x37637180dd0022 0x1b4a080caa90f4d)) (q (w 0x1bdc2f980fb03d6 0xad444b8880856b 0x1b8c06e86f70202 0xe4206ec1df0dde) (w 0x244c58e4101883e 0x21441b742bb8bd2 0x1fac0d382d98aea 0x143416c41a78eae))))) (q (q (q (q (w 0x17dc0d387570fd6 0x45c0d3c58f08b6 0x77c37780dd0da6 0xb7658e85e885b3) (w 0x163c22d85f70575 0xb664d282d88577 0x1b4c179c89711a5 0x1dac07e81a70576)) (q (w 0x3742fb845b05b2 0x45a07ec6ef03be 0x1bf407e8aa9016a 0x2d637180dd0dde) (w 0x2fc00382a51569 0x7e0b4801f03c2 0x17d41c782a90721 0x43c09680f281bb))) (q (q (w 0x3ce18381590672 0x3f6123810d03b1 0x1adc05080dd1131 0xb3c37c82d10026) (w 0x16c0fa40a1816a 0xc6c05082c1112e 0x5a431a405b816a 0x15fc55485988143)) (q (w 0x67453d40dd80b6 0x1b4a08bc59104de 0x2aa435b8117133e 0x2d406e801300b6) (w 0x2d62f9812480b7 0x84a06eca710dc5 0x5ac08bc04f10e6 0x5663f18246824b)))) (q (q (q (w 0x9c00e82030865 0x1e040a3819103b2 0x57c2194027809e 0xcc429b827d078a) (w 0x163c12082d7118a 0x1a1425241a78f02 0x9cc24a839108ca 0x1e0428685f10a72)) (q (w 0x4520efc58f08de 0x9c3c6411581ea 0x2d40d380ce804f 0x38452340b580b6) (w 0x166a067c45b0b1e 0x77c05a40e185b6 0xe3205ac0dd00b6 0x16b42a741f582d6))) (q (q (w 0x740b682548407 0x762154c04f0e0e 0x1fc2d042bb82a2 0xa9c1468027059f) (w 0x16c0d386d3051a 0x1b8c37c858f01ba 0x69e03f82e0804f 0x162c01e42d18dc6)) (q (w 0xb4446986d305be 0x16c37c8027112e 0x942013c6e301ba 0x225c37180dd019e) (w 0x225c0708027016a 0x9e3718027016a 0x51c0c881f10551 0x1c7c06e805b14f6)))))) (q (q (q (q (q (w 0x1b8c38f82e1004e 0x13c0fa40b5804e 0x1adc16d89c4819f 0x16c05a80cf01c3) (w 0x9c37b86e301ba 0x3740f88276816b 0x29ec37180270e3e 0xbca0fac0270e3e)) (q (w 0xb41c28a3f05f2 0x51c0c8801d04aa 0x16c06e804f0dc6 0x1743a442518da6) (w 0x944153405d82c2 0x7d437186d3051a 0x7ae2f981ea84a3 0x56607a815302b1))) (q (q (w 0x197407381930b15 0x9d41fe81aa8553 0x179c24185ee84eb 0x9f40d1868109fe) (w 0x16d4356822104ea 0x162c12581ed0532 0x56415480bb0fc6 0x12440f5870109c6)) (q (w 0x164412081f10df6 0x16c02781f504a2 0x1bf437f86e301ba 0x1bdc37180e1016a) (w 0xb412a40b5804e 0x2bdc0fd402d803a 0x13143ca83e10bee 0x5442c5810b0236)))) (q (q (q (w 0x56412381d90176 0x45412885910482 0x19401380dd009e 0xbda070c05b016a) (w 0x29ec37b84190a72 0x1adc16d86f70832 0x1b8c01380b501c2 0x37a013c05b01ba)) (q (w 0xf4123810d021e 0x13c0f080bf0cd6 0xd2c58f40b58b22 0x38615e80f281bf) (w 0x3ce2c8826f0339 0x19c05a80df000d 0x36c0a3804f03c2 0x16c01389a10da6))) (q (q (w 0x110c37b40b58afe 0x1b4c37c857f003e 0xe4a00fc0271342 0xf340e488b3039e) (w 0x68c356856106a6 0x2b5c12384450816 0x2a8c317813502e6 0x1c7c55c80bf0e5e)) (q (w 0x1644180801f12ca 0x1bfc02789a10da6 0x1bec37e805b004e 0x1be40ae86f9016a) (w 0xb1c1b8401f8afe 0x21c0bb80670112 0x164403185fb009e 0x1b4c06d80f7147e))))) (q (q (q (q (w 0x2d400f82c11342 0x16c013831b0afe 0xa4c16786f8803f 0x9c00f80130d6e) (w 0x19e16082d280c7 0xc6c369829300c6 0x9c00f80130d6e 0x4c03f8a7a80c7)) (q (w 0x262c22f864c810f 0x17ec19d810f101e 0xd0c0af80870df2 0xc04120826f01e6) (w 0x9c00f80630b22 0x13b410c81d8803f 0x11941f788bb031a 0x4c44fc84c70722))) (q (q (w 0x18e2c785f900ca 0x7640ca803f0381 0x21e09880650182 0x13c0f080bf01f9) (w 0x6c0dd40898b22 0x19402781e103b2 0xa9a00dc131044e 0x9c00f805b00c6)) (q (w 0x1dda031c6d30512 0x18e36980630e3e 0x13c0bb81f70ee9 0xd243bb40b580ca) (w 0x18c00280b50d6e 0x7c2fc805b0da6 0xdc400d4005804e 0x1be44d186b70112)))) (q (q (q (w 0xdcc00282270122 0x19409889f90a46 0x9c00f85f900b6 0xcec1438086800b) (w 0x148c03d85f90262 0x11a40be401b86e6 0x150444a839107ca 0x143c4ce88130ede)) (q (w 0x27e41f4853305ca 0xaf43de80130bf2 0x194098801b0312 0x16c013801f000a) (w 0x6e05f8aa6800b 0x52c0da834b0049 0x7e3b0818106c2 0x2564057879d0721))) (q (q (w 0x961b0814b009e 0x6b40f483310959 0x62c0a5804f03a6 0xfc40148006804f) (w 0xd84133889f067e 0x25645954029907a 0x141c1f981490c22 0x16e48a857106c2)) (q (w 0x15ac15b8425088d 0x4dc2fb845b1362 0x119454a843c80c7 0x161c063874f00ae) (w 0x1ee2fa809912d2 0x141c2fc82170061 0xa60a580288063 0xe42023c241008d))))))) (q (q (q (q (q (q (w 0x14342f88273042e 0x78c121811a810f 0x64412e82af0a06 0x2260a48493055a) (w 0x15740a982690595 0x230c16f84bf000e 0x46204cc2410316 0xcc451940c18486)) (q (w 0x36e120818b05ae 0x7412d803f01a1 0xcc418980f504d2 0x62c01382811466) (w 0xfe0a5858d0482 0xd740f18123000d 0x97417184a9055e 0x163424982ad0322))) (q (q (w 0x7fa068c22f0292 0x1dbc01840df8482 0x4c42fc85070292 0x116c2f982dc8063) (w 0x1e0458a82dc81e7 0x3de22d858d0be6 0x3f62fb89130445 0x3462c680d10111)) (q (w 0x1403f80250e39 0x1bbc01282e08217 0x1be4085800513ae 0x1bda012c6e3052a) (w 0x1b8c14a80250ebe 0x532012c6f90afe 0x436180818b0c5e 0x44401280051682)))) (q (q (q (w 0x94085871e804b 0x16c38e40258df2 0x116c00d405b80fe 0x8c01582648037) (w 0x124c09f868d01fe 0x3c2011c18b0b1a 0x2d040888005021a 0xa400d80108057)) (q (w 0x1ada00dc0050316 0x6c1a48aa9004e 0x940e6801b800a 0x11c16840258056) (w 0x1682013c025000a 0x9c369828d0216 0x6e2013c6f90636 0x1adc37c810b00f6))) (q (q (w 0x1b8c06f86d30026 0xbdc0028025004e 0x37c35b86d30526 0x42c01386e30026) (w 0x9e37c8025000a 0x5042148a4308f5 0x1b8c03585430566 0x1b4c22580ad134a)) (q (w 0xae002802501b6 0x36c369828d0119 0x1ee0138005004a 0xc1c0708b1911c1) (w 0x1b8c2fa838f0a86 0x163401586c300f6 0x1bdc37c8025000a 0x29fa015c0270e3e))))) (q (q (q (q (w 0x9e0158897004e 0x83a015c04705c1 0x1c04371802b007e 0x140f580df0036) (w 0xb4a00dc027004a 0x9c012800501ee 0xae00d86d3051a 0x1304320835304d9)) (q (w 0x5bc38d80ad05da 0x52c15886c30a2a 0x35c231877d0d7a 0x2c5458e82030dde) (w 0x17cc2d682b50f02 0xa340138025000a 0xac37b801b0da6 0x6c369828d05ee))) (q (q (w 0x28fc3098390807f 0x2c5458e82f90b96 0x942f985ad0f02 0x13c002814b004e) (w 0xfc55483490d6e 0x1b4c14682d30056 0xb0c377402b8036 0x6c36980050052)) (q (w 0x4c35b82c1112e 0x9401586e3004e 0x225c35b82930b82 0xac37182c10026) (w 0x94013801b0da6 0xa3404382f68037 0x26436980310dc6 0x9400d81490a0e)))) (q (q (q (w 0x1be402d80050b1a 0x1400d814900c6 0xcc40f982a0804f 0x9040c58a330616) (w 0x34447340298292 0x6c01486d3051a 0x265a015c005004a 0x4c1c086b7112e)) (q (w 0x1b4c0a4802b0dc6 0x14012801b0052 0x3f427583868053 0x34435b83e1009e) (w 0xd2455481370bee 0x52401380290e3e 0x1634012801b0a0e 0x2b54463401b800a))) (q (q (w 0x1e2012c1dd0622 0x9ec3c885bf0a3a 0xa650f801a804f 0x252a012c025004d) (w 0x6c41c5835b076e 0x163c063894f0fea 0x59c4ab40278bea 0x2fc18081028057)) (q (w 0x124c26584548063 0x16e50e801a807f 0x2a6c4a9809f000d 0x285c00d403d807a) (w 0x1e6238850280c7 0x6ba03dc367080d 0x27741a1898b03ba 0x9c1bc86d30ade)))))) (q (q (q (q (q (w 0x17ec22d801b0b1e 0x1d9401b8128804f 0x17cc2d6878108c2 0x2662f983b4806f) (w 0x27e2bf8a450035 0xa0c02c85e100ad 0x1314049803d02b6 0x1fc38e80bf013e)) (q (w 0x1b4c2c7870100b6 0x6c14d89c10df2 0xc040188024807b 0x9605f8ad70ade) (w 0xc600d8a1f0025 0xc402bca270d6d 0x8b403f40318036 0xf437180310127))) (q (q (w 0x3ca018c01b0df2 0xf62c78535108e 0x1c02031c0630061 0x157c01e809f8c92) (w 0x6c36980bf0eae 0x26d201ec03108b6 0x2c540bd81b10086 0x2c7421c82c5001e)) (q (w 0xbe404c8399147e 0x2a6c4a98007120e 0xf4008809f08b6 0x1b4c01880630636) (w 0x5c4013400f8036 0x15b4008890103de 0x1b8c2fd8845004a 0xc422d8063001e)))) (q (q (q (w 0x282c00d400f8da6 0x6c54b800e804b 0xd6c1a682a6804f 0x101c2b883f10f0e) (w 0xa442c78409111a 0x167a018c01b001e 0x2e436189cf05da 0x21e4135403d814e)) (q (w 0x166c37d854b007e 0xbb432087311366 0xc432a8059139e 0x94013871d007a) (w 0x1be400782910bae 0x1c0400d86ff043a 0xa444e086f9034e 0x82a013c01b001e))) (q (q (w 0x1b8c00d800f0522 0x3c14882cf004e 0x1d92013c6f90036 0x10cc0d2859b0c7e) (w 0x87427f82110dfa 0xb0429a856501ee 0x1bfc38084c50be6 0x9c00d800f0522)) (q (w 0x3c14889c1004a 0x1c7c014400f8036 0x28743714025801e 0x3c38f801b0026) (w 0x6c38f8057004a 0x6c50b8025801e 0x1af458b8b34804f 0x127c25081128053))))) (q (q (q (q (w 0x118416583c50b9a 0x164412080370162 0xbe451f85ad0be6 0x2b42cf83288063) (w 0x131401886d305da 0x1b0c0148a710276 0xbe435b8a3f0f92 0x8740138349119a)) (q (w 0x1c042f982c10636 0x14c00786f70dfe 0x14c4e0801b004a 0x56a012c01b004a) (w 0x20c0804027817e 0x116c2c785f71226 0x21c28784328053 0x1842018c58f0c52))) (q (q (w 0x77a01bc95914fa 0xa6c18d802513b6 0x6c14d82d30036 0x23437c805b0e3a) (w 0xda01ec01b0536 0xfcc48a83610ae2 0x1c7438f80af099e 0xf4283805b00fe)) (q (w 0xb4a01bc0250df2 0x225a014c0250052 0x166c2bf88cf0a72 0x6c14d80291552) (w 0x9602d8025006e 0xa614b829f00d5 0x6c01286e30b42 0xdc04986f8806f)))) (q (q (q (w 0x19c00d80250dc6 0x6c01286e30052 0xa5414486ce8037 0x51c0c781d8804b) (w 0x268436740378092 0x1c744b2403d94e2 0x8dc46182a48087 0x1aca024c1490316)) (q (w 0x2bac40a40578ade 0x16e32285a880b3 0x52025c1750095 0x20c41c840158c06) (w 0x19e20680d880c7 0xdc253819909f5 0x2284570406b828e 0x6aa041c147068e))) (q (q (w 0x8f41b580e7002e 0x15840204087854a 0xa04553835b065e 0x165c05f896d0c5e) (w 0x39404a82a48083 0xd6c0fd409381d2 0x8e4194409587a2 0x1cec52d837a8133)) (q (w 0x76204fc5010f76 0x1e92057c1950476 0xbf409687ad006e 0x52c24988a910aa) (w 0x12fa01bc5950316 0x31e249818b027e 0x62c140812704c9 0x1aa068c5950292))))))))) (q (q (q (q (q (q (q (q (w 0x51c1a5818f161a 0x2d630180b480d7 0x35e3e7856b13a1 0x1be206cc4150df1) (w 0x165406340db8582 0x37e2c984bc818f 0x1b7a070c2c10e01 0x114c1c840f38036)) (q (w 0x3f600d871881ef 0x165c062824915b5 0x1c3c0198710818b 0x3fe07086f88067) (w 0x2b1a080ca3f1261 0x1b4a081c13f0926 0x1c0a085c6fb044a 0x6c37a410d8036))) (q (q (w 0x1b8404886d08223 0x4c43e941138de2 0x1b4c04886e2822b 0x49e20e86f88247) (w 0x1672094ca6d0d6d 0x165c033413580fe 0x19c41d141378196 0x3e20a0c4e311ae)) (q (w 0x164c119822907e2 0x2ec4f6836c8293 0x297444882c88177 0x5364a881310c06) (w 0x2f415280a1000d 0xb22050c0930166 0x4c4301814d0916 0x4a4024801b002a)))) (q (q (q (w 0x54012859a802b 0x4a4024857f0b72 0x1b7401786ce802b 0x4a4024857f10b2) (w 0x40200aca71002a 0x2ae2012c04f0296 0x1b6a017c51f0386 0x1bb40bb802f1342)) (q (w 0x1bdc094801514e2 0x18d200ac6f90dfa 0x4a404987e3008a 0x25b4043827a8093) (w 0x2544461804b03ae 0x4a400d818b017e 0x9641e8024810f 0x4a40438177005d))) (q (q (w 0x1b440828598805f 0x9401789db0512 0x5600a85230afe 0x1bda012c0a10251) (w 0x29200ac129002a 0x19ac55c887512c2 0x1b6406f80bf1086 0x21640948177004a)) (q (w 0x15fc00a8a710dd6 0x8c200ac6f90dee 0x13c0d040259072 0x1b8c0e5812900fa) (w 0xbe00a857f14e2 0xeec55588570359 0x62c063822510aa 0x8c249813f0b2a))))) (q (q (q (q (w 0x34405d87e28047 0x21e06383bb0252 0x21c0118a2f03a1 0x42c0c580c70776) (w 0x4fc24b81290da6 0x23342ce40238036 0x2d40358024810f 0x1b0c0438025809e)) (q (w 0x3fc3d886e3105e 0x8c53882890582 0x15fc017801b0e06 0x5409486f907ea) (w 0x1c7c07840158dfa 0x8e257801508ee 0x62c0d081b3006d 0x52c094804f0036))) (q (q (w 0x8c4d0807d0da6 0x4a40b480488047 0x8e01186f6805f 0xde05c83d900c5) (w 0x8c02181d50da5 0x4a425780151342 0x8c00287028047 0x12659c86d2800b)) (q (w 0x20bc36180250309 0x1be43698177016a 0x4a42dc8049002a 0xf418d800500fa) (w 0x1b4c59c80fe802b 0x5601e831b002a 0x1bea012c0230df9 0x84c15f806b0282)))) (q (q (q (w 0x24402780b50d7a 0x259420b88cd022e 0x9443186f902ee 0x1409480150b72) (w 0x110c07f400581ba 0x15fc06e831b000a 0x258415240058dee 0x73405f85970046)) (q (w 0x1f7200ac0050252 0x5c401827f0666 0x19411b81d902be 0x39c55c85970262) (w 0x10200bc0bf009e 0x1742012c0bf14e6 0x57c34580570f86 0x11f42708429004a))) (q (q (w 0x198c33e87010a4a 0x228c11a812f079a 0x113c35e86fd0d5a 0xc0c02681451572) (w 0x39c30d80170dfe 0xbc2cb80bf009e 0x8c002801b039a 0xc0c36180dd0252)) (q (w 0x3740028129009e 0x5200bc6f90086 0x4a40bb8ab9009e 0x1606e81cd000a) (w 0x6c00280170e05 0x6dc18b40059416 0x174c140827f0b62 0x14ac1a8401580ae)))))) (q (q (q (q (q (w 0xe9443383bd0802 0x164c00080bd061a 0xd9c17f400186c2 0x28f449784b0802f) (w 0x1a9c350860f0cea 0x4f406b40238a8e 0x9600281910bfa 0xbe00282611265)) (q (w 0x65400e83fd0bd5 0x25c35b403d8326 0x640a88021000e 0x11c423c843304c2) (w 0x64427489d1047e 0x5fa00cc005027a 0x251c0f9889300da 0x76400e82550722))) (q (q (w 0x7c0278827005a 0x55c09e8191012a 0x11dc38e8021800a 0x111444b87328083) (w 0xac42818571081e 0x55412181190236 0x764016814f03e6 0x9e412e803b017a)) (q (w 0x4f40c887230112 0xc6c0ab843f0042 0x10e00285a508ee 0x126003804504a9) (w 0x12402189a701e5 0x10401087230112 0x9740ab839b087e 0x11dc18d813d0322)))) (q (q (q (w 0x1ad43a64021800a 0x64380802100fe 0x1d41f640198dee 0x2f41c284070043) (w 0x20c024802d03b2 0x7c0a3804f0f1a 0x140c8825d0736 0x78a020c4770e3a)) (q (w 0xf9c0b684330182 0x1401d81d9003a 0x740b784328087 0x1c02480450496) (w 0x10e002839b0086 0x1bdc380804104ed 0x11dc18d80190c0e 0xe143ce80208083))) (q (q (w 0x76400e802d1512 0x51c027878d0092 0x64412e839b003e 0x21fc23b871d000a) (w 0x3c37b80190082 0x3e35b86f70032 0x21ec01b8001000d 0x124c2c982e313ea)) (q (w 0x600284d504ba 0x113c20380b90d85 0x4241a987f7088a 0x1c0c37e82ef034a) (w 0x11dc00d80010033 0x3c45681c50da6 0x635b86f70636 0x1adc00d82450031))))) (q (q (q (q (w 0xc6c000800f115a 0x3c45681c50dee 0x1b8a000c6d30636 0x1adc002800f8026) (w 0x1ae400986e48033 0x4007401f800a 0x10ca000c6b7000a 0x124238803b0576)) (q (w 0xe6c09e861713a2 0x3e002819104ba 0x64000841304ed 0x96a000c6d31392) (w 0x86002825d00f2 0x1b8c146800f05a5 0x3e00286b70026 0x29c356859f0109))) (q (q (w 0x1b2c2038a6f0d86 0xe437781bf0dee 0xd4c4d687010bfa 0x1fdc08484ff088a) (w 0xbbc00781a50192 0x437c810d051a 0x1435b80130dc6 0x1bdc07d86ee801f)) (q (w 0x78c28581bd0072 0xab438085fd005e 0x3c37e89c1000a 0x1be400986e3051a) (w 0x1400086b70dfe 0xb6002811a801f 0x93a020c00502c5 0x1412d4045800a)))) (q (q (q (w 0x15e0028096809b 0x972031c005030d 0x14120406b800a 0x1d6002819680db) (w 0x1ef203cc0050335 0x14131407d800a 0x21e002879a8107 0xb32044c0050595)) (q (w 0x142994091800a 0x25600283e68127 0x82204bc0050865 0x1426240a1800a) (w 0x2ce002815a814b 0x13ca05ac00509e1 0x1405540bb800a 0x2f600281ec8157))) (q (q (w 0x23a060c0050789 0x1412c408f800a 0x34600285c2818f 0x194a06bc0050c61) (w 0x1433040dd800a 0x3c6002872c81bf 0x21ea079c0050271 0x1404e4101800a)) (q (w 0x416002875c813b 0xd32084c0050a2d 0x14040410b800a 0x34e00280d28103) (w 0x162a08bc0050499 0x140514119800a 0x46e00287988147 0xe5a094c00502c9))))))) (q (q (q (q (q (q (w 0x140c8412f800a 0x4e00280128273 0x54a03bc00500ed 0x140064141800a) (w 0x3d600280f4801b 0xe6a02fc00500bd 0x140ce4145800a 0x53600282568297)) (q (w 0x33a0a7c0050495 0x1405840cf800a 0x54e00282d68163 0x41a02ec00500b9) (w 0x1416f4107800a 0x55e002826e82ab 0x11a018c0050061 0x140134047800a))) (q (q (w 0x51c3db8048800b 0x9e09c806b028a 0x1cfc003805701c9 0x82024c801017a) (w 0x40c09f80430b8a 0xb52010c06b0272 0x46c04d802b01ee 0x437c402b87aa)) (q (w 0x2c741e981068087 0x1c04012c5fd004a 0x270c007409b8086 0xe4380409b8136) (w 0x13fc2d080bd8022 0x39614580d50192 0x2a0c04a820703c5 0xe62fe802f0072)))) (q (q (q (w 0x14204ac37d0e26 0x14607280950516 0x3f401c85270221 0x10c04d89c300a2) (w 0x5e40074051801e 0x8340ca405180a2 0x1b8c0988115015e 0x4f409c837d07c2)) (q (w 0x254008859c812b 0x3c06a8293112e 0x96021802500a2 0x166a04ac00101fd) (w 0x14404a857b051e 0x3c0bc800f004a 0x1ab2007c6d30dfe 0x28f429480a70096))) (q (q (w 0x1a9c351860f0d06 0x228c377859b13c2 0x10c29186fd004e 0x9614682ef001e) (w 0x38401281490041 0x175c00785230d6e 0x1b8a010c7010086 0x8435b8013135a)) (q (w 0x278410280228043 0xfd428080a90b36 0x3fc37e82ef0526 0x84000800f0086) (w 0x82011c0211386 0x10c2eb814900d2 0x86011800f0a46 0x8e37e88a30191))))) (q (q (q (q (w 0x3c02986e30a46 0x10c38080030042 0x30c418810a804b 0x124c05c845d002e) (w 0x52437740178b26 0x3c29180430bae 0x2140a18072804f 0xd610e80350796)) (q (w 0x15401a802b0d59 0x2c5c0b58083023a 0x1dac02980870d7a 0xb5403d810a8057) (w 0x29c3b48869088a 0x1514320859f0e76 0xac09d859b0652 0x164c24980530ed6))) (q (q (w 0x14c2d0821d05de 0x9c010800f0086 0x1b0a013c0250e02 0x1adc0218025002e) (w 0x1b1a00bc701004e 0x10c2eb814900a6 0x5c06a800f0a46 0x407f8021004a)) (q (w 0x8432480428003 0x4ec13840018002 0x1b0c10a81a3015a 0x1af402e81d9003a) (w 0x64067804f05de 0x51c37b81390d6e 0x10c37b89c70dde 0x18ec34440178002)))) (q (q (q (w 0x762a2854b0bba 0xf8c071862d0231 0x1af410d86ad0043 0x7436187df013a) (w 0x1adc17786410b36 0x168200ec6f7138e 0x167c2a2876907f2 0x84356821b0b36)) (q (w 0x1b0c3ef809d0d7a 0x40400e873b0aa2 0x124c01f84cb01e2 0x271c17780230d6e) (w 0x10c291870101c2 0x437b8017001e 0x62007c9c10dde 0x3e0078293051a))) (q (q (w 0x3ec3808373041d 0x10c00780010dee 0x1a000c6d3021a 0x4e403580d7028a) (w 0x195c13a400f8002 0x1b40af80a104fa 0x40a6814b0272 0x5c04b82d2802f)) (q (w 0x165c0a586b7053a 0x5e0008155001e 0x1f8c01d81f90355 0x57c09c80d7001e) (w 0xb6c045401d8002 0x52c04b801d0d6e 0xf200ec0170002 0xb6c377800f028e)))))) (q (q (q (q (q (w 0x4e444b859b1102 0x400b86f70296 0x195c097400f803a 0x24c096815f0356) (w 0x5340a581390dc6 0xe92007c00f0002 0x1d402c8015050a 0x1c44480970112)) (q (w 0x3743f180b100be 0xc6c036806b01ae 0xb3c00ac0010b2e 0x3c14d80310df2) (w 0x22241ed80aa802f 0x35c3f180b100be 0x42cb806d00d6 0x1b1a00ec5fd005e))) (q (q (w 0x173458e856d01f2 0xa6c2cb806b141a 0x742fe8001001e 0x2a0a010c31b002e) (w 0x168405e8011040e 0x5c00e8021012e 0x1d1418d800f0536 0x5e38086ff092e)) (q (w 0x1c7401b84f50029 0x8ac2d086c300fe 0x87438085970df2 0x404086fd002e) (w 0x3c14d801b021a 0x141758098802b 0x165c00680d70fc6 0x6e007821d0002)))) (q (q (q (w 0x4dc343805b0d85 0x1c0427084f51156 0x5400d86b7043a 0x5c086800f0536) (w 0x7600080810dfa 0xbc42cd854504a5 0x10d41a380c68043 0x81406581370812)) (q (w 0xfd400680210d86 0x140410e87010b2e 0x5400d8011003a 0x5c086800f0536) (w 0x8600080810dfa 0x10d410288870ba5 0x14dc04c806705e2 0x74010804500f2))) (q (q (w 0x34036806b0022 0x874380859707ea 0x3c14d80150036 0x20437e8017021a) (w 0x27c32040118002 0xbac178832b0d86 0x151400882530562 0xa6c280859b0b42)) (q (w 0x5c10e800d021a 0x3c00080810dfa 0x3c14d82d28023 0x232008c0110b72) (w 0x56008800f0536 0x1c0437f80390c31 0x3c00a80530022 0x4340758324802f))))) (q (q (q (q (w 0x34036806b0d6e 0x14c00080110dee 0x5e00b800f002a 0x3404088a30c85) (w 0x14c00080110dee 0x5c10e8523002a 0x1bda00bc10d001e 0x43400880170cbe)) (q (w 0x5840248aa8802f 0x542d083490d6e 0x4400786c30536 0x4c35b4011802e) (w 0x5e0088018802b 0x1c03c80bb05a5 0x165c01480b3019a 0x1bdc08480a3018a))) (q (q (w 0x3c000806d0dc6 0x3642d040018022 0x400b800f053e 0x3c02982e68037) (w 0x4423b80db0e02 0x5c000801b07ea 0x1b8c4d986d28003 0x462007c0010df6)) (q (w 0x1940738a5306c6 0x67a008c001009e 0x4405280890182 0x1b42ce871d1382) (w 0x78c15180bf119e 0x42cb800500be 0x5540a78006802f 0xaac04780170536)))) (q (q (q (w 0x17c41a81e30546 0x5e2cb85d7000a 0x233c00b82db0269 0x1ba00bc0010dfe) (w 0x2bac522801102a6 0x233c0658597000a 0x1fc47340118002 0x1bfc008801b85b6)) (q (w 0xb2008c001002e 0x4400740178282 0x4637186f90dee 0x29200ec001054d) (w 0x228c06f8721063e 0x55402381190dfa 0xa040d1801d0536 0x1b429185d7017e))) (q (q (w 0x6c00086fb0b2e 0x3c00886e30df2 0x78a007c6f70002 0x23c02682ab01ea) (w 0x460a7800700ae 0x6e0798091000d 0x8608780f50355 0x30456d801b1059)) (q (w 0x165c0aa80b502a6 0x6e03e801300da 0x1c0400d81b90da5 0x3c00a8127014a) (w 0x314003401b8002 0x8e0aa80f50282 0x3c00a8a490035 0x1d1c35b40158df2)))))))) (q (q (q (q (q (w 0x1be400a800f0026 0x7c0938704802b 0x400a800f0636 0x3c0008182801f) (w 0x5603281d0801f 0x9ea00dc0010df5 0x2b9a00fc15f061e 0x3c37c40258326)) (q (w 0x3a443a821e801f 0x9e0b080b901a2 0x1b4a014c3730245 0x71c008402b851a) (w 0x5542cb800500be 0xc6c01586b7000b 0x4600780530bae 0x12016c0e1001d))) (q (q (w 0x4400c40058026 0xa445a81128023 0xa7400d857d08ee 0x4400e8293001e) (w 0xb6c3714011803a 0x740948053004e 0x1bfc37b8011001e 0x10401281188023)) (q (w 0x2940a9809715d6 0x2dc00f806d0e02 0x7e015801c8027 0x960a8815f0029) (w 0x41404b812b0081 0x405287010bfa 0x68c45986fc8053 0x85433a801504be)))) (q (q (q (w 0x1b0c45c83270d42 0xd4c00680110036 0x13c55e83e103f6 0x7c007801d00a6) (w 0x281401280290572 0x194092804f0d7a 0x7c036800f00a6 0x1bba00ac01d0d6e)) (q (w 0x54008801b1426 0x38200ac01d053a 0x5400c800f149a 0x12008c6ff0022) (w 0x175c16d801f004e 0x7437b800f00a6 0x1c419182e8800b 0xc8407740158022))) (q (q (w 0x5418e8011002a 0xcc00186d6802b 0x423b87110dd2 0x76c31080628003) (w 0x144d480008007 0x259c0084001801e 0x64e08000804b 0x382001c0090005)) (q (w 0x1b8a004c00f000a 0x2c29b4027800a 0x165c06981170042 0xa4c00280188017) (w 0xa002c6d30002 0x23ec4c981fd00c2 0x79c336867d0d46 0x217c33987bb0cee))))) (q (q (q (w 0x1694280876d004a 0x1bf400884e30af6 0x2c0d1818b0036 0x165c0118157009a) (w 0x40298027000a 0x637b8009001e 0x6c00789b301c1 0x80407681a88007)) (q (w 0x1a0c090811f03ca 0xd5c1fd861f0cda 0x1a9c34f86a31526 0x24a41788599074e) (w 0x14c00986c308a2 0x1adc06e86bd003a 0x14042be800f0e02 0x3400d84910022))) (q (q (w 0x2b0400080030da6 0x3c070801b0afa 0x46400b8006800b 0x14c16d80770162) (w 0x1654016831b003a 0x1bf400186d300da 0xe00780a5000a 0x1b0c0a782b10265)) (q (w 0x62c14080b70fc6 0x6c00a86fd0b2a 0x4416d801f00da 0x7402980030002) (w 0xd242cc4005801e 0xc2bd80050032 0x86800107ea 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h52 h59 h60 h64 h92 h106 h108 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2702983 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R Z2194 u59 59),Z3306⟩,⟨(R u65 Z434 65),(R Z1391 u92 92),Z2465,Z3828⟩,⟨(R Z668 u69 69),Z1586,Z2811,(R (R Z4122 u42 42) u106 106)⟩,⟨Z883,Z1867,(R u57 Z2951 57),Z883⟩⟩,⟨⟨(R u65 Z117 65),Z1202,(R u37 Z2278 37),Z3488⟩,⟨Z502,(R u21 Z1449 21),Z2586,Z3883⟩,⟨Z749,Z1611,(R Z2858 u117 117),Z749⟩,⟨(R Z934 u81 81),(R u101 Z1935 101),(R (R (R u60 (R (R Z3077 u52 52) u59 59) 60) u64 64) u188 188),(R Z934 u81 81)⟩⟩,⟨⟨Z178,(R u121 Z1265 121),(R Z2380 u106 106),Z3614⟩,⟨Z550,Z1527,Z2643,Z3966⟩,⟨Z784,(R Z1658 u92 92),Z2910,Z784⟩,⟨(R Z988 u81 81),(R u101 Z2000 101),(R Z3182 u64 64),(R Z988 u81 81)⟩⟩,⟨⟨Z308,(R Z1338 u92 92),Z2417,Z3756⟩,⟨(R Z612 u92 92),Z1547,Z2753,Z4067⟩,⟨Z810,Z1799,(R u121 Z2934 121),Z810⟩,⟨(R u85 Z1066 85),Z2054,Z3247,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R Z2219 u108 108),(R Z3316 u124 124)⟩,⟨(R u65 Z443 65),(R u60 Z1398 60),(R Z2484 u108 108),Z3854⟩,⟨Z687,Z1591,Z2838,Z4129⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2979 121),Z920⟩⟩,⟨⟨(R u65 Z128 65),Z1217,Z2329,Z3509⟩,⟨Z518,(R u85 Z1482 85),Z2591,Z3896⟩,⟨Z763,(R Z1631 u64 64),(R (R Z2884 u52 52) u64 64),Z763⟩,⟨(R Z957 u17 17),(R u101 Z1939 101),(R u57 Z3117 57),(R Z957 u17 17)⟩⟩,⟨⟨Z183,(R u121 Z1277 121),Z2388,Z3632⟩,⟨Z556,Z1533,Z2674,(R (R Z4023 u42 42) u106 106)⟩,⟨Z789,Z1751,(R u57 Z2917 57),Z789⟩,⟨Z994,Z2029,Z3204,Z994⟩⟩,⟨⟨Z333,Z1349,Z2424,Z3762⟩,⟨(R (R Z616 u92 92) u108 108),Z1552,Z2790,Z4071⟩,⟨Z815,Z1809,(R u121 Z2938 121),Z815⟩,⟨(R u85 Z1103 85),Z2058,Z3260,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1170 85),Z2228,Z3341⟩,⟨Z459,(R u60 Z1403 60),(R u57 Z2490 57),Z3873⟩,⟨Z710,Z1597,Z2842,Z4146⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3038 121),Z924⟩⟩,⟨⟨Z141,Z1222,Z2359,Z3524⟩,⟨Z541,Z1500,(R (R Z2615 u52 52) u59 59),Z3916⟩,⟨Z774,Z1636,Z2889,Z774⟩,⟨Z970,(R u37 Z1969 37),(R u121 Z3138 121),Z970⟩⟩,⟨⟨Z188,Z1310,Z2401,Z3661⟩,⟨Z560,Z1539,Z2680,Z4053⟩,⟨Z794,(R (R Z1763 u97 97) u106 106),(R u57 Z2925 57),Z794⟩,⟨(R Z1036 u92 92),Z2043,Z3208,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1366 u59 59),Z2430,Z3784⟩,⟨Z645,Z1563,Z2794,Z4105⟩,⟨Z819,(R Z1817 u97 97),(R u121 Z2942 121),Z819⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3292,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1198,(R u60 Z2233 60),Z3436⟩,⟨Z491,(R u60 Z1410 60),(R Z2562 u52 52),Z3877⟩,⟨Z720,Z1605,Z2852,Z4167⟩,⟨Z928,(R u37 Z1913 37),(R (R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64) u188 188),Z928⟩⟩,⟨⟨Z174,Z1227,Z2371,Z3574⟩,⟨Z545,Z1516,Z2630,Z3930⟩,⟨Z779,(R Z1653 u92 92),Z2906,Z779⟩,⟨Z980,(R u101 Z1995 101),Z3158,Z980⟩⟩,⟨⟨Z287,Z1331,Z2413,Z3716⟩,⟨Z587,Z1543,Z2689,Z4058⟩,⟨Z806,(R Z1787 u33 33),(R u121 Z2930 121),Z806⟩,⟨(R Z1041 u92 92),Z2049,(R (R Z3232 u59 59) u64 64),(R Z1041 u92 92)⟩⟩,⟨⟨Z401,Z1387,Z2437,Z3791⟩,⟨Z654,Z1582,(R Z2802 u117 117),(R (R Z4115 u42 42) u106 106)⟩,⟨Z823,Z1850,Z2946,Z823⟩,⟨(R u85 Z1112 85),Z2177,Z3299,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R Z2195 u59 59),Z3310⟩,⟨(R u65 Z437 65),(R Z1392 u92 92),Z2471,Z3829⟩,⟨(R Z669 u69 69),Z1587,Z2815,(R (R Z4123 u42 42) u106 106)⟩,⟨Z898,(R Z1868 u108 108),(R u57 Z2953 57),Z898⟩⟩,⟨⟨(R u65 Z118 65),Z1213,(R u101 Z2304 101),Z3491⟩,⟨(R Z507 u106 106),(R u85 Z1475 85),Z2588,Z3884⟩,⟨Z751,Z1617,Z2859,Z751⟩,⟨Z936,(R u101 Z1936 101),Z3105,Z936⟩⟩,⟨⟨Z180,(R u121 Z1268 121),(R Z2381 u106 106),Z3617⟩,⟨Z551,Z1529,Z2644,(R (R Z3970 u42 42) u106 106)⟩,⟨Z785,Z1712,Z2911,Z785⟩,⟨Z989,Z2011,(R Z3184 u64 64),Z989⟩⟩,⟨⟨Z309,Z1339,Z2418,Z3758⟩,⟨(R Z613 u108 108),Z1549,Z2764,(R (R Z4068 u42 42) u106 106)⟩,⟨Z812,Z1800,(R u121 Z2935 121),Z812⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2055,Z3257,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R Z2220 u108 108),Z3333⟩,⟨(R u65 Z446 65),Z1400,Z2485,Z3861⟩,⟨Z698,Z1592,Z2839,Z4131⟩,⟨Z921,(R u101 Z1889 101),(R u121 Z2981 121),Z921⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2343,Z3512⟩,⟨Z519,(R u85 Z1487 85),Z2592,Z3897⟩,⟨Z768,(R Z1632 u64 64),(R (R Z2885 u52 52) u64 64),Z768⟩,⟨Z967,(R u101 Z1940 101),(R u57 Z3118 57),Z967⟩⟩,⟨⟨Z184,(R u121 Z1280 121),Z2389,Z3639⟩,⟨Z557,Z1536,Z2676,Z4035⟩,⟨Z791,Z1754,(R u57 Z2918 57),Z791⟩,⟨(R Z1014 u52 52),Z2030,Z3205,(R Z1014 u52 52)⟩⟩,⟨⟨Z334,(R Z1363 u59 59),Z2425,Z3763⟩,⟨(R (R Z617 u92 92) u108 108),Z1553,Z2791,Z4072⟩,⟨Z816,Z1811,(R u121 Z2939 121),Z816⟩,⟨(R u85 Z1104 85),Z2060,Z3261,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u60 Z2229 60),Z3395⟩,⟨Z471,(R u60 Z1404 60),(R u121 Z2516 121),Z3874⟩,⟨Z715,Z1598,Z2849,Z4152⟩,⟨Z925,Z1905,(R u121 Z3039 121),Z925⟩⟩,⟨⟨Z158,Z1223,Z2365,Z3563⟩,⟨Z542,Z1507,(R (R Z2616 u52 52) u59 59),Z3917⟩,⟨Z775,Z1642,Z2892,Z775⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z3143 121),Z971⟩⟩,⟨⟨Z190,Z1311,Z2409,Z3663⟩,⟨Z564,Z1540,Z2683,(R (R Z4054 u42 42) u106 106)⟩,⟨Z796,Z1765,(R u57 Z2926 57),Z796⟩,⟨(R Z1037 u92 92),Z2045,Z3209,(R Z1037 u92 92)⟩⟩,⟨⟨Z379,Z1381,Z2432,Z3786⟩,⟨Z647,Z1571,Z2795,Z4112⟩,⟨Z820,Z1818,(R u121 Z2943 121),Z820⟩,⟨(R u85 Z1108 85),(R u121 Z2109 121),Z3293,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1199,(R u60 Z2240 60),Z3439⟩,⟨Z496,(R u60 Z1412 60),(R Z2563 u52 52),Z3880⟩,⟨Z721,Z1606,(R Z2853 u117 117),Z721⟩,⟨Z929,(R u101 Z1932 101),(R (R (R u60 (R (R Z3074 u52 52) u59 59) 60) u64 64) u188 188),Z929⟩⟩,⟨⟨Z175,Z1231,Z2375,Z3575⟩,⟨Z546,Z1517,Z2639,Z3940⟩,⟨Z780,(R Z1654 u92 92),Z2907,Z780⟩,⟨Z982,(R u101 Z1996 101),(R Z3179 u64 64),Z982⟩⟩,⟨⟨Z288,(R Z1335 u92 92),Z2414,Z3719⟩,⟨Z588,Z1544,Z2692,Z4061⟩,⟨Z807,Z1796,(R u121 Z2931 121),Z807⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2050,(R (R Z3233 u59 59) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z402,(R Z1388 u92 92),(R Z2458 u64 64),Z3792⟩,⟨Z657,Z1583,(R Z2803 u117 117),(R (R Z4116 u42 42) u106 106)⟩,⟨Z824,Z1854,(R u60 (R u57 Z2947 57) 60),Z824⟩,⟨Z1128,Z2179,Z3300,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R Z2217 u108 108),(R Z3311 u124 124)⟩,⟨(R u65 Z440 65),Z1393,(R Z2482 u108 108),Z3830⟩,⟨Z671,Z1588,Z2823,Z4125⟩,⟨Z903,(R Z1869 u108 108),(R u57 Z2955 57),Z903⟩⟩,⟨⟨(R u65 Z125 65),Z1215,(R u101 Z2313 101),Z3501⟩,⟨(R Z510 u106 106),(R u85 Z1478 85),Z2589,Z3885⟩,⟨Z756,(R Z1629 u64 64),(R (R Z2880 u52 52) u64 64),Z756⟩,⟨Z945,(R u101 Z1937 101),(R u57 Z3106 57),Z945⟩⟩,⟨⟨Z181,(R u121 Z1271 121),Z2382,Z3619⟩,⟨Z554,Z1530,Z2645,Z3972⟩,⟨Z786,(R (R Z1734 u33 33) u42 42),(R u57 Z2915 57),Z786⟩,⟨Z990,Z2025,Z3199,Z990⟩⟩,⟨⟨Z331,(R Z1340 u92 92),Z2420,Z3759⟩,⟨(R (R Z614 u92 92) u108 108),Z1550,Z2766,Z4069⟩,⟨Z813,Z1801,(R u121 Z2936 121),Z813⟩,⟨(R u21 Z1077 21),Z2056,Z3258,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1168 85),(R Z2221 u108 108),Z3337⟩,⟨(R u65 Z447 65),(R u60 Z1401 60),(R Z2486 u108 108),Z3866⟩,⟨Z700,Z1595,Z2840,Z4132⟩,⟨Z922,(R u101 Z1891 101),(R u121 Z3036 121),Z922⟩⟩,⟨⟨(R u65 Z130 65),Z1219,Z2345,Z3517⟩,⟨Z531,(R u85 Z1488 85),Z2593,(R (R Z3907 u42 42) u106 106)⟩,⟨Z771,Z1634,Z2886,Z771⟩,⟨Z968,(R u101 Z1941 101),(R u121 Z3132 121),Z968⟩⟩,⟨⟨Z185,Z1288,Z2390,Z3644⟩,⟨Z558,Z1537,Z2677,(R (R Z4039 u42 42) u106 106)⟩,⟨Z792,Z1757,(R u57 Z2923 57),Z792⟩,⟨(R Z1015 u52 52),Z2031,Z3206,(R Z1015 u52 52)⟩⟩,⟨⟨Z335,(R Z1364 u59 59),Z2426,Z3776⟩,⟨Z621,Z1559,Z2792,Z4075⟩,⟨Z817,(R Z1813 u97 97),(R u121 Z2940 121),Z817⟩,⟨(R u85 Z1105 85),Z2061,Z3262,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1182,Z2230,Z3432⟩,⟨Z486,(R u60 Z1407 60),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3875⟩,⟨Z718,Z1600,Z2850,Z4163⟩,⟨Z926,(R u37 Z1906 37),(R u121 Z3040 121),Z926⟩⟩,⟨⟨Z160,Z1225,Z2369,Z3564⟩,⟨Z543,Z1510,(R (R Z2618 u52 52) u59 59),Z3924⟩,⟨Z777,Z1646,Z2897,Z777⟩,⟨Z972,(R u101 Z1986 101),(R u121 Z3144 121),Z972⟩⟩,⟨⟨Z247,Z1312,Z2411,Z3665⟩,⟨Z565,Z1541,Z2685,Z4056⟩,⟨Z797,Z1773,(R u57 Z2927 57),Z797⟩,⟨(R Z1039 u92 92),Z2046,Z3210,(R Z1039 u92 92)⟩⟩,⟨⟨Z399,Z1384,Z2434,Z3787⟩,⟨Z648,Z1572,Z2796,Z4113⟩,⟨Z821,Z1845,(R u121 Z2944 121),Z821⟩,⟨(R u85 Z1109 85),Z2170,Z3294,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1200,(R u60 Z2242 60),Z3465⟩,⟨Z497,(R u60 Z1413 60),Z2579,Z3881⟩,⟨Z723,Z1607,(R Z2855 u117 117),Z723⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),(R Z930 u81 81)⟩⟩,⟨⟨Z176,Z1232,(R Z2377 u106 106),Z3578⟩,⟨Z547,Z1518,Z2641,(R (R Z3950 u42 42) u106 106)⟩,⟨Z781,(R Z1655 u92 92),Z2908,Z781⟩,⟨(R Z983 u81 81),(R u101 Z1998 101),(R Z3180 u64 64),(R Z983 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1336 u92 92),Z2415,Z3721⟩,⟨Z592,Z1545,(R Z2694 u124 124),Z4063⟩,⟨Z808,Z1797,(R u121 Z2932 121),Z808⟩,⟨(R u85 Z1060 85),Z2051,(R (R Z3234 u59 59) u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨Z403,(R Z1389 u92 92),(R Z2459 u64 64),Z3826⟩,⟨Z660,Z1584,(R Z2804 u117 117),(R (R Z4117 u42 42) u106 106)⟩,⟨Z825,(R Z1865 u108 108),(R u60 (R u57 Z2948 57) 60),Z825⟩,⟨(R u21 Z1131 21),(R Z2191 u59 59),Z3304,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1159 85),(R Z2218 u108 108),(R Z3315 u124 124)⟩,⟨(R u65 Z441 65),Z1397,(R Z2483 u108 108),Z3832⟩,⟨Z681,Z1589,Z2837,Z4126⟩,⟨(R Z904 u17 17),(R Z1870 u108 108),(R u121 Z2977 121),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2325,Z3508⟩,⟨Z512,(R u85 Z1481 85),Z2590,Z3886⟩,⟨Z757,(R Z1630 u64 64),(R (R Z2881 u52 52) u64 64),Z757⟩,⟨Z954,(R u101 Z1938 101),(R u57 Z3112 57),Z954⟩⟩,⟨⟨Z182,(R u121 Z1274 121),Z2385,Z3620⟩,⟨Z555,Z1532,Z2646,Z3979⟩,⟨Z787,Z1750,(R u57 Z2916 57),Z787⟩,⟨Z991,Z2028,Z3200,Z991⟩⟩,⟨⟨Z332,Z1341,Z2421,Z3761⟩,⟨(R (R Z615 u92 92) u108 108),Z1551,Z2768,Z4070⟩,⟨Z814,Z1808,(R u121 Z2937 121),Z814⟩,⟨(R u21 Z1078 21),Z2057,Z3259,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1169 85),Z2222,Z3339⟩,⟨Z455,Z1402,(R Z2487 u108 108),Z3868⟩,⟨Z702,Z1596,Z2841,Z4133⟩,⟨Z923,(R u101 Z1895 101),(R u121 Z3037 121),Z923⟩⟩,⟨⟨Z139,Z1221,Z2358,Z3521⟩,⟨Z539,Z1496,Z2594,Z3909⟩,⟨Z772,Z1635,Z2888,Z772⟩,⟨Z969,Z1957,(R u121 Z3137 121),Z969⟩⟩,⟨⟨Z187,Z1309,Z2392,Z3645⟩,⟨Z559,Z1538,Z2679,Z4050⟩,⟨Z793,(R (R Z1760 u97 97) u106 106),(R u57 Z2924 57),Z793⟩,⟨Z1034,Z2042,Z3207,Z1034⟩⟩,⟨⟨Z344,(R Z1365 u59 59),Z2427,Z3778⟩,⟨Z622,Z1560,Z2793,(R (R Z4103 u42 42) u106 106)⟩,⟨Z818,(R Z1814 u97 97),(R u121 Z2941 121),Z818⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3263,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1192,(R u60 Z2231 60),Z3433⟩,⟨Z488,(R u60 Z1409 60),Z2541,Z3876⟩,⟨Z719,Z1603,Z2851,Z4164⟩,⟨Z927,(R u37 Z1910 37),(R u121 Z3041 121),Z927⟩⟩,⟨⟨Z172,Z1226,Z2370,Z3572⟩,⟨Z544,Z1513,(R (R Z2619 u52 52) u59 59),(R (R Z3929 u42 42) u106 106)⟩,⟨Z778,Z1648,Z2901,Z778⟩,⟨Z979,(R u101 Z1987 101),(R u121 Z3150 121),Z979⟩⟩,⟨⟨Z284,Z1314,Z2412,Z3668⟩,⟨Z586,Z1542,Z2686,Z4057⟩,⟨Z805,Z1785,(R u57 Z2928 57),Z805⟩,⟨(R Z1040 u92 92),Z2048,Z3211,(R Z1040 u92 92)⟩⟩,⟨⟨Z400,Z1385,Z2435,Z3789⟩,⟨Z651,Z1580,Z2797,(R (R Z4114 u42 42) u106 106)⟩,⟨Z822,Z1848,(R u121 Z2945 121),Z822⟩,⟨(R u85 Z1111 85),Z2175,Z3298,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1201,(R u60 Z2243 60),Z3467⟩,⟨Z499,(R u60 Z1414 60),Z2580,Z3882⟩,⟨Z747,Z1608,(R Z2856 u117 117),Z747⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R (R u60 (R (R Z3076 u52 52) u59 59) 60) u188 188),(R Z932 u81 81)⟩⟩,⟨⟨Z177,(R u57 Z1239 57),(R Z2378 u106 106),Z3579⟩,⟨Z548,Z1519,Z2642,Z3952⟩,⟨Z783,(R Z1657 u92 92),Z2909,Z783⟩,⟨(R Z985 u81 81),(R u101 Z1999 101),(R Z3181 u64 64),(R Z985 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1337 u92 92),Z2416,Z3722⟩,⟨Z602,Z1546,(R Z2695 u124 124),Z4064⟩,⟨Z809,Z1798,(R u121 Z2933 121),Z809⟩,⟨(R u85 Z1062 85),Z2052,(R (R Z3236 u59 59) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨Z404,(R Z1390 u92 92),(R Z2460 u64 64),Z3827⟩,⟨(R Z665 u69 69),Z1585,Z2806,(R (R Z4120 u42 42) u106 106)⟩,⟨Z827,(R Z1866 u108 108),(R u60 (R u57 Z2950 57) 60),Z827⟩,⟨(R u21 Z1133 21),(R Z2193 u59 59),Z3305,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
