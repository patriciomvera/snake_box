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
private def s2754684 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 123709890863261) (lf 3539301)) (node (lf 10134659219) (lf 68723570810925) (lf 8781695141208057757862) (lf 14362574876)) (node (lf 103914654638229) (lf 1153027620231151776) (lf 132507192107217) (lf 131953475846196)) (node (lf 127004935774343) (lf 15906611405) (lf 9445872513900345000124) (lf 16107962480))) (node (node (lf 10000375941) (lf 12550840499) (lf 140202699612375) (lf 3391869)) (node (lf 810733705035423890) (lf 139100905971869) (lf 909419) (lf 12215148598)) (node (lf 123705863954589) (lf 125907571875973) (lf 1666398938913718322) (lf 12885450816)) (node (lf 1044931881915941000) (lf 62127843434513) (lf 141304359002353) (lf 1044931881915941000))) (node (node (lf 110511187370119) (lf 1098981675319574676) (lf 1153045214564941984) (lf 15033565200)) (node (lf 118208171532423) (lf 69823216672799) (lf 139104396091565) (lf 1925155)) (node (lf 303139) (lf 8486466157489704943750) (lf 9224480056518695862450) (lf 1835075)) (node (lf 11879686309) (lf 14698602707) (lf 3383707) (lf 11879686309))) (node (node (lf 42333143965709) (lf 450601) (lf 9003074085041039229092) (lf 1753240)) (node (lf 32437673631771) (lf 140200551833759) (lf 132507192058063) (lf 15033761832)) (node (lf 125906229469349) (lf 1794253) (lf 17114833147) (lf 15436677222)) (node (lf 11879702695) (lf 9076798001593970114710) (lf 3547567) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 1135030266232520860) (lf 3457383)) (node (lf 10403111059) (lf 139101174472891) (lf 132506789404901) (lf 98966650126366)) (node (lf 86441664369572614550798358) (lf 565315) (lf 141303419347121) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 7449747535) (lf 2089087) (lf 138553766936676))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 8265145767599913156766) (lf 3539325)) (node (lf 87421443301523) (lf 9298023808194401632412) (lf 1958123) (lf 1335363)) (node (lf 123708011454623) (lf 1630279) (lf 2007251) (lf 15033958464)) (node (lf 1532077) (lf 132506252353743) (lf 141304358904001) (lf 1532077))) (node (node (lf 110510650499205) (lf 4228309031) (lf 6913040483) (lf 139647641436176)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 139104127393965) (lf 16107462768)) (node (lf 1351843) (lf 128107132035271) (lf 17114783975) (lf 15436636262)) (node (lf 11611185293) (lf 565269) (lf 3227943) (lf 11611185293))) (node (node (lf 918828892453732493) (lf 1531963) (lf 9003074085041038983332) (lf 1245291)) (node (lf 120409073901723) (lf 1581121) (lf 140203773452495) (lf 139649252048936)) (node (lf 125905692565637) (lf 1925327) (lf 17114816699) (lf 1835222)) (node (lf 12819226791) (lf 16846135515) (lf 3293515) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 69825364451359) (lf 3457393)) (node (lf 86321931657363) (lf 106115557138605) (lf 132506789404841) (lf 14362591262)) (node (lf 88521357615247) (lf 1614019) (lf 8892402629997261095088) (lf 15033876534)) (node (lf 2751782949) (lf 16040730831) (lf 1720444884026638398) (lf 16913358972))) (node (node (lf 13355786375) (lf 11363464594523139899412) (lf 123710025113761) (lf 3441023)) (node (lf 100615985504407) (lf 69823350956091) (lf 68727060930661) (lf 1753123)) (node (lf 106113677861009) (lf 113812943986823) (lf 2023635) (lf 15772155968)) (node (lf 1532067) (lf 132506252353741) (lf 141304224555201) (lf 1532067))) (node (node (lf 92919001391241) (lf 135801968320663) (lf 1603340847750594628) (lf 1335448)) (node (lf 720660063086346376) (lf 106115691307167) (lf 1957999) (lf 17046986878)) (node (lf 1351717) (lf 936859236700815496) (lf 16577781943) (lf 16107044931)) (node (lf 15906218125) (lf 122609976533143) (lf 3326251) (lf 15906218125))) (node (node (lf 43432789811215) (lf 12685107379) (lf 1612345298024710182) (lf 17046896766)) (node (lf 981886983952621714) (lf 141300197744829) (lf 9372026984762365821102) (lf 13087703092)) (node (lf 8412526040113556504708) (lf 1679437) (lf 1711436586065690684) (lf 1925334)) (node (lf 16040452239) (lf 14698569883) (lf 3490133) (lf 16040452239)))) (node (node (node (lf 4630814725) (lf 8855234388183685070992) (lf 123710025162959) (lf 3252619)) (node (lf 99516339658901) (lf 139101174472877) (lf 128108474212521) (lf 11275624488)) (node (lf 1318945) (lf 1613893) (lf 1007715) (lf 15772074038)) (node (lf 792726454291169416) (lf 13893165199) (lf 9445881521099733975230) (lf 139654083887216))) (node (node (lf 13356032135) (lf 134702859460757) (lf 141302345474209) (lf 98965710602256)) (node (lf 118209782161559) (lf 69823350956063) (lf 139104396091621) (lf 15301640227)) (node (lf 7084274890716363292816) (lf 127008023109831) (lf 2056371) (lf 1638467)) (node (lf 3288703013) (lf 132505178546321) (lf 3326211) (lf 3288703013))) (node (node (lf 7379382255801213173892) (lf 1107986125593821334) (lf 130307497681061) (lf 12886147136)) (node (lf 87971199107208) (lf 140200551866551) (lf 69826572574767) (lf 11274838056)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 8389615707) (lf 17046683715)) (node (lf 7449485359) (lf 999917328870719638) (lf 3375425) (lf 7449485359))) (node (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 127008828350631) (lf 100066027552796)) (node (lf 85837127663781805736230924) (lf 106115557105825) (lf 1657386792662171696) (lf 125356405981236)) (node (lf 100617059377319) (lf 14027432077) (lf 141304224653501) (lf 15302656100)) (node (lf 62125695672337) (lf 8389369885) (lf 3391845) (lf 62125695672337))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 139103322218653) (lf 3359079)) (node (lf 10403094675) (lf 68723570810909) (lf 9076843046387410583718) (lf 15033663516)) (node (lf 121506840682645) (lf 1153027620231053472) (lf 132507192107185) (lf 138550545711156)) (node (lf 100617059360903) (lf 15906480269) (lf 9445872513899808129212) (lf 16913268860))) (node (node (lf 11074183301) (lf 12148170899) (lf 140202699579599) (lf 3416479)) (node (lf 810733704834072708) (lf 139100905906333) (lf 876643) (lf 12885426211)) (node (lf 106113677910169) (lf 125907840311429) (lf 2023669) (lf 13087801408)) (node (lf 10994736881380318609442) (lf 62127843418129) (lf 141304359002337) (lf 10994736881380318609442))) (node (node (lf 110512261111943) (lf 1098977826827436180) (lf 1153045214564843680) (lf 125353990062096)) (node (lf 118209782210711) (lf 69823216607263) (lf 132507057627309) (lf 1335403)) (node (lf 319523) (lf 114912455614661) (lf 16980549861) (lf 1835203)) (node (lf 12685025453) (lf 14430134419) (lf 3522845) (lf 12685025453))) (node (node (lf 95117487743109) (lf 532533) (lf 8707908163813707907236) (lf 1835160)) (node (lf 50029859676187) (lf 7084410014100092207262) (lf 140203907735759) (lf 11275165736)) (node (lf 125905424130181) (lf 1925325) (lf 16980599003) (lf 16107765872)) (node (lf 12819243183) (lf 1794139) (lf 3227975) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 1135028616763637916) (lf 3375473)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 128108608659657) (lf 100066161770526)) (node (lf 86441664369572614550798350) (lf 581699) (lf 132507057660081) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 1720444884832075870) (lf 15435915366))) (node (node (lf 4765048839) (lf 4094074931) (lf 9371954918371161129118) (lf 3359103)) (node (lf 100615582834835) (lf 9298010295745849426076) (lf 1925347) (lf 1597603)) (node (lf 106113677893785) (lf 1468216364241534982) (lf 2007219) (lf 125357211287616)) (node (lf 1433763) (lf 123709085573265) (lf 141304358772929) (lf 1433763))) (node (node (lf 92919001325701) (lf 3691307031) (lf 15504023779) (lf 10470227996)) (node (lf 88520954929301) (lf 106115691372719) (lf 8855504637150434525356) (lf 16912449571)) (node (lf 1368227) (lf 114912455614601) (lf 17114783959) (lf 1925187)) (node (lf 15906218149) (lf 1531274456344330260) (lf 3162411) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 4228358203) (lf 1892455) (lf 1925272)) (node (lf 837756402579759250) (lf 35738356260913) (lf 140203773452463) (lf 100067638165556)) (node (lf 125906229436549) (lf 1794243) (lf 9372081034554964132026) (lf 15302574180)) (node (lf 11745419407) (lf 14967070931) (lf 3342667) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 69825364353055) (lf 3482023)) (node (lf 99516071190675) (lf 106115557138589) (lf 128108608430249) (lf 15033679902)) (node (lf 105014166282395) (lf 1630403) (lf 9445818464107209818288) (lf 125356540198966)) (node (lf 3288670247) (lf 14027448463) (lf 140204578693311) (lf 17046683755))) (node (node (lf 11208351879) (lf 103915996995733) (lf 141302345490593) (lf 3473791)) (node (lf 118208171548823) (lf 69823350956087) (lf 62129722662989) (lf 1753251)) (node (lf 123705863905425) (lf 127008023060679) (lf 2023603) (lf 131954281152576)) (node (lf 1925307) (lf 123709085556881) (lf 141303419248833) (lf 1925307))) (node (node (lf 110511187435657) (lf 855784546461073558) (lf 1603340847750594596) (lf 11275534376)) (node (lf 720660063086346376) (lf 140200686117039) (lf 69826572574823) (lf 98967321215016)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 16577650871) (lf 16107724912)) (node (lf 8707709976289488437388) (lf 135804653068439) (lf 3522869) (lf 8707709976289488437388))) (node (node (lf 113809185431687) (lf 12685107355) (lf 1612349146650951718) (lf 10940022812)) (node (lf 1286173) (lf 106115691323553) (lf 9372022478413690945710) (lf 13423247412)) (node (lf 1368103) (lf 14027432133) (lf 1711436586065559612) (lf 16107880560)) (node (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3318163) (lf 8781505959783715618958)))) (node (node (node (lf 10000343173) (lf 8855301943827497320592) (lf 140202833862871) (lf 3449251)) (node (lf 99516071190661) (lf 139101174472861) (lf 132506789159081) (lf 12080021539)) (node (lf 18144022470673) (lf 6778626117) (lf 1007699) (lf 131953610063926)) (node (lf 1044931881915957412) (lf 16040845519) (lf 9445881521099197104318) (lf 1044931881915957412))) (node (node (lf 7305658333200028598407) (lf 134702322458773) (lf 141302345375905) (lf 100065222246416)) (node (lf 100615985488019) (lf 69823216705591) (lf 132507057823949) (lf 15302156388)) (node (lf 8264866511433774596240) (lf 127008023044231) (lf 1859795) (lf 1638595)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 3350935) (lf 4094042157))) (node (node (lf 7379454313395251101828) (lf 1107989974220062870) (lf 130307766132933) (lf 1245251)) (node (lf 87971199090824) (lf 140200551866527) (lf 69826438291535) (lf 13087604776)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 8389615675) (lf 17047249022)) (node (lf 4228243495) (lf 1108007568553951382) (lf 3408193) (lf 4228243495))) (node (node (lf 7674638247921714299016) (lf 1548349) (lf 131407143297191) (lf 105563585773596)) (node (lf 88521223397525) (lf 141300197728417) (lf 1657386792661942320) (lf 126455917625396)) (node (lf 127005338443943) (lf 14832738501) (lf 139104127525053) (lf 15436873830)) (node (lf 62125695639569) (lf 139103322218715) (lf 3424613) (lf 62125695639569))))) (node (node (node (node (lf 1204357) (lf 132504104607919) (lf 1135030266232520908) (lf 3408231)) (node (lf 12013707411) (lf 106115557187765) (lf 9076870068535266164902) (lf 10940039198)) (node (lf 8117414157133615939724) (lf 1153027620096835744) (lf 132507192074417) (lf 139650057355316)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 17047486590))) (node (node (lf 13221666949) (lf 12550856883) (lf 122609976598687) (lf 3441021)) (node (lf 810733705035423876) (lf 7084401006900703232156) (lf 1007723) (lf 12886237248)) (node (lf 123705863954585) (lf 918844288368394372) (lf 2056437) (lf 13423345728)) (node (lf 1433773) (lf 123709085573321) (lf 141304359002305) (lf 1433773))) (node (node (lf 84122371432581) (lf 1098981675319459988) (lf 1153045214430625952) (lf 126453501706256)) (node (lf 118209782145159) (lf 106115691405495) (lf 139104127590573) (lf 1925283)) (node (lf 417827) (lf 128106595147973) (lf 16980549813) (lf 15301640259)) (node (lf 15906250925) (lf 680005) (lf 3522847) (lf 15906250925))) (node (node (lf 112711552868493) (lf 434217) (lf 9003056068993060733092) (lf 15302066276)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 140203907735727) (lf 15771959336)) (node (lf 99517413499013) (lf 1695939) (lf 16980598971) (lf 16913072252)) (node (lf 11879702671) (lf 14967087323) (lf 3293511) (lf 11879702671)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 1135030266232406172) (lf 3408241)) (node (lf 1220629) (lf 139100906021045) (lf 128108608659625) (lf 105563719991326)) (node (lf 86441664369572614550765582) (lf 680003) (lf 9445818464107210014928) (lf 13423263798)) (node (lf 8486322024707295297670) (lf 14027448519) (lf 1720444884832075838) (lf 131956831289446))) (node (node (lf 10134560903) (lf 3557187621) (lf 9371950412022486253726) (lf 3383707)) (node (lf 118207768879251) (lf 9298023808193998979228) (lf 2056427) (lf 1638435)) (node (lf 123705863938201) (lf 118211393167559) (lf 2056439) (lf 126456722931776)) (node (lf 1532079) (lf 123709085556937) (lf 141304224686305) (lf 1532079))) (node (node (lf 110511187370117) (lf 105015642742935) (lf 8634112179769926238370) (lf 10604445726)) (node (lf 84122774184073) (lf 106115691372703) (lf 9298240007368015970476) (lf 16912769148)) (node (lf 1466531) (lf 128106595147913) (lf 17114783927) (lf 1597547)) (node (lf 12684992653) (lf 122609976631495) (lf 3244331) (lf 12684992653))) (node (node (lf 17043571204103) (lf 94905178124558541550665754) (lf 1612349146651181126) (lf 16107372656)) (node (lf 981871590655615122) (lf 11806208975238779502624) (lf 9372026984762366017742) (lf 105565196386356)) (node (lf 6641602578041397330052) (lf 1925339) (lf 2072701) (lf 15436791910)) (node (lf 16040452263) (lf 16846151899) (lf 3424597) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 132503030800529) (lf 123710025195735) (lf 3359091)) (node (lf 99516339626131) (lf 139101174472885) (lf 132506789388489) (lf 138549069316126)) (node (lf 105014166282391) (lf 1728707) (lf 9445818464106941382832) (lf 126456051843126)) (node (lf 3288670245) (lf 14966972615) (lf 9445881521099734106334) (lf 17047576702))) (node (node (lf 11208417415) (lf 103915996881045) (lf 141302345474257) (lf 3539327)) (node (lf 100615582834823) (lf 35738356146207) (lf 62129722662957) (lf 1835043)) (node (lf 123708011454617) (lf 118210990497927) (lf 2056419) (lf 138551351017536)) (node (lf 1053944579064430754) (lf 132506252353737) (lf 1157563658807279808) (lf 1053944579064430754))) (node (node (lf 110512261177481) (lf 1107989974220161190) (lf 1603336999258325028) (lf 12080840756)) (node (lf 87971199107220) (lf 140200686117023) (lf 62129856897103) (lf 100066832859176)) (node (lf 55528894341157) (lf 1044945627757707400) (lf 2056315) (lf 16912449603)) (node (lf 1433647) (lf 135804116066455) (lf 3359035) (lf 1433647))) (node (node (lf 927837191354310790) (lf 12819325083) (lf 131407277777063) (lf 92369446043676)) (node (lf 85837127663781805736280084) (lf 141300197744817) (lf 1974385) (lf 14362771508)) (node (lf 56628540137479) (lf 14832771277) (lf 14020088513050138345532) (lf 16913186940)) (node (lf 1450033) (lf 1810525) (lf 3514795) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 3959873587) (lf 123710025162911) (lf 3187075)) (node (lf 99516339626117) (lf 103915996946589) (lf 1080992019110461640) (lf 12080930868)) (node (lf 35736342749213) (lf 125907840344261) (lf 1007667) (lf 138550679928886)) (node (lf 1044928033423917192) (lf 16040714383) (lf 9445881518900173848766) (lf 1044928033423917192))) (node (node (lf 84122371432583) (lf 846776247694688404) (lf 1153045214564942032) (lf 105562780467216)) (node (lf 118208171532435) (lf 69823216705567) (lf 132507057823917) (lf 15435874339)) (node (lf 8265006124671624773784) (lf 7896134315035445444742) (lf 1859763) (lf 1753155)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 3416479) (lf 7315267629))) (node (node (lf 1155085) (lf 450613) (lf 128108474179749) (lf 1597592)) (node (lf 1269787) (lf 105015642808479) (lf 69826438291503) (lf 13423149096)) (node (lf 125905692598437) (lf 1695949) (lf 8523833435) (lf 1753288)) (node (lf 7449468967) (lf 1108003719927611542) (lf 3473729) (lf 7449468967))) (node (node (lf 7674638256168252850316) (lf 68723839311925) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 103914654638235) (lf 869299194305052832) (lf 1657386792527724592) (lf 12080472116)) (node (lf 100616656707719) (lf 15906480325) (lf 9445872513900345131228) (lf 1835115)) (node (lf 62126769446929) (lf 123709890977949) (lf 3457381) (lf 62126769446929))))) (node (node (node (node (lf 1335429) (lf 106114751766697) (lf 1008927827197264028) (lf 3424615)) (node (lf 14161191059) (lf 106115557187741) (lf 9076870067985174806694) (lf 92369580261406)) (node (lf 1302559) (lf 1597507) (lf 132507057856721) (lf 105565330604086)) (node (lf 127005875298439) (lf 5436465223) (lf 9445872510601273245884) (lf 15772450916))) (node (node (lf 13221798021) (lf 12282388627) (lf 140202699579551) (lf 3473789)) (node (lf 1237015) (lf 9298023808194401697948) (lf 1941739) (lf 1597475)) (node (lf 123705863954577) (lf 1026932878448541828) (lf 2007267) (lf 14362869824)) (node (lf 1417379) (lf 132505178595529) (lf 141304358904033) (lf 1417379))) (node (node (lf 92918464454789) (lf 1499191) (lf 1859683) (lf 138548129792016)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 130307497500845) (lf 16107044899)) (node (lf 811043) (lf 110514274869385) (lf 16443547829) (lf 15302418532)) (node (lf 12684992677) (lf 761925) (lf 3178789) (lf 12684992677))) (node (node (lf 112711552835717) (lf 532521) (lf 9003074083391570215076) (lf 15436284006)) (node (lf 120407194820755) (lf 9371806279240076607646) (lf 132507191861423) (lf 138549740404776)) (node (lf 125906229502117) (lf 1794255) (lf 17114816731) (lf 17047289982)) (node (lf 16040468655) (lf 14832853203) (lf 3244363) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 1826911) (lf 3441009)) (node (lf 3557007381) (lf 139100906021021) (lf 132506789404873) (lf 13087522846)) (node (lf 88521357615255) (lf 811075) (lf 9445818464107210014896) (lf 14362787894)) (node (lf 1384489) (lf 14966989007) (lf 1720444884831944766) (lf 16108052592))) (node (node (lf 11208302727) (lf 4094074917) (lf 123710025212065) (lf 3408255)) (node (lf 87421443301511) (lf 1564735) (lf 1941613) (lf 1638563)) (node (lf 123708011454621) (lf 127007486189767) (lf 2023651) (lf 12885778496)) (node (lf 1925295) (lf 132505178579145) (lf 141304224686273) (lf 1925295))) (node (node (lf 110512261111941) (lf 135802505322663) (lf 55531981545509) (lf 1245219)) (node (lf 88520954912905) (lf 140200686117047) (lf 9298226494919463764140) (lf 17046683683)) (node (lf 1859747) (lf 1044949476249747652) (lf 16577781975) (lf 1925315)) (node (lf 15906349229) (lf 135804653068487) (lf 3309867) (lf 15906349229))) (node (node (lf 25840603766799) (lf 12819341499) (lf 1612349146651181094) (lf 16912679036)) (node (lf 981886983952629915) (lf 106115691421857) (lf 8855513644349823500462) (lf 12080144436)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 1711436586065690716) (lf 1753195)) (node (lf 16040583343) (lf 14967070875) (lf 3473749) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 132504104607889) (lf 140202833862875) (lf 3391859)) (node (lf 86321931657349) (lf 106115557073053) (lf 132506789388457) (lf 11274616867)) (node (lf 122606352326807) (lf 1859779) (lf 9445818463007429755056) (lf 12214689846)) (node (lf 128104447385737) (lf 16040714439) (lf 9445881521099734106302) (lf 138554572243056))) (node (node (lf 13355901063) (lf 134702859460773) (lf 123709890896033) (lf 10201726992)) (node (lf 118207768879239) (lf 69823350956079) (lf 68726792429613) (lf 1835171)) (node (lf 123708011454609) (lf 127007083520135) (lf 2056403) (lf 139650862661696)) (node (lf 1417261) (lf 123709085524113) (lf 3227907) (lf 1417261))) (node (node (lf 110512261243017) (lf 1107989974220161174) (lf 1603340847750348836) (lf 12215058486)) (node (lf 84122707067016) (lf 105015911309471) (lf 62129856897071) (lf 105564391079976)) (node (lf 88253503491431971867082756) (lf 1044949476249747592) (lf 8523849851) (lf 16913031292)) (node (lf 4228259887) (lf 1108007568553951430) (lf 3391803) (lf 4228259887))) (node (node (lf 6493974569610265067656) (lf 16845889723) (lf 128108608413863) (lf 98966515908636)) (node (lf 85837127663781805736280076) (lf 141300197744801) (lf 1657386792662171728) (lf 15033860148)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1711436585126035516) (lf 17047404670)) (node (lf 62125695688721) (lf 8389369947) (lf 3375461) (lf 62125695688721)))) (node (node (node (lf 13221568645) (lf 12282405043) (lf 140202833862863) (lf 3375485)) (node (lf 702645114753925252) (lf 139100905971885) (lf 1080992019110461608) (lf 12214255651)) (node (lf 35736342732817) (lf 112713432342661) (lf 811091) (lf 139650191573046)) (node (lf 1044931881915957384) (lf 1712209) (lf 9408965512754617893054) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 1098981675319574692) (lf 1013431976714698912) (lf 14362476560)) (node (lf 118209782145171) (lf 69823216672815) (lf 139104396091597) (lf 15436374118)) (node (lf 1335331) (lf 8486430125394151096454) (lf 1728691) (lf 1753283)) (node (lf 3020201997) (lf 1728595) (lf 3547567) (lf 3020201997))) (node (node (lf 24740957921293) (lf 532535) (lf 9003074085041039229124) (lf 1638552)) (node (lf 17044376608787) (lf 140200551833775) (lf 140203907735783) (lf 14362673192)) (node (lf 99517145063557) (lf 1679555) (lf 8523833403) (lf 1835208)) (node (lf 7449600047) (lf 1108007568553853078) (lf 3522881) (lf 7449600047))) (node (node (lf 7674638256168252833928) (lf 68723839311901) (lf 9076870068535266394278) (lf 13087506460)) (node (lf 86322065875085) (lf 1153027620231151792) (lf 132507192107241) (lf 15772057652)) (node (lf 127005875314855) (lf 13758931085) (lf 9445872513900345131196) (lf 1925344)) (node (lf 106114751783081) (lf 139103322218701) (lf 3506533) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e133825f0da9 0x1e7601e80450029 0x94e129853304b5 0x8f611e852b0489) (w 0x96e04e8165053a 0x163a3cfc21f04ad 0x1e8e16087a18aae 0xb2616482d30369)) (q (w 0x1e96020804d0029 0x18342fcc6230bf1 0x161c29285828f4f 0x152c21183d68b07) (w 0x1ea631186208b0f 0x118e231852708d1 0x1652234c4d30b19 0x3aa3d5c5310a6e))) (q (q (w 0xdba07dc0fb0106 0xf6a3d6c41f082e 0x1ec605987af8a96 0x1ece049809b0029) (w 0x187c3dac62d0c55 0x1ee62b9858f0f6f 0x2a605480af0029 0x2be1ec853107bd)) (q (w 0x9021ecc419065a 0x1ea430647bb8a46 0x1efe27b856f0f7b 0x3623e0c52d0af9) (w 0xb440da47c3824a 0x112423642c7858e 0x15842d2858085a3 0x1f1e31185da8f8b)))) (q (q (q (w 0x1f2609a81230d25 0x15842c047cb81b2 0xa542a287c48f9b 0x170430a85208f8b) (w 0x18562d584408b83 0x1a323e5c7cb0e51 0x3643e58135024a 0x1f3e19a803a8f97)) (q (w 0xb862a682e104ad 0x1b5c39284990e55 0x1f4e24c845e8fa3 0x120a3eac2e10ce1) (w 0x1f5e199854f02fe 0x195a3ecc55304ad 0xccc1ee47d58faa 0x1f762ab858a8fb7))) (q (q (w 0xf6a2f6c61b0bd9 0x15842bf47df883a 0x1f8e19a80ae8fc3 0x168c3e647e58836) (w 0x1f9e316861e8f9b 0x6d23f4c5330481 0x84c18247eb840e 0x1fbe1da84448fdb)) (q (w 0x180c3f8c62d0c15 0x1fd625c85828fe7 0xd6c2e785f30bd1 0x5f412c45e98346) (w 0x1fe610982fe8fef 0x8f23fdc3350029 0xa542c047fd82b2 0xb5418147ff8a8a))))) (q (q (q (q (w 0x16ec2e848018246 0x14a41ee45d18346 0x20162a682569007 0x94a403c0390339) (w 0x89c12b480982fa 0xa842a285809017 0x203e2b281b4901b 0xd5a3d8c4270f61)) (q (w 0x6d2408c35506e6 0xfbc21548138382 0x205e1138014902b 0x20660bf85510909) (w 0x6d240dc17904a5 0x17d42f842d985b2 0x1bdc09a86ec8be3 0x1fee18987fa8beb))) (q (q (w 0x20763b481350e4d 0x207e096812b0e51 0x672410c4330b01 0x1f8a411c1490296) (w 0x10740574825882a 0x20a63168602904f 0x20ae298853f04b1 0x10f2416c56307e5)) (q (w 0x153412c482f87fe 0x173e2e781a29063 0x1fc62c687f10c55 0x20ce2498181033d) (w 0x145241ac39709e5 0xdf428648378b66 0xcdc40b82589073 0xdba40bc17f0aa2)))) (q (q (q (w 0x11141ca83e506f6 0x14ac2be483b8886 0x81c0ac81a0907b 0x21061098302907f) (w 0x210e260820b0a2d 0x211605b80ad0029 0x211e095809901b5 0x1a16342868f0029)) (q (w 0x1a3e05980b7015a 0x1acc39f80a90d21 0x154c12c40a98d1e 0x52c0a686a10d1f) (w 0x211405c86a09093 0x2d40558014908b 0x126c109819e9097 0x4ac14d8304909b))) (q (q (w 0x214630d8624909f 0xbf2429c05301b1 0x188242ac1e903c2 0x25c06d47c78f8e) (w 0x2166040801490af 0x16da42dc5610b29 0x16de00085cd0c32 0x13340e281cb0341)) (q (w 0x217e2b5854090bb 0x2186146829f0369 0x150412b82770ad5 0x18842b94863844e) (w 0xa8c0da45bd8b7a 0x16ec2dc428f851e 0x16e6111808a8547 0x90416b81c70369)))))) (q (q (q (q (q (w 0x16ee10f879f0486 0x15ba432c2250369 0x158c2a048678aae 0x21ae2ab857290d3) (w 0x1c6a436c2c50601 0x1432437c7130962 0x14342678515038a 0x21ce2b481b490e3)) (q (w 0xbfa2f6c5ed0c49 0x95a43ac1e903c2 0x21de0a5818510ca 0x6d243cc21f047d) (w 0x16fc2e9487b82f6 0x16de2db81a28b7f 0x68a2e9c16710f1 0x5fc38645cd8b9a))) (q (q (w 0x179c1ad487d8dba 0x21fe14281b48bcf 0xa2e14e828b0369 0x18423e3c7c70aed) (w 0x71c12046118c26 0x220e26284609103 0x22160fa827b05f9 0x21ca443c2cf0b2d)) (q (w 0x89413c4873895a 0x222e2b085969113 0x1f2446c39f06b1 0x12c42b7407d841a) (w 0x224602b80da911f 0x19ea449c1fd05d9 0xa4443f48958506 0x225e0e382a890ff)))) (q (q (q (w 0xa9e15381a90559 0x74a156c3c30a81 0xddc2874899895e 0x7ac03a489b8a2a) (w 0x1fc63f884f8913b 0xc0c180820310fd 0x2286040809e913f 0x15fc29c81c1047d)) (q (w 0x8c3dd48a3838a 0x2296291821f10f2 0x17a2453c4d30b15 0x127a454c0e101c6) (w 0x22ae1a88355076a 0xb92456c61b0c61 0x322457c1a50352 0x17ea458c0050006))) (q (q (w 0x22ce2b8885190a2 0xf5a45ac41907ad 0xdbc45bc3c1082a 0x22e61a883a5075a) (w 0x2fc45dc3c307b9 0x100408248bd8aa6 0x27c078836f025e 0xf7405783c10832)) (q (w 0x145a078c553117a 0x1662082c51308ea 0x11d62a982cf0836 0x1e41d583b306dd) (w 0x6d413c80ff01ca 0xbf42d981c10432 0x90404f812f0602 0xcc0c1887f10f2))))) (q (q (q (q (w 0x52c0058003005e 0xa5c0da4033843e 0x1f9c30140e5850e 0x12c4237857101ff) (w 0x5bc11f42798892 0xc12143c1a90442 0xe412c4297825e 0x102c21e47e7806e)) (q (w 0x23061cb84f0917f 0x134c24f888d0f7d 0x127e2ab84f50962 0x17ec238819108a5) (w 0x1894311861b0c0a 0x17a2446c4490c42 0x183a26ec4db09ba 0x183e30384f90c36))) (q (q (w 0x95c461c1e90315 0x11ba462c53f1056 0xbc06c460f8c1e 0x95c3f388c2918f) (w 0x230e05c83dd04b2 0x23262ab84d304f1 0x112426984b10c1d 0x36c00e82429197)) (q (w 0x1e9c27c48cd8136 0xc0a468c453119f 0xb2c07248d3840a 0x21b246ac303060a) (w 0x83c10281b501ca 0x1464236486d91aa 0xffc1d6844491af 0xf2c2f6857491b3)))) (q (q (q (w 0x236e30d85fa8bdb 0x54c2ba885108a5 0x6444684153896e 0x134c22488cb0962) (w 0x22b645686068323 0xc04182820f058d 0x1826309860891a3 0x212246ec41d0885)) (q (w 0x230e46188df8172 0x23861d484190885 0x238e20a83fd0881 0x22a2472c04d10ad) (w 0x1bc2db48e780de 0x43407080df00da 0x15c2036c11b0212 0x11dc12c406f8962))) (q (q (w 0x16a23bc0b907ba 0x35412c802f0036 0x184c2fe45b781b2 0x36400d80d48bfb) (w 0x90413788968c27 0x24c3ce48978486 0x23a609980d901aa 0xc12475c1e10605)) (q (w 0xb4c164887f041a 0x90244fc137113e 0x83c0da48ed8a72 0xc0418282c50596) (w 0x23c60c2825491df 0x14542898495099d 0x134c33685b3040a 0x1982479c66b09a2))))))) (q (q (q (q (q (q (w 0x98432b88f58aa6 0x1124194847091ef 0x9c00e86651156 0x1192455c66702d6) (w 0x134c332866d092a 0x11c423984470892 0x9400d88b90652 0x23e6335865d0486)) (q (w 0x114445483c901e9 0x23cc08c84af06e2 0x16cc1da83030a26 0x54c237866d09b6) (w 0x151c33284490322 0x170c2fd88ab11f2 0x186c32680150c0a 0x2fc32f86230bc2))) (q (q (w 0x188431486250186 0x199c1fc85730cc2 0x6140f6818303c2 0x23dc3cf825502e6) (w 0x196c32e818f0aae 0x9ec10f864f0cd2 0x754149864b0522 0x1944335887f0596)) (q (w 0xa5433782610cae 0x19820a9c2650caa 0x9540f6859d0836 0x54c338854d0b56) (w 0x19ac328887f0596 0x19541308657043e 0x23d43cf415384ca 0x9040b5809f0102)))) (q (q (q (w 0x644332854710f2 0x4bc337866d0ce2 0x199c2d885b30b56 0x87c0c2887510aa) (w 0x195c16582650caa 0x23d412a48f384c2 0x195c10f82cb11e6 0x23ce132865504c2)) (q (w 0x96447dc0c50cc1 0x98432b821f11ee 0x95247bc2650caa 0x1eea47ec54d059e) (w 0x95412988a510b2 0x85c33647bb843e 0x12bc258863703a6 0x187c2e2856f00da))) (q (q (w 0x18ac31a862d0bc2 0x193c334865b0f42 0x110a036c557036e 0x188c30684fd073e) (w 0x19b4258856f0c42 0x85e17a82f3041e 0xca4199888d0ccd 0x12bc2b783d70cbe)) (q (w 0x1b4207821703a6 0x19bc332855707f2 0x14a42a285470042 0x5943258879047a) (w 0x2fc00a801704b6 0x23d412c80a70cc2 0xb34162864d036a 0x19c447b87bb055e))))) (q (q (q (q (w 0x19ac32e865111fa 0x19541308657043e 0x52036c8f304ca 0xf6c1ef80870fce) (w 0x5423c8862814f 0x1f9c20a83cd0316 0x3c633080f1014e 0x90432e818f0ada)) (q (w 0x21e40b281c9043e 0x85e328866b036a 0xc1421780a70cc1 0x85c33785b10b06) (w 0x9040e081cb02ca 0x6d410f865d10f2 0x62a10bc6510cd6 0x197c1ee87e70666))) (q (q (w 0x85c294825b8cc2 0xb3c162824f049a 0x87c328818f059a 0x99432a82610cae) (w 0x85e0a9806d11e6 0xbd600d801d0479 0xdbc32f831f1171 0x19741eb84150832)) (q (w 0xccc32f43cd8cd6 0x11d62d5847487bf 0x5417a83df0799 0x62c294865d017e) (w 0x85c291879f006a 0x99432a82610cae 0x1b44798651031e 0x1e7a1e6c66102a6)))) (q (q (q (w 0x62c00a85510102 0x1e7c296803287bf 0x90401183df006a 0x1b410b83cd10f2) (w 0x195c10f815311e6 0x196413282610caa 0x63c328865d0cd6 0x3c05a88e88067)) (q (w 0x1cfa036c2190316 0x61c3cf87b30172 0x9040e0806d0aa2 0x1b60c7821f10f2) (w 0x6240a9c035118d 0xbf418085b300da 0x1b609a818f10aa 0x1ecc0c1877110fd))) (q (q (w 0x60e3cf85530e7e 0x1c2c10bc8c70f65 0x60e09a82610306 0xc0c2a085ab0ad5) (w 0x21fc38581e104a2 0xc5418b836b04c2 0x60c01a87b30e9e 0xa1414a81350466)) (q (w 0xdac42f418380da 0x212a119c315062e 0x6bc11983cd919a 0xf7e128821f026a) (w 0xf7c43f874f0799 0x87c1428295026a 0xf7e09a80d4879b 0x21fc43984a90b2d)))))) (q (q (q (q (q (w 0xf342d5830303c2 0xf7c148813504a2 0x2114026870c879b 0x36c1efc70b0e1e) (w 0x4d413083cd01aa 0x622036c06d0306 0x904068821f005e 0x93401a818881a3)) (q (w 0x12e42bf418383d2 0x4d44638188879b 0x11e60c7818303d2 0x6d4315c74f042d) (w 0x34443c83050382 0xbc3d947bb826a 0x1d3c10b80d490ab 0x1eee09a87bb10fe))) (q (q (w 0x3443158233042d 0x93c3dd85b105e2 0x11e410f82cf058a 0x63c03681e90306) (w 0x6443b9406d826a 0x1dac2d885b30eea 0x21e40e08167060a 0xb1416581b510fe)) (q (w 0x78c40940d18ee2 0x85e018848282cf 0x904122822102cd 0x1cfc4254233860a) (w 0x15443b642458172 0x9642a9877701a2 0x23f409a824504a6 0x4d410f88cd043e)))) (q (q (q (w 0x93e422870e81a3 0x11e62b787bd09f9 0x36406d809b049d 0x8fa127c70b026a) (w 0x1184315c5270a7a 0x149c29e82428f77 0x204e2a784868f7b 0x1452422c3770889)) (q (w 0x242cc495076a 0x17c45440018546 0xa8e08d80f501f2 0x11e242fc415015d) (w 0x106c05744798aae 0x217c20c836e90c7 0x1e94386488d815e 0x4d41ef80d4914b))) (q (q (w 0x81443f43df849e 0xf7c04988a4918f 0x93e130870b049e 0xf7e16588eb04a9) (w 0xbd4466887f0a46 0x87c06a80db1096 0x148c12880d0914b 0xb140b34251849e)) (q (w 0x21fc1808305047a 0x4d406a825107be 0x342128c24f043e 0x1102036c24f00da) (w 0xdac1ee840b085a 0x1e941b2831306be 0x83412280d90b6e 0xb3c16682c5036a))))) (q (q (q (q (w 0x26c0498301060a 0x63c128887f0132 0x148c1ef85290ada 0x4d4127821f00da) (w 0x1494291888681a3 0x221e05c877084a3 0x23a42db80930f49 0x1d3c44380d501b2)) (q (w 0x87c09a818f01a2 0x3460368523049e 0x1dac3b981910ed9 0xbc443f88f10eee) (w 0xbd41224191843e 0x35406d80b90322 0xc4c1ee873e8323 0x36412c802f0f66))) (q (q (w 0x23c610f809b048a 0x23c406a88870321 0x151c06885b30b56 0x4d403685230a52) (w 0xbc12c40d1849e 0x26c3d9884b01b2 0x15143ab8791114a 0x34410f806d0a46)) (q (w 0x1dd20c8c135049e 0x215412c47918172 0x148c3c880d501b2 0x16c43ab821f00da) (w 0x4d412780d10322 0x1ecc3ce80da80db 0x34647480b50156 0xc1418182cb10fd)))) (q (q (q (w 0x8e444380d48323 0x16dc2a987708f23 0x36447480930f4a 0x1e44466884b01aa) (w 0x4d418281910e9e 0x2324321484b843e 0x190e3b981fb0c8a 0x19163cc81fb0c91)) (q (w 0x190c3c8818510fd 0x9ec17882550c8a 0x2e412282f5008a 0x151c47880d501b6) (w 0xbc610f85230a52 0x23c401783150f65 0x35406c821f04b2 0x1e740fd863e8c87))) (q (q (w 0x190c2a9873f0ee6 0x91406a80d90126 0x64c09a82f1119a 0x212c2d585b3043e) (w 0x9160c7806d03ea 0x1e5c0fd80d10c8d 0x16c42d982450eae 0x7d409a818f1096)) (q (w 0xb92036c24f00da 0xb7c16c40d184de 0x151c00e816e848b 0x93e120823d01ae) (w 0xaa216cc3f90ae5 0x5ac12142f1835a 0x7b412a46438a8e 0x158416f85970c8b)))))))) (q (q (q (q (q (q (q (w 0x7a412c46478a9a 0x6d4324c21f0f3e 0x144a3c8c52d0aca 0x11ba3cbc3b5095e) (w 0x2e439347998892 0x99c03682610e0e 0x212e2a987268f3b 0x215614681b50c92)) (q (w 0x22963cf864901a1 0x23c62c487270aa6 0x23ce28984bb02dd 0x1ecc3f383dd0e4d) (w 0x1e7c45788f1049e 0x2152127c5230a52 0x90412181c70e62 0x14c40454855843e))) (q (q (w 0x9bc139879f11ef 0x71c09688550552 0x215610f82410486 0x35c42a87a50e49) (w 0xcdc1ab48558e46 0x1c9418e88b8866f 0x1f9c457888d02de 0x8fc39385530f3e)) (q (w 0x26c06787b311e2 0x1cc4391818f10aa 0x1e741308707043e 0x16240368267024a) (w 0x1c8c0c78589049e 0x99c1308707043e 0x33e092879d00da 0x1c9a127c8810485)))) (q (q (q (w 0x93c3d987e710c6 0x1e7c122821f0e46 0x1eba3d9c7310a9a 0x14a439388558836) (w 0x1c1c06787370f66 0x1e74036826704c2 0x1e9442585b6819f 0x33c06a80d90126)) (q (w 0x1c1c10f879d11d2 0x63c13382610e46 0xabc129406d80da 0x134c27c40cf82e6) (w 0x1e7621980d88b6f 0xbb22efc5e10bbd 0x78412947a58572 0x212e122879e8f67))) (q (q (w 0x2292440c44908e1 0x87c12086490b76 0x212e2a6884a8b77 0x8fc09780231141) (w 0x151414a81910482 0x22aa446c21f0b62 0x5432f86230c0a 0x19842b980bf0c42)) (q (w 0x95401a818507f2 0x19bc2ab821f0cba 0x23d4165866b111a 0x9ec149887f0c96) (w 0x19ac10f82430482 0x114c2d987969143 0x112446485fb0cda 0x1894333865f0c36))))) (q (q (q (q (w 0x9542b9818503da 0x21fc32582cb07f2 0x87c335827b0526 0xb2c27945fb8aae) (w 0x16cc1da82ff0a26 0x114c25784b10cda 0x1124301862d0bee 0xcb419986671156)) (q (w 0xbd4335865d1172 0x17ec11e865f004e 0x198406280bf002a 0x228429185470cca) (w 0x2234337865d0b12 0x22c447945fb8cd6 0x90c20d84310f5a 0x7b433682510b3a))) (q (q (w 0x4a4148887f03f6 0x227c0c882ff0c6e 0x16ac167854d11fa 0x7d40c785fb0ce2) (w 0x94610f866b0cba 0x197c311860511f1 0xfe433085730c42 0xd40c280150cce)) (q (w 0x8d432582cb04aa 0x197413d829310fe 0x19bc2ab8081043e 0x520c2c66b111a) (w 0x61411f802311f6 0x616040821f0cba 0xb2c2b788990369 0x18b417f861f058a)))) (q (q (q (w 0x11c433686030b66 0xccc3338449093e 0x19ac32e88b90652 0xfe432f86650aae) (w 0x9400d80210c96 0x19840628015013a 0x6142a382390476 0x19bc32e818f11ea)) (q (w 0x616040866b111a 0x3240f6841b0b39 0xbfc01a812910fe 0xb3c2a688fd0322) (w 0x2040c286710b56 0x87c33581f504a2 0x414005818a8193 0x14b421b8259013e))) (q (q (w 0x72c336857f0b06 0xb2c31b81b503f6 0x4bc09b8023058a 0x644120823f05fe) (w 0x63c2d88545052a 0x4de10f866b03ea 0x90443f88f50c91 0x96a0c2c21f0cd6)) (q (w 0x148c29482590c92 0x3c20fdc21f031e 0x6d411f81c902ca 0x192416682c510fe) (w 0x19ac32e879f04b2 0x23d40c28589043e 0x32409b818f03f6 0xb3c2a6879e81e3)))))) (q (q (q (q (q (w 0x3240788671026f 0x65413086590cae 0xce03680330326 0x1b610f864710c1) (w 0xc0a064c8730b2d 0x181a078c129058e 0x99c01941858c36 0x64e12388de8067)) (q (w 0x98435041958d66 0xcc3288033032a 0x7260f388728067 0x6d20fdc02f0029) (w 0x5211cc2990512 0x14fc11383dd0062 0x184c0fd42518aa6 0xecc03e41fb81b2))) (q (q (w 0x2274199805b00ca 0x6d445e818b06de 0x7ec01784150832 0x29c16682c50596) (w 0x184c128825704b2 0x154c05c80d501b2 0x17d437886ff0dea 0x63c13282670dda)) (q (w 0x6b415540658066 0x112c23e407d834a 0xb2c3d98302814f 0x12c43e382ec83f7) (w 0x96e2f085c484a3 0x19413282610dd5 0x99432a40658066 0x1a72032c03300ca)))) (q (q (q (w 0xce019806504ca 0x19638e827f0cf1 0x16742cc84e510e5 0x87c05882e0858f) (w 0x64446388ee8767 0xa4410783048323 0x6d416d8598893f 0x129c2bf42db90e6)) (q (w 0xc0412082330a72 0x14b42ce4233852a 0x52c0c1459b8b36 0x15ae256856a8307) (w 0x13b2279c4a909e5 0xc4c1a044ed8952 0x13be25484ee8683 0x113219fc313067d))) (q (q (w 0xc4c19e444d862e 0xc9e1888326867b 0x622192c3110649 0x52c0c641898296) (w 0x62e0a5818a831b 0x132a278c4a909e1 0x129c26644cb894e 0x133e25384ce899b)) (q (w 0x5b20b7c14902dd 0x5240b8416d8292 0x1676254883482e3 0x23020b3c14902cd) (w 0x50c0bb45c58952 0xc2e185832a82ef 0x20ca0abc14102ad 0x150c441432b8086))))) (q (q (q (q (w 0x180e14f88a28bf7 0x21da303c3111075 0x129c42e461b8aa2 0xa1e0d88286894f) (w 0x205a310c5311189 0x153c23b46478626 0x137625084dc88ef 0x68a3cbc2471185)) (q (w 0x175413641a38b96 0x9b62eb826c8b97 0x14821adc5eb06b5 0x18b42e545218c2e) (w 0x9b6311826c8b97 0x170a290c6230a41 0x18740d145c38bc2 0x172630c85c88347))) (q (q (w 0x17922eac6190bc5 0x1d3c00a45d78be6 0xd961b280148bc3 0x5218ac3150029) (w 0x1a9c00a43118622 0x17963a680148bc7 0x52183c3070029 0xc5c00a43138626)) (q (w 0xd7e1af8014862f 0x521b5c36b0029 0x1d1c00a45eb8db6 0x185e39d80148be7) (w 0x5230cc7230029 0x1d6c00a461d8eae 0x18b63a980148c47 0x52353c73f0029)))) (q (q (q (w 0x1d2400a46db8e16 0x197632e80148e17 0x52391c7430029 0x19fc00a46f18de2) (w 0x4e009836e802b 0xdba33fc6ab06dd 0x3c1b740098012 0xdbe362867e801f)) (q (w 0x11322f0c6c50bc1 0x4fc2f1444d829e 0x179636185e48bc7 0xc5a183c6a9060d) (w 0x1a642f54317829e 0x17ce35d85f28bd7 0x186230bc6af0c2d 0x1b3430e46198d4a))) (q (q (w 0x188e36886228c3b 0x1a9a316c6c90c59 0x1a8436d467f8d66 0x1aae35f870a8d4f) (w 0x1c8a32ec6510cb9 0x1a7437846bb8d6e 0x5633980148d8b 0x94a301c5450c05)) (q (w 0x154c3cb461b8c36 0x93c00e816e8ce7 0xc841ac46d18486 0x120a36dc495076a) (w 0x1c2e0bf86f18aa2 0x1c8e26581cf0b01 0x90239dc1e30435 0x14e42b4824f0552))))))) (q (q (q (q (q (q (w 0x1cfe12288048ad3 0x1d0e1da849b06ad 0x1d1e12f82630dd5 0x1d2624884df0a1d) (w 0x216c2cc81ef05c5 0x134c37d474d8ac2 0x57c121474f8e02 0x15a23a9c545043e)) (q (w 0x5f418a45698a4a 0x1c8c2be47579056 0x424473810c8e47 0x1b12084c10d00e2) (w 0x722086c0b50156 0xc042cc859b0386 0x152c21382d50606 0x1d6e16583028393))) (q (q (w 0x8843cbc023047d 0x78c0da8287850e 0x8cc18283010c06 0x114c28c856e8467) (w 0x203a3d6c5f90f52 0x1ece2c18581038a 0x8ca3e3c5610b31 0x5ba119c2950a8a)) (q (w 0x8fc12080230396 0x203e2c185810a72 0xa1e11082870481 0x80e10682030369) (w 0x95a40bc53707b9 0x154c10f80c3059a 0x20d62a587c69067 0x160241dc3810995)))) (q (q (q (w 0xe042c0485d8aca 0x220e196858690ef 0x2400780130c31 0x1124269846c911b) (w 0x227615e858e9133 0x5040a384530d71 0x1f8e06087e28283 0x1d5444fc4b108a1)) (q (w 0xc3e184830f0e8a 0x2ba3a2c55700dd 0x7642c64425884a 0x16943f041d783ae) (w 0x153c19983d683b3 0x228e10f82409143 0xb1a455c5a110b5 0x16a416782ff0522))) (q (q (w 0x22e60dd85769163 0x228e2a282951145 0x1142460c4df0a29 0xa5443c48c38892) (w 0x137c2cd48c58a8a 0x237e199847c918f 0xc42473c4df091e 0x3c2f948e9804e)) (q (w 0x22e2478c0090026 0x154c3cf41bd837a 0x23ce157858e9173 0x2ba474c14911d1) (w 0x1cc444648f5881e 0x23d619488f4911b 0x1f8247cc55f0b19 0x23ee2a2829f0982))))) (q (q (q (q (w 0xb1a47fc0130625 0x153416788b1041e 0x3c33f48b18b52 0x24063b880130012) (w 0xf72481c7a910d5 0x24162a98335018a 0xb1a483c8ad0b21 0x322484c5a90592)) (q (w 0x16a410782050592 0x123c26f889a8193 0x242e2d484df0192 0xd5a486c329015d) (w 0x2446247890f8666 0xb6a489c5650afd 0x23ec41a885b03de 0x23ee00788e885b7))) (q (q (w 0x21e2170c0c305c1 0x8140da49158396 0x52411f4917841e 0x14e41214919829a) (w 0x2476149823c9237 0x23fe196833511fd 0x1e3c009800f0c59 0x248618f8358923f)) (q (w 0x248e408832706a9 0xd3a226c4ab0899 0xd3a255c357003e 0x1e5c1204925864e) (w 0x249e0f784ee8f2f 0x2ba41ac83510b6 0xc52494c335018a 0x87c170492b8786)))) (q (q (q (w 0x24be2718870925b 0xc2a498c39109e1 0xe1c236430b8056 0x5e412a43878712) (w 0x24d621083d69267 0x15c2473c54b11cd 0xd84204493784fa 0xe942214409881a)) (q (w 0x134c2ab87be881b 0x24ee1ca83409273 0x1fc625885570fe1 0x36404980410bd5) (w 0xccc45e493d81aa 0x21c36f8673127f 0x36402085eb044e 0x1b7a4a0c61301aa))) (q (q (w 0x1b544a089438172 0x26c06d46d584ba 0x24f649e8941809a 0x24c2f580b70dbd) (w 0x25163698941127a 0x1042f580ad0dbd 0x250449e894501b6 0x19ca36ac6d50da6)) (q (w 0x14a44a186df0fb6 0x1e9249ec21f0a46 0x1f9436f47a58bbe 0x93c049809b0bd6) (w 0x87c34c86e50e7e 0x25163698943127a 0x163a4a3c5530dbd 0x187c49487b5081e)))))) (q (q (q (q (q (w 0xfe42f5886b0dbe 0x251c2dd80930136 0x251437482b90aae 0x1b5c34c86e504fe) (w 0x1a1c0968675026a 0x1b4c4a1893d024a 0x1a1e21788208ceb 0x1f9c34380af0dbd)) (q (w 0x26c17285eb04ee 0x192412b88a50126 0x87c34c86e50b76 0x1b9c3698943127a) (w 0x4d409285890cea 0x24542bf45eb928e 0x168c39f856100da 0x19d437385eb0dd2))) (q (q (w 0x1b4c10f893d1286 0x4d436b879b04c6 0x1b7434c86e50daa 0x17ae25c857c80db) (w 0x147e28c851f0bd9 0x17b62ff85f10795 0x147c2ba84510a36 0x15d605c80d48a37)) (q (w 0x17c62a484df0191 0xf7420c8031067d 0x2cc3ef45ff87b6 0x85e01782168ceb) (w 0x35a36ac4bb0a2d 0xf6a36ec259005e 0x16f431746df8172 0x134c3cc45bd8aae)))) (q (q (q (w 0x1ba62d2888a8dcb 0xf723cdc04501b5 0xc523efc0b91056 0x134c2c848218082) (w 0x1b603686e0922b 0x24f624f82c90601 0x250e04d82f501ad 0x36a4a2c8510aed)) (q (w 0x8f24a3c0d5005a 0x7c01380db05f6 0x11e625884789293 0x62a322c1ef0c89) (w 0x112444f494b806a 0x25360f0818a913f 0x1ee24a7c3b50a2d 0x1ee62ab83f90506))) (q (q (w 0x114a329c06d0ca5 0xed422149518892 0x20c04480d492a7 0x1bba041c941060e) (w 0x1ce4041895584ba 0x20e3848741026a 0x196a4abc3b50879 0x97c38440838106)) (q (w 0x20e041872112b3 0x1524274832f08f9 0x152426f859492b7 0x10641d2843e92bb) (w 0x25862a788de92bf 0x258e0098009060d 0x3524b2c32106a1 0x153c1ee49678246))))) (q (q (q (q (w 0x25ae14d858292d3 0x1f6a4b6c05701ad 0x12ac49247db8a9e 0x253c1da84bf124b) (w 0x158414c857e92df 0x161a4b8c4c50a86 0xdc1ed49738672 0x1e9c27b497587ae)) (q (w 0x249c2cc47a788a2 0x150c2f549278b2a 0x14b429b89748bd7 0x2116422858292ef) (w 0x1cf24bcc41d0fc5 0x1ce402080d9016e 0xd424bdc65b026a 0x1c824bec3ad063a))) (q (q (w 0x20c3a0895912f6 0x256613086d88107 0x244439e497b8936 0x22a488c739076a) (w 0x2b404982230786 0x674100818c92ff 0xcd44bf88e90342 0xd641ab89110e7a)) (q (w 0x1c244bd895900ae 0x244639c83b50106 0x20961ec8825001d 0x196a488c9110cb5) (w 0x25ee12f8721026a 0x244a4b1c00f12c5 0x1d2c4b149138972 0x26060f1851292c7)))) (q (q (q (w 0xd4236dc04d0db5 0x25f44124983875a 0x25f602080b7066a 0x13324c2c74b0e7a) (w 0x1ef4233498783a2 0x1cf24c3c547130e 0x26261d28351065a 0x1c244c5c49912b1)) (q (w 0x14d41fd83f2931b 0x5ac0148465130e 0xf0420a83070136 0x258c2a3808312fe) (w 0x263448889851312 0x262c1ac49878e7a 0x261e3848987075a 0xc84183897f0e79))) (q (q (w 0x20e4c28083130e 0x1c24041805712b1 0x105441640838cb6 0x32c080809e905b) (w 0x25dc21f80af0b0a 0x1e742be41018016 0x2dc1ee852d0f3b 0xcd4080865b0082)) (q (w 0xdec1d6837d0a8a 0x4060418025064e 0x40418380930cb5 0x260c4124101804a) (w 0xc1c02080b7066a 0x20963a5809b0126 0x1e72080c65b0202 0x2bc29b837d06f6))))))))) (q (q (q (q (q (q (q (q (w 0xcd405b8101064e 0x1042a2873d104a 0x196c049809b060e 0xfe42f641018106) (w 0x19f40808755061e 0xc34046865b0132 0x24443a880830612 0x1b44bd88908107)) (q (w 0x196c041870904c2 0x150c1e6406d8e72 0x105420c89628107 0x1c2403689548203) (w 0xc260e784cc80db 0x1f6a186c3c112e9 0x15c368430f8786 0x15841508082879b))) (q (q (w 0x17b61d385148543 0xd4216dc5a105b5 0x2dc0578041071e 0xfc02583068da3) (w 0x1d4619f83d68e13 0xf6a036c06d0e81 0x5fc2ff479d8782 0x1c2411383c304b2)) (q (w 0x1c2603680b90aa6 0x672488c3b506b1 0x10406c495582fe 0x1b724b1c0b512b3) (w 0xcc36c46dd816a 0x1b405c873c8db3 0x260e167825292f7 0x1b624c2c05706b1)))) (q (q (q (w 0x3624c3c74100ae 0x14fc12b497b92f6 0x25ec4c387389313 0x1d041318721026a) (w 0x4d4131872092f7 0xf7c11c8844930f 0x1d2c35481350b62 0x5fc12c43df80da)) (q (w 0x2e4412896c8d53 0x1bbc3a0873d0e72 0x1d0436c806d12f6 0x23a41a388bc8db3) (w 0x2e42a986dd01ae 0x5bc09a88ae8dbb 0x1f944bc817d12c6 0x1b7404988e912fa))) (q (q (w 0x1e7c36c874b004e 0x2e410f855304b2 0x229411f46dd80da 0x25e44b18529026a) (w 0x154c10f89050fca 0x9406b474b8172 0xd1c06b4825803e 0x209418388bd0126)) (q (w 0x1ce405c86dd0e96 0x1b7636c806d0e7a 0xd1c099870900b5 0xc1c45e80d701aa) (w 0x1b436c80b9104a 0x10cc137858280b7 0xd1c1ef80d905ca 0x19f43dc87390eaa))))) (q (q (q (q (w 0xdec1be805b0122 0x7a43ac840f0202 0x21541ed8675055e 0xf0c45e825704b2) (w 0x1b743778307044e 0x1b405c88250aa6 0x261c06c405b8db2 0x40603680b90dde)) (q (w 0x154c01780310fbd 0x1b402d8101060f 0x16e3a0873d0dba 0x10fa036c3610855) (w 0x151c1214101881e 0x24c12143df843e 0x36233ec54702c2 0xf3406b46d980ae))) (q (q (w 0x1b7620d8594879b 0x672377c16107bd 0xc9a384c493009e 0x1ce61a784ab06fa) (w 0x169c1ae83a9125d 0xf6c19d892a8e97 0x8fa3aac54f015e 0x1faa3acc1610442)) (q (w 0x154412a47eb83fe 0xe5c0188340908b 0xc9a452c34f06b2 0x152423e492b804a) (w 0x12042a7833c925f 0x112c385433d88fe 0x16ac09481c892f7 0x3c009865c8393)))) (q (q (q (w 0x20b24c3c66b0012 0x3a416c3fb0782 0x6d24c5c3a5075a 0x15f40e7898d84de) (w 0x2448f498f8b02 0x6c0cc478f8f1e 0xf0449a491f8046 0x26c12749358a96)) (q (w 0x264e05c80ae9323 0x15fa4bdc48d12f5 0x265629385350536 0x24ca321c09b0c85) (w 0x2e41ee49978596 0x229c45684709333 0x126c20783290d8e 0x50c33983db07ba))) (q (q (w 0x1af42a980b9028e 0x11c447a858e9337 0xefc29086050c5e 0x5140a186bd1336) (w 0xf320a2c0b9028e 0x14a41e185e30136 0x51423b81870916 0x1e7c12c82af0d5a)) (q (w 0x1ac410f80b90aa6 0x1fda0a2c64f0aae 0x106c4c94477818a 0x193c35a86b10a43) (w 0x17dc41484710652 0x1af436384b10282 0x1264249849b0d72 0x51c0a182670d2e)))))) (q (q (q (q (q (w 0x50635681450d9e 0x4dc0a1c0b90d61 0x1b3c0a086a30c9e 0x2d412c4141828a) (w 0x26c3a9414582fa 0x2d405585e2828f 0x90c0cb80d68d73 0x51c35c8545043e)) (q (w 0x1b2c35a80330d2e 0x1ac20cbc64f0282 0x5f412c86bd8aa6 0x1ae40cb80930bc6) (w 0xcc3278697028e 0x87c0a086cb0d6a 0x6840e1898c8283 0x4fc0af804b047a))) (q (q (w 0x15c35641978d82 0x9bc15481c30342 0x8f42a2887f0516 0x504360813f0486) (w 0x87c0a1879f0c92 0x14a404546b98d7a 0x6d416282750b76 0x178c35c81591096)) (q (w 0x504360813f032e 0x9640be879f0c92 0x4fe35e821f0286 0x65e049809b0bc5) (w 0x50c12c817d027e 0x67209fc21f0d7a 0x193a35cc15f0036 0xb2c40d413f827e)))) (q (q (q (w 0x1b2e0f1819a8d8f 0x1af432481430c9d 0x178c49f818a8287 0x2e4026804104b2) (w 0x50c09f821f0c9e 0x1f9c491413f8aa6 0x2e406b81970136 0x193c2a98141043e)) (q (w 0x25f435a4141827e 0x193c05c80d7032e 0x1ab409f81410d82 0xc1c06c413f8d62) (w 0x4fc12f869e8283 0x1af629f82428287 0x1b061ff84cb0afd 0x1b3e0b084990f75))) (q (q (w 0x11ba3ddc44b11bd 0xdf419247f7920e 0x237e09a8302864b 0x36c056804b0bc5) (w 0xcf22f1c13501aa 0x1d6219ec481071a 0x234a47ac547050a 0x24f424f887f0592)) (q (w 0x36c05b819691a7 0x1a8c35a813501b2 0x241e358864f0286 0x241c01f81970bc5) (w 0x98434b86b50d62 0x1a8c327813f0d3e 0x138c2f6413f8286 0x65e0ad81a08287))))) (q (q (q (q (w 0x36a2f1c4e50471 0x112c3eb45ed8096 0xc3e056830e8faf 0x241e25f83b10a2d) (w 0x15c05c813501b1 0x98c34b869f0d46 0x4fc34d826504ba 0x1ad4356864f0d62)) (q (w 0x193e45688a6827f 0x24aa02dc05b0cb5 0x16944b8465b86f6 0x1a6e2a189128d2f) (w 0xa8223bc55308ed 0x151c3ac42a18b42 0x1a8e24687d68d3f 0x1f7a2b4c5610ad1))) (q (q (w 0xda43a546ad8aa6 0x1ac62a386ce86d3 0x20d235ac5491215 0x151440746cf8a96) (w 0x1d6601289488e97 0x25ba3ebc5a911a5 0x1405247df8b5a 0x14bc24240058142)) (q (w 0x99c32940a18902 0x1206111867c814b 0xb6a1b1c3630d69 0x9449142db8a96) (w 0x20445d448586aa 0xf7442487568cfb 0x231235ac8bd0aa6 0x4c47d480f82b2)))) (q (q (q (w 0x21262d1885a906b 0x160a45dc44d0a81 0x1e1c47848d386fa 0x130414f85828f0f) (w 0xfc0be819c91e3 0x242e1bb84ca91f7 0xf741ed83951029 0x2c00180a2902b)) (q (w 0x152c1e083e09227 0x1e6e04d879a9257 0x24f6056809301a9 0x2ba49fc94512a1) (w 0x2ba4a2c0350072 0x22da018c02d0062 0x194a45bc54f0666 0x15f24a4c0330db2))) (q (q (w 0x22a24b7c723098a 0x4fc15148a9827e 0x137609f84dc8547 0x173a000c13f0001) (w 0x4fc08445cf827e 0x174609f85d08213 0x68a2e6c13f0b99 0x4fc2f441a3827e)) (q (w 0x17a61f2842a827f 0x11fa3ddc48b0f75 0x25c6225817f091a 0x7060e581c10a21) (w 0x144622484d30fed 0x5de2e685c902ed 0x4c004800f0d75 0xebc28645c98efe))))))) (q (q (q (q (q (q (w 0x41ad45cd897e 0xbd4111865c8003 0x39414b47f7847e 0x154c05f83da852f) (w 0xdec469498d8786 0x160c2b1840691a7 0x178c374499b8afe 0x67c00e819a8bc7)) (q (w 0x20f629c883c933b 0x11fa4cfc1350889 0x268629e85330926 0x34a43dc14b10f5) (w 0x1f3a069c0b70062 0x1f3e05b89450062 0x14fc29880b904ad 0x80c0318076928b))) (q (q (w 0x5a42314077808a 0x6940d682a482d3 0x1cfc0bc88648407 0x9142cf486584a6) (w 0x26960e880689347 0x25c2354c5510d51 0x21c2f049a78aa2 0x26ae05c82589353)) (q (w 0x26b606c808101b5 0x26be05580b50bc1 0x1fc24d8c55708d1 0x243423947f189a6) (w 0x9544a58256921b 0x26ce1d0813e9297 0x202a4dac2270bc1 0x17824d7c5e1135e)))) (q (q (q (w 0x194a4dbc0930136 0xd40c449b98066 0x26f605c80d89377 0x1f0a4dfc82b07b5) (w 0x167a3e1c0570162 0x270625484ad0836 0x12a4256854b0db9 0x12b64ba87508953)) (q (w 0xfde2ac83f70add 0x2ba2acc0b904a5 0x14cc11f46dd8166 0xe419f47518a46) (w 0x271626b813e9387 0x11a22b8c5570ae1 0x18cc03784f905d6 0x20a430487a90c16))) (q (q (w 0x155c26984b10c0a 0x2cc309875485d7 0x136c2c549c7824a 0x162e15888f889b7) (w 0x27024e4c3b7087d 0x168c25449c18a96 0x27362ab88a69397 0xac615b82b10b9d)) (q (w 0x11a22e7c2cd0605 0xc42f048d791ae 0x273e33580d90c26 0x35418389a90bfd) (w 0x2e42a980d90c26 0x100c4b549a98cd6 0xd1c231496b8b62 0xfc4db4347869a))))) (q (q (q (q (w 0xd3633580d501b2 0x3bc2f088f7135d 0x4b401f804b05ca 0x6bc1a680d7024a) (w 0x87c335836d0366 0x6ce443866a835f 0x1dc423b89b7035d 0x97c38c821f0366)) (q (w 0x26e42c4866b0e62 0x26dc2f685e0835f 0x1dc41a6893d016e 0x26e433581af026a) (w 0xc1c4da86a8835f 0x252430980d91352 0x1c6409a87710172 0x1bfc131825d0e62))) (q (q (w 0x1dfc33589b9035e 0x14a40968896835f 0x1f9c3d789cf136e 0x148410f80b9131a) (w 0x152c20d89cb0cd6 0x1bfc25485ab1382 0x1cc412f82630e32 0x1e543b884a90b56)) (q (w 0x11ba0d7c77f035e 0x134c45381b38a32 0x76c0ef846e869b 0x77e2d187c683b7) (w 0x228c4628023013d 0x123c1da834e86db 0x12e424a85168953 0xa542d883048a33)))) (q (q (q (w 0x19ae16782568bc3 0x33e1a680cf1229 0x95a1a6c1af0f21 0x1556296855511e6) (w 0xb14165814b0369 0x1bfe0d7825704b2 0x178238cc21f1061 0x157c44e4731826a)) (q (w 0x19ae2a6866a8ee3 0x1dfe201812d0fdd 0x1e462d685af0e51 0x16962d285a30e51) (w 0x1e562a682cf0b31 0x221e37b85ad0e01 0x6d2164c1af0591 0x6bc30341b5835e))) (q (q (w 0x186e0d7861a8c0f 0xa2a147c1af051d 0x6bc43f428b835e 0x3960d780e490ff) (w 0x2352438c1af10e1 0x6bc4684897835e 0x6460d78190913b 0x9120b3c1af02cd)) (q (w 0x6bc4774245835e 0x3c60d780f091a3 0x218211cc1af0471 0x6bc2dd4861835e) (w 0x212e0d7884a8b77 0x2239fc1af0e7d 0x6bc1194009835e 0x1ece0d787b28467)))))) (q (q (q (q (q (w 0x4a007c1af001d 0x6bc16d4013835e 0x3260d780c885b7 0x245a46ac1af1211) (w 0x6bc3eb48ef835e 0x17c60d785f08faf 0x23fa436c1af10d9 0x6bc4be48f3835e)) (q (w 0x23fe0d7898e91ef 0x262a3f5c1af0fd5 0x6bc41a4909835e 0xa5e0d78296906b) (w 0x1da48bc1af1345 0x6bc43d4077835e 0x178e0d785e290f7 0x17020d7c1af10c9))) (q (q (w 0x21fc11e4865843a 0x156e2ad886492fb 0x1f2433181290c99 0x4ac09a868290cb) (w 0x6462d981909317 0x15da4c7c0090d89 0x246411949a387f2 0x1aaa119c2950a8a)) (q (w 0x26a60048013001e 0xd3a4d7c05506a1 0x16a43c049b58926 0xa4416449b78b56) (w 0xc024e0c303060a 0x7fc103887f0592 0x126c48849c19382 0x3c4c749cb80ae)))) (q (q (q (w 0x12f4230498f8026 0x118a4e7c49702ba 0x274624b815d097a 0x1b024e9c2890fd5) (w 0x1fac3d988f50aca 0x17843f681ff0c06 0x1faa2f0c545052a 0x1b061828301058a)) (q (w 0xa2411c87eb0eb5 0x8843a6475b8d82 0x148c3f447ed8a66 0x275609688908fd3) (w 0x118a4ebc0570e85 0x90a4ecc4970972 0x11524edc14d0292 0x98c32a49dd8892))) (q (q (w 0x278624d894e93bf 0x195a4f1c1f50341 0x126c0cf49e584be 0x12c422b49e7842a) (w 0x91414587fc88af 0x5f441847fd85be 0x202605a880893d3 0x27ae04880970d75)) (q (w 0x27b6100820b0369 0x27be09a812d0cf5 0x27c62a3816110f1 0xb5e16e82d70369) (w 0xb76097829b0d81 0x16522e7c9d30b9d 0x274e1a08395072e 0xb420d7c245035d))))) (q (q (q (q (w 0x79c43049f389a2 0xebc2e6857f0a2e 0x520f3c545097e 0x17360048013001e) (w 0x5340a588310d41 0x25404e865c8d43 0x87c4f448318c96 0xed424d851493d3)) (q (w 0xd4424c890a93eb 0xef2485c05706aa 0xef61aa83510936 0x6d24fbc2270d51) (w 0x87c35449f9858a 0x1aa429e870a93f7 0x16c42f049fd8926 0x173e2e786c08bc3))) (q (q (w 0x151414a88ed0ffd 0xb762d882dc91db 0x173e2d881290b9d 0x23d424c87eb0341) (w 0xb2c4fc48f582c2 0x151448c85e093f3 0x21840f1819893ff 0x25ec2e289709403)) (q (w 0x173c32c49718aa2 0x16cc43645cf8cde 0x136626c84f890db 0x192a2e7c6510b9d) (w 0xb76337865105ba 0x5cc0bf87990ccd 0x26740b8819a9407 0x191e32389fc940b)))) (q (q (q (w 0x2752503c3a709e5 0x7fc07249d58132 0x912360c6c1112e 0x153412a81990386) (w 0x94c0f785c4912f 0x5fc4fe86a91342 0xeb418f83508b8b 0x265e4cb887e9343)) (q (w 0x11ca4fec2351401 0x87c4cb4a01915a 0x28260ae85fa932f 0x68202ac05513cd) (w 0x17aa4f3c49b0402 0x17ec0da4a0b8b5a 0x9460fe82508bf7 0x15c4eb849b100d))) (q (q (w 0x178609a85e0900f 0xc9c1ca83610859 0x272c4eb83b5087a 0xffc19343958b5a) (w 0xa8a1cac9cb072a 0x18ac2fd4a0d8792 0x6840f088610d3e 0x15c24c85fb833a)) (q (w 0xa2c11e469f82c2 0x208c2fd4a0f8132 0x75c26c45fb82c2 0x1184012832483af) (w 0x14cc121832588ca 0xc7418444d98a5e 0xff420080129423 0x13f41c484f89427)))))))) (q (q (q (q (q (q (q (w 0x1b0609786c08713 0x12ee25d831d08c5 0x263a50ac3e5080d 0x118a50bc3fb07fe) (w 0x286624c81630642 0x286e291852f08c9 0x63250ec7e70625 0x6840ce81e183c2)) (q (w 0x28862468954943f 0xed44eb86071395 0x28961d884449447 0x192a513c3af0a2d) (w 0x52c0cd4a2987f2 0x124c4aa4a2b8292 0x100c14787cc945b 0x100e15c8914851f))) (q (q (w 0x84c26089f905fd 0x1ece0f187b28f9b 0x1f1a34bc6970591 0x1f1e2b085970736) (w 0x20fa1a9c32706a5 0xe9c28b483f80ae 0x158c477831d106a 0x194a41ac46108be)) (q (w 0x8944224a2f84ca 0x208c3f5819e9463 0x1a6c29a88349467 0x20d625c85430106) (w 0x208e35780571045 0x1942275c4eb08fd 0x2ac30d48239046 0x2c40fd461b93f2)))) (q (q (q (w 0x18415140b18246 0x159444441fb81f2 0x20d624a88348547 0x1462444c80f13f1) (w 0x3c30b4519876a 0x281251ac0130012 0x1a6c4774a0582f2 0x6d443d84ea8d37)) (q (w 0x1a7c32c44eb8a92 0x222a36bc6d70d4a 0x233c4a8487b89de 0x1c8e1bb87229117) (w 0xa9243dc7c710f5 0x1c8c2be48cf84de 0x271626a89c48e47 0x24aa4d2c3831349))) (q (q (w 0x153c3dd492b8842 0x190e10f86428f77 0x241a25dc4950975 0x16b43bf49078b5a) (w 0x272609989c88eff 0xb6a28cc5ad0a31 0x153448b42db884e 0x26fe2a989be922f)) (q (w 0x186a436c12f10d9 0x91c35a461b8022 0x1de00380768d6b 0x1fb24e3c41d138d) (w 0x275c48547ed843e 0x136629184d89217 0x27123e6c5af0f99 0x276c2dd49c58942))))) (q (q (q (q (w 0x1f7e28c87de8b77 0x4222aac5390aa9 0xa544ff41098236 0x1de098807693ff) (w 0x139e1d384e70a29 0x28de1d683a50011 0xd4243bc8770fc1 0x166a51cc0db0cb6)) (q (w 0x143c20381e307ca 0x17ac25c849503ce 0x20c43084e50542 0x19e20f3c5a10ac2) (w 0x9bc17142a1811e 0x8ca101c20310f6 0x13240044233826a 0x2184272850c8bd7))) (q (q (w 0x16840f38083076a 0x95a0f3c4b90ac2 0x6d251dc52f0a7a 0x21762a2886110ba) (w 0x28f629a85270b01 0x211429e822509d5 0x25c2275c17f048a 0x1b2c12a497183de)) (q (w 0x15e42bd885d02f2 0x11942318a1b029e 0xa7c10f81610a86 0x52c12c457993e2) (w 0x1ecc182457b829a 0x78c0da46cb8602 0x28fe1d683588f67 0x1f3610987cd0a2d)))) (q (q (q (w 0x1c2e18b83130e15 0x261a4b8c971134d 0xd8421449a791b2 0x2ac4fb442986ba) (w 0x1cee457873a93ef 0xdce1b98391001d 0x178a426c0571099 0xb8a2f1c2990592)) (q (w 0x2572457c1a50352 0xe9c1ab4a41882e 0x53414a823e9487 0x14e411f414d8292) (w 0x291614a87ff02c2 0x144a523c3a50879 0xdbc18a4a4989e6 0x2176478885c9497))) (q (q (w 0x1a72478c1351445 0x213435749199232 0x12642fd4a4d8296 0x22242d787f88bf7) (w 0xb145184889852a 0xbbc4994a319466 0x24ce29f85310472 0x293e1d383af0011)) (q (w 0x2172528c25d0e21 0x1f6a42ec1b1035a 0x106c1eb4a538172 0x154c23a853714ab) (w 0x57c44b823c94af 0x1bf252cc21f02fe 0x1f9c2f2899104c6 0x26342a986c30e7e)))))) (q (q (q (q (q (w 0x14fc294841b0a42 0x215429b84750e5e 0x1df433487170172 0x65a3c9c7930ede) (w 0x17924c8c04f0936 0x26241ed4307860e 0x128c250846e9313 0xabc20785908947)) (q (w 0x36252dc253137e 0xc1e05c8613060e 0x9d44bf89430bc9 0x24f418345e584de) (w 0x271c09a82e49287 0x61c2f289430efa 0x18c40c284a30f16 0x96415781730b1a))) (q (q (w 0x1b0c10f86490f3e 0x16242a984a1094a 0x98c39744a18172 0x27dc18384a3826a) (w 0x17961e185fe894b 0x154c06c86d9060e 0x1df425284a30172 0x128437e82650dc6)) (q (w 0x138405343078e2e 0x128629483d6814f 0x1dbc3c983070cd1 0xebc27981c0860f) (w 0x6220e0c1a506ba 0x62623f847d0072 0x2274078828511dd 0x7a447540f1893e)))) (q (q (q (w 0x11fe2d186ce83d3 0x22413980fd01d5 0x3ec014449f821e 0xc4c0d481d10396) (w 0x25d426583430696 0x160c291854307ae 0x224087849f0b02 0x5240b5836a8947)) (q (w 0xd0c1a4879d1436 0x1c8c3308979015e 0x39c21e8125076a 0x48407482a5021e) (w 0x15f40e784410252 0x39e2b183fb0b02 0xcfc0f9800d0369 0x1e74057854f1386))) (q (q (w 0x142c280866106ce 0x44c08880e70776 0xd841b380e9021e 0x10f42208127024a) (w 0xfec2be8581039e 0x20b433040e78ac6 0xfec220812501ce 0x43c1ed866081cf)) (q (w 0x39c291852907e6 0xfec2208563024a 0x158c40689de81cf 0xba421e83b70272) (w 0x3a607383fb0882 0x22425181b101d5 0x9cc07d80d6821f 0x2bc291834b0b02))))) (q (q (q (q (w 0xf04416810f07b6 0xed4073856306c2 0xfec220812d087a 0xa9424089b88223) (w 0x1c8c4b7827301d6 0x44e17485230b02 0x150415284590f79 0x16042be872312de)) (q (w 0x1bd2090c56306c2 0xd0e2a2812784c6 0x3ec07582230241 0x16044b78273054a) (w 0xd0c1f8856306c2 0xfec2b183610226 0x3ee1da812d05d2 0x26e2089c28d024d))) (q (q (w 0x25bc08982a50d3e 0xfcc29485810e46 0x4b408886b301f6 0x158c1b082e901d2) (w 0x10f41da80e70882 0x44440e40e987f6 0x195a07dc3fb0882 0x44e32a811184ba)) (q (w 0x43c3ff83db0aa6 0xedc1da84410272 0x148c1ed410f887a 0x3f435285810946) (w 0xf04416810f025e 0xd8407480fb0cc2 0xed407384410ac6 0xcfa074c3fb087a)))) (q (q (q (w 0x127c07580af0016 0x148c25640fb84e6 0x1bca07dc0fb0b02 0xcf40c7887d04ba) (w 0x217428385010312 0x3ac51e8583035a 0x25d4044849f0172 0x20b407d854f0f3a)) (q (w 0xeec09680e70782 0xd9c21e84410266 0x3a41b083fb0ac6 0x3a432f80e90eba) (w 0x39e29488fe8113 0x16c4074c4150111 0x14a4499858081d7 0x4d4075866081f7))) (q (q (w 0x43e20b879481fb 0x16c4090c75b1371 0x3ae07e80eb0d66 0x291a07ec32d07ad) (w 0x2fc37f41278832 0x154c10f880f06da 0x22c16280ee8313 0x89c1e180bf04ae)) (q (w 0x17ac2c1408b8aa6 0xf6c1ee842f0626 0x206c11c427387b2 0xe5c0f942a585de) (w 0xf5c18980090732 0x220f9c3ff085e 0xf5c21e838d06ee 0x1fac17c82a2867b))))))) (q (q (q (q (q (q (w 0x1a1c4df42a385e6 0x5f415285390a56 0x16c43ad80c508ee 0x10c41e8835085e7) (w 0x66441e833d004e 0xa940bc81f304aa 0x3ac17782391266 0xbcc2d8875b0aa6)) (q (w 0xffc07d41f3809e 0xf6413980090a6e 0x27e40ad8199049a 0x197c02781f305fe) (w 0x3b415182f30cba 0x1d6c0c480050116 0xb7432885cf01e6 0x16c4174856d0aa6))) (q (q (w 0x3f2002c66101d6 0x12ac18a408b8832 0xcb40458929131a 0x3ae20c8553074a) (w 0x12a2076c4190819 0x1e3c4d4831111e6 0x3ee00780130012 0x2662002c0051371)) (q (w 0x65409040fd8aa6 0x1600281350b62 0x153c1eb853b090d 0x6262a588488243) (w 0x1c320f9c5230f81 0x148c250427384ba 0x1413986f28547 0xb7609a89b913fe)))) (q (q (q (w 0x26e402b81ff0331 0x16c409a82dd03d2 0x28c485896a83d3 0x26e444889ff040e) (w 0xc444798239060a 0x24007801306de 0xb7407680e911b2 0x28a179c5b1026a)) (q (w 0x22444ff81ff109e 0xc0219ec1350b62 0x5b4398829502ce 0x6940d681e9067a) (w 0x3a4004801305e6 0x16c416e88d901da 0x152c52a41ad826a 0xb760d6865c83d3))) (q (q (w 0xd5c19384991371 0x3c20c803106a2 0x3a447982dd1212 0x4a406342f38b62) (w 0x341b780ed07b2 0x3a40d6800505e6 0x6644dc42f38b62 0xa6414a82f902e2)) (q (w 0xd41a888d3063a 0x16c446c83ad005a 0x14b440b4299866a 0x7cc401857c867b) (w 0x10c4dc4343867a 0xa641a1837d06a2 0x16c41d683ff066a 0xa660d682f30cba))))) (q (q (q (q (w 0xbce14c8003018d 0x2bc1ee83eb0855 0x13a419c892e86db 0x31405f83108733) (w 0x8943f582e487d7 0xfc6129825903c6 0x154c16b80c304ad 0x152c20d81de85af)) (q (w 0x18e402986f283bf 0xfce16687d880a7 0x1036299853f07ad 0x10c6189831507ad) (w 0x67447d804b0e15 0x120a22cc9f702fe 0x153c199814b029e 0x10844c744818d66))) (q (q (w 0xff41b7449f8846 0x128e1098a2a8943 0x12960a7814b1025 0x1282256c1930d4d) (w 0x97c25644a18802 0x12b600680070022 0x12920c4c41b0311 0x12b430c44a58666)) (q (w 0x3400880070cfe 0x168404144ad8ca2 0xe2c09f40838ac2 0xdbc1f485948717) (w 0xb044d844cb89de 0x19440ca86a689c3 0x9740068011000e 0x16cc4a98616832b)))) (q (q (q (w 0x1adc207862d026a 0x2a416087a31362 0x12b433f81930d4e 0x4400680070ca2) (w 0x142e44785f28a0f 0x5424c86c907f2 0x1a644ea8823149a 0x1ea413086af0d6e)) (q (w 0x3400380110c5e 0x150e2ab8651095a 0x194425681351291 0x1a9c2a185070d6e) (w 0x34003867f0326 0x185c34e86510022 0x141e008800d000e 0x3b422083750995))) (q (q (w 0x16ac20d844312a6 0x152c35786b7026a 0x6ac36685070c46 0x1944256867f08d6) (w 0x340088007032a 0xa542a289188997 0x65426585078d3a 0x106c2214195895a)) (q (w 0xaec47c44cb8b56 0x11bc185846c8a87 0x158e28386a48617 0x24c22e7c12911b9) (w 0x17ae22084450836 0x8a42b182e90959 0x17ac2d584f08ac7 0x4d40d584a512be)))))) (q (q (q (q (q (w 0x17ae0ca86bf0ca2 0xd741d684cb09e1 0x129445b85eb0816 0x65409a86bf0d5e) (w 0x1adc0d584f50ca2 0x158c0d381b10552 0xccc52a84f0834f 0x148c04581ab094a)) (q (w 0x1afc48c86170a52 0x340038011032a 0x69c27a86b70452 0x4400680070cfe) (w 0x12b404c891c834f 0x69e0d381490ca2 0x19440c9825d0d4d 0x1c33f81a70d8a))) (q (q (w 0x209a0c9c00d0022 0x97c35341a78166 0x6c61ee80b90357 0x6c2154c3b7135d) (w 0xd7c4c383150626 0x6c60c9836b06ca 0x6ae0d885530355 0x2e405482c10d4d)) (q (w 0x1a140d385c88363 0xf742a986a70582 0xdac1b283150626 0x19740d8819306be) (w 0x11f40f684f0834f 0x153c21841b18906 0x1e844d8840f0d56 0x64c2b9861f0f6a)))) (q (q (q (w 0x541fc8557034e 0x9ec14a82930c3a 0xdac1b281ab111a 0x28d200ac19306be) (w 0x17344dc898713aa 0xd941b5835f07f2 0x142a23ec61d0326 0x26e43d4875102c2)) (q (w 0x153c35589b10c5e 0x64c18a831307ae 0x18742ab8015034e 0x5844dc401588fa) (w 0x12bc3c3854708ce 0x18bc3d4856f111e 0x11f400a840f0f42 0xd94188836b062e))) (q (q (w 0x155c0d3819306be 0xd941af85c90c3a 0x223200ac19306d6 0xdac1b281ab05ba) (w 0x172400a819306be 0x64c1b5836506be 0x3f607e86a6802b 0x54362825d130e)) (q (w 0xd7c1b2831306d6 0x172200ac193062a 0xd9400a86230836 0xf5c0c9836b06be) (w 0x152c0c983150626 0x27c200ac0150c46 0x5448041a7932e 0x64c1b2835f06d6))))) (q (q (q (q (w 0x14ac2918144802b 0x6ae20c8974828b 0x185216ec41512e9 0x5f40cc4317826a) (w 0x2262d1808886cb 0x87c09b803511f9 0x26c0258a5888fb 0x27ec4fb80b50cfe)) (q (w 0xc6c50644a58d66 0x114431f84d509ae 0x20a446d813308de 0x187c31280db0b86) (w 0x12c42bb87690c52 0xfe4224873d0ede 0x275c2d389d288a3 0x1d7422887730ed2))) (q (q (w 0x5cc0bc8a0f0d02 0x1dd413d88970a4a 0x12c0a3823d0486 0x87c359800302be) (w 0x1dac1d986910a9a 0x1bd4252876d0dde 0x198412f870f04c6 0x26c33f4451814a)) (q (w 0x2d44f444a58126 0x198404d84508a17 0x19fa228c2630dea 0x1d722b1c0ab016a) (w 0x58411b8235079a 0x9fc428886a846b 0xc643ba845507f2 0x1dac3bb89cb072a)))) (q (q (q (w 0x161421c857e846f 0x222c3f884af0eea 0x8dc3b984d303fa 0x14b43e18809055e) (w 0x18fc33f817d04b2 0x1a0409980930476 0x1d744ea894912da 0x27ec3b68449046a)) (q (w 0x5840af876b0ac6 0x87c33080a502a2 0x97c38782630dea 0x129211ac7770ed2) (w 0x87c11f823d028a 0x201c39d8364828b 0x4cc049867f1012 0x1f0c2b1894912da))) (w 0x23780ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476332790507159556),(2,139103321989303),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(24,122060220211335),(25,1843241),(41,810732054760554512),(42,1085478022457639057),(45,67),(50,9297978754048064987190),(54,9371954918370355814558),(55,14020088513050473963580),(59,58337533764408135539343493),(62,1135011022027219100),(65,1148557009375502524),(68,1148557008301703387),(69,9076811512392852299977),(80,1071984270166769830),(82,1376321),(83,74357830281905344760897734),(84,84122774044702),(87,122060220711062),(88,9445602261084432228505),(100,77078097884015240020369570),(103,945894395627069980082441085022),(104,9371810785588952809630),(105,8191322730618124664967),(114,869298643609600157),(115,633901773896568270827745034402),(116,1153060607929049303),(117,70125999540869394259697826),(118,9445746393866841956512),(120,633898146196650609570183643295),(125,4564081967666118052877509807964262),(126,532377692803843070443608113206),(127,3121511),(128,1013430876397371487),(130,77380144848956314797605031),(132,389300641935232441916208542080267184160785),(134,6752319063033396625460),(135,77380661420837475651690679),(136,12215058485),(137,12215287960),(144,8781690632659889864870),(147,9445746396616157946057),(155,1148524020133961878),(159,262470492037476332793191841836),(160,7932924198398115102855),(161,77380661380308926490812592),(162,64684468149412624592044185),(163,9334876759545986883717),(166,1139544859096817827),(169,91819959591047),(171,10773132750418941878276),(179,105015844151461),(180,8707908163811694452869),(182,810742502202318980),(183,1026915284316102788),(184,1026919682631049348),(187,262460819745340580137078677510),(193,105014636109975),(194,3449191),(196,1148557009174143191),(197,1035923583082487942),(198,1035927981531652230),(200,72846082535909922618753184),(201,1335409),(202,1335399),(203,8560081978854747472005),(209,1751958533056086060),(211,74357387384380798763606178),(213,9076811512392852299911),(214,1139534415212847257),(215,9408663730893022838934),(216,628947897750361596845895565510),(217,1612356293946564646),(218,102266259734690),(222,1711436584051941421),(224,628946386297930151885490462885),(228,9408852905718483009695),(235,115465993148859566883962927),(236,9408979022453853921468),(237,1612345298024652847),(239,1148557008301646014),(240,1035927981732978822),(243,631425893486010170042979098786),(244,1148541614467727558),(249,1153060609405583580),(253,3166850113202627106908418604445470220431294481),(257,2854842515468004553090506548517137812328530076),(267,9076843046387410083975),(281,633901773084934039686385827993),(282,139652339376193),(283,345764273669988294750155879397098486177924),(284,1139516821281816738),(286,103366241058964),(290,1148522920622260386),(295,1098977826827509908),(296,2535581005434108737882547497992209),(297,104465886920854),(301,3547423),(310,126035017979635242799349786),(313,13423263797),(316,309521886228302928163606331430),(323,9003038032051945513128),(325,851279847053607069),(327,77078356151935922735431837),(331,77379554359460933263442077),(332,76472860093842898354847876),(336,819740897712709653),(337,134705074331846),(338,626455997522892336470261244054),(339,1135012671898681500),(340,8301940165559205568657),(342,75566940623001156840734867),(344,14905541226988472623148),(355,633902378211998707192077582498),(356,1148524020670759074),(360,1612349146651205702),(363,7932924208294994919583),(364,1711436586065297437),(365,77078356138419626764943519),(366,9076811514592211124359),(368,1148536114761842847),(373,108505778346419773397311553),(376,9298023808193663434908),(377,42041399441233758642840394191246385298),(378,103366240837765),(387,876598),(388,1135039063399170237),(389,13209336990734614282318),(390,1108007568822427783),(391,1040449724912705683),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,9408852909568585900185),(402,73753035317191153793925269),(403,125358017388676),(405,1040442026653720711),(411,8560329696077853819015),(414,138003139313814),(415,1035941177416278150),(416,1035945575865442438),(417,77380587570808036982833302),(419,8707894637619850805385),(422,76473819180408546650243222),(425,574473094674898860917516206212),(429,15053020595190753755202),(431,923326993851793540),(433,77077913371520365246292130),(436,77078319244940828349309135),(437,986377388634980484),(438,628947897159989211547749826710),(439,119860593524899),(441,1076480171736342663),(451,1612345298024800335),(452,1657386792527716400),(453,2150170653798176453410861072367660),(460,9408884439714182652111),(473,1148518522441425049),(478,4543769844176793034921651578470536),(492,1013428127551529110),(495,1031424932129833108),(501,7932987261437885997188),(504,5152341161141739850748837483495574),(505,7932969247040450322582),(507,208915598770267),(513,115457101755155197461012511),(516,138553499295900),(518,122060220711091),(530,968387732626989206),(532,1008928926440464542),(536,74357129229031411410845828),(550,15436906723),(552,140202094927937),(555,13134644792563807584292),(556,70126220757662197494333593),(561,1062977070777794724),(564,14093884496544566927422),(570,9408965501208202059959),(571,968374537145360519),(572,38388006967745193089564720),(574,1148524020133961863),(575,631425893449107672498691563726),(576,127558852616355),(578,8560316181430479790216),(591,9408843898519966613556),(592,1013431426018992285),(593,1085495066498506915),(595,76171182140357687318487176),(596,8892371098750475092164),(597,1044949476249747589),(598,1573027),(605,1085493418036633764),(613,9408852905719489896608),(614,1135039063399170220),(615,1135037413527748780),(620,9113736533433573089444),(621,14093884496543895765071),(622,314470321470415540720478142508),(624,115457101809203891151495199),(627,77380144830928721678827695),(629,77077581330114941900103842),(630,1144046262788341966),(631,1080995317645164718),(632,1144046262788145326),(633,1144045712428351662),(643,139101174259764),(645,9408663735840825090183),(648,38387564200851427920691238),(652,9335137994716411928752),(653,940872212773703600150770319380),(655,37782916805584028181168148),(656,9408852905718818726041),(673,1720444884026351671),(682,14094442976435948740702),(684,968378385771577497),(685,15237573608719084118071),(689,963870935840120964),(692,9408969986663605567636),(693,1144052860663316666),(696,1711437685778645052),(698,968374535937269908),(700,76473118411307575621886121),(701,135252212474006),(705,1153060608667254972),(707,1148536116574019782),(709,1720444884026400827),(717,1153061708313116862),(718,1144045712428294318),(722,141304359002176),(731,13577375657532561612848),(732,7748447747163028619411),(733,628947897897755379059177734292),(734,1724948484660625468),(735,3547445),(736,1860053722890649650),(737,3547421),(738,76775645023126360302100630),(740,123159933731020),(741,124826092160020613624643610),(743,9445746393866908999839),(744,1842030525603495980),(745,9003042535651304448173),(746,3252551),(747,3318087),(751,3547457),(752,76472859994752709825937561),(753,77078356160951919358484642),(754,609136020865038153478327918729),(755,14610298737421724516418),(756,9371954918371362455710),(758,761196308224704645),(760,9408924972108614082722),(762,810736453880905780),(764,3416421),(765,9335083936124767641736),(766,3481957),(767,609136020865038158979241525385),(769,1153060604975915181),(771,9445746390018014355616),(772,3481959),(775,34156213174254881468710950),(776,3481969),(777,87971199107205),(779,109960961769604),(780,864771401797632064),(781,8523265057398753271955),(782,1134987379439861884),(784,69521019978091384634785926),(789,124807187701924),(790,1080944183911415920),(801,1031424932129742981),(802,1108016912255041711),(803,69822882498114117493244036),(804,1107986125795221654),(807,13245334269153927553118),(809,1376296),(813,125359158239381),(814,83572682702980),(821,1148524020133937302),(825,69521167673649411661299865),(826,9076811512392851906713),(830,1108003719121903763),(831,117657543164036),(835,76473782561664169179316385),(839,968374537145335958),(843,9408979014204631015586),(845,633901773564567400001813487778),(848,140198672515126),(849,8523427204579471057065),(851,819735405523927094),(852,1040432131183288470),(854,968382783818088601),(856,8707894637619112747177),(858,7932991765037983121540),(860,8560104494653659848837),(861,123155101302916),(862,1098994319703179412),(864,77379554359464781218594973),(866,810728206269186100),(867,869295345141883030),(869,633901773675207332047424340128),(872,64987400661665223802036359),(874,77380144830940816776732848),(875,76473007604740144639770664),(876,905316444572688534),(877,8892362091551219982469),(878,999917328065093785),(879,9076798001593969991833),(882,13208440776058035019814),(884,9408979023553499766974),(887,1031424932129874068),(888,8560329705973257527462),(895,9076667379610442629270),(900,8523301078498788278405),(908,1148518522441482390),(920,9335065917328211706009),(924,8744801651410163278022),(925,76775644847480476873769104),(927,9408663734191759048854),(929,8892344063958369771656),(930,14020097521898996146236),(931,12215287873),(932,77380661380311127124476073),(933,77380587534779238151790760),(934,5192928284428498061084938158391454),(935,8855473082259450224692),(937,9334876759545986842757),(938,8523395679379461947524),(939,63777589254200074196631684),(940,9482513769128321556613),(941,77380587377132908953485472),(952,1720444882952609823),(959,9335137992515777699993),(968,141304224686144),(971,1098981675319574661),(972,1612349146651205670),(973,815239503753126021),(974,1108007568822427798),(975,1107989974220185750),(976,1720444885033271358),(977,14093884498192558907423),(978,130870905739045294737457183),(979,34156213174253781957345348),(980,3416445),(981,1153061708313116883),(982,15385147566807594008612),(983,1148539965200285846),(984,1148536116573626521),(985,860289795288826018),(986,3383679),(987,3137917),(988,4686035996356855111709),(989,1071983720276877513),(990,124806717800596),(991,37783433377478385121067088),(993,8301940157311056339097),(994,1148557007965921461),(995,9445881522749001294014),(996,106113677860894),(997,689133215487098910),(998,42540427911504256113344858334688518306),(999,8191322753158112985223),(1000,1049444273005002792),(1001,73753182891143743537709225),(1002,6567757046154303356982),(1003,9408924951217087725728),(1005,1040449725517078678),(1006,1720444885033402462),(1007,76473450466227645402628272),(1008,9445881522748867313852),(1009,999917328266420359),(1010,9408852905719019782279),(1011,1107994922022486151),(1012,135802303979668),(1013,869296994543542434),(1014,633902378470167539337812926622),(1015,9445818456959310438560),(1017,3023207),(1018,9445872508951536042172),(1019,73751411787505797157691526),(1020,9445818439365111021737),(1021,7933005284632488460420),(1022,631407152995754114171500994708),(1023,9445872513898734166197),(1024,9445881489758954447001),(1026,1148522370866495638),(1029,1107989974219931795),(1032,1044947826982305928),(1034,628947897159989213744088703126),(1036,8781695141206178586793),(1037,855784546259771542),(1038,117658549952576),(1039,88521223381056),(1040,63778253305456582278062212),(1042,108312164221061),(1044,3383655),(1045,116010759012502),(1047,9445872500154973159629),(1048,815235105438089244),(1049,968380035039142047),(1050,633901773564567404400195633314),(1051,72846562326919316090921136),(1052,77380144857964063808397509),(1053,1080994217999442092),(1054,1153060608667254963),(1055,70125113998060368868745369),(1056,9445818439365110866080),(1057,77380587593332631719485609),(1058,1040435979809603750),(1059,869294244422164616),(1061,9408663735841026490518),(1062,8892235973167320187033),(1064,3121509),(1065,905311496300576913),(1066,1148541614467727510),(1067,720662262310830213),(1068,77380144857962415681773744),(1069,9445881522749001547998),(1070,9445872508950931792053),(1071,1013430327111630998),(1072,1139514621721690274),(1073,1148541614467629206),(1074,12953329694),(1075,1711437685778645084),(1076,76473634987712128990462130),(1077,1711437685778513980),(1078,8892344059559316570269),(1079,8855464076159572877366),(1080,633901471333153050184327495884),(1081,1148555905367113890),(1082,1153027620096827559),(1083,77380661434362020106969276),(1084,1098981675453816996),(1085,633902378470275652120437309614),(1087,869298644079460514),(1088,1612345298226036774),(1089,1148536116574019785),(1090,869299192425062449),(1091,1157564204535644212),(1092,76473450290564168848580770),(1094,981897982156210240),(1095,14020088513050473963612),(1096,905316444572688532),(1097,96718234826099057001496593),(1098,7084252354570109820981),(1099,5172482445580949881309593787973768),(1100,13208440776058035019846),(1101,9445818464106941358256),(1103,13134644792563942072388),(1104,1040453574143393993),(1105,1139516820879220884),(1106,72241878047169870420320452),(1107,14093884496544566927454),(1108,2150128559605231334346751075393563),(1109,9408979023553701462238),(1110,3137895),(1111,864796144030818462),(1112,77077913330981370322133154),(1113,1607853794636169276),(1114,9076811512392852299974),(1115,1040455223679312073),(1116,968378385771700374),(1117,75566940623003356736667826),(1118,118210789040275),(1119,633901470742785174533660311708),(1120,77380661380308928101482672),(1121,1603340847884836932),(1122,1139516820879220900),(1123,9445881516150925017278),(1124,38388006967746293205008422),(1125,38388006967746293204910118),(1126,9002826357370088792197),(1127,7084410015749225414812),(1128,77380144655277889642840224),(1130,77078097884006443927306402),(1131,945894393560868001294238400574),(1132,9445872500153832251552),(1133,3449189),(1135,9445746381771072995481),(1136,9445818456958974943392),(1137,9445746396066401747101),(1138,905311496569036933),(1139,9408924972110828986569),(1140,108312969494662),(1142,9445872497404247711892),(1143,1085473625552068770),(1144,77380144799400225215422617),(1145,65894390187793823386845316),(1146,69218419633349396719222920),(1147,8449622213886123122823),(1148,1720444884026376251),(1150,1148524020133937318),(1152,119861130412236),(1153,1878070871991222332),(1154,968389382095954055),(1155,9335137996365679403184),(1156,1013429776953188487),(1158,108207052178234428816678950),(1159,8560329699926614810760),(1160,8892375602350102446216),(1161,98966516703367),(1162,14093884491596093440062),(1163,77078245444448234050519202),(1165,1130537659036631188),(1167,792726454291046533),(1168,8560226111637156855941),(1169,8560316181430479683716),(1170,8560316185279173566662),(1171,633902378359595187678180262094),(1172,999917328266616967),(1173,1148538315932745878),(1174,1148536114761867423),(1178,140202431144134),(1179,14020088513050138124341),(1180,38388006967749042118557776),(1181,1035950524204638342),(1182,968373436425642131),(1183,37782916823603376103587876),(1184,905323041642455173),(1186,968389931113570457),(1187,87971199090823),(1188,1013420427815624854),(1189,74357424264358147099312296),(1190,1035925232349929606),(1191,77380144848956865694474416),(1192,1603340847884836900),(1193,9445818456959444656288),(1194,8560329682331811217544),(1195,9445818456959444811977),(1196,905311496300576903),(1197,9408884439714182586569),(1198,9445881521099398504670),(1200,8781695141208057897161),(1201,905324141154082951),(1202,8449545644995674964101),(1203,869282149525799060),(1204,1040449725517054102),(1206,905316444102901908),(1207,633901773896676373163666931885),(1208,76775645023141754001875113),(1209,1148544913002610895),(1211,138003609215111),(1213,1040457421293019305),(1214,7121258459652959781012),(1215,968373436022988947),(1216,77380144857966262831538351),(1217,1148524020133838998),(1218,8560226109437798326425),(1219,119860593524888),(1220,9076798001592627814550),(1221,106113677860892),(1222,122060220588179),(1223,981897982156111924),(1224,8892235963821739810949),(1225,999917328065290393),(1226,9445872506202622533789),(1229,633901773675279406684966453404),(1230,1044931881915957381),(1231,9445746396615688069273),(1232,8301958181607116439685),(1233,1711436585125773341),(1234,130302598054029),(1235,633901772974222057194904617112),(1237,9076766458802244731033),(1238,87971199082632),(1240,14093884498193834369086),(1241,18777495598733614405249227525909217297),(1242,8523332621290513662121),(1243,141304358510704),(1244,1843368),(1245,819750800968704151),(1246,968374535937269896),(1247,999917327058518166),(1248,77380661164108104280064160),(1249,1035941177416278183),(1250,279808000370424893023302664236),(1251,8523409190178344132761),(1252,8302034753246343667857),(1253,8892344063958235553945),(1254,14093884498193834369118),(1255,9003096601389706879145),(1256,1085493417432424617),(1258,8301940156211544694937),(1259,8892344063958369771673),(1260,9335137994714465509540),(1261,134152566628500),(1262,1603338098971279396),(1263,12080840769),(1264,77380144848953015792959657),(1265,1044928033289470001),(1266,12215058497),(1267,8892235963271715520648),(1269,1008892638462648454),(1270,1085469776657326242),(1271,1013398437112578076),(1272,1031427681043259561),(1273,1612420065151197254),(1274,77380144857960215047700649),(1275,1040432130579177619),(1276,869299743725289634),(1277,1040432131384615062),(1278,5131922579947303091869184766943368),(1279,9335065917328211648672),(1280,1724939137335214118),(1281,108205613125040445280075877),(1282,574473093752453557095543177385),(1283,76775681952659249403863214),(1284,9335097462319832473769),(1285,9335178533710396661980),(1287,6678505071188846551193),(1288,76171182140356037849948349),(1289,1013431426018943123),(1290,1008928926910218396),(1291,9335065932723052249140),(1292,1062975419631083653),(1293,1112516666678870180),(1294,74356280534697629862477956),(1295,70126183859670450447646854),(1296,8523427186985137373320),(1297,77380144799400223604736153),(1298,9445818456959310471328),(1299,77380144848956864352297136),(1300,85772108537949),(1302,8523301086195570999432),(1303,1376309),(1304,70126220802705890685010056),(1305,8560158547195238596744),(1306,119860593524936),(1307,1013429776953188485),(1308,564567458740417980666567925896),(1309,124807321936022),(1311,8560302672830822645896),(1312,77380661420846272550281435),(1313,8892375592454497812616),(1314,633901773675247879287813349545),(1316,5192925804921273132636621099106478),(1317,65894242622850078675615876),(1319,1085487370991116421),(1320,15033876533),(1321,8523364151435908800665),(1323,9408852905718818807991),(1325,115460348697398782632910958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc176849b13c5 0x18fc31482510bbe 0x1dd409983f910d6 0x190c0a389410ed6) (w 0x4740a2827b046e 0x275434886810572 0x8d43ae87c300ae 0x1bd433080a505d2)) (q (w 0x1da412f870f04c6 0x25b43ae41458eee 0x114433f85630126 0x1c3c37a81450a16) (w 0x29412f82630cc2 0x11401e867e828b 0x29e19c80a6807b 0x6d20a3c51d00dd))) (q (q (w 0x2ba11ac6ff044a 0x167211bc3970736 0xce445a423b83de 0x16cc3fc43658a9e) (w 0xe6e01185ec872b 0x8c21e6c4150f39 0x17f42df8627028e 0x51e25889510c02)) (q (w 0x12a221cc2130335 0xeb425344518666 0x11561908a1906b2 0x8e01180850625) (w 0x289a252c5a71181 0xcb400444a78986 0xdd44c744a991e6 0x26c2285c3e5071e)))) (q (q (q (w 0x14fc33a451d8f6e 0xabc15c82570d12 0x9bc173452d8172 0x1e8c3db888e85cf) (w 0x2b4362459d8aae 0x45422145cd816e 0x95c15785108bd7 0x1ab4207853f02e6)) (q (w 0x144605c80af07ba 0x1d5406080bd0861 0x30615986ea817b 0x238450b8a25131d) (w 0xec44c742b381d2 0x6b432a45f38752 0x16dc0dc89508c03 0x226437d4615896a))) (q (q (w 0x2622311c3290666 0xebc36a46758186 0x81411c869a8d0b 0xf6c1f685408d33) (w 0x29a042c081010a 0x127c3d740a78a9e 0x24d4186833e87db 0x1bcc1d286f6861b)) (q (w 0x127c50b86f6893f 0x1a6e2a986de893f 0x1a7e1d288b7131d 0xf5a355ca190df1) (w 0x1a7c199840507ce 0xdd428586f50a9e 0x2572202c6f3093e 0xc843e946c38b52))))) (q (q (q (q (w 0x12bc25886f91372 0x1734382852f1272 0x217c49a82a307ae 0x26e2297c7010df6) (w 0x24e425784b10d56 0xf542e689270e0a 0x14bc4a487010df6 0xe944c783e907ce)) (q (w 0x1bd4379865512a6 0xe7c37b8435086e 0x1c0c1ba850b07ea 0x161a1eac405093e) (w 0x94431c43e78f56 0xe341f343e98df2 0x1ed446b438d8722 0xfa21f3c4d31052))) (q (q (w 0x188409982af0932 0xc7c1ac80d904ae 0xf0402684a9075a 0x1a6c05c80150a7e) (w 0x47412f86eb131a 0xcd41fc827f0d3a 0xfa637a841b0a96 0x2cc1e186130629)) (q (w 0xfa434481250f62 0xfa637a83350d3a 0x1d1c1f385530a59 0xfa4382886b0c3e) (w 0x1bd41fc827f0652 0x16f44e643e98df6 0x264c290840f0e0a 0x9fc1f4825f0dd6)))) (q (q (q (w 0x1bdc37d86f507f2 0x17144dc43e98caa 0x97c37580b90a42 0x13d41f483330dee) (w 0xfa637986550dea 0x263a202c49b1309 0x221c0744435863a 0x285a21bc6f50dee)) (q (w 0x1bdc37a8a0b07b2 0x28644f685cd0aca 0x127e25c86f50d3a 0x29225cc5af0d31) (w 0x1a7425c86ed093e 0x146437b449f8caa 0x1eec3a7449f893e 0x1a5c3e3450b89a2))) (q (q (w 0x180437b452d8a96 0xfb22b2c6ed0dea 0x57429d8463063a 0x12640d784c51412) (w 0x277c3a380a50172 0xfb62b286f50d3a 0x142c38281890ded 0x131624f86f509a2)) (q (w 0xcb420c89930e8d 0x142e2b286f50caa 0x112c24581ed0905 0x13b4278854f0666) (w 0xd441e889488907 0x4cc20a898f063a 0x18e402983b71392 0x10d2029c6f5142e)))))) (q (q (q (q (q (w 0x154c05c8359079a 0x26e43a3849900ae 0x3021dbc5650dea 0xf0420a83e70d36) (w 0x30634e83290952 0x263c3a384151325 0xeb427d860b0182 0x14c0fe83b7073e)) (q (w 0x142c24187bb0df6 0x1c042b286f50caa 0xfb438284c5093e 0x2e43a340538dee) (w 0x1bd405789df0183 0x7f427c43b7881e 0x27241c28639095e 0x12a437b83ad07fe))) (q (q (w 0x1d5c1e08021004a 0x1a6c4c680b912da 0x182c4ef8747014a 0x103c1db86231052) (w 0x14c37c86f50d3a 0x1b6409286f6876f 0x1d1c05286890172 0x1824319840313be)) (q (w 0x1bd419986230df6 0xede1db80530df2 0x2e42e285110df5 0x14c37c89df014a) (w 0x1bd42a9858909ea 0xede3a383b700a7 0x1d3c19980530e8d 0x14e27a86f5076e)))) (q (q (q (w 0x3064ef80c10de9 0x20821dbc41b08fd 0x95c3a343ed809a 0x285c0f780e68807) (w 0x77c2d183d910aa 0x1bd434e86f70312 0x30402987050ac2 0x30610e85ca80a7)) (q (w 0x1bd2029c0530ac9 0xd7403640e78c02 0x10d62a588aa80db 0x221c1da8a170879) (w 0x11fe02987010dee 0x126c421877f119d 0x1bb44dc89df0806 0x12fc0738583107a))) (q (q (w 0x10dc1da8a170952 0x1c0434e86f7110e 0xf3c1e8832d00a6 0x1bd4196847f0dea) (w 0x26e44eb89de879f 0x1c041e780e70dda 0x10d2029c6f700a6 0x29a073c4e30846)) (q (w 0x1aa44e140a78912 0x1d1c05c82590686 0x12fc0f9883d1372 0x285c07486ed131e) (w 0x14c37b8887035a 0x35a0f9c4f50dea 0x173437a43438146 0xc33b812b01b2))))) (q (q (q (q (w 0xf5422043cf807e 0x2dc1a143d58886 0x3cc01f80030016 0x2352079c6f5079e) (w 0xcec4b443438a96 0x89c05f8258879f 0x16ac1ea44038aa6 0x10644c744358836)) (q (w 0x159c4934437882a 0x11fe2d488c68883 0x15c19984931245 0x68428184628913) (w 0x1bbc24b801b004a 0x70c3d9449f82be 0x138e0cc84c584de 0x218c276c3c3018d))) (q (q (w 0x13c62a5841b07ae 0x1b2227dc0150c59 0xf0443445038326 0x5ac19184668a17) (w 0x21fc2e943238a8e 0x1962233c54713f2 0x1cfc2dd4511814a 0x13ea127c21f049e)) (q (w 0x59a04ac095013a 0x1aa4129819f044a 0x5fc249845900ae 0xa5441a8232813b) (w 0x520b3c5ad11e2 0x151c0b582410446 0x239c35f4233847a 0x1c00881950c2e)))) (q (q (q (w 0x64c364814f001a 0xf720a7c2c90d66 0x15140a64193867e 0x128e2518502829b) (w 0x2222b1c0b90ac5 0x5240114089882e 0x1de0d480768047 0x23c22b2c14d0bc1)) (q (w 0x53444445bb8b66 0x132e09a84ca829b 0xfca087c567021d 0xf0416e43f38186) (w 0x16f624a868485bb 0x119a1c6c4230719 0x16bc41a44678596 0x174e2a28a448b97))) (q (q (w 0x50205ec54f0179 0xeb434f4141816a 0x18060d28a048bc3 0x3c20f3c49503cd) (w 0xdbc07d40f18b66 0x93e4ed824e81f7 0xfc2310c5af0f99 0x13c22a43f18af6)) (q (w 0x80e10182a688ab 0x1d208dc11b03f5 0x79603f807903ca 0x7ee2d9813512a5) (w 0xa9e2d385671481 0x4d40fd83e50fdd 0xb1e12282c68c5b 0xb1a31cc35d0815))))))) (q (q (q (q (q (q (w 0x82c4a742c78a9a 0x12b41224685897a 0x20e44384697829e 0x12962f884a48d33) (w 0x3ea34fc00909f5 0x114405388b7063a 0xbc2053c4f508d6 0xc5407e40fb834a)) (q (w 0x27e412a40fd8626 0x11462ab888e85e3 0x1aae05680b70d75 0x1c52364c09b0479) (w 0x273c0da46cd8aa6 0x95c1128a3b1036 0x18e631c842c8d9f 0x1b561a7837b1249))) (q (q (w 0x1c72303c6071221 0x1cd43ba80b904be 0x1b7e04d80db026a 0x1b3a0cbc04f032d) (w 0x24c30e46cf8a56 0x58c0d046e38136 0x1c2e03e88748dfb 0x187238bc5a91181)) (q (w 0x2872391c0b7015a 0x1d3e10f809b0126 0x25b439186df0f05 0x1cd236fc0570eea) (w 0x1b643c1813504be 0x187419a86b50e3a 0x1dd404d87230126 0x246a35ac7650dbe)))) (q (q (q (w 0x14a435e46df8a4a 0x1c8e05b89588d7b 0x1d92347c21f0d1d 0x1b9a3a8c7750e46) (w 0x1c72373c6b504c2 0x1d4437186e70aea 0xf0c42a46e38eea 0x1ad405246e7815a)) (q (w 0x4d43c146b58e6a 0xd5a35ac6e30d6a 0x54449f43318662 0x12c4120824304f6) (w 0x180c0f182188dc7 0xa542d887310602 0x16720b3c56502ce 0x23d43b5865b0202))) (q (q (w 0x1ddc1cf86b31372 0x159624a8a388203 0x4043b985b30fde 0xd440b3877507f2) (w 0x2a401b870f06ae 0x1da440e80d912c6 0x1a04393839f0d66 0x19fc3ae80410132)) (q (w 0x28c2080c0930136 0xe0c267416782fe 0x4c442941d183a2 0x196e4dc86f68707) (w 0x19144a54751831e 0x1e1e02789208eff 0x1c223c5c009149e 0xae4344478f82b6))))) (q (q (q (q (w 0x1a26207841d0f42 0x35a3c9c1cf08c1 0xcec362804b123e 0x2e44e386ad07e2) (w 0x5fc4fb85510d3a 0x195437b87510da6 0x57422c43f18dea 0x2743794459891a)) (q (w 0x5a204ec6550d3a 0x7141a38059003e 0x11640cd8a210412 0x123401b84eb02ba) (w 0x195200fc17f12f6 0x124c275878f021a 0xfc434e809d0de6 0x1bca01bc65b02fe))) (q (q (w 0x2943ab88251396 0x2e41ed898d0d3a 0x1c0a02cc6550aa6 0x1c1420c868903e6) (w 0x272c0b6409d8836 0x12ec18e86db0382 0x27cc34c410d892a 0x126c20284330652)) (q (w 0x1be44dc894913ae 0x6143798053021a 0x195405c809d0c62 0x106c20a84370be6) (w 0x1bdc01b86fb00b2 0xfa433b40378dea 0x1bdc029812d0e06 0x2e405286f30db2)))) (q (q (q (w 0xdc38086f50caa 0x14e4a2869a806f 0x154c06186cf07e5 0x13c37e4059859a) (w 0x17d405c86d8813b 0x26e437a86f3006e 0x1c5a01bc6550dee 0xf52052c2130922)) (q (w 0x1bdc2d386f50836 0x1bb401b874682db 0x1bd42d682b28383 0xbc0c641f38dee) (w 0x1bdc20a86f48413 0x15cc1fa84450be6 0x9ec2c7862f0f52 0x84c4208305055e))) (q (q (w 0x1c0c20785571372 0x5b40f983d50e0a 0xba42d986550bea 0x17320b6c6f70382) (w 0x17d44dc80d50bda 0x1bac12f81130dee 0x252437941c1806e 0x1bdc08985f50b9a)) (q (w 0x1bd401b86eb04be 0x114407f862283e7 0xd641a884990df2 0x26e4025816d0e02) (w 0x25c33b83f9004a 0x6b438181c103e6 0x97c37686f70226 0x1bd437980370dd6)))))) (q (q (q (q (q (w 0xd241e0852e8567 0xe9450f8437131e 0xacc1cf85e1075a 0xe6c33b83f90de6) (w 0x7040f9804b012e 0x5b437a81ad0e06 0x1bdc4dc80f30bea 0x44c375825f0dda)) (q (w 0x10d437a40f3806e 0x17d437680f30e0a 0xdc375811304be 0xd9c22040378dee) (w 0x44e1b784a881e7 0x1dcc08084790ed5 0x1042dd821111ea 0xba4359875d1372))) (q (q (w 0xfe4049809b0cfe 0x7d42c480990d02 0x103c0fd875c8203 0x644348870f0f46) (w 0x5b609a86b301e2 0x2a438784e10ed9 0x26e44a489630656 0x26c33f81010eba)) (q (w 0x26e2054c1350126 0x9ec3b5875d0d62 0x219c2b98451095e 0x155c054862f0f52) (w 0x2a604c868107f2 0xeac039803d00f1 0x78c480806b0432 0xc0430183ff07f6)))) (q (q (q (w 0x16c439886cb13fe 0x2a435a8545052a 0x19fc04c86b309ea 0xf609a80930136) (w 0x1ae25c828711dd 0x151414a873113fe 0x4041824073826a 0x18bc3d4857304f6)) (q (w 0x1ad41fc855702da 0xf43b985b300e6 0x4d404c86810d66 0xa542a2806a807b) (w 0x1fd43a5406b8426 0x32428288a480f3 0x2a6167854d0606 0xda064c4b90a31))) (q (q (w 0x21fc01b41018fae 0xed424784a482db 0xfec1ff89008323 0x78e14a80368383) (w 0x7ce20b841f1201 0x6ae16e81ab001d 0x8462a485670b31 0x157c10e82bb04d9)) (q (w 0x8762d6882e8433 0x9b62948531049d 0x2114354801f12e1 0xf3c27d401f82fe) (w 0xace2b48036850f 0xaee14a806b0609 0x143a16ec42101e5 0x1e7218ec517140e))))) (q (q (q (q (w 0x13ea195c54b0842 0xdbe4a0893d0e46 0x19b401b81350ee6 0xe6e3c0876304ba) (w 0x19ca1d5c05711e9 0x13ec113830f0786 0x2e439186d90c26 0xd421f4c77307ab)) (q (w 0x13ea017c039005e 0x11521f8c0c5017e 0x124c0b344058932 0x19b409a83e8882b) (w 0x1d8c1cd871b0f02 0x1e1c0cb84ce8737 0x84c24d894f013a 0x2761da85b31372))) (q (q (w 0x8d2163c41b058d 0x154c45c82530e16 0x102c09343e993f2 0x272093c35d06ce) (w 0x14e43bf409d800a 0xb3c20d84750b36 0x83c25344338aa6 0x110c1f28444886b)) (q (w 0x27604e839a87cb 0x72c279817f0871 0x27d44f084cf034a 0x16cc00282130936) (w 0x26e42dd8660886f 0x1f427944398736 0x1a144fc82c705fe 0x154c00281a70d46)))) (q (q (q (w 0x16cc10989f50d82 0x26e424d84a301d6 0x10dc08784a8834f 0x128c07581a7124a) (w 0xed42d989b90936 0xfac189834e834f 0x12a21a7c0c5017e 0x154c05f88bd079a)) (q (w 0xe6c0d3843887d7 0x10de2478480834f 0x26e421cc49b0945 0x23bc2618a488883) (w 0xd7416289f90596 0x10d41a783e888ab 0x16cc002849b0d82 0x10cc279434f876a))) (q (q (w 0x129c261848f0a26 0x21b41f481a5041e 0xd741da85b3000a 0xd7a1a7c441069e) (w 0x11041a780c5017e 0x10ce05a8660869f 0x10cc1af80ab0cc1 0x6bc27944338d66)) (q (w 0x191c36389f5086a 0xd742d982130936 0xdec1b180a8835f 0x4d40fd87ef085a) (w 0xd741da85b30cc2 0x62a054c6b306c2 0x94c1af820f0c36 0x16cc4b180b10606)))))))) (q (q (q (q (q (q (q (w 0x198409482cd035e 0xd3c21986b30152 0x2761cd809d034e 0x4142ff40a98cbe) (w 0x73c1e184030762 0xfa407e8a35041e 0x234430980d9079a 0x21b405c814111c2)) (q (w 0x1d742a980a9026a 0x142d9809d0d5e 0x1d7c04ec2470736 0x53414a80788153) (w 0x1ad433740798b5e 0x416187818a8163 0x20fa0b2c1650d91 0x41407e41a78936))) (q (q (w 0xe9c193802e820b 0xcd4494836d00da 0x21fc0b281a7020a 0x1a3c324823508ce) (w 0x1da42a988331172 0x1da2017c6b7048e 0x198c01781058172 0x2a404e839b0b12)) (q (w 0x17c44a6402f806e 0x1aea0b2c2ff0ff2 0x1ec2148049017e 0x144c24a81d1099e) (w 0x4ea024c3b90a2a 0x13940f58049020a 0xa4c148887f05f2 0x11f447e811702ca)))) (q (q (q (w 0x26dc3eb88b1026e 0x87c35b8785059e 0xbc1cd809d0152 0x123c22a402f806e) (w 0x266c16783af094e 0xbfc081816f0982 0x1ac03c87970b96 0xa5446288a30576)) (q (w 0x141c2d78545029a 0xe6c01b821f005e 0x28bc017c0a9013a 0x1bc44ca813a8093) (w 0x59c0bf80570696 0x1d6c310831d0772 0x23bc26080490936 0x16bc054809d13f2))) (q (q (w 0xb2c16682c50736 0x1ee21c8a2e80f3 0xb2c03d823900f1 0x1e601780a90736) (w 0x16bc03c87f90091 0xdac48040798736 0x16f409d80590176 0x213402a899d0086)) (q (w 0x5e451984e70c02 0x12424d875b054a 0xa6c11c8289040a 0x8a4054809d00f2) (w 0x1ec1cd85af005e 0xbe01780a90736 0xa1a024c4170421 0x61c415405587e2))))) (q (q (q (q (w 0x2200ac055002a 0x181a02ac40107fa 0x1d6401b4059876a 0x2841b9835680f3) (w 0x113c28f407b86aa 0x187c2df85c10462 0x23c14185730c52 0x214422840a187f2)) (q (w 0x1d5405b84fa8153 0x2ec05687548177 0x40e05984248177 0xc4a08bc217066d) (w 0x12aa02ac0551426 0x24525414d946e 0xb401a807a82cb 0x59e007869e80f7))) (q (q (w 0x61e2008a1307fa 0x5920b3c01302cd 0xeb40b34165801e 0xe342f58236834f) (w 0x6be20d83b70312 0x16541ae8391117d 0x1d120e8c0f3124e 0x6e415841eb8f6e)) (q (w 0x26c44a884f90bae 0x1ed446d86110616 0x187c3128627070e 0xbac22484510f7e) (w 0x6e62ab84b109a6 0x10f4221812d0815 0xcc210bc36706ba 0x1ba118c1671212)))) (q (q (q (w 0x7140b44287845e 0xa262a580f282d3 0x249a149c293006d 0x14a429288830836) (w 0xa6e3db8450852b 0x108c2c3839710b5 0x2cc4b342a58a96 0xaee3cb80368563)) (q (w 0x1b42081c32d0205 0x22dc0a642cd865a 0xcc645682d0863b 0xcde27289810b2d) (w 0xda1a5c6e3006d 0x108418640998132 0x88c01b430d86ce 0x132c2d5838c8447))) (q (q (w 0x21c0408854869f 0xa7614e8036810f 0xda0acc159006d 0x90c01b423f847e) (w 0xd7e3cf80368487 0xda120c241006d 0xa4401b4285850a 0x8f611e80368523)) (q (w 0xda051c2290145 0x26c01b40938126 0xdae2a280368137 0xda1b9c547006d) (w 0x87c01b415f82be 0xaae11482aa843f 0xda110c221006d 0x58401b428d851a)))))) (q (q (q (q (q (w 0x5ae0b5803682c3 0xda0b8c22902e1 0x211c01b429f853e 0xee643c8036870f) (w 0xda145c28b006d 0xbd401b4137826e 0xece1d9803685eb 0xda1f4c861006d)) (q (w 0x192401b43fd9096 0x10964668036882f 0xda214c62b006d 0x8a403e442d8f7a) (w 0x10ce3a9803680fb 0xda21cc8b9006d 0x1f1401b42db85b6 0x113e4a080368883))) (q (q (w 0xda22ac92d006d 0x25fc01b44598ffe 0x11f635c803688f3 0xda240c5b9006d) (w 0xf7c01b448f8dde 0x128e49e803687bf 0x244a252c79b006d 0x1fdc01b44a78452)) (q (w 0x12ee32180368973 0xda1a6c34d006d 0x1fb401b44c18e32 0x138647a8036899f) (w 0xda273c831006d 0x27f401b44eb93f6 0x14164be803689f3 0xda283c9f1006d)))) (q (q (q (w 0x1ff401b450f9382 0x147e47680368a33 0xda292c7e9006d 0x136401b452f941e) (w 0x14c636b803689b3 0xda101c2290405 0x15e401b45458ba6 0x79e0f380368a8f)) (q (w 0xda2a8c5fb006d 0x3c401b456990ba 0x127e24f803681e3 0xda233c467006d) (w 0xc8c01b424f849e 0x25604a80368647 0x432119c233006d 0x1a3c01b410d8452))) (q (q (w 0x15e635a80368453 0xda2c3c6df006d 0x1d3c01b458f8d7a 0xdbe1b780368b5f) (w 0xda01ec03d006d 0x1cc01b40b18162 0x9b6136803680e7 0xda035c06b006d)) (q (w 0x22444dc40378756 0x198409a803d0757 0x143c4dc403d8eba 0x1acc01e87770b56) (w 0x268201ec661026a 0x23f4277804d08f6 0x8d413885970ac6 0x70c03e82ab10e6))))) (q (q (q (q (w 0xb3c2a683030602 0xeb4222818711b2 0x1c3a222c5ab026a 0x7cc222847b84ba) (w 0x19843ae86b3083e 0x43c23d41f3807a 0xeb40c381c10816 0x7cc18b8443074a)) (q (w 0x198409a875d0b56 0x46c31f410f807a 0x26c415484130586 0x1db41a08025114e) (w 0x1f0c20a85630d22 0x26e402b88910db2 0x187c4b185c30f6a 0x9742b9870f0c52))) (q (q (w 0x1dbc1fc8283011e 0x61e2ab81350e7a 0x158c33f809101a9 0x70609a88e512c6) (w 0x239433f80910755 0x7ce33081350eba 0x16cc3f7856506ad 0x262154c135076a)) (q (w 0x1c3c0f9894704ba 0x198409a875d0382 0x7ce25389468383 0xd4421f832f1275) (w 0xd741b383a50816 0x1c3c0028775030e 0x20433f802504ba 0x7040f98681019a)))) (q (q (q (w 0xf408787770756 0x1d7433081350ee6 0x198409a875d1292 0x13d404e847a807b) (w 0x1cc31c40cd807a 0x18b4066810101e2 0xf40fd85b30fde 0x4d43ae86b30382)) (q (w 0x134c185403d8cc2 0xf43b440738892 0x1f8410183e8819b 0xd44193845b0a5a) (w 0x13c400180310462 0xd740d780e90836 0xa3c1db8397074a 0x140c2d1854b052a))) (q (q (w 0x4060ef818903de 0x13ba087c3a5034d 0x22dc14441878c8a 0x106c2218953021e) (w 0x6be21386dc834f 0x124c09081830b3d 0x14dc057895b09d2 0xccc2a783d70a76)) (q (w 0x230c428851a8243 0x12b407e865c8307 0xf3408983dc8383 0x44e04581ab018e) (w 0x6ae2d9821313c1 0x1c6c38e80a9113d 0x1cca054c71f0e26 0xffc25441f38736))))))) (q (q (q (q (q (q (w 0xf0c17941fb87f6 0x80e0d6836507b2 0x8c61b581e30481 0xa444d2832300d1) (w 0xa4216812b0262 0x113c0268321047a 0x10842ca416b82d6 0x44a144c54b0ace)) (q (w 0x44e299853f0446 0x154c1f9853f07b5 0x1c74147c41d0186 0x1dd43c187350d2a) (w 0x30c132843885e7 0x1da434987110dc2 0x219417e430b9372 0x154c0618235040e))) (q (q (w 0x1da434987110472 0x6b432b42fd8d6e 0xc2c17e803d000a 0x154c33a42f385e6) (w 0x1c1c3938729083a 0xb0c15f82f30d1a 0xade15781d5056e 0x206215fc4830f75)) (q (w 0x90a179c3330926 0x9b217ec2a3081a 0x1292136c69b0172 0x14cc121430b8266) (w 0xa0c16c43238a46 0x12a4521888c85b3 0xdd418b432f8d4a 0x4da18bc41b0996)))) (q (q (q (w 0x147449b41378ac6 0x964129821f055e 0x155c175879902e6 0x26c212cc4b109a6) (w 0x88c12041eb83d6 0xd0604c80da85d7 0x514066c0cd0e4d 0x3c609480f086cb)) (q (w 0xe5e32982610cad 0x10e2122c2450b2d 0x43c21e43a587e2 0xae01581768757) (w 0x5de208841306b5 0xd261a483850951 0x106c2d180890755 0xffc27481668113))) (q (q (w 0xd6e04481890202 0xed4073821d130d 0x6b420d80e906b6 0x1dda10ec03d0b62) (w 0x91c10e8671035a 0x3a407689a6843b 0x6b4123811081db 0xca4198435b807a)) (q (w 0x103c332833d0b22 0xffc21e854508b2 0x3a40d683d9130e 0xaec14c43318b62) (w 0xf4428f85390cfa 0x16c4217868707a6 0xa621d5c36b03c6 0x44c15d82410102))))) (q (q (q (q (w 0xcc41d5843d07fe 0xd6c0f1836b072e 0x134c2e7864d0582 0xba412381f3021e) (w 0x6b407680e9043a 0x1ce2089c5b1007a 0x126c0d589f50476 0xe5c03581e3072a)) (q (w 0x3241da85b10222 0x1624123846b0226 0x87401e81ad0ca2 0x160c08881e280d7) (w 0x26d44dc40c9848e 0xeb41ff80c906fa 0x199c1998203130e 0x3a4076812900d6))) (q (q (w 0x16c4123803d035a 0x197c0d6803c80d7 0x2262035c06b0193 0x20ec2c040ed8c9e) (w 0x22f40a241138afe 0x197433388810652 0x66c0b9817d02fe 0x27940ac820b032e)) (q (w 0x4a624d866504c6 0x8a433384d31405 0x65e338866d0b8a 0x56432e834d0559) (w 0x141c1dc82bb089a 0x1aa4328836b07d2 0x154c20b821f08ee 0x2142c9856a8357)))) (q (q (q (w 0x11342a08277131a 0x22f2042c3c30aa6 0x6d425e865f068e 0x125c13784c50342) (w 0x93c042850702c2 0x87c12b86a90ca2 0x98c0d58553082e 0x21632c89e50a22)) (q (w 0x7ce33889030c09 0x198c194841b08e2 0x9fc1fc83dd131a 0x8a40b9855309ce) (w 0x80e1e189e504c6 0x1f5410ec32b01dd 0x18143d4886b0ce2 0x192c1fc865f0252))) (q (q (w 0x56411e827b0516 0x80c2408275036a 0x2141b986650892 0x199c12f86510786) (w 0x87c12b84770d52 0x6ac3378553082e 0x19644f2851104c6 0x6d44c8865e810b)) (q (w 0x4a6328826f098a 0x197c24d89110cc5 0x8ee11e82f5004a 0x21432e815f0252) (w 0x154c23b8257082e 0x2794131821f0a22 0x8ea042c6610cb2 0x11dc05f865d02be)))))) (q (q (q (q (q (w 0x98c10f8511028a 0x4a6042865913ca 0x11c41fc85a703e5 0x4e4224864b07ca) (w 0x199c145878b0652 0x1d0c1da8173042a 0x6844aa89e701d6 0x126c0278663033a)) (q (w 0x4a413d86510cbe 0x11dc32e815f0186 0x2144f280bf043e 0x51432c82630a22) (w 0x80448f41f38cb2 0x19bc1f4843302f2 0x11dc05f865d03e6 0x87c2888651028a))) (q (q (w 0x21432c89e504c6 0x19720f9c6650252 0x67211dc477017e 0x193213bc17d005a) (w 0x15c406186290f4a 0x19c408f81450cde 0x854122863713b2 0x14d4257850903ea)) (q (w 0x119450d84630342 0x127c012801b13a2 0x20413b865d09ce 0xdcc2478161092e) (w 0x214094827b03e6 0x98c28889e50ca2 0x106c48b40818cb2 0x134c0f28671027a)))) (q (q (q (w 0x183c1ae837709a2 0x73c0fa821b05ae 0x14d422384af0612 0x151c0d0817302f2) (w 0x6c23e846508c6 0x25433680250042 0x199c0b0850706e6 0x216328821f003e)) (q (w 0x80c0da84470f25 0x95c20b866f04de 0x21404f823b0356 0x5842838373012a) (w 0x7c0a285530cce 0x1944131821f0a22 0x7e32c89e50102 0x144400f84990cbd))) (q (q (w 0x5e427c8254803f 0xfc415d801b07d2 0x87c328836b0356 0x6fc45440858aa6) (w 0x135c061c0f901ea 0x1934501811d09aa 0xc6c33882e1112e 0x199c0c181b912a2)) (q (w 0x19a4328805b145a 0x187c41486290b86 0xfe42bb862511b6 0x65a094c4b104fe) (w 0x87c04f823b010e 0x77426a80c2813f 0x193423882d1023a 0x19c40f482e10652))))) (q (q (q (q (w 0x6e44a885290636 0x199c15d84490306 0x57c00d8a2d0252 0x170c41488db013e) (w 0x18a430f86250cc6 0x9fc1fc85770cbe 0x514042866f0962 0x139c04a801f0cca)) (q (w 0x87c288866900b6 0x19b432c89e504c6 0x197a00fc08d0102 0x5fc1f8815f0e12) (w 0x138c12a408589d6 0x189446d889e813f 0xfe409485770792 0x27c0bc828b0c96))) (q (q (w 0x9ec258865f009e 0x57c219823d0cde 0x19942a9821f0ca2 0xfac2da409f891e) (w 0x1464077836105ba 0x96432f86710faa 0xf0c240866f04ea 0x8ec32e81ab04ae)) (q (w 0x19940428667013e 0x154c23b801f091e 0x97c2888651028a 0x98c040866d043e) (w 0x11a200fc65913ca 0x134c41487b50366 0x27e0028662810b 0xdfc061c3cd130d)))) (q (q (q (w 0x74c075846307e2 0x1fac0ae8499080a 0x30a094c5530ca2 0x4a407583f1098e) (w 0x3944dc8499080a 0x154c32887b90c96 0x10144dc40c38cde 0x103c4c689290cba)) (q (w 0x13d404e40c38186 0x197c33080c301cb 0xb3c338809f08ce 0xb2c162865113f2) (w 0xbca061c663055e 0x26c42c6866709a2 0x8bc22b40eb8aae 0x1ea4228806f078e))) (q (q (w 0x197c075862f0bf2 0x19842ab80330ca6 0x187c3da80ea80df 0x139c1fc888f0cbe) (w 0x19440ac84770a0a 0x1bc4dc821f0aae 0x199433080e50cda 0x27c33780c30cc6)) (q (w 0xb3c16589f90ce2 0x194a037c2af0ca2 0xccc0f4409f8a0e 0x39609a85ec8187) (w 0x3ae1ae8367080d 0x1c620980710215 0xf4085c1450e4d 0x4f613086528253))))))))) (q (q (q (q (q (q (q (q (w 0x23243c089e70ebd 0x7b43bd85970f0a 0x4f40cc817302f6 0x5b417c82ef0af2) (w 0x161c191827b03c6 0x1c0138079047a 0x35c05c871101b6 0x2013c7790136)) (q (w 0x37c071841302ea 0x1dec07b87a31102 0xccc2e188290f6a 0x15cc3af86290c3e) (w 0xdc403682fd0652 0x15e403483f90aae 0x9ec0f1829100ba 0x5c02d823d0052))) (q (q (w 0xe1c15886930efa 0x36c4c581310232 0x35c05c87110b12 0x57c09e40018136) (w 0x2e43888001002f 0x9c3bc809b01ae 0xf441a8875e8003 0xde417d854b0b32)) (q (w 0xa414882ef00d2 0x1e1400b823d0b0e 0x4c41c380270002 0x35c05c871101b6) (w 0x68432940018136 0x40b5875e802f 0x1343af40018136 0x26e2000c3650002)))) (q (q (q (w 0x604d800101ca 0x16cc30b8a231371 0x9e09a84a309f6 0x401384a30d75) (w 0x844079405d86ca 0x4fa034c54b0686 0x3dc030805f0182 0x187c12d85c300e2)) (q (w 0x155c16085730c52 0xfbc38880690f0a 0x3bc0ea843907c6 0xa140b682ef05f6) (w 0x1df435b827b0522 0x2052030c11901ba 0x18429283c30b12 0x262c098864107f2))) (q (q (w 0xba440f81230f92 0x11e4118857900ba 0x24c111805b0d56 0xd9400080270d76) (w 0x5bc4b6875e80e3 0x87203cc23d0d56 0x1c43c280790352 0xfe4030824106e6)) (q (w 0x1f24098898b0c82 0x16c02e881f0246 0x15e423c86ab05d2 0x1aec04982230462) (w 0x60008365004e 0x9e2098411027d 0x98438884670749 0x11443bc80370ca6))))) (q (q (q (q (w 0x103c4e6862f0f52 0x343af8335015e 0x262c1fc80b70006 0x60409e403789ea) (w 0x14ec3888237090e 0xf3c19d801506da 0x13d401b877b0a9e 0x48c05b80030016)) (q (w 0x125419340158b12 0x1d7c02082cd06ae 0x1e04001836d071e 0x162405b80af00da) (w 0x138424d8922806f 0x1c443af8041027a 0xc00680370aa6 0x5609180150f02))) (q (q (w 0x5401bc3350ebd 0x1b450a8458802b 0xef202ec0af067a 0xc2a88327059a) (w 0x1c4409e8041066a 0x17403682f70872 0x15e43af8335015e 0x207c05b8589002a)) (q (w 0x56098812305d2 0x78c220838103b1 0x6f41fb89c480bb 0x13f427b855b0c4e) (w 0x114c30685f70bfa 0x1dec22484b10f5a 0x194c27084890ef2 0xe7c1d7878104c2)))) (q (q (q (w 0xc006805b06a2 0x1e02030c04106e2 0x277422b877b11ce 0xf2c3bc85ef0bfa) (w 0x544030831908ba 0x1742bc853b077e 0x204406b808d0a52 0x2bc21181650082)) (q (w 0x152c1ee832b0016 0x7c401d4061816e 0xbec177859703da 0x104030823f02da) (w 0xfe429f833d001a 0x108c0b2805d0af2 0x14a4195800b015e 0x1e1405b854b07ba))) (q (q (w 0xdc3af898b002a 0x543c281370e22 0x561b280010006 0xde293853d0481) (w 0x194a01dc7230ebd 0x5401d405d82c2 0xc1200ac3650002 0x26e201dc5b3040a)) (q (w 0x5409a80d9007e 0x61b28001016e 0x90a00ac1950d7d 0xd42030c0930446) (w 0x2dc05682fd11d2 0x1e604982ea80e3 0x64a060c0b9082d 0x35c00e804d0b1e)))))) (q (q (q (q (q (w 0x194a00ec09b0006 0x155c16c403f807e 0x1fc1c9807481bb 0x4c40d2820d00ee) (w 0xec44cf4045808a 0x67432940758802 0x1fe12e800080ef 0x108c1cc85350d85)) (q (w 0x29424883770b92 0xa2435b85f10e92 0x121a052c4df0b52 0xb3c29a83e11376) (w 0x11fc36187ab05a6 0x152426f84230672 0x2e409d40df8b52 0x1d7a072c30304ae))) (q (q (w 0xa2406f85c906c6 0x1adc2d484df014a 0x97c38840a58ed2 0x3ce13588f881bf) (w 0xff207bc8110b91 0xba400f41378172 0x4f62b088768277 0xc4427d84370029)) (q (w 0x1ac35341518c2e 0x187425686bb000a 0x58624d865282bb 0x572087c3b5021d) (w 0x152c16e415d8022 0x5ae2a5830c82cb 0x48202ac4a100a9 0x87c17841218846)))) (q (q (q (w 0x5d62bd823482df 0x2ea0bdc5a7058d 0x413640bb8a06 0x11600180448303) (w 0xd22034c2c900d1 0x1a8439f4183868a 0x194a0c9c21f048e 0x82c3294195840e)) (q (w 0x56e0ad8652832f 0x194a0acc1590ca5 0x84c329419d83fe 0x6ae24b86528343) (w 0x194a0d9c48d0ca5 0x124432941b98932 0x6fe2498652837b 0x194a0e7c2150ca5))) (q (q (w 0x14432941d38402 0x15e02b865280a3 0x194a025c04b0ca5 0x10c3294047808e) (w 0x57e0af86528087 0x194a0bcc1790ca5 0x58c329417f82fe 0x13e027865282c7)) (q (w 0x194a0bec17d0ca5 0x664329419b8336 0x67e0cf86528333 0x11920c5c18f0315) (w 0xd520c7c37300ba 0x13ec0b0865d00ae 0x5460a883130c2e 0x766383817d0c31))))) (q (q (q (q (w 0x52c00a81bd0335 0x5625681a10292 0x430c825f0381 0x5420a4c2650cfe) (w 0x197427d8149002a 0x52e02584030293 0x100c03b816301f9 0xed448740fd848e)) (q (w 0x21140ad89f883bb 0x154c4d5415b80ee 0x7960be814883c7 0x7a60cb81d30369) (w 0xd5a0f8c17d0d59 0x5220f9c05702c2 0x7d64d680d9016a 0x7d40ffc03f0291))) (q (q (w 0x504048814883eb 0x2e409585750c26 0x5f406282528403 0x81613180cc8407) (w 0x195a028c05101b1 0x12ac0a44207800a 0x112c2418391022e 0xccc2a787bb0916)) (q (w 0x82e05c8a50822f 0x14ec4b08265037d 0x82c3ed836d046e 0xccc2a781070b12) (w 0x90410f80de841b 0x37a108c0010e52 0x1ca435b829d026e 0x97c39442138002)))) (q (q (q (w 0x56210ec001042b 0x105c114823d0316 0x241405c8a53026e 0x844294821d0e22) (w 0x8462a586b70426 0x100c40282df0315 0x1040a4830f044e 0x2e406b804d00ae)) (q (w 0x80413187288083 0x62e12f881e809b 0x3da026c04d14a1 0x1341084213926a) (w 0x1c42026c6630ed2 0x9940be81530316 0x1c440c5872282a7 0xf7429f815303c6))) (q (q (w 0x27ac04c80b7066a 0x1da42a58663009a 0x108c057404d8ebe 0xcac35b84a90b92) (w 0x1ca4132800082a7 0x73c00b418b84ce 0x24c0be86ba839f 0x2e402082290136)) (q (w 0x98c3af825f0e22 0x260a108c7690316 0x54a05ac0b502fa 0xb4c0c68435016e) (w 0x16a405282cf029e 0x204419a818c843b 0x108413885c901ca 0x4c403e83430556))))))) (q (q (q (q (q (q (w 0xbfc18185e3038e 0x50c0cf8017043a 0x435b805702c2 0x68440080a50a96) (w 0x62c026875f0b52 0x2963b482110e52 0x3960c580570ebd 0x1d7c0df83330425)) (q (w 0x3943b4818b12e6 0xccc09080f68263 0x4c41e0875f037e 0x3de07287690316) (w 0x14fc000866b14a1 0x1ca410580008263 0x15da098c7290262 0x12bc07fc88101fe))) (q (q (w 0x5c0dc81830ef2 0x5d4051819500ce 0x5e419482270046 0x54c1ee866b02e6) (w 0x10405a89830656 0xfe412e87110172 0x1adc3c184090506 0x19e00086830a96)) (q (w 0x1ba40f6855914a1 0x42a5814f10f6 0x1d7c09880670b4a 0x29407280f70ef6) (w 0x1340c587290ed2 0xb3c52840b58422 0x169405a81a510f6 0x1343af813100ce)))) (q (q (q (w 0x1da42a580010316 0x29407b877b01ca 0x13633182110e52 0x26c40eb82bd0055) (w 0x1834317846d08de 0x19e2ab84d30c0a 0x296116822b028d 0x1fe331807f0e51)) (q (w 0x296c20781731219 0x134c41487b5019e 0x5cc0dc80fc816b 0x1adc44c84730ef2) (w 0x25ba067c05709a6 0x2514075817505ee 0xdb40bc806d0a52 0x1ab4057833d07ba))) (q (q (w 0x48c05c82010aa6 0x13dc1d189b280db 0x95c2958585095e 0x1dc41f182af056e) (w 0x17a421585910aaa 0x1e143be8741081e 0x13242bf40eb8f06 0x14dc29482f70952)) (q (w 0x3ac34d80530f3a 0x5e40ba8239036e 0x33c304863314b6 0x129c0368329065a) (w 0x1e0c132805701ae 0x2d430f860b01ba 0x1904106877b09a6 0x1a0c1c1812310ca))))) (q (q (q (q (w 0x154c10080b907aa 0x1e043af807f0e22 0x1ca433180010d6e 0x144a036c04d0f0a) (w 0x83c1d784c305ee 0x27e425480d909e6 0x1e744c683ed0596 0x2e42a9869b00a6)) (q (w 0x46a029c32d0666 0xb0c2e187b509b6 0xfe43dc86290c3e 0x1d04432808f05b2) (w 0x2e41c186410efa 0x1e0c14187850aae 0x80434184f5005e 0x103c199877b0002))) (q (q (w 0x1ca4331806d00a6 0x15a029c6b7009a 0x2e402980d904ca 0x14e39486630002) (w 0x103c4a282af0f71 0x1e0c02980af07ba 0x1343c28001005e 0x2e42a9806d09ea)) (q (w 0x198c39482010d06 0x198c0008a510ebe 0x8940ad402f8e52 0x6540ce8171036a) (w 0x6fc0bf819f00ee 0xbe017876880a7 0x78c0cf822503d1 0x1aec0be81e280db)))) (q (q (q (w 0x87c04d80930ed2 0x1fc08280d680ff 0xbc131802f04ce 0x8f2017c02f01be) (w 0x198a03fc09b02be 0xf0c3fd402f805e 0x33e0bf814a811f 0xbe33180e5005d)) (q (w 0x37600b81e100ed 0x11206fc05d07bd 0x11c0e7404580c6 0x1f740ed838a808f) (w 0x112426e858d05a2 0x55422940638aae 0xa0425b88b3096e 0x5b40bc816e81cb))) (q (q (w 0xdd419b40eb8522 0x12fc09e857d07d2 0x113207bc36b0ac2 0x340ae40838106) (w 0xf0434d40fd800e 0x12f41a941058842 0x10844958343005a 0x2c00187fb001e)) (q (w 0x289a001c50109fe 0x9bc089400b82c2 0x522016c2e3115e 0xf0c3e783ed12ca) (w 0x3c00981488227 0xffc1fd80098012 0x4e2d78180801f 0x2c28681d309e5)))))) (q (q (q (q (q (w 0x44c016400b82c2 0x7bc2b0834f0a42 0x3c1ce82a5071a 0x45420d82a30312) (w 0x3f404481fb10c6 0xb60d381df0ada 0x6ac25e81970a2d 0x3f61d482168113)) (q (w 0x44e36d88f70291 0xc7c205810501b9 0xcd43fd891111d2 0xed40b081f300ae) (w 0x59a082c12d0dce 0x11208ac165062e 0xeec024806905aa 0x132c18b80bb02ce))) (q (q (w 0x11620d8503069e 0xc12024c34f0229 0x5ac0044069826a 0x2208ac317069e) (w 0x68438b889b0752 0x48e26f82a7037a 0x44003800d0291 0x238c03a8008800f)) (q (w 0x61a006c13511c2 0x11d42cd83330a72 0x152c20d82cf14ae 0xc0c6819a8023) (w 0x106c1a184350396 0x50c4a780070322 0xed40d0851509ca 0x12c0a4400382c2)))) (q (q (q (w 0x5a098c03f00eb 0xee209ec1c50396 0x64c1f4814382b2 0xdac2a580b9082e) (w 0x2ac049824e828f 0x87c21281f48157 0x130404d81e48297 0x54e2a680ab049e)) (q (w 0x3160be80c50451 0x50e1b5829f0285 0x12c03f81c3002d 0x127407784790292) (w 0x6a40ac83730a5e 0x4dc06080c502a6 0x152c28183b30172 0x1504146808281df))) (q (q (w 0x10841e084cf0e9a 0x168416d80f70012 0x1584073836b028e 0x52a00ac54b002a) (w 0x37c0a980ab0196 0x1c92041c54d06e6 0x1d406d40ab84c6 0x34e04c812d01a6)) (q (w 0x3bc06fc25f0e19 0x197c3ae872502d6 0x1f9c19f40ef8156 0x1a6c4c980fd0a7e) (w 0x197c00a857881fb 0x37a00ac26301de 0x106c07785a701fa 0x542b6854b009a))))) (q (q (q (q (w 0x56392875d0cbe 0x37e0ca814f0601 0xc12077c2070cdd 0x16ac097829301be) (w 0x3f600381c881bf 0x5402681150cbd 0x4560958856802b 0xb200ac0150eb9)) (q (w 0x39c007402d8b46 0xed40828442826f 0x106c2d38957026e 0x1f4425880fe820b) (w 0x5cc1fc828306b2 0x1fec4f78025021e 0x1041e689bf0652 0x1c1c05c8521137a))) (q (q (w 0x106c2a5800704ba 0xb439a86e700ae 0x1cb432c81050e66 0x1c00a804d04c6) (w 0x3fe1318726804b 0x5e41f44025804a 0x1a5c1f882550576 0x152c10f81430e7e)) (q (w 0x133c285413786d6 0x3dc22680090842 0xdac07385a103ce 0x522073c54b05b6) (w 0x2dc05680dd02be 0x26c04981d881ef 0x1c1c10f804103c6 0x1ec400e808e8083)))) (q (q (q (w 0x152c08180b3035e 0xb409b8100803b 0x1482016c007002a 0x268c33c40138026) (w 0x1b9c069801300ca 0x23e003841b0a96 0x20c02e88f701b9 0x4a041c0570372)) (q (w 0x4e003841b0a96 0x227c1c483c90235 0xad42e188db0c22 0x94431486250c4e) (w 0x21bc1fc81fd011e 0x19433c863b0e26 0x20c00987150d16 0x7406981190266))) (q (q (w 0x1c20d86e706de 0x7c058805b09ea 0xb400a825f060e 0x76012804d09ea) (w 0x522020c0410cb1 0x1b9c04d80cb0fca 0x73410d81988107 0xd1407d8029031a)) (q (w 0x544038815f00fe 0x74405b80f70876 0x4cc04182b301ae 0x15c373836f01a6) (w 0x1c20d854b0cb2 0x91c012802d002a 0x9427a801d0082 0xb200ec015009a)))))))) (q (q (q (q (q (q (w 0x1c012801501ce 0x1c6c009866c8053 0x15402381388083 0x5841b486d5143a) (w 0x26340ac8089076a 0x31410f845502f6 0x169c4ab8657034e 0x152c0208105076a)) (q (w 0xa412f80070836 0x1962012c015004a 0x540128733020a 0x76026801d000e) (w 0x42a012c12d0681 0x13140cc401d803a 0xe406e4029849a 0x12401e403980ee))) (q (q (w 0x10600e804d0b56 0x442023c1b908bd 0xcb400840418082 0x5402685ab14ae) (w 0x132020c041003a 0x740208049807a 0x199c1a586648083 0x31c02380870cde)) (q (w 0x21541fa838106f6 0x25dc0088167087a 0x43c29a85370a72 0x5940e88295024e) (w 0x37c20d802d01fa 0xe6c2a5804d0b56 0x740208001002a 0xa008c01d0092)))) (q (q (q (w 0x54026803d013a 0x7400885a909ea 0x4d402c82a88007 0x59a008c16100ae) (w 0x15c49a81211022 0xc5200ac333037e 0x218c0a683c300f6 0x7645b83330186)) (q (w 0x2ac0df804d01fe 0x112016c003000e 0x562d58123002a 0x197c00ec1bf0039) (w 0x13401e80150083 0x560018007005a 0xc941be83090479 0x1741b9846108ca))) (q (q (w 0x1c32016c44b0366 0x7400a865f0026 0x4e0038003009a 0x4c022c25f0e49) (w 0x1340018007003a 0x10401e401386ca 0x5402680130002 0x4fa001c003000e)) (q (w 0xc2c05d401383ee 0x1340198002802b 0xa4c04a82328007 0x1c1c0008656803b) (w 0x10605c835e807b 0x11e39580010cc9 0x126131825d0e0d 0x13c0dc8163002d))))) (q (q (q (q (w 0x1ea41438452809b 0x202c0a440558bf2 0x9f444a405987e2 0x1b4201813080e3) (w 0x1b600381bd02fe 0x32028c13300a1 0xf34004400d8b66 0x5a4266400987b2)) (q (w 0x1360dc804d08c6 0xfa203dc0070369 0x1c2544083800e 0x2260038754810f) (w 0xd32047c007052d 0x1c4e34095800e 0x30e00384308177 0x5ba05ec0070179))) (q (q (w 0x1c07840c7800e 0x34e00381fa8197 0xa206fc0070ff5 0x1c0294029800e) (w 0x39e00381e880a7 0x1f7a003c00701d5 0x16b40748907010e 0x34e06986d4810f)) (q (w 0x662074c3330639 0x1cec19d80d70046 0x24409840238262 0x7ca06ac0d901aa) (w 0xaa075c3a7065a 0x82400b402b8b16 0x28fc02640f18336 0x1360dc832102c6)))) (q (q (q (w 0x522008c5b30021 0x1b3207bc04f0086 0x1ac33740fb8a9e 0xc38f40ef81de) (w 0x3fe001873681fb 0x154c05f82270dfd 0x39622480e48203 0x40e3bc80050f11)) (q (w 0x22dc082c10f121d 0x3243af410b837e 0xc3b340c98e4a 0x2f60a680bc8237) (w 0x20da031c0630e55 0x27400f41218342 0x276331825d0cae 0x7c088828f0cc5))) (q (q (w 0xccc05e41238cc2 0x2f620e81bf116e 0x394224805500cd 0x199402984b10cce) (w 0x3bc002804d0aae 0x193400186710cd2 0x164027825d0246 0x80c04e84f50aa6)) (q (w 0x444330801f00de 0x1613286630cbe 0xafc08b83c30115 0xb9c034404f8a9e) (w 0x2ec0d085b311be 0x4c408a814880a7 0x15606a80ad016e 0x19e0de805703b9)))))) (q (q (q (q (q (w 0x16cc029807d00d1 0x1b4001800d0342 0x1b42b68049000a 0x6b4383400d800a) (w 0x1b412e80538e3a 0x36131800d000a 0x1a602b81bf0209 0x1b60a080cf1379)) (q (w 0x4d4036825d0e35 0x1400682630e66 0x443b0400d840a 0x343c682630e5a) (w 0x1f6017800d800a 0x78c356802304a5 0x2e405d840300a2 0x8e002800302fe))) (q (q (w 0x1b2028c8b700d1 0x9cc0028023026a 0x8e03e84f500a2 0x81202ac0550009) (w 0x28a011c0050046 0xf544de86130bca 0x1c5407d80b90aea 0x974002813500aa)) (q (w 0x13d401182630e5a 0x360178205001a 0x32011c12b00a9 0xdf4005405588d6) (w 0x5840758359065e 0x12005c057076a 0x282011c2050046 0x2a443780a5078a)))) (q (q (q (w 0xfe4051804d0e26 0x36c4d6839b0542 0x15438a80570022 0x14c2ab81ad026a) (w 0x19e4001871f05d2 0x1410287110046 0x974386825d0092 0x70406f81f08023)) (q (w 0x35c1238091012e 0x2a011c0b900ae 0x2452005c7290f22 0xabc19481731402) (w 0x70402c88bd0806 0x15c06b84a7048e 0x3426985530172 0x81400280110046))) (q (q (w 0x157c1d080128093 0x185427b85b70aba 0xca43e884af01da 0x844d08359070a) (w 0xc1c02d8049104a 0x4cc31e80d7048e 0xf340878057137a 0x154c394800906e2)) (q (w 0x2d430585f709a6 0x1405c800d0e66 0x1742009c011040a 0x12bc30a85b703ee) (w 0xd641c282690fa2 0x2094010825705ca 0x2634061853f02f2 0x103c0bb869b137e))))) (q (q (q (q (w 0x2d42fb860b0026 0x3c31e810f06e2 0x24005873307b2 0x1cd43948133079a) (w 0xc02a805b04c6 0x129c4de8247060e 0x154c05c805701ae 0x140088023001a)) (q (w 0x18a005c107040a 0x38c070805f021a 0x2d407a80f90e66 0xdc42e188290f6a) (w 0x24314861f0c7a 0x1ca41fc82d90266 0x155c03882630cf6 0x154001805b0016))) (q (q (w 0x4642a98247060e 0x15c06b808d137a 0x44011800d0172 0x1f2a004c205000a) (w 0x2e402b800904c6 0x2610280050022 0x154c02a85e50261 0x81400280110172)) (q (w 0x2600480aa8017 0x26004826301fd 0x4d44de80570015 0x240088205000a) (w 0x1ea002c265005e 0x10a42304009833a 0x52402580dc8017 0x3fc0008670801b)))) (q (q (w 0x4f40054011800a 0x17400b83730386 0x88400b8009000a 0xa4c00e823f0086) (w 0x140dc805d06e6 0x2e00282428013 0x24a009c0050479 0x1404d401d800a)) (w 0x8e00281568043 0x21c00506d5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953264180),(1,255),(2,53),(3,9076667382909312073768),(4,72543998690993147967578152),(5,134152365310100),(6,574473698178397806022343311400),(7,139103322218702),(8,17046683712),(9,12617810068),(10,594281042625100027280762216500),(11,1044931881580167208),(14,10268876947),(15,1573016),(16,10268876933),(17,1315075283132653572),(18,1013396238089912372),(19,2576128491666883062675690609803295),(20,57733181580107307199561768),(21,519972560380954578862362613454221724680231),(22,76171182113334440017428520),(23,224),(24,122060220211335),(25,1843241),(27,124807187431476),(28,70126183936238790938525736),(29,8892344059559652221088),(30,100059853537332),(31,84121834545192),(32,9076766462650870865972),(33,2072821),(34,13423345719),(35,125351036977204),(39,76775645023141756283838665),(40,8523409190180961329192),(43,110511187370024),(46,125905154768936),(48,1098968479300739124),(50,9297978754048064987190),(51,72846304040971588737376296),(53,139103321989175),(55,106115691372696),(57,108210888704664651759919182),(58,689131016531525672),(59,1044926384022028328),(60,1098981673440272436),(61,12483674284),(63,846760851511083048),(64,16174809240),(65,139100905914420),(66,15237582624166085378086),(67,76473450466227646342176944),(68,1040453574142902404),(71,9445746381770133455005),(74,9335183005420361007156),(76,86321931657268),(79,1031427681042202664),(83,8892371100951109099721),(87,122060220711062),(88,16912449588),(94,8523409190180961378344),(96,9076766458802043297844),(98,968374534258720808),(99,9076667379610039926836),(100,16980181056),(101,1085491218207727668),(102,1753152),(104,9371810785588952809630),(105,626467785988668796629268693193),(110,70126183859667699789512744),(111,968384434159108228),(115,132503634845736),(116,8560329705424642711685),(119,123708011380860),(120,70126183859674299409661992),(121,1720444884026368059),(123,110510717607976),(126,12214845494),(128,968380035039068307),(129,1026926830194491492),(132,389300641935232441916208542080267184160785),(133,8523409190180961189928),(137,72846230253995293899169938),(141,1638526),(144,72846562326919316090921000),(148,1843414),(157,1245249),(159,262470492037476332793191841836),(161,1139511322648936488),(162,1753153),(164,9798992004),(172,95118829191208),(175,90718635196456),(176,132506789158952),(187,123315119551120690450546719),(188,100617059360808),(191,127005875298344),(194,3449191),(199,8560320698773867495464),(202,106114751766568),(204,792724804889280552),(205,1044931881714614312),(208,132504104607784),(209,1751958533056086060),(213,132506789388328),(216,628947897750361596845895565510),(220,128108474212392),(223,128108608430120),(235,115465993148859566883962927),(245,38388006967746293205024828),(249,8892267502764704342056),(255,689131016531509288),(266,15033958455),(268,15385156547615750807578),(271,12282388532),(272,12550823988),(276,968374536339898420),(301,3547423),(316,309521886228302928163606331430),(329,106115556941876),(333,14130777986341253455964),(349,1098981675117879348),(387,876598),(402,73753035317191153793925269),(414,138003139313814),(434,214),(439,8855405539812126695476),(441,16443547700),(499,15237582624166085443646),(504,1080982120351064196),(513,118209782268051),(523,1107986125392363572),(532,124807187562548),(552,14020097521898996146268),(572,968358592548855860),(578,8560316181430479790216),(593,968361891083739188),(604,73751411710938005415968820),(605,1031424930250530868),(620,9113736533433572950068),(630,64987548150027427373047942),(664,76473007604740136787935272),(673,1720444884026351671),(692,9445872508950931791924),(718,314474553079768622890031177759),(731,13577375657532561612848),(744,1842030525603495980),(746,3252551),(751,3547457),(755,14610298737421724516418),(764,3416421),(772,3481959),(776,3481969),(777,87971199107205),(778,111234310058345647269781549),(830,1108003719121903763),(835,76473782561664169179316385),(882,13208440776058035019814),(930,14020097521898996146236),(976,1720444885033271358),(979,34156213174253781957345348),(980,3416445),(986,3383679),(987,3137917),(1009,999917328266420359),(1017,3023207),(1044,3383655),(1068,77380144857962415681773744),(1074,12953329694),(1075,1711437685778645084),(1090,869299192425062449),(1097,96718234826099057001496593),(1103,13134644792563942072388),(1104,1040453574143393993),(1117,75566940623003356736667826),(1121,1603340847884836932),(1125,38388006967746293204910118),(1147,8449622213886123122823),(1162,14093884491596093440062),(1187,87971199090823),(1192,1603340847884836900),(1195,9445818456959444811977),(1240,14093884498193834369086),(1254,14093884498193834369118),(1266,12215058497),(1288,76171182140356037849948349),(1300,85772108537949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754684 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x87a024c00506e5 0x14110404b800a 0x14e0028082809b 0x10a202ac005082d) (w 0x1415d4059800a 0x17e002847880b7 0x12e2031c0050945 0x1425d4069800a)) (q (w 0x1c6002809480db 0x14c203ec00509b1 0x142b44083800a 0x23600280c68117) (w 0x2c2048c0050451 0x141b74093800a 0x25e0028098812b 0x32a04cc0050525))) (q (q (w 0x140c7409b800a 0x176002805c813b 0x1e2000c0050001 0x1401b4079800a) (w 0x286002815e806f 0x302051c00502b1 0x1403040a5800a 0x27e002809e80c3)) (q (w 0x9203fc00500fd 0x140a14025800a 0x2ae00280c48153 0xb2003c005000d) (w 0x14023402d800a 0xf6002803c808f 0x10200ac0050029 0x23dc0064005800a)))) (q (q (q (w 0x17402480610372 0xc9429d83dc8083 0xd401c804100fa 0x184006803f00ee) (w 0xbc1b2805d0092 0x5c073804d0016 0x124030800d007e 0x2e0d5805d08d6)) (q (w 0x216432f400d93ca 0x6840cd80f103da 0x11ac00686590b66 0x2c33181ab00ba) (w 0x2c019802e8017 0x412f87328017 0x2e005800d8cda 0x97c39680a70e49))) (q (q (w 0xd9401780010016 0x1984053865e802f 0xbc00580170cce 0x1ac346400b801a) (w 0x44c386400d8d2a 0x1c6c024805d00c2 0xcc00586570e22 0x2c387800b0e22)) (q (w 0x198c00082148017 0x97c0418724802f 0xd600b809300d6 0x12bc13d805908c1) (w 0xfe024856f0ae6 0x2742308a1100d1 0x19343f1844701ba 0x924160840f08de))))) (q (q (q (q (w 0x20a43da89b1139a 0x24514803f0c3e 0x13d4024825f0cb2 0x6e42ab856d00ba) (w 0x10433384d3006a 0x112004c00b002e 0x26004865f0002 0x15b4004804f0059)) (q (w 0x162400584f5006a 0x2600b8033002e 0x1d9200bc0e10431 0x241b2402d8192) (w 0xd602780408013 0x4201fc0030eed 0x26004800304be 0x19c2020c11f1125))) (q (q (w 0x13d401a40458006 0x2438880030016 0xcc00486570e1a 0x212005c0090e22) (w 0x1ed426983e70056 0x24005870e8057 0x1b403081488013 0x2e004805d0092)) (q (w 0xd9400480ab0276 0x1c0058658806b 0x2404f85530156 0xd40664009806a) (w 0x2e13380098012 0x198c00580010e51 0x2c01980088017 0x8406f84848013)))) (q (q (q (w 0x58402b80d7003a 0x840a4400b8012 0x2e402b80d7003a 0x28c03d40218156) (w 0x7402f801304ea 0x66200ec07f0292 0x52201ac1950146 0x4040a440498142)) (q (w 0x13605580a30142 0xed40b080d312ad 0x22a027c0090b5a 0x13c0738419001e) (w 0x2b4024400f810e 0x15c00583350072 0x2e1da81f302c2 0x94031894700e9))) (q (q (w 0x7fa012c12d012e 0x2cc03180d90c26 0x19c0054039824a 0xed40b081208017) (w 0x1c40bf88ba8093 0x5241e180bf0806 0x154c05580a900b6 0x13e00480430096)) (q (w 0x23a007c5ad001d 0x16cc09780990076 0x584007403b8342 0x22401884ec801f) (w 0xcc01240319142 0xcc01d8025803e 0x2c386403b805e 0xba4019801f04be)))))) (q (q (q (q (q (w 0x34400e4057805e 0x2ac2a98005014a 0xba402b8081000b 0x7601780330b12) (w 0x24c007806b0e49 0x2c392400f805e 0x422005c0330002 0x1edc43340578496)) (q (w 0x145c26884af0b1a 0x197c1da804902c2 0x16cc0d082c11452 0x155c00580810c9a) (w 0xf40178033001e 0x1600080048017 0x16cc0d0800705fd 0x154c002808100de))) (q (q (w 0xcc2c4801d0016 0x7a005c03b005e 0xbc04d80330072 0x2e01781290016) (w 0x14399825f0e35 0xcc2c480010072 0x19b40058773005e 0x4346400b8016)) (q (w 0x433d400f8c9a 0xcf4343401d8c96 0x52406f80b7015e 0x10c019807900fe) (w 0x17e430886148077 0x17642ed85dd0056 0x9ec02982ed03aa 0x1c5431d81fd0076)))) (q (q (q (w 0x1c4c04a80510266 0x1a2c15c800b09ea 0xbc019803904be 0x1a2c08e870d0012) (w 0xe412f83070cf2 0x9401780930066 0x52015c02f05d2 0x1043d0863b081e)) (q (w 0x7ac2ef87b50e2a 0x1d1415c86290c3e 0x1c4c33c80650d16 0xbc01c800b09ea) (w 0xac12f80090ada 0xbc01982e9004a 0x5401c8004802b 0xbc01985890276))) (q (q (w 0x1ac3894005828a 0x243c4872b0206 0x68c2e38022802b 0xae372800a8047) (w 0x19f420c80370361 0x42c07480f70062 0x153c0df80bd0666 0xbc00584f50b12)) (q (w 0x16dc3f98072806f 0x4fc2f381f90baa 0x1c8448a85430826 0x2c26980050e5e) (w 0x6401140418582 0x254446186150033 0x18cc2fc80170c22 0x1e9a011c00b0c5e))))) (q (q (q (q (w 0x104402083a30636 0xbc0198023122a 0x2c26980050e5e 0x9a011c2c10892) (w 0x2c26989150a86 0x5dc02b40278582 0x5c0c285d10056 0x18d4317863104b6)) (q (w 0x8c25a84b3004e 0x18f413d805303aa 0x34099803b0582 0x9401c8095003a) (w 0x2c27a801f0e0e 0x1cbc39080150066 0x3601780050e6a 0xfc407b80a10051))) (q (q (w 0x5e402a840304aa 0x12c2a9804f00a6 0xcc00584f5001a 0x1c940028735005e) (w 0x144016400d800a 0x1cb40178033003e 0x3ba006c005001a 0x36006802f0002)) (q (w 0x24401a801b07e1 0x26c200ac553011a 0x14439683f90536 0x7434682c10e4a) (w 0x7c38380250072 0x1cac006802f0066 0x5e004800b000a 0x5c39280210cb1)))) (q (q (q (w 0x5e002802f0066 0x2212004c009008d 0xb0413c88cb10ca 0x134c2ab82af0492) (w 0xf1c44f401b8016 0x18bc3d484510bf2 0x3400b801b1362 0x14004803d0016)) (q (w 0xc4207859c8037 0x3c04c80e91452 0x2f401b81bf0216 0xbc01980050016) (w 0x199c32f8001001a 0x2400d80170002 0x3e002803d000a 0x25440eb80f30031))) (q (q (w 0x17e43058633113e 0x181441486090376 0x134c13c802b1196 0x199c00584b10aae) (w 0x540b9817f0012 0x13400383070026 0x400782470aa6 0xcc00284f5002e)) (q (w 0x334005800d005e 0x97c07e4005800a 0x140224007800a 0xfc010811a8013) (w 0x4400380050012 0x1cda003c003000a 0xc003800504ce 0x280450002))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h52 h59 h60 h64 h92 h106 h108 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u44 := (R (R (R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,Z2370,Z3783⟩,⟨(R u65 Z434 65),Z1518,Z2643,(R Z3951 u43 43)⟩,⟨Z709,(R Z1655 u92 92),Z2888,Z4046⟩,⟨Z972,(R u101 Z1939 101),Z3207,(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),Z2420,Z3874⟩,⟨(R Z508 u106 106),Z1545,(R u37 (R u21 Z2716 21) 37),Z3986⟩,⟨Z807,Z1754,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4065⟩,⟨(R Z1041 u92 92),Z2021,Z3292,(R Z1041 u92 92)⟩⟩,⟨⟨Z176,(R Z1337 u92 92),(R Z2484 u108 108),(R Z3909 u48 48)⟩,⟨Z556,Z1572,Z2794,Z4006⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R u121 Z2945 121),(R Z4085 u48 48)⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3341,(R u85 Z1103 85)⟩⟩,⟨⟨Z262,(R u60 (R u28 Z1403 28) 60),Z2589,(R (R Z3930 u12 12) u43 43)⟩,⟨Z621,Z1598,Z2838,(R Z4025 u48 48)⟩,⟨Z924,(R u101 Z1891 101),(R u121 Z3132 121),(R Z4107 u36 36)⟩,⟨(R u85 Z1156 85),Z2222,Z3620,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,(R Z2378 u106 106),Z3789⟩,⟨(R u65 Z443 65),Z1530,Z2674,Z3964⟩,⟨Z747,(R u37 (R u1 Z1666 1) 37),Z2900,Z4051⟩,⟨Z983,(R u37 Z1961 37),Z3211,Z4146⟩⟩,⟨⟨Z87,Z1288,Z2430,Z3879⟩,⟨Z539,Z1550,(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨Z813,Z1765,(R u121 Z2933 121),(R Z4070 u48 48)⟩,⟨(R u85 Z1062 85),Z2045,Z3299,(R u85 Z1062 85)⟩⟩,⟨⟨Z180,(R u28 Z1346 28),(R u57 Z2490 57),Z3917⟩,⟨Z560,Z1583,Z2799,Z4010⟩,⟨(R u85 (R u65 Z862 65) 85),Z1850,(R u121 Z3036 121),Z4090⟩,⟨(R u85 Z1108 85),(R u44 (R u42 Z2132 42) 44),Z3501,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1447,Z2593,(R Z3934 u12 12)⟩,⟨Z660,Z1606,Z2849,Z4033⟩,⟨Z928,(R u101 Z1896 101),(R u121 Z3144 121),(R (R Z4124 u43 43) u48 48)⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3668,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,Z2398,Z3829⟩,⟨Z486,Z1537,Z2680,(R Z3971 u43 43)⟩,⟨Z752,(R u101 (R u65 Z1692 65) 101),Z2908,(R Z4056 u48 48)⟩,⟨(R u28 Z991 28),(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),Z4159⟩⟩,⟨⟨(R u65 Z118 65),(R Z1313 u58 58),Z2470,Z3883⟩,⟨Z544,Z1557,Z2764,(R Z3997 u43 43)⟩,⟨Z820,Z1798,(R u121 Z2937 121),Z4074⟩,⟨(R u85 Z1069 85),Z2051,Z3306,(R u85 Z1069 85)⟩⟩,⟨⟨Z184,Z1387,(R (R Z2562 u52 52) u58 58),(R Z3921 u12 12)⟩,⟨(R Z612 u92 92),Z1587,Z2806,Z4016⟩,⟨Z883,(R Z1866 u108 108),(R u121 Z3040 121),Z4095⟩,⟨(R u85 Z1112 85),Z2214,Z3525,(R u85 Z1112 85)⟩⟩,⟨⟨Z309,(R u85 Z1478 85),(R (R Z2618 u52 52) u59 59),(R Z3939 u12 12)⟩,⟨(R Z670 u69 69),Z1636,Z2856,Z4037⟩,⟨Z934,Z1905,(R (R Z3180 u58 58) u64 64),(R Z4128 u43 43)⟩,⟨(R u85 Z1171 85),(R u101 Z2320 101),Z3713,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1231,Z2413,Z3854⟩,⟨Z497,Z1541,Z2689,Z3982⟩,⟨Z777,Z1712,(R u57 Z2923 57),Z4060⟩,⟨(R Z1036 u92 92),(R u101 Z1997 101),Z3260,Z4164⟩⟩,⟨⟨(R u65 Z130 65),Z1333,Z2477,Z3901⟩,⟨Z548,Z1563,Z2790,Z4001⟩,⟨Z824,Z1808,(R u121 Z2941 121),(R Z4079 u36 36)⟩,⟨(R u21 Z1077 21),Z2056,Z3327,(R u21 Z1077 21)⟩⟩,⟨⟨Z189,(R Z1391 u92 92),Z2574,(R Z3925 u12 12)⟩,⟨(R (R Z616 u92 92) u108 108),Z1592,Z2815,Z4020⟩,⟨Z920,(R Z1870 u108 108),(R u57 Z3111 57),Z4101⟩,⟨(R u21 Z1133 21),(R Z2218 u108 108),Z3614,(R u21 Z1133 21)⟩⟩,⟨⟨Z401,Z1496,Z2636,Z3945⟩,⟨Z697,Z1646,(R (R Z2881 u52 52) u64 64),Z4042⟩,⟨Z967,(R u101 Z1935 101),Z3199,(R Z4133 u48 48)⟩,⟨Z1198,(R u42 Z2348 42),Z3776,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2371,Z3784⟩,⟨(R u65 Z437 65),Z1519,Z2644,(R Z3952 u48 48)⟩,⟨Z710,(R Z1657 u92 92),Z2889,Z4048⟩,⟨Z979,(R u101 Z1941 101),Z3208,(R Z4139 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2425,Z3875⟩,⟨(R Z510 u106 106),Z1546,(R u37 (R u21 Z2719 21) 37),Z3987⟩,⟨Z809,Z1757,(R u121 Z2930 121),Z4066⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2027,Z3293,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z177,(R Z1338 u92 92),(R Z2486 u108 108),Z3910⟩,⟨Z557,Z1573,Z2795,Z4007⟩,⟨(R u21 (R u1 Z842 1) 21),Z1845,(R u121 Z2977 121),(R Z4086 u48 48)⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3458,(R u85 Z1104 85)⟩⟩,⟨⟨Z285,(R u60 (R u28 Z1407 28) 60),Z2590,(R (R Z3931 u12 12) u48 48)⟩,⟨Z622,Z1600,Z2840,Z4028⟩,⟨Z925,(R u101 Z1892 101),(R u121 Z3137 121),(R Z4110 u36 36)⟩,⟨(R u85 Z1157 85),Z2276,Z3645,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,(R Z2380 u106 106),Z3826⟩,⟨Z455,Z1532,Z2676,Z3965⟩,⟨Z748,(R u37 (R u1 Z1672 1) 37),Z2901,Z4052⟩,⟨Z985,(R u37 Z1969 37),(R (R Z3232 u59 59) u64 64),Z4148⟩⟩,⟨⟨(R u1 Z104 1),(R u28 Z1289 28),Z2432,Z3880⟩,⟨Z541,Z1551,(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨Z815,(R (R Z1787 u36 36) u43 43),(R u121 Z2934 121),Z4071⟩,⟨(R u85 Z1065 85),Z2046,Z3300,(R u85 Z1065 85)⟩⟩,⟨⟨Z181,(R u28 Z1349 28),(R u121 Z2516 121),(R Z3918 u12 12)⟩,⟨Z592,Z1584,Z2802,Z4013⟩,⟨(R u85 (R u65 Z868 65) 85),Z1851,(R u121 Z3037 121),Z4092⟩,⟨(R u85 Z1109 85),(R (R u42 Z2142 42) u58 58),Z3517,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1449 21),Z2594,(R Z3935 u12 12)⟩,⟨(R Z665 u69 69),Z1608,Z2850,Z4034⟩,⟨Z929,(R u101 Z1898 101),Z3155,(R Z4125 u43 43)⟩,⟨(R u85 Z1167 85),(R u101 Z2313 101),Z3670,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1226,Z2402,Z3830⟩,⟨Z488,Z1538,Z2683,(R Z3972 u48 48)⟩,⟨Z753,(R u101 (R u65 Z1698 65) 101),Z2909,Z4057⟩,⟨(R u28 Z994 28),(R u101 Z1988 101),Z3253,Z4160⟩⟩,⟨⟨(R u65 Z126 65),Z1320,Z2471,Z3884⟩,⟨Z545,Z1560,Z2765,(R Z3998 u43 43)⟩,⟨Z821,Z1799,(R u121 Z2938 121),Z4075⟩,⟨(R u85 Z1073 85),Z2052,Z3310,(R u85 Z1073 85)⟩⟩,⟨⟨Z185,(R Z1388 u92 92),(R (R Z2563 u52 52) u58 58),(R Z3922 u12 12)⟩,⟨(R Z613 u108 108),Z1588,Z2811,Z4017⟩,⟨Z896,Z1867,(R u121 Z3041 121),Z4096⟩,⟨Z1128,Z2215,Z3570,Z1128⟩⟩,⟨⟨Z333,(R u85 Z1481 85),(R (R Z2619 u52 52) u59 59),Z3942⟩,⟨Z671,Z1640,Z2858,(R Z4038 u36 36)⟩,⟨Z936,(R u101 Z1932 101),(R (R Z3181 u58 58) u64 64),(R Z4129 u43 43)⟩,⟨Z1180,Z2325,Z3756,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1232,Z2414,Z3861⟩,⟨Z499,Z1542,Z2692,Z3983⟩,⟨Z779,(R u42 Z1729 42),(R u57 Z2924 57),Z4061⟩,⟨(R Z1037 u92 92),(R u101 Z1998 101),Z3261,(R Z1037 u92 92)⟩⟩,⟨⟨Z139,Z1334,Z2481,Z3902⟩,⟨Z550,Z1566,Z2791,Z4002⟩,⟨Z825,Z1811,(R u121 Z2942 121),(R Z4080 u36 36)⟩,⟨(R u21 Z1078 21),Z2060,Z3328,(R u21 Z1078 21)⟩⟩,⟨⟨Z190,(R Z1392 u92 92),Z2579,(R Z3926 u12 12)⟩,⟨(R (R Z617 u92 92) u108 108),Z1595,Z2823,Z4021⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z4102⟩,⟨(R u21 Z1140 21),(R Z2219 u108 108),Z3615,(R u21 Z1140 21)⟩⟩,⟨⟨Z402,Z1500,Z2639,Z3946⟩,⟨Z698,Z1648,(R (R Z2884 u52 52) u64 64),Z4043⟩,⟨Z969,(R u101 Z1936 101),Z3204,(R Z4134 u48 48)⟩,⟨Z1201,Z2358,Z3778,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1217,(R Z2376 u106 106),Z3786⟩,⟨(R u65 Z440 65),Z1527,Z2645,Z3962⟩,⟨Z721,(R Z1658 u92 92),Z2892,Z4049⟩,⟨Z980,Z1957,Z3209,(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),Z2426,Z3876⟩,⟨(R Z511 u106 106),Z1547,(R u37 (R u21 Z2720 21) 37),Z3988⟩,⟨Z810,(R Z1760 u106 106),(R u121 Z2931 121),(R Z4067 u36 36)⟩,⟨(R u85 Z1060 85),Z2042,Z3294,(R u85 Z1060 85)⟩⟩,⟨⟨Z178,(R Z1340 u92 92),(R Z2487 u108 108),Z3911⟩,⟨Z558,Z1580,Z2797,Z4008⟩,⟨(R u21 (R u1 Z847 1) 21),Z1847,(R u121 Z2979 121),Z4087⟩,⟨(R u85 Z1106 85),(R u44 (R u42 Z2119 42) 44),Z3467,(R u85 Z1106 85)⟩⟩,⟨⟨Z289,(R u60 (R u28 Z1409 28) 60),Z2591,(R Z3932 u12 12)⟩,⟨Z654,Z1603,Z2841,Z4029⟩,⟨Z926,(R u101 Z1894 101),(R u121 Z3138 121),(R Z4112 u36 36)⟩,⟨(R u85 Z1158 85),(R u101 Z2304 101),Z3649,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,(R Z2381 u106 106),Z3827⟩,⟨Z459,Z1533,Z2677,Z3966⟩,⟨Z749,(R u37 (R u1 Z1677 1) 37),Z2906,(R Z4053 u36 36)⟩,⟨Z988,(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),Z4150⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1290 28),Z2434,Z3881⟩,⟨Z542,Z1552,(R u101 (R u85 Z2746 85) 101),(R Z3993 u36 36)⟩,⟨Z816,Z1796,(R u121 Z2935 121),Z4072⟩,⟨(R u85 Z1066 85),Z2048,Z3304,(R u85 Z1066 85)⟩⟩,⟨⟨Z182,Z1384,Z2537,(R Z3919 u12 12)⟩,⟨Z593,Z1585,Z2803,Z4014⟩,⟨(R u85 (R u65 Z873 65) 85),Z1854,(R u121 Z3038 121),Z4093⟩,⟨(R u85 Z1110 85),Z2207,Z3521,(R u85 Z1110 85)⟩⟩,⟨⟨Z305,Z1470,(R (R Z2615 u52 52) u59 59),(R Z3936 u12 12)⟩,⟨(R Z666 u69 69),(R Z1630 u64 64),Z2853,Z4035⟩,⟨Z930,(R u101 Z1901 101),Z3158,(R Z4126 u43 43)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3710,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1227,Z2409,Z3833⟩,⟨Z491,Z1539,Z2685,Z3979⟩,⟨Z756,(R u101 (R u65 Z1703 65) 101),Z2910,Z4058⟩,⟨(R u28 Z1000 28),(R u101 Z1995 101),Z3258,Z4161⟩⟩,⟨⟨(R u65 Z128 65),Z1331,Z2475,Z3886⟩,⟨Z546,Z1561,Z2766,(R Z3999 u48 48)⟩,⟨Z822,Z1800,(R u121 Z2939 121),Z4077⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2054,(R Z3316 u124 124),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z186,(R Z1389 u92 92),(R (R Z2565 u52 52) u58 58),(R Z3923 u12 12)⟩,⟨(R (R Z614 u92 92) u108 108),Z1589,Z2812,Z4018⟩,⟨Z901,(R Z1868 u108 108),Z3105,Z4099⟩,⟨Z1129,Z2216,Z3589,Z1129⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1487 85),Z2627,Z3943⟩,⟨Z694,Z1641,Z2859,(R Z4040 u43 43)⟩,⟨Z956,(R u101 Z1933 101),(R Z3183 u58 58),(R Z4131 u43 43)⟩,⟨Z1182,Z2329,Z3763,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1248 57),Z2415,Z3866⟩,⟨Z502,Z1543,(R Z2694 u124 124),Z3984⟩,⟨Z780,Z1750,(R u57 Z2925 57),Z4063⟩,⟨(R Z1039 u92 92),(R u101 Z2000 101),Z3262,(R Z1039 u92 92)⟩⟩,⟨⟨Z172,(R Z1335 u92 92),(R Z2482 u108 108),Z3903⟩,⟨Z551,Z1569,Z2792,Z4003⟩,⟨Z826,Z1813,(R u121 Z2943 121),(R Z4083 u43 43)⟩,⟨(R u21 Z1080 21),Z2061,Z3331,(R u21 Z1080 21)⟩⟩,⟨⟨Z247,(R u60 (R u28 Z1398 28) 60),Z2583,(R Z3927 u12 12)⟩,⟨Z618,Z1596,Z2824,(R Z4022 u36 36)⟩,⟨Z922,(R u101 Z1889 101),(R u57 Z3117 57),(R (R Z4104 u36 36) u43 43)⟩,⟨(R u21 Z1142 21),(R Z2220 u108 108),Z3617,(R u21 Z1142 21)⟩⟩,⟨⟨Z403,Z1513,Z2641,Z3947⟩,⟨Z700,(R Z1653 u92 92),(R (R Z2885 u52 52) u64 64),Z4044⟩,⟨Z970,(R u101 Z1937 101),Z3205,(R Z4135 u48 48)⟩,⟨Z1202,Z2359,Z3780,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1219,(R Z2377 u106 106),Z3787⟩,⟨(R u65 Z441 65),Z1529,Z2646,Z3963⟩,⟨Z724,Z1659,Z2897,Z4050⟩,⟨Z982,(R u37 Z1959 37),Z3210,Z4143⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),Z2427,Z3877⟩,⟨Z512,Z1549,(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨Z812,(R Z1763 u106 106),(R u121 Z2932 121),(R Z4069 u43 43)⟩,⟨(R u85 Z1061 85),Z2043,Z3298,(R u85 Z1061 85)⟩⟩,⟨⟨Z179,Z1341,Z2488,Z3916⟩,⟨Z559,Z1582,Z2798,Z4009⟩,⟨(R u21 (R u1 Z849 1) 21),Z1848,(R u121 Z2981 121),Z4088⟩,⟨(R u85 Z1107 85),(R u44 (R u42 Z2128 42) 44),Z3488,(R u85 Z1107 85)⟩⟩,⟨⟨Z292,(R u60 (R u28 Z1412 28) 60),Z2592,(R Z3933 u12 12)⟩,⟨Z657,Z1605,Z2842,Z4032⟩,⟨Z927,(R u101 Z1895 101),(R u121 Z3143 121),(R Z4113 u36 36)⟩,⟨(R u85 Z1159 85),(R u101 Z2307 101),Z3665,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2382,Z3828⟩,⟨(R u42 Z478 42),Z1536,Z2679,Z3968⟩,⟨Z751,(R u37 (R u1 Z1678 1) 37),Z2907,(R Z4055 u43 43)⟩,⟨Z989,(R u101 Z1986 101),(R (R Z3234 u59 59) u64 64),Z4155⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1299 28),Z2465,Z3882⟩,⟨Z543,Z1553,Z2753,(R Z3994 u36 36)⟩,⟨Z819,Z1797,(R u121 Z2936 121),Z4073⟩,⟨(R u85 Z1068 85),Z2049,Z3305,(R u85 Z1068 85)⟩⟩,⟨⟨Z183,Z1385,Z2551,(R Z3920 u12 12)⟩,⟨Z602,Z1586,Z2804,Z4015⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1865 u108 108),(R u121 Z3039 121),Z4094⟩,⟨(R u85 Z1111 85),Z2213,Z3524,(R u85 Z1111 85)⟩⟩,⟨⟨Z308,(R u85 Z1475 85),(R (R Z2616 u52 52) u59 59),(R Z3938 u12 12)⟩,⟨(R Z668 u69 69),Z1635,Z2855,Z4036⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),(R Z4127 u43 43)⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3712,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,Z1228,Z2411,Z3835⟩,⟨Z496,Z1540,Z2686,Z3981⟩,⟨Z757,(R u101 (R u65 Z1704 65) 101),Z2911,Z4059⟩,⟨Z1031,(R u101 Z1996 101),Z3259,Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1332,Z2476,(R Z3895 u12 12)⟩,⟨Z547,Z1562,Z2771,(R Z4000 u48 48)⟩,⟨Z823,Z1801,(R u121 Z2940 121),Z4078⟩,⟨Z1076,Z2055,Z3321,Z1076⟩⟩,⟨⟨Z187,(R Z1390 u92 92),(R (R Z2567 u52 52) u58 58),(R Z3924 u12 12)⟩,⟨(R (R Z615 u92 92) u108 108),Z1591,Z2813,Z4019⟩,⟨Z904,(R Z1869 u108 108),(R u57 Z3106 57),Z4100⟩,⟨(R u21 Z1131 21),(R Z2217 u108 108),Z3591,(R u21 Z1131 21)⟩⟩,⟨⟨Z400,(R u85 Z1488 85),Z2630,Z3944⟩,⟨Z695,Z1642,(R (R Z2880 u52 52) u64 64),(R Z4041 u48 48)⟩,⟨Z957,(R u101 Z1934 101),(R (R Z3184 u58 58) u64 64),(R Z4132 u43 43)⟩,⟨Z1192,(R u42 Z2335 42),Z3775,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1265 121),Z2416,Z3873⟩,⟨(R Z507 u106 106),Z1544,(R Z2695 u124 124),Z3985⟩,⟨Z791,Z1751,(R u57 Z2926 57),Z4064⟩,⟨(R Z1040 u92 92),Z2011,Z3263,(R Z1040 u92 92)⟩⟩,⟨⟨Z175,(R Z1336 u92 92),(R Z2483 u108 108),(R Z3908 u43 43)⟩,⟨Z554,Z1571,Z2793,Z4004⟩,⟨Z830,Z1814,(R u121 Z2944 121),(R Z4084 u43 43)⟩,⟨(R u21 Z1082 21),Z2064,Z3339,(R u21 Z1082 21)⟩⟩,⟨⟨Z261,(R u60 (R u28 Z1401 28) 60),Z2588,(R (R Z3928 u12 12) u36 36)⟩,⟨Z619,Z1597,Z2837,(R Z4024 u43 43)⟩,⟨Z923,(R u101 Z1890 101),(R u57 Z3118 57),(R (R Z4105 u36 36) u48 48)⟩,⟨(R u21 Z1144 21),(R Z2221 u108 108),Z3619,(R u21 Z1144 21)⟩⟩,⟨⟨Z405,Z1516,Z2642,Z3948⟩,⟨Z702,(R Z1654 u92 92),Z2886,Z4045⟩,⟨Z971,(R u101 Z1938 101),Z3206,(R Z4136 u48 48)⟩,⟨Z1213,Z2369,Z3782,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
