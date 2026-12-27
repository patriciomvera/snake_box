import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2527208 : Store4 := (node (node (node (node (node (lf 57349) (lf 123708011454621) (lf 7449731087) (lf 3309863)) (node (lf 92919001391241) (lf 7449468967) (lf 123709890977949) (lf 3342691)) (node (lf 47830433718279) (lf 68723839311931) (lf 130857387475110) (lf 117658213859356)) (node (lf 86322065875085) (lf 680003) (lf 8523833403) (lf 12885884992))) (node (node (lf 2483101701) (lf 88255274378863047984037892) (lf 62128917192777) (lf 3506487)) (node (lf 113809185431687) (lf 35737416572945) (lf 69825364451415) (lf 3375481)) (node (lf 100615582834823) (lf 35738356244535) (lf 6778593321) (lf 126454441230366)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 140203706269886) (lf 17047249022))) (node (node (lf 2617434119) (lf 127005875298439) (lf 1810629) (lf 3227975)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 140202699612375) (lf 3408255)) (node (lf 1261025489527685140) (lf 96114251527134608856825886) (lf 68726792429613) (lf 17046986878)) (node (lf 35736342749209) (lf 936859236700815496) (lf 3514795) (lf 14362312790))) (node (node (lf 13745036271621) (lf 4094042157) (lf 6376087635) (lf 3408215)) (node (lf 29139004465157) (lf 106115288719529) (lf 141302345474257) (lf 9664659472)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 62129856946257) (lf 117659958689846)) (node (lf 87046201075363972919820304) (lf 7315529805) (lf 3490073) (lf 15435956326)))) (node (node (node (lf 9518817198302440767492) (lf 7084274890716363292816) (lf 16040730831) (lf 3260715)) (node (lf 1155085) (lf 12819243183) (lf 123709890863261) (lf 3244397)) (node (lf 47832446984211) (lf 35738221977629) (lf 6913040425) (lf 10469859356)) (node (lf 103914386137229) (lf 13758963909) (lf 1711436586065559612) (lf 13423370312))) (node (node (lf 4630683653) (lf 30239724216359) (lf 123709085573321) (lf 3244351)) (node (lf 113811198828687) (lf 106114751783081) (lf 52232641437727) (lf 3506553)) (node (lf 118208171532435) (lf 35738356211743) (lf 8120770601) (lf 10604216350)) (node (lf 105014031999119) (lf 127007083520135) (lf 17248813248) (lf 126457259802696))) (node (node (lf 10134560903) (lf 828755251310133384) (lf 1540282755446358038) (lf 3162443)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 122609976598687) (lf 85771570872336)) (node (lf 101715094462613) (lf 140200686117051) (lf 69826572574823) (lf 123156577386536)) (node (lf 53330676293663) (lf 647245) (lf 3293455) (lf 15033262176))) (node (node (lf 84122371432583) (lf 7315365933) (lf 122060556427418) (lf 3359067)) (node (lf 10537312403) (lf 105565532897448) (lf 1153045214564941984) (lf 105563317338136)) (node (lf 120407194837147) (lf 1441187619047702576) (lf 7583965233) (lf 12214689846)) (node (lf 123705863954589) (lf 14027432077) (lf 3490077) (lf 1925232)))) (node (node (node (lf 1597573) (lf 1351843) (lf 13893165199) (lf 3375413)) (node (lf 112709673787525) (lf 12819226767) (lf 69825498701915) (lf 3342703)) (node (lf 84022336846697872777953286) (lf 68723839311901) (lf 8121016393) (lf 139648446742556)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1720444884832075838) (lf 819267))) (node (node (lf 13221601413) (lf 56628540137479) (lf 114912724066449) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 97318390276241) (lf 140202833862875) (lf 3375485)) (node (lf 118209782210711) (lf 69823350956063) (lf 876643) (lf 14362632278)) (node (lf 8191075032088930599054) (lf 8486430125394151096454) (lf 3227907) (lf 13422788680))) (node (node (lf 13355835527) (lf 876591) (lf 122060220711062) (lf 3293515)) (node (lf 10403094675) (lf 1396149973036711958) (lf 1843297) (lf 105562780467216)) (node (lf 828750302635278484) (lf 106115691307167) (lf 69826438291503) (lf 11275272232)) (node (lf 35736342732817) (lf 1679555) (lf 3178773) (lf 15435874404))) (node (node (lf 110511187370119) (lf 11611185293) (lf 68725718605853) (lf 3318163)) (node (lf 10537312389) (lf 94905178124558541550665754) (lf 106993846205060452603936802) (lf 10201464856)) (node (lf 981886983818403986) (lf 1441187618913386528) (lf 811059) (lf 139650191573046)) (node (lf 106113677910161) (lf 1695823) (lf 3293473) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 55528894308389) (lf 53331750412361) (lf 3522869)) (node (lf 918828891648401540) (lf 35737416622097) (lf 53332690001951) (lf 3539313)) (node (lf 118207768879251) (lf 106115557187741) (lf 7584129097) (lf 109961766567966)) (node (lf 52231030448159) (lf 56630687948871) (lf 140754603065566) (lf 917571))) (node (node (lf 1543577607) (lf 100616656707719) (lf 941365585509941392) (lf 3473729)) (node (lf 97316510998665) (lf 864788446912544912) (lf 123710025162911) (lf 3506557)) (node (lf 1253401) (lf 69823216672815) (lf 68727060930661) (lf 917539)) (node (lf 1318945) (lf 110514274869385) (lf 3326211) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 1532079) (lf 122060220711062) (lf 3162451)) (node (lf 29138736029715) (lf 104465954168998) (lf 1585320401457348640) (lf 123154966773776)) (node (lf 1269787) (lf 140200551866551) (lf 140203773255855) (lf 983092)) (node (lf 53328528744465) (lf 1794243) (lf 3277079) (lf 983140))) (node (node (lf 110510650499205) (lf 4228259887) (lf 68725718491165) (lf 3490145)) (node (lf 47830433718291) (lf 104466222637210) (lf 1892455) (lf 100066027552796)) (node (lf 51129505521685) (lf 9445602264933595480224) (lf 8523849851) (lf 12885721152)) (node (lf 106113677893785) (lf 6375989319) (lf 3309861) (lf 1015928))))) (node (node (node (node (lf 155653) (lf 106113677861009) (lf 100949364644900102929432590) (lf 3162411)) (node (lf 110511187435657) (lf 4228243471) (lf 14832853149) (lf 3391845)) (node (lf 47832447000599) (lf 33539064504349) (lf 15503769766) (lf 123155772080156)) (node (lf 103914386186381) (lf 811075) (lf 68726792364093) (lf 12885917760))) (node (node (lf 4630585349) (lf 95119098552453) (lf 53331750363153) (lf 3522871)) (node (lf 96217938927759) (lf 62126769446953) (lf 52232909938719) (lf 3408249)) (node (lf 118207768879239) (lf 35738356244511) (lf 8121098313) (lf 10604077086)) (node (lf 86441664369572614550798350) (lf 127007486189767) (lf 141304358772929) (lf 117661166649416))) (node (node (lf 4764917767) (lf 26940786663461) (lf 14765555860) (lf 3293511)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 122610245099679) (lf 3441023)) (node (lf 1261021641035644936) (lf 96114251522628260181950494) (lf 110016382146554406048989228) (lf 100066832859176)) (node (lf 53328528793625) (lf 110514207752328) (lf 3547567) (lf 139652339056726))) (node (node (lf 40133315338245) (lf 7315267629) (lf 104576584825608357357961242) (lf 3424599)) (node (lf 10182728842672787832836) (lf 106115288719513) (lf 141302345474209) (lf 9664692240)) (node (lf 10404369013426366930962) (lf 140200551768223) (lf 62129856946225) (lf 123157516910646)) (node (lf 88521357631641) (lf 7315628109) (lf 3522841) (lf 15436021862)))) (node (node (node (lf 1106053) (lf 303139) (lf 14027448463) (lf 3309867)) (node (lf 15944059559941) (lf 11879702671) (lf 14832738461) (lf 3309933)) (node (lf 47830836371463) (lf 68723839311925) (lf 8121098343) (lf 10469900316)) (node (lf 121506572181645) (lf 13490495621) (lf 1711436585126035516) (lf 14362001475))) (node (node (lf 4630814725) (lf 30239321546759) (lf 114912858284177) (lf 3277119)) (node (lf 927837191354310790) (lf 97318524493969) (lf 69825364418591) (lf 3539321)) (node (lf 118209782145171) (lf 69823350956087) (lf 13282160192310947151912) (lf 139648580960286)) (node (lf 122606218043535) (lf 127008023109831) (lf 3162371) (lf 13422649416))) (node (node (lf 11208302727) (lf 828759099802173576) (lf 1540278906820018198) (lf 3195211)) (node (lf 1543675923) (lf 1387141674136010772) (lf 140202699579551) (lf 86871082516496)) (node (lf 88520954929289) (lf 106115691372719) (lf 69826572574799) (lf 11275108392)) (node (lf 18143888220177) (lf 745551) (lf 3457297) (lf 15033303136))) (node (node (lf 92918464454791) (lf 11879686309) (lf 1810525) (lf 3178845)) (node (lf 86321931657349) (lf 105565532897432) (lf 9445746397716005126304) (lf 109961363914776)) (node (lf 120407060603027) (lf 1441187619047702560) (lf 13577312605488510795824) (lf 12214730806)) (node (lf 88521357598865) (lf 13758931085) (lf 3522845) (lf 983147)))) (node (node (node (lf 1204359) (lf 1368227) (lf 16040845519) (lf 3391797)) (node (lf 95118293082253) (lf 16040583343) (lf 53332690034719) (lf 3375473)) (node (lf 84023517546408279781031942) (lf 33538661785629) (lf 8121016361) (lf 100066161770526)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 1720444884831944766) (lf 1597540))) (node (node (lf 11074183301) (lf 88859811084653856798556166) (lf 123709085556881) (lf 3375425)) (node (lf 82209907429036952849072136) (lf 106114751766673) (lf 123710025195679) (lf 3391869)) (node (lf 118209782145159) (lf 69823216705591) (lf 1007723) (lf 15033720928)) (node (lf 8191210140627843104918) (lf 1646665) (lf 3252619) (lf 139651399532616))) (node (node (lf 11208417415) (lf 10994736881380318609442) (lf 14899929238) (lf 3342667)) (node (lf 10403111059) (lf 1396146124410372118) (lf 53332690051105) (lf 13087408144)) (node (lf 828746454143238280) (lf 140200686117039) (lf 110620845065368920025317422) (lf 819252)) (node (lf 53328528777233) (lf 1794253) (lf 3227925) (lf 876644))) (node (node (lf 110512261111943) (lf 15906349229) (lf 68725987057741) (lf 3375457)) (node (lf 702645114753925252) (lf 12819341499) (lf 6778806309) (lf 10201530392)) (node (lf 981886983952621714) (lf 141300197744817) (lf 679987) (lf 109964048269376)) (node (lf 123705863954577) (lf 5436465223) (lf 3178789) (lf 983152)))) (node (node (node (lf 1089541) (lf 29140078338053) (lf 62128917192783) (lf 3359031)) (node (lf 25840603766799) (lf 62126769446959) (lf 69825498701903) (lf 3359091)) (node (lf 87421443301511) (lf 106115557073053) (lf 7584129065) (lf 117658348077086)) (node (lf 52228882882575) (lf 47834057990151) (lf 140754603065534) (lf 1597552))) (node (node (lf 2617319431) (lf 127005875314855) (lf 6107619411) (lf 3506497)) (node (lf 114908697043081) (lf 3691421747) (lf 140202833862863) (lf 3539325)) (node (lf 18143619768341) (lf 69823216672799) (lf 68727060930637) (lf 1335408)) (node (lf 18144022470681) (lf 114912455598217) (lf 3350935) (lf 14362173526))) (node (node (lf 1122313) (lf 1053944579064430754) (lf 1794139) (lf 3227987)) (node (lf 29139004465171) (lf 104465954168982) (lf 12986944728738600452128) (lf 9664495632)) (node (lf 32437673631771) (lf 140200551866527) (lf 1076488969238724782) (lf 105565330604086)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 3375385) (lf 1015908))) (node (node (lf 92919001325701) (lf 7449485359) (lf 12839366271999406604316) (lf 3514795)) (node (lf 30238650343447) (lf 1548349) (lf 61029808136231) (lf 105563585773596)) (node (lf 51131384602653) (lf 9445602264933327044768) (lf 8389615707) (lf 126456722931776)) (node (lf 123705863938201) (lf 7449731143) (lf 3326245) (lf 17046683768))))) (node (node (node (node (lf 155655) (lf 123705863905425) (lf 14027448519) (lf 3195179)) (node (lf 110512261177481) (lf 7449600047) (lf 15101305037) (lf 3228009)) (node (lf 30238650327059) (lf 68723570860085) (lf 7584145509) (lf 10469802012)) (node (lf 121506572230797) (lf 1614019) (lf 1711436586065690716) (lf 139650862661696))) (node (node (lf 2483134469) (lf 94569074278532) (lf 62128917192721) (lf 3522875)) (node (lf 113810124972175) (lf 62126769446929) (lf 69825364451359) (lf 3424633)) (node (lf 118209782161559) (lf 69823350956091) (lf 8121098281) (lf 10604118046)) (node (lf 86441664369572614550765582) (lf 127008023060679) (lf 17249059040) (lf 123158724870216))) (node (node (lf 4765048839) (lf 828759099802173604) (lf 1761367) (lf 3342663)) (node (lf 7674638256168252850316) (lf 1387141674136125476) (lf 140202699612319) (lf 3506559)) (node (lf 1261025489527685128) (lf 106115691405495) (lf 130307833036972) (lf 105564391079976)) (node (lf 35736342749201) (lf 114362699792520) (lf 3383707) (lf 15033204832))) (node (node (lf 40133852209157) (lf 4094009381) (lf 14967087323) (lf 3490135)) (node (lf 86321931657363) (lf 101717107875993) (lf 1153045214564942032) (lf 92369177608216)) (node (lf 87421711769747) (lf 9371806279240076607646) (lf 7584210993) (lf 12214632502)) (node (lf 88521357631633) (lf 14027432133) (lf 3195163) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 319523) (lf 14966972615) (lf 3326251)) (node (lf 86321394720901) (lf 16040468655) (lf 1826911) (lf 3211631)) (node (lf 47832447049751) (lf 35738221912093) (lf 7584145481) (lf 10469965852)) (node (lf 6936696433977169445004) (lf 13758931077) (lf 2089087) (lf 15033172035))) (node (node (lf 10000343173) (lf 56628540153895) (lf 123709085573265) (lf 3309887)) (node (lf 1187857) (lf 106114751783057) (lf 69825364353055) (lf 3187075)) (node (lf 100615985488007) (lf 35738356146207) (lf 893035) (lf 12215148598)) (node (lf 122608365592727) (lf 118211393151111) (lf 3187075) (lf 13422690376))) (node (node (lf 13355786375) (lf 828759099802157192) (lf 1540282755446259734) (lf 3244363)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 140202699514015) (lf 10939924496)) (node (lf 6789122479188201341064) (lf 106115691372703) (lf 69826572574767) (lf 126455112319016)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 3522833) (lf 15033368672))) (node (node (lf 110510650499207) (lf 12685025453) (lf 68725987057755) (lf 3293533)) (node (lf 10537345173) (lf 4228358203) (lf 1153045214564843680) (lf 117657945423896)) (node (lf 102815008776339) (lf 11806208975238779502624) (lf 1007699) (lf 12214796342)) (node (lf 106113677910169) (lf 15906480269) (lf 3359007) (lf 1925240)))) (node (node (node (lf 1597575) (lf 1351717) (lf 8781650092566125265038) (lf 3424565)) (node (lf 112710479126669) (lf 8781505959783715618958) (lf 53332690001999) (lf 3408241)) (node (lf 87421443301523) (lf 68723570810925) (lf 6912811049) (lf 105563719991326)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 1720444884026638398) (lf 15435874371))) (node (node (lf 13221798021) (lf 100617059377319) (lf 123709085524113) (lf 3408193)) (node (lf 114908697059469) (lf 106114751733905) (lf 123710025162959) (lf 3416479)) (node (lf 7895918115861830975622) (lf 69823216705567) (lf 1941739) (lf 819235)) (node (lf 8191210140627843104910) (lf 12101424440460528091144) (lf 3260675) (lf 123159664394326))) (node (node (lf 13355901063) (lf 1433773) (lf 14430027926) (lf 3359055)) (node (lf 84672462880915) (lf 1396149973036613654) (lf 53332555735073) (lf 109960827043856)) (node (lf 828750302635278472) (lf 140200686117023) (lf 140203773452495) (lf 876596)) (node (lf 53330676293661) (lf 1695939) (lf 3293461) (lf 1925220))) (node (node (lf 84122371432581) (lf 15906218125) (lf 53332555702301) (lf 3408225)) (node (lf 1237015) (lf 12685107355) (lf 7315693605) (lf 86871887822876)) (node (lf 1286173) (lf 7121298999747529801888) (lf 1666398938913718322) (lf 117660629778496)) (node (lf 123708011454623) (lf 6376005711) (lf 3195173) (lf 1015920)))) (node (node (node (lf 872488965) (lf 55528894341157) (lf 62128917192781) (lf 3408183)) (node (lf 9961593105864873598982) (lf 35737416605713) (lf 53332689936415) (lf 3391859)) (node (lf 100615985504407) (lf 105565801365676) (lf 8121000009) (lf 123155906297886)) (node (lf 86440483642843358226989070) (lf 56630687883271) (lf 140754602934462) (lf 983107))) (node (node (lf 4764803079) (lf 127004935774343) (lf 5839151123) (lf 3522881)) (node (lf 114910844559501) (lf 3959857203) (lf 123710025097375) (lf 3359103)) (node (lf 10330320810210796666888) (lf 69823216607263) (lf 68727060930605) (lf 983075)) (node (lf 35736342749213) (lf 114362699792580) (lf 3416479) (lf 14362214486))) (node (node (lf 13745036271623) (lf 1417261) (lf 6376104027) (lf 3277139)) (node (lf 29139004497941) (lf 101167352037526) (lf 1585320401457250336) (lf 126453501706256)) (node (lf 50029859676187) (lf 105015642808479) (lf 1144045712696787118) (lf 13087719478)) (node (lf 53330676293649) (lf 1679437) (lf 3408153) (lf 17046683748))) (node (node (lf 110511187370117) (lf 4228243495) (lf 12839492372788972978204) (lf 3539297)) (node (lf 47830836387863) (lf 35738222026805) (lf 15973802182) (lf 10469531676)) (node (lf 85835946946058649289785356) (lf 9445602263833815416992) (lf 8389615675) (lf 12885778496)) (node (lf 106113677893777) (lf 5302181903) (lf 3211559) (lf 17046683772))))) (node (node (node (node (lf 548871) (lf 123708011454617) (lf 14966989007) (lf 3244331)) (node (lf 110512261243017) (lf 11879702695) (lf 15101304989) (lf 3178861)) (node (lf 47830836371475) (lf 35738221977645) (lf 8121016421) (lf 126454307012636)) (node (lf 88521223348365) (lf 1630403) (lf 1711436586065690684) (lf 13422362691))) (node (node (lf 2483200005) (lf 1368103) (lf 101553901283135817486237712) (lf 3211583)) (node (lf 113810124955783) (lf 91882494582086001678942224) (lf 69825364418639) (lf 3449251)) (node (lf 100615985488019) (lf 35738356211759) (lf 7583899689) (lf 10604183582)) (node (lf 105014032031895) (lf 118210990497927) (lf 17249059008) (lf 13422592072))) (node (node (lf 9597689991) (lf 792726454291169416) (lf 1540282755446358086) (lf 3490121)) (node (lf 7674638256168252850312) (lf 1387141674136125460) (lf 140202699579599) (lf 3539327)) (node (lf 1261025489527668744) (lf 106115691405471) (lf 1957999) (lf 109962437656616)) (node (lf 53328528793617) (lf 114362699776136) (lf 3178761) (lf 126458870415456))) (node (node (lf 79791760605864921497911300) (lf 7315234853) (lf 14967070875) (lf 3539287)) (node (lf 10268876947) (lf 106115288604825) (lf 1013431976714698912) (lf 100065759117336)) (node (lf 102815008792731) (lf 1581121) (lf 7584194609) (lf 126456051843126)) (node (lf 106113677910173) (lf 14832771277) (lf 3244315) (lf 917611)))) (node (node (node (lf 1335429) (lf 811043) (lf 16040714439) (lf 3211569)) (node (lf 95117487743109) (lf 12819226791) (lf 53332690034775) (lf 3285391)) (node (lf 47832446984199) (lf 68723839311917) (lf 7584145449) (lf 10469998620)) (node (lf 8117288054694580748428) (lf 918844288368394372) (lf 1720444884832075870) (lf 15033983072))) (node (node (lf 10000375941) (lf 56628540203047) (lf 123709085556937) (lf 3326271)) (node (lf 82209907429028706310520840) (lf 106114751766697) (lf 123710025195735) (lf 3219847)) (node (lf 118208171532423) (lf 69823350956079) (lf 909419) (lf 13423108168)) (node (lf 7010483411371519295630) (lf 127008023044231) (lf 3195139) (lf 13422755912))) (node (node (lf 10134610055) (lf 385069) (lf 14899929286) (lf 3260747)) (node (lf 10134659219) (lf 1396149973036711974) (lf 9371954918371161194702) (lf 100065222246416)) (node (lf 720660063086346376) (lf 140200686117047) (lf 69826438291535) (lf 11275206696)) (node (lf 53328528777241) (lf 1695949) (lf 3490067) (lf 139653010145376))) (node (node (lf 92919001325703) (lf 12684992677) (lf 53332555816989) (lf 3342685)) (node (lf 10268876933) (lf 4228341787) (lf 1153045214430625952) (lf 10201366552)) (node (lf 120407194820755) (lf 1441187619047604256) (lf 1007667) (lf 12214829110)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 3522847) (lf 1015915)))) (node (node (node (lf 1597587) (lf 29140078370853) (lf 1712209) (lf 3506485)) (node (lf 112710479093893) (lf 1450033) (lf 69825498701911) (lf 3482023)) (node (lf 100615582834835) (lf 68723570810909) (lf 8121098341) (lf 10603749406)) (node (lf 1302559) (lf 47833655336967) (lf 141304358887615) (lf 876611))) (node (node (lf 1105927) (lf 127005338443943) (lf 1008921229322191048) (lf 3440961)) (node (lf 114910844559503) (lf 797232803100295312) (lf 140202833862871) (lf 3441021)) (node (lf 7896026205551422750854) (lf 34638307647519) (lf 1958123) (lf 1335396)) (node (lf 8191210140627843072142) (lf 114912455614661) (lf 3293443) (lf 14362116182))) (node (node (lf 13356032135) (lf 1532077) (lf 122060220711062) (lf 3178833)) (node (lf 1220629) (lf 855785096552431766) (lf 1585320401457348688) (lf 117657408552976)) (node (lf 828750302635262088) (lf 105015911309471) (lf 140203773452463) (lf 917556)) (node (lf 35736342700049) (lf 1794255) (lf 3211543) (lf 917604))) (node (node (lf 92918464454789) (lf 3288719399) (lf 68725987057693) (lf 3440993)) (node (lf 30238247673875) (lf 12819325083) (lf 13134568224772871192612) (lf 10469408796)) (node (lf 51129237069845) (lf 9445602264933595545760) (lf 3080313) (lf 123158187999296)) (node (lf 88521223381137) (lf 7449747535) (lf 3227941) (lf 17046683760)))) (node (node (node (lf 1409359877) (lf 55528894275589) (lf 53331750395921) (lf 3424567)) (node (lf 87420906365063) (lf 62126769446957) (lf 69825498701855) (lf 3252619)) (node (lf 118208171548823) (lf 1564735) (lf 8120999977) (lf 10604019742)) (node (lf 86441664234464075638292494) (lf 98531217785703672605851654) (lf 1153061708313116862) (lf 1597560))) (node (node (lf 1543626759) (lf 127005338427527) (lf 12470404365078690807826) (lf 3547567)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 140202833862815) (lf 3383707)) (node (lf 10330320810210796666888) (lf 96111964126363120197550110) (lf 68726792429645) (lf 1335416)) (node (lf 53328528793629) (lf 936859236700815496) (lf 3449251) (lf 14362280022))) (node (node (lf 40133852209159) (lf 3288703013) (lf 6241869907) (lf 3359063)) (node (lf 29138736029701) (lf 104465886920854) (lf 1585320401323032608) (lf 9664593936)) (node (lf 10404224882845128286226) (lf 140200551833775) (lf 7584211053) (lf 109963377180726)) (node (lf 87045020344130017658339344) (lf 6241787981) (lf 3424537) (lf 15435915366))) (node (node (lf 110512261111941) (lf 3154436111) (lf 15101305051) (lf 3162467)) (node (lf 30238247673863) (lf 35738222026781) (lf 15973802150) (lf 109961632350236)) (node (lf 85837127663781805736230924) (lf 581699) (lf 8523833435) (lf 12885819456)) (node (lf 123705863938193) (lf 7449862223) (lf 3227943) (lf 123705863938193))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ffe0de832906d5 0x19de2ef86a70ced 0xcec400c5790b25 0x9bc138818c9007) (w 0xd241a9825a84df 0xd262b6859284e3 0x12f40db80550829 0x964144828d02e6)) (q (w 0xd4e2d184ee84b3 0x1132341c6b50d05 0x5142ed85c50cbe 0x1132403c499100b) (w 0x131c22748098932 0x203635f865e9017 0x176c407c6bf0c35 0x204615d814105a2))) (q (q (w 0x1aca409c49f1005 0x205e33a88158d6a 0x164240cc4d90b0a 0xbd40b9481b8a92) (w 0xb4240ec18f032a 0x1b0c31085930ade 0x198c33285bf0b82 0x207e2b984488b7f)) (q (w 0x434410c2bb05a1 0x209608f84529047 0x1ac4413c6bf0d79 0x12ac2c485931053) (w 0x374163482b8af2 0x202607e8808905b 0xd1e1a3835104b5 0xb9c417c1ed02a9)))) (q (q (q (w 0x1af435f86a09063 0x1ad431a48338aee 0x20de357864a906b 0x20e63c082e70ea1) (w 0x55410381ed0e39 0x1afc339483b85ce 0x137441fc6bd107b 0x171434d85749083)) (q (w 0x210e2d184e88d37 0x1dda30ac6a70c29 0x1c523a4c7491076 0x5543a4820703de) (w 0x20ee40786108e93 0x1d6a422c36105b5 0x1d0a423c74505ca 0x1d0e42382e305ce))) (q (q (w 0x1b9c37282e10dd1 0x20f432f46e58e86 0x19e633d86788cbf 0x1d0e26e86e98c76) (w 0x115241ec8350c25 0x20e43794847874a 0x212e25c84529093 0x111c426c56d0b1d)) (q (w 0x115e1d38456909f 0xcac2c948518996 0x215635f863290a7 0x1bea2f2c6af0bc9) (w 0x215e0aa882f03c6 0x1c5442cc1f90de9 0x44242bc15510ae 0x203c31941118bae))))) (q (q (q (q (w 0x216e0f181ae8baf 0x110a42ec2af04b5 0xaec164485f8712 0x17062e085e890c3) (w 0xf3430586710ca1 0x100442745e984a6 0xe9c00c43fd87fa 0x94c2dd860c8803)) (q (w 0x184c35a86a28c1b 0x2184431c577109f 0x2096265882490cb 0x219e1e183e50789) (w 0x62434c6b50c25 0x185a3cfc73f0f3e 0x3a4221486b8cf6 0x1bba436c3890916))) (q (q (w 0x96a437c6f10a2e 0x215435e435986b2 0xdc242ac36f0d7b 0xe1c2004871907a) (w 0x84410982488803 0x21d635386a490e7 0x7ec0a748778c6e 0x21ee25c845090f3)) (q (w 0x94a43ec57f0b25 0x8ec16e460b8c16 0x5ae0b5846890ff 0x5fa440c3490891) (w 0xb74396417f88ee 0xe8c3d148838426 0x175c1b548858756 0x171430d82d2910f)))) (q (q (q (w 0x185630a86b68b8b 0x162230dc6a70d6d 0x21c416548898c2a 0x1622445c2190546) (w 0x122c42f488d88ee 0x224641e82c6911f 0x136a449c083029d 0x16c1e3489583a6)) (q (w 0x22660418154912f 0xb3a44dc32b059d 0x1aca44ec32b110e 0x227e1b58835906a) (w 0x133a450c0eb02ad 0x6bc206846788ce 0x20dc34644cf836e 0x198a41bc553079a))) (q (q (w 0x1a9c30f46638d4e 0x1a7c2d8461f8d86 0x1622451c0090c0e 0x1622359c5bd0d66) (w 0x229e26f88a5902e 0x111a454c2bb0589 0xaec16748ab892e 0x20fe41f8592915b)) (q (w 0x135a2dcc5bb0b71 0x204c24f86c50cf2 0x199633d86648b77 0xcac45646c58c42) (w 0x22c62bc8588915f 0x1622459c81709bd 0x20f41b5489f913e 0x137a45bc2c7116b)))))) (q (q (q (q (q (w 0x229426c48b98842 0x22ee32f84d8914b 0xdc445ec8350b0d 0x1b1416948bf8616) (w 0x1b1608182bb089a 0x201a460c53d0b0d 0x20542ee480781fa 0x191e33d86469187)) (q (w 0x178a462c5630b0d 0xc6c1a345e38b86 0x231e0f3837d06f6 0x22464c42509b9) (w 0x6ca2d8c5b30b62 0x14e43d645b382ce 0x170c31148cb8f4e 0x64e0b381928c47))) (q (q (w 0x94a2e1c5c30c31 0x181c12946199146 0x228e2b685848c0f 0x1d1e3a3823b0ebd) (w 0x162a326c64d0799 0x5a423448cd906a 0x1772468c4c5119f 0x214a469c6130d6a)) (q (w 0x15bc2c948d58ade 0x16b42d5800891af 0x16b60b281b28b57 0x201a46cc0f50899) (w 0x1a9c2ef48078386 0xaec16945df8c6e 0x16f430982c68d4f 0xdc42ef81448b7b)))) (q (q (q (w 0x15e4195889e8c27 0x236e06f8146913f 0x162246ec1650321 0x21ac16348df8ade) (w 0x197c26e486b8bc2 0x59406a48e1889a 0x8ec3a248e381d2 0x1d406047458eb6)) (q (w 0x2fc1f4843691cb 0x5a40c843e9818e 0x34606881b0886f 0xb12473c3291159) (w 0x6fc45248b5916a 0x14e42c248e9862e 0x14f418a858691d7 0x239604688e491db))) (q (q (w 0x55a17ac2f50639 0xa841b848ef810e 0x23ce18b86fa91e3 0xb1a47ac56d088d) (w 0x7341b848f79076 0xcc42c948f98622 0x2a40da48fb8956 0x23f62a4858e8153)) (q (w 0x56e0ad815d0bd1 0xddc146826d056d 0x12d4227415d86f6 0xade257844e851b) (w 0x1e7a47fc12b08a9 0xc6c12d49018256 0x12fc2ce49038632 0x241e2558802920b))))) (q (q (q (q (w 0xdec1be834b1205 0x242e21784ee9213 0x2282486c48d09d9 0x14e42c3490f80fa) (w 0x55401681509223 0x245605182949227 0x1a9248bc3910a05 0x1a962c4861b8c36)) (q (w 0xbe248cc34504b5 0xd3c16c42f982ce 0x16e62dc80089237 0x2476292851f0fad) (w 0x247e3b5810d0e49 0x20aa490c09f018d 0xd7c1ac482b8662 0xd7e25b845286b3))) (q (q (w 0xb5a31ec63f0c79 0x29420a4923850e 0xd2c491837a924b 0x14e4466836c9247) (w 0x17be31f85ee86db 0x23ea493c5790b21 0x21dc1b749298af2 0xc7c2ce492b8aee)) (q (w 0x24a41988854925b 0x14a429287ac925f 0x96c1ad859c8a53 0x24ce25588009263) (w 0xec22adc5370ab5 0xe141c743b1870e 0x14de29b855c871f 0x89229ac5350a89)))) (q (q (q (w 0x14b42a142118422 0x8361068232844b 0xe7a119c381087d 0x14bc2a9439f86fe) (w 0x13c629884f0887f 0x2142105c20b0441 0x7dc4724221825e 0xff625383fc8a87)) (q (w 0x9622a2c47711d1 0x16dc00442598516 0x154e2d780088517 0x332004c5b50011) (w 0x180c12940cd8b9e 0x16be30282528abb 0xbc2129c60904a5 0x19241e642f18c4a))) (q (q (w 0x16de32583cc8b6b 0xf322e7c64f0799 0x194c1e646038ca2 0x100e32a8402879b) (w 0x8ca302c65b0465 0x196411946098cba 0x118e33484628467 0x13c2312c68109e1)) (q (w 0x1a742ba44f18cfe 0x17b635f85ec8aeb 0x118a201c6bf0805 0x1ad42ba44638d7e) (w 0x172e34b85ca8aeb 0x3322f0c67b0bc1 0x18fc2f540cd8cf6 0x173631f85cc8bd7))))))) (q (q (q (q (q (q (w 0x1572178c63f05e1 0x1ab42da455d8d5a 0x8ce35682328b6b 0x17d2278c6ad09e1) (w 0x1abc2a945f58d5e 0x16be35785ae8aa7 0x174a2dbc6af0b6d 0x1a7c2fb45d38d3e)) (q (w 0x17fe34f85fe8bef 0x1a1231fc69f0c81 0x1a7c30246418d3e 0x2634780088c0b) (w 0x173a129c68f04a5 0x19c42e445cf8d1e 0x175633885d48b93 0x190a2f8c6710be1))) (q (q (w 0x19c433646438ce2 0xa2e338828a8c93 0x18ba301c6710c05 0x18c42fd462f8c62) (w 0xf561ea80188bf7 0x621c2c3850031 0xf4400c4387870e 0xf661ec801887a3)) (q (w 0x62318c7930031 0x1e8400c464b8f12 0x19463cd80188c9f 0x62329c75d0031) (w 0x1b4c00c46558f1e 0x5e00b83da8033 0xf6a008c01107b5 0x83c3124015802a)))) (q (q (q (w 0x83e10784f087b7 0x192a278c7370c61 0x1d0432746258e5e 0x192e39d86508c63) (w 0x1952327c72d0ca5 0x1b3400c46518e66 0x96600982588033 0x194e184830b0e1d)) (q (w 0x186615f82bd0c31 0x4400a80170f3d 0x45c1c246558fda 0x45c3cf46598242) (w 0x434168465b8242 0x188c168465d8652 0xcec48386698d8e 0xae2336c10d0576))) (q (q (w 0xe5c2d842b98512 0x19c6224844d087a 0xf0a33dc2bb0cb9 0x45c0908659070e) (w 0x1d5c28b87528cb3 0x1f7428b87f68cff 0x1d9428b876a8d03 0x1ecc28e87dc8d0b)) (q (w 0x145c29187a68d1f 0x1d9428e875e8d2f 0x1f6c28b87f48d3b 0x141c28b87e08d3f) (w 0xc2c18886f68d5b 0x1f6c28e87b08d5f 0xaec47b88228d6b 0x1b3643b85768d7f))))) (q (q (q (q (w 0x2462369c8710589 0xdf41bb82ad0566 0x1cb60ed88b88def 0x1cbe15982ad04b5) (w 0x21f2399c0f70b61 0x10741e647418922 0x124c26c47538836 0x1d7615183708eaf)) (q (w 0x1b823c4c12901a9 0x1e3e39f87ed0e5e 0x2608980090bb1 0x1f62089c2c305a1) (w 0x149629285d98a36 0x19523c9c49109b1 0x11bc3c9479b8982 0x1e861d0880a8f27))) (q (q (w 0x214626484c30ca9 0x1e604680790191 0x2fa438c06d1241 0x107426f48778126) (w 0x239619a859290fb 0x18c2399c0ff0e65 0x3ec16846318266 0x115e097845691d3)) (q (w 0x14b429985870fdd 0x24862bc89109233 0xbb41a082530c55 0xfac018838e926b) (w 0xfae29985848063 0x162249bc4c908a1 0xe2c1e349398afa 0x1e4438879e9277)))) (q (q (q (w 0x4a4097879e80f3 0x2406099890090e3 0x24f613c827b0b21 0x24fe13c827b0b29) (w 0x109e21385b50cad 0x245232bc3a5089d 0x4c4229491586ba 0x9e413b82d49283)) (q (w 0xfae29683ea9287 0x140a4a2c5e30d55 0x14bc2c74947874a 0xfdc2c749498a66) (w 0xdaa4a5c49b09ba 0xc8c1b5494d864a 0x54278494f8602 0xb4a4a8c011002e))) (q (q (w 0x4bc278495381f6 0x255e00b838692ab 0x1a2e301868b0449 0x164a4a6c3011299) (w 0x256e3198959904e 0xd0a03cc1e500f1 0x4cc22a43438c56 0x18f41b5495d874e)) (q (w 0x256e4ad836a92bf 0x51a4b0c5210f5d 0x214422845df8bbe 0x2354168496390e2) (w 0xf1246ac80f104e 0x187c4094965874a 0x25a648e87f292cf 0x180a45ec8bd06d5)))))) (q (q (q (q (q (w 0x13624b5c49b0922 0x178409e46e98dd2 0x107e20f84de827b 0x255a4b6c47709b1) (w 0x192a4abc3a1074e 0x25be3f48017002a 0x25c6319880f05a1 0xdc24b9c57b0b09)) (q (w 0x2336187853d119a 0x25d61d084c9089d 0x23524bbc06d0789 0x18cc1b748d58656) (w 0x156a46ac32b11aa 0x15e42c7455b8526 0xc9c11782ce92f3 0x1ccc11882d2845f))) (q (q (w 0x25ee30586070516 0x13723a6c5070e99 0x1304227497d893a 0x2606185858692ff) (w 0x13720b9c0d302e5 0x3bc0ab49838846 0x261e21484ec930b 0x212a4c4c12502a1)) (q (w 0x205c26d484b823e 0x26362b684489317 0x197e26c865f0891 0x1d3a4c7c12508a5) (w 0x15124c8c74b0a2e 0x1b022a2c49f0af2 0x2004359c5790d66 0x6ba4c9c477062e)))) (q (q (q (w 0x49422a49958146 0x114c20683b0932f 0x46c0aa440d88aa 0x15262a485949333) (w 0x266e0a8804902ad 0x2676452856d0cbd 0x1372459c8b30b15 0x13624cfc1c90932)) (q (w 0x4042dc483f907e 0x19341e6867101f2 0xff61fe84029343 0x11b4247843b0cbd) (w 0x22e440b858a8807 0x112a4d1c4730a76 0x145c3c849a58206 0x15dc40786a08f23))) (q (q (w 0x26a615d89a785a2 0x5024d5c0dd0281 0xcac2df49ad83b6 0x23142c849af892e) (w 0x18d436086b106d2 0xaec18585750d36 0xcac2bc83830702 0x26c60e388c8918b)) (q (w 0x197a4d9c7910f31 0x1e724dac499037e 0xe2c22149b39366 0x21d42bb49b781e2) (w 0x15541d184fc9373 0x25e04b881c9377 0x54240ec4bb0b3d 0x21c0a949bd83da))))) (q (q (q (q (w 0x27061d283c2937f 0x224a4e1c5f70415 0xaec474489383d6 0x25c64b8836a938b) (w 0x214a4e3c48709d1 0xcec4e249c98af2 0x113c02a84529397 0x273e1d68450939b)) (q (w 0x13f411f84130a6d 0x14c22a423f8a06 0x27460f484e88a6f 0x156e2cc855b0b39) (w 0xb1a4e9c4971391 0x76446449d58576 0x269e2b789a693af 0x13a24ecc1c309b1))) (q (q (w 0x10bc27349db8b4e 0x277e24384ea93bb 0x214a4f0c1c106d5 0xdc2429c5791066) (w 0x48c4e746cd8d9a 0x14d613a8534939f 0xda24f1c4bd09cd 0x10242cf49e58656)) (q (w 0xc3c46049e7880e 0xaec19582d09183 0x3224f5c10313d3 0xaec41649ed812a) (w 0x27c61d183c493df 0x13624f9c1d506d5 0x3bc0a949f58932 0x8ec17282dc93ef)))) (q (q (q (w 0x27ee1a782d693f3 0xb7a4fec04d132d 0xc2c1b549ff86c2 0x280e40f82d29403) (w 0x17a242ec2a910b9 0x2492502c3330672 0x33c06849258856 0x5c617b817081a3)) (q (w 0x144628885230fc1 0x203c081881f05a1 0x444b74a07901a 0x6ec4d5496f8fd2) (w 0x122c241896e8377 0x186630c82c69413 0x22320b8c1710361 0x162a446c579062e))) (q (q (w 0x21a418a82c504ce 0x1142254a0b902a 0x1a84311880d05a6 0x2202506c10f0d56) (w 0x30a507c32b092e 0x51a0c3c0c7030e 0x6f41b54a11928a 0x285609288469427)) (q (w 0x552426c84d0891 0x145c39a4a1793fa 0x15e424b858e8e6b 0x286e17388ee9433) (w 0x113250ec07b02ad 0x1cd439c4a1f8276 0x70c4fa47358e7a 0x8f41d485028e73)))))))) (q (q (q (q (q (q (q (w 0xfb61f685348e7b 0x53a29ac8630589 0xcc41b54863810e 0x11f61ef847c9443) (w 0x22aa511c12d036d 0x28964a583f30ada 0x289e246841709b9 0x211a50ec2e71439)) (q (w 0xc42214a298232 0xf6a018c2fb032a 0xe0c10743db8706 0x9661eb8258841f) (w 0x1f42466c29f1199 0x1b8228fc5130a3e 0x1e7a515c751010a 0xb22516c75100e6))) (q (q (w 0x20345014a2f843e 0x14e44594a31901e 0x40c0a14a338842 0x25463ea8950946b) (w 0xb4a51bc0f90891 0x55a51cc1090586 0x14743d64a3b840e 0x168251ec6970fae)) (q (w 0x151c14a45a18aae 0x117c23084d6947f 0x24161aa89049483 0x1822420c84111f9) (w 0x1a942bb446188c2 0x2a61b180a88d4b 0x1122521c3a5056d 0xe7a251c0fd0946)))) (q (q (q (w 0x129c2f44a458c8a 0x512523c7350942 0x1362524c0fd0382 0x56a1efc4dd07be) (w 0x1cd42d5415b8e6a 0x154e39a85528b57 0x16c22dcc7350b71 0x1cd414545b18e6a)) (q (w 0x182e39a860a8517 0x181a306c7350c19 0x1cd42ae46078e6a 0x16be39a85ae8abb) (w 0x19c2129c73504a5 0x1cd400446718e6a 0x17a639a85e88013 0x1cca49ac7351269))) (q (q (w 0x1cd44bd47338e6a 0x268639a89a092f7 0x1862502c7351409 0x10642f446198e6a) (w 0x278619889e08e6b 0x292e07280eb0f3d 0x127c46b81c9116d 0x18041064a4d8662)) (q (w 0xfc2dc4a4f8516 0x5dc06d81a10346 0x16d4335847d01c2 0x13741ef83f7079a) (w 0x18cc2f6852f09b2 0x15dc3ce863b0cf2 0x7241b5863710ea 0x127c3a088010b2a))))) (q (q (q (q (w 0x17a201fca4d0662 0x1b1a0bbc427053a 0xcc401f81a192be 0x16ac2e3403f8392) (w 0xa2c2fc41a380ce 0x16e41e6447d8416 0x18de0ea896c8bdb 0x9ce13a82730329)) (q (w 0x9d62da866b08f5 0xb14163802708f9 0x1cbc04780be88fb 0x154c08845b580ea) (w 0x1254247864c8223 0xb442eb87fe8cd7 0x3bc22145d78652 0xb41df47ff8716))) (q (q (w 0xb42016c38b0886 0x11224afc2bb0206 0x20024b6c4ab01fa 0x18fc1cf4a4d892e) (w 0x33c0ab463f8c9a 0x8b44564a5182aa 0x206e2bc881a845b 0x28ea29ec53d0bd1)) (q (w 0x3b40a64a5381de 0x295e0818a3094ab 0x291252cc1030899 0x15e42c24a458b72) (w 0xb7c1c888d894b7 0xb4c2b989a491b3 0x297e084844894bb 0x139a4c4c2e31311)))) (q (q (q (w 0x40c46a4a61890e 0xe1a46ac49703b6 0x7dc0a780eb01ca 0x209c46b82ce94c7) (w 0xb3e35586a10c46 0xb7a532c83d06d1 0x14da533c31f01ea 0x221c4af405780ae)) (q (w 0x221e2bc85868a6f 0x26bc40f86690b29 0x29a624b81030656 0xb1c16880cb08f9) (w 0x244411882bb045a 0x15e418588af1182 0x205436385c30c46 0x2306195881b0d82))) (q (q (w 0x1084535c49709ad 0x29be076815094db 0xdc2374c6e906e1 0x207c33445df8bbe) (w 0x2724538c5bf0cd3 0xb12539c32b0206 0x1441d84a758432 0x29e606c897a94ef)) (q (w 0x1ccc3034a7b81be 0x296624b8a5894fb 0x163a53fc2bd0589 0x1a1a540c49b0a9e) (w 0x49c47146878aba 0x2a0e21a84e691c7 0x8ae303822b0b61 0x136426e846d0ea5)))))) (q (q (q (q (q (w 0x3e408085b8950b 0x15f4182858681f3 0x23f62bc88fc950f 0x28023eac5170fa9) (w 0xec52e4a8983b6 0x17f252ec103007a 0x182a545c20d0b5e 0x1fa2546c32f064a)) (q (w 0x17a23eac7ed0faa 0x11ac0c847e987ee 0x43440f865c8fdb 0x11cc20f465d8932) (w 0x2a3e08785b0883f 0x38a548c3210c0d 0xb12549c5ab0ba2 0x170c1b488ad0486))) (q (q (w 0x135a121c63d0c46 0xfec4bc4a958842 0x2a662538447152f 0x161a54dc1f309dd) (w 0x189c1a045418a82 0x2a7e2be8586953b 0x2a860f382010e39 0x2a8e183821d0595)) (q (w 0x2a7a2a0c30f0a81 0xb8c4fd4a9f8602 0xb8c1a782da93f7 0x14cc298869a954b) (w 0x23962c088e48a63 0x1622bfc57f0799 0xbb42c94aa7813e 0xb8c0a84aa98b02)))) (q (q (q (w 0x29fe1828a7e9557 0x2ab6191832d0c0d 0x1a6a04ec2830139 0x4240664283857a) (w 0x2abe1a7859c819b 0x9c2089c1090225 0x1f5412d42718faa 0xd1e3ea834684b7)) (q (w 0x240a463c7d5118d 0x1f5448449038faa 0xd663ea83589213 0x42498c7d51261) (w 0x1f5437b40118faa 0x1cbe3ea872e8def 0x5a00ac7d50029 0x1f544ab40178faa))) (q (q (w 0x21763ea885c92af 0x4422dac7d50b69 0xb5a088c9b30196 0xc9c30547d5825a) (w 0x2ace2d187ca9563 0x1bd255ac2bb1419 0x2a86550870303ea 0xddc1be82af04e1)) (q (w 0x9c442e837a956f 0x21660f688589573 0x6da55dc36304b5 0x29e08d80a702e2) (w 0xb120b8c30b0b15 0x97c1b44abd8ade 0x182a55fc2c508fa 0x1622560c2fd060e))))) (q (q (q (q (w 0xd8c2d04ac3957a 0x78c0f586c88b43 0x1bd40fb86ca958b 0xc6c55c4ac5958a) (w 0x2ade2d18ab70632 0x51255cc0a3017d 0x3f40dd4ac780ba 0x21640f187148377)) (q (w 0x2b2e0b3825a9593 0x2b360f482010e29 0x96a567c5f30415 0xb121abc35d06ae) (w 0x96a1aec307043a 0x9f41064ad1868a 0x2b5651c811315a7 0x6ca56bc23b05b1))) (q (q (w 0xd2c5684ad9809e 0x49c09686508697 0x2b462a685908ca3 0xda256dc2670589) (w 0x23b454685910ac6 0x2b762bc830b0b0e 0x16ce1ab85b304b5 0x54249ec93d06d1)) (q (w 0x1e7a56fc11d03de 0x1952570c1150236 0x1952571c42d0866 0x131432a4ae5897a) (w 0xdb6152836c95cf 0x193a574c1fd06e9 0x45438f464f822a 0x18f434c4aeb89e2)))) (q (q (q (w 0x197e0e1865e95db 0x5a29ec53b0a79 0x197a577c4810912 0xa042c8465f8932) (w 0x2bce2f18a4895e3 0x293a57ac29b06dd 0x12ec32a4af78076 0x13345734af98962)) (q (w 0x24f6197893c95cf 0x140257dc05f0285 0x46c3274afd8a8e 0x2bfe20883be8c9f) (w 0x2c06169827d1269 0x1a1c1124b0392be 0x76421284de8d0f 0x2c1e0e08140960b))) (q (q (w 0x2ada584c169031d 0xe642f64ab78402 0xe4457e45ed873a 0x774152836e95fb) (w 0x2ac61908ab09617 0xb2a586c06101f1 0x7744644b0f8042 0x2c1e07e8b069193)) (q (w 0x1f62588c5c30595 0x14643f945218a42 0x1c43cf4b138fb2 0x264648e8990962b) (w 0x2176439885d0495 0x21ce3e585170f89 0x140258bc40f077d 0x142c3e84b198746))))))) (q (q (q (q (q (q (w 0x1f458a4b1b8fae 0x235e35e88d6962b 0x2aea58ec22715f9 0xd5c16d435b86b6) (w 0x8b430f85489577 0x152614d8ac0845b 0xdc258fc09507dd 0x2c8e0ee8b218e86)) (q (w 0x22da10bc2170589 0x299416348d791ae 0x2b22592c2bb0656 0x4743274ac982ea) (w 0x2a626680a88c9f 0x128a593c2051505 0xdfc52244a38876 0x33616180cc948b))) (q (q (w 0x18fa007c00f0b69 0x4c05342c386fe 0x29e296853c8027 0x241229ec37f0bd9) (w 0x1456a45b58b46 0x33621e80cc8bdb 0x4a007c203001d 0x3f432f401387ae)) (q (w 0x197e2598ae48c7f 0x241626685551249 0x176a492c1cd0281 0xdc3cf45c58b8a) (w 0x2b960e286e095ab 0x13aa46bc8d706d5 0x1b82275c1e90cbe 0xa6c306405d80ba)))) (q (q (q (w 0x1d343a54b29853e 0x144c3a7451f8a3e 0x2c742ca45138a16 0x203424b88ab059e) (w 0x278a167c6a1104e 0x245c455474d8852 0x25140a04917901a 0x141c38249458aee)) (q (w 0x1ab63568b1a93c7 0x2c6e38285170e15 0x1cee39d85170e6d 0x1ea2595c4b112dd) (w 0x1862596c7ad0a16 0x2a8e55182cb043e 0x1eba597c1010891 0x1b455345218a42))) (q (q (w 0x2cc612083a9025a 0x137433bc6770281 0x110a599c49901fa 0x149c3d740338066) (w 0x2cde10982dc966b 0x22aa512ca2509b9 0x2a6a455c37f0702 0x15241b74a9b886a)) (q (w 0x1526546836f86d6 0x65255dcb371575 0x31a59bc08d01e2 0x2ce605281b7080e) (w 0x23ee47d84ab1319 0x96a1a1c2530685 0x14643ec4b3b8512 0x2cf619888d68a33))))) (q (q (q (q (w 0x7344928a6706d5 0x299e14f8a8c924b 0x1402492c3091249 0x163c18f854711b2) (w 0x125c48b856d0692 0x1c7a46cc827101a 0x145c3bc49178a2e 0xbfc186860a967f)) (q (w 0xdac533837085ff 0xc0c189860a861b 0xc341278ac08607 0xaf4163424f8a92) (w 0x113457e884c861b 0xf1a189c80d104e 0x10f45274549886a 0x10f429885ae94cf))) (q (q (w 0xbb41068a4f0bfa 0x9f40108a5d04ca 0x257c1698a3513aa 0x188c2f185c3101a) (w 0x21942bb86ab0d42 0x99608189b30576 0x29645188b1d1099 0x14c607488dc85db)) (q (w 0x299a46ec0e90f3d 0x281c51884490672 0x28d608189b3101a 0xc1c165825f06e1) (w 0x203441382ec94cf 0x164a176c4970206 0x6d2560c6230d8e 0x102420382951596)))) (q (q (q (w 0xca40e085369597 0x209c1a482ce8a6f 0x1132167c4970d42 0x43c1698349808a) (w 0x2d0656686fa963b 0xdfe1bf8381088d 0x1eba5a1c5230e31 0xe5c4024b459626)) (q (w 0x283a1cbc10100be 0xd2451a48058206 0xd2640681031462 0x27a44d7861f1101) (w 0x5a507c4970656 0x165c27f4a3182d6 0x10ec22444ff85be 0x2a4a5a3c4a1146b))) (q (q (w 0x42c3384a939366 0x10f452f410b8b62 0x44421e844894bf 0xa8c59041119526) (w 0x27c0604b218842 0x146628c87ae9693 0x10261f284090029 0xc0c06d80e10515)) (q (w 0x29965328a748607 0x27525a5c0e70c95 0x2a2a469c14111a6 0x21ac0a04b4d866e) (w 0x203440f82c690d7 0x5042ee85db10d2 0x6bc23381b6969f 0x1972233c0a31672)))))) (q (q (q (q (q (w 0xd9232ec80f101a 0x1baa1b2c25504ae 0x144459646eb8a46 0x2cb621484e48a23) (w 0x1392079c0cf01e5 0x23dc4af4b39885e 0x14602881b691ef 0x22025a8c47509bd)) (q (w 0xcec08685bf0cd2 0x19a60e489f48b7f 0x16fa440ca5f1525 0xa7c55845bf8956) (w 0x2d424fac37106d6 0x41c0854a5f883a 0x203451241078ce2 0x27c511410b904e))) (q (q (w 0x288e4a487f08ce3 0x28962c78285087d 0x111c22480430585 0x123c23784d88087) (w 0x189603a862496a3 0x2bd25a5c0ef1695 0x180c4fa82ff064e 0x4260848a8e85ff)) (q (w 0x27c2547c3210b5d 0x3642dc49f18856 0x190c3004af581be 0x2d4e16785768c03) (w 0x1572492c0dd1249 0x82c2f985ab0f2e 0x9e415e82bf0202 0xb1c0a08a670596)))) (q (q (q (w 0xc2406e86cd06d6 0x1aac2e185e30c7a 0x2c3c0a345ab8aee 0x178c18480dd0b56) (w 0x16ae2bb86ab0b86 0xd1642e834505b1 0xef23cbcb3f0efd 0xb7a42ec3c7009a)) (q (w 0xc2450942df825a 0x4041ce844c9427 0x28de21e8a36961f 0x16aa541c1ff1505) (w 0x142c3e545ab839a 0x2cae25d8b2a96ab 0xb7a4acc9590d41 0x32c54942418482))) (q (q (w 0x1f8c28687f285bf 0x40c5074b578f5e 0xdc441e8a7496b3 0x164a5adc1d50612) (w 0xb125aec5810666 0x17f410f85af05fa 0x43c1ae820d149e 0x170c456811305a2)) (q (w 0x113a5afc2bb0c46 0x145c3e94b61896e 0x22f25b1c7e70fa7 0x2d8c3f548bd8616) (w 0x2d9625b865696c7 0x1df25b3c61b1301 0x22f23aac7551302 0x1f9a45ec1c10662))))) (q (q (q (q (w 0xc5c4524b698a46 0x127426d48a588ee 0x8a6114822a893b 0x16c432684711525) (w 0x158c4c0422b9366 0x170c41386bb0b22 0xaec1638b250c22 0x11fc2734a938af2)) (q (w 0xa8c5ad4b258966 0x2bb6576856a96d7 0x1ef21d8c9cd0761 0x12c455749cd8a46) (w 0x12d41d0844e955f 0x2db619e8ad0896b 0xe12468c48311a1 0x27ba5b7c1330256))) (q (q (w 0x7c0a049ef862e 0x45400c4b71828a 0x66041807d0d96 0x1c6436a81150c49) (w 0x55c0a8899b0032 0xb6e1a682da8033 0x44210bc315042d 0x11b41e641119102)) (q (w 0xa6414d84268c4b 0x109e1c3844e8533 0xfa4cdc309007d 0x240c1bb4b738616) (w 0x4d25bbc20116eb 0xaec47b4135819e 0x14d6185853491ef 0x1cc41d282130a05)))) (q (q (q (w 0x1cc618583688427 0xe561ca842111c1 0x1cfa5bcc3e304e9 0x12244ee473b8e76) (w 0x54443182e893bb 0x260e0e9898285d3 0x13b2485c4851215 0x25ca5bdc5a3096e)) (q (w 0x121c221497388da 0x8b619d822c96fb 0xdc25bfc47f09d1 0x11ea5c0c2a503ae) (w 0x12845974b838c92 0x36423d828b0876 0x2cbe32480df01ba 0x21ea4a0c4b91281))) (q (q (w 0x289c1df487b823e 0xc2c4b84a27889e 0x145c2784b858576 0x16c5134b878f3e) (w 0x3d42f18679028a 0x289e22a86ab0d52 0x23b418a821d1579 0xb9c0fc88ee9713)) (q (w 0x2e362b786a49717 0x2e3e25e81ef0025 0x24ba421c2071085 0x15b4225492f838a) (w 0x2e462a589788897 0x2d225c9c0d90aa5 0x237c53a406d80da 0x23c246fc869102a))))))))) (q (q (q (q (q (q (q (q (w 0x205456148f183ba 0x11cc26f4ac390d2 0xce01a8032972b 0xd6064840b017d) (w 0x2b0c33a4b9783fa 0xab44814ac39172 0x22d618588b49733 0x161214ec29d1561)) (q (w 0x170c40686bb0896 0x10644704b9b8c22 0x17140a24b9d892a 0x2e7e06c8a4e8b8b) (w 0x42318c12b0c61 0x2e862458483172e 0x2e8e24584830021 0xcc242847f0021))) (q (q (w 0x2e9634087fa8067 0x9a613482630d99 0x2e9e06780d30319 0x2ea606e83170595) (w 0x8a20ccc1990899 0x85c06c80df060a 0x170c16988611152 0x14d210bc2bb0c46)) (q (w 0x2b1c15342298576 0x16bc145860f0202 0xdc41b582790c16 0x2eb60ff84e69757) (w 0xbd60c782f50329 0xdda580cb0105a1 0x7441b84baf8b4a 0xb8c50b4bb18622)))) (q (q (q (w 0x2df60768b7c942f 0x133c2338287154d 0x37445b4467813e 0x1642267c2bb039a) (w 0x209c11589c907fe 0x18cc01380db0082 0x22d445b897108f2 0xaec44e889f06d6)) (q (w 0xc4419584cf0af2 0x255c1d080108457 0x1abc35989c8899f 0xf4c24480968d5f) (w 0x1ace075814e812f 0x150a0aec15d0b35 0x150e03e842b15fe 0x114c0978129084d))) (q (q (w 0x166e1578210884f 0x6d244eca711001 0x151c4bc48b582d2 0x24245cc86f692af) (w 0x137e33b84de8def 0x25fa33bca110aed 0x17c2d843b18762 0xeec1c7405f80ca)) (q (w 0x2b4a1c7c44307ca 0xf9616982d10bfa 0x2252405c4051015 0x19fc3ac4895884a) (w 0x15dc4d389588cff 0x16523acc33b01f6 0x13724acc49f0662 0x11424d3c49f0386))))) (q (q (q (q (w 0x3d442349c9899e 0x1d6624f87589423 0x922512ca250b25 0x11522cdc24b0b36) (w 0x4ac16e4a71875e 0x21e6076887895ff 0x27620b6c16d0f11 0xc3c19f49d9893e)) (q (w 0x25e41428aa90bd2 0x180c31685790b26 0x18b624188ce861f 0x64a467c4831611) (w 0x64e156872f1206 0x229220cc41912f9 0xbdc59d48a58af2 0xe2c5b788469553))) (q (q (w 0x3407580969613 0x37c5c9409783f6 0x42e24b810a96df 0x9b6179826d1675) (w 0x236c06f802110c9 0x1b6218806c9677 0x1bb637680dd0e01 0x2461c6809107dd)) (q (w 0xc8e19683230ab9 0x30a1f7cb870c95 0xa0a061c0a5085a 0x16dc2d783810706) (w 0xf8c131843f0d1a 0xffc22e827b0aca 0xda445889811232 0x18d435d85930b22)))) (q (q (q (w 0x184443485c3104e 0x20da141c30b0af2 0x9ec2b183ff08ba 0x18f41b485930b22) (w 0x246435088270d56 0x22c42bc898107c6 0x9ee35188150616 0xf5607380ef07a9)) (q (w 0x244c21fc0e707dd 0x3bc1f7456582a2 0xe141e1459381ce 0x18045694385870e) (w 0x11b439a4387873e 0x16de1ef84d909ba 0x18061688ad305a5 0x192e400828512f1))) (q (q (w 0x1a3623f84850ca9 0x3a39ac1670369 0x121459c400f84ae 0x2ce61038b7a95a7) (w 0x230216dc13105b5 0x48450b48c1918a 0xe1e0228386918b 0x64a1c9c3931739)) (q (w 0x70c599419383fa 0x41e1bf8106942f 0x2b2a128c2510531 0x9440bb42998816) (w 0x9464a4830e82ef 0x1c7a187c0e910bd 0xbd21bfc7210a0e 0x1d52139c3ed04e6)))))) (q (q (q (q (q (w 0x1cec1ac43ed8a5a 0x1c64291872486b3 0x4600883ee8eab 0x2892565c16902ca) (w 0x15fc34883cd0942 0x221c13388a88aff 0x205435585c3062a 0x1af44f04b338d46)) (q (w 0x15e447546bd9252 0x20b618b882c96f7 0xe1a036c09500d9 0x40c4d28449092a) (w 0xfe61fc8a96934b 0xfd61fb83f512f1 0x1b321fbcb330aed 0x9b40da4a978616))) (q (q (w 0x3460688165031a 0x185a599c4b316fd 0xaec45b413d827a 0x274624389d0916f) (w 0x26da03ec07d0d65 0x120423446b3890e 0x13ec426448182d2 0x5761a7815c89f7)) (q (w 0x2182262c4c50b39 0x119a181c8a90606 0x4641af484d899a 0xd1611d834496ff) (w 0x123c1e687531729 0x55a542ca85092a 0x125c3254b9381da 0x2e661528bb0972b)))) (q (q (q (w 0x22625cec44b1221 0xea44bb48998406 0x2ec624b8a7292ef 0xb0618082c112e1) (w 0x298a180c38d0885 0x42a041c3a70106 0xe36319863b0cf2 0x14f24f9c32b13e5)) (q (w 0xf842c24a6396e2 0x298a1f0c47309ae 0x70c40480fd146e 0x3f42264a638932) (w 0x2adc37b815c9767 0xc9c2ae415d8b46 0x214e24b88528abb 0x298255bc0ff15f5))) (q (q (w 0x29da57dc4bf03d2 0x9843f444118822 0x1d0447283df09ba 0x19e45108959127e) (w 0x1a84354863d104e 0xcc40e4892b0d56 0x1d0618b89d484c3 0x1eda3f4c4b11085)) (q (w 0x3dc4bd492b8a2e 0x44c1938a90927f 0x17e42fb85d501c6 0x4422eac0270416) (w 0x64c55c4959963a 0x46c57541939206 0x2134278497b832e 0x5a40b2825b12a2))))) (q (q (q (q (w 0x1cdc42d81b702ce 0x254049897b03ca 0x27c06a84f0909b 0x18b44a840d5835e) (w 0x6ae04a80a50356 0x216e471812d09e1 0x1cbc14a822714ad 0x20143bc89030632)) (q (w 0x1f6218cc737101a 0x21d643a8a218aee 0x1f7253bc1db0d99 0x104c50c895111a2) (w 0x13344a84a918a8e 0x1a82575c8d11573 0x1f6c2bb8a910632 0x1f6457587dd091a))) (q (q (w 0x25ec37788750d86 0x6ac0da885b0eca 0x794046818901aa 0x254218cc0950306) (w 0x13c243ac4b3097a 0x1edc548c12f0252 0x6d443a87c50632 0x2540f280d50356)) (q (w 0x3560c18189011a 0x6ae26484c312a1 0xc663ec88530fb5 0x26bc24b881f12e1) (w 0x24c18e485383b6 0x1cdc06a834705e6 0x2ec20a40d58126 0xa3c14980590177)))) (q (q (q (w 0x4bc00a81b7075a 0x14c40c884f102d2 0x28c06a808d03ca 0x6c2179c0950356) (w 0x6ac17981851522 0x28c046809503ca 0xc765d8876485e7 0x216c3ee83ad8dde)) (q (w 0x1f140d880a912f6 0x121c0c287db12a2 0xa5c51f40a98906 0x31a0c2c8d514d2) (w 0x105212cc42d04b2 0x1f742ac8295017a 0x1d9412c87c5030a 0x12402a80530dde))) (q (q (w 0x540d3897b10b6 0x28c054853109e2 0x25404680d503ca 0x13405d41a782d2) (w 0x16420280c6809b 0xa3c1498289009a 0x5a400a81a7036e 0x2a4298819109e2)) (q (w 0x354046809503ca 0x13617987b70146 0x216c37781850ec9 0xa241438467109a) (w 0x1edc051808d03ca 0x10da02cc7c50fba 0x245418e40a98906 0x1a405c804b0dde))))))) (q (q (q (q (q (q (w 0x1a402c80c680d3 0xbcc3db80a30fb6 0x21d43e28aeb0fba 0x2a44a884070826) (w 0x13404a81e501aa 0x1a618c876480b3 0x1f1402c84f111c6 0x13457588750fba)) (q (w 0x23404a82f30f6e 0xd6c26681b4809b 0x1edc0b6895480b3 0x25ec3b286ef1762) (w 0x1cdc39a81b106ae 0xd5c03440b982ce 0x216c1d640698e6e 0x1edc03481af12f6))) (q (q (w 0x1643ee80b90356 0x64424387db0f8a 0x1cdc026825b02ce 0x2544052808d0126) (w 0x2540f280d50152 0x295c3508a20809b 0x1d940d7897b0dde 0x12c27888e302ca)) (q (w 0x1cbc0638295044e 0x101c3db82f904b6 0x23424681ab0826 0x3540548951014a) (w 0x1de41a3809503ca 0x12e39b8093009a 0x1240298299018d 0x6dc397816509e2)))) (q (q (q (w 0xd1c0258735036a 0x2544052804d0ef2 0x24c0f287370152 0x12e06a808d012a) (w 0xde457588750b49 0x1d94507877901aa 0x1f7443a87c510b6 0x6bc07a867f15d6)) (q (w 0x27c0da81ab0f6e 0x79404680e909e2 0x13604a804b0302 0x1d2c287823f0fa1) (w 0x1de402682b50fae 0x1f143db8765141e 0x3d442d80550fba 0x6bc57588750356))) (q (q (w 0x60404a81e5036a 0x3a4278809f0cfe 0x1eda026c08d0096 0x21d40d587c511aa) (w 0x235427387c480ab 0x1540d8812f0f6e 0x2540f28297017a 0x3b437781810316)) (q (w 0x12c07484f1013e 0x1f741a38779011a 0x1341ab876506b6 0x1f6202ac0930e6e) (w 0x10d43eb87a70a46 0x199436388050f8a 0x1edc0c386210c46 0x3d409780491042))))) (q (q (q (q (w 0x1bbc0c081e50362 0x13c404f867f01da 0xc7c046804b01d2 0xd6c3ee83470ef2) (w 0x1cdc02683570eca 0x1eda02ac0550126 0x21d40d587c516b2 0x1de43b287dd00aa)) (q (w 0x1341a3835706b6 0x12c07686ef0cfe 0x12e04a80930e6e 0x7940c189951205) (w 0x1ab44fc8990809b 0x17a4568868a80ab 0x166400859107fe 0x1e244138a4d0f6d))) (q (q (w 0x1a618f88b10d62 0x122c05cc8d112a1 0x1f6c3e280690fba 0x63c17d846b15de) (w 0x79405280e9031a 0x2542034c1650096 0x119406283e7080e 0x1cdc0c6818f04da)) (q (w 0x79403481b101d2 0x2bba034c1650096 0xd4448140bb885a 0x203c4af867e817b) (w 0x1de40ed81450bb6 0x16c05d87c5017a 0x63c3db80bf018a 0x2e9c37780d10eca)))) (q (q (q (w 0x6b409380cf0252 0x1a407a897b0352 0x12c0f28737063e 0x119455c406982ca) (w 0x6d405280b88177 0x1f7424581e50176 0x2ee17d88530173 0x2e605d832b0171)) (q (w 0x2bbc05284bd0369 0x63c3db80b90f8a 0x33c09486ef0eca 0x79407a897b024e) (w 0x2e603481650096 0x6cc232848b12a1 0x7940b281af014a 0x2ec074818e8177))) (q (q (w 0x59402581e50172 0xf9c4a840b980d2 0x33c203818f08ca 0xab40da81af018a) (w 0x2e43bc89030146 0x59402581e50e6e 0x3a40c6406980d2 0x12c0f2816500d2)) (q (w 0x2e6263879a80d3 0x2ee1d28b090785 0xfba068c33715ed 0x121418040d594e2) (w 0x5b60918a7082cf 0xfba0c0c0711331 0x60e0c08115822a 0x616595898712dd)))))) (q (q (q (q (q (w 0x61e07880e907dd 0x12020c5c9671395 0x4a4229418d8966 0x26dc4ba8ba2834f) (w 0x115c0d381a987de 0x6ae35687f2834f 0xe9c39281c3144d 0xe2418783ef0442)) (q (w 0x6b63d08a09136e 0x5ae260816b0801 0x6be27684350dbd 0x134c3528a0b1269) (w 0x2c7452e8499028a 0x36406f856d149e 0x178c3518265134a 0xb4c13e86a1101a))) (q (q (w 0x188c4af82bb0206 0x1f5a0d8c5770d56 0x40c0d882170432 0x1fd427c87990fce) (w 0x25ba0d8c5770d56 0x155432b81ad0982 0x188c16982270a02 0x1aac2e1882d0e16)) (q (w 0xe943fa82bb0aee 0x6c43de8a110f5a 0x1fcc1b3858d0f5a 0x8044e341ad8356) (w 0x6e40e581ae8363 0x27bc30b85e11356 0x1c2a0d7c1b10e16 0x6e410088d3062e)))) (q (q (q (w 0x1214221835301ae 0x6bc595842f0712 0x1fd45b287bd0206 0x1eb40d687cb1566) (w 0x187c40141ad8356 0xfe422641af9396 0x183440688270afe 0xfdc19c83330d42)) (q (w 0x40c44e83dd0aee 0x12f425987bd12de 0x1fd40d787250972 0x6d624687990fce) (w 0x27743a6818d12dd 0x170c416870b090e 0x15dc39286ab03ea 0x1fd432b87bd0b7e))) (q (q (w 0x1fdc27c82bb036a 0x40c42387bc836b 0x251c3de421781ea 0xb4c11386a105da) (w 0x1aac31182bb042e 0x6d43e587f30aee 0x1eb40d581ad0fee 0x9c08841ab8fe6)) (q (w 0x211c431851e8223 0xfbc50e8990835b 0x6d608c81231696 0x6d410bc8470d59) (w 0xe2c4e086ac8433 0x52c08c812307de 0x1c2a0a5c219042e 0x7e407a8725136a))))) (q (q (q (q (w 0xb9c47789bf03da 0x1a942b688df0e9e 0x8663fa85770d46 0x11dc3a78b8b0e15) (w 0x35c3eb821914ea 0x15dc35585c3058e 0xaec3d6814b0f7a 0x1fcc3fa81ab0de2)) (q (w 0x3b450d89908297 0x1c2c0fc87f30f5a 0x1bc43fa814b062e 0x1304229414b8356) (w 0x2d2c0da81ac8433 0x6b63e58207074e 0x1d341db8b2512dd 0x3b42438b7d111e))) (q (q (w 0x2d2c1d486ac836b 0x11fc59283b70886 0x1f8450d8512847f 0x1cec5c783a307aa) (w 0xf1a0dac207036a 0xe242218b4b00e2 0x6d44b7842f090a 0x1fdc3368725047e)) (q (w 0x210a0dac7f5040e 0x242c595818508fe 0x6b43de81b51566 0x26420d6c7cb040e) (w 0x2d2c038811b1062 0x34c08d83ee836b 0x6d41c7814f08d2 0x113c3de41b58ffe)))) (q (q (q (w 0x1fd40da87250cda 0x1fa43fb820709ce 0x19b43fa41b588fe 0x12cc25787250f7a) (w 0x11fc3f487f7036a 0x242c0c241b58de2 0x1f5a0c2c7cb1566 0x1aec3a785c314ea)) (q (w 0xc5c5a585891436 0x11ac243870b0026 0x1fd4103874d097a 0x19b414687bc8027) (w 0x1fd42bc80130e4a 0x1c45a540138576 0x12141c483bf0886 0x1fdc009896f085e))) (q (q (w 0x81c0d681b5030a 0x6ac378814b0f96 0x217a009c7ad0fe6 0x4c33f4071890a) (w 0xc5c23b8b8c8027 0xd14356414b905a 0x298c522418585c2 0x13741ef83f3007a)) (q (w 0x203424c84031012 0x51435486790d42 0x70c35585e316e2 0x15dc427814a8357) (w 0x4cc09583ee8297 0x4ac43f86ac8257 0x20cc499413385c2 0xd341a787250fee)))))))) (q (q (q (q (q (q (q (w 0x1ab20d6c7f5063e 0x1ef40d682e115ae 0x612099c74f0266 0x25a43a7813300fe) (w 0x1eb4009876b0fe6 0x45c0738aaa8027 0x6162bc86a48267 0x221c0d6c2670595)) (q (w 0x189c19f41b5862a 0x2bb41b8423f8b5e 0xb1c06c847c84b3 0x18d42b785bc84cf) (w 0x15bc4c0426d917e 0xa26258859c850f 0x1132146c1e905e9 0x14c45c3428f9176))) (q (q (w 0x76c5194293966e 0x25ac12742998616 0x15ec2478818855b 0xa1e14382c685e7) (w 0x3520aec20102b9 0x16e454240d58256 0xc061a687d48257 0x2cf20e9c1d31149)) (q (w 0xaec5b5430f8382 0xc762478a348633 0xb021a2c30b13a9 0xa9459142c18642) (w 0xd4e2f680e286a3 0xf0c28084090789 0x9de13b8b5e86af 0xb14163810f0221)))) (q (q (q (w 0x188c2e1866313d2 0xfc4c986c70d86 0x9c145411193a6 0xb1c1ae8ab1021e) (w 0x22b41698a39058a 0xaec4d986230b86 0xeb609183ee86b7 0x90a1eac5551039)) (q (w 0xeb422942438576 0xeb408c8452875b 0xffe08f8936875b 0x127c19d81bf107d) (w 0x101e1d18904880b 0x14e024805306ad 0x4600b80150021 0x10e200bc4331759))) (q (q (w 0x2c565818f011a 0x1026217801086af 0x2082209c54b1409 0xca45c244158e66) (w 0x161c30a89d4886f 0xb4c13e8a8a88af 0x20440a085db101e 0x50615d800501b2)) (q (w 0x42232c31708ad 0x37423244678962 0xc5456d858688cb 0x12be18f88f68903) (w 0x23f4266c8291241 0x144e190855c89e3 0x1d4228fc31f0d7d 0x14fc32645599322))))) (q (q (q (q (w 0x38450685b108fa 0x162c2b6857b01b6 0xc5c50586a513aa 0x205435585c30576) (w 0xfcc47a40db8d46 0x203418b80db0d4a 0x47c4de43f38d42 0x14fe076888e88fb)) (q (w 0xd5426581290b59 0x3f40d5412983ce 0x1a844068a370aee 0xe841ff41ab8aee) (w 0x200450282508743 0x233c18d809884a3 0x2661e981e70152 0x2a64e2883b13dd))) (q (q (w 0x6aa130c49f04c1 0x13041d841ab8932 0x3bc0b3431b87ae 0xf4e1b084c48763) (w 0xc1415e892104cd 0x299a133c57911da 0x2af21ffc1cd01ba 0x9a41b8898104be)) (q (w 0x202c59c4269860e 0x15760918846898b 0x50a21bc10d086d 0x248c5ba45ad8e66) (w 0x120c24580108b7b 0x198e04289f08bb7 0x36e23b80db0aed 0x36c24a83f309ad)))) (q (q (q (w 0x1a9435485330cf2 0xc5c4d984770aee 0x11fc0b7846881b7 0xfce3ae875082df) (w 0x198c26bc5050fc5 0x1b82331c7d90fe6 0x18f41f986631732 0x11ac346858b0d76)) (q (w 0x1fcc3ec853909ce 0x1e0438681cd0622 0xe140b7865487e7 0x1f8c1c583a30752) (w 0x82428283c7078a 0x13fa0b7c07115f2 0x14dc069876d0476 0x1e7c33f84e508d2))) (q (q (w 0x1d441c5868d0caa 0x14941e389f112ee 0x2d943df807115f2 0x1c9c26b87810622) (w 0x1cec1f9816f03e6 0x1c457c87f30de6 0x5be3fc870d0fb2 0x82605685251455)) (q (w 0x161c2b7882d0cfd 0x2e6431a8869102a 0x1f6429c82090dc2 0x8263c0870d0622) (w 0x1f8c27e854704b1 0x110c15283b70a0a 0x10a421a868d0dc2 0x734104816f082e)))))) (q (q (q (q (q (w 0x14e4379870d0622 0x1e043fc87f30fb2 0x28c439e83d882df 0x14143f189bb0caa) (w 0x121c4db851b0ea2 0x1cec0b7807115f2 0x147a0b7c7f30fb2 0x1efc2ce831701ba)) (q (w 0xedc5b0876d0cfe 0x195422184e5155e 0x2be40d8870d0d1a 0x2cb2104c5a300e2) (w 0x1c457c82090882 0x103c1de42598b46 0x82421482590b32 0x2be42d185b50e4e))) (q (q (w 0x1fe4379816f00e2 0x8265cc86da82df 0x2e0212cc4290811 0xc2c0eb82a504da) (w 0x205449087d883af 0x1e02136c8010d82 0x262c4464311960e 0x26dc46e43a388ee)) (q (w 0x21a440a8286876f 0x26dc07483d0850f 0xb415b825887b3 0xade28b8012805b) (w 0x290c1f9c6ad0fc5 0xfba204c4b50022 0xb406783bf0092 0x1c41f98847074a)))) (q (q (q (w 0xb6204842f0712 0x1ab4024c5050fb1 0x141c3f940cf89f2 0xb601680cf0fae) (w 0x33e3ec85050fe5 0x1dfa1dfc3f30d5a 0x12d400840138026 0xb6016848508fe)) (q (w 0x21da1f9ca4b0299 0x95e12b86e10f1e 0x12dc59c83e71085 0x3ac07283d08813) (w 0xaec184897081d7 0x26041f1822487a3 0x17a2112c30b0b12 0x144c567440f9296))) (q (q (w 0x10be4e687a28853 0x1a92130c2610aed 0x15bc2c3444188ee 0x296c4dc86b688d3) (w 0x296427d8348890b 0x203424b810314ae 0xdc225ac0df104e 0x16fc393417782ee)) (q (w 0x143c3f944e58ff6 0x13f642881a689f7 0x178433c8b710255 0x14ec451863e8257) (w 0x12641ef881708e6 0x10ae215801089ff 0xcfa282c1f309cd 0x10ec31784490206))))) (q (q (q (q (w 0x103a28fc8370afe 0x11cc2368263129a 0x26040ed893d0d9a 0x18f42bc830b1162) (w 0x19e435088270d56 0x2392131c5770d52 0x4341e8440f893e 0xcc40d045378652)) (q (w 0xbf418641a19252 0x15fe12f88a88a8f 0x10645680411041 0x2a2a173c2e70ab1) (w 0xc9c54745998082 0x32c30088210bfa 0x14da065c2bb000a 0x2bc44564537837a))) (q (q (w 0x16d619c880f104e 0x18be49088291251 0xfd42a784a707f9 0x2a321fec827101a) (w 0x9ec2bb45418a82 0x1834337847a8a9f 0x198e195827a8c7f 0xe12126c24d0ab1)) (q (w 0x48c3cf42138426 0x1243f143858232 0x1012352c7f30d17 0x1db4393870d08ee) (w 0x14e43ec44058af2 0x6060f681808d6f 0xe8a037c06f0ab1 0x102c05543a3893e)))) (q (q (q (w 0x954159800f0192 0x162a007c0750406 0x156203ac31708ee 0x9242ac40ab8b36) (w 0x5b60b683be8493 0x84e2228a290425 0x956193832114f9 0x9de31182771159)) (q (w 0xdac1ff82790c31 0x1aac01c863d0b86 0x15dc33b89450d9a 0xb7a159c0dd0612) (w 0x26a402082df804e 0xffe5608820877f 0x102e28685230fc5 0x111638681cd0de5))) (q (q (w 0x166e3e7802d0f65 0x12642518b711341 0xfb235fc1c301fa 0x79403643ed8a66) (w 0x36006806880db 0x2a0a00bc489002d 0x131c32b4069890e 0x14ce0fe86f68913)) (q (w 0x3a343c52d0d0d 0x14bc41b400b8016 0xa4e0f28292801f 0x132361c08d1741) (w 0xc2c143404d817a 0x9c6138859c850f 0x2a4a37bc5791179 0x11b4179472f8616))))))) (q (q (q (q (q (q (w 0x1cd62bc893c85e7 0xd420c9c1f10325 0x70c27f41f1884a 0xe661cc83fc86a3) (w 0x1562157c2af0ab1 0x88c2ac42b18562 0xaa615485588447 0x156215ac2b50ab1)) (q (w 0xaac2ac42e185c2 0x20604085588557 0x1562042c0850ab1 0x1ec2ac4087810e) (w 0x1de03b855880f7 0x1562035c06b0ab1 0xb942ac407380e6 0x8d611a855885cb))) (q (q (w 0x156211bc2370ab1 0x8ec2ac423d847a 0x1fe03f85588477 0x156211cc2390ab1) (w 0x92c2ac4245848a 0x91e12385588497 0x9420a0c0f70281 0x14b402c42519292)) (q (w 0xff6236875680b3 0xf0a27fc23b0a05 0x15bc5b34503810e 0x227a2acc5350aee) (w 0xb8416b47378616 0x1d2e1a6873d8476 0xb5c1ba82351205 0xb84098834d1106)))) (q (q (q (w 0x186c1314235859a 0x70c20c461b8aee 0x1aac2f181ab0d7e 0x1aa433c86a1101a) (w 0x6d411f44198aee 0x1c7c00686da8d7f 0x84164400d8e0a 0x91a3a7c0df0286)) (q (w 0x3c41ab47518476 0x32404f843307de 0x27e24380bf0186 0xb9403d8aff07dd) (w 0xb940438248817f 0xb64111834a8187 0x2c42078c2e10492 0xacc33b86ab0042))) (q (q (w 0x88e06e83090aee 0x37446942b3839a 0xc2c379870d088a 0x111608f845086af) (w 0xf3c39f89c90f5d 0xe9c4cb43cf87ae 0x21c09281531496 0x106c24e43a785ca)) (q (w 0x127644889f488a3 0x1cfe11d82e11235 0x11e06480470189 0x1a3c34e85bf0ea9) (w 0x1db2062c42f0b46 0x168c06287bf09ca 0x139603d8a52818b 0x29440aa812107dd))))) (q (q (q (q (w 0x41c28b87a68d1f 0x178c07e881f0e9e 0x181c40686ab0b86 0x20542bc88ed0c96) (w 0x23942c68a230d46 0x15dc35088270956 0x41e35a8b430dd6 0x8ec18980f505b9)) (q (w 0x1a3c03783ee8627 0xb8c29483128dd7 0x1a8441389290ee6 0x16fc3af84ab0aee) (w 0x41c29187190f62 0x9c10541078a22 0xaf453f82c70a23 0x14a62fa85af060a))) (q (q (w 0x23142fac0e507dd 0xb8c0fc89891226 0x15c2064755824a 0x27da02bc12505ae) (w 0x27f42fa42d780f6 0x1036092815502a2 0x17d606c82bf0591 0x5aa3abcba3136d)) (q (w 0x1e843ab897f0906 0x45608d811482d7 0xfba08dc329116d 0x1402241c07f00e6) (w 0x27ea280c3a9047a 0x1f32090c1210472 0xb9c3a4475d90e6 0x21c3a4478980de)))) (q (q (q (w 0x10440db474985ce 0xabc07882108823 0x3c611d824b0492 0x91a108c9850d1d) (w 0x21542c8478f842a 0x2fe11d80be8b23 0x44c1178277157d 0xaec121804106d2)) (q (w 0x170c311863d064e 0x2e047800a8227 0xa6015802910c1 0x2a1c015c5af1539) (w 0xc32047c5391712 0x45c5524243860a 0x9de11c82dc822f 0xc361978551124d))) (q (q (w 0x1f1a1b4c497161d 0xd54005455196aa 0x4421c828904e2 0x131459c8409075a) (w 0x42005c4b70e76 0x42138c3d50512 0xa2620484c50636 0x4cc17184e50dd5)) (q (w 0x12f40084133840e 0x11fc12c42e39666 0x119a1eac4ed09d2 0x102648583d50976) (w 0x1be037807b07dd 0xf3203dc3610b39 0x17dc34444399652 0xfb43f7447f8416)))))) (q (q (q (q (q (w 0x1316533893e8977 0x31c04a80a10021 0x10b40084047808e 0x11e02380a18866) (w 0x31e0ff81e90d95 0x572112c47f0449 0x7e4450415d85c2 0x8640758010885b)) (q (w 0xe84110811f05d2 0x106c4be40eb8e76 0x67424981628443 0x1a1c1434163834a) (w 0x82c2ac419d8486 0x253c55686870bee 0x1a8c40a85c304d2 0x6962bb86ab0c7a))) (q (q (w 0xd0c2be822514fd 0x107c0ce80df034a 0x9e4294860f054e 0x1aa433c8a7706d6) (w 0x20542e181db04d2 0x15dc355863d0d46 0x243c347419d8616 0x6960fd808705ca)) (q (w 0x18f413484d31415 0x1a8c40a86ab0b86 0x203431185d512b2 0x8a401382bb0d42) (w 0x15dc35585c3068a 0xa9e0ea8b50844b 0x91a1d0c227048d 0xad4574441f856a)))) (q (q (q (w 0x251458686768867 0xdec1548b7688ff 0x219c008437b8402 0xe94043897f0912) (w 0x2e2d1800b0913 0x79404982b10191 0x1ac0978aa68563 0x1742097c3af047a)) (q (w 0x188c07183bf0a26 0x38e01385770d56 0xbfc20d849509b9 0xa9e0ea82a714be) (w 0x29fc12185390a21 0xa6c2fd860d153e 0x76c53b8a8504d2 0x205435585c30c7a))) (q (q (w 0x15dc35486790d46 0x32c07143af8616 0x17b42d840cb843a 0x12644d840e38bfe) (w 0x34606c80d0877f 0x2a1c2b68ab51515 0x14e45c4891106b6 0x1a8c40a86ab0b86)) (q (w 0x14d4214830b0aee 0xaac14a44e98576 0x155c11b83630146 0x3ae0f180ea8557) (w 0x24e21b1c47310f9 0x16b430344ed860a 0x8bc26289ac8a23 0xfba262c1db0576))))) (q (q (q (q (w 0x156a035c06b00ee 0xbf426245138f42 0x13160ed8b3b13aa 0x1be20fec1fd07d1) (w 0x1d6a1f4c7630296 0x88e4d986f90446 0x14a635686571479 0x88e37c81cd0445)) (q (w 0x5ac200886d099d 0x133e39d87a10eae 0x11021f4c3e90dcd 0x1ccc3534441862e) (w 0xb5c57f80d48a6b 0x35617281250476 0x21ba16bc3b31479 0x155e3568a3d0912))) (q (q (w 0x155a2acc30b11e5 0xf640794557923a 0x14c03f83e7071e 0xe9442383c3077a) (w 0x1ab4029c73b0712 0x131c2608011147a 0x24742ab81390a52 0xef610585f481e7)) (q (w 0x299a1e1c2e50de5 0x24921ecc63d0b86 0x177a1f3c63d0bc6 0xafc15e805f0872) (w 0x46c3b644c18c9a 0x1154447890101ae 0x1e84267816b0caa 0x1cec01f81c90ff6)))) (q (q (q (w 0x1fec27887e2807f 0x21c424684cb108e 0x1f6401f8727034e 0x1c343f98b45136e) (w 0x11ac3fc84770616 0xa7c0138a78807f 0x8bc45483450642 0x188c2e18a8906e2)) (q (w 0xa7e15d830b0c7a 0x2d12267c5d90fe5 0xfc3e684f1805a 0x11c04683ee807f) (w 0x103201ac1ff006a 0x49448981390786 0x9b2023c1390786 0x123425c87270662))) (q (q (w 0x16f2136c7f30612 0x1cec1a6813103ce 0x2bfc03f8a2c8787 0x103639d823b01e2) (w 0x127c39381a71689 0x14a624684770e1a 0x23b44bc84131001 0x19d43398815104e)) (q (w 0x209c4ab44138af2 0x28c11b86b1052a 0xbec48180bd1242 0x1cec15a812f0526) (w 0x275c37087d909ae 0x11ac0c587270826 0x1e743f5803f0f02 0x11dc386846d08e6)))))))))) (q (q (q (q (q (q (w 0x10345a240a38fe6 0x70c21288410fc6 0xf0c29987270dc2 0x14a4051876d05c2) (w 0x11dc386803f0f02 0x1fe439d87f30af2 0x1bcc2c685a5099e 0x1ccc0a240a38f9a)) (q (w 0x23403b8192817b 0x64e39d81e7166e 0x594298804d031d 0x13639d81e701d2) (w 0x1162074c1e70469 0x79c43883ef00a2 0x14626583550252 0x5ac32a80530d15))) (q (q (w 0x1fcc58987af0f42 0x11dc38680a30ff6 0x28e39d87cd0ff2 0x204418283370bd1) (w 0x3ec1e68af511a6 0x2bd418a88d28253 0x4a607d83cd0252 0x28e27884cf0145)) (q (w 0x5720b2c2e105b5 0xabc1a5415d8e76 0x8b20c7c73b1212 0x464037422d893e) (w 0x20e40ab8151046b 0x211a11bc0a3007e 0x1f8c4b087ff070a 0x7e43ec82370a12)))) (q (q (q (w 0x1fe423b870d01da 0x1e04051846b0f9a 0x139421f4295807e 0x81c41c823702da) (w 0xfc3c080a3052a 0xfc0168520807f 0x28cc3d7403f852a 0x1d2051c7d9081a)) (q (w 0x27542e186bb0d6e 0x28a11bc31701ba 0x1a2c11b876d05c2 0x1c340e787f9062e) (w 0x1fcc3e686f3007e 0x23403b8b968147 0x79c05281b710e2 0xabc55d41b7856a))) (q (q (w 0x3a617080e90262 0x181c02f88db0179 0xc542f185b50282 0x229c33e8673060a) (w 0x2f62bc84211172 0x195c42884c300a5 0x21c402683ee839f 0x1dc12b404d8326)) (q (w 0x6dc22c834710e2 0x176c42883ab014a 0x1b84097804d0916 0x2f2026c73b03ce) (w 0x73c3d7804d03b2 0x1fcc3ce87eb007e 0x13e4379818b0e4e 0x1f343fc80a30d4a))))) (q (q (q (q (w 0x64c0db85da809b 0x1b84265835500a2 0x1460e181d90e4e 0x1de3f981cf0a31) (w 0xcdc16a827f02c5 0x13b402f85e70c0e 0x17bc40a8a0b028a 0x19d406c86230bc6)) (q (w 0x108445c84df0cfa 0x2e2052c0fb0576 0x1ebc32b816b00a6 0xfc03b8727014a) (w 0x5d43f9879d0fd6 0x1443fd873b0de6 0x1bcc02687fb0d4a 0x1363e687f90146))) (q (q (w 0x127c3ec85391031 0x1cfc3f987fb0af2 0x1c9c35281c3007e 0x1fe4026876d01d2) (w 0x1363e686f30146 0x181a028c88913a9 0x1fe203bc305062a 0x28e3f986f3046e)) (q (w 0x1941458ab106dd 0xf640a38ab701ee 0x18f421081db09be 0x196396867d0bc6) (w 0x233456184291511 0x37c3fc830b0532 0x1cb433e863d00ca 0x1e743f5803f0f5e)))) (q (q (q (w 0x1f343c087f303b6 0xa7c02987e280cb 0x1e840b586bb0022 0x227c29c87fb02e2) (w 0xfc3ec87f90616 0x1bcc0ed879d0fd6 0x1f3402687810fe6 0x28c38680650e76)) (q (w 0x1963e6804d0de6 0x123415685130ff5 0x19e451584d90176 0x1ae420e84250c7a) (w 0x14e40b888b30d76 0x1fe42d487d90616 0x76c3ce87eb007e 0x1cec3e687810fe6))) (q (q (w 0x134032876d168a 0x1363f985d90de6 0x196471895d0351 0x28e3468ae309dd) (w 0xc5c06e813d13a9 0x2e627083c6814b 0xd1a05ec73b04b5 0x1cec46340f78e76)) (q (w 0x4f639d8902825f 0x19620a3c73b1261 0x1cec1a541638e76 0x6a639d85b282d7) (w 0x2aa20dbc73b084d 0x1cec04141cf8e76 0x8de39d84008107 0x2ea12bc73b06f5)))))) (q (q (q (q (w 0x1cec07840bb8e76 0x136278804c81e3 0x11f412dc0e700dd 0xe8a13fc11f105e) (w 0xbc1c24295837e 0xad444c80c902ae 0x105c21286e10406 0x244c1f7402f810e)) (q (w 0x32608f81ed0302 0x3243fd82950e4d 0x1fcc41c8489005e 0x133c0268a290f02) (w 0x1c345a287f90d4a 0x102c3d7402f8f9a 0xa5618c87d88193 0xf3a0b8c83502e1))) (q (q (w 0x2144222429f898e 0x219c3fd899b0e4e 0xe9402680870912 0xa5450a876c855b) (w 0xbc5a286a5055a 0x1fcc386804d0f9a 0x21ec08f8410805f 0x15c3b6833b0e4e)) (q (w 0x206c47e831f091a 0x15e42c486b1104e 0xfc3f182890ff6 0x15e02687f9040e) (w 0x200c24684e50759 0x1ac4413884b0e4e 0x2c3fd85790b12 0x1343fc8317007e)))) (q (q (q (w 0x2c099876c8017 0xc5c3f9883900ae 0x2cd402687810ff2 0x23043fc400b8fe6) (w 0x3d42eb872680af 0x1cda144c35f104a 0x212c39387f9037a 0x6f63b6804d007e)) (q (w 0x1340de82890ff5 0x2c3b682bb0612 0xbc0268b5701aa 0x29943ec41bd8e1a) (w 0xaec42587270652 0xa8c184804d0eda 0x1c34017800b037a 0x9b43fc41bd8fe6))) (q (q (w 0xbc005804d131e 0xba005c1bd0e1a 0x1340de812506be 0x6f400587fa837b) (w 0xdda005c02f005a 0x8d40ab402f81ee 0x2c0fc80ed14de 0x13409c8849009a)) (w 0xf78f02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,212945636025492529259076435972),(5,118207969951797),(6,662084122818347024),(7,277332120254960645426268094510),(8,14631420108),(9,7516782656),(10,119860593524871),(11,1013431975707648145),(12,55616491349508640773226512),(20,1387146622072692741),(21,311992928795602617047980539934),(22,15101255881),(23,77378373745326615627563167),(24,8117468200329144336445),(25,123708883902597),(26,557138911773334887366260826248),(31,118205553811509),(32,1396149973036736519),(33,56826647007791321735487001621160362056),(35,64986515033279558147047464),(36,8053989479),(37,716158662146629732),(38,118207701516341),(40,37783433282875301598502932),(41,69823509831547605520416808),(42,100615582826617),(43,38387822500305553693532213),(44,4259615217133407014784872632749628052252082220),(46,648584318716813319),(47,14647043593583743614985),(50,968384433085472925),(52,1013431975439212689),(53,80274080735272),(54,7564070381167729320071),(55,84122438541352),(56,123708817088660),(57,110510113611816),(58,14020088505352818434077),(59,14610384314609596538926),(60,515043811359123902082040602744),(61,1153061707239055519),(62,7416311779893550694533),(63,110510113595432),(64,84122371432488),(65,64987179291706597158600849),(66,110510650499112),(67,110511187370024),(71,4237560836534741507698143945603796934385319966),(72,8707854109071897665669),(75,8301958157964865118341),(76,66195809783272061550067844),(78,9961593115210722435078),(79,37388594299174745987514565807337209992),(80,123709689569425),(81,77379554472067415682457720),(82,309501634506863772821818097672),(83,309519165997544756919495245870),(84,37781219506949420338094105),(85,7121271966051916087336),(92,9482639885312393248904),(93,1040449724912951432),(94,12483674284),(95,69823399006939383589814312),(97,7416415367633520762920),(98,77681785908953378146664606),(99,1013398437380734992),(100,126457259950193),(101,28317943562667428423004941529295202814494670782485),(102,15827698258648691277843),(103,983143),(104,1137427850138715038540824165224344636293718020),(106,1040449723704746024),(109,309521583406448604964677025821),(113,8052884166304888524987180295176196),(116,7932969247039175237672),(117,631414407214804135342618419353),(120,8523265057949247143976),(121,17114521721),(123,968339894877724712),(124,15089828501747556081668),(131,60452120723882431667167285),(132,14647106643980540108804),(133,124834577955048838641868832),(136,1416267477408951249535312181486815401545711640),(137,8782545827966073633790317451190319),(138,87421443301508),(139,1148524020133732499),(141,19647258425753687946420244),(144,9408708772935536533544),(148,1393940869587135592970714540116970626217091078),(149,4783680005045774749157731231672740740323229702),(151,9445602261634255151261),(153,1013416031312617512),(154,7895918115861831000198),(158,106115557081245),(160,17614339893547377029035551396993376275),(163,9445881505701738938527),(165,4612231007312170688537),(173,2150128559605231334346751075393563),(174,9408852893623183974440),(177,7416415360485822627972),(178,968380035038961704),(179,123708816654469),(181,106115691372716),(182,14429659271),(183,9408852898019150037112),(184,11843372704654755897397),(185,981886983952621719),(187,29231281732643855111468430980750954842354535055392),(191,703187724824897537175839735820),(192,7416460413525063573639),(193,60755311558117602966560900),(194,572025880273715260),(195,10537312390),(197,38388006895662307666550809),(198,123709756268701),(199,633883637832396105710568710184),(201,66498041238175718642327592),(204,103366367625806230646415382),(206,1405117108797735055744458556190224511651872793),(208,38388006850631809420754975),(209,178283314408939000453610389508),(210,8301940157310250983464),(211,999917328266420381),(212,549700692219197856098387468438),(213,309521583738535051881183698969),(214,11363685274753373151252),(215,38388006882151508784439321),(216,1153045214564720797),(218,114859316629765052390809620),(219,122060220391556),(221,10330568523584068886553),(231,105015240130715),(233,38388006895683748143276049),(235,309519165960538665034744758289),(248,4169401061503622676497),(254,4543769842967571968301209161416840),(260,96719378794475644867059741),(261,10773348923201055662084),(262,10847144907794660253702),(263,213861857525859),(264,828762947488784520),(265,69823399088004176815374468),(267,118210990096505),(268,140202431144086),(272,12987016787981033013279),(273,3894673301227992154271609306652697),(274,11419330881028531043200723391555224045576769470488),(276,4612230989720119058468),(277,314474552821352054828417941533),(278,314470925933356861686712442911),(279,11437445232199360462895),(281,1751949738842415122),(283,968384434159108228),(284,100616522227752),(285,127005875298344),(286,127004801294376),(287,262462633466165444101101944862),(288,1040435979809448071),(289,1387177408666705940),(290,828759099600830504),(291,792724804889280552),(292,828753601908244520),(293,828759099600601128),(294,828759099466383400),(295,1000352270494138392211066626080),(296,519972560685161018099072178292426002497566),(297,1806001728584532012),(298,2150098845719631841347877252292612),(299,77379554359468630515884072),(300,123709689569481),(301,84122639867944),(304,38387859362265205253349407),(305,63140905975324751463609717000071716889),(306,299612320325443395514253123604),(307,517280375573839722553609328850655772876806),(308,7708108024104677745792057365340192),(311,6383316631413488566420),(312,9445881510652964077758),(313,8744747588420203946132),(314,262472305979671133941301526556),(315,828762946817548328),(317,933445177628094913627862581301),(319,7932969247588931018792),(321,93394205601230858849075253),(323,15385147566805177770004),(325,1823994134176776196),(326,557139515682824359171301998732),(327,29319919527919614054105110),(329,66497856770734981546819697),(332,2535581005434293326926522182180889),(334,122105418783589787157012497),(335,9408807865321276768328),(339,58492522465415955934079103328558964765),(340,106114751782952),(341,9408879905323732836392),(343,106114751766568),(344,62870525909568882736169000),(345,36573917050359472051167257),(346,106114751537192),(347,106110993080392),(348,864796143695265936),(352,4611978784842451255318),(353,262474119257666047147497807878),(359,113949781466451338357882935),(363,991305),(367,1365185175439756402694),(368,106115288719400),(369,9445746398264686805151),(370,101717107744808),(371,106115288473640),(372,60755606805102523877343380),(374,124830113842983000930181145),(376,130870721258093759498174490),(377,4612172460519565484064),(378,66498004403236016451911820),(380,855787295844065437),(383,435580207154399965940830382033066233430045),(384,7121271975399778410631),(385,6247244621162348395399592877989894),(390,14093884498193162969135),(391,314465182133594508309005803540),(392,84631891463228132818100244),(393,1022608294705032899583736995880),(397,1148544363515273416),(398,1540284404982276118),(401,14352044306644888551455),(417,311992928758686608703401328670),(418,11363757335096324431892),(420,8376949633909195151582347344945156),(424,37783101264014817846616089),(425,421998989709006407024954881336051130081284),(427,386283236050410487797657280534),(428,140200551833772),(429,8782545832198088765692615363829798),(430,11363649248705133297709),(433,12987070839973862809632),(434,1144019320927789214),(436,103367843513969610435272711),(438,2535581005434108737882547497992209),(447,126454441386014),(450,968358042658701432),(451,30830486416546752706707495),(454,11843381705806361255968),(455,990906826919846020),(457,3579060206902842753046),(458,279805582297442755326731616278),(459,3468379739159299039239),(460,15237582630763155349583),(463,12027736546106405347334),(464,792723703497818151),(467,64987179219649003120427048),(471,170161290326080236404893388718884895653913),(472,123708816695429),(475,8117472702278967279736),(478,6247705145132758196074212579500036),(479,12987016787981569875985),(486,15053020595190753755202),(488,19647332212729982784610326),(489,1153061707037728927),(490,1153045214564786336),(493,224307217989731),(495,1585320401457225760),(496,114860939934234693262360653),(498,970638686314141785788682256390),(499,130872972229247861686247449),(500,554652149480711595650594553909),(501,208915598762076),(502,208920095203435),(503,9798992004),(505,455610297282771298690152841336),(506,1720444885033164879),(507,4686036011199792324653),(508,1720444885033148487),(510,12987070831177366765599),(511,38387896201690914952224790),(513,4612122917624860639254),(514,55011954666224288915193953),(515,9408879922918737567889),(516,1153061707440529568),(517,15435964489),(519,1720444883153936415),(521,480499806122379202895107205605555138125877),(522,983018085378861543177628884996),(524,2535600813986079145012858234069017),(527,7121190900159715803176),(533,981899631423725713),(534,7121271961105254645893),(535,117661166936150),(537,58337681405931762861875240),(539,37782141889190203077427231),(540,2292174755704676234238833057022001),(544,4612235524108890578973),(549,1540298698364862486),(552,106389641527147772424486943),(555,37783433354932895636430868),(560,1801492083522560018),(561,124826092304153396034289690),(562,37783433354930146722947097),(563,1148541615004565708),(564,1711436585125773363),(575,1012671525351515131394750840849),(576,114859316620756203868667949),(577,110510717607976),(578,572025880273846364),(580,9408879927316784029736),(590,67128305961886399807326534551321444372),(593,1540281106178498585),(599,57729417890313586323169300),(602,8376949632397779478530741355356181),(605,25502941291),(608,84566322181403751128929602548857719520970731082162196),(610,239480748289214317293922960971255915384098601501401108),(614,14130777986341253455932),(615,983081),(626,8301904129062719234088),(628,93547158655446502108331106910108876375853081395789828),(629,633893310308972276954982228088),(630,1711436584052023349),(637,8053907497),(638,7933018796530680963192),(639,127006882062376),(640,1071983718397173800),(641,905332389907210280),(642,8302034753246813479057),(648,381133864561177880724290206187597267533828),(655,1287478150374316017536874433139160242727141289780038029718103972364313),(656,13422755881),(658,925737),(664,8117414157133750182035),(666,983018085378830016879719030788),(667,3210026233041367851037),(670,262474421489161483201370275844),(671,112713432015001),(672,8195034352693138748563951972786239),(673,62569327638966539927036037),(674,4686035998005518393373),(675,1387144423317872660),(676,1013420430231478408),(679,314474553374921016274036703285),(680,126458870571104),(681,1769950938648330244),(684,864776898751209525),(686,1040449724912705671),(690,828750302635278470),(698,1878068121400131634),(703,11363464595622852960301),(712,38387896273750158727315488),(713,10268876934),(716,421967749321867146498696024031951474458663),(717,1144032511308595272),(720,1148544913472086175),(725,299611715862578624195939508249),(728,1787965337157812228),(730,15237582629110666403887),(731,479138343962291102634094280808997119688736),(732,1842008532686258180),(733,38388006895682650443800607),(735,69824827285535),(736,3514653),(737,3547445),(738,16624574865262901811396616),(740,3318031),(741,3481873),(742,3547409),(743,14794766178158820032578),(745,3252501),(747,19647258425752038611853334),(748,8053989417),(749,14832746653),(752,3514649),(753,3547417),(754,3219739),(756,262470492037476332793191841836),(757,3547421),(759,3547423),(760,3318049),(763,3252517),(767,3252519),(768,767611684168060962188527058950),(769,14942340130748496445506),(770,1787978535861379090),(771,1783483730447679532),(772,1801489334743490578),(773,1819512527466643500),(774,1842030525603495980),(777,19647258394216945212899336),(778,3121461),(780,51177427936563469212387987540404125700),(781,2576175541247500678881636755349529),(783,3137847),(785,3547447),(786,1010196854899879905402200621122),(790,122060488827037),(791,314474553079768619039928582175),(792,9371914363979785339006),(795,12987070831177568362525),(798,3547457),(799,2150173130585465920230045904109596),(800,3252585),(801,3318087),(803,3514697),(804,3318109),(805,1720444885033271343),(806,14610298737421724516418),(807,716156463525953590),(808,8264965591174996852832),(809,85766269542453),(810,119860593524856),(811,127008492937417),(813,824242854582845560),(814,15237447501881062907935),(815,1013432525396369528),(817,933445177628094913627862523957),(818,3514711),(820,12986944727638753157151),(821,119687567288493311217205314),(822,4686035992508094652447),(824,67102393575606632236327047),(827,544953148775759880),(828,3514721),(829,11437373174605322559519),(831,52),(832,17046683769),(833,3416421),(834,12214804534),(835,33853944789819433645621292),(837,15436021873),(838,123709890871416),(843,13422764145),(845,1860053722890649650),(846,109963377582134),(847,1015929),(851,1396146124611698710),(854,1884281),(855,47152793000966896682016823),(857,123708548292741),(858,13422788729),(862,38388006850631809420746777),(863,34714098374253731756666083382361450205231007907860),(865,66800272769640569601327237),(866,28412966809694825110355993),(870,544971293066657824),(873,19647258416744840498020384),(882,833201119059836952),(884,29319919527907518755242016),(886,7895909108658213396501),(891,38388006945207401125765145),(918,106389641527147772022104089),(919,314474553079606475708776751124),(920,11806479192865823432752),(921,14647012062339038109700),(922,115464222261430136812830767),(924,12986944727638752878617),(926,8523265061247782141992),(927,1148544911525994536),(928,11363757329598631878676),(929,1445708813008764960),(930,8523260544995784310824),(931,8523296573793340145704),(932,497710232108898555647209308190),(933,8523265057397880832040),(934,8302025738900263403679),(935,93097618525725993520513029),(936,8523220017553651859496),(937,123314603042287727034376258),(938,968380035038945433),(940,4686017983607143129113),(942,1835104),(964,477891102111388306520408391710),(967,792724803009445925),(968,8121098307),(969,12987079838376621506589),(971,12885893184),(1001,8121098347),(1014,6936696433977169444957),(1023,120959769190533),(1024,1720444885033271358),(1027,3579060201952221798408),(1030,3383639),(1031,3383607),(1033,14093884498192760234015),(1034,3416445),(1035,3121505),(1039,1540282755446104086),(1040,1396149973036736534),(1041,11437373172956055117855),(1043,3383679),(1045,38388006873161902521286687),(1046,11363757328498918924313),(1047,7121271962204766388360),(1052,833250051756654632),(1054,2629941),(1058,1148519072331456662),(1059,127008023060630),(1061,123709487833241),(1067,55616233081574212350754844),(1068,869283249036443676),(1070,114362699776135),(1074,544965795038658580),(1075,112713432350856),(1076,3416373),(1077,18135842874288826065534996),(1081,15033376864),(1084,1013396238090027144),(1088,6936816843472422781061918690951172),(1090,1040445326731427912),(1091,1711437685778645052),(1093,279804976653788186213557207060),(1094,14020097521897922011165),(1095,112713432014996),(1097,7416307274094698725521),(1098,106389641527148872808505361),(1099,114362699776009),(1101,11437553318590417354790),(1102,38388006882169101574660118),(1106,38388006895683748143300637),(1108,1387141674270367780),(1109,1540300898059345987),(1110,1396149973036736550),(1111,11437553318590417379366),(1112,1711437685778513980),(1113,37782916796576829731733536),(1114,67103463518288104782012558),(1119,37783433354935644281241632),(1121,3121433),(1124,12987016787982039916561),(1125,109959552278600),(1126,4612194975767178092576),(1128,140202430685341),(1129,18135916674775919785852948),(1131,314465182133603519358027694100),(1132,124830114095222515898785879),(1136,29319919505397767626555414),(1137,100615985537171),(1139,11437274089915827929119),(1140,11437260579116744433689),(1141,14020088513050473963612),(1142,14020088513050473570349),(1144,11806353092076122742801),(1148,11806479192864883712025),(1149,115465033918148489311936534),(1151,118210789040275),(1155,14093884498192089145375),(1157,1153045213423935648),(1158,1153045213624926303),(1160,14020088513050473963580),(1163,86869539692574),(1164,25502244924),(1166,991273),(1167,819742001116930071),(1168,14020097521898996146236),(1171,1720444885033402430),(1173,117655865270358),(1174,140754602934335),(1175,38388006850631808615440401),(1177,14093884498192089202719),(1181,114362699284613),(1184,123709488029855),(1185,1396146124343336982),(1186,544953148775776276),(1188,210015244607582),(1191,11806479192865621934111),(1193,11437229051169768464409),(1197,38387896201692564689485856),(1199,11437373172956055117849),(1201,7933018794881413316728),(1202,1040449725382860936),(1206,12618144951404268347417),(1209,1711436585126076507),(1212,1720444885033402462),(1216,14020088513050138124341),(1217,12986944728737324965905),(1221,14056855885013754445856),(1222,1540298698834763798),(1230,309514329740872988338164072470),(1231,12986944724889504325663),(1233,37783101264009320020279328),(1235,12987079838375883300889),(1236,544969643463712790),(1241,67),(1245,140203236384969),(1249,14647165178680061501444),(1253,11437553313092724842521),(1255,999917328669024391),(1256,1153045214564442269),(1258,1387141674270367764),(1259,12987016787982039588881),(1260,12987079838376688607257),(1261,9371959421421166788768),(1263,9445746397715199426717),(1264,11806488200064943775769),(1265,85770027982876),(1266,11806488200064943972400),(1267,1153061706366836926),(1269,93696436884977388666396697),(1270,62871706577752443885592712),(1271,11363757329598631878681),(1272,1040445326866129032),(1273,96718751479049958212427805),(1279,1148518521434792086),(1280,11806479192865823432736),(1281,103374594981762691779313686),(1282,2576128490155799620174094440783916),(1283,15237433991081979469849),(1285,15385147558008279416877),(1286,13909236889828251287559),(1289,11806208975238309601309),(1290,1040449724912951449),(1291,3579060207449779937300),(1292,14093884498193632993367),(1295,103366625956788304536084501),(1298,945896811412547764048678862926),(1301,905298849701363728),(1302,7416248718502241697832),(1303,11363649242107861958661),(1307,1540282755445891091),(1309,8301904129062719357064),(1310,1638521),(1312,1585320401255948368),(1313,1040455223679312073),(1315,2576128491667288936085707345477676),(1316,10330568530181138620424),(1317,707149264137011320),(1319,252559716987521837668862312452),(1320,828750302635253896),(1322,6789122481387425939592),(1323,15237433991081509568537),(1324,103367843486942513972305945),(1325,1711437685778645084),(1326,103374594950219900188172295),(1327,12987016787980898795549),(1328,1013431975908999325),(1333,12987079838376689066064),(1334,106390158108042179981795401),(1337,38388006882169101775986713),(1339,4464548950739721256985),(1341,3456759802610970293228846919682433648594984981),(1343,1387177408666705956),(1344,14093884496543895789647),(1346,8276094665860639745236720230613024),(1347,1711436585125765173),(1348,96718677692073663508422681),(1349,262474118076930293647676858374),(1350,14905541226988472623148),(1354,12987016787982040137801),(1355,4612230989719984799776),(1356,115465033918169381509677135),(1357,9445746396615218028689),(1360,869283245211238428),(1361,51177428023221085793878941840464576518),(1363,59847953106111429574983815),(1368,14905446628856175190060),(1378,725163654659670032),(1379,10330320810210796642311),(1380,725165861937610782),(1382,1013398437381013534),(1385,1153045214564819145),(1386,80273208180743),(1388,67102393472023290715431047),(1390,67133762608537995128238390456628027445),(1391,8301863596116719902868),(1392,716156463525953656),(1393,1013429776952729720),(1394,648584321401364511),(1395,1148540514217484408),(1401,15975272216736261414920),(1402,15089733919008555704326),(1404,1148541615004549240),(1405,1148541613997547677),(1406,127004733988935),(1407,968375087236694163),(1408,51510140682738183577860895747749429270),(1409,28317999314527931696611639795903146108757618139158),(1410,12987016787981905371153),(1411,10330568530181138620436),(1413,11806425167262682431505),(1418,905307647540011128),(1419,8818480529768602697864),(1420,1071983718800367782),(1421,10469974044),(1422,103374594981762691779411975),(1423,71334740861516989099909265),(1424,279803768797938281253037219872),(1426,1013430326641557663),(1427,8302034753246343667857),(1429,1148541615004549232),(1431,551314261484843848226273820464185927213077),(1432,8523301086194899755143),(1433,1153045214363123871),(1437,84629271732816998652125189),(1439,105561237364800),(1440,8301899612812734611484),(1442,1638520),(1443,1540300897656692758),(1444,62870046294216368882516103),(1446,17614339905927684190041041413173665798),(1447,232759023736076107084845989908),(1449,69820152100728444130148407),(1451,15436677240),(1453,250093206785087918140614320157),(1454,1720444882952609847),(1455,4828255632155160073100154185134072239816556584),(1457,107),(1460,8121049161),(1462,14093884496544566468639),(1463,14499438108649850052614),(1465,4686035998006323879967),(1468,269902968640626434001976442908),(1469,14020097521898996146268),(1471,1148541614467260563),(1472,11806425149670160539665),(1473,14942295096402295488540),(1474,37781330218940160975044630),(1476,114859316620751259287593005),(1479,8301967165713808564359),(1480,14093884498193834295375),(1481,828750302903738504),(1482,14093884498192760496175),(1484,11806479219254303629329),(1485,93394131737687874263891990),(1486,7708162438157607243237202376228886),(1487,16948995716527066676862577939511820292),(1489,121509860581509),(1490,2080894),(1492,11363757328497979400217),(1493,1961803823414759016182111563419314597774636487886028029956),(1495,76775054556173168778084512),(1497,12617996332615759814681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527208,get4 s2527208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5540a880e500dd 0x1c9c29f84fc837b 0x1d543b680f7045a 0x1fec026800b0f02) (w 0x15c3b6422d8fe6 0x143c005804d074e 0x1fcc3e687fb045a 0xf3400e85b8845b)) (q (w 0x66c24980b30162 0x114426d8231020a 0x172c33c88e705a2 0x18cc31c863b101e) (w 0xaec1528b0b084a 0x115200ec3290392 0xf7400e86e10106 0xfc14f82190caa))) (q (q (w 0x3dc1d987eb0f3a 0x13400583a70eda 0x3d45c287f8803b 0x1c9c0e48329003a) (w 0x3dc3b6836701d6 0x1fcc026800b074e 0x1f345ab822d09f6 0x219c4b1401d8fc6)) (q (w 0xba403e80e5046e 0x13400581e3023e 0x1f65b987f8807f 0x11c3b6805701ed) (w 0x2c026801d03f6 0x13202bc7e30fe6 0x5c37040839096 0x46c4e78015038a)))) (q (q (q (w 0x1db407b80d71496 0x2c02681fb008e 0xd414b8730802b 0x203c32a86e10c66) (w 0x2e141688097038a 0x540a780f5070a 0xc2c04187270652 0x2dfc25b806f0ff2)) (q (w 0xaec02b87fb0636 0x7ec023876d01ee 0x1454005804d003a 0x7401687af0fc6) (w 0x1f3452182588017 0xd9c01f872700fa 0x285407b83c50ff6 0xe9402680870912))) (q (q (w 0x2e267800b168a 0x4bc0f382af005d 0x8040c78256802b 0x7618489f2802f) (w 0x1d2017c0850a91 0x1f2a01ac82d0c2a 0x37c1a4403f805a 0xbec49084570d62)) (q (w 0x15e444e831f06f2 0x4fa023c5390206 0x275c515404d8396 0xb8418980f10ce6) (w 0x2c3df87fb092e 0x1b8415a804680af 0x104c39389d703ce 0x13e402b876d0316))))) (q (q (q (q (w 0x169438687d90d16 0x125c236847308ee 0x1efc3f5879d09a2 0x11e3f987fb0016) (w 0x16c51580f50099 0x8ec2f180f105ba 0x24843b686bb05c2 0x15e406e831708ca)) (q (w 0x962026c7d90a72 0x29843938083831a 0x8043fd848d0956 0x22d456c83b6812f) (w 0x1954034809902d2 0x1c9c18f874d0cbe 0x1efc08181af07fe 0x1acc10085790016))) (q (q (w 0x110c1dc84fe8133 0xb840788073076e 0xf7404b80990eda 0x1efc3f5879d04ea) (w 0x1f343fd846b0016 0x187c49340b18e1a 0x9bc12240b392be 0x5ac1b9813501a6)) (q (w 0x1cc16c82dd069a 0x5c078807f145a 0x80400582e10476 0x20545c4863e802f) (w 0x1b0419c83330b86 0x129c4bc83ff0d8e 0x40c05883c90a96 0x13438680170eda)))) (q (q (q (w 0x2c3df87eb0fb2 0x1f8c3e687fb0af2 0x1fe43c080470092 0x1ce37987f3168a) (w 0xe24038885d076d 0x1c3400b876d0132 0x116c23884a104b2 0x1f3402487e300e6)) (q (w 0x1bcc00587bf008e 0x2d143fc878108d6 0x1fcc29287f30ff6 0x374260882c808f) (w 0x93a039c30b039a 0x9d40e68073107a 0x63457140738c06 0x13ac31e8b810dc2))) (q (q (w 0x11e44c0870d0d76 0x1f3403983dd07c6 0x1fac3ce845d092e 0x169c2bc87f308d6) (w 0xc2c35e872706ce 0x2c3d787bf0ff6 0x76c3a1824e8163 0x1ce30180730842)) (q (w 0x22d405b80b5013d 0x1b8418f8ae300d6 0x209c5c088010a4e 0x7a447184eb0c7a) (w 0x1c3435d86b10cbe 0x11cc23c89810f9a 0x1fcc23583dd07c6 0xc2c35e87270af2)))))) (q (q (q (q (q (w 0x1efc539876d0f5e 0x2bf44bc409f8016 0x1ac44068827088e 0x1fcc11d87d91242) (w 0x17643fd8a730eda 0x2c404f807308be 0x1efc18587eb0f3a 0x324379800b0f5e)) (q (w 0x11c3fc83670b4e 0x1f32039c7f30ff6 0x1a2c11d88d91536 0x2e044f586e10eda) (w 0x1aec358863d0c46 0x11ac3ec851b1242 0x1fec18586bd0e4e 0x169c039800b0f7e))) (q (q (w 0x11c3fc86f306ce 0x24443ec40738fe6 0x129c4bc86c1102a 0xc2c2bc80730a96) (w 0x1fec3f980470ff2 0x1412023c00b0f7e 0x153405940738cbe 0xc142538a47140a)) (q (w 0x291c04c409f862a 0xccc10e8071090e 0x257c45480d70f9a 0x1e7402885b505da) (w 0x15e400587bf0fd6 0x15c3e640518fb2 0x1443b68017802e 0x1ac4379804d0e1a)))) (q (q (q (w 0x23ac35d85c30c46 0x146c3fd85790fb2 0x2e4412840518fb2 0x15e18a89cb013e) (w 0x149400bc0170de5 0xc5c38680570eda 0x1ac4311882700a2 0x1e743ec88eb0d76)) (q (w 0x2c3df86f30fd6 0x1fcc02387fb0af2 0x262028c7e30ff2 0xbb43e68487012e) (w 0x13438680170eda 0x1fec379800b0f7e 0x1ac41ee87f90fe6 0x15e43f9853b0b0a))) (q (q (w 0x146c3fc80470ff6 0x1443f187d90fe6 0x2ea200bc781168a 0x17942a9815f0436) (w 0x40419f823f0c4e 0x200432582ef0206 0x118c5a384a3146e 0x1ac42e1880d104e)) (q (w 0x15e43f5879d0d76 0x2c3df843b0942 0x2004325823e809b 0x128440688270946) (w 0x1345bd87d880a3 0x1fe43f980470de6 0x1fcc02480170ff6 0x277c31680a0802f))))) (q (q (q (q (w 0x169c11d83e70e1a 0x188c4f5876d06ce 0x19e439687cd03e6 0x18f45c086e10d72) (w 0x20ac39388b10d76 0x1fec00587bf0616 0x1fcc29387af0fe6 0x12f4051404d8f5e)) (q (w 0xd9c2d3804d0966 0x1ebc39687cd03e6 0x2e0437086b90cf2 0x1fcc45886bb0c7a) (w 0x1efc185882b0e4e 0xf52026c7fb0016 0x1f340f9890b0cbe 0x1f6428d823b11b2))) (q (q (w 0x102a02bc00b0f7e 0x11c3f987af009a 0x13600b86f30ff2 0x1db402680570d15) (w 0x188c5c089eb0dc2 0x1aec35887270c7a 0xc2c45885a71056 0x11c3fc801706ce)) (q (w 0x1bcc00587bf0ff6 0xaec58140178fe6 0xe1c4af40478206 0x146c35d862305a6) (w 0x14e408182bb0b16 0x1b84515841e809b 0x19e41698b05044e 0x1aec35c82150c46)))) (q (q (q (w 0xaec2c5851b1152 0x2c3df876d0206 0x1142e240578a72 0x2a1a04bc2c3007a) (w 0xec1a081451186 0xaec169895f04fa 0x19945ce40998206 0x26430e8621102a)) (q (w 0x40c15d886b15ea 0xa4c02e40998a72 0x4ac2f08037028a 0xc5402381410c42) (w 0x25c04c82fb060a 0x134c2e783cd0c56 0x1fac3ce846b08e6 0x14e401a870d0206))) (q (q (w 0x1254247876d0576 0x2c3df84990e4e 0x1954036829280bb 0x2c1437084070bb6) (w 0xc5402386210cf2 0x1fcc2c687eb05f6 0x1efc3b6872711a2 0x2e6c02b406d8016)) (q (w 0x146c02e806d009a 0x1e042c684950932 0x1c3408187e30766 0x1efc15d8539006a) (w 0x1363b687f30016 0x281c02ec27d011d 0x1a4c2e1881514ae 0xa4a04cc6990d2a))))))) (q (q (q (q (q (q (w 0x76437082ab027a 0x1fac1618097006e 0x15f41a0409f8fc6 0x17fc5b7862908ae) (w 0x257c30089430bfa 0x2442051c1030576 0x188440a8665131a 0x14e408180a30c3a)) (q (w 0x10c44eb86e08147 0x120c31083c10cf2 0xbec18a8531008e 0x19542b583890146) (w 0xfc41fd841b0736 0x1e741c8851b013e 0x11b423581030766 0x23443c081e708e6))) (q (q (w 0x14e401a870d0e4e 0x16343b680990576 0x2663f5800b0f7e 0x170c40a805d12bd) (w 0x113433386610c46 0x16343f580990d8a 0x2c3df876d0206 0x146c31183e480bb)) (q (w 0xe6c33e8a1716de 0xaec04b82210836 0x4a204bc1c30206 0x201c470803b0836) (w 0x1740e180970d8a 0x1fac3ce846d08e6 0x1efc3b681030766 0x185402b405d8016)))) (q (q (q (w 0xa3a02bc5390b16 0x70c1a88403012e 0x13402e805700da 0x1f6429c80350e1a) (w 0x1e043f987eb0f3a 0xaec3fc87e30766 0x2c3df876d0206 0x9c418b84ae806b)) (q (w 0x6c456980d70e1a 0x1fe45a286f302de 0x5c2d1800b0f7e 0x225c052404d8f02) (w 0xe240dc82010e1a 0x2c3df81030812 0x12c457c82590b46 0x1db401a87cd009a))) (q (q (w 0x2d143c080170de6 0x3c201ac7e30ff2 0xa4a026c2e10906 0x149439f40579662) (w 0xd43f18781002e 0x184a01ac0cf0fe6 0xe4c21c864d00be 0x17608181db1346)) (q (w 0x16842f4825d028d 0x2c7a02fc48d092a 0x195413984310712 0x7c4370840703ca) (w 0x1e74235847300be 0x2c3f987bf0fd6 0xc2c26883670b52 0x17a036c8d10ff2))))) (q (q (q (q (w 0x1b44ce88b3083a 0x1743d787d90a72 0xc9c39380d701b2 0xd5c160840311a6) (w 0x16a41858b85086e 0x1fcc3f5879d0ff2 0x76c2688367002e 0x1bcc3b68103006a)) (q (w 0x1fcc345800b0f7e 0x126403d872680bb 0x2bd45a7405f891a 0x1b61cb8393079a) (w 0x3d407e89ff0e4d 0x149c11d805f00da 0x1efc3f5879d08da 0xc2c3f989a30016))) (q (q (w 0xa643ec406d83b6 0x5c3f987af00da 0x13441b385a900ba 0x1b637980350ff2) (w 0x24202fc05f0f7d 0x19541f782730862 0x238c2038b3103ca 0xf4579407b91a2)) (q (w 0x76c26e88e10cfa 0x15b440680428123 0x15a41b888bf0c66 0xbcc1e68af50122) (w 0x25e18581db169e 0x24433e81a315e5 0x1c9c04b841b0442 0x35c06f80d900f6)))) (q (q (q (w 0x1f8c3f5879d169e 0x1f6429c851b0766 0xc2c0f886e103b6 0x2c3df83670ff2) (w 0x61c03d40918fe6 0x24407e87271662 0x1c3402f81f10dc2 0x5c235847308ee)) (q (w 0x13441b385a900ba 0x1efc3fc86f30616 0x1b43f980350016 0x238c03c405f8fc6) (w 0x1c3433482970e4e 0x18f41f3867906e2 0x109435d86b90dc2 0x17c459858b082e))) (q (q (w 0x1f6428d85390476 0x1f8c3fc830b00da 0x76c00587bf0fe6 0x33c02e86f3006a) (w 0x17e12c8afa80bb 0x1a341c480730e4d 0x27c421a802f0622 0xa1c3708a2b0bba)) (q (w 0x35c28d853903ae 0x1f8c5a2816f0fb2 0x1bcc00b87f30f7e 0x1f34005803506ce) (w 0x1fcc02487f900ba 0xbe0ec8ac6802f 0x15e44588b790b0d 0x42c3c98176806b)))))) (q (q (q (q (q (w 0x19e431a84dd07be 0x2a8c308861710d2 0xc2446b832f064a 0x55c0778ae08093) (w 0x101202ec1ed105e 0x2a52036c1ed03f2 0x1ce23b888d102e 0x4bc00a82a90279)) (q (w 0x1d4212898a802b 0x80c38686e108ee 0x1e600b81b903f2 0x22420b80c10dc1) (w 0x19e40bf84db112a 0x1d435d86b90bd6 0x1c340278477037e 0x294406b80ed026e))) (q (q (w 0x1e40ab821102aa 0x1f6439385390932 0x2c3df801700ba 0x1e043f98b45010e) (w 0x13e00b88390ff2 0x295202ec1f91725 0x133c0274079823a 0x1ee037814c809f)) (q (w 0x125c03980150e19 0x1fcc26887fb0b4a 0xfca039c00b0f7e 0x148441c408983f2) (w 0xf5c0fe4091802e 0xbdc05e81730522 0xad42198093029a 0x16ea049c1f90102)))) (q (q (q (w 0xd940e780ed0fda 0xddc1be870d0e4e 0x169418b806d00e6 0x5c3f984210ff2) (w 0x134402782fb0f02 0x1fec3d782cd0122 0x16940c7837680db 0x13740dc817b0e1a)) (q (w 0x1f8c189867314da 0xbec3f984210a1a 0x1fec24b84d10f5e 0x1e04036876d0f7e) (w 0x149c048800b009e 0x2f2036c7f30f5e 0xdd415482af05f2 0x7e403682fb06aa))) (q (q (w 0x13c3fc83170e1a 0x1ce00b88390f02 0x17a42f7809b033d 0x71c1df83930cfa) (w 0x6540ac80930dc2 0x11b423980ed0322 0x1ebc3f5879d08d6 0x12643f981f909a2)) (q (w 0x23ac3ec40918e4e 0x205440684490ada 0x24454a86750ce6 0xbec3c0876d021a) (w 0x1c3418a83050f5e 0x20e402787f9062e 0x1cc3938499002e 0x24600587bf0fe6))))) (q (q (q (q (w 0x1b8407a81c70729 0x1bc21980890fc6 0x45c1a781210e7e 0x1cc39384990122) (w 0xbec3c080171072 0xc5c386806d0f5e 0x1efc3f9804f0ff2 0x1fcc3d785270016)) (q (w 0x20e40438b9280db 0xc5c38681f900da 0x5c3c0804f0ff2 0xc2c088404f899e) (w 0x4e415d832b0ff2 0x1fec24b804f002e 0xc4a036c00b0f7e 0x19cc590807385ca))) (q (q (w 0x125c0ea830909ba 0x20403c40898842 0x267c3708ac50e4e 0xb9403986731192) (w 0x14343f18421092e 0x149c38687af0f7e 0x1fcc28687e30112 0x1db43fd804f002e)) (q (w 0x2c3df87af00da 0x78c471807a80e7 0x1e607682e5023a 0x1e438681d30ff1) (w 0x2c3df87fb092e 0x1e6036876d002e 0x1e437081eb02a9 0x1b43b682e5023a)))) (q (q (q (w 0x1e600b8073010e 0x1e403dc07d0e4d 0x10a03cc7fb009e 0x11d4237880d0a12) (w 0x1ba4319838d0ae6 0x125c15088f116b6 0x122021c30903aa 0x39c077888b15aa)) (q (w 0x10c370889301ae 0x1e740ea83090fb2 0x1efc3fd84970fd6 0x1e403983b30016) (w 0x1db400b811d009e 0x2c540a7404380da 0x78c08e88e301da 0x1db400b80430e1a))) (q (q (w 0x13c03d807300da 0xd7455840438ff6 0x18d4084886907a2 0x75417f866b0c06) (w 0x12624a848f0576 0x2112036c2150741 0xdc2039c11d05ca 0x1e61858a01053a)) (q (w 0x87c33c8a5f0091 0xaec1b886d30c76 0x38424e407b8612 0xc2415d80490c06) (w 0x22a2024c495091e 0x19f42e1835b00da 0x1ec14b804914be 0x2c3df87eb0f3a)))))))) (q (q (q (q (q (q (q (w 0x5c5a280870eda 0x1e3a024c04f0612 0xdc44548227052e 0x19f431e85c306b6) (w 0x21c00587bf0fd6 0x13c1848017168a 0x1b431b87f880db 0x13c3ec876d0092)) (q (w 0x279c58b40498fe6 0x2e141c5831f0b3e 0x2b9c32a80f515c2 0x234417487f90b52) (w 0x1c34076853f03c6 0xd9c26880870092 0x2d143b6804f0086 0x1fcc3ec851b002e))) (q (q (w 0x1c9c21b87f88093 0x1db400587bf0092 0x164c0ab4049809e 0x2b841c5854280db) (w 0x14fc46882e90caa 0x1b84386872701da 0x6e40ee81d50392 0x13c1b380170092)) (q (w 0x1ca024cb450086 0x12402180170a4a 0x2c3df84990e4e 0x10ec231407b8fe6) (w 0x10743a9815b0af6 0x114426d832d0c1a 0x18f433c8a13129e 0x233435d86b10d72)))) (q (q (q (w 0x5c203ac47700ea 0xa943ff837108d6 0x7dc0a986e10cb6 0x1e7403a870d01da) (w 0x1ec00587bf0fd6 0x8440dc80730e4e 0x14e4185808705ca 0x13c02180490ff2)) (q (w 0x2d143ec87f3002e 0x10e3f987d90a36 0x1260a982770b25 0x2b84027c7890ac9) (w 0x1f342728207032e 0x241a039c7811072 0x168c2044075899a 0x1f6403a87fb00f7))) (q (q (w 0x1efc0398727168a 0x5c103876d0016 0x1e043fc83170fe6 0x1d638680430f9a) (w 0x21c1c780c509dd 0x139403980ed1476 0x1e041038839090e 0x10c00580750f9a)) (q (w 0x2844864073802e 0x7440bc86e10d5e 0x2ccc3fc822b0e5e 0x1c9c0f787f30fd6) (w 0x2c3df870d0a6e 0x5c02187cd0656 0x1cc3fd83670b4e 0xa1c31a40758eda))))) (q (q (q (q (w 0x1b841748b9901ae 0x7bc3ff8b2715c2 0x1efc3b685370e4e 0x1f6429c800b06ce) (w 0x1fcc00b80430f9a 0xba449d8ae080fb 0x1a342708b8f0b26 0x21c25f840900fa)) (q (w 0x1c9c0f78b450ff2 0x1efc3b6870d0a6e 0x1f34005807306ce 0x1d600b804300ea) (w 0x1fe40348ae5086d 0x14fc00587bf15f2 0x1a602187cd002e 0x1b1c03488fb0ff5))) (q (q (w 0x19ec31086230cca 0x21e407a8ae10e4e 0x1f3400b87bf0d66 0x2c62034c00b0086) (w 0x21c034407d8aaa 0x1cc00b8075168a 0x96c10840698eda 0x1ce17281ef15be)) (q (w 0x1d6393862f0ff1 0x12617280870091 0x11ac271892d06d9 0x196c1d887ff15f2) (w 0x1d43fd87f90092 0x6e410283090dc2 0x1cc10887d90f02 0xb9400587bf0266)))) (q (q (q (w 0x69438680870fe6 0x1a402187cd168a 0x2e3f985d9002e 0x84200bc20700f5) (w 0xc02021c2050102 0x12647183ef0472 0x1b0a034c46d09d9 0x1d615a819300d6)) (q (w 0x29643a7831d0a79 0x125c51b82bb0206 0x238c03a80488113 0x24609683ee80eb) (w 0x1dba049cb250021 0x2a04bc7290b7e 0x12d4132409985ae 0x26e00585770d42))) (q (q (w 0x26cc3038a8b0a69 0x58439985e6813f 0xccc17884911042 0x188c4d9858116ba) (w 0x37445480270eb2 0xaec2e182c701b2 0x290411940a38016 0x82c2f9820f0aea)) (q (w 0x152c24d858e814b 0x2ce098874a8163 0x1d205ac5230015 0x1dec36e807585c2) (w 0xac20a40b78e0e 0x20542768a0b0c0e 0x2d240c3402b8576 0x1be405986f4817b)))))) (q (q (q (q (q (w 0x3a439040b38e0e 0x90c28840c18ece 0xb62062c5c30bc6 0x8ec064c2e1069a) (w 0x34e3b88785019f 0x2d1c028810104cd 0x3862bc88ed101a 0x244438285ab0ef1)) (q (w 0x2c2ac82c70ade 0xac40c3828c81cb 0x12c03580a10482 0x1c7c00688d106c2) (w 0x121c0ba8779160e 0x11a4163400d815a 0xd8433882928097 0x2b60ff8487097e))) (q (q (w 0x15643648b810df5 0x1d6c111800a81cf 0x3be159800a81d7 0xbd40d4808d0121) (w 0xaac03580a10562 0x1dc2046c4bf03d2 0x1ee2048c76101e6 0x236207bc7e501e6)) (q (w 0x135405241058476 0x22a40c280df01b2 0x170c351857913aa 0x15dc35486790d56) (w 0x29600583f70576 0x11b41fa8285001d 0x269c1f089791002 0x20542bc849f13b2)))) (q (q (q (w 0x19e435088270d46 0x42600585770d52 0x1ee438380c10ef5 0x14bc50c87c88183) (w 0x2a1c5bc84ec8223 0x26cc1318762822f 0x1a8c40a836707da 0x1caa08dc00b0aee)) (q (w 0x1dd208ec71b01e6 0x1f3a08fc78501e6 0x1062090c7b501e6 0x1e543e3873908e6) (w 0xc1405141298fbe 0x4ae15d8a7a8147 0x4b63dd80f30fe1 0x4be18a81ad0095))) (q (q (w 0x4c6183857f13c9 0xafc0108b6d0011 0x170c16382cb0ade 0xe435088270d56) (w 0x15842b180ae8013 0x13657f804c815f 0x4d61958599115d 0x4de521825912c9)) (q (w 0x4f63db87a70f8a 0x4f436d80850f4d 0x1f7407987b6827b 0x5064478010827f) (w 0x1fda0a3c4c90986 0x2ea0a6c7bd01e6 0x55e1d288ff0906 0x420adc69f0015))))) (q (q (q (q (w 0x195c26484c300a6 0x17e468805e80a7 0x2ec3b181c30e25 0x178c4a2814300b6) (w 0xb400585770d56 0x1bea0afc84701ea 0x1fc31840b38166 0x10aa05dc8470176)) (q (w 0x142c00541618862 0x4aa0b5c01302d3 0x8bc4d9830705fa 0xc84095416f8576) (w 0x1b341b588a904be 0x178c31e84c502de 0x8bc4d981db0b86 0x15dc35586230576))) (q (q (w 0xb43c5412b8016 0x5c6079859a82df 0xb8a024c2e10091 0x2a0b9c3d51216) (w 0x1430441778d2e 0x28bc34d8973013e 0x5dc29584f309ea 0x16d403b82530c82)) (q (w 0x1d7c15d886513aa 0x1eac3b9871902ca 0x188c35085790f46 0x1a8c40a81b50486) (w 0x2c2bb86ab0b86 0x1c1c0298700800b 0x1f7c02987ba82cb 0x1ccc01d86a682f3)))) (q (q (q (w 0x90c311809f018a 0x3162e189d500ee 0x1eda0bcc1790e45 0x1d3c51780f5042e) (w 0x26cc2f18179018a 0xaec3518815036a 0x15e42da86ab0b86 0x2c0ad85770d42)) (q (w 0x1d84170801482f7 0x5fe0b280530eea 0x5fa0afc15f0e35 0x1634268815f0b4a) (w 0x2c0a5817b0182 0x1604c815b000a 0x292059c0b30e01 0x16941bc82fb1242))) (q (q (w 0x1a8c40a858d09a2 0x4c052c00b0aee 0x1b5401d82b5028a 0x3fc017831f0d4e) (w 0x1c6404f81e70082 0x52c3d587730dfe 0x28c1fb85e30c46 0x15e42da86ab104e)) (q (w 0x5ee00585770d42 0x69a0b2c1650de9 0xad40524147828e 0xc7c01787750dae) (w 0xec0a281b90082 0x1aac2f186230d4e 0x29600580ff0aee 0x2c0528147122d))))))) (q (q (q (q (q (q (w 0x5e404f81650026 0x28c1fb86230296 0x15e42da86ab104e 0x5ec00585770d42) (w 0x56c00280d701be 0x3a43af40058132 0x28e3d187730e32 0x5fc38d81570e25)) (q (w 0x2cc05180c10b4a 0x134400280a58132 0x16340ad800b0296 0xd8c1fe85e8800b) (w 0x8845b68b6311da 0x1408481c3081e 0x1a8c40a85791366 0x1aa433c86a1104e))) (q (q (w 0x16005815b0aee 0x29fa074c2430d7d 0x8fc32689211386 0x23b405880e104a2) (w 0x15e41f0880d1156 0x3a406f86a90cf2 0x4445ca84971002 0x2054350882709a2)) (q (w 0x15dc35585c30d46 0x287c08540b18016 0x125c413880d07f2 0x3c034851e81c3) (w 0xf8407480b101c2 0x125c5ca8a191002 0x22ac08881ab0136 0x15e42688099000a)))) (q (q (q (w 0x1a8c40a86ab0b86 0x19e43508827101a 0x2c0ad85770d52 0xfb44d9861a800b) (w 0x1a8c40a800506ce 0x16005815b0aee 0x3e3d180f30f65 0x14c3de892b0015)) (q (w 0x47404c800f01ee 0x512034c00b000a 0x23a459d894501a2 0x1a40e180fb12a6) (w 0x15dc35586230bc6 0x1a64d9800b0576 0x136170823b0099 0x244026873f0f85))) (q (q (w 0x3c07b811f00d2 0x1a600580050132 0x2a2459d82550289 0x93431e85e300b6) (w 0x854355829704be 0x8a42bb82eb14ee 0xc2c1b3800b059a 0x4fa04dc1db02b6)) (q (w 0x2ea058c7bd0a2e 0x26c04880b101e6 0x3dc096800f00d2 0x1400580991366) (w 0x134c1f5802a80d3 0x297458e81450932 0x364353827d149e 0x26cc4af810301be))))) (q (q (q (q (w 0x178c31182bb04ca 0x203435188150d56 0x24600585770d42 0x1dcc3d9873f0ebd) (w 0xbc57a409b8f52 0x76454280f908fe 0x12400d8013016e 0x1c1c3bd87210ece)) (q (w 0x178c0a587df0f2a 0x15dc35486790d56 0x1bea00dc0910016 0x2c38883e90e7e) (w 0x2140b089ec816f 0x11fc54240bb856a 0x2ec36780d183b2 0x26ec0f380110026))) (q (q (w 0x26cc3b8875b11a2 0x2c2bb86a90cf2 0x15c06886d081c3 0x1e4429c804b05f6) (w 0x4c39f87790bb6 0x170c0708ba51376 0x1aa433c88150d56 0x15e00585770d46)) (q (w 0x1cac38a873f0e25 0x3e401785b881a3 0x4c36781d9150a 0x79c4dd80110176) (w 0x26cc3b8875b11a2 0x234403e8140805f 0x364017823b174a 0x178c02b80d701be)))) (q (q (q (w 0x15dc35486790d56 0x1fc2017c0d10016 0x15e1f687690e7e 0x26c40a80b7005e) (w 0x52c2bb86a30122 0x1a400d800b09a2 0x6e04c815b000a 0x6c0d580570251)) (q (w 0x205426880990122 0x15dc35186a90cf2 0x2c002806902b6 0x3641d78baa8037) (w 0x9944d98b3b0642 0xfb4544830b0bc6 0x20540ed826906ce 0x1aac31e85c30d46))) (q (q (w 0x1f82017c00b0aee 0xd9c1f68795075e 0x2c2bb86a3102a 0x238c241824680af) (w 0x1c4439587710476 0x1bf41d7870a8123 0x205400d836707da 0x52c03485770d46)) (q (w 0x4205bc15b0016 0x1c9205dc9bb11a2 0x223c05d8717075e 0x232c02b8091016e) (w 0x29fc54380d7042a 0xa5c01783430486 0x29dc13482790356 0xc2c0ed8a8907da)))))) (q (q (q (q (q (w 0x170c40a801b06ce 0x15dc35586a30c7a 0x52c04c800500d2 0x5ac002c00b02b6) (w 0x1943c5401b8132 0x98c3c386fd0e2e 0x52c268811b16e6 0xbe005836707da)) (q (w 0x67202bc507027d 0xbc0b480698a0e 0x6c1b383ed0256 0x1a8c40a815b0132) (w 0xbe00580050aee 0xf3403b846d0309 0x3a406f8af50b62 0x28dc40083e10112))) (q (q (w 0x2e5424b861b0356 0xda44558a810222 0x170c2f184d10af2 0x203435188150d56) (w 0x1aa433c86a1104e 0x1892044c00b0aee 0x170c097409188e6 0x2de35188150d56)) (q (w 0x1a2070c81f0e9d 0xd9c1f6812b075e 0x2c2bb86a3102a 0xe041c1869a80d3) (w 0xd0c15e857d00d2 0x9a40d5812b04f2 0x76c54483ed14ee 0x22400d83670616)))) (q (q (q (w 0x18f42e18815005e 0x15dc35586a30d42 0x56c0058099000a 0x27bc0048618800b) (w 0x170c01c80b7062e 0x16d406240098d56 0x2dc35086ab0af2 0x1eda00dc00b0aee)) (q (w 0x2cc05180c1108e 0x6c01cc099005f 0x3d44d985170012 0x56c2bb8677128a) (w 0x13dc01c40098016 0xb2c16485830ae2 0x2cec01080231752 0x19dc4a280f50012))) (q (q (w 0x1a0c35585c30bc6 0x2c0ad85770d46 0x26cc00d802e8013 0x1d436b402381ea) (w 0x211c0af87750ec2 0x18405980c10146 0x2dec18b80231676 0x178c40a8009030a)) (q (w 0x19dc35586a301ea 0x56c0058577128a 0x7d40b940098132 0x5c43da87c30b46) (w 0x8e08f811d001e 0x1401180090025 0x1ee2004c00b0132 0x1d943e387211282))))) (q (q (q (q (w 0x145c4f781cb027a 0x2c2bb86ab0b86 0x2740578a5a805f 0x11841e5845f12f2) (w 0x15d40f088ad0c0a 0x17242f885ff041a 0x4010802507b6 0x182c30382530006)) (q (w 0x16d400d8a2f0c1a 0x2dc2bc82bb10ca 0x1a8c40a85cd0c46 0x170c12186a1104e) (w 0x600585770d56 0x1acc3ba80490ec1 0x294051815f005a 0x26cc00080b30182))) (q (q (w 0xbc00580230b1a 0x2640ad80050012 0x1ed2000c0990026 0x263e3871d00a6) (w 0x1c43a6818d0021 0x1c6c566801b890e 0x96004802d0e02 0x2a8424380311241)) (q (w 0x1dcc37f87a50f4e 0x2c04c8023004a 0x15dc35188150026 0x2c04c800502b6) (w 0x600080d701ba 0x2011c6b30091 0x264009800b0a16 0x3c403f86508003)))) (q (q (q (w 0x1d8c1a682e10e7a 0x1f1c3d287770e3a 0x1d1c064875e804b 0x2c3d48773020e) (w 0x1d9439e87d0805f 0x82c010814301ea 0x164326831f0bee 0x1e4400540218af2)) (q (w 0xc401080e48063 0x24842b984791532 0x20b45d48185110e 0x20542f18175062e) (w 0x144413880d0d46 0x170c12182650d42 0x2c2bb80b70d56 0x1d9c01187068043))) (q (q (w 0x33c3b240238e42 0x2c13280230e3e 0xe628b800a8063 0x5ca018c0210062) (w 0x2d0438a80498b4e 0xbc010803100a3 0x2c132858d004a 0x1f3c39f87628043)) (q (w 0x1f72012c7c70eee 0x14e43b287d10e7e 0x1aac2e183170096 0x1caa018c6a3102a) (w 0x2a84011807b01a6 0x17c07240318062 0x26c01887150f0a 0x1aac2e18021004a))))))))) (q (q (q (q (q (q (q (w 0x9942bb86a3102a 0x2a010c0130016 0x20c38f403190e6 0x11ac0bb84e70e0a) (w 0x145c0a284850372 0x1234253803b014e 0xd245a386a7013e 0x257c08185b50666)) (q (w 0x1aac2f186231366 0x15e447686a1101a 0x2c2bb86a3102a 0x3c409384828077) (w 0x1be41a682e10e7a 0xeec530404b8036 0xc4c0788443091a 0x1c4c37a82e1090e))) (q (q (w 0x14455080230096 0xc401d802f0b1a 0x35c00585770d42 0x401080dd01be) (w 0xbe04c815b000a 0x82c29d8b830bf1 0x23b402388a90b0e 0xac506845f0ada)) (q (w 0x1a9c13e8a4f011e 0xaec4d9895f0206 0x205435585c30c46 0xae00585770d46) (w 0x2a84011804b01a1 0x2d0400d86fa8047 0x9404d80230e2a 0x37c06b802f0056)))) (q (q (q (w 0x401080d901ba 0x4c04c815b000a 0x57437f40018132 0x863b987b30ebe) (w 0x1dc4389805f0df1 0x2640b580008047 0xae01687ba8003 0x2c00087d30025)) (q (w 0xc1de40018132 0xf6c2fb85750c0a 0x45c28b860d0c0e 0x205436388ed16da) (w 0x188c25284ad10d2 0x272c0d780a90c3a 0x15e400582bb0676 0x1ed402687628007))) (q (q (w 0xbe3e387a50eee 0x2c28b802d0f6d 0x56c001802f02ee 0x2644d98001000a) (w 0x2640b580990026 0xbe0b8892a8007 0xc6002800b0132 0x3c018802d0f79)) (q (w 0x2c00281210132 0xac3e440038006 0x1404c80030f56 0xb8418987d08007) (w 0x289428b87650ef2 0xfe4348828b073a 0x384240860d0c16 0xcd419e89491766))))) (q (q (q (q (w 0x16fc2b98381087a 0x15e44b689330956 0x1a8c40a85c301fa 0x203435585e3104e) (w 0xae00585770d42 0x1dc437c820100f5 0xee39f8ba48063 0xec3f2815d0e0d)) (q (w 0x9401087970062 0x178c0dd81690016 0xac00585770d56 0x1140cc81448043) (w 0x992012c0fd14ba 0x142c00589b3173e 0x254c3a78337004a 0x3f401082bb12be))) (q (q (w 0x1a8440685c30c46 0x2c2bb86ab0bc6 0x26400080030026 0x2602000c00502b6) (w 0x113422584a9014e 0x171c0338007007a 0x9a41b5829b0646 0x3f4251801f152e)) (q (w 0x29240e0894f160e 0x1a8440685c30bc6 0xd9c351881507da 0x15dc355863d1702) (w 0xe7a001c30b0016 0x10ec5a384470202 0x1e23d83cb0942 0x16ac29d86430c92)))) (q (q (q (w 0x614490888715ba 0x2034355863d0616 0x20541f686a1104e 0x2c1b385770d46) (w 0x10d40f98092803f 0x1bd4073823b00fa 0x245a010c7110e0e 0x1c401080c70036)) (q (w 0x18f40058b8106ce 0x1f72010c30b0d56 0x14e43e886db001a 0x8406b828701ca) (w 0x170c2f183670046 0x18f45c086a3102a 0x2c18585770d56 0x2340c480bc801b))) (q (q (w 0x121c056806b0142 0x1b5446881e911c6 0x1ecc38c86ff0ebe 0x2e041b3800d0f52) (w 0xc2c2bb86ab0c7a 0x392006c00b0006 0xd9c006817501ba 0x1a8c40a86ab0b86)) (q (w 0xbd2006c00b0aee 0x176c0c381e5012a 0x58438180bb0562 0xf4c04284071662) (w 0x1d8c2d486d901de 0x1e943c6871d0f9e 0xfb400f800d0f8e 0x2e041b386a3102a)))))) (q (q (q (q (q (w 0x2c2bb86ab0c7a 0x2c28580030616 0x23b42b68a0c8007 0x20541f684e9149e) (w 0x26cc15d83670d46 0x36428583270016 0x40c1a286a70e9e 0x188c00182bb12be)) (q (w 0x15dc35585c30bc6 0x7a400d40038016 0x9ec5978540801b 0x203438b871f0037) (w 0x15e41b383ed0d42 0x205444383e30d7a 0xc2c0c285770d46 0x6c382401f8016))) (q (q (w 0x203400f800d0dfa 0x15e41b383ed0d42 0x1a8c40a888707c6 0x2c18581850aee) (w 0x6e00187ad01ae 0x1834322866f000d 0x170c00d8547016e 0x1cd41b383ed101a)) (q (w 0x1aac31e86a1104e 0x1a8c40a888707c6 0x2c18581850aee 0x19dc02d8750800f) (w 0x3ac14b8795042a 0x23e40778ba9039a 0x1f2c003817501ba 0x170c311863d13d6)))) (q (q (q (w 0x1a8c40a83ed0d56 0xc00583670aee 0x9a43cc8baa800f 0x18f418581c1129e) (w 0xfb435585c30bc6 0xd9c2bb86a3102a 0x6e06c80df0016 0x1eb4385800d0e49)) (q (w 0x6e06b80dd0036 0x1c2c3fb805f0e49 0x7c3cc80ee803f 0x178c00d8b070f5a) (w 0x1a8c40a83ed0d56 0x1f2c00583670aee 0x140008003000e 0x2a003c09902b6))) (q (q (w 0x278a010c4f906fe 0x35c0058021001a 0x8606e830b0d7a 0x200409d82691519) (w 0xd459784a1168e 0x18f406e80210f0e 0x209c40686ab0b86 0x1a841cc836707da)) (q (w 0x1a8c40a888707c6 0x2c18581850aee 0x2dc28386868043 0x209c18685c30a8e) (w 0x221c1f186a10d56 0x6142bb86a3102a 0x1f2a011c00b0616 0x8600180230042))))) (q (q (q (q (w 0x16aa00fc01f0f59 0x6c583801f0a0e 0x2c2bb86ab0bc6 0x1c27c80210aa2) (w 0x1400580990006 0x1642001c15b0002 0x1bdc198855f0ace 0x1bb2003c5790382)) (q (w 0x35c016871b001a 0x1bfc25c89d0801b 0x1c00687a30e32 0x56c04c858d0b4e) (w 0x374001800106ce 0x140058099005e 0x12b401a40078006 0x14b44ad8815094a))) (q (q (w 0x278437b83310c6a 0x15e406e830b0382 0x59c44280108037 0x12e40db844f0c5a) (w 0x1e8c3d487190dfe 0x4606b8099001a 0x1c008801b0299 0x140ad800b1366)) (q (w 0x1e06e80030002 0x32008c16f0f0d 0x26400180110036 0x360ad80050002) (w 0x12e40f4848713b5 0x7e3d187190dfe 0x56c2c6801b001a 0x3740008367000a)))) (q (q (q (w 0x15c04c80030022 0x1e001800b000e 0x1f1400d85070011 0x1c3d2878d0242) (w 0x140ad800b0132 0xd2003c0030002 0x129425688150022 0x1bdc18786350a5a)) (q (w 0x122004c30b13c2 0xb4380871b03d2 0x2400f858d06ce 0x3ba004c58d06ce) (w 0x44002800916c6 0x400380990006 0x1943b1400982b6 0x170c4f083450e3a))) (q (q (w 0x3bc35587030c7a 0x1e943c687b50aee 0x2c04c80090f92 0x56c000830b000a) (w 0x4fa000c0070006 0xb4003c7bd0072 0x400780050242 0x6001800b0132)) (q (w 0x2a001c0070015 0x60008005923a 0xe437740078de2 0x1ef2000c001000e) (w 0x28f40054007942a 0x2401f87bc8013 0x1edc0438136801b 0x145c000869710e6))))))) (q (q (q (q (q (q (w 0x10b41f740118016 0x6f408c812300de 0x46008800c8037 0x2c00685170fa1) (w 0xb9c00d400d8022 0x7140d040118002 0x1cc18586df0e4a 0x1dac3fa82e50086)) (q (w 0x6e000800d0eba 0x1d743b581330efd 0x2d7a00dc01b0002 0x13d44c086bb0226) (w 0xc2c4d9871f0e46 0x169c0b98a3c803f 0x7bc005858d06ce 0x147400940218002))) (q (q (w 0x1fd433687250042 0x6c006875d0fae 0xa9449740138016 0x10c03986db0e3e) (w 0x4342851705ca 0x1a7c006875d0016 0x7c454401b8016 0x19b418580210506)) (q (w 0xcac006875d0af2 0x6e005801b0d3e 0x409980730e29 0x1394327804e803f) (w 0x7c3ad8713040e 0x7e00081390dca 0x92c13582b905b1 0x8ec09980430186)))) (q (q (q (w 0x8f40554021810e 0x1d6c2728a3b0b26 0x65c08380870042 0x4e400586e5003e) (w 0x2a00fc0010eba 0x60c3a44021967e 0xb9c272817705ce 0x43ae81ef0042)) (q (w 0xe438f40218036 0x19b434f40218042 0x3400d801f0042 0x58a009c0130016) (w 0x21c03e80c30066 0x40058a3d00aa 0x1fdc3b5801b8476 0x1e4045828a803f))) (q (q (w 0x5640e880cd02fa 0x170431a81b30dbe 0x185c4348597154e 0xdc11e85010752) (w 0x35c2c9814913aa 0x1fd418587e71366 0x2e2010c001010e 0x53a011c7ff0716)) (q (w 0x8c08a81550042 0x12fc02f81730e16 0x1fdc006875d03de 0x2c9a010c001010e) (w 0x121c29f86df1656 0x175c21b8b1b038a 0x28f4010891f0e4a 0x1fdc00f82bb059a))))) (q (q (q (q (w 0x1d7400987f50616 0x7e005800d0002 0x1a02010c6850015 0x82200dc00b0036) (w 0xea44348aa70c6a 0x35c2c989d5047a 0x2c6c0118115029e 0x145c0f7805f02e6)) (q (w 0x2c51e80870616 0x27c423340238002 0x121c29f86db164e 0x14dc21b8b1b038a) (w 0x1a0404380230e3e 0x8434f8a3d0a2e 0x7c00580010036 0x36006875d0026))) (q (q (w 0x1a0451e80170f2d 0x4c00680010016 0x96c0aa400d8eba 0x1bea009c00102a2) (w 0x406b80ed0e82 0x1dcc05a877e802f 0x2c00686ac8037 0x1edc28b8006801b)) (q (w 0x1e000800b0ec2 0x1574281838b0425 0x1c00fc087074a 0x2fc0a940078002) (w 0x22011c2e5024a 0x2e8c3294007800e 0xa5c3ff807d06e2 0x92c0dc8163174a)))) (q (q (q (w 0xb9411d821105ba 0x15dc355863d0042 0x2400080870016 0x78c32782e88043) (w 0x11ac37c87ff01da 0x1dbc18588b1111a 0x8413081050e26 0x1a8440a84bb0012)) (q (w 0x26cc00385770d46 0xd9c27c800d0002 0x36c11240078016 0x1a8432e80010272) (w 0xd14065800b0aee 0x409c822901b6 0x15dc35585c30c46 0x1ad4010c00b001a))) (q (q (w 0x15dc35188150976 0x1c005836709f2 0xae291814c804b 0x2c012800f0016) (w 0xb1416f82c6804b 0x1f02016c0010272 0xa042ca848d08a6 0x2d8c01682fd026a)) (q (w 0x74098889b0082 0x18f431185c3104e 0x26a435586a101ea 0xaec27c800d0aee) (w 0x76003832b0016 0x13e44d9854f004a 0x1c012832b0016 0x15dc331801c805f)))))) (q (q (q (q (q (w 0x2c00384f91366 0xcac5a9802e803b 0x2c27c800d004a 0x7c0014025800e) (w 0x1fd2001c001004a 0x1aac31e89b3054e 0x12ec01086a90cf2 0x15dc1b386a3102a)) (q (w 0xc00384f9001a 0x14fc05d402f8016 0x1ff4394802f0e1e 0x205432e84bb0042) (w 0xc2bb86a30d42 0x2c1b384f9001a 0xe0128001000e 0xc1958b53003a))) (q (q (w 0x13e4006800b000e 0x2c015800e8007 0x1c00f80b0800f 0x932003c00b0002) (w 0x3e1738081056a 0xd4a00ec6b50015 0xb2010c5d30bfe 0x2202012c2bb021e)) (q (w 0x188c0008139163a 0xb1401386a1101a 0x1aac2e182bb058e 0x13b2015c00b0aee) (w 0x1264335834108e6 0x2084353827d0056 0x9c0108629004a 0x26cc16282c71232)))) (q (q (q (w 0x188c15d80010272 0x1a8c40a86ab0b86 0x3400580db0aee 0x208c5a686a68043) (w 0x15dc3558623021a 0xc00d40258016 0x126458e80248037 0x203435586230576)) (q (w 0x2c00685770d42 0x2c0407a8012804b 0x188c15d802510b2 0x3406d85770d56) (w 0x2c0108305062a 0x7427c8003000e 0x4e000801b05ce 0x2c0098b690f55))) (q (q (w 0x2b2407a82e88027 0x1bec00b80251602 0x188c15d82cd0efa 0x42bb86ab0b86) (w 0xc1418a800d01b6 0x215a00dc00b0042 0x40128b0101ea 0x15dc35586230576)) (q (w 0x17438440258016 0xc1400d82e7004a 0x3406d8021062a 0x1a7c00080870016) (w 0x13e400580070026 0xd6416c40078006 0x1d6c125824904d6 0x4e437287850e8a))))) (q (q (q (q (w 0x3c43424013810e 0x1b9400480870026 0x409c8003000e 0xfe404840078016) (w 0x108c0318a6b076a 0x4e44d985b703be 0x19e432385bf0002 0x182c2f8860d0d52)) (q (w 0x2d741fb8949172a 0xa424b86a1104e 0x2c2bb86ab0b86 0x4c17487728027) (w 0x2b240718a0301ea 0x1bec01580771516 0x5c06d8b9507ee 0xb3400089b30f06))) (q (q (w 0x188c58e85c30b7e 0x252440682bb0d56 0x15dc350882716ba 0x4e005800d092e) (w 0x216418f82fb175d 0x134406d88010056 0x209c2df84970b1a 0xb9c00585770d42)) (q (w 0x169400a40178002 0xb9c2c684d10e1e 0xb340068017012e 0xc00380130002) (w 0xce4181401b89f2 0x26cc00782cf042a 0x188c58e85c30002 0x252440682bb0d56)))) (q (q (q (w 0x125c2bb86a1104e 0x1b8c00584f9001a 0x15dc35486791306 0x2c27c800d092e) (w 0x21c0c0806c801f 0x7b400d800f0f62 0x4c1738017012e 0x1c0018001059a)) (q (w 0x2a007c4f9001a 0x62009c0030f2e 0x1c4c0dc81810b26 0x1be42a281d3114a) (w 0xecc04380f100ba 0x3400384970012 0xc00786e509f2 0x1a7c00980010272))) (w 0x98016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,126997955518504),(2,434217),(3,127002049159208),(4,126999431913512),(5,983093),(6,56081535901736),(8,7932969234394656448552),(9,127006478344232),(10,9445602261633114284072),(14,13422788661),(15,1040449724912705576),(17,69823399006939384328011816),(67,110511187370024),(106,1040449723704746024),(120,8523265057949247143976),(182,14429659271),(319,7932969247588931018792),(347,106110993080392),(371,106115288473640),(535,117661166936150),(544,4612235524108890578973),(713,10268876934),(831,52),(846,109963377582134),(854,1884281),(882,833201119059836952),(1033,14093884498192760234015),(1043,3383679),(1068,869283249036443676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x3e380827f0de9 0xb9c00a80110e35 0x204c42c800f0002 0x15dc35088270b4a) (w 0x13e400684d10016 0xb9c00480070b1a 0x3422080010026 0x1c2bc800b09f2)) (q (w 0x1c0018782800f 0x2c004842e801b 0x1e003801c801f 0xecc00f82b70f6d) (w 0x2c000800d000e 0x3543ad40078012 0x8c34e400d8eea 0x2c007816d0b26))) (q (w 0x1d82007c001000e 0x3c00f808701e2 0x2400386e5001a 0x1ab400081390006) (w 0x33f80050016 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2527208 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z819,(R u37 Z1974 37),Z3505⟩,⟨Z184,(R u21 Z1142 21),Z2359,Z3774⟩,⟨Z521,Z1504,(R (R Z2643 u113 113) u116 116),Z3951⟩,⟨Z702,(R u37 (R u1 Z1677 1) 37),(R u57 Z3118 57),(R Z4076 u124 124)⟩⟩,⟨⟨(R u1 Z38 1),Z906,Z2028,Z3578⟩,⟨Z333,Z1199,Z2394,Z3858⟩,⟨Z546,Z1554,(R u52 Z2663 52),Z3974⟩,⟨Z747,Z1796,(R (R Z3263 u123 123) u125 125),Z4102⟩⟩,⟨⟨(R u1 Z102 1),Z982,(R u122 (R u106 Z2160 106) 122),Z3645⟩,⟨Z401,(R u57 Z1248 57),Z2420,Z3882⟩,⟨(R (R Z588 u28 28) u44 44),Z1577,Z2771,Z4016⟩,⟨Z783,(R Z1867 u116 116),Z3337,(R Z4131 u126 126)⟩⟩,⟨⟨Z152,(R u21 Z1078 21),(R u37 Z2287 37),Z3718⟩,⟨Z476,Z1425,Z2475,(R Z3915 u124 124)⟩,⟨(R Z640 u5 5),Z1598,Z2862,Z4055⟩,⟨Z801,(R u37 Z1908 37),Z3437,(R Z4150 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z824,(R u101 Z1987 101),Z3522⟩,⟨Z247,(R u85 Z1157 85),Z2370,Z3813⟩,⟨Z528,Z1512,(R u52 Z2651 52),Z3955⟩,⟨Z714,(R u106 Z1749 106),(R (R Z3181 u58 58) u64 64),Z4080⟩⟩,⟨⟨(R u1 Z44 1),Z941,Z2042,Z3609⟩,⟨Z346,Z1213,Z2400,Z3863⟩,⟨Z551,Z1559,(R u52 Z2667 52),(R Z3979 u126 126)⟩,⟨Z767,Z1801,(R (R (R Z3316 u120 120) u124 124) u126 126),Z4107⟩⟩,⟨⟨(R u65 Z116 65),(R Z1039 u116 116),(R (R Z2193 u44 44) u59 59),Z3661⟩,⟨Z405,(R (R Z1312 u28 28) u58 58),Z2426,Z3896⟩,⟨Z594,Z1583,Z2811,Z4025⟩,⟨Z787,(R u37 Z1873 37),Z3388,Z4135⟩⟩,⟨⟨Z172,(R u21 Z1085 21),(R (R Z2325 u105 105) u125 125),Z3733⟩,⟨(R u106 Z492 106),(R (R Z1442 u90 90) u124 124),(R Z2484 u108 108),Z3925⟩,⟨Z648,(R (R Z1628 u28 28) u64 64),(R u52 Z2878 52),Z4059⟩,⟨Z807,(R u101 Z1935 101),Z3456,(R Z4155 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),Z3563⟩,⟨Z286,(R u85 Z1169 85),Z2385,Z3825⟩,⟨Z533,Z1516,(R u52 Z2655 52),Z3960⟩,⟨Z720,Z1765,(R (R Z3233 u59 59) u64 64),(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z68 65),Z956,Z2050,Z3613⟩,⟨Z377,Z1220,Z2411,Z3873⟩,⟨Z557,Z1563,(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨Z772,Z1814,Z3321,(R Z4112 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1052 21),(R (R Z2218 u105 105) u108 108),Z3668⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u59 59),Z2435,Z3903⟩,⟨(R Z614 u108 108),Z1587,Z2824,(R Z4031 u124 124)⟩,⟨Z791,(R u101 Z1890 101),Z3412,(R Z4141 u114 114)⟩⟩,⟨⟨Z176,(R u85 Z1108 85),Z2339,Z3756⟩,⟨(R u106 Z503 106),Z1470,Z2511,(R Z3936 u120 120)⟩,⟨(R Z669 u69 69),(R (R Z1632 u28 28) u64 64),(R u57 Z2927 57),Z4064⟩,⟨Z811,Z1958,Z3473,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z898,Z2016,Z3570⟩,⟨(R Z296 u69 69),Z1190,Z2389,Z3832⟩,⟨Z542,Z1529,(R u52 Z2659 52),Z3969⟩,⟨Z734,Z1782,(R (R Z3258 u123 123) u125 125),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z90 1),Z970,(R Z2060 u120 120),Z3617⟩,⟨Z391,(R Z1232 u120 120),Z2415,Z3878⟩,⟨Z565,Z1571,Z2764,(R Z4009 u120 120)⟩,⟨Z777,Z1848,Z3327,Z4126⟩⟩,⟨⟨Z139,(R u85 Z1066 85),(R (R Z2222 u105 105) u123 123),Z3697⟩,⟨Z462,(R (R Z1389 u89 89) u123 123),(R (R Z2458 u44 44) u64 64),Z3909⟩,⟨Z618,Z1592,Z2852,(R (R Z4047 u90 90) u124 124)⟩,⟨Z795,(R u101 Z1898 101),Z3427,(R (R Z4145 u114 114) u124 124)⟩⟩,⟨⟨Z180,(R u21 Z1131 21),Z2349,Z3762⟩,⟨Z516,(R (R Z1496 u89 89) u125 125),Z2594,Z3945⟩,⟨Z684,Z1656,(R u57 Z3106 57),(R Z4071 u114 114)⟩,⟨Z815,(R u37 Z1969 37),Z3495,(R (R Z4165 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z820,Z1983,Z3517⟩,⟨Z185,(R u21 Z1143 21),(R u106 Z2362 106),Z3776⟩,⟨Z522,Z1506,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3952⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z3178,(R Z4077 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),Z921,Z2029,Z3579⟩,⟨Z334,Z1200,Z2395,Z3859⟩,⟨Z547,Z1556,(R u52 Z2664 52),Z3975⟩,⟨Z748,Z1797,Z3300,Z4104⟩⟩,⟨⟨(R u1 Z103 1),Z990,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3649⟩,⟨Z402,(R u57 Z1251 57),Z2421,Z3883⟩,⟨(R (R Z589 u28 28) u44 44),Z1579,Z2776,Z4018⟩,⟨Z784,(R (R Z1868 u108 108) u116 116),Z3339,Z4132⟩⟩,⟨⟨Z154,(R u21 Z1080 21),Z2299,Z3719⟩,⟨(R Z481 u42 42),Z1426,Z2477,(R Z3916 u126 126)⟩,⟨(R Z643 u5 5),Z1599,Z2863,Z4056⟩,⟨Z804,(R u37 Z1913 37),Z3439,(R Z4151 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R u1 Z836 1) 21),(R u101 Z1988 101),Z3524⟩,⟨Z258,(R u85 Z1158 85),(R u106 Z2373 106),Z3816⟩,⟨Z530,Z1513,(R u52 Z2652 52),(R Z3957 u120 120)⟩,⟨Z715,(R u106 Z1753 106),(R (R Z3184 u58 58) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z45 1),Z944,Z2044,Z3610⟩,⟨(R Z352 u69 69),Z1214,Z2401,Z3864⟩,⟨Z554,Z1560,(R u52 Z2670 52),Z3980⟩,⟨Z768,Z1808,Z3317,Z4108⟩⟩,⟨⟨(R u65 Z117 65),(R Z1040 u116 116),(R (R Z2194 u44 44) u59 59),Z3663⟩,⟨(R u1 Z408 1),(R (R Z1314 u28 28) u58 58),Z2427,Z3897⟩,⟨Z596,Z1584,Z2814,(R Z4026 u114 114)⟩,⟨Z788,(R u37 Z1879 37),Z3395,(R Z4137 u120 120)⟩⟩,⟨⟨Z173,(R u85 Z1103 85),Z2329,Z3742⟩,⟨Z496,(R (R Z1443 u90 90) u124 124),Z2485,Z3928⟩,⟨Z651,(R (R Z1629 u28 28) u64 64),(R Z2883 u64 64),(R Z4061 u120 120)⟩,⟨Z808,(R u101 Z1938 101),Z3458,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),Z3564⟩,⟨Z287,(R u85 Z1170 85),Z2386,Z3826⟩,⟨Z538,Z1517,(R u52 Z2656 52),Z3965⟩,⟨Z721,Z1770,(R (R Z3234 u59 59) u64 64),(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z959,Z2052,Z3614⟩,⟨Z378,Z1222,Z2412,Z3874⟩,⟨Z558,Z1566,(R u37 (R u21 Z2720 21) 37),Z4000⟩,⟨Z773,Z1818,Z3322,Z4113⟩⟩,⟨⟨(R u65 Z128 65),(R u21 (R Z1059 u5 5) 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3670⟩,⟨(R u65 Z443 65),(R (R Z1365 u28 28) u59 59),Z2439,Z3905⟩,⟨(R Z615 u108 108),Z1588,Z2829,(R (R Z4042 u90 90) u114 114)⟩,⟨Z792,(R u101 Z1891 101),Z3415,(R Z4142 u114 114)⟩⟩,⟨⟨Z177,(R u85 Z1111 85),Z2343,Z3758⟩,⟨(R Z506 u90 90),(R u85 Z1475 85),(R u52 Z2545 52),(R Z3937 u124 124)⟩,⟨(R Z670 u69 69),Z1641,(R u57 Z2928 57),Z4067⟩,⟨Z812,(R u37 Z1959 37),Z3488,(R (R Z4162 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z900,Z2019,Z3572⟩,⟨Z308,Z1191,Z2390,Z3833⟩,⟨Z543,Z1540,(R u52 Z2660 52),Z3971⟩,⟨Z742,Z1783,(R (R Z3259 u123 123) u125 125),(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z91 1),Z971,(R u57 Z2076 57),Z3618⟩,⟨Z392,(R u57 Z1239 57),Z2416,Z3879⟩,⟨Z566,Z1572,Z2767,(R Z4010 u120 120)⟩,⟨Z778,Z1857,Z3328,Z4127⟩⟩,⟨⟨Z141,(R u85 (R Z1075 u69 69) 85),Z2276,Z3701⟩,⟨Z465,(R (R Z1390 u89 89) u123 123),(R Z2459 u64 64),(R Z3910 u114 114)⟩,⟨Z621,Z1595,(R Z2855 u120 120),Z4050⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),Z3432,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨Z181,(R u21 Z1133 21),(R Z2351 u42 42),Z3763⟩,⟨Z518,Z1500,Z2613,Z3946⟩,⟨Z687,Z1657,(R u57 Z3111 57),Z4072⟩,⟨Z816,(R u37 Z1970 37),Z3496,(R Z4166 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z821,(R u101 Z1985 101),Z3519⟩,⟨Z186,(R u21 Z1144 21),(R u106 Z2366 106),Z3795⟩,⟨Z524,Z1507,(R u52 Z2648 52),(R Z3953 u114 114)⟩,⟨Z706,(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64),Z4078⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z934 u90 90) u114 114),Z2031,Z3596⟩,⟨Z335,Z1202,Z2398,Z3860⟩,⟨Z548,Z1557,(R u52 Z2665 52),(R Z3977 u120 120)⟩,⟨Z749,Z1799,(R (R (R Z3311 u120 120) u124 124) u126 126),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R Z1037 u116 116),Z2170,Z3651⟩,⟨Z403,(R (R Z1310 u28 28) u58 58),Z2424,Z3885⟩,⟨(R (R Z590 u28 28) u44 44),Z1580,(R (R Z2802 u114 114) u120 120),Z4019⟩,⟨Z785,(R (R Z1869 u108 108) u116 116),Z3341,(R Z4133 u114 114)⟩⟩,⟨⟨Z156,(R u21 Z1081 21),(R u101 Z2304 101),Z3722⟩,⟨Z486,Z1428,(R Z2482 u108 108),Z3922⟩,⟨Z645,Z1605,(R u52 Z2866 52),(R Z4057 u114 114)⟩,⟨Z805,(R u101 Z1932 101),Z3443,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3525⟩,⟨Z284,(R u85 Z1159 85),Z2382,Z3820⟩,⟨Z531,Z1514,(R u52 Z2653 52),(R Z3958 u124 124)⟩,⟨Z718,(R u106 Z1756 106),Z3211,Z4085⟩⟩,⟨⟨(R u65 Z63 65),Z945,Z2046,Z3611⟩,⟨Z353,Z1216,Z2402,Z3866⟩,⟨Z555,Z1561,(R u37 (R u21 Z2710 21) 37),Z3986⟩,⟨Z769,Z1809,Z3318,(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1041 u116 116),(R (R Z2195 u44 44) u59 59),Z3665⟩,⟨Z429,Z1341,Z2428,Z3899⟩,⟨Z612,Z1585,Z2815,Z4027⟩,⟨Z789,(R u37 (R Z1888 u5 5) 37),Z3399,(R Z4138 u124 124)⟩⟩,⟨⟨Z174,(R u85 Z1104 85),Z2332,Z3747⟩,⟨(R u106 Z498 106),(R u21 Z1449 21),(R Z2486 u108 108),Z3930⟩,⟨Z656,(R Z1630 u64 64),(R u57 Z2924 57),(R Z4062 u124 124)⟩,⟨Z809,(R u101 Z1941 101),Z3460,(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z883,Z2009,Z3566⟩,⟨Z288,Z1180,Z2387,Z3827⟩,⟨Z539,Z1518,(R u52 Z2657 52),Z3966⟩,⟨Z723,Z1773,(R (R Z3236 u59 59) u64 64),Z4089⟩⟩,⟨⟨(R u65 Z71 65),Z967,Z2055,Z3615⟩,⟨Z383,Z1225,Z2413,Z3875⟩,⟨Z560,Z1569,(R u101 (R u85 Z2736 85) 101),(R Z4001 u114 114)⟩,⟨Z774,(R Z1840 u44 44),Z3323,Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1060 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3680⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1366 u28 28) u59 59),Z2450,Z3906⟩,⟨(R Z616 u108 108),Z1589,Z2849,(R Z4044 u90 90)⟩,⟨Z793,(R u101 Z1894 101),Z3418,(R Z4143 u114 114)⟩⟩,⟨⟨Z178,(R u85 Z1112 85),Z2344,Z3759⟩,⟨Z512,(R u85 Z1481 85),(R u52 Z2554 52),Z3940⟩,⟨Z671,Z1653,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4069⟩,⟨Z813,(R u37 Z1960 37),Z3489,(R (R Z4163 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z901,Z2025,Z3574⟩,⟨(R Z326 u5 5),Z1196,Z2391,Z3835⟩,⟨Z544,(R (R Z1548 u90 90) u126 126),(R u52 Z2661 52),Z3972⟩,⟨Z745,Z1785,(R (R Z3260 u123 123) u125 125),(R Z4097 u124 124)⟩⟩,⟨⟨(R u1 Z92 1),Z972,(R u57 Z2080 57),Z3619⟩,⟨Z395,(R u57 Z1242 57),Z2417,Z3880⟩,⟨(R Z586 u28 28),Z1573,Z2768,(R Z4011 u124 124)⟩,⟨Z780,(R (R Z1865 u108 108) u116 116),Z3331,(R Z4129 u120 120)⟩⟩,⟨⟨Z146,Z1076,(R u37 Z2278 37),Z3703⟩,⟨Z471,(R (R Z1391 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3911⟩,⟨Z622,Z1596,(R Z2856 u120 120),Z4052⟩,⟨Z797,Z1905,Z3433,(R Z4147 u114 114)⟩⟩,⟨⟨Z182,(R u21 Z1140 21),(R Z2354 u42 42),Z3764⟩,⟨Z519,Z1501,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3947⟩,⟨Z692,Z1658,(R u57 Z3112 57),Z4073⟩,⟨Z817,(R u37 Z1971 37),Z3500,(R Z4167 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z822,(R u101 Z1986 101),Z3521⟩,⟨Z187,(R u85 Z1156 85),(R u106 Z2368 106),Z3810⟩,⟨Z525,Z1511,(R u52 Z2649 52),Z3954⟩,⟨Z708,(R u101 (R u65 Z1698 65) 101),(R (R Z3180 u58 58) u64 64),Z4079⟩⟩,⟨⟨(R u1 Z43 1),Z936,Z2034,Z3608⟩,⟨Z344,Z1205,Z2399,Z3861⟩,⟨Z550,Z1558,(R u52 Z2666 52),(R Z3978 u124 124)⟩,⟨Z762,Z1800,(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1038 u116 116),(R (R Z2191 u44 44) u59 59),Z3658⟩,⟨Z404,(R (R Z1311 u28 28) u58 58),Z2425,Z3886⟩,⟨(R (R Z591 u28 28) u44 44),Z1582,Z2806,Z4022⟩,⟨Z786,(R (R Z1870 u108 108) u116 116),Z3351,Z4134⟩⟩,⟨⟨Z164,(R u21 Z1083 21),(R u101 Z2317 101),Z3724⟩,⟨(R u106 Z489 106),Z1437,(R Z2483 u108 108),Z3924⟩,⟨Z647,Z1606,(R u52 Z2872 52),Z4058⟩,⟨Z806,(R u101 Z1933 101),Z3445,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),Z3546⟩,⟨Z285,(R u85 Z1166 85),Z2383,Z3823⟩,⟨Z532,Z1515,(R u52 Z2654 52),(R Z3959 u126 126)⟩,⟨Z719,(R Z1761 u114 114),(R (R Z3232 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z66 65),Z954,Z2048,Z3612⟩,⟨Z376,Z1219,Z2409,Z3868⟩,⟨Z556,Z1562,(R u37 (R u21 Z2716 21) 37),Z3994⟩,⟨Z771,Z1811,Z3319,(R Z4111 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1044 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3666⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),Z2429,Z3902⟩,⟨(R Z613 u108 108),Z1586,Z2823,(R Z4030 u120 120)⟩,⟨Z790,(R u101 Z1889 101),Z3408,Z4140⟩⟩,⟨⟨Z175,(R u85 Z1107 85),Z2333,Z3749⟩,⟨(R u106 Z500 106),(R u21 Z1461 21),(R Z2487 u108 108),(R Z3932 u114 114)⟩,⟨Z657,(R (R Z1631 u28 28) u64 64),(R u57 Z2925 57),(R Z4063 u126 126)⟩,⟨Z810,Z1957,Z3467,(R Z4158 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z894,Z2011,Z3569⟩,⟨Z291,Z1182,Z2388,Z3830⟩,⟨Z541,Z1519,(R u52 Z2658 52),Z3967⟩,⟨Z724,Z1774,Z3246,Z4091⟩⟩,⟨⟨Z88,Z969,(R Z2058 u120 120),Z3616⟩,⟨Z389,(R Z1231 u120 120),Z2414,Z3876⟩,⟨Z564,Z1570,(R u101 (R u85 Z2742 85) 101),(R Z4002 u114 114)⟩,⟨Z775,Z1845,Z3325,(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1062 85),(R (R Z2221 u108 108) u123 123),Z3689⟩,⟨Z459,(R Z1388 u89 89),(R (R Z2456 u44 44) u64 64),Z3908⟩,⟨(R Z617 u108 108),Z1591,Z2850,(R (R Z4046 u90 90) u120 120)⟩,⟨Z794,(R u101 Z1895 101),Z3424,(R (R Z4144 u114 114) u120 120)⟩⟩,⟨⟨Z179,(R u21 Z1130 21),Z2345,Z3760⟩,⟨Z515,(R u85 Z1487 85),(R Z2566 u58 58),(R Z3944 u90 90)⟩,⟨Z678,Z1655,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4070⟩,⟨Z814,(R u37 Z1961 37),Z3491,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z903,Z2026,Z3575⟩,⟨Z331,Z1197,Z2392,Z3854⟩,⟨Z545,Z1553,(R u52 Z2662 52),(R Z3973 u114 114)⟩,⟨Z746,Z1788,(R Z3261 u125 125),(R Z4098 u124 124)⟩⟩,⟨⟨(R u1 Z99 1),Z981,(R Z2086 u42 42),Z3620⟩,⟨Z400,(R u57 Z1245 57),Z2418,Z3881⟩,⟨(R Z587 u44 44),Z1574,Z2770,(R Z4012 u124 124)⟩,⟨Z781,(R Z1866 u108 108),Z3333,(R Z4130 u124 124)⟩⟩,⟨⟨Z150,(R u21 Z1077 21),(R u37 Z2281 37),Z3716⟩,⟨Z473,(R (R Z1393 u89 89) u123 123),(R (R Z2461 u44 44) u64 64),(R Z3914 u120 120)⟩,⟨(R Z639 u5 5),Z1597,(R u52 Z2860 52),Z4053⟩,⟨Z798,(R u37 Z1907 37),Z3434,Z4148⟩⟩,⟨⟨Z183,(R u21 Z1141 21),(R u106 Z2356 106),Z3765⟩,⟨Z520,Z1503,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3949⟩,⟨Z697,(R u37 (R u1 Z1672 1) 37),(R u57 Z3117 57),(R Z4075 u120 120)⟩,⟨Z818,(R u37 Z1972 37),Z3501,Z818⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
