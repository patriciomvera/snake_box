import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2743002 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 131951865233436) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12684992677) (lf 62128917192783) (lf 16980599003)) (node (node (lf 1243022086335799314) (lf 105565330604086) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 1387141674136010772) (lf 139103322218715) (lf 3293461)) (node (node (lf 121506840682645) (lf 136354743648356) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956091) (lf 1062977070778040484) (lf 3342661)) (node (lf 319523) (lf 12101532526851584983048) (lf 68726792429613) (lf 3219847))) (node (node (node (lf 4765048839) (lf 15771877406) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 132505178579145) (lf 1153060609606910172)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 1826911) (lf 3227941)) (node (node (lf 88521357582479) (lf 1925246) (lf 88521357582479) (lf 88521357582479)) (lf 106115691307167) (lf 57731273498665) (lf 3260753)) (node (lf 1368103) (lf 876621) (lf 69826572574823) (lf 98965710602256))) (node (node (node (lf 1207006484530167821) (lf 16643981347) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 62126769446953) (lf 14765670596) (lf 141303956119745)) (node (node (lf 18143619751945) (lf 1032259) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860061) (lf 122610245099679) (lf 3326251)) (node (lf 18143888220177) (lf 1153027620231151776) (lf 132506789404901) (lf 3490145)) (node (lf 26940786647049) (lf 5436448781) (lf 13577312604388730732592) (lf 86871619387416))) (node (node (node (lf 82209907356971112272592904) (lf 138549740404776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751733905) (lf 14967087323) (lf 3350935)) (node (node (lf 50029859676187) (lf 131955757547606) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 141302345474257) (lf 3162431)) (node (lf 123705863954585) (lf 1876165) (lf 136905372803241) (lf 3285391)) (node (lf 483373) (lf 5436465167) (lf 991335) (lf 138548666662936)))) (node (node (node (node (lf 1613961) (lf 10603487262) (lf 1613961) (lf 1613961)) (lf 15906218125) (lf 62128917192777) (lf 2072701)) (node (node (lf 12147957909) (lf 123157516910646) (lf 12147957909) (lf 12147957909)) (lf 103366241173652) (lf 139103053766813) (lf 3375385)) (node (node (lf 8117288054694580748428) (lf 15772467302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356146207) (lf 1892455) (lf 3457353)) (node (lf 55528894308389) (lf 114912455614601) (lf 132507057823949) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 10604232734) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 132505178579089) (lf 1153060608667254972)) (node (node (lf 47832447000599) (lf 15772155968) (lf 47832447000599) (lf 47832447000599)) (lf 4094124059) (lf 53332690001999) (lf 3309863)) (node (node (lf 8191210140627843104910) (lf 138555109113976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1581121) (lf 66527500755017) (lf 3359067)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 109960827043856))) (node (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 91882494649641645491191824) (lf 14765555860) (lf 1157563659344150720)) (node (node (lf 1261021641035644936) (lf 126457259802696) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221912093) (lf 1843297) (lf 3244337)) (node (lf 53328528777233) (lf 565315) (lf 136905372803303) (lf 3391845)) (node (lf 10920940888539839889416) (lf 7315496973) (lf 9445818464107210014928) (lf 100065759117336))) (node (node (node (lf 7674566190327676371080) (lf 12080144436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 14967070931) (lf 3178765)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 1153045214564843680) (lf 3350935)) (node (lf 106113677893785) (lf 47833655336967) (lf 8855486620552901755048) (lf 3441009)) (node (lf 1433773) (lf 7449862223) (lf 1040471) (lf 92369446043676)))) (node (node (node (node (lf 1351829) (lf 105563719991326) (lf 1351829) (lf 1351829)) (lf 3288719375) (lf 101553901283135817486237712) (lf 208915598639164)) (node (node (lf 1286293) (lf 15772074038) (lf 1286293) (lf 1286293)) (lf 1499191) (lf 139103322218701) (lf 3490073)) (node (node (lf 8117414157133615890572) (lf 15436071014) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96114251527134608856891438) (lf 1071984270166999238) (lf 3195211)) (node (lf 125905692598437) (lf 936859236700815496) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 10268844169) (lf 12885426211) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 132506252353681) (lf 141304224751857)) (node (node (lf 118209782161559) (lf 12885934144) (lf 118209782161559) (lf 118209782161559)) (lf 12550824091) (lf 53332689936415) (lf 3457321)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 62129454227497) (lf 3293533)) (node (lf 127005338443943) (lf 1794255) (lf 131407143362735) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 117659019165736) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607919) (lf 122060220809414) (lf 3187075)) (node (node (lf 88520954929289) (lf 136352864600136) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810909) (lf 1585320401457348688) (lf 3473717)) (node (lf 53330676293657) (lf 1459208065542299714) (lf 136904835915945) (lf 3539301)) (node (lf 128104984289445) (lf 14832738501) (lf 2056419) (lf 117657945423896))) (node (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 1810525) (lf 3162383)) (node (node (lf 33537051025429) (lf 131956428636256) (lf 33537051025429) (lf 33537051025429)) (lf 103915996946589) (lf 1876069) (lf 3473729)) (node (lf 123708011454621) (lf 127008023060679) (lf 1941739) (lf 3252619)) (node (lf 1417261) (lf 14027448463) (lf 712759) (lf 10469531676)))) (node (node (node (node (lf 1543577607) (lf 123155906297886) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 132506252353743) (lf 139105067180253)) (node (node (lf 17044108140563) (lf 12214845494) (lf 17044108140563) (lf 17044108140563)) (lf 105015642742935) (lf 14832738461) (lf 3522845)) (node (node (lf 86441664234464075638292494) (lf 16644923512) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115691405495) (lf 1071983720075411622) (lf 3342667)) (node (lf 12148121765) (lf 1044949476249731208) (lf 8855504637150434525356) (lf 83572547584016))) (node (node (node (lf 13490135177) (lf 15301640227) (lf 13490135177) (lf 13490135177)) (lf 35737416605737) (lf 1794259) (lf 141304224686273)) (node (node (lf 117659959279767) (lf 15301640259) (lf 117659959279767) (lf 117659959279767)) (lf 35738222026805) (lf 123710025195679) (lf 3195179)) (node (lf 53328528793625) (lf 141300197728433) (lf 66528037642313) (lf 3375457)) (node (lf 126455515512999) (lf 1679437) (lf 62129722499121) (lf 136349106503696))) (node (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 999917328870719638) (lf 3260675)) (node (node (lf 87971199107208) (lf 125358687682646) (lf 87971199107208) (lf 87971199107208)) (lf 106115557187765) (lf 1585320401323032608) (lf 3522871)) (node (lf 106113677910173) (lf 13758963909) (lf 136904835899593) (lf 3309933)) (node (lf 1044928033423917192) (lf 8707854109071898083468) (lf 1859763) (lf 10201423896))) (node (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 169328817643556) (lf 53332555702301) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401632412) (lf 1603340847951945764) (lf 3178821)) (node (lf 123708011454609) (lf 126458200178887) (lf 1941613) (lf 3473785)) (node (lf 7315365933) (lf 16040845519) (lf 17181909224) (lf 125354795368476))))) (node (node (node (node (node (lf 1155209) (lf 136349911810076) (lf 1155209) (lf 1155209)) (lf 11611185293) (lf 53331750395977) (lf 16980598971)) (node (node (lf 10537345173) (lf 12214362166) (lf 10537345173) (lf 10537345173)) (lf 103915996995749) (lf 123709890977949) (lf 3162391)) (node (node (lf 121506840682637) (lf 138553766936676) (lf 121506840682637) (lf 121506840682637)) (lf 35738356211759) (lf 1044961022799544484) (lf 3342663)) (node (lf 1351717) (lf 12101532530700077023240) (lf 110016382146554406048989228) (lf 3391869))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 114912724066449) (lf 1153060609606910140)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 53332690034775) (lf 3162407)) (node (node (lf 122606218076303) (lf 136355548954736) (lf 122606218076303) (lf 122606218076303)) (lf 105015911309471) (lf 66528037642343) (lf 3293521)) (node (lf 30239724216359) (lf 745551) (lf 69826572574799) (lf 100065222246416))) (node (node (node (lf 10537279629) (lf 16912449571) (lf 10537279629) (lf 10537279629)) (lf 62125695639569) (lf 14765670548) (lf 141303419248833)) (node (node (lf 10330320810210796666888) (lf 117661166649416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 122609976598687) (lf 3440943)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 136904835916005) (lf 3514795)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 141303419347153) (lf 10200834072))) (node (node (node (lf 82209907429036952849072136) (lf 11275321384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607913) (lf 14832853203) (lf 3416479)) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 141302345474209) (lf 3211583)) (node (lf 106113677910161) (lf 1630279) (lf 132506789159081) (lf 3342703)) (node (lf 385059) (lf 6375989319) (lf 991319) (lf 10201579544)))) (node (node (node (node (lf 1220749) (lf 92369580261406) (lf 1220749) (lf 1220749)) (lf 8707709976289488437388) (lf 53331750363153) (lf 68726792364093)) (node (node (lf 1253525) (lf 125356540198966) (lf 1253525) (lf 1253525)) (lf 99517749035156) (lf 15101305037) (lf 3408153)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956079) (lf 128108608643271) (lf 3490121)) (node (lf 10773348923201055662114) (lf 128106595147913) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 11274616867) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 132506252353737) (lf 8523735135)) (node (node (lf 84023517546408279781031942) (lf 131954281152576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228341787) (lf 69825498701911) (lf 3326247)) (node (node (lf 8191210140627843072142) (lf 16644030584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356260913) (lf 66527500754985) (lf 3178845)) (node (lf 56627600613383) (lf 1695949) (lf 132507192058063) (lf 117657408552976))) (node (node (node (lf 11611119757) (lf 105564391079976) (lf 11611119757) (lf 11611119757)) (lf 106114751783081) (lf 1761367) (lf 1157563658807279808)) (node (node (lf 1261025489527685128) (lf 13422649416) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311917) (lf 53332690051153) (lf 3309873)) (node (lf 53330676293661) (lf 581699) (lf 132506789404873) (lf 3424613)) (node (lf 10920940892388331929608) (lf 14027432133) (lf 9445818464107209818288) (lf 105563317338136))) (node (node (node (lf 7674638247921714299016) (lf 109963242962996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 16846151899) (lf 3195149)) (node (node (lf 119857371906203) (lf 126458870415456) (lf 119857371906203) (lf 119857371906203)) (lf 106115557073053) (lf 1153045214430625952) (lf 3375425)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 3457393)) (node (lf 1532077) (lf 14027448519) (lf 1040439) (lf 98966515908636)))) (node (node (node (node (lf 1613973) (lf 10603749406) (lf 1613973) (lf 1613973)) (lf 7449485359) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (lf 34638307581975) (lf 123709890863261) (lf 3522841)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 96114251527134608856891422) (lf 1071984270166999206) (lf 3244363)) (node (lf 12148088997) (lf 8560226109437932765320) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 11342585993) (lf 13422362659) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 8855446076609906966728) (lf 141304224751841)) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 69825498701855) (lf 3506473)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 66527500738633) (lf 3162463)) (node (lf 127005875314855) (lf 1925327) (lf 1080995317913600174) (lf 9664552976))) (node (node (node (lf 9961593097067841052678) (lf 123156577386536) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 132503030849681) (lf 122060220809366) (lf 3195139)) (node (node (lf 720660063086346376) (lf 138551887888456) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 1585320401457348640) (lf 3506485)) (node (lf 53330676293649) (lf 1459221259950268482) (lf 128108608430249) (lf 3178861)) (node (lf 792726454291169416) (lf 15906480325) (lf 2056403) (lf 123155503644696))) (node (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 102266796671155) (lf 68725987057755) (lf 3211535)) (node (node (lf 33537050976269) (lf 136354475212896) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971885) (lf 59930430971941) (lf 3506497)) (node (lf 106113677861009) (lf 127008023109831) (lf 1958123) (lf 3408249)) (node (lf 3288703013) (lf 14966972615) (lf 2039929) (lf 109961632350236)))) (node (node (node (node (lf 2617319431) (lf 125354929586206) (lf 2617319431) (lf 2617319431)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 141304224653533)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 104465887019174) (lf 16980353181) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 16912449643) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405471) (lf 1908841) (lf 3178833)) (node (lf 15369347237) (lf 647245) (lf 9298240007368015970476) (lf 85771570872336))) (node (node (node (lf 13490266249) (lf 15435874339) (lf 13490266249) (lf 13490266249)) (lf 62125695672361) (lf 14698602707) (lf 141304224555201)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 123710025162959) (lf 3244331)) (node (lf 35736342749201) (lf 141300197728417) (lf 66528037642281) (lf 3408225)) (node (lf 1384489) (lf 5436448837) (lf 13577312605488510992464) (lf 138548129792016))) (node (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 6376104027) (lf 3285391)) (node (node (lf 87971199090824) (lf 126458199326806) (lf 87971199090824) (lf 87971199090824)) (lf 106115557187741) (lf 141302345490653) (lf 3178813)) (node (lf 123705863954589) (lf 15369576645) (lf 136904835899561) (lf 3342701)) (node (lf 1044931881915957384) (lf 1695823) (lf 1728691) (lf 15771828248))) (node (node (node (lf 15944596496403) (lf 136351522422836) (lf 15944596496403) (lf 15944596496403)) (lf 169328817643540) (lf 68725987057693) (lf 3522833)) (node (node (lf 85837127663781805736280076) (lf 15301697636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1564735) (lf 1603338648727093284) (lf 3195205)) (node (lf 8264866511433774596240) (lf 1646665) (lf 68727060930661) (lf 3506553)) (node (lf 11879686309) (lf 14966972559) (lf 2097401) (lf 126454307012636))))) (node (node (node (node (node (lf 1220745) (lf 138548935098396) (lf 1220745) (lf 1220745)) (lf 15906218149) (lf 62127843418185) (lf 16846119099)) (node (node (lf 99516339658901) (lf 109963377180726) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 16980353243) (lf 3227927)) (node (node (lf 121508719763613) (lf 15301853284) (lf 121508719763613) (lf 121508719763613)) (lf 35738356211743) (lf 1062975421309026468) (lf 3408201)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 110016824881924623630434348) (lf 3416479))) (node (node (node (lf 22541666164743) (lf 136350046027806) (lf 22541666164743) (lf 22541666164743)) (lf 12819226791) (lf 132506252353741) (lf 1153060609606779068)) (node (node (lf 30238247673863) (lf 126456722931776) (lf 30238247673863) (lf 30238247673863)) (lf 1531963) (lf 69825498701915) (lf 3211559)) (node (node (lf 7010483411371519295630) (lf 138554572243056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015642808479) (lf 62129454243913) (lf 3342673)) (node (lf 56628003282983) (lf 876623) (lf 69826572574767) (lf 105562780467216))) (node (node (node (lf 11611021453) (lf 1032227) (lf 11611021453) (lf 11611021453)) (lf 62126769446929) (lf 14094467220) (lf 1157563659344281824)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977629) (lf 1008928926708908190) (lf 3178801)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 128108608659657) (lf 3539297)) (node (lf 10920940892388331929636) (lf 7315497029) (lf 141303419314385) (lf 92369177608216))) (node (node (node (lf 97316511015053) (lf 100067638165556) (lf 97316511015053) (lf 97316511015053)) (lf 132503030800529) (lf 16846135515) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138605) (lf 1013431976714698912) (lf 3244351)) (node (lf 123708011454623) (lf 47834058006599) (lf 136904835670185) (lf 3375473)) (node (lf 483375) (lf 7449731143) (lf 991287) (lf 86871887822876)))) (node (node (node (node (lf 1351821) (lf 98966650126366) (lf 1351821) (lf 1351821)) (lf 3288719399) (lf 62127843385361) (lf 208915598770268)) (node (node (lf 12147957909) (lf 126456051843126) (lf 12147957909) (lf 12147957909)) (lf 846776247694688404) (lf 16980386013) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 136354877866086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956063) (lf 131407277777063) (lf 3539273)) (node (lf 10773348927599370608674) (lf 128107132035209) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 12080021539) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 123709085524113) (lf 69826438225983)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 53332690001951) (lf 3408169)) (node (node (lf 1318945) (lf 16912466044) (lf 1318945) (lf 1318945)) (lf 1441187619047702576) (lf 57731273269289) (lf 3244381)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 132507192058031) (lf 123154966773776))) (node (node (node (lf 13758603405) (lf 11274838056) (lf 13758603405) (lf 13758603405)) (lf 132503030849705) (lf 52232641372183) (lf 1157561459784024256)) (node (node (lf 1261025489527668744) (lf 15772221512) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311901) (lf 53332690051105) (lf 3391797)) (node (lf 35736342700049) (lf 1613893) (lf 132506789404841) (lf 3457381)) (node (lf 10920940892388331913224) (lf 14832771277) (lf 9445818464106941382832) (lf 10201096216))) (node (node (node (lf 7674638256168252850316) (lf 117659824472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405043) (lf 16846119067) (lf 3244301)) (node (node (lf 119859250970779) (lf 15033262176) (lf 119859250970779) (lf 119859250970779)) (lf 139101174472877) (lf 15504023779) (lf 3408193)) (node (lf 106113677893777) (lf 118211393167559) (lf 893035) (lf 3482023)) (node (lf 1532079) (lf 14966989007) (lf 843863) (lf 100066027552796)))) (node (node (node (node (lf 1613989) (lf 109961766567966) (lf 1613989) (lf 1613989)) (lf 4228243495) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 1482901) (lf 136351656640566) (lf 1482901) (lf 1482901)) (lf 1396149973036613654) (lf 139103322218653) (lf 3277083)) (node (node (lf 52231030431767) (lf 16108052592) (lf 52231030431767) (lf 52231030431767)) (lf 96114251527134608588390430) (lf 1044962122311188646) (lf 3260747)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 13490069641) (lf 14362001443) (lf 13490069641) (lf 13490069641)) (lf 62125695688745) (lf 8855378520966094717072) (lf 141304224751809)) (node (node (lf 100066162573463) (lf 14362001475) (lf 100066162573463) (lf 100066162573463)) (lf 9224227824150620029082) (lf 105785658223678075989245982) (lf 3522857)) (node (lf 18144022437905) (lf 141300197744801) (lf 66527500738601) (lf 3211615)) (node (lf 127005875364007) (lf 1925339) (lf 1076488969238724782) (lf 15771762704))) (node (node (node (lf 9961593105863934074886) (lf 125355600674856) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 118211594469526) (lf 3227907)) (node (node (lf 87971199107220) (lf 13422805064) (lf 87971199107220) (lf 87971199107220)) (lf 95507501207548606221221916) (lf 12986944728738600452128) (lf 3522869)) (node (lf 88521357631641) (lf 13758963909) (lf 136905372803301) (lf 3195245)) (node (lf 1044931881915957412) (lf 15906611405) (lf 2056371) (lf 125354526933016))) (node (node (node (lf 1812111379) (lf 12080472116) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 53332555816989) (lf 3244303)) (node (node (lf 85835946946058649289785356) (lf 138553498501216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905971869) (lf 59930162274341) (lf 3522881)) (node (lf 123705863905425) (lf 117661570236615) (lf 1925347) (lf 3424633)) (node (lf 4094042157) (lf 16040714439) (lf 25233924200) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 132505178595473) (lf 141304224522429)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 104465887019158) (lf 139103053652125) (lf 3522847)) (node (node (lf 86441664369572614550798350) (lf 16913358972) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691372719) (lf 62129454243941) (lf 3211601)) (node (lf 15369412773) (lf 630851) (lf 9298226494919463764140) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 1925155) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 14832787653) (lf 141303956250849)) (node (node (lf 18143619768341) (lf 16643981379) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311931) (lf 123710025162911) (lf 3260715)) (node (lf 53328528793617) (lf 869299194305052832) (lf 62129453998121) (lf 3440993)) (node (lf 22542605918217) (lf 6241787981) (lf 13577312605488510992432) (lf 9664708624))) (node (node (node (lf 113260302041231) (lf 131952670539816) (lf 113260302041231) (lf 113260302041231)) (lf 132504104607917) (lf 6376087579) (lf 3293443)) (node (node (lf 1269787) (lf 14362173526) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 123710025212065) (lf 3195197)) (node (lf 88521357598865) (lf 1646789) (lf 128108474212521) (lf 3162479)) (node (lf 1044931881915941000) (lf 6376005711) (lf 137454121795762) (lf 131951596797976))) (node (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 12839492372788972978204) (lf 3195157)) (node (node (lf 85837127663781805736230924) (lf 15772450916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 13134568226422339960868) (lf 3227973)) (node (lf 8265006124671624773776) (lf 12101532530700077023300) (lf 68727060930605) (lf 3539321)) (node (lf 12685025453) (lf 1712209) (lf 2040040) (lf 10469859356))))) (node (node (node (node (node (lf 1351817) (lf 10470015004) (lf 1351817) (lf 1351817)) (lf 15906349229) (lf 62128917192781) (lf 1135045110511911098)) (node (node (lf 10537345173) (lf 117659958689846) (lf 10537345173) (lf 10537345173)) (lf 103366241173668) (lf 14832853149) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 15435915366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956087) (lf 1062977070777794724) (lf 3424585)) (node (lf 55528357437477) (lf 128107132035271) (lf 139104396091621) (lf 3441021))) (node (node (node (lf 40133852209159) (lf 138549069316126) (lf 40133852209159) (lf 40133852209159)) (lf 11745419407) (lf 123709085556881) (lf 1139548160517701820)) (node (node (lf 47830433718279) (lf 12885778496) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 53332690034719) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 16107159664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864796144299262110) (lf 62129454243881) (lf 3359063)) (node (lf 30239321546759) (lf 745539) (lf 110621361578709332567834702) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 91882494582086001678942224) (lf 120960373522580) (lf 1157563659344281792)) (node (node (lf 1261025489527685140) (lf 125357748158536) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723839311925) (lf 1004422578034032798) (lf 3211569)) (node (lf 35736342732817) (lf 1153027620096835744) (lf 128108608659625) (lf 3375461)) (node (lf 89464347790445215167578120) (lf 7315628109) (lf 141303419314353) (lf 98966247473176))) (node (node (node (lf 6493974569610265067656) (lf 105565196386356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 14832853147) (lf 3383707)) (node (node (lf 102815008792731) (lf 14362329174) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 1153045214564941984) (lf 3277119)) (node (lf 88521223381137) (lf 56630687899719) (lf 9150666052579048063144) (lf 3408241)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 1040487) (lf 10469269532)))) (node (node (node (node (lf 1613965) (lf 100066161770526) (lf 1613965) (lf 1613965)) (lf 4228259887) (lf 62128917192721) (lf 208915598770236)) (node (node (lf 12147990677) (lf 12214689846) (lf 12147990677) (lf 12147990677)) (lf 103366241058964) (lf 15101304989) (lf 3473689)) (node (node (lf 8117414155484147122316) (lf 138553901154406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216672815) (lf 128108608413863) (lf 3162443)) (node (lf 11611218085) (lf 1044949476249747652) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 132505178546321) (lf 1720444884026638398)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 16845873339) (lf 69825498701903) (lf 3424553)) (node (lf 18144022470681) (lf 1441187619047702560) (lf 62129454227529) (lf 3277149)) (node (lf 100617059377319) (lf 1925325) (lf 132507191861423) (lf 125353990062096))) (node (node (node (lf 17043571204103) (lf 109962437656616) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 88520954929301) (lf 131954818023496) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810925) (lf 53332689952801) (lf 3424565)) (node (lf 53328528744465) (lf 55530505183301) (lf 136904835915977) (lf 3506533)) (node (lf 128104447402149) (lf 15906513101) (lf 9445818463007429755056) (lf 109961363914776))) (node (node (node (lf 7674638256168252850312) (lf 123157382692916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 9224371956933029675162) (lf 3326221)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 128658297356515) (lf 3440961)) (node (lf 123705863938193) (lf 127007486189767) (lf 909419) (lf 3539313)) (node (lf 128655344124076) (lf 16040730831) (lf 843831) (lf 105563585773596)))) (node (node (node (node (lf 882795696851353736) (lf 117658348077086) (lf 882795696851353736) (lf 882795696851353736)) (lf 7449468967) (lf 114912858284177) (lf 141304224768237)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 16980353229) (lf 3440925)) (node (node (lf 86440483642843358226989070) (lf 16643981419) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 3293515)) (node (lf 15369314469) (lf 1044949476249747592) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 11342651529) (lf 15033172003) (lf 11342651529) (lf 11342651529)) (lf 62126769446959) (lf 1761491) (lf 141304224686305)) (node (node (lf 117658348617879) (lf 15033172035) (lf 117658348617879) (lf 117658348617879)) (lf 1548349) (lf 123710025195735) (lf 3162411)) (node (lf 35736342749209) (lf 106115557105825) (lf 57731139051561) (lf 3318163)) (node (lf 100067236446375) (lf 128657491869900) (lf 1974385) (lf 131951059927056))) (node (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 97318390276241) (lf 122060220711062) (lf 3252619)) (node (node (lf 84122707067016) (lf 123159664394326) (lf 84122707067016) (lf 84122707067016)) (lf 95509714816837451367415836) (lf 1585320401457250336) (lf 3359031)) (node (lf 88521357631633) (lf 125907840344261) (lf 132506789388489) (lf 3244397)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 1859795) (lf 126454038577176))) (node (node (node (lf 1812127763) (lf 15772057652) (lf 1812127763) (lf 1812127763)) (lf 33538661720085) (lf 68725987057741) (lf 3260687)) (node (node (lf 85837127537679366701088780) (lf 15033417824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100905906333) (lf 1603340847951945796) (lf 3547567)) (node (lf 123708011454617) (lf 126457663258823) (lf 2056427) (lf 3449251)) (node (lf 7315267629) (lf 13893165199) (lf 17181909224) (lf 123155772080156)))) (node (node (node (node (lf 4764917767) (lf 10604077086) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 123709085556937) (lf 139104127525053)) (node (node (lf 17044108140551) (lf 117660629778496) (lf 17044108140551) (lf 17044108140551)) (lf 100617260679318) (lf 9298167940976811278492) (lf 3178789)) (node (node (lf 86441664369572614550765582) (lf 1032299) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691372703) (lf 66527500755045) (lf 3244369)) (node (lf 1026919682631073957) (lf 745549) (lf 1957999) (lf 92368640737296))) (node (node (node (lf 1207006484530069517) (lf 16107044899) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 35737416572945) (lf 14832672917) (lf 141303956250817)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860085) (lf 123710025097375) (lf 3309867)) (node (lf 53330676293663) (lf 1153027620231151792) (lf 66527500509225) (lf 3473761)) (node (lf 57727649128487) (lf 7315529805) (lf 13577312605488242360368) (lf 85772107743256))) (node (node (node (lf 113261375897743) (lf 136350717116456) (lf 113261375897743) (lf 113261375897743)) (lf 132503030833297) (lf 1558297154291458074) (lf 3326211)) (node (node (lf 32437673631771) (lf 15772336214) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 141302345490593) (lf 3277117)) (node (lf 106113677910169) (lf 1679557) (lf 136905372803273) (lf 3211631)) (node (lf 385069) (lf 7449747535) (lf 1040505) (lf 136349643374616))) (node (node (node (lf 29139004497941) (lf 12080627764) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 15101305051) (lf 3277077)) (node (node (lf 103914386186381) (lf 131956697071716) (lf 103914386186381) (lf 103914386186381)) (lf 35738356244511) (lf 1062977070778040516) (lf 3293509)) (node (lf 303139) (lf 12101424440460528091144) (lf 68726792429645) (lf 3187075)) (node (lf 15906250925) (lf 53331750412361) (lf 17181909224) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a34497c7770e79 0xa3a499c4d31263 0x666047819905e2 0x1d2249ac26d0539) (w 0x24de3b387498f0a 0x1a243338727089d 0xa22333c4ad0196 0x1e44393493985ce)) (q (w 0x1b5e3c886d69277 0x1e143c1493d8d12 0x18344a0c73b127f 0x144a4a2c4d31287) (w 0x4c22149478bb2 0x252e21c89498882 0x253631085d30885 0x11124a7c7910f1d))) (q (q (w 0x254e04a895186ba 0x24fc3b349558ba6 0x256603f827a92af 0x256e31a86331141) (w 0x256c47a8641115d 0x25760b080d892b7 0xc8618d832103dd 0x110a4afc15f01b1)) (q (w 0x5944564961811a 0x1a5a4b1c8f3104a 0x1bb234bc6cf0eee 0x18d445849658f0a) (w 0x1e043884967925a 0x25ae3c8873892d3 0x1b3a4b6c4d70f1e 0x259c49546cf8eee)))) (q (q (q (w 0x1c9e4b5872692df 0x1d024b5c1b30a29 0x25c637987418e86 0x13524b9c9650d99) (w 0x9f23cac7950e82 0x11524bac6630d9a 0x12f4229497786e2 0x25ee1aa844092f3)) (q (w 0x1baa32dc65b0ced 0x157c2ff46778f22 0x25f604687ea8bff 0x189a4bfc3550891) (w 0x21924c0c4710af2 0x15942fe4983811a 0x261e046887e930b 0xea435f87370e2d))) (q (q (w 0x98c19f498983ce 0x79c33086c09317 0x263621b84428d83 0x7ba4c7c5e91255) (w 0x1dc434249918c06 0x25f6043897c8d0b 0xa224c9c49b0885 0x25c4198499584da)) (q (w 0x1b324cbc4d712e3 0x163431449998f0a 0x19dc3c7458d893a 0x1e3e4b983328cef) (w 0x1dd24cdc5790c51 0x267637787758eee 0x79a4cfc5db053d 0x21406d46bf8d7e))))) (q (q (q (q (w 0x17ac46a49a182d2 0x1b3e36787869347 0x269e30889a584f6 0x26a603f847b05a2) (w 0x18424d5c7770f0d 0x26be14089ad8d9e 0x624120878f0501 0x26ce28785fc9363)) (q (w 0x25fa4dac47b0c21 0x25cc13d497f8932 0x4b401180da936f 0x26ee21b84529373) (w 0x26f6112821d0679 0xcbc4b2c9650f05 0x1b343c286ac937f 0x270e36782789383))) (q (q (w 0x271635787770ddd 0x9e24e3c35b0a05 0x26b6168847b135a 0x26924e4c5e90fc5) (w 0x25224e5c61100f2 0x1f02232c43708ca 0x11c422049cd827e 0x4fc1868330939f)) (q (w 0x274e3bb870693a3 0x275e1c189d58e7a 0xb43cc49d989ae 0x27763b8865493b7) (w 0x166a4efc0010d76 0x278627f8503040a 0x1aba179c2f303dd 0x27963b489e38eee)))) (q (q (q (w 0xbca4f3c471088d 0xbce14482e185c2 0xea400089dd0e25 0x27a62bc860e93bb) (w 0x13424f5c74109ad 0x1e0c30849ed9286 0x250430847838cc6 0x9e24f8c4d913df)) (q (w 0x9b414549f3858e 0x3a4244846e93eb 0x27de2c984fe88df 0xb8e17182f703dd) (w 0x197a4fcc18909f5 0x8040f7465f8cc2 0x24d414582890646 0x6240e2466184da))) (q (q (w 0x7ba4fec53113f7 0x250426c49ff84e2 0x26fe4df86109403 0x9ec501c973065d) (w 0x281e20484d8940b 0x183a504c9ef09a5 0x17ac4434a0b92ca 0x283e2f88898941b)) (q (w 0x199a508c5e9124d 0x1d0c38546678146 0x1a4a509c6b30e17 0x285606686938cca) (w 0xd1c1a282eb0641 0x25c0654a1782b2 0x195c32a80009433 0x195e49980cc8cab)))))) (q (q (q (q (q (w 0x49a499c5370701 0x15ec4674a1b81ce 0xa40654a1d918e 0x24ce0178932943f) (w 0xa72510c3c50c19 0xa1a4ffc1b513fe 0x24bc3574a2384da 0x24be13688768d5f)) (q (w 0x1b6235ac6650d69 0x14f41c146d98cca 0x289e0178a258812 0x7ba514c0e70219) (w 0x199436a4a2b81ce 0x277e4ef81e68ccb 0xdf2516c9d509b1 0x1aec0f34a2f8812))) (q (q (w 0x28c629b88fe8d77 0x7ba389c7130751 0x17ac44242d985b2 0xbc416f81ee9467) (w 0xbc64b2861485bf 0x1cfc3b5c76d0ed5 0x28de26c85c1146b 0x28e64968631124d)) (q (w 0x1e1636687850d15 0x27f251dc7490e09 0x1d243564a3d8482 0x29060088288947f) (w 0x1c22521c2010511 0x291634787098eda 0x275426b4a47819a 0xbc5238a249493)))) (q (q (q (w 0x33449884d89497 0x5440a287ee949b 0x24f649e80ca949f 0x193e328864f0001) (w 0x1ac2328c6ad0389 0x294634786b18eda 0xccc529c7830dd9 0x295e05280ca94ab)) (q (w 0x199a52cc1630679 0x1ddc34646678272 0x31c52dc6ef0d1b 0x297e13882b494bb) (w 0x334530c78504f9 0x10245248a2494c7 0x29962f488289493 0x110a533c5e910c5))) (q (q (w 0x29ae03c8a6988e2 0x9ea536c5eb1121 0x1cec331c6630d9a 0x29be2f888e68d9b) (w 0xbce0db826d05e5 0x140a538c5f11091 0x296c0654a7386c2 0x29de01780ca94eb)) (q (w 0x29e60c485370391 0x135a53dc5f111c9 0x32a393c44f0e4e 0x97c0364a45948a) (w 0x29fe1b0844894fb 0x202a540c73b09ad 0x29e2541c815005e 0x12ac4314a85805e))))) (q (q (q (q (w 0x17a446a4a8790a2 0x2a2e53388509513 0x21b4546c5e910fd 0x2a462f88896951f) (w 0x1d12549c5e91259 0x134c03c8a15942a 0x2a5e2f5887e952b 0x21fa52ac24114a9)) (q (w 0x17a44904a998956 0x2a7631885cc9537 0x9e254fc0e90215 0x4cc5044a039406) (w 0x15ec3064aa185a2 0x2a964dd88de9547 0x2a9e15982b10bb9 0x15f62be82cf0c1d))) (q (q (w 0x12d41d489690e69 0x25a611f83328e6b 0xb62554c2d10fdd 0x80417c42d985ca) (w 0x2ab61a684489557 0x111252eca5d0665 0x50c1994aaf886e 0x2b414e4ab1859a)) (q (w 0x1bdc36a827c9567 0x89c02f46d58f1a 0x72c52880cc956b 0x72a55bc02f0a7a) (w 0xe0a55cc53d005e 0x3844c44abb881a 0x19042fd40df81be 0x152431e85f881c3)))) (q (q (q (w 0x7a40f58326957b 0x150c2768514957f 0x26ae4d5874a9583 0x71a561c4bb08a1) (w 0x29045114ac58d6a 0x12dc2284ac784da 0x10dc22a4ac98876 0x172c28685ce9597)) (q (w 0x2b3604b80c48a1b 0x2b3e01780290f51 0x2b4616d82eb03dd 0x1c7437dc7810df5) (w 0x2b562ac85fc95a7 0x144a56bc3f50b65 0x153c2fe4ad989da 0x1da63bb876895b7))) (q (q (w 0x36c56ec0070515 0xc745684adf8112 0xa2a570c345068e 0x107c2754ae3811a) (w 0x1ddc3a54ae58922 0xd1c12e83208e97 0x12f427447778682 0x106425d84e895cf)) (q (w 0x2ba62bd860e8833 0x6842cf83630a31 0x1154287829e95d7 0x68404b829e95db) (w 0x1d363b6874c95df 0x1db606c800501a9 0x36c578c0090889 0x2bd6004844895e7))))))) (q (q (q (q (q (q (w 0x2aaa57bc5430bf9 0x2aae1458289055a 0x1704383c7690e0d 0x1da6016840d070a) (w 0xd041a3825b0641 0x2bee02c822e95f3 0xc6418e825d03dd 0xa6a57ec341068e)) (q (w 0xc640f74aff836a 0xad607382b49603 0x2c0e29f852b1191 0x1112582c5870c45) (w 0x255c2e04b07811a 0x2428149578c1a 0x2c2e1a683849613 0x13aa586c437160d))) (q (q (w 0x197c0004b0f879e 0x13b42a085148cbf 0x2c4e12882d89623 0x2c5629d853511fd) (w 0xd1c1a2831d05b1 0x249c12187bc962f 0x2c6e12187aa9633 0xc9a58ec0590255)) (q (w 0x7b417c42ad855a 0x2c7e0ce828a864f 0xa7a590c2290535 0x2c8e1368935044a) (w 0xa2a156c935055a 0x8fc3db4a439486 0x15ec5054b258482 0x2ca627180da964f)))) (q (q (q (w 0xa8237ac6f70de9 0x10342e04b2b843a 0x2cbe0fd8268965b 0xa2459186610559) (w 0x90c3d4466184da 0x10343cc4b31919e 0x2cd624684429667 0x7ba59bc4a109cd)) (q (w 0x144259cc2ed05ba 0x2cac1a24b3b89da 0x90c4554b2b863a 0x1bdc34e4b3d8f4a) (w 0x2cfe2f1898e8d3b 0x2d0644b82cd0fd9 0x2c4e58b8b1315f9 0x16d2303c5770c0d))) (q (q (w 0x15cc2d945b58ae6 0x16662b885988b67 0x16722cdc5710b35 0xac4139459d8ae2) (w 0xac62b98ad684e7 0x24e22b9c63d0bfd 0x15b42c24085810a 0x160e2b685828b0b)) (q (w 0xd4a0d6c1810359 0xd2c1b543538692 0xd461a4835086d7 0x16a22d3c56f0b4d) (w 0x5fc0c545a98ade 0x6360bf818c8317 0x2a822ffc16315f1 0x90c3b4493988f6))))) (q (q (q (q (w 0x197632e80008ed3 0x2329c6530001 0x1adc0f340018cb2 0x1ade35c81e68cb3) (w 0x86a0f3c6bd03cd 0x1c3c1d4421b8d86 0x1af638883a88d73 0xea2361c7150751)) (q (w 0x1c641d4470f8e2e 0x117e394845e8753 0x117a34dc7910d35 0x1d0c348445f8f22) (w 0x1a6637b86988d23 0x1b8233dc6f70cf5 0x1dfc33846e18efe 0x1a0e3bf86828ce3))) (q (q (w 0x1cca351c77f0d45 0x1dfc3ae46f78efe 0x19663bf86588e23 0x19aa35cc77f0d71) (w 0x1e0433e466b8f02 0x1b763c086dc8cfb 0x194a38ac7810ea9 0x1e0435b46538f02)) (q (w 0x1af63c086bc8d6f 0x1a9a350c7710d41 0x1dc437e46a78ee2 0x1c5e3b087208dfb) (w 0x79a000c7610001 0x1d8436141e78ec2 0x19e639b86788d87 0x1bfa340c7370d01)))) (q (q (q (w 0x1cdc39146ff8e6e 0x1c8639b87308e33 0x1c3a32ec7370cb9 0x1ba4355470f8e6e) (w 0x19be374866e8d57 0x1da2374c9ff0541 0x62413e47238a7a 0x1cc60c484fc8e53)) (q (w 0x231a399c18904f1 0x1cca39bc53f0a6a 0x24641db47439332 0x1d763a484f88eab) (w 0x6242bd89c30c1d 0x166410386248ec3 0x11241e985d30ed3 0x1dc6246894d0886))) (q (q (w 0xcba135c21f04d5 0x15ec596477f933a 0xf144c44781848a 0x13e427d856d03ee) (w 0x25360c9828a8f23 0x14cc48249c384da 0x1da431049ff91aa 0x240c29988d28ed3)) (q (w 0x2a861a684f68a67 0x103c0e689e50b81 0x9e24f2c2430052 0x96c580478f8f1e) (w 0x2b5e1a38341049e 0x93c57cc31d0689 0x111a580cad71672 0x5445034b17869a)))))) (q (q (q (q (q (w 0x2d0e04b8454965b 0xd8c1b88a2711a1 0x2d1e15b8332968b 0x2d261378011050d) (w 0x2c9e1208b270665 0xe125a5c5eb1255 0x28b41c24b4d8812 0x8161028598945b)) (q (w 0x26425a7c151164d 0x2646314862503fe 0x6960d281ab13bd 0x1754143ca41050d) (w 0x6840e249df8c4a 0x9b4511829b0306 0x9bc5a482889483 0x96c12781ee9693))) (q (q (w 0x2d4e04d865496a3 0x2d5620084070751 0x16645abc5d50c4d 0x340238049051a) (w 0x174c22a4b598222 0x13644c085c096b7 0x2d7625384d29303 0x2d44301826f0569)) (q (w 0xa4c0e54b5f8686 0x18b426b42938196 0x904199462d8b7e 0x15b42b785bc96c3) (w 0x6040bf81c496c7 0x130421d846e96cb 0x1a4c3b7446f8c02 0x1e8c4488b5096cf)))) (q (q (q (w 0x1ad4349829296d3 0x2dae5a48b508527 0x18b63a2876f0c59 0x1a1e05580010d0d) (w 0x5b43f64b6d803a 0xc7c14e4b6f8f46 0x9b45b9c0b316e3 0x2dde44a882516eb)) (q (w 0x2de62fa86b10ef1 0x24025bdc1a30d75 0x134a5bec53b0a62 0x2bbc0634b7f894a) (w 0x11c44cd4aef838a 0xc524cdc4d90b82 0x20a2189c31303ca 0x1ef218ac899063e))) (q (q (w 0x31a5c0c80702da 0x60c1464b838132 0x79c36f4b8580f2 0x3c2234b8785ae) (w 0x126c5c4c0930222 0x126c0498b589717 0x53c2ef88070f7a 0x2d662db812d028a)) (q (w 0x2dfa33fc0010cfd 0x10dc4a84b7f88ea 0x72c03d8b6c971b 0x1ad434980cd0196) (w 0x2e3e1a884f696db 0xa240c1807915dd 0x2262577c26d1446 0x2e4e2f28b918bbe))))) (q (q (q (q (w 0x1df434986b515de 0x2d665be8b590bea 0x110a5cac07b01ed 0x2e6624d8b978126) (w 0x177c4034b9b886e 0x26c03d80c6973b 0x2e7e0fc8b868137 0x239a5d0c5e51105)) (q (w 0x2e2c4014ba38bbe 0x25ea5c5c12d028a 0x1ad4577497b892e 0x2542214ba58d26) (w 0x12842698471174f 0x13bc5a284511753 0x17725a2c4371232 0x1d144aacb4512aa))) (q (q (w 0x10244688ba50e1a 0x9b421b8b8b16fa 0x1d525a2cb4b112a 0x114c5d5c4c30982) (w 0x2e943a24bad8166 0x2eb25d2c4b309ae 0x266a5d6c43712f6 0xbc5b687450ede)) (q (w 0x2ddc3268bad11a2 0x2e6c4018ba5104a 0x2df4264892b168a 0x10dc5c588bd1082) (w 0x238c5a588950b6e 0x179c486499b96b2 0x17025acc371168b 0x10241c281cd09ea)))) (q (q (q (w 0x177c4584b8b805e 0x1df437a8333174b 0x293c15b8b7d0bea 0x2ebe4cd82e905ea) (w 0x17ac44a826d12a9 0x2e2c46884371256 0x1dac3a0890116fa 0x1bc437989e313a6)) (q (w 0x238c45683330dde 0xba417a8a4f175e 0xeda4aac99b056e 0xd4038499b9242) (w 0x105c0384baf8086 0x2ec60218035076e 0x5145278b750fd9 0x228c5ba888a9767))) (q (q (w 0x2ede18f833c976b 0x32a5dcc40709b1 0x1e8a5ddc025013e 0x20e25dec16316ea) (w 0x2d4a5dfc17f09f2 0x60c5114b53814a 0xd2445c888309f6 0x2f0e05988109783)) (q (w 0xd344f3c07913cd 0x10241c280cd09b2 0x9045d24bc5805e 0x2f265638898978f) (w 0x2e3a5e5c5e50bbe 0x2f1a5e6c7130dfa 0x2f1e4aa8bcb05d2 0x11025e5c2e9158d)))))))) (q (q (q (q (q (q (q (w 0x22525e7c43706ba 0x2f4e5e58bd18bd6 0x2f1c4aa8241115a 0x13da4aacbc71256) (w 0xd2445c88bf0af6 0x4e45d987e4917f 0x183c48d4bb3828a 0x179444b4bc78ada)) (q (w 0x4e45eac82716ea 0x243a5ebc241115e 0x2f6e1b88bd98bc2 0x25c2698a6b018d) (w 0x2f6c22884550942 0x1a4c5eb8bc511a6 0x1dec3a0870b0efa 0x29ae21b8b7d0bea))) (q (q (w 0x2ecc0498aa1088d 0x11c42f2857b086e 0x29ac2bd893f0c1a 0x2df42fa87730e92) (w 0x15bc1f48bcc9543 0x1dcc3a484d70b76 0x2f142bd87790ed6 0x1df4349870b086e)) (q (w 0x2f5e2fa877b0e82 0x2f325eec437172d 0x1ff25efc4010af6 0x2f7e45f8bdf17ba) (w 0x2e5e21b8b970fdd 0x11cc23b8bdf17ad 0x15ec306847108f6 0x24fc3a488bf14d6)))) (q (q (q (w 0x10dc5508bc50ee6 0x1d043be86930e16 0x2a865be85f50ef6 0x4e440d85e51769) (w 0x13625efc24117af 0x1fe25f0c60d0b72 0x11c423d84430126 0x2a845ef8be117c7)) (q (w 0x1dec3a0893f14d6 0x2df44aa85f50ee6 0x24c4a84a6b886e 0x2a8621b8145100a) (w 0x2a845d48bdb08a1 0x1ad44818b8b11a6 0x1dec3a0870b0efa 0x10dc2fa87790ed6))) (q (q (w 0x18342398bcc9543 0x2e2c2e08401080e 0x1dcc49f87490af6 0x1df435a877b0e16) (w 0x17d43bc876b16c6 0x2f360a88bd69753 0x18425c6c0931719 0xd741cc4bdb8582)) (q (w 0xdc406585670046 0x10dc2298451012e 0x134c26c84a107fa 0x2f1446385b70376) (w 0x1a4c3858437179a 0x2ea43bd87410efa 0x1d2445f8a6b1542 0x2df44aa85f50ee6))))) (q (q (q (q (w 0x29ac5508ba917c6 0x1dcc3a488bf086e 0x159e5be89550bea 0x3414685db0885) (w 0xb9c0b68a6b8222 0x11c423d87f50126 0x9043d5889f0c1a 0x2ea446c857b0486)) (q (w 0x22fc2b388d911ca 0x17d43b98749127e 0x13e22b3c95516fa 0x121c3aa4aa18306) (w 0x2f3c20b84231753 0x18ac39a4bcd975e 0x129449543e987d2 0xbc1c2834f07d2))) (q (q (w 0x13442dd8bcd11a2 0x8c445e891716fa 0x4e409682430f72 0x1e1c4e9880311c6) (w 0x1e2c3a087890ed6 0x24040a2857b0c1a 0xfa64aa85671252 0xff42048baf11a1)) (q (w 0x2f7423883e88c57 0x4b40a288030c56 0x90c3dc823111c6 0x2f3446843e98ace) (w 0x1a4c4e98741178a 0x5b43c687870f16 0x15ec5be88030c1a 0x90c3dc82311202)))) (q (q (q (w 0x18ae21b8241115a 0x9044568b4b16ed 0xfc07d4bc591c6 0x19bc36082c101f7) (w 0x2f1425380df16aa 0x1e3420084070d32 0x210430684d309b2 0x90c2bd88bd122e)) (q (w 0x18ac4a1823b046a 0x24a4480857b11c6 0x37e1f4856712aa 0x11c423d8bdd1005) (w 0x24ac5ac84508583 0x37a1f4c8e3086e 0x159c49488e30582 0x2a8c48040df92aa))) (q (q (w 0x110c24c8baa8c57 0x2094471843707d2 0x102446843e98126 0x1e243b585c107d2) (w 0x51409c88030c56 0x240406f89290af6 0xfa62b38b7d12aa 0x28da315c4990ea9)) (q (w 0x254c46849438812 0x2df421b83e91286 0x24a4480857b11c6 0xb0406f89550ace) (w 0x25542b388e31252 0xfa604f89dc81bf 0x7222b3c0790199 0x1a4c01280cb003a)))))) (q (q (q (q (q (w 0x1c5436349438d6a 0x16124aac2490b0a 0xefc4eec6b90ea6 0x277251bc56d03ee) (w 0x17945d949dd8ada 0x19643624b599736 0x2f544574bc58492 0x2d660a8813916b2)) (q (w 0x2f3620886b90e35 0x104438e86fb171d 0x2f3e1b88450971f 0x2e3c5eac1f70b09) (w 0x2e3e208871d0e2a 0x1dcc3a4837b07ba 0x2f861df84f697bf 0x1dcc3a48bdf0776))) (q (q (w 0x197c3804bdf8bea 0x2bea380c34906a2 0x2cc4dd4afb864a 0x32c04b89ba97c7) (w 0x2f7c5f3c02917cb 0x13643be869301be 0x1d045ac84d30942 0x159a5efc5f50ef6)) (q (w 0x2a0e5ba89951506 0x13f401783bb171d 0x129c0c180cd146e 0x26545418a2300f2) (w 0x1a4c0dd8bc11132 0xf743b987490efa 0xd244994a3785d2 0x179451b4a838696)))) (q (q (q (w 0x28dc20588d4946f 0x1d0426984d90bbe 0xb8251bc5f50ef6 0x13d44994b8f836a) (w 0x1a0c0558943003e 0x16144ee8753094e 0x1dec3858a8303ee 0xbc06580cd00e6)) (q (w 0x1cd2341c77d0d26 0x2a841474bc1923e 0x2f0408a832f056e 0x2a0c4a186869543) (w 0x334039877b0e16 0x1df4349802f0196 0x24845c789109783 0x226413682a30bc2))) (q (q (w 0xa3c15b832f05f6 0x2a842538bc10306 0x25c3418bbf1162 0x2a0c06680cb00f2) (w 0x37c46a802f0806 0x1d243be86930dea 0x17d43bd870b0ee6 0x28dc2f285df07ba)) (q (w 0x136426980df17be 0x17d43bd874116b2 0x28de21b89528d07 0x24b21f4c3e90e69) (w 0x1a0e3418aa18bbe 0x2e3e18a82e70679 0x5440968bb31162 0x2cc22c4bc18272))))) (q (q (q (q (w 0x15b43064bdf886e 0x177c2f28bc097d3 0x7225f6c23117d7 0x18525f7c18102fe) (w 0x2fce2c08bf183ea 0x2025fac2bd0c21 0xbc06680cb00e6 0x1c64306857f0822)) (q (w 0x1b1c3658bdb0cfa 0x1df43498249178a 0x1dcc49f8bf317d2 0x1dec3a084d907ba) (w 0x1a4c5f2467d8bea 0x2e5416a4bf78efa 0x19ac36e8653007e 0xbc01284110e3a))) (q (q (w 0x184422e8bf70cd7 0x1df434c82750e6a 0x17d43b9893f17d2 0x2e5646083dd0942) (w 0x32c04c809f0ca9 0x1c4c38d8411005e 0x1a4c5ca84a70d72 0x1dcc49f8be90efa)) (q (w 0x1d0426c88c107ba 0x18325cac5f50ef6 0x7945ca4bf98afe 0x2fe45f982750cfa) (w 0x17d43b9893f17da 0xd4437f86ca8cfb 0x2fbc27d8249005e 0x1ad433e817f03c6)))) (q (q (q (w 0x24fc5fc8bf30efa 0x78e2fa87730e92 0x1cc30882cd0101 0x104401780cd0196) (w 0x1a4c35f86810e32 0x2fe41ee8be90efa 0x2fd43bd874109b2 0x19f62fa8773127e)) (q (w 0xd44340cad30821 0x5fc5f784fb005e 0x9d40f182330cfa 0xf745f9877d0d6a) (w 0x1d045f684d917f2 0x1dcc3a4893f0ef6 0x19fc04041e38bea 0x19f625089ba8103))) (q (q (w 0x2f9c0f1467f812e 0x37c2508bed0bbe 0x17d4341877d0d26 0x1a0e0c1828e83c7) (w 0x1d040f18beb09a5 0x78e11885f50ef6 0x22644588b751051 0xba417388048d97)) (q (w 0x1c66349877c8dff 0x2b4e0968b8f1765 0x1d5a5cac3bb06a1 0x38c08e4be78caa) (w 0x2fae01781c881c7 0x288a5f7c3ff0e25 0x1525f9c92d05d2 0x784188811f07c2))))))) (q (q (q (q (q (q (w 0x1b9433a86c90492 0x9240f083108ceb 0x19c432d86c50dce 0x46c08c83e100aa) (w 0x31c33a865500ea 0xe7c208411b9776 0x2fcc458439f8746 0x19d6136829e8cb7)) (q (w 0xaac0f386e70621 0x277208cc11f0232 0x1e4427c81e1078e 0xf0c1e384fc83c3) (w 0xc4603d847c83cf 0x1c4c36186550e5e 0x1b960fb89548d93 0x1d6a373c58f0641))) (q (q (w 0x1e462b68bd50d82 0x25564588639124d 0x179432dc65b1131 0x2e0c32f49dd8306) (w 0x116c39a83a90d92 0x25564aa892c8e6b 0x1cd425885e50d95 0x247c4ee894303ce)) (q (w 0x1d243be8693099a 0x211446085f50ee6 0x83c108811e899b 0xf1e1e384f68e6b) (w 0x72238cc7190be9 0x1a8c014804f035a 0x1cd43a981190dca 0x13e436581f717aa)))) (q (q (q (w 0x1a6c35881e70bc2 0x1a2c344868f0e92 0x1cb423e404f923e 0x1c041a8807b0dfa) (w 0x31c03c898c80f7 0x13e238804f0233 0xa72351cb790391 0x1b2e13688b1062a)) (q (w 0x2e5c37f8b81068d 0x1bfe23884750dcb 0x1bfc1d484790dc9 0x247c35180290cbe) (w 0x1b2c5dd809908e2 0x2f9c5ea46a3812e 0x1ab43a486e589f2 0x1ef4217806a8dff))) (q (q (w 0xbc014892711aa 0x2ad437f81c90046 0x2eec35183db0736 0x44c33a81a10462) (w 0x226404b86cb0132 0x79c37246a392aa 0x1a8c04f868b0e92 0x196c00686cb0132)) (q (w 0x277444c804f012e 0x177c5ac85e5099a 0x211446080df03c6 0x11c44c6404f8bbe) (w 0x10dc22344cd80f2 0x472351c34d0cb7 0x1aec17f832f0552 0x78a08ecbbb0caa))))) (q (q (q (q (w 0x1a4c0e080cd099a 0x13c0a885f50efa 0x78622d81e08553 0x1c541a88bd509f9) (w 0x1b2e208871d0df6 0x1dec3a081e109ae 0xbc3b9874903ce 0x17d43be86930196)) (q (w 0x2f9c39083108dcb 0x1ec27e8bd50eb2 0x31c01786e50746 0x1df44a186930196) (w 0x17d43b9874903ce 0xc460f386ca80f7 0x194c35285e10359 0x1b2e0e480cd00e6))) (q (q (w 0x7860f0831109ad 0x152c1b8842f0725 0x249c46a89110f7a 0x11f415d80f48623) (w 0x1d643378721007e 0x3d65ea87910eb6 0x3d427e834d0621 0x1dc2f080f583ce)) (q (w 0x1df434c84b10d0e 0xe8c2fa87730e92 0xc4608e868683cf 0x1784188807701e9) (w 0xe940f384d707c2 0xbc05f81e10746 0x1bd411c86cb0046 0x1a6434e86b50d26)))) (q (q (q (w 0x1df44a1877b0e82 0x1ec2fa87730e92 0xaa40a8823f0466 0x13c2ef81e301be) (w 0x177c42288c10bca 0x1ee0178382809f 0x9241a8858109f9 0x13e205fc6c50df2)) (q (w 0x7d430740f58ada 0xc0419741e18b02 0x7d65ee87f083cf 0x13ec21b8093162d) (w 0x2262124c17f0fce 0x11c45cb8315126a 0xe8e1ff83828553 0x204052809f0551))) (q (q (w 0x32c066809700e6 0x1df4349827517da 0x1dcc3a482490bbe 0x11c423d85f503ea) (w 0x133406640a58382 0x1a4c0e080a502a2 0x202052c5f50efa 0xf8426b41c180e6)) (q (w 0x1a1c1d484b1023a 0x13f208ec1510cbe 0xc5c1a8832f0c16 0x1adc32c86e30df2) (w 0x2f743f242a981ea 0xff428682a2862f 0x9b449389110c92 0x26ec250889909ae)))))) (q (q (q (q (q (w 0xbec19486090992 0x15e42f082bd065e 0x26415482bd0c1e 0x11cc23b80df023a) (w 0x24fc34e86930dea 0x9243bd81f50e82 0x1d2407a847108f6 0x1df40a889430ee6)) (q (w 0x332154c0970bea 0x7041548351805e 0x9240fa869304ea 0x11c423d87730e92) (w 0x17d43be81511286 0xaf417f832e8553 0x1a4c1548118874b 0x17d43be815108e2))) (q (q (w 0x8c411982390bca 0x78c02780a50bbe 0x2ef45c787ec8553 0x38a18bc31716ea) (w 0x12c40f2820f0422 0x193c34a83a9017e 0xc5c04c80010cbe 0x704066802f172e)) (q (w 0x3d4124823104ea 0xa40e080cc81c7 0x38e124827501c6 0x1ae4258811b09ad) (w 0xa401780f5017e 0x84408b40bf8196 0xc5c03a80bf041e 0x31c0148b970102)))) (q (q (q (w 0x2f044a180e30196 0x1a74349823104ea 0x102c1c240758492 0xaa42f280748103) (w 0x1d040fa85df014a 0x1df43b9877b0e92 0x11dc239847b0bea 0x37c0f18471009e)) (q (w 0x11ec5ee87f8809f 0x241203ac471009e 0x1cc08e40a58bbe 0x28dc463802f019a) (w 0x2fe45c883911f6 0xe0c34f83ff0d71 0x7c4a188c7031a 0x46405f8a37004a))) (q (q (w 0x2e6c3fc847508f2 0x1a4c34e870b0e82 0x17d43be877b0dea 0x23ec13a82330472) (w 0x228a05fc4711172 0x179444580bf1796 0x250c5c280cc817f 0x295a071c693004a)) (q (w 0x2fc4814117804a 0x18a43738b5e817f 0x206c3d782f50c72 0x4e40a787f91146) (w 0x2fc096814502a2 0x23f423880751206 0x1d606f804f11fe 0x32c0178953118d))))) (q (q (q (q (w 0x1a4c4dd8437012e 0x12842fa877d02a2 0x17d43bd874109a6 0x12cc48240bf82a2) (w 0x17d43bd874109a6 0x2fc2f28bb51036 0x13c03a80bf17ae 0x1d60fb8bf0809f)) (q (w 0x234a05fc34d0881 0x10dc4bb4119946e 0x33400e81c08237 0x4765b281cb0196) (w 0x26320c6ca371139 0x1c6406341e3812a 0x33452881cc83cb 0x846385877a83eb))) (q (q (w 0x1a8a0f1c47103c5 0x1e4341424980f2 0x13ea154c0cd039a 0x56407643178e92) (w 0xccc4ce85f487c3 0xa4c08a8b6c8a1b 0x32c5b28a8309a6 0x1ad438587410662)) (q (w 0x1df43bd86f50d26 0xaa2327c02f0bea 0x3ea154c6930d6a 0x197c1d4866d08ba) (w 0x100c1ff840b0caa 0x134c00e8073030e 0x3340e681cb09b2 0x1ad434c87410196)))) (q (q (q (w 0x17d43be877b0d26 0x22a41db40fb805e 0x72c1698b7a8d07 0x1c7c20880290c22) (w 0x1a4c08b809b0caa 0x134c1ee877d0d6a 0x2f6c3bd874109b2 0x26e2fa8773127e)) (q (w 0x1e8a08bc36308b1 0xa3a34fc89304ce 0x26ec04b80c700f2 0x1adc10a81c50306) (w 0xcc45fa82b70596 0x2d9434986f50a1a 0x134c250877d0d6a 0x24fc5f4877b0e82))) (q (q (w 0x1fba365c5f50ee6 0x13c365889d171a 0x24fc5fc84110e3a 0x136426983dd0ee6) (w 0x78c2fa877b0e82 0xb3428646cb81be 0xb4c22e866a8dc7 0x1b8c44d86110d7a)) (q (w 0x1a6413a86cb17b6 0x13c3be86b516ca 0xa4208871d17d2 0xf743b9893f17f2) (w 0x1dec3a084d909a6 0x19ae06f81e30bea 0x85435d86850155 0x1bd41988bf50526))))))))) (q (q (q (q (q (q (q (q (w 0x72c00e8be916ca 0x32c06680730d6a 0xadc15440ab8d26 0x1dcc49f877d0c22) (w 0xbc33542938bea 0xa4e0f1804f0526 0xeee5ca83bb0d01 0x3d427e8215173d)) (q (w 0x2d943b98749038a 0x716153877d0d6a 0x12d41d0830b170d 0x1bdc38b839f0822) (w 0x61c16b86db0dbe 0x1df435a8b65038a 0x1c920e2c2a707ba 0xf0401f84110cde))) (q (q (w 0x41ce841085af 0x117407286950e2e 0x31c16b80f700ee 0x13ec0c1828f00f2) (w 0xa41dd81c50592 0xadc15382a9004a 0x1bd413a850d0662 0x1dcc3a486990d26)) (q (w 0xf743be86b516ca 0x1dec3a084d909a6 0x13ea000c18d0bea 0x1e41dd828f0306) (w 0x45415480c70052 0x1bd42868331056e 0x1a4c1ee87730e92 0x12cc45885f50efa)))) (q (q (q (w 0x136402780df0002 0x17d43bd874109a6 0x3ea000c29303c6 0x47415b864f114e) (w 0x40178a830552 0x1c2c34981e304ea 0x1df435a8b650ef6 0x2e3a000c04f0bea)) (q (w 0xa543f68b6916de 0x2e8435e867f094a 0x6f416a82a5054e 0x1b6413a8317030e) (w 0x24fc5f483290efa 0x1b7401485f50ee6 0xc3c1d384b481cb 0x1df435a8b650136))) (q (q (w 0x1d0426c84d307ba 0x1dcc49f8be90ef6 0x2dfc35e409b8bea 0x1adc04d83131106) (w 0x1df435a8b6517b6 0xf7430882d317d2 0x1dec3a084d309b2 0x26e2fa8773127e)) (q (w 0x2dfc35c85eb1105 0x178404d821b0b4e 0xb4c35b8317037a 0xadc57780e517b6) (w 0x1bdc38880530c22 0x1c7438d86e10ce2 0x9401483bb0822 0x1ad45b286930eea))))) (q (q (q (q (w 0xca426983dd0efa 0x1d0426c8bf917d2 0x17d43b9893f0ef6 0x12843be869317ca) (w 0x17d43bd874109a6 0x1c7446086bc80a7 0xfa204dc0290822 0x26c06580991182)) (q (w 0x2fe402984b3094e 0x1dcc49f869317d2 0xf743be86b516ca 0x1dec3a084d909a6) (w 0x179444c40538bea 0x1c7435e84a50137 0x3965f083dd0822 0xeec072856d09ed))) (q (q (w 0x1dcc3a483dd0052 0x1df434986b515de 0x1c542c240e58bea 0x13ec20881870e3a) (w 0x46207bc39d09ee 0xeec07b80e505d2 0x17d43b987490052 0x2fdc2fa40e587ba)) (q (w 0x134c02984a101ca 0x17d43bd874109b2 0x129c0d18b6c80a7 0x2fa45ed83a90d7e) (w 0x39635a81cb16ca 0x1c2c54185e516d9 0x1ad4017877b16ca 0xea207bc5f50efa)))) (q (q (q (w 0x129c0508bf3111e 0x197407280f70966 0x1cc0c181870cbe 0x7340e5811d003a) (w 0x2a0c20180cb019a 0xf740008053005e 0x1d045b284d909a6 0x1a4c35a893f0e16)) (q (w 0x17d43be87730ef6 0x78c02780df04ea 0x11141e8849e8003 0x177c0a888b080a7) (w 0x290434f40e58002 0x2ecc569831505ce 0x1ad42f2814f0272 0x406f85f50efa))) (q (q (w 0x62ef804f01ca 0x13e38787590b05 0x1cda000c0010149 0x32a000c001146e) (w 0x39626980a59262 0x70432f8b7f0751 0x178446d40f780e6 0x45615e81e681f7)) (q (w 0x46611982390d7d 0xcc4165830b1311 0x16b40da8512831b 0x7162f28886837b) (w 0xeda000c0011745 0x27541c241e391be 0x16a210dc4d703cf 0x253c149c62f0bce)))))) (q (q (q (q (q (w 0xb0447142a58dd6 0x55c5d742a78002 0x97c1298a2a857b 0x10bc0ab8baf024e) (w 0x2ac05980290f72 0x24fc4718919104a 0xcc417d82cb0e76 0x1bd419982cd1006)) (q (w 0x97c51542d38e8a 0x24640ab8baf024e 0x97e000892a824f 0x4565fa89650229) (w 0xb5619889c50395 0x12cc41280b30cf9 0x47216bc8e3112a 0x47634986b516da))) (q (q (w 0xc3e01784d90e8a 0x23420c6c18d0665 0xf7c1f2842f00f6 0x179c2cf85a90b96) (w 0x1ee4360862f0ec6 0x8c411f82330656 0xb2c49189171082 0x48c047810680f7)) (q (w 0x55c5d5804900d2 0x23443dc82d3085e 0x2ac011802f0052 0x1ec198830d104a) (w 0x274c401860d0af2 0xb2c37a893f129e 0x1ce439e82b7059a 0x134c50487450e76)))) (q (q (q (w 0x97c324811505ae 0x238c2648895054e 0x22b430480df1246 0x17ac12f407b8002) (w 0xadc3c1407b80f6 0x140c6828f0dda 0x1c3c1c98119000e 0x1d541dc842106b2)) (q (w 0x175c21d85110b56 0x12cc41280b308b2 0x24ac08a84af094a 0x22f448b88410942) (w 0x2ae1608371115a 0x8fc2e7842f0f71 0xf4408841158462 0x49c0ab83931756))) (q (q (w 0x23c3dc842f0086 0x6d40e180230052 0x209405982a30342 0x45419882fb061a) (w 0xb342bc84f31006 0x1844324860d056e 0x1bd435a893f1256 0x2ac26987450e76)) (q (w 0x1824264889504da 0x24341b8851b115a 0x14dc46882c10a42 0x238c03d8b4b1202) (w 0x1ee00080df1246 0xaec047c6f5065d 0xe0c4c4870d0602 0x1164401836308f2))))) (q (q (q (q (w 0x245c42084371736 0x22b41198239117a 0x234401789010a6e 0x1bd45a382a88157) (w 0xd8c21b8458822b 0x2ac08a870d0706 0xbc48085370996 0x12bc45684a111a2)) (q (w 0x275c26c40ab894a 0x1d541b98b448247 0xd3432d8497090a 0x274c066838100f2) (w 0xaec19786ef0d1a 0x26241808b9b1006 0x11641b181230806 0x22f448b8841086e))) (q (q (w 0x8cc01789010a6e 0xb2435f41278472 0xcc419983010616 0x72c00e80f6831b) (w 0x1a344f180cb019a 0x2e6c401818d0dde 0x45420187450e1e 0x2cc0558127061e)) (q (w 0x12bc25284b3104a 0x210413a84a11256 0x24a445688bd122e 0xbc480853700f6) (w 0x4471889511a2 0xaec152832e8157 0x1d7c395830108fa 0x3de35e86b91312)))) (q (q (q (w 0x200a093c1a10391 0x3dc0e1c4751736 0x196a07bc3bd07fe 0x1d141a686930ace) (w 0x210407b84d70436 0x14dc49488bd122e 0x8cc11c84711202 0x22b4468802f1256)) (q (w 0x72c00e86c881ef 0x1a344f180cb019a 0x1cac23e818d0dde 0xbc29b86b90e1e) (w 0x22f448b88410386 0xef41ff89011252 0x3dc08a874509ae 0x234401789010a6e))) (q (q (w 0x15207bc8ad1256 0x194c188867307ce 0x1bd429b8123003e 0x32c06680730d3a) (w 0xbc26987450d26 0x1d7c1808292831b 0x117a0e1c6bd1312 0xa34006810f01ba)) (q (w 0x2d1206ec2f50936 0x1a1c07182e1036a 0x210417d830d0546 0x9b429b88bd1232) (w 0x3340398097112a 0x1ce01786930196 0x1cc19780f108bd 0xbc34980cd0dea))))))) (q (q (q (q (q (q (w 0x1cc06e880280e7 0x6341ff84030386 0x8fc119823900f2 0x1a4c08a894f019a) (w 0x3dc26987450e72 0x225413680ab1256 0x238c45e89171082 0x1ec49488ad01be)) (q (w 0x234401789010a6e 0x1e452340738002 0x45a5807280f7 0x2ae52d80cc80e7) (w 0x18ba06ec94f0c5d 0x238a071c3310cee 0x1cc078c001146e 0x5b424c8b8880e7))) (q (q (w 0xdcc28c40f785ce 0x12cc2f58b76822b 0x97c000807311c6 0xb9c0498994831b) (w 0xa4e23d88030387 0xa3c14f8183024d 0x3340658079012e 0x1d1415b86930d6a)) (q (w 0x9b414984d31412 0x14dc039818d17a2 0x4468802f1202 0x125c3aa418d84be) (w 0x6345e989288527 0x1ce039800104be 0x13da0c6c93d0529 0x10dc5e7425f9356)))) (q (q (q (w 0xa9e1b68450854b 0x1aa039c0f100e5 0xe5a078c0710242 0x1d52154c54b06e2) (w 0x2ea2160c4150842 0xb9c21b8b8901ee 0x1074021806c81ef 0x1ee413380f700b6)) (q (w 0x53c40188ad104a 0x4b40a281510272 0x4471892300e6 0x15242fe400181be) (w 0x181c1578ac680e7 0x10dc31885dd08ca 0x13bc06fc26d0bf6 0xbc46680f780e6))) (q (q (w 0x181c1578b4884cf 0x152427785dd08d6 0x17ec21b85fd0c62 0xb4e18389be855f) (w 0x221416bc02f1345 0x99e0008267005e 0xc3e46680f71109 0x37e07b857501bd)) (q (w 0x188a07bca510391 0xd341c043118b1e 0x1a3c04a8709088a 0x114404b83630196) (w 0x14dc189c43708a6 0xc3c06f888b0657 0x282206fc00104ce 0x15d42ee430f8966))))) (q (q (q (q (w 0x9b421b82af0aee 0xab61568ac6855f 0x2a521cec4710219 0xe7e220844508e2) (w 0x1fb45a0847b1411 0x24c5a08a088743 0x225c220844508e2 0xe861d08896874f)) (q (w 0x13141f980b508a9 0xe84049844308c2 0x2d621b84a10992 0x15241dcc5e71119) (w 0x226405a86310bee 0x110a05ac8810176 0xe841db809307a2 0xeda1d0c891074e))) (q (q (w 0xe9e221844507a2 0xe841ddc6310bf5 0x10dc05a84c10986 0x37c15788810942) (w 0xcac46a40b58002 0x6fc19840df8bd6 0x24141898307052a 0x1a2436b80df118e)) (q (w 0x25c065868d0dde 0x26fa06fc43708a6 0xcba0dfc47b059a 0x129438742959416) (w 0x129438942af895e 0xcac44e43a1895e 0x2d413380df1146 0x37606e873881bf)))) (q (q (q (w 0x1284195c437073d 0x2541d3439f869a 0x20a426084c30783 0xc141efc4371242) (w 0x1ec1d343e5860e 0xd8c1f984c11266 0x115446a89211052 0x25c05085eb086e)) (q (w 0x1ee1cf83e5031a 0x32c0c6c3631685 0x17ac482439f9266 0x19e408c407b80f6) (w 0x47c19883a500aa 0x1a24346869b0dde 0x28e41ef80a10196 0x247c48885490bee))) (q (q (w 0x14dc10d840b07fe 0xcac1a683e50b6e 0x17ac48288d50942 0x6a40d381a30302) (w 0x22c202ac00100f6 0x2d413380550bd6 0x130c341405581be 0x11941e0407b8982)) (q (w 0x15a428583730bba 0x233421b85fd08a2 0xbc050c88504da 0x14f451840b58376) (w 0x47e52880ca81bf 0x68404b81a38396 0x69e136829b126a 0x284133c0df0625)))))) (q (q (q (q (q (w 0x286414f40a18376 0xb5437781a10d1a 0x69c17d83138662 0x2214120853104da) (w 0x2820d3c8c7119e 0x2860008055016a 0x27d405ac0150889 0x22141d2c437012a)) (q (w 0x69c44e43c1805e 0xcac1a6821a834f 0x27d21efc4090437 0xcac00a83e5812a) (w 0x69c06f83df1126 0x15405084a10782 0x69e2bd85c08143 0x278c4e9876b1715))) (q (q (w 0x99a1e0c6ef0de2 0x15405089a305ae 0x2842f5892687bf 0x128410d43e780aa) (w 0x37c1ef83e70812 0x15405082d71346 0x2861f5843280ab 0xb5e12e825103dd)) (q (w 0x1541efc63f0bf5 0x25c08b43e78002 0x2cc42078956822f 0xcec19c80710f52) (w 0x24238828f0866 0x263400a835f001e 0x234c50e8095088a 0x10dc31a84c9119e)))) (q (q (q (w 0x99a1f4c5fd0a36 0x15a41b983e9005e 0x6ec21b85fd08a2 0xfa649884d684cf) (w 0x99c02a4411819a 0x42fd83e70002 0x1024017821a84cf 0x128449388d50a7a)) (q (w 0x117e1d28a3288bb 0x11ec4c680931001 0x274c1cf446588e2 0x134c3a2873d0d26) (w 0xd3447f892508ca 0xbc10d832b0812 0x10dc2fe851b08be 0x17ec31a845d0942))) (q (q (w 0x402a83e704ce 0x16c1f5806880ab 0x1a0c22880430012 0x26341e8848700f6) (w 0x1ee21b8093088a 0x1e920f3c1e709a1 0x4b4527881100f6 0x1ee0a7813902a2)) (q (w 0x3c00480710f35 0xa3c05082e70672 0x11144c6801507a2 0x86e21b863f012a) (w 0x127c00a82e7051d 0x11144c683d108c2 0x10dc10d8451012a 0x4264807b0c6a))))) (q (q (q (q (w 0x1540a78145025a 0x1b202ac0010bf6 0x28d426a407b84a6 0x1942133c5c10437) (w 0xbc4199432b8eba 0xce61b8845685e3 0xe7e1b684c308a1 0x14542888229036d)) (q (w 0xf9e2ba84ee836f 0xe5e1cb8009071d 0x15222ec6af0395 0x179c44c4055946e) (w 0x2442232c88d08bf 0x12d62f5846b8bde 0x132e41485e71039 0x13be129805900d9))) (q (q (w 0x2bfa279c0b70559 0xb7c144450b864a 0x1a4c50c45678126 0x184417d878d126a) (w 0x544166847b037e 0x32c0d080f6837f 0xc9404b81830536 0x24c2b3866113ea)) (q (w 0x2ec27981bf0fea 0xbc44f815111be 0x9b446c88c30a6e 0x49a07bc055110e) (w 0x2392093c29b0d62 0x15400080f70776 0x3de02a88e70bd6 0xc1c186811d0c59)))) (q (q (q (w 0x102412083c10662 0x14dc47380f711c2 0x20d413a88c3005e 0x227c0a888d9116a) (w 0xc3407140f780aa 0x179c46d411d8966 0x3dc1e0c54f037f 0x17f402a800111ce)) (q (w 0x41ef80f78002 0xb9c5b58bb689e7 0x53c3fa88170f56 0x237c09681450272) (w 0x11ec0e187f48aef 0x281c1e088c28b0b 0x17f4306878b0e82 0x23842bd88e70aee))) (q (q (w 0x3dc2c288d909e6 0x17ea1e0c00100aa 0xf0447284f38c6a 0x283402a800101ee) (w 0xfbc2d9400180aa 0x15400088e681ef 0x15601580808003 0xd2c1a4837d1165)) (q (w 0x1bc001806c8103 0x1b625884d68007 0x183a1e0c9b30a25 0x11fc1db43ef858e) (w 0x1dea2bbc4410916 0x102c26b45858e82 0x104c27445a7829e 0x16a631985fa89d3)))))))) (q (q (q (q (q (q (q (w 0x36a005c00b00d1 0x2be2324c0390112 0x2bf416e8b3905ae 0x19462ed8b068c9f) (w 0x16fa335cadf0012 0x2bc4bc466f8ed6 0x19ce4a084d48ce3 0xb1c2bd825f0c29)) (q (w 0x11ec1688a088cef 0x19fe2c284d68cfb 0x193a340c4b31271 0xc406d464f8c72) (w 0x1a161f983768d07 0x18ba344c45508a6 0x14a442b46958b42 0xcec1474529909e))) (q (q (w 0x1a6e004801501b6 0x144234eca010c29 0x13b428043c18782 0x1abe2aa85f88d3f) (w 0x20c069c03101a5 0x1af61158b208107 0x1b262fd861d1319 0x1aba365c35d0891)) (q (w 0x2d4450b46af8c62 0x13b41e042db85b6 0x10dc22046d78a86 0xb6e16d85fe8db3) (w 0x2c0236dc35b0881 0x147427c417982f2 0xb2c03a83328dbb 0x1b7e27685dc80eb)))) (q (q (q (w 0xa3a370c2c70ec1 0x1fc06346e3802a 0x22d2373c1450dcb 0x24436546eb8bc6) (w 0xfe334803e8def 0xe02334c36f0a21 0x14fc1c046f98422 0x18a237dc3490696)) (q (w 0x57c06a46ff85de 0x1c3e17786248e03 0x14fc37d82110be9 0xd6c22246fb805e) (w 0x1c5624d86268e23 0x27e238bc5eb1181 0x1c5c441471b8692 0x1c7633287508e2f))) (q (q (w 0x1c7e22983f308a9 0x3e2390c5e91181 0x263234bc27b0d2e 0x153c2fb47258936) (w 0x110c1e884448e57 0x14e02984428e5b 0xcc238ec71d04f1 0x18f42fd4735847e)) (q (w 0x1ce62a185f68e6f 0x11423a9c48f1319 0x28ec45f4759886e 0xd2c45c852f06fa) (w 0xac065475b8692 0x176c30e82888ebf 0x9ea3b1cb070892 0x10dc4bd4775858a))))) (q (q (q (q (w 0x1fc604389928f23 0x4e42694883886e 0x24ce2bc8714917f 0xcba49ccb0f0c51) (w 0xd6c224493d826e 0x250e104859a9283 0xf3c22085d30c41 0x81c2cd43cb8796)) (q (w 0x25562a885fc8b37 0x21e5c3cd0795 0x17b445d49798be2 0x25b64b6862e932b) (w 0xe3a4cec0871319 0xdb420a855706b6 0x275e0a5832e9347 0x11424eec4ad09a5))) (q (q (w 0xec423089f986ee 0x2632500c72d093e 0xd6c36c4a0b811a 0x10ee21d8452941b) (w 0x26ea50cc08b01ad 0x12b44094a1d8162 0x204e0ba815d116e 0x17e2375c0b10dd5)) (q (w 0x1dcc2fa4a2b8c62 0x28ce23084c49463 0x10dc51dc08b0889 0x290439088b49483) (w 0x291e24684408e43 0x2946004801301ad 0x1db252bc5610bf9 0x29443904a5b82ee)))) (q (q (q (w 0x2a562aa85fc9507 0x9ea55ac4a109c9 0x2bbe1638ad380f2 0x1bae38b86eb1505) (w 0x2c445a85511329 0x22f438b85fd1506 0xb43d349958dd6 0x1c2c22783811026)) (q (w 0x1c6c3a3874f1276 0x21a428d8995109a 0x22f44fa85fd01b6 0xd7445c88b30dd6) (w 0x5404583610012 0x2a0c04b80b1116a 0x1c8438b83490696 0xe062a48a2a8693))) (q (q (w 0x1f32227c6a70359 0xe42375c3490df6 0x88c2d946fb806a 0x140400a84fe8e43) (w 0x18843a3c5d10a03 0x25aa310c6310b0e 0x24c145474f89da 0x4fc3ce47a784da)) (q (w 0x5444e6481382a6 0x21a629c85f4909b 0xeda45ac7db076d 0x4bc37248b9922a) (w 0x126424388b88dcb 0x4400281d29277 0x265616889b492d7 0x26d6205813d09ad)))))) (q (q (q (q (q (w 0x21123a7c5470e9d 0x5fc4f949cd8bd6 0x28ae2f5882e93e7 0x17a441a4a838162) (w 0x354541ca8315f3 0x24d45154afd82d2 0x20b454180d5066a 0x210c57e87e7135a)) (q (w 0x190431a8845106e 0x284c1c249ad82fe 0x1061e480409457 0x2be21e4caf71075) (w 0x27344174a838162 0x27362f48844905f 0x2b1a57cc5e71089 0xa6c0d78afd85c2))) (q (q (w 0x270a580c26d107a 0x22458f496b92d6 0x2b6441d4b0784da 0x278c5b2851b0a4e) (w 0x1f0c09b83310dde 0x1abc41f8241160e 0x2c1e2f480008d5f 0x20dc5838a830f85)) (q (w 0x25ac41586af0b52 0x87c4188809108a 0x2c8c35e8325044a 0x2bf417d826d063a) (w 0x146c2fe4225907a 0x1af657c883a8d5f 0x2541798809836a 0x2c04136829b107a)))) (q (q (q (w 0x2be41e44225844a 0x2ba44d58bbe85e7 0xbcc41c852f0af6 0x2be441d8adb1066) (w 0x894421863d107e 0x17ec1368289056e 0x20ac5a7883e85e7 0x15642b2855f1072)) (q (w 0x14dc0ce88388793 0x32c34786b10392 0x5440bf8181005e 0x2544fa82f3106e) (w 0x64c415496b812e 0x25ae04a89f512d6 0x25ac41983c90bf9 0xa2415b82f3106e))) (q (q (w 0x894421826d012a 0xbc1b3866685e7 0x20f440482d88793 0x48a333c2f31062) (w 0x199c56341238812 0xc7416c8ac68ccf 0x9b441e86670536 0x2aaa179c2f31062)) (q (w 0x20f416c82df012a 0x24d41368b23044a 0x179c41d42f385e6 0xbce1798ac68ccf) (w 0x2efa27cc57b09f1 0x9042bd8b65147e 0x15442a1882b1072 0x18f441f86670a36))))) (q (q (q (q (w 0x17f407085fb1062 0x20261128843108a 0x1e243f3847b0c19 0x2efc325874d010a) (w 0x20fc41c857b0bf6 0x17f428d85490a86 0x1f0c40488370d7a 0x9b4112884305e6)) (q (w 0x2efc4d5860c810b 0x2faa112c8390af6 0x25320c0c17f0302 0x177c42042f3812a) (w 0x2112042c845010a 0xbca404c8410bbe 0x4c4197483b84da 0x21060da8ad8907b))) (q (q (w 0x2d924a6c0290199 0x1234505496b8482 0x28fe2ed828a9357 0x1c42042c085105d) (w 0xadc313482f886e 0x25ac4154a838af2 0x2b662388a0a92d7 0x2efa57cc40b09b1)) (q (w 0x1f9a57ec8390af6 0x1e4043827f05a2 0x2c06042882d02fe 0x20e45df857b107d) (w 0x20e628d855b0ac2 0x2c1e04289f31059 0x2c1a587c13913b9 0x8242cc4b179332)))) (q (q (q (w 0x1e4556420987ae 0x25d64ba86ac955b 0xad2590c3ed09d5 0x11c44a442b584e2) (w 0x19943c686111663 0x18c442182c713e6 0x20b44e68835086e 0x17da4f9c5fb010a)) (q (w 0xf7c4184b438ac2 0x28ac0c049f393e6 0x892515c409005e 0x20dc51588330ab2) (w 0x11c424d848f1086 0x111422187e7069a 0x214416807900fe 0x20d421b89f3107e))) (q (q (w 0x89613e851b139a 0x17f241bc62d0661 0x214416817f044a 0x9042798830844b) (w 0x2bf2515c9f3107e 0x20cc515884315aa 0x27cc41f8b650302 0x894368874d0d62)) (q (w 0x154435e41818d5e 0x60441585fd044b 0x1ac436882788303 0x9041628b650d5f) (w 0x89441584f31062 0x20b40bf87f10fce 0x10dc4f9883f010a 0x6043e189cd106a))))))) (q (q (q (q (q (q (w 0x2c1c42140858a36 0x20e44b5417f810a 0x1ab40bf86d10e9a 0x146c4f9883f162e) (w 0x199a0bfc0851086 0x1b443a68afd0a86 0x89628d89f3107e 0x21141128b011359)) (q (w 0x210c0bf88310bf6 0x17f40c087c3010a 0x124449c40859012 0x60621b8b3482ff) (w 0xbbc2c6422580f2 0x3a430385dc8923 0x1f32139caa704e6 0xf5c4a143498692))) (q (q (w 0x124631c849087af 0x1e022c6c4851295 0x18cc2fb46078a5e 0x47609f811c8ccf) (w 0x5e234dc0130d35 0x155431041798c76 0x14ac29a88f88c43 0x14a658185288d7b)) (q (w 0x1e0656789db0f9d 0x4423e1cbc31101 0x7223e6c6290412 0x13aa0d5c1ab004a) (w 0x15ec34e47e7885a 0x17b448648098812 0x23f41db482b8bc6 0x281c3ae873a905b)))) (q (q (q (w 0x17ec59f48318af6 0x20d604486829067 0x280241cc17701b5 0x2e40e982d90362) (w 0x14c0af8337076a 0xdc06d894901ae 0xa3c17382e904da 0x176c4a9808d0326)) (q (w 0x17ac44541b185e6 0x20fe235889885e7 0x210e48c85df1241 0x211625984ad11cd) (w 0x211440b84ab1051 0x24ac2f488e2908b 0x24e62ef88289233 0x7124a1cb4b1129))) (q (q (w 0x17c447141c58bc6 0x23da0e2c1c5112a 0x178c46b494b8bbe 0x25ae2f488f692a7) (w 0x2c8427349ad91ae 0x276e32585fa939b 0x1bea4f9c3711591 0x106c1db46fb86ba)) (q (w 0x4dc0654a01884e 0xef42694a2b8146 0x2140d243bd89ae 0x194e0428652834b) (w 0x195232fc0850cbd 0x21432e4655810a 0x1afe04286be8cbb 0x1aea360c0850d81))))) (q (q (q (q (w 0x21432c46bb810a 0x1ade04286b68cb3 0x2622343c0850d0d 0x21408c4989810a) (w 0x2a9e0428bc48233 0x2d4a0e0c0850381 0xffc4c44085810a 0x24f6186893c9593)) (q (w 0x1fea57ec55b0bf9 0x1b0c3974b019106 0x6244aa88508d87 0x263446d86d711b2) (w 0x1bcc3a084d308e2 0x4fc5018079065e 0x12cc186862f0b3e 0x134a397c5e70bd2))) (q (q (w 0xcbc379874114d2 0x1e439788e3086e 0x17a4259830d027e 0x251c14f472f8bbe) (w 0x4fc3978a04928f 0x624428472f861a 0x102c3dd4a6991b2 0x23c3cb4b0391a6)) (q (w 0x23e09f830d0e5e 0x4400680ed021d 0x2c1e20485be8e5f 0xea258bc8ef076d) (w 0xbf408c4b218cbe 0xe4217ec32f0666 0x2ccc3e74b35879a 0x17844884b338fba)))) (q (q (q (w 0x5dc2754b478bbe 0x12a425187129693 0x2d4e0458448969f 0x141c84b5986ba) (w 0x9f25afc35d0892 0x6240e64b6580f2 0xa24371865096d3 0xa7a5b5c08d0ca3)) (q (w 0x179c4904b6d8162 0x27e621b89f896df 0xa6a5bbc08b01b5 0x22c41c4b798372) (w 0x2b160168ac496f7 0x6840c4892f0535 0x732497c1cb039a 0x2406d46af8d5e))) (q (q (w 0x1ffc04384491703 0x15ec4f6847108f6 0xecc1d783b5105a 0x20840578aa4875f) (w 0xed61b085048767 0x291a552c26d15c5 0x10dc4a44a47886e 0xcc25c2c48d1707)) (q (w 0x114a5c3c30d026e 0xb0c3604b89933e 0x25cc1964b8b8572 0x2e362f3890892e7) (w 0x265a3c7c1890f1d 0x2dbc4844b8f82a2 0x2e5e01781cc96df 0x237a5cdc2770665)))))) (q (q (q (q (w 0x19743544b9f8bd2 0x11ec0b487fe8d53 0x13c425589ed075e 0xebe46684090af6) (w 0x255a5d0c1731069 0x2e843da824315b2 0x5a40438af28f6b 0xb4421b87ff15b3)) (q (w 0x237c3da88770ec2 0x15ec2fe851b075e 0x233420484f3123a 0x1ed61b18a26875f) (w 0x1d74250870508a2 0x2cc4204857b13da 0x443b8189086e 0xebc3ed85e911be))) (q (q (w 0x216c46689151242 0x146c2a8854f0a92 0x13c4279891d0bfa 0x38447743af96de) (w 0x150c5b743af875e 0x17f41d788fd0fff 0x2bce25584d0875f 0x17f442d855116dd)) (q (w 0xb1c563887690b7 0x2cc61d788a9056e 0x2dba5d0c08701a9 0x24562fe89150a92) (w 0x2dba5d4c57b1289 0x24ba5d7c5fd0a9e 0x2e3c17d862d0d6a 0x9042f584ab1122)))) (q (q (q (w 0x18b60a8802f0812 0x1ac435a86f1106d 0x21dc3168000906f 0x20dc0e684f10312) (w 0xbc28d840902a2 0x2c1a316c241119a 0xd342d083850e0e 0x23f42a185051212)) (q (w 0x20dc0e681830c5a 0x15c401781511242 0x9042fe851b0aea 0x10241d788a910b6) (w 0x15c648a8baf119a 0x24d40d08a3d10ed 0x224441080ad0542 0x22a417d8307061a))) (w 0x1f6c48a885b075e 0x2bac9210ae2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,936845490254913678),(5,7674566192526900969608),(31,1747438439814529037),(32,1207024626472026125),(39,2271899778577775274351287710793772),(41,9298167939327006572692),(42,99135754568056224505602065),(54,12986944721041146249247),(57,16712081639),(58,114859759342597481028755488),(61,72845455265533976401526924),(64,1477290635920277571),(65,720662262310944913),(66,1787965339640995863),(71,4685909879624235917343),(77,12214845561),(80,8855446076609772716231),(82,1589788262325731336),(85,1445673074249859080),(90,14094213268),(95,14765670469),(105,720660063086346385),(110,1589840494832894014),(111,1080989261941514281),(112,16711950529),(113,38387453479834795660148768),(114,29319919527889374464360456),(120,62870636590030026458628232),(122,1603340298196131876),(123,131957436063918),(125,126458199482454),(138,8781690634858913194150),(139,999917328869679127),(140,14905446628855839596585),(141,127008023060630),(142,4685968444011913281567),(143,1337586683192983560),(145,279805884528888644087987830792),(147,1052306464121314957438778376200),(188,9335106467317849448593),(191,9445872500153832145056),(192,139103322169492),(197,1315106069726691365),(198,118211593429015),(204,12148121757),(209,257506036793998641153001570312),(210,262474420603587145679918915602),(211,111225787599528250737033264),(213,89464348038143194538647559),(214,10847144912193109417990),(216,1008912431551160473),(219,8560329705973257519272),(222,8892375605650314944687),(223,126458199531606),(224,2435204420304990543878),(225,106115154485405),(226,16644751542),(240,1711436584655921197),(241,981902380337037398),(242,4464580457792821968916),(243,257520848090887012944982867976),(250,257506036793989633953746812936),(258,1080994217999302821),(260,131957302001805),(264,3088713),(269,13614134027244725207072),(274,139103322169365),(292,120960708026389),(303,1715930838636208196),(307,2292179711696774801765023678332960),(309,8855301951524280041616),(313,623990091857092150154440712347),(323,12617949362),(329,9335169515515287289976),(330,4612172442925433061408),(338,127008492937417),(339,999917328870793417),(340,8892371093253386739848),(342,864791745917075606),(343,122408425186410819356295234),(344,131957435981998),(346,75564874335441879613825181),(350,7674750854955969781905),(352,9150670547930928717944),(361,38388006873149807557795872),(362,257511175503540295367743766536),(363,1085496166010273969),(364,1053948428361834670),(365,9445786914165638799505),(367,1053946228801650845),(368,1139539361270243502),(369,1139539361270186141),(376,37782916774043986845630496),(377,125356540420196),(382,1000352269719158943043713048608),(391,38388006895682649101434911),(392,9445872513900143411373),(393,30409700930000576093550344481982849032),(394,869299739899117598),(395,1878058225996693540),(400,1053948428495978655),(403,9298023808193663434908),(405,32644834507252272699064356),(412,1040453574143320214),(420,548888),(424,10330505466592283009044),(425,178127595208773),(437,12027736550504854511622),(448,139104932995303),(459,127557309112518),(462,6936696433977169379421),(463,968389382498754719),(464,119688342092277903713206338),(465,99135754568059523376398344),(466,14429905077),(467,1053962173666672788),(468,15053020595190753755202),(471,16712032449),(473,8670969631968533856286),(474,129757741858980),(476,126456052047926),(477,16980582641),(478,1585320401457225760),(480,1121527164670107874),(483,13134550210374026240068),(484,31133418915280303409061913),(485,140754468610253),(491,138554573168781),(495,16712081601),(496,8043649713130834206875),(498,12282405028),(499,15436906723),(500,1265564827913945120),(503,1711436585125814325),(520,29319919473846178935898120),(524,9445818456958974943392),(541,122060489285782),(551,14647174191377277050886),(558,13023869716791220813832),(559,12214657078),(562,15436529718),(565,15436070967),(567,1139531116677685405),(584,1139543210634780829),(602,1884215),(613,15436333086),(614,14429167637),(628,9445746397715132653728),(631,72845455265533977341075596),(633,16980582593),(636,13134644792564009181220),(640,129757943210210),(645,1040432131183337631),(646,4464580475937112850464),(660,1035937876733272169),(665,9298185943824139755625),(691,1053941830553813149),(696,136904969035801),(697,136905372737737),(698,10921594017142664863807),(699,1053966021957370052),(702,1711436585461260333),(705,13429734148748914294828),(706,3088737),(710,2072795),(716,1080994217999302828),(717,1135039063399170237),(718,1135037413527748780),(723,12986944728737324933137),(724,16980582625),(729,131957436039342),(730,131407076245678),(767,9445786914167584972945),(771,111225787599526599590420497),(784,1139547611097506012),(789,9150580475938179620984),(804,110513066606745),(807,9335137997463043367072),(808,103366240968852),(809,216058464190470),(810,218257487446022),(811,29319919527889374464344072),(812,1751958533056086060),(813,120960709066900),(814,222655533957126),(815,224854557212678),(816,8633941018241987166356),(817,229252201357332),(818,3547445),(819,139104932921569),(820,8781695141208057831625),(821,99516540985481),(823,15680241429891131244592),(824,1013428127752511641),(825,14056855885013754445856),(826,100617462005910),(827,309519165813126863475016474677),(828,3318031),(829,3547409),(830,4612122919271846379549),(831,1697910392141512736),(832,4686035998005518393373),(833,87971199090833),(834,126458804109511),(835,25994340335143131013070854),(836,1035946125889699990),(838,3449113),(840,3514649),(841,3547417),(842,14093884491596093440062),(843,27807507699133690547486740),(844,3547421),(845,1157533419083047065),(846,37782916796576829731733536),(847,1062977070912282788),(848,3252517),(849,120960708673605),(851,3252519),(852,162182394429446),(853,3350823),(855,31434285157986374970015752),(856,3481897),(858,3547433),(859,1769972931565568044),(860,14352044320389790793794),(861,1783483730447679532),(862,1035953266741813289),(863,1819512527466643500),(864,1842030525603495980),(865,12876304794493026664514),(868,1139547609352347796),(869,14765596820),(870,194067829268500),(871,3121461),(874,209460522156052),(875,136905171460325),(876,14765711556),(877,125908847050953),(878,13134590746619634556964),(879,1126026915805282482),(880,4612194980714980483113),(881,108314513285268),(882,10330415389101976133654),(883,10330613559580208341014),(884,8634116662475879710870),(885,66525352976425),(890,3547457),(891,14765596829),(892,13909313446075121041416),(893,114362699792529),(894,3252549),(895,9445872506202152771741),(896,869282149525799060),(900,3481929),(901,3514697),(903,9445872513898734166173),(904,125908175888532),(905,14610298737421724516418),(906,1139548160517439645),(907,1491011),(908,18858582120),(909,13134550210372281212969),(910,196266852524068),(911,118211594543254),(912,131957436039345),(913,4169450589554852831249),(914,139102650605716),(915,29319919505397767626555414),(916,1387164214124421140),(917,140754200355017),(918,14094540948),(919,66498963705999737574637725),(920,107598382910851808959569961),(921,1387164214594281513),(922,11806208975237504303121),(923,16712081633),(924,140754200355045),(928,3514721),(929,1878056573977665577),(931,138004548878565),(932,3416421),(933,3449189),(934,3481957),(935,1040457421293019305),(937,123709487816852),(938,1117012568181407864),(940,14899929286),(941,9298185895992430764099),(942,1878060425221546020),(943,10330505461644010897425),(944,4612194980714644938793),(945,9482765972356721746068),(948,77380587633869427754893516),(949,3481969),(950,10738671766),(952,9445872508401713160340),(954,1387144422915022868),(955,77380144839928223479627935),(959,1697892797807820832),(960,900803498021822473),(961,229256563753020),(962,2531609),(967,30527775292244086824968224),(968,139102650998985),(970,14130642861308592652320),(979,100617461989533),(986,99139259521501017833545753),(993,7932964725840985636894),(998,5192923328738667914020240177209492),(1011,9445746396615218036881),(1016,139102315061401),(1023,136904970150117),(1028,309519165702428384634585186336),(1033,711647912471830561),(1045,16644882519),(1046,1026940575633997924),(1047,125908511432852),(1048,2535581006341135288118527773671456),(1049,2097239),(1050,99516540985489),(1051,6024190123210516366275912464203808),(1052,1013416029299310728),(1053,12282405033),(1054,11806208975238779363357),(1055,15436529790),(1056,8781695141208258961583),(1057,2031851),(1058,117658348167263),(1062,711652310518341665),(1069,16712032296),(1076,206716307120201),(1089,139102650605721),(1114,981897982155882520),(1116,1080983771162443888),(1119,12986944728738600050713),(1162,16712032368),(1164,16644751480),(1175,6004175131930086982673342268776456),(1176,2892057),(1177,1139548157295960173),(1178,104465887043734),(1179,3023205),(1180,10604191774),(1181,1080985420429500528),(1182,11806488200064943775769),(1183,3416445),(1184,125908846977172),(1185,16644489336),(1186,4612172460519766851616),(1187,8781695141205171814550),(1188,1802450),(1189,15033376864),(1190,10330361346455935025169),(1191,3383679),(1192,14094508180),(1193,123159664599136),(1194,16711999657),(1195,37783101313563760603562032),(1196,1387141674135953433),(1197,1157562001754161216),(1198,1013397337601654920),(1199,869282149525799048),(1200,120960373399705),(1201,9150310206077084893214),(1202,3121473),(1203,1157562001888608320),(1204,11806208974137992675345),(1205,15033172055),(1206,38387453493361538668937248),(1207,1157494381789249600),(1208,1589806406750830624),(1209,1391648023146627120),(1210,163281033789460),(1211,1040449725517078678),(1212,8412530502474114867225),(1213,139102315454665),(1214,84122639171612),(1215,112713432014996),(1216,500954135271504611083693451522241779335200),(1217,819739254820618292),(1218,16711753897),(1219,84122639777844),(1220,262470492037476332793191841836),(1221,9445818439365111021737),(1222,14765711508),(1223,16643981399),(1224,77380587561800835915980974),(1225,139102315061396),(1226,1711436584387518493),(1227,29319919473864323361013792),(1228,3416373),(1229,119860593524862),(1230,120960708747417),(1231,116010759012502),(1232,869294244422164616),(1233,1085493418707771593),(1234,209460992057364),(1235,563000534983155732),(1236,563003283292266521),(1237,1139534415212748953),(1238,15034138720),(1239,4612100382582011887636),(1240,279804976653788186213557207060),(1241,136904701436071),(1242,12986944728737324982289),(1243,176475643224084),(1244,84122571907081),(1245,14899929238),(1246,869298093920936096),(1247,4612100385331395133472),(1248,2531625),(1249,100617462030484),(1250,2629929),(1251,1044961022799585444),(1252,10201260056),(1253,671105070129446965),(1254,1153045214430617760),(1255,14094467165),(1256,11806488217657465503775),(1257,3449161),(1258,2892105),(1259,11806353092076257116189),(1260,257520848090832965900962103304),(1261,1135044011402985664),(1262,12986944727638752886815),(1263,1153060607593250997),(1264,623994323983129723818510745796),(1265,3449129),(1266,279807093712985176152765308945),(1267,115461875015701),(1268,208923115102268),(1269,1932097572764778528),(1270,4612172460519766851664),(1271,194072191664188),(1272,4612122918174146920480),(1273,1040455223679312073),(1274,100617461989524),(1275,9335097462319832735940),(1276,1035949974515990728),(1277,89464348029142593159110694),(1278,89464680070535919931039782),(1279,1026930674659958889),(1280,1053966022494265489),(1281,2398355985748044578848),(1282,2398355985748044546068),(1283,12987016787981905764384),(1284,4612122919274463854624),(1285,120960708944025),(1286,125908847091913),(1287,12214845527),(1288,16107044951),(1289,2695465),(1290,1589788262325714952),(1291,9445786914166779666589),(1292,10268885128),(1293,67102393593621030745907350),(1294,122060220588185),(1295,10330361346455935041553),(1296,1711436584052170821),(1297,103366375415972),(1298,99136086609449551411879944),(1299,99136086609449551411879961),(1300,66497856896837421320347788),(1301,10330568530181138620424),(1302,257520848017045989605989679112),(1303,99136086640987943144570948),(1304,27918278760),(1305,1008928926910234782),(1306,3023201),(1307,14430052533),(1308,1157562001888608368),(1309,14094467225),(1310,89464680070542517336350758),(1311,116010624778388),(1312,14430011545),(1313,99517749108884),(1314,1481701871268839432),(1315,139103322169540),(1316,279803768797938284000541147144),(1317,279803768023161506162335227924),(1318,29319845686869884097691656),(1319,864776896871931929),(1320,13221699734),(1321,176480005619772),(1322,37783101241484723941089312),(1323,16712081577),(1324,7121298999746992791697),(1325,123708011389078),(1326,19647258394216945212899348),(1327,9224227824150620070042),(1328,154484940767252),(1329,1955517018993661739016),(1330,10603913246),(1331,11275001896),(1332,8412679160296561352741),(1333,8117414168678689382548),(1334,15772074111),(1335,14362329143),(1336,100066833129512),(1337,127558718603428),(1338,1445673074249875464),(1339,10330505466592283009046),(1340,89464237222577360865640456),(1341,138552827412535),(1342,72845455256526777146785932),(1343,15369732244),(1344,1873550777608962080),(1345,1139548159443050557),(1346,89464237222577360865640473),(1347,963862685744357416),(1348,13422485576),(1349,14362673192),(1350,12080308276),(1351,14362771508),(1352,138550679928919),(1353,16912449623),(1354,16712081637),(1355,12080046132),(1356,810701265616691252),(1357,1925207),(1358,76473745654672370307825840),(1359,66499000599473590939918484),(1360,16912449657),(1361,1711436585461653596),(1362,100617461989529),(1363,277330607695589446404865884176),(1364,7084252354570109820981),(1365,76169411045732989051043988),(1366,14764515349),(1367,14430011540),(1368,11806479192864883712025),(1369,855784546461016217),(1370,1013430876397371487),(1371,279796513545776008663348224020),(1372,89464679944432381115809817),(1373,99136086640974748803276808),(1374,136905372786913),(1375,105565935476894),(1376,1121523316177813670),(1377,1013428127752904902),(1378,1072087508785890128507431059473),(1379,12617965749),(1380,17614238560735380151456110419145769004),(1381,14430027926),(1382,10330856742414945779720),(1383,900799093062967305),(1384,1053948428361777309),(1385,169334790389813),(1386,16711983305),(1387,77379886400860857709101201),(1388,115461674213529),(1389,16711999689),(1390,99517748904073),(1391,99517749002393),(1392,77379886400858108460269725),(1393,99517749035161),(1394,9445872500153832251552),(1395,9445746393866908729503),(1396,1711436585461653564),(1397,1040455766186188839),(1398,70428452356703584127434902),(1399,1387190607235522613),(1400,14094073993),(1401,12987079838376689066064),(1402,14765162633),(1403,16711999717),(1404,12986944727637813362705),(1405,71937838568131166416920721),(1406,16711983273),(1407,1040435979809603759),(1408,9335088447419096809500),(1409,9298059812248247607377),(1410,9445872513900143747260),(1411,111225344864159682557190192),(1412,1044961022799282313),(1413,12101951378660031799304),(1414,118210654806169),(1415,12986944727638752878617),(1416,1085494519158849702),(1417,77380144839928223144255648),(1418,1080989263015518249),(1419,1008926177124515936),(1420,1080943083862237225),(1421,7895855044022208176169),(1422,67102393539577835217404049),(1423,125906229543060),(1424,32039854985043497655091206),(1425,100617462079638),(1426,1080943079768596521),(1427,37783101282017120587423776),(1428,9482639885309171630216),(1429,9445602261084432236694),(1430,106389641527147772022104089),(1431,8855301943827497287845),(1432,1121525512113463357),(1433,8855337958878606925848),(1434,8154384229017440518280),(1435,1153045214430232671),(1436,1139539361538744494),(1437,1071984270167023814),(1438,8855301925678172479529),(1439,2031703),(1440,9297978754048064987190),(1441,140754200436905),(1442,136354877923448),(1443,1884281),(1444,9445746396615688069273),(1445,16643981367),(1446,99136086640987943144554504),(1447,119687567288493311217205314),(1448,1053948428160475281),(1449,14765555865),(1450,123314603042287727034376258),(1451,1139540462862303411),(1452,14765596825),(1453,138003139313814),(1454,12986944727639021322271),(1455,120960239345862),(1456,11806425149670160670752),(1457,1657386792460812336),(1458,169334790332452),(1459,3023129),(1460,89464348029142593159110664),(1461,12617949337),(1462,968374537145335961),(1463,1925350),(1464,869295345343127702),(1465,968380035039117471),(1466,968380035039142047),(1467,10738671752),(1468,8486358058452854882472),(1469,123708011389064),(1470,1117018059497611305),(1471,12987079838376621506589),(1472,108312634007700),(1473,1802455),(1474,16980386007),(1475,11806488200064138469401),(1476,999917327058518166),(1477,15089914069593136472110),(1478,15772467327),(1480,12214804534),(1481,1491065),(1482,178126320107589),(1483,89464347903039054343864345),(1484,139102315258013),(1485,96716463884617087231197205),(1486,10469974044),(1487,15772336255),(1488,87971467567254),(1489,14362288214),(1490,12885893184),(1491,14765670581),(1492,37783101282034715055587360),(1493,9150589481488032718968),(1494,76473708644070288323240056),(1495,16712032457),(1496,579421832369903868309172101265),(1500,12987016787981905797152),(1507,208924121587772),(1508,103366240747574),(1510,2271892346101135253292025345753104),(1512,136351656697976),(1516,138553901154425),(1519,999917328065290399),(1521,122060220588191),(1524,208915598762076),(1527,980480551227314684194674253890),(1530,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743002,get4 s2743002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac25983b311bd 0x23f42ba89970942 0x248441b85710fb6 0x9045d788cd0812) (w 0xebc454891510b6 0x2dbc2a185fd0a36 0x2bc3b643b38bfa 0x4b42b887db0aeb)) (q (w 0x22a41d9813f1042 0xece4908b9f075e 0x24ba055c0ab0665 0x1bd435a832d05f6) (w 0x146c5988ae90f1a 0x22a448a82410bfa 0x15c647e885b075e 0x153c466802f14da))) (q (q (w 0x216c2fe85e71212 0x23bc49085a9123a 0x18b62fe87ff0766 0x2c4011895d0559) (w 0x21dc31687db0ae2 0xecc47788fd0dc2 0xebc454885b122a 0xebe0b08574855b)) (q (w 0x237c49082ad14d9 0x23bc2d4891d1536 0x150c5c642ad8766 0xab62fe8921055a) (w 0x6241d9c57b0eb9 0x15d64e281cc8ae3 0x13e2316ca15140d 0xab442147078312)))) (q (q (q (w 0x61c11c81cc855b 0xe141e184d8830f 0xf1c26c47db8806 0x1b1a1e3c403069e) (w 0x1b1e12380270ca6 0x183a3ffc02f0709 0x12f44dd4821857e 0xc0435f48378166)) (q (w 0x24453f48438616 0x1dfe3bf85f490b7 0x2e8243bc40909a1 0x54c39a489182d2) (w 0x9405380c88e6b 0x73410681ac9153 0xa40e648cd8392 0xba431d89de91bf))) (q (q (w 0x23f62dd891291df 0xe3a484c0e70249 0xe3a48ac54b0856 0x113c35d491d8a96) (w 0xc6418e81ee889f 0x2332490c2ad053a 0xc7c1a0492f8d4a 0x8ec11a86ba92bb)) (q (w 0x231424a87f28477 0x265e15f8278892b 0x271617f83090d75 0xd9c1d486ab0359) (w 0x86402b46ab86ca 0x13b42a084fe80af 0x7be15681ee8433 0x1ba2190c2ad0641))))) (q (q (q (q (w 0xab450b46e9855a 0xb8e15682e293bf 0x278216fc2ad05bd 0xab416c49e1855a) (w 0x28561568ad085b3 0x1dda50bc2ad15c1 0xab45894777855a 0x17fe15685fe94db)) (q (w 0xb8253fc2ad1671 0xab433042e1855a 0xede15683b68cc3 0x264254dc2ad15ad) (w 0xab45a84991855a 0xe9e15683a695a3 0x159a56bc2ad1761 0xab416b4567855a))) (q (q (w 0x15de156857685af 0xb6a327c2ad0c9d 0xab40bc42db855a 0xab61568a0082f3) (w 0x1702500c64314d9 0x16b457d4a6d8482 0xeda570c1b504a6 0x266a57dc41f0826)) (q (w 0x2002209c41f0826 0x201a20fc8ab02b2 0xb1c30a42e785ce 0xae416186be9627) (w 0x13f62bd84fc9663 0x7ba59cc0a30dc9 0x444085804701ce 0x5ac3f7410b85c6)))) (q (q (q (w 0xc8c0f74b5182ee 0x5d43cd4323864a 0xc640f74b6f82d6 0x12fc1db4b8d863a) (w 0x286c0f74b8f8972 0xbbc4ae4a1b8646 0x2e8616b8342973f 0x586056816101a9)) (q (w 0x16fa158c2b10a25 0x24843304baf946a 0x2d0a5d8c26d1486 0x16b42894b438c7a) (w 0x2be60a98af89767 0x172a5dac4bf0ea9 0x5b419e45af8b5e 0x2eee31a85f8976f))) (q (q (w 0xde25dec0b914a1 0x2efe1ca839907d6 0x2782590c3691641 0x1e140634bc18bae) (w 0x53c20784d89787 0x2f2e32a89c4978b 0x53401582450155 0x2f4e21284ea979f)) (q (w 0x31a5eac4210b9d 0x17c44464bd7826e 0x3a40844bdb8bda 0x2f860c7832297bb) (w 0x7ba34ac30d0d29 0xa8c2ec82711766 0x16a44754bb38646 0x2f5e0518bd697cb)))))) (q (q (q (q (q (w 0xd0410fc21f1321 0x1f3c39587d69323 0x2fae2bc873097cf 0x2b024c8c991142d) (w 0x8a62d983750452 0x253250fc14f143d 0x107c5cf494d829e 0x1fe220fc8231002)) (q (w 0x2e7e3d7881b05b6 0x2b061b181a11581 0x23340e686a70475 0xd1416e8ad08d4f) (w 0x2fb618f81631536 0x17da5f8c66504f5 0x16c40f74bf38ab2 0x2fe62d585cc97ef))) (q (q (w 0x248a4aec15f12b9 0x2c125fdc9010a5e 0x242a3a3c5870e8e 0x71a582c8570a76) (w 0xcf415082310342 0x57c0568b2a838f 0x2106111884097fb 0x1a2158c2b10a29)) (q (w 0x155c3a34bff80b6 0x30061908ba08e8f 0x27da3c2c7850501 0x10545fc49f786ae) (w 0x300e244862497f3 0x2342602c58f03dd 0x19a2603c5490a96 0xad40f746698b56)))) (q (q (q (w 0x30260a187f6856b 0x302e30084890c4d 0x174430181bd03dd 0x303e191812a981b) (w 0x266a34fc5410d3d 0x43403380e900b6 0x55c2cc804703fe 0x1a41108268821b)) (q (w 0x1242cb81ff80e2 0x4360ab810d0846 0x7bc2d9804717fd 0x266a07bc15701ee) (w 0x88c2d8806f0846 0x180c1e080f7045a 0x43460586270ba2 0x1ba2037c54f02ae))) (q (q (w 0x5340fa40f78646 0xc8c15a410d8052 0x1042110c6270b2a 0x292a111c151005e) (w 0x50c055422d82a2 0x24dc53640ab805e 0x8de11b8b30856b 0xf621e0ca131699)) (q (w 0xd5c24e84230092 0x50c4d844238b26 0x16562a586688b27 0x20c22ccc51d0e0d) (w 0xda435546698a5e 0xb8c110434b8696 0x1aae319872a8443 0x1c1e29e852d1215))))) (q (q (q (q (w 0x189431486031809 0x2352509c2e31063 0x15644824a4b930a 0x12e45da4bff91aa) (w 0xd461a8885e976b 0x286e1918b1d1435 0x25d258ec143018d 0x5443df4c058312)) (q (w 0xf040e64c118296 0x38e2d280e28783 0x1af442a851f10ad 0x148c295885c8a3f) (w 0x18042ca899a8a47 0x120425c84e68b4b 0x1af62ec829c8903 0x17da609c5d10c49))) (q (q (w 0x152c2f4892b1472 0x1ca260ac5b70c12 0x30663458c179332 0x21fc60dc02f019a) (w 0x54446a8863120a 0x211c29b8870983b 0x30762f48c1c90e3 0x23dc49586370bed)) (q (w 0x30862fb88d0983f 0x284a60fc5e9183d 0x21ba570c49b15c2 0x308e42988e91836) (w 0x298a60ecc1d183d 0x298e0c4802f02a2 0x200c07b81e91425 0x3240a18825012e)))) (q (q (q (w 0x305c345835117ae 0x298c4798637091a 0x21ec42f8901005e 0x305460e8549180e) (w 0xe0444a43519392 0x29845eb435186a2 0x201c24d806f1052 0xadc16280230f7a)) (q (w 0x26c40c481f5021a 0x249c48285310482 0x9f2037c1510652 0x1afa531c09d1786) (w 0xae4161884301c6 0x1be2f4806e81c7 0x299a071c23701c5 0x8544fe406f80de))) (q (q (w 0x305c37686ad0662 0x7d4012865d1662 0x9044d88c0794c6 0x2404491818916fa) (w 0x1bc48b88bd10be 0x1be1a88a8d02a2 0x904017818903e9 0x249c46a89050a62)) (q (w 0x54460ec5e9182b 0x167c3374c1f94ce 0x3340d085170d1e 0xbc2048ab706c6) (w 0x21ac4388241045a 0x1bc60f8879108e 0x1bb2037c35102a2 0x19744218331182e))))))) (q (q (q (q (q (q (w 0x90447688b711ee 0x38a337c9b10586 0x1234216816f156a 0x24ac3dc88030cba) (w 0x19bc3558917117a 0x4340fa82c5004a 0x62429889b114c6 0x1aac4b5466f8482)) (q (w 0x199c47846ab931e 0x18cc61048719246 0x25d40e648b7918a 0x14c40c488b7005e) (w 0x23a245bcb3f0482 0x22da4bac9010cce 0x1aae4ba88710d56 0x21c642f866710a5))) (q (q (w 0x1aac43d866710dd 0x1be1a8806f10e2 0x1aae0a8854f1839 0x26c40c48241180d) (w 0x245c45e89011246 0x299c0a8851b0d56 0x102454c82228d57 0x21e4423854f10d6)) (q (w 0x22e2111c6ab10f6 0x120427589cd0796 0x2f5c0668823025a 0x18cc2468c170d16) (w 0x23fc46788f1005e 0x18cc59b80e28d57 0x2314465865d02de 0x1e043f984951166)))) (q (q (q (w 0x3054162802f004a 0x9044d88a6303ea 0xeda071c1890d56 0x27341e587690c02) (w 0x18cc24ac48d09d6 0x38e071812d12d6 0x12044e6817f1059 0xb1440d87f902b6)) (q (w 0xcc4199830d056e 0x21c606686910de6 0x206c1e584811059 0x4b409b84eb139a) (w 0x21c460a4481891a 0x18cc246802f0902 0x90407188e9118e 0x38e28d854f0d56))) (q (q (w 0x142c15e859704d1 0x25ec02485db07b2 0x20944018bb506aa 0x4b409b814309ca) (w 0x19bc216848d0652 0x624120810d0f72 0x24042b5892311e6 0x299c111851b01c6)) (q (w 0x18942e989488093 0x1a443798333056e 0x38e0178241019a 0x139c40683cb171d) (w 0x1234096813709d6 0x18cc246886b01c6 0x21e4423886f0a9e 0x1bc111804910f6))))) (q (q (q (q (w 0x6c0d6404986a2 0xb0c10a86b70d4a 0x18043b4401b8572 0x12602489c880df) (w 0x124071c5e91131 0x186c00886ca8093 0xd6c4e385f709fe 0x6b62a184ed021b)) (q (w 0x5441168ac1156d 0xe045088a890482 0x199c4b541ad835a 0x1260248543035a) (w 0x2cfa0d6c41b09c9 0x125c1db40498092 0x299a111c485042b 0x12ac3f140498092))) (q (q (w 0x12602489c886a3 0x2a021aacbaf09ad 0x17a44b34481982e 0x153c2fb85978c12) (w 0x306c451461b8092 0x19be5dd8667913a 0x20443d2863115c1 0x4e44558881149e)) (q (w 0x19be3378bbb029e 0x324466809d0d51 0xbc34586ad1152 0x1a960c48c17013b) (w 0x226c44e88a301be 0x19bc5dd85b70a12 0x19bc5dd88668cdf 0x4e40a2841e8cdf)))) (q (q (q (w 0x23fc45586351836 0x205220fc8cf1126 0x31c3d480a317da 0x306c60b868b129a) (w 0x135c25589048d53 0x102406686930e8a 0x18d435488c7005e 0x222c35288848d53)) (q (w 0x199c35486ab8e2e 0x227435288a28ccf 0x1aa628d86a59136 0x1ade40a8bed0f51) (w 0x305c38280810139 0x2e7c0c486b70812 0x51435486ab0c6a 0x107c3338139029e))) (q (q (w 0x2fb43d040818a36 0x104409c814f101a 0x18d401784091532 0x2194433886b10f2) (w 0x186c33785490102 0x17da040c0490a12 0x231204ec60912b6 0x206220fc5a91846)) (q (w 0x50409787ad17da 0x126c17789908c37 0x4b42d4861b0fee 0x186c24a88888c37) (w 0x256c352841f025a 0x16a4437441f8c12 0x146c2a4841f092b 0x2044ad872b013a)))))) (q (q (q (q (q (w 0x20602485090c12 0x135c20fc931018d 0x1e7a30dc4ad0146 0x202c015866797da) (w 0x112c543861b0822 0x53c333880a8cdf 0x213c204866f0272 0x16a442e854f10a6)) (q (w 0x212c31a83810bf2 0x16c411446679092 0x126c28086170442 0x104409c8a4f1022) (w 0x102439c89670956 0x22744558881005e 0x43433386090896 0x150c04e86d709da))) (q (q (w 0x2042a183811776 0x1efa040c0490cce 0xd043cc82ef0292 0x276096831f17da) (w 0x1efc3cc82ef1535 0x2743e08133027a 0x126c37f409d825a 0xd4404e8480821b)) (q (w 0x1f4c20485430faa 0x16a45f385f90fba 0x1f243e586350702 0x142404087c70f8a) (w 0x17a44b740498092 0x1260248b3e8103 0xd8453980110891 0x2b945da84e6813b)))) (q (q (q (w 0x23cc31d8963104a 0x10b43dc413d915a 0x123409e84eb026a 0x4b445688f30c76) (w 0x4f638c80cc826b 0xd0a0a4c02f0a7e 0x8861778a1304a2 0xcc2114c4971169)) (q (w 0x8de421832f046e 0xd4602180910221 0x10462768545138d 0x87e1a0821f068d) (w 0x2cfa024c5e30091 0xa4a024c04912aa 0x8f44214293890a 0xaec16486be847b))) (q (q (w 0xcbc11e83328577 0x8f40ef8b30847b 0x17c402441df846e 0xa040f983328093) (w 0x6d450941f38586 0x8f60a8877e846f 0xe141c1834f1641 0x1206329892e8593)) (q (w 0x140643484090cfd 0x17e631987390ee1 0x1bcc30bcb9b0399 0x32c34786910d62) (w 0x14c446346538482 0x1d7a333c0df119e 0xe042fc466f829a 0x19fe29e87fe8bf3))))) (q (q (q (q (w 0xccc19783010231 0x1a9615b877e8233 0x194e017853d0ca5 0x185e37a86b50c2d) (w 0x1d14513844d09ad 0x90432986170e1a 0x14f4017840902a2 0xbbc0ac821e8ca7)) (q (w 0x218c32989671162 0x17e447b860912aa 0x201c24d86cb11aa 0x218a10fc07900fe) (w 0x1aae01786a992aa 0x2cfc10f8381124d 0x32a10fc5e90092 0x135c3a286930d56))) (q (q (w 0x4e4051844b108a 0x16b454e46ab9052 0x1ef42a48a1304a6 0x10242058a39124e) (w 0x235410f86ab07fa 0x17e447b86090d96 0x201c24d8079167e 0x126024807f0bd2)) (q (w 0x2cb210fc3e90195 0x21fa129c8690b0a 0x1a22a4c5e90092 0x42a355c00f0012) (w 0x2dfc5f7410b82ae 0x272235bc3bd09ae 0x9143cf45498a92 0x2afc13546bf8482)))) (q (q (q (w 0x163421283b684d7 0x18dc24684eb139a 0x18de5c686e8884b 0x18a4301858f1801) (w 0x270414046258c4a 0x3540118079039a 0x16a44b546d781b2 0x25cc39946e9967e)) (q (w 0x1c5e15b87328dff 0x1c6624284390881 0x189624d81590c49 0x234239cc5db0535) (w 0x1ca23b4c7b90056 0x1dc603f81451786 0x23523d0c20d154d 0xf2641487e30792))) (q (q (w 0xb1403f87850199 0x1c3e24d870e8f0b 0x172a3ffca450705 0xb5c2d7486787f2) (w 0x20c216ec2dd14fe 0xf8408745af94fe 0x50c0c4878487c3 0x21c624d87f69063)) (q (w 0x23222dac5b50b95 0x1c1e38388cf0a4e 0x29fa44dc1770c9d 0xbbc31248a984a2) (w 0x134c2018b4e8c4b 0xaee15d82fc916b 0xbf6201847909b1 0xc0c119c2330661)))))))) (q (q (q (q (q (q (q (w 0x4fc4ee42bb8576 0x11e62a58bf88607 0x9a2119c30b0465 0x1b0c23e430b83fa) (w 0x1b0e2eb850488fb 0x2d5245bc5df11a9 0x11d626b84d308ea 0x22e62b6856f11f9)) (q (w 0x197a2c2c5850be9 0x179c3eb48cd80fa 0x24be29c88d491fb 0x249a498c5e91221) (w 0x1fc3ba492f925e 0x25364c387e28eeb 0x1f8a41ec2c51079 0x10841db49638bce))) (q (q (w 0x90c46f496b882a 0x25ce18c8a5e91bf 0x1cc24bac26114b1 0xa324c7c7431506) (w 0xed2102c627040a 0x18e445643b5833a 0x52c50149918c62 0x179c43149c1858a)) (q (w 0x148415a86dc93bb 0x280e2f388b0856b 0x24c2116c6530459 0x179c47b46538bda) (w 0x24aa509c8eb1263 0x179c46a4a458bce 0x297e22581c494b3 0x298e3298381167d)))) (q (q (q (w 0x2d3453684f50399 0x249c27ac4090482 0x1c2435880df120a 0x1ac427a40df8ed6) (w 0x1e3a27ac76b0e12 0x29b60a5878f858a 0x11242ed801515c5 0x2345b5861d12c2)) (q (w 0x6d41708ac692c3 0x2a062a4826d0536 0x37c054868f0195 0x212206fc5e91132) (w 0x812541c863060e 0x174c2ed871507a6 0x24c17a8b990892 0xbc06f42058936))) (q (q (w 0x2a0c2f488d50fc6 0x304432982fb1502 0x304406f8a6685eb 0x37c0178a7081bf) (w 0xc4a06fca891392 0x28e43f18241005e 0x299c60886670bd2 0xbd406f826d1512)) (q (w 0x194c3048549040a 0xdf45758b0681bf 0x1ab4382876713f6 0x1d244c742f58812) (w 0x241443f824105ea 0x175c1a685e91472 0x8143f884490ba6 0x816304849b010e))))) (q (q (q (q (w 0x9040a5878f10fd 0x17a451c8905100e 0x299c3048667040a 0x1ba406f89610ca6) (w 0x2a2459f883314c6 0x37c2cb8b3e81bf 0x25da06fcb3f0bf6 0x102445c42058162)) (q (w 0xb1c14a42f59226 0xdf604a8b1e8627 0x1ff21e9c0391431 0x165e238847b133a) (w 0x1ba643a83ef114d 0xfbc1688b510ed9 0x21623c7c0b10ada 0xbd412088cb0aca))) (q (q (w 0x1ff628d891316c6 0x15462a885e7120d 0x2e2417d84a10c5d 0x143c22b48338542) (w 0x18bc2f384a1120e 0x2b541bb49618ade 0x115447d84c31366 0x21d42ed89fd08a6)) (q (w 0xc3449a829d103e 0x20cc0d0896105f6 0x253c2a888590482 0x1ff43b787650d6a) (w 0x23b42fe88a71226 0x15bc2d484f30776 0xf4c1bb47658162 0x114c22a83f30a1e)))) (q (q (q (w 0x2c414e85db0bfa 0x241c21b8aec8ffb 0xa5c05885fd0bce 0x165c47642978ffa) (w 0x24fc5e3860d0f1e 0x9b443a88330f26 0x1d9448d8297053e 0xa5e058856f0ada)) (q (w 0xa5c2cbc5df122d 0x16ac59d4297911e 0x241c1b987588ecb 0x1e3e46e891f0bce) (w 0xd7c3c9c47f076d 0x10dc2bb89490ffb 0x2b1c16388749067 0x20cc46e4875856e))) (q (q (w 0x16a448b478f8f1e 0xc3418948338bbe 0x21d449e4313826e 0xc3431787970dea) (w 0x17ec2b78641114e 0x165c3ec88331236 0x1e3c25084bd103e 0x223c46e891f052e)) (q (w 0x165e2ef891e8adf 0x207c238813901c9 0x25c05984a11292 0xbc21b845508a2) (w 0x15442fe40e590b2 0x207a072c91701ca 0x154625084b317c6 0x18840178a491225)))))) (q (q (q (q (q (w 0xe04489462190b2 0x1cf448389d3144e 0x188423884d30bce 0x18861b18afd10b2) (w 0x2514317c4711705 0x15b4310891b0f1f 0x1e3e2b6878e8c43 0x14bc26b8a3505e9)) (q (w 0x241c1c089130812 0x23ec3c7891b0bce 0x154646585510c42 0x2b441fb83eb0005) (w 0xa8413889b306ee 0x229c059831f16e2 0x53c0a8881f0f66 0x3942a8812d0272))) (q (q (w 0x2522072c9171196 0x2b6c48345519466 0x165c48b80e50bce 0xa5c3ec856f11da) (w 0xa5e44788dd123e 0x24b22b7c1450cf9 0x18f449245978bd6 0x12fc0d6462191ea)) (q (w 0xf161e28582835b 0x16f23c7c47b1011 0xe0a2dec57b0a62 0x1a4c38580cb022e) (w 0x197a08bc77d0ef6 0xe0e1d48099013e 0x18a23cbc0970191 0x24323d9c58f05da)))) (q (q (q (w 0x152441547d9948a 0x202624688ef0b52 0x73240fcba311c5 0x6240178a79041a) (w 0x2e8c5c288e29067 0x20264048b850b52 0xa9a2e5c3f50b95 0x12ec27442a78976)) (q (w 0x12344e683b689d3 0x5dc2c6863b15ca 0x2c426348599012 0x5fc53f8bfd1656) (w 0x139c4e684eb086a 0x21640bb858d0c76 0x123440481791136 0x5fe1f5837682f3))) (q (q (w 0xab421283cb0869 0x2d2427389cd096e 0xf2e0bb863b091a 0x13a42c68ae5076d) (w 0xf2e31d81770796 0x1312212c02f0149 0x11a622b845508d2 0x127a263c2d112b1)) (q (w 0x118e224844508c6 0x1142274c2ed0641 0xb1404744eb8bb6 0x140e2a185028b1b) (w 0x9ea31dc2c7011d 0xb1c1964809858e 0xd9c204872690b3 0x1a7e2c3869e90eb))))) (q (q (q (q (w 0x2c450e868508a9 0x1b3c4ca4685886e 0x134425084508d9f 0xabc421488f86c6) (w 0x229e16887609137 0x1e40608b0b0cb5 0x4762d0811c8183 0x141246ec1890eb9)) (q (w 0x305c518450593d2 0x54412081f491db 0x23be247844883eb 0x139a47dc3cd09cd) (w 0x244e25b84e788fe 0x916122814d0665 0x2a8a4a7c0b31435 0x6cc2b54959927e))) (q (q (w 0xe4a288c5190a22 0x278427f83cf000e 0x15ae04682888727 0x157c5ff86e1124d) (w 0x17b4473496186f6 0xdbc1b6891112ef 0x263e23f848b1336 0x50c309896516c1)) (q (w 0x2d414749cd859a 0x25a60a9896893d3 0x27f611f813b0665 0x1d8a50dc5ed1221) (w 0x286a3b1c5fb002a 0x192c4738a3180e6 0x5419d84e3161a 0xa0c2fd876315be)))) (q (q (q (w 0x54224476396d6 0x21fc4c38763146b 0x25de21b89768ec7 0x24aa4c3c19310fd) (w 0x218c4bc8a4595ee 0x15ec3ae86ec92f3 0x24b449388b116c2 0x23dc2fc8abd0c82)) (q (w 0xa1415b818312f2 0x24ac56d88d50a6e 0x17ec4318a45120a 0xc8c09345f99256) (w 0x32c22580b70d1e 0x60c27885370002 0x218c01782830402 0x2412093c7e3012e))) (q (q (w 0x2b6c46a8127033a 0x17e444c82851762 0x15d2093c92b0fc6 0x22c429e8b610482) (w 0x23dc55e8641124e 0xadc0c185fb024e 0x24ac56d88d5005e 0x201a093c8630fc6)) (q (w 0x22c40a1801511de 0xb9c45842018c82 0x17ea141c151028a 0x49c14188f70402) (w 0x49e14287e31256 0x80600a89770889 0x49e0938911050a 0x1362141c11f0399))))))) (q (q (q (q (q (q (w 0xb9e201828588ee 0x1d92278c02f043d 0x674000457586e6 0x17e42f88bc88bf3) (w 0x261c09388630fc6 0x17e6495887f0ec6 0x123c049800d0221 0x3844588143100e)) (q (w 0x6a41954765825a 0x25de01782828657 0x2b6c2bd832b1221 0x2a44bb88d517fe) (w 0x1bc45b040a98a36 0x73440386b1059a 0x23544f4802f0126 0x2a44738437146e))) (q (q (w 0x249c1208ac71132 0x16a449685fb0c7a 0x60c28d88b110c6 0x23dc2fe80e10eca) (w 0x1f8c4c381270bf2 0x2a6495887f0ec6 0x90429e82c70d5d 0x18cc4588927125a)) (q (w 0x49e01786410c7a 0x17ea195c1430f09 0x49e4318183024e 0xe5a2fcc0111469) (w 0x104c4318961131e 0x17e4246892d08fe 0x49e3f1812711aa 0x49e09380e11161)))) (q (q (q (w 0x104e03f82d1135d 0x7ec3de816d15ad 0x15642bd819f13ca 0x218c0c1851b17fe) (w 0x17f431f892706f6 0x49c47b87e304ea 0x201c24384990bf6 0x11c43f181830826)) (q (w 0x7ee4b385fa833f 0x28e20cfc8b1033e 0x17ec4b08bff1362 0x28e2357c37b0bfa) (w 0x1abc431476396c2 0x49c47b8151058a 0x1abe3f1880700fe 0x126c49689610bf9))) (q (q (w 0x67e431819f0d5e 0x11544dd83f31335 0x201c04b84870932 0x10dc0a8832b0196) (w 0x10244478a248d5f 0x1abc45883df124e 0x11c434587050e76 0x2d2357c437005e)) (q (w 0x1e0a3b2c18316ca 0x201c24d892d058e 0x26643b2432b8656 0x218c0c184370d5e) (w 0x23dc3f1819f11aa 0xcaa357c92b024e 0x5644de432b88e2 0x2e341e48b790536))))) (q (q (q (q (w 0x218c2a1819b1222 0x66c1d989048337 0x1e0c15b82d1100e 0x17f44b789270a36) (w 0x1d942fd83df0bb6 0x60c4cc832b1162 0x2354431802f08e2 0x49c47b87e3033e)) (q (w 0x66e35788e71256 0xd2c57b834f1209 0xd9c10684a31222 0x7240e68b4d09a2) (w 0x249c28d8409144a 0xa4448f83df0bfa 0x195445a84d88657 0x334065807d014e))) (q (q (w 0x1cec19588b102a2 0x66c34586ad0e0a 0x230448f86af11ce 0x218c01784710306) (w 0x23dc3f1819f11aa 0x2d2053c92b024e 0x239c093c4370022 0x29c44c85f10337)) (q (w 0xfc403340a78bf2 0xcae0b6819f80e2 0x28521a5c9ef140d 0x2b145ff434f849e) (w 0x68426a857b0e8a 0x2c6414d840f04ce 0x146c31f8335124e 0x17ec42280b90f7a)))) (q (q (q (w 0x4b40af81730bfa 0x35c23885db086e 0x542fc844501b6 0x38447b808b000e) (w 0x218c0c184f3125a 0x22c4181882884cf 0xc0c0568a0e8607 0xb143b186f30e82)) (q (w 0x192c304849b100e 0x11c426488b10b6e 0x28c44934303825a 0x10dc2fd88e70606) (w 0x17e422280db01ae 0x218c0458007002a 0x130421d426784ce 0xd9e370892c8607))) (q (q (w 0x22c0038b290bf1 0x99c47b85fb0767 0xf26120885884cf 0x29e4958267014d) (w 0x802133c4ad10e9 0x24ac4aa89110116 0x2f8414d4201814e 0x12a41ff872687e3)) (q (w 0x7460e885fc8877 0x2354139839d0cd1 0x17f44aa856507ce 0x24142f888e7086e) (w 0xc8418a81910406 0x9d40c1833d063e 0x190447b86350226 0x5642fd863f124e)))))) (q (q (q (q (q (w 0x281c3178a6e8323 0x292c13c86d30e82 0x9ce2ed84448407 0x6bc00a801107e2) (w 0xadc50a82031132 0x23dc0c181d10322 0x22c431f89270c82 0x73c2fe41918bf6)) (q (w 0xb4410141cf8536 0x54008827283a3 0x74444c8315039e 0x44c0c18191100e) (w 0x18fc493864111ee 0x25d20c8c5fb1162 0x19c1908059142a 0x984003800d031e))) (q (q (w 0x5140a788070f7a 0x190447b8191025a 0x17ec3f188b112de 0x64649580a70402) (w 0x201c0e7c48f0bf1 0x7460a8814311ee 0x80e2bd871d0db9 0x24441018afd1209)) (q (w 0x24b4101c2c712aa 0x23dc31e8633124e 0x286a139c5fb0306 0x136218ac2750a92) (w 0x13ec2dc834d139e 0x1b443a6851d0dba 0x24421cec6d30e82 0x239c21b839d12aa)))) (q (q (q (w 0x7440c18333062a 0x192c4cc86ed0fc6 0x9cc26483290b6e 0x29c10085fb0322) (w 0x17e20e8c92b0152 0x74416288070936 0x17ec19485b70c96 0x29c0c882730992)) (q (w 0x74605489051256 0x744139ca57124d 0x74649580a9014e 0x24b4403849b0891) (w 0x4413c82c7058a 0x6440c181d1002a 0x2a40538afd0152 0x99c52541919256))) (q (q (w 0x9d405185491222 0x182451c87e3026e 0x17ec0cd863311ee 0x180c300872e83a3) (w 0x22c44b7870f05de 0x24ac304849b03a2 0x7464148201014e 0x1d3c482852f09f1)) (q (w 0x1cec1b18749141e 0x99c48884d70e4e 0x1f8c09c80a3095a 0x261446a819b0812) (w 0x190431f88f7124e 0x66e41481830bf6 0x66c26485b713b5 0x249a133c273125a))))) (q (q (q (q (w 0x80e47b8b430406 0x24b40cd88b104ce 0x29c495818303a2 0x16a4496419b8402) (w 0x384458820303a3 0x249a101c18311ee 0x197c2508a5708ea 0x26404f88e71376)) (q (w 0x1d043728b39012e 0xb1414086d30d22 0x1fc0c188c1123e 0x249a133c829025e) (w 0x18fc168847b0696 0x23542fd88b112ce 0x99c414812f130a 0x66c40387e30406))) (q (q (w 0x2a405382010322 0x9c40f740a79256 0x178c47340a99242 0x4b411883468323) (w 0x1a4c35a80cd039a 0x9c00e80ca8337 0xbc08f8a788403 0x121c19583b6823f)) (q (w 0x121c1db42038932 0xdcc56142678932 0x17e4245879284e7 0x10dc25b8452862b) (w 0xd1e2458bd28657 0xe7603f82d10501 0x642076c46701d9 0xcca053c0a7024e)))) (q (q (q (w 0x140a1f3c2cd028e 0x199440443f189da 0x11d61ae8a3a88a7 0x23ba254c0870885) (w 0x123c27244f9810e 0x7460e888f689f7 0x252422284e31701 0x16e62f481d08a07)) (q (w 0x742301c95b0bf5 0x13e2319c4c90bd6 0x267a27cc16b1702 0x8c22182d50342) (w 0x17ec06a80d709c6 0x239216ac5fd0a36 0x90416a80b10b72 0xc342fd862110c2))) (q (q (w 0x209c09884c903a2 0x22c27c880502c2 0x7462d48633112e 0x26142dc868511c9) (w 0x18cc44b81d112aa 0x140a0e8c5a90992 0x180a16ac3b3147e 0x2f520e8c4c903a2)) (q (w 0xec424f43b38b22 0x17ac43245038756 0x18ce2f3887e8b73 0x110a357c36d076d) (w 0x1b76238847b12fa 0x26fa38ec63310e5 0x179c439472f861a 0x1d3e166872e8e9b))))))))) (q (q (q (q (q (q (q (q (w 0x2cd23b1c5e910d9 0x1abc22a476586f2 0x10dc3c889bb0982 0x2b6c3a647858166) (w 0x202643f879390d6 0x21ca214c42909dd 0x1ffa277c63312aa 0x26ec228809706c6)) (q (w 0x6344ec4633886e 0x63631984a109e2 0xbc43c853d0812 0x13bc42384371012) (w 0x1c72404ca8d10da 0x1fac0a288090702 0x2c42dc438190fa 0x2a3443683810f8e))) (q (q (w 0x88c4a4438190fe 0x10dc1c085b98e3e 0xe06546886d10fa 0x10dc38ec49b1291) (w 0x21b443e83810fd7 0xe0643e8495151a 0x13da153c2a7076d 0xfa224ac57b0a3a)) (q (w 0xfa60a78a1f081e 0xbc27884a10c65 0x4e43c984090a7a 0x2c405987c7101a) (w 0x18ce43f887b012e 0x15423c9c34d155d 0x154621b89bb0e3e 0x219431981130992)))) (q (q (q (w 0x143c3a647c7952e 0xa842ed85fd08aa 0x1f1c406831f16e2 0x2a5c432887f0c66) (w 0x143e43f876310f6 0x21ec28783df10f1 0x211c277887a8a1f 0xd3c54d44ef8a1e)) (q (w 0x384437434f942e 0x25f2277c87b09de 0x162410c40ef81de 0x107e20f84d88a1f) (w 0x19522c4c1450291 0x161426c4633804e 0x1d8e1f587588b0b 0xe3a2c5c58b0431))) (q (q (w 0x1f1e3c8835b0d5e 0x2026259813909ad 0xf62406c5df10f5 0x15d2026c359009a) (w 0x55c4a743598a82 0x12bc1ff84d087b3 0x16be31c85ae8aeb 0x2bd2422c08b15e1)) (q (w 0x129c4c448478116 0x2196039874c90b3 0x9cc2bb87fd1705 0x17cc277864b086e) (w 0x1d341c086090bf6 0x12cc45f44ef90ca 0x13be277880c8aef 0x1d7a3a6c48717b9))))) (q (q (q (q (w 0xe8435b475f829e 0x2b4450a8a288743 0x13bc43f424f849e 0x1ade1b0865a89df) (w 0x16ca3fec3ff00d9 0x2bc4af422b8456 0x2b4418d89088b67 0x14fc2fa431b82ae)) (q (w 0x219659f8ba2901b 0x21b43e8807f0fe9 0x26404f8bca90d7 0x1a4c19980cb0472) (w 0x20343bf877d0dea 0x1952436c53f026e 0x1962437c099013e 0x1f9a17fc30905fe))) (q (q (w 0x29ca32cc16f091e 0x21ce27687e7833a 0xbc29f86f91019 0x21d653a8b608df3) (w 0xa3430c83d50b35 0x67635b819d076a 0x672115c3f90455 0x13b421b85dd012a)) (q (w 0x676439854104da 0x24621dac5df0fc5 0x21cc2a1819d10ca 0xfe6059880a833b) (w 0x1e040e58b251679 0x16c20d806a8397 0x1eb409d88188a83 0x17762f188e48a87)))) (q (q (q (w 0x162a1f3c23f07cd 0xefc4c4458b86b6 0xccc1978615041e 0x2b2203ac07517ea) (w 0xef426984d708e6 0x11fc2458754877b 0x39e0738128877f 0x2c12094c5f310c9)) (q (w 0x18e43a345238a46 0x186631c86248c2b 0xb72312c3ed0ec5 0x17442d242dd8c72) (w 0x10ee1b2843a8b4b 0x186a127c16d049d 0x18e411045d18272 0x186e29a88ec8443))) (q (q (w 0x13d23a3c09314d5 0xbc43644f58a6e 0x1d65f480748ec7 0x2196430853b1249) (w 0x143a374c56d0dd1 0x14d4430435786ae 0x3a41db450f9206 0x234c29f886081d3)) (q (w 0xc9e0f4832690db 0x1842439c5e31251 0x23ec573487988b6 0x10c403d487b897a) (w 0x10c631986ba80f7 0x7ae0f581ed04d1 0x243a134c4b909cd 0x179c49644e78bce)))))) (q (q (q (q (q (w 0x21fe4aa8633921e 0x14dc5b4488f90c2 0xa0c0a18804916b 0x60c2fc8097091e) (w 0x165c44b89f50cc2 0x14dc0e887e1005e 0xca4469888f1206 0x22fe54988e48b2f)) (q (w 0x1fc402848f131a 0x1f84120859710fa 0x21f603c888f03a2 0x1324310c6210bf5) (w 0x21f6264860310fa 0x1f840178c051169 0x746447824103a2 0x7441c080950b2d))) (q (q (w 0x240c44788d30482 0x188443e84c90c06 0x2bdc31941d18992 0x2bec1cb41d183a2) (w 0x7442a7837113e6 0x1bda0e8c8bf0c66 0x11fc36d4381891e 0xc7c559454f8872)) (q (w 0x180e4e188968b2f 0x1942310c87f10e5 0x17ec06a86338676 0x17ea328c5e31252) (w 0x18ce2f189290c66 0x1b6e56e85db1089 0x18ce319887381b6 0x9c430284390dbd)))) (q (q (q (w 0x6f42ca81ef076e 0x162e1ab858b09da 0x2184295890f1522 0x146c432850f10da) (w 0x13b42c581b68c0b 0x243c30288e506e2 0x2194287886d0a56 0xe4a0dbc8610a36)) (q (w 0xe4e276841106b6 0x1772287c5e51251 0x23d40e889291416 0x162e0e8850e8a57) (w 0x162c44b8a1d0bb9 0x181604688728b17 0x24a430284dd0b15 0x14ae29588f503a2))) (q (q (w 0x282c21b810513d1 0xc40be85f111ca 0x181429584c90652 0x2c322c5c08d01ae) (w 0x35c32888e50012 0x162c4574651811a 0x1944330458b8ca2 0x162e046858b112e)) (q (w 0x1cc49481b70a19 0xf34035823103d6 0x118c4578b7900be 0x5f4555832705f2) (w 0x17e408285030c66 0x290c00a82b7001a 0x9b414388e515c6 0x23444b86030162))))) (q (q (q (q (w 0x344096852b0992 0x2820dbc6050b16 0x27e4275806b00e6 0xbe402f846103fa) (w 0x5f4193850300a6 0x1b8c145810504de 0xd741e88015001e 0x2345058b0d086e)) (q (w 0x162c068852b0992 0x179449480b90c0a 0x17e0db82910b16 0x240c29b85851251) (w 0xd844698b030bf6 0x2c34238835d0d36 0x5cc31988e51416 0x14ac046886100be))) (q (q (w 0x1a9202fc605025a 0xd7437183610a66 0x4b453d808d161a 0x6c445783050c0a) (w 0x209c29584c900be 0x21fc49440a1836e 0x15a02fc05f0142 0x1cd415d80630cf2)) (q (w 0xda43a286f50cf6 0x10ec11f872709ae 0x12ac4964057805a 0x246c4698b0300ae) (w 0x15e3dd88af100a 0x2b6c281876508c5 0x132402b8b5906ba 0x574089812d0a56)))) (q (q (q (w 0x2b444b80d1012e 0x2bc472862110c2 0x17c0af8155011a 0x2b444b850f0c0a) (w 0x23436d405780be 0x23402b80d700bf 0x18e017865680af 0x8e4165858105e1)) (q (w 0x5ce5aa82848143 0x21d20bec4ef151d 0xd941d141b18146 0x7ae1af8448836f) (w 0x271a0fec005155d 0x1e3a137c5d7000e 0x276a142c14b059a 0xc1c4eb42bb80e6))) (q (q (w 0xbc60238a7c8597 0xbe627f83d513c1 0xe4a1b2c6391741 0xfdc1bb43698a8a) (w 0xe4e16c817c86ef 0x28821d1c2e902f9 0x16841aa43c38786 0x4e425684f086ab)) (q (w 0x12e425f882c87ab 0x23642f489048877 0x12e62438a9e88c7 0x39a275c5e911b1) (w 0x39e568825b0642 0x1060fc80f30081 0xe52035c04300d5 0x7aa079c37106ba))))))) (q (q (q (q (q (q (w 0x34433541f98916 0x96e2f488e081a3 0xcec14480cf1269 0x33e2fd826d066a) (w 0xcd62f38adb1215 0x249a277c5e71215 0xcd449344ff8bce 0x2444a84335919e)) (q (w 0x143e36a860c8a1b 0xe7219ac3df0669 0xe7c133452b8d9e 0x9ea299c4370dee) (w 0x1b8c5574581857e 0x180e41d817c8b17 0x248c302c5df124d 0x2c41e94335866a))) (q (q (w 0x1886058876c87a7 0x2d1c2a58371072d 0x178c07d43978856 0x97612e83b281f7) (w 0x4a21b7c36f1229 0x16d21cbc335072e 0x2e3418e82d70b22 0x22da215c3ab0632)) (q (w 0x70c0be4397872e 0x11b415983e08387 0x2dc5d8410f821e 0xf8602b87e08567) (w 0xb645c68aff168d 0x288a172c2e504da 0x5f42ef82e5014e 0xecc2a5842a85cb)))) (q (q (q (w 0x152c5a343b38842 0x78c50e817a8843 0x173c20a842f098a 0xecc18f864f0842) (w 0x188c300831905ae 0x163c314849b0bc6 0x22dc1cb8639171a 0xe5e18e8a7f066a)) (q (w 0x2d621d9c5e311b5 0xb5c4b980eb08ce 0x25743278169067e 0x1e1407542d78c72) (w 0x186a075c4670936 0x214446c849b10d6 0x18544b985af01d6 0xb5c2a486391316))) (q (q (w 0xc440f740eb84ea 0x1692075c63901d6 0x3ac606825d0bbe 0xe5c1728b470a96) (w 0x3ae19a88b70c72 0xa8c090842f00b9 0x11e42ec822f0b9a 0x152c0de85ad036a)) (q (w 0x9441b28b4700bb 0x18e445b80eb03da 0x193a075c397066a 0x2d1c128863900ba) (w 0x3ac53f8397116e 0x2cc408c405d866a 0x74447a40eb8466 0x48629781228233))))) (q (q (q (q (w 0x1fb20dac2af03bd 0x6f603c807f1326 0xadc1a6825f15d1 0x56c04987470892) (w 0x2ac451587ed101e 0x15ec29886f50d26 0x2124120802f1116 0x2d0405587ec83db)) (q (w 0xd3422480790126 0x14c40f6875109ee 0x904445857b0c12 0x2e0c44341ed9092) (w 0x27343f641ed83da 0x21240f68471091e 0x289a0f6c88b0af6 0x1c1453c86a70042))) (q (q (w 0x62401785310d5a 0x946320872a845f 0x9760b488830c95 0x27a412fc58d02f9) (w 0x225c27986c91102 0x9743f688991546 0x4b426a873b127e 0x22c4a480db08e2)) (q (w 0x222c057880f108a 0x224c444840915ee 0x10dc2fd8adb110a 0xa8e5288a4084bb) (w 0x97440784b31131 0x97644482a3015e 0x1c8c06d815d0f45 0x11141a68845177a)))) (q (q (q (w 0x1cec57942af910a 0x1fb423d875d1132 0x14c44c180870312 0xc43d142d78af6) (w 0xd340b4872301b6 0x11c423d84490fda 0x102444c84ab13da 0x2b7c08285f885cb)) (q (w 0x5f43f68ae30ad6 0xb9444086e1050a 0x15ec16b82af0bb6 0x97444380df112e) (w 0x25544248af71116 0x221444988890812 0x1ed43ac410595b6 0x27b43c384a113a6))) (q (q (w 0x18bc2bd84091546 0x221c44288491116 0x222408287c901c6 0x2bdc4aa889315b6) (w 0x1a3c0de80cc84bb 0x54400084f502fa 0x97444b86351102 0x17ec0718887086e)) (q (w 0xbc4498af71116 0x4143e489551092 0x38e4448adb110a 0x5f456d81ed1109) (w 0x17ec32088810dc2 0x225c4aa88491126 0x2bdc44580e30b52 0x1f244c182d4820b)))))) (q (q (q (q (q (w 0x2204370817d020a 0x16a42fd88970c82 0x222c449884901c6 0xb52071c95515ee) (w 0x7fc5994105811a 0x11c427084e312ae 0x290c56e800d0bf2 0x17ec136857b13ea)) (q (w 0x41428d809501c2 0x1f1412085fb0bfa 0x4143e585fb020a 0x25542fd80e115b6) (w 0x21c27c41bd81c6 0x1f2c3b082d10fde 0x7b62fd86411096 0x1e7c0ba8ad30d05))) (q (q (w 0x1e24332876b0c0e 0x2b6c4278ae90f1a 0x7b437082c70f8a 0x6f64aa81bd02fa) (w 0x13aa0f6c02d1169 0x7fe57b89050546 0x24140ff80b109d5 0x6f43ea8af701c6)) (q (w 0x114c3c641bd95ee 0x2a2a0ffc57b07de 0x123c0ff8079131a 0x123c4a441ff8dc2) (w 0x6c609b81b084bb 0x7e4156843b09c9 0x56e0ad848f0122 0x274c224834d0cfd)))) (q (q (q (w 0x2f3c20686ef00f2 0x56c3d74285848a 0x6c440d82850872 0xbc12e843711b2) (w 0xb1c2478381118e 0x228a0adc1ff10aa 0x1e920d8c15b01c2 0x237435688df06a2)) (q (w 0x14c42bd8761056e 0x56c24781b10312 0x7fe57b8955037a 0x1d2460b8aad0e61) (w 0x5bc3d288df0d5a 0x15ec0ad848f03fe 0x6f40d881890a62 0x5be0708af712aa))) (q (q (w 0x56c0b780e11095 0x56e0de895515ee 0x5f40b7c1cf0f4d 0x72a0adc0e302b6) (w 0x15040d0878d0d6a 0x1ce405b8ae9165e 0xadc1938127062a 0x2b745d88aab001a)) (q (w 0x18244fa8289016a 0x2d6070866704da 0x2bdc07088a3012a 0x56c0de80bb12aa) (w 0x21d20d8c0e315b6 0x15043d78781029a 0xc541598097016a 0x2ec4597800d024e))))) (q (q (q (q (w 0xadc19389f515ba 0x2ec3048ac7012a 0x6c41948adb04da 0x56c0de895515ee) (w 0x1afc55840b581c6 0xc2c15986f50a82 0x340938315064e 0x27d41448add0f1a)) (q (w 0x212c04a82cd0c1e 0x21543f4857b01c2 0x38c57b826d016a 0x6f405d860912aa) (w 0x269457440b582b6 0x6c6168807f10aa 0x72e168807f17e1 0x2ac20d8c1b10fd1))) (q (q (w 0x9444518241136e 0x1fc1688761118e 0x9443f741cf82fa 0x73c3fc87f30dc2) (w 0x1b843f741cf82fa 0x90405541ff8ff2 0x228a055c2d100fe 0x7fc16880ab0ec2)) (q (w 0x2bdc0d881cf01c2 0x5f40ad81bd12aa 0x16a40e840ab816a 0x2002055c0ab016b) (w 0x20f45928b6f0106 0x1d0c376832d13fa 0x249c05882c7061a 0x20c07088aa8107)))) (q (q (q (w 0x20e1d7882310ba 0x20043c686650739 0xb1c238848f0c22 0x10dc50888e082b7) (w 0x249c041825a8363 0x1f740ad89488107 0x22ac42e88ff0312 0x74404181b101c2)) (q (w 0x20e47f817d0b52 0x15040d08b250345 0xc5404b80b70536 0x2aac56e800d024e) (w 0xc9c18589f51762 0x2b1c04a802f0286 0x22ac40081050fba 0x16a4070816f0bf6))) (q (q (w 0x2b6c33388cf04da 0x2bdc055885d0106 0xf82041c0e312aa 0x2ae15b82e9061e) (w 0x37c15d80cf01b5 0x2c44708add15b6 0x1f7413680891762 0x33e18e8afe816f)) (q (w 0x2dc42e800111e1 0x2b6205bc9270bd2 0xb1c308415b8bb6 0x68e05882a282df) (w 0x38a0d8c08313b5 0x1c7440041bd8346 0x6f43ee802f1062 0x6c456d88cf086e)))))))) (q (q (q (q (q (q (q (w 0x5f442e88ff1156 0x25540718083016e 0x6c650888e115ee 0x128449d856f1001) (w 0x73e21b89bb0e3e 0x208c09c84250aed 0x11c40e780970166 0x249c49287dd1292)) (q (w 0x23c421b84f3037a 0x20c05b817d10ba 0x238457b895501c6 0x2de0d883351422) (w 0x1d0426b844d10e9 0x1bcc204802f045a 0xb1c5b088c711b2 0x135a0d8c1510dc2))) (q (q (w 0x13d4141844d0e7e 0x624204802f045a 0x90448188e511a6 0x24ca0d8c1b102a2) (w 0x111c2e082b70ba6 0xd343b7849b16c2 0x185c03c886b0de2 0xbc0fa84f50782)) (q (w 0x230c53488d90812 0x9040a881b10a92 0x237411741b182fa 0x1d842bd82bf039f) (w 0x6de0db82c883eb 0xcc451e801b0399 0x62437686ad16c2 0x234a00dc2410a62)))) (q (q (q (w 0x6320ffc8c70dc2 0xfe44dd418d805e 0x11c44f684a10966 0x213c43184091292) (w 0x21842bd8adb086e 0x1634405422d90aa 0x1c7c51180b302fa 0x49c4a482230c3a)) (q (w 0x17ec42587e910c6 0x8b427984370fd6 0x176c4d98454845b 0x2bdc116422f8542) (w 0x8b605b80e312aa 0x94608980830aa1 0x1efc27e80910f25 0x13543c381330e96))) (q (q (w 0x1cec3f184b31546 0xf940be81890eba 0x25243e784710812 0x15ec56d8437024e) (w 0x1f8a12dc7d50a62 0xf943e587bf04be 0x1f8409384f30fd6 0x2bdc12880b104b6)) (q (w 0x94611680b701c6 0x2cc5ba80950cc1 0x2245d8425b8f82 0x8a2044c25b0162) (w 0x1f8421b89490e3e 0x5f411687cb0dc2 0x2dc57b87d50112 0x1f0407180b30606))))) (q (q (q (q (w 0x8ba044c251037a 0x8a60598b73063e 0x38c12887c10112 0x8a42a84089837a) (w 0x852114c08301c6 0x85621b89490e3e 0x276a117c00102f9 0x20c2a88303042a)) (q (w 0x90414142158452 0x632114c02f02a2 0x96e09c8251886e 0x25c0c482290f86) (w 0x1fca114c4090a62 0x7fc3f588d50b1a 0x9420ffc89d102a 0x102411488a302a2))) (q (q (w 0x2dc1d2817d03fe 0x38c10a80b30112 0x8b457b8adb0cce 0x2b1c06782d883ff) (w 0x12cc278422984da 0x206c48284090272 0x102412d4251918e 0x113a12dc8d3104e)) (q (w 0x47c141820d0042 0x624204802f0ffe 0x1aac1fd87588043 0x99c55783730c4a) (w 0x10dc4a4809102da 0x142401087f30f52 0x279404b844b052e 0xafc16781890af6)))) (q (q (q (w 0x13cc12d876105a2 0x2240598adb0cce 0x5f457b80b7045a 0x38c10a81ff0452) (w 0x4e40e788148043 0x15ec3b082bf0042 0x96c22582970a12 0x7fc114817d09e6)) (q (w 0x8540598adb0cce 0x2bdc116808901c6 0x2cc56d8251016e 0x8b40448215012e) (w 0x8605b80e315ee 0x118a044c0a307a9 0x3d208fcaf70042 0x14240fa88b9126e))) (q (q (w 0x3d605b84090312 0x73e3dd8081069d 0xbc0db84a307d2 0x20140ac807d1236) (w 0x22441388af00fe 0x287c0e741b78812 0x5640db870d0d26 0x209c457807f100a)) (q (w 0x3220dbc4090112 0x1d6c0db81cf94c2 0x62405d82750092 0x73a0dbc02f0812) (w 0x43a0e7c02f0312 0x1c3c08687cd0412 0x21ac086c2ef0936 0x239431a81cf00f2)))))) (q (q (q (q (q (w 0x38c2f981b7113e 0x2ec0d8811f01ea 0x255405b82750042 0x4320dbcaf70cce) (w 0x227c472886b0c6a 0x27ac359410d80f2 0xbac49681c70956 0x209c31b831f02b2)) (q (w 0x12404488af100a 0x9d403f80bd021a 0x25c01780bb0cce 0x1b443588a78817b) (w 0xc7c15087290342 0x12404488af104e 0x25c01780bb04ea 0x8c409689808113))) (q (q (w 0x2dc419f83410baa 0x1dbc4048817063e 0xbb4473819b0e8a 0x227c47286370c6a) (w 0x6dc04b80bd0112 0xbc204818901c6 0x2ec0d8811f01ea 0x255405b82750042)) (q (w 0x230a044caf70cce 0x8404480bd9512 0x6c4dc88b48113 0x1fd200dc2410d5a) (w 0x2744162881702aa 0x3d6096824116c2 0x1bbc3d589e303d9 0x2b436b80f502ba)))) (q (q (q (w 0x9040c4808f102e 0x1d241a68bea81eb 0x174c00d84490e2a 0x1fd43f880870936) (w 0x239c07a82b7058a 0x37c14b87d1113e 0x2f433385090576 0x2bdc4aa80830042)) (q (w 0x6e0718089016e 0x3d604381670d05 0x23642fd80df0c95 0x255404180210036) (w 0x2c6c2e0401b95ee 0x23743fa876701ea 0x23942bd876105a2 0x201a086c7d109e6))) (q (q (w 0x26242d187bd01ea 0x16ec23b8473046a 0x26d426882f50b82 0x102446e873b0ece) (w 0xb4415f82cf0af6 0x12b41a489c90ec2 0x17ea08fc409021a 0x47c2f983290102)) (q (w 0x201a040c409021a 0x17a43f1859702b6 0x1db208fc76105a2 0x1f84056815b82be) (w 0x37c0408a65023e 0x2f42048667021a 0x255407180210112 0x118c00d80b715ee))))) (q (q (q (q (w 0x6e56d802115ee 0x255400d80211515 0x37c11482ba8037 0x226428808195b6) (w 0x17ec15d861d0bf1 0x43e88aa50ad6 0x224040822904da 0x2bdc010801b02fa)) (q (w 0x604180e312aa 0x26b200dc3a51359 0x860008083037a 0x252404880ed020d) (w 0x11c2f488d7086e 0xcf418f8b8d0632 0x237c11887ad02da 0x237447b86ad172e))) (q (q (w 0x2b6c46281890a62 0xadc37088a10af6 0x1f4c3b082d10fee 0x6c0be88530042) (w 0x23a405b895501c6 0x2060418af70002 0x226162807f0b25 0x17ec3f5895b0fee)) (q (w 0x20447a854911ae 0x6c0be80210fa6 0x2bdc47480b701c6 0x2554041800110a6) (w 0x12cc031400180e6 0x8610084808037 0x145a040c2671291 0x1672041c5ab06e6)))) (q (q (q (w 0x263453740b7840e 0xd9a009c0130002 0x2f60dd890501be 0x38e47385f10001) (w 0x20a426a830512e1 0x52c3ac80af0942 0xe9c40383730e3e 0x102432584850936)) (q (w 0x11c456d88d50992 0x4009843f087a 0x3b649388b10482 0x41e23f8273074d) (w 0x3b43f18a4f0319 0x23dc20489050a5e 0x192c24d88d5124e 0x2b6c21e843f020e))) (q (q (w 0x269430940ed8026 0x43634d817c820f 0x1bb44038ab10fc5 0x5f44ac848f020a) (w 0x37c05e892d0c96 0x218c12080ed11ce 0x4c23888b112aa 0x2b6c0398927120a)) (q (w 0x1c40968a06817b 0x2c6410185030866 0x1cec3b385c10462 0x23dc4ac857b0812) (w 0x18d4320896f10c6 0x3c05e832912aa 0x17cc482852f0012 0xf442388adb11aa))))))) (q (q (q (q (w 0x2bdc03989270026 0xb4436640138bf6 0x125c0a2892d09a6 0x118426d899b11ee) (w 0x10dc38f89bb0942 0x1dc4354407388e2 0x25c05383f1120a 0x5f4048880700e6)) (q (w 0x1e404587e3012a 0x17ec00986d9155e 0x11fc245899a80e7 0x1b6403988f704e6) (w 0x4e0718013086e 0x1ce1db826703d5 0x600085eb0025 0x5f2009c58b02f9))) (q (q (w 0x116c23e408d811a 0x90455840bd89ae 0x2542fc8a3e81bf 0x12843ac40e3974e) (w 0x124c24183b681db 0x4240218434820b 0x24c0be40e981d2 0x37606e84d28127)) (q (w 0x426244849d076d 0x1fc16889a50c1d 0x452c88c8823f 0x57e2f3880682bb) (w 0x22920cdc9630fad 0x6de00081b19406 0x11aa0dec51d0ced 0x423241c78002)))) (q (w 0x7ae1838a04839f 0x7b600085eb08c9 0x215a0fac49b0ded 0xb720ffc00113ba) (w 0xeb40374203883a 0x140c23089f880df 0x40f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,936845490254913678),(5,7674566192526900969608),(9,118210117664820),(13,2576106207839370768051042945015828),(16,221519073579203887520513788786456588140811338897309704),(31,1747438439814529037),(32,1207024627612819469),(36,76473081297118850762317849),(38,8707854109071898124445),(39,2271899778577775274351287710793772),(41,9298167939327006572692),(42,99135754568056224505602065),(43,138550613057660),(46,9334921796638550655048),(47,12147957897),(49,240188780772654411993527296020),(53,7674638254518985408648),(54,12986944721041146249247),(55,9445872508401713119451),(57,119860593139860),(58,517282369375186869726752533728843304239136),(61,72846082454832482526281868),(64,14094549149),(65,8892375605649576943782),(66,1787965339640995863),(68,34155880939179279103795225),(70,10268876852),(71,4685909879624235917343),(73,10537312308),(77,12214845561),(78,127558718603484),(80,37782658519626953905217568),(82,1589788262325731336),(83,1351806),(84,869295345074798742),(85,3914973049548201513022167286276120),(90,16711950460),(91,1135037413527748797),(94,479138177808791629217637021399581699866652),(95,14765670469),(96,6653175108598633553757408342515733),(103,1040437629077045423),(104,99516071207049),(105,720660063086346385),(110,38387453493361539474243616),(111,96718677764131256136867865),(112,16711950529),(113,1802421),(114,532374669935774603773609779225),(115,549703714644373313368162967694),(116,39881302521181483182778978484597530772),(117,1000352270494106844472881258528),(118,14430027871),(119,86321931657268),(120,62870636590030026458628232),(121,1044962121573015688),(122,10537345169),(123,1040432130780553366),(125,15436791929),(130,123709890871453),(131,4612172457768705761300),(132,139103053660317),(133,76472675441731484377055377),(134,1157533419082817588),(135,621512397762629680307025117324),(138,8781690634858913194150),(139,62644372528673860516952405679890702344),(140,138555176222816),(141,127008023060630),(142,38387564200849226951163935),(143,563009330606219289),(144,279804977834523933116106801160),(145,279805884528888644087987830792),(147,1761445),(148,1753209),(154,626472620695350128475166220313),(158,4464580457792821952520),(164,4464440851152645595156),(173,106113543643286),(174,16711745608),(175,10469826588),(176,1013410532143866004),(183,1711436584052072501),(185,67797767502730360792979213779187810336),(188,139103321989303),(190,1474612),(191,126457864585415),(192,139103322169492),(195,89464348029149190027550728),(197,1315106069726691365),(198,4361238031037259339522879969820697),(200,14362329209),(204,12148121757),(205,15436283928),(206,127008962437301),(207,7637744768020833730696),(209,14429905049),(210,262474420603587145679918915602),(211,111225787599528250737033264),(213,89464348038143194538647559),(214,8302025738897511932049),(216,15436611648),(218,435582533445409076593525453312685498605600),(219,16711680064),(222,309519165776233375327597371445),(223,126458199531606),(224,2435204420304990543878),(225,106115154288692),(226,16644751542),(227,16711139383),(229,1950127361685168153),(231,16711598134),(232,138555177050236),(239,1000352270494138392211066626080),(240,1711436584655921197),(241,981902380337037398),(242,4464580457792821968916),(243,257520848090887012944982867976),(245,38385793119740276307656724),(246,16711598207),(247,12483674284),(249,96725429056282854917668884),(250,16980189341),(252,15101173908),(253,136897654390848),(254,14430011529),(255,16711483432),(256,10330505465492771381255),(257,76473450484232147770515601),(258,8523364151435908800665),(259,623991301299596260677185503388),(264,3088713),(268,1085497268072390852),(269,13614134027244725207072),(271,29319919473846178935914504),(272,76473450412166856949629085),(273,16980353230),(274,139103322169365),(277,131957436178623),(279,8412152194057900466201),(281,11806488200064071442464),(283,633901773564576422044139577501),(285,14610330271413866733609),(286,36573843402994766265679897),(290,11806425149670160539665),(292,120960708026389),(295,66498041319241612252029068),(297,36574175444402937182822425),(302,15101214877),(307,14832746653),(308,1153045214363123871),(309,8855301951524279926928),(311,1044961021792952457),(321,257506036793989633953746829320),(323,12617949362),(329,1139547059999326328),(330,4612172442925433061408),(331,7181353014),(338,127008492937417),(339,8302016736099659514057),(340,8892371093253386739848),(344,8855482117502895767718),(346,279807093676109723846278717476),(350,7674750854955969781905),(352,9150670547930928717944),(357,96718751479049958212427805),(361,38388006873149807557795872),(365,1153027618150523025),(367,103915996954781),(368,139100905971886),(369,139100905914525),(371,12987070831176427577376),(376,72845455256526777952116878),(377,125356540420196),(378,13577884560991651110985),(380,76171182117838041391014084),(382,12986944719391476154397),(383,14352044306644888551455),(385,120410952949910),(391,38388006895682649101434911),(393,38388006945207401125765145),(395,1878058225996693540),(397,58337201659966613343051918),(400,106115691282591),(401,105015642783903),(403,1135012671898640540),(405,123709756727446),(410,131954348261448),(412,1040453574143320214),(419,1153054010859167904),(421,37783101264017566357487648),(424,990895282853224593),(425,178127595208773),(426,2576145825548512415943817095938080),(427,1085494519158907081),(428,1085494519158989007),(436,9298240004069145518278),(437,12027736550504854511622),(439,8892371098750877769924),(443,126457260597391),(446,15369412786),(448,15101141149),(449,262470492037476332791379730455),(457,106115557081140),(462,11363757328497979400217),(463,968389382498754719),(464,65803925514002631188444720421774032925),(465,139101174472756),(467,119860861976724),(468,15053020595190753755202),(471,123709487833241),(473,126458199482470),(474,10201538584),(475,14631420108),(476,126456052047926),(477,16980582641),(478,479138343962291102634094280808997119688736),(479,1117016417478754424),(481,208915598516293),(482,13429734148748914237484),(483,881519697280694527320983674912),(484,96718677764131257546350633),(485,1139534415212847257),(489,118210990366873),(491,138554573168781),(492,67103315912816914783772817),(495,16712081601),(496,138550612819992),(499,11806479192864413949969),(503,1711436585125814325),(520,127008962584740),(521,4612100378732580282393),(524,9445818456958974943392),(527,29319845686869884097708052),(529,9335083938325132976273),(532,72845344585069535083765900),(536,2150116177182228783602249391816713),(558,13023869716791220813832),(559,12214657078),(562,15436529718),(564,8265109732204750291094),(567,1139531116677685405),(570,14094508185),(574,307041169708493860410606764060),(584,1139543210634780829),(586,13134644792563942072388),(596,120960373203097),(602,1884215),(604,8080520668986331078804),(611,1387177408263856153),(613,15436333086),(614,14429167637),(627,138553901179004),(628,1139516821416157343),(631,131956831412336),(633,16980582593),(637,1013431975908999325),(638,107599010140684363212816420),(639,16107044967),(640,4464621025928227135520),(641,1135030266232430748),(642,114856402490096809503858748),(645,1040432131183337631),(646,14094508189),(647,4612172457768235859988),(648,5030631864864080937448332884230327),(655,1035953269896061033),(657,1080990365681393769),(660,1035937876733272169),(661,4612122896730717134873),(665,118210990170269),(673,8264852992934283845665),(676,1139537711398584407),(679,125909182669001),(691,99517749117085),(696,126035128889807458126962729),(697,136905372737737),(698,12987079838376689000521),(699,12987079838376688607257),(702,1711436585461260333),(704,1387177408666705940),(705,13429734148748914294828),(706,4464580493531446640672),(708,36573585040478146920652820),(710,4685909879623765975069),(714,1085494518957596873),(716,107599010140683813456879657),(717,1135039063399170237),(723,12986944728737324933137),(724,16980582625),(727,1139543211641413806),(729,968380033428299912),(732,139102651039894),(734,111225787599531549271654441),(741,77380144848943670346965168),(744,3579060207449779937300),(750,138552827412601),(767,1153027620096696465),(769,12282306612),(770,16107118704),(779,8782540869556344792471200375939080),(780,1139543209829195933),(784,118209782218905),(786,14430118095),(789,9150580475938179620984),(790,279803768724151286813908172808),(791,1761373),(795,1040437629076996246),(797,4686035998006323879967),(804,110513066606745),(807,1139543209829392544),(809,1884247),(810,218257487446022),(812,1153045213155139729),(813,120960709066900),(814,222655533957126),(815,224854557212678),(817,229252201357332),(818,3547445),(820,309519165702428384634584989728),(823,10330505479785952755729),(824,1013428127752511641),(825,14056855885013754445856),(826,100617462005910),(829,3547409),(830,4612122919271846379549),(832,4686035998005518393373),(834,1035946125218472089),(835,25994340335143131013070854),(836,1035946125889699990),(838,3449113),(840,3514649),(841,3547417),(842,115457101755155197461012511),(843,27807507699133690547486740),(844,3547421),(846,37782916796576829731733536),(847,1139543212379906212),(848,3252517),(849,120960708673605),(855,981902929958609095),(856,3481897),(858,3547433),(859,125908847091860),(860,14352044320389790793794),(861,1783483730447679532),(862,124807321936022),(864,1842030525603495980),(865,1062975420302393508),(867,152458630924802334858062705820768063848457),(869,14765596820),(874,209460522156052),(876,14765711556),(878,7748321630426986422324),(880,4612194980714980483113),(882,10330415389101976133654),(883,10330613559580208341014),(884,1711473423597674603),(885,66525352976425),(890,3547457),(891,14765596829),(892,4464440867097980248089),(893,114362699792529),(894,3252549),(895,30527775301255134706008105),(896,869282149525799060),(899,1080990367828746281),(900,3481929),(901,3514697),(903,1153060609606557853),(904,125908175888532),(905,14610298737421724516418),(907,1387212595857367081),(908,16980336836),(909,13134550210372281212969),(911,118211594543254),(912,131957436039345),(914,139102650605716),(918,14094540948),(919,38388006873149807557607455),(921,1387164214594281513),(923,16712081633),(928,3514721),(929,1878056573977665577),(932,3416421),(933,3449189),(934,8080394567646874599564),(935,38388006873149805678551069),(937,123709487816852),(938,1117012568181407864),(940,14899929286),(943,10330613570575056158737),(944,4612194980714644938793),(945,2454434027395512092867571998777369),(948,9150485859658302169097),(949,3481969),(954,1387144422915022873),(955,9445818439364976574623),(959,4464580475937247166496),(961,229256563753020),(962,1139528916715102367),(968,139102650998985),(969,14429618245),(970,14130642861308592652320),(971,1261090910469521416),(976,277330607695589446404731625488),(979,100617461989533),(985,9445872508950931841197),(993,7932964725840985636894),(995,76473118411319672397496521),(1004,16644882552),(1005,871608923411475771952847912968),(1011,127558718603445),(1013,16980304029),(1022,12986944720490987782175),(1030,206716306792489),(1033,711647912471830561),(1039,16644751446),(1040,1711436585125765173),(1045,16644882519),(1047,125908511432852),(1048,30527775260712291088408584),(1049,732891939054826197901163962393),(1050,99516540985489),(1051,123709488029855),(1052,1013416029299310728),(1055,15436529790),(1056,8560329707621518287023),(1057,14905541226988472623148),(1058,14094114953),(1059,14765203593),(1062,711652310518341665),(1068,17614238573113873849913672600012554271),(1069,15369732253),(1075,77380144848951916751347888),(1076,206716307120201),(1079,1787965338030383127),(1080,1139533865858891804),(1083,12987016787982040137801),(1084,1711436584253612092),(1085,9445746393866707402911),(1089,139102650605721),(1096,106113409425558),(1101,2576128492272046993798201755557932),(1107,4612194980714175078429),(1108,1139543209829441713),(1115,13422764104),(1126,15089733919008555704326),(1134,15385071003414905135145),(1150,126454038781976),(1161,1153045214363574432),(1164,16644751480),(1166,8892371089404626256068),(1175,1080973870188404841),(1176,15033229408),(1180,10604191774),(1182,11806488200064943775769),(1183,3416445),(1184,125908846977172),(1185,16644489336),(1186,4612172460519766851616),(1187,8781695141205171814550),(1188,1802450),(1189,15033376864),(1190,81922072412184),(1193,123159664599136),(1195,37783101313563760603562032),(1202,3121473),(1204,11806353092076122742801),(1205,132505782591689),(1206,38387453493361538668937248),(1213,139102315454665),(1215,112713432014996),(1220,262470492037476332793191841836),(1222,14765711508),(1224,1157564208629350464),(1225,139102315061396),(1226,1711436584387518493),(1227,1387177408666705956),(1228,3416373),(1230,120960708747417),(1232,869294244422164616),(1233,1085493418707771593),(1235,563000534983155732),(1236,563003283292266521),(1237,1139534415212748953),(1239,4612100382582011887636),(1245,14899929238),(1247,4612100385331395133472),(1248,3578961118363849621533),(1250,14610298723676822274079),(1253,671105070129446965),(1256,11806488217657465503775),(1257,3449161),(1258,2892105),(1259,11806353092076257116189),(1261,1135044011402985664),(1263,1153027619291390109),(1264,76171182117838041390874820),(1265,3449129),(1267,115461875015701),(1270,4612172460519766851664),(1272,4612122918174146920480),(1274,100617461989524),(1275,9335097462319832735945),(1276,1035949974515990728),(1277,89464348029142593159110694),(1279,1026930674659958889),(1280,8892344059559316725920),(1281,12885745728),(1283,12987016787981905764384),(1284,4612122919274463854624),(1285,120960708944025),(1286,125908847091913),(1289,15436873824),(1290,106115557081245),(1291,9445602261084499345565),(1292,10268885128),(1293,15436070999),(1294,122060220588185),(1295,10330613552982870114321),(1297,103366375415972),(1299,99136086609449551411879961),(1302,257520848017045989605989679112),(1303,99136086640987943144570948),(1305,1008928926910234782),(1309,14094467225),(1311,116010624778388),(1312,14430011545),(1315,139103322169540),(1318,29319845686869884097691656),(1319,864776896871931929),(1320,13221699734),(1321,176480005619772),(1322,37783101241484723941089312),(1325,123708011389078),(1326,19647258394216945212899348),(1327,16644489303),(1334,30528955906382802373124125),(1337,127558718603428),(1339,10330505466592283009046),(1343,139101174472878),(1346,89464237222577360865640473),(1354,16712081637),(1360,16912449657),(1361,1711436585461653596),(1362,100617461989529),(1364,7084252354570109820981),(1365,76169411045732989051043988),(1367,14430011540),(1372,89464679944432381115809817),(1373,99136086640974748803276808),(1381,14430027926),(1382,10330856742414945779720),(1383,900799093062967305),(1386,16711983305),(1390,99517748904073),(1396,1711436585461653564),(1399,1387190607235522613),(1404,12986944727637813633041),(1405,123709689569481),(1406,16711983273),(1408,9335088447419096809500),(1412,1044961022799282313),(1414,118210654806169),(1415,12986944727638752878617),(1416,1085494519158849702),(1417,14020088505352482988085),(1418,1080989263015518249),(1419,1008926177124515936),(1422,10330469431197724491796),(1425,100617462079638),(1427,37783101282017120587423776),(1430,106389641527147772022104089),(1439,2031703),(1442,136354877923448),(1443,1884281),(1445,16643981367),(1449,14765555865),(1451,1139540462862303411),(1453,138003139313814),(1454,12986944727639021322271),(1455,120960239345862),(1456,11806425149670160670752),(1459,3023129),(1462,968374537145335961),(1465,968380035039117471),(1467,10738671752),(1468,8486358058452854882472),(1469,123708011389064),(1470,1117018059497611305),(1473,1802455),(1474,16980386007),(1475,11806488200064138469401),(1477,15089914069593136472110),(1478,106115691372716),(1480,12214804534),(1481,1491065),(1482,178126320107589),(1483,89464347903039054343864345),(1486,10469974044),(1490,12885893184),(1492,37783101282034715055587360),(1493,9150589481488032718968),(1494,76473708644070288323240056),(1496,100617461874836),(1497,596757225156310956348273844374),(1499,7121298999746992775313),(1500,12987016787981905797152),(1503,8560325195776761823368),(1504,76171182117838040384241860),(1506,12987016787981905371153),(1510,2271892346101135253292025345753104),(1512,136351656697976),(1516,138553901154425),(1517,15436529751),(1519,999917328065290399),(1522,1139547610358268000),(1529,140754200338633),(1531,1076487318427615404),(1533,9150666049822886010953),(1537,9445872513898667016349),(1540,8264843959344669401113),(1541,1139540462795194525),(1543,67102135271650004401569934),(1544,702645111263600673),(1545,1153060608063275196),(1548,1265567024185417748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b62037c48500dd 0x2bc380420986c2 0x2441af865a841b 0x8a6143817c842b) (w 0x7fc42f85df10c5 0xd14454834083ff 0xd7c3a683b6845b 0x55c13380430cb6)) (q (w 0x1d643c807484a3 0x7e212dc35b16a5 0x18e43d9425f8116 0x50c03f81f284e7) (w 0xf0c202838483e7 0xa1e145817c850b 0x5f20ccc19902f9 0xa340be42898512))) (q (q (w 0xa36147817c8517 0x5f204ac09502f9 0x9b40be41938326 0x6560ca817c84db) (w 0x5f2147c9a102f9 0xb7c0be42a39446 0xabe4fa817c855b 0x5f2159cb0d02f9)) (q (w 0xb840be42bb9556 0xb56591817c8593 0x5f216bcadd02f9 0x19240be42d98ace) (w 0xb7e4d5817c85bb 0x5f2170ca0b02f9 0x20d40be42e58f4e 0xbae5d8817c85d3)))) (q (q (q (w 0x122176ca0102f9 0x9d42a4404984ea 0x6760ce817c8617 0x5f213ac2750dd1) (w 0xdf40be43118fce 0xc6633a817c862b 0x5f202bc05702f9 0x17c0be431d947e)) (q (w 0xcb6552817c80bf 0x5f21a2c3e102f9 0x2ac0be40d181a2 0x38e071817c8157) (w 0x5220bec1850501 0x40df4185825e 0xd26017862c837f 0x1c420dfc1bf11cd))) (q (q (w 0xc4604a83110bae 0x26521a7c3d70d85 0x22aa1b2c47b0ce6 0x10dc1534335866a) (w 0xa9e5c1848b08fe 0x179c46d8001103d 0x15740ca850686cf 0x155c4b58398832b)) (q (w 0x8b4274877686fb 0x6fc471422d8c72 0xe5e1b388e6870b 0x1f621d2c0ef01b5) (w 0xeb62ac854501f6 0x10dc01c835b0732 0x41e23d81068783 0x2bec12d83cd093d))))) (q (q (q (q (w 0x25a21e1c4390782 0xda441543d194a6 0x2b541db82c107d6 0xf041e1808712fe) (w 0xf0e21b83850872 0x3ea1eac3eb076d 0xedc20a83eb06d2 0x10e41e08437079a)) (q (w 0xb4433143698786 0x96e1b4825a8787 0x175c1ca89f707a9 0x12ac10d85be86d3) (w 0xda210dc92b0b42 0x10dc1ad825b075a 0x11d421c83c10072 0x23944d487d084b7))) (q (q (w 0x1438843698fea 0xf3420a83b70872 0x155c1ad8395071e 0x10e40088710871f) (w 0xde42088357093e 0x17843fd43578a06 0x26a42f087d6875b 0x1c641db43c184b6)) (q (w 0xf364d1835b0f22 0xdc41d683c117b2 0x161c10c80fa875b 0xd6c2f183ad06d2) (w 0x254a1b4c38f04b6 0xd5c1c743ad891a 0x3ea1abc369075a 0x153c1ad81e306de)))) (q (q (q (w 0x3ee1ab848b0bc6 0x78e002826f0e21 0xa9c1b885e111d5 0x3ee1c7836901f6) (w 0x1f7c494811f1005 0x141c2bc85c30bee 0xd6c00280110732 0xf34417855704b6)) (q (w 0x3ec48c411f81f6 0x18c42e440fb823e 0xfd42b985030b0e 0x45df83790712) (w 0xd6c1c7811f01f6 0x175c04e40fb8aae 0x155c1ad80fb0882 0xdf208fc85b01f7))) (q (q (w 0x3ec08f848703c6 0x155c188855706b6 0x47e03c813c81f7 0x6b41db84230c8d) (w 0x20942a7848f0cb2 0x4dc47988030f72 0x22b40a88143029a 0x4b412d87df01f6)) (q (w 0x9be1c088f283c7 0x2745af854506f1 0xd6c22081ad0bae 0x153c57d82a7025a) (w 0x1ee4097882511e6 0x1f7c13788030282 0x341a7409d84b6 0xd400580690e22)))))) (q (q (q (q (q (w 0xca409a812d06b6 0x3ec2a78afb03c6 0x23cc04e83bf00b6 0x4bc41281410f72) (w 0x96c3ef826f1006 0x39c1f986fa8017 0x27620b805b057a 0x274073c2670ded)) (q (w 0x53c3dc81e3025a 0x5144018139104a 0x2e12d87df0016 0x238c05180a5161d) (w 0x2c12d87df105e 0x24424788f308e2 0x103c2e8409d8046 0x2740488448826b))) (q (q (w 0x238a04ec82506b6 0x149c1aa4135826a 0x217c2088243121a 0x103c005803b000e) (w 0x24ac0a0c0fb1246 0x1ee425084bf11e6 0x24ac2558140835b 0x23cc41788e30f72)) (q (w 0x27401a81ad09f6 0x126c5e040358122 0xd41c684490e22 0x3ec1ad83ab0122) (w 0xd41338940806b 0x175c28640358122 0x1bec1e887b8813b 0xe342ae838b10be)))) (q (q (q (w 0x23cc49489e1058e 0x11c424784990936 0x27445680fb06b6 0x166c144409d8dee) (w 0x50607d835b032a 0x9043dc840f0435 0xe2c42f890d0df6 0x50428d8545071a)) (q (w 0x176c2eb88f313c2 0x25fc238848f0936 0x20bc47184490e22 0xd6c456809d0126) (w 0x27600580fb1246 0x238c05184ad043d 0x2c12d87df105e 0x248c20788250046))) (q (q (w 0x23cc0b687b901f6 0x27401a815902e2 0x40450681348147 0x20943dc80a300f2) (w 0x5c40ac816d11e6 0x3ec491809d006a 0x20aa01ac25b0fbe 0xf0c49480498092)) (q (w 0x8c00580cd0d16 0x1f7c01a880300fe 0x9b418a403584b6 0xd601a8a5f013b) (w 0x20ba01dc03b03fd 0x1601a88e3000a 0xbe201ac09d1285 0x28e48684ed0a8a))))) (q (q (q (q (w 0x2d8209ac2a70389 0x179c0514141856e 0x28e07d835b1256 0x28e0518a0d1231) (w 0x25c2df8b670185 0x115c2d080290486 0xfb4486885f0f72 0x15142ae83fd082e)) (q (w 0x24ac1ca83910a36 0x283403c829306da 0x3ec491835b105e 0x14005825b0fbe) (w 0x12447140058146 0x1f7c01a80a3000a 0x3ec294400584b6 0x7dc1f7400b8a3e))) (q (q (w 0x152024c2c70666 0xd4202ac5f50422 0x28e24d82ef02da 0x1d20b6c7950d29) (w 0x24aa03ac3dd058e 0x12dc3aa4195838e 0x17942d48b4a835b 0x3ae32e80ea83c7)) (q (w 0x1f7a0fbc09104a1 0x447e42118bbe 0xd740fe83908437 0x1ff442c421f87da) (w 0x7c3434243877a 0xbf404283a084a3 0x2163488741018e 0x17ec44485e511e5)))) (q (q (q (w 0x294408688390162 0xacc21b808d108a 0x25ac1c8426f872e 0x7760ee81fe857b) (w 0x287440780ab1131 0x118409680bb0026 0x16cc06d80530dba 0x13241708437051e)) (q (w 0x17c04685e50c12 0x4a055c26f072e 0x15c1d18013811a 0xb5202bc3970156) (w 0x17ac44a80ab8162 0x15c1cb80130726 0xaca009c0571256 0xe5c00985fb021a))) (q (q (w 0x7fa02bcb3f0027 0x17a4009410d95fa 0x36a137c28d014e 0x17ec0e2428d800e) (w 0x2f42009c0130896 0x1448041c58bbe 0xcec02f80da851f 0x148a009c01304de)) (q (w 0xcec146400b8016 0x4c137832d0bf6 0xd92009c08d00ae 0x427340578966) (w 0x1a1202fc4f3125a 0xe12137c00107a6 0x9be2f9826f0bd2 0x9bc146c5eb1119))))))) (q (q (q (q (q (q (w 0x1fb2137c0010bce 0x17bc44442b38bde 0x41378a1a85f3 0xc4621b884484df) (w 0x1cb40b48207093d 0x22c23a894901b6 0x10dc070805f0c12 0x17cc13783850622)) (q (w 0x7640ff405f8002 0x130c2608b1682d3 0xc0411c86c083b3 0x8cc5c5832f0666) (w 0x149429c890c840f 0xa6c0d782ac8467 0xb5c033423984da 0xc9c5bc426f843a))) (q (q (w 0x1f42156c26d0452 0x1f4a16bc0b30bda 0xc064268819026e 0x1f4a188c0b10166) (w 0x1e7218acc111812 0x51e3f281470062 0x4c409d80310f35 0x23409680db028e)) (q (w 0xc404681608063 0x3bc09680d48063 0x4b406d80d10062 0x150a018c03101de) (w 0x4b405682e91026 0xc604682eb0062 0x24e401881370769 0x19c56781c8811b)))) (q (q (q (w 0x17d43be800d0d6a 0x1c0d08227043a 0xa6c0ff86cb0016 0x142c19281830472) (w 0x24c16c82870512 0x4b413683b5091e 0x1eb2005c08d0062 0x1f4a006c79902a2)) (q (w 0xb62033c14d02a6 0x9ba046c26d05aa 0xc8c14d82d900b2 0x9b404981990086) (w 0x361808067001a 0x2e018812d0016 0x36018812d0019 0x109c216810501d1))) (q (q (w 0x10c001807b0836 0xa6c10e80590126 0xb62021c26d064a 0x1f7a021c04304da) (w 0x20a2033c825026e 0x4265407b8bce 0x340218067026e 0x24e018800b025a)) (q (w 0x24c3f1821b00cd 0xc4005800d0086 0xb5c3e0400d825a 0x1e64000813b0fae) (w 0x3400580310fbe 0x42f387b08087 0x10c0a687b90f7a 0x2e046800b001a))))) (q (q (q (q (w 0x1f7a006c21b0fc5 0x1fea021c8030286 0x50c5ce40678bce 0x23601883b50016) (w 0x2542d482bb0559 0xca4301800104da 0x2c0468043062a 0x4033400b8062)) (q (w 0x241424a89108063 0x2352021c92d124e 0x22ca033c8f7054e 0x88c223408d8dd6) (w 0x158c0ff409380f2 0x34625e81d8815b 0x2f9206ac00113f1 0x24403940db8002))) (q (q (w 0x3a629b883280e7 0x13a077c0010a21 0x55c1a8404f8ada 0x43e0878110820b) (w 0x7fa088c56103fd 0x95c0ff413b84aa 0x53612c81fe828f 0x7fa0a9c18f03fd)) (q (w 0x9840ff41618496 0x66613181fe831f 0x7fa0ecc55b03fd 0x151c0ff421d8aca) (w 0x8e62a681fe844f 0x7fa125c55303fd 0x9340ff425584ca 0xf601e81fe849b)))) (q (q (q (w 0x7fa01bc03703fd 0x64c0ff40338066 0x6be0d781fe8327 0x7fa0d9c1b303fd) (w 0x7540ff4197832e 0x74e0e981fe83ab 0x7fa0edc1db03fd 0x6ec0dc41d783ae)) (q (w 0x6ee0dd85688373 0x14520ffc47316b9 0x279c14042578366 0x60c28242598f06) (w 0xb4a12cc93f04b2 0x4442fe4261858e 0xc7c0d982a08223 0x7240f087a084c7))) (q (q (w 0x6bc50a41cd839a 0x2cc18f82a1067a 0x72e0e5877c83c3 0x9960d9823903ad) (w 0x54c5c6425584aa 0x1c20b4c1690536 0x9be02281470066 0xa0630082ef1805)) (q (w 0x9360a6824d03dd 0x24a20d6c4bb0359 0x95a144c63b03ea 0x1da455d42ad86ea) (w 0x2dea15dc8d10f72 0x65c0ea42d7806e 0xba6058889085b3 0x2862175c15303a5)))))) (q (q (q (q (q (w 0x10dc3444301806e 0xf601e80d8862b 0x29ca06cc07d04f9 0x9f611384ed032e) (w 0x2c9a079c24b01e5 0x17f2193c2cd0286 0xd84557421d843a 0xcee0dd85fc865f)) (q (w 0x3b219ec00107be 0x9c40b440ed86c6 0x76c09d816103de 0x9320b4c24b0366) (w 0x92e5b681db04e2 0x49e04a8127055d 0x284a0fec00903f9 0x8e40ed424d8002))) (q (q (w 0x85c4fd41db8366 0xd4a10bc2350b7a 0x6cc4a342358dfa 0xd461f585ca869f) (w 0xd4420e886708b1 0x43e007810e86a7 0xeda1a8c35108a1 0x10641db4347868e)) (q (w 0x5960b2887b04d2 0x9a620c8913068d 0x1b217ac2f51195 0x5ac1d2406d8802) (w 0xd1e0c78bb682d7 0x67c10583cf0865 0x62a038c04700e2 0x2714350827915d2)))) (q (q (q (w 0xb1c09b80490efe 0x1df433286f50a72 0x62e4348773127e 0x1c4a121c2e70485) (w 0x1f432a865f02e6 0x1a4c06581e5004a 0x1d040ff806d0efa 0x9629d85f50ef6)) (q (w 0x920b9c4771771 0x5cc03681ff0706 0x14ec2fa877b0e82 0xb9c1c140258272) (w 0x1df43498a770ffa 0x1dec3a0813903fe 0x5ce01586c680db 0x1dec3a080bd0b09))) (q (q (w 0x24435b40bd8bea 0xbc30b814884f3 0x91c437866e86ab 0x1244e282ff0d8a) (w 0x1bd4349893f0666 0x1dfc3be87730612 0x12609b82c70bea 0x2aa209bc4a10cf9)) (q (w 0xdc448e4247858e 0x6cc01b824a85ff 0x2cc3e0424b8472 0xd5e0d78a7e8613) (w 0x130c07f8429076d 0xc9402c83d9024a 0x55c05982e305ee 0x130c607405988de))))) (q (q (q (q (w 0x2cc20e805b05e2 0x81c1d440ff82ae 0x4962528403099e 0x7da103c0b10611) (w 0x427740ff81fe 0x1bca178c92705c7 0x2160a582cb010a 0x8cc28e828f11a1)) (q (w 0x12a43ef4233921a 0x23c495428f886e 0x9c414e42cb858e 0x240214ec32303de) (w 0x1a1c1008a850d6e 0x29dc066807900fa 0x22f422589e30d1a 0x185c3a24309805e))) (q (q (w 0x3ae37a80ea8647 0x23e43f58a6d0ff5 0x44858241141a 0xd96000833a864b) (w 0x1c21b4c5a91261 0x55c08580330022 0x1c60a382f703d2 0x21040cb8b0903ad)) (q (w 0x6cc11384ed0562 0x65e41b88948217 0x5d401e41d78bd6 0x6b612f81ac807b) (w 0x1a61bb817f00d1 0x5a20bec2cf02f9 0x5640f041698076 0x76c00381d482ff)))) (q (q (q (w 0x130c03940078366 0x265c0e640738982 0x78c0bc8894839b 0xdcc39082d882f3) (w 0x13b40d982570a26 0x5c413441d5844e 0x76e321826882e3 0x3ba0f0c05f036d)) (q (w 0xa7c15085d90456 0x3141b1809708b2 0x2fec49187690576 0xec0ee40ef91a2) (w 0x78e1a588d083bb 0x17641388bf70a31 0x74c0a98b8d0536 0x274c077818f0066))) (q (q (w 0x281c3a2873d0d26 0x6cc085816911a2 0x24ac1b985eb112a 0x248c31784370446) (w 0x23cc3ec807f028a 0x3be5c187df1006 0x14480857b020d 0x1fc0a2862f03c6)) (q (w 0x3bc083c92905a2 0x248c47987df1006 0x4ec0b0829c81df 0x3ba085c17f0166) (w 0x2ea4480417f8fd6 0x248c49581d50966 0x20943ec81390c5e 0x24a45a588950216)))))))) (q (q (q (q (q (q (q (w 0x23cc3ef80ef02fe 0xa841ab833e81df 0x78e059831f02ff 0x9cc2c783530525) (w 0x26440cc817f171a 0x80a0bfc4370652 0x5432d82930c3e 0x29fc0d781d30022)) (q (w 0xbaa00ac0330332 0x5419f8b8d0532 0x26440cc817f0066 0x26440f1817b0652) (w 0x5632781990652 0x102c35c803f01f9 0x129425786990806 0x265433e878d13e2))) (q (q (w 0x18bc468892b05a2 0x77201fc8bd122e 0x54c0f8803f015a 0xa8413881af03de) (w 0x664059831f16e6 0x2094340892a807f 0x544948145007e 0x23cc48685ef112a)) (q (w 0x3bc3ef880300fe 0x8e40cc8006802b 0x544958bd1000f 0x54c105401581de) (w 0x9cc2c78103007f 0x2254327833f171a 0xca417789911696 0x2b600a80ef0332)))) (q (q (q (w 0x1ee43b4840b1499 0xb3c35d40fd91a2 0x12c01f4103857e 0x12e15081af0152) (w 0x167c4868239069d 0x12c17d896d0bce 0x1d1434980c5012e 0x27b426b82b70af2)) (q (w 0x4e40cc84b3061e 0x1da4205810b104a 0x12e468892b0f72 0xd1c5c68047007d) (w 0x5a45a2403f8332 0x15e401f804b008f 0xc3c15b84b3128a 0x42c41281391256))) (q (q (w 0x144030404b8c5e 0x21bc33681030082 0x23443b4840b0ebe 0x1ee409c88bd122e) (w 0x19ec01f804b008e 0xadc3a285790d26 0x18bc1878577128a 0x42c41284b30272)) (q (w 0xdb415e403f9256 0x39c01d835d0762 0x2d2c01f88948083 0x3bc00a80ad1252) (w 0x10c200ac8f30fbe 0x33410782ab00ee 0x7cc07c8333083e 0x544162807f13ae))))) (q (q (q (q (w 0xf6426181f6807f 0x24a2023c49b00e2 0x264412804702de 0x22f448b81df0cba) (w 0x24fc3a286f502a2 0x248c4688b2d0e76 0x24ac31788ad11e6 0x3f420f80cd0032)) (q (w 0x1a6401f880302a2 0x1d1437a86930cca 0x23444918409165a 0x245c45e88f3115a) (w 0x9f411940478c5e 0x7c09081231202 0x24aa00fc0270196 0x1f400f865d03be))) (q (q (w 0x1a4c44a8151008e 0x248c59687450dea 0x22f447988ad11a2 0x41a00fc62f122e) (w 0x24aa013c7df175a 0x248c01388250b1a 0x134c0da892a804f 0x1e2c20386f50e82)) (q (w 0x15ec589869d0f1a 0x144948901058e 0x22f448b862f03ea 0x23cc456892302a2) (w 0x225400f80271006 0x1f7c00a88ad1696 0x214495401f91e6 0x22b416288bd122e)))) (q (q (q (w 0x9e3ef880300fe 0x275c26982fd1135 0x2664379874503e6 0x54434586910d26) (w 0x1dc34b4047858a 0x2c7406680190d0e 0xb140a8858d008e 0x18bc225892b00fe)) (q (w 0x9c45688bd122e 0x23cc3ef80151006 0x1d426c401991a2 0x24fc379874509a6) (w 0x9e34586910d26 0x334109809902e5 0x1bd43498331018e 0x15dc16180dd0e8a))) (q (q (w 0x544047830d0966 0x12c07f88248097 0x54445e862f01fa 0xdfa025c8d10b6e) (w 0x1a4c4e9875f04a2 0x2be420587450e7a 0x44c07f87b90ed2 0x225446888bd0896)) (q (w 0x1aec43780ca80a3 0x1a4c5c3821302e6 0xae406e87450dea 0xc3425985770586) (w 0x142030c151011e 0x1ee2028c49b0d46 0x27c4038c40b01fe 0x20940288929058e)))))) (q (q (q (q (q (w 0x12c03c807d00c2 0x54445e89170c5e 0x23442db88f3115a 0x644958b4b112a) (w 0x663ef8015003e 0x1fc16281eb1255 0x24a2025c8ad02a2 0x2cc5d689bb026e)) (q (w 0x544495858d104a 0x12e0258895115a 0x6402580411005 0x5447987df003e) (w 0x661a488d0802b 0x88c357821f08a1 0x24a43c88b83090a 0x640028901114e))) (q (q (w 0x18bc401814500fe 0x248c00a88f30fbe 0x924516401f886e 0x14f4204802f0032) (w 0x28c3dc404191a2 0x18bc24d8041029e 0x10600a88f30fbe 0x2e5c14282350475)) (q (w 0x1ad449f89d30cd2 0x1cec39e82bf04ee 0x281c51689f10e8a 0x102401789170032) (w 0x93a025c8d10a7a 0xc6c032805b04ce 0x209416d87b880a3 0x19140258139029e)))) (q (q (q (w 0x5431780411252 0x1f7c479801f1246 0x209409c84d48083 0x25fc2508bab172a) (w 0x1d2c03c82a509fa 0x179c3c386d5121a 0x24041bd862f1546 0x40c37e892b000a)) (q (w 0x1ab439d8767042e 0x7d449485710ec2 0x144808b7d0312 0x1f7c48b801f0082) (w 0x22b4491801511e6 0x240437089288083 0x12e491800503ea 0xbc596853d0645))) (q (q (w 0x9040a888d10032 0x64025801e8033 0x23cc00a89230082 0x8b200cc62f0fbe) (w 0x11c41288ad02c6 0x1d1449589290aee 0x33434586930786 0x18bc46880fd005e)) (q (w 0x6400a88bd122e 0x1f7c03f88f3028a 0x1460c8900803f 0x2e0c38f82928083) (w 0x1bea023c437012e 0x10bc5c184850d5e 0x10406180290f72 0x23cc0a28015008e))))) (q (q (q (q (w 0x7c3c887df00fe 0x24a2014c0191006 0x24040c480290826 0x18bc401801f000a) (w 0x6a00fc0150fbe 0x1864412892b0272 0x2624074804e8037 0x5f42c0860d05ce)) (q (w 0x266449f86b10e8a 0x12bc345868f0d26 0xbc03180cd094a 0x10607f8bd08053) (w 0x1ee2023c62f134d 0x24ac014814f0082 0x24a42db88bd122e 0x6400f88d10036))) (q (q (w 0x18bc3ef88f3002a 0x4e4014892a8083 0x6c4948041104a 0x22f448b862f11a2) (w 0x16dc00a88f30fbe 0x39a00dc01f0032 0x30a014c4370e3e 0x10541c880231832)) (q (w 0x25c073835d06da 0x14cc41281390052 0x22b400d80051202 0x6400a88f30fbe) (w 0x4944954005803e 0x1bcc3a284d907fe 0x18c06686910d26 0x245c31788d1005e)))) (q (q (q (w 0x209200dc151117a 0x6c49585330512 0x5447987df000a 0xfdc22c4005803e) (w 0x12645d583b70256 0x1cf415b83090972 0x10dc31784d913e2 0x2254059811311a2)) (q (w 0x2d2c44a831f00e2 0x24a40ac88d100f2 0x225200dc8ad0c32 0x53c3dc8b4b01fe) (w 0x43c387401b8036 0x126c4c882ef0cb6 0x179c1b5837e8053 0xf142c1839b0806))) (q (q (w 0x1d5c081870301d2 0x29dc04f886f119a 0xb3c34986b513a6 0xc3c4a287450e7a) (w 0x4e401784b30aee 0x209401489291256 0x18bc22588d10036 0x1e42db88bd122e)) (q (w 0x2942bb401b915a 0xbfc5a240298272 0x24ac073835d082a 0x49200dc8f30036) (w 0x1cf426984d90aea 0x24ac2f583090dde 0x22f448b862f0936 0x10608988d102a2))))))) (q (q (q (q (q (q (w 0x1e341ff86f50249 0xb1c30889f11412 0x104494892b0097 0x54445e89170c5e) (w 0x27c075404191a2 0x5442bb80290e8a 0xbc02088251256 0x22f448b862f11a2)) (q (w 0x14cc31d88248053 0xa44c9892b1252 0x1403c807d0036 0x23cc3ef8437003e) (w 0x11a002c019002a 0x24a416887df00fe 0x56401800502f2 0x1400cc48f1705))) (q (q (w 0x200a00ac8ad002a 0x2e14002401b8032 0xa641b8824803f 0x1bd449e81d71049) (w 0x18bc49586110f1a 0x5416387df000a 0x16e2002c01f1252 0x10dc2f588950162)) (q (w 0x14a00ac92b000a 0x2bc181827b00f2 0x26543c6866505a2 0x10dc47989291006) (w 0x4cc02b401f800a 0x10400f88248083 0x23cc46884091252 0x22c197401f9006)))) (q (q (q (w 0x5400f892a8083 0x10dc23a401f9246 0xc0200fc01f000a 0xb5c45640478162) (w 0x104002404f800a 0x13c3b080539202 0x22b41e5892905a2 0x982027c0051246)) (q (w 0x2e1441289290262 0x1431784370ce2 0x15e027892b112a 0x9ac06b801103a5) (w 0xebc01e82a1006e 0x1f6402b80b10366 0x7c0278329000a 0x1bfc02940119006))) (q (q (w 0x22541d78825060a 0x4412082c5000a 0x248c401801f009e 0x140d68a1c8023) (w 0x12008c01f0022 0xa4c139401f8d0a 0x35c5198846807b 0x199413f8079041a)) (q (w 0x1c7c47989950f1a 0x1450e80b1086e 0x62401e892905a2 0x10dc020871f1202) (w 0x18dc008824b1006 0x250c00280b1003e 0x5dc0ed401f915a 0x4400288ad003e))))) (q (q (q (q (w 0x2d2c1258894803f 0xf63ec8011000a 0x245c45e862f0095 0xf4401814b11a2) (w 0x5449488f3003e 0x4c439740159256 0x2e14412892b1252 0x200c162862f106e)) (q (w 0x17ac44a801f002a 0xe415440159256 0x7e05783030582 0x81423485d70b29) (w 0x7c4a183710162 0x1400880150fb2 0xd02008c015054e 0x12cc0b640158642))) (q (q (w 0xba45e8401f827e 0x24ac4568011000a 0x220c1658928807b 0xa3c38f862a8083) (w 0x4405d8303086e 0x12027c005015e 0x209447980110082 0x267201ec03d009e)) (q (w 0xf40028011091e 0x18444b283c8800b 0x52008c2c7061a 0x564ef81590276) (w 0x1ec431283770005 0x2f1422880d5025a 0x1d0411884a1140e 0x15ec3c5895713da)))) (q (q (q (w 0x102421b852f1546 0x4485890f11f2 0x107c04b83148007 0x1aa01ec4090002) (w 0x35431283770066 0x63c21b800108a2 0x13e2f387bc8083 0x57c02780730081)) (q (w 0x4e40a2814f00f6 0xc5201ec03d00a7 0xf427f40578166 0x1d242f38042807b) (w 0x102402984d90e76 0xf403c8445069a 0x13cc21b810d0006 0x9dc18b40438002))) (q (q (w 0x208c2bb830f0e76 0x14e2f7889300ae 0x208c3db84c30081 0x2040298139029e) (w 0x249c49288ff1002 0x1fc222834d0086 0x17f401e851b00f2 0x13cc0008003086e)) (q (w 0x66c002862f021a 0x1fea01ec0050002 0x22ec37a803f0fd6 0x199434c84090d26) (w 0x241c4858b2d0e8a 0x7642fb403f8002 0x229401f864b0006 0x28ba001c4c90002)))))) (q (q (q (q (q (w 0x1c7c1b18223017e 0x1cf404b89d31596 0x10dc2048a07083e 0x10639282b2807f) (w 0x149401f81511405 0x2cc3f2403f8c5e 0x1fbc403871f003e 0x10dc4c687250446)) (q (w 0xfc03c807f0082 0x18bc00280030812 0xf400184ff007a 0x144ed862f000a) (w 0x12001c03d0992 0xe00187e30436 0x1e34222866515dd 0x7e0de8b13069a))) (q (q (w 0x1d1451380ed09a1 0x102434786930e12 0x289c4ea84d0807b 0x2b2c4dd83630942) (w 0xbc01e87970812 0x1a402787b0807b 0x3c0f384a10eb2 0x53c222834d0012)) (q (w 0xf40c68079025a 0x43838409086e 0xc00682f1005e 0x12001c0050c5e) (w 0x2952001c00302ba 0x284a006c151058e 0xc00280010b52 0xcbc12389ca807b)))) (q (q (q (w 0x10600084b4807f 0x10e00080e11425 0x15ec41b83131039 0x23ac48888f9111a) (w 0x14e41b881a809f 0x179c482857b003d 0x10402181b1009e 0x10dc08c8001021a)) (q (w 0x208a00fc0010336 0x1e3441b86f5127a 0xb1c2f586111126 0x23c449380e11156) (w 0x18bc08c801f0fba 0x7e01e8003000a 0xeda01ecb850499 0x10e25d82090916))) (q (q (w 0x229448880111039 0x123c070803e8023 0xf408c824d1706 0xcec00280030c5e) (w 0xe0028001003e 0x7e5c184e316ed 0x40208685039d 0x19c400881d0807b)) (q (w 0x17c00084370b52 0x24140218a1c8023 0x1401e8002807f 0x20042c688228007) (w 0x1abc1f68758807b 0x283438c82230f8e 0x10e21b897b06b6 0x10dc1cf82231705))))) (q (q (q (q (w 0x1410e8002809f 0x1e43c984fc80af 0x15ec3c3850f0e96 0x23e40c485311546) (w 0x2294279890f15aa 0xdec19a85e70002 0x201a02fc1fb00b7 0x2b54482850d114e)) (q (w 0xdec19a843700b6 0xa9c475405b80be 0x23da02fc5e70002 0x18bc02d4061854e) (w 0x16e02b8003000a 0x225c08e804f101d 0x224c446800d0482 0x192a031c0010f92))) (q (q (w 0x13245f985590086 0x126c19240438652 0x34044890f0ff6 0x19600087d711f2) (w 0x1a640d804f1205 0x1ae02787eb0fc9 0x1ac41385331009 0x47400680690112)) (q (w 0x13c3f0400d8482 0x343ea87c10dc2 0x9040218065023a 0x1e143f5803c801b) (w 0x14cc400403d8006 0x249431d852b1046 0x23fc0c48003007a 0x18c00687dd0086)))) (q (q (q (w 0xc02b80410c5e 0x201a006c05b000a 0x1b84044892d0fd6 0x1f8c4938043120a) (w 0xc02b805b001a 0xc02f800d800a 0xc0068061000a 0xf6001825b001b)) (q (w 0xc1c47589c11601 0x243c0c489110022 0x242c0f0821d0dc2 0x103c26a40118002) (w 0x1bcc0b387410f62 0x163425989d10ff6 0x18840968785103a 0x243c008888d01b6))) (q (q (w 0x244447c82410dc2 0x8740f080011216 0x425a845e8023 0x13e0aa815e8087) (w 0x1e1448285991259 0xccc37685e70e92 0x1884096804f058a 0x87400882410086)) (q (w 0x474407404383c2 0x1ccc482404f9132 0xccc37685e71332 0x40406b40578482) (w 0xdb45ad80390c4e 0xedc1c3804c8073 0x302c01c84690212 0x1ef420782b50af2))))))))) (q (q (q (q (q (q (q (q (w 0x201c0c481670bfa 0xb142f38905125a 0x4b402b82b7058e 0x10c02780b10c42) (w 0x4425a82410992 0xe60f08001043a 0x425a82a71111 0xc006803d0072)) (q (w 0x462021c62f000a 0x4b402b82c706d2 0x87401c80430c42 0x3401e801103c2) (w 0x13fc31780050006 0x14001800d0022 0x444001c03d0c5e 0x155419e400d800a))) (q (q (w 0xc002863f0bee 0x3600281b7001a 0x1b4c4dd86911599 0x2444025890e8023) (w 0xeec00140399176 0x179c01c403d800a 0x431781ed01ca 0x197201cc00502a2)) (q (w 0x1f442186ad0356 0xb1c4d789bf0f06 0x234c0c485210142 0x22cc46588c9118e) (w 0x2a54000803d0072 0x18bc00280030222 0x29da01cc00d02a2 0x1c7c4968097004e)))) (q (q (q (w 0x20c440380810fd6 0x230446a8905005e 0x44454a84370072 0x54431780050006) (w 0x20dc40e4027801a 0x222201cc8eb111a 0x14c47440438e6e 0x36438d81a48097)) (q (w 0x6245428187132e 0xe429680430096 0x1ad4332874b127a 0x1e343c382970dea) (w 0x46416386110bd6 0x18bc225802f007a 0xe600180050002 0x2a5401c87371189))) (q (q (w 0x3400280030222 0x441ce4039804e 0x2e0c40384dd00fe 0x62409681190032) (w 0xbc31e8269170a 0xe446a88f7120a 0x140018111152a 0x1c7c1d34011804e)) (q (w 0x81c03c8303004f 0x18ec3e489af0f82 0xf43f082c70bd6 0x1f5408881890fc6) (w 0xc0068a950022 0x3600284370c5e 0x4400687370fa5 0x17f2006c0050006))))) (q (q (q (q (w 0x1400180118abe 0x4342400d801a 0x2bc00083148073 0x203c31d8896807b) (w 0xe441f828d0bde 0xf40f080010776 0x23ac01c82f8807b 0x4401e80010e6e)) (q (w 0xe0028003001a 0xac428985b10559 0x1627682270366 0x131a006c0031231) (w 0xe6066868b1332 0x285201ec1b31765 0x564ef801502c2 0x67c00b835f0865))) (q (q (w 0x51c137804502a6 0x6fc0008652802f 0x286a001c00d0006 0xbc01c400d8002) (w 0xa01cc14500fe 0x2cc13140438bca 0x160ea8004808b 0x12e2d384a1022d)) (q (w 0x1b92026c5df0005 0x129c05e871310de 0x4e43fe8501078e 0xc2c47380451052) (w 0x1024460891f125a 0x1dcc3a4877d0d26 0xc2fa877b0e82 0x20a40968242808b)))) (q (q (q (w 0x8c400a8213142e 0x191440388210b76 0x26a42be857b034e 0x1448280450c12) (w 0x230448f89110be6 0x249c20480431132 0x1dec3a08773127e 0x24bc2fa87790ed6)) (q (w 0x16001837b009a 0xf1c1db83db0179 0x9e410a890500de 0x247c496830b11ce) (w 0x1dcc3a484091182 0x24bc2fa877b0e82 0xc403847106f6 0x24400b4015924e))) (q (q (w 0x1ef40ab83d90066 0x62c12288e71052 0x128400a82c70bc6 0x94c3ba8501100e) (w 0x1432688b102a2 0x17d43be86f50cca 0x249c488891f1132 0xdec2f9804d125e)) (q (w 0xc2f080030086 0xc1da80031296 0xadc060827a800b 0x21dc23880510686) (w 0x14fc0598bdf0942 0x10243a0877d0cca 0x1dec3858a2706c6 0xc7c0968003101a)))))) (q (q (q (q (q (w 0x116c1f1847c802b 0x140450387db00fe 0xdec046853f0292 0x1c2c513802f0e82) (w 0x5e001880d0ef6 0x412022cb930005 0x20a43de82ef0936 0x51409c814f100e)) (q (w 0x1ef200bc92d002e 0x128426b85a7002a 0xd8c204874117be 0x20343bd870b144e) (w 0x20a40948003000a 0xe40368645100e 0x22c402280170c12 0xbd404685f3009a))) (q (q (w 0xdec40687790ed6 0x5600180050a7e 0x7241b0827704b1 0x112c21b86870402) (w 0x1dcc1bd808d0a7e 0x1a4c01786650d6a 0x52403e880d0efa 0x13449340178006)) (q (w 0x181200ac0150073 0x540a883550482 0x1429f880d0efa 0x1fc2c440058006) (w 0x144a540158006 0x1600183b50006 0x24b2027c5e30005 0xc2ef8051970a)))) (q (q (q (w 0x14e0018129000a 0x1be404b83631595 0x291c03c834d0192 0x21a202bc02f0302) (w 0x201a02dc0030396 0x10dc02d804d04ba 0x14c00280030252 0x1343f140058072)) (q (w 0x12a002c0050073 0x332025c14f0816 0x952029c02b029e 0x14c06687bd0046) (w 0x1ef400482548047 0x8c049834d00aa 0x23dc05388b102a2 0x1c21b8083125a))) (q (q (w 0xc2fa877d0d26 0x244447381b30472 0x8c02888e68047 0x8e0028045009a) (w 0x24b44ff80a70d3d 0x177c488800306f6 0x178c00180050046 0xd8c58840238006)) (q (w 0xd340e486f90342 0x161c34f82190306 0x1df435a802f0a7e 0x16b408a4051901a) (w 0x16bc6098237076e 0x18e4140849105de 0x14e3fc88a30936 0xdec046853f0041))))) (q (q (q (q (w 0x1ad45428693005e 0x1df4332818901b2 0x17fa010c003101a 0x1563f2879b0e2e) (w 0x126c11082731719 0x2d5a02ac63900aa 0x3dc14f80590b1e 0x1f0c40887a50936)) (q (w 0x4e40a78055149e 0x2a140d08021025a 0x1df433286b500a6 0xc0028051101a) (w 0x15a029c0150522 0xc406877d0d26 0x840a8805280ab 0x23dc48280431132))) (q (q (w 0x24b4488800500a2 0x239c0018023009a 0x1544734051809a 0x8c026892d00a2) (w 0x99c13c4023809e 0x190c0b2404f86b2 0x1d04015804a80a3 0x1c04d402b8ef6)) (q (w 0x732003c0031162 0x13c01589050312 0x247c00a8807086e 0xbc29f85b711ce) (w 0x24fc3be86650d6a 0xc003880d0ee6 0x12e0288004802b 0x13e001807f0309)))) (q (q (q (w 0x20a40278171100d 0x5447b86430096 0x1445888e7000e 0x1e02689110046) (w 0xac13280330f79 0x27fc01e85f5029a 0xdec21b80b3014e 0x226413e88e70472)) (q (w 0x23dc00189110086 0x10c41b8898802b 0x29ca00ac01511ce 0x27fc2768239014e) (w 0x20a4460891f0092 0x24442db837b002a 0x1af400b40158006 0x29dc01082fb120a))) (q (q (w 0xb1c47b8151047a 0x20a405986930a7e 0x20343be80431132 0x10c44c88370006) (w 0x144738829002a 0x1d8c0268023000e 0x20343b9893f04ea 0xca41638015011a)) (q (w 0xc002837b000e 0xc2f1804d0046 0xc1da80030bc2 0x2dc25d8350800b) (w 0x1e440684007876e 0x134a00ac819054a 0xa9c00a4017899a 0x128400b80c6802b))))))) (q (q (q (q (q (q (w 0x5e08d82a5012e 0xa010c04d11cd 0x22dc0014023968e 0xec079402b800a) (w 0x8e011802b0067 0x861d9830b0041 0x8c2ee80030046 0x130c3f240238006)) (q (w 0xa944c689930446 0x28c3f6402b886e 0x2443f2403b8f46 0xac3e1803b0f0a) (w 0x5c50f86e70272 0x110200bc11b012e 0x541ae86e510e2 0x46c1538097002e))) (q (q (w 0x1dec3498741086e 0x17429d85f50efa 0xc44c88d51162 0x79415e8b14802b) (w 0x7f438c841100f2 0x29c22280970622 0x10dc08d82a706ba 0x226400a83710006)) (q (w 0x14026891111aa 0xa00ac0430046 0x8400ac0151542 0xc00a85dd0006) (w 0x239a00ac0030bc2 0x1448888d50066 0x178400185e3009a 0x19c47340178006)))) (q (q (q (w 0x8e15388868043 0x2354015c2a711cd 0x1402680208067 0x14cc47340218992) (w 0x235441489a9100e 0x2f344378a1e8077 0x134c26c84b10e26 0x1d0c46e860b0afe)) (q (w 0x1dec349874103fe 0x14d42fa877d0ee6 0x230448f80fb120a 0x4e4001892711aa) (w 0x9401d403d8076 0xc01e88c1123e 0x54002802111ee 0xc2f1804d002e))) (q (q (w 0x11c47340058072 0x178c002804d1132 0x5600185e50006 0x287438f8a330885) (w 0x5e00280b1086e 0x5c010c08b0009 0x2c421b8026802f 0x2c400b8303000a)) (q (w 0x960108045000a 0xe600280870ea6 0x1bb44cc8733007d 0x2c4195801507ce) (w 0x201c16285e51132 0x34a00ac0050006 0x8400281750162 0x179444c80150f7a))))) (q (q (q (q (w 0x840c040158006 0x940268015125a 0x560018ba50072 0x5452d80170089) (w 0x56c00280450162 0x1402280b1002a 0x274001c0030252 0x560018034800b)) (q (w 0x2e442f585e51255 0x5c0ce8b46802f 0x10400ac0150006 0x1400a800108ca) (w 0x8fc22e8af8800b 0xc1434015805a 0x86001828a802f 0x9b2012c0030129))) (q (q (w 0xc151402d8006 0xe600182ae806b 0xb2201dc0030725 0xc16a403d8006) (w 0x10600181c0807f 0x8a2021c003045d 0xc17040458006 0x12600182e4808f)) (q (w 0x2532025c00305d9 0xc36e404d8006 0x1460018318809f 0xcb2029c0030639) (w 0xc1a240558006 0x16600182dc80af 0xb7a02dc0030385 0xc071405d8006)))) (q (q (q (w 0x4e001801280bf 0x2a030c0030325 0xc055400b8006 0x196001816a80c7) (w 0x24a2001c003024d 0x3843e540678232 0x38448640698fbe 0xdc032406b914a)) (q (w 0x29040578a5080db 0x94030801680df 0x68c3ef804300c3 0x140e2802d0bbe) (w 0xb40304071903e 0x1c42ef88f280c3 0xce40dc805080e3 0x14179405180c6))) (q (q (w 0x2e0c28180d480c7 0x11c2818a3280e7 0x25c01f406f80de 0x1be0378072807f) (w 0x17ac2f380031119 0x1c40df80710002 0xec02240718bd2 0x15c02e80708077)) (q (w 0xb4c238804680bb 0x200c023c2cd0262 0x1c41d7806d104a 0x194023880080db) (w 0x1b439b8823006e 0x2252023c071075e 0x68c449406580c2 0x1c402380650e6e)))))) (q (q (q (q (q (w 0x68c44a404780ba 0x16426f805080bb 0x17f444981bb0162 0x17400087370bf6) (w 0x1403880470bd6 0x1f7439b87de808f 0x1c42ef8385008e 0x22ac39b88ac808f)) (q (w 0x11c2ef80690026 0x2e14033404780e2 0x1462ef80710992 0x1c202cc5df070a) (w 0x18bc3a7405d8032 0xcdc23f800680cb 0x114012805f03f2 0x22b4321804b086e))) (q (q (w 0x174401812f00ca 0x1c444a8825005a 0x16430485df008e 0x1c439b80050bd6) (w 0x1cdc0cb8070800f 0x177c03885eb000e 0xb8c491400786ce 0x7a003c0070bbe)) (q (w 0x17a4003401f806e 0x8e0118070800f 0x7141cb81a30421 0x8e2f58022806f) (w 0x17f401181bb003d 0x400385b70bf6 0x1c401b85f3070a 0xdc00088fd000a)))) (q (q (q (w 0x7c0d188fc803f 0xdc00085f3070a 0x1c4032801a803f 0x1442ef80290016) (w 0x1c200dc071038a 0x640184023816a 0xc1c1dc402980e2 0xa40a182cd052a)) (q (w 0x400380630af6 0xc00d801f0046 0x33c01d400386ce 0x42f3806a800f) (w 0x6e0388003115a 0x177c00d80e10389 0x1c035401f80e2 0xb42ef801b0bce))) (q (q (w 0x17a40018071003e 0x1e5c9892a8007 0x71c030801b8006 0x249a00fc0031132) (w 0x8e00188f70ae6 0x1a00fc061003d 0x29c49380550022 0xa600187e311aa)) (q (w 0x10a018c5f10085 0xde002801f0bc6 0xa401b80111255 0x46001892711aa) (w 0xc46a82a70321 0xa4011892a8053 0xc46a801111ee 0x3d403780b88023))))) (q (q (q (q (w 0x3c52887bd01e2 0x17142e380150012 0x17ec0d48a3b009e 0xeec488805300ae) (w 0x2e4c49580010bfa 0x29c1bd87e3009a 0x2264482853711ee 0xc4002801f0006)) (q (w 0x7c001889911ee 0xc43f14009800a 0x226400488b10026 0x7c001800511ee) (w 0x2401280388013 0x260018011014e 0x260048003124d 0x240018737000d))) (q (q (w 0x29c02a87e2800f 0x4e003800f8006 0xc44c8b930329 0x10dc1958026802b) (w 0x1a4c06580970252 0x4f440680790efa 0x2c4828537005e 0x8e0028003003e)) (q (w 0x5401187371255 0xc00980090022 0x24ac096811e8047 0x14dc070804b002e) (w 0x2448280a71162 0x8c0088013005e 0x7c0018007005a 0x1e0018927000a)))) (q (q (q (w 0x14c4293800111f1 0x26002801f16fa 0x2972008c00f0029 0xadc03c803d007e) (w 0x17ec01a80390c96 0x540a880371256 0xca42db80a711ee 0xc00880070482)) (q (w 0x10c47b4013803e 0x1bcc0a080208047 0x32c14186910306 0x2600f82410012) (w 0x178c010c0030055 0xc49540258026 0x2d446a8025004f 0x4a012c0030026))) (q (q (w 0x2f6c0104029826a 0x600980290002 0x29c1938049100d 0x940088001120a) (w 0x1400f8003000e 0x2412000c00311aa 0x24aa010c003000a 0x9600188f7006e)) (q (w 0x200a007c00f0035 0x664718019064e 0x24ac47382250291 0x2c001801f125a) (w 0x2ae400e80408053 0x1bd435a800901be 0x23040a4877d00f2 0x2c016824110d2)))))))) (q (q (q (w 0x6c0078029005e 0x7c00380010026 0x8401480190006 0x6c0098001000e) (w 0x9c2f1801f001e 0x141b2801e8013 0x41bd80070b6e 0x9400840018012)) (q (w 0xc0118010800f 0x201a002c01f000a 0x1a004c00300b6 0x2e2f180030066) (w 0x20dc03c81851051 0xb405388e7002e 0x4400588b10012 0x7c00a80070002))) (w 0xc49585e30006 0xc00088b0800f 0x407080048003 0xc003800d000e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h66 h92 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743002 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3957,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u85 Z1107 85),Z2019,(R u121 Z3137 121)⟩,⟨⟨(R (R Z484 u2 2) u42 42),Z4050,(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,(R (R Z1314 u28 28) u58 58),Z2358,Z3418⟩,⟨⟨Z710,Z4145,Z710,Z710⟩,Z1557,(R Z2589 u122 122),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),Z2771,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),Z2049,(R Z3205 u122 122)⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,(R (R Z1392 u92 92) u123 123),Z2382,Z3491⟩,⟨⟨Z755,(R Z4161 u127 127),Z755,Z755⟩,Z1587,Z2651,Z3692⟩,⟨Z936,(R u37 Z1876 37),Z2811,Z3901⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4011,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1200,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3309⟩,⟨⟨Z576,(R Z4101 u127 127),Z576,Z576⟩,Z1510,Z2421,Z3525⟩,⟨Z788,(R Z1655 u92 92),Z2674,Z3762⟩,⟨Z1001,(R u37 Z1909 37),(R Z2885 u64 64),Z3919⟩⟩,⟨⟨⟨Z375,Z4032,Z375,Z375⟩,Z1225,(R u101 Z2304 101),Z3328⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1533,Z2475,Z3606⟩,⟨Z810,(R u106 (R u66 Z1758 66) 106),Z2691,Z3823⟩,⟨(R u21 Z1046 21),(R u37 Z1962 37),(R u59 (R u57 Z3001 57) 59),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3961,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u85 Z1112 85),Z2028,Z3158⟩,⟨⟨(R u66 Z499 66),Z4056,(R u66 Z499 66),(R u66 Z499 66)⟩,(R (R Z1337 u92 92) u122 122),Z2365,Z3432⟩,⟨⟨Z719,Z4149,Z719,Z719⟩,Z1561,Z2594,Z3656⟩,⟨Z898,Z1851,Z2791,Z3877⟩⟩,⟨⟨⟨Z158,(R Z3980 u127 127),Z158,Z158⟩,(R u85 Z1168 85),Z2053,(R Z3210 u122 122)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,(R u21 Z1455 21),Z2387,Z3505⟩,⟨⟨Z774,Z4165,Z774,Z774⟩,Z1606,Z2655,Z3733⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2829,Z3906⟩⟩,⟨⟨⟨Z288,Z4018,Z288,Z288⟩,Z1206,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3313 u127 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4107,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1514,Z2435,Z3547⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2678,Z3776⟩,⟨(R Z1013 u28 28),(R u37 Z1915 37),Z2906,Z3924⟩⟩,⟨⟨⟨Z401,Z4036,Z401,Z401⟩,Z1230,(R u101 Z2313 101),Z3372⟩,⟨⟨Z648,Z4133,Z648,Z648⟩,Z1539,(R Z2486 u108 108),Z3613⟩,⟨Z815,Z1774,Z2696,Z3828⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u59 (R u57 Z3011 57) 59),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3966,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u21 Z1132 21),Z2034,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u106 (R u66 Z503 66) 106),Z4060,(R u106 (R u66 Z503 66) 106),(R u106 (R u66 Z503 66) 106)⟩,Z1341,Z2369,Z3437⟩,⟨⟨Z723,(R Z4153 u127 127),Z723,Z723⟩,Z1575,(R Z2641 u123 123),Z3663⟩,⟨Z922,(R Z1866 u108 108),Z2795,Z3881⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3987,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1182,Z2057,Z3301⟩,⟨⟨Z548,(R Z4078 u127 127),Z548,Z548⟩,(R u85 Z1490 85),Z2391,Z3512⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),Z2660,Z3747⟩,⟨Z969,(R u101 Z1895 101),Z2851,Z3911⟩⟩,⟨⟨⟨Z308,Z4024,Z308,Z308⟩,Z1217,(R (R Z2217 u108 108) u123 123),Z3318⟩,⟨⟨Z596,Z4111,Z596,Z596⟩,Z1519,(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z796,(R (R Z1734 u2 2) u42 42),Z2682,Z3783⟩,⟨Z1028,(R u101 Z1936 101),(R u121 Z2939 121),Z3930⟩⟩,⟨⟨⟨Z405,Z4042,Z405,Z405⟩,(R u121 Z1274 121),Z2329,Z3382⟩,⟨⟨Z677,Z4137,Z677,Z677⟩,Z1543,Z2541,Z3617⟩,⟨Z819,Z1799,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨Z1076,(R u101 Z1988 101),(R u59 (R u57 Z3015 57) 59),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3972,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),Z2045,Z3192⟩,⟨⟨Z513,(R Z4064 u127 127),Z513,Z513⟩,Z1384,(R u106 Z2373 106),Z3458⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,Z1580,(R Z2646 u123 123),Z3670⟩,⟨(R u66 Z926 66),(R Z1870 u108 108),Z2802,Z3895⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4001,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1193,(R u121 (R u106 Z2096 106) 121),Z3305⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4087,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1501,Z2412,Z3519⟩,⟨Z784,Z1647,Z2664,Z3758⟩,⟨(R (R Z985 u67 67) u81 81),Z1905,Z2875,Z3915⟩⟩,⟨⟨⟨Z334,Z4028,Z334,Z334⟩,Z1221,(R Z2222 u123 123),Z3323⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4125,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1527,(R (R Z2461 u44 44) u64 64),Z3579⟩,⟨Z806,(R u66 Z1751 66),Z2687,Z3816⟩,⟨(R Z1039 u92 92),Z1957,(R u121 Z2943 121),Z3934⟩⟩,⟨⟨⟨Z459,Z4046,Z459,Z459⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2344,Z3388⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1550,(R (R Z2563 u49 49) u58 58),Z3632⟩,⟨Z823,(R (R Z1817 u67 67) u97 97),Z2753,Z3862⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3958,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R u85 Z1108 85),Z2022,(R u121 Z3138 121)⟩,⟨⟨(R u66 Z496 66),Z4051,(R u66 Z496 66),(R u66 Z496 66)⟩,Z1319,Z2359,Z3422⟩,⟨⟨Z712,Z4146,Z712,Z712⟩,Z1558,(R Z2591 u122 122),Z3651⟩,⟨Z883,(R Z1843 u44 44),Z2776,Z3874⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u85 Z1159 85),Z2050,(R Z3206 u122 122)⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,(R Z1393 u123 123),Z2383,Z3498⟩,⟨⟨Z765,Z4162,Z765,Z765⟩,Z1591,Z2652,Z3694⟩,⟨Z941,(R u37 Z1879 37),Z2814,Z3902⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4013,(R u66 Z284 66),(R u66 Z284 66)⟩,Z1201,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3310⟩,⟨⟨(R Z586 u28 28),Z4104,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,Z2426,Z3539⟩,⟨Z789,Z1656,Z2675,Z3763⟩,⟨(R Z1010 u28 28),(R u37 Z1910 37),Z2899,Z3920⟩⟩,⟨⟨⟨Z378,(R Z4033 u127 127),Z378,Z378⟩,Z1226,(R u101 Z2307 101),Z3331⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,Z2477,Z3608⟩,⟨Z811,Z1765,Z2692,Z3825⟩,⟨(R u21 Z1049 21),(R u37 Z1969 37),(R u59 (R u57 Z3002 57) 59),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3963,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1128,Z2029,Z3178⟩,⟨⟨(R u106 (R u66 Z500 66) 106),Z4057,(R u106 (R u66 Z500 66) 106),(R u106 (R u66 Z500 66) 106)⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2366 106),Z3433⟩,⟨⟨Z720,Z4150,Z720,Z720⟩,Z1562,Z2623,Z3658⟩,⟨(R Z906 u2 2),Z1854,Z2792,Z3878⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,(R u85 Z1170 85),Z2054,(R u59 Z3228 59)⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,(R u21 Z1461 21),Z2388,Z3506⟩,⟨⟨Z775,(R Z4166 u127 127),Z775,Z775⟩,Z1608,Z2656,Z3742⟩,⟨Z946,(R u101 Z1889 101),Z2838,Z3908⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4019,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1213,Z2170,(R Z3314 u127 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4108,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1515,Z2437,Z3550⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),Z2679,Z3778⟩,⟨(R Z1014 u28 28),(R u101 Z1932 101),Z2909,Z3925⟩⟩,⟨⟨⟨Z402,Z4038,Z402,Z402⟩,Z1232,(R u101 Z2316 101),Z3373⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4134,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1540,(R Z2487 u108 108),Z3614⟩,⟨Z816,Z1791,Z2699,Z3829⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u59 (R u57 Z3012 57) 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3967,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u21 Z1133 21),Z2042,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4061,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1358,Z2370,Z3439⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1576,(R Z2642 u123 123),Z3665⟩,⟨(R u66 Z923 66),Z1867,Z2796,Z3882⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3993,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1187,Z2058,Z3302⟩,⟨⟨Z557,Z4079,Z557,Z557⟩,(R u85 Z1493 85),Z2392,Z3514⟩,⟨Z781,(R (R Z1632 u28 28) u64 64),Z2661,Z3750⟩,⟨Z971,(R u101 Z1896 101),(R Z2856 u127 127),Z3912⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4025,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1218,(R (R Z2219 u108 108) u123 123),Z3319⟩,⟨⟨(R Z612 u92 92),Z4112,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1520,(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z797,(R (R Z1737 u2 2) u42 42),Z2683,Z3810⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R u121 Z2940 121),Z3931⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4043,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1282 u73 73) u81 81),Z2332,Z3384⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,Z1544,Z2554,Z3618⟩,⟨Z820,Z1808,(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z3052,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3973,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1154,Z2046,Z3198⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,(R (R Z1389 u92 92) u123 123),(R u106 Z2374 106),Z3460⟩,⟨⟨Z747,Z4158,Z747,Z747⟩,Z1582,Z2647,Z3689⟩,⟨(R u66 Z928 66),(R u37 Z1873 37),Z2803,Z3896⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4003,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1195,(R u121 Z2102 121),Z3306⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,Z1503,Z2413,Z3521⟩,⟨Z785,Z1648,Z2665,Z3759⟩,⟨Z989,(R u37 Z1906 37),(R Z2880 u64 64),Z3916⟩⟩,⟨⟨⟨Z335,Z4029,Z335,Z335⟩,Z1222,(R u37 Z2278 37),Z3324⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4126,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1529,Z2464,Z3598⟩,⟨Z807,(R u106 Z1752 106),Z2688,Z3817⟩,⟨(R Z1040 u92 92),Z1958,(R u121 Z2944 121),Z3935⟩⟩,⟨⟨⟨Z460,Z4047,Z460,Z460⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2345,Z3399⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1553,(R (R Z2565 u49 49) u58 58),Z3633⟩,⟨Z825,Z1818,Z2764,Z3863⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3959,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u85 Z1109 85),Z2023,(R u121 Z3150 121)⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1331,(R u106 Z2361 106),Z3425⟩,⟨⟨Z713,(R Z4147 u127 127),Z713,Z713⟩,Z1559,(R Z2592 u122 122),Z3653⟩,⟨Z894,(R Z1844 u44 44),Z2777,Z3875⟩⟩,⟨⟨⟨Z149,Z3978,Z149,Z149⟩,(R u85 Z1166 85),Z2051,(R Z3207 u122 122)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,Z1447,Z2385,Z3500⟩,⟨⟨Z771,Z4163,Z771,Z771⟩,Z1596,Z2653,Z3696⟩,⟨Z943,(R u37 Z1880 37),Z2815,Z3903⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z4015 u127 127),(R u66 Z285 66),(R u66 Z285 66)⟩,Z1202,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3311 u127 127)⟩,⟨⟨(R Z587 u44 44),Z4105,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1512,(R Z2432 u127 127),Z3545⟩,⟨Z790,(R Z1657 u92 92),Z2676,Z3764⟩,⟨(R Z1011 u28 28),(R u37 Z1911 37),Z2902,Z3922⟩⟩,⟨⟨⟨Z382,Z4034,Z382,Z382⟩,Z1227,(R u101 Z2310 101),Z3339⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1537,(R Z2483 u108 108),Z3609⟩,⟨Z813,Z1770,Z2693,Z3826⟩,⟨(R u21 Z1050 21),(R u37 Z1970 37),(R u59 (R u57 Z3003 57) 59),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3964,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u21 Z1130 21),Z2030,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4058,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1339 u122 122),(R u106 Z2367 106),Z3434⟩,⟨⟨Z721,Z4151,Z721,Z721⟩,Z1563,Z2627,Z3660⟩,⟨(R Z908 u2 2),Z1863,Z2793,Z3879⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,(R u85 Z1171 85),Z2055,Z3231⟩,⟨⟨Z544,Z4076,Z544,Z544⟩,(R u85 Z1475 85),Z2389,Z3509⟩,⟨⟨Z777,(R Z4167 u127 127),Z777,Z777⟩,(R (R Z1628 u28 28) u64 64),Z2657,Z3745⟩,⟨Z962,(R u101 Z1891 101),Z2839,Z3909⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4020,(R u66 Z291 66),(R u66 Z291 66)⟩,Z1215,Z2188,(R Z3315 u127 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4109,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1516,Z2439,Z3564⟩,⟨Z794,Z1712,Z2680,Z3780⟩,⟨(R Z1015 u28 28),(R u101 Z1933 101),Z2910,Z3926⟩⟩,⟨⟨⟨Z403,Z4040,Z403,Z403⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3375⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4135,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1541,(R u121 Z2516 121),Z3615⟩,⟨Z817,Z1796,(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u59 (R u57 Z3013 57) 59),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3969,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u21 Z1140 21),Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u106 (R u66 Z505 66) 106),Z4062,(R u106 (R u66 Z505 66) 106),(R u106 (R u66 Z505 66) 106)⟩,(R (R Z1362 u25 25) u28 28),Z2371,Z3446⟩,⟨⟨Z743,Z4155,Z743,Z743⟩,Z1578,(R Z2644 u123 123),Z3666⟩,⟨Z924,(R Z1868 u108 108),Z2797,Z3885⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3997,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1189,Z2060,Z3303⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4083,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1496,Z2408,Z3515⟩,⟨Z782,Z1642,Z2662,Z3752⟩,⟨Z980,(R u101 Z1901 101),(R Z2858 u127 127),Z3913⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4026,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,(R (R Z2220 u108 108) u123 123),Z3321⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4113 u127 127),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1521,(R Z2459 u64 64),Z3570⟩,⟨Z804,(R u106 Z1749 106),Z2684,Z3811⟩,⟨(R Z1037 u92 92),(R u101 Z1939 101),(R u121 Z2941 121),Z3932⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4044,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,Z2333,Z3385⟩,⟨⟨Z692,Z4139,Z692,Z692⟩,Z1545,Z2560,Z3619⟩,⟨Z821,(R (R Z1813 u67 67) u97 97),(R u101 (R u85 Z2745 85) 101),Z3860⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2047,Z3200⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,(R (R Z1390 u92 92) u123 123),Z2375,Z3467⟩,⟨⟨Z748,Z4159,Z748,Z748⟩,Z1584,Z2648,Z3690⟩,⟨(R u66 Z929 66),(R u37 Z1874 37),Z2804,Z3897⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,Z1197,(R u106 Z2148 106),Z3307⟩,⟨⟨Z566,Z4097,Z566,Z566⟩,Z1504,Z2415,Z3522⟩,⟨Z786,(R Z1653 u92 92),Z2666,Z3760⟩,⟨Z992,(R u37 Z1907 37),(R Z2881 u64 64),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4030,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1223,(R u37 Z2291 37),Z3325⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1530,Z2465,Z3599⟩,⟨Z808,(R u106 (R u66 Z1753 66) 106),Z2689,Z3818⟩,⟨(R Z1041 u92 92),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3936⟩⟩,⟨⟨⟨Z462,Z4048,Z462,Z462⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2354 u42 42),Z3413⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,Z1554,(R Z2567 u58 58),Z3635⟩,⟨Z827,(R Z1839 u44 44),Z2768,Z3864⟩,⟨(R u85 Z1104 85),Z2011,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z3960 u127 127),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u85 Z1111 85),Z2025,(R Z3155 u127 127)⟩,⟨⟨(R u106 Z498 106),Z4055,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2362 106),Z3427⟩,⟨⟨Z718,Z4148,Z718,Z718⟩,Z1560,(R Z2593 u122 122),Z3654⟩,⟨Z896,Z1850,Z2790,Z3876⟩⟩,⟨⟨⟨Z150,Z3979,Z150,Z150⟩,(R u85 Z1167 85),Z2052,(R Z3209 u122 122)⟩,⟨⟨Z521,Z4073,Z521,Z521⟩,(R u21 Z1449 21),Z2386,Z3501⟩,⟨⟨Z773,(R Z4164 u127 127),Z773,Z773⟩,(R Z1603 u127 127),Z2654,Z3716⟩,⟨Z944,(R u37 Z1882 37),Z2827,Z3904⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,Z1205,(R (R u106 Z2168 106) u122 122),(R Z3312 u127 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4106,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1513,(R Z2434 u127 127),Z3546⟩,⟨Z791,(R Z1658 u92 92),Z2677,Z3775⟩,⟨Z1012,(R u37 Z1913 37),Z2903,Z3923⟩⟩,⟨⟨⟨Z400,Z4035,Z400,Z400⟩,Z1228,(R u101 Z2311 101),Z3341⟩,⟨⟨Z647,(R Z4132 u127 127),Z647,Z647⟩,Z1538,(R Z2484 u108 108),Z3610⟩,⟨Z814,Z1773,Z2695,Z3827⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u59 (R u57 Z3010 57) 59),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3965,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u21 Z1131 21),Z2031,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u66 Z502 66),Z4059,(R u66 Z502 66),(R u66 Z502 66)⟩,(R (R Z1340 u92 92) u122 122),(R u106 Z2368 106),Z3436⟩,⟨⟨Z722,Z4152,Z722,Z722⟩,Z1571,Z2630,Z3661⟩,⟨(R u66 Z921 66),(R Z1865 u108 108),Z2794,Z3880⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,Z1180,Z2056,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,(R u85 Z1482 85),Z2390,Z3510⟩,⟨Z778,(R (R Z1629 u28 28) u64 64),Z2659,Z3746⟩,⟨Z967,(R u101 Z1892 101),Z2842,Z3910⟩⟩,⟨⟨⟨Z305,Z4022,Z305,Z305⟩,Z1216,(R (R Z2192 u41 41) u44 44),Z3317⟩,⟨⟨Z592,Z4110,Z592,Z592⟩,Z1518,Z2444,Z3566⟩,⟨Z795,Z1724,Z2681,Z3782⟩,⟨Z1019,(R u101 Z1934 101),Z2911,Z3928⟩⟩,⟨⟨⟨Z404,Z4041,Z404,Z404⟩,(R u121 Z1268 121),Z2325,Z3380⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,Z1542,(R (R Z2537 u81 81) u97 97),Z3616⟩,⟨Z818,Z1797,(R u37 (R u21 Z2716 21) 37),Z3832⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),(R u59 (R u57 Z3014 57) 59),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3971,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u21 Z1142 21),Z2044,Z3186⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1378,(R u106 Z2372 106),Z3454⟩,⟨⟨Z745,Z4156,Z745,Z745⟩,Z1579,(R Z2645 u123 123),Z3668⟩,⟨(R u66 Z925 66),(R Z1869 u108 108),Z2799,Z3886⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3999,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1191,(R u121 (R u106 Z2093 106) 121),Z3304⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4085,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1500,Z2409,Z3517⟩,⟨Z783,Z1646,Z2663,Z3756⟩,⟨(R (R Z983 u67 67) u81 81),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2859,Z3914⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1220,(R (R Z2221 u108 108) u123 123),Z3322⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4124,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1525,(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨Z805,Z1750,Z2685,Z3813⟩,⟨Z1038,(R u101 Z1941 101),(R u121 Z2942 121),Z3933⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1305,Z2343,Z3386⟩,⟨⟨Z693,(R Z4140 u127 127),Z693,Z693⟩,Z1546,(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨Z822,(R (R Z1814 u67 67) u97 97),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),Z2048,Z3204⟩,⟨⟨Z517,Z4069,Z517,Z517⟩,(R (R Z1391 u92 92) u123 123),Z2379,Z3488⟩,⟨⟨Z749,(R Z4160 u127 127),Z749,Z749⟩,Z1585,Z2649,Z3691⟩,⟨(R Z931 u81 81),(R u37 Z1875 37),Z2806,Z3900⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4009,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1199,(R u106 Z2161 106),Z3308⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,Z1507,Z2417,Z3524⟩,⟨Z787,(R Z1654 u92 92),Z2667,Z3761⟩,⟨Z996,(R u37 Z1908 37),(R Z2884 u64 64),Z3918⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4031,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1224,(R (R Z2299 u41 41) u61 61),Z3327⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,Z1532,Z2471,Z3602⟩,⟨Z809,(R u106 (R u66 Z1756 66) 106),Z2690,Z3820⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R u59 (R u57 Z3000 57) 59),Z3937⟩⟩,⟨⟨⟨Z471,(R Z4049 u127 127),Z471,Z471⟩,(R (R Z1313 u25 25) u58 58),(R u106 Z2356 106),Z3417⟩,⟨⟨Z705,Z4144,Z705,Z705⟩,Z1556,(R Z2588 u122 122),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),Z2770,Z3866⟩,⟨(R u85 Z1106 85),Z2016,(R (R (R Z3103 u92 92) u108 108) u123 123),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
