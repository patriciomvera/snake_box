import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2751469 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9664692240) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 110511187435657) (lf 14228414548) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 1712209) (lf 1728691)) (node (node (lf 86321931657349) (lf 1597540) (lf 86321931657349) (lf 86321931657349)) (lf 99517816152213) (lf 1794139) (lf 3293455)) (node (node (lf 828750302635278472) (lf 16643981419) (lf 828750302635278472) (lf 828750302635278472)) (lf 1564735) (lf 8265145767599913156766) (lf 3539287))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 24741763391493) (lf 128106595147913) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 98967321215016) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488437388) (lf 114912858284177) (lf 140754200363192)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 53332555767885) (lf 3309863)) (node (lf 51131384569883) (lf 105015642808479) (lf 141302345474257) (lf 3539303))) (node (node (node (lf 9597689991) (lf 10469859356) (lf 9597689991) (lf 9597689991)) (lf 56628540137479) (lf 1053962173398220994) (lf 110620845065368920025317422)) (node (node (lf 7674566190327676371080) (lf 13087703092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 14430150867) (lf 141304358887647)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280857) (lf 995415378645057692) (lf 3522871)) (node (lf 8117414157133615939732) (lf 1614019) (lf 1612349146718330950) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241161) (lf 5436465167) (lf 13577312605488510992432)) (node (node (lf 15944596496403) (lf 123157516910646) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 117112082825364) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 139653010145376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124085) (lf 140202833862875) (lf 3490121)) (node (lf 122606218076311) (lf 954875284410613892) (lf 1071983720075411622) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (lf 1008894837821505688) (lf 7896134315035445444742) (lf 136905372803241)) (node (node (lf 7379454317793767399558) (lf 1335396) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1532067) (lf 53331750395977) (lf 991317)) (node (node (lf 117108257235077) (lf 16107044931) (lf 117108257235077) (lf 117108257235077)) (lf 846777897163571348) (lf 14832853203) (lf 3375385)) (node (node (lf 50029859676187) (lf 17046683755) (lf 50029859676187) (lf 50029859676187)) (lf 4228309039) (lf 53332690051153) (lf 3375457))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 1044945627757707400) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 116559507521576) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 123709085556937) (lf 17114816731)) (node (node (lf 47830836387863) (lf 136352864600136) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552530086) (lf 53332555702301) (lf 3506473)) (node (lf 10478164998020038557708) (lf 860289795624386718) (lf 1153045214564942032) (lf 3285391))) (node (node (node (lf 10134610055) (lf 10469998620) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 6241755205) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 14430134419) (lf 140203773386943)) (node (node (lf 100615985488019) (lf 14362173526) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 53332690034719) (lf 3408193)) (node (lf 52231030431767) (lf 1613893) (lf 131407277777123) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 10604216350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 7449731087) (lf 141303419363537)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 1080961228892078224) (lf 52232641372183) (lf 3252619)) (node (node (lf 153933305790484) (lf 16107044964) (lf 153933305790484) (lf 153933305790484)) (lf 4094074909) (lf 123710025162911) (lf 3244363)) (node (lf 7010483411371519295630) (lf 47833655336967) (lf 57731273498665) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 303139) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 112710479126669) (lf 1925283) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 62128917192777) (lf 1024053)) (node (node (lf 117110136348821) (lf 1015875) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 14967070875) (lf 3490073)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 193520556818512) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 774711505958748292) (lf 1695949) (lf 1957999)) (node (node (lf 1187857) (lf 11275165736) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 123709085556881) (lf 2089087)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 123709890978005) (lf 3260715)) (node (lf 121508719730843) (lf 175926021685296) (lf 1153045214564843680) (lf 3441009))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 15906513101) (lf 140203773452495)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 7583703085) (lf 6241820693) (lf 1153061708313116862)) (node (node (lf 118208171532423) (lf 14362312790) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 69825498701903) (lf 3522881)) (node (lf 88521357615255) (lf 46734143692805) (lf 131407143526599) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 128104447402121) (lf 14027448463) (lf 8892402629997261095088)) (node (node (lf 46732801155093) (lf 139650191573046) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 88520954929301) (lf 15435915366) (lf 88520954929301) (lf 88520954929301)) (lf 8389107741) (lf 140202699612375) (lf 3178833)) (node (lf 8191210140077751713934) (lf 98531217785703672605851654) (lf 62129454227529) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 10201366552) (lf 1409359877) (lf 1409359877)) (lf 1466531) (lf 114912455614661) (lf 1925347)) (node (node (lf 1171471) (lf 1015843) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 7822230220957885309074) (lf 116561655005256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 170428463505430) (lf 53332555817045) (lf 3359007)) (node (lf 981886983818403986) (lf 69823216672799) (lf 123710025212065) (lf 3359079))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 1794255) (lf 69826572574799)) (node (node (lf 114908697043081) (lf 11275305000) (lf 114908697043081) (lf 114908697043081)) (lf 11745419407) (lf 132506252353681) (lf 210015244501054)) (node (node (lf 100615582834835) (lf 15772319828) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 123709890928797) (lf 3359031)) (node (lf 103914386137229) (lf 21475344432) (lf 6778560549) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 116558836432926) (lf 22541666164743) (lf 22541666164743)) (lf 8486285992611741450374) (lf 14832738445) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 7583703057) (lf 117112149942421) (lf 141304358904033)) (node (node (lf 7895918115861830975622) (lf 15772418144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824091) (lf 69825364418639) (lf 3342663)) (node (lf 122606352326807) (lf 112713432342661) (lf 1071984270166999238) (lf 83572547584016))) (node (node (node (lf 110510650499205) (lf 1597603) (lf 110510650499205) (lf 110510650499205)) (lf 876589) (lf 16040845519) (lf 2056403)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 122060220809366) (lf 3514795)) (node (node (lf 101715631349909) (lf 15436054630) (lf 101715631349909) (lf 101715631349909)) (lf 103915996946589) (lf 122609976598687) (lf 3359063)) (node (lf 88521357598865) (lf 113812943986823) (lf 66528037642281) (lf 9664552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139647641436176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 118211393151111) (lf 136904835915977)) (node (node (lf 110512261243017) (lf 14362632278) (lf 110512261243017) (lf 110512261243017)) (lf 1433763) (lf 53331750412361) (lf 137454121795762)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 6376104027) (lf 3522833)) (node (node (lf 828750302635262088) (lf 16644923512) (lf 828750302635262088) (lf 828750302635262088)) (lf 4228341815) (lf 9371954918371161129118) (lf 3277149))) (node (node (node (lf 11074084997) (lf 10201563160) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 100066832859176) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 132506252353743) (lf 17181909176)) (node (node (lf 47830433718291) (lf 13422649416) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 68725987057749) (lf 3375401)) (node (lf 51131384569877) (lf 140200551833775) (lf 123709890896033) (lf 3309933))) (node (node (node (lf 10134560903) (lf 15771861020) (lf 10134560903) (lf 10134560903)) (lf 88858040197222780681601030) (lf 1679437) (lf 110621361578709332567638062)) (node (node (lf 7674638247921714299016) (lf 109963242962996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 14698586323) (lf 141304358887615)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 1826911) (lf 3277117)) (node (lf 8117414155484147122316) (lf 1630403) (lf 1612349146718330918) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 10604077086) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 29138736029715) (lf 12214632502) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 990909030104334484) (lf 3187075)) (node (node (lf 1253401) (lf 15435874404) (lf 1253401) (lf 1253401)) (lf 4094124061) (lf 123710025195679) (lf 3539273)) (node (lf 105014031999119) (lf 1630279) (lf 1908841) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 1008894837821505680) (lf 8486430125394151096454) (lf 136904835670185)) (node (node (lf 7379454317793767399556) (lf 15435874339) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1053944579064430754) (lf 62127843418185) (lf 991285)) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (lf 828761849185206420) (lf 16846135515) (lf 3408153)) (node (node (lf 10404369013426501148690) (lf 17047576702) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228309023) (lf 1585320401457348688) (lf 3408225))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 1044949476249747592) (lf 110016824881924623630434348)) (node (node (lf 113811198828687) (lf 117659019165736) (lf 113811198828687) (lf 113811198828687)) (lf 4228243471) (lf 132505178579145) (lf 17114816699)) (node (node (lf 30238247673863) (lf 13422788680) (lf 30238247673863) (lf 30238247673863)) (lf 855785096552530070) (lf 68725987057693) (lf 3522857)) (node (lf 86322065875085) (lf 1144019321196298414) (lf 1013431976714698912) (lf 3309935))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 7315496973) (lf 132507192058031)) (node (node (lf 1204243) (lf 12080414772) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 14698569875) (lf 1153061709118554334)) (node (node (lf 118208171532435) (lf 15772336214) (lf 118208171532435) (lf 118208171532435)) (lf 4094124059) (lf 53332690001999) (lf 3440961)) (node (lf 10551816850382935736334) (lf 46734412161093) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 139648580960286) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 14027448519) (lf 141303419347153)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 188022797295686) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 16643981412) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389107765) (lf 140202833862863) (lf 3260747)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 62129454243913) (lf 13087408144)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 319523) (lf 12101532526851584983048) (lf 909419)) (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 53331750363153) (lf 827477)) (node (node (lf 117110136283269) (lf 1597564) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 14698569883) (lf 3522841)) (node (node (lf 102815008776339) (lf 16644014200) (lf 102815008776339) (lf 102815008776339)) (lf 8523341855) (lf 193520556802128) (lf 3514795))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 810740302977712260) (lf 1794253) (lf 69826572574823)) (node (node (lf 44533509398537) (lf 15771959336) (lf 44533509398537) (lf 44533509398537)) (lf 11879702671) (lf 132506252353737) (lf 69826438225983)) (node (node (lf 47832447049751) (lf 14227898452) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974313) (lf 123709890977949) (lf 3309867)) (node (lf 88521223348365) (lf 175926021685296) (lf 1153045214430625952) (lf 3457393))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 14027432077) (lf 140203773452463)) (node (node (lf 10403094675) (lf 12080611380) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 1531274456545656852) (lf 1148555359906676926)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (lf 16845873339) (lf 53332689936415) (lf 3547567)) (node (lf 105014166282395) (lf 55530236715013) (lf 131407143526567) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (lf 128104447385737) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 83418980840616371454885892) (lf 13422362691) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 101715094462613) (lf 15772467302) (lf 101715094462613) (lf 101715094462613)) (lf 68723570745373) (lf 122610245099679) (lf 3244369)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 62129454227497) (lf 123154966773776)))) (node (node (node (node (lf 4630618117) (lf 126454038577176) (lf 4630618117) (lf 4630618117)) (lf 1859747) (lf 128106595147973) (lf 2056427)) (node (node (lf 9961593105863934074886) (lf 1335420) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 101553901283135817486237712) (lf 25233924200)) (node (node (lf 7822230220957885309060) (lf 117661166649416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 170427993604118) (lf 68725987057755) (lf 3490079)) (node (lf 981886983952621714) (lf 105015911309471) (lf 141302345490641) (lf 3424615))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 1925327) (lf 69826572574767)) (node (node (lf 114910844559501) (lf 139649252048936) (lf 114910844559501) (lf 114910844559501)) (lf 16040452263) (lf 8855446076609906966728) (lf 1720444884026638398)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 123709890863261) (lf 3424567)) (node (lf 121508719730829) (lf 21475328048) (lf 13134568226422339960868) (lf 3375481))) (node (node (node (lf 40133852209159) (lf 117658348077086) (lf 40133852209159) (lf 40133852209159)) (lf 1384489) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 109963377180726) (lf 14161240211) (lf 14161240211)) (lf 97318524493969) (lf 121510330671253) (lf 141303956250849)) (node (node (lf 7896026205551489900690) (lf 131956428636256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 16845856923) (lf 69825364418591) (lf 3375433)) (node (lf 105014166282383) (lf 117111478853765) (lf 1071984270166999206) (lf 85771570872336))) (node (node (node (lf 92919001325701) (lf 13422362659) (lf 92919001325701) (lf 92919001325701)) (lf 876591) (lf 14966972559) (lf 2056371)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 118211594469526) (lf 3547567)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916332548252) (lf 140202699579551) (lf 3424599)) (node (lf 123705863954585) (lf 127008023060679) (lf 62129453998121) (lf 15771762704))))) (node (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 127007486173319) (lf 136904835915945)) (node (node (lf 6198790635083801870468) (lf 15033720928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532079) (lf 62128917192783) (lf 1024121)) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (lf 101716973625493) (lf 6376087579) (lf 3277077)) (node (node (lf 1269787) (lf 1015915) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 9371950412022486253726) (lf 3211615))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 1044949476249747652) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 13087604776) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 123709085573265) (lf 16712007864)) (node (node (lf 17044108140551) (lf 15772221512) (lf 17044108140551) (lf 17044108140551)) (lf 101717107859607) (lf 53332555767837) (lf 3424553)) (node (lf 10478020865789331144716) (lf 140200551833759) (lf 141302345474209) (lf 3211631))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 5436448837) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 14295916691) (lf 141304358756543)) (node (node (lf 118207768879239) (lf 14362116182) (lf 118207768879239) (lf 118207768879239)) (lf 833265998702641304) (lf 53332690034775) (lf 3350935)) (node (lf 8117414157133615890572) (lf 1728707) (lf 1612345848116068390) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 131951999451166) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328744) (lf 120960574849172) (lf 3219847)) (node (node (lf 13745439023113) (lf 876644) (lf 13745439023113) (lf 13745439023113)) (lf 8389107771) (lf 123710025162959) (lf 3162443)) (node (lf 122606218043535) (lf 47834058006599) (lf 62129454243941) (lf 98965710602256)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 1008894837687255184) (lf 8486466157489704943750) (lf 1080992019110232232)) (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 62128917192781) (lf 1024101)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 14832853147) (lf 3424537)) (node (node (lf 87421711769747) (lf 136355548954736) (lf 87421711769747) (lf 87421711769747)) (lf 8523341879) (lf 193520556818524) (lf 3440993))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 1044949476249731208) (lf 132507057627309)) (node (node (lf 927837190414786694) (lf 123156577386536) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 114912724066449) (lf 1144052309766652090)) (node (node (lf 47830433718279) (lf 139651399532616) (lf 47830433718279) (lf 47830433718279)) (lf 828762948696850582) (lf 68725718491165) (lf 3195179)) (node (lf 103914386186381) (lf 1144019321196232862) (lf 1153045214564941984) (lf 3342703))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 14027432133) (lf 140203907735759)) (node (node (lf 1543675923) (lf 15772057652) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 1744981) (lf 1153061709118554302)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 69825498701911) (lf 3473729)) (node (lf 10551960982613777399830) (lf 55530505183301) (lf 131407277777095) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 11275624488) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 14966989007) (lf 141303419117745)) (node (node (lf 29138736029701) (lf 136351656640566) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 188022797295638) (lf 3293443)) (node (node (lf 153933305790472) (lf 1015908) (lf 153933305790472) (lf 153933305790472)) (lf 4094009373) (lf 123710025097375) (lf 3293515)) (node (lf 8191210140627843104910) (lf 56630687883271) (lf 62129454243881) (lf 109960827043856)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 12101532530700077023240) (lf 1941739)) (node (node (lf 918820095555379332) (lf 16107462768) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685025453) (lf 62127843385361) (lf 827445)) (node (node (lf 6641530511650192507012) (lf 17046683715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 3326235)) (node (node (lf 837756402579759250) (lf 139654620758136) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705591) (lf 123710025212113) (lf 3539297))) (node (node (node (lf 1006706695) (lf 109961632350236) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 1925325) (lf 62129856897103)) (node (node (lf 10035389090457605750792) (lf 131952670539816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16040468655) (lf 123709085524113) (lf 210015244632158)) (node (node (lf 84023517546408279781031942) (lf 126458065109076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974297) (lf 121510733455517) (lf 3326251)) (node (lf 121506840682645) (lf 21475344444) (lf 1053968771877191842) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6715398561535624495238) (lf 14832738501) (lf 131407143362735)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 7583703081) (lf 121510330785989) (lf 141304358969585)) (node (node (lf 118209782145159) (lf 15033204832) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 69825498701855) (lf 3227975)) (node (lf 122606352326811) (lf 55531042021381) (lf 127008828350631) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 1597475) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 122609976533143) (lf 3449251)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (lf 95509714816837451367415836) (lf 140202699612319) (lf 3391829)) (node (lf 88521357631633) (lf 118211393167559) (lf 66527500738601) (lf 9664495632)))) (node (node (node (node (lf 2483200005) (lf 15771828248) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 110514274869385) (lf 68727060930661)) (node (node (lf 9961593105864873598982) (lf 17046683683) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 123709085573321) (lf 141303956185273)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 53332555816989) (lf 3522847)) (node (lf 1286173) (lf 140200551866551) (lf 123710025113761) (lf 3457383))) (node (node (node (lf 2617434119) (lf 10469802012) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 1794243) (lf 69826438291535)) (node (node (lf 97317584773257) (lf 100067638165556) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 8855378520966094717072) (lf 141304358985951)) (node (node (lf 87421443301511) (lf 136353669906516) (lf 87421443301511) (lf 87421443301511)) (lf 101716973658265) (lf 121510330736797) (lf 3473719)) (node (lf 6936696433977169445004) (lf 1597507) (lf 1892455) (lf 3424633))) (node (node (node (lf 22541666164741) (lf 123155906297886) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 6376005711) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 120960574963908) (lf 141304291786976)) (node (node (lf 7896026202252887867526) (lf 136354475212896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3424585)) (node (lf 87421577519247) (lf 117111747289221) (lf 1044962122311188646) (lf 86871082516496))) (node (node (node (lf 110511187370117) (lf 13423108168) (lf 110511187370117) (lf 110511187370117)) (lf 10994736881380318609442) (lf 16040714383) (lf 1859795)) (node (node (lf 117108525670547) (lf 15033983072) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 122060220711062) (lf 3383707)) (node (node (lf 828750302635278484) (lf 16107044971) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916332482716) (lf 140202699514015) (lf 3473751)) (node (lf 123705863954577) (lf 118210990497927) (lf 66527500509225) (lf 131951059927056))))) (node (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (lf 725166411895472272) (lf 127008023044231) (lf 136905372803273)) (node (node (lf 7379454317793297612932) (lf 819235) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925295) (lf 53331750412305) (lf 991333)) (node (node (lf 99516071190661) (lf 1597547) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163571364) (lf 14967087323) (lf 3277079)) (node (node (lf 32437673631771) (lf 1925244) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 1843297) (lf 3318163))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 109962437656616) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 132505178595473) (lf 140754200363192)) (node (node (lf 30238650343447) (lf 131954818023496) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 68725987057741) (lf 3457321)) (node (lf 10478164998020038606868) (lf 140200551768223) (lf 141302345375905) (lf 3244399))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 6241787981) (lf 140203907735783)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 14698602707) (lf 140204578824415)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628641944) (lf 69825498701915) (lf 3375425)) (node (lf 1302559) (lf 1859779) (lf 13208364209916567142438) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 136350046027806) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 7449862223) (lf 132507192074449)) (node (node (lf 15944596496389) (lf 12214689846) (lf 15944596496389) (lf 15944596496389)) (lf 1080961229026295952) (lf 1761367) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 1925220) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094074925) (lf 140202833862871) (lf 3195211)) (node (lf 122608365592727) (lf 56630687899719) (lf 57731273498697) (lf 100065222246416)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 95118293082253) (lf 1335403) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 53331750395921) (lf 1024085)) (node (node (lf 117108525670533) (lf 16644595832) (lf 117108525670533) (lf 117108525670533)) (lf 846777897163456660) (lf 16846151899) (lf 3473689)) (node (node (lf 102815008792731) (lf 16107143280) (lf 102815008792731) (lf 102815008792731)) (lf 4228243487) (lf 1585320401457348688) (lf 3473761))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 810742502202319010) (lf 12175328519692063703106) (lf 130307833036972)) (node (node (lf 927837191354310790) (lf 11275108392) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552431766) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 121506572230797) (lf 4228358193) (lf 9445746397716005126304) (lf 3375473))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 14832771277) (lf 140203907735727)) (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (lf 3288702993) (lf 51132995510293) (lf 1153061709118423230)) (node (node (lf 100615985488007) (lf 136353804124246) (lf 100615985488007) (lf 100615985488007)) (lf 12685107379) (lf 53332690001951) (lf 3506497)) (node (lf 10551960982613777367054) (lf 55531042054213) (lf 128108608413863) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 12080930868) (lf 110510650499207) (lf 110510650499207)) (lf 101716705222823) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 46730922074117) (lf 12214829110) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 188022327394326) (lf 3318163)) (node (node (lf 153933305774088) (lf 17046683748) (lf 153933305774088) (lf 153933305774088)) (lf 8389107757) (lf 140202833862815) (lf 3342667)) (node (lf 8191210140627843072142) (lf 98530627489893313900199942) (lf 57731273269289) (lf 116557896908816)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 12101532530700077006856) (lf 1958123)) (node (node (lf 918828892453707908) (lf 16644333688) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 62128917192721) (lf 696373)) (node (node (lf 7822122132367603810436) (lf 17047249022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 170428463505446) (lf 1810525) (lf 3391773)) (node (node (lf 981886983952629915) (lf 17046683772) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672815) (lf 141302345490653) (lf 3539301))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1695939) (lf 62129856897071)) (node (node (lf 97316510998665) (lf 136350717116456) (lf 97316510998665) (lf 97316510998665)) (lf 12819226791) (lf 132505178546321) (lf 210015244632126)) (node (node (lf 87421443301523) (lf 14227955796) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 123709890928845) (lf 3391797)) (node (lf 121508719763613) (lf 175926021685296) (lf 59930162274341) (lf 3539313))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (lf 8486322024707362447522) (lf 13758931085) (lf 140203773255855)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 62125695639569) (lf 121510330785941) (lf 141304358969569)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845889723) (lf 69825364451415) (lf 3293511)) (node (lf 105014166282391) (lf 117111747322053) (lf 131407143297191) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 1335363) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 13893165199) (lf 2056419)) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (lf 6863008549520194945170) (lf 122060220809414) (lf 3482023)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 103916399665309) (lf 140202699579599) (lf 3539285)) (node (lf 123705863954589) (lf 127007486189767) (lf 57731139051561) (lf 126453501706256)))) (node (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (lf 29140078370853) (lf 128107132035271) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 132505178595529) (lf 17181909224)) (node (node (lf 17044108140563) (lf 13422592072) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957927) (lf 68725718605853) (lf 3227943)) (node (lf 33537051025429) (lf 140200551866527) (lf 141302345490593) (lf 3506535))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 30239724199943) (lf 1925339) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 12080144436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 8855446076609906966672) (lf 141304358985919)) (node (node (lf 100615985504407) (lf 14228095060) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280873) (lf 1008927827197264028) (lf 3506487)) (node (lf 8117288054694580748428) (lf 581699) (lf 61029808136231) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 10604019742) (lf 40133852209157) (lf 40133852209157)) (lf 57727649128487) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 120960574963860) (lf 141303889133792)) (node (node (lf 7896026205551489900678) (lf 15033401440) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1548349) (lf 123710025195735) (lf 3457353)) (node (lf 105014032031895) (lf 918844288368394372) (lf 1071984270166769830) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 14227767331) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 117110136283283) (lf 819267) (lf 117110136283283) (lf 117110136283283)) (lf 101716973740181) (lf 999917328870719638) (lf 3178761)) (node (node (lf 828746454143238280) (lf 16108052592) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915929829532) (lf 9371954918371161194702) (lf 3490135)) (node (lf 88521223381137) (lf 127007083520135) (lf 136905372803303) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa4ccc38b0769 0x1514217499b87ce 0x26762c9858d091a 0x267e0358075002d) (w 0x1c344d0c7bf0f19 0x8b41bc830e9347 0xbac195422d821a 0x434115830e934b)) (q (w 0x26a61cc86b8934f 0x15b40f7805108fd 0xa1415882b50336 0x1cc03e80169357) (w 0x1bf43bc84f0935b 0x153c4d7c16d0e12 0x26ce2a784f09363 0x1de24dac57709ed))) (q (q (w 0x26e63ad89b78f9e 0xf9c2f7841309e2 0x1bdc3ce85c49377 0x1f3c39c46f78efa) (w 0xc644dfc709137b 0x270e2aa89a89383 0x1e2c4e2c7cb0f91 0x16402e8002938f)) (q (w 0x272e16080ac9393 0x5a24e6c67f0bb5 0x18cc35b49cf825e 0x274e33c86ca93a3) (w 0x13b44eac9b70e11 0x1ae24ecc16d13af 0x276e3bd86f50fa2 0x137c01680fd002d)))) (q (q (q (w 0x4cc18c49dd89ba 0x27860a084f893bf 0x13b24f1c7cf0f99 0x4cc2ad89e593b6) (w 0x15941fa84fc93cf 0x44c1ed84e093d3 0x26ca4f6c67913d7 0xcfc35249b38252)) (q (w 0x1c5e3e5871693df 0x1a9a4f8c10b09bd 0x1f2c3a449f38c16 0x27de3e3876693eb) (w 0x1f344fcc7cf0f11 0x22da4fec59113f7 0x1df245bc33d0682 0xcaa3bec79d0f6a))) (q (q (w 0x1f2c3ba49ff874a 0x1de2500c78b0eeb 0x28162758a0393f2 0x1d3c503c7930f21) (w 0x282e4fa87369413 0x13e2506c3fb09f5 0x1be43ea4a0f8ad2 0x284e1eb84dc9423)) (q (w 0x22dc450834311a1 0x22de1fe84fc9143 0xe3435c48d18af6 0x285e19f89f2942b) (w 0x1d1a50cc7cf0e8d 0xee418b8a1b937a 0x287e0f981e8943b 0x20da510c6070d4d))))) (q (q (q (q (w 0x1392416c82d0216 0x1ce418b4a2387ae 0x289e25985b2944b 0x1e64514c7cf0f5d) (w 0x1a92516c6631457 0x42c4694a2f8c16 0x1e242c84a31927e 0x1ccc3c3876c9467)) (q (w 0xa2a51ac27d085e 0xc2251bc6170c9e 0x28ee07f8a3985de 0x5a51ec0ff002d) (w 0x1bcc39a4a3f87fa 0x130426f473584fa 0x27862bd89e09483 0x20b408181051189))) (q (q (w 0x14d429e8440905b 0x164450483b89487 0x10a4226842a948b 0x2926149828a948f) (w 0x243e44b890f002d 0x13ea500ca010b25 0xe741454a4b87fa 0x286650c87cc949b)) (q (w 0x282c1dd4a4f8772 0x28fe1e18a3e9417 0x1ef63a587bf0f79 0xcb2528c7cf0f31) (w 0x1ccc13e4a538d02 0x1f3651487cc94ab 0x11542204a298d6e 0x28644e84a578a0e)))) (q (q (q (w 0x51409d801694b3 0x864196887294b7 0xfdc48d4a5d842e 0x286c1da4a5f8802) (w 0x298e346891e94c3 0x1a5448f4a659256 0x277652189dc94cf 0xbf251ec1131479)) (q (w 0x282e11282d51416 0x2512521c68d1255 0x29ae4638a698d2a 0xdf421680230619) (w 0x5c1eb84e5089e 0x1a0426184c50882 0x29be285868294db 0xf5c00b844105de))) (q (q (w 0x29b427084df07b6 0x9fc1428a6d947a 0x29ac19f833704aa 0x1a944a58217033a) (w 0xf5c08784e494e3 0x131422080170a7a 0x29c441c89dd0986 0x29ce29e8a2294e3)) (q (w 0x139253ac4c30882 0x26b41eb842d089e 0x29de26184c50882 0x29e631786710db9) (w 0x141c2858a7b8da6 0x137c1eb84190882 0x29de1e18a7709c2 0x29f608480f9002d)))))) (q (q (q (q (q (w 0x5ea53bc3c314ee 0x142c29f4a7f8102 0x138426f89dd07ba 0x138452b84de9503) (w 0x267a53eca7d14af 0xf7453c499f831a 0x44c54084e10da6 0xf0c27a814b002e)) (q (w 0x286c18a44f58982 0x29e63468818862b 0x29f427c4a839046 0x19e43694a858982) (w 0x5cc5408a5a950f 0xcdc40741738982 0xd0445e4a5b901a 0x208a45eca5b0676))) (q (q (w 0x1bf45124a5b8d22 0x2a061c68a1c944b 0x5a544c38d062d 0xc5a07ac10101ea) (w 0x2032530c38d14c2 0x27d43e4480d94b6 0x40608081828f93 0x27d639287bf0e95)) (q (w 0x11cc545c5110afd 0x29da546c1ef03d2 0x173c029821707ee 0x44453a4a778bae) (w 0x9fc1428a6d13ba 0xda45304a6d84aa 0xcfc19b8a6c94eb 0x5a536c6a5042e)))) (q (q (q (w 0x137c27c802d01a2 0x1304285850f09ba 0x2a4610e8266951f 0x1cfc37c877f09d5) (w 0x2a4e1c6854d062e 0x1f4454ac7bf0ef5 0xee254cc4eb152f 0x1efc3ae4a9b8726)) (q (w 0x105454fc78d153b 0x1cea551c5911543 0xc5c552c7d10f7e 0x1943ec4aa78d72) (w 0x2aae3dc86e69553 0x1c92556c0030e5e 0x2aac3b44aaf8f7e 0x1ce2555c42f0006))) (q (q (w 0x1ce418d49f993f2 0xbac1854ab18dfa 0x2ad62a684ea9567 0x2ade40a86931031) (w 0xee2512ca250eb5 0x27ec35c4ab9871a 0x7ac1aa83aa9577 0x1bcc3784abd83de)) (q (w 0x1bce17780dc8de3 0xc241cd82990515 0x2afe17589a50616 0x1a0a560c0fb002d) (w 0x190435b4ac385e2 0x154439d86f50fa2 0x1dfa562caa7062e 0x3ec51c4ac78f26))))) (q (q (q (q (w 0x269e4d380171473 0x1a7a178c2f10515 0xe645534ac98b9e 0x1cfc18b4acb8aaa) (w 0x163218bc77f0df2 0x18744754a05940a 0x12442c94acd91c6 0x19d414b866e959f)) (q (w 0x2b46501858c852f 0x7d406349b39366 0x1be439f831a95a7 0xb541dc4ad58efe) (w 0x19bc14b862e95af 0xabc1378254852f 0x19be355828a84df 0x1be439482d504d5))) (q (q (w 0x17ec24884150ec2 0x26c256dc06715b3 0x1e4c3b049b18252 0x1c4a56fc72915bb) (w 0x2b860b787138df6 0xa571c11d02d9 0x2512572c6e90dce 0x17dc2094ae78c3a)) (q (w 0x249c1c68ad695d3 0x5b256bc8a711b6 0x19c5744aeb80c2 0x2bb639a87ac95d3) (w 0x85c12782f10655 0x2bc6175830695df 0x9ac2c989a10e49 0x1cae37d872a9343)))) (q (q (q (w 0x10523a0c6fb0e81 0x19c579c4910bf6 0xf541e8891e95eb 0xf56556827c87a3) (w 0x164a556c3371565 0x1cbc13e4ab3953e 0x2bde03384128e5f 0x10ba57cc5f712d1)) (q (w 0xddc14547698ed2 0x1ed43d94afb86f2 0x199457ec78f0f67 0x1a4c4b64aff8b26) (w 0x2c0e36a898e9603 0x1a4c4b74b05932e 0x2c260c88514960f 0x5ba585c6a90aea))) (q (q (w 0x1f2c3854b0d80ae 0x1a4c4b447378e6e 0x199437d87b68f97 0xac18446fb8ea2) (w 0x21e0118086961f 0x2a22588c2990611 0x2c5637e8b138e72 0x1ed43af4b178e12)) (q (w 0xbda58cc70f0ebf 0x1a4c3fa40d981b2 0x2c6e58c816e85ef 0x134a58ec5cf0d49) (w 0xcdc5784a019402 0x2c863a583b8963f 0x2bce0338b1b15e5 0x272258dc9a30b25))))))) (q (q (q (q (q (q (w 0x2692373c6e90dce 0x49c18e46e9866e 0x2c5e58b816e9393 0xc74591c9bf02d9) (w 0x2c9e3ba870a964b 0xa589c2351625 0x25b2370c6e30dc2 0x269a371c92b079e)) (q (w 0x1a5c46949a7867e 0x2cae1cc89c89653 0x13ba596c68f1601 0x2cbe0978ad595aa) (w 0x2c7c184802b1581 0x2b06175833715f6 0x173c598c3370d49 0x1c9e3da87269667))) (q (q (w 0x9961328b358e1e 0x4bc4e789d509dd 0x2ce608e84f0966f 0x19ba4d9c54f1365) (w 0x93c560466f8c36 0x4ac0b64ac1842e 0x2cf60c884409677 0x1d2c59fc7bf0e19)) (q (w 0xee45a1c1691683 0x47406f8168968b 0x2d261c5831c968f 0x2b462a68ad11569) (w 0xc72137c21704dd 0x4a44294b4b8702 0x19041c38aec969b 0xab635a86b9055a)))) (q (q (q (w 0x246a576c69510bd 0x22ac56d8a5f14e2 0xf8c1e1894b129a 0x173c0298235042e) (w 0x130427c494b8baa 0xf0c1fb8a6c94bf 0x29b62ea85cf00a6 0x27ba538cb3104a9)) (q (w 0x1f4450a4b4f8b9e 0x1f8a3bdc77b0dea 0x2d24031884f15a6 0x1be4384873f02da) (w 0x4bc3bc877f0dfa 0x1dec278477f89de 0x1e242c64ad38a9a 0x14fc043877e96a3))) (q (q (w 0x19e433d84df061a 0x11ac23988bb0da6 0x4bc54984310872 0xf8c1e188ab0812) (w 0x22ea3bfc8a70b0e 0x110428586d314c2 0x1384415845506e2 0x13044ee8a5709be)) (q (w 0x8d410b83c30802 0x2d4e45985d700a6 0x6c44d981ed109d 0x19e426f8517036e) (w 0x11cc1be88bb0da6 0x22ac204877f1526 0xa1415c82b716a6 0x95413788a304fe))))) (q (q (q (q (w 0x22cc5368b1d066e 0x175c11a83e31172 0x85c0298a3d1506 0x215a3bfcb4f0786) (w 0x26cc0f6886515b6 0x137c28b81b70362 0x1ab436886d51296 0x175c11a83e30cf2)) (q (w 0x102423984391506 0x1a7a459c0530786 0x1b4c31786710dba 0x175c2e7837d1166) (w 0x161c5a78217147a 0xae4142827f0efe 0x11ac21882af056e 0x29b41e1840908e6))) (q (q (w 0x29ea459c053050e 0x1de4277494b8cf6 0x13044ee837c94f7 0x85c1e188b30802) (w 0xa1c142827f00a6 0x164c24084f49167 0x1bd4177878d02ae 0x5b4285870d0d06)) (q (w 0x145c22a811d0882 0x137c27084f900ce 0x1a7c2608a5714ca 0x175c2e785870802) (w 0x14c51e8a830baa 0x9fc3bf83c3042e 0x29b412782af056e 0xbc00b44f5850e)))) (q (q (q (w 0x139434084c5061a 0x1b7237aca3d09be 0x18bc33c86710da6 0xc34118802f09c2) (w 0x175c2e7869f1296 0x161c5a78217147a 0x22cc15782b704fe 0x1024239846b0862)) (q (w 0xa1c53683c309ea 0x2d040b644f580a6 0x29c23bfc3bb0e1b 0x14c10b8b4f09ea) (w 0x47427744f58b9e 0x1de419b82eb13fe 0xdc41dd87470dfa 0x23740978a7a8ef3))) (q (q (w 0x16342a689410ef2 0x1d3c37e86f90f22 0x21641b883bb0e8e 0x250237cc52b1366) (w 0xb5449d86d515a2 0x24ca37cc52b0df2 0x298446e47798d1a 0x24ec36a89411666)) (q (w 0x24bc1fd891915b6 0x2b2411a83e30df2 0x13d449f83711506 0x11744ce46f9965a) (w 0x1bf43c485930b1a 0x22a222ec12f14f6 0x13d42e786f913de 0x2bec4d346f9965a)))))) (q (q (q (q (q (w 0x9f2125c2170496 0x1ccc1dd836f06ca 0x1db437e86ef0e8e 0x24bc097845d14f6) (w 0x2b6c16a891907f6 0x24dc47b887f07c6 0x1b943d28ac488bb 0xdbc1b2827d0e5a)) (q (w 0x1b544a0838d14c2 0x8d42de845d1276 0x24fc564893710fe 0x2cf222eca83165a) (w 0x7d40e281c10122 0xb4c372c8590fde 0xee409380df06be 0x1d1c0b6816f076a))) (q (q (w 0x19c58986fd0e12 0x24bc1fd84011232 0x1b544a08a93071a 0x2a0c564823507c6) (w 0x954151845d0a2e 0x237412588a9042e 0x24e437c88371582 0x13d459683c300a6)) (q (w 0xe2c1af86e48ddf 0xee41dd806101be 0x1c243a3816d02d2 0x24bc0978a7b0dfa) (w 0xb5448c83fb07ee 0x145c377893b15b6 0x22a412a82a308ba 0x20dc56088dd0496)))) (q (q (q (w 0x85c1f183c30df2 0x24e45418053046a 0x702125cb2d09ea 0x150c27c445d831a) (w 0x13c4501859089eb 0x1bbe58c816c8dcb 0x15fa37cc69512d9 0x1bf623986bd0a1e)) (q (w 0x1cce455854d1175 0x22ce26282f30d05 0x3f44a5c18d01b9 0x37c5708794933b) (w 0x1a3446549a78b1a 0x26ce348824b1197 0x26cc4eec6f911a5 0xd04469424b8496))) (q (q (w 0x26ce12585cf0d4a 0x2fc06380910975 0x28242c949ef83fe 0x295e24886e49413) (w 0x2c72538c697127d 0x2b62560c24b0676 0xcec3524ac580ca 0x2fc22984ba95a3)) (q (w 0x1f3c3914adb818e 0x279a589c73915c3 0xd0c35249e78732 0x2cce0c881c0963b) (w 0x5040f4899f02f5 0x164422f8640933f 0x267c43485550d76 0x9f439687c70f4a))))) (q (q (q (q (w 0xb4c16683611002 0x85c07a83b914c2 0x261444c80530786 0xf8c5498951071a) (w 0x1ce43e787890e8e 0x2a2439d87bf0fa2 0xb4c400473b846a 0x212439d81ff0772)) (q (w 0xa8c15c82b714ea 0x1d1c1a182551172 0x197439c87cf0d4a 0x1ac436e838d1512) (w 0x161c0298217046a 0xe2c50e42a391de 0x7cc400886905b2 0x27bc400473983fe))) (q (q (w 0xae456c805700ca 0xd0c13782551172 0xfec200892b0d4a 0x14c1f18217046a) (w 0x265c36a8b050b0e 0x16f42e7824b0546 0x7a239dc9b31582 0x5ec43489ad031a)) (q (w 0x8d456a811d0266 0xf0c02980f507c6 0x31c40040f5842e 0x2b64562846b00ae) (w 0xadc07a892b0812 0x9bc12a88b90572 0x85c11a86a50686 0x2c1402983c307c6)))) (q (q (q (w 0x16f42e7824b0546 0x25444d98ac111de 0x23bc11a87390e76 0x26cc56082a3160a) (w 0x3d62de85cf0496 0x95426f82b7150d 0x24fc352834302f2 0x10e4239853f0d2e)) (q (w 0xf0c10b84090862 0x29c239cc58700a6 0x95413f82b714ee 0x1ce4352834304de) (w 0x161c2eb8053042e 0xa8c07a8997130e 0x173c12589b31582 0x2a1453847398b7a))) (q (q (w 0x1ce420086a502ee 0x261c02983c3042e 0x1ce62e7824b1366 0x2b1402b8adb1001) (w 0x95445c82b915b2 0x24ac352834304de 0x85c11a83fb0802 0x2c142c3805307c6)) (q (w 0x92c15189970daa 0x26cc56085bd0b9e 0x36c341473b8e72 0x1bf42ba80d90332) (w 0x4cc43481ef03d2 0x1d1c3e78a7b023a 0xae415b82d50776 0x85c12a88b9050a)))))))) (q (q (q (q (q (q (q (w 0x2544477805307c6 0xda439c873b163a 0x265c58280f51092 0x17542e785bd0546) (w 0x26cc17c824b0b0e 0x3662e7869f1582 0x1ae206dc0d303d5 0x1a4406c40f58726)) (q (w 0xf0c2008a848547 0xd6c1ac86828bab 0x10bc4fb878486b3 0x2b615c80ac8dfb) (w 0xeea39cc0830305 0x164c3c887930e9e 0x1e1616983ba8e77 0x175453e81730da5))) (q (q (w 0xd0c12a8287056e 0x85c35284c10676 0x175c2e780530786 0x5ce200824b0b0e) (w 0x2142143c3410d49 0x22f446a81411596 0x231435281730baa 0x8d414388cd0d1e)) (q (w 0x58c2e78053042e 0x5ce15180d90496 0x7fc04b802909c1 0x19e406380c302f2) (w 0x2b6436987e500ae 0x10c4239846b158a 0x8d453b84091186 0x175c02983c307c6)))) (q (q (q (w 0x231204bc8cd0b0e 0x1b5446780970d1e 0xae415b8a9311aa 0x9bc463825504fe) (w 0x22f41a083431142 0x1a6410b82350676 0x92c0b1805307c6 0x1a940b982a301b2)) (q (w 0xa641be40978b9e 0xdec140837e81b3 0x1ad43e6866082e7 0x92e2a68a1482f3) (w 0x25e2e780970d3d 0x232214ccb2f1285 0xc541dc42a38d22 0xdee348895e862b))) (q (q (w 0xcdc350437f9192 0x175e34889968bab 0xdc437a85391095 0x1efc3a583bb06be) (w 0x19c2fd826b0e4a 0x85c11a8a6d125a 0x265c4c580530786 0x22ec16a8287104a)) (q (w 0x23542e786a5067e 0x258436d89910bae 0x25022ebcac9012e 0x2cda2ebc5d7160e) (w 0x1a3c49846f581d6 0x173c143837e8e4b 0x2b242eb86d7012e 0x175c36b837e8f23))))) (q (q (q (q (w 0x173c59880971592 0x1f965a183ba86ff 0x2b242eb86d706f5 0xf8c14c4851812e) (w 0xdfc4708791102e 0x2b242eb86d7046a 0x13042704299812e 0xf3c4988a3d06ff)) (q (w 0x1d8420983c912aa 0x17ec13587290f26 0xa641fd891d00ce 0x205c16a83c307c6) (w 0x8d436a895b0f22 0x21444648053042e 0x25c56485d70dae 0x1ca61b883ba8533))) (q (q (w 0x1b5c14c8b4f1159 0xa8c04b8ac90bae 0x2b242eb86d712be 0x156c07a4299812e) (w 0xcec09f832a81eb 0x49c59189c88547 0x9ac59a816e8baf 0x9aa3b0c0670bf6)) (q (w 0x28a4330479180ce 0x214605581ec902f 0x30a450c6330d69 0x62451a48c3896a) (w 0x1f343314187830e 0x1f363df87d08313 0x23163888a110d71 0x17fc463c6db0d41)))) (q (q (q (w 0x9fc14083ac9193 0x1c0028158919b 0x24c6329828a91ab 0x13da4cfc34d06f9) (w 0x2c3c58f49ad8aca 0x157c27b49b385d6 0x132427d49c9898e 0x1843f649ef829a)) (q (w 0x15bc36749f780ce 0xbb411883069423 0x14c1964a1d8502 0x11d432d4a2980a2) (w 0x29b630186a4947b 0x19843d8c7bf0f61 0xadc12c4a758f36 0x29de3408a530656))) (q (q (w 0x60253aca750b85 0x187453a4a7b808a 0x8c1854a7d8c66 0x26a2542c1070306) (w 0x1f343cd4a878ab6 0x1e763da879c8f9b 0x16c23dac4a30b61 0x16ca560c4a30aca)) (q (w 0x2b843cc4ac58a76 0x40603e81008f33 0x25444cb855b10d1 0x13ec2e7832c9593) (w 0x604010817c9597 0xc241a680d895ab 0x1ec43ae40d98616 0x1ec605182c28ebb)))))) (q (q (q (q (q (w 0xd7256dc24f0651 0x2a5c2764ae1831e 0x29261588a48952f 0x1382587c0470bb9) (w 0x19fc1834b238216 0x2cde2608b22965f 0x13f2378c6f10005 0x159c27e4b3d8abe)) (q (w 0x2d3e129832c9687 0x29325a9c34d0759 0xa141be4a4d8746 0x269415b832c96ab) (w 0x286435d4b5785d6 0x26945ab8b529433 0x2d6e1ff842a96b3 0x13e2588cb110615))) (q (q (w 0x140b04b5d8ace 0xb4c3fe4161800e 0x16940c14b5f85aa 0x1d463a9875096c3) (w 0xeda5b1c7d7076e 0x125433243b78726 0x2d9e1f385c496cb 0x2da62ad8a9701e9)) (q (w 0x2d625b5c29305c9 0xbac1848b57157e 0x2dbe052847e96db 0x263a5b8c2310615) (w 0x2fa5b9c80105ae 0x56a5bac0450096 0x45a0adc15f001a 0xca20afc00d000a)))) (q (q (q (w 0x1efc3cd4b77809e 0x1efe01284e08f37 0x2d8e1c98b6301e9 0x20ba38ec7530e39) (w 0x19ba5bcc8ef06e2 0x2dee36886cf0c9e 0x2df64bc8371107d 0x2dfe49583711069)) (q (w 0x3d607a8393149d 0x293e175813f13fd 0x2e06434813311dd 0x19bc145839f0d9d) (w 0x9c14d82309707 0x11f623e89ca970b 0x2e12056c04b0159 0x85c12b49cb842a))) (q (q (w 0x1ab630d86ac84af 0x1962206c3c30819 0xf0c20546598c2e 0x16d61e385b48817) (w 0xf82204c3c30811 0xf041ef43e18782 0x95610b825487bf 0x196a12cc21704b1)) (q (w 0x1854317465b8c2e 0x8c610a82308c2b 0x8ba119c2150465 0xcd4527422f842a) (w 0x292610a8a488c5f 0x288251ec6171479 0x18443154a218db6 0x90e10982428c57))))) (q (q (q (q (w 0x912123c213048d 0xefc1f742458426 0xfce1df83f287df 0x190a1f8c3bf07e1) (w 0x184c32246438c26 0x190630986408c8b 0x26ca468c15111a1 0x179c5b349b3866e)) (q (w 0x2d260998b48949f 0x29f250ec2891439 0x10f45474a7d8bca 0xace15989aa951f) (w 0xa4d5cb57157d 0x1bac00146ed8dda 0x1bae396827c8007 0x10ba13ec73104f9))) (q (q (w 0x1d9c217472d8eca 0x1d963b5842e8e63 0x10ba3b3c76d085d 0x1f3c38c442f8ede) (w 0x1c463c987108e33 0x1c0a38dc7930e35 0x1f1439647038ea6 0x1bae3e386ea8e5b)) (q (w 0x1c7a398c7c70e61 0x1ee43aa471f8f72 0xe3d480028ea7 0x1d9213ec7a904f9) (w 0x1e1c38047558f52 0x1d5e3c387568e03 0x1d9a376c7870dd9 0x1d1438a47658f0e)))) (q (q (q (w 0x10de21b80168e2b 0x5a1e2c3c5002d 0x21d400b43c18782 0x1d9e48380168e8b) (w 0x5a1dec3bd002d 0xf1c00b43c38786 0x10f621e8016878f 0x5a3b5c8a5002d)) (q (w 0x23d400b476d9202 0x1e1e47c80168edf 0x5a3c9c913002d 0x242c00b47a9922e) (w 0x1f1647d80168f73 0x5a3e3c8d9002d 0x204400b47cf920a 0x21d647e80169023))) (q (q (w 0x5a452c8c1002d 0x20cc00b47eb8fd6 0x5600a8440802f 0x1102419c8790881) (w 0x44220400b8016 0x110644888328023 0x1d122dac21b0b69 0x223c3b3420f841e)) (q (w 0xef643b83bc8e8b 0x1daa1e3c21b078d 0x22243b6476790da 0x1db643e876e8ed7) (w 0x1e4a3b7c8810f0d 0x227c3d447879136 0x1ea644a87b88f27 0x1f1a3dcc8830f89))))))) (q (q (q (q (q (q (w 0x22343e747c590e6 0x1f3e40488108f8f 0x2292408c88510e9 0x1f843f5483390de) (w 0x5e41480168fc3 0xaca3f5caef065d 0x286c1d842b3801a 0x2122414c38b13be)) (q (w 0x8c2436c36906d6 0x21be1858b110046 0x2c0088015121d 0x4e41e048759306) (w 0xe2c4ef48778286 0x223e3a0831890f3 0x15ac00848918fae 0xdf418448a58ac2))) (q (q (w 0x230633d86ab1622 0xed246cca4d0655 0x18745b247bd8f7a 0x1a1c49948f585b2) (w 0xe2c47846898d12 0x8ac18548f98726 0x25b247ec2eb11f7 0x241634289018d0e)) (q (w 0x241e2b584a30b51 0x236a485c4c50781 0x20a2487c8570716 0x47427d482986d2) (w 0xac415e80be9227 0xc1e0158306857b 0x105a48bca1d05da 0x148c56749838922)))) (q (q (q (w 0x5bc59384d2943b 0x2ace5598416957f 0x2bbe30f848d15fd 0x99a593c68d12a1) (w 0x245c1844b65846a 0x4845724b6785da 0x2e1e11e85c2970b 0x88c52a4b898c66)) (q (w 0xe5c189839504ce 0xe5e2a386b8872b 0x2e2e242848d085d 0x19942a8861f085d) (w 0xe541cb8b8b0b22 0x16409086f10dda 0xe560b7816900ba 0x16325c6c0e702dd))) (q (q (w 0xbb45704b8f8a92 0x5b4189826a95c3 0x198c35985908627 0x2e4616a83ba8d67) (w 0x19825c9c6891279 0x99a5cac6110c26 0x372108c2130422 0xbbc133c4c90296)) (q (w 0xc4a5cbc0fb031a 0x1aca189c72b0e26 0x1c1a359c7950f6e 0x39401e81350006) (w 0x5bc0b6826b01de 0xf639582110e26 0x3bc072812b0de1 0x5a209ac16f02da))))) (q (q (q (q (w 0x1bc2383c12101ca 0x4d45ccc05d00b2 0x154421741358e0e 0x2e2c2c985910a42) (w 0x16325cdc1350e0f 0x151c1cb89fb93f6 0x18e421743978a32 0x1ecc33286630c3e)) (q (w 0x4d45cd8b8b0f1e 0x2e7e0908318973b 0x9ac113823b0de2 0x2e665cf8b9904da) (w 0x26f43c687070e4e 0x2e74384870f167e 0x17e42f9896a8e0f 0x2e862a3858c8bf3))) (q (q (w 0x14645c74ba38a32 0x39408f81688a33 0x1d2c59f8b9c823f 0x9f43a14b9d872e) (w 0x1484577427d86ea 0xe001870486eb 0x2e2c382c51d1741 0x1741ca80e10de2)) (q (w 0xbc1ef474380b2 0x2e8608884de95df 0x48609080e102d1 0xe2418986e70e5d) (w 0xeec1b683b90706 0x48439582110ea2 0x8f42e242118e26 0xe642aa86ba8dcf)))) (q (q (q (w 0x1d043958b98974b 0x5b40958ae4974f 0x4841ca874301ce 0x1da45cc873f0e22) (w 0x2e9c3eb848d090a 0x26d2090c7051716 0x1d7420b439587ea 0x1d0e08984de8e0b)) (q (w 0x2e223aec0e10dd9 0x1702516c633145a 0x16dc3324b998c66 0x124420b85b784da) (w 0x1d441dd4ba980ce 0x28d25d5c69b0f86 0xf3c20b4bad8a42 0x443c94baf80ce))) (q (q (w 0x3224c5c98b0016 0x5b25d8c08d00f2 0x2e12092c059024a 0x19c0b6412b8256) (w 0x20d41fd883e970b 0x137c5a384f89767 0x164c2c885170a86 0x49c18c4b478982)) (q (w 0x22de0a888b6976b 0x24fa5dbc9e30d71 0x1a3444c4bb98ef2 0x119c2c84bbb910e) (w 0x2e545c5842f0cc6 0x115c01483de977b 0x2efe08881c509c6 0x13f2525c1511495)))))) (q (q (q (q (q (w 0x1a344b54bc18af2 0x24145e2c9931787 0x126c3968770978f 0x1cb61fd84f68937) (w 0x3ca3b8c3a10f61 0x3bc0b740038006 0x33437840f380ba 0x98c113816f02da)) (q (w 0x265c2bd886884c7 0x394070852e8f63 0x1da43aa8ae50f06 0x14be30986b481cb) (w 0xed23aac3a510d1 0x117c35a478386be 0x2e825e4c5510b22 0x23dc4188bcb8982))) (q (q (w 0x2f3624184149063 0x1642066c0cd0005 0xbc1e0446188c2 0x21645e58826979f) (w 0x2f4e52088dc97a3 0x2f561b283850769 0x1daa59dc0591675 0x2f5e00580150022)) (q (w 0x1b3c36986470dbd 0x89c02e826c8dbf 0x2f6e2608a0c97b3 0x20bc46e811117a5) (w 0x212c5e5894097a7 0x2f7608987869097 0x1c9c1354bdf927e 0x9b25f1c70f17c3)))) (q (q (q (w 0x2f3a5f2c16f166a 0x150c27e4bcf842a 0x49c18d4be7823a 0x138422a853e97d3) (w 0x2fb60a8876a97d7 0x25b25f7c0150785 0x47c5554bf18d0a 0x2aae0798519024a)) (q (w 0x10aa5f9c00b0ed5 0xdbc1ea4bf58902 0x3cc092811f071e 0x1c4c1dc83bb17aa) (w 0x148c2c687950ea2 0xf564d1816c824b 0x13ec2a1811d0b1a 0xb3452a4bf789ee))) (q (q (w 0x2a7c20b4bf9858e 0x2edc3a34a9f8b22 0xee44fa826a97f7 0x2ffe11b838917fb) (w 0x2dc2600c9051785 0x27ac17780ff1622 0xff40aa84fa96e3 0x30163a883b49807)) (q (w 0xed2550caa10b25 0x278c50a4c0797f6 0x302e5a0816e9813 0xee2606c9e30d75) (w 0x2fec1dc4a199432 0x1e663cc826a97f7 0x303e387875f082d 0xc62608c3d30825))))) (q (q (q (q (w 0x27040b64c13937a 0x17124e0c399024e 0x8f42f48b8708ca 0x1cb6260872c982b) (w 0xfba60bc6310d69 0x4d460a85c50eb2 0x1e543c4871314a2 0xf8c27e43ef847a)) (q (w 0xfbc3898b3a8eb3 0xfec21543ef8f2a 0x2a944e14c198c02 0x141c26f4c1b9656) (w 0x19240b3858301be 0x8d43eb85df0e26 0x1ac42c38c1b1386 0x270e34989188c93))) (q (q (w 0x26ca60ec5ff0d49 0x2a3c1e186ad06a6 0x13dc3418155029a 0x1a8c26086d509f2) (w 0x2d9a60fc33705d6 0x1a0c28786ad06a6 0x1a9436a85ff0b6a 0xf7a5b3c6a30982)) (q (w 0x308626f84e108aa 0x302611c00701fe 0x294253853f03ea 0x97459544a78872) (w 0x2cae3a887410772 0x2e7a35cc9fb0d71 0x2b9409a89bf937e 0x29924fdc769085e)))) (q (q (q (w 0x16d460f4c2580ce 0xcdc3528b670bfe 0x2cfc0b74c2785d6 0xee4588874b01be) (w 0x270a614c381149a 0x21f449288db184e 0xca2615c25b123e 0x85c1418289075a)) (q (w 0x309c30c8c1e8507 0x307e346893e8513 0x2cfc4d9874b0f05 0x5540a6816d0ede) (w 0x245c1d64783823a 0x1ba45ab8b6d16b2 0x21644a083930f06 0x1b5414182891272))) (q (q (w 0x1a8a1d6c33705d6 0x96c1d68917866e 0x2bc44d98230875b 0x1a4c1d64c27866e) (w 0x30b6347896c875b 0x22241448c2f9266 0x2c7a1d6c25b075a 0x9a41da821d06be)) (q (w 0x1c3c59f87270e96 0x17dc4d580df02de 0x1ba41c089331272 0xbac19b832d046a) (w 0x96c1448693163f 0x132427f428982a6 0x258c12980970ed6 0x26cc10e82690bde))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c1da835f15e2 0x5bc3878b3f0e4e 0xa244b389ab01be 0x29741968381046a) (w 0xcdc1d681530dd2 0x1440ab428985d6 0x308c1d6c4f909ee 0x1a4c46e4a5d8982)) (q (w 0x238c0b18a5d1863 0x2f1c6128c2b0512 0x30d61e484129867 0x1c3c089875f09c2) (w 0x5441f1816d0786 0x308c27c84f7023a 0x30cc6188c378982 0xa2447188730bee))) (q (q (w 0xa265e38c251856 0x2d9c30d86190d05 0x186e19b82eb0982 0x25045b3c6d50d45) (w 0x2d9a619c3370726 0x23346134b67866e 0x1e0c5acc6e916b2 0x2d9c19b88591866)) (q (w 0x54c58f4b678c36 0x96c30d888116ce 0x186c61686930c37 0x145c4d3461b9856) (w 0xf7a440c4dd09c2 0x1a3447749a78016 0x11544d34b1f91c6 0x2c7a5b3c4df09c2)))) (q (q (q (w 0x30945e382890c36 0x24844468c368513 0x1b441c0831d047a 0x178c2ff840b0c9a) (w 0x54427b86d50d3e 0x26f40b1831114ba 0x13e408e816d0e12 0x17dc61b461b8982)) (q (w 0xc62446c92d113e 0x2974446889f871a 0x1c244de81630622 0x130427c811d02da) (w 0xc7412f83b8911b 0x247c4b78c37071a 0xc4452e888d1112 0x1d2c38489bd02c6))) (q (q (w 0x13e408e816d167e 0x1e8230dc61b0982 0x151c3b2488d8e82 0x98c1344c2b8aa2) (w 0x1c4c3958ba71676 0x9a61638bfe84c7 0x2e9e2a885470ed1 0xf4c1e6812b154e)) (q (w 0x105a1e6c38d164a 0xe342fb8489144a 0xa4453043d3879a 0x89c3cb85bb0c56) (w 0x10bc3d1812b04c6 0x151c1e98c2b174e 0xe3459285f70aa2 0x89e1c68aa7079a))))) (q (q (q (q (w 0x4ac57289bf02d9 0x98e4f186b68257 0xa465e3861b1771 0xa421e6cc3714b9) (w 0x27ea148c289184a 0x11840e743d38886 0x1c2459f87190f1a 0x27ea230c12702da)) (q (w 0x2afc241848901de 0x25b2077c3971566 0x445f945bb8a46 0x30343c4461b92ce) (w 0x120c551859108ca 0xf2c09589fb174e 0x3ba095c39707a2 0x221c4b2812b0b76))) (q (q (w 0x3be1c6891f11fe 0x2202095cb2d0521 0x15ec49642918982 0x1a343d843cb921e) (w 0x11961c6838b07a3 0x21fc49b868d044d 0x68c4188a411232 0x5bc2c680df0a2e)) (q (w 0x1d1c3848789076a 0x2c9409383d1162a 0x89e2a1865d08ca 0x215a2ddc3e31225) (w 0x217a315c92d0af6 0xe341c5896f0af6 0x2d9c06f8b168f2f 0x11cc2bd857312de)))) (q (q (q (w 0x47409384fb10be 0x24cc2608797164a 0x1e5a113c22712ce 0x17fc34f446588ca) (w 0x24d4418c6d50f47 0x20c4490487f9282 0x68441f4881925a 0x4440e683b50b1a)) (q (w 0x2d9c38c874b0f1a 0x5b44b98709167e 0xf4434f81270bfe 0x150c36a85710aee) (w 0x44c5b3490f8982 0x26c3808bf89227 0x1d2c0e783b917aa 0x5b43848b3f0e32))) (q (q (w 0x1a7c58283d1024e 0x243c4c4897b0bfe 0x17dc54f84930906 0xa441e484650cba) (w 0x1a7a04dc8810a86 0x20c44b743d18daa 0x26e43f809b12c6 0x1aea3adcbb70eb5)) (q (w 0x5b438986410fae 0x13ec3a9811d0f4e 0x2ba21f9c3e307e6 0x2a7c24183f30eb6) (w 0x290c1e483f38bee 0x150c32e84c10522 0x8dc11d809b183e 0x89c11e84650426)))))) (q (q (q (q (q (w 0x23140b7475b978e 0x15e42608b6701be 0x217c4b389330ae6 0x150c04d89c10eb6) (w 0x119411d82370426 0x30945e38227047a 0x175a04dc12b0512 0xd2c5d642278716)) (q (w 0xed42c68519059a 0x1d2c3c681cd0772 0x1c2459f82370e32 0x49c230816d164a) (w 0x1e5c4b7857b10be 0x1a4c4b2888711fe 0x12242c544618a86 0x13442c644658a42))) (q (q (w 0x2c54384878902de 0x120c4fd44d18a86 0x281c079859108ca 0xee43a5874f167e) (w 0x23fc48f80ef04be 0x84c11d869312ca 0x11841c6839709a2 0xa24095809b0a86)) (q (w 0x1e642e2409b984a 0x244a077c5e9047a 0x1004341876d151e 0x13dc30685cb02aa) (w 0x13043528c2309f2 0xcdc175892510fa 0x84e0a989fe8257 0x1d3c59f8a071555)))) (q (q (q (w 0x28641dc86390e96 0x236c09589c284bf 0xa2612d8067123e 0x4ae46d812b1231) (w 0x2bd444a8c3710c9 0x4740b6870f0ebe 0x130427b84f907c6 0x11962fd8af888c3)) (q (w 0x1d7c35f8af51321 0x173c38786830652 0x1a940b6860d0b96 0xcdc1f1811d0d46) (w 0x297427b84f905d6 0x134612d81630982 0x9ac2c5cb3502d9 0x269411a811d0b97))) (q (q (w 0xcb22e7c2eb0652 0x1e0c2ebcbfd046a 0xbac19b85cf0702 0x18e649d88dd05aa) (w 0x1c3c148875f1869 0x474268816d0aaa 0x13dc27c81c707c6 0x119431c84c108c2)) (q (w 0xcb2095c25b0256 0x1d2c11a8b3f15c6 0x173c1c083b917fa 0xb542f982eb066e) (w 0x134648f892711b6 0x217c17583370425 0x2f1c34988e312de 0x54c35985d68427))))) (q (q (q (q (w 0x217c01e82eb066e 0x124434988ff11c6 0x2f1c10987cb05aa 0x7240b6403d88ca) (w 0x1d8c3a887130772 0xb541e78baf153e 0x30a42e741c98922 0x238c4b782eb066e)) (q (w 0xb540e4888912ce 0x7262328bc70f96 0x1f2c16a84911489 0x7242aa82138726) (w 0xa2409584d1007a 0x1382095cbc70136 0x1db40898aad179e 0x308c3068acb02aa))) (q (q (w 0xcdc17584c10d4a 0x19c48f88db1386 0xf2454f428984b6 0x2ab21e7c4910522) (w 0x5543d48bcf0226 0x1a9430682911596 0xf3c47582eb066e 0x96c31c84c11846)) (q (w 0xf3e14484d108ca 0xf3c01e82130391 0x4ac2a1828909a2 0x2b5a01ec09b178e) (w 0xc4412d838d173a 0xb54479892310f6 0x2dfa095c9270be6 0x1d2c5b383bb0a6a)))) (q (q (q (w 0x44c59f84011482 0x3bc3b6816d1242 0x13e41f18051023a 0x247c2608c2309ee) (w 0x247c16a89c3124a 0x1c320e4cc25124e 0xf2c31583b9024e 0x48406642138622)) (q (w 0x248c43d8919168e 0x4ac2f98bd911e6 0x1ecc503816d02de 0x1d3c11d8b3f155e) (w 0x2b5c5fe874b0e9a 0x17cc0e48213071a 0xbe448f892705aa 0x336612831104b6))) (q (q (w 0x24ea090c1630799 0x2254090812b8d26 0x486232831112d2 0x58c52e81c708c1) (w 0x187433241c988ca 0xc4c3db893f0427 0x2a743d98ba88513 0xf2e3a5874d155e)) (q (w 0x24cc1e582890771 0xee2144c49105aa 0xf2c3b183cd8626 0xf2e24882d5175e) (w 0xc4c3ca8a1d12d9 0x2b3a189c3cb05aa 0x281c0b78417099e 0x1d2c3a78b3f153a))))))) (q (q (q (q (q (q (w 0xc4c1dc43cb8922 0x48416a82890796 0x309418881c908ca 0x48604d803d019a) (w 0x7341da81a10b19 0x2cfc38c874b0f1a 0x4440b688450e12 0x21945b3838b024e)) (q (w 0x150c2bd85710aee 0x2c520e4c4c112fe 0xcc38483f3047a 0xf7406f87a902de) (w 0x15cc2bc89a716ce 0x26441c689c110ca 0x9a414883c90392 0x25fc4b4854308ca))) (q (q (w 0x1a4c49d84c11846 0xf40668c2512d2 0xf320e4c1210136 0xb542c887950ea2) (w 0x150c0e4849104d3 0x309406684650242 0x12ea01ec09b007a 0x14844fd409b88d6)) (q (w 0x1632066cba30b1a 0x123c2c941218a46 0xa26295858c8393 0x45a148c67b0615) (w 0x268c2c84313836a 0x1a0418443cb82de 0xf3e20384fa879b 0xfce0888113002d)))) (q (q (q (w 0x4441f98151104d 0xfd41fe8bee88c3 0xc3414e8614899f 0x2f60db80bd0ce2) (w 0x21a2268c58309ed 0x6f2290c85f0d1a 0x3122e7c30d1396 0x173c57d81bb05ba)) (q (w 0x2f617780d5017a 0x2c142e7c68d12dd 0x185636a85d78cba 0x2f43e2462b978e) (w 0x160c23c847b00de 0x133c27b84fb0856 0x21cc08885350a7a 0x133441788e917a6))) (q (q (w 0x18e625b84c113d6 0x11ec03780bd0f0d 0x13ec215858308f2 0x226c4c384cf09ee) (w 0x29041eb85350d1a 0x96c2c3811109c2 0x2f625b84c113d6 0x2ecc59586490e59)) (q (w 0x26a411e87d7107e 0x13042aa840f1836 0x1922338c399024e 0x1f5c27b89631656) (w 0x306c4d484cf047a 0x22244b383d70a6a 0x44405e84e11482 0x18e409383990ce2))))) (q (q (q (q (w 0x27ac2aa825b0b0e 0x1a3440040bd8982 0x2f605e86398fea 0x192646e869311c5) (w 0x25e41f185e90dcd 0x2cac60c842b0f42 0xe6434689c100ae 0x12dc34987ee8d67)) (q (w 0x2f43248c2f0d66 0x1a7419b86d50c56 0x2f65e3803d0a42 0x14d400a80110781) (w 0x4442708a4107ae 0x27ac44d8849130e 0x14d45eb462b8982 0x4442708a4107ae))) (q (q (w 0x18ac3468967107a 0x161c36e84c1072a 0x4d428c8bbc8c57 0x1d3c59f87b3140e) (w 0xee41ba874b0e9a 0x14661c585f305aa 0x24fc58288991222 0x2e2c2c946b38d1a)) (q (w 0x152459f8a07026a 0xee4092874b0e9e 0x25b416a838b0a46 0x221c47f89691266) (w 0x1ac432486b312ca 0x227428c896e824b 0x25044c888f1122a 0xb541ba825e826b)))) (q (q (q (w 0x239c43888f90be6 0x237447188eb11ae 0x2e9212fc1350aaa 0x1f5c066859108be) (w 0x17402c8b2b0f2a 0x25f4449893b1382 0x3361cc85551212 0x155406682d517f5)) (q (w 0x17cc38340cd8732 0x33412f4375872e 0x18ac09280cd826a 0xf42908337017a) (w 0x304c3a340bd978e 0x7340cf8166826b 0xe64093871d1656 0x97e3eb8a14833f))) (q (q (w 0x1c243a38999033e 0x2c7c2aa8399176e 0x1a34581419f8c2a 0x1b042ef451992d2) (w 0x258a30ac3fb0e5a 0x18544bc86b38d1a 0x26f418e8235047a 0x146416a83b90e8e)) (q (w 0xf0a35fc1270716 0x1afc58f470781fe 0x1b7419b819f0d3a 0x161c2908337033e) (w 0x1d6e349893e833f 0x67c3c1cc2f0d1a 0x2f65e3803d017a 0x10b20cfc4c113d5)))))) (q (q (q (q (q (w 0x1daa3ccc4ad07b2 0x21c63c387cb8d1a 0x21ee52f819f0296 0xfec2ee865304a9) (w 0x1d4413e83ba90fb 0x2e1c53a87a10c42 0x18c443e8979047a 0xe041c183890da6)) (q (w 0x26142f982d504b6 0x21ec3c1427d9132 0xf405e857b11a2 0xfd42bc84f68c43) (w 0x14441eb84ce90fb 0x3742708a5f09f6 0x130417780ff0296 0x292c3e2487f833e))) (q (q (w 0x23a4260819f10fe 0x1bc215487390e6 0x291c1f084289103 0x238c4398c30912b) (w 0x2f45e38337007a 0xf5c22083c090e7 0x15cc0a5846109c2 0x67c0e384f709f6)) (q (w 0xfca230c4c110fa 0x14d422043f381fe 0x21fa00bc0170786 0x210e0098b971086) (w 0x138452083d7002d 0x21f40cf846107e6 0x1e1a230c8430982 0x2edc3a383b506e2)))) (q (q (q (w 0x150c0a58793071a 0x14fa421c4f709f6 0x290452f8511086a 0x3fc0a580dd10fe) (w 0x161c438801305de 0x292c230819d033e 0x302438445118982 0x12dc03c842a90fb)) (q (w 0x176415d825490ff 0x21fc31c48998bba 0x2bec0de487f90e2 0x7d45d8819105ba) (w 0x24e441b800b118b 0x261a41bc4b70012 0x2cfc59048d78d1a 0x20f4462861a91d3))) (q (q (w 0xa441b869312ce 0x1e421683d9005a 0xf6631c8009096e 0x18e600588d70c35) (w 0x21fc1fa83d910e1 0x20f4346884887b3 0x161c36e83d9172e 0xe3416a837487b3)) (q (w 0x83c1de87450f52 0x83e3b7876b0f26 0x19f4005857309ed 0x1e43cc43bd8c32) (w 0x144434e83d88e8b 0x1e4e0378a4687b3 0x1e6600688031316 0x24e43f787930021))))) (q (q (q (q (w 0x1bc25b842a8f27 0xdd241bc2f70f53 0x1fe45af88c5871a 0x1ff43fa88d78fd2) (w 0x20dc44a806f0fbe 0x131c2bc87990f26 0xff40a88a4b09fa 0x13244214793800a)) (q (w 0x1e4c43f80070f33 0x12ac3fd8014906f 0x15c1e4842d096e 0x1c4c3ba816f09a6) (w 0x15cc2c687950f16 0x13240a584f90a86 0x18e626386388ff7 0x163408e854309f2))) (q (q (w 0x1dd4389878b02d2 0x10b41e484d30eee 0xbdc25b80790e8a 0x149407587fb10e2) (w 0x1e4c41b83f51772 0x83e3cc820e85ef 0x24d416a85f31459 0x134e49989411276)) (q (w 0x134c29280eb1401 0x12841e483bd1132 0x1d1421584290902 0x200a1dec25b00f2) (w 0x1ff43fa87ef11ae 0xef410744d38fbe 0x2e2410887a0841f 0x24ec49a82d50be6)))) (q (q (q (w 0x24cc49b88f71282 0xb5411e8a808423 0x25a43bac963077b 0x84458383fb0d26) (w 0xbdc269820f07f6 0x21cc288879307b2 0xcdc01e80bd0c42 0x21205ecbc70d3a)) (q (w 0xcdc58f420f8086 0x1b543154211978e 0x10ac52384be85ef 0x217c077886087b3) (w 0x1b5403082d30d7e 0xf62269c3fb07c6 0xe5426984fb041e 0x96c2c381630daa))) (q (q (w 0x83e0cf84c10162 0x10ac283849f0b05 0x14d400a44d389ee 0x217a310c83f12e6) (w 0x8f4077896f1836 0xfd400b82d30c42 0xf5c26983e307f6 0xfcc04284e11482)) (q (w 0x2c412d858702c6 0x5e0cf84c100c2 0x2f4442581110ce1 0x13ec02184d31482) (w 0x13342c3801707fa 0x16d434140178982 0xfec21f8a8f07e7 0x29041eb84d30a7e)))))))) (q (q (q (q (q (q (q (w 0x4c17780ff09c2 0x13042c3808510e2 0xfca310c19d033e 0x177c17f843f0a1e) (w 0x127c3348a410b06 0x10c027842b09a6 0x18841fe84f709f6 0x96c2c38163002e)) (q (w 0x1a7410784c10162 0xfce30c85b4802f 0x161c10780170db9 0x21444a40178d3a) (w 0x10ac0128424841f 0x131c2c1849f09a7 0x1c0ab84fb09fa 0x27044bd450f841e))) (q (q (w 0x18416980ef10c2 0x186611e8c1a8b6b 0x16d61f183fb0b69 0x127c1f0c3e10849) (w 0x13f426385830862 0x1444a804309f6 0x1b5461785b50a1e 0x2c412d858702c6)) (q (w 0x18742918afe8a1f 0xb4c2dac5f3092e 0x217c432886910b2 0xb4c4624125824a) (w 0x2134432886b10b2 0x33442f885510c6 0x84400b850f024a 0x2f1c34e8337007a)))) (q (q (q (w 0x14443244017817a 0x2f1c01e8337002e 0x4963a383b8819b 0x143e1c682119812) (w 0x265c4a0852317ed 0x188627b85430a1e 0xe3411e85e917f9 0x19264a089350c57)) (q (w 0x18416986390c41 0x134c24f84ab000e 0x2c412d8163041e 0x18e632489328c43) (w 0x148c2f483ef0b19 0x245444e899712f6 0xb4c31c850f12de 0x150c2ee83ef80c2))) (q (q (w 0x225427e867d008a 0x188400281511496 0x3bc4bd4621881e 0xf4c30d464992de) (w 0x1a4c4b2888711fe 0x47427c84c9098e 0x2cfc0b68b3b01e6 0x15442a383b90e96)) (q (w 0x18e42a18649071a 0xfd403082d307de 0x1b5431083e307f6 0x9f458140f3881e) (w 0xee42c985250a46 0x5b459f874b0f1a 0x9f633e8679183e 0x25b42918b1b02d9))))) (q (q (q (q (w 0xb4c13e43d39266 0x134c24083d309ee 0x58c12d80b1041e 0x9f603084fd023a) (w 0x25d44bc85b51269 0x26821e9c06101de 0x125c29185ed047a 0x25a4499896d12c6)) (q (w 0xf8c1fd806107a6 0xb4c2bd88d104fa 0x1c3c11e8be084fb 0x47444c816d12f6) (w 0x150c27b84fd0cfa 0x96c4c885f304d2 0x5b45f3859087a7 0x1d2c3a78b3f140e))) (q (q (w 0x12041e9838d0772 0x96c0b1820f09a6 0x17cc24b8268841f 0x18ac4ba426980c2) (w 0x150c2ee82691322 0x225427e867d008a 0x83c00281511496 0x2c616980610162)) (q (w 0x1d3c59f8a071735 0xe341dc83970e96 0x23fc4b4893312de 0xb4c0588965110e) (w 0x25c444583748163 0x83e07789751206 0x221c47f8b9b12d1 0x2cfc503820f12ca)))) (q (q (q (w 0xee41cb874b0e9e 0xfec3248639071a 0xb4c13e80b107c6 0x5c28880cd01e6) (w 0xcdc34e80bd00c2 0x5e5e3803d05f2 0x13dc1e386bd0d05 0x1f2c5ef40b193de)) (q (w 0x2c420d84e101fe 0x130426682eb1806 0x5c3528b1f033e 0x1342058c03d178e) (w 0x2dc421e83c3086e 0x13041758c030506 0x155450c40bd833e 0x23c416a863311f2))) (q (q (w 0x2f447588e510a6 0x181c12d85870162 0x2f1c00b86a50c06 0x2c601e8511007a) (w 0xe2c05ec23d0629 0x3ce4348979019b 0x1d1c11e89bd0639 0x1a341dd89630f2e)) (q (w 0x146416a80f306e2 0x181c27b84fb023a 0x83e26086a50c06 0x106c27080ff10e1) (w 0x1a9417b820f07fa 0x83e288819f0982 0x1b72134c0ff09c1 0x1a943038587041e)))))) (q (q (q (q (q (w 0xf45e380170162 0x2abc54840178f06 0x83e18383088163 0x2e243d087411511) (w 0xd2c375427d847a 0x190c2a187a5039a 0xf8c16382cd09ee 0x2e1c2e283b9076a)) (q (w 0x1e7438d8747182a 0xc7439e873f137a 0x25d4093838b047a 0x25a44be889310ca) (w 0x21a409380f28507 0x258c09380cc81e7 0xb54079868d10be 0x180c30385e30506))) (q (q (w 0x21ea066c4c10d62 0xf0a141c57b11a2 0x13041fe841b04d2 0xa0c06642f7833e) (w 0x1a7c3518337163e 0xa0e15f8658819b 0x1e0a183c68f1265 0x2f1c01e8017019a)) (q (w 0xd2e08e831c819b 0xdd64b4868d131d 0x26444ba861910c9 0xbdc0098156872f) (w 0x130452f84f700a2 0x3cc28785ce87a7 0xf4c2a1839705aa 0x180c58f81630a22)))) (q (q (q (w 0x8f453e40f38c0e 0x1a4c49a8941127e 0x2c7c079837505aa 0x33435183370c06) (w 0xf400b869f0c0e 0x29641dc40f3978e 0x25bc4b1838d072f 0x2c7c1ba82d501e6)) (q (w 0xcdc06686070c06 0xf400b869f0d46 0x292c2304017978e 0x193414b403d8982) (w 0x3ce5938944819b 0xe8456d4017802e 0x44457d830887a7 0x10de346894487df))) (q (q (w 0x286221ec09f017d 0xc32230c5550726 0x216a268c9cb0d02 0x11bc32d4511824e) (w 0x130417b84f68a33 0x49c1c5831885ef 0x14961f184f68a47 0x16d6093838b039d)) (q (w 0x164230cc2cf0775 0x15c427b45538aa6 0x176414c85da8c37 0x11d420542998d62) (w 0x1f02315c5cd0c43 0x18cc0bc4639940e 0x192636b86a282f3 0x60a338c61d102d))))) (q (q (q (q (w 0x13aa35fc07d020e 0x1c1447a44eb8a86 0x18ac36546eb892a 0x1dde0228b0e8e0b) (w 0x1e36196804502fd 0x13b23c9c52b1171 0x28123cbc58d1406 0x1d40c1479987ce)) (q (w 0x1fee4db899a8fbf 0x205e23a85cd0cb1 0x60241bc3e70dc9 0x1ac0fc8843827a) (w 0x213631986ba9097 0x218e3318afd0b25 0x8c2439c5170f2d 0x10c0c1487b805e))) (q (q (w 0x5040be487f82fa 0x222e1ed8230910f 0xc2c449cb110461 0x176404b85da912b) (w 0x23162a78590913b 0x13b2468c3a10545 0x130427d48d7936e 0xbac5bb86e891e7)) (q (w 0x23e6027825891ef 0x1372481c3fb0849 0x26dc27749098982 0x6860d081cc921f) (w 0x23ca489c7cd0d6d 0x15a45ac491582aa 0xbac514815509fa 0x7640f081be9247)))) (q (q (q (w 0x146c2a2879683c3 0x24e625985b0924b 0x23fa4b9c12f09dd 0xb426f497f8d2a) (w 0x1814205498b89ba 0xbbc5e749a18c16 0x23fa4d4c30f0612 0xe2c1dc49bf8d1a)) (q (w 0x1dee2a6877a9383 0x1e024e1c2d31051 0x193c36849fb911e 0x4cc2a787968c9f) (w 0x43c1ed84e49403 0x287625c85ae9433 0x289632883f70bb1 0x2782516c6470d95))) (q (q (w 0x15ac36849e18982 0x5fa522c64d1487 0x19442f040838106 0x29d62b786d094bb) (w 0x1b42540c3fb0851 0xf82547c64d0afa 0xd0c51743e189a6 0x13e423984fa9523)) (q (w 0x29fe0fc8a7e953f 0x1a7a1e8c60707a1 0x25fc45f4aab8c06 0x137c22a84e0917f) (w 0x2ace5f584de92ff 0x26d24dfc9bf1221 0x15dc27c4acb8802 0x2b8e09a83b495af))))))) (q (q (q (q (q (q (w 0x291a57cc2d30771 0x1b3a57ec3fb0c06 0x1a7a1adc35b06aa 0xe3435b4b078dae) (w 0x2c561cc8bb4961f 0x274258bc6db0d3d 0x7f42d84b1b871a 0x13dc02884f89643)) (q (w 0x1cfa595c4c1164f 0xe2c0e68b358e36 0x4259dc1270a46 0x13ec27e846d098e) (w 0x114027842b148e 0x2d1e02784fa948f 0x26e620989b912e5 0x227a5acc1f70b59))) (q (q (w 0x2ad409787810e82 0x1b2c14186ce96ef 0x2a4e11e8a928507 0x137a12bc25700a9) (w 0x2c9a289c5130a1a 0xdc41da4b898cf2 0x22de2b488b6972f 0x3dc17784c901b9)) (q (w 0x159c2d44b9b8276 0x2e8e26284de973b 0x2e962b086a90a29 0x2e9e236846f0da1) (w 0x2ea620084c11359 0x143a5d6c3410d45 0x4bc44f4baf85aa 0x2c862b78b20913f)))) (q (q (q (w 0x2ece16c84950cc5 0x1a925dac4c7164d 0xb543314bb78c0a 0x226452385dc977b) (w 0x1a7a523c60307f6 0x51427d4bd18c0e 0x183e12d860e97a7 0x16325ecc3f70855)) (q (w 0x102c27b4bdf8a9e 0x2f9e0858a4097c3 0x6025f5c4c709f1 0x50c3c64bef80e6) (w 0x2fce169826c8f1b 0x5fa5fbc10b0615 0x160a016c025005a 0x1c7c1234bff8866))) (q (q (w 0x30361d28330848f 0x33260ac079084d 0x33636c84310946 0x1dba570c39f15c1) (w 0x196a3b7c0f7020e 0xaa41214c19856a 0x2dba121c5c10b8a 0x44418542a98942)) (q (w 0x1f3a5b7c2eb066e 0x20740058011002a 0x131407f86f28f9f 0x36e06880da903b) (w 0x4260dc3550331 0xc6260fc49d0952 0x30a64de8c25825e 0x7aa30dc4c70c35))))) (q (q (q (q (w 0x14dc5094c2b9836 0x13b2618c67d1427 0x2b1c2764c338a9a 0x30d64ef81330e7e) (w 0x13c261bc555175d 0x1df61f38a4f0efa 0x30e603383e71361 0x30a61dc4911541)) (q (w 0x13ea0d9c0c70366 0x44c47d4c3d828e 0x2da60948b6891f7 0x5ba61fc54d0d69) (w 0x1a041854c4180c2 0x2d2e3a08b4a9887 0x1a821a3c25b068d 0x13145b84c458daa))) (q (q (w 0x176c23a840896e3 0x312619c86a4988f 0x4bc3bdc77b1865 0x313623685b29897) (w 0x1dba47bc33711ed 0xccc47e476f8216 0x241e36c890691fb 0x2e6256bc4c115ad)) (q (w 0x17c447a45e58bca 0x2dc60098b7091eb 0xaca066c43b0199 0x10c425342b38872) (w 0x1bae2f886ea894f 0x22604480050115 0x22e173827f05d1 0x46608c80070235)))) (q (q (q (w 0x308a08dc5e9170d 0xcdc49142e7898a 0x14006831285d3 0x2eec073875c8627) (w 0x27dc55488128ebb 0x287636c8a1c9247 0x13ba4eac9d512e5 0x5a2554c3e70246)) (q (w 0xf9c2e049d793ae 0x5ae097816a970f 0x2f5a5ccc55b10bd 0x48c276496792ce) (w 0x308e1f384ee97af 0x137c383c1130e0d 0x3146098831a989f 0x5f23efc1070fbd))) (q (q (w 0x2fda629c13b01ee 0x1b4a449c10b1126 0x18c41614c558ca6 0x1f7424b886498af) (w 0x178430b893098b3 0x24c662685ac8c2f 0x3136257853b0b5d 0x21424fec9fd1141)) (q (w 0x4d41d94851874e 0x1aea62ec38d18b7 0xfec4e441898312 0xe64099831c98bf) (w 0x30561ed8c148733 0x28d2630c5570d69 0x318e5dd85570ab2 0x319625884a50015)))))) (q (q (q (q (q (w 0x1632633c12902d9 0xab2634c591088e 0x2eec0c342ad9776 0x1b865dd86e0830f) (w 0x2b92378cbbb0de1 0x2eec3764ae59776 0x29565dd8a548ddb 0x1cba39acbbb0e69)) (q (w 0x2eec51a472f9776 0x2fe65dd8bf8946b 0xa072cbbb01c9 0x120c51a40039776) (w 0x31ae1c983b49777 0x28d22c1c5070b05 0x3122167c49b059e 0xc942ef4c6d8c0a))) (q (q (w 0x180c5368bdb07f6 0x24ac249880098df 0x301660287d698e3 0x1a603486e10dfd) (w 0x2042370c4910cc5 0x256400a800b0022 0x2566378842e8dff 0xed41dd838317f1)) (q (w 0x13240a684f898e7 0x70c0ea81c498eb 0x31de227842683ab 0x12f263cc33516ad) (w 0x12f6235840b0c8e 0x31ee2a585450ed1 0xbc2152c2a50c81 0xce4197832b0492)))) (q (q (q (w 0xc6450d899885e3 0x42427246418716 0x842134c7d87b6 0x23ea63fc3db09ca) (w 0x8d42f04c818666 0x3216112826c9907 0xc244d486811645 0x1762643c10b10fe)) (q (w 0xfc2644c5db00a6 0x2f82645c7690ea6 0x171a5f0cb2b0982 0x189451a45c78eb2) (w 0xca447c832a8eb3 0x10461f3841091f3 0x2ce2646c12f1561 0x2ce62f0833107c6))) (q (q (w 0x259a647c89d0dfd 0x10ec21a843f0d1a 0x10ee0278254886b 0x2af221fc04f14f5) (w 0x143a53dc051009a 0x13044c5450f8a9a 0x294e52984f89923 0x261a649c3891469)) (q (w 0x8f45444435886a 0x2a261b78a34930f 0x13f264ac33b0d45 0xb145fd4c978282) (w 0x14c5a34bfb871a 0x1eb639a87ac968f 0x28d264cc0530815 0xbec1dd46378c6e))))) (q (q (q (q (w 0x4bc54b8c3e85f7 0x42c1844a978a9a 0x153424889fc9937 0x32764db8c2293fb) (w 0x90e12186ed0e41 0x153456985bf154d 0x1c86097838d152e 0x266a553c3df09b9)) (q (w 0x153461f87d1152a 0x28ae5158b869337 0x2a561dc8b4118cd 0x4bc5a0c8911429) (w 0x228264fc38d187f 0x9b254cc3e71532 0x1ad24fac3bb13ea 0x9b231ec5510c7a))) (q (q (w 0x2672111c223059a 0x267626282f30292 0x122420b84490b25 0x32861c386b68893) (w 0x105a651c05d0dd9 0x8ec5724ca580ce 0xb54332423b8e5e 0x32a616a83b2994f)) (q (w 0x16342c8851b1715 0x48c09686f09957 0x32be11e831c995b 0x32c61b782d10765) (w 0x32ce09780390635 0x32d61c8838714a9 0xc7265bc0250305 0x149c0e44cb9846a)))) (q (w 0x1ef63de869a8393 0xfc401d803f04d5 0xfc62b78a1c8077 0x15bc1d286d90da1) (w 0xcbb8c8e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,815204864639705113),(22,887310291930628229),(29,6612798422729536300421297610293289),(30,7933059328928803708956),(52,178283314408939000453610389508),(65,7416419872881677353108),(67,7379454324941129851014),(68,900812294652559497),(69,131953274978448),(75,1121523314164293729),(77,8855446076609772716231),(86,113260906021007),(88,15532901661179784798246),(94,3800308532600855928854),(102,1148550411701723343),(108,7047484998006233858196),(109,8191075032088595030158),(114,168797668150216573936684183442075429158916),(119,31133566412661804285370376),(121,1753174),(122,69824827228191),(128,7416419867934143488133),(140,954862087519273109),(141,13208364209366676987945),(143,1261054626988498963),(144,1585335794821480533),(146,27649359920),(149,131955623329893),(154,176475777458198),(173,963870386419859607),(175,954848893111279751),(176,963870386419851397),(181,10330568524683177787400),(185,12685050012),(188,38387564223371075929227312),(195,2150128559605231334346751075393563),(196,314470926191642825358326612016),(207,968391031363379333),(208,708130115659372115451963482134),(217,62870636581021727692275848),(228,1585335794821341201),(234,67405731857672160349945996),(240,67405731727066671241920652),(263,846777897163571333),(264,572008833883758640),(265,111225787599528250737033264),(273,10920940921525658525704),(275,247718872306884616),(278,828761848849604741),(279,98967590600869),(280,94569275629700),(281,98967322140804),(285,17613609726801645310645872814238875652),(289,59485062437010571816014483202435497988),(290,10847144907794660253702),(291,14647174191377277050886),(293,1720444883154165815),(298,819750800968704134),(299,4665444488107986224187216522969223),(300,1035923583082487942),(303,237503035195447),(305,227057674862654),(306,10367286364749420593160),(307,7932901679850289528979),(308,959382182505652371),(311,833265998501306502),(318,4685981958661636284457),(321,77380661420845722727334094),(323,136904768397465),(324,1585335794821480477),(328,1130504673687797908),(331,77380144857965164930662604),(332,9408961004756541432034),(337,9187334333253817720985),(338,13503521126143398363185),(340,71939277553794800009076881),(342,945824577541351404652070551596),(345,557135889458790364289495687303),(350,7047444454062500708488),(359,152464114477142015958780081212700852887598),(371,117111411613843),(372,628948803891247398021525471367),(376,616564868735153834017265303702),(379,70428120315311907830931618),(381,1441181021038223381),(387,14228103268),(393,8154415732221512163463),(394,279253416688271382),(395,188570405363750),(419,1116994424628510761),(421,1396198901773951014),(428,124258908332187),(429,1153061707239088283),(442,1966192),(445,15033172021),(447,118211795779732),(458,1148536116574019785),(459,572019281995743280),(460,11437553330685045162015),(470,67103316034419602213765266),(475,1441221703773847583),(478,572019281995685929),(480,887298196832829572),(481,896305396087570564),(482,950348591616016516),(483,124804368744580),(485,3579091732646768836616),(486,950362887817699476),(487,1040449725516660871),(488,140204444623049),(489,8523224525002509770911),(490,194065480204296),(492,594281344819589377503037358216),(495,112163609419908),(496,8560244127685135638726),(503,579420320474669516182225436829),(504,77077913344507011067535505),(505,1884387),(516,963883583378350214),(517,1035941177416278150),(518,1035945575865442438),(520,99135754595085519656919108),(535,15053020595190753755202),(538,235),(539,14362320982),(541,819750800968704151),(542,53198639737299335484866695),(543,828754151395762311),(544,119860593524899),(548,106397573658627413568462856),(558,66497856775239681491239059),(560,572017632325533727),(562,131948442361897),(574,131401304367238),(589,2271892346101135253292025345753104),(595,596754806935844924858555269256),(606,631421661064923781390836826246),(615,579421832775745762476176982148),(616,7785372775352454250637),(617,1044949476249747589),(629,188031454339142),(634,118211594076255),(647,572010484828921904),(648,7895918079571503816727),(649,120410818699412),(652,1144046262788169902),(656,1294366),(657,170427993546777),(658,122060220809287),(663,210015244607582),(681,1585320400517718047),(705,9371954918371362455710),(709,163279154626568),(730,10551960978765486694414),(731,61150491679154695724429164440912732168),(733,118211593429015),(739,886432171444096440866301599782),(741,31433842382079911780335624),(743,17046683773),(746,1153058409375260853),(747,1157564758923026558),(754,13208440776058035019846),(764,136347026006057),(775,1117020816129196073),(778,636378257774015593834987724966),(779,631419243840446821342454792354),(780,175925887344657),(781,140202431144134),(784,1076486768202145926),(789,1076488417469587590),(791,1148518522441425049),(795,18777597050402363529304283675741339692),(796,3088737),(798,1720444883556900943),(800,32989040074774),(801,13503584177088541343790),(802,13503584176538181550126),(804,140204444491960),(807,9445881516150320775343),(812,1080995317645164718),(813,1144046262788145326),(823,1148555905367113890),(824,314474553079809160784839688240),(836,1736825),(854,139654822838458),(857,15436062822),(860,572010485298987070),(863,7416419879479216906373),(879,77078245489489180878422206),(880,111225344864159682557190192),(881,109959484973125),(882,3579091736498750930966),(883,13208337187766832390185),(884,1121500773102297238),(885,37783101282021519170609160),(886,1823994134176776196),(887,180871340670984),(888,1842008532686258180),(889,7748447747163028619411),(890,3210116313280386670617),(891,1544791853705510950),(892,1015861),(893,11843318661460032880688),(894,12950091770787864870978),(895,1008926177124515936),(896,3318031),(897,3547409),(898,633902378359536630985406341254),(899,7859209291242790887558),(902,176473294159880),(904,3514649),(905,3547417),(906,3350811),(907,3416349),(908,3383583),(909,3514655),(910,3547423),(911,3252519),(912,4685936918815998140441),(914,123159530414176),(915,3481897),(916,175930249445405),(917,3547433),(918,1040453574143418569),(919,1783483730447679532),(920,14499618272979467206722),(921,9371909852130196578344),(922,1842030525603495980),(923,2531609),(924,7416419872882147139732),(925,436899746759016496),(928,3547447),(929,990909030104211589),(930,1044947826981871749),(936,3547457),(937,3252551),(938,1148522920621867038),(939,3318087),(940,20771479616327491572077834781940203566),(941,14228095077),(942,14942159953224739758086),(943,3481929),(944,34154847844943360432480276),(946,14942340130748496445506),(947,756685010740740136),(948,14610298737421724516418),(949,80273342496868),(950,900800198816596040),(951,815235655193903188),(952,71937838568131166416920721),(954,8486074293188188102697),(955,1044962122310688903),(956,14228103252),(957,572010484828921878),(958,31133566520765789206003734),(959,270242367599198216),(961,212),(962,175925887311889),(963,80273342496892),(966,6789226075723727536263),(968,89464347903039054343880729),(969,756658069953642525),(971,436900847076171798),(972,3800466180031243804745),(973,3449191),(974,3481959),(977,140754200436967),(980,8892375589155761168519),(982,1652879341253935148),(984,1004420922860339230),(985,3481969),(986,9445818456959444705440),(988,963850593599782998),(990,66527433310268),(991,959382179284066437),(994,819735405523927094),(995,1035908187637710950),(996,3121473),(997,80273342496893),(998,3137895),(999,981897982155882520),(1007,6789217058628868120709),(1008,657604719426961424),(1010,270242367599198228),(1013,70730683699002957085638806),(1021,1860043277261791305),(1030,12080840728),(1032,1008886589873487968),(1035,1080995317846433966),(1038,959366236768223379),(1044,3209981195945246973981),(1046,689132662241525788),(1048,140204444623079),(1049,810728206269186100),(1051,31133418946813199999639574),(1057,6789122482486937452679),(1061,828749752879423623),(1062,14093884491596093440062),(1064,77077212287142677800280218),(1073,34156213156237184021954608),(1078,10469482549),(1079,6789217068525479428233),(1080,9798992004),(1081,995348850271772694),(1082,1117012568181407864),(1083,7268841412844082880644),(1084,170430141227039),(1085,108313439436965),(1086,154489907298359),(1087,828750302635262087),(1088,8560226109437932347527),(1091,7932928701998145151124),(1093,7859218307238809895077),(1094,2941239),(1095,238048428613654),(1096,210560637919254),(1097,64382089111547529032573060),(1098,6789217068525479428228),(1100,70126220951332925597876358),(1102,9187550532977523703905),(1103,1396185709312139289),(1104,1720444884228038750),(1106,9408893443614701092999),(1113,1126024165952250003),(1115,1013428127148531847),(1118,1121498015665127448),(1119,1474627),(1120,9408969982265559056532),(1121,68009493737153780857798792),(1122,1585320400987488287),(1123,1121528813937500344),(1124,1121528813870391480),(1125,12080619572),(1126,139650795937950),(1128,9187302805307445731481),(1130,963857191877664901),(1131,227055460081686),(1132,631420148985217471730276384918),(1140,18858098736),(1145,118211795796118),(1146,13577366650332836864017),(1147,1121500773102297223),(1148,69520245219352135872135336),(1149,7859141737249454235781),(1150,824258248953725061),(1152,1015929),(1153,8560329699926614810820),(1154,121),(1155,1148550411231920335),(1156,120960709206212),(1157,7859263343234412232836),(1159,227054990180374),(1161,197370860912702),(1162,968391031162069127),(1163,140754199961781),(1169,900803498021822473),(1170,563003285842878486),(1176,1153045214430617760),(1180,9445818456959444656288),(1189,63475173286816934754680979),(1196,262470492037476332790507159556),(1203,119860593524836),(1209,1540278906014588953),(1215,117112082899092),(1217,99136086640987943144554504),(1219,1396185710385881129),(1221,120960574963845),(1228,175925887426591),(1229,4685968447312595968073),(1230,959367336615452819),(1231,105016045437084),(1232,9187528000683587739782),(1233,2892057),(1234,855785096552554646),(1235,8634058124478226432197),(1236,7268863942938726662278),(1237,579411555725583813176189960340),(1238,1013428127752904902),(1239,3468379737509561810952),(1240,3579060201952221798408),(1241,1121499673590669445),(1242,1148536116574019782),(1243,3383639),(1244,257517825001475639486164705288),(1245,255044061059611549399232200712),(1246,3383607),(1247,67),(1248,175925551824927),(1249,26296165957179614920155153),(1250,3416445),(1251,3121505),(1252,123709756727494),(1253,11275640973),(1254,1071984270166614182),(1255,1261055728110739476),(1256,1720444884228038718),(1257,1153061708313116883),(1258,1265559328744988697),(1259,423386195406536724),(1260,423386195406536712),(1261,188574767759422),(1262,1474684),(1263,1396163717401862175),(1264,1148536116774953113),(1265,3383679),(1266,572008835561537558),(1267,69824827285535),(1268,1013428127551529110),(1269,959382182841196677),(1270,1130520617948717189),(1271,118210789040275),(1272,990909030104211609),(1273,1153058407294894249),(1274,3837193009700259790856),(1275,900799093062967305),(1276,2892087),(1277,188570405363734),(1278,4685981958111478079561),(1279,9408668240540568117398),(1280,436899747228737567),(1281,2892119),(1282,436900847076171846),(1283,3514721),(1284,176478126571600),(1285,4169419057209629024276),(1286,1040449725517078678),(1287,1013428127752511638),(1288,9445881521098324426911),(1289,1013427028241260745),(1290,210015244501047),(1291,1153058407294869673),(1292,990909029500035205),(1293,2629943),(1294,77077913344508114605703313),(1295,57429843203460139597349006),(1296,1121528813467541688),(1297,990909029768831124),(1298,9408884439714182586569),(1299,9445818456959310438560),(1300,896317493198864519),(1301,13614192579538177417289),(1302,9445881521099398504670),(1303,136902688047273),(1304,689132664926142516),(1305,226505905651792),(1306,262470492037476332793191841836),(1307,9408924976506190790818),(1308,846777897163399315),(1309,959370087072440467),(1310,1144046262788087982),(1311,7933005284632488460420),(1312,120960709206164),(1313,9445881514501254799550),(1314,9445881516150522241214),(1315,616564870247980526487073112232),(1316,1053947328648847525),(1317,968389382095757447),(1318,9408893424920318804130),(1319,13208332683068834390054),(1320,3383655),(1321,8191322743814277611670),(1322,1819512527466643500),(1323,34155733495849772466618390),(1324,1445725306958438462),(1325,10200981528),(1326,9408879933364501004454),(1327,122060220833942),(1328,69823015346214),(1329,13422796872),(1330,1638472),(1331,13422362677),(1332,14362001461),(1333,14362771542),(1334,136904701452472),(1335,1017935026519163058),(1336,14228095029),(1337,959379434061930644),(1338,9445881514501254660255),(1339,569516195697485668369336287366),(1340,10201571352),(1341,628940642682585683704784609415),(1342,38388006967746293204910118),(1343,7416307274094698725521),(1344,8560329699926145007752),(1345,1245208),(1346,6789217068524942598277),(1347,1720444882482815007),(1348,2535563670948496279326199804018734),(1349,9371954918370892693659),(1350,5152286701149998147341654684778638),(1351,9445881516149314142367),(1352,136902687924377),(1353,38387195238940657773371433),(1354,3210012718392718598152),(1355,4685968444013389733913),(1356,4685981958111276752969),(1357,175930383663135),(1358,3449161),(1359,118211594543254),(1360,31435650392705809278091272),(1361,31435650401713008532832264),(1362,3137847),(1363,8117526774615245389956),(1364,12618036865012607426579),(1365,140754200355017),(1366,1121496924677243028),(1367,3449129),(1368,227052842434582),(1369,8265123246852728389780),(1370,1540300898059345990),(1371,14228324376),(1372,175930383720496),(1373,194072325898302),(1374,628940642055360348704992313486),(1375,3394583752915957219336),(1376,9445818456958974943392),(1377,1126024165750956215),(1378,9445746390018416705693),(1379,3514711),(1380,1144031963700494431),(1381,1148544913002610895),(1382,1080963974516547638),(1383,1585329197751697481),(1384,136904768413849),(1385,4685909891719534927894),(1386,828750302635278469),(1387,1148536116775346326),(1388,34155733401264832295256072),(1389,8523251547150365376687),(1390,3514697),(1391,2695465),(1392,77078245219249011094184093),(1393,34088887443478),(1394,1787965337157812228),(1395,963839047318216790),(1396,99135643779503741924089881),(1397,1261030437330010129),(1398,10603634718),(1399,112163609419941),(1400,846777897297813668),(1401,34155733401264832295149588),(1402,99136086609449551411879961),(1403,99135754459968184181399577),(1404,175926021529617),(1405,8633927506343123763357),(1406,9187518998432538239112),(1407,34156139369260889183748144),(1408,1015893),(1409,1157565308677881968),(1410,1157562001888608368),(1411,140204444549345),(1412,75566055071195379098968221),(1413,9408830389920510238877),(1414,153940822007828),(1415,210015244632119),(1416,828761849185280148),(1417,2548009),(1418,1396185707164459033),(1419,136905372795105),(1420,2695449),(1421,1720444884228038711),(1422,136904768299161),(1423,1490998),(1424,9445881507353287975057),(1425,959382182505652377),(1426,2287643984011888607240),(1427,122060220809351),(1428,12080611413),(1429,122060220833927),(1430,85),(1431,1022420481855627428),(1432,136904768413877),(1433,66499000599473590939918484),(1434,2547999),(1435,968391031027835033),(1436,56829324605287432133439569433671221335),(1437,423368603623178265),(1438,1013430327111630998),(1439,3449113),(1440,572008833883758614),(1441,1148541614467629206),(1442,279249566853939220),(1443,118211594215559),(1444,1396163716931960863),(1445,1950163645703176214),(1446,6715326459403781218327),(1447,8523224525002509566087),(1448,226505905651804),(1449,1144019321397559454),(1450,103915594285212),(1451,828762948898250902),(1452,9445746397716004724893),(1453,8560329696077853819015),(1454,1148541614467727510),(1455,131951059410985),(1456,77681785940469776760602760),(1457,572004985458786335),(1458,10921224649951651635236),(1459,70730204187254127261712532),(1460,69824827088921),(1461,1080961229026295973),(1462,628944268906646712829074391188),(1463,9187437916045448609949),(1464,7859218300092588294291),(1465,1080943083728019497),(1466,6494006103054195196039),(1467,4685909891719534927897),(1468,100066027610166),(1469,77380661380303427791585442),(1470,126454307012669),(1471,109961632350269),(1472,819742001922236439),(1473,633902377769191254640641196191),(1474,1261048030589820950),(1475,13208364209916567281737),(1476,138003609215111),(1477,123314603042287727034376258),(1478,1261023840260128773),(1479,1585320401323122719),(1480,175929444237353),(1481,16644735060),(1482,1657386792460812336),(1483,175930249560093),(1484,711638566824566871),(1485,968373436022988947),(1486,9445881507354093740240),(1487,1396149973036507155),(1488,990909030104211613),(1489,120960574455955),(1490,9408852908469007302810),(1491,1153061706366836926),(1492,1040455223410860239),(1493,66527433293872),(1494,140754199945369),(1495,572019281391706153),(1496,62871559003799854209179781),(1497,13577312605488242302993),(1498,122060489285767),(1499,136904701313193),(1500,1736788),(1501,17614238560735380151456110419145769004),(1502,13577312605488242360361),(1503,544758000333995134208894566557),(1504,968387732626989206),(1505,16644022392),(1506,2031736),(1507,248),(1508,1720568580225638479),(1509,990910129817165981),(1510,99135754568059523376398344),(1511,108312969494662),(1512,140754200436937),(1513,968389381894381703),(1514,175930249535519),(1515,1540282755445891091),(1516,8560329696078257004680),(1517,1040449725718405270),(1518,7859128208856238309500),(1519,1585320401323089951),(1520,8486502191235465855176),(1521,10367538570177045381128),(1522,31433842382078812268691464),(1523,990910129817165977),(1524,1396146123605008409),(1525,122060489285782),(1526,7932816107058785976420),(1527,7416419867933875028103),(1528,991332),(1529,10920940888539705516040),(1530,1044945627757215825),(1531,7859141737249454194841),(1532,1819512527466668073),(1533,97315302654007),(1534,3837202016899514548232),(1535,9371954918370355814558),(1536,2031741),(1537,968389382095954055),(1538,25703202876),(1539,69825297104956),(1540,227057674731575),(1541,176473294143496),(1542,9408663734191356371094),(1543,10367538587771379154952),(1544,99135754586070623149162501),(1545,227053312335894),(1546,7859249834636969386117),(1547,210022760964190),(1548,1144046262788145329),(1549,981889732597473426),(1550,136905372786872),(1551,8634089656273023344775),(1552,959382182773817476),(1553,1540287703248609302),(1554,1396163717401862169),(1555,9187325326054764413096),(1556,1860034479021023257),(1557,4503234731599910820776388678795406),(1558,819285),(1559,1736804),(1560,1022440824767094985),(1561,1540300898059345942),(1562,423386197889835039),(1563,4685981954810124247071),(1564,31133418915280303409061913),(1565,34155991763780352061521928),(1566,968389381894627481),(1567,4685896380920115945497),(1568,1261030437329993745),(1569,950360688592978068),(1570,1148554810352271544),(1571,574474002033391393989526339718),(1572,136904768413865),(1573,572010484828921881),(1574,77380144799411770892746909),(1575,66498779337645340180627590),(1576,1396163716931960851),(1577,7932928713543084351635),(1578,9408965504507206680751),(1579,7010555477762455486575),(1580,8855148803293056737310),(1581,279256165937184790),(1582,571990141716267030),(1583,1040455223679312073),(1584,1720444884026613847),(1585,2576128491667288936085707345477676),(1586,8634089656273022886021),(1587,1261055726500126728),(1588,193520556818509),(1589,175930383761439),(1590,136904701305001),(1591,75264413961639477590433975),(1592,900799098633592913),(1593,14906410421716219519017),(1594,122060220588179),(1595,8154384229017440518280),(1596,824258249356419222),(1597,119687567288493311217205314),(1598,990909029500002437),(1599,8117526773515532419205),(1600,7859137233649826865285),(1601,1071983720075411495),(1602,89464348029142593159110664),(1603,7859159753297432412313),(1604,1071984270166999175),(1605,2150187984958800258232302042628102),(1606,1860034478551121945),(1607,5050909320894186727920939218616524),(1608,120960709206149),(1609,2150158270771006118244577152786476),(1610,140754199961753),(1611,999917328065093785),(1612,1035941177416278183),(1613,7859159753297432559769),(1614,1860043276791914518),(1615,572008835561480217),(1616,210015244632123),(1617,122406174390860263425384454),(1618,99135754491495030840434713),(1619,13577312604388730732585),(1620,1441214007326769193),(1621,1010265462141191375150966882370),(1622,15089828501747556081668),(1623,11437445230550092947478),(1624,1441220607819104301),(1625,11437373169105750794247),(1626,1819524075560099884),(1627,7268845915344198598789),(1628,1396207697866973206),(1629,9408924972110761615519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751469,get4 s2751469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b265ec0730f0d 0x23ba00ec019003a 0x15265fc823066a 0xe3c3974cc1813e) (w 0xaac04e4385870a 0xaae32386cc813b 0xc62661c1430f0d 0x68c1da41318262)) (q (w 0xa2e21a828a998b 0x26aa3f5c4350fd5 0x10d457d49ab886a 0xa5e21a829695f7) (w 0x2932524c4351491 0x10d45c14a4d886a 0x2db621a8b6c9707 0x2a46cc43511b1))) (q (q (w 0x10d4008400b886a 0x5621a80148023 0x2d9a452c4351149 0x10d44d34b67886a) (w 0xfbe21a83ee934f 0x291a267c435099d 0x10d460f4a47886a 0x319621a8c64983f)) (q (w 0x1e1a178c43505e1 0xe2452a4435826e 0x332600a8786998f 0x12a424e8c1f0016) (w 0x5400887c69997 0x19dc36547c78016 0x170e11a85c2999b 0x333e10c82150615)))) (q (q (q (w 0x1d9a668c11d02f9 0xa2a669c00b002a 0x30ac0f74cd5874e 0x1b4a615c13d0152) (w 0x28de33d82ed146e 0x332600580111991 0xd861b0836714a9 0x31521b3c3711055)) (q (w 0x7e43ed4c55874e 0x7fc3ee4cd783e6 0x2fa66bccd7104e 0xe6c1454cd98146) (w 0xe9c57d439b8742 0x330e66188ee99b7 0x912669c01119a5 0x9166288131054e))) (q (q (w 0xa9635b82a50765 0x337609f81fb02f9 0x176a623cc470bb9 0xe044ed4a3d947a) (w 0x2e665cc8a9893b7 0x176a350c6050d41 0x19bc5704cdf8c96 0x1bdc4b94ae18516)) (q (w 0x61e23481868def 0x231a234ca031845 0xdc442248c78c12 0x1ec03887869407) (w 0x1dac09b885e99c3 0x33963a887b699c7 0xc62673c741113d 0xfac3724ce98702))))) (q (q (q (q (w 0x25ca675c54b090a 0x188c3ac4ced87c6 0x14cc29d80148eb3 0x199422f866099df) (w 0x23a6474816c88bf 0xee2678c06305b2 0x195c3694cf38596 0x303e607816c99eb)) (q (w 0x1052676c9b719d9 0x32743844cf78ebe 0x15842b58874993b 0x27ee4fd8c2299f3) (w 0x10d2611c2cb0e5d 0xf9c2f24435827a 0xbc61cd82f099f7 0x1e1a67eca290785))) (q (q (w 0x30d267fc149029e 0x12bc2d94c358716 0x2fd602b8bf49a03 0x231a605cc0b0769) (w 0x15bc5ac4d038686 0xa8e1d282a296b3 0xfae1f683eb12b1 0x31a682c67f0bc1)) (q (w 0xe0c6634d07814a 0x34261c9884c998f 0x5a2685c3390d45 0x7d405f4d0d8252) (w 0x305e60b889c9a1f 0xcb2370c7b30dc1 0x28d2688c25901a2 0x13c2ee4d138c76)))) (q (q (q (w 0x28f651e85dc9a2b 0xbf268bc12910cd 0xe7c66a42fd8e6e 0x1cde1f38a92873f) (w 0x2a4e40f8c9511d5 0x305a66ac4a10181 0x15b42d44c178cee 0xe6c3f54d19893a)) (q (w 0x346e24385908fd7 0x347619d813f0301 0x5b268fc06117c9 0x19c1e54d2180b2) (w 0x1f1e2ba87c69a47 0x25c2691c4911a45 0x28ae3098b951456 0x1c225cac11d0ef5))) (q (q (w 0x2b7c4c14d259852 0xe1200ec019003a 0x91e1c5838f048e 0x274a1c2c6350c6d) (w 0xbac64046358ca2 0x21462be88508c6f 0x24e21f8c1fd07e1 0x2bec5704adf8db6)) (q (w 0x26ae66789aa95c3 0x30aa640c3bf1915 0x18443ac4c2b801a 0xfae1df83ea8eb3) (w 0x2db21c2c6130709 0x41224c8b999e 0x91629782ac8003 0x28ba156c5e7170d)))))) (q (q (q (q (q (w 0x86451b4b87867e 0x30ae21c8c2a946f 0x33a2693c3410c91 0x19c0b54ce9937a) (w 0x2ac6558870882d7 0x45c13f800d1a21 0xcdc4d98309184e 0x1cac5b24d1185d6)) (q (w 0x98e131874696cb 0x3422694c06302dd 0xe344ef8aa50ab6 0x34ae33d833093bf) (w 0x2a696c0a303d9 0x1912697c4a9093a 0x8f453047ad8f5a 0x23a603088e894c3))) (q (q (w 0x33d250dca1b0771 0x335267ac57d074e 0xf9c37b4cd5814a 0x30a43a34d31847a) (w 0x34d6659816c9a67 0x1d1c3a589bd167e 0x27e64fc85929a6f 0x34e616882cb0e69)) (q (w 0x18c419883810d75 0x4742ee85df0cfe 0x278c55a84ed07c6 0x275a198c54d136e) (w 0x13144a549d78246 0x34ee34a88ae9297 0x25a269ec22517c9 0x1bc6604d3f8d2a)))) (q (q (q (w 0x350612983ff029e 0x16444d1c9a302d1 0x13926a1c54f0252 0x1a543b54d458056) (w 0x86410b832c9a8f 0x233e69f88ce9a93 0x3023f5cd490fd5 0x6fc0c881dd18ca)) (q (w 0x319605281ee83bb 0x2940f7846d018d 0x35262a687969a7f 0x17826a5c2b10515) (w 0x197a28cc51908d6 0x33dc387448b8916 0x197e6948063092a 0x29561b1836d14a9))) (q (q (w 0x3184217861f0915 0x187e22683de8917 0x1172630c2c90771 0x4bc46b445d81fa) (w 0x1c7c00048d78a9a 0x104a000c72f0dda 0x4b46904413888a 0x11160978c32825b)) (q (w 0x9b238fc54d16a1 0x1c9c3a782fb85f6 0xb540b6870f0e22 0x249c2f9891e96a3) (w 0xefc55a4c3388ca 0x130c22083c2877f 0xffc1ed83d7098a 0x10ac21684df07ee))))) (q (q (q (q (w 0x85c1e24ab58c06 0x19f426285dd0eee 0x137c2728025083a 0x2fe255ac603156a) (w 0x2fe61dd83b5070e 0x2d4603385fb16a1 0xbea5a6c12f1699 0x164217dc7510e56)) (q (w 0x1d8c3ca8af509d2 0x124416a8b5105f6 0x160217dc5fb00ce 0x331a3b1c4310866) (w 0x940604af58eba 0x725a8c3df0052 0x1f8a00ec5fb003e 0x22d200fc2d505b2))) (q (q (w 0x30267bc01f16be 0x11bc0084d21813e 0xd0c5db4d29889a 0x353e26184dc9a9b) (w 0x34fc0f48a8b03dd 0x4bc5754a8b8146 0x21e64de887895d7 0x201a067c0cf1675)) (q (w 0xea259dc133025e 0x1df269fc27f0502 0xca41958235023a 0x3a417e816e8efb) (w 0x1bbc20a42fd86d2 0x3546446811a8ddf 0x293a6a9c5611459 0x1a1c4aa4d55847a)))) (q (q (q (w 0x1a1c4b74d5792ba 0x356e34388889ab3 0x1bda6aecd2502d9 0x10142f04d5f847a) (w 0x25a232ac65504a2 0x12742d44d618d0e 0x359625485a89ac7 0x359e614870918cd)) (q (w 0xbf26b4c23d12ad 0x248c13642fd844a 0x11041e24d6b96be 0xe2c6928d0c9adb) (w 0x1c2467685de9a1b 0x4bc592816d046a 0x34962f78d3099db 0x16c2698c0a908fd))) (q (q (w 0x15f43e34d6f8ad6 0x31ce52a8c728f8f 0x12246b8c5290b25 0x35d616383b89ae7) (w 0x31ce6398d778712 0x2fce10e806517e5 0x1e226bac3911ae9 0xb741454d7990f2)) (q (w 0x39607380e485bb 0x2db2073c29505c9 0x2db60858335027e 0xeec1da82d1198d) (w 0x35c62468d7085a3 0x13465df84d10389 0x2e325dfc05d1959 0x278c5e44b8d80ba))))))) (q (q (q (q (q (q (w 0x14be29789889793 0x26262a2851d0b19 0x2e2a3b6c0750ed9 0x35ee2c8858d0a3a) (w 0xb4452a838919e5 0x2b926bec76519e7 0x29541684d7f8072 0x18e631c869a85a3)) (q (w 0x35f252ac4a117b1 0x12846834bd99ae2 0x360643c87ba9a0f 0x2bda6c1c00b0789) (w 0x130c5854af787ce 0xda61b483b49617 0x361624f84ab0015 0xb42608c05f1821))) (q (q (w 0x90a168c1690eba 0xb42121c3e71552 0x19fc44c42d19a6a 0x361e1c68c289a6b) (w 0x90a682c65b1a09 0x17c3c489b714a2 0xf9c551859100b6 0xbee17d8af28487)) (q (w 0x27626c4c7fb0e11 0x1d3c6be49d9823a 0x35e66bc88c49b17 0x124416a85b71305) (w 0x16de3d9875f0e4e 0x228e45d838d1145 0x13da45dc6951179 0xc8c36748bd8ace)))) (q (q (q (w 0x2aaa4c1c5670d4e 0x31be3968c6f0d82 0x13da6c6c68d12c9 0x150c35d4d8f8982) (w 0x36461978a530702 0x8ea6c6cd8d1309 0x1a444b6423b846e 0x263a6cac6951b27)) (q (w 0x16aa6cbc95f0db6 0xcb26ccc5630a62 0x1fec5194d9b85d6 0x28ce1c58a948ff7) (w 0x2a5630e85f30cc1 0x1d1a6cec6931289 0xe341da8d879b0e 0x15941fa84f69b3f))) (q (q (w 0x368e00281569b43 0x2c2a1eac06707a9 0x17ac2084b0b8a6a 0x5540a683c08823) (w 0x5b400c81689b4b 0x9041f686f69b4f 0xb341b789f48483 0x27d61c68ae287db)) (q (w 0x318e1b7836518c5 0x2cfc5cf8da70de1 0x36a63a3874b137a 0xe42da8b351691) (w 0x2cc2c84035806a 0x30a4384878902da 0x35fc0b64039825e 0x1c4c5cf831d1b4e))))) (q (q (q (q (w 0x10bc0e487950e82 0x1cbc39a80390a96 0xee41b783650592 0x34cc0978925076a) (w 0x1384284853e8073 0x4dc3f0450989ca 0x206040807d0fba 0x215c3f681370ed9)) (q (w 0x60c0be887f0102 0x1db628d842e8103 0xb2616482cb0935 0x1e8a24dc68109ed) (w 0x96c30647dd8db6 0x1e6629587988fc3 0x5b252bc3e714ad 0x34ce08e8b35993a))) (q (q (w 0x5bc08e80df1355 0x32740b449ab82da 0x5c4554c9d81d2 0x85c10d85dc9aff) (w 0x20ca441c88307f6 0x1a4c44448339a8e 0x8641a0830b0ede 0x3c4198215001e)) (q (w 0x202444b80130012 0x85c0078c46842b 0x1bf42ae42198436 0x8566ad82148437) (w 0x14922aec97f07bd 0x102c27f45258a86 0x1b3c36886790c9a 0x243e5889a8dfb)))) (q (q (q (w 0x1182004c00f0026 0x2f92230c2d50c66 0x286c18c476f85aa 0x202629c84e48f97) (w 0xa0a419c56714bd 0x14c42d648978d52 0x2f2a5f2c55f1437 0xe343e54c478a72)) (q (w 0x176415d865a9a8f 0x180c44c42bb8bba 0x36ae04781bc9ab7 0x2eda6d6c53909b9) (w 0x7ec6154daf867e 0x15945934c2b8ada 0x36ce2af8b269b63 0x2d626dac10909c1))) (q (q (w 0x2d626dbc6d90a72 0x2c4384b598dae 0x12a460f80151b73 0x16b449885b30ac2) (w 0x1bc6904dbb8dae 0x1d244e286ae9b7b 0x1abc3e48b909b7f 0xf826e0c3710f93)) (q (w 0x13826e1c60307ee 0xc3c577c97f15de 0x15762ae8b229b8b 0x1d926e3c5cf132d) (w 0x162c1364dc98a96 0x152c1f289ae84db 0x372e29385928b17 0x15c2154dcd8912)))))) (q (q (q (q (q (w 0x3746692892c9b9f 0x1a9434086071b89 0x2e445824dd38612 0x35160178d449bab) (w 0x1e126ebc57317d5 0x3512249c4931412 0x2826084802316c2 0x1b926ecc54f14ad)) (q (w 0x5b26edc54b0906 0xac2704ab19562 0x2262015c4c1005e 0x14d40054d159a2a) (w 0x10044d64ddd8a7a 0x14dc298800a935b 0x14dc6804ddf9a8a 0x9a626282689a03))) (q (q (w 0x1aba640c4631901 0x12621b9c3730c4a 0x1984331862318f6 0x1d4c3d587730c8a) (w 0x974231803b0eae 0x314415384ef047a 0x4bc0018c2517ae 0x31ca01dc05d00b2)) (q (w 0x157c5f5425d8eba 0x118e29a84de854f 0x330224cc1051011 0x27c5468a8b055e) (w 0x188e19d817c89df 0x191626280ff09bd 0x265c331c64912bd 0x8f418b84f28ea7)))) (q (q (q (w 0xf9c099855b1172 0x340c4ef898e862f 0x84218bc393062e 0x35344c788b905aa) (w 0xe4c18b89791192 0x32da108c92b0ab6 0xc5e4c584e10b4a 0x2ab4279c69511a5)) (q (w 0x1e341e247579412 0x1d5c6108681098a 0x25b464a8163042a 0x1d5c34a8a308eaf) (w 0x1d4c10888ef12da 0x137c012890a8423 0x14e424c887f0306 0x8444a847538402))) (q (q (w 0x7ec2d288691482 0x2a441738ce10306 0x28c446985870d46 0x2fda108c4cd0df2) (w 0xf0421180d715de 0x16940be887f0306 0x139206bc4df1646 0x2fdc43f887b0b4a)) (q (w 0x1a0426283c51622 0x310c18b40d781ae 0x1a9406bc0d71412 0x234c5188211175a) (w 0x84644d84cd0df2 0x1b2c19185cd1685 0x1b4218bc5670d9e 0x2d7445e862b0646))))) (q (q (q (q (w 0x2aac18b86791712 0xc5e32485670dae 0x1d5e21884390a7d 0x133e26783f50015) (w 0x137a3b9c3d50b21 0x133428b852b105a 0x20b621c88969013 0x2be244bc9130235)) (q (w 0x18d2485c8f519ca 0x26f41a546358dae 0xd2e1f1872309fa 0x31da489cccd0bc1) (w 0xe3444b440d881a 0x1e245ef49df8c66 0x98c1dc4a099852 0x303a131c2d50726))) (q (q (w 0x232c4694a31823a 0x125624a8c0e9197 0x19e45c4862b1179 0x54c52f4a8b8ace) (w 0x2a462038914951b 0x205e34f881709ed 0x59a591c6cf0cf2 0x26f46284b4381be)) (q (w 0x14c13743eb87d6 0x164a5ebc5d90bb6 0x2ed420549a39346 0x16c5724c778c36) (w 0x18e42c9405b80be 0x18e62608db480bf 0x11ac4dac9d31369 0x18746534c7b88de)))) (q (q (q (w 0xe2c6574ca78be6 0x10e42af8be0995f 0x333625a8b20996f 0x1cd25ffc43117fd) (w 0xe2c3de43918722 0xbcc0a6832c8f7b 0x42608487be9a07 0x13e41f185431545)) (q (w 0xb4c07747bf89f6 0x15262a48a349a9b 0x2cac52f80d10785 0x64c1334db59b1e) (w 0x99e29a8b088327 0xee41dd838f1511 0x36d4520438f97aa 0x154a544c4c11316))) (q (q (w 0xe3457c45538906 0x16b410184bc9613 0x12f636486c30b52 0x1b261ed8da517b5) (w 0x179668487cd0bc9 0x1f3645c83431045 0x2f6e1a682951a95 0x1a6a684c4ad1b79)) (q (w 0x61440e45fd8bfa 0x26405081cb0f0e 0x30546c7847f02b6 0x46c2e2863107c6) (w 0x1cf439f879d0e36 0x21a41c58be9024e 0x33242d1859903fa 0x23bc11e85370a62)))))))) (q (q (q (q (q (q (q (w 0x25e445c85e9122e 0x285c5d688231556 0x1b444cb41858b4a 0x11fc18e81db071a) (w 0x46c4a88631025e 0xf8c4de8a511b1e 0x81c13580ef0e46 0x1842f4823d05a6)) (q (w 0x2eb40c288231002 0x245c50b88ef1172 0x33242d185990a72 0x2aac4bc85370a62) (w 0x20a44a841858b4a 0x6160c284f28397 0x24ba0edc4cb14dd 0x2da443444cb9b3a))) (q (q (w 0x20a63868b908e37 0x1e143fe4a1780ce 0x2bbc1864785916a 0x2da60a18b4e94df) (w 0xbac58888d91915 0x3ec086887091b3 0x1c363868a9a9a97 0x2a6e4918b5f04d5)) (q (w 0x367605284a50185 0x29726dec0c30415 0x245a52ec253080a 0x19f42704de18dae) (w 0x19a40428021113a 0x18042128429096e 0x2db63178b6c9bc7 0x379621884330afd)))) (q (q (q (w 0x2b965c6812d15c9 0x2eea50ec2031439 0x31a42c685910a36 0x2eee0fd8d1c971b) (w 0x21d6298853710e9 0x2a3268ec18f03d9 0xbd40c94a8d8ad2 0xbd629b8d648327)) (q (w 0x18d26b2c4c71b65 0x15dc63d46358ad6 0x99e261826698f7 0x26d257bc5ef15ed) (w 0x42c2ae45778aee 0x26d62188dc28abb 0x23626d9c3e51bb5 0xb4c68f48d9999e))) (q (q (w 0x23a616988e8999f 0x134213dc27b0591 0x18c24a42c98222 0x9ee13d82ce892b) (w 0x122a167c5f70b6d 0x3c4469448b8be2 0x1aa46a944d19046 0x29345bd45b78db2)) (q (w 0x18661b7861896f7 0x17d64b685f51171 0x1f125aac27f16a9 0x1f161e183c5187a) (w 0xc6261ec12f0f2d 0x24468443498692 0x2d6629c8b589a13 0x2c3a593c567164d))))) (q (q (q (q (w 0x2e8a602c38d180a 0x32042764ba381fa 0x238a276c12f12e6 0x2f6c0f64c818d1a) (w 0x36e06d818d037a 0xb921eac3d5159d 0x25b2172c281050a 0x2eb44694d1f8eb6)) (q (w 0x286e2b18a1a9aa7 0x370e108834113b9 0x11ac5b98d8f0395 0x332442484a3094a) (w 0x165422785310a72 0x212426081ca8b2b 0x11345b9849909ba 0x19020e5c4af0962))) (q (q (w 0x25440828b8110da 0x3324261855f09be 0xd0446985ad1262 0x21a464a88ef0422) (w 0x20044e189508933 0x8142ce884914be 0x72c24c820102ee 0x325447788690b2a)) (q (w 0xd0446981630f9a 0x15a443441cb8422 0x1d0444f8b1512a2 0x2edc4bc884d0fae) (w 0x150c463898f071a 0x157e3038b168933 0x1a8c0bb81cb0b61 0x159c36b8a5f13c2)))) (q (q (q (w 0xdf20e5c82314e2 0x16c418681d71a7e 0x2bbc63d867b0d56 0x1c1c66486cb0da2) (w 0x311c29b85310c56 0x363c52f8b2b05ee 0x1b5c44d84c11512 0xbde58388d30ace)) (q (w 0x24ac03386e3157d 0x2fa459088688b2b 0x1e8403087411002 0x13dc1f185c501de) (w 0x263c11e867905aa 0x157c4b689790506 0x159c36b85951556 0xcfc45c8b070bc6))) (q (q (w 0xbdc49f88d30c92 0x10e42a0459d8622 0x145c2d1859d0862 0xbdc49f884901d6) (w 0x107c4c1484d8622 0x65414584bd1a7e 0x7441ad80d5057e 0x1aa45d286cb0d9e)) (q (w 0x2fac4e484c7176a 0x16a463d889b1992 0x1a7a06ac6d70ace 0x74636582830b9a) (w 0x178c08e86e30929 0x263c33c8b0716ba 0x24fc2588801095e 0x12a4495889b1512)))))) (q (q (q (q (q (w 0xd6e36b85670b52 0x1b8c27e85f11461 0x18c1ad81d112da 0x2a2449f82011046) (w 0x24ac63d84811136 0x2004257898f0952 0x159c2d480d50962 0xc3408b83130dae)) (q (w 0xd34469833f0462 0x34fc1d486f9000a 0xafc0eb832302ae 0x13244e981770d9e) (w 0x22f424d86490cf2 0x159c36b8d8f09fa 0x16540758848822f 0x16a445c85170a76))) (q (q (w 0xa0c49f86670c12 0x2c1c31585cd1656 0x1b5c2b386cb0862 0x72c6a941d1822e) (w 0xa0a0e5c6d71046 0x1b5c0e883fb07a2 0x10c408b81cb0ace 0xa0e37c884c83a3)) (q (w 0x9fc11743138396 0x1e1c3688b230062 0x245c63a83230232 0xc414188ee8063) (w 0x10842d4853b08b2 0xbd4665855f0836 0x10cc0e581630dae 0x268433c8b5d0c92)))) (q (q (q (w 0x159c0e88b89160e 0xc4a018c431022e 0x75c0ab835b19de 0x18ac18b86d111de) (w 0x2c1c5ae80310816 0x45c0e886791712 0x58c2b386d70862 0x1a044d640318396)) (q (w 0x87411e830d12f2 0x184169826d164a 0x19242f1833f1172 0x1be41c588d3160e) (w 0x33240e588ef024e 0x245c594411790d2 0x6dc40081170dae 0x16c410181f7036a))) (q (q (w 0x14cc49f8cc918f6 0x45e2b386d70a72 0x46652f82a70a81 0x1aa454584cf09ed) (w 0xc8c36786d10cf2 0x159c36b8b070c92 0x150437c82f6836b 0x159c08b8119036a)) (q (w 0x199c40b41d19136 0x3ac37c859d160e 0x1b2c367893f057e 0x10e426386a90a62) (w 0x4640da88ef03a2 0x226c28b81171092 0x3ae0e585670dae 0x1b5c07580d50b59))))) (q (q (q (q (w 0x113c2d840d58ace 0x35401880eb8b5a 0x21a2018c6d70ace 0x84468f40d5941e) (w 0x4bc62488ee822f 0x254445c81171046 0x32b42ac848a8233 0x1ebc3e98c111532)) (q (w 0x1e7c528879d15ba 0x208c4cb8cfb0c66 0x2cb449f82110cc6 0x25b42c38911130a) (w 0x25e44c7892b07ce 0x178c30586050c12 0x4664a888b90232 0x27ea0dacb871651))) (q (q (w 0xe4435b41cb871a 0x1e743e9848b1942 0xbc4146896d055a 0x2b242ac81cb11de) (w 0xf9c48787af1532 0x254444d8911130a 0x25e433189970c66 0x223c3d041d1976e)) (q (w 0x1f5c587422f871a 0x23bc178cce70507 0x744495860b1892 0x263c4bc89970c66) (w 0x231c5db86631046 0x22e42c38d1f0422 0x23ba08cc11912a2 0x198c68589970396)))) (q (q (q (w 0x27cc350892b12f2 0x4744a888b90b0e 0x43c0ee41d18232 0x32744248539011a) (w 0x7f431b807711a6 0x53c0a488010f0e 0x72c3d788ef1766 0x17ac54c890f1592)) (q (w 0x2edc4bc863307ce 0x365c08c811d1172 0x74436b89970b0e 0x1de4958d1f12a2) (w 0x1de03b81171045 0x46610881b5127d 0x18cc08c82f11045 0x29b4624897911de))) (q (q (w 0x365c4cb80770c16 0x161c4a881d10dae 0x8bc2e040779172 0x13e427b811d07c6) (w 0xc44cb86330932 0x46626088c7131e 0x14e44248a5906d1 0x130431b898b11a6)) (q (w 0x265c54688690726 0x369427d41b58062 0x165c2f284dd07c6 0x6d46108db50a86) (w 0x4644778a8d10d2 0x265c517889b0982 0x1a8c463898f0062 0x25b45db89790bc6))))))) (q (q (q (q (q (q (w 0x1d6c45c80770d4a 0x8443ad407792da 0x1de4b680771046 0x22e403b833f13b9) (w 0x46616c8ab880ef 0x6d61c580671acd 0x150c2b78c3510d1 0x7462fb8c848397)) (q (w 0x7765808dc3127d 0x8be09780671ab9 0x265c1c681dd1046 0x347a0e5c0770396) (w 0x16e46b542f18a6e 0x25b424084b1181e 0x1a7c3ee85a90bc6 0x1dc1c6822e85ef))) (q (q (w 0xbda189c823045f 0x1b5c0b6870f0e4e 0x25e41788313132e 0x208c0978d2500ce) (w 0xbc60e5840f00ee 0xbc408bc341022d 0xbde0338c0e85e3 0x13ca08bc1170625)) (q (w 0x25b411788230682 0x263c16a81d0845f 0x1cf4464872712da 0x34940338c2512f2) (w 0x84408b882311a6 0x1dc580893f045e 0x14dc6644117871a 0x8461af8ae283a3)))) (q (q (q (w 0x2ad426f84c31995 0x1dc16a8d46845f 0xc4e0ee8823025e 0x208c08e812701a9) (w 0x14c40e840d583ba 0x26b460485431512 0x1d1c4de898712f2 0xc4c4a884c10772)) (q (w 0xe3403b889b05aa 0x157c65b8cc883a3 0x263c3d18d011582 0xa5a189c5871b2e) (w 0x2b7c2988cc908f2 0x24ac30384b3144e 0x34041898951022e 0x161c0e8898f1b2e))) (q (q (w 0x2c9433b8c82852f 0x11ac23783810d96 0x25e42988cc9174e 0x349417885b10b5a) (w 0xc441a281cb00ce 0x4bc36b807704b6 0xa5c4cb803112a2 0x332218bc1dd1046)) (q (w 0x14c429b8ccb1ade 0x1b5c18b892b1b76 0x25b214bc297132e 0x263c4bc8633112e) (w 0xe3403b8a2114da 0x1f2a18bc649132e 0x130418980d505aa 0xc5c495811712a2))))) (q (q (q (q (w 0xa5c3248997071a 0x1694544429780ee 0x166426f43138b3e 0x59c1f180df1b1e) (w 0x1cfc3ce87110b8a 0x25e411e831d0e7a 0x7442f1898f0f46 0x130406a83130d3e)) (q (w 0x226c1c6811712a2 0x208c03b8067052e 0x194466440d583ba 0xe0436786d10d52) (w 0x25e438489bd0632 0x72c69282f102da 0x198c4a88345025e 0x3544cb86d70062))) (q (q (w 0x1dc12d858700ce 0x35618881dd1046 0x284417a86a91991 0xe2c434856f1a32) (w 0xf5c66441178702 0x16a4213856b0ac2 0x1841f18801096a 0x1e7413585c500ae)) (q (w 0x45c18e873d0e4e 0x25b44bc8185047a 0x1b5c5838aab0bc6 0x1dc16a81d1132e) (w 0x4bc06a892b052e 0x2f4208bc1dd1046 0x161c08b898f1b2e 0x263a08bc0d51256)))) (q (q (q (w 0xc42af899703a2 0x354495811712a2 0x109422a83e081ab 0x35606a8d1e822f) (w 0x21a20c2c0610b95 0x47413641cb8e1a 0xcdc5568c8b043a 0x19c06a88ef1bc2)) (q (w 0x25b42fb81dd1046 0x13cc0e8c92b00ee 0x37c03b896d05aa 0x365c48b84f2852f) (w 0x25b406a88ef0b0e 0x234a14bc29705e3 0x208c03389171a7a 0x1dc4b685f703ba))) (q (q (w 0xa5c06a88ef1256 0x4740a781ca852f 0x44c3068787169e 0xbac17381d10d4a) (w 0x265c34a88d3066e 0x197416a82970dae 0x1dc495806704b6 0x24fc4b681dd1046)) (q (w 0x72e06a88ef1602 0x80c25c85390b65 0xb4c17e88011092 0x365c48b829711a6) (w 0x24ac03381cb131e 0x25b40ee882300ee 0x3544778b01127e 0xcdc46c41cb8b0e)))))) (q (q (q (q (q (w 0xa5e36b8ccc83a3 0x364196815f04b1 0x2d543f288f9023a 0xbac19b8d1106be) (w 0xcb452885c285eb 0x1f941dd811d0e8e 0x114461880085fb 0xa4c196804b199e)) (q (w 0x33fc3c3821d0536 0xd7c4d98af1184e 0x96c17a8b7105fa 0x98c43482d505d6) (w 0xbc453689790c66 0x265c19b86a50bc6 0x208c03b88d31bc2 0x23bc0e586f903ba))) (q (q (w 0xd7c17e42f581aa 0x25e431982d505d6 0x1a942f182f114da 0x265c0ee8823066e) (w 0x35447781cb1bc2 0xbf637c88d300ee 0xcb45ba8ccf1001 0x1e1c10e829b0526)) (q (w 0x2bc46138a3919fe 0xbd40fb82fd1366 0x25e4319826310d2 0x265c3528a6d0bc6) (w 0x234c6f0833705d6 0x208c03b825b0df2 0x72c06a88ef03ba 0x29dc507429b85e2)))) (q (q (q (w 0x18cc131886902a6 0xcdc536897905d2 0x23bc03b825b1136 0x265c17881cb01aa) (w 0xbc21340318062 0xcdc1758aad10de 0x212429c8c7e85d3 0x234c26880e9127e)) (q (w 0xa6c0e581dd1046 0x23bc03b825b05d2 0xa6c06f81cb01aa 0x1dc10e826c85d3) (w 0x286217ac1dd1046 0x3a449f88490a72 0x77441188d309a2 0x2ab217ec29b0396))) (q (q (w 0x2dcc03082fd05ea 0x208c17484b51002 0x72c06a88ef03ba 0x17b414d80df0cba) (w 0x2252174c2f100ee 0x277417ac33705d6 0x23bc12d811d05d2 0x1dc14d80df01aa)) (q (w 0xba40e889dc85d3 0xa6c06f80d511de 0xba619b8a6c83a3 0x24fc4248539045d) (w 0xba446984d101d2 0x35447781dd1046 0x3a614d80df0396 0xe6c3d08b650651))))) (q (q (q (q (w 0xc431981590b82 0x28a410e800705aa 0x2c4417a89971916 0x378419b82eb155a) (w 0x17b40e883e313ba 0xa6c06f80e912f2 0x77406a88ef05e2 0xc644d807704b6)) (q (w 0xc403bc9051325 0x1c4c3ca8bc881ab 0x1f465e40e98e12 0x72e1698bfc80fb) (w 0x7e43ef84350301 0x2b6402b80651002 0xd0417c8d53160a 0x77630386a483a3))) (q (q (w 0x8be35485750d9d 0x23f414dc1391985 0xbd63048b1c85e3 0x18c44f8851710c5) (w 0x2004369868105b2 0x10d40fc81d711f6 0x295c6ec854310d2 0x5fc0c188c1023a)) (q (w 0x17ac4fe8ce1132e 0x28bc49582e70922 0x2edc4bc82f5131e 0x2c0449f803112be) (w 0x1d446be42f5867a 0xbc447742fd8a52 0xc5e17a807685e3 0x2c441a88b550515)))) (q (q (q (w 0x131417786f31476 0x4243408a8486b7 0xa6e14d88ee86d3 0x2dc435f887f0f0d) (w 0x1d403587868723 0x51409d8786883f 0x264c2fa869a88b3 0x1eec4cc835f1ba6)) (q (w 0xb544de898f0e8e 0x24fc1c58315063a 0x67418b88b91602 0x17d46c0869a8917) (w 0x15743408892892b 0x12544c9449994da 0x8f44bc8499097b 0x10d4434811d0916))) (q (q (w 0xc5c45c8b01127e 0xa6c0ce845912a2 0x122c1a084bc8917 0x21a422c8951062e) (w 0x122e0ce829b086a 0x27c225ec34100ed 0x257a263c4c30a62 0xb9c67044d181aa)) (q (w 0x42c19e87390306 0x264c2fa87bc89e7 0xf244dd89790932 0x254413488690a9e) (w 0x11643c3829b086a 0x15c1b4892b06be 0x60c1c88c87023a 0x1344085817d10fe))))))))) (q (q (q (q (q (q (q (q (w 0xda625e84f31172 0x5fc0418b7100f9 0x20e25e807d8216 0x281c28b84f50b19) (w 0x25443e08be70982 0xd044c984950bfa 0x21a4041892b09a2 0x28ec20f43919172)) (q (w 0x2be41da880106be 0x28ec0db835a897b 0x6dc6e2435b8c8a 0x21e44a88be70982) (w 0x1d1c1ad841f0416 0x161c44d838b097a 0x21a4041836909a2 0x42c1c8817f1172))) (q (q (w 0xb9c670817e86b7 0x23621c8c10b067a 0xe441ad88ef197e 0x20e08581630106) (w 0x30744c985f51755 0x113c06182c505ca 0xdf428488f9015e 0x1d5c10580d916aa)) (q (w 0xd7c4e58d45036e 0x83c5fb8b11179e 0xa6c17581390286 0x161c08588ef05e2) (w 0x20c0ba817709a2 0xd7c4d4414386d2 0x25441da8b37028a 0x4740858495026a)))) (q (q (q (w 0x307404d41358716 0xa545f0849b0186 0x2acc1be80af0a0e 0xbb41058b550eae) (w 0xa44d4830b036e 0x11641ed8455005e 0x2f9c59b84c1028a 0x5dc26885870216)) (q (w 0x26e1b4808302ea 0x8f440082d30629 0x1264424897903fe 0x264c04d81610916) (w 0x21a4085838b026a 0xda40418177023a 0x4d645c81430622 0x28bc4958c71106d))) (q (q (w 0x25442a782f503fe 0x264c5db809b12f2 0x4740bb8135120a 0x134408588690106) (w 0x1c0404e408386d2 0x1c0c57c8c73016a 0x16441f487950ea2 0x1946d982d30dca)) (q (w 0x218c17e87b68137 0x1b4c2fd8631177a 0x15144cb8b051182 0x31c46d9809b0a9a) (w 0x212448889851256 0x142204dc80105a6 0xf6c5368757081a 0x161c5d6809b18fa))))) (q (q (q (q (w 0x4740fc81c709a2 0x5d40ec8177027a 0x4fc47781d7086a 0x5044a883171172) (w 0xda404181f30216 0x8c621409b80ee 0x74204ec10b0212 0x25e411e83e70e6e)) (q (w 0x24144c9809d0932 0x13440bf807d1256 0x42c18b88b90136 0x1f61b4808303e6) (w 0x164428185291b91 0x1a6c3e08a0700be 0x121c4c48a3480bf 0x31cc1c4805f091e))) (q (q (w 0x1f043a88a0715f2 0x1a6c1b683630f86 0xd044c985f51756 0x1344488898500fa) (w 0xc5c45c82d31092 0x7e440081f30216 0x23ba02fc3690106 0x20c44d805f16da)) (q (w 0x13046eb8ab280bf 0x7cc04d805f12a2 0x161c08583690106 0x15f4277405f89a2) (w 0x41c07b8cfc80fb 0x17c68f408385d6 0x26e0a28bee80bf 0x2d60b48bbf02dd)))) (q (q (q (w 0xdbc3138dbf0775 0x2e2c6e54135859a 0x32ac2a58545085e 0x16c20984148287) (w 0x190c3d287a70e62 0x74616c872882eb 0x22020ecc3711b3d 0x180c481420b87fe)) (q (w 0xb361f28bcc8537 0x50a178c36515c5 0x8fc17aca071b52 0xb2c1dc83150e9e) (w 0xbd43a7423f825e 0x4bc69b42cb825e 0xbf61ee84e485eb 0x12c42c286d70b65))) (q (q (w 0xb7218bc4310866 0x7dc56242dd85c2 0xda634e870486b7 0xe462608db51841) (w 0xfa63eb87511611 0x1cea110c22107d9 0x92a1f6c3710a56 0x131461043e987d2)) (q (w 0x104e1c683b4881b 0xf9624183e51545 0x1b4a20ac5451409 0x2b0a20fc67909d6) (w 0x1cba21ac28b0cde 0x2e7c02d81650692 0xd2622084ce82cb 0x1ed2122c5470489)))))) (q (q (q (q (q (w 0x1a5446544418ad6 0x121e07f8bdc88b3 0x122e6b28db10021 0x217a247c54f0ee5) (w 0x236224ac01717be 0x4f467144bd866a 0x1f43b544d1838e 0x6440c6828b12ce)) (q (w 0x222450f81ef031e 0x24404784d103ea 0x130c1a780dc80fb 0x27c4b3828b0ed6) (w 0x22240f480a50146 0x99c1a9828a869f 0x2940f280a312ce 0x796048808f1112))) (q (q (w 0xd4e4ce814f0ed5 0x2c2c275c57d12cd 0xd4c5ca88e289e7 0x13cc281c96f09eb) (w 0x6e41a781e503da 0x6b40fa808f011a 0x15b44b345418122 0x52c3b545478ac6)) (q (w 0x15044a2855d82a2 0x7940f6854712aa 0x24404781f5069e 0x7960d681b9011a) (w 0xd3e2bc857312cd 0x258c03587211031 0x259c2368655018e 0x19f426184c5078a)))) (q (q (q (w 0x25541a7894509be 0x150605188890a8e 0x15040f5811d0421 0x238c1d5896f0146) (w 0xe6c1cf8bdb069a 0x6b40dd81e50702 0x23c0fa88890372 0x11fa0d6c08d0122)) (q (w 0xafc02a80b98172 0x440f78403056e 0x7043b5819102a2 0x6b404681f508ba) (w 0x6e6048834f0146 0x6e40d7855d03d5 0x23404881f5069e 0x312c47141b98146))) (q (q (w 0x7ac42885028377 0x14e40d7896712aa 0xb1462b41e58a6a 0x31a1a6c50f152e) (w 0x11fa159c4a50566 0x25bc32b82c30176 0x238c1598955069a 0x10c028804f1032)) (q (w 0x440ef84d106a6 0x28c0f2845d0ed6 0x24404681ad03ea 0x11c05c40518322) (w 0x15423580c68173 0xadc15f82b10172 0x644008805103de 0x79422e81c10ed6))))) (q (q (q (q (w 0x6b4046809103ea 0x1460dc89450146 0xd4c40c834d11c5 0xac415784ef00fa) (w 0x2514051808d03ea 0x2cca03ec95512de 0x1dc40dd40b98a6a 0x1ac05b80451032)) (q (w 0x2dc03e80c6816f 0x25bc0dc89450146 0x11e42a3895509e6 0x6b405c896708da) (w 0x1f6028809103ea 0x20642688a7f1841 0x267426288e31896 0x25bc4aa807d0ed6))) (q (q (w 0x251402884f30a8e 0x14604680910372 0x1f61cf857d03d9 0x312c4a2819317d9) (w 0xe6c26888e31032 0x63c4448d1d03d6 0x3084262876a816f 0x20640bd8a7f00d6)) (q (w 0xe6c0f388e31896 0x13d40f4406b9112 0x2dc1a7894500d6 0x14e44aa807d12de) (w 0x144145818f0382 0x294046808f1112 0x7d40d680b912ce 0x1dec47140518122)))) (q (q (q (w 0xd4c4b78955128a 0x13cc2a3834f023a 0x2440fa81ed03d2 0x3f43b5809f0356) (w 0x2512035c08d00a2 0x151c1a789550a1e 0x1d04318828280fb 0x4744b3831908fe)) (q (w 0x1f40f58a7b04ce 0x2ec158828b06ae 0x6ac04881f5058a 0x14407e876b013e) (w 0xe7c4b78381011a 0x2224035839b11c6 0x130c6d6407d811e 0x129425a896707be))) (q (q (w 0x1cfc563844512aa 0x10c18c89450366 0x7d40f5811d02a2 0x41440c81ab0122) (w 0x14407e876b013e 0xe7c4b78381011a 0x2224035839b11c6 0x251203ec07d011e)) (q (w 0x151c1a789551896 0xe7c471896f00fa 0x41440c806b0736 0x244047888900a2) (w 0x3f46174051985e 0x2bec6c988ca80d7 0x28c03581bd00fb 0x63402881f51112))))))) (q (q (q (q (q (q (w 0x113c2368966811b 0x6fc5ed8507018a 0x7ac0358889037a 0x63402881f5011a) (w 0x2fc02b8d5c811b 0x206406d88e3128a 0x78c0f381490296 0xe04046811d09a2)) (q (w 0x23602881f51112 0x24ca05bc50709d5 0x2bec58588cb0d2e 0x7b405280a312ce) (w 0x2de0fa8889016e 0x232c2a18d2d15f5 0x14f44998697187a 0x8441c6896f016e))) (q (q (w 0x2de28b81f51112 0x33bc052856d03d9 0x6fc4a280b712aa 0x3440a5881911c6) (w 0x7d408e84d10292 0x296046818d00a2 0x2940f480a300f9 0x2340c681f51112)) (q (w 0x1f403581bc80fb 0x14602881f5031a 0x1abc097844b0435 0x271438b89f50352) (w 0x1d1c4f18a150e92 0x1ae1c68371076a 0x1c5409782f10315 0x1ac296842f0436)))) (q (q (q (w 0x278c5cf8a150a0a 0xdc41da8747137a 0x14dc17e406b871a 0x2360a283ce80fb) (w 0x2fda052c8c11195 0x210a05bc2eb066a 0x4dc438407380e6 0x2ee29b8a228173)) (q (w 0x1afc629809b10e1 0x36e2b38b7a8137 0x4de30083fb09a5 0x5344f782a7099d) (w 0x62e300888282f7 0x64e26281591915 0x232a0d4c05f1045 0x6b619f81ab8d22))) (q (q (w 0x6ce6ba836117f1 0x347a0dccad11045 0x11bc25d41bb8d22 0x77e018895e8383) (w 0x1a3c49741e58d22 0x2edc19f845883cf 0x7020f4cc6d11c6 0x2e8c43841c188a6)) (q (w 0x10042bb42119432 0x19f468a42678ca2 0x10042b289ad09fa 0xac617c83448507) (w 0x130461080f90f89 0xacc01686388567 0xace2608a6d079e 0x35a15fc151079d))))) (q (q (q (q (w 0x4143a940d78216 0xd363478bb88633 0x34121a7c36f0e69 0x94c5a780471856) (w 0x9fc56a80f90ed6 0x2eec3f581fb19ba 0xacc4a280f510be 0xcec324896f0012)) (q (w 0x3d442f42b3963e 0xacc0a3813f128a 0x2c7c19d864912de 0x2c7c19d80090632) (w 0x206445782d5069a 0x2252159c1e90d1a 0x2dbc29c81111a8a 0x22a21a9c2eb066e))) (q (q (w 0xe6e1a983618d1e 0x2abc6b582030579 0x2b6c1c08ca90e96 0x8744e5835f15f6) (w 0xbac556830910de 0xcdc5368c330012 0x37c16a8b44857b 0x4746a588f70702)) (q (w 0xe6c15e8d4b169e 0x1a44465833705d6 0xacc0b181e9163e 0x23344cf8c26857b) (w 0xcdc47b8b4f029e 0x248c414439b85d6 0x377c0c9811d1b3a 0x322c5b589cb0056)))) (q (q (q (w 0x2d545568aef10de 0x21c44d9811306be 0x58c1738de10736 0x64e19b8a6d05d6) (w 0xd321d5c68d1079 0x7a415982bd0326 0x1a344574193963e 0x6ac0f481930567)) (q (w 0x2d7c2e541938062 0x5641948d9d046a 0x272c0158ddf023a 0x2ab464580d910de) (w 0x44c0338b5501ce 0x35c438881f1366 0x1a8c6f086a50736 0xbac004835305ce))) (q (q (w 0xcdc5368c33124e 0x25a409588b5119e 0x4ae58f81e90326 0x16420acc3a315b5) (w 0xb3c13684e90f1e 0x894248806705f6 0xb544b689511256 0x64e1ba88cb0d22)) (q (w 0x296c6198b1f066e 0x2c7c19b88cb0676 0xcdc46581e91a76 0x7a469d42bd963e) (w 0xbee58f83371196 0x164428b84811569 0xcdc22c43538b1a 0x4b437881428807)))))) (q (q (q (q (q (w 0x1d2c3a78b3f140e 0x25144b6836b1722 0x38c076840312ca 0x21a2071c3371196) (w 0x82c6a084811a86 0x14f452a8cc881db 0x15c07682110a6a 0x333c3b7886d1002)) (q (w 0x347c11285f31416 0xcdc465860312da 0x2d605a814281db 0xcdc465869101d9) (w 0xdd445f80e314d2 0xaf458f83371196 0x232c19d8a5b05f6 0x2032071cb1f066e))) (q (q (w 0x3b658f833b066e 0xaf6457868d1171 0x19c1ea85bb1875 0x348c53342fb94ce) (w 0x290454480df0a86 0x31bc61982fb0a2e 0x3b415e80090982 0xdd419b88cb01c6)) (q (w 0x1bba17dc1e9163e 0x1efc08e87730a4a 0xbec0dd444580ce 0xbee58f83371196) (w 0x178c53384910889 0x6ec260869f1556 0x38c19b88cb06ea 0x4ac17d86dd01da)))) (q (q (q (w 0xcdc4658d3b163e 0xaf2071cb1f03d2 0x1b1436e41bb83d2 0x1a04351832b05f7) (w 0x112e04b84fb09fa 0xcbc52982fb0d45 0x38c0958b1f0896 0xbec0a38a8285f7)) (q (w 0x5c465432f963e 0x117600b84588897 0x11be03382d504d9 0x8962f9811d044a) (w 0x1112268c4e7002d 0x124411289330982 0xdd426888cb14ce 0x29b461982fb065e))) (q (q (w 0x91a112c1bb01c6 0x2d142e5821f007e 0x217c16a846f15e6 0xfe07880670d2a) (w 0x112a078c45d123d 0x16f411280f1007e 0xcbc2738d8d06ea 0x2c7c17d8153023a)) (q (w 0x6ec0718a6d1866 0x3c6094848e807f 0x30cc17c803f0325 0x217c3c788c48327) (w 0x1a0420b82a30ebe 0x6ee27284df0792 0x21fc09c807510e1 0x4140ff86230306))))) (q (q (q (q (w 0x124c28b81ba80eb 0x41403a87f500ca 0x25b41b583ed107a 0x251464a82d50dba) (w 0x30cc5dc86951032 0xfc0c98a670922 0xdd458f812b01c6 0x1d434a8c2c80eb)) (q (w 0x7a469d80e314da 0x232c36e891680eb 0xb5424883ec820b 0x37020c9c91f107a) (w 0x1a340c941bb8a56 0x1de453683ef0327 0x2459682eb02b2 0x1c3c4d54159857a))) (q (q (w 0x19c07882cf10d2 0x6a4536892b0922 0x3cc15e815912da 0xfc03a88cb020a) (w 0x4ac58f81e901c6 0x1a344aa403f86ea 0x255434681de80eb 0xfe01f812b01c7)) (q (w 0x365a082c67d1419 0xdec46585d50d1a 0x17fc32e88e112aa 0x14cc005412b807e) (w 0x2c5c09541598a76 0x21a2095c03f0bfe 0x1e8c01f421f9362 0x91e6ee898a844b)))) (q (q (q (w 0x236444a83d311a9 0xa8e175811107de 0xfc17dc5ff15a1 0x5c0d5432f963e) (w 0x1a921b5c2b30256 0x17fc1b588191176 0xfc0f482fb007e 0x11744b642fb963e)) (q (w 0xcbe095832f1046 0xbec1978c491171 0xbee01f8b1f0bfe 0xe6c24389d911b1) (w 0x8642a686d50546 0x22e4033812b15a2 0x139c68f81b903d2 0x24ac58f85ff05f6))) (q (q (w 0x25b422c803f044a 0x1a4458f896d0806 0x17fc5988b1e8373 0x6e601f81b91196) (w 0x7a60dc82e9163d 0x2a440c586c91bc5 0x89409584e707f6 0x17fc352833915a2)) (q (w 0x29aa0c5cb1f007e 0x6e43c1818b03d2 0x10ac06f8b0c8317 0x1c243c4866906a6) (w 0x94c1ff83310bbe 0x17fc3c18225163e 0x62c2a681b9007e 0x328c0d942198256)))))))) (q (q (q (q (q (q (q (w 0x116447f8965115e 0x5bc4eb8169006e 0x1c243c4835301be 0x7a446583310e8e) (w 0x17fc3c186a50672 0x153458f81b9007e 0x5ba01bc12b0316 0x164406f84811b9e)) (q (w 0x4ac384878906a6 0xa2a0d9c03f0bfe 0x5cc04a835d0542 0x37204ac0fd01a6) (w 0x19ac00a80950a26 0x131424f84b70cda 0x26746338aec812b 0x144c3ca8ab30e26))) (q (q (w 0x232c2c380dd06a6 0x2542158057098a 0x15340d989e3182e 0xf5c11983c10316) (w 0x86419c8de307b6 0xc84192831f15a2 0x85c58f824f0d4a 0xdc04b822503d2)) (q (w 0x1e0c01f85ff0256 0xe1c13d40dd8372 0xed41dd8c69048a 0xa2c3a78795051a) (w 0xd74388871301d2 0x5bc1e5817310da 0x37406f80fd01a6 0x305c04a842b00ae)))) (q (q (q (w 0x26dc4f183bf0a5e 0xf5c11983c10366 0xc9418f8de307b6 0x85c12780970642) (w 0x19742de8219006e 0x232c20782250daa 0x1a9419c8ad103d2 0x6e401f85ff0f06)) (q (w 0x62c095854d163e 0x2b440f4880c806f 0xdc58f803f0bfe 0xfc11286d50bae) (w 0xfe16a8a94806f 0x25603082d30efd 0x25e17780ff0619 0x31f427281130689))) (q (q (w 0x14c44d68b6681a7 0x3a61b88a1681bb 0xbf2095c2471841 0x70a0b9c00b1bba) (w 0x14f404981c503a6 0x1cd41c4823e8127 0xeea0a1c9bf0286 0x27143a786af051e)) (q (w 0x62e1b7870b0e22 0x18a435789c71ae5 0x62c0b6805b0ed2 0xdbc13c852b01c2) (w 0x281c1c1814281c3 0x26fc3a782f50596 0x6ce1c182f08317 0xed4098816500d1))))) (q (q (q (q (w 0x62c4df823f0072 0x1c4c0b68cb31b4e 0x6cc0a187950e82 0x46634069825e) (w 0x369c65980690712 0x1e543a0871302da 0x4bc0d989bf0286 0x1a605c817c8003)) (q (w 0x1f32098cd290855 0x5965db825b035a 0x290a0d6c9e3161d 0x339447a41b98ca2) (w 0x1a3442f41c583a2 0x7a614381aa83a7 0x244a10bc01f0765 0xd3210cc65108d6))) (q (q (w 0xd041438bad01ae 0x38c0ef81e51196 0x35e0b282151506 0x262c07c808d0781) (w 0x2362608a411212 0x2bc25d8dbd0305 0x2d5407380050052 0x1154565812b0212)) (q (w 0x42c6e2849913c2 0x161c0b2808d0982 0x2f02046c21501ae 0x130c23140af8282) (w 0xa64328812a81cf 0x20f2084c67f0d02 0x5fc1f6816103e6 0x27416a84910306)))) (q (q (q (w 0x12644b488af123e 0xdc188810b183a 0xd0453680d702ca 0x24cc53c86911196) (w 0x1ddc5ad41618d1e 0x586346816082cb 0x7e442587df00d1 0x7962488d7880d3)) (q (w 0x2cda0fcc61d115d 0x47465c408d811a 0x232112c4fb0bbe 0x2eb436e834114da) (w 0x23606b858702c2 0xdc1888105148d 0x1a3c046893281af 0x1a3440c81ab0d1a))) (q (q (w 0x2342ff81e8811b 0x25b4046c68d1032 0x41402f8458820b 0x94430b4105811a) (w 0x7a6349881482c3 0x23604681051045 0x28e05183a703d9 0x28c5708afb1b55)) (q (w 0x2b82082c0fb031a 0x63605181bd011e 0x1d1c29389b709d9 0xdbc3128b910f92) (w 0x4bc49281b30286 0x98462841bd80b2 0x1ca40b480030076 0x1c4c39589b70f66)))))) (q (q (q (q (q (w 0x1e243c787510e82 0x16403081bd0f2a 0xb5409789bf00ba 0xdbc3ca81428077) (w 0xec0b688290e26 0x22a449b893b0366 0x312c6e388310d1e 0x23401b85bd025e)) (q (w 0x79c465840f1b5e 0x33bc1e141439a3e 0x361c55c415982b2 0x34bc26941bd85aa) (w 0x2340de803683cf 0x45a0decdc70996 0x1bd442241178c06 0x26d408b83e302b2))) (q (q (w 0x7f425a820b0b56 0x23a443285430ffa 0x6f449d89e713ca 0x234265812f071a) (w 0x1b740048dc7006e 0x36bc1b08aab0c06 0xf8208bc8cb1a3e 0x1b6c39241598c06)) (q (w 0x50c68f8aab022e 0x45c36b8724822f 0x45e5558d1f0286 0x1b744088d85026d) (w 0x15ec0a8814b0ae6 0x19a43a08224826f 0x2ffc50a81590fae 0x150c3018dc70dba)))) (q (q (q (w 0x13dc09b885d0716 0xfec1888a470cfa 0xc520a1c03701ae 0x256c2ef82d5046a) (w 0xe2c0a188310d82 0x180c456813710ba 0x19f427b80d7023a 0xfec01b8311148e)) (q (w 0x186c57e8cd2826f 0x5b46e38057072a 0x1e543c487131812 0x5c45c88a90242) (w 0x35c08e84e7011a 0x291c33e84f70a86 0xfec6d780370622 0x196c16080c48243))) (q (q (w 0xae406241439832 0x50c2ef843b04de 0x56422b8043010a 0x167c0f3829b0856) (w 0x2c1c62f82830b36 0x13dc09081370fba 0x291c1fd80d70cfa 0x58c01b8311022e)) (q (w 0x1a945558daf011a 0x55a08bc8cb0c06 0x30c42b4848b002a 0x35c3968c5f0506) (w 0xdc1888a470982 0x486301808d02c6 0x59c09bc12f0a21 0x18c435a87d70e26))))) (q (q (q (q (w 0x366402b80450bbe 0x37c1ff80110856 0x167c32284df10e2 0x284c2a185970b36) (w 0x33dc18a414393d6 0x56609b8151871a 0x8d4022842b096a 0x654142865b0bbe)) (q (w 0x2af20cac3ff001a 0x944025842b0b4e 0x6f61ff804f008a 0x7c08c87290fb5) (w 0x21141b887848233 0x2c3c3eb87510232 0x6b43844119896a 0x2d7c2f98670835b))) (q (q (w 0x22ac4a68945071a 0x15c0d68167025e 0x18c408c820b0856 0x4440ca81bd0bbe) (w 0x19dc26f851501be 0xffc00882bb0a62 0x4840a18a130622 0xc45838dc71b5e)) (q (w 0x180c55581170fba 0x46601b808d1196 0x21c432285310029 0x45c4f58a130232) (w 0xdc465441199196 0x1d4434688af107a 0x29c12a41218fae 0x3012053c5df08fe)))) (q (q (q (w 0x2c3c090884506e2 0x29c3188121871a 0x21432285970a72 0x58c01b831110e2) (w 0xc45558daf011a 0x10ac5838dc70fba 0x2161fb8603093a 0x29e31885390241)) (q (w 0x29c26f81110241 0x21402285df0c62 0x46424e83f70856 0x371c3ee803113d6) (w 0x45c01b8603160e 0xf12042c8cb1b5e 0x180c0b28ab50226 0x360a08cc4c50cfa))) (q (q (w 0x50e254849d183e 0x356c29b83f70015 0x50c0b28119078a 0x21433e84c3098a) (w 0x36bc01b83110012 0x21608b86031196 0x4660ef821f12a1 0x7e454a849512a9)) (q (w 0x27143d98a070d5e 0xeec3a4874d0e9e 0x26c4432401f803e 0x46400f895b129a) (w 0x11f418681ef06be 0x8c31886c30d82 0x834216829900ae 0x2c3a2844f0dba))))))) (q (q (w 0x5741f183f702e6 0xdc18883c51ab6 0x2aac6d7808d02c6 0x19f434085170c06) (w 0x135c26284c10986 0x10a200fc00909aa 0x323a08cc3ff0eee 0x50e30184ab0cd2)) (q (w 0x27d20cac00b1ad9 0xc3455e835f026e 0x1e4011820d08fa 0xdc6e381630622) (w 0x1ad811a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,170159960956097680743144459350853017608213),(1,207993875794555023565875363844),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,815204864639705113),(14,34155733401252737667211269),(15,41377089719106389095197111640932130950),(21,118211795525765),(22,887310291930628229),(24,16711950460),(26,28412966742127634680979463),(27,16711999542),(28,2535563673064448460006931931799569),(29,94295812869169257128383823037413525364929207795392521),(30,7933059328928803708956),(31,13577366650333441073193),(40,5866771761404971090020),(45,14647043593583743614985),(47,12147957884),(52,6789217058079112331409),(53,1416267478904373287329931107772965631822077972),(57,7416419867934277705863),(58,15033409632),(59,2031740),(62,1013427027905249413),(64,55616491349508640773226512),(65,60150848751905175040630933),(66,1121523315909402676),(67,7379454324941129851014),(68,900812294652559497),(69,131953274978448),(70,16711999512),(73,527424421231330254857652379796),(74,270238519308501009),(75,959370086870974611),(77,7933005276387426435225),(78,7859141737247776252037),(81,77077212143019243320066193),(82,9408969982263881269300),(83,4868370108225411087081300919558199),(86,113260906021007),(87,968387732626989209),(88,15532901661179784798246),(90,479164098140114835557433659434000065962004),(91,959367338091905177),(92,716156463525970052),(93,1013427027905683604),(94,3800308532600855928854),(102,1148550411701723343),(103,3468235600881009205267),(105,544758000001935724834412888197),(106,1843324),(107,9187518998432269533334),(108,7047484998006233858196),(109,633902378027459205012183679138),(110,571996308381628281506061942932),(112,170157302175528128876756500717266811404309),(113,16711942240),(114,168797668150216573936684183444274720972806),(115,120410818715796),(116,37783101155903134801010710),(117,1153045214564819104),(118,136901613240344),(119,31133566412661804285370376),(120,29319661219451688064376857),(121,1753174),(122,69824827228191),(128,7416419867934143488133),(130,5172564149018489470253818430251153),(132,5172631013196960970270678594068628),(139,1121523315036987444),(140,8560329705973458960519),(141,13208364209366676987945),(143,1261054626988498963),(144,72541747985517886139383863),(146,27649359920),(149,7859258844585137512596),(150,1261055727171215367),(152,591805464519635168421253021831),(154,563005484932898857),(155,963857185367072791),(161,42706500281338654423543649507336634569),(168,72541747931474685912727574),(172,4868308193993929288034883710795801),(173,963870386419859607),(175,954848893111279751),(176,5172586445540940360439039329058951),(178,8560329705973928763527),(181,84628017435285879810891796),(185,8043739796118229385349),(186,245450249541189327434943200290576215602118263505625106),(188,38387564223371075929227312),(189,68010010372119423368839315),(194,31433842382079911780335633),(195,18445188565120529758305334745335291919),(196,314470926191642825358326612016),(197,6510963001938073101909689356353561),(198,347124904149781452896249896242654462771345),(201,7379400259752751276073),(202,8043730788922128744582),(207,968391031363379333),(208,708130115659372115451963482134),(212,12147720216),(213,1474685),(214,104502044841792086197860849790228694200751570803346519234196848773),(217,68723436609558),(218,3210062261837581508633),(220,9445881510652964102334),(221,4612194984565418565661),(224,8855513638850856026253),(226,4612194980715517157393),(228,1585335794821341201),(229,3837202013051022352392),(232,1441220607818833937),(233,10604224542),(234,67405731857672160349945996),(236,4686035992508094455833),(237,1017935026518900883),(238,136905372541112),(239,16711123040),(240,67405731727066671241920652),(242,4169401057655868809247),(244,116558433919000),(261,8560329696077853892743),(263,846777897163571333),(264,990909029500035206),(265,111225787599528250737033264),(266,1335320),(267,11806672891083932287036),(268,77380661335267432793235622),(269,2150173131189928875084353894891550),(272,4612154417530397589509),(273,10920940921525658525704),(274,6288136306716938574234427721236535),(275,247718872306884616),(278,828761848849604741),(279,1153061707037786271),(280,94569275629700),(285,2150098843603716459575852614696964),(288,3837386685925652897799),(289,141574580417182622171313540291119479586841),(293,1720444883154165815),(298,819750800968704134),(299,4665444488107986224187216522969223),(300,1035923583082487942),(302,6490633536406168386434417777876998),(303,237503035195447),(305,572019282465333279),(306,10367286364749420593160),(307,1153061707843297487),(308,117111143178387),(310,31433842382078812268707848),(318,4685981958661636284457),(323,136904768397465),(324,1585335794821480477),(325,102266259734690),(328,1130504673687797908),(331,9408960997607634886801),(332,9408961004756541432034),(338,7748786737422446546933370946306108),(339,123709756727446),(340,71939277553794800009076881),(341,9445881521099398504638),(342,13208364209366677250121),(344,833265997897203765),(345,11275313192),(349,76775645027646455489872070),(350,1376296),(351,1040449725516734599),(356,544757999965006205690011975837),(358,99135754568063921825587208),(359,128452537753131901748846600),(360,3568541228425153693567262598823283845790638102),(366,1085469776657268881),(370,131953946140840),(371,117111411613843),(378,1445703312832929799),(379,31435023117832311015677974),(387,14228103268),(393,9482639882014663393441),(394,279253416688271382),(395,5050877131732676331477609806545041),(396,8301994201055870820505),(419,1116994424628510761),(420,8043748803320638677191),(421,89770933429067899971493926),(422,1736829),(423,15089999660526044921902),(428,124258908332187),(429,9445746390018416697501),(435,756690507694317608),(436,5172633494215048101902095211765894),(441,14020088508101261893661),(442,1966192),(447,118211795779732),(450,279808000370424893023302664236),(455,6490680590218210865775342847918111),(456,8191322759758337032324),(458,1148536116574019785),(459,572019281995743280),(460,11437553330685045162015),(463,1148522919883980959),(469,10470006812),(470,67103316034419602213765266),(475,1441221703773847583),(478,572019281995685929),(480,887298196832829572),(481,896305396087570564),(483,124804368744580),(486,950362887817699476),(487,1040449725516660871),(488,140204444623049),(490,34155733486834874482630678),(492,594281344819589377503037358216),(495,112163609419908),(498,31435650401716857226207240),(500,4685909891718528180241),(501,68623545472857121149529425114755809284),(502,563003285104361501),(503,64382089111547529435299997),(504,9408924968811890991249),(505,1884387),(516,963883583378350214),(517,1035941177416278150),(518,959376681726009476),(520,99136086636478846428848196),(521,175930383761463),(522,436899747497435206),(527,103372566488501108851007558),(535,15053020595190753755202),(538,77077359874610465344946338),(539,14362320982),(541,819750800968704151),(542,53198639737299335484866695),(543,828754151395762311),(544,9445881516150522241184),(548,106397573658627413568462856),(549,436896446344929305),(559,13577312604388730724400),(560,4685981958111477702687),(562,131948442361897),(564,1589827299149684758),(579,959366236432547964),(581,1013428127752880263),(589,122060220711091),(595,596754806935844924858555269256),(606,824258247879999636),(611,1013430326977274009),(615,8043748802220925706402),(644,8265100723905849688212),(649,120410818699412),(652,628946084029563747881694118054),(656,1294366),(657,170427993546777),(676,17614238573113873849913672600012554271),(681,1585320400450560031),(687,136905372737737),(705,9371954918371362455710),(709,29319661214948087363190792),(730,10551960978765486694414),(731,1148550411634614491),(739,886432171444096440866301599782),(741,31433842382079911780335624),(743,17046683773),(746,1153058409375260853),(764,136347026006057),(775,1117020816129196073),(778,636378257774015593834987724966),(779,631419243840446821342454792354),(780,175930249420817),(781,140202431144134),(783,114912388489348),(784,1076486768202145926),(791,1148518522441425049),(794,9408961000907780808911),(798,1720444883556900943),(800,32989040074774),(801,13503584177088541343790),(802,120960574726291),(804,140204444491960),(807,9445881516150320775343),(810,1040455772629491847),(812,1080995317645164718),(813,1144046262788145326),(815,34155991655681863155089425),(817,1148554806526181472),(824,314474553079809160784839688240),(836,1736825),(854,139654822838458),(857,15436062822),(860,572010485298987070),(863,7416419879479216906373),(879,77078245489489180878422206),(880,128452537793668148296753200),(883,13208337187766832390185),(884,1121500773102297238),(885,37783101282021519170609160),(886,1823994134176776196),(887,31435023117833409453539336),(889,7748447747163028619411),(891,31435871731111196889497625),(892,1015861),(893,11843318661460032880688),(894,42540468476322859470383818767812706438),(895,1008926177124515936),(899,7859209291242790887558),(904,3514649),(905,3547417),(907,3416349),(908,3383583),(909,711638568435114009),(910,3547423),(911,1855552871975321687),(912,4685936918815998140441),(915,3481897),(916,175930249445405),(918,1040453574143418569),(921,9371909852130196578344),(922,1842030525603495980),(923,38387195238940657974698025),(928,3547447),(929,990909030104211589),(936,3547457),(938,1148522920621867038),(939,123160135065756),(940,309519165997544756919495245870),(942,14942159953224739758086),(943,3481929),(944,34154847844943360432480276),(945,1008928926440464542),(946,14942340130748496445506),(947,756685010740740136),(949,80273342496868),(950,1010196854899879905402200621122),(954,8486074293188188102697),(955,1044962122310688903),(958,3854113441943198152676959230550089),(959,270242367599198216),(961,212),(962,11806997163453323280444),(966,6789226075723727536263),(968,89464347903039054343880729),(969,756658069953642525),(971,436900847076171798),(972,37782732329137192617713693),(973,3449191),(977,140754200436967),(980,8892375589155761168519),(982,311994441502579288907440308268),(984,1004420922860339230),(985,3481969),(986,9445818456959444705440),(988,963850593599782998),(995,9408875428115404546150),(999,981897982155882520),(1006,136905372786913),(1008,1080992019110232105),(1010,270242367599198228),(1021,3800466180030908203081),(1028,64383048216109430539526196),(1032,1008886589873487968),(1038,959366236768223379),(1046,9445881515601102094555),(1048,140204444623079),(1049,1148541614467752086),(1064,9408771818932743168154),(1080,9798992004),(1081,995348850271772694),(1082,9150598491986426708088),(1083,7268841412844082880644),(1084,227054990057503),(1085,108313439436965),(1086,154489907298359),(1091,7932928701998145151124),(1093,7859218307238809895077),(1094,2941239),(1096,210560637919254),(1098,6789217068525479428228),(1100,70126220951332925597876358),(1102,9187550532977523703905),(1103,1396185709312139289),(1104,1720444884228038750),(1105,1144014372185038888),(1106,1148541615004549255),(1113,1126024165952250003),(1115,1013428127148531847),(1125,1474612),(1126,139650795937950),(1128,9187302805307445731481),(1130,963857191877664901),(1131,15237582615368918556697),(1132,828762948898046100),(1140,279245718563242001),(1145,118211795796118),(1147,1121500773102297223),(1152,1015929),(1154,121),(1155,1148550411231920335),(1156,120960709206212),(1157,37783101282021518768152593),(1162,968391031162069127),(1163,140754199961781),(1169,900803498021822473),(1170,563003285842878486),(1180,9445818456959444656288),(1189,64381867651527906635710611),(1196,262470492037476332790507159556),(1209,1540278906014588953),(1215,117112082899092),(1221,120960574963845),(1228,175925887426591),(1229,4685968447312595968073),(1233,3579082725447514112020),(1234,855785096552554646),(1235,981897982156275909),(1236,7268863942938726662278),(1237,84631596599101415626055688),(1239,3468379737509561810952),(1241,1121499673590669445),(1243,3383639),(1244,257517825001475639486164705288),(1246,3383607),(1247,67),(1248,175925551824927),(1250,3416445),(1252,123709756727494),(1253,11275640973),(1254,1071984270166614182),(1255,1261055728110739476),(1256,1720444884228038718),(1257,1153061708313116883),(1258,1265559328744988697),(1261,188579062997086),(1263,4685981958111746252841),(1264,1148536116774953113),(1265,3383679),(1267,69824827285535),(1268,1013428127551529110),(1269,959382182841196677),(1270,1130520617948717189),(1274,69823015346198),(1275,900799093062967305),(1276,170980568432720),(1278,4685981958111478079561),(1279,9408668240540568117398),(1280,436899747228737567),(1281,1080949680865411133),(1283,3514721),(1284,29319845718411576177057817),(1288,9445881521098324426911),(1289,1013427028241260745),(1290,210015244501047),(1292,990909029500035205),(1293,9445746396066267529375),(1294,77077913344508114605678737),(1298,9408884439714182586569),(1301,69517404073944176476626992),(1302,9445881521099398504670),(1305,3209981193195327004680),(1306,262470492037476332793191841836),(1307,77077913330979720920457388),(1309,959370087072440467),(1310,76775645027646455489609894),(1311,7933005284632488460420),(1312,120960709206164),(1314,9445881516150522241214),(1316,105015844151461),(1317,968389382095757447),(1318,1148522920622260386),(1319,13208332683068834390054),(1320,3383655),(1323,34155954870293305093595158),(1324,1445725306958438462),(1326,9408879933364500881543),(1327,122060220833942),(1328,572013781551865897),(1329,13422796872),(1330,1638472),(1335,64383048427813253280055444),(1337,959379434061930644),(1338,9445881514501254660255),(1340,10201571352),(1342,38388006967746293204910118),(1344,8560329699926145007752),(1345,1245208),(1347,1720444882482815007),(1348,999920077985456290),(1350,1013428127954034847),(1351,9445881516149314142367),(1353,9445854493995417649176),(1355,4685968444013389733913),(1357,732933046185504256289761730598),(1358,3449161),(1359,118211594543254),(1360,31435650392705809278091272),(1362,3137847),(1363,8117526774615245389956),(1364,12618036865012607426579),(1365,140754200355017),(1366,1121496924677243028),(1367,3449129),(1368,247718871904206856),(1369,8265123246852728389780),(1370,75264155657681749908463764),(1371,14228324376),(1373,194072325898302),(1376,9445818456958974943392),(1381,1148544913002610895),(1382,1080963974516547638),(1383,1585329197751697481),(1385,4685909891719534927894),(1387,1148536116775346326),(1390,3514697),(1392,77075699505508196780597405),(1393,34088887443478),(1394,983009019209995691254937231378),(1395,963839047318216790),(1396,99135643779503741924089881),(1397,10330568524684251570193),(1399,959382182773956756),(1400,846777897297813668),(1401,34155733401264832295149588),(1402,2150098845114873734087541073813510),(1403,99135717629532080812924953),(1405,851279847053607069),(1407,34156139369260889183748144),(1408,1015893),(1409,1157565308677881968),(1410,1157562001888608368),(1411,140204444549345),(1413,1148538315798208669),(1415,210015244632119),(1416,828761849185280148),(1417,2548009),(1420,2695449),(1421,1720444884228038711),(1427,1148541614467727495),(1429,122060220833927),(1430,85),(1431,1022420481855627428),(1432,136904768413877),(1434,3800421132485601181704),(1435,968391031027835033),(1436,56829324605287432133439569433671221335),(1437,711652309847171095),(1438,1013430327111630998),(1439,3449113),(1440,572008833883758614),(1441,1261089810957910024),(1442,279249566853939220),(1443,118211594215559),(1444,1396163716931960863),(1445,1950163645703176214),(1446,819741999438700567),(1448,62871669792371028689821838),(1449,1144019321397559454),(1450,12685009052),(1451,828762948898250902),(1452,9408960997608440193181),(1455,131951059410985),(1456,77681785940469776760602760),(1457,572004985458786335),(1459,8043739798320541401236),(1460,8523224525002509590663),(1463,9187437916045448609949),(1467,4685909891719534927897),(1468,100066027610166),(1469,77380661380303427321823394),(1470,126454307012669),(1471,109961632350269),(1473,77380661294708645384437919),(1474,1261048030589820950),(1475,136902688022697),(1476,138003609215111),(1477,123314603042287727034376258),(1478,58488567378209363114513462012817031212),(1479,1585320401323122719),(1480,175929444237353),(1481,16644735060),(1483,175930249560093),(1484,47757255856735964080300105),(1485,968373436022988947),(1486,9445881507354093740240),(1487,1396149973036507155),(1488,990909030104211613),(1492,1040455223410860239),(1494,140754199945369),(1495,572019281391706153),(1496,62871559003799854209179781),(1500,1736788),(1502,13577312605488242360361),(1505,16644022392),(1506,2031736),(1507,248),(1509,990910129817165981),(1511,108312969494662),(1513,968389381894381703),(1514,175930249535519),(1515,71939646596776408280121521),(1516,58492522465415955934092620724577951773),(1517,105016045478050),(1520,8486502191235465855176),(1521,10367538570177045381128),(1522,9445746396066402181280),(1523,990910129817165977),(1524,1396146123605008409),(1528,991332),(1529,10921215642754074615825),(1530,1044945627756765193),(1533,97315302654007),(1534,3837202016899514548232),(1535,1144037465621373086),(1536,2031741),(1537,968389382095954055),(1538,69826370830391),(1539,69825297104956),(1540,227057674731575),(1541,279256163923689480),(1542,9408663734191356371094),(1545,227053312335894),(1546,7859249834636969386117),(1548,1144046262788145329),(1549,981889732597473426),(1552,959382182773817476),(1553,14610330271413866733612),(1556,1860034479021023257),(1561,131954817966121),(1563,4685981954810124247071),(1564,31133418915280303409061913),(1567,4685896380920115945497),(1568,1261030437329993745),(1569,950360688592978068),(1570,1148554810352271544),(1571,1013428127954018461),(1573,572010484828921881),(1574,77380144799411770892746909),(1575,66498779337645340180627590),(1578,9408965504507206557855),(1580,8855148803293056737310),(1581,279256165937184790),(1582,571990141716267030),(1584,175926021578769),(1585,2576175536713622981926657091674158),(1586,67103020796430335752716433),(1587,1261055726500126728),(1589,175930383761439),(1592,900799098633592913),(1593,14906410421715883859997),(1595,77077507502626044510847176),(1596,824258249356419222),(1598,990909029500002437),(1600,12214837302),(1604,1071984270166999175),(1605,9371774752393350267028),(1606,1860034478551121945),(1608,120960709206149),(1609,2150158270771006118244577152786476),(1611,999917328065093785),(1612,1035941177416278183),(1613,7859159753297432559769),(1615,572008835561480217),(1618,99135754491495030840434713),(1619,13577366650332836921385),(1622,15089828501747556081668),(1623,11437445226700862644246),(1624,1441220607819104301),(1626,1819524075560099884),(1629,9408924972110761615519),(1632,59847953106111429574983815),(1634,1441203012210237461),(1635,1819512527802261548),(1640,828750302635261975),(1641,981897982156013608),(1642,62569327476838052316414088),(1643,725163654659670032),(1644,53199193144132843315757192),(1645,77076068507948613184512157),(1647,8892375605650314879142),(1652,227061969379350),(1653,4169428084752130891798),(1654,589329584920166268654061821960),(1656,4169292957517695074321),(1657,14906410425567597223965),(1658,1148555357825917087),(1660,9408956494009484279928),(1662,60150848751903525773131908),(1664,9445818456958840709280),(1665,968375087236694163),(1667,62569327548896197049720968),(1668,61964864567030738534408327),(1670,391843406231576596),(1671,53198602834803988945272968),(1673,21103786620225480697445307646606786604),(1675,9150296695277598482455),(1677,1585320401457242129),(1678,67102393593621030745907342),(1679,1736828),(1680,62870046294216368882516103),(1682,3800421132487614603289),(1683,1148554809278111897),(1684,1076480171736342663),(1685,1130507972356915350),(1688,71939277558301698171330695),(1689,5571380628855558709256),(1690,70126220825223339737153670),(1692,1842034377115516977),(1695,105015575683230),(1698,120960574595205),(1700,572010485164728342),(1702,31133566412661803815411720),(1703,120960977641668),(1704,11474370266437979136041),(1706,108202661339699891323461673),(1707,16644833376),(1708,17046683769),(1709,616563963369035775440288284806),(1711,31435871731111196889522201),(1712,16107118704),(1713,9445746397716005118153),(1714,123709756727431),(1716,8486511133003174191143),(1720,1585329197751574557),(1723,175925551816745),(1725,1010265461698437987236542169117),(1726,6490650879657268016648745268994077),(1727,7896021707445729148953),(1732,1265568126448885833),(1733,8681151116851648422435048407883805),(1735,122060220833990),(1736,945851176566060885467527635054),(1738,53),(1741,828762948898177174),(1742,68009715098090362155139208),(1743,572004985458843673),(1744,1013428127752904905),(1745,6715326495144419672197),(1747,153933305790469),(1748,1012731970867714610003559235590),(1751,136904701288617),(1753,436896997912944662),(1754,8191322759755786788996),(1755,9408924968811421229213),(1756,981897982155833478),(1760,4612194984565083021341),(1762,64383048427813253481406612),(1763,2080894),(1766,1585335794821341257),(1768,628933990896997336276363714585),(1770,96723548317089805455818793),(1771,120410952949910),(1772,34155954870289455863029782),(1774,995412629462950021),(1776,1148554809278128309),(1778,1144037465621446861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c0d68c4b0f71 0xc440ae8603113a 0x371c0468163006e 0x250c0ec883a835b) (w 0x65429e81ad03be 0x371c2bf8143085a 0x356c00f83f70daa 0x131426b84d50232)) (q (w 0x1a0433e84c30982 0x36bc04680370622 0x1c1a00fc6031556 0xf0a08cc4e10012) (w 0x2d7c3f141438012 0x164c16280b3018e 0x33b43a387890772 0xe040eb81e31826))) (q (q (w 0x2b4c6e388310da6 0x35fc08e808d006e 0x58c0ad86031b5e 0x2ce01b8311011a) (w 0x38a0d6c61d1b81 0x14342e8881d0166 0x540ed85070a16 0x106420e814305de)) (q (w 0xfec1ff811907ae 0x27ac28b83e307ee 0x1d0412f40b3803e 0xe5423c82251b8e) (w 0x141c42780150716 0x35c396814b0a86 0x23401b80171156 0x9a41eb86031b5e)))) (q (q (q (w 0x315421d85de8233 0x22e20dec6510afa 0x62c1dc41d986ce 0xdc4420884505aa) (w 0x9b400c823a8317 0x17cc1b18315168a 0x25b44c7884905aa 0xa340ec818b130a)) (q (w 0xd7c04b821d1116 0x2b8c09780cb137e 0x1a344b44019825e 0x35245c88dd503c7) (w 0x79e01b808d025e 0x281c0b68bf50b25 0x7b63a5874f167e 0x21020f3c1e70579))) (q (q (w 0x18444c2897d0376 0x164132812c83f3 0x1664df823b0dda 0x164c5c58a03131d) (w 0x1646d387130f2a 0xa340fc8cc70e6a 0x76404b821d1116 0x7b40f3835f075e)) (q (w 0x14d400c83890706 0x20c40de80150a02 0x2aac4df8d491b8e 0xf5c06585170c06) (w 0x346ad867704d2 0x58c0ad812f1b5e 0x139c01b8311011a 0x16646b871e8033))))) (q (q (q (q (w 0x95404b827f1115 0x194455985df0362 0x144c00a80591b8e 0x38c08c80190de6) (w 0x3413480ff07ae 0x36bc04680370622 0x2cc00f85170c06 0x1b4c5a587948033)) (q (w 0x10ac240846d0b26 0x19dc2ef8235008a 0x27e2065ca250ca2 0xe04215831d0902) (w 0x177c3698235008a 0x12044fc831a8233 0x59611a85d302ca 0x217c432803f10d1))) (q (q (w 0x15c1ec8cc1109e 0x1e3c38987b302da 0x7ac62c41bd8f2a 0x82c215820d0082) (w 0x28040de85930902 0x143408c863102ca 0x4429a85070a16 0x32c418816312fe)) (q (w 0x23409780591b8e 0x59601b86030a2e 0x10a4227806f097d 0x7e401d41bd884a) (w 0x20ac1b980008077 0x2ef2000c03b1162 0x445c896d0be6 0x22d412e88448003)))) (q (q (q (w 0x5a40b6800112fa 0x1e3c38989c50f66 0x12042c987950f16 0x10c08c842b0c62) (w 0x59429a85070a16 0x6f41eb84db0022 0x20c443880330196 0x4bc02c81ed1b8e)) (q (w 0x23401b89bf0b7a 0x145c266840f1b5e 0x180c059801f13d6 0x232c08b80850032) (w 0x22ac5a386148003 0x36bc0468871002e 0xee4f586031556 0x141c2ef81311501))) (q (q (w 0x35c3968b470086 0x23400b88ab0ece 0x430189eb1b5e 0x21400c80b3003e) (w 0x21407188cb022e 0x661ed80d28003 0x26fc2958bd91609 0x2114653883c803f)) (q (w 0x15140fc801f1092 0x16442c988310a96 0x1ecc3a787951b8e 0x1c3c388871311ae) (w 0x37c08881690e12 0x7e0468037025e 0x19f42618d290bb1 0x5a059c4df09ca)))))) (q (q (q (q (q (w 0x164a00fc08d003e 0x273c38987950f26 0x682065c08d006e 0x163c4cc87d70e3a) (w 0x18c455d87470d76 0x177c6e388a31812 0xec08e8543109e 0x35c3968a4b168e)) (q (w 0x20ac06588ab0982 0x2cc06f8111003e 0x36bc01b83110902 0x7e30186451556) (w 0x125c6e388311169 0x20ac45580cb152e 0xee04680370fc6 0x1dfc413837110d1))) (q (q (w 0x1b0c43c8b5f03de 0x371c38488310d82 0x5c0978a9702ce 0x36bc04680370076) (w 0x35c2ef820d0c62 0x10402280df0222 0x10ac55a80570086 0x2340b1801f0416)) (q (w 0x38c3018aab1b5e 0x7c1e38d5a803f 0x180c35280190c8a 0x7e01b83111b5e) (w 0x6400f83ff0285 0x45c04280010c8a 0xdc18886030d4a 0x26e2000c8cb1b5e)))) (q (q (q (w 0x250c4aa80670bee 0x35fa00cc8ad123a 0x22741b48dc716ee 0xf2423984750032) (w 0x13042728c430812 0x44c6a286790cfa 0xdc1f188710e86 0x7e3228daf011a)) (q (w 0x1b342f082b704a9 0x312c00b403b8ca2 0x371c07182bd010b 0xf7434e800b0076) (w 0x130c2728c431132 0x44c6a286790cfa 0x23401b83110e86 0x1914438801f1b5e))) (q (q (w 0x20ec09780e8803f 0x24744a1895b03be 0x1ccc61f403b915a 0x38c04288ab1146) (w 0x36bc04683110982 0x562042c0371b8e 0x12c6f281f10186 0x8d45a3804f008a)) (q (w 0xd641ab865b0bc2 0x10cc356828505ca 0x113422b86830862 0x308426e82ff07be) (w 0x23401b8dc7010a 0x17fc00f80051b5e 0x64c0f140cb8d46 0x124417b40d38566))))) (q (q (q (q (w 0x22e406bc98f1256 0x4bc6bf411781a6 0x1b1c2f04117822e 0xea08ccd8f168e) (w 0x1a0c08c8117822e 0x137417f81110792 0x36bc04680371842 0x17fc2f1801f000a)) (q (w 0x185a08cc0cb0d46 0xb24022818f052a 0x7d469081bf018a 0x115c37587f3013e) (w 0x13941e483df089a 0x28cc41d885d0222 0x4bc16a81df01d2 0x250c4aa895b00ce))) (q (q (w 0x23401b88ad123a 0x7c002800f1b5e 0x46426080cb0bfe 0xde41bb81608263) (w 0x1b3a0a1c00f15f6 0xa040cd809303aa 0x50c0e1830d10f6 0x44427283df08ae)) (q (w 0x2b8a049c0050c8a 0x50e00b812f0316 0x24ac3878067059d 0x34c0b4896d131e) (w 0x2112069c017025e 0x26fc0c9814315ea 0x21146d980e08287 0x64c4928143124e)))) (q (q (q (w 0x37c27283c901ae 0x5c0fc80d3025e 0x24c069c9bf057a 0x19e434084c30262) (w 0x23401b80cb0232 0x178c00f80331b5e 0x1b045ff40938bfe 0x24242f080cb87be)) (q (w 0x13046c78b47057e 0x34c01b40e1800a 0x17fc2f18daf011a 0x308434088948233) (w 0xdc08c803a8263 0x7c2ff8033011a 0x4c4088803b9b5e 0x36bc049869d01c2))) (q (q (w 0x242a049c01f000a 0x217433187f30716 0x22b448e895512b6 0x46600b82bc81c3) (w 0x2ffc10480c101c2 0x13ec15f80430092 0x1a7401d84e71b1e 0x36bc0468163006e)) (q (w 0x113461081110bfe 0x19f426e83df08ae 0xee00f80050126 0x256c0ef890b0fe5) (w 0x464456891d12aa 0x82436680c10702 0xafc021804917fe 0x58c2738d8f09f6))))))) (q (q (q (q (q (q (w 0x30840888daf011a 0x115c01d8117000a 0x4441e483df089a 0x19f42e48c2109ba) (w 0x178c2ff80930cee 0x146d7808d006e 0x8d42e5403b803e 0x444610867d0bba)) (q (w 0x256c16a80e91076 0x25542fb8067000a 0x1ddc6904093923a 0x2cc33e83df08ae) (w 0x4440fa8c2109ca 0x18c460240e1800a 0x38441d837119da 0xe3442e88e90fe6))) (q (q (w 0x24c36a8dc713ce 0x250c033812f03be 0x23401b88ad123a 0xec34f801f1b5e) (w 0x20c461980d28127 0xdc6bf8c4b1b8e 0x36bc15e808d1b5e 0x2494649803881c3)) (q (w 0x22e43f181b31b66 0x4bc4df88b1114e 0x3a63938a9a8073 0x5b4418870f1866) (w 0xe462589f71b8e 0x8c4149828d0186 0x9440258afb061a 0x17743bb8443046a)))) (q (q (q (w 0x1a0433e83df08ae 0x44461084e50166 0x24c6bf812f01c2 0x36bc0468163006e) (w 0x7c0198005001e 0x32c2ef40938076 0x363c5a382bf1212 0x7c00280930982)) (q (w 0xe201dc03b0d3e 0xa34061816d13ee 0x4bc18682310526 0x337c32986dc8073) (w 0x176c070803915f6 0x134019800f0d3e 0x110c33e8053008e 0x13640088457089a))) (q (q (w 0x1e0438980050d02 0xf2400c8d7f12e6 0x7c20384050986 0xdc6d7803b07c6) (w 0xe7c2c04093811a 0xe436689d306f2 0x173434e80d3010a 0x1c4c04985e30bfe)) (q (w 0x22546bf89730f02 0x136422684570032 0x36bc04680370792 0xf8c0198005001e) (w 0x19e42038047009a 0x130c00884430d02 0x3e00f803b080a 0x24744a189d502d5))))) (q (q (q (q (w 0x37c08880e1115a 0x23401b800f09ca 0x101c1f180331b5e 0x2ba2007c01f0076) (w 0x250c4aa816b1632 0xdc07088ad123a 0xf8c0198daf011a 0xf2400f803b080e)) (q (w 0x137c08880df09ba 0x85c3c2400f801e 0x2c3c1c687d70ea2 0x30c118830d06be) (w 0x28f43188c1904fe 0xaec02680530bb6 0x371c01b869d0eee 0xd6c2c24019800a))) (q (q (w 0x113422b80190b52 0x1a0433e83df0862 0x311c61084e501ce 0x3c6d787dd0222) (w 0x7143f84019800a 0x246c4a2894d1072 0x16140fe8c9f003f 0xe621984310a86)) (q (w 0x12401dcbfb0185 0xafc27d82070086 0x58c01c84c1080e 0x11401d40398a86) (w 0x11e42b685e1040e 0x19f4008847308f6 0xe41ef84dd1a9e 0xdc2d485b30a86)))) (q (q (q (w 0x2340b181df0fba 0x232c000800f0b0e 0xeaa01cc0051b8e 0xe343eb8751172e) (w 0x150c022ca150077 0x371c2c381df009b 0x19c6764053806e 0x1a34457891f128a)) (q (w 0xe341b88c050c62 0x19c43188cec810b 0x20e4033846505aa 0x20d4422882b107a) (w 0xe44049c38d010a 0xdc01c869d00a6 0x2340ef87dd0012 0x371c00785871b5e))) (q (q (w 0x232c0008019000a 0x242422b848a8073 0x1a7404940538982 0x24e04680370b52) (w 0x1d44059c2d50e51 0x1f5c455894d1072 0x24c2a18a15193e 0x1f7401b803900a6)) (q (w 0x161c6d7808d03be 0x400c8dc7001e 0x6c4ac40399196 0x2e7c0d381a50a3e) (w 0x1d1c3a489bd0e2e 0x26fc1b8806b076a 0x4bc474401b871a 0x20ac41c87db00a7)))))) (q (q (q (q (q (w 0x12c410381c70036 0xe342c381630886 0x544097801e8037 0x195428c84a5046a) (w 0x1a742d6801b0022 0x139433e80df1912 0xcc1e484dd1a9e 0x2c3c23386130c62)) (q (w 0xec50a85430722 0x161c04681df1b8e 0x1f740048005006e 0x2a6c09788aa8037) (w 0x1464252823502a2 0x353c33e80110caa 0x371c01b83df09ba 0x1f740468163000a))) (q (q (w 0x147c4e7821a803f 0x81c0e3806b034e 0x2cfc00f84430962 0x1d2c2d68717155e) (w 0xed42f1869d0e92 0xe344df8371010a 0xe4458784670c26 0x371c01d8a150a86)) (q (w 0x161c046816303be 0x7e0048005006e 0x11940b58b191949 0x7c41a882b1072) (w 0x28542a183910902 0x2340ef8dc70076 0x2400280370b0e 0x139406f801b0fba)))) (q (q (q (w 0x1400c80390c3e 0x232c000800f1b5e 0x4bc1af89f48033 0x77c21b808d006e) (w 0x13041868dc70b0e 0x1d0c0898d450d02 0x3c322801910e2 0x2a9a00cc8cb0002)) (q (w 0x3c21886351316 0x7e2b383908037 0x88c01f81871071 0x1ecc10185b5039a) (w 0x1d3418b8719155e 0x1fc411b87470e96 0xe2c4858bfd0772 0x252409b885b00ce))) (q (q (w 0x159c2b784431236 0xdc4df8543114a 0x20e201cc2d5011a 0x1edc08887510e52) (w 0x120430f866509ca 0x2512035c3910b52 0x1aa01cc5670072 0xb5401c839115ce)) (q (w 0x2c1c2f186d70012 0x2534007864510e2 0x2400f8daf1156 0x217a01cc00f0fba) (w 0x15bc346891f036a 0x81c1508b8280d7 0x12c422984510116 0x44418283030ca6))))) (q (q (q (q (w 0x353c27289d30022 0x16a42d6861f09ba 0x246d7808d02c6 0x1914438801b0dae) (w 0x762042c00f0fba 0x1f8c4cc83170406 0xe2c6148cf10e8e 0x36bc03588a7109e)) (q (w 0xe40978009003e 0xdc046858703be 0x15bc3228871114a 0x6d4493401f801e) (w 0x15bc00f8865116a 0x1f7401b8039010a 0x161c6d7808d03be 0x1f44d3401f801e))) (q (q (w 0x1d0c08984c309ca 0x3c00c801b003e 0x310a00cc8cb0002 0x6e3a181131a8a) (w 0x11fc39e84a501d1 0x178411a804b063a 0x327c35b85430c62 0x10140b1838d0076)) (q (w 0xb5462e401f825e 0xe46d482a48073 0x184c3b2842f0f56 0x327c35b85570ab2) (w 0x4bc4df838d0076 0x7c00884430073 0xcc2de82b3086e 0x18ec2218c628097)))) (q (q (q (w 0x1adc00888451082 0xec64f801f06e2 0x20e2035c9bf071a 0x1ae035807d86e2) (w 0x130c260804b03b2 0x2104689404b8cfa 0x1adc2ab8559108a 0xec64f837106ca)) (q (w 0x21ec146807d071a 0x26fc1af806b165e 0xe421b40858bc6 0xce01985bd010a) (w 0x3044fb887d02cd 0x150c08e80430092 0xcc1c883cf0626 0x37c088804b0012))) (q (q (w 0x1a942f186a30262 0x19242c381df1b8e 0xdc0468daf0fba 0x10cc22184570c3e) (w 0x12c26e82b307be 0x6c43881310222 0x1a940ef8dc70bc6 0x161c3ee80190c92)) (q (w 0x23401b8645001e 0x3e00088cb1b5e 0x6626a84db1b89 0x1724019cd31104d) (w 0xec00f8371150e 0x1f400884051866 0xdc0898db510e2 0x161c0ef8009011a)))))))) (q (q (q (q (q (q (q (w 0x7c1e684e0803f 0x14dc298869d0032 0xacc17385970b42 0x161c0ef86d71b8e) (w 0xd7c6d787dd0a72 0x211432f87da803f 0x2dfc1f184770182 0x65444c808706e2)) (q (w 0x135c18689cb00d6 0xc44340867d0982 0x14e429b853102c6 0xca01cc35f1866) (w 0xdc40908a870c62 0x1f400884050076 0xdc0898db510e2 0x2c4c54d40338012))) (q (q (w 0x8d405f80498636 0x34d44e68bd708ee 0x4bc18680a70cfe 0x1401780250052) (w 0x30842708b6700fa 0x1a9401c803301ba 0x14dc2988163003e 0xb9c2cb85a50b42)) (q (w 0x1b5c6e382b31866 0x36bc29c858703be 0x1f7401b8311011a 0x8d4024401f86be) (w 0x2d4434e830d139a 0x58c01b89a9179e 0x542019cc33011a 0x2f5c2ed80c3046a)))) (q (q (q (w 0xc3434e89cb010e 0x1384340867d041e 0x58c18884770066 0x2c36b8dc71b5e) (w 0x4bc3ee82e710e2 0x1762005c037011a 0x1a0433e820f0d3a 0x1a7469a830c8067)) (q (w 0xcc27089a9179e 0x168403e80a70016 0x1b5c6e382b30b4a 0x36bc29c858703be) (w 0x37c1af80370622 0x1f741738871003e 0x372005c5310a6e 0x29c64440338982))) (q (q (w 0x4c4610869d0cfa 0x37c019800b000a 0x1f746d78037003e 0x1b5c6e3858703be) (w 0x7e6cf84368017 0x1b5c6e385971656 0xdc046858703be 0xcc00f40398016)) (q (w 0x2c01c88710226 0x371c046803705ce 0x2e2c381df0dae 0x18c432881211b8d) (w 0x7e2c381df006e 0x11fc05080a9040d 0x14c3fa40338b62 0xe343468039928a))))) (q (q (q (q (w 0xca025c4a50093 0x371c159804b009a 0x77c0468163006e 0x136202801f0b0e) (w 0x195402781eb0751 0x19dc2d1821908e2 0x1b2c01983571836 0x101402688a50372)) (q (w 0x2340b180370622 0xe4457404d803e 0x2f6c69f8d9d0d1a 0x94014830d06fa) (w 0x2bbc1c083570cf6 0x18d40dc86cb09c2 0x2404680370622 0x36bc00f858703be))) (q (q (w 0x1f7417388710226 0xdc45438826803f 0x4dc01d89f500fa 0x12c2d8804903fa) (w 0xdc00f8dc70566 0x161c0ef8daf011a 0x15ac0228dc6803f 0xdc026801f0a86)) (q (w 0x14dc29887dd1b5e 0xb9c2c381df0a72 0x446dc400b8016 0x7c5d4800a803f) (w 0x2e29b853105ce 0x1d9201ccd7f1285 0x21142248c73124a 0x1d7c3a78795131e)))) (q (q (q (w 0x1c4438983d503f2 0x4bc0b68db30e1e 0x19c61989bf002e 0x20ec0d681de8077) (w 0xdc01d895b12aa 0x145c15e808d14ca 0x46201dcdaf0016 0x1b546e380e300b2)) (q (w 0x2c28b803b0f46 0x36bc0468001001e 0x363a01dc0371196 0x334c20086b90a86) (w 0xe3402c8039002e 0x371c6d78037011a 0x145c07187a30daa 0x280429040178016))) (q (q (w 0x19c16a8a32808b 0x22b448e895b10ba 0x11667a80450093 0xbc01c830d15f6) (w 0x19f461084e11596 0x42432882990cee 0x23401b869f0dba 0x12e00481111b5e)) (q (w 0xa4457d80450071 0x135401780191596 0x4c4004808d006e 0xb9c00f804b0d3a) (w 0x5c36e8daf0a2e 0x2c08885350a7a 0x1a0402283ee8033 0xdfc27080390cf2)))))) (q (q (q (q (q (w 0x23434e86dd0032 0x12c00480371b5e 0x14f400b82e7003e 0x145c00581110a6a) (w 0x215c56788648033 0xe046148a090f12 0xbe32886cd19ea 0x4bc50081d301ad)) (q (w 0x114500884e808b 0xc340d881b710a2 0x19ec2708aef0792 0x12c2f1802f0cf2) (w 0x6413380390a2e 0x44400b82e7003e 0x36bc00585350a7a 0x29ba017c08d006e))) (q (q (w 0x1b2c4e980458cf6 0x11633c80448097 0x1b341c08a090a41 0x2bec025857d008a) (w 0x194428b8009005e 0x7c00c82670072 0x14d429e811105ce 0xdc0468daf0016)) (q (w 0x1b4466d804a805f 0xe401780490afa 0x23401b82670ca2 0xb9c00f80091b5e) (w 0x44429a853d002e 0x38a00bc0190016 0x23401b803900b2 0x30842bc8da28033)))) (q (q (q (w 0x13042008a9f1b1e 0x7c00b8dc70032 0x44429a853d05ce 0x3c28b800b0076) (w 0x2340b180370622 0x600088cb1b5e 0x1e0a005c015003d 0x49c0b640018002)) (q (w 0x151428e8796801f 0x1c246628168802f 0x1be400040198e8e 0x232a000c0010d22) (w 0x2e1c0d5401f867e 0x2512017c03114c6 0xe1201bc85f0ad2 0xe63308665088e))) (q (q (w 0xc201dc2d9076d 0x296463540458d1a 0x52c27c40498726 0x13046d0404b8992) (w 0x42b0882c809b 0x1665d688ca80a7 0x3192035c20f1195 0x19e427040858afa)) (q (w 0x22e1fa80ae810f 0x232a046cc471195 0x146c20a40938222 0x2a608188ca814f) (w 0x232a057c6070db9 0x15c463b40bf8dd2 0xbbc46540c18872 0x32e19d878c8187))))) (q (q (q (q (w 0xfb2069c6d5151d 0x26cc46540d7892e 0x3861d2822e81bb 0x232a074c3791195) (w 0xd0446541038452 0x44618588ca8213 0x232a08bc22d1195 0xc244654119934a)) (q (w 0x4c619b88ca8243 0x232a085c10b1195 0xc3c4654143861a 0x45617c81148297) (w 0x232a086c10d1195 0x3dc46540fb81f6 0x3fe07f88ca81ef 0x232a083c1071195))) (q (q (w 0xcf446541138226 0x56611588ca82a3 0x232a0b0c3331195 0xbac4654165866a) (w 0x61e18088ca82d7 0x232a0c5c2ed1195 0x2bc4465418f93da 0x65657d88ca8327)) (q (w 0x232a0cdcaad1195 0x175446541a1850e 0x69e31788ca834b 0x232a0d5cb371195) (w 0x36446541b99622 0x6f664588ca81b3 0x232a0dfcb571195 0x27ac46541c385ce)))) (q (q (q (w 0x71e1f788ca838b 0x232a0e6c8f71195 0x2f2c46541d58d7e 0xf601e88ca83b3) (w 0x232a0f3c9a91195 0x207446541eb9736 0x67e0cf88ca83db 0x232a0f7cbe71195)) (q (w 0x313c465420396de 0x82e38388ca8413 0x232a106cc791195 0x2b84465420f946e) (w 0x8664d588ca842f 0x232a10dc9171195 0x3714465421d9936 0x89613488ca843f))) (q (q (w 0x232a114ca3b1195 0x2364465422b9bc2 0x8ce26388ca845b 0x232a11dcd9b1195) (w 0xa44465405f80be 0x20e04188ca847f 0x232a04ec09d1195 0x2cc446540b7816e)) (q (w 0x6a60d488ca848b 0x232a04dc09b1195 0x25c4654247897a 0x94624388ca812f) (w 0x232a034c0691195 0x6344654105820a 0x6e00d88ca831b 0x232a129cba11195))))))) (q (q (q (q (q (q (w 0x449a42559a4e 0x14f4005425d927a 0x9c412c425f8a6a 0x6060c0832d087e) (w 0x145c29c8dc11009 0x208c2b58d630c3a 0x14c40f80bb0f9e 0x2064207802f1016)) (q (w 0x208440c81e90dae 0x99616a80bc84c3 0x2f0c134c0311325 0x1aac0c5868284db) (w 0x28432b825684df 0x65c0f688710066 0x135420d842304de 0x358c29c820707b6))) (q (q (w 0xce2b5849d0b62 0x3054213806f10e1 0x138411289d308ea 0x56c15882070066) (w 0x1a8c207802f0002 0x12742d8804d0d3e 0x2c2b58d630a72 0xce36b80bb00a6)) (q (w 0x56e3fa81ad0fc5 0x6120f6cacd1b81 0x1ff409782d3047a 0x253445a897511d6) (w 0x20f40e887f484af 0x9ac393874d0d1a 0x6b441f41d1847a 0x56c3ed426b92c6)))) (q (q (q (w 0x7440f6882e82b7 0xacc1358b5f00c2 0xcc14b825702b6 0x103c017800107e6) (w 0x145c026869f0bc6 0x2c2b58d630a72 0xbe05d86d700a6 0x1b5c01786910435)) (q (w 0xd34134826104da 0x14340cb402f84d2 0x1361b2834e8067 0x14e0c680a30329) (w 0xe52051c04311e5 0x59408c40bb8982 0x4c509817a8233 0x1304509415b8982))) (q (q (w 0x300c648887082f7 0x2c6a0adc15b0982 0xd2427d418d9122 0x36842458157054e) (w 0x27a459e801082af 0x13040ab401187fa 0x520abc17b02b6 0x5ec06889e9054e)) (q (w 0x1dac3468250802b 0x452068c8b7033e 0x540ab80d11316 0x51400840158982) (w 0x3e410a84dd0782 0x5ec260816318fa 0x3f424588708023 0x130400880151432))))) (q (q (q (q (w 0x4626084df02f6 0x14c42608da10015 0x3132008c0110a6e 0x5dc088401583ee) (w 0x162068c49b09fa 0xb5c0c440f98db6 0x3f62f68633092e 0x252a08ac6d500b1)) (q (w 0x113c29f41578186 0x8f4099831482b7 0x2d3409b88de82ef 0x5ee3908978826f) (w 0x4bc11e8be302cd 0x65636c8a448313 0x10e44e48d650815 0x1c6d141978002))) (q (q (w 0x7b6692891883a3 0x35142728877048d 0xdfa0fbc0b70216 0x154c2a440218042) (w 0x1940e54215971a 0x16fc370870e80cb 0x19c579876102de 0x4420e5c2d50bda)) (q (w 0x1b9a123c0f70186 0x51c1064251911a 0x1c603882bc841b 0x251a12bc16b16d1) (w 0x37740f042618002 0x1a140d441e18afa 0x9b60b281bc84d7 0x2e72137c6db0d45)))) (q (q (q (w 0x59412b42718db2 0x9e60008be084af 0x5ca13dc1f51a11 0x1c0284173821e) (w 0x1460b28082800f 0x1eb2041c6d901b5 0x436f40db8c26 0xa162a583e48507)) (q (w 0x782009c0130209 0x7d40294105821e 0xbe34c802e80a7 0xaf2087c63304c5) (w 0x182415e41e18686 0xa1e16f82bc84c7 0xaf2081c1030579 0xce415e428d8c16))) (q (q (w 0xa4617182bc851f 0xaf2149c2db0579 0x1ec15e407f80fe 0x1b603682bc80f7) (w 0xaf20acc1590579 0x92415e416182c2 0x9ce13982bc8493 0xaf2126c24d0579)) (q (w 0x7c15e415182a2 0x9d613a82bc803f 0x96213bc2770579 0x96c118425984b6) (w 0x22612d80888463 0x2e3a0bac61302e9 0x59410e425b8a36 0x7c352429982d6)))))) (q (q (q (q (q (w 0x217c00387f48537 0x33d410b4007907a 0x8fe0868117047e 0xa864c0800112e1) (w 0x2b0449c81970015 0x26ba075c6db01d6 0x65e2a1856f1a2e 0x10606480410189)) (q (w 0x2042062c61b0dfd 0x2e2064c19f044a 0x1a344af40b9827a 0x13140658870827b) (w 0x96419442258d02 0xa643c680d916aa 0xa8e085816502d6 0xf5c26e815b084d))) (q (q (w 0x2ec260861b0dfe 0xfec1f981da82b7 0x28fc10580c31566 0x7140ad83fd0412) (w 0x312061c4c1110a 0x31605d83d7083a 0x31406483fd0145 0xa3414d40a38186)) (q (w 0x150c11a85c68187 0x29444f188a11b22 0x5640a540c58c66 0x89457740c9820e) (w 0x21c20adc10b016e 0x66a0e2ccfd122a 0x492015c1130056 0x54c05f80c50702)))) (q (q (q (w 0x31612285e30262 0xa3c092c28d0d49 0x11e02388f283b7 0x11a010c0250041) (w 0xadc12c40258086 0xbcc0a68d030656 0x4f609e8954808f 0x3112104c07b0305)) (q (w 0x91c438420b84c6 0x1c6038807b04e6 0xa1c047806d0879 0x25e469288ee844b) (w 0x19343078674848f 0x15842d742738946 0x128c00542878a62 0x12bc3168672851f))) (q (q (w 0x2f94680800a8537 0x15b400542a59582 0x3dc11642a79436 0x55411d41398272) (w 0x10ba0aac161049a 0x188427b42b19a72 0x1b3c36886791712 0x244050800a8567)) (q (w 0x2a020c041018e 0x24636c8195045e 0x2861938bdb04e9 0x852117ccaf1035) (w 0x64402942159b9a 0x51c08c41918aea 0xade3aa88ee8233 0x65436786a90015))))) (q (q (q (q (w 0x346a15dc5670db2 0xe0453a42bd8a96 0x1a2c13542bf8c62 0x326402784fe84d7) (w 0x7c40068198809f 0xb063548b668333 0xb26260810b12fd 0xb2e0a38153100d)) (q (w 0x16443c489e30c79 0x1a7a16bc4830aa2 0x49c32042d984c6 0x19e40278d2a85b7) (w 0x54c06986cf0dfa 0x15ec36a8001074a 0x34e3f0869e809f 0x36000800d008d))) (q (q (w 0x11e25284b10015 0x12bc00585b70181 0x54e13889070966 0x28d2138c29319b1) (w 0x375c00542df891a 0xa2e004828a85c7 0x71a172c0091499 0x2426741c78012)) (q (w 0x85e004821685cf 0xe7a174c0091b69 0x245ed42eb8012 0xbbe0048b7a85db) (w 0x10d2178c0091511 0x2416e42f38012 0x146004805085bb 0x14a041c0090105)))) (q (q (q (w 0x2418c40538012 0xbe60048a3e85ef 0x7120fbc00903ed 0x2405041c58012) (w 0x8fe004823e8143 0x258a004c0090321 0x2b5a0c8c5eb0be2 0x13046108b6703a2)) (q (w 0x1a9217dc0010182 0x1bec1dd42fd84c6 0xe9400a809085ff 0xb0a00ac56f0db2) (w 0xa4c13880410382 0x7d41758d1d0516 0x27e0fa8225013e 0x1fea0e0c4a10015))) (q (q (w 0x18c37742258922 0x53e0a7887080c7 0x9c629384891541 0x25ea0f0c1e105ed) (w 0x1ed400542c39ba2 0xa9e6808a1b054e 0x12dc60a87a910e1 0x247c2af895485ef)) (q (w 0xc0e00089628603 0x24b217bc3e305ed 0x21c2182c9610abe 0x23440c04309881a) (w 0xcec00081fb027e 0xc2e1248328827f 0x702147c4af051d 0x1bc02041c1895a))))))))) (q (q (q (q (q (q (q (q (w 0x1db2020cbb110e2 0x704020430d8a4e 0xc3e1de881a8083 0x22e0a0808b05c5) (w 0x286c68084410015 0x3352171c6d903f6 0xa1c00541af835e 0xa1e36c84411a02)) (q (w 0xa1a11cc239149d 0x9b2189c2050972 0x340e2426d828e 0x5a46628ace862f) (w 0x26f43888a070e8e 0x49c1c585230e7e 0x1c442948d8a8633 0xc6e09789cf1346))) (q (q (w 0x236a061cd950185 0xc7e490891d0e42 0x2982190c87d1709 0x36540ab432586e2) (w 0xc9e0998dd882af 0xcae234852b159d 0x9b66ca810b04d9 0x424040ccd70101)) (q (w 0x8f439b83991026 0x33445a0432f9b2a 0x206c3fb810903fe 0x40ce8093065e) (w 0x1d042a683e9071a 0xcbe6ca824b0fae 0xcc639b83251069 0xcbc1988b7d0825)))) (q (q (q (w 0x412587d70ea2 0x16341b780388497 0x1d1c3c487af1722 0x1d6416a823d191a) (w 0x4bc67582650712 0xc3402682fe8073 0x88465a42658b12 0x10bc656804d180e)) (q (w 0x9c44d7863f0eca 0x15344cd82d7014e 0x1362f783e700ce 0x743778cad0619) (w 0x72c24882851542 0x17b416a806707ce 0x4c40b583168397 0x30e443242219b2a))) (q (q (w 0xbe45e9427192ea 0x1e443842d790e2 0xad410b406f80de 0x2c04783f90552) (w 0x4c037827b1a42 0x3a203ccd9503ea 0x3654088408f9b2a 0x4466ca811681d3)) (q (w 0x50a08bcd950241 0x36540a541219b2a 0x24e6ca80928287 0x3fa07bcd9501ed) (w 0x365408340ff9b2a 0x44e6ca8112820f 0x61a0a5cd9502d5 0x36540c5416b9b2a))))) (q (q (q (q (w 0x62e6ca818e830f 0x2fa0c7cd950325 0x36540cd40bf9b2a 0x66e6ca81a08327) (w 0x69206ecd9501b9 0x36540d341a19b2a 0x69e6ca81aa834b 0x3620d5cd950371)) (q (w 0x36540df40d99b2a 0x2966ca80a48373 0xa0dfcd950385 0x365422540039b2a) (w 0x71e6ca81c68387 0x7520e6cd950399 0x365403541d59b2a 0x7666ca81d880d7))) (q (q (w 0x79a01ecd950079 0x36540f541e79b2a 0x1666ca805883d7 0x7ba0cfcd95033d) (w 0x365410141ef9b2a 0x6f66ca81bc8407 0x85a107cd95041d 0x365410c42179b2a)) (q (w 0x2366ca808c8433 0x87210dcd950435 0x365410f421d9b2a 0x9ee6ca8808843f) (w 0x8aa114cd950451 0x3654116422b9b2a 0x8ee6ca823a845b 0x14202fcd9500bd)))) (q (q (q (w 0x365404e40519b2a 0x2de6ca80b6813b 0x6a2122cd950489 0x365404d41a99b2a) (w 0x25e6ca80968137 0x8ca129cd9504a5 0x365407d42339b2a 0x5966ca816481f7)) (q (w 0x952098cd950261 0x365408442559b2a 0x14e6ca80528213 0x2a2034cd9500d1) (w 0x365408540a99b2a 0x6e6ca801a8217 0x432009cd950025 0x3654068410d9b2a))) (q (q (w 0x3e66ca80f881a3 0x54200fcd95003d 0x365412b41519b2a 0x5666ca815884af) (w 0x5820fbcd9503ed 0x365408141619b2a 0x56e6ca815a8207 0x83208acd950229)) (q (w 0x3654038420d9b2a 0xa666ca829880e3 0x4e2064cd950191 0x365415141399b2a) (w 0x3166ca80c48547 0x55211fcd95047d 0x365401541559b2a 0x28e6ca80a28057)))))) (q (q (q (q (q (w 0xb22004cd950011 0x365408c42b59b2a 0x21c407b817c8233 0x1ce03981d50172) (w 0x21c20eac22710b9 0x7b4497410d821a 0x77e0ef899283db 0x308a130c261129d)) (q (w 0x3c65889c100b6 0x26f43888747023e 0xe2c0d985230e7e 0x1b7402c405b824e) (w 0xb265aa8258823f 0xa041a88231012d 0xce0f781eb0066 0x25e4b486871319))) (q (q (w 0x504016808b1841 0x130408581a7056a 0x8a40358870805b 0x3fc089887080d7) (w 0x44c0ac80e88117 0x3fc0a6822c8453 0x5840aa822910e2 0x6dc10440ff8296)) (q (w 0x51409d81e710e2 0x42c260825f153e 0x4ee0a881a703de 0x25ac0a2c68d0351) (w 0xd54081828a829b 0x21c407b81eb0286 0x56443840f78192 0x3ee07d810c834f)))) (q (q (q (w 0x2f1c086c01f05f9 0xcb4126808a83cf 0x1b7400f86a283d7 0x79e5e386b103ce) (w 0x826178875704f1 0x9e626080931841 0x201c50a8aa5045d 0x408481c301da)) (q (w 0x1a8c05786a4845f 0x363c2a1822f05e3 0x79c358803d05ce 0x24c4bf80e7033a) (w 0x94c12f8a9f023a 0x87a01ecbc70982 0x204c0848183036e 0xf413c81c30042))) (q (q (w 0x13040f3809304a6 0xc94407403d978e 0x8be0d4881b100a 0x408482e78386) (w 0x88435882f105fb 0xf45e381e7033e 0x17c19288da8443 0x20d40e1881304da)) (q (w 0x1ac401e82211242 0xf60f38bc70002 0xe3411e80650fb1 0x207c40784a70bd2) (w 0x70c0e888191036 0x79c5e380010212 0x70c4fa880e80cb 0x87c1af81b70306))))) (q (q (q (q (w 0xa454f811d00ca 0xdfc095802b0042 0x79c049825304f2 0xf42078bc70982) (w 0xa609882fc8043 0xb40f787570b05 0xae01581c4805b 0xb417380658296)) (q (w 0x435882090052 0x845e381bf03ce 0xc72010c03d081e 0x13dc08e83e304a2) (w 0x6f2014c23d09f2 0x7cc443402d828e 0x70c55b403d8152 0x7161a681a88257))) (q (q (w 0x57c12c421f82c6 0xb2c11d81bd0372 0x79c10f812a82bf 0x3401540218042) (w 0x4f2015c14b0262 0x47c18740218042 0x2f1c0f380010d62 0x1f9a095c0210cba)) (q (w 0x15541c981ff01fa 0xb4429809b11ca 0x66c054803d0fc2 0xf632e80010d62) (w 0x203c006806503d1 0x4ac076803d1032 0x70c01081e7178e 0x41c0bf403d83ce)))) (q (q (q (w 0x325c02582f90842 0x2ebc43085430282 0x178c3f0827d186e 0x4187819b0212) (w 0x1ac408f404b8cba 0x26e5e380210cba 0x34032846102bd 0x4358809b101e)) (q (w 0x8402580ed007a 0x206a01ecbc703ce 0x4358803d023e 0x70c010865d178e) (w 0x31442e403d83ce 0xb544ef88e1021e 0x255c4aa802103ce 0x3cc5e38001007a))) (q (q (w 0x514135896a8043 0x840bd81a8807b 0x1c6a025cbc70002 0x26e0a581c70742) (w 0x22c126806d04ed 0x31c4148809b01b2 0x24ac2f3877d0486 0x24444bc814b03b6)) (q (w 0x42a6896d11de 0x263c0108263003e 0x347c5e3804b0352 0x14ac13d880480db) (w 0x43408f881e8137 0x846258bc70d62 0x3160ed8c808153 0x92427889db0651))))))) (q (q (q (q (q (q (w 0x6f41f381c7023a 0x258c471891f0296 0x153434680930d62 0x3f6062801f0002) (w 0x258c41e8799123d 0x31407e810d8d1a 0x2f1c01080010a9a 0x1ca054c0a900da)) (q (w 0x2a41a6407383e6 0x474439406d80da 0x6a054c4e502fe 0x8c2062c101036e) (w 0x40bd40fd8356 0x263c303824511de 0x4bc190831e8203 0x43e010854d0622))) (q (q (w 0x19c4348d890431 0x23bc4958c390262 0x43c000854d12f2 0x1b401081a90202) (w 0x203a080cbc70002 0x2a4a087c2450336 0x43e08786070dba 0x24c0ab82f70dcd)) (q (w 0x8bc3ec8b3b0bd2 0x181c0cd88191036 0x47e08e83110002 0x207c084810b0101) (w 0x1e6c5038289023e 0x1f443ea8b4113ce 0x43c1f48a15071a 0x842a686b1081e)))) (q (q (q (w 0x2060808bc700da 0x2a2087c24b0041 0x32c0ad8bcf013a 0x6fc640814b016e) (w 0x43c0768a790216 0x1b4010854d0102 0x3202040c101178e 0x2bc122409d9896)) (q (w 0x84358809d0436 0x239c02688e4813b 0x2a662589bf11b6 0x132057c54d0219) (w 0x1fb43fc87f70fd2 0xca415782b91a1e 0x9c01180950702 0x8c408e8c0711aa))) (q (q (w 0x45c0d581bd06be 0x2bc0498203038e 0x274054814b0262 0x139c358808102c6) (w 0x403680210a9a 0x66a011c101178e 0x8c3c1404d8c0e 0x1b63408c208047)) (q (w 0x258c0ed89fd123d 0x23ba040c00111c6 0x1ac402586dd0436 0x12e5e380230cba) (w 0x1a9c14680591025 0x16440d4095803e 0xc3a057c00113fa 0x4057809500b2))))) (q (q (q (q (w 0x1b745e380211896 0x32e35880230cba 0x239456685e302f1 0x25410d86a705aa) (w 0x19742a680ed015e 0x1a3404040958002 0x404e80a88103 0x1b7406580950102)) (q (w 0x2f1c02586b10cba 0x1b7410d80210046 0x2f1c011865d0d62 0x6f2011c95f0043) (w 0x8a025c14b03d6 0x8601089550d1a 0x25ac011c13104dd 0x25669283008103))) (q (q (w 0xc9441e808d060d 0x41378963003e 0x25a40108bf112d6 0x20204ec94512da) (w 0x8404e88e317e2 0x1ec05c408192d2 0x206203dc17d0306 0x27601086db00b2)) (q (w 0x1b6c2c3809505b1 0x27400089630042 0x25a40408bf112d6 0x20410d88e28103) (w 0x2fc44b580210db6 0x256343808192d2 0x276068817109f9 0xeb2054c34b01dd)))) (q (q (q (w 0x1e42057c4c1037e 0x7f43f782d30152 0x2464075823d00ce 0x2a62b4893d04ba) (w 0x254065c2690041 0x3da040c0810d1a 0x55408c820d16a6 0x42c5b081ee812b)) (q (w 0x7ec085807a81a3 0x3ae07e80e880f7 0x73419482c900d5 0x1ae098814b0002) (w 0x238c4b1827d0101 0x17c00080c30d1a 0x3b601e819b0bc6 0x1f8403880d10699))) (q (q (w 0x17c02c819b01da 0x4040865d0212 0x17e010803d01e6 0xf402f80451031) (w 0x8c404e40458042 0x14404a88cd0b3e 0xb409f8181020e 0x1ac40a38119041a)) (q (w 0x86c098814b0002 0xc453c8021048a 0x8401e80f3008a 0x116093818c805b) (w 0x1a14028c9010195 0x8202fc0511786 0xdc402440958062 0x1a34040883d12c6)))))) (q (q (q (q (q (w 0x972024c021011a 0xe4c04088dd008a 0x238c02d891e808b 0x11434989bf12ca) (w 0x1a6400080810092 0x17c061802d012a 0xdc408e89f4805b 0x238c01b883d14be)) (q (w 0x2543468021011a 0x2541a6802d00be 0x1dd4471402d80be 0xb434680378102) (w 0xb602f80950002 0x11604a80ff0699 0x4c400680650699 0x17c04a802d008a))) (q (q (w 0x25143468951001b 0x401b400d801a 0x31a016c90512d6 0x264102804700fe) (w 0xec0e782c50fea 0xdc42ad813316c6 0x8cc03d883d10be 0x1c743a8800d03c2)) (q (w 0x7c01889d10fae 0x25ac00089630042 0xde040838d120a 0x1d0401b889f1031) (w 0x258c01689d10fae 0x25ac4718001071a 0x1a34482800d0102 0x842c3890503be)))) (q (q (q (w 0x841a680508043 0x258c5cc891e8043 0x17c000800d0102 0x8402f81db0d1a) (w 0x6fc0a7402d80a2 0x1ac411481db0096 0x8402f81310296 0xb6028834d005a)) (q (w 0x3ec3a580b10325 0x3741af8b551722 0x29f442f814910e2 0x734194823504b2) (w 0x17b41cb8381017e 0x17c09880010296 0xb404082d501ea 0x1acc0108051001a))) (q (q (w 0x36028805f0002 0x54410e80c900d9 0x145c20f84e28043 0x10442c986310792) (w 0x294454e8a07055a 0x1d1c3a5874f136e 0x3312016c3e70922 0x282443c8d0d0e8e)) (q (w 0x369c00140378716 0x21e46868709019e 0xde097854f006e 0x35f43ae848d0635) (w 0x30429f403b99e6 0x11615a813b03de 0x2b8a023c25f03b1 0xe24630404986de))))) (q (q (q (q (w 0x21c405288b28097 0x52c1d1830a80a3 0x22c028405b82c2 0x40c050818e80a3) (w 0xcb4194804305ca 0x8a40e38051049a 0x10e02d81610296 0x11a028c00d1ab1)) (q (w 0xd400740478176 0x153c01b88790e12 0x4bc6148018801f 0x1d0438982d08033) (w 0xd609787950ea2 0x1f9401bc2f501c9 0x1cd41588d7d06da 0xd42c88d7b090a))) (q (q (w 0x5c00c83890706 0xc6a00cc529025e 0x16242a58d7d006e 0x4bc00b85290032) (w 0xde0068dc68033 0x5fa02dc0710335 0x114079405f8216 0x7c09286490002)) (q (w 0x1b4c3ab8658808b 0x75c0528b550036 0x217c2a181f30172 0x247c4b4832714ae) (w 0x1a34085811d11c6 0x1acc0008649027a 0x840c181a9008a 0x82c000810b024a)))) (q (q (q (w 0x17c5e38037003e 0x16c0e28bc7003e 0x2d9a010cbc7003e 0x2bbc6108ab3047e) (w 0x11626080c105f6 0x21c2728cf504bd 0x860108a8280b7 0x6609780191345)) (q (w 0x24aa02fc00d0b9d 0x1965e3801f024a 0x112038cb030d45 0xc643d840458002) (w 0x24c08982e91092 0x23bc2c38163008a 0xa4c145407b801a 0x50c13a8187052a))) (q (q (w 0x21c203fc01f01d2 0x240fa809f0026 0xbac016803b1092 0x161c03f810302b2) (w 0x36cc120898512da 0x15142a181e510d2 0x1bbc02b89bf044a 0x18c40086f7046a)) (q (w 0x40c8897907ce 0x23bc03d8951025e 0x82c09280710922 0xb60108bc7003e) (w 0x37c04980191091 0x261403d8951005a 0x1c424889bf11de 0x2f1c00f8021024a)))))))) (q (q (q (q (q (q (w 0xdc3318065006e 0x6649f8bc7003e 0x2f1c00f812514c5 0x84c42f402d8032) (w 0x9d40b482c5024e 0x1e3c0b587130f66 0x1af42c886830f2a 0x2d1c01285430af6)) (q (w 0x37c045811305d2 0xfcc26086a3008a 0x6442c3840f02c6 0x640f184910002) (w 0x7c01080370416 0x62012c02d178e 0x69a012c025086e 0x1fd402b807f013e))) (q (q (w 0x1bbc2a18235000e 0x89458586f700c6 0x82c4b1885f07ce 0x6442c3840f003e) (w 0x67409784910002 0x1163468018800f 0x82c0f1868d000d 0x3c5e3801f006e)) (q (w 0x64012802d137e 0xcac41e40078042 0x2f1c000804512c6 0x84097802d0032) (w 0x8404980068043 0xdc10581e3004a 0x320400c8bc7003e 0x192403a40078032)))) (q (q (q (w 0x2f1c00f8037000e 0x1e00c834d0032 0x1a3c00340199602 0x10c5dc40078032) (w 0x2f1c00083f3006e 0x2652003cb2d000e 0x264402680198d0e 0x344b78825125a)) (q (w 0x204c08a8926803f 0x278401982d68043 0x1c2608047033e 0x1c1c58176804b) (w 0x841e881e2805b 0x7e00f81a9007a 0xa6415180c501d5 0x1c16981848043))) (q (q (w 0x10ac02b8ab08067 0xf8c0198803096e 0x25ec2f4823d1abe 0x1444ca80010c0e) (w 0x25bc00f81c3025e 0x1c0068991125a 0x265409881dc803f 0x24b400f88f100a2)) (q (w 0x265200fc00d1322 0x7c4c88051060a 0xaf451a401f801a 0x6cc0e4804b0c32) (w 0x1c443a7812f124a 0x2f12019c7130f2a 0x21c200fc01f07a2 0xdd201ec04100f2))))) (q (q (q (q (w 0x235200fc905003e 0x3ac11683db00b6 0x1c0a58093038e 0x7e00f8a648083) (w 0x193c013810511a9 0x71c075822d0746 0x52c36a82030126 0xb6a013c0070262)) (q (w 0x35dc003404386e2 0x2a0c08a814c808b 0x1362bd82088097 0x12e01b89050095) (w 0x3aa02dc6d50435 0x7c2031c00700da 0x85c08b80ab0362 0x5742be82eb041e))) (q (q (w 0x1400d81730222 0x6fc04980e700c6 0x23b40078866800b 0x6e00381c3137e) (w 0x70c0078d2510c1 0x2cd44724063800e 0x2d3400d800100c6 0x26fc00f80670386)) (q (w 0x46b4401b800e 0x6c470895d03aa 0x6e003801f00ce 0x1600383470009) (w 0x88c22480451469 0x1c9c3af874f0f2a 0x1c3c38887130bee 0x6cc49282a112c6)))) (q (q (q (w 0x4bc6928b850b16 0x11600381c300ce 0x18e00082471902 0x103c0e184e7000a) (w 0x1c48289bf02c6 0x14071895c800b 0xdc02589050036 0x241400d4005803e)) (q (w 0x18c5e2401b8096 0x18e00389bf0386 0x1344ab8d251285 0x18c470895d0002) (w 0x103c48280050036 0x1c0258037003e 0x854163838e800b 0x1e541118bd504b6))) (q (q (w 0x1c4c24487270e9e 0x3c4142870f0e22 0x219c4c985f718ce 0x19c4c0896b121a) (w 0x170200dc0070386 0x215443480a702ea 0xb1c61c83e71552 0x26dc60583b916fa)) (q (w 0x1c443a7870914a2 0x5bc387875f059a 0x1c00680670386 0x178c1c080d901be) (w 0x4c401381a100d6 0x58c00d80010daa 0x1c0e184e70296 0x6c02d895c8037)))))) (q (q (q (q (q (w 0x9e013806a8037 0x58c0e184e7178a 0x136003801b074a 0x1344ae804f004d) (w 0x14482801b074a 0x7c207804b02c6 0x1a002c007006e 0x34940e1401b8056)) (q (w 0x145dc4027800e 0x66c00087e0800b 0x207c482898d0057 0x7c025c40f000e) (w 0x404b404d800a 0x7c026802712ea 0x3582013c00512b6 0x34cc4ff404d800a))) (q (q (w 0x4098897504e2 0x26440e1804d131a 0x12c03388eb0296 0x7c002895b004e) (w 0x62002c007001a 0x344b7882501f2 0x1643074019800a 0x75c13380cd03a2)) (q (w 0x22c18482bb0016 0xa9459385370a62 0x3cc260883302a6 0x2052013c0070db2) (w 0x316a025cb9304aa 0x4cc1c5884706e2 0x1ffc433820105a6 0xa3c14388ed1326)))) (q (q (q (w 0x8cc12a831305c6 0x248c6a6404d800e 0x201c15381fd0fb2 0xf9c3d087411692) (w 0x440d823d1aaa 0x13440c880f1042 0x1b64025802704d6 0x1400f840f0032)) (q (w 0x16641434019800e 0x6ac14781f705de 0x52c085823302ca 0x12c0d48a790db2) (w 0x660028019006e 0x1cfc52087111685 0xeb45f481270b32 0x25ec11e816310d6))) (q (q (w 0x3426088f10002 0xf8c6a64027800e 0x15a40fe8d8f1006 0x6fc4a982a5004e) (w 0x436d897b0586 0x103c4788051132a 0x34003896f00ce 0x1440118994804f)) (q (w 0x1400f8941004e 0xaea011c00d0032 0xa94057853703ae 0x1b64419856702a6) (w 0x8f40338226804f 0xafc1d8404b800e 0x29443a6811b009b 0xb4c3c887230e4e))))) (q (w 0xa9c03e81fd0fe2 0x8f4025885b16b2 0x9844a289510bce 0x9c36c894f11be) (w 0x12e003840f02c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,25389877308237277976117252),(2,15033303124),(3,40),(4,9408825853331977175185),(5,14631420108),(6,127),(7,29319661237462239222685721),(8,123709488275657),(9,77077212075464699019419793),(10,9408924968809407963293),(11,436899197472710678),(12,132498668027928),(13,136903627808951),(14,34155733401252737667211269),(15,917576),(16,4665481632051931431215814579224617),(17,139654150881364),(18,1148536116775297177),(19,631422266118178945806923907224),(20,549710364953614070321619853353),(21,1121528262033612841),(22,463918594066350111),(23,77078208559968936361394324),(24,16711950460),(25,5699666615676054014185330331295761),(26,7159970396577662406119820561195033),(27,254),(28,11419241675325976445856407601944493613014984237081),(29,3568273057008986527568393982887274411282604038),(30,347124904758320601554948160738550470549636),(31,13577366650333441073193),(32,631414105426111622952122556568),(33,562980192071688217),(34,569490201430793350606058086425),(35,1148536116775297181),(36,562984041973129238),(37,5172611204040047997418450453078041),(38,792359005803951587129274368048),(41,77077212070959999679103121),(47,2080893),(52,828749752879448209),(53,9187437919893873459241),(55,110510717673609),(57,905324690842820761),(58,15033409632),(59,2031740),(60,42373645600380932807077069096320376967),(65,9408924968811555643564),(66,77076658808251026444042385),(67,138003005079700),(68,900803498022608937),(69,14295408774),(70,123709488275613),(71,12684992669),(72,9408924968810817503391),(73,14295474325),(75,16644964464),(77,64383048229620229421637656),(81,77077286110168663129817184),(84,180358164797928440228392356615516987682619542106087449),(86,113260906021007),(89,1441220607818932253),(90,479164098140114835557433659434000065962004),(91,117110270623897),(94,3800308532600855928854),(98,64382716336878129972977797),(102,1148550411701723343),(105,9445854494003337691177),(106,1843324),(107,4612194978514816180241),(108,860288695844176020),(109,38085258954455229361668140),(112,1153061707037728927),(115,120410818715796),(117,828760197904236585),(120,29319661219451688064376857),(121,1753174),(132,16711622809),(133,14295441557),(144,103366039732372),(150,1261055727171215367),(152,16711622839),(154,563005484932898857),(155,963870386418819095),(156,101167351931027),(158,1835104),(162,827416),(165,1499315),(166,16643981336),(169,1148550411231920343),(178,12416639129),(194,31433842382079911780335633),(196,2109625640724032447088759733911560),(197,138003005120645),(199,103366442541220),(202,1148550411231813822),(203,5172628535200966648382453318885384),(204,4503234731298638596564564281770119),(205,16712007833),(210,140200014766233),(212,1015832),(213,101167016550548),(214,4612194980716792324125),(215,4482925090337709421023516674891912),(217,68723436609558),(218,3210062261837581508633),(221,4612194984565418565661),(224,119860794826897),(225,53332085645337),(229,20771479608898944900295789939976904729),(233,10604224542),(239,8322482272),(246,529902417261743879431704092697),(252,1080949679657328681),(264,990909029500035206),(268,10331005444224769531912),(277,140204444491959),(284,108202661339699891323396137),(288,3837386685925652897799),(290,16712007863),(291,69519949801178195271426073),(298,140204444491929),(299,127005875183751),(300,1035923583015108649),(302,116556286443604),(306,1393950400484740346566667326414419067824111662),(307,1153061707843297487),(309,991256),(313,42540468493657344861576027871219417129),(321,9408965504507341160638),(327,132506252427473),(331,9408960997607634886801),(332,117110606323865),(333,77380144857960215316136109),(336,8053940326),(338,9445818456958974992544),(339,9445818456958840340639),(340,71939277553794800009076881),(341,9445881521099398504638),(342,13208364209366677250121),(345,77380661330763833568460990),(347,1148522916661870622),(352,77078282225339795259326612),(359,128452537753131901748846600),(366,132503634845841),(367,18777495616067495222860172621615841324),(370,140200551833772),(374,12819341489),(375,9445881516150320717996),(377,9408857406568660320428),(385,16710942820),(394,279253416688271382),(501,68623545472857121149529425114755809284),(504,9408924968811890991249),(539,14362320982),(559,13577312604388730724400),(644,8265100723905849688212),(731,1148550411634614491),(741,31433842382079911780335624),(743,17046683773),(764,136347026006057),(775,1117020816129196073),(801,13503584177088541343790),(836,1736825),(857,15436062822),(891,31435871731111196889497625),(904,3514649),(908,3383583),(915,3481897),(936,3547457),(940,309519165997544756919495245870),(945,1008928926440464542),(961,212),(985,3481969),(995,9408875428115404546150),(1008,1080992019110232105),(1082,9150598491986426708088),(1154,121),(1170,563003285842878486),(1243,3383639),(1247,67),(1248,175925551824927),(1257,1153061708313116883),(1283,3514721),(1288,9445881521098324426911),(1294,77077913344508114605678737),(1301,69517404073944176476626992),(1302,9445881521099398504670),(1316,105015844151461),(1320,3383655),(1326,9408879933364500881543),(1329,13422796872),(1330,1638472),(1337,959379434061930644),(1338,9445881514501254660255),(1340,10201571352),(1345,1245208),(1350,1013428127954034847),(1383,1585329197751697481),(1390,3514697),(1394,983009019209995691254937231378),(1397,10330568524684251570193),(1403,99135717629532080812924953),(1407,34156139369260889183748144),(1411,140204444549345),(1434,3800421132485601181704),(1436,56829324605287432133439569433671221335),(1439,3449113),(1442,279249566853939220),(1468,100066027610166),(1470,126454307012669),(1480,175929444237353),(1481,16644735060),(1500,1736788),(1505,16644022392),(1507,248),(1511,108312969494662),(1524,1396146123605008409),(1529,10921215642754074615825),(1536,2031741),(1542,9408663734191356371094),(1546,7859249834636969386117),(1568,1261030437329993745),(1587,1261055726500126728),(1600,12214837302),(1629,9408924972110761615519),(1652,227061969379350),(1653,4169428084752130891798),(1660,9408956494009484279928),(1667,62569327548896197049720968),(1682,3800421132487614603289),(1704,11474370266437979136041),(1707,16644833376),(1720,1585329197751574557),(1755,9408924968811421229213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x13e00381b510cd 0x349402780010d65 0x33a4384404f800e 0x25dc323816d14ea) (w 0x16a2028c12f0db2 0x1b4404886670a6e 0xb4c3a783b10702 0x7f40b687f70e22)) (q (w 0x458382a716fa 0x13c2b78db700a2 0x161c0978d2503be 0x13e00386d900ce) (w 0x1b2c4e9845b0581 0xab411c86310c86 0x146003800d081e 0xe041e480871421))) (q (q (w 0x1d4456e83b115ee 0x1e9c02887a10f3e 0x15bc6208ae501be 0xab2028c00705a6) (w 0x1c44528874f009a 0x1f9c16980510e12 0xa9c5bc882f03fa 0x2cd409b81231b6e)) (q (w 0x238c476800111ca 0x2414013804b009e 0x1b640338163081e 0x3542013c007137e) (w 0x21644e98be90c62 0xacc1c080a90052 0x42f3823d0ace 0x97449988dd03da)))) (q (q (q (w 0x103c0138b930d12 0x8c36c8019003e 0xa6a013c007000a 0x99c1394029858a) (w 0xa94103887505c2 0x2340418a8d02a6 0x12e003822b0db2 0x3034056819904b1)) (q (w 0xa0400a83a501c2 0xbbc43383f104fe 0x65c08e812910ea 0x183c1f38b35019a) (w 0x1b64033840f12ee 0x56003822b0296 0x93c2e5802905e5 0x19dc33c8b39046a))) (q (q (w 0x1b44155800b0a86 0x191c0a586d9032a 0x1ffa014c0070b6e 0x23c50e812117e6) (w 0x25ac2fb80930a72 0x22c090404d800e 0x2c14e829f14ba 0xec4162829b0ce6)) (q (w 0x19dc026884706e2 0x8ac0a586d9145a 0xa3c323858703be 0x154045404d8b6e) (w 0x63c09082350646 0x292417685cb0112 0xf8c04c82c505ba 0x33e40cb81cf0536))))) (q (q (q (q (w 0xe74172804d0a86 0x1c9c3a780290702 0x1c3c3888719136e 0x219c0948c670e12) (w 0x253c00a86471976 0x24144b585f70096 0x19c0b1840f0456 0x8c36c801f0032)) (q (w 0x1c013814b000a 0x541158b92802b 0x560028023004e 0x1c00086d701a5) (w 0x103c4c880970033 0x34002801f002a 0x201404d81ac800b 0x9405181a91032))) (q (q (w 0x5600384c1008e 0x1c409802b1251 0x5632e8015003f 0x8dc01f845f01b5) (w 0x1d3402483150f66 0x4cc4e0838b0366 0x1c006861d05aa 0xb5401681d28047)) (q (w 0x8c4b14027800e 0x1fd2011c02710c2 0x1c16a883d01ae 0x8c03480730d1a) (w 0x66c08485e30352 0x3cc085814d0002 0x6bc1084027827a 0x14c00983f900de)))) (q (q (q (w 0x2c2be81f50552 0xa604980e714e6 0x238a013c0271505 0x7c00a8027028a) (w 0xdc002865d120a 0x4c03c815c802b 0x2c2be80851a0e 0x240fa8a730382)) (q (w 0x35c41f540098126 0x5c01d80350e8e 0x21a440080091092 0x139c0b189bf130a) (w 0xe241c08ceb047a 0x70c09782d5017a 0x172c02b805d000e 0x8f437b8241030a))) (q (q (w 0x1c0e1812f05aa 0x5e4c9800112f2 0x1c0e180010045 0x4d416f8afe8047) (w 0x1fd43fc802784ca 0xae003875905aa 0x139c0b180090045 0x4bc16a80bd0702)) (q (w 0x20f2004c0070386 0xac00481f9004e 0xe2402b87590376 0x2f401c81850b96) (w 0xb5432e823d19d6 0x4bc49281b3137e 0x2baa004c0070386 0x8e00381c30066)))))) (q (q (q (q (q (w 0x4c23a8c150079 0x1fdc0fa80290382 0x29cc3e3800b0046 0x6ec41f809301ce) (w 0xa8443089630c3a 0x5c60080010012 0x70c0078037120a 0x1c4df8015000a)) (q (w 0x17b4181400994ca 0x2e00385f90be6 0x52c08581650041 0x3e0d48a79000e) (w 0xb9428487630505 0x6ac5e780c50316 0xa6412b802501d6 0x2dc0b281a50272))) (q (q (w 0x3c00088210216 0x52c01b826b003e 0x1c002865d002a 0x5144b7400f9772) (w 0x9545e14013801a 0x241400981a914f2 0x70c4af400f801e 0x244774013800e)) (q (w 0x564af80050016 0x36409480df1689 0x1040358381056e 0x54188814b0262) (w 0x24140b182d51326 0x1401b801309ce 0x564958007001e 0x5400580091901)))) (q (q (q (w 0x2600a8075000a 0x2d200bcc010029 0x1d3c59f8a07137e 0x3641dc80df0e96) (w 0x1040fc806b0702 0x70c27380170262 0x3c0b182d50cba 0x52c0028015006e)) (q (w 0x5403a80070012 0x354004c01514c6 0x10da00bcc01002b 0xa5c3ed40118022) (w 0x6240168061104e 0x1c000883f105e 0x217c14b87f4803f 0x10c0b380610d1a))) (q (q (w 0x1d2c59f8c81025e 0x37c049801f0166 0x5c008805f005e 0x58c16a800b0cba) (w 0x1400a8009001e 0x8ac2e7400f800e 0x54004800f002e 0x2ee400a8a63001a)) (q (w 0x412380128013 0x1c00481a900ee 0x1c0e18d56801f 0x68c48680028023) (w 0x2b3c3438123003a 0x2e44096816d02de 0xb3c3a6870f0f1e 0x24033800505aa))))) (q (q (q (w 0x444b6895f000e 0x1c3c10c88688007 0x19c24882cf01e2 0x25444b6895f000e) (w 0x6a400181310036 0xe0048005001e 0x66c53c400f9802 0x197400780010fc2)) (q (w 0x140018009081e 0x72c4724011800e 0x2c0e18a2b008a 0x1d400389bf05aa) (w 0x1f8412286990002 0xc008800f0002 0x2420780050cba 0x173a000cbb9000e))) (q (w 0x3432e80310032 0x4004840f000a 0x3c184cd178e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h64 h108 h114 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751469 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3916 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,Z1808,Z2679⟩,⟨⟨Z185,Z3996,Z185,Z185⟩,(R u85 Z1062 85),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z496,(R Z4088 u114 114),Z496,Z496⟩,Z1322,Z2276,Z3388⟩,⟨⟨(R Z616 u108 108),Z4156,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1553,Z2430,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1854,Z2766⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,Z1128,Z2044,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,Z1372,Z2340,Z3505⟩,⟨Z681,Z1596,Z2475,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,Z956,(R u101 (R Z1904 u69 69) 101),Z2829⟩,⟨⟨Z401,Z4037,Z401,Z401⟩,(R u85 Z1171 85),(R u121 Z2093 121),Z3245⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,Z1436,(R Z2380 u126 126),Z3579⟩,⟨Z720,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u49 49) u59 59),Z3863⟩⟩,⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z999,(R u37 Z1962 37),(R Z2881 u64 64)⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,Z1224,(R (R Z2167 u108 108) u122 122),Z3317⟩,⟨⟨Z564,Z4140,Z564,Z564⟩,(R u32 Z1501 32),Z2411,Z3658⟩,⟨Z763,(R Z1763 u114 114),(R Z2646 u123 123),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z826 u96 96),Z1813,Z2691⟩,⟨⟨Z192,(R Z4002 u114 114),Z192,Z192⟩,(R u85 Z1069 85),Z2022,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z500,Z4095,Z500,Z500⟩,(R Z1337 u122 122),(R u101 Z2307 101),Z3432⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,(R u32 Z1558 32),Z2437,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,(R Z1868 u108 108),Z2773⟩,⟨⟨Z344,Z4023,Z344,Z344⟩,(R u21 Z1142 21),Z2048,(R u121 Z3143 121)⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,(R Z1389 u123 123),Z2344,Z3514⟩,⟨(R Z697 u16 16),(R Z1600 u96 96),(R Z2482 u108 108),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3959 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,(R u37 Z1910 37),Z2838⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R u32 Z1190 32),(R u121 Z2106 121),Z3257⟩,⟨⟨Z550,Z4127,Z550,Z550⟩,(R u21 Z1449 21),Z2386,Z3615⟩,⟨Z743,Z1712,Z2621,Z3874⟩⟩,⟨⟨⟨Z164,(R Z3979 u126 126),Z164,Z164⟩,(R Z1013 u28 28),(R u37 Z1974 37),Z2893⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,(R Z1234 u96 96),Z2188,Z3322⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4144 u114 114),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u32 Z1512 32),Z2415,Z3665⟩,⟨Z771,Z1774,Z2651,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z836 1) 21),(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,(R u21 Z1085 21),Z2028,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z504,(R Z4099 u126 126),Z504,Z504⟩,Z1341,(R u101 Z2317 101),Z3437⟩,⟨⟨Z648,Z4164,Z648,Z648⟩,(R u32 Z1562 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R Z932 u114 114),(R u101 Z1889 101),Z2806⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,(R u85 Z1157 85),Z2052,Z3211⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,(R Z1393 u123 123),Z2356,Z3522⟩,⟨Z707,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2486 u108 108),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,Z981,(R u101 Z1934 101),Z2849⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1197 32),(R u58 Z2136 58),(R Z3262 u123 123)⟩,⟨⟨Z556,(R Z4131 u126 126),Z556,Z556⟩,(R u85 Z1481 85),Z2390,Z3619⟩,⟨Z751,Z1727,Z2632,Z3883⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,Z1025,(R u101 Z1988 101),Z2908⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,(R u32 Z1516 32),Z2420,Z3689⟩,⟨Z776,Z1788,Z2659,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3932 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z873 65) 85),Z1845,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,(R Z4013 u126 126),Z300,Z300⟩,(R u85 Z1107 85),Z2033,Z3052⟩,⟨⟨Z508,Z4103,Z508,Z508⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2330,Z3460⟩,⟨(R Z669 u69 69),Z1572,Z2465,Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z943,(R u101 Z1895 101),Z2814⟩,⟨⟨Z392,(R Z4032 u126 126),Z392,Z392⟩,(R u85 Z1167 85),Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,Z1429,Z2368,Z3572⟩,⟨Z714,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u58 Z2561 58),Z3854⟩⟩,⟨⟨⟨Z149,Z3970,Z149,Z149⟩,Z985,(R u101 Z1940 101),Z2855⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1202 32),Z2152,Z3298⟩,⟨⟨Z560,Z4136,Z560,Z560⟩,(R u85 Z1490 85),Z2399,Z3651⟩,⟨Z757,Z1751,(R Z2641 u123 123),Z3895⟩⟩,⟨⟨⟨Z180,Z3992,Z180,Z180⟩,(R u21 Z1048 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z489,Z4082,Z489,Z489⟩,Z1288,(R (R Z2219 u108 108) u123 123),Z3337⟩,⟨⟨Z603,(R Z4152 u126 126),Z603,Z603⟩,Z1543,Z2426,Z3716⟩,⟨Z808,Z1798,Z2665,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z818,Z1809,Z2681⟩,⟨⟨Z187,Z3998,Z187,Z187⟩,(R u85 Z1065 85),Z2016,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,Z1326,(R u37 Z2278 37),Z3399⟩,⟨⟨(R Z617 u108 108),Z4157,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u32 Z1554 32),Z2432,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3938 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,Z1860,Z2767⟩,⟨⟨Z334,Z4018,Z334,Z334⟩,Z1129,Z2045,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,Z1373,Z2341,Z3508⟩,⟨Z690,Z1597,Z2476,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,Z957,Z1905,Z2830⟩,⟨⟨Z402,Z4038,Z402,Z402⟩,Z1180,(R u121 Z2096 121),Z3246⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,Z1440,Z2382,Z3602⟩,⟨Z722,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u49 49) u59 59),Z3864⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,Z1001,(R u37 Z1969 37),(R Z2884 u64 64)⟩,⟨⟨Z462,(R Z4057 u114 114),Z462,Z462⟩,Z1227,(R Z2168 u122 122),Z3318⟩,⟨⟨Z565,(R Z4141 u114 114),Z565,Z565⟩,(R u32 Z1503 32),Z2412,Z3660⟩,⟨Z767,Z1765,Z2647,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z827 u96 96),Z1814,Z2693⟩,⟨⟨Z193,Z4003,Z193,Z193⟩,(R u85 (R Z1075 u69 69) 85),Z2023,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z501,Z4096,Z501,Z501⟩,(R Z1338 u122 122),(R u101 Z2310 101),Z3433⟩,⟨⟨(R Z644 u5 5),Z4161,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1559 32),(R (R Z2457 u16 16) u44 44),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,(R Z1869 u108 108),Z2777⟩,⟨⟨Z346,Z4024,Z346,Z346⟩,(R u21 Z1143 21),Z2049,(R u121 Z3144 121)⟩,⟨⟨Z520,(R Z4112 u126 126),Z520,Z520⟩,(R Z1390 u123 123),Z2345,Z3515⟩,⟨Z702,(R Z1601 u96 96),(R Z2483 u108 108),Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,(R u37 Z1915 37),Z2839⟩,⟨⟨Z406,(R Z4042 u114 114),Z406,Z406⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R Z3258 u123 123)⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R u21 Z1455 21),Z2387,Z3616⟩,⟨(R Z745 u16 16),Z1723,Z2623,Z3875⟩⟩,⟨⟨⟨Z172,Z3980,Z172,Z172⟩,(R Z1014 u28 28),(R u101 Z1985 101),Z2899⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,(R u121 Z1265 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3323⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4145 u114 114),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 Z1513 32),Z2416,Z3666⟩,⟨Z772,Z1782,Z2653,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z293,Z4009,Z293,Z293⟩,(R u85 Z1103 85),Z2029,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z505,(R Z4100 u126 126),Z505,Z505⟩,Z1358,(R u101 Z2320 101),Z3439⟩,⟨⟨Z656,(R Z4165 u126 126),Z656,Z656⟩,(R u32 Z1563 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,(R Z933 u114 114),(R u101 Z1891 101),Z2811⟩,⟨⟨Z372,Z4029,Z372,Z372⟩,(R u85 Z1158 85),Z2054,Z3231⟩,⟨⟨Z531,(R Z4116 u114 114),Z531,Z531⟩,Z1422,Z2359,Z3524⟩,⟨Z708,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2487 u108 108),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,(R u101 Z1935 101),Z2850⟩,⟨⟨(R u65 Z437 65),(R Z4048 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),(R (R Z2139 u41 41) u44 44),(R Z3263 u123 123)⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,(R u85 Z1482 85),Z2391,Z3620⟩,⟨Z753,Z1728,Z2633,Z3884⟩⟩,⟨⟨⟨Z176,Z3986,Z176,Z176⟩,Z1031,(R u101 Z1995 101),Z2909⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,(R u121 Z1277 121),(R (R Z2196 u41 41) u59 59),Z3328⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,Z1520,Z2421,Z3691⟩,⟨Z804,Z1791,Z2660,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 (R u65 Z875 65) 85),Z1847,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z323 u5 5),(R Z4014 u126 126),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),Z2034,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z511,Z4104,Z511,Z511⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2332,Z3465⟩,⟨(R Z670 u69 69),Z1591,Z2469,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,(R u101 Z1896 101),Z2815⟩,⟨⟨Z395,Z4033,Z395,Z395⟩,(R u85 Z1168 85),Z2058,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z542,Z4120,Z542,Z542⟩,Z1430,Z2370,Z3575⟩,⟨Z717,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2564 u49 49),Z3858⟩⟩,⟨⟨⟨Z150,Z3971,Z150,Z150⟩,Z989,Z1958,Z2856⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1214,Z2161,Z3307⟩,⟨⟨Z561,Z4137,Z561,Z561⟩,(R u85 Z1493 85),Z2401,Z3652⟩,⟨Z758,Z1753,(R Z2642 u123 123),Z3896⟩⟩,⟨⟨⟨Z181,Z3993,Z181,Z181⟩,(R u21 Z1052 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,Z1305,(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨⟨(R Z613 u108 108),Z4153,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1549 u96 96) u126 126),Z2427,Z3719⟩,⟨Z810,Z1799,Z2666,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1810,Z2682⟩,⟨⟨Z188,Z4000,Z188,Z188⟩,(R u85 Z1066 85),Z2019,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z498,Z4090,Z498,Z498⟩,Z1328,(R u37 Z2291 37),Z3417⟩,⟨⟨Z618,(R Z4158 u126 126),Z618,Z618⟩,(R u32 Z1556 32),Z2434,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z898,(R Z1865 u108 108),Z2768⟩,⟨⟨Z335,Z4021,Z335,Z335⟩,(R u21 Z1133 21),Z2046,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z517,Z4109,Z517,Z517⟩,Z1375,Z2342,Z3510⟩,⟨(R Z692 u16 16),Z1598,Z2477,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,Z959,(R u37 Z1906 37),Z2832⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,Z1182,(R u121 Z2100 121),Z3247⟩,⟨⟨Z547,(R Z4125 u114 114),Z547,Z547⟩,(R Z1441 u96 96),Z2383,Z3613⟩,⟨Z723,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u49 49) u59 59),Z3866⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,(R Z1010 u28 28),(R u37 Z1970 37),(R Z2885 u64 64)⟩,⟨⟨Z463,Z4058,Z463,Z463⟩,(R Z1230 u96 96),(R (R Z2169 u108 108) u122 122),Z3320⟩,⟨⟨Z567,(R Z4142 u114 114),Z567,Z567⟩,(R u32 Z1504 32),Z2413,Z3661⟩,⟨Z768,Z1770,Z2648,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z829 u96 96),Z1817,(R Z2696 u114 114)⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,Z1076,Z2025,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3434⟩,⟨⟨Z645,Z4162,Z645,Z645⟩,(R u32 Z1560 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R Z1870 u108 108),Z2795⟩,⟨⟨(R Z349 u69 69),Z4025,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),Z2050,(R Z3155 u126 126)⟩,⟨⟨Z521,Z4113,Z521,Z521⟩,(R Z1391 u123 123),Z2349,Z3519⟩,⟨Z705,(R Z1603 u96 96),(R Z2484 u108 108),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u101 Z1932 101),Z2840⟩,⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),Z2117,(R Z3259 u123 123)⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,(R u85 Z1475 85),Z2388,Z3617⟩,⟨(R Z747 u16 16),Z1724,Z2626,Z3880⟩⟩,⟨⟨⟨Z173,Z3982,Z173,Z173⟩,(R Z1015 u28 28),(R u101 Z1986 101),Z2905⟩,⟨⟨Z473,Z4062,Z473,Z473⟩,(R u121 Z1268 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3325⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z4146 u114 114) u126 126),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u32 Z1514 32),Z2417,Z3668⟩,⟨Z774,Z1785,Z2654,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z295 u69 69),Z4010,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1104 85),Z2030,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z506,Z4101,Z506,Z506⟩,(R (R Z1362 u25 25) u28 28),Z2325,Z3449⟩,⟨⟨(R Z665 u69 69),Z4166,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1566,Z2463,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3949,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,(R u101 Z1892 101),Z2812⟩,⟨⟨(R Z378 u16 16),Z4030,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1159 85),Z2055,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,Z1423,Z2362,Z3525⟩,⟨Z710,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2537 u114 114),Z3830⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,Z983,(R u101 Z1936 101),Z2851⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1200 32),Z2148,Z3295⟩,⟨⟨Z558,(R Z4133 u114 114),Z558,Z558⟩,(R u85 Z1487 85),Z2392,Z3645⟩,⟨Z754,Z1732,Z2636,Z3885⟩⟩,⟨⟨⟨Z178,Z3990,Z178,Z178⟩,Z1036,(R u101 Z1996 101),Z2910⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,(R u121 Z1280 121),Z2214,Z3333⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,Z1525,Z2424,Z3708⟩,⟨Z805,Z1796,Z2662,(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1848,Z2764⟩,⟨⟨(R Z326 u5 5),Z4015,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),Z2042,Z3096⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3467⟩,⟨Z671,Z1592,Z2470,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3953 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,Z945,(R u101 Z1898 101),Z2823⟩,⟨⟨Z396,Z4034,Z396,Z396⟩,(R u85 Z1169 85),Z2060,Z3240⟩,⟨⟨Z543,Z4121,Z543,Z543⟩,Z1434,Z2373,Z3577⟩,⟨Z718,Z1659,Z2594,Z3860⟩⟩,⟨⟨⟨Z155,Z3972,Z155,Z155⟩,Z995,(R u37 Z1960 37),Z2859⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,Z1218,(R (R Z2164 u108 108) u122 122),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z562,Z4138,Z562,Z562⟩,Z1496,Z2404,Z3654⟩,⟨Z761,Z1756,(R Z2644 u123 123),Z3897⟩⟩,⟨⟨⟨Z182,Z3994,Z182,Z182⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z492,Z4086,Z492,Z492⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨⟨(R Z614 u108 108),Z4154,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1550 u96 96) u126 126),Z2428,Z3721⟩,⟨Z812,Z1800,Z2667,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z824 u96 96),Z1811,Z2690⟩,⟨⟨Z191,(R Z4001 u114 114),Z191,Z191⟩,(R u85 Z1068 85),Z2020,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z499,Z4093,Z499,Z499⟩,(R Z1336 u122 122),(R u101 Z2304 101),Z3427⟩,⟨⟨Z621,(R Z4159 u126 126),Z621,Z621⟩,(R u32 Z1557 32),Z2435,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R Z1866 u108 108),Z2771⟩,⟨⟨Z336,Z4022,Z336,Z336⟩,(R u21 Z1140 21),Z2047,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z518,Z4110,Z518,Z518⟩,Z1384,Z2343,Z3512⟩,⟨(R Z694 u16 16),Z1599,Z2481,Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R u37 Z1907 37),Z2837⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u32 Z1187 32),(R u121 Z2102 121),Z3251⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,(R Z1445 u96 96),Z2385,Z3614⟩,⟨Z724,(R u101 (R u65 Z1704 65) 101),(R Z2619 u59 59),Z3868⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,(R Z1011 u28 28),(R u37 Z1972 37),Z2891⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,(R Z1233 u96 96),Z2170,Z3321⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4143 u114 114),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u32 Z1511 32),Z2414,Z3663⟩,⟨Z769,Z1773,Z2650,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,Z1818,(R Z2697 u114 114)⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,(R u21 Z1080 21),Z2026,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,(R Z1340 u122 122),(R u101 Z2316 101),Z3436⟩,⟨⟨Z647,(R Z4163 u126 126),Z647,Z647⟩,(R u32 Z1561 32),(R (R Z2459 u16 16) u64 64),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z931 u114 114),(R u37 (R Z1888 u5 5) 37),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z352 u69 69),(R Z4026 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),Z2051,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R Z1392 u123 123),Z2354,Z3521⟩,⟨Z706,(R u32 Z1608 32),Z2485,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,Z980,(R u101 Z1933 101),Z2841⟩,⟨⟨(R u1 Z411 1),Z4046,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1196 32),Z2135,(R Z3260 u123 123)⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,(R u85 Z1478 85),Z2389,Z3618⟩,⟨(R Z749 u16 16),Z1726,Z2630,Z3881⟩⟩,⟨⟨⟨Z174,Z3984,Z174,Z174⟩,Z1020,(R u101 Z1987 101),Z2906⟩,⟨⟨Z474,(R Z4063 u126 126),Z474,Z474⟩,(R u121 Z1271 121),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3326⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4147 u114 114),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 Z1515 32),Z2418,Z3670⟩,⟨Z775,Z1787,Z2657,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3931,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4012,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),Z2031,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2329,Z3452⟩,⟨⟨(R Z668 u69 69),(R Z4167 u126 126),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1571,Z2464,Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,(R u101 Z1894 101),Z2813⟩,⟨⟨Z391,Z4031,Z391,Z391⟩,(R u85 Z1166 85),Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z539,Z4118,Z539,Z539⟩,Z1424,Z2366,Z3564⟩,⟨Z713,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2560,Z3832⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z984,(R u101 Z1938 101),Z2852⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1201,Z2150,Z3296⟩,⟨⟨Z559,Z4134,Z559,Z559⟩,(R u85 Z1488 85),Z2394,Z3649⟩,⟨Z756,Z1749,Z2639,Z3886⟩⟩,⟨⟨⟨Z179,Z3991,Z179,Z179⟩,Z1040,(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,Z1282,(R (R Z2217 u108 108) u123 123),Z3335⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,Z1532,Z2425,Z3715⟩,⟨Z807,Z1797,Z2663,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1850,Z2765⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,(R u85 Z1111 85),Z2043,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z513,(R Z4106 u114 114),Z513,Z513⟩,Z1369,Z2339,Z3501⟩,⟨Z677,Z1595,Z2471,Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,Z953,(R u101 Z1901 101),Z2824⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u85 Z1170 85),Z2061,Z3241⟩,⟨⟨Z544,(R Z4122 u126 126),Z544,Z544⟩,Z1435,(R Z2379 u126 126),Z3578⟩,⟨Z719,(R u37 (R u1 Z1672 1) 37),Z2613,Z3861⟩⟩,⟨⟨⟨Z156,(R Z3973 u114 114),Z156,Z156⟩,Z996,(R u37 Z1961 37),(R Z2880 u64 64)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1220,(R (R Z2166 u108 108) u122 122),(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z563,(R Z4139 u126 126),Z563,Z563⟩,Z1500,Z2409,Z3656⟩,⟨Z762,(R Z1761 u114 114),(R Z2645 u123 123),Z3898⟩⟩,⟨⟨⟨Z184,Z3995,Z184,Z184⟩,(R u85 Z1060 85),Z2009,(R u121 Z2943 121)⟩,⟨⟨Z495,(R Z4087 u114 114),Z495,Z495⟩,Z1317,(R Z2222 u123 123),Z3351⟩,⟨⟨(R Z615 u108 108),Z4155,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1552 u96 96) u126 126),Z2429,Z3722⟩,⟨Z814,Z1801,Z2678,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
