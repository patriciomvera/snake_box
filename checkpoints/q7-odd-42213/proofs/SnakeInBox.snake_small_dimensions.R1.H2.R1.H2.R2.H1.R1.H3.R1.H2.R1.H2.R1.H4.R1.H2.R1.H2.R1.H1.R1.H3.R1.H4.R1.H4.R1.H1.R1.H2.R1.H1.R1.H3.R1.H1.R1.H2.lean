import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1245251) (lf 57349) (lf 57349)) (lf 16040452263) (lf 132505178595473) (lf 1958123)) (node (node (lf 95117487743109) (lf 1573032) (lf 95117487743109) (lf 95117487743109)) (lf 139100906021021) (lf 123709622509721) (lf 9445818464107210014928)) (node (node (lf 10404369013426501148690) (lf 123158724870216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125908377247941) (lf 9298167940976408625308) (lf 563017031415988284)) (node (lf 6912532487) (lf 1794255) (lf 15504023779) (lf 3309861))) (node (node (node (lf 2483200005) (lf 12080873500) (lf 2483200005) (lf 2483200005)) (lf 97318390276241) (lf 5839167571) (lf 132507057823917)) (node (node (lf 927837190414786694) (lf 1597620) (lf 927837190414786694) (lf 927837190414786694)) (lf 69823216705567) (lf 14832853203) (lf 2007251)) (node (node (lf 33537319477275) (lf 139652204838996) (lf 33537319477275) (lf 33537319477275)) (lf 98531217821735768159698950) (lf 69825364418591) (lf 69827243663455)) (node (lf 128104984289417) (lf 15906513101) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 11208302727) (lf 12080889886) (lf 11208302727) (lf 11208302727)) (lf 1098981675319574692) (lf 522468140014665748) (lf 69826438291535)) (node (node (lf 1812111379) (lf 14362869846) (lf 1812111379) (lf 1812111379)) (lf 106115624304816) (lf 53332555767885) (lf 958549)) (node (node (lf 855771350710796430) (lf 15301697636) (lf 855771350710796430) (lf 855771350710796430)) (lf 44535120453701) (lf 140202699579599) (lf 9408965512754617893054)) (node (lf 1417261) (lf 7449862223) (lf 9076870068535266164902) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 1474595) (lf 110511187370119) (lf 110511187370119)) (lf 12685107355) (lf 119311441748167) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 46734412161093) (lf 121510733455517) (lf 8389615707)) (node (node (lf 1315075282931302404) (lf 138554572243056) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 119310502109321) (lf 53332622835744) (lf 3162371)) (node (lf 15906349229) (lf 62127843434569) (lf 132506789404873) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362542166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 774704907479523460) (lf 14228455508) (lf 774704907479523460) (lf 774704907479523460)) (lf 106115557073053) (lf 119311307448473) (lf 9445818464106941382832)) (node (node (lf 102814874558611) (lf 15772221512) (lf 102814874558611) (lf 102814874558611)) (lf 8412634141899923931268) (lf 53332690034719) (lf 141304224653533)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 59930162274341) (lf 3244331))) (node (node (node (lf 11074084997) (lf 109961632350236) (lf 11074084997) (lf 11074084997)) (lf 106114751733905) (lf 5839151123) (lf 139104127590573)) (node (node (lf 114908697059469) (lf 15033860192) (lf 114908697059469) (lf 114908697059469)) (lf 140200686117051) (lf 16846151899) (lf 2023635)) (node (node (lf 3394471143134332092428) (lf 15772336214) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 127008023060679) (lf 123710025195735) (lf 69827176415294)) (node (lf 1044928033423917192) (lf 13758931085) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (lf 134153036538020) (lf 1098999269854716114) (lf 110621361578709332567638062)) (node (node (lf 14161207443) (lf 1572971) (lf 14161207443) (lf 14161207443)) (lf 140750441922736) (lf 53332555702301) (lf 16980549861)) (node (node (lf 999903581552427150) (lf 139653278580836) (lf 999903581552427150) (lf 999903581552427150)) (lf 468418346611163144) (lf 9371954918371161194702) (lf 141304358904033)) (node (lf 4094009381) (lf 14966989007) (lf 7047274597) (lf 3342703))) (node (node (node (lf 110510650499205) (lf 13422362659) (lf 110510650499205) (lf 110510650499205)) (lf 12550824091) (lf 119311441649815) (lf 62129856946225)) (node (node (lf 118208171532435) (lf 15436636262) (lf 118208171532435) (lf 118208171532435)) (lf 55530236715013) (lf 123709890928797) (lf 17114833147)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 123709890961617) (lf 3252619)) (node (lf 3288719399) (lf 44535388905489) (lf 132506789388457) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 1245291) (lf 1597575) (lf 1597575)) (lf 1369121227842879504) (lf 132506252353681) (lf 68727060930605)) (node (node (lf 87420906365063) (lf 15436415078) (lf 87420906365063) (lf 87420906365063)) (lf 139100905971885) (lf 977398781112287384) (lf 1007715)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 47834058006599) (lf 69825498701903) (lf 139104127525053)) (node (lf 92919941079177) (lf 7315529805) (lf 4280131071041755185188) (lf 3211569))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 14698602707) (lf 9298240007368015970476)) (node (node (lf 114910844559497) (lf 1925300) (lf 114910844559497) (lf 114910844559497)) (lf 140200551866527) (lf 9224371956933029675162) (lf 2056371)) (node (node (lf 120956816408716) (lf 125359358771296) (lf 120956816408716) (lf 120956816408716)) (lf 118211393151111) (lf 140202833862871) (lf 141304358953199)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 495453140528185382) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 125354929586206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228177943) (lf 1761367) (lf 132507192058031)) (node (node (lf 46731190509573) (lf 17047224446) (lf 46731190509573) (lf 46731190509573)) (lf 581699) (lf 68725718556701) (lf 16443547829)) (node (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 119311039013063) (lf 1843297) (lf 141304224686273)) (node (lf 11879686309) (lf 16040714439) (lf 7047274569) (lf 10201726992))) (node (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 68723570860061) (lf 9076798002144061571222) (lf 508966138500743216)) (node (node (lf 119307280507017) (lf 16107044931) (lf 119307280507017) (lf 119307280507017)) (lf 97926681079912863791333380) (lf 121510330736797) (lf 17114816699)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 1013431976714764496) (lf 3211529)) (node (lf 7449468967) (lf 53331750363153) (lf 1080992019110461608) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 17046896766) (lf 1409359877) (lf 1409359877)) (lf 106114751783057) (lf 8855446076609906966672) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 16912810108) (lf 113810124972175) (lf 113810124972175)) (lf 9298023808194401632412) (lf 6376104027) (lf 549502932790951986)) (node (node (lf 981886983818403986) (lf 14227955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 56630687948871) (lf 52232909938719) (lf 9445872513899808129212)) (node (lf 128104447402121) (lf 7315496973) (lf 9003074085041039229124) (lf 3227973))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 936845489248256136) (lf 1572931) (lf 936845489248256136) (lf 936845489248256136)) (lf 106115691421873) (lf 53332555816989) (lf 9224480056518695862450)) (node (node (lf 34636831121435) (lf 131956428636256) (lf 34636831121435) (lf 34636831121435)) (lf 7896134315035445444742) (lf 140202833862815) (lf 9445881521099734106302)) (node (lf 1532079) (lf 7449747535) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 131951999451166) (lf 84122371432583) (lf 84122371432583)) (lf 8254890043) (lf 51682885648406) (lf 140203773452495)) (node (node (lf 2080563207) (lf 14228676692) (lf 2080563207) (lf 2080563207)) (lf 1630403) (lf 123709890978005) (lf 16577781975)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 128106595147913) (lf 53332555735073) (lf 1157564759124345024)) (node (lf 12684992677) (lf 16040714383) (lf 7584161865) (lf 11275468816))) (node (node (node (lf 7379454313395251101828) (lf 16107044899) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106115557187741) (lf 123709622509781) (lf 132507191877809)) (node (node (lf 118757524684936) (lf 17046683715) (lf 118757524684936) (lf 118757524684936)) (lf 112713432342661) (lf 8265136760400524181660) (lf 68727732019261)) (node (lf 1026915284316102788) (lf 1679555) (lf 1153045214430691536) (lf 3326235)) (node (lf 11879702671) (lf 132505178595529) (lf 909419) (lf 1245219))))) (node (node (node (node (node (lf 155653) (lf 1597592) (lf 155653) (lf 155653)) (lf 12819226767) (lf 123709085556937) (lf 1925347)) (node (node (lf 95118293082253) (lf 1376323) (lf 95118293082253) (lf 95118293082253)) (lf 106115557138605) (lf 119311441666201) (lf 9445818464107210014896)) (node (node (lf 87421711769747) (lf 125357748158536) (lf 87421711769747) (lf 87421711769747)) (lf 117111747289221) (lf 1826911) (lf 563017030879117372)) (node (lf 96218610196615) (lf 1925327) (lf 1053968771944571074) (lf 3326245))) (node (node (node (lf 4630683653) (lf 12886179868) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 6107603027) (lf 139104396091597)) (node (node (lf 927837191354310790) (lf 13423247432) (lf 927837191354310790) (lf 927837191354310790)) (lf 8523341871) (lf 16846135515) (lf 2007219)) (node (node (lf 33537319477269) (lf 123159664394326) (lf 33537319477269) (lf 33537319477269)) (lf 118211393167559) (lf 69825364353055) (lf 69826438225983)) (node (lf 792726454291169416) (lf 14027432077) (lf 9003074085041038983332) (lf 3162443))) (node (node (node (lf 13355786375) (lf 12886196254) (lf 13355786375) (lf 13355786375)) (lf 134153036538034) (lf 121510599237829) (lf 69826438291503)) (node (node (lf 3422724115) (lf 15033958496) (lf 3422724115) (lf 3422724115)) (lf 1153027620231151792) (lf 68725987057749) (lf 8389566565)) (node (node (lf 999886538786652302) (lf 15772450916) (lf 999886538786652302) (lf 999886538786652302)) (lf 468418346611163204) (lf 122609976598687) (lf 141304359002353)) (node (lf 3288703013) (lf 7449731087) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 1572899) (lf 110512261111943) (lf 110512261111943)) (lf 16845873339) (lf 122610110881991) (lf 9372026984762365821102)) (node (node (lf 87421443301511) (lf 15301640259) (lf 87421443301511) (lf 87421443301511)) (lf 55530505183301) (lf 139103053766813) (lf 8389615675)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 128107668971721) (lf 53332488618016) (lf 3187075)) (node (lf 15906218125) (lf 62128917192783) (lf 132506789404841) (lf 109960827043856)))) (node (node (node (node (lf 1106053) (lf 15033630816) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 123709085556881) (lf 62129722662989)) (node (node (lf 918828891648401540) (lf 14362673238) (lf 918828891648401540) (lf 918828891648401540)) (lf 139101174472877) (lf 123709622395033) (lf 9445818463007429755056)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 8412670170696942895236) (lf 53332690001999) (lf 141304224653501)) (node (lf 95668787273862) (lf 1679437) (lf 4280131071041755430980) (lf 3309867))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 132504104607913) (lf 14430150867) (lf 139104127393965)) (node (node (lf 97316511015049) (lf 15302295652) (lf 97316511015049) (lf 97316511015049)) (lf 106115691307167) (lf 14967070875) (lf 2023603)) (node (node (lf 121506572230797) (lf 131955757547606) (lf 121506572230797) (lf 121506572230797)) (lf 118210990497927) (lf 140202833862875) (lf 69826371108926)) (node (lf 1044931881915957384) (lf 15906611405) (lf 495453140528414790) (lf 3293515))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (lf 417815) (lf 1098997070630109380) (lf 110621361574202983892762670)) (node (node (lf 14161240211) (lf 1925312) (lf 14161240211) (lf 14161240211)) (lf 140750441906352) (lf 68725987057693) (lf 16980549845)) (node (node (lf 8191210140077751713934) (lf 15435915366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 468418346611146760) (lf 8265145767599913156766) (lf 141304358904001)) (node (lf 7315234853) (lf 16040730831) (lf 57731273498697) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 14227767331) (lf 92919001325701) (lf 92919001325701)) (lf 16845856923) (lf 122609976533143) (lf 508967238281003088)) (node (node (lf 118208171532423) (lf 1925187) (lf 118208171532423) (lf 118208171532423)) (lf 55531042086981) (lf 139103322218701) (lf 16980599003)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 141302345474265) (lf 3293443)) (node (lf 4228259887) (lf 62128917192781) (lf 128108474212521) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 1925272) (lf 1597587) (lf 1597587)) (lf 106114751783081) (lf 8855446076609906966728) (lf 68726792429645)) (node (node (lf 96216999387271) (lf 1376363) (lf 96216999387271) (lf 96216999387271)) (lf 139100905971869) (lf 1008925627905540248) (lf 1007699)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 56630151028807) (lf 53332689936415) (lf 9445872513900345131228)) (node (lf 128104447402149) (lf 6241755205) (lf 125909316706469) (lf 3178813))) (node (node (node (lf 882795696314450053) (lf 126454307012636) (lf 882795696314450053) (lf 882795696314450053)) (lf 483379) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 16107602032) (lf 792713258540826760) (lf 792713258540826760)) (lf 140200551768223) (lf 1810525) (lf 1859795)) (node (node (lf 120958896808090) (lf 126458870415456) (lf 120958896808090) (lf 120958896808090)) (lf 127007486173319) (lf 123710025162911) (lf 141304358887615)) (node (lf 1433773) (lf 1695823) (lf 131407277777123) (lf 3211615))) (node (node (node (lf 1122313) (lf 126454441230366) (lf 1122313) (lf 1122313)) (lf 34088216215574) (lf 52232641470535) (lf 140203907735759)) (node (node (lf 1243008891726479364) (lf 13422362691) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 680003) (lf 68725718491165) (lf 16443416757)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 128107132035271) (lf 53332690051153) (lf 141304224555201)) (node (lf 12685025453) (lf 13893165199) (lf 7584161893) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 15435874339) (lf 110511187435657) (lf 110511187435657)) (lf 68723570745373) (lf 9076770979996205891734) (lf 132507192107217)) (node (node (lf 10268885128) (lf 16107724912) (lf 10268885128) (lf 10268885128)) (lf 97926681115943859833552900) (lf 139103053717661) (lf 16846119099)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 1153045214564942040) (lf 3326221)) (node (lf 7449600047) (lf 62127843385361) (lf 1080992019110232232) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 86871887822876) (lf 2483101701) (lf 2483101701)) (lf 132504104607919) (lf 8855446076609906933904) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 17047027838) (lf 113811198713999) (lf 113811198713999)) (lf 9298010295745849426076) (lf 8255168603) (lf 2023669)) (node (node (lf 981886983952621714) (lf 15772319828) (lf 981886983952621714) (lf 981886983952621714)) (lf 56630687883271) (lf 69825364451359) (lf 9335178535360133824700)) (node (lf 97318121808009) (lf 3984911095072614285324) (lf 9003074085041039229092) (lf 3211591))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 12550824083) (lf 522468140014780484) (lf 62129856897071)) (node (node (lf 936845489248239752) (lf 1597632) (lf 936845489248239752) (lf 936845489248239752)) (lf 141300197744829) (lf 68725718605909) (lf 2007157)) (node (node (lf 122606218076303) (lf 138553498501216) (lf 122606218076303) (lf 122606218076303)) (lf 8486430125394151096454) (lf 140202699612375) (lf 9445881521099733975230)) (node (lf 1925295) (lf 6375989319) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 138549069316126) (lf 92918464454791) (lf 92918464454791)) (lf 8254906427) (lf 47834259308566) (lf 140203773452463)) (node (node (lf 5838725143) (lf 14362001475) (lf 5838725143) (lf 5838725143)) (lf 1728707) (lf 139103322218715) (lf 139654554501334)) (node (node (lf 417827) (lf 16913358972) (lf 417827) (lf 417827)) (lf 119311039013061) (lf 53332622934096) (lf 1157564759124213952)) (node (lf 11611185293) (lf 8781650092566125265038) (lf 132506789404901) (lf 12080775184))) (node (node (node (lf 42333143965709) (lf 16912449571) (lf 42333143965709) (lf 42333143965709)) (lf 139101174472891) (lf 119311441764553) (lf 141303419347153)) (node (node (lf 118757524684936) (lf 17047249022) (lf 118757524684936) (lf 118757524684936)) (lf 125908377215173) (lf 9298167940976811344028) (lf 68726792364093)) (node (lf 1026919682631049348) (lf 1794253) (lf 1859683) (lf 3326241)) (node (lf 16040468655) (lf 114912858284177) (lf 876643) (lf 1376408))))) (node (node (node (node (node (lf 155655) (lf 13423018056) (lf 155655) (lf 155655)) (lf 16040583343) (lf 132505178579145) (lf 2056427)) (node (node (lf 112710479126669) (lf 1597608) (lf 112710479126669) (lf 112710479126669)) (lf 106115557138589) (lf 123709622493385) (lf 8892402629997261095088)) (node (node (lf 102815008792731) (lf 126457259802696) (lf 102815008792731) (lf 102815008792731)) (lf 125908377182341) (lf 53332690034775) (lf 563013732344234044)) (node (lf 127005338443943) (lf 1794243) (lf 1876069) (lf 3162411))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 5704933395) (lf 139104396091565)) (node (node (lf 1187857) (lf 14228553812) (lf 1187857) (lf 1187857)) (lf 8523341855) (lf 14832853147) (lf 2056439)) (node (node (lf 3394471143134332141580) (lf 125358687682646) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 127007486189767) (lf 105785658228184424664121374) (lf 69827176546398)) (node (lf 1044931881915957412) (lf 14832738501) (lf 1892455) (lf 3195211))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (lf 134152566751396) (lf 9003002018649834406084) (lf 69826438094895)) (node (node (lf 10403111059) (lf 15302393956) (lf 10403111059) (lf 10403111059)) (lf 140750441922748) (lf 53332555767837) (lf 8389566549)) (node (node (lf 999903581552459926) (lf 131956697071716) (lf 999903581552459926) (lf 999903581552459926)) (lf 360328107062231048) (lf 140202699579551) (lf 141304359002337)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 1908841) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 548899) (lf 84122371432581) (lf 84122371432581)) (lf 12819325083) (lf 135804653084887) (lf 1974385)) (node (node (lf 118208171548823) (lf 15302418532) (lf 118208171548823) (lf 118208171548823)) (lf 55531042054213) (lf 123709890928845) (lf 8523833435)) (node (node (lf 95119098552453) (lf 139654889193596) (lf 95119098552453) (lf 95119098552453)) (lf 119311039013001) (lf 123710025212113) (lf 3195139)) (node (lf 8707709976289488437388) (lf 53331750412305) (lf 128108608430249) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 15302066276) (lf 1204357) (lf 1204357)) (lf 62125695688721) (lf 132506252353737) (lf 62129722662957)) (node (node (lf 918828892453732493) (lf 15033761888) (lf 918828892453732493) (lf 918828892453732493)) (lf 139101174472861) (lf 1008925627905638600) (lf 1007733)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 8412670172895966150788) (lf 69825498701911) (lf 141304224522429)) (node (lf 126455515504774) (lf 5436448837) (lf 4280131071041755430948) (lf 3326251))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 14698586323) (lf 9298240007368016167084)) (node (node (lf 114908697059465) (lf 15436513382) (lf 114908697059465) (lf 114908697059465)) (lf 140200686117039) (lf 14698569883) (lf 2056419)) (node (node (lf 121508719730843) (lf 138552827412566) (lf 121508719730843) (lf 121508719730843)) (lf 127007083520135) (lf 123710025195679) (lf 141304358985967)) (node (lf 1044931881915941000) (lf 14832738445) (lf 495453140528414758) (lf 3342667))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 516135) (lf 1098999269653364932) (lf 140203907735783)) (node (node (lf 945853788618670227) (lf 16107700336) (lf 945853788618670227) (lf 945853788618670227)) (lf 1597507) (lf 68725718556749) (lf 16980549813)) (node (node (lf 18144022470673) (lf 15772467302) (lf 18144022470673) (lf 18144022470673)) (lf 114912455614661) (lf 9371954918371161129118) (lf 141304358772929)) (node (lf 7315365933) (lf 14027448463) (lf 7584161895) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 14362001443) (lf 110511187370117) (lf 110511187370117)) (lf 9224227824150620029082) (lf 9076798002144061571270) (lf 508967238281003056)) (node (node (lf 711652314142883974) (lf 1597547) (lf 711652314142883974) (lf 711652314142883974)) (lf 55531042021381) (lf 123709890863261) (lf 16980598971)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 141302345474257) (lf 3326211)) (node (lf 7449485359) (lf 53331750395921) (lf 132506789159081) (lf 15771762704)))) (node (node (node (node (lf 106662426886276) (lf 16107372656) (lf 106662426886276) (lf 106662426886276)) (lf 97318524493969) (lf 8265082710607389065360) (lf 68726792429613)) (node (node (lf 113809185431687) (lf 1925288) (lf 113809185431687) (lf 113809185431687)) (lf 139100905906333) (lf 1008925627771322520) (lf 1007667)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630687899719) (lf 69825498701855) (lf 9445872513900345131196)) (node (lf 97318121824393) (lf 7315497029) (lf 128108474179749) (lf 3350935))) (node (node (node (lf 1105927) (lf 15771861020) (lf 1105927) (lf 1105927)) (lf 417811) (lf 14698569875) (lf 1957999)) (node (node (lf 936828446616682632) (lf 16912908412) (lf 936828446616682632) (lf 936828446616682632)) (lf 864796144299262110) (lf 53332555817045) (lf 1859763)) (node (node (lf 120958896808076) (lf 15033262176) (lf 120958896808076) (lf 120958896808076)) (lf 127008023044231) (lf 140202833862863) (lf 141304358756543)) (node (lf 1532077) (lf 5436465223) (lf 131407277777063) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 10604077086) (lf 40133315338245) (lf 40133315338245)) (lf 4228358203) (lf 52232641372183) (lf 140203907735727)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 811075) (lf 105180088500219139439820828) (lf 17114783975)) (node (node (lf 1297054836638056464) (lf 16107044971) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 128107668906183) (lf 53332690051105) (lf 141303419248833)) (node (lf 11879686285) (lf 16040845519) (lf 62129454227529) (lf 86871082516496))) (node (node (node (lf 110512261177481) (lf 876579) (lf 110512261177481) (lf 110512261177481)) (lf 1423171021246398492) (lf 9076798002144061472918) (lf 132507192107185)) (node (node (lf 118757524684936) (lf 16912449603) (lf 118757524684936) (lf 118757524684936)) (lf 117111747322053) (lf 139103053652125) (lf 9372081034554964132026)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1153045214564942032) (lf 3178773)) (node (lf 11879702695) (lf 62128917192721) (lf 1925227) (lf 10470227996)))) (node (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (lf 132503030849681) (lf 8855446076609772716176) (lf 139104396091621)) (node (node (lf 96217938911367) (lf 1573044) (lf 96217938911367) (lf 96217938911367)) (lf 1564735) (lf 4501428942933745877018) (lf 2056437)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 98530627489893313900199942) (lf 69825364418639) (lf 9445872510601273245884)) (node (lf 128104984289445) (lf 14027432133) (lf 8707908163813707907236) (lf 3227975))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 103915996995749) (lf 522468140014780436) (lf 69826572574799)) (node (node (lf 1204243) (lf 13423345736) (lf 1204243) (lf 1204243)) (lf 141300197744817) (lf 51133398294557) (lf 1024117)) (node (node (lf 105014031999119) (lf 139653010145376) (lf 105014031999119) (lf 105014031999119)) (lf 8486466157489704943750) (lf 122610245099679) (lf 9445881521099197104318)) (node (lf 1925307) (lf 7449731143) (lf 8781695141208057757862) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 139648580960286) (lf 110510650499207) (lf 110510650499207)) (lf 4501284810151336230938) (lf 51682885550102) (lf 131407143362735)) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (lf 1859779) (lf 123709890977949) (lf 2056315)) (node (node (lf 811043) (lf 17046683755) (lf 811043) (lf 811043)) (lf 114912455598217) (lf 53332622934048) (lf 1157564758318907584)) (node (lf 15906218149) (lf 1712209) (lf 128108608659657) (lf 12886081552))) (node (node (node (lf 9887797121270329483268) (lf 17046683683) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103916399665309) (lf 119311441764505) (lf 132507057660081)) (node (node (lf 14496768136) (lf 116561655005256) (lf 14496768136) (lf 14496768136)) (lf 117111478853765) (lf 9298167940976811278492) (lf 563017031416119388)) (node (lf 1368103) (lf 1925325) (lf 6913040483) (lf 3178789)) (node (lf 12819226791) (lf 132506252353743) (lf 1007723) (lf 1474712))))) (node (node (node (node (node (lf 286727) (lf 14228324436) (lf 286727) (lf 286727)) (lf 16040452239) (lf 114912724066449) (lf 1941613)) (node (node (lf 95118293049477) (lf 13423149128) (lf 95118293049477) (lf 95118293049477)) (lf 139101174472885) (lf 123709622493337) (lf 9445818464107209818288)) (node (node (lf 120407194837147) (lf 13422649416) (lf 120407194837147) (lf 120407194837147)) (lf 7822338331541218279556) (lf 69825498701915) (lf 141304224719069)) (node (lf 127004935774343) (lf 1925339) (lf 59930430971973) (lf 3195179))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 6107619411) (lf 139104127590605)) (node (node (lf 26940249612297) (lf 14362771542) (lf 26940249612297) (lf 26940249612297)) (lf 106115691405471) (lf 14967070931) (lf 2023651)) (node (node (lf 3394471141484863324172) (lf 14362173526) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 113812943986823) (lf 105785658223678075989245982) (lf 69827176546366)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 61029942616135) (lf 3244363))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (lf 1098981675319574692) (lf 990910679573217476) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 15436611686) (lf 12013723795) (lf 12013723795)) (lf 1153027620231151792) (lf 68725987057741) (lf 7852564565)) (node (node (lf 999903581552459918) (lf 138553766936676) (lf 999903581552459918) (lf 999903581552459918)) (lf 468414498119122952) (lf 140202699514015) (lf 141304359002305)) (node (lf 7315267629) (lf 14027448519) (lf 62129454243941) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 1597475) (lf 92918464454789) (lf 92918464454789)) (lf 16845889723) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 118207768879239) (lf 15435874371) (lf 118207768879239) (lf 118207768879239)) (lf 46734143692805) (lf 139103322218709) (lf 8523833403)) (node (lf 125905692598437) (lf 128107668906121) (lf 141302345490649) (lf 3227907)) (node (lf 1433647) (lf 53331750395977) (lf 132506789388489) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 15436284006) (lf 1597573) (lf 1597573)) (lf 62125695672337) (lf 132505178546321) (lf 68727060930637)) (node (node (lf 918828892453707908) (lf 15302197348) (lf 918828892453707908) (lf 918828892453707908)) (lf 103915996946589) (lf 1008925627905638552) (lf 958547)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 1630279) (lf 53332690001951) (lf 139104664395965)) (node (lf 97318121824421) (lf 6241787981) (lf 4280113054993776934948) (lf 3178801))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 132504104607889) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 114910844559503) (lf 1474667) (lf 114910844559503) (lf 114910844559503)) (lf 140200686117023) (lf 16846119067) (lf 2056403)) (node (node (lf 103364630364300) (lf 139652339056726) (lf 103364630364300) (lf 103364630364300)) (lf 127008023109831) (lf 123710025162959) (lf 141304358985951)) (node (lf 385059) (lf 15906480269) (lf 468430992672604198) (lf 3178845))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 4228276247) (lf 1098999269854716100) (lf 132507192058063)) (node (node (lf 46731190509587) (lf 16913006716) (lf 46731190509587) (lf 46731190509587)) (lf 565315) (lf 51132995575837) (lf 16443547861)) (node (node (lf 53328528793629) (lf 131956831289446) (lf 53328528793629) (lf 53328528793629)) (lf 119310502125765) (lf 9371950412022486253726) (lf 141304224686305)) (node (lf 7315234829) (lf 14966972615) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 15033172003) (lf 110512261111941) (lf 110512261111941)) (lf 1548349) (lf 8191327264458147414166) (lf 508967238012370992)) (node (node (lf 963857191810515078) (lf 1925315) (lf 963857191810515078) (lf 963857191810515078)) (lf 97926090784102505085681668) (lf 139103053717709) (lf 17114816731)) (node (lf 99517413499013) (lf 8560262138234951729288) (lf 9445746397716005191888) (lf 3350935)) (node (lf 4228243495) (lf 62128917192777) (lf 1080992019110461640) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 16912679036) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 8855378520966094717072) (lf 110016382146554406048989228)) (node (node (lf 96217938927759) (lf 16107503728) (lf 96217938927759) (lf 96217938927759)) (lf 7084401006900703232156) (lf 1794139) (lf 811091)) (node (node (lf 981886983952629915) (lf 126458065109076) (lf 981886983952629915) (lf 981886983952629915)) (lf 47833655336967) (lf 69825364451415) (lf 9445872513900345000124)) (node (lf 128104984289447) (lf 7315628109) (lf 130307497435301) (lf 3178821))) (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (lf 12550840499) (lf 1744981) (lf 69826572574823)) (node (node (lf 936845489248256140) (lf 17047126142) (lf 936845489248256140) (lf 936845489248256140)) (lf 1144019321196232862) (lf 68725987057755) (lf 1728691)) (node (node (lf 1302559) (lf 15772418144) (lf 1302559) (lf 1302559)) (lf 8486466157489772093634) (lf 123710025097375) (lf 9445881521099734106334)) (node (lf 1925293) (lf 6376005711) (lf 135805189808295) (lf 3228003))) (node (node (node (lf 1188959098322862084) (lf 15771877406) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4094124083) (lf 51682885648454) (lf 132507191861423)) (node (node (lf 5838659603) (lf 14227767363) (lf 5838659603) (lf 5838659603)) (lf 1614019) (lf 105181121517887267174711324) (lf 17114783959)) (node (node (lf 303139) (lf 16108052592) (lf 303139) (lf 303139)) (lf 119310502125705) (lf 53332689952801) (lf 1157564759124345056)) (node (lf 15906250925) (lf 14966972559) (lf 7047258185) (lf 9663963152))) (node (node (node (lf 110512261243017) (lf 1925155) (lf 110512261243017) (lf 110512261243017)) (lf 106115557187765) (lf 9076798001593970114710) (lf 141303419363505)) (node (node (lf 14496768150) (lf 16913031292) (lf 14496768150) (lf 14496768150)) (lf 125907840344261) (lf 9298167940976811344076) (lf 2072701)) (node (lf 810742502202318980) (lf 1695949) (lf 1153045214564909264) (lf 3227925)) (node (lf 12819243183) (lf 123709085573321) (lf 893035) (lf 10604445726)))) (node (node (node (node (lf 2483134469) (lf 11275567132) (lf 2483134469) (lf 2483134469)) (lf 106114751766697) (lf 1728595) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 1474627) (lf 113811198828687) (lf 113811198828687)) (lf 8523341883) (lf 14967087323) (lf 2007267)) (node (node (lf 18143888236565) (lf 138552693194836) (lf 18143888236565) (lf 18143888236565)) (lf 98531217785703672605851654) (lf 52232641437727) (lf 2089087)) (node (lf 128104447385737) (lf 14832771277) (lf 9003056068993060733092) (lf 3293511))) (node (node (node (lf 10134560903) (lf 11275583518) (lf 10134560903) (lf 10134560903)) (lf 103366241173668) (lf 522464291522641940) (lf 69826572574767)) (node (node (lf 1543675923) (lf 14228652116) (lf 1543675923) (lf 1543675923)) (lf 141300197728433) (lf 68725718605853) (lf 958565)) (node (node (lf 122606218043535) (lf 126459138850916) (lf 122606218043535) (lf 122606218043535)) (lf 1646665) (lf 140202699612319) (lf 9445881518900173848766)) (node (lf 128655344124076) (lf 5302181903) (lf 9076843046387410583718) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 1376291) (lf 92919001325703) (lf 92919001325703)) (lf 12819341499) (lf 423386199232135190) (lf 140203773255855)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 1613893) (lf 139103053766869) (lf 8523849851)) (node (node (lf 1351717) (lf 17047576702) (lf 1351717) (lf 1351717)) (lf 128107668906181) (lf 436900847076114464) (lf 1157563658807279808)) (node (lf 12684992653) (lf 53331750412361) (lf 128108608659625) (lf 9664225296))) (node (node (node (lf 86321394720901) (lf 1474728) (lf 86321394720901) (lf 86321394720901)) (lf 139100906021045) (lf 123709622509769) (lf 141303419314385)) (node (node (lf 50029859676187) (lf 117661166649416) (lf 50029859676187) (lf 50029859676187)) (lf 125907571875973) (lf 9298154428528259072156) (lf 563017031416119356)) (node (lf 6912598055) (lf 1695939) (lf 106993846205060452603936802) (lf 3227941)) (node (lf 11745419407) (lf 123709085573265) (lf 1941739) (lf 1573016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a4b3c3630825 0x142c22b4969862a 0x1a8c124496b8632 0x5bc147823f847e) (w 0x25be0b4823e92db 0xa944b8c6df0e51 0x25d6210845892e7 0x25de0ec81db025d)) (q (w 0x25e637e86930875 0x25ee15482ad037d 0x15e24bec6930e51 0xea4045497f8e9a) (w 0x1c7434e87189303 0x1c7614282428e33 0x260e36b854108d9 0x25ca4c2c31508b9))) (q (q (w 0x1a7c2d149878a2a 0x654160459d8b3a 0x262610380a08b47 0x262e35586b50b75) (w 0x1cda4c6c6370e4d 0x11224c7c6a90d5e 0x264e21689918d96 0x111e22786a1088d)) (q (w 0x1c4c227c6af0891 0x1ba438949958d96 0x108421e49978d96 0x266e36b84709333) (w 0x1b7c380499d81ca 0x37c0718014933f 0x268e06d845a9343 0x1aa423a49a58842)))) (q (q (q (w 0x14bc191846f88de 0x269e34d824288eb 0x22aa4d4c2fd0895 0x26ae45988b50c3a) (w 0x6fa4d6c6a50e25 0x16aa4d7c2a70556 0x122445249b18afa 0x1d1c38b49b39146)) (q (w 0x1f3c3d249b58dd2 0x26e61578140936f 0x26ee44484871119 0x26d24dec6e90e2d) (w 0x205c40c86d3050e 0x26d24dfc8070ffe 0x15ca4e0c2870d9a 0xa4438b49c38e9a))) (q (q (w 0x6fa4e2c7450dd2 0x122448949c78566 0x121c47e49c99202 0x266a4e4c9c90916) (w 0x229445b842b0a8a 0x19ba4e5c8a71082 0x120c49149cd8b9a 0x122c47f49cf9202)) (q (w 0x163a4e7c9cf0902 0x17ac46249d18d2e 0x22fa4e9c881117a 0x16624eac8bd0912) (w 0xca42df49d78bd6 0x276e194847293b3 0x11c24eec6df0e49 0x1a4c39249df8a66))))) (q (q (q (q (w 0x1b0422049e188ae 0x278e17a84448883 0x279645e848b1185 0x279e487848b1279) (w 0x1c524f4c6df0e4d 0x1b4c22449eb8dd2 0x5ac4a181be93db 0xcac23749ef82c6)) (q (w 0x27ce0c181be93e3 0x6fa4fac7451379 0x87c0df49f782c6 0x27ee17a844693f3) (w 0x1c6a4fec22b0595 0x122c41749ff875e 0x181c38d4a019052 0x281614387189407))) (q (q (w 0x281e36686cb1149 0x1eaa504c6dd0e51 0x6c41ba878b0f6a 0x180432a81be9417) (w 0x283e13d828b141b 0x2782508c2390485 0xb0a1dfc3bf0786 0xcac00a43c38456)) (q (w 0x284e0b1823e93c3 0x285636682870e2d 0x1e3250bc2af0591 0x11ca3c6c1b10ede) (w 0x10ac2244a198d42 0x287602781a89437 0xb0a50fc2af0291 0xa1c0b18a2192f6)))) (q (q (q (w 0xa4c36687169447 0x289e37681be944b 0xdc24cec5451339 0x6fa514c36f073a) (w 0x188c38c4a2b83a2 0x111a517c4f5145b 0x2032518c2f509e2 0x205a519c8150ba6)) (q (w 0xb644f04a358986 0x28de11581ac93c3 0x15f42c74a3982d6 0x28f629489f09477) (w 0x1ca251fc53308dd 0x1bac2584a418dca 0x2916275856e9487 0x1caa3c5c78b0361))) (q (q (w 0x61c0d54a478c6e 0x1d543444a498bca 0x10d408584b09497 0x15f431b85aa8217) (w 0x87c0b181ac949b 0x294611582c8949f 0x116250fc539143d 0x211c00a4a5392fa)) (q (w 0x39407380e1108f 0x23744d0884c94ab 0x77434149a194aa 0x6aa52ac5ed035a) (w 0xb2a52bc5ed0456 0xc9447f4a59851a 0x18243824a5b865e 0x297e25186b894bb)))))) (q (q (q (q (q (w 0x1bd2530c0e50291 0x6ec0dc84a90e5e 0x7f40fa82c08953 0x298e17d859e8e5f) (w 0x1f0a379c6f30d71 0x191c532c375136e 0x29a6374873694cf 0x1e24535c7cb0ecd)) (q (w 0x7743184a6d8012 0x6b2537c5990b3e 0x29c631881d703ba 0x1132539c291037d) (w 0x91411f86b70e1a 0x29ce13f8a7294eb 0xdd40048a6b0f4d 0x27de4fb824494d7))) (q (q (w 0x163253bc7cb0f4d 0x143422b4a798d22 0x41c27184b094f7 0x29fe11b81be94fb) (w 0x166a540c6270b31 0x1bb435c4a838c4e 0xa540df4a858476 0x1dbc3b642818502)) (q (w 0x1db611c80cc852b 0x1dbe21d86970b15 0x115a543c29d1411 0x1b7c37e4a898842) (w 0x231417288bc9517 0x2a3e1f78562951b 0x2a4634481d70d01 0x26ba549c6f1037d)))) (q (q (q (w 0x2a5616582c90512 0x10ea54bc3f50ac1 0x181c37e4a9985ca 0x1da43b380089537) (w 0x7f40fa82c28ecf 0x1a241d086328ed3 0x9bc3804a9d8d06 0x240c304890a953f)) (q (w 0x2a8e21886f29543 0x2a9645182e51155 0xc2a553c3950df9 0x6140df4aa98062) (w 0xb0414e87269557 0xb02334c20b0cd2 0x29b40d84aad8452 0x2abe1f7889694db))) (q (q (w 0xd0a558c3f10ac5 0x1e240d84ab387de 0x2ad6348858a8f13 0x6fa3d3c7a706e9) (w 0x9f40df4ab784ee 0x232c4118ab9851e 0x1ac413189f69577 0x1a4c38042638c0a)) (q (w 0x2a1255ec43b13ef 0x7641214a858866 0xfbc1fa87e2957f 0x2b0e03f81349583) (w 0x1ca2562c6290b35 0x130421d4ac78d2a 0x1d8c3b080089593 0x1d8e08181448ec3))))) (q (q (q (q (w 0xb02565c4c50879 0x13142ae4acd84de 0x2b462868a88959f 0xb02549c6051525) (w 0x1ba439c4ad3831e 0x2b5e182859e95ab 0x1b0c56cc6090df9 0x21e043813495b7)) (q (w 0x2b76445850d1135 0x1d0256fc1030199 0x2142094ae18562 0x2d2571c0b30172) (w 0x3540794ae580ca 0x2ba603880b895cf 0x1572575c4f30891 0x12cc37e4aed829e))) (q (q (w 0x9ac13486b895df 0x9ae02980f284d3 0x149c1ba89b70f65 0x26de03f8ae48a4f) (w 0x282570c6f115c1 0x1dc07e4ae583fe 0x2bce06a845a95e3 0xa6255bc283156d)) (q (w 0x8b45744af583b2 0x2bde0a9855c95d3 0x1a0a57cc42b0895 0x5e257dc6890742) (w 0x11b44534afd83a2 0x2c0634b85aa95ff 0x86455b4b0388b6 0x25ea582c2c9058a)))) (q (q (q (w 0xa1c38a82c50c52 0x8944bd4b078dd2 0x902584c2c50596 0x75c38a86b103a2) (w 0x2c3604b80b89617 0x6fa587c6370e49 0x14bc2364b118cb6 0x10c4294846c9627)) (q (w 0xb2c0e8823e962b 0x1a1c2da868a962f 0xa1c4ad8ab68b6b 0x9e414481be9633) (w 0x2c76363843e9637 0x16b258fc8c5151a 0x13443804b218afa 0x2c963628b238dbe))) (q (q (w 0x198a593c15f047d 0x190c5054b2987a2 0x1a5c2d74b2b8c82 0x2cbe0188178965b) (w 0x3ea598c5810b75 0x18dc2d64b338082 0x3f40148244966b 0x2ce62908972966f)) (q (w 0x15e259dc21b0591 0x89c4d74b3d8806 0x15da59fc2c50596 0x14bc2bb4b4187fa) (w 0x1b407e4b4387fa 0x2d1e30486fe968b 0x25c25a4c3dd0af1 0x18242c84b4b853a))))))) (q (q (q (q (q (q (w 0x216a5a7c2e5169b 0x2d4649689650a42 0x914121825f15e9 0x2d4e02685c295eb) (w 0xb225aac3f30695 0x2adc4d78b5783ea 0x8944d74b598506 0x8225adc2c50596)) (q (w 0x2d644d78219012e 0x2d665ad8283156e 0x25ec55b82250595 0x16ba5aecb05055a) (w 0x2d862be8b5f862a 0x116a5b1c6bd133d 0x12cc5b14b65965a 0x2da6082826c96cf))) (q (q (w 0x115a5b5c029047d 0x10f2596c315165a 0x2db626884210d7a 0x2dbe0fe804b0315) (w 0x245a5b8c61d0e29 0x116a5b9c91d0c6e 0x7dc5154b75862a 0x2dde02185be9457)) (q (w 0x90c12482371455 0x18dc4ee42498596 0x2dee15f8b0c96f3 0x1ce25bec52112e9) (w 0x2dfe36a85c30d5a 0x2e0634f86b50481 0x166a5c1c6d50b7d 0xb7c1a54b859702)))) (q (q (q (w 0x1a7c35a8244970f 0x2e2e3698af89713 0x1a225c6c3a10af1 0x225c7c5e7081a) (w 0x8143434295852a 0x11ba5c8c21b0592 0xfcc3384b938a62 0x2e5e06d8858972b)) (q (w 0x5225ccc3150b61 0xa40bc4b9b812e 0x1b440ba8244973b 0x2e862818974973f) (w 0x9125d1c26f1649 0x14c44cd4abf957e 0x3400580ee974b 0x2ea631b866c974f))) (q (q (w 0x1d02593c26f164d 0xc544634bab8c6a 0x2ebe2be85ae975b 0x2ec630386dd0e35) (w 0x9bc1428b250fe9 0x26604c83da9767 0x5e25daca930e71 0x9142258bb785f6)) (q (w 0x2eee4d782c89773 0x11225dec3f30fa1 0x9ec0df4bbf89ce 0x6e414d4bc18516) (w 0x16042dc4bc38366 0x2f1e015844a978b 0x1aa434d8bc981fa 0x1cec32a8a929797))))) (q (q (q (q (w 0x23a41c44bcd8e7e 0x181435686ef0b86 0x29dc3cc4bcf8e6e 0x183c178c2f106ea) (w 0x36c42d4a778c12 0xa0c11382ca97a3 0x6fc158873a97a7 0x17fc38a4bd59526)) (q (w 0xb1412182490d62 0x1a9439f4249850e 0x289c38b473d8e7a 0xb944a3473f9616) (w 0x8e40774bd7921a 0xb40ed817897b3 0x26261ec898897b7 0x2b924c0c02f1301))) (q (q (w 0x181437a4ae5808e 0xcf616c833c8deb 0xcda330c6010cc1 0xb6419d433785b2) (w 0x160e16e85828677 0xc3219cc2d90671 0xb5c183430d85ae 0xc2616b8308860f)) (q (w 0x11d2185c2d70615 0x1804331447588fe 0x18be2ff862e8cc7 0x18b2318c5ff0c61) (w 0x17fc319462d8bfe 0x2aa616b8aa88c67 0x2ca25c5c47d1715 0x17dc30d4b298c02)))) (q (q (q (w 0x18662fb86188c37 0x269a30bc5f70c2d 0xb3c1794bdd8d56 0xc76168831c85e7) (w 0xc7a190c2d10641 0x55c0b0431f85a2 0x19262fc864882c3 0x192a177c2cf05dd)) (q (w 0x17e4323464b8bf2 0x15fe2fd857e8c8f 0x29224e2c6cd1389 0x1b245414a4980c6) (w 0x298e3678a629507 0x2b5a562c6c91589 0x1b4c2254ad78d9e 0x2d862e58b6097bf))) (q (q (w 0x2952585c2911615 0x1b3453a4a558446 0x98e34e826294eb 0x2d72538c5ff14e1) (w 0x14741df4b5d8e9a 0x2f862658aec877f 0x2caa53bc5f714ed 0x171c5904b2b8bf2)) (q (w 0x2c1e3648b0697c7 0x223b5c76b0011 0x1e140d840098eca 0x6c63c381b08ecb) (w 0xdd23c2c7a306e9 0x1ea41ba47878f4a 0x1e963d583748f47 0x15fa1bac7ad06e9)))))) (q (q (q (q (q (w 0x1eec2bf47a98f6e 0x15fe3dc857e8f57 0x1e123b2c7cd0ec9 0x1f3c00447858f9a) (w 0x6c63e781b08013 0x1dda3c3c7cf0f0d 0x1f2c3bf47778f96 0x1e663e587988eff)) (q (w 0x1ea23cec7cb0f39 0x1f143d147a98f96 0x1e7e3da879e8f47 0x1e923b5c7b50ed5) (w 0x1e543c147a58f6a 0x1de63ca87788f07 0x1dea3b9c7950ee5 0x23bc00a477b8f2a))) (q (q (w 0xdfe1bf80148f2b 0x5216dc2db0029 0x219c00a42d785ae 0x1ed647680148f5b) (w 0x52166c2cd0029 0xb7400a42d985b2 0xde61bc801485bb 0x521c2c3850029)) (q (w 0x239400a47b7910a 0x1eee46a80148f73 0x523e2c8d90029 0x23dc00a47cb9176) (w 0x1f3e47d80148f9b 0x52433c8f30029 0x23a400a488591ba 0x200e40180149177)))) (q (q (q (w 0x5246ac8e10029 0x1f8400a48a19142 0x5641380148fc3 0xe22009c0130711) (w 0x441c4400f801e 0xe260ae87aa8023 0x1ea22bfc15d0afd 0x1b3458547a982ba)) (q (w 0x209e1678a768f57 0x168246cc747160d 0xb6a46ec7050c0e 0x1124223842f05fa) (w 0x2e72470c6cb09ce 0x2d1a472c245157e 0x188414c48e98d86 0x8fc122859b046e))) (q (q (w 0x17a40b586d11712 0x14ac29a801091db 0x23ce0f0871691df 0xe9c35788f78c5e) (w 0x26543658449088e 0x7440bd48fb89ce 0x61c2f28a490352 0x2afc14c8242932b)) (q (w 0x91253bc6b10de2 0xdc2583c16b0472 0x22b2585c40d0bda 0x1a0a5a3c8a3062a) (w 0xad25cec5e30c9a 0x1ba4534873b040a 0x10a418b876697cb 0xe6a5f3c45908ba))))) (q (q (q (q (w 0x134c171807b07d2 0x18dc456407b8c26 0xb94487439b9166 0x5a412243e99292) (w 0x22cc2e988aa97d3 0x25242e9896297d7 0x243c2eb894897db 0x21442eb884897df)) (q (w 0x174c2ec890297e3 0x251c2e9896097e7 0x29de34e8a7697eb 0x2fde48a85d31239) (w 0x2fe62e485d3129d 0x251a47bc8f70e25 0x15ba5fdc6bd0d7e 0x10bc16b4bfd87fa))) (q (q (w 0x300622389ed17ff 0x22aa601c6bf1155 0x2432602c8a30bae 0x25d2603c9470bae) (w 0x302e2908c0981b6 0x2a4a5cac5d91729 0x1ce42dd8621030a 0x160436a864d173a)) (q (w 0xb7c2264c0d8bd2 0x304631a8726981f 0x304e11f8bdb0269 0x1b0c2c686910df9) (w 0x305e1f7834a982b 0x163a60cc3eb0ac5 0x1a5c11f8c1b82be 0x18ba60ec6c70876)))) (q (q (q (w 0x30861d58c1f83ba 0x1aac38a87170482 0x75c5134c238d4a 0x1cea513c7190e2e) (w 0x1b341244c258dd2 0x309e11b82428493 0x8961128219037d 0x2902614c29d0581)) (q (w 0xfac1ba4c2b8a0e 0x1b9424e4c2d87c6 0x30c6305866a985f 0x2da2619c6af08e5) (w 0x1b7438b4c35846e 0x30de2ad87290966 0x30e62fb85f90cd9 0x1bac29e843114f9))) (q (q (w 0x10cc07480cc94fb 0x30f608182391877 0x30fe3d287bf0c35 0x1572620c4b50875) (w 0x311625a8c438a0e 0x6fa623c6d71849 0x1bb438b4c4983f6 0x30662608c189897)) (q (w 0x1d1c2a282af188d 0x310e25c8c42989b 0x1caa627c3a9011d 0x314e1528c518a2a) (w 0x1c5a62ac6cd15d5 0xc8c4c14c578756 0x316e27789e298b3 0x3c00880130f95)))))))) (q (q (q (q (q (q (q (w 0x19ac5d8872498bb 0x317e172834a9763 0x257c00780110f9d 0x1fc03480ba98c3) (w 0x3196303866a98c7 0x2ca633c2af058d 0xa843944c698106 0x5742c688708543)) (q (w 0xf043354c6b82ae 0x31be31b866a98db 0x27c2638c6bf0b21 0x18242c549f181d6) (w 0xb5447188f518e7 0x1bfc4ac4c75859e 0x23a263bc5f70bfa 0x1e4c13a4c798dbe))) (q (q (w 0x96612c876504eb 0x1e4e30484c31829 0x1c1437e85fd04b1 0xea4017830884b3) (w 0x1b4c09a844d18f7 0x31fe2fe86fc98fb 0x1a62640c47b0891 0x150c2374c838466)) (q (w 0x9c43718700990b 0x322636b8740990f 0x1c9a645c6d31351 0x10ea646c1eb03da) (w 0x1caa647c2d3059e 0x27aa648c1eb03da 0x1ef430c4c938e8e 0x319a64ac5f70f0a)))) (q (q (q (w 0xca42364c678e96 0x11ec2384c978db2 0x1d0c5344c998856 0x32762fd858c9937) (w 0x29ca64fc743188d 0x31fa650c6010402 0x7143824c7f8bee 0x184c175876e9947)) (q (w 0x210c2a288d0994b 0xa1c1428838994f 0x32ae32686889953 0x1642656c57d0b15) (w 0x22e2657c393072e 0x32c647a88f10ea2 0x26ba640c42b1901 0x27044ae4cb38c4a))) (q (q (w 0x233265ac9591192 0x258a65bc7430e8e 0x32e665b88d10ea2 0x2584467874b12c9) (w 0xe5c2c54cb99972 0x32f619485b89977 0x113265fc64d0bc2 0x103c1b64cc18856)) (q (w 0x15841dc87249987 0x17dc64e4cc58a22 0x18540e286fe993b 0x332655a86fe998f) (w 0xb5a665c3df0691 0x29e46634ccd8062 0x443dc4cc78c2a 0x328a667c00f0026))))) (q (q (q (q (w 0x19343af4ca3838e 0x25c2668c73b0e82 0xa743944cd38a2a 0x31764658c5c99ab) (w 0x335e1c683910edd 0x33662fb85fb0b15 0x13f266dc6e70e4d 0x27aa66ec44b074a)) (q (w 0x337e36682910c4a 0x26f636687431379 0x25e2670c01305b1 0xb1a671c38d0722) (w 0x1d2c1578bcd044e 0x1e943df861699cb 0x1bf467187bf839a 0x3114261856316c6))) (q (q (w 0x191a673c6df0d7a 0x1e743d347c98f92 0x33ae261855c99d3 0x32ce1638cb30d15) (w 0x33b62f0864d0b75 0x2212677c74319bd 0x24a4009800f0022 0x8e455f8bb899e3)) (q (w 0x1c6a5dccc8b0da6 0x25ec5e64cf38dda 0x25ec5da4cf58e96 0x2ed63a582270436) (w 0x11b267bc7c70c8d 0x103c6594cf9931e 0x325a659c751045e 0xdc267dc47b0856)))) (q (q (q (w 0x33fe2f08cfd8652 0x112422583a50611 0x1c52681c00d1a03 0x161c37e4d058dda) (w 0x8145ea4d078876 0x342666f8c4714d2 0x342e42d851512c9 0x6fc53986250e29)) (q (w 0x343e21984769a1b 0x112c688c2df068d 0x345628a855c9a27 0x157268bc0111999) (w 0x3c1844d198996 0x346e224844b074a 0x347628885070f49 0x347e28885070f4d))) (q (q (w 0x296e3278a5b0b81 0x3182620c4231881 0x19c2630c95f0026 0x12cc2ae4d218c12) (w 0x34961e887409a47 0x2ada693c3c70825 0x2d6c5ac8b05040a 0x89c10d81be96b3)) (q (w 0x34a61f8856096b7 0x1804302873712bd 0x337e66f897a9a57 0xb0a696c6b10489) (w 0x196c39e4d2f96b6 0x34c61418ab712f6 0x34ce60e826f1579 0x1b1c26186090edd)))))) (q (q (q (q (q (w 0x34de11782ca9a6b 0x3386191832b19c1 0x255c009801110cd 0x34ee2158c8a9a73) (w 0xdba69ec2f906e5 0x62a69fca29061a 0x35062df85b90402 0xda22c1c6030b05)) (q (w 0xda26a1c3710056 0x8143304d45861a 0x311e6238a691a8f 0x1a417c840706d5) (w 0xbe631a8b2080d3 0x265a6a4c43305b5 0x2da6a5c62309de 0x1ce210ec21d012e))) (q (q (w 0x90a6a6c6550566 0x309c6974d4f9572 0x354635582429a5f 0x1b0c17186130b15) (w 0x355664788d69aa7 0xc726abc3a70611 0xbac4bc403b8076 0x16aa6acc6c30c26)) (q (w 0xd0a6adc3b9076a 0x1f0c3244d5d861e 0xb3c1a188d29abf 0x1b0c6994d6185a2) (w 0x358e28985609a67 0x11b26b2c6070e09 0x17842dc4d678a76 0x1b5c65f4d698c9a)))) (q (q (q (w 0x1d0431a85ac997f 0x35ae38086dd0d22 0x1341e7846b0671 0x35be062811a9adb) (w 0x37c0718b370f6d 0x14041bd84fa9ae3 0x122464587b689f7 0x20fc44380df01c6)) (q (w 0x116422d850f062a 0xf745c8450181aa 0x17442f983490e96 0x23944438599062a) (w 0x3cc244844300a6 0x90c55b85a501ee 0x143c41f4b91912a 0x181c2808b909ae7))) (q (q (w 0x9bc38087050d26 0x154438e84fb0486 0x140625988990d7a 0x132c44c82870485) (w 0x1a6c355871d103e 0x2e4013808e9723 0x80c0504d75816e 0x14b46bbc1450286)) (q (w 0x35e61fb84030026 0x1d4c6bdc24910fd 0xa0c58b4d7d9102 0x226a58bc74d12f6) (w 0x3844458b171672 0x220407e80610f6e 0x226443f8b4501ee 0x20fc24588951afa))))) (q (q (q (q (w 0x36063a982489aff 0x2adc0fd8ba10e79 0x226c3a682c50592 0x22246c088991672) (w 0x2204445887f1772 0x1843db80c901c2 0x3dc07e80d500da 0x35fc41f848b112a)) (q (w 0x37c07187b68193 0x122c0648b4501ee 0x2e863a787128193 0x111a6bfc9bb01ed) (w 0x18743894d8389ce 0x361e1728d329b0b 0x181c30485a1111d 0x33263618cc89b13))) (q (q (w 0x21fa6c5c2e50c12 0x16440af8d8d847e 0xb946c5826f0d86 0x223c30480c9110e) (w 0x363e6be8899112e 0x363c6c8c9bb01f9 0x15446c84d8f8aa2 0x2c5c69882c49b23)) (q (w 0x2c9440f4d318e9a 0x8fc6c9c26f050a 0x37c07187b702ea 0x34c444d8b39107e) (w 0x116c18a889110fe 0x222c4ba84210a06 0x3f4079848101aa 0x221c44a8d8f1b22)))) (q (q (q (w 0x22046be88990192 0x32444388970bb2 0x2adc10d8bba9b1f 0x365659c883e9b23) (w 0x20fc5e98d91167d 0x1d5444a8b3910fe 0xb24310897a9b23 0x19345da4d978d06)) (q (w 0x2adc43f4bb58daa 0x2d6c15482c51b33 0x2254440821b0eaa 0xb2c1568d989b37) (w 0x22546cd8d9d8592 0x367e4408d8f0eaa 0x12046d0cd911115 0x363c6cf889b01fa))) (q (q (w 0x363e4408d7d1132 0x2c9440f828510fd 0x28ac6c64d9f84de 0x367c16282cb054e) (w 0x2ac03c4d8d912a 0x368e15e8149007a 0x26bc0b88b4f111d 0x8fc0af8da30582)) (q (w 0x1b14443889516d6 0x36342b38d9f10fe 0x22040788d91112e 0x3246be88991b1e) (w 0x364c5b54b4f81ee 0xfc06f87b710fe 0x22046be8899169e 0xb941a34b4f9b1e))))))) (q (q (q (q (q (q (w 0x22645a78d949b1b 0x3944ef4b4f9afa 0x39407b49df8902 0x364e152883f1b23) (w 0x364a6cac48112e2 0x146c3c24d938902 0x2cfc30b883f0f7a 0x9bc0e682e105ca)) (q (w 0xf745b186fd0696 0x1d542b985770966 0x224c4418895112e 0x185e28186c50dbe) (w 0x1adc16d8b9f10fd 0x11bc236803f01c2 0xd24172830f111e 0x12046c780530696))) (q (q (w 0x15c26cfc0c9110e 0x367c1ee866715de 0x185c31b88910db2 0x140c6c987270782) (w 0x2d3c44584811b2a 0x14c44080c9110e 0x226436f86c51b1e 0x19f416446179afa)) (q (w 0x3dc0148b6f0b3a 0x10c1a2807905be 0x14c2dc85bb061e 0x304233ec3dd0b02) (w 0x364c208867d0dbe 0x12043aa88870aee 0x3c03c467d8db2 0x2bbe20884090022)))) (q (q (q (w 0x16725a7c04116ed 0xa4015800f0c3e 0x364e30f868a96ef 0x1e43db822f0026) (w 0x14a45778b4f16ee 0x120436c8b430cfa 0x36842c08755112a 0x175c44b8891111e)) (q (w 0x185c2e285d90ba2 0x363c44080c9110e 0x365a03ccd7d1132 0x22444478d9b0c9a) (w 0x17642e885d7112e 0x32444388950b8a 0x367230bc8810e9a 0xc5c536467d912a))) (q (q (w 0xd2430880cf01a2 0x2e545b684d1190e 0x1f640f3881f07e6 0x22545ae8ab7050a) (w 0x1b14449888310be 0x1d3433e820b10fe 0xfcc5c3859c94db 0x25ec3ec81d103ae)) (q (w 0x225c53682c51612 0x14c44a867d1b36 0x1d346be88991b1e 0x1e444d86171102) (w 0x3622577c0c9110e 0xd2c43f82df0da2 0x1f640e883f3172a 0xb14584858112f6))))) (q (q (q (q (w 0x19f453685f30416 0x225c443874d112a 0x324577867d1b36 0x363c0298d7d1132) (w 0x226c30b88810e9a 0x2e543ec45f380f2 0x225c53686091612 0x225433e820b1b36)) (q (w 0x35f444c8d8f00a6 0x226c30b88810e9a 0x223c064888700f2 0xf2c67c45f38be6) (w 0x366c0588417078e 0x15dc2b9839f0cfa 0x222c24086d70a62 0x1e444d874d0be6))) (q (q (w 0x1e66c788810192 0xf1c43f8d310675 0x2e942368577007e 0x225421586d70a62) (w 0x26ec4448d8f0192 0x22043a6855100f2 0x1a740e885a08163 0x1cdc447858112f6)) (q (w 0x181c30488910e7a 0x19c416f83150c6a 0xf741a583490cde 0x82c3a688950aee) (w 0x17ce02085c2882f 0x15941a582df088d 0x1eda2b2c05307ba 0x13944778013001e)))) (q (q (q (w 0x14ac29a856512fe 0x105e0298895082e 0x21fc1a382df17bd 0x1aa436a8891062a) (w 0x225c058888b082e 0x1d3430b867d1b36 0x14c44080c9110e 0x1e44dd88891b1e)) (q (w 0x2c66be88990aa2 0x1adc3db802b17bd 0x2ce441f8d7101be 0x21fc6bf86d3007e) (w 0x1e44dd88891b1e 0x226c6be88990aa2 0x1eda058c88b0162 0x2e2c01f80e10056))) (q (q (w 0x363c058887f1afe 0x1e62a880791112 0x1162058c6070b15 0x174c44b40c98a1e) (w 0xfc44434417911e 0xb0c33a8c928acb 0x185e56a86551782 0x2b524ddcd731115)) (q (w 0xfbc2b04a6d8e8e 0x2d7603280fc95df 0xb6a5bbc3f50ce1 0x1b440bc4b8780c2) (w 0x8e4062871d12ee 0xfc5b5823f0f6e 0x33e607e828501ee 0x1eda698c87f1102)))))) (q (q (q (q (q (w 0x3f406f80e300ca 0xc4c2d54d7181ee 0x145452343138c72 0x2f4c4bd82c49ae7) (w 0x35fe0bf8b209afb 0x54c41f8d710fb1 0x143c4ba4d71829e 0x363e41f888b1b13)) (q (w 0x365606a80df01c2 0x8fc2cd826f1ac9 0x1b445cf81750d6a 0x38c0738d8e9b2f) (w 0x17444484d8f81aa 0x15943ec4d9b910e 0x3ec02c80610acb 0x1942b24d9d9b1e))) (q (q (w 0x36543db80fd168a 0x13142b18d9d01ee 0x2224698881f1ae2 0x26ea2b2c079111a) (w 0x22024ddc0df01c2 0x367643f8d31850e 0x2f7c0ee8597165d 0x8fc35886b70e2a)) (q (w 0x15943698d9d0486 0x18407e4b2f90fe 0x225a6cec0310612 0x221c4408751151e) (w 0x207c6b88d9d05f6 0x315466684b309de 0x1adc11c8bdf13da 0x1e44468243047e)))) (q (q (q (w 0x2cbc43f85650da6 0x5e2597c87f1a62 0xd0a2cac0310b2a 0xfc3db4c55862a) (w 0x10bc07b8b3701fa 0x5e2698c6d30d6e 0x91455f86b90b26 0x143c4c288908b27)) (q (w 0x12c445883f0b7e 0x35407380e3009a 0x3dc01f80fc9b3b 0x164c11c87b71b3f) (w 0xe9427e84a30da6 0x1e45978cf917be 0x15944408d3113da 0xac07e459390fe))) (q (q (w 0x34c45ef8593165f 0x15722c9c87f0aca 0x35c401f87b71376 0x33e440f80f701fa) (w 0x91425980311102 0x1aa43558bdf13da 0x1b4c03c888d0b26 0x2eda2c9c87f0aca)) (q (w 0x29744474bb785fa 0x226424488890d82 0xebc3184cf98b26 0xbfc5c480330b42) (w 0x225c67c86d102ea 0xa1c141826f00da 0x1d2c50b4cf99102 0x225455b8cf90436))))) (q (q (q (q (w 0x222c287883f1102 0x120c03c888d15ba 0x174c3c94cf98b26 0x1d1c44788971132) (w 0xb140af81750e96 0x22041578cf9047e 0x223456e850f107e 0x222c244888900f2)) (q (w 0x341a67cc5930906 0x2e242cf4d078dbe 0x35467c89749a63 0x222c244888901e6) (w 0x33e603685930906 0xa4c11f81751825 0x130c2628899103e 0x1e44468cf90966))) (q (q (w 0x33e62c984891112 0x2b746b8c0d512e9 0x1edc4e0806101e6 0xa4c12182391102) (w 0x131444c881f0d9a 0x122444484b30986 0x22342c984831116 0x3ca6d0ccf900f2)) (q (w 0x1f626d2c0611b1e 0x354079807315ee 0x35941d84af792ea 0x27c08880890026) (w 0x5141b0836500e6 0x25ec41f80f30292 0x140c56e850f1376 0x207c44c84fb15ee)))) (q (q (q (w 0x2afc1378287156e 0x225436882430e3a 0x36943db82390d82 0x122444484831116) (w 0x26243a0409f911a 0x23940a4869b0d3a 0x20fc07982af00e6 0x140c56e850f1376)) (q (w 0x29aa1b2c2391116 0x1a64176896b0dc2 0x3741258d591a66 0x1b042e4857d12ea) (w 0xd5c6a0424b8842 0x3654079435786ce 0x2264125889106ae 0x217c34d869f0d9a))) (q (q (w 0x223c05e88931106 0x33e43db809f06ca 0x22244458da11b4a 0x22342c984830912) (w 0x2afc0bc424b80f2 0x27c125824506af 0x36846d287b70472 0x22342c984891112)) (q (w 0x27e4408cf900f2 0x2ea2125c1510ab9 0x1b9c50543658b9a 0x1cac39483bd0c7e) (w 0x27c43f436788ae 0x25ae3738728813f 0x2bba4ddc15315dd 0x156a535c14f0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x132c2ad4abf8a1e 0x33e6369824295ef 0x2d8a54fca9f0581 0x89c33e4d3384de) (w 0x1d2c44a86d719ea 0x2cfc10d8d98844f 0x222c287883f142e 0x223444a874b044e)) (q (w 0xd0a113c50300f2 0x90c1438501181e 0x12342e8831510fe 0x1aa435586d51122) (w 0xfbc2c9869b0d4e 0x1e4446809f110e 0x183c50545019116 0x132c64387050c22))) (q (q (w 0x226440f81e70d7a 0x9bc1438285156e 0x224c441885f112a 0x8dc62487408cfb) (w 0x90c11f81d10d62 0x21fc369867d0582 0x1e44468895091a 0xabc280809f0b26)) (q (w 0x143c2858505107e 0x140c03c888d1116 0x2982280c227112e 0x53c3a0883f040e) (w 0x130c38085630dba 0x2adc44c897b103e 0x9bc1438283050a 0x207a530c6d7112a)))) (q (q (q (w 0x1ac42b1871d02a6 0x1d043ec84c30d3a 0x1d1c0fd82191132 0x312615682c50582) (w 0x894337863515c1 0x20fc15782c10416 0x158c0a9814f0fb2 0x2eaa6a0c895098a)) (q (w 0x82c0e8866f1526 0x12cc60e4d658582 0x5c44478c1305ca 0x207c11f8d6512f6) (w 0x21fc5308c491a82 0x1b5c44486c10bb2 0x225c1f7850108fa 0x1e44468895044e))) (q (q (w 0x140c04f88870b26 0x14c62f888e844f 0x140611f80f302e2 0xb14530cda30581) (w 0x3cc2808029135e 0xfbc2ec867d047e 0x141c2818887112a 0x19f628a883f0a22)) (q (w 0x140401489af14c1 0x140c443823f01e6 0x225433e8897167e 0x16e2280c515107e) (w 0x2d6c33b826908c2 0x1b6459f82c1028a 0x18840b8859a8cef 0x160433b89af14c3))))) (q (q (q (q (w 0x174444788910da2 0x19de44a85c50bae 0x155c67382e51839 0x226426186770a02) (w 0x220c44a8b3f0ea2 0x144428188871126 0x20fc072867d112e 0x140623e88890a2a)) (q (w 0x226433bc4c316c5 0x21fc280826f050e 0x226c56e847d1112 0x164c03c888d044e) (w 0x118c0a44227813e 0x19f62ec88968a03 0xa1c44c84cb1a65 0x1e44468285103e))) (q (q (w 0x156c3a58aae95bb 0x54c3ec8b05155f 0x2b7444d897b0aba 0xa1444c881f0996) (w 0x223444a82870506 0x89c04f888700f2 0x54441f4add90fe 0xb1458482af0fb2)) (q (w 0xfbc2ad4c49912a 0x3122673c89718bf 0x221c113855d155e 0x2b7403c888d013e) (w 0x1f6469b8896955f 0x22342ad83f107de 0x89c04f888700f2 0x1d446734c4995ba)))) (q (q (q (w 0x27c4438079111a 0x2d2c1604ce7844e 0xfc43ec822f1697 0x226444687570ab6) (w 0x2abc6248ce71136 0x89c04f888700f2 0x3674079422795ba 0x1edc2ca898100b2)) (q (w 0x1ad435b8239089a 0x8fc0ed802d0486 0x207c44481350da6 0x2e4425984cb0986) (w 0xc42cb8d569303 0x1ac435b871b089a 0x1b34444823f0486 0xebc02c808a955f))) (q (q (w 0x5c43db8d8f01e6 0x8fc609813502ea 0x1c7435882390e36 0x1b3455784c5103e) (w 0x12cc44389811132 0x27c03c888d044e 0x1e6440887f15ba 0x166a04fc6c71531)) (q (w 0x175c6c342278b02 0x25c0fa80b29303 0x10ac2394a998316 0x185e66f8616955f) (w 0x26d256ec0790ff5 0x19b25c8c28d09e6 0x18f43924c498416 0x34de0e58c9499cf)))))) (q (q (q (q (q (w 0x18f418883bf0789 0xf163618c72877f 0x2c6a639c42b0889 0xabc162873d03f6) (w 0xb942c74d41952a 0x359611282c09aaf 0x30526c3c9c11131 0xbec2224d8f82be)) (q (w 0x139c38c4d95890a 0x3676206868a9b33 0x16326d0c2e50881 0x15da6d1c57d0b8e) (w 0x369e23f8da5881a 0x31d647185d318e9 0xb2c16282651455 0x36ae2c086b89b53))) (q (q (w 0x323a6d6c06b01f9 0x33326d7c4c30d8a 0x36c611f82430472 0x36d61428db3889a) (w 0x323a22fc52108bd 0x1cf26dbc6c509a2 0x81c0a44db98caa 0x23e26dec73d1b77)) (q (w 0x54454b4dbf94f6 0xb340ba862e9b83 0x90c11f823903ba 0xa1c38b871b0ea2) (w 0x1294257837b113e 0x1b3444f4dc391ea 0x235a6e1c8f51b86 0x227c3698dc59b5e)))) (q (q (q (w 0x1aac67a88f89b8f 0x132c018824516c6 0x2094184826f0506 0x36d42268db30912) (w 0x23c46e288eb13da 0x1af437b837b18ea 0x12ac2528dc31b8e 0x2bb26e4c89f095a)) (q (w 0x4444228dcb8a1e 0xc1446d84cb059a 0x36d4226847d104a 0x37246d788d713da) (w 0x12b42528dc31b8e 0x28e44784db5913e 0x1764029888311c6 0xd0c1a285c50bae))) (q (q (w 0x209251cc2cf05a2 0x28e44694db79b6e 0x15d42b983dd0916 0x27b26e1c4a50956) (w 0x1c746db4dc7890e 0xb5416986990462 0x371c46b86df0d7a 0x23d435e8c750da2)) (q (w 0x1d543a988f911e2 0x237c44f8dc30e9a 0x31d625284ad1b6a 0x20026dac2fd088d) (w 0x17645594c7598ea 0x2002559c2cf05a2 0x175c2c54dc38912 0x181c30e88e30d7e))))) (q (q (q (q (w 0x162a6e4c2d5059e 0xb5416786bf0ba6 0xb444d14dcd8c12 0x31d445c49a385a6) (w 0x2bce579814898eb 0x1b5432c83250b71 0x373e0b5823e864b 0x374636a864d0e6d)) (q (w 0x374e16982d114f5 0x26726eac9a31089 0x32f24cec42b08fa 0xb4422f4dd78db2) (w 0xd1222fc0db05a6 0xb3c16880f500a6 0x376e0c785ba9bb3 0xb326eec5350e79))) (q (q (w 0xff46efc013001e 0x378e01480fc9bc3 0x1b0447a84e711ad 0x1b445834de58d7a) (w 0x3cc03888829bcf 0x28e651c83f10fbe 0x37a613082850231 0x37a411f81691105)) (q (w 0x28e44694deb859a 0x3dc243848911be 0x11ca51ccdeb018a 0xa3438c4deb8db2) (w 0x140c3a38d409bdb 0x23d447c8825108a 0x29ec26289a308ae 0x120c46f88db1b5e)))) (q (q (q (w 0xb4c47582d10916 0x23c43aa85749a83 0xd1c1a285d907ba 0x35428180f300a6) (w 0x236c246845b08ae 0x234c16782d305a2 0x20941158a58868b 0x131447a8cb111e2)) (q (w 0x120446f8daf1566 0x35546a088d3068a 0x285a1a2c88311ae 0x21143a58d418456) (w 0x2acc4d188f911e2 0x237c46d88d314f6 0xd14243847d0912 0xd1616982d11106))) (q (q (w 0x35526f7c07701f1 0x37ce4128df1898a 0x37824edc6d913b5 0x36a411f4de18812) (w 0x1b445838de89b53 0xa146db4de99b9e 0x37d603b80f29b6f 0x37d446985d70b1d)) (q (w 0x57c0b482cd018a 0xb541678db7047e 0x37a44718a3911ae 0x8e40b482cc9b6f) (w 0x1b341438243047e 0x1e444f8db711ea 0x227a03cc8b918ea 0x1e436088d71472))))))) (q (q (q (q (q (q (w 0x112a03ccc751172 0x14e439e4a3985f6 0x194c2a3873c98eb 0x1b2c279871a9b6f) (w 0x37266e488d29bd3 0x1c526a2cd431a89 0x18a436486e90516 0x37e63658bbe9bef)) (q (w 0x353203cc0791001 0xf3c2394dfb8dd2 0xb4422d4dfd88e2 0x1c40794dff85a6) (w 0x11241d2844a9c03 0x337666e84489c07 0x3782702c32f1305 0x13942234de191d6))) (q (q (w 0x11b402684709c0f 0x382e198846e9c13 0x3ac23b4e0d81d6 0x384630e859a9c1f) (w 0x1cea709c04b08e5 0x16626a3c7371a8e 0x12cc6aa4e1585f6 0x75413289c69c2f)) (q (w 0x24405a81490172 0xf741f880530fbe 0x23ac1688d61068e 0x2cc205ac8d3059e) (w 0x238c36a864d030e 0x17442eb888311ce 0x2d628180b50b8a 0x37fc22b884501aa)))) (q (q (q (w 0xb4455988f11346 0x6aa0eac8d305a6 0x7546df49c780be 0x3ea0eac2d305a2) (w 0x370c598cdff01aa 0x20040308daf11ae 0x374c47c874711ea 0x75603c81d51172)) (q (w 0x316a51cc6cf1471 0x10ac23d8c5b8d96 0x2bae3658aea9b87 0x3d270cc42b08fa) (w 0x234c70dc48300c2 0x32c470ec0e71566 0x11f407b4e1f8dee 0x388e4d782c09c43))) (q (q (w 0x387c47a8e211b89 0x75440088db01ce 0x39c71041d580f2 0x1846e487189b8b) (w 0xd1441280f5051a 0x36bc25984c511ea 0x1b0470e88f1191e 0x22e40738dc511ae)) (q (w 0x22e20eac1d500f2 0x385c3608dc9868a 0x3ea70ec6c1086e 0x1844694e1f80be) (w 0x3542a980f51bb2 0x38746478dff08ae 0x236c16982d10d82 0x38c70f8592991f))))) (q (q (q (q (w 0x23c405a84568b27 0xb446e98ab311f2 0x122446980e305a6 0x323c6ea88d70b26) (w 0x200403c81d511b6 0x7563648d84816b 0xcb42c081871705 0x2e0e02f88828b27)) (q (w 0x27c2647c7530ae5 0x37fc46d4d858a66 0x376606a80e71ba7 0x37521a2ce170689) (w 0x120446d80f301c6 0x376407d4dd59706 0x2e0e5c18dd51bb3 0x375620182f706d5))) (q (q (w 0xa9470bc63713d1 0x237c5c188009c3b 0x373a03cc079016a 0xa1409940b5850a) (w 0x3896115868a9707 0x121c46b86c10689 0x22e21a2c8011172 0x38a62bc8e278eaa)) (q (w 0xff46f0c0111bc1 0x1c4c2bc86eb0812 0x38ae475874f0c3a 0x236c47c8b391089) (w 0x3784294852b0a5a 0x15e42b9840907fa 0x38ac47a8e2711d6 0xbec2234e278da2)))) (q (q (q (w 0x389e1a28e269c57 0x3002716c5e91105 0x300617e80f9009a 0x38411c84330199) (w 0x11d451e80109c5f 0xd142068e28947b 0x35841ee8e289c63 0x238c71888d30bae)) (q (w 0x377a6b0c3451c4e 0x7f41644ddf8022 0x18746824e27834a 0xff44758de09a0b) (w 0x2d0c6ef4de1873e 0x15dc281845711b6 0x355426c84e51bc2 0x23ac16888b90eaa))) (q (q (w 0x3794259834505a6 0x23ac6ef4d619ac2 0x37860fb86869bbf 0x14bc6f2c0e71c15) (w 0xcac6ea8a3c9c17 0x220a51ec06101ce 0x1846ec4dd58bd6 0x38a60f186309bb3)) (q (w 0xb6c0ba80330b42 0x139c5ef86b3085e 0x1b4471584e505f6 0x38a46ea859c9c63) (w 0x38d66ea83729c67 0x136c2584e3787ee 0xcc2cf8e330d5a 0x10c429482cd02ea)))))) (q (q (q (q (q (w 0x377c36880791c5e 0xd146b08dd91c6e 0x2df44224e339baa 0x1b5429680d511f2) (w 0x10d435c84b1019a 0x136c37582cd0472 0x16042cf8a6f02ea 0xdbc71988db067a)) (q (w 0x1e44758ddf1baa 0x38c446b8e370da2 0x37561a28d611bb2 0xd146ea84031c69) (w 0x38bc59888da9bab 0x1e46ea82ff059a 0x28e2598c3451bb2 0x35e42b84dd5885e))) (q (q (w 0x12cc28180d5108a 0x35545448dff1346 0x236c6ea88d70d82 0x1cc03682cd1c5e) (w 0x23ac1688dd91662 0x167a4d1c34500f2 0x268c4004b318b02 0x14de29b85709347)) (q (w 0xfdc47c845f108a 0x23ec17a80110e8a 0x23d42738d8311c2 0x10ac21688db1b9a) (w 0x117e47188f111d6 0x117c5df8dcd11e9 0xd1436988e311e2 0x159222fcd611346)))) (q (q (q (w 0x200422f834515e2 0xd1c02980fc88bf 0x234c2ec82cf05a2 0x117c6b088f1068a) (w 0x8a416543459002 0x15963648b7088bf 0x12c22b8c6cb1721 0x1cf2422c52b0dde)) (q (w 0x35da47cc3c90796 0x3d401e83cd015a 0xd1444f49a38286 0x11143578712868b) (w 0x2dc6365839d0742 0x2e4636c83290b81 0x38225dfc1e10c61 0x10cc4ed4d558862))) (q (q (w 0x35e603b88e49ac3 0x34226e6c7431bf5 0xbec1b44d098e86 0x376619183f90bce) (w 0x1db26fdc6570d05 0x1ac166476d885e 0x3cc4004e3180be 0x1db47184e3381aa)) (q (w 0x220c03c80d51c66 0x374a719c801113e 0x374e40080791c5e 0x127c71ac33b08d9) (w 0x38de70184fd0702 0x37fc46d847d01f9 0x227c7198dd31c62 0x1a1a6e9c8011106))))) (q (q (q (q (w 0x1b0421d4dff91f2 0xb4c2598dd311ae 0x61c0d44dd3859e 0x6b45838e309c67) (w 0x377a71cc16b0da2 0x10b42dc83710796 0x300417a86a90d66 0x1dc244844713da)) (q (w 0x175c2e488d311ce 0x239e40085c51ba6 0x8dc0d489f30599 0x9140e98e3115ae) (w 0x373c71c8b071712 0x1b4c47388e302d6 0x237c4758daf11ae 0x171447a8801068a))) (q (q (w 0x27ce2448e2a91cf 0x38e2473c8e71105 0xfc43ef8883045a 0x2acc4788e2d0686) (w 0xb3c16889f311a6 0xd1446f8dd31002 0x220e261843a8fbf 0x30061a28daf11bd)) (q (w 0x91435b8dc913d9 0x57c36988011ba6 0x238c16782d50b1e 0x300446b86bd0fbe) (w 0x1f7e44f88f511ce 0x22e444f89c11b7d 0x1f7c6e982d305a2 0x37c2473c34511be)))) (q (q (q (w 0x23d61a288df086e 0x4ca600c47d1435 0x1f7c6e980790526 0x300446b8df3113e) (w 0x238c35f889f0d9a 0x374c400834511be 0x238e47388db0fbe 0x22e46588a05113d)) (q (w 0x23c430e86f71ba6 0x31ca478c7df11c6 0x300446b4a0585f6 0x236c6e988010d82) (w 0x1f7c47186c911ce 0x4cc47a882498e7 0x281446b8079050e 0x2acc46988010906))) (q (q (w 0xd1446f8c7311e2 0x236c47187df0d92 0x227c45c8dd311ce 0xd16218847080f3) (w 0x15d23efc6b30b31 0x1d0c389480187ba 0x209636486e90c3a 0x1112469c07706e5)) (q (w 0x265a46fc4e70d96 0x912471c4e70e8a 0x23c660d88e78da6 0x37ba47ac02b01f1) (w 0x35e407c4ab38916 0x31ce29887369837 0x9b2658c10f04d9 0xac461a4d798212)))))))) (q (q (q (q (q (q (q (w 0x11c419a8d48986b 0x9026a4c6d908de 0x27e26d7c16b046e 0x85c0d549f98426) (w 0x108422d4dbf830a 0x374e36a85b89b93 0x16ec2de86d90671 0xa7c1518a0a9bbf)) (q (w 0x37ce01881769be3 0x262715c2931045 0x173c189409987f6 0xa343a887188627) (w 0x6fc1408cf29c5b 0x38c62618abc99e7 0x3c00880131005 0x100c0084e399026))) (q (q (w 0x17644a74e3b87ee 0x97c0df4e3d8ba2 0x1c5c38981e11c7f 0x255c0078d389c83) (w 0x28163678a049a73 0x32e43a684cb1271 0x359a721c71f119a 0x3f26b3c6d70862)) (q (w 0x391e03b8e458912 0xfc4724c1510ac1 0x3dc039848c9c97 0x13944f14e4d81e6) (w 0x81c1ec866093c7 0x39461da831e9c9f 0x1eb2729c2390f59 0x2c1e02f806b160e)))) (q (q (q (w 0x117272ac42116e9 0x5645af4e57861e 0x18246354b5f82ba 0x21aa72dc8711cb3) (w 0x163c16f82e517be 0x113272ec15d02ae 0x1b4c121826f16ce 0x397e59a887896cf)) (q (w 0x34ea5f4c6d317d1 0x55c6ab4d3b88f6 0x182460a4e6182ba 0x322a732c8711cc7) (w 0x140c22c4e678912 0x10343424e698e82 0x266636089989cd7 0x2bb2736c4c515d9))) (q (q (w 0x39c62628e6f8a2a 0x1b7c635861d10f5 0x89a739c6070d1a 0x21c4439816b0c3a) (w 0x171436685d70ba2 0x39de35b82449ceb 0x39e6275862f0e29 0x27e439f82671b5e)) (q (w 0xb144fe87ab0426 0x217c43182870596 0x36c2133c6cd10ee 0x2e242cd473f94e6) (w 0x39ee0b586cd0c3a 0x167c0c281870e7d 0x39f62c0873f8352 0x99e133875310c5))))) (q (q (q (q (w 0x217c2ec8e7510f1 0x27e40c281a49ceb 0x21cc0b58daf037e 0x18a443c85cd10be) (w 0xa1c36688770c3a 0x1eac4d74e7f8b8a 0xa1c43b82cb058a 0x10ac23d8a389d03)) (q (w 0x193436a8ad49d07 0x172473d88709d0b 0xa1c6974e7b8b8a 0x21dc66f86cd10ee) (w 0x6fa697c87d10c6 0x1dc6df8a4f184e 0x1c52743c5e310ee 0xa9439486dd1ce6))) (q (q (w 0xa1c740883d0a2a 0x99c4378d2f0d9a 0x39ce4318e751a5f 0x21a43fc8e8710bd) (w 0x1b3443182871ce6 0x39cc73d88729ce7 0x373c4384e7390be 0x34ba73dc85f0d7e)) (q (w 0x39f2697c8631ce6 0x21cc438807702d6 0x17342e9886910be 0x1b3443b85c51cea) (w 0x1cfa739cd2f10f2 0x1b3443b807702d6 0x21a463585810bba 0x18dc1f7866710e6)))) (q (q (q (w 0xa9428a8c53186e 0x3a0441e885f0d9a 0x99c4378d2f10f2 0xa1c73d87f91ce6) (w 0x27e4510473f90c6 0x181c6358daf1bee 0x39ec39f887d13d6 0x1fe442f82871ce6)) (q (w 0x1cfe366887710c6 0x28860b585eb1709 0x8fc121816314fd 0x1d1c4314a7f90ee) (w 0x160465e4b858e7e 0x5643a88e5e986f 0x29fa65ec86302ba 0x262c1214d2f830a))) (q (q (w 0x12cc2ad4e5f8d9a 0x21b4358850d0e36 0xb7c4358b8b0486 0xfbc2c78e610c0e) (w 0x177c434887118d6 0x1b340ae81570bca 0x397c739c26710de 0x1b343fc885f1a5e)) (q (w 0x39d60a98a969cbf 0x21e414386351cbd 0x32f443988630ea2 0x397e39f8b8510fa) (w 0x8a433783f50fad 0x6923ebc85f0416 0x217c6978e7302c6 0xa1c43b89af0ff2)))))) (q (q (q (q (q (w 0x397c3eb8c53107a 0x21cc431875110f2 0x2e1443e86cd197a 0xb04133886f0e7e) (w 0x1d4443c8e5f0fae 0x99c4378863050e 0xa1c73d42678e7e 0x2882133c86304ce)) (q (w 0x217c43488711cfe 0x1d4443c85d90ba6 0x218c39f86cd050e 0xe9c183426784ce) (w 0x1d0435784768e7f 0x1b1421086988faf 0x2cd2510c15d02b6 0x1c9259ac15d02b2))) (q (q (w 0x1eb25c2c6df0a1a 0x3dc07e80e100d6 0x36b43d64cbd8902 0x34be19a80e108d2) (w 0x2c1c0d48185156d 0x1b442ef8dcf02d6 0x21ac261898110e2 0x21bc69780f708fa)) (q (w 0x99c43d8877197a 0xcd4194886910c6 0x187c1834cbd90be 0xfbc2cd859f10f2) (w 0x177c2c0816b1b2e 0x130c438855b0da2 0x21ec35e886b1cc2 0x21c2697c33f04ce)))) (q (q (q (w 0x397424f84fd016a 0x1b4c23e8c011c06 0x21ec35e85031a5e 0x154442f886304ce) (w 0x21c42ef8d969a5f 0x1eb44358e610986 0x11b407380e108fa 0x21ec35e8d2f08ee)) (q (w 0x1b6465e885f04ce 0x14c44b9887c9a5f 0x277c236883d0a06 0x277e133887b0902) (w 0x1b644ef8d2f10dd 0x2c1c0d64cbd997a 0x21c411586d102d6 0x17142ec85d710f2))) (q (q (w 0x32f6431885f197a 0x39c0708b450f59 0x32f4434848313b6 0x80455b8242997b) (w 0x1b6443b85b90b7e 0x1acc35b86a110c6 0x21e2697c329197a 0x17142f085dd1cca)) (q (w 0x207426881571a5e 0x218c35086b70e3a 0x21ec65e842b10d6 0x5ac42f4d2f84ce) (w 0x13444c08871048a 0x21ec431871d103a 0x21ac697886904ce 0x32f435086b70856))))) (q (q (q (q (w 0x2adc6d781be997b 0x166c0c286211a5f 0x1b442c0816b034a 0x21e4438885f0456) (w 0x21dc2e285d90bae 0x6146974d9790c6 0x21dc1158621034a 0x1b440b5859b10c6)) (q (w 0x394a697c5df0b02 0x61455b824116d6 0x21dc0d281ad030e 0x174c72c4e5390c6) (w 0x1fe272cc6bd10e2 0x10bc5dc4cbd997a 0x29c61d38a709773 0x39762cd859f160e))) (q (q (w 0x29c62cd8a710b3d 0x16042ef816b1cb9 0x217c3fc82670da2 0x21ec35e88791cb6) (w 0x29fa72dcd9704ce 0x217c4318877156e 0x10bc5b3887c94ff 0x262c34187ad0e96)) (q (w 0x29fc0c28651138e 0xb7c3698e5302d2 0x39842c7860710d6 0x1af40ae815718d6) (w 0x365c3fc826710f6 0x21c42f188630456 0x1eb642f8e5b1a5e 0x262e3a5864d1539)))) (q (q (q (w 0x21f459c8e231079 0x34bc6df8ab71316 0x99c43d88770456 0x1dc5278cbd10da) (w 0x1eb443485e50ff2 0x21e241ec85f10c6 0x99c43d883d1cb2 0x16040b58a7094ff)) (q (w 0x1dc41e8a7f0da2 0x217c3d688690bca 0x36ba3d6c2670ff2 0x1fe241ec6d104ee) (w 0x5ac2f581ad00ee 0x21dc431883d13f2 0x140c1f78af694e3 0xc3c4ef874110de))) (q (q (w 0x2cd42d7886d10fa 0x21ec0ae815916be 0x1eb443985cd04ce 0x1aac35886b7103a) (w 0x8046e78245050a 0x21a40b588630da2 0x1b44583481d94e2 0x68c0fe881c90df)) (q (w 0x20f44fc816b10de 0x373a40ec87710c6 0x21dc431881d156e 0x21bc3fc481d8ff2) (w 0x207443c85e9035a 0x21dc0b5883d13f2 0x2cea40ec85f10c6 0x35f45e98ab712f6))))))) (q (q (q (q (q (q (w 0x1b84211869890bf 0xb9418e879b0f0e 0x56c2288b8b10d6 0x1fe443a8865000e) (w 0x163c16f8c6b0c26 0x99c43d86bd02ae 0x5742d785ad077a 0x21cc40e88710b92)) (q (w 0x1922003c1590f5a 0x6bc36f86e114ca 0x1824309887510ca 0x99c43d86bd18d6) (w 0x5742d785ad077a 0x21cc40e88710b92 0x2f7a0d7c1590f5a 0x288420f886b0912))) (q (q (w 0xc5443481af0d32 0x16bc16f800710da 0x21c42e487f90b1e 0x1af43d68873103a) (w 0x56c0ac826710f6 0x3ca003c15d02ae 0x178c0d5415780be 0x18d433541598456)) (q (w 0x61c19685be82b7 0x1e003886082bb 0x6be1d781e30c5d 0x1232133c48b15e1) (w 0x16be07b80f300ee 0x2c32324c6551781 0xf242bc47ad842a 0x2076286855c8ff3)))) (q (q (q (w 0x33141da869314f5 0x218e1ee856090c3 0x3582432c5c9175d 0x120c4ed486981c2) (w 0x21b61468a2e90d7 0x15fa437c6dd0e75 0xb543d4457f85aa 0xe2616a83888f53)) (q (w 0x3612438c3af1c51 0x1d1c6fb487388fe 0x21de3a18e8490eb 0x375243cc47b1409) (w 0x1b4c600487b8912 0x21a6241886890fb 0x3302436c75110d9 0x172459049df8da6))) (q (q (w 0x28861178c66940b 0x2dc2517c6cf1b29 0x1b246824a65873e 0x29fe2f18dbe94e3) (w 0x36ba57bc47b1bb1 0x137c4c94b078da2 0x238624288e09327 0x29da526c5c71499)) (q (w 0x1b4c6814a778dd2 0x2c862668d58961b 0x288a51ec4831479 0x2c4ca4a238e8e) (w 0x2cd634d8c22932b 0x30fa55ec6c51579 0x1b1c3b74b3b8bee 0x2d7e3628ca48edf))))) (q (q (q (q (w 0x353a5b3c6c719ad 0x1a3c4fb4b718da6 0x300636b8c4693ef 0x337a42fc74b10bd) (w 0x1b4c6d94c238e96 0x311e1098e26987f 0x34321e2c5d30789 0x1b146714c678d9a)) (q (w 0x32960e18cc698d7 0x33421dfc51d077d 0x1d2c30b4cbd8daa 0x331635e8d6a8c2f) (w 0x106e20e83770835 0x10762de86a70b81 0x26522dec42f1619 0x13345af45c180c6))) (q (q (w 0x2c361c78b66932b 0x32925afc4cd18d5 0xf841df4b678d86 0xf8636b8d08877f) (w 0x1faa30bc6cd0c2d 0xdd23f5c7e90b92 0x345a635c4b50982 0x6bc09a4ca58026)) (q (w 0x1a62663c719035f 0x35c12782950712 0x11644b88317062a 0xb9c003807908ae) (w 0x10ec21086c505ca 0x29a21c4c4210d8a 0x138c5124cd18e8a 0x160c35c4a258dd6)))) (q (q (q (w 0x337e1d3871899af 0xa4472805f05b5 0xc542d548e58d6e 0x303a681c57d19c7) (w 0x303e22b8343083e 0x1c62667c943199d 0x37b2682c6250522 0x3843e74d098e8e)) (q (w 0x30244904d0d81ce 0x243c4f38e470a1e 0x143c3aa893c9a2f 0x345c19f89850bde) (w 0x13449785c312a6 0x6ac07980d501ce 0x17c0c1820510ba 0x1f3c0df89af1b3e))) (q (q (w 0x257c0b5816902c6 0x8dc11c86b50d56 0x149268bc2c1047e 0x158a292c7870f66) (w 0x182c2c547b38966 0x1a3e34b868f05c6 0xd3e226834f0891 0x2a9e2668aa70875)) (q (w 0x1c3b0877501a5 0x34be07080f68ec3 0xd5e369835711cd 0x38da6a7cb611245) (w 0x353c369887d08fa 0x68c0be81851266 0x24c44808ab713f2 0x8dc355806b126e)))))) (q (q (q (q (q (w 0x5a411f8285050e 0x353e5f486b71cce 0x34526acc48701f9 0x20a448788490996) (w 0x143473a4d61921a 0x20d449487ed12ae 0x8a44fc822b12be 0x35ae14282c90e72)) (q (w 0x20a44168b611065 0x36162658b629afb 0x25446cac50d1309 0x35f26cbc90d125a) (w 0x365449f4d7d9b0a 0x365c6be8903124a 0x36560a985629afb 0x243c6d7c4cb07e2))) (q (q (w 0x35f441d87f31972 0x178c33f818d043a 0x8760be87570cca 0x242441a89bb0fd9) (w 0x34e44b3800f016e 0x140c2a3853f027e 0x6b410e87410e96 0x2c6b582bf0346)) (q (w 0xa14143826f02d2 0x257a09fcba701aa 0x26bc4ad88351b0a 0x68a10ec26f055e) (w 0x2adc4fc89678402 0xc0c09f49bb8c02 0x26ec35886ab0066 0x2fa45d3821d046e)))) (q (q (q (w 0x8fc1418287050a 0x7fc0a3413f82d2 0xe1c24f84a5156e 0xbc22683ad09fa) (w 0x35ac15f81a3027e 0x1adc35886ab0da6 0x2e9c10e82371376 0xa0c143828517d2)) (q (w 0x21c209fc169047e 0x2b5c2d080330bd2 0x4fc07941ff860a 0x36b423e81ff1a9e) (w 0x2e2435b82871cce 0x1ac0b48be9047e 0x113209fc6d30016 0xe1416b81ff89fa))) (q (q (w 0x8ac2f7421d86f2 0x1342e181a30352 0x8e44dd821d0096 0x9145c486ab0d6e) (w 0xa1413b82870da6 0x35ae184844c9a9f 0x217c37a837b0946 0x9dc14386d30c0a)) (q (w 0x361628789849afb 0x24244948857129a 0x35f435c86db10be 0x2bba6d9c6d30bc6) (w 0x20ec42e8dbf829e 0x24ba6eac97112c6 0x21726ecc5150a1e 0x37de6ec884d0a1a))))) (q (q (q (w 0x37564b88dd5121d 0x20e442d8dbf1219 0x36fe6fb8dd512c2 0x1b543ab82c9053a) (w 0x196c3ab82c89bab 0x1ae42e18263040a 0x6746d985ef1baa 0x8f414282870da6)) (q (w 0x36ce2878aee84c7 0x24a442b8957029a 0x8ac3f68909106a 0xa1413b822913f2) (w 0xa744bd8dbe9bab 0x2adc53f85b30412 0x271c13186030b06 0x12c022804d1baa))) (q (q (w 0xa1c141847d01c6 0x3c46a780d5050a 0x24aa131c13f0912 0x1574287892514ba) (w 0x11622d9c14f0996 0x182452ec58d0d2e 0x20c441688370a1e 0x132c73145b38b66)) (q (w 0x16cc428881b10b2 0x24b40a78db28b67 0x258441c885b121a 0x25142eb890a9b7f) (w 0x36fc2d98bf397e6 0x5b397f6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,35),(4,14499438098204019703812),(7,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(29,12027664488512367419431),(52,7969916788280344584325),(60,67),(61,4612140924325849178129),(67,990895283725639813),(76,71939277553794800009076881),(79,454914145604223049),(88,8744279165676485886020),(90,1031430429688012957),(100,436896998113927190),(133,9224371956933029240979),(159,67707705080688879280005253),(171,92919001432199),(172,8892371081156141301896),(173,1076422440597127248),(174,74357498236005667703169159),(176,160531650748420),(215,8855504633851362640029),(216,14499618255385133416482),(234,9445872513900143747292),(255,5111771402567281850626412287393948),(270,5111771402567097369645185602994308),(274,1053948428160475281),(275,9003074085041173471396),(287,12617949348),(292,140754468479157),(293,436900847075713041),(300,309520072655024969349549277212),(305,20828896310828091456740639288417197913745474510945),(307,123708548391065),(308,9076897086833086128283),(309,10268885001),(314,1747430194417074204),(320,1139539361270186141),(330,15089733908562725355524),(336,572024229194063903),(358,80273342496835),(363,108311694327940),(364,109411205955716),(365,116008275722372),(366,124804368744580),(375,11953868503918762827780),(376,2150183033198643116711202311913476),(377,11953940565911115702276),(380,1076417492459233318),(387,954875284611965060),(388,1026932878649892996),(389,1026937276696404100),(390,1026937276964839556),(393,508963389319012425),(398,12027664488512367419398),(399,12027736546106405347334),(400,12027736550504854511622),(402,9408884439714182586569),(411,1035945575865450695),(412,963883583378350214),(413,1035941177416278150),(414,1035945575865442438),(418,9076798003793396162710),(423,9003002017000365564103),(427,8412674663849934520452),(434,572019282331623472),(435,1416251145350720547181386362184430319680454690),(442,15053020595190753755202),(444,112709740839044),(447,113809252466820),(450,120406322233476),(452,314474553411778489919564587081),(461,1080990366486749295),(479,572019280922140745),(481,9445818439365111021737),(482,563012082607079492),(496,631425893486019173394882666655),(500,9371972920119111884869),(523,131956697530473),(525,1080987069898621072),(526,1071984270166769830),(544,50583239688212),(547,120960776315076),(551,1130537661654302933),(559,1153027620096778385),(567,999917878962077846),(570,1013428127551529110),(596,1157563659545469103),(637,1135030266232471708),(640,65592158710366117957910670),(658,2555846082366163931527589801771038),(659,2555846082063747991168796903096350),(667,8302025743848535875743),(690,9445872513900143747260),(696,1148557007496159389),(703,222108194734179),(705,15436906723),(713,77077581330140232613699719),(714,1049447026616762533),(718,1062977070777794724),(721,7121298999746523095177),(727,8265105231901711605910),(729,343044507321098807068784572394284050055190),(730,77380144848956314797605031),(734,8412688192242479177875),(736,8523422693281852891271),(761,74357719596934552016199815),(779,77078356160951922109980853),(780,13429788193594314162220),(781,13429788191944442740780),(790,1135039063399366828),(791,1080994217999302828),(792,1135039063399170220),(793,1135037413527748780),(803,13503521126143398363182),(804,77078356138432824461500605),(805,13503584176538181550126),(816,1080995317645164718),(817,1144046262788145326),(820,58337607344201802940522545),(827,572025878663045180),(830,131952670482505),(839,4169432590550513066057),(889,74357940935341590908985522),(890,1144052860663316666),(908,1153060608667254972),(910,1098984424098644125),(919,106115489980583),(926,1153061708313116862),(927,1067469673342738564),(944,2435096330065307287556),(945,8191210140077953040531),(946,14352044302795457003554),(947,14647012050793696116740),(948,1153027620096827559),(949,14942159955973048942596),(950,959366236768223379),(951,3984965149814021595204),(953,3350797),(955,3252501),(956,3350811),(957,3350817),(959,3252517),(961,3350821),(962,14352044320389790793794),(963,14499618272979467206722),(964,14610298719827390726178),(965,14905446625006743552034),(966,15089914065743839068194),(969,37783101295547713162223652),(970,129202415255684),(972,3252549),(974,3252551),(975,3318087),(977,14794766178158820032578),(978,14942340130748496445506),(979,14610298737421724516418),(980,218259904036963),(981,1153060604975915181),(982,7674633757517367353480),(985,121502545084448),(986,80273342496875),(987,92368775725188),(988,1026900988382969956),(989,900800198816596040),(991,2271899778577775274351287710793789),(994,954843394345042004),(996,15053047628335000698926),(997,105562915258500),(998,1134987379439861884),(999,1143994578694602878),(1003,631423777755100336306609701014),(1007,9003074085041039106244),(1008,657604719426961424),(1013,1035953268285317136),(1020,9445746398265761005775),(1024,1153045214564941905),(1025,83572682702980),(1038,572010485164728352),(1042,1148557009375502556),(1043,309519165997544756919897989124),(1054,1031430430090764457),(1058,9408852908469007302810),(1059,711649014467035166),(1071,1148550411835678901),(1072,4685909891720273322016),(1073,114905475432480),(1074,56631627399206),(1075,1080944183911415920),(1076,1040449724912705683),(1077,8523364151435908554902),(1078,1139543210634780829),(1079,9445881518899099844731),(1080,138554573168781),(1081,1013428127148531847),(1082,1148557008569901229),(1083,1148557009375518910),(1084,1031445275377049801),(1085,1031441426146336915),(1086,990910129817165977),(1089,4612208489316181753924),(1090,963850593599782998),(1104,98965845491844),(1117,1035908187637710950),(1129,70125667467947571225632921),(1130,1008886589873487968),(1132,9408979016955826020533),(1134,4949474988140540958171541778694204),(1135,9335065929974743187652),(1136,1139534415078695046),(1137,1148557009039925461),(1138,604183655728324849371693858953),(1139,117110136520868),(1140,563017031214735420),(1142,76171218997795045942567068),(1143,9408893443614701092999),(1144,527417167196472924055941169220),(1145,77380587633871627382128813),(1146,972885831676248197),(1147,633901773896676373164203933900),(1148,1153061706366836926),(1149,77380587588826834210062549),(1203,8818336396986193051784),(1204,463922444504809545),(1205,69825297104955),(1206,99517413433477),(1207,103366241099909),(1208,69827377741886),(1209,69827377741855),(1210,51682885672982),(1211,95118830051482),(1212,4612208495363965493316),(1213,1148546560793501868),(1214,69825297276990),(1215,9408852908468805959873),(1216,6678284360167790911561),(1217,9408812373322977894598),(1218,463922444504735766),(1219,69827377766431),(1220,131401304367238),(1221,42374254129622143326086140134291800236),(1222,572024230469492798),(1223,1153061708313116883),(1224,1139531666501050578),(1225,139102919524565),(1226,563007134804648013),(1227,9445881522748330311893),(1228,50583374045204),(1229,9408839395470833500310),(1230,1148536116774953113),(1231,572025879938170940),(1232,689133764974657566),(1233,67103352923391505353351318),(1234,47834460635167),(1235,135802303979698),(1236,9002984002601856082053),(1237,1067452076055724132),(1238,9445872512251077689564),(1239,1053948428495978655),(1240,495453140528439366),(1241,977380085454241864),(1242,9408979022452780179644),(1243,7674552683927042113669),(1244,9408708759741464232078),(1245,591793676422915206169507430536),(1246,9408979020803512697013),(1247,8117382627536097214548),(1248,1148557007965921461),(1249,9408852909568586088641),(1250,9408979012007419617453),(1251,8560081976655523029127),(1252,977365238222061640),(1253,65288635762665729982890014),(1254,508967237945262128),(1255,977365238222078024),(1256,4280113054992770301988),(1257,128105990357064),(1258,977386682524008520),(1259,73753182891143743537709225),(1260,74357498236005668642955430),(1261,8523368657784919367830),(1262,69827377872990),(1263,990910129817288885),(1264,968384434159108228),(1265,73752777004220180550230217),(1266,977386682524106824),(1267,9371923354684687646792),(1268,69827377872958),(1269,9445881522748867313852),(1270,990910679573217461),(1271,6863004042621361627236),(1272,8191327264457543114887),(1273,1031445275242733721),(1274,9408979022453115945148),(1275,68725651431484),(1276,1053948428160475305),(1277,990910679573176521),(1278,1153054008711545001),(1279,76473782561661419192287373),(1280,8006589573650897764380),(1281,9335178535359059820653),(1282,60480052568102),(1283,16980549716),(1284,137997232881726),(1285,2150158270771006118241827568320546),(1286,1148550412171165868),(1287,9408979020804787806397),(1288,134153036538003),(1289,103366241132713),(1290,9445872513898734166197),(1291,1153061705292841119),(1292,9076901584935490994326),(1293,1098999269854732501),(1294,8560185559446818193543),(1295,9408852893621573304462),(1296,9408924951217557463185),(1297,631425893227580086235621040293),(1298,1153060607526084765),(1299,633901773675270397285614624942),(1300,8560262140434176327816),(1301,1053947328648847525),(1302,9445872508950931939516),(1303,8449622216635707965641),(1304,972894631259349149),(1305,131956697399401),(1306,1134990675491397717),(1307,8892375584755768656008),(1308,1031443076219551945),(1309,4280113056093489889316),(1310,70730610069669692843434119),(1311,8302007728899599098006),(1312,69825297342526),(1313,9335052421375286984858),(1314,77380587521269540660576461),(1315,572019281996005438),(1316,1040442026653720711),(1317,72846562326919316090921136),(1318,572019281996062790),(1319,8560158544446727987336),(1320,1153054008711561385),(1321,572008835561537558),(1322,77380144857947019029061768),(1323,8892235973167320187016),(1324,1153060605781213341),(1325,609139345669368572183893950536),(1326,287234733948715501341150314518),(1327,74357940935342691024781490),(1328,73753367372096930460377261),(1329,8560320698775009566884),(1330,9445872495206566863053),(1331,2271904730338006202848682145497134),(1332,9445881522749001547998),(1333,4685981954811332124701),(1334,9408979023553499766974),(1335,5111771407403575510474127448834244),(1336,9445872508951535780027),(1337,1139539361270243502),(1338,9482765981703577444516),(1339,1148555906575147164),(1340,4538421519069932724260),(1341,572010484829143110),(1342,1139531116677685405),(1343,1085494515534733448),(1344,76473561146694288360972484),(1345,9335097462319832735908),(1346,76473634987712128721838227),(1347,138001528119390),(1348,51682885673030),(1349,572025879938302044),(1350,1026930679088848965),(1351,508960090381426720),(1352,9445818464106941382829),(1353,140204578291884),(1354,9445786914166779666589),(1355,508960090515308561),(1356,50781046352487109069176966),(1357,1067421839351775324),(1358,5192920853161189796119410466226348),(1359,58337681351856129391362140),(1360,8855464086055177527368),(1361,74357940935341591244529842),(1362,1026930678283542597),(1363,4612235521359306440781),(1364,1026937276696404133),(1365,8634116660276118233255),(1366,869299194304995473),(1367,9076770979996407218326),(1368,436899746289025041),(1369,1013420428419604630),(1370,4538421519069932724292),(1371,1053948428361834670),(1372,1053946228801650845),(1373,864795044452089884),(1374,563000536661000252),(1375,436899747228942367),(1376,900799097895395409),(1377,990895282651799685),(1378,9335097462319832473764),(1379,69825297104947),(1380,4280081520999218651204),(1381,4280081520999218257940),(1382,106115624206397),(1383,436900846605959197),(1384,572010484829167686),(1385,7121298999746523095205),(1386,9445881522749001547966),(1387,8560320698775009263749),(1388,4612235521361185644636),(1389,563017031214735452),(1390,168),(1391,7748434239113395355795),(1392,9408947493956987871391),(1393,4868332964281059952613237246247048),(1394,113260906021007),(1395,10268770327),(1396,8892267485169498333326),(1397,1139529467276443805),(1398,436900847075713053),(1399,508960090515644448),(1400,118760746066073),(1401,67102393467510340742430790),(1402,76171329511625752231428252),(1403,8892362086054467592393),(1404,1098997070764351684),(1405,9445818464106941358256),(1406,1026918033095172228),(1407,74357129233561402807320662),(1408,495453140528291910),(1409,4058752127208035762198),(1410,9445786914167719370897),(1411,1031427681311695017),(1412,9445881512300083904657),(1413,72846082639502610793832584),(1414,468429892288651341),(1415,572024230469492830),(1416,9408915966561176993964),(1417,74357239914028594649227462),(1418,9076811514592278274246),(1419,9408893443612687720629),(1420,869298644079460476),(1421,1053948428361777309),(1422,454910297112084500),(1423,8412616123095850827796),(1424,68726255427661),(1425,4686036008453026578461),(1426,572025877857533981),(1427,12147204133),(1428,1144046262788087982),(1429,2576140873485644109582156943425570),(1430,3837386689776091471910),(1431,118760477499525),(1432,9003056070092773687460),(1433,972869339001831559),(1434,77380587620358628872519861),(1435,9002983985007522160773),(1436,69827377684511),(1437,307042076661112988414421516332),(1438,9445746396616225038537),(1439,9445818461905300717727),(1440,9445818456959444779215),(1441,9445818456959042117839),(1442,118760745934981),(1443,1035937877538299975),(1444,1153045214430691409),(1445,7121289985947379671134),(1446,37783212016546201601605668),(1447,9076843046387410083975),(1448,9372081014208897974367),(1449,74357719596934549868830855),(1450,4169432575156343152648),(1451,1153027620231045287),(1452,9445786914167115210897),(1453,1085496166010273969),(1454,118757524643973),(1455,68725181653069),(1456,463926292795432998),(1457,69827377725500),(1458,3837386685926659637270),(1459,563007134804353069),(1460,75564874335441879278280861),(1461,103366240837765),(1462,562997787881611284),(1463,105014636109975),(1464,8634035592734449189021),(1465,8855473099851636269140),(1466,463918595878494230),(1467,4169450606599229276177),(1468,572025879736934494),(1469,636364051456599911014633447560),(1470,572004987136368662),(1471,77380661366797577248817318),(1472,124807187701924),(1473,990898033041580186),(1474,572025879535558743),(1475,7785431306752970793092),(1476,15235195044),(1477,968391031027835033),(1478,9445800442560801079501),(1479,77380144857962415681773744),(1480,8781695141207319584934),(1481,9408852906269715513494),(1482,508966136420106257),(1483,1080950779504418839),(1484,4058752127208035786790),(1485,8191210148874180280465),(1486,77380661380311127124476073),(1487,125906229543045),(1488,76473782561672966145056988),(1489,851250156950691869),(1490,9408852906269715611798),(1491,117658348609669),(1492,4685981960860727042096),(1493,9408965512753543889007),(1494,1035933473250549831),(1495,468430992873930790),(1496,42041784819391696973237511897744130128),(1497,58337644480900823851704405),(1498,9408924973760431792305),(1499,7859218307238809895077),(1500,7969952817076222886035),(1501,9445786914166779773087),(1502,684626315781480521),(1503,1135039063399170237),(1504,1139539361538744494),(1505,1135011022027219100),(1506,9076870068535266418886),(1507,9002984002601855557765),(1508,9002984002601855688837),(1509,1112507869511753861),(1510,77380661402831873436532908),(1511,42540468488704677714836320578067284070),(1512,1134993975838171159),(1513,1153054008711487661),(1514,633902378211967181993612247199),(1515,9298185943824139460677),(1516,7896021713497137275014),(1517,125355601207437),(1518,16577429685),(1519,972894631594852533),(1520,563003286043746333),(1521,508967237945434150),(1522,633902378470275642222282490014),(1523,982952804159415149939935854596),(1524,959366238378991749),(1525,131956697628777),(1526,1144046262049292393),(1527,1144039663100477545),(1528,1026930676807311390),(1529,131956697792617),(1530,1135039062794535017),(1531,1080989269122424916),(1532,131956831232101),(1533,16913301621),(1534,77380144799411771899838671),(1535,959382732328190084),(1536,633902378470248625024578281678),(1537,15302295669),(1538,125357748813929),(1539,1135032463845720169),(1540,51682885672991),(1541,69824827531295),(1542,633902378027486234306999091369),(1543,4949452701287430391396619166228550),(1544,131400163344446),(1545,8412706192895818137757),(1546,4612172464368527310884),(1547,4169432588350818648072),(1548,508960089911697440),(1549,604183655912882370899107586198),(1550,56826191711672146827321412),(1551,1080994217999302821),(1552,1080994217999442085),(1553,77078356138430072930951349),(1554,9445881522749001416894),(1555,134153036587189),(1556,106115489988671),(1557,69825498669118),(1558,123314603042287727034376258),(1559,4685896383670841393178),(1560,4169459613798752714829),(1561,9261373529272213880982),(1562,77078245219249011094184093),(1563,74357719601440902503653577),(1564,62129588469808),(1565,968371787091099795),(1566,968373436358566035),(1567,8117526774614171492486),(1568,522470889196527684),(1569,572010485097168925),(1570,572010485097603104),(1571,9445777906967457898660),(1572,797199263834407016),(1573,9445872510600199241915),(1574,1148557007630377119),(1575,887303695062114436),(1576,572017632325648415),(1577,69826371133471),(1578,3837386685927331012676),(1579,77380587633871627382005948),(1580,9408812373322977894601),(1581,9335025395928628043977),(1582,119860593524928),(1583,508960090515800137),(1584,1144034165945630846),(1585,7674750854955835465861),(1586,1067415241476603984),(1587,633901773896662859063968047278),(1588,6494033123002691993736),(1589,123314344747336099095494722),(1590,4169450606599095320655),(1591,4685981960860727042128),(1592,486445941139210276),(1593,77380661420849021799112919),(1594,9445881514501254660255),(1595,138546250604604),(1596,572025879736918076),(1597,125357748953229),(1598,564567156693471051244407005341),(1599,68727262240860),(1600,1098999269787607241),(1601,549502932790951995),(1602,7969961827575153287318),(1603,563013731270221853),(1604,9408965508355497582782),(1605,7969952822025367494789),(1606,69827176046639),(1607,9335065933273747882177),(1608,69825296998447),(1609,9408979022453853921468),(1610,307042983687519092713074475052),(1611,8523395679932775022793),(1612,9076798001594171465878),(1613,9408979023553701462238),(1614,522476387627212836),(1615,9408979020803647135934),(1616,1139542110049312935),(1617,563013731270139949),(1618,8634058124478226407589),(1619,1004420927289540638),(1620,869298644079050780),(1621,77380661380308928101482672),(1622,4280131071041889673284),(1623,4280113054993441464356),(1624,75564874335441879278280851),(1625,5132046387553528812586804496818321),(1626,990891432280555627),(1627,141304359002224),(1628,141295700902000),(1629,35062686146509022329151556),(1630,631425591586592153365460287678),(1631,9408924972110828986569),(1632,1098999269787607236),(1633,72846340826363998915141768),(1634,42374132388109497791028127430919815206),(1635,77380587588826833874288797),(1636,4612172464368527114300),(1637,3837359659931050491912),(1638,108312969494662),(1639,1026940575633997924),(1640,9408979023553500029150),(1641,572025878662856735),(1642,105011884277854),(1643,75566940623003356736667826),(1644,522476387627212868),(1645,69826370846779),(1646,623995532539951399431013286044),(1647,9445872497405053149372),(1648,70730204196258027646017668),(1649,4058752127208774099017),(1650,77078097884006443927437471),(1651,572024230469419087),(1652,12064648055249806393410),(1653,563003286044188704),(1654,77078097884011393944461478),(1655,1148557009375109293),(1656,981902380337037398),(1657,626471413061316077540284399773),(1658,77078097884013042943402156),(1659,14905473675745324285998),(1660,117110606307506),(1661,1040453574143418569),(1662,70126220906306276918108296),(1663,72846304000439192561197192),(1664,73752887684684622807498884),(1665,4058752127208975425609),(1666,9445872508950931742893),(1667,314474553190467105579088912466),(1668,9408979018054733668509),(1669,9372080983420290474079),(1670,9371914347487110922366),(1671,9076798001593164415123),(1672,887266306096152584),(1673,604180029024783552627727712264),(1674,572010485164277791),(1675,42706601574531431297528753880128757886),(1676,563003286043754525),(1677,4949487368146208612756414021615816),(1678,122408425186410819356295234),(1679,119688342092277903713206338),(1680,4612194982366664065072),(1681,121502545199136),(1682,77078245480477032680317118),(1683,8855446076609772716231),(1684,436900845800652817),(1685,1153056760309465214),(1686,138005085331620),(1687,118761685459091),(1688,9003056068991047344292),(1689,103912372674652),(1690,37783101295547713162223684),(1691,307042983687519092713074475045),(1692,1080983771162443888),(1693,968391031363379333),(1694,70125667467949770584162437),(1695,574473094970082794893887996036),(1696,9445881516148374446239),(1697,8560262142083443769477),(1698,574473094970082798742581878982),(1699,633902378359595187678180262094),(1700,8523395679932774531204),(1701,9445881522748665798861),(1702,77380661420849022000029855),(1703,2542589881028004546594434104494955035758755972),(1704,135806062133429),(1705,4612154448320548937801),(1706,9076798003793396162695),(1707,35062686146509021792247844),(1708,123709353566344),(1709,468430992672694351),(1710,896273505820680260),(1711,14462814868921438027822),(1712,628949709663018185280123895840),(1713,436893149621911583),(1714,8633945525690375291025),(1715,1148538315999994054),(1716,77078097884011393944461510),(1717,604183656060510382628976263300),(1718,122608969900183),(1719,981886983952621719),(1720,83019436843093),(1721,4685981958111477874719),(1722,62871669684270893469147278),(1723,67102983763327300746215558),(1724,75564874335441879278264467),(1725,140754468479144),(1726,41709416993031256527490339160452407428),(1727,495453140528439343),(1728,139103321989301),(1729,1139534415280120004),(1730,3800466176181677580310),(1731,9408830375624912994428),(1732,436896998315253782),(1733,37783101295547712356819004),(1734,3837377677628094857224),(1735,6087988553658181394524),(1736,118761685508249),(1737,77380144830940816776732848),(1738,436899746758762513),(1739,623991300930566753027177062422),(1740,9445872506202488479932),(1741,126457260343401),(1742,77380144848956865694474416),(1743,14496768135),(1744,454914145604149268),(1745,4280153591239049781284),(1746,9445818456959444779209),(1747,9445818456959444771017),(1748,9445786914167585153179),(1749,75566940623003906559590578),(1750,118758598451333),(1751,563003284634443793),(1752,1098986623591686278),(1753,4169401057655868620831),(1754,990910679573143685),(1755,9445881516149314142367),(1756,9445881516150320775343),(1757,8818543570815791915158),(1758,77380661294717441678762134),(1760,508960090515300369),(1761,1139528917520589001),(1762,118211795427463),(1763,8302025742199402438809),(1764,47834460635158),(1765,436899747228540957),(1766,9408979023553700946079),(1767,125906699329705),(1768,9445881521099398504670),(1769,9408911461862038323398),(1770,4340930889534816103749241990791265),(1771,8781695141208057897161),(1772,1144031959606616095),(1773,609138438975003871658112262309),(1774,9445881514501254799550),(1775,589329584920792348176835461254),(1776,77380144857966262831538351),(1777,118758330015877),(1778,8191327264457945718919),(1779,125906229469331),(1780,9335178530960543547549),(1781,8523368657784919343254),(1782,9445872506202152771741),(1783,972888031773270166),(1784,2576128490155799620174094440693794),(1785,887308094182588581),(1786,110512261243030),(1787,1144031963700273247),(1788,1139534415280120018),(1789,77380144848956864486310063),(1790,9076770979996205965462),(1791,633902378027517763353822347440),(1792,92919001432209),(1793,1098997070630109389),(1794,9408879927867479834831),(1795,1013428677710028996),(1796,9076798002144061571207),(1797,8302007728900203028615),(1798,8191327264457945768071),(1799,74357129229057803179778183),(1800,76473561187228334476247204),(1801,74356907868128918665224327),(1802,73753182904656193365123273),(1803,572025879736934462),(1804,1139528917520195737),(1805,968384431072133255),(1806,572025879736934431),(1807,972870438513459335),(1808,118211795427478),(1809,8633945524590058242207),(1810,77380144848956864553558185),(1813,1139516271526060060),(1814,9335137998564367016093),(1815,968373436022988947),(1816,4612208489316181639228),(1817,8560329674634894049415),(1818,4990042282019735149658621567631494),(1820,119860593524888),(1821,8634089656273023344775),(1822,131956831232073),(1823,1053947328850149548),(1824,633901773896676369865131942062),(1825,9482775003740601294877),(1826,117111478493320),(1827,117111478624409),(1828,436900846270406673),(1829,436900845800644625),(1830,8265105231900637839505),(1831,131957436235919),(1832,12027736547755672788998),(1834,463918596079820822),(1835,109407715909654),(1841,4612194982366664163364),(1843,7859258841835083341957),(1844,631424986976139899957829845014),(1845,72846562344937564032016560),(1846,436900846605951005),(1847,572010485164269597),(1848,572010484694507549),(1851,134154580041892),(1852,42540427933790804778689814218281549996),(1857,125908511531209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212442f814f1ac1 0xa1414389091052 0x143c494885e9ac3 0x29fc4194dbf9bb2) (w 0x20d44168ab7130a 0x2f866df8be1050a 0x132c42f8b6310b9 0x9bc5f0881b10ae)) (q (w 0x1b6c66b4be1850a 0x256c58c885f14fe 0x2f846b046db850e 0x16cc6be86db17c3) (w 0x1b4c131821d01be 0xa14143826f08fa 0x353c11e815f01aa 0x8f609f848901e2))) (q (q (w 0x24b44a88dbf1309 0x35842f18be110b6 0x12c2d98dd5138e 0x8f421782db01c6) (w 0x122409f8d4f02be 0xa14143826f08fa 0x261211ec0f101aa 0x2424494894d1bee)) (q (w 0xafc15c89f90e72 0x12c02681a30b86 0x1adc4dd821d01c6 0x9145c486ab0d62) (w 0x3c411e8de702d6 0x122409f86d301aa 0xa1413b828708fa 0x98e0ab821c847b)))) (q (q (q (w 0x379c0b582450d6e 0xa14143813f0da6 0x8e413145b3847a 0x4fc36982450d6e) (w 0x3ca131c285050e 0x13f4226842f11ca 0x1b4c1be83870612 0x1b6e14282870912)) (q (w 0x45c1bd84a51ad5 0x3ca4ddc42f0eda 0x1b4c4dd4be1847a 0x1b4c472821c9377) (w 0x7fe18481fe91cb 0x1ae266bc65b0839 0x1fba396c7310e5a 0x1cc62b183ef07e2))) (q (q (w 0x1cc44868aa10e09 0x18246d14aa197f6 0x20c465488371066 0x20ce1438bfb050a) (w 0x1fac3f88e630fdd 0xa1c41981530fd2 0x9bc3ab8cd71542 0x15246dd47eb850e)) (q (w 0x1fac550c74b0d0a 0xb2425983ab073e 0x305c4864d4f86ee 0x20cc2658e4317ea) (w 0x2a843ab87eb19ae 0x113416f83a7073a 0x7fc1bb83391a9e 0x26ec08889af0592))))) (q (q (q (q (w 0x17c472842f0eda 0x14c0cf819100e2 0x1b6c55b89f917c2 0x8f42d9826302be) (w 0xa0c1438277050a 0x11f4244813f0da6 0x26bc0a88846847b 0x12cc16087e10e62)) (q (w 0x6ac61f87bb00e2 0x8e435b8489138e 0x8fc0b186d30486 0x1d02131c2130376) (w 0x8145a945b38cb6 0x1b6e07982c101de 0x98c0cf85ef1c46 0x4fc0dd82130e5e))) (q (q (w 0x1aac6e7847d0912 0x1b4c12182390d6a 0x98e11e823f02c6 0x143c07980e310ad) (w 0xfbc22684b30ab6 0x1e544ab830900be 0x6fc1be89091252 0x373c244813f04c6)) (q (w 0x90c11b82390d6e 0x1b4c11e823f02c6 0x18245ca426388fa 0x1fae66a82c08e63) (w 0x256c4af86df0a1a 0x24a44fe87510e96 0x98c115847d047a 0x2ba433f81aa9067)))) (q (q (q (w 0x25c46cb4b5380e2 0x2f86160829d1a2e 0x25c442d824b0fe1 0xc2422684b31a2e) (w 0x90c35b8dcf0912 0x1d2c6fb87510da6 0x8ac160829d08fa 0x3cc06a8be08497)) (q (w 0x92c1bc805f14fe 0xb04397820316a6 0x1b4c12182390912 0x1d2c6fb87510456) (w 0x8dc0df813f08fa 0x8ac4198e230486 0x1b4c11f816304c6 0x8f413189fd047a))) (q (q (w 0x14841528a52847b 0x1242e1424b81b6 0x1d2c2f7865b0412 0x98e161824b127a) (w 0xb2c3a886db0bdd 0x24f429089711276 0x213c131829d12f6 0x17c0c189c71c46)) (q (w 0x58c46a89f9037e 0x1aac35a8239046e 0x1b4c6e78243047e 0x248c2448937027e) (w 0x68a131c23d08fa 0x29e447446db8306 0x217c49c86090e5f 0x17144988b39127a)))))) (q (q (q (q (q (w 0x68c0d5815f02d6 0x26ea419c6bd126e 0x3c402f88d51bce 0x2ebc49849bb8912) (w 0x24cc6f385d1062a 0x5f40c1818511aa 0x4fc42789bb1066 0x11f449184891202)) (q (w 0x27e455b828504de 0xa1c49d893704ee 0x3ca419c23d04c6 0x8e406f88e70322) (w 0x24e24ddc18311aa 0xf741f986071542 0xc542be83490b1a 0x19443ab4a799246))) (q (q (w 0x29e4499841d19ae 0x175c0ff83770672 0x24c4088815f033e 0x10bc6f3876d11ce) (w 0x17c3f388d50472 0x1b4c02980f100e2 0xa1423e84891202 0xb24143893b0d7a)) (q (w 0x9dc4fc8283135e 0x98c55b88331376 0x44609f823d126e 0x38c0ffc0df11a9) (w 0x20cc08880f304c7 0x2392088c13f047a 0xa1c09f81ab138e 0x3f211ec16b050a)))) (q (q (q (w 0x1dc2de48338336 0x20cc0b581ab047a 0x1b6c0df423d8222 0x8741c3805f13f2) (w 0xa1435b823919ba 0x914141828704ee 0x44409f86d3047e 0x4440c880fc843b)) (q (w 0x367c16b46db843a 0x90c35b82390896 0x4fe088813f0da6 0x4fc11e819f01f9) (w 0x4fe088821d0db6 0x8763ea81531035 0x8740a781510fa5 0x170c3008b10843b))) (q (q (w 0x8943f1423d8daa 0x1b6e1f783f51212 0x23961fa83f11215 0x4400780130fc1) (w 0x1fe42b949bb8fda 0x29e6261855a8ff3 0x2a8606b80dd0ec1 0x2c4620484ed0ae9)) (q (w 0x7a60f481f10cdd 0x2cea5a9c47911bd 0x2cee335866f038e 0x4cc10181df1c7d) (w 0x4c60a281430262 0x11ba5d7cde70b79 0x282a5f0c03f0086 0x163c2c683950c1a))))) (q (q (q (q (w 0xca458a4cd5800e 0x14745054b158db2 0x113268bc0070a2e 0x15726a7c69f0d66) (w 0x2caa6b0c561071e 0x1c0044b2b800e 0xa5600382948013 0x1daa3b3c0070ecd)) (q (w 0x1c3c5476b800e 0x1e36003878c8f17 0x1d923c4c0070f11 0x1c0d84765800e) (w 0x2f9e0038be68363 0x282a12cc00704b1 0x1c1b34a0b800e 0x1e0038df086cf))) (q (q (w 0x1ec26b5c3df1415 0x177461b47a38f46 0x24341f887f08f63 0x35f61f7866e986f) (w 0x4c007801111a9 0x10143404d97926e 0xa541ba4dbb8c46 0x13d42718e389b7f)) (q (w 0xf7c18883429bab 0x2dac11c88029bb3 0x2c6c1654df18482 0x38a61e187fa9c4f) (w 0x38de24f83d51c71 0x1d1c4098c231c51 0x127c71c4e29850e 0x1b545368c250cb2)))) (q (q (q (w 0x324c4e083ab0e8e 0x309271fc2870d9a 0xeac3a38a6d1c6e 0xa1c3668c931382) (w 0x390e1f782f09c6f 0xb0c40a86071891 0x1b3464987470c6a 0x38a440a85cd050e)) (q (w 0x1fd2624ce3f101e 0x201c2b88aed95da 0x202c3fb80db12ea 0x127c71c85350a8e) (w 0x2024624873d0a06 0x12cc3a38e370dae 0x1b3464989c10756 0x1d1c1654c49850e))) (q (q (w 0xa1c3668c9303ae 0x31264098c4912f6 0x337a714c14f0fed 0x1bac27c4cdf874a) (w 0x29b271bc7150e32 0x168440646498c92 0x1ad435186070c12 0x6ac01481a49c7f)) (q (w 0x20545de88049ca7 0x78c0f08134977b 0x396e555841c9cb3 0x32e06584ad0231) (w 0x12b60738be101e9 0x13563c287af09a9 0x1ebe6a4833b08dd 0x19411280810165))))))) (q (q (q (q (q (q (w 0x1c941db866a8103 0xc4422b4e5d8c7a 0xcd42df4e5f8a3a 0x398e36c81871cc3) (w 0x1e9a732c0bf0ec1 0x34aa739c50b0a0a 0x31860078c610dae 0x34406782e11b7d)) (q (w 0x108435e8b6d0876 0xc1a73ac3170622 0x12242234e7b965e 0x113273fc2fd1cfb) (w 0x62c2e14e818da6 0x255c11588949d0b 0x256a744c5d91d0f 0x17fc25984c30e32))) (q (q (w 0x1b3c2ee8e149d17 0x25c270ac6030bfe 0x8bc4ab4e8d8a1a 0x10c19c4e8f8fda) (w 0x357616f8d5c9d23 0x38e2749c5db0b75 0xe1c1c1837d090e 0x225409f88129d2b)) (q (w 0x8fa74ac8b11d2a 0x3a5e44a88131066 0x90c6d886b717bd 0x376a74cc6d31b3e) (w 0x376e3018601033a 0x3a6e2dd804f0b71 0x112c6668ddb0b2a 0x90c35586b70472)))) (q (q (q (w 0x180c30081b7047e 0x180474d45958da6 0x3a5474b4e9d8c06 0x38e274ac8b10572) (w 0xdf4021804d01f6 0x225274bc3870706 0x3a5c2e18e9f832e 0x3a5e74e86030c02)) (q (w 0x10c02680f30921 0x3a7c2e18355066a 0x180c3008e9d1d2e 0x24dc40083428923) (w 0xb944c084b30986 0x1b443668ccf12b6 0xce423184610d72 0xdf430283551212))) (q (q (w 0x171430183870706 0x2d241a14461861e 0x260425984c3126e 0x333c17286cd12b6) (w 0xe0c1be83870da2 0x204a400c30f1212 0x24a46e480d501f6 0x171440083590652)) (q (w 0x65c0c54359861e 0x6ec30083590b86 0x63c11f41978c06 0x65c2dd83598316) (w 0xaf430181bb0c02 0x22c474a891b0572 0x16ec23085c2832f 0x65c1ac86030c02))))) (q (q (q (q (w 0x1244121891b0376 0x22c415c82bd1d2a 0x1e9c3ce831e832f 0xae44d3819686b3) (w 0x376c0bc41979162 0x1ea42c2823f036e 0x145c34c8aa70f4e 0x169447585f50842)) (q (w 0x1b0439383c10016 0x383a230c9710dbe 0x11846788491866a 0x1c7c4b882b70a06) (w 0xe0c1be81bd0376 0x2252230c29d070e 0x180419a85c3030e 0x302449447a98c06))) (q (q (w 0xabc28188570f52 0x246c230895f1a56 0x22c435b82311d2a 0xae4351871512b6) (w 0x1aac2ff82bd0c0a 0x11a47424461832e 0x8fc07980fd1bb6 0x2dac30181bb0c02)) (q (w 0xe0c1c38e3888d3 0x11a471c47a986fa 0x1aac1c3838306fa 0x8e423087950572) (w 0xce2400c8b1032e 0x62c2dd85c306aa 0x204c11f80fd1bb6 0x11843ca8b6b1002)))) (q (q (q (w 0x22c40cb86ab0472 0x180c1c181bb0c02 0x143469541978572 0x122c6cb89750a06) (w 0xe0c1be8e551212 0x5a444a4461870e 0x5ac44a4801847e 0x26044a186d10b42)) (q (w 0xae474586030bfe 0x1c524d3c909057a 0x2d262ff86050d9a 0x246c6cb8307134d) (w 0xdf423e84810906 0x256c40083870706 0x269e15e82b91692 0x215a6e4c9ef1129))) (q (q (w 0x376e15785031812 0x1b7c34c857d1b91 0x372635e81bd0376 0x37244af8ddb1a55) (w 0x90c118823f0842 0x24a40cb894d1aa2 0xaf45a4895b134e 0x44444a4d2b8572)) (q (w 0x446695891b090e 0xe2636f850d0711 0x5e4230819b15cd 0x1b4c368891b047e) (w 0x269c49481110d36 0x65c4a68801036e 0x5e2088c2bd0572 0x6dc11f80fd0336)))))) (q (q (q (q (q (w 0x65e15c81111002 0x3dc12180c70f29 0x20040cb86d11b3e 0x44645882b90222) (w 0x38e20cbc5cd1d0d 0xdf41c183870222 0xbec36785988223 0x158a0dbc6030bfe)) (q (w 0x20d415cc153098a 0xe1c1be83831b2e 0xa1445844619236 0xb141c3837d09fe) (w 0x269e3088a0a9003 0x365a573ce6706ad 0x26ec105874d16ee 0xdf41c383830452))) (q (q (w 0x8ac4ab8609032e 0xfd42304d2b912a 0xe0c1be8d97027e 0x20cc4734461870e) (w 0x25d44c2891b1392 0x154429c885701b6 0x140c38e892908c2 0x1cf434d86ab0dae)) (q (w 0x8a44dd8d2b0e72 0x255c1be83870706 0x180408888950456 0x2d22230c8b10c0a) (w 0x6ec4ad8b190e8e 0x20cc2308e389067 0xe1c1c1837d1162 0x22c40b5824488c3)))) (q (q (q (w 0x250c39c869b0d56 0x22c2695c6050c02 0x130c48d8d51827e 0xdf41c18d970ab6) (w 0x2f744584dc9870e 0x18046e485030e82 0x1d346cb83f50c0a 0xe1c1c189bb1a56)) (q (w 0x120c07e4dc986fa 0xafc6e48e389bb7 0xe1c1c182291a56 0x2254115895706fa) (w 0x22c2230c4610222 0x2732230c4611066 0x34ae3a98d9707ea 0x122c162870f0af1))) (q (q (w 0xfd41f989371212 0x22c2387c9cd07ba 0x82c38787151632 0x4442ff81bb0c0a) (w 0xe1c1c182291376 0x255c4ad863706fa 0x11844af88950456 0x26ec1058d2b1026)) (q (w 0xdf41c383830452 0x255c230895f0c6e 0x1c3e4ad88950456 0x17ac0db88010ae9) (w 0xf741fa8943126e 0x2ea44e685030c12 0x1b7c37b8637161e 0x255c230895f032e))))) (q (q (q (q (w 0xe0c11489bb0456 0x44444a837d070e 0x27320cbc70f0416 0x82c0cb890907e6) (w 0xe1c1c182291376 0x8ac4ab863706fa 0x65e230895f112a 0x27341f982671211)) (q (w 0xe1c1c189bb0eae 0x255c37b863706fa 0x8ac114820b12be 0x65c3878461112a) (w 0xe1c1c1837d1c72 0x6de36a8738832f 0x1186355869b0489 0x6f436d83f11d1d))) (q (q (w 0x2c645a446db9212 0x1662387c95b0376 0x1162400c59b1be6 0x1b54536481381ae) (w 0x1d043a6854a9377 0x92c4af86d50e72 0xe0c3008605026e 0x246a5a4c451070e)) (q (w 0xce40c58a891c8e 0x16ec74e8503061e 0x181436a87411ba6 0x180c1c181bb0c02) (w 0x140c5794ba988a2 0x2b9448d8a890842 0xce40c582291c8e 0x16ec2dc8e9d061e)))) (q (q (q (w 0x2d2442b84510376 0x253430083830c06 0x2a263d48111032e 0x2bce02680490291) (w 0x1e54695c0df01ed 0x2bcc19c848b168a 0x11c0a44dc98706 0x63c2304e678096)) (q (w 0x4440dd8e670316 0x4fc1ab4e679162 0x246c70a84891796 0x372419c8d9715a2) (w 0x399c20e830f15e6 0xe1c5a4885708a2 0x257c300837d0706 0x25343d488b11752))) (q (q (w 0x2a243558111032e 0x2d1469582d895e7 0x122c2a48af29753 0x1b5436c89291752) (w 0xe0c30085bb1bbe 0x65c4a68603070e 0x2a2449445498f52 0x25342a485b70652)) (q (w 0x140407d45b7832e 0x62c11481950142 0x15242db833901ca 0x1ea408883830376) (w 0x28405580f2832b 0x4441c181bb0292 0x118c07b40ab8f52 0x2ae3d480e50156)))))))) (q (q (q (q (q (q (q (w 0x2ac19c83551751 0x2ae3d48383032a 0x25340888b491251 0x2ae0558857032e) (w 0xafc6b684ff0ae5 0x11a407b8287050a 0xdf42408d2f05b2 0x2ac36c8329070e)) (q (w 0x1ea44588197129a 0xb6407080f2832b 0x250c36885a102ea 0xd0c02982df05ca) (w 0x65449b86db0692 0xc3c30185ff086e 0x242474487a91162 0x65c4a680ab0652))) (q (q (w 0x2d8c0db895e832b 0x12cc1378b19057e 0x246c23e887d0b2a 0x180430288b1032a) (w 0x2ac3d481110376 0x1ea2055c197129a 0x2ac026804301e6 0x170c74f85b88157)) (q (w 0x253430186010223 0x24da0cac0ab032e 0x1c0425984cb1b8e 0x2c6441a86df0d7a) (w 0x90c38e895f04de 0x65435486ab0daa 0x1ea40dd88b10da6 0x2c620cac197129a)))) (q (q (q (w 0x90c0dbc26f1646 0x1c744af88350d82 0x6ec34d86ab0daa 0x118e172894286ab) (w 0x180445883550221 0x2ac0cb894d0c06 0x2cca055c1951236 0x2ac46541118096)) (q (w 0x250c4f7859a8157 0x180c2ff81bd0376 0x65e2158b52832b 0x11a627386cb1435) (w 0x6564a186d10329 0x13fe0e481cd0b19 0x180430286d718e5 0x1ac0b481a88a03))) (q (q (w 0x165603983708a93 0x16522dbc2950f41 0x3745b245958906 0x1dfc3c4431b8636) (w 0x36c4c246db82c2 0x27be072846e8f43 0x286e34d86ab0481 0xcea544c04f1c25)) (q (w 0x18ec5054af3809e 0x2d2636f86fe9667 0x2caa5a9c50d15dd 0x16407e4b65896e) (w 0x2ea66978b5d0f2a 0x20d25e5c2851069 0x14342ad4c738996 0x282a6b6c3ef1a57))))) (q (q (q (q (w 0xcea6e4c60d0c16 0x12dc2ad40498092 0x384e0ca88949bbf 0x2d8a70ac4c31301) (w 0x31ce137828518e6 0x32023dec7650f79 0x126437e4c818d96 0x7145054e678dc2)) (q (w 0x15f417283c49d0b 0x19bc0e3866a9d0f 0x1bf41c7866a9d13 0x6dc41a4e8b8c1e) (w 0xeec1a141b7850a 0x1d4c3874e8f876e 0x1084553470f92b6 0x339a74ac6bd154f))) (q (q (w 0x183c30880071a2e 0x1c0437f8835097e 0x1d54137828512ae 0xa7c15182c90582) (w 0x2ac47585f5053a 0x170a673c6df0d7a 0x121c19c891b06aa 0x18040c580f70916)) (q (w 0x1ea430183830376 0x3cc02185f28317 0x1804243891b06aa 0x16e22f9c7a90c06) (w 0x62c19c85c30332 0xe0c30085f306aa 0x122c07984510c06 0x1ea407b84871236)))) (q (q (q (w 0x35c17382948317 0xc545ba834701ba 0x3a541ba818b129a 0x14c484891b0842) (w 0x3dc079848b090e 0x62e3d488eb0bea 0x1ea20ccc02b088d 0x6dc48d435581ee)) (q (w 0x1ac0b48d59047e 0x62c06f80e30f2a 0x25c439383c10a2e 0x6ec59c8ce710ae) (w 0x1c3c36f86bd0f52 0x39c6d687948317 0x24a424083551a5e 0x2b743d488cb0316))) (q (q (w 0x116a0c5c9371162 0x17d44ba85191cea 0x246c268842111d6 0x20cc24584871212) (w 0x20d450b885701b6 0x2ac3a682cb050a 0x134421d41b78f52 0x250c48d82e50842)) (q (w 0x99c6f38909175e 0x367c07b80ef15ba 0xb2c1428835036e 0x20cc3a686bd142e) (w 0x24dc3d480ab1196 0x22c4228818b12be 0x14043a688ca836f 0x62c4af81b71252)))))) (q (q (q (q (q (w 0x175c709418b926e 0x180473541b78b8a 0x171449b80ab0bfe 0x174c70943558316) (w 0x6dc484835512ae 0x62e458818b0b8a 0x2c3c1aac6910b59 0x1d444ad45018c6e)) (q (w 0x25d406a85ae8be7 0x232c09f891b0e1f 0x15443d488b1112a 0x62c4af850d08a2) (w 0x68c2f1818c926f 0x142c413494d835a 0x116422d86e11cea 0x255c3808705106a))) (q (q (w 0x1d2c137828501aa 0xabc50b82c10b5e 0x114405588eb0bea 0x246c26184210876) (w 0x1af43d48551027e 0x36222fac18b1066 0x17d442b88eb81b6 0x130c4cc843b0046)) (q (w 0x225409f891b0842 0x22c446588330d7a 0x24dc0c585510f52 0x20ce06e87668beb) (w 0x16b249bc1810635 0xb02673c1ef03e6 0x62c05581531796 0x1a1c26185f29797)))) (q (q (q (w 0xfd443e89571236 0x15742b084b307ba 0x2ac2ff86011796 0x215a2f9c18b0f52) (w 0x1b5c3a08545029e 0x31cc41a895f159e 0x11f458c82851236 0x17cc3f68ba90582)) (q (w 0x2ac0dd86010c0a 0x1ea42fa89290316 0x2ea62418dee8be7 0x3da2f9c5f31195) (w 0x31ce3d48bcb8906 0xfc46f384630695 0x1c402f87ed0f2a 0x62c3d4805300d6))) (q (q (w 0x24a4639890901e6 0x4fc48d84638bea 0x36263d4818b0aa2 0x8fc23382bb0e6d) (w 0x1b5c035816901fa 0x39c07082b70f2a 0x17cc44a8d8901ca 0x6f40dd86010c0a)) (q (w 0x232c2fa89290f52 0x57c0d145f39162 0x384e0e686709b13 0x32224e8c2e513a1) (w 0x17d449486010c0a 0xad4302c5f30a06 0x6ec42b851512be 0x39ae2f9818b037a))))) (q (q (q (q (w 0x1ea274ac6c90b35 0x118e458889508c6 0x1ea41c18ba90675 0x11bc23886d91c3e) (w 0x118c48d842b08fa 0x17d449487a9112a 0x4ca231c5f30a06 0x318415d81bd1ade)) (q (w 0x39c07087950a06 0x39ac1c3837d0706 0x215c28a895f0c0a 0x17d4494846301ca) (w 0x387e0c585f30f52 0xf741fa80b90fd9 0x387c41a814f0ac6 0x130c27b889500d6))) (q (q (w 0x28c2a880ab086e 0x256c3a589570376 0x1e542818c610e8e 0xdf41c180e701c2) (w 0x215c28a895f070e 0x394735818b0be6 0x17d449487a908c6 0x111c09784fc8fdb)) (q (w 0x11f407e802b004e 0xaec3a387ed1236 0x14544af8c610c0a 0x35bc42b8e6b0f2a) (w 0x118c07280e701c2 0x17d449485f30a06 0xe1c1c1837d037a 0x9e0c585510f52)))) (q (q (q (w 0x10dc0c585510b5d 0x255a0dec7a9112a 0x242420a85d90d0a 0x22c21c3c07100ee) (w 0x6f46398909036e 0x29e44ad41b7804e 0x215c1ee87510a1e 0x255c06f86850d06)) (q (w 0x6540b485d30f2a 0x6b40c585ff0c02 0x1ea446581ab0096 0x9c2e280ab112a) (w 0x22541c388b1036e 0x17fc1c1837d0c02 0x62c2a887a90156 0x24220cac0270b8a))) (q (q (w 0x5b46eb89430bae 0x1ac72981ad031a 0x39c07088950f2a 0x18040db81951252) (w 0x1ea405586030376 0x232a013c0270b8a 0x62c2a887a91aa2 0x9e013891b112a)) (q (w 0x2ae1e083b70cdd 0x116a0c5c0391cc9 0x16dc728419586b2 0x6ee06e8294836f) (w 0x6f65af860f0ce1 0xdf61758cbb0875 0x115c1c1c3bd13b9 0xa1c71543878a3a))))))) (q (q (q (q (q (q (w 0x118e37186fe8783 0xb1a2dbc66b12a9 0x56c3a045f38416 0x17d60e2867082b7) (w 0x17fe67282891799 0x147436f8aa706e9 0x10341b446018a2e 0xa1460946038bc2)) (q (w 0x1e563cf857e8c0b 0x1e7e17383111b7d 0x1ea614387530595 0x259442d874d142d) (w 0x312440c47ed8f52 0xb1241ac7fd102e 0x36fa42bc717150e 0x225606884bd099e))) (q (q (w 0x15cc1ee834b13c9 0x19aa458c8c30aea 0xdd2465c3b5077a 0x1b9c150490985c2) (w 0x246e14f896a8543 0x1ca2494c09100a1 0x374a4a1c6e704aa 0x255e2ed864d0b02)) (q (w 0xc4418a87a50afd 0x257e2bf869892b7 0x25ae36487110b41 0x39d2484c9090875) (w 0x270449d4a878dc2 0x22ba5afc93d1152 0x20944594bcd996a 0x312645b88ab116a)))) (q (q (q (w 0x10ec22b80230315 0x1e421086c112ea 0x318658c823e8317 0x1e7e17083170f3d) (w 0x230a639c48b1b49 0x24f265ac74f0ea2 0x1d144614cbb8ea6 0x32ec4684ce58e8e)) (q (w 0x35c22d4cbb99ca 0x16043268e9299cb 0x1d3c4594d518daa 0x18dc4af4d6f9152) (w 0x1ab42cc47218e42 0x2256067889492bf 0x29cc36a865b19a1 0x36fe2ed85989b4b))) (q (q (w 0x27044fa8da5118d 0x23426d2c0270d9a 0xb1270fccbb0492 0x5da715c027162e) (w 0x387c45b4e518c52 0x36fe2c08dbe9c3f 0x22b44d588b30d92 0x9c4bd4e539156)) (q (w 0x6fe01381be92f7 0x288a4d7c027135d 0x9c54a4a23804e 0x2a760138a9c952b) (w 0x2ae2140c0270501 0x9c5374ab9804e 0x2ade0138ab694df 0x236258dc0271635))))) (q (q (q (q (w 0x9c59f48d9804e 0x28ae0138a2a967f 0x2f025ddc0271775 0x9c5394bc1804e) (w 0x2f560138bd494e7 0x3a582c0271609 0x9c584400f804e 0x289e0138a269613)) (q (w 0x42112c0270449 0x9c0094011804e 0x23be01388ee8027 0xf82659c0271965) (w 0x9c63343e1804e 0x346e0138d1a98cf 0x2dc267ac02719e9 0x9c58b4b71804e))) (q (q (w 0x185e0138616962f 0x2d6a5acc02716b1 0x9c42f4b5b804e 0x308e0138c2290bf) (w 0x33825dac0271769 0x9c51e4ce1804e 0x35960138d64947b 0x39026d4c0271b51)) (q (w 0x9c4fc4e41804e 0x38ee0138e3a93f3 0x4c2679c02719e5 0x9c7114131804e) (w 0x32960138ca49c47 0x389a4c5c0271315 0x9c72d4e27804e 0x20601380809cb7)))) (q (q (q (w 0x1922555c0271555 0x31cc4594027804e 0x31ce0f6864a8c93 0x220a63fcc7f12b1) (w 0x37c3e64e658d82 0xb240fd8ab69cd7 0x320a749c74d1c56 0x3a4c39e4c838dc6)) (q (w 0x2dd274bcb171d27 0x3f407989e501aa 0x14c1a489e49d3b 0x266274fc0f301ee) (w 0x82c1604ea18986 0x3a9600788a09d47 0x1c1238ec6d10e39 0x3a9e3048c15164e))) (q (q (w 0x19263fe86491549 0x22a44618605105d 0x9d63b282749d53 0x192644e87550c91) (w 0x230a755c2850589 0x39643174b5f96be 0x4d44de871b075e 0x1034201862e9cb3)) (q (w 0x1ba44e2856f0e26 0x3ea4e2c6cd0e8a 0x3962756c48b00e6 0x396614986e90d9a) (w 0x3c00980111175 0x3ac62f283689d5f 0x1e4c38281c902c1 0x2adc16241c98c12)))))) (q (q (q (q (q (w 0x1d341578eaa9d67 0xb141098b189d57 0xb1413b89f89633 0x202c157874d0592) (w 0x3ad63ff88190fee 0x216c49d8eab1071 0x1d343a589389d57 0x3aae75588ce9d6f)) (q (w 0x205c42f8ea71029 0x27f275cc6c10ffe 0x3ae440c4ebb850a 0x3af63a58a509d73) (w 0x1ff275fc77f0391 0x3afc44b4eb99d72 0xbb4175885f1ce6 0x1b0421088991cca))) (q (q (w 0x1b8c3c64ebf80f2 0x1c1438081e70c2a 0x5a411f826f156e 0x16bc06f80e310ce) (w 0xbe44294ec190b2 0x293c4c5817d153a 0x212403b85ed14ae 0x3b043a5822b142e)) (q (w 0x399470a82eb06ea 0x1b042108451086e 0xbe62a880790b0a 0x216c65c8d4112c1) (w 0xc6c4a842f985f2 0x33c0be81850ece 0x8fc1098ca90346 0x38c3e6816918c2)))) (q (q (q (w 0x243403b85af01be 0x39cc3bf81c910b6 0x27c21d82ed05d6 0x1084228843705f2) (w 0x142c2a880790d82 0x266475c8ebf0a0a 0x2c5c3a68e9285f3 0x24e26a0c88d0637)) (q (w 0xabc7494ebf90be 0x3adc75f885f10b2 0xabc3a68b189d27 0x3a9c42d893b0fda) (w 0x1b0417c8d411d26 0x1d2c45942f98a06 0x8ac50b88408fdb 0x1fb63f68b199166))) (q (q (w 0x39cc3bf81c91169 0x1fb421d82ed05d6 0x1e4360842110fe 0x27c42447ed85f2) (w 0x8ac50b884f04ce 0x31b26a0ceb71166 0x18247338525076e 0x24ec133890c98db)) (q (w 0x10ec1758c6d1d27 0x350403c86c1013e 0x1fb417c842110fe 0x2ae404642f99d72) (w 0x77c202840f042e 0xcc1b6823f035a 0x116c3e5830f02d2 0x16bc06a80df01c6))))) (q (q (q (q (w 0x210c2108451086e 0x22042f680770aa2 0x1dfc0e488cd113a 0xbb41758a8d1ce6) (w 0x1b042108e6505be 0x233c75c80790b0a 0x99c04f88bc811b 0xdb646188810842)) (q (w 0x23675c82f9011a 0x17b40d68169116d 0x38c4b187cf0456 0x1dfc07981c901be) (w 0xbac1f48e7300ee 0x1b042108e6505da 0x72644d80790b0a 0x1d541158bd31775))) (q (q (w 0xbe604f890e85db 0x24f444d842104ce 0x217446881c90eff 0x23675c808d12ca) (w 0x3a9c75b8e971d7d 0xc6c49d41c98d82 0xa0c4bd41c98392 0x31b616482cb0fdb)) (q (w 0x2adc6a0c97b0589 0x31b66368213043e 0xb24165828912f5 0x3adc49c822b1d2f) (w 0x3b0604f890a9d7f 0x1b0421086490875 0x22a42108ec10b0a 0x1824552876e8c93)))) (q (q (q (w 0x22a42c282670c92 0x2432324c50f0a06 0x192449d8267013e 0x140c0e4887f0842) (w 0x1dfc75c808d0a1e 0xdb4046850f1d72 0x23675c808d0a1e 0xb3c2b18c191c85)) (q (w 0x7b409182588393 0x6f4382866b1946 0x8c16782f1104e 0x91471f8704837b) (w 0x373c0b586d104de 0x1b44698436d901a 0x20ba324c16b0bd2 0x31b205ac931016a))) (q (q (w 0x1b8c13a477f8e9a 0x10ec16f836c904f 0x34c656e86c10842 0x91414186ab19e9) (w 0x20340b586d11b9e 0x2b742818d31102a 0x34c60468819102e 0x79c3718395134d)) (q (w 0x9bc58d87010e0a 0x390e310897a9c7f 0x3a92698cd310ff9 0x3ae60098ea58022) (w 0xb14165821f12f5 0x59c310859a9d83 0x219a762c5e91d87 0x68c42c80e300d6))))))))) (q (q (q (q (q (q (q (q (w 0x3adc100850f0b5e 0x25ec39d87410e9a 0xa0c55b86ab0d62 0x1b446e789f9048a) (w 0x25146f3883d02d6 0x36b2763c50308a2 0x38c19f87b9091a 0x251c42881bd01be)) (q (w 0x1b0421d8451086e 0x181c0ad4ec98842 0x168415d86ab0d62 0x1b446e78b89048a) (w 0x16bc6368ec902d6 0xb7c01181c90aae 0x143c28585050876 0x108422884370aa2))) (q (q (w 0x23720adc5030d82 0x2e24137843b05be 0x24ec0b586d11b9e 0x1b04210815b1262) (w 0x3b1a0adc5030636 0x56e21b815b10be 0x38c35589891cd1 0x5140a3826d01aa)) (q (w 0x87c4fc8a93020a 0xabc16082130452 0x2e7402f818c9313 0x59c31081ad034a) (w 0x1d2c45585e912f6 0x8ac16482ad0456 0x2b740ad88b30e96 0x2282763c08d1a62)))) (q (q (q (w 0x3f46cf80df00d6 0x1234765c0f71d93 0x22d442081bd067e 0x8c0e48557086e) (w 0x143c28585050876 0x1b0421084510aa2 0x2346988add02b6 0x82c05541bd9d8e)) (q (w 0x1e44208525142e 0x2082055c8a90e9a 0x147c4d28e3f1cea 0x1c04170849b0156) (w 0x3b04451826f157a 0x22d4454874d04ce 0x3b1c0de80790d82 0x34c456e808d02b6))) (q (q (w 0x59c310859c8157 0x311c55b415b8bd2 0x9bc46e41bd82d6 0x5ac3688dcf1712) (w 0x10ec16f88b70393 0x108405589651292 0x266456e808d0d82 0x177c5ba88c68157)) (q (w 0x126e462888113a6 0x72616f81c91139 0x2376183806b0359 0x231421081c90875) (w 0x2ac3608881119e 0x1bdc41a408d811a 0xb020e4c08d0157 0x274e4d789a593f2))))) (q (q (q (q (w 0x8fc1218163046e 0x288c11b89f89a63 0x1b34143823f0486 0x3b0413d89f89447) (w 0x38fe3a38841142e 0x1eda611cc230785 0xb2273ac00f0026 0x9ec763c97b13f2)) (q (w 0x3b363a38ec10516 0x308e14387471845 0x3b3e76687471af5 0x5a43e74ed1811a) (w 0x16bc11f823901c6 0x1b341438ed38486 0x154444d8451086e 0x388c0b381ac9dab))) (q (q (w 0x37dc76a88b69daf 0x1bb473c4ed588a2 0x1eac4fc8a27107a 0xa1c3d489fd0426) (w 0x3b5470f47a98d9a 0x72604681c91da2 0x35345ea4e798ffe 0x36e61598db89a9b)) (q (w 0x1aac1218ed194e6 0x1b343748cef1a9a 0x7ec65081a29a9b 0x29cc35582b31cd2) (w 0x1ac0b4823f048a 0x35406f80e30f96 0x1ba422886cd0b5e 0x10dc44e855111a2)))) (q (q (q (w 0x39a642188810842 0x39a276ac2b3037d 0x39e40e4808d0a1e 0x1aac11b8be49cd3) (w 0x18bc6e68bd49db3 0x1aac76c81630756 0x90c11f89eb0e2e 0x373636686e91b9e)) (q (w 0x231c0a480d51ca9 0x309439e86d5040e 0x395446342078566 0x210c5f280db0daa) (w 0x373413f8a73040e 0x22042818267117a 0x39e4468889d1186 0x724734808d1976))) (q (q (w 0x8dc5068740811b 0x177c59841c98d62 0x122c03b8b0a840f 0x17a430e859c941b) (w 0x35363a18d4c9663 0x373a6e6c31708b5 0xacc6124e698526 0x29cc3558ed91cf3)) (q (w 0x5ac3668dcf048a 0x1cf472781489db7 0x2f540df86d50562 0x36f61598dbc97ab) (w 0x1c6c04180850c5d 0xacc2d94083826a 0x36f45ea45b38daa 0x373606e8dcc97ab)))))) (q (q (q (q (q (w 0x3b762b183f50fa1 0x1ffa6cec5ed1b39 0x12cc40b8edf9382 0x233a770c08d0986) (w 0x38c3e6896f050a 0x226441c85af01be 0x3962771c45110b6 0xf0444088231b9e)) (q (w 0x3b847718ee59382 0x143c2a884b3086e 0x3b8604684c50986 0x3b463a18ed11379) (w 0x1ffc142874d1d81 0x3b8e3fa8add1016 0x23477184d1102d 0x3b8404684b31dbe))) (q (q (w 0x3aae7728eaa9dbf 0x3962749ce931131 0x13347554e599cd2 0x23424c84b30a4a) (w 0x2622734cee100f2 0x223442788c3050a 0xa143a68da89313 0x35474f4eab9706)) (q (w 0x26247558e9f88b6 0x208a4c4c4b30842 0x207c4178ee38efe 0x16bc44649899312) (w 0xeec28189889dcb 0x3b840468e69076e 0x361c44049899dbe 0xc6e18d88ce9b0f)))) (q (q (q (w 0x1c5c4218dbd14e5 0x1ba436689c10e8a 0x108422d80d50636 0x133c29283bb16be) (w 0x12cc281898909a2 0x1e4770808d0932 0xcfc6d181948637 0x57c01a8d9f091a)) (q (w 0x31411f860911aa 0x2e0c14280b51d7e 0x20bc72c893b08a2 0x24ec5d384cd1186) (w 0x10dc4178e591dca 0x12cc360842108a2 0x147c09b80790932 0x2d7a01ac0db111a))) (q (q (w 0x234259803509a2 0xd618d8edf1dc2 0x8fc462815f1699 0x15ec1e240b59b9e) (w 0x2aac66b823d0936 0x2d413e828f1576 0x81a0cac45b061e 0x2a34147c6d102d6)) (q (w 0x231c0ca849b85be 0x10843a488cd16ea 0x1f2a292c8bd0d82 0x2e9c05e8bcf0096) (w 0x1d8458883fd0c9a 0x14c00c88cd01e6 0x126c21f88b1032a 0xc5c18a88c70daa))))) (q (q (q (q (w 0x10842288e9f061e 0xf7445e80790d82 0x3aac13385250aea 0x2b7406d84b309a2) (w 0xd428181371dc2 0x3b8c0468edf0636 0xd404684d115ba 0x14960af8a3a832b)) (q (w 0x1d8604684b31b0d 0x395445e89e51389 0x233c3a28da51db6 0x65406d87610efe) (w 0x140c76f831b006a 0xd6770808d0966 0x3b0413c82891d8d 0x227418dc74d032b))) (q (q (w 0x22a4268882110fe 0x1d8601a808d0986 0x22d443f8ecd1139 0x225201ac0350ec2) (w 0x108421f8343062e 0x88c0df47618d82 0x17b40d38989842e 0x27946f788bc834f)) (q (w 0x57c5a68962938b 0x8fc3aa894907d2 0xa141338da91b9e 0x234445b86c11706) (w 0x130c49e889b0966 0x206404684d11076 0x5ac04149e5806a 0xa4c121823f0d62)))) (q (q (q (w 0xd440c40838d9a 0x1b341498ed296bf 0x37dc262883b116e 0x23422884370aa2) (w 0xd44f289651136 0x32ec3d4408d96be 0x2594046893d11a2 0x23601a889b13ca)) (q (w 0x27964f38def121d 0xd601a808d116d 0xdb2046c8350ffd 0xb7c42f88151d4e) (w 0x1ffc04684c31cca 0x2b7436084210ffa 0x114421b85ae86db 0xf542a549e78aa2))) (q (q (w 0x2825afcc2515aa 0x51450b83d703f2 0x225c081874b1372 0x1edc0a983f5103e) (w 0x3934030806d0fb2 0x221c157855101e6 0x10dc2ae855b0682 0x220441f845708a2)) (q (w 0x28636084210876 0x18d433a866d112d 0x181c105869b14da 0xa3468482c7136a) (w 0x131444c881f0e8e 0xabc05084b30986 0x25d406a80db107e 0x28601a836d1102))))))) (q (q (q (q (q (q (w 0x7e64ba80d513cd 0xd0622884370e1d 0xd41b681f90141 0x1a2c0fd8a728143) (w 0x188c2028dbb0e2a 0x151c62e436d8d9a 0x27402847d98a7e 0x4400a40518306)) (q (w 0x25d240fc00f0026 0x57c2c649b9806a 0x1ff46048eb493cf 0x285e050803515ba) (w 0x14e41578dbd1d65 0x1d3406a80db107e 0x2234440887f12ea 0x10dc3bf85ae979f))) (q (q (w 0x126c5d64cd788a2 0x1b04210843b08ae 0x335c4e28bad867e 0x1c3a66bc97501aa) (w 0x1c3e22884370efe 0x5c02f81030f95 0x208c55080f30262 0x126c467843f09a2)) (q (w 0x115c18a88c71b4a 0x12cc03c86c10842 0x36c421853901aa 0x40c0984aa1867e) (w 0x35455089c49b0f 0x335c38788c31372 0xd40508a17179e 0x115c54388a28e1f)))) (q (q (q (w 0x1b0421082670e02 0x3b0413784d100f2 0xc6c3a688b51042 0x1c3c44e88a91d9a) (w 0x28401a8a17179e 0x1c3e370849c8143 0x1ac3f48de70fc1 0x22823f4c05f00e2)) (q (w 0x4c4035805f0206 0x177c2cf413181e6 0x212404f88509373 0x2e244dc8950938b) (w 0x2434368816b062a 0x1a224dcc2df17ae 0x14250bc40d0bda 0x1ab411e405180be))) (q (q (w 0x2a1e0df8aab0b66 0x2062550c0111ce9 0x7e449e4bcf8142 0x28444d8bcf006a) (w 0x1f3c6f383e899af 0x1ac02f83f30696 0x380407987f300a6 0x21741768963067e)) (q (w 0x25d406a89e501b6 0xd445b8cd70aa2 0x284468889b179e 0x62c0918b62806b) (w 0x28628684c319d6 0x205c36682871a61 0x1ffc60487f70142 0xd42868add0ffa))))) (q (q (q (q (w 0x22c35889fe8143 0x4d4121808302c6 0x1d444b786cd047e 0x1fd465486cd10ae) (w 0x13143fe87ff102e 0x28421e8ea10966 0xd436084210a1a 0x10e45a6408395ba)) (q (w 0x8fc406815f15b2 0x20545d986c11b9e 0x1b7c40587f705da 0x14840418add0143) (w 0x274a0c5c7ff006a 0x8fc0b183e9820a 0x1fdc3fa82851706 0x12cc5b6852115ba))) (q (q (w 0xd4210818b087a 0x4ca0c5c7ff0d82 0x62c3fe485787d2 0xb0410f88568317) (w 0xeb4114808a93a7 0x26bc42b812f0582 0x1d4c3d443e987d2 0x279640588170f53)) (q (w 0x1ffc56e80830316 0x3024050418b8ffa 0x62c04189e5006a 0x16a41ac40a195ba) (w 0x35c127879f0d32 0x1c941678039077a 0x133425d843f08ae 0x1b7c4b8899912ea)))) (q (q (q (w 0x133601a86c10842 0x20c56e80a113ca 0x20e3fe87ff0316 0x2867728263109d) (w 0x1eec43387310fc1 0x3cc06f80e30f72 0x388c10582290336 0x5a40b18dcf05da)) (q (w 0x3aea0c5c267047e 0x206c42c82638eaa 0x271417284d1169a 0x99c0c588511092) (w 0x373c0af81690142 0x10842288437047e 0x15fc641418b8d82 0x1c68b8e170aff))) (q (q (w 0xbb441b86090c22 0x1bfc0f3881b105e 0x9bc1428ab7164a 0x2a9c3d284210316) (w 0x147428b86c10dbe 0xd4286852100f2 0xfcc3b08c1c8317 0x258411488390fe2)) (q (w 0x251c1768e2307d2 0x1ea44868b5117ae 0x58c0b480a104ce 0x114421b823f1b9e) (w 0x148428e80790e3e 0x2860c580350a1a 0x16a644a82951211 0x3a4c06880cf1b9a)))))) (q (q (q (q (q (w 0x62c05082871952 0x145c03c86c10842 0x1cc601a850d0a3a 0xa523b0c95b0d31) (w 0x373417389b919ca 0x26642678375087e 0x32a449d8e9304ce 0x1b0421080a1050e)) (q (w 0x143428e851700f2 0x2860c58731006a 0x20f42f589f90359 0x28456e418b82d6) (w 0x2aac2dd40a18106 0x1c9c2f181050c6a 0x208c00388c70266 0x233430a857b0afa))) (q (q (w 0x16442c784b309a2 0x2314546809f016a 0x2f746e7815f02c6 0x22f436f8079047e) (w 0x345c74e857e816b 0x22c4304861100a6 0x140c38f8759119a 0x145c3d286f70a1a)) (q (w 0x3ca267c0790a3a 0x361a2bfc05f01c6 0x29fc267473181be 0x1ac74e88c70936) (w 0x79c2bf87310f96 0x1bfc4118abb0966 0x2d41378b2516c6 0x145c281842104ce)))) (q (q (q (w 0x2a9c46188430a3a 0x143429086c10dbe 0x8e43e540b5806a 0x133e11f824302d2) (w 0x16a606880cf0b51 0x231c3e5806b1d39 0x10fc58f849b1bce 0x1b042108dcd0b52)) (q (w 0x230c13388bd00f2 0x15fc26783c10937 0x1484421851d0a2e 0x233c36680350a1a) (w 0x20c56e80a1016a 0x208404388568143 0x256c04f84b309a2 0x5c14a82350d32))) (q (q (w 0x35406f845b1142 0x37342bf80790d82 0x4c441040878842 0x10fc21d80d10966) (w 0x228405e876705ce 0x373404380f300d6 0x15fc03c86c10842 0x8d43048760810f)) (q (w 0x1d5418b82951166 0x22845dd845b002e 0x4c4398821301aa 0x20842598b1b0512) (w 0x9bc5928b630dfe 0x180455387a7010e 0x1e436084210dbe 0x227428e85170a06))))) (q (q (q (q (w 0x228c29088410afe 0x20c56e88a904ce 0x21e05080350a1a 0xb14165821f135d) (w 0x2f64fc8bba816b 0x8d605a828b04f6 0x21c45a443f8ea6 0x22a444e8841087e)) (q (w 0xd428685210142 0x66c160408795ba 0x2d5467b40a1847e 0x10e418a85a98f4a) (w 0x2d8c50087d30976 0x2841378285164a 0x14c03883bd03e6 0x3cc07b845713ba))) (q (q (w 0x25d414e80d5154e 0x108436f8971099a 0x7e403c80350d82 0x180656e8083010e) (w 0x114421b8d711dc9 0x3cc4d780a08e63 0x8fc0b180d517a2 0x28639887a912ea)) (q (w 0x25843f889b916a9 0xbb4700845700a6 0x25d406a8bd101e6 0x24ec74982670842) (w 0x7e430080a1050e 0x28656e8083010e 0x18060c1805f0345 0x210a0fcc1f91185)))) (q (q (q (w 0xfcc32347319812 0x7cc3e3834b0fba 0x1e940298071062a 0x3cc22b8e5f13ba) (w 0x35455384bb0872 0x25c42668975175a 0x1e436084210dbe 0x21c0fc8267117a)) (q (w 0x28456e8083006a 0x17c6b880f287e7 0x126a267c6cd099e 0x210c25e857f1cbe) (w 0xd42108c09175a 0xfcc46784cf0782 0x7e42a88267117a 0x2b7404180870142))) (q (q (w 0x168c0d0841c8143 0x277414e86350582 0x36c42041f992e2 0x7e41f9c8b5087e) (w 0x12ec21c85a883f3 0x27745b18aa703e6 0x1e436f8971099a 0x115c18a80351cbe)) (q (w 0xfcc04384210d82 0x2d1c3ed81f904de 0x115c0298071061e 0x10844ba80d501e6) (w 0xd0413388a3113a 0xd456e8083010e 0x17a40bd40358142 0x1a0a041c1a30356)))))))) (q (q (q (q (q (q (w 0x22cc45589ab0bd2 0x1d543a788ce810f 0x7e631f866c8143 0x17a430e86c912bd) (w 0x205440683f383aa 0x1d441614439902e 0xe3e1c783428937 0x30e225ecb5b058d)) (q (w 0x31dc4aa826f1d46 0x24d446487a905da 0x1c9c42a850d053a 0x17e42fe824b0e4a) (w 0x22bc01a88930d82 0xb942c544cd806a 0x130c3bf8934899f 0x168e2fe85f70dfa))) (q (q (w 0x23242d18a2312b1 0x257445788930d82 0x16ea01ac035099a 0x21c401944cd9652) (w 0x16a60e682748b47 0x140c5d545fd83e6 0x1d8630488aa8eb3 0xfa23cfc1671589)) (q (w 0x2156142896f1426 0x30d242bc6510b75 0x6aa449c1bf1526 0x90244ac2170306) (w 0x195c34348b1831e 0x24263a781d48d0f 0x24d630e85e90b35 0x8fa4acc1fd037d)))) (q (q (q (w 0x2b140df495d8526 0x28342f68a1c92df 0x1794719499980ee 0x2c1c5c0896e9373) (w 0x6a40d681f514e6 0x5ac03b85eb12df 0x29cc3558e78938b 0x2b624f2c23f048a)) (q (w 0x130c1c449ff956a 0x1ac02f87cc8713 0x1cfe39f859a9403 0x2f92509cab9047d) (w 0x8fc13f828713ca 0x1c4a4f2c2450d56 0x25ba50ec8f7171a 0x32340fc496f82d6))) (q (q (w 0x26e603189b883f3 0x8fc11b8163037d 0x2aee55c8aa78486 0x5fe31d817f0b59) (w 0x22824d3c60f134d 0x13b40094ac581be 0x1b1421d44ed89ba 0x2c7e3488cd495b3)) (q (w 0x2ca6410828d1139 0xc1a5a8c65f0e81 0x17c16e4b5582da 0x17a44b7893500d6) (w 0x33424b7c16b1bce 0x16725b6c6590daa 0x24d25c6c61f05ee 0x5ac50d4bab8b02))))) (q (q (q (q (w 0x13742768ea4975b 0x6fc555885689db 0x136c2758eb89767 0x2f460718e6a979f) (w 0x1d0261ac3151499 0x167261cc1491c9e 0x31de2f5816d05fe 0x168e0b682ff0b46)) (q (w 0x320e07180df0f9d 0x19ba66ac1f50319 0x9bc6144cd78416 0x33de20485789853) (w 0x164a698c4d10fe9 0x25c0df45938bd6 0x88410a81be9ae3 0x361e13781348443))) (q (q (w 0x29641468213144d 0xbdc4af87129b4b 0x1f2a4afc6c90c4e 0xb126e6c0df01c6) (w 0x7dc5134def935e 0x395643a897a9c67 0xa344da4e598e76 0x1ce41ea8c249cbf)) (q (w 0x392c3ee4e658dd2 0x2d146e680f69cd3 0x39d6312897a9cd7 0x26ba3d6c0750f59) (w 0x39e638a82c30c4a 0x27aa0bbc1d902ed 0x1a220ecc8771cea 0xa2c66f4e938c9e)))) (q (q (q (w 0x166c0188df3060e 0x1b2430e85db0b32 0x1b40794df38b02 0x18fc31e8b1e9d3b) (w 0xa86150872b0e52 0x156a58fc06101e5 0x39442cf4e9f87c6 0x1a0a728c6c90b32)) (q (w 0x2ed432688771cea 0xbfc0ba859e90ef 0x3a9666f8306976b 0xfe43454eab82ea) (w 0x1bac5ad82f7194a 0x3842759c59b0b32 0x27e40d54e118d92 0x29c43568eb29d6b))) (q (q (w 0x3ace30e86c90aca 0x3aee2e288771135 0x4c00782d71ca1 0x3094732849f0022) (w 0x26d44f583ab1caa 0x1b242c0889b0daa 0x30962e28ebb082e 0x2f044ddc65b1375)) (q (w 0x3aec20b889b1caa 0x174c4984c25984a 0x3b344b14e519272 0x3b1e32d85ba9d7f) (w 0x2df642c8b9716f9 0x35ea5cbc4c51b95 0x5ac5d54ed393fa 0x289c0a88d229757)))))) (q (q (q (q (w 0x1b2411482130fb6 0x29645cb8820944f 0x289e11a8841144e 0x148451382671151) (w 0x228c5f582351082 0x2aac0d24a278ffa 0x20f40b5879f13f2 0x9245134b978b02)) (q (w 0x289e01a8d7b1da6 0x1ff445180771d69 0xa2c13d82871556 0xd42e28d7b144e) (w 0x289c12488ac944f 0x105c46c889a8493 0x23664488c251d76 0x2fb2513cecd116d))) (q (q (w 0x27f45138b971446 0x2fe449f4a278b8a 0x241445689c51846 0x1dc0d54c2592a6) (w 0x27e455588a31a47 0x289c145827b050e 0x92404688d9184a 0x92601a85c50dee)) (q (w 0x166c2cc82871d55 0x1b242c0861d1be6 0x17146cd8897111e 0x5b4752859891b3) (w 0x1b242c089350c3a 0x27f411a8b7c944f 0x21dc5138bee96fb 0x10dc5be8ebf0b8a)))) (q (q (q (w 0x21dc4fe8e3c90ef 0xcfc2ec85d711b2 0x271c19c4877886e 0x396c30e83c7101a) (w 0x2f0432886890d06 0x9ec1458aab0456 0x21646058ebe938f 0x289e22889c7046a)) (q (w 0x1a0c32a8c0b12a5 0x8d45e0861d10a6 0x289c71e893f0456 0x17642eb88d910ee) (w 0x171421b8249067e 0xe40db4249806a 0x25d42ad80bf01a2 0x1b04210843d14f6))) (q (q (w 0x1eda05fc4c50a1a 0x25d450880d5163e 0x21fc5da888d0a1a 0x221c3a985c50b02) (w 0x105c36487471136 0x1c2c40041b78ea2 0x16040db828b050e 0x105c3fd86c91122)) (q (w 0x9243a880350b8a 0xbfc0b68206836f 0x28cc5cb87fc8ff7 0x17140db82490ea2) (w 0x14341a04801806a 0x21de3a988a90683 0x114442e8df71811 0x1123))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,314468809833471633322033012780),(4,1769950938648330244),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(19,77078356160951919358492861),(26,6980034645),(29,12027664488512367419431),(36,1035941177416278159),(40,59848285192545700959928455),(52,7969916788280344584325),(60,67),(61,4612140924325849178129),(64,58337533764408135539343493),(65,596741507091464576815783280772),(67,633897237842002364171157373028),(70,10201579644),(76,71939277553794800009076881),(79,454914145604223049),(80,141303419248764),(85,139101174169726),(88,8744279165676485886020),(90,1153027620096778399),(94,9445602262733498425503),(95,314467601165946973069643366429),(100,436896998113927190),(101,116010960257179),(133,9224371956933029240979),(136,118758464233607),(152,549711875004376708953995944086),(159,8265100717857529208985),(171,92919001432199),(172,8892371081156141301896),(173,1085493417432424617),(174,74357498236005667703169159),(176,160531650748420),(187,851279296895164548),(191,508963939410526255),(197,8449514115399096279176),(202,1153061705292783773),(203,1139534415213011140),(204,990910679572619397),(211,72845197060661489580671112),(215,8855504633851362640029),(216,1769972931565568044),(219,76471679290498565517516872),(221,15089828501747421822980),(222,77379812776016898638127273),(223,12483674284),(228,631423777865780787003830722732),(234,9445872513900143747292),(236,633902378470266645471005515964),(244,508963937866604583),(252,4686022496006420889647),(255,67705712652168438530211936),(259,9003051565391419875492),(270,711654512695975969),(272,102266461036689),(274,106115355779217),(275,9003074085041173471396),(282,1153060605781155999),(286,77077544414117043620905126),(287,12617949348),(292,9445872482554733060181),(293,8523538463),(300,37783211994021602703802396),(305,8892344059559182409885),(307,123708548391065),(308,9076897086833086128283),(309,10268885001),(314,3910984495092619116572),(320,139100905914525),(327,1040457421158785193),(330,1842008532686258180),(336,1416255229902441518336545914659845108759035935),(348,436895898468065297),(358,80273342496835),(363,108311694327940),(364,109411205955716),(365,116008275722372),(366,124804368744580),(374,8892344059559182409887),(375,11953868503918762827780),(376,2150183033198643116711202311913476),(377,11953940565911115702276),(380,76774168810667520975085650),(387,954875284611965060),(388,1026932878649892996),(389,1026937276696404100),(390,1026937276964839556),(393,508963389319012425),(397,1148541612990996637),(398,12027664488512367419398),(399,12027736546106405347334),(400,12027736550504854511622),(402,9408884439714182586569),(411,1035945575865450695),(412,963883583378350214),(413,1035941177416278150),(414,1035945575865442438),(416,67706081587036716098314325),(418,9076798003793396162710),(423,9003002017000365564103),(426,554003234286264358),(427,8412674663849934520452),(428,2150187984958800258232302042628102),(434,572019282331623472),(435,172882219891445379294602827415091591757868),(438,633901773896662857965731651765),(442,15053020595190753755202),(444,112709740839044),(446,35062686146509021792321613),(447,113809252466820),(449,572025878461669447),(450,120406322233476),(451,572025877991931983),(452,4686035998007800537161),(455,3837341644433029382212),(461,1080990366486749295),(479,572019280922140745),(480,139100905971740),(481,9445818439365111021737),(482,563012082607079492),(496,77078356138423477337497759),(500,58337607546889627782848644),(505,77380587593330983257538729),(523,131956697530473),(525,1080987069898621072),(526,1071984270166769830),(540,633891798266078374155336417380),(543,1139534413736255647),(544,50583239688212),(547,120960776315076),(551,1130537661654302933),(559,1153027620096778385),(560,16577372324),(561,563013732343971899),(564,1139534415280136405),(567,999917878962077846),(570,1013428127551529110),(584,74357461301979076927676551),(589,9335137974922853712048),(596,1157563659545469103),(598,999917878961709191),(606,9445818439365111021754),(614,5152341178370962201361576002699430),(615,35062833733974060490727497),(618,2150173130585465956269840052797468),(630,8302030241950336450717),(637,1135030266232471708),(639,4280113054993776877613),(640,4685981958661636603942),(658,6087948019062444695620),(659,2555846082063747991168796903096350),(667,8302025743848535875743),(676,8560104494653659881605),(690,9445872513900143747260),(696,1148557007496159389),(703,92919404109959),(705,15436906723),(713,9408879935013365555335),(714,70125630574459423940616337),(718,1062977070777794724),(721,76171182104311845520212101),(724,4021867623168180863004),(727,8265105231901711605910),(729,9408965504507206557855),(730,77380144848956314797605031),(731,8854932610720404930640),(734,8412688192242479177875),(736,8523422693281852891271),(761,1153027620231151665),(762,4169450606598088532013),(766,33551713361930227492012060),(767,5192928282312693409319150031200413),(768,6494042136800291659911),(769,72846304040972138493558980),(770,8412706195644597207197),(779,9408979023553701093557),(780,13429788193594314162220),(781,13429788191944442740780),(790,1135039063399366828),(791,1080994217999302828),(792,1135039063399170220),(793,1135037413527748780),(803,13503521126143398363182),(804,1085493417432490153),(805,13503584176538181550126),(816,1080995317645164718),(817,1144046262788145326),(820,58337607344201802940522545),(827,572025878663045180),(830,131952670482505),(835,77380144848943670346776751),(839,4169432590550513066057),(877,3910970977696532963332),(889,74357940935341590908985522),(890,1144052860663316666),(903,4612109407376003186714),(908,1153060608667254972),(910,1031430429688086685),(912,8194407951708271570803958917775410),(918,77682892848727232232439986),(919,309520072839564499570345345060),(920,864777996182675541),(926,1153061708313116862),(927,4949482416688578056022604863799428),(940,9408965512751395758175),(944,1026919679476506733),(945,8191210140077953040531),(946,1751958533056086060),(947,1787965337157812228),(948,1153027620096827559),(949,1823994134176776196),(950,959366236768223379),(951,3984965149814021595204),(953,3350797),(955,3252501),(956,3350811),(957,3350817),(959,1148541612991094953),(961,3350821),(962,14352044320389790793794),(963,14499618272979467206722),(964,1783483730447679532),(965,1819512527466643500),(966,1842030525603495980),(969,37783101295547713162223652),(970,179776997064803),(972,3252549),(974,3252551),(975,9335097462319832473769),(976,463922444504735775),(977,12876304794493026664514),(978,14942340130748496445506),(979,14610298737421724516418),(980,1139534413736353961),(981,1153060604975915181),(982,7674750854406885073041),(983,549710667369995835210221011076),(984,9076870067985376272585),(985,121502545084448),(986,80273342496875),(987,92368775725188),(988,1026900988382969956),(989,900800198816596040),(990,1643872141999194156),(991,2271899778577775274351287710793789),(994,954843394345042004),(996,15053047628335000698926),(997,105562915258500),(998,1134987379439861884),(999,1143994578694602878),(1003,631423777755100336306609701014),(1004,1148540514217754783),(1007,9003074085041039106244),(1008,657604719426961424),(1012,6678482547141717557264),(1013,7121289985947379646558),(1014,1148524020670898357),(1020,1153045214430691535),(1021,9003051565391755419781),(1024,626467482465612979609975562312),(1025,83572682702980),(1033,51682885648403),(1038,572010485164728352),(1039,981897982155915292),(1042,1148557009375502556),(1043,37783470239414392952553500),(1049,14647106643978392584196),(1050,106113073660028),(1054,1031430430090764457),(1058,9408852908469007302810),(1059,711649014467035166),(1066,869294245227520157),(1067,74357830281905344559308966),(1071,140203907358901),(1072,4685909891720273322016),(1073,114905475432480),(1074,56631627399206),(1075,1080944183911415920),(1076,1040449724912705683),(1077,8523364151435908554902),(1078,1139543210634780829),(1079,9445881518899099844731),(1080,138554573168781),(1081,1013428127148531847),(1082,1148557008569901229),(1083,5213205724135670086838393844195413),(1084,1031445275377049801),(1085,1031441426146336915),(1086,990910129817165977),(1089,4612208489316181753924),(1090,963850593599782998),(1096,9371657627461319581781),(1097,77075957791451526288629917),(1098,8892375574860163776647),(1104,98965845491844),(1112,73751411787513495417069735),(1117,1035908187637710950),(1125,508966138500735047),(1129,70125667467947571225632921),(1130,1008886589873487968),(1134,4706043976286440924873786215661721),(1135,9335065929974743187652),(1136,1139534415078695046),(1137,1148557009039925461),(1138,1080973868241920017),(1139,117110136520868),(1140,563017031214735420),(1141,53332153114655),(1142,76171218997795045942567068),(1143,1148541615004549255),(1144,527417167196472924055941169220),(1145,77380587633871627382128813),(1146,972885831676248197),(1147,633901773896676373164203933900),(1148,1153061706366836926),(1149,77380587588826834210062549),(1156,9335178533710396661980),(1165,8523595835),(1172,59847953106111429574983815),(1178,76473561187226685007012004),(1179,57181517570055),(1185,69825297096763),(1190,72844274669414608440197254),(1195,1148550411634647238),(1196,105015844110503),(1197,2150183035919168982243682177048642),(1198,139100368961693),(1199,77380587552798586611278025),(1203,8818336396986193051784),(1204,463922444504809545),(1205,76473007717346079250292900),(1206,99517413433477),(1207,76473561187226681987113113),(1208,69827377741886),(1209,69827377741855),(1211,95118830051482),(1212,4612208495363965493316),(1213,140200686117036),(1214,69825297276990),(1215,9408852908468805959873),(1216,6678284360167790911561),(1217,9408812373322977894598),(1218,463922444504735766),(1219,69827377766431),(1220,132503634845865),(1221,5172638443557316751253578446143660),(1222,572024230469492798),(1223,1153061708313116883),(1224,1139531666501050578),(1225,139102919524565),(1226,563007134804648013),(1227,9445881522748330311893),(1228,72846082571931021915398279),(1229,9408839395470833500310),(1230,1148536116774953113),(1231,572025879938170940),(1232,689133764974657566),(1233,67103352923391505353351318),(1234,869299194305134761),(1235,2535581007852476998544656895000622),(1236,9002984002601856082053),(1237,1067452076055724132),(1238,9445872512251077689564),(1239,106115691282591),(1240,495453140528439366),(1241,977380085454241864),(1242,9408979022452780179644),(1243,7674552683927042113669),(1244,1040442026183917703),(1245,9408979015304142635183),(1246,9408979020803512697013),(1247,8117382627536097214548),(1248,1148557007965921461),(1249,9408852909568586088641),(1250,9335083936124767641753),(1251,348491185451042873032619359561676326510692),(1252,977365238222061640),(1253,65288635762665729982890014),(1254,508967237945262128),(1255,977365238222078024),(1256,35062686146501874832449572),(1257,66498041377804351131869341),(1258,977386682524008520),(1259,73753182891143743537709225),(1260,74357498236005668642955430),(1261,8523368657784919367830),(1262,69827377872990),(1263,990910129817288885),(1264,968384434159108228),(1265,73752777004220180550230217),(1266,77380661434358720095494308),(1267,6087948021261535060066),(1268,69827377872958),(1269,9445881522748867313852),(1270,990910679573217461),(1271,8191327264457341788313),(1272,8191327264457543114887),(1273,1031445275242733721),(1274,9408979022453115945148),(1275,68725651431484),(1276,106115355779241),(1277,990910679573176521),(1278,1153054008711545001),(1279,309520072839564499570345607236),(1280,9297920205609078169724),(1281,9335178535359059820653),(1282,60480052568102),(1283,16980549716),(1284,137997232881726),(1285,262470492037476332793191841836),(1286,8892344063958369771673),(1287,9408979020804787806397),(1288,134153036538003),(1289,99517480599709),(1290,9445872513898734166197),(1291,77380144857960215047700649),(1292,9076901584935490994326),(1293,135802303979684),(1294,5192923331761572848961158962184408),(1295,9408852893621573304462),(1296,9408924951217557463185),(1297,1148557006153883817),(1298,1153060607526084765),(1300,8560262140434176327816),(1301,105015844151461),(1302,9445872508950931939516),(1303,8449622216635707965641),(1304,972894631259349149),(1305,131956697399401),(1306,1134990675491397717),(1307,8892375584755768656008),(1308,1031443076219551945),(1309,4280113056093489889316),(1310,8449622213886123122823),(1311,8302007728899599098006),(1312,69825297342526),(1313,9335052421375286984858),(1314,77380587521269540660576461),(1315,572019281996005438),(1316,1040442026653720711),(1317,72846562326919316090921136),(1318,572019281996062790),(1319,8560158544446727987336),(1320,1153054008711561385),(1321,572008835561537558),(1322,77380144857947019029061768),(1323,8892235973167320187016),(1324,1153060605781213341),(1325,609139345669368572183893950536),(1326,287234733948715501341150314518),(1327,74357940935342691024781490),(1328,73753367372096930460377261),(1329,8560320698775009566884),(1330,9445872495206566863053),(1331,2271904730338006202848682145497134),(1332,9445881522749001547998),(1333,4685981954811332124701),(1334,9408979023553499766974),(1335,623995533130310267332200071364),(1336,9445872508951535780027),(1337,139100905971886),(1338,9482765981703577444516),(1339,1148555906575147164),(1340,563003286044188752),(1342,1139531116677685405),(1343,1085494515534733448),(1344,76473561146694288360972484),(1345,9335097462319832735908),(1346,76473634987712128721838227),(1347,631419243692872868752778403999),(1348,9076770979996205637767),(1349,572025879938302044),(1350,1026930679088848965),(1351,508960090381426720),(1352,9445818464106941382829),(1353,140204578291884),(1354,1153027619291390109),(1355,508960090515308561),(1356,50781046352487109069176966),(1357,1067421839351775324),(1358,633901471333153050184327233708),(1359,58337681351856129391362140),(1360,119860593524904),(1361,74357940935341591244529842),(1362,1026930678283542597),(1363,1098981675319541929),(1364,1026937276696404133),(1365,1040433780048076967),(1366,869299194304995473),(1367,9076770979996407218326),(1368,436899746289025041),(1369,1013420428419604630),(1370,4538421519069932724292),(1371,106115557138606),(1372,103915996954781),(1373,1098977826559041693),(1374,563000536661000252),(1375,436899747228942367),(1376,900799097895395409),(1377,990895282651799685),(1378,6641544022998964551812),(1379,69825297104947),(1380,4280081520999218651204),(1381,4280081520999218257940),(1382,106115624206397),(1383,436900846605959197),(1384,572010484829167686),(1385,7121298999746523095205),(1386,9445881522749001547966),(1387,8560320698775009263749),(1388,563000536661114948),(1389,563017031214735452),(1390,168),(1391,7748434239113395355795),(1392,9408947493956987871391),(1393,4868332964281059952613237246247048),(1394,113260906021007),(1395,564565040962565718358415966361),(1396,8892267485169498333326),(1397,1139529467276443805),(1398,5756068751473363353631),(1399,508960090515644448),(1400,118760746066073),(1401,1035941177416278183),(1402,76171329511625752231428252),(1403,8892362086054467592393),(1404,1098997070764351684),(1405,9445818464106941358256),(1406,1026918033095172228),(1407,74357129233561402807320662),(1408,495453140528291910),(1409,4058752127208035762198),(1410,1153027620231094417),(1411,1031427681311695017),(1412,1153061705292939409),(1413,72846082639502610793832584),(1414,468429892288651341),(1415,572024230469492830),(1416,9445818456959444689053),(1417,74357239914028594649227462),(1418,8523409192380991725769),(1419,1148541612991176885),(1420,77380661164107554523840542),(1421,106115557081245),(1422,454910297112084500),(1423,110511187476615),(1424,68726255427661),(1425,4686036008453026578461),(1426,572025877857533981),(1427,12147204133),(1428,139100905963548),(1429,314470321470415540720478142508),(1430,3837386689776091471910),(1431,118760477499525),(1432,9335137994714465509540),(1433,18777597050402363529304283675741339692),(1434,77380587620358628872519861),(1435,9002983985007522160773),(1436,69827377684511),(1437,20605326119329653072614739004164243522),(1438,9445746396616225038537),(1439,1153054008711544991),(1440,9445818456959444779215),(1441,9445818456959042117839),(1442,118760745934981),(1443,1035937877538299975),(1444,572025879938302012),(1445,7121289985947379671134),(1446,37783212016546201601605668),(1447,9076843046387410083975),(1448,77078245480477032680243375),(1449,4685981954812271992864),(1450,69218825511269061470003365),(1451,1153027620231045287),(1452,1153027619626934417),(1453,132504104681649),(1454,118757524643973),(1455,5192928284428498070106432943407262),(1456,463926292795432998),(1457,69827377725500),(1458,21104030009139818081447655068085469228),(1459,563007134804353069),(1460,75564874335441879278280861),(1461,103366240837765),(1462,9408979015306290381007),(1463,105014636109975),(1464,959366238379032733),(1465,8855473099851636269140),(1466,463918595878494230),(1467,4169450606599229276177),(1468,572025879736934494),(1469,636364051456599911014633447560),(1470,5192923314532313564305331287941205),(1471,77380661366797577248817318),(1472,124807187701924),(1473,990898033041580186),(1474,572025879535558743),(1475,7785431306752970793092),(1476,15235195044),(1477,968391031027835033),(1478,8892375604549394178212),(1479,77380144857962415681773744),(1480,8781695141207319584934),(1481,9408852906269715513494),(1482,508966136420106257),(1483,76473118420332917489574057),(1484,4058752127208035786790),(1485,8191210148874180280465),(1486,77380661380311127124476073),(1487,125906229543045),(1488,76473782561672966145056988),(1489,851250156950691869),(1490,9408852906269715611798),(1491,117658348609669),(1492,968384432145899670),(1493,76473561187227784720064681),(1494,1112515014659842217),(1495,7969952816526467080339),(1496,42041784819391696973237511897744130128),(1497,609139345669368582630597296297),(1498,73753035317191153861173381),(1499,7859218307238809895077),(1500,7969952817076222886035),(1501,1153027619291496607),(1502,1080973871933423697),(1503,1135039063399170237),(1504,139101174472878),(1505,1135011022027219100),(1506,9076870068535266418886),(1507,9002984002601855557765),(1508,9002984002601855688837),(1509,118210990121110),(1510,120954735788139),(1511,1139534415615606964),(1512,9297875169613139968124),(1513,1153054008711487661),(1514,77380661375799826956148886),(1515,9298185943824139460677),(1516,7896021713497137275014),(1517,125355601207437),(1518,16577429685),(1519,972894631594852533),(1520,999917878961578119),(1521,508967237945434150),(1522,633902378470275642222282490014),(1523,119989355976491107170304004),(1524,959366238378991749),(1525,131956697628777),(1526,1144046262049292393),(1527,1144039663100477545),(1528,1026930676807311390),(1529,131956697792617),(1530,1135039062794535017),(1531,1080989269122424916),(1532,131956831232101),(1533,16913301621),(1534,77380144799411771899838671),(1535,959382732328190084),(1536,633902378470248625024578281678),(1537,15302295669),(1538,125357748813929),(1539,1135032463845720169),(1540,51682885672991),(1541,69824827531295),(1542,633902378027486234306999091369),(1543,4949452701287430391396619166228550),(1544,131400163344446),(1545,8412706192895818137757),(1546,4612172464368527310884),(1547,4169432588350818648072),(1548,508960089911697440),(1549,604183655912882370899107586198),(1550,56826191711672146827321412),(1551,1080994217999302821),(1552,1080994217999442085),(1553,9408979020801700700329),(1555,134153036587189),(1556,106114683756605),(1557,69825498669118),(1558,123314603042287727034376258),(1559,4685896383670841393178),(1560,4169459613798752714829),(1561,9261373529272213880982),(1562,4685981958111746515017),(1563,9298059812248247607377),(1564,5172633493308612027649046307135638),(1565,968371787091099795),(1566,968373436358566035),(1567,8117526774614171492486),(1568,522470889196527684),(1569,572010485097168925),(1570,572010485097603104),(1571,9445777906967457898660),(1572,8117378109642684366948),(1573,9445872510600199241915),(1574,1148557007630377119),(1575,887303695062114436),(1576,572017632325648415),(1577,69826371133471),(1578,3837386685927331012676),(1579,77380587633871627382005948),(1580,9408812373322977894601),(1581,9335025395928628043977),(1582,119860593524928),(1583,508960090515800137),(1584,869294245563105404),(1585,7674750854955835465861),(1586,1067415241476603984),(1587,77380587633869974691815598),(1588,6494033123002691993736),(1589,123314344747336099095494722),(1590,1153061705292882089),(1591,4685981960860727042128),(1592,486445941139210276),(1593,13503584176538181550129),(1594,9445881514501254660255),(1595,1062975419631083653),(1596,572025879736918076),(1597,125357748953229),(1598,564567156693471051244407005341),(1599,138546250604636),(1600,1139531666433941705),(1601,9371662145907978174590),(1602,7969961827575153287318),(1603,563013731270221853),(1604,9408965508355497582782),(1605,7969952822025367494789),(1606,69827176046639),(1607,9335065933273747882177),(1608,69825296998447),(1609,9408979022453853921468),(1610,307042983687519092713074475052),(1611,8523395679932775022793),(1612,9076798001594171465878),(1613,9408979023553701462238),(1614,522476387627212836),(1615,9408979020803647135934),(1616,1139542110049312935),(1617,563013731270139949),(1618,981897982156251301),(1619,1004420927289540638),(1620,869298644079050780),(1621,77380661380308928101482672),(1622,4280131071041889673284),(1623,4280113054993441464356),(1624,75564874335441879278280851),(1625,626470506219228780348556173457),(1626,141304224686176),(1627,141304359002224),(1628,141295700902000),(1629,141304223744096),(1630,631425591586592153365460287678),(1631,9408924972110828986569),(1632,1098999269787607236),(1633,72846340826363998915141768),(1634,42374132388109497791028127430919815206),(1635,77380587588826833874288797),(1636,4612172464368527114300),(1637,3837359659931050491912),(1638,108312969494662),(1639,1026940575633997924),(1640,9408979023553500029150),(1641,572025878662856735),(1642,126455716831366),(1643,797199263834374224),(1644,522476387627212868),(1645,69826370846779),(1646,623995532539951399431013286044),(1647,1153060606586691772),(1648,8043748802220925706372),(1649,4058752127208774099017),(1650,47834259308563),(1651,468430992672546863),(1652,12064648055249806393410),(1653,563003286044188704),(1654,77078097884011393944461478),(1655,1148557009375109293),(1656,981902380337037398),(1657,76473561164703735578198173),(1658,9408947495606255362220),(1659,9445818456959310561485),(1660,117110606307506),(1661,1040453574143418569),(1662,70126220906306276918108296),(1663,72846304000439192561197192),(1664,73752887684684622807498884),(1665,4058752127208975425609),(1666,9445872508950931742893),(1667,314474553190467105579088912466),(1668,9408979018054733668509),(1669,9372080983420290474079),(1670,9371914347487110922366),(1671,9076798001593164415123),(1672,887266306096152584),(1673,604180029024783552627727712264),(1674,572010485164277791),(1675,2576128491667288936085707345477676),(1676,563003286043754525),(1677,604183655986736918782690312392),(1678,122408425186410819356295234),(1679,119688342092277903713206338),(1680,4612194982366664065072),(1681,8560194570494699421849),(1682,77078245480477032680317118),(1683,8855446076609772716231),(1684,436900845800652817),(1685,572010485164728400),(1686,138005085331620),(1687,118761685459091),(1688,702645113142878293),(1689,103912372674652),(1690,37783101295547713162223684),(1691,307042983687519092713074475045),(1692,1080983771162443888),(1693,968391031363379333),(1694,70125667467949770584162437),(1695,574473094970082794893887996036),(1696,1153061705292939436),(1697,8560262142083443769477),(1698,574473094970082798742581878982),(1699,633902378359595187678180262094),(1700,8523395679932774531204),(1701,9445881522748665798861),(1702,9408979020803646857375),(1703,124809335447748),(1704,1148550411634647206),(1705,4612154448320548937801),(1706,9076798003793396162695),(1707,35062686146509021792247844),(1708,123709353566344),(1709,468430992672694351),(1710,896324634722041929),(1711,14462814868921438027822),(1712,53332622811168),(1713,436893149621911583),(1714,869299194305134737),(1715,1148538315999994054),(1716,77078097884011393944461510),(1717,17614238560735380151456110419145769004),(1718,4685981954812607651913),(1719,1157564204535644256),(1720,837764099362398351),(1721,4685981958111477874719),(1722,62871669684270893469147278),(1723,67102983763327300746215558),(1724,75564874335441879278264467),(1726,4169459613798484222000),(1727,495453140528439343),(1728,139103321989301),(1729,1139534415280120004),(1730,3800466176181677580310),(1731,120956816293949),(1732,792726454290939941),(1733,37783101295547712356819004),(1734,3837377677628094857224),(1735,6087988553658181394524),(1736,118761685508249),(1737,77380144830940816776732848),(1738,436899746758762513),(1739,1008926177124515936),(1740,9445872506202488479932),(1742,77380144848953015792959657),(1743,14496768135),(1744,454914145604149268),(1745,4280153591239049781284),(1746,77380587606836832525164701),(1747,9445818456959444771017),(1748,1153027620096876699),(1749,75566940623003906559590578),(1750,118758598451333),(1751,563003284634443793),(1752,1098986623591686278),(1753,4169401057655868620831),(1754,990910679573143685),(1755,9445881516149314142367),(1756,9445881516150320652447),(1757,77380587593335931865243849),(1758,9445881505701805940886),(1759,9003096605238333579460),(1760,508960090515300369),(1761,1139528917520589001),(1762,118211795427463),(1763,8302025742199402438809),(1764,2292182188181463838263381710028846),(1765,436899747228540957),(1766,864778549898436740),(1767,125906699329705),(1768,9445881521099398504670),(1769,9408911461862038323398),(1770,1139532215585317016),(1771,8781695141208057897161),(1772,3837359664329499680836),(1773,118210990121096),(1774,9445881514501254799550),(1775,563003286044237904),(1776,77380144857966262831538351),(1777,118758330015877),(1778,8191327264457945718919),(1779,125906229469331),(1780,9335178530960543547549),(1781,8523368657784919343254),(1782,9445872506202152771741),(1783,1153027620096802975),(1784,73751411787505797157691526),(1786,110512261243030),(1787,1144031963700273247),(1788,1139534415280120018),(1789,77380144848956864486310063),(1790,9076770979996205965462),(1791,633902378027517763353822347440),(1792,92919001432209),(1793,1098997070630109389),(1794,9408879927867479834831),(1795,1013428677710028996),(1796,9076798002144061571207),(1797,8302007728900203028615),(1798,8191327264457945768071),(1799,74357129229057803179778183),(1800,9335137996365948010660),(1801,4169432579004164341805),(1802,6678284360168126455881),(1803,572025879736934462),(1804,1139528917520195737),(1805,968384431072133255),(1806,572025879736934431),(1807,139654956302432),(1808,118211795427478),(1809,869298093988085919),(1810,77380144848956864553558185),(1811,1153027619291512989),(1812,711652310518079517),(1813,9445881507352281579701),(1814,9335137998564367016093),(1815,968373436022988947),(1816,4612208489316181639228),(1817,77380587606836832391102641),(1818,4990042282019735149658621567631494),(1819,5192923329947888899567644306800796),(1820,119860593524888),(1821,1013429776953188487),(1822,131956831232073),(1823,9408978994412549120030),(1824,77380587633871626241040558),(1825,9408924975409565016255),(1826,117111478493320),(1827,117111478624409),(1828,436900846270406673),(1829,436900845800644625),(1830,8265105231900637839505),(1831,131957436235919),(1832,1080989269927731296),(1833,76471790025018299609038948),(1834,1148557008569901247),(1835,109407715909654),(1836,633902378470293669817414828225),(1837,71939646596761015184359593),(1838,4686022496006420889679),(1839,9408979022452780179613),(1840,74357498236005668642668679),(1841,8560329705974398263431),(1842,9445881522749001294014),(1843,563013732344258651),(1844,7084198295983431950367),(1845,972888033316823193),(1846,436900846605951005),(1847,572010485164269597),(1848,572010484694507549),(1849,119687567288493311217205314),(1850,9408979020804653588671),(1851,134154580041892),(1852,5192923331761572853445514652680351),(1853,7969948315127138263193),(1854,990909029500354713),(1855,990909029500002437),(1856,990909030104334517),(1857,125908511531209),(1858,2150158270771006118243477641109550),(1859,4612194981816908292169),(1860,508967238012370989),(1861,37783433390990833404936269),(1862,572025878663061566),(1863,468426593351049284),(1864,963883583378350217),(1865,77380144830941916288377008),(1866,9335115478367811158180),(1867,1153061705292841117),(1868,972894630118334617),(1869,9076870068535266394247),(1870,110511187476613),(1871,508960090515800143),(1872,563003285574426644),(1873,106115624304689),(1875,54708505546060083705454684),(1876,8412724224885640658972),(1878,1013420427345838225),(1879,1035947774888738918),(1880,69823436013043914066395305),(1881,633901773564580930592777445564),(1882,8560158547195238596744),(1883,1157565304919687264),(1884,119860593524916),(1886,1148550409084190889),(1887,9335133471321816547440),(1888,1153061705292939433),(1889,73753367372096930460311721),(1890,9003096601389706879145),(1891,77078097843478997297914022),(1892,7969804180694857097367),(1893,972876486901227673),(1894,140204712665257),(1895,17114833089),(1896,77078356138423477673042079),(1898,1148522920823586975),(1899,574473396352879371023644090504),(1900,633902378470167539337812926622),(1902,5608458778882962325536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de3a38877116d 0x8dc46ccaab1d69 0x2fcc03b8a4f0486 0x200443b86cd172e) (w 0x17140db82490ea2 0x62c4564801806a 0x24145fc8077127e 0x1dc4514877901e)) (q (w 0xa1c55581ab0ffa 0x200414582bf04f6 0xd42e281b710ee 0x22ca0dbc2490ea2) (w 0x38f45f98897172e 0x1d440db833f0bb2 0x6de01a85c50492 0x2032124c07711b1))) (q (q (w 0x200640288151d66 0x221c44b8eb3111d 0x2124759885090ef 0x2df44fe8ebe911f) (w 0x21de01a85c510ee 0x20544a289c51165 0x21dc3a8890b112e 0x6dc01a85cd0b92)) (q (w 0x3ad4100868290ef 0x26ac03b8bc113f2 0x228c3fe887f1166 0x21dc143827b0dee) (w 0xd42e485cd0b8a 0x1d4445948d9836e 0xa1c01a85cd11b2 0xd243bc1b710ee)))) (q (q (q (w 0x6de0db88770ba2 0x26ea266c4cd0b7d 0x21de5e0828b12f6 0x3aca46cc62f0e35) (w 0x26bc25e49758bce 0x3c00887ba897b 0x173449f49bb8026 0x29c45ad4a27928a)) (q (w 0x29ee0db889c94e3 0x3b1a398c7d90e61 0x2df636a81bf1556 0x2a9a540c2f71501) (w 0x30963ff807714fe 0x3a4a6bdc8810d9a 0x188c3454d9b87f2 0x26246cd8c5d080a))) (q (q (w 0x231a6f9c6eb0dda 0x22f453d85c91af6 0x35ee0db80350bae 0x85c50b80bf1185) (w 0x35ec53983c10ca2 0x22f44408a7b1172 0xd42e488c70bae 0x140c3984d7b836e)) (q (w 0xdb46bd88d11ba2 0x220445e88c71be6 0xd42e285d70b92 0x69a1b6ca7b036e) (w 0x1a0c3458ca106ba 0x9fc2e88217117a 0x16042b288c714e6 0x5ac598859b0d5a))))) (q (q (q (q (w 0xdb4462861d1102 0x1b340db80350b8a 0x27143ff41a794f6 0x231445e836d9102) (w 0x1cc646685d30bb2 0x6dc01a8a7b034e 0x231c6128880834f 0x271601a88c50b92)) (q (w 0x17244e280bf0781 0x1b3401a88b9118a 0x199465c8cb514f6 0x6dc45e86f7034e) (w 0x6dc53d88bd06da 0x23145d588c6817f 0xd405f85d70ba2 0x6dc4408a7b0d9a))) (q (q (w 0x6dc01a8a7b0e62 0x69e31281be817f 0x1a020dbc1f50d05 0x8040db46818cae) (w 0x1a0e1588ed4836f 0x1582113c5db044d 0xe8447b43e587ca 0x18e459947318e26)) (q (w 0x2716255811a9173 0x313a53dc3330b7d 0x11fc58a4b33805e 0x1ec636c87b0962b) (w 0x2e32234c47908d1 0x17543474b8d8bce 0x2a2e35e8a8a8d1f 0x2ed249ac6c91269)))) (q (q (q (w 0x15141f04bab8da2 0x2ed637b8e5287c3 0x224a5a6c6c31699 0x1bc2d148939572) (w 0x9262f282488b47 0x38c2612c5151b81 0x1b4c1a74c4f8d8a 0xb3e16782f0869f)) (q (w 0x38aa178c2d106b1 0xb544ad43598e9a 0x72635581c885ab 0x37224adc5f7134d) (w 0x177c5cb49a78bee 0x22e62fc88b8972f 0xdf2650c6bd0e01 0xabc2ff437d8d8e))) (q (q (w 0x35ee35f8ea68bff 0x370636682931421 0xd841af88950c5d 0x6fc22483a70612) (w 0x2c0ee8179046e 0x1adc2268597187e 0x13cc12186b10e36 0xd7e149823f0d9a)) (q (w 0x25ba44ac5cb1a05 0x17ec16a496f8d92 0x17ee3a585fe85ab 0x2c722ffc5d31af5) (w 0x1bb40d34b1d85ca 0xa040d3c7170e32 0xfe432b8688987f 0x24d60b589348caf)))))) (q (q (q (q (q (w 0x340e37584db1439 0x35ee20183f7001d 0x33ca62bcc5713d5 0x9fc6134cf38372) (w 0xacc5a84dc98d9a 0x103c3d64b518a8e 0x2a9e5398aa68f5b 0x15ca33ec67d110d)) (q (w 0x14da443c4db0a5a 0xcb416c453787ee 0x25242e489529be7 0x22ac2e488ac9c57) (w 0x169e2d384569c63 0x203a553c6cd154d 0x2a9a729c80d0b92 0x6fa749c07714fe))) (q (q (w 0x312e3668a731896 0x3a962eb85c91209 0x3a9448185d1127d 0x29fc7488e5a9207) (w 0x289a53fc1b90ca2 0x174c41b4a2797f2 0x17344564bf99062 0x8ec1364e919166)) (q (w 0x2b160718ac49d4b 0x3a9e40a80771215 0x241648585cd1209 0x1c4a56fc42f15bd) (w 0xc3c6884eab8dd6 0x137c2778aa09a23 0x37b62798dec9d67 0x1a2275dc8771369)))) (q (q (q (w 0x23cc4cb4ec78ca2 0xb1a479c6cb0dd2 0x30fe1468c3f0436 0x3b4e2c085dd14c5) (w 0x38ce1628e330595 0x2b5a0fbc1f7037d 0x30ba76ac58102da 0x1e9a28bc517084e)) (q (w 0x11645f384270d1e 0x30be187834697cf 0x19aa76dc0110671 0xf4476d4edf8bb2) (w 0x2aac18085bf0b76 0x1abc37686eb089a 0x177c2c086cb0d4a 0x4400982d69db7))) (q (q (w 0xbca770c3050602 0x1d4c7194ee38f2e 0xddc1bd854a9c67 0x137c2778eb89dcb) (w 0xa5e13082969dcf 0x42409c4291025 0x311a774c39d0796 0x1c4c46f85df0b2e)) (q (w 0x153c375842d1a06 0x323c71987f91782 0x121c44e8753087e 0x114456e88a909ce) (w 0x237a2a7c6cb0ffa 0x3c00982db05ae 0x1fe44c984090022 0x1d3c24384e70af2))))) (q (q (q (q (w 0x264e2a787fd0b2f 0x12f23e4c78d0f91 0x1c5c38c86ed0c4a 0x153c2cb88a8897b) (w 0x159c0a4454f8ffa 0x89e36482268acf 0xb2416581fd1781 0x1aa43558ae69a07)) (q (w 0x179c3ef8a3895cf 0x1f7e365861d05f6 0x23da719c179048d 0x10b42224eeb89be) (w 0x762776c6cb09be 0x39d416141d990ee 0x283c39e4e759926 0x2a84759853f136a))) (q (q (w 0xabc6db8d4b0d96 0x2a861158e74941f 0x3ace30382df1959 0x137c3888dff0a95) (w 0x1dc52b454b8e7a 0x1b2c27984bc9bff 0x1e844d987fc897b 0xa1c42088ad0a1e)) (q (w 0x3bbe36581d9017e 0x5e463087a11081 0x1aac1368115001a 0x8ac10d8b5b16be) (w 0x114437b8e7512f6 0x324c31286e90aca 0x2d7c5ee88ac822b 0x11440ec897b022a)))) (q (q (q (w 0x26ca08acc930c4a 0x308c7194c6197ba 0x232719cc930c4a 0x1bdc4bd8b5f18c2) (w 0x324c3128451017e 0x38ca08ac551022a 0x1cf44208653001e 0x1aac08a85030a1e)) (q (w 0x137c312897b16be 0x3bbc4da8c930aca 0x352c2b886e90aa2 0x3aca08ac4510d96) (w 0x265c2228c031c62 0x152c35488251892 0x6fc4bd8655004e 0xa2c13d88ad16b6))) (q (q (w 0x1b2c0ec86f7050e 0x9c550887e804f 0x2f7422886cb0aa2 0x26d426f897b16be) (w 0x15440138c930c4a 0x9e08a86cb08a2 0x226c2a8813f1031 0x27543ff4115916e)) (q (w 0x152c3d086a913da 0x195405f845115aa 0x29cc4218881042e 0x152e06d8d8483b3) (w 0x152c45e85ed1a45 0x85c0ec81fd011a 0x143c2a886f71102 0x233444e8a731086))))))) (q (q (q (q (q (q (w 0x178c72b8e5a83b3 0x19540ec88c71102 0x2334677827f14e6 0x210c06d889d0a1e) (w 0x15f44f3823e83b3 0x1b2c4f586070b92 0x1ba42b288c50d7e 0x1ad4458454b913a)) (q (w 0x178c6e9841d0d12 0x37441e783c91102 0x3174329854b118e 0x1b2c0ec89bd09be) (w 0x22744668d4b0dd2 0x6fc29f8db883b3 0xa1c145827b1d72 0x283a29fc2af1b6e))) (q (q (w 0x26d426f8eb91846 0x1b2c6a58db70a7e 0x161459a453f855e 0x20f444b454b850e) (w 0x152c4a28875037e 0x151c732873d0cbe 0x270426f84ef1a72 0x14fe157853f1166)) (q (w 0x1ac42a5c1630481 0x8ac1e18e79135e 0xac46db47a1850e 0xada158cc6718ba) (w 0x1fda15bc1b3036a 0x1ab42b2482581b6 0xfcc3758ee090eb 0x1bac0ea43f383aa)))) (q (q (q (w 0x22c626f8e389103 0x37424cbc6af0889 0x2f040d349bd8a56 0x279e2138968834f) (w 0x1e7c4c48dfb037d 0x17a430e86ad0dda 0x8ac6fd8bc09313 0x283e1568ddc93d7)) (q (w 0x2a8640788951009 0x360c35b8be90611 0xc2627384871b8e 0x316a1f9c98907e5) (w 0xa1c5d649898912 0x25fe243897e966b 0x3c00982db11bd 0x323c29588ef1dc2))) (q (q (w 0x238c31384e7090e 0x371c575829696bf 0x139c4fa842d108a 0x23ea14bc4870d96) (w 0x121c3fc4845890e 0x23ee32f8a0e8ff3 0x19740c483330b85 0x25fc5af87308313)) (q (w 0xcce37484e70d96 0x2412055c71f0155 0xccc055465d9c7a 0x5ac35882408667) (w 0x2f02482c287142a 0x139c36589f511f6 0x1cc4243857891f7 0x1cc627386cb0dd2))))) (q (q (q (q (w 0x11324bfc3f70add 0x18bc6cc49f58d52 0x23dc35882870a96 0x2db247bc6cb09ce) (w 0x34146254a0f8a6a 0x9e29f802696bf 0x26144b4825112f9 0xa3425e453f965a)) (q (w 0xf9c2648562897b 0x2eb602c88a096db 0x112407a842f170d 0x7643ec8ed097d3) (w 0x308e6a586651382 0xac2013c665004d 0x76426f87d91b72 0x352c37486651846))) (q (q (w 0x39fc5f442b1804e 0x37c16b4be98912 0x12245f4844701c6 0x36c5294be99cfe) (w 0x17846cd4a53854a 0x2dc0ef8d749847 0x31264ea844683bf 0x2f04112809b1ae9)) (q (w 0x216204dc28b04f6 0x2a5c3e84c4b8496 0x54c3e84c5b902a 0xb4c22b4c618fea) (w 0xf0459442d185a2 0xf061f788bc85a7 0x25a2594c07306e5 0x1c5a633cb0f0d26)))) (q (q (q (w 0x424cbc6cb132e 0x122463d41898312 0x37a43578aeb089a 0x13cc36581af026a) (w 0x1e8c26b41af851a 0x23140d7883089af 0xb4440981ba8f47 0xfac264855a8377)) (q (w 0x18e418c89b095d7 0x2186430856098f7 0x1a12647c42908b5 0x7cc3234cef8c6a) (w 0xe417846478e4a 0xd9a01cc45708b2 0x69a178cc2b12fa 0xf7425986890ca2))) (q (q (w 0x69e3a885610aba 0x4563a880270229 0xd9e41d814f10b9 0xb2c16482031781) (w 0x341611480710172 0x38020ecc1d911a1 0x348e42187dd1b9a 0x54c55585e30a92)) (q (w 0x208c0d981b9118e 0x22741af8aa70a7e 0xc445f3453f95ba 0x38925f3c0d50a93) (w 0x6145e04d398ea2 0x3ba6ccced70356 0xdca6cdc187018a 0xbec2448db78bd6)))))) (q (q (q (q (q (w 0x36da6dccea71216 0x36de17d848900ee 0x22ca178c1c105e1 0x32e40ec813f022a) (w 0x154437b81370496 0x1d4411a411595ba 0x76609f88411166 0x1f74553809715d1)) (q (w 0x76444e8843119a 0x377609f88c495d3 0x15841ee83f115d1 0x2b742a88aef022a) (w 0x234465c82b09bf7 0x4540ec853f113a 0x2b746fd86f70cca 0x12cc5e6453f8aa2))) (q (q (w 0x109c188855b09ae 0x116422e83ef0d1e 0x36c08a824b0f46 0x1e405f86f7029e) (w 0x228208ac53f1bf6 0xc5c06f8295002e 0x1e4607857f1c02 0x38fc45b83bf06ea)) (q (w 0x210445788b30fb6 0x135e03c86cb113a 0x303c700801717cd 0x232446687dd1a46) (w 0x12e426b813f118a 0x154436581530992 0x12e62ad84b300f2 0x6be09f81af1041)))) (q (q (q (w 0x6bc44e835f1045 0xf741f78ae8835f 0x4540d781530972 0x2b742a888130a7e) (w 0x76444e41159bf6 0x2b8a0d7c66512de 0x228408d80450702 0x3cc16080c504ca)) (q (w 0x2b0c03882290ea2 0x1f6c2798da50266 0xb4c6e7889d1042 0x1b2c09b814f02a2) (w 0x76446644b98aa2 0x1c41148d9883b3 0xfa441044c98bbe 0x13243ed815305a6))) (q (q (w 0x16042ef8ed50f3e 0x38fc45b8c67115a 0x6bc0ec8841113a 0x6be2a8833f0972) (w 0x1f2c182896b1d01 0x9145c4857f0d6e 0x5ac6f38dcf1086 0x1b2c25c81af027e)) (q (w 0x37ec19f8add0aa2 0x4fc45e4115822a 0x35422c41af9146 0x154472381ae87d3) (w 0x20ca08acadd022a 0x38fc45b40d781ae 0x27d43a044b9827e 0xd0c31a84b305be))))) (q (q (q (q (w 0xfbc18a88950ac6 0x16cc15981d9118e 0x210c55386e91a9a 0x12e444e88c511a2) (w 0x140c56e85510d96 0x76608a850f0a1a 0x135e2fc88951295 0x14fe2fb85f90b6d)) (q (w 0x2d843c381f11abd 0xbca0f8c4d7112a 0xbce1a48343003a 0xb5c19b8dcd00a1) (w 0x29d42d98b51060a 0x9144f28aa70d56 0x210c0b58de70dd2 0x12e4365889d11a2))) (q (q (w 0x154422881d900a3 0x143c286850315ba 0x8d20ecc33f022a 0x3b3442143378e8e) (w 0x1d9c06b8c8e89af 0xd0c17482e31ce6 0x231a06bc315126e 0x35c55385b3066e)) (q (w 0x1e4462889d1192 0x12e437485570a06 0x76426b85510a1a 0x35e56e81150a1e) (w 0x1dc4004842919c9 0xd0c1a4801d00ae 0x2603c8315126e 0x1544228805101ad)))) (q (q (q (w 0x143c286850315ba 0x2342028c115067e 0x2b742a880510972 0x14608a850f0a1a) (w 0x210a02bc6b31501 0x6bc25c84891cd6 0x143c2868add0aa2 0x232028c051022a)) (q (w 0x35e38f80510dee 0x1e8208ac65f0411 0x92c3fb41d98ea2 0xe219bc1d905c7) (w 0xb0414e8a4712fa 0x310c62d83ef0452 0x204443085611ac2 0x1ff414388150a1a))) (q (q (w 0x1ff41af87f5066e 0x2b7436587ff1032 0x32ca214c0d700a2 0x12f463087ad1782) (w 0x26ba25cc7510bda 0x8a4160829d05e2 0x20543fa8c6115d6 0x1ff4143833706be)) (q (w 0x2b743658a530fee 0x20443ff842900f2 0x14406b88190a1a 0x35e2f58a6280a3) (w 0x6e00d801d0b21 0x3afc013c71f004d 0x1442e6871f196e 0x6dc52b42f195ba)))))))) (q (q (q (q (q (q (q (w 0x212430e8bc100ee 0x8d45298851111e 0x17442e485c515ba 0x22c20dbc75100a2) (w 0x34e44f58439080a 0x2014400861d05f6 0x1bdc3a881b71ca6 0x17142e485cd0b4a)) (q (w 0x22dc56e80510ba2 0x218c6dc41b785e2 0x17342d28815144e 0x1f7c45e43378ba2) (w 0x6dc3ff89d5118a 0x172456e80bf066e 0x22da0dbc0510ba2 0x6dc286889d05e2))) (q (q (w 0x9e3a38026836f 0xbc64298a5312a5 0x1d4411a8df7034e 0x171436584510456) (w 0x22cc19bcadd00a2 0x36da214c1b71d9e 0x10e65f6890f10c6 0x3ec1e380e30679)) (q (w 0x122403b8db706de 0x289c32e82f105f6 0x2fca25ec5c508a2 0x294c42444d79c8e) (w 0xbec6f9836e8b23 0x3b54244807710f6 0x132454b87e28b67 0x171426b85b30b22)))) (q (q (q (w 0x12f402885d915ba 0x2b7421485d90872 0x3b3c19b87fd00a2 0x17644874429836e) (w 0x10a428689631c8e 0x14456e8ecf066e 0x23120dbc1b70ffa 0x16cc45e43378bae)) (q (w 0x17142e985d9118a 0x6de0db889c8853 0xac638f87430561 0x2e0221ccddd1019) (w 0x5ac49a87ff050e 0x223a21cc43912de 0x7643a8850d14a6 0x23144a484bd850e))) (q (q (w 0x22f425e890e8b23 0x16440b58b3105f6 0x1442e28add0d96 0x1442e885c90562) (w 0x231a2c8c1b7097b 0x20122dbc80f027e 0x14340d341af835e 0x3a4c3ff808d0456)) (q (w 0x10e42eb85b7035e 0x2b742a886cb0dee 0x16440db80510b8a 0x14345298852834f) (w 0x766463895303b2 0x5ac1438b8101ad 0x289c32e88cd01af 0x23322c8c5a50b9a))))) (q (q (q (q (w 0x1dc609f84298852 0x1dc43ff8b971465 0x19722dbc5910b6e 0x16444638a2701ae) (w 0x2b742db805081af 0x2e5c46645918aa2 0x17645cb88bc8b6f 0x35c0b58ed30b6e)) (q (w 0x69c2c881b681af 0x203c2e68814834f 0x1d446818dfe836f 0x172446245918456) (w 0x38c402845b7918e 0x1e862e888a28ee3 0xfe462e47a380a2 0x36dc2c889891dda))) (q (q (w 0x8722c8c2fb0912 0x1d4469c8ded081e 0x1acc2c887ff0972 0x22b43d182fb0b32) (w 0x187402885c50d96 0x7622c8cadd0ee2 0x1b2c2c882b1097a 0x2fc20ecc1a715ba)) (q (w 0x8d45f78df714a6 0x2b742288751004e 0x175c45e402780a2 0x14401382b1918a) (w 0x9e56e87fd1c8e 0x1ffc25c8e290fe9 0x175c1af81af1d26 0xb2a0d7c5510872)))) (q (q (q (w 0x22741158751138e 0x114401385b30b0a 0x69c0d787fd0b8a 0x9e0ec8add00a2) (w 0xcf400880571311 0x36dc776836f078e 0xbec365848900ee 0x289c32e81b700af)) (q (w 0x171456e8451035f 0x2b720ecc02700a2 0x28cc028802709ae 0x216221cc02700a2) (w 0x212225cc7ef0992 0x12e42ec87e30992 0x20da25cc14f02a6 0x6aa25ec8290bb2))) (q (q (w 0x8a40798ed71b36 0x37a4313808b00e2 0xa3476d81350266 0x10a425c84bd09e6) (w 0x3b543fe879f0b66 0x76421c80d70b02 0x1442e28add08a2 0x6ba013c027034e)) (q (w 0x85c76340518b8a 0x3c16d40d796be 0x6be3d088ac834f 0x76640785d11009) (w 0x10a646685cd118d 0x10e646685d31189 0x25a416f841f11bd 0x15cc1ee85030686)))))) (q (q (q (q (q (w 0xc5427384870af2 0x1fe414b8c5c8973 0x139c47188f30c4e 0x3abc44382f0897b) (w 0x15cc2bc850314ca 0xbc627387f9090e 0x1b2c37487451439 0x12f43ff44c989ce)) (q (w 0x230c09f88a8897b 0x2b74013880b004e 0xbb417189be89af 0x139c05f86f70ffa) (w 0x135c56e85970ffe 0xbb63a9884485c7 0x132445e8c3511a1 0xb8c17688cd118a))) (q (q (w 0x23c2264c4d7090e 0x371c62486b705be 0x231435f857d113a 0x2fc264833f05da) (w 0xb8c51384d709ce 0xa1c17a899685db 0x2a8424287fd11ee 0x1d4c05588190c6e)) (q (w 0xbb440688150ffe 0x2b7426b84e705c6 0xfe4202800e8157 0x139c1f9890885c7) (w 0xcce47d833285db 0x17ac02b43f3897a 0xa5c7708d82897b 0x139c3a284870ff2)))) (q (q (q (w 0x16c214bc8e30c52 0x132631b8b0304a2 0x312a279ccb505d9 0x21222c8c8cd087e) (w 0x164221fc8bd087e 0x12f421f83150992 0x2b7405584f308a2 0x12e2264c2a5004e)) (q (w 0x12e6466890b0ea6 0x14843488ce3087d 0x12e431b8a470e4e 0xbb63a782ec887f) (w 0xbb448080571015 0x1462e280510ba2 0x9c65d83f31c3d 0x135c264805785da))) (q (q (w 0x2ac228802700a2 0xbb425e843f15ba 0x9c02884d700ae 0x14656e80ab08a2) (w 0x15e3ff87531209 0x135c27380510ffa 0x1460558add0d96 0x231c766875305e1)) (q (w 0x203c013893315ba 0x1d14398405180a2 0xbc62a4845c8157 0x9c2cb80ab1325) (w 0x2ae26b80510ffa 0xfce38d8c1f048d 0xfcc470818914e5 0x1adc359842d05ea))))) (q (q (q (q (w 0x37e46c186a90d5e 0x62624284e70d96 0x360c1818d9f06f1 0x135c24383090b7a) (w 0x1ffa181cadd0156 0x2ac26b83030f52 0x103406b430395ba 0xc0c0c485e50e9e)) (q (w 0x2ac26b84e700a2 0x17c46a40ab95ba 0x62618285a081af 0x9c3fe82970a9d) (w 0x62214bc0ab00a2 0x1d1c199418982ea 0x144013854f052e 0x135c0558add05da))) (q (q (w 0x3b840c38a7a804f 0x1aa4217842d05b6 0x3b542c08df91b06 0x15a14bc4870bbe) (w 0x9c14b86cb09ce 0x14405584d715ba 0x1463b2878e804f 0x34d202bca410541)) (q (w 0x13da055c5d505ca 0x4bc1cf8569094a 0x11b214bc0bb026a 0x16fa150c53108fe) (w 0x14fa176c3290bca 0x3282181c95507de 0x11e423643098986 0xb9466c43338856)))) (q (q (q (w 0x193c5e243f38d7e 0x12e6350846c887f 0x1f225ecd4305ad 0x9dc5ad43998732) (w 0x13265e98b3f1776 0x15ca0fec1fd16ad 0x9c46044d789b6 0xa2c38c44f3917e)) (q (w 0x2fc45345218c4a 0x2fc3e2453f914a 0x14bc4bf4549804e 0x16461728cac8a9f) (w 0x170a04dc28d0135 0x193e36c846d0d66 0x1cc61e380110675 0x22823b8c69b1359))) (q (q (w 0x3dc6cf878f81c2 0x36b456e87a90902 0x135a3d0cadd0902 0x1a6c25c44d78a52) (w 0x1e8e1338adc8973 0x200a150c6d70541 0x1b0445247ad8f42 0x1f8e2f58adc8fbf)) (q (w 0x1c4a3fcc6a51865 0x1fe63fc87711432 0x1c0e381868d0e09 0x11bc23984a70a99) (w 0x144431e872a894f 0x173e2e78c549003 0x20ce32c832f1ba5 0x21163ed80731145))))))) (q (q (q (q (q (q (w 0x214e4ab804f1aa1 0x218677084e50889 0x218e35186b71c05 0x221e0ba8b8915ad) (w 0x2f2447c6070e05 0x2b7405a828304ee 0x225625b8374817b 0x22c635586b708d9)) (q (w 0x237e16c82db08d9 0x12cc26189df0f89 0x1c0c41386fc91c3 0x238e01a88c0904f) (w 0x1f0430d48f189e6 0xfac618461b8f1a 0x23ce2868c668f83 0x1c0447bc6e112b5))) (q (q (w 0x23da47dc4cb190e 0x354c50548f78dc6 0x35e03580d6920b 0x242605f80271225) (w 0x24d62a0853b1d71 0x120c1b48a890979 0x12f619486d910d2 0x14fe45380270a7d)) (q (w 0x15da113c61d044d 0xe4c1c749378902 0x111c2598702871f 0x94612889849297) (w 0x169436f86e103e1 0xb7c2c4894a92d3 0x252e3608aca8b13 0x25ae37487430ac9)))) (q (q (q (w 0x1f5a4b7c3bb1415 0x52436b83d307b2 0x35dc1e9814287b3 0x54c69447d788de) (w 0x26261e3833a92ff 0x27da4c9c4e51679 0x27dc21e499784de 0x1d342988936935b)) (q (w 0x26fe188845c926f 0x336a028c0510421 0x1c8459d49c7853e 0x25e2390c5d90d82) (w 0xc724bcc2e10c1e 0xec2d5431d99d2 0x130c2ff403b8b5a 0x277e274844693ab))) (q (q (w 0x27ae29484d90ae5 0x26b24fac6071515 0x140c4b949ad8d82 0x28761378ca09433) (w 0x181c4388d870dfd 0x12040728a3e8dff 0x28fe2a2847690e3 0x365a520c60f0df9)) (q (w 0x237c4d084810a2a 0xdfc16c838508ee 0x294e22882db06f2 0x96c0e383131415) (w 0x2c3c33581ef0d22 0x176431b8501139a 0x4144d287b683df 0x5540528ae50282))))) (q (q (q (q (w 0x18f42e183750ef6 0x22ec751866f0c6a 0x1f3440f828d03de 0x130c26084b5098a) (w 0x17641f78aef0ab6 0x15343e287bb026e 0x11f424184671b2e 0xb343da82dd0902)) (q (w 0xe141bf8c5d05b2 0x140c14e871f06f2 0x114415289a0814b 0x130425a81ee8283) (w 0x1ed425984450f8a 0xfbc16d82d7059a 0x1eda0aac3ef0ab6 0x365c0aa89bb1752))) (q (q (w 0x22ec152884710e2 0xb64239869b0db2 0xde41c2837f05b6 0x119405241558282) (w 0x31aa052c50302aa 0x2c3c2ad86910626 0x9ac1a5415587de 0x1e340aa8d1d05c2)) (q (w 0x35f433581c70f16 0xfbc14f82a30c6e 0x1f143dd865d1176 0x11f424186d91b2e) (w 0x29423784770902 0xb343da86650282 0xe141bf82db05b2 0x112a052c80306f2)))) (q (q (q (w 0x198a0a0c4790d9e 0x5562df85b90402 0x130c0f7c6df15b5 0xc4e3ce803a84b7) (w 0xb2a232c285103d 0x1112280c2c51456 0x365c3e286d308f2 0x2d8c25988e109a2)) (q (w 0xa1c14287cd002a 0x317416d82d704de 0x198e1bc838506fe 0x333a3bdc6d30889) (w 0x19942e285d314de 0x207c3688cce903f 0x294c401481f8ba6 0x140c70b88bb0db2))) (q (q (w 0x269605287cd12e2 0xe141bf87ad18b9 0x133a3d6c9a506f2 0x1f143dc87bb134e) (w 0x1edc5c5828f0bca 0x1b642dc85c51c72 0x1b9c45d86350c7e 0x291c395868d0d22)) (q (w 0xb6416682dd0e52 0x294615880105ae 0xde41bf87ad1b2e 0x152c46c40a5870a) (w 0x2cd435286ab09f2 0x1edc5298b8b10aa 0x140c28a88471c72 0x317416b8665014a)))))) (q (q (q (q (q (w 0x365c4d286cd0cc6 0xe141bc837f0f5a 0x23843e640a59142 0x133e1f78a230ab6) (w 0x11cc24187bb0f6e 0x1b5c62e82db05b2 0x14c46cb88a10a06 0xdfc1bc80a50f9e)) (q (w 0x31722a5c38505ae 0x14c46cb8503099e 0xdfc1bc80a50f9e 0x26ea267c38505ae) (w 0x119c3db84cf15e2 0xe141bf88a10a96 0x11946e744cf86f2 0x17fc2b18ccf029e))) (q (q (w 0x1edc51187cd0986 0x1eec3e283ef1142 0x120c23e89a11b2e 0x133c23684770902) (w 0x317422882db05b2 0x1b5c1bc838506fe 0x29640180a50f9e 0x1132232c2af1559)) (q (w 0x200a267c6d30966 0x207c01a87c50912 0x152416e82d71142 0xe144dd80a519e2) (w 0x1f145ef837906fe 0xb742a4881f006a 0x29467882db05ae 0x22841bc837f070a)))) (q (q (q (w 0x9cc0fc8a0a8a97 0x7e626984bf04e2 0x12dc6cb8487088d 0x2f7c45044d38966) (w 0x14142ad4663890e 0x198c6cb87ad87de 0x1f1416d82d709a6 0x15243e685d9006a)) (q (w 0xde41bf80a519e2 0x134e401854b070a 0x79c0df81711141 0x95c35c895b0de2) (w 0x22ec34c86d50462 0xbcc18a845305aa 0x39cc36785a10f32 0x181c30787cf0a16))) (q (q (w 0x1bf46b6855b199e 0x1ed416e8adb0e02 0x1af416d82d7059a 0x1f342ec80350f8a) (w 0xdfc0528cf10a92 0xfbc269838506f2 0x133c45042318a96 0xb6c16b823104af)) (q (w 0x33c42ec80350f8a 0xe141bc837f014a 0x198c6cb42318a96 0x1f1416d82d70462) (w 0x29467885d9006a 0x152c1c2837906fe 0x121c4ef42319006 0x328c0f6882685ab))))) (q (q (q (q (w 0x114e37c866b0ce2 0x79c2d081711125 0x181c30488f7199e 0x143c42384530e06) (w 0xfbc2ad811d0a16 0x11342438d9709fa 0xb7445086d317be 0xb6c16b82cd0f6a)) (q (w 0x176401a87c50d7a 0x1b7c3e788030a96 0x33c42a487cd0462 0xe141bc837f014a) (w 0x176401a87c504ae 0xb6c0528cf10a96 0xe1416b837f06f2 0x8c62978e08814b))) (q (q (w 0x116a12bc5291c11 0x7e447442cd8d26 0x182436f8a8b1cba 0xde6268898083f3) (w 0xe1602f806b1109 0x114e36389d10875 0x10fa22dc4cb1075 0xf34059443f865e)) (q (w 0x14f41a244cf8176 0x378c64180f689a7 0x136427287308a93 0x3da331c5730aee) (w 0x11f422580311a1a 0x1be649086cf0856 0x11cc24f83cf1dc1 0x1ed636c842b1a92)))) (q (q (q (w 0x1ede1e883d508dd 0x3a37cc6f91031 0x2c4a40fc4f109c2 0x28ea413c6d9065e) (w 0x22da442c9531c56 0xc468088bb8da6 0x127c67d888491b3 0x22124d2c9490d7e)) (q (w 0x22164a486bf02be 0xf541b881910839 0x221467d85e50792 0x11244d28ce1194a) (w 0x57c46c82f51176 0xc601882df0856 0x226c018847d1031 0x33da018c9210df2))) (q (q (w 0x2e2c45b419189ca 0xc649080311032 0x2f7a08dc4a50235 0x184438143d5885e) (w 0x76c59946f984e6 0x22ee09f88b6910b 0x3dc6cf85bd01dd 0x152445b8e4702d6)) (q (w 0xc449088bb090e 0xc644d881911a2 0x21742a4c4cb1b95 0x89c5aa8dbe9137) (w 0x8ac0d248bb8d92 0x180e194860291b3 0x2efa4d2c1bd1b9d 0xac5ff49bb850e))))))))) (q (q (q (q (q (q (q (q (w 0xb546cf80fd0892 0x1d2465549d189d2 0x187c2f4868a93bf 0x294e07084729447) (w 0x298e1bb838109f9 0x1b8424e81210e01 0x39cc3d3855d084e 0x37422e449d8996)) (q (w 0x288444e4a65862e 0x73c03e4a2184de 0x40451081250e0a 0x210445b87790ee6) (w 0x143c286855706ea 0x1f6c3b38a650a0a 0x22cc2658c871b5e 0x22d41ef849d07de))) (q (q (w 0x227c45784510a7e 0x1de4080812680fb 0x163c1ba8021003e 0x22b200fc2e91bb2) (w 0x22744b4874b1ba2 0x227c2ad85030a16 0x40636e84cb0cca 0x22bc44f801f00f9)) (q (w 0x4a40608124803f 0x1f42ab881280fb 0x7a001c0030732 0xdd43b980031b96) (w 0x1824459810107be 0x1a4437086130c2a 0x22dc64387010e0a 0x227c6028b631b5e)))) (q (q (q (w 0xcfc45586c3115e 0x21143fe40038996 0x3384191800e803f 0x22845428aaa80fb) (w 0x398c36c879f05da 0x3a4436485810ff6 0x3062e28beb10fe 0x17647488cfb1145)) (q (w 0xe7c75c41018cca 0x381a092c49f0792 0x136475c41278602 0x102c1ff8eb88253) (w 0xbb6073878e839f 0x2102180c205037d 0x1b94587439981ca 0x1e6c3ce87871a3e))) (q (q (w 0xc4e18987888817 0x352407580e911bd 0x13d431187f8893b 0x29f423785431d72) (w 0xff42048eb88ecf 0x2c4427685728ee7 0x14a43b944ed9686 0xc023bcc5730af2)) (q (w 0x97c345868903c2 0x1e2610f817a8603 0x1de45a181910251 0x153c75c477988f2) (w 0xd940e18da28a9f 0x22b21b2c6bf0c1a 0x18361878329149a 0x79c38288f70e01))))) (q (q (q (q (w 0x9d2382c26f1636 0x2bfa13ac29f0546 0x20823c7c5030a1a 0x102c01d47f9829e) (w 0x237e56d88aa8817 0x9a435c84af0de9 0x1bd610e855c84d3 0x29c24b4c4051b25)) (q (w 0x3ae2510c21b1782 0x209c3018b1505ea 0x278c09446038856 0x38c4367887915ee) (w 0x4a623c842b0c06 0x180e36788611d71 0x1b3c30184d90891 0x4a40d78c05104e))) (q (q (w 0x1ae2094c42b08f2 0x112c25187b5018e 0x1b64367842b0892 0x1b6421f40c78b02) (w 0x187e30f8dbe887f 0x31c21f8eb91dc2 0x22cc7318ed51142 0x6bc2ec858110fe)) (q (w 0x31e36785c51146 0x33ec194812506d1 0x13846ca88208f6b 0x103c20287db1d72) (w 0x21e457b84b307ba 0x21846db87fc90c3 0x21e43da8e9110fe 0x31e2e280c705f6)))) (q (q (q (w 0x33fc3dac0770ff9 0x278e73f82ec90c3 0x3ae429e8e491081 0x103c20283c90fb6) (w 0x33ec281886107ba 0x30145f58e3110fe 0x11f43fe40c7818e 0x180a063c0c710c3)) (q (w 0x2fac08088270a52 0x11e409488b31d22 0x31e21580c71152 0x22d2080c9351335) (w 0x355419d41299a66 0x176445945299ace 0xd44524a659146 0x12042438a71914e))) (q (q (w 0x3456280f694eb 0x2a16038887e94f7 0x34c45980c30e41 0x34742cc87770cfe) (w 0xb841738aa51a3e 0x10ec21e809f05be 0x22943ef88a3023a 0x1acc21584830196)) (q (w 0x11dc2378265083e 0x227c07281430292 0x49425983dd115e 0x141c1e683c70766) (w 0x170a061c5151082 0x2a941cd862912b2 0x22cc2ec843b0cd6 0x181c3ef88a51146)))))) (q (q (q (q (q (w 0x18944d7889c8197 0x107c35987150196 0x4b413286af0d42 0x3940a1814908ee) (w 0xf2c09284b307ba 0x156a065c3cd078e 0x32c42082e78a2a 0xe7c25983dd09f2)) (q (w 0x32e3fe83811152 0x10f6215847d08d9 0x1f6c07281511081 0x32c24183fb08de) (w 0x22a409287fd087a 0x120c4f740cb878e 0x1c560a887fd1082 0xfec45487db0f66))) (q (q (w 0x14fc09283dd07ee 0x1e8444e4721878e 0x2d743ed47778a7e 0x1ece1ee856302a2) (w 0x6bc60286d91789 0x12cc3d949598b8a 0x210417687771152 0x4941e3846f01ca)) (q (w 0x313444e47b38a7e 0x8d443f49ef8a7e 0x2cc0408bac9513 0x994081812b135e) (w 0x11f40a1814909f2 0xe7c09287b301ca 0x1ff41e683810a7e 0x106c1cd866f0416)))) (q (q (q (w 0x1b6454487511166 0xf1c390895907ba 0x227429f83cb0aa2 0x1c2406187fc8103) (w 0x22dc04080cb0e0e 0xf742b189ef0ab6 0x14fc2a886f70966 0x22a443887fc8103)) (q (w 0x20629f83c70102 0xb9a061c7770ff9 0x30c45484b307ba 0x29a43a3889c8197) (w 0xf2c06588b70dae 0x2102065c1250a7e 0x38da040c0cb0102 0x1a6c20987510c4a))) (q (q (w 0x32e23784770906 0x169416f82e51769 0x104c4c483430cca 0x99618783dd1146) (w 0x32c132848301f5 0x24404b89af1782 0x3940a18145015a 0x54c42087db113a)) (q (w 0x12cc1ee8563029e 0x1284252853f024a 0xe7c75c84e31042 0x2f3c4548ee7114a) (w 0x36543ed40ad8102 0xf7406080cb881e 0x138c410853f0966 0x2f3c454839f1d72))))) (q (q (q (q (w 0x21fa132c0ad0102 0x6bc602861d1176 0x2b4132841305cf 0x2045e78ee7073e) (w 0x287414b40818ffa 0x2a405786d9068a 0x1b7c20a81af150a 0x39409284a50286)) (q (w 0x261c4208d2b114e 0x22a425988b507ba 0x1ff41cf84f70702 0x3a42056c08109f6) (w 0x27c443587d7081e 0x210407280ad0906 0xf746958987114e 0x22a445a81250966))) (q (q (w 0x13dc25087fd094a 0x1cda056c081073e 0x21fc63b867b0ce6 0xbb41948e311d22) (w 0x1b5c24184711ace 0x37443a5889c815f 0x2bc20981af04cb 0x128c25087fd024a)) (q (w 0x2041cf84f70702 0xce2057c0ad116e 0x6bc602895710a6 0x65443f46738826) (w 0x3a9233dc89d0e96 0x9244bd854b1636 0x6ac0b3816d030a 0x1d419f8229035a)))) (q (q (q (w 0x3a445f5889d0b26 0x19ec459841910fe 0x2b445b80af0ce6 0xe0425184a50ffa) (w 0x2041cf84f709f6 0x56c14d40ad8b8a 0xb2c73d82c904be 0x2be44e887f0456)) (q (w 0x1dcc26e816d8ffa 0x228c60285d91166 0x15a42b68081073e 0x99c3fe429b815a) (w 0x2b6056829b10fe 0xa6e1fb8b151d71 0x3ae43b983f714c9 0x152e056839f09b2))) (q (q (w 0x210408182a7028d 0x61c4c388a1113a 0x255c20e8e5b116e 0x13f41e583c7079a) (w 0x22d41cf81251d72 0x3b0c2a588a90102 0x16042ec88b30d9e 0x2b4451887f1daa)) (q (w 0x1c1e2e28c05035e 0xe043398d2b116d 0xe7c25983dd0e0e 0x31c453854b1152) (w 0x16045374673815a 0x17145f582fb0d9e 0x12cc1ee80cb0e0f 0x152c4548081073e))))))) (q (q (q (q (q (q (w 0x2b427088210ce6 0x1c240658e908e13 0x12cc1ee84e11042 0x19cc056854b1152) (w 0xfe43838e908197 0x2b433980cb1d72 0x2b12056c081073e 0x52434e86af1352)) (q (w 0x22dc36a82af0e82 0x22744d9855b0a1a 0x22a455f88410ffa 0x3ae41e583cd07ee) (w 0xcfc1cf84b307ba 0x49467d88a7086e 0x19ac51c87608197 0x1b5415787410c6a))) (q (q (w 0x26cc2ad850d116e 0x2afc42087fd113a 0x10b426c84a31152 0x10dc67d88a70196) (w 0x2b409284b307ba 0x32e19f8081116a 0x11b42a5c4830ff9 0xa6c19484f70942)) (q (w 0x229401a88a70db2 0x2041cf81250196 0x2b72065c8b3015a 0x1b641a282ed1b5a) (w 0x13644528035114e 0x2b41cf81251d72 0x241214dc5690ffa 0x1b84371820d041e)))) (q (q (q (w 0x182456d86710d22 0x29ec76a837e841f 0x2ce401a8841114a 0x61c36c88b7114e) (w 0x177c20e85b91ba6 0x227c10788ab0b02 0xf2c1d983dd115e 0x2b741ff87db078e)) (q (w 0x2b425985690536 0x228c04088b51166 0x2a1a14dc7fd0196 0x50a110c22118d2) (w 0x4ae03f812b158a 0x170c2218d9f1531 0x1a743568a2b0b42 0x182439b88f91156))) (q (q (w 0x894338875f0c0e 0x88409580b30416 0x210445b86d515c2 0x12cc1ee8abf1ada) (w 0xf341e588a91146 0x13dc531841b150a 0xa6c69384130702 0x4943fe839f0196)) (q (w 0x20445a88b3015a 0x229c36c843c8257 0x349c1c084f70256 0xe7c092829b0826) (w 0x32e3fe80cb0102 0xc3c1a1816d1549 0xd445386d908da 0x136426e84a1114a))))) (q (q (q (q (w 0x15a420687731146 0xe7c09283dd0ada 0x4ae06580ad0102 0x261c0b6c265116d) (w 0x3742110c0e51082 0x8843fe429b8e96 0x4ba1ffc6d9068a 0x210407281430152)) (q (w 0x2d8c137855b0a2a 0x128c1ff8495094a 0x49445a80cb1152 0xe0420a83dd0966) (w 0x20427d839f09ee 0x13dc251816d0256 0x32c040839f0256 0x1c542b1416d824a))) (q (q (w 0x5b420783290fb6 0x32c09284b307ba 0xd120b6c12b1152 0x128c3fe847d0442) (w 0x10f43fe42218db2 0x5b436c8125078e 0xffc1108eb887ff 0x32c1cf812502da)) (q (w 0x20445a812b1152 0x886251826482db 0x88427e85fb1139 0x156c28688b70daa) (w 0x5b44538abf1082 0xe7c09284b307ba 0x20409588a90196 0xa941cd89e88197)))) (q (q (q (w 0x27a2095c841116e 0x21c4095416d854a 0x37fc44e412b9ace 0x2194459817d10fe) (w 0x181c2cc88ab0c12 0x22dc34d86a71516 0x8862418101068a 0x22a4132c1510ac5)) (q (w 0xf74207840d0fb6 0xbb42418b4487ff 0xd341a984a10442 0x4941cf830f00fa) (w 0x22d425980cb115a 0x4ac75c42218102 0x21041ff839f07ee 0x120c110846f01ca))) (q (q (w 0x20445a80cb024a 0xfec75c412b8966 0x54445b87db1ace 0x4ac4548563130e) (w 0x88423780e51082 0x49425983dd0906 0x1ff404088b5073e 0x13404881428257)) (q (w 0x2c6c14b40919312 0x51423782030152 0x210407280910286 0x20454280cb024a) (w 0x1384252812b0ffa 0x22dc3a58e968153 0x100475c80a90a2a 0x11ba054c22f073e)))))) (q (q (q (q (q (w 0x11f442080e50122 0x49441084fb029e 0x154409580cb0102 0x244054889c8123) (w 0xe7c2008eb9094a 0x12cc1ee85630ab6 0x11f423740918ffa 0xf1c42084f701ca)) (q (w 0x1f6c20a81510702 0x15442b187fd0122 0xe7c09284b307ba 0x268a048c12b0102) (w 0x2bc45540a981ca 0x1c9c1398b2b132a 0x22dc36f8b63054a 0x210425689891ace))) (q (q (w 0x4ac1cf889f0152 0x22943b984a5092e 0x13b44108c870ef2 0x22a42b681250ad2) (w 0x32c45680ad0122 0x12cc04088b50d7a 0x12b43fe40918ffa 0xb1c44e40a99312)) (q (w 0x2d8c70b826f053a 0x82c0548d67116e 0x321c37c88b90cde 0x1374452882112f2) (w 0xf7444f849709b2 0x2b435e81250966 0x4ac45180911166 0x20445a80cb115a)))) (q (q (q (w 0x263c4c140a98ada 0xa742f9889c815f 0xe6c70b826f0cde 0xf2c05788b716c6) (w 0x15b40548eb90e62 0xe7c09284b307ba 0x4ac04888b3015a 0x20445a80cb115a)) (q (w 0x385c0e682748153 0x260c45b8b6318de 0x298c27b811d0856 0x2a42098d270702) (w 0xe7c25983dd115e 0x4ac04888b3015a 0x20445a80cb115a 0xe0443084f68153))) (q (q (w 0x24405485690826 0x246040839f0256 0x359420d84891689 0x210444e87fd158a) (w 0xabc0a48147020a 0xecc1e688410e0a 0x13844548eb9157e 0x12cc1ee889f09d2)) (q (w 0xd4452839f024a 0x2b43328091114e 0x227404088b50d7a 0x2dd44cb8ec08153) (w 0xabc42080db10fe 0x3ae41fb88f91146 0xe7c259856d09b2 0x2444538035114a))))) (q (q (q (q (w 0x22b404088b5015a 0x112a095c89d0196 0x2b143a082fd0d36 0xabc0a381451c9e) (w 0x104c42087fd0912 0x2afc25184a50942 0x4ac45484fd14c6 0x12cc1ee889d0152)) (q (w 0x2294065839f024a 0x2b404888a7006a 0x1dca054c0810cca 0x19e4164412b89b2) (w 0x2274157874b0e7a 0x4ac4548abf1082 0x12cc1ee80a91166 0x229c01a88a5024a))) (q (q (w 0x345a054c0ad0122 0x2c3c307866f041a 0x22cc1cd8c870fb6 0x13640958821039e) (w 0x73469588a909d2 0x22dc36f8b631516 0x229c01a88a50152 0x2b406588ad0122)) (q (w 0x227c04088b50d7a 0x20625983dd115e 0x2461e583c7015d 0x11ba054c57d0789) (w 0x2b628185150732 0x3ea057ca471165 0x11cc34d844506ba 0x11ec215808113c6)))) (q (q (q (w 0xdc42f680ae8197 0x2be45680770196 0x162c2c786671a6d 0xee4259844505be) (w 0x53c2b0855d1ac2 0x386421580c71042 0x22ac44f847d0d96 0x49645a853f1806)) (q (w 0x325430c86450f79 0x22940cb88a88257 0xe4c1c682eb0ab6 0x51616f88b50a7e) (w 0xbbc0cb83ef1151 0xb7c45a853f114a 0x18342a58eb0828f 0x19c41ee8147154a))) (q (q (w 0x282c3cb81c310fe 0xb7c01281450f0a 0x18f41cd89a70b16 0x227c33280570c7e) (w 0x1a44395891b115e 0x14fc15287290dca 0x51e2c28973116a 0xf7443f85ed11a5)) (q (w 0xbb407a41499166 0xb4c3ed88451586 0x12cc26281511042 0x120c0a4855b0ac2) (w 0x25cc45a853f0ffa 0x285c115889c81eb 0x3d44548d6f10fe 0x1cac31a8aa505ca)))))))) (q (q (q (q (q (q (w 0x16144b988b5054a 0x3d616f81471166 0x65c45481250ff9 0x1ca437286910e56) (w 0x25cc45a853f054a 0x5262f6887e824b 0xb7c09280f51149 0x72c09540f58b0a)) (q (w 0x227c07a858b0b1e 0x1a44395891b115e 0x25cc15287290dca 0x139c5d040f5828e) (w 0xe441cb855b1152 0x2294503858b0c0e 0x22cc07a837d028a 0x1b7445a897d028e))) (q (q (w 0x25cc15287290d22 0x2104083882081eb 0x140c28a84c50962 0x3742092c5610ac6) (w 0x14f4420412b926a 0x21aa0a2c1510e2a 0x2f044ba414785da 0x36ec09541978ea2)) (q (w 0x171437487430c9a 0x492095c53f0182 0x1f6c21886eb028a 0xf74040840f05c6) (w 0x1dc1b88d3f1152 0x3042e28483141a 0xca443f80c7114a 0x38c409588b70a7e)))) (q (q (q (w 0x220475c41258ffa 0x25a434586570102 0x17143a88a21032e 0x14fc06081250c3a) (w 0x150c75c40c1913a 0x3a445041258a7a 0x22743a88a208257 0x8e01182ce8387)) (q (w 0x195c75c80811d55 0x1d440cb89690d16 0x18742f381c3113a 0x4945cd41978d92) (w 0x53c42087fd01ca 0x22a420c84c50ac6 0x2f0415d82d30ea6 0xdec375871b0e26))) (q (q (w 0xf7444e853f0702 0xe6c45b41c38102 0x3424101cb3b039f 0x130425a84c51042) (w 0x1f6c45487150ac6 0xf2c1fd83f70f62 0x3ae403e83b30792 0x22cc2c280c1113e)) (q (w 0x21e445283dd032e 0x88637b853f0102 0x1f6c38d82b905a5 0x100c20386ad1152) (w 0x1b240e182211502 0x22941ee889d032e 0x70e29f808110f2 0x13144108e5f0405))))) (q (q (q (q (w 0x1c542b184c1096a 0xfdc3d887db1152 0xecc1e483cb07f6 0x30444f8eb900fa) (w 0x65c45986c90b0a 0x20443c88a507ba 0xe6a101c6f70a7e 0x2ec4110c6350f62)) (q (w 0x29f445b88410a2a 0x30441082d31cbe 0x22cc29f889d0d92 0x21ac0e74275832e) (w 0x1ff43358c4d01ca 0x14fc2b1814f1082 0x9d426288b30182 0x10c443c88a5032e))) (q (q (w 0x135a0e7c89d0a7e 0x73c454847f0ea6 0x70c30383a10406 0x227429f83dd0102) (w 0x135c4af854e8387 0x73e29f847f0ea6 0x80e36b8e551cc9 0x1abc3c784c50ab5)) (q (w 0x1c64389877105a6 0xfd400f429798ca 0x70c19f8371052e 0x22940e788a91166) (w 0x1b2444e88790182 0x152c29f81970442 0x227429f8203116e 0x30646228b3a803f)))) (q (q (q (w 0x309442081250e2a 0x1614060889f07ea 0x14fc0cb82211166 0x3ac66642978dee) (w 0x11dc2cc859b01d2 0x1c6c35286ad0d5e 0x26bc75142cf8d92 0xb3c30386290cda)) (q (w 0x26e29f81250136 0x26c167cc531081 0x22dc14b87db0442 0x22cc1d9801f0e8e) (w 0x73c45480c1032e 0x14fc43c88a5113a 0x14fc75c807d0386 0x5f403a8eb4803f))) (q (q (w 0x9ec31b85ad0112 0x5dc0b388b7051a 0x1d1c016871b115a 0x1ab42bd85810b3a) (w 0x2a0417b895f0762 0x3040cb88b30c4e 0x39bc420409b8d92 0x1d1c45b81df012e)) (q (w 0x5de5e08219051a 0x77e10c809703bd 0x145445b8ebb1801 0x21040a78acf0a06) (w 0xb4c262817703be 0x22940cb828d1782 0x1b2444e853f10f2 0x35d40898d7082ef)))))) (q (q (q (q (w 0x21040928a7d1486 0x884336820b18a6 0x1c6c45b86070c52 0x65c4598177136a) (w 0xe04364889d0182 0x44e375853f0862 0x1f6c1fa82b904e9 0x22a404d801f0226)) (q (w 0x14fc43c88a5039e 0x70c44e81971166 0x26e07280fa803f 0x44e420848300e6) (w 0x54c0a787fd0fb6 0x208429f84b30ac6 0x1ff20bbc01f09c6 0x208429f814f0226))) (q (q (w 0x10ea089c01f09c6 0x552011c94b0046 0x22b436c83290b02 0x313429382210076) (w 0xcfc29f8451026e 0x1e6c1c081970182 0x227c45784970f0e 0x1d1c36b8e5882ab)) (q (w 0x1a5c0aa8ace839f 0xf8c3ed80230226 0x5dc42083eb07ea 0x1f7c0e788b71cde) (w 0x137c24f8821114a 0x22bc24b86eb09c6 0x22742c2833f0a7e 0x65c459801f0966)))) (q (q (w 0x160420588ac8047 0x10dc27c8a810af6 0xcfc22888af113e 0x8842a886c90182) (w 0x22cc1f183eb0a7e 0x1f41b44113832e 0x55623d8dc305f6 0x1ff43ed84831651)) (w 0x44c17b856302a6 0x1544259811d09f2 0x44e29f8155114a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,564555064188138979091760513053),(3,314468809833471633322033012780),(4,3837386685927331012624),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,4280131071041754701829),(15,9335097462319430049972),(17,76473118411320221213556833),(19,16980287575),(24,139649050722388),(26,6980034645),(28,2150187986168168849249794175631432),(29,807170154911494033511581073480),(36,1035941177416278159),(40,3910970979345934680080),(43,172882718493950380656316639959931215446047),(52,7969916788280344584325),(60,67),(61,4612140924325849178129),(62,981902929958609095),(64,14832771252),(65,596741507091464576815783280772),(67,633897237842002364171157373028),(70,10201579644),(72,77380661294731738014687439),(76,71939277553794800009076881),(77,972895727683575944),(79,454914145604223049),(80,141303419248764),(82,80273342496881),(84,563012082741321796),(85,4612194980717128228937),(86,534855084039809950317634396255),(87,2564879737523364389785976109488351777703837758),(88,8744279165676485886020),(90,1153027620096778399),(94,140750441848991),(95,16979255381),(96,139101711269993),(97,16980385972),(99,118211795648617),(100,436896998113927190),(101,64987622058624554737500313),(107,8264902537481343279200),(122,54406347878127773246275615),(128,77076990962261834711072918),(133,9224371956933029240979),(136,118758464233607),(137,344404307581086522212977898145566383939613),(138,77076658808259823610937486),(141,995397782834733202),(146,1004420928095289503),(147,1031448024223228109),(148,1135011022026825820),(149,7932910687049342828676),(152,549711875004376708953995944086),(159,8265100717857529208985),(160,8449622213886928896196),(162,542282724386283776043972304913),(163,69823399128562964693721220),(164,132506789159092),(170,626467786025530756280627101897),(171,92919001432199),(172,8892371081156141301896),(173,1085493417432424617),(174,74357498236005667703169159),(176,160531650748420),(182,69827377872927),(191,508963939410526255),(196,73753182891143744342892677),(197,8449514115399096279176),(200,9445818456959042101453),(202,1153061705292783773),(204,990910679572619397),(211,8043730788922128744582),(215,126457260441705),(216,1769972931565568044),(219,131956831617129),(221,1842023930479697924),(222,77379812776016898638127273),(223,12483674284),(225,9335097462318691852468),(228,77077913330979720920457388),(231,77078356178959722744570049),(234,9445872513900143747292),(236,126457260212329),(244,508963937866604583),(247,572025879736918108),(248,313080715180081920597080500675855549800514),(251,105015844151468),(252,314474553079791146386330239005),(254,140750441799847),(255,67705712652168438530211936),(257,77380661434350473288736961),(259,9003051565391419875492),(263,170159960956102633712412000536003481190417),(270,711654512695975969),(274,106115355779217),(275,1139543212379906212),(280,74357239914028594649227399),(282,1153060605781155999),(286,77077544414117043620905126),(287,12617949348),(292,69822882543159460287029401),(293,8523538463),(296,3800452665382795730983),(299,74357239927539943622721671),(300,37783211994021602703802396),(301,4686036006804833181781),(305,8892344059559182409885),(306,436899746758778897),(307,123708548391065),(308,628949711360505988119847649435),(309,10268885001),(320,139100905914525),(327,1040457421158785193),(330,1842008532686258180),(331,344403808613478339130999934354962946572305),(333,9408965510005369061569),(336,9408852905719624179910),(344,125357748912233),(347,139650795937950),(358,67625804152854),(359,810734802869010529),(360,6308945987),(361,16980090908),(362,1013427027301343385),(363,108311694327940),(364,109411205955716),(365,116008275722372),(366,124804368744580),(369,1085487370991116421),(371,76473450376144107915870313),(374,968372886200049796),(376,2292174759029812583532866251702276),(377,802216581217963559589350285382),(380,76774168810667520975085650),(384,77380144830929270763659440),(385,1080922741421121609),(387,954875284611965060),(388,563017030140862524),(389,1026937276696404100),(390,1026937276964839556),(393,149741855825782718108923087000120150310956),(397,1148541612990996637),(398,2150158273188931589491075288940550),(399,12027736546106405347334),(400,12027736550504854511622),(402,9408884439714182586569),(409,9076811516241478590662),(411,125357211328585),(412,963883583378350214),(413,1035941177416278150),(414,1035945575865442438),(416,67706081587036716098314325),(418,9076798003793396162710),(423,8117526774615044055221),(426,554003234286264358),(427,8412674663849934520452),(428,1148541612991152309),(431,139102516584605),(434,572019281996062765),(435,9371657643955940237345),(438,1139536613296570549),(442,15053020595190753755202),(444,6678284360167321051165),(446,3837377684775725842509),(447,113809252466820),(449,572025878461669447),(450,7895967656007152246870),(451,572025877991931983),(452,4686035998007800537161),(455,468425493705203782),(461,1080990366486749295),(479,572019280922140745),(480,900825486174462033),(481,9445818439365111021737),(482,563012082607079492),(490,972894630655205523),(492,77077212323189069018554518),(496,9408979020803177095327),(498,436900846203306001),(500,83019436843090),(505,481942341511979081),(517,11601929388159614719231963237096852502782574919746),(523,131956697530473),(525,1080987069898621072),(526,1071984270166769830),(532,131956831944809),(540,131956697727081),(542,9076798001594171441305),(543,8892375605650516533455),(544,50583239688212),(547,120960776315076),(551,1130537661654302933),(553,31435797966661147733557284),(557,9371648620263943970909),(559,1153027620096778385),(560,16577372324),(561,563013732343971899),(562,9408708775685389541521),(564,139103322169557),(567,999917878962077846),(570,1013428127551529110),(584,74357461301979076927676551),(589,9335137974922853712048),(590,74357461301979627019034756),(595,5152341173534668555024111376777366),(596,1157563659545469103),(598,999917878961709191),(604,1103503968993730758),(606,574474001627545014367587459225),(612,1153054008711487647),(614,628947897750361596845895303334),(615,932341889620869256),(617,9076784491345179041942),(618,2150173130585465956269840052797468),(619,9445872500154771898583),(633,139102583783508),(637,1135030266232471708),(639,4280113054993776877613),(640,1153027620096917669),(651,572007736318550042),(656,9445872508950931841197),(658,6087948019062444695620),(659,2555846082063747991168796903096350),(660,5172623584951930333818784113606856),(667,8302025743848468717727),(671,16980295860),(676,563003285573984285),(677,119311441666228),(690,9445872513900143747260),(691,77681785922458677188673678),(696,1148557007496159389),(703,92919404109959),(705,15436906723),(708,65289853135170859092639781),(712,35062833733975160203681865),(713,9408879935013365555335),(714,70125630574459423940616337),(715,1139543211977121945),(718,1062977070777794724),(721,9298240002967754580101),(723,4095650118955552137298),(724,4021867623168180863004),(727,8265105231901711605910),(729,70126220964851972092272793),(730,77380144848956314797605031),(731,126459139588201),(734,8412688192242479177875),(736,8523422693281852891271),(743,4169428079254102941764),(761,1153027620231151665),(762,4169450606598088532013),(766,33551713361930227492012060),(767,815220259614924892),(768,6494042136800291659911),(769,567044548113810799563835556020),(770,8412706195644597207197),(774,64987179291719239797186661),(779,9408979023553701093557),(781,307042076882518952194490089516),(783,9003096602489420095684),(790,1135039063399366828),(791,1080994217999302828),(792,1135039063399170220),(793,1135037413527748780),(803,906210496653181138927253831743),(804,1085493417432490153),(805,13503584176538181550126),(807,71939609662750368669941926),(814,131956832010345),(816,1080995317645164718),(817,633894821650777292974023311559),(820,58337607344201802940522545),(827,572025878663045180),(829,140203907252381),(830,131954818482281),(832,77380144848956864553672879),(833,140200551743647),(835,77380144848943670346776751),(839,508962288800735305),(877,3910970977696532963332),(889,74357940935341590908985522),(890,5829873768005435637852),(892,563012082002665501),(895,623994324093756105476042342516),(897,68726725247036),(903,4612109407376003186714),(908,1153060608667254972),(910,1031430429688086685),(918,77682892848727232232439986),(919,309520072839564499570345345060),(926,1153061708313116862),(927,4949482416688578056022604863799428),(940,9408965512751395758175),(945,8191210140077953040531),(946,1751958533056086060),(947,42540427911499420668343330448403046550),(948,1153027620096827559),(949,1823994134176776196),(950,959366236768223379),(951,3984965149814021595204),(957,8117540287063797563573),(959,1148541612991094953),(961,3350821),(962,14352044320389790793794),(963,14499618272979467206722),(964,68915892971991565893673092),(965,1819512527466643500),(966,1842030525603495980),(969,37783101295547713162223652),(970,179776997064803),(972,3252549),(974,3252551),(975,9335097462319832473769),(976,1139534415212847257),(977,15101141145),(978,14942340130748496445506),(979,14610298737421724516418),(980,1139534413736353961),(981,1153060604975915181),(982,4169401060405856100425),(983,549710667369995835210221011076),(986,110512999571593),(987,1076479072627450006),(988,1026900988382969956),(989,900800198816596040),(991,2271899778577775274351287710793789),(992,4169459613798752854093),(994,954843394345042004),(996,277332120402588641210264829996),(997,105562915258500),(998,1134987379439861884),(999,1143994578694602878),(1004,1148540514217754783),(1007,14228553845),(1008,657604719426961424),(1009,15638241481),(1012,6678482547141717557264),(1013,7121289985947379646558),(1014,1148524020670898357),(1020,810733701343485983),(1021,9003051565391755419781),(1024,572019281593229374),(1025,83572682702980),(1033,6308945939),(1038,572010485164728352),(1039,995412629462950021),(1042,86871619854359),(1043,8523409190731657134287),(1049,9408884439714182652111),(1050,106113073660028),(1054,1031430430090764457),(1058,810732054760718352),(1059,711649014467035166),(1066,869294245227520157),(1067,74357830281905344559308966),(1071,140203907358901),(1073,118761551667379),(1074,56631627399206),(1075,1080944183911415920),(1076,1040449724912705683),(1078,1139543210634780829),(1079,9445881518899099844731),(1080,1013428126947205273),(1081,1013428127148531847),(1082,9445872508951536099516),(1083,1148557008704118973),(1085,1031441426146336915),(1086,990910129817165977),(1089,4612208489316181753924),(1090,108312969576589),(1091,1044961021927006341),(1095,130300517253180),(1096,9371657627461319581781),(1097,9408654724793481027741),(1098,1010196854899879905402200621122),(1101,76772619284178523847843869),(1104,98965845491844),(1112,999917878962077875),(1125,508966138500735047),(1130,1008886589873487968),(1132,8892375584755768672420),(1134,4706043976286440924873786215661721),(1135,8412526014272147169372),(1136,4361203391989789400602839052197981),(1137,117660629925973),(1138,1080973868241920017),(1139,117110136520868),(1140,563017031214735420),(1141,53332153114655),(1142,76171218997795045942567068),(1143,1148541615004549255),(1144,139102583783528),(1145,4685981958111478079561),(1146,972885831676248197),(1147,37783470270965980770877486),(1149,20771540473460729793991271328740917277),(1153,126459139653737),(1156,139103254085719),(1165,8523595835),(1172,59847953106111429574983815),(1178,1148540514956050612),(1179,9408852905719489896601),(1185,69825297096763),(1190,72844274669414608440197254),(1197,309519165997544756919495245870),(1198,139100368961693),(1203,8818336396986193051784),(1205,1148557009375502524),(1206,99517413433477),(1207,2150170653798176453410861072367660),(1208,69827377741886),(1209,69827377741855),(1211,95118830051482),(1213,140200686117036),(1214,69825297276990),(1215,436900845800628241),(1216,6678284360167790911561),(1218,463922444504735766),(1219,69827377766431),(1221,5172638443557316751253578446143660),(1222,572024230469492798),(1223,1153061708313116883),(1224,1139531666501050578),(1225,9445746394417000456393),(1228,72846082571931021915398279),(1229,9408839395470833500310),(1230,1148536116774953113),(1231,572025879938170940),(1232,689133764974657566),(1234,9445777926759875256489),(1235,279807395833728110513388732462),(1236,9002984002601856082053),(1237,1067452076055724132),(1238,563000536660934676),(1239,106115691282591),(1240,495453140528439366),(1241,977380085454241864),(1243,7674552683927042113669),(1244,1040442026183917703),(1245,8855504620655411175605),(1246,77380661420846272550281435),(1247,423386199030833174),(1248,1148557007965921461),(1249,9408852909568586088641),(1250,1004404982089474194),(1251,8523726907),(1252,977365238222061640),(1253,65288635762665729982890014),(1254,508967237945262128),(1255,977365238222078024),(1256,9003024536647970824345),(1257,66498041377804351131869341),(1258,6678284366765464756309),(1259,73753182891143743537709225),(1260,74357498236005668642955430),(1261,8523368657784919367830),(1262,69827377872990),(1263,77077913376038260135559344),(1264,968384434159108228),(1265,66498853138133533345390743),(1266,77380661434358720095494308),(1267,463922444773285961),(1268,69827377872958),(1269,9445746396066469306581),(1270,990910679573217461),(1272,8191327264457543114887),(1273,1031445275242733721),(1274,130300651741276),(1275,68725651431484),(1276,106115355779241),(1277,990910679573176521),(1278,1153054008711545001),(1279,309520072839564499570345607236),(1280,9297920205609078169724),(1281,9335178535359059820653),(1282,60480052568102),(1283,16980549716),(1284,137997232881726),(1285,262470492037476332793191841836),(1287,1148557008704381135),(1288,134153036538003),(1289,99517480599709),(1290,9445872513898734166197),(1292,122604070346783),(1293,135802303979684),(1295,9408852893621573304462),(1297,77380144817418472820965545),(1298,1153060607526084765),(1299,131956832239721),(1300,8560262140434176327816),(1301,105015844151461),(1302,9445872508950931939516),(1303,8449622216635707965641),(1304,972894631259349149),(1305,131956697399401),(1306,1134990675491397717),(1307,8892375584755768656008),(1308,1031443076219551945),(1309,4280113056093489889316),(1310,8449622213886123122823),(1311,77078097766906256881344662),(1312,4612235521361185570893),(1314,77380587521269540660576461),(1315,572019281996005438),(1316,1040442026653720711),(1317,72846562326919316090921136),(1318,572019281996062790),(1319,8560158544446727987336),(1320,1153054008711561385),(1321,74356907868128918665109651),(1322,77380144857947019029061768),(1323,8892235973167320187016),(1324,1153060605781213341),(1325,609139345669368572183893950536),(1326,287234733948715501341150314518),(1327,74357940935342691024781490),(1328,73753367372096930460377261),(1329,1135030266232430748),(1330,131954818580585),(1331,2271904730338006202848682145497134),(1332,9445881522749001547998),(1333,4685981954811332124701),(1334,9408979023553499766974),(1336,117661972725864),(1337,139100905971886),(1338,1013429225250824296),(1339,1148555906575147164),(1340,563003286044188752),(1342,1139531116677685405),(1343,4888635188481643205678709427503273),(1345,9335097462319832735908),(1347,631419243692872868752778403999),(1348,1153060605781246111),(1349,69827377856604),(1350,1026930679088848965),(1351,508960090381426720),(1352,9445818464106941382829),(1353,140204578291884),(1354,1153027619291390109),(1355,508960090515308561),(1357,1067421839351775324),(1358,633901471333153050184327233708),(1359,58337681351856129391362140),(1361,74357940935341591244529842),(1362,1026930678283542597),(1364,1026937276696404133),(1365,1040433780048076967),(1366,869299194304995473),(1367,9076770979996407218326),(1368,436899746289025041),(1369,1013420428419604630),(1370,4538421519069932724292),(1371,106115557138606),(1372,103915996954781),(1373,1098977826559041693),(1374,563000536661000252),(1376,900799097895395409),(1377,990895282651799685),(1378,810735354369990788),(1379,69825297104947),(1380,4280081520999218651204),(1382,106115624206397),(1383,436900846605959197),(1384,572010484829167686),(1385,7121298999746523095205),(1386,9445881522749001547966),(1387,8560320698775009263749),(1388,563000536661114948),(1389,563017031214735452),(1390,168),(1391,7859114703555652665491),(1392,9408947493956987871391),(1393,4868332964281059952613237246247048),(1395,74659582035878196790231193),(1397,508960090515677213),(1398,5756068751473363353631),(1399,508960090515644448),(1401,1035941177416278183),(1402,76171329511625752231428252),(1404,1098997070764351684),(1405,9445818464106941358256),(1406,1026918033095172228),(1408,495453140528291910),(1409,4058752127208035762198),(1410,1153027620231094417),(1411,1031427681311695017),(1412,1153061705292939409),(1413,72846082639502610793832584),(1414,468429892288651341),(1418,1040455223679312073),(1419,1148541612991176885),(1420,77380661164107554523840542),(1421,106115557081245),(1422,454910297112125460),(1423,110511187476615),(1424,68726255427661),(1425,4686036008453026578461),(1426,572025877857533981),(1427,12147204133),(1429,314470321470415540720478142508),(1430,3837386689776091471910),(1431,118760477499525),(1435,9002983985007522160773),(1436,69827377684511),(1437,20605326119329653072614739004164243522),(1440,9445818456959444779215),(1441,9445818456959042117839),(1442,118760745934981),(1443,1035937877538299975),(1444,572025879938302012),(1445,7121289985947379671134),(1446,4612194982366663966756),(1447,9076843046387410083975),(1448,9408965512752537133215),(1449,4685981954812271992864),(1452,1153027619626934417),(1453,132504104681649),(1454,118757524643973),(1457,69827377725500),(1458,21104030009139818081447655068085469228),(1459,563007134804353069),(1460,75564874335441879278280861),(1461,103366240837765),(1462,436891499951816733),(1463,105014636109975),(1464,959366238379032733),(1465,8855473099851636269140),(1466,463918595878494230),(1467,4169450606599229276177),(1468,572025879736934494),(1469,636364051456599911014633447560),(1470,77077581330138582339649705),(1471,77380661366797577248817318),(1472,124807187701924),(1473,990898033041580186),(1474,572025879535558743),(1475,7785431306752970793092),(1476,15235195044),(1477,968391031027835033),(1478,1085493418036633764),(1479,77380144857962415681773744),(1480,8781695141207319584934),(1481,9408852906269715513494),(1482,508966136420106257),(1484,4058752127208035786790),(1486,77380661380311127124476073),(1487,125906229543045),(1488,76473782561672966145056988),(1489,851250156950691869),(1490,9408852906269715611798),(1491,117658348609669),(1492,968384432145899670),(1493,8560320698774204096645),(1495,7969952816526467080339),(1497,609139345669368582630597296297),(1498,9334935305787561263204),(1499,7859218307238809895077),(1500,7969952817076222886035),(1501,1153027619291496607),(1502,1080973871933423697),(1503,1135039063399170237),(1504,139101174472878),(1505,1135011022027219100),(1507,9002984002601855557765),(1508,9002984002601855688837),(1509,118210990121110),(1511,1139534415615606964),(1512,9297875169613139968124),(1513,1153054008711487661),(1514,77380661375799826956148886),(1515,9298185943824139460677),(1516,7896021713497137275014),(1517,125355601207437),(1518,16577429685),(1519,972894631594852533),(1520,999917878961578119),(1521,508967237945434150),(1522,633902378470275642222282490014),(1524,9003002016999761240217),(1525,131956697628777),(1527,1144039663100477545),(1528,1026930676807311390),(1529,131956697792617),(1530,1135039062794535017),(1531,1080989269122424916),(1532,1080989265364328476),(1533,16913301621),(1534,77380144799411771899838671),(1536,633902378470248625024578281678),(1537,15302295669),(1538,125357748813929),(1539,1135032463845720169),(1540,51682885672991),(1541,69824827531295),(1542,633902378027486234306999091369),(1543,4949452701287430391396619166228550),(1544,131400163344446),(1545,8412706192895818137757),(1546,4612172464368527310884),(1547,4169432588350818648072),(1549,604183655912882370899107586198),(1550,56826191711672146827321412),(1552,1080994217999442085),(1553,9445818460256972906672),(1554,572019281592836113),(1555,134153036587189),(1556,106114683756605),(1557,69825498669118),(1558,123314603042287727034376258),(1559,896273505350877192),(1563,9298059812248247607377),(1564,5172633493308612027649046307135638),(1565,968371787091099795),(1566,968373436358566035),(1567,633901773675301922483341869213),(1568,522470889196527684),(1569,572010485097168925),(1570,572010485097603104),(1571,9445777906967457898660),(1574,1148557007630377119),(1575,563003285440069692),(1576,572017632325648415),(1577,69826371133471),(1579,77380661434362020106969276),(1580,9408812373322977894601),(1583,508960090515800137),(1584,702645114417979425),(1585,7674750854955835465861),(1590,1153061705292882089),(1591,4685981960860727042128),(1592,486445941139210276),(1593,13503584176538181550129),(1594,9445881514501254660255),(1596,572025879736918076),(1597,4169432591651232735311),(1598,564567156693471051244407005341),(1599,138546250604636),(1600,1139531666433941705),(1601,9371662145907978174590),(1602,7969961827575153287318),(1603,563013731270221853),(1604,9408965508355497582782),(1605,7969952822025367494789),(1606,69827176046639),(1608,69825296998447),(1609,9408979022453853921468),(1610,307042983687519092713074475052),(1611,8523395679932775022793),(1612,9076798001594171465878),(1613,9408979023553701462238),(1614,522476387627212836),(1615,9408979020803647135934),(1619,1004420927289540638),(1620,869298644079050780),(1621,77380661380308928101482672),(1622,4280131071041889673284),(1623,4280113054993441464356),(1624,75564874335441879278280851),(1628,141295700902000),(1630,631425591586592153365460287678),(1631,9408924972110828986569),(1632,1098999269787607236),(1633,72846340826363998915141768),(1634,42374132388109497791028127430919815206),(1635,77380587588826833874288797),(1636,4612172464368527114300),(1637,3837359659931050491912),(1638,108312969494662),(1640,9408979023553500029150),(1641,572025878662856735),(1642,126455716831366),(1643,797199263834374224),(1646,623995532539951399431013286044),(1647,1153060606586691772),(1651,468430992672546863),(1653,563003286044188704),(1654,77078097884011393944461478),(1655,8892393620597372223599),(1656,981902380337037398),(1657,76473561164703736450613405),(1658,9408947495606255362220),(1660,117110606307506),(1661,1040453574143418569),(1662,70126220906306276918108296),(1664,73752887684684622807498884),(1666,77380587444692400922108049),(1667,314474553190467105579088912466),(1669,9372080983420290474079),(1671,9076798001593164415123),(1672,896324634721984520),(1673,604180029024783552627727712264),(1674,572010485164277791),(1676,563003286043754525),(1677,604183655986736918782690312392),(1678,122408425186410819356295234),(1680,4612194982366664065072),(1682,77078245480477032680317118),(1685,572010485164728400),(1686,138005085331620),(1687,118761685459091),(1688,702645113142878293),(1689,103912372674652),(1692,76473450484245892672528553),(1693,968391031363379333),(1694,70125667467949770584162437),(1695,574473094970082794893887996036),(1696,1153061705292939436),(1697,8560262142083443769477),(1698,574473094970082798742581878982),(1699,633902378359595187678180262094),(1700,8523395679932774531204),(1701,9445881522748665798861),(1703,124809335447748),(1705,4612154448320548937801),(1706,9076798003793396162695),(1707,35062686146509021792247844),(1708,123709353566344),(1709,468430992672694351),(1710,896324634722041929),(1712,53332622811168),(1713,436893149621911583),(1714,869299194305134737),(1715,1148538315999994054),(1716,77078097884011393944461510),(1717,17614238560735380151456110419145769004),(1719,1157564204535644256),(1721,4685981958111477874719),(1724,75564874335441879278264467),(1725,1013429776953188485),(1726,4169459613798484222000),(1727,495453140528439343),(1728,139103321989301),(1730,3800466176181677580310),(1732,792726454290939941),(1733,37783101295547712356819004),(1734,3837377677628094857224),(1735,6087988553658181394524),(1736,118761685508249),(1738,436899746758762513),(1742,77380144848953015792959657),(1743,14496768135),(1744,454914145604149268),(1745,4280153591239049781284),(1747,9445818456959444771017),(1748,1153027620096876699),(1749,75566940623003906559590578),(1750,118758598451333),(1751,563003284634443793),(1752,1098986623591686278),(1753,4169401057655868620831),(1754,990910679573143685),(1758,9445881505701805940886),(1760,139100368904339),(1761,1139528917520589001),(1762,118211795427463),(1763,8302025742199402438809),(1764,16980074677),(1765,436899747228540957),(1766,864778549898436740),(1767,125906699329705),(1768,9445881521099398504670),(1770,1139532215585317016),(1771,8781695141208057897161),(1773,118210990121096),(1775,563003286044237904),(1776,77380144857966262831538351),(1778,8191327264457945718919),(1779,125906229469331),(1781,8523368657784919343254),(1783,1153027620096802975),(1784,73751411787505797157691526),(1786,110512261243030),(1787,1144031963700273247),(1788,1139534415280120018),(1790,9076770979996205965462),(1791,8892235973167320187033),(1792,92919001432209),(1793,1098997070630109389),(1794,9408879927867479834831),(1796,9076798002144061571207),(1797,8302007728900203028615),(1798,8191327264457945768071),(1799,74357129229057803179778183),(1800,9335137996365948010660),(1801,4169432579004164341805),(1802,6678284360168126455881),(1803,572025879736934462),(1804,1139528917520195737),(1805,968384431072133255),(1806,572025879736934431),(1808,118211795427478),(1809,869298093988085919),(1811,1153027619291512989),(1814,9335137998564367016093),(1815,968373436022988947),(1818,4990042282019735149658621567631494),(1820,119860593524888),(1821,1013429776953188487),(1824,77380587633871626241040558),(1825,9408924975409565016255),(1826,117111478493320),(1827,117111478624409),(1829,436900845800644625),(1830,8265105231900637839505),(1831,131957436235919),(1832,1080989269927731296),(1833,126459139260521),(1834,1148557008569901247),(1838,4686022496006420889679),(1840,74357498236005668642668679),(1841,8560329705974398263431),(1843,563013732344258651),(1844,7084198295983431950367),(1845,972888033316823193),(1846,436900846605951005),(1847,572010485164269597),(1848,572010484694507549),(1849,119687567288493311217205314),(1851,134154580041892),(1854,990909029500354713),(1857,125908511531209),(1858,2150158270771006118243477641109550),(1859,4612194981816908292169),(1860,508967238012370989),(1861,37783433390990833404936269),(1862,572025878663061566),(1863,468426593351049284),(1864,131956831846505),(1866,9335115478367811158180),(1867,1153061705292841117),(1868,972894630118334617),(1869,9076870068535266394247),(1870,110511187476613),(1871,508960090515800143),(1872,563003285574426644),(1873,106115624304689),(1875,1080956828496298056),(1876,8412724224885640658972),(1878,1013420427345838225),(1882,8560158547195238596744),(1883,1157565304919687264),(1884,119860593524916),(1886,1148550409084190889),(1888,1153061705292939433),(1890,9003096601389706879145),(1892,7969804180694857097367),(1893,972876486901227673),(1894,140204712665257),(1895,17114833089),(1898,8560329707623531487365),(1900,633902378470167539337812926622),(1902,5608458778882962325536),(1903,508967238280806473),(1904,1031444175731146949),(1905,14315123807345938309124),(1906,1008928926440464542),(1907,1139532216055480500),(1908,1076480171736342663),(1909,5192923331761572848961158559473868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff20bbc6b50199 0xecc14b87db0b2a 0x208427a8eb900fa 0x14fc0aa88a50226) (w 0x13d473688208227 0x73c4208503126a 0x44c45b86e9189a 0x14fc0118155114a)) (q (w 0x7e00f81c3113a 0x7c45487a10ff9 0x21fa00fc89d0a7e 0x80a00fc01f0bd6) (w 0x370c08040238e8e 0x44e29f842b08f6 0x376c0aac06d170d 0x65e3fe853f0866))) (q (q (w 0x2620e1c23304b9 0x1f6c07281250f6e 0x30407a8a971082 0x2b400f8c031156) (w 0x65c75c8c59116e 0x14fc06188a900fa 0x394092846e8133 0x26604c87fc839f)) (q (w 0x1b644db83d708d9 0xdac70c85f1061a 0x20841fd85951a0a 0x5440a787db108a) (w 0x2643fe81cf1082 0xcfc29f8eb900fa 0x65c44e8665003e 0x129a04cc0c31152)))) (q (q (q (w 0x2b0c38b82ed0d36 0x1f6c41082d309c6 0x30c4548145029e 0x14fc6b386eb0702) (w 0x138c66341459082 0x3baa0efc82105a6 0x80e37588a5140e 0x8666b380ad116d)) (q (w 0x1834110cc01116d 0x14fc28182190652 0x22a4332801f1156 0x22da10cc3810186) (w 0x14fc62681cf0c1a 0x8ce44e801f1156 0x22dc36b89351a8d 0x97633283290c1a))) (q (q (w 0x9740ef8145159d 0x22ac29f82190466 0x26410186eb0702 0x30c454801f0cca) (w 0x1fe42ae40998ffa 0x1c6425984f5028b 0x25ec281828b0c56 0x313456a8c011082)) (q (w 0x26c445b86350dae 0xc3c19488ad0c1a 0x199400f88ab0182 0x22a429f8377113a) (w 0x145411041df8186 0x17c2101c53f0a06 0xe841b4836b0f6a 0xb4c27a8cdf0e32))))) (q (q (q (q (w 0x19941018e6d1042 0x229400f81df06ee 0x22a429f80991b86 0xb4c38c42038186) (w 0x156c30384b3098a 0x102c1f185111196 0x313445b8a4d0736 0x22b42be82031082)) (q (w 0xcfc22888af113e 0x3041c5889d0cca 0x370c452801f1156 0x30c454853f0132) (w 0x86607287fc8407 0x14fc0cb820313b6 0x18d42f9866c8443 0x181c315897b14da))) (q (q (w 0x21dc41084f50e32 0x884420854d1cda 0x80c36c846d0a06 0xddc0cb889d0182) (w 0x14fc6e188a506f6 0x2640ef80c31152 0x22ac06080f48133 0x14540cbc01f1806)) (q (w 0x227404c8747116e 0x21fa04cc0c31152 0x210429f80e51752 0x112204cc7fd0132) (w 0x152c04c41df9dce 0x21b444e40998a7e 0x88636b8c9a8407 0x103423f8bcf0add)))) (q (q (q (w 0x22cc29f88a91ade 0x1d4454442338132 0x97604c88b3113a 0x157445284b31901) (w 0x65c4204275959e 0x208213dc50304ba 0x22940a88acf0406 0x14c449a81131152)) (q (w 0x140c235827b116e 0x1f6c04c88b30a7e 0x3d2089c25d1082 0x33d445b80f58a2a) (w 0x1c5c38c869b0c4a 0x21b403e86eb09c6 0x300c060811d05a6 0x974420801f1156))) (q (q (w 0x14fc19181130466 0x264459889d0ea2 0x22dc28a82748407 0x3044d886350442) (w 0x264459801f1156 0x54419488ad061e 0x14fc19181130466 0x20843ed825d1082)) (q (w 0x17b469c41138406 0x524344420390fe 0x44c2078751045e 0x26c404c88b30c6a) (w 0x304187801f1156 0x227429f8329115a 0x30e06188a88183 0xda4089c5ed15b9)))))) (q (q (q (q (q (w 0x359c75c83a50467 0x264459853f0182 0x97629f854b0102 0x974720854b0971) (w 0x88464f82050182 0x22cc3a186e90a7e 0x22ca12ec8b70132 0x188c44e80990406)) (q (w 0x22dc12e8935080a 0x80e04c88b30a7e 0x4aa056c4830159 0x4ae29e846f13e2) (w 0x80a12ec0af10fd 0x86429f4197832e 0x1f6a10cc1971082 0x20840348acf02a6))) (q (q (w 0x8642378767024a 0x22743a880c10a7e 0x210406180991166 0x10ac0ef4069832e) (w 0x14fc03488a5140e 0x1ff4422809a80d3 0x22944108acf02a6 0x4ac75c8dc310da)) (q (w 0x14fc0cb884100d2 0x22cc44e80c1067e 0x14fc2a580c30132 0x1a405687fc80d3) (w 0x14fc06080c30406 0xbb40a48d4280d3 0x3043fe848308de 0x264459806907f2)))) (q (q (q (w 0x2bc6a240ad8a7e 0xddc060887f0bda 0x140c04c88b307f2 0x7c3fe8483054a) (w 0x150c4208541116e 0x2b629f8069015a 0x1b642f084bd14b5 0x14fc22887fd015a)) (q (w 0x22cc03483f9067e 0x5246a240ad8132 0xddc060801f0906 0x1a404c88b307f2) (w 0x1ff429f80ad0856 0x194c2a08220803f 0x2661708ac880d3 0x2272056c5db087d))) (q (q (w 0x131441080af9c5a 0x14441ef855b0966 0x228c332889f192a 0x30630386f7003e) (w 0xdc3b5878102c1 0x11041a583430042 0xdf42608b0d084a 0x355c2c581cb0182)) (q (w 0x228c2eb8c41113e 0x191c39440c1803e 0x1419083430aa6 0x1dd43ce87c301a6) (w 0x163c287a70f0e 0xf7c39283bd0685 0xc841a340c38a22 0x143ce80010032))))) (q (q (q (q (w 0x2c7426280c30f4e 0x1a5c2be8099013e 0x2a9462080c10d22 0x14fc22888af113e) (w 0x300c45585d70cca 0xc82000c01f1146 0x161a1834b006e 0x6628883df0ab5)) (q (w 0x95437e85fd13b9 0xde36f897116c6 0x210414e8d731165 0x2d416288b70456) (w 0x30658d81951c4e 0x2102069c04b02ad 0x334c45a412b9672 0x2a5452c829d1082))) (q (q (w 0x30445b82130592 0x45457140c1832a 0x371445240938126 0x158c28784c3114e) (w 0x24c3ed81511c96 0x154437b8757055a 0x24e45988a307de 0xa7408ac39b18a1)) (q (w 0xb4c3a382c1116e 0x24e4108093116a 0x24c0a4c57f1081 0x3ad4041817b0bd6) (w 0x6cc0dc82130c02 0x304069805f0016 0x22d2041c821115a 0x145426188b70e8e)))) (q (q (q (w 0x24e1f78aef0ac6 0x11f406a8d85114d 0x24c45280fd01e6 0x1f6c2bf884102a2) (w 0xb0411582291166 0x2c6c45680c100be 0x24e45188210106 0x26bc45b81151081)) (q (w 0x68c2f4816712f6 0x24c14e82bd0356 0x22b406080d300be 0x1e240d440939042) (w 0x14540a441158356 0x22d445b829d12e2 0x8ac3a8874b0582 0x2c04981150bde))) (q (q (w 0x22b406080d300be 0x20e41080831636 0x2ea2049ce471149 0x24c01a88a701ce) (w 0x17c0418a571d22 0xfd4695408381a6 0x130c3ed88b7114e 0x16042c988b31cc6)) (q (w 0x295c2ee88b50452 0x34c00f8a490b82 0x398a060c08300be 0x3ca0a4c5810bbe) (w 0xd4453819781ce 0x304451805f0bb2 0x34c04181591166 0x5446d940c180be))))))) (q (q (q (q (q (q (w 0x8a40a487db114e 0x22cc00581ab022a 0x6e602f80d302b2 0x1a5c1e282e905e1) (w 0x22ac28788b508b2 0x11f42ef88a70a7e 0x228c42080d50372 0x24c07e857f01e6)) (q (w 0x56445980c1114a 0x17c457889f0106 0x29d407e408381a6 0x22d4562812a8183) (w 0x228c453853f1566 0x22cc5f585d90292 0xc6c45b80d302b2 0x208404188a90182))) (q (q (w 0x3a420dcc00b00be 0x17140d581b90456 0x17c04188a90182 0xb3c454408381a6) (w 0x22dc133857f0c6a 0x228c1968593083a 0x8ac4598e910bb2 0x2c2e281ab022a)) (q (w 0x228a060c0d300be 0x22d46d788a50b66 0x1f6c453853f006a 0x6ac08a82290292) (w 0x20c069805f0016 0x14fc6d788b4822b 0x8a46c48c148293 0x22d43ed86090996)))) (q (q (q (w 0x228c0cb853f0292 0x4542ef85e51156 0x34c02f81591166 0x2ea08ac0c10106) (w 0x9bc0ed82cb0cfe 0x229c2f7800302f6 0xe19f853f116a 0x17a445983ef0011)) (q (w 0x8a40d581a30006 0x17c00581490fb6 0x22b4060808301a6 0x228a001c8a7022a) (w 0x229400180839c8e 0xe06088a7006a 0x34e2bb80810ae5 0x107c47486031155))) (q (q (w 0x64445984590d26 0x140c29588ef0a6a 0x1d34760826f01a6 0x2b144208b39116e) (w 0x229453a80fb01aa 0xc01a88b51152 0x3040cb88a70a7e 0x33d2001c05f0016)) (q (w 0x271c50540c18dae 0x15f41b2817f0f82 0xcd46f541158c6e 0x334255807c8293) (w 0xbd44f18a531932 0x1124351869b088e 0x9720acc42b08f6 0x22dc0928841054a))))) (q (q (q (q (w 0xdac36b850305ea 0x39c065847308de 0xcac3fe8061028e 0x228c23d842b0016) (w 0x22cc3aa889c80c3 0x50441088ab03f2 0xac06988b505aa 0x227c71082ed08d2)) (q (w 0x31c23e842b115e 0x11f40cc82ec8197 0x37e44b988b48283 0x32c28185331082) (w 0x2b72065c47d0856 0x1d3444e414780be 0x22dc298817b81a6 0x992065c47d0196))) (q (q (w 0x12cc3ed88a307e2 0x504032806d1082 0x5120a0c2ed01ca 0x266c080850309e2) (w 0x12cc2158987116e 0x53c68a88b6828b 0x386427788210202 0x11f42158145116a)) (q (w 0xc3c68941018966 0x1b2c27788a3039e 0x31c029842b003e 0x344a0a2c47d1082) (w 0x73c238830f0d36 0x14c23e842b024a 0x4ec5ad80b6824b 0x199c06688b3021e)))) (q (q (q (w 0x140c4ee855b10c6 0x16403287af1142 0x20846d7889d0fb6 0x4941bb84f1075a) (w 0x31c215833f1516 0x272c42080810966 0x11f421b84510282 0x21fa032c145116a)) (q (w 0x40403288a300ee 0x22840ac80658282 0x186451806100da 0x1a6c16f8c2f08e5) (w 0x10ac0328449088e 0x184063805308fa 0x19606588a880c3 0x504032406180c2))) (q (q (w 0x18623e80fd00c2 0x196298874d01a5 0x1b6a036c5091415 0x2ac43ed408189fe) (w 0x32e2728eb8818f 0x1ff2066c10f1875 0x1d540c840d380c2 0x200408a8b3a8203)) (q (w 0x22cc1cd83ef1c2e 0x30ac45688af113e 0x45635e8b48821f 0x3302092c6ef1a8d) (w 0x352a09dc6cf060a 0x81453441418e86 0x516374873b1c82 0x5120acc3df1ac5)))))) (q (q (q (q (q (w 0x32a0ccc6cb0e86 0x11943ab40cb89b2 0x177c3cf41b9816a 0xea418341cf8b02) (w 0x74c0fb402f805e 0x10cc07641df84be 0x1a7c34d8cec83ef 0x7c62d281f08407)) (q (w 0x86619c83cf1a49 0x1bca110c43514bd 0x1b44530425d886a 0x167c56b82d684eb) (w 0xa2e052886684f7 0x9ee368827b02ea 0xa3621184bb0e1d 0xb5c14585e106dd))) (q (q (w 0x9542d4429785b2 0x22cc1e288b48573 0x92c42542cf9156 0x16ec0c28ab885ab) (w 0x5ac2308dcf11da 0x2df2175c5e30b02 0x292177c6ad0de2 0x1b440ba82430472)) (q (w 0x1b3c6d540a5847e 0x158425b8d6a860f 0x2772186cd610aba 0x3b5218dc97103e6) (w 0x1b4c50843218bbe 0x33611d80cc868f 0x6221a6c5eb0b65 0x10c412b41898da2)))) (q (q (q (w 0x2462a0809084af 0x16421a9c5d71b19 0x151c1ec435d8d8e 0xe2e2fb861a86f7) (w 0xc021c6c6d90939 0x17dc15c41df83be 0xc062fc87c88573 0x114a1cbc7550991)) (q (w 0x1b344f2439985ca 0xef60d98a7e8753 0x2bb21e6c751187d 0x174c0fc43cf8a1e) (w 0xb4616882f083f3 0x254202bcc9d00ad 0x23b2178c90d0ba2 0xf5e17586511576))) (q (q (w 0x164c1ecc7fb052d 0x25442e4894687ff 0x13444fa8d9c8803 0x8ac2eb87f5100a) (w 0x28cc40682630eaa 0x102e05f8817006a 0x17443aa8b8f1009 0x2aac100880f036e)) (q (w 0x20f44fc8283156e 0x10540208df0882b 0x5ac4fc81a5035a 0x1ffc205883d0da2) (w 0x102e56e80350b8a 0x102c3ff877f1031 0x2332205c7fd15ba 0x17442ec88c707ae))))) (q (q (q (q (w 0xf621ebc6d1117a 0x266421443d99372 0x6a40fa83d9031a 0xf5c03b848b035a) (w 0x17146f386d102d6 0x175c13388bc87af 0xd444e83d7118a 0xf5e2058add017e)) (q (w 0xff41de8ab71809 0x8ac16482cb03be 0x1e8c4818bf30eaa 0x56a1eccadd0b8a) (w 0x6ba20ac16711ba 0x102420a81bf077a 0xb2c0ef825f07fa 0x17143aa822b0592))) (q (q (w 0x97e53283d915ba 0x1d540d281850cb9 0x373c4d289f9156e 0x171412f816b107a) (w 0xf5c13383d915ba 0x10dc2288add0816 0x17344a8425f806a 0x2aac46c43d792c2)) (q (w 0x160413a816b107a 0x102e17b861e87b3 0x10663a486ef1379 0x16ea211c5a713b9) (w 0x1b543568a9303ea 0x10961fe83da83eb 0x10d648685d912c1 0x1cfa21dc00f0515)))) (q (q (q (w 0x1604368828f02d6 0xac33a81ac887f 0x5ac21f82eb0b36 0xf642c086d1051e) (w 0x22fc12f88c0851f 0x199c1dc830085d7 0x27742ad8b2b03e6 0x25ec1e141f392e2)) (q (w 0xbfc2cf43018e96 0x39c46a43c38bba 0x17744ec43d981c2 0x382221fc6d90b02) (w 0x3da220c6d70a62 0xe0a221c0e50902 0xe4c52043838776 0xee41db89dc8727))) (q (q (w 0xee60398e44876f 0x22221ddc50d19d5 0x24b2222c899004e 0x1204229c91f04be) (w 0x2f5c1a54465890e 0x41c26e84b088d3 0x10b426c8a2e820f 0x20f44fc81a488d7)) (q (w 0x34bc229449782d6 0x119403b8a01175e 0x86610c823c88a7 0x259224ec4c50731) (w 0x24ec40b88990682 0x2f0c3b4434184be 0x1d2c025818d1d2e 0x1dc6ff818b0456)))))))) (q (q (q (q (q (q (q (w 0xf5e17883d70802 0x1d2c5ce8e431819 0x23ac42d44018456 0x100421a85a317a2) (w 0x233c1eb825f1276 0x100601a88170682 0x193403b8a551315 0x2fd4603822b0e96)) (q (w 0xd42e283d70802 0x16bc4678341102e 0x205c12f843708a2 0x119407b43419132) (w 0x2f1c35b8b3687af 0x1196084812e8803 0x1f32250c74b1955 0x371a251c0e701c2))) (q (q (w 0x3f2253c42d09b2 0x24ec2438add08a6 0x12ae369840088a7 0x1544467813f1131) (w 0xa3c178445388a6 0x114c2e28435180e 0xd046ed892c851f 0xbc603b8453123e)) (q (w 0x39da21ac69d1a59 0x280407e44b18d42 0x247c1a0892d1a5e 0x39470044bb88a6) (w 0x54c0a787f110b6 0x32e426283ef0ac6 0x25944678c6d1952 0xbc44868341125a)))) (q (q (q (w 0x11a2264c453123e 0x1c45008c371bce 0xbc4486828f00a6 0x32a2147c453123e) (w 0x216c68588cf1cda 0x1c7c14780f301ca 0x247c1a0892d0992 0x12ec240893b08a6)) (q (w 0x247c1a0892d047e 0xa3c07942f188a6 0x247c1a0892d0946 0xa3e178816908a6) (w 0x128c14783d71275 0xd0449682f102d2 0x386a147c453123e 0xa3c44c42f181ce))) (q (q (w 0x3842198ba4851f 0x172465643d78902 0x57c6d144538d7e 0x18ca234c609048a) (w 0x452251c1e3075e 0xda25dc61509fe 0x145c2ae8b630242 0xc6a264c50d096e)) (q (w 0x144c74f431b8a1a 0x1376380870311ee 0x19ba132c3f504c9 0x376a271c55b0eb2) (w 0x13b645187fd108a 0x27cc34b82df059d 0x12cc25b80391cfa 0xf8c1f588b5115e))))) (q (q (q (q (w 0xb3e45983ef1146 0x1bf434986e10071 0xfbc1f583e3059e 0x22cc35e88af0ce2) (w 0x5ec4544039916a 0xb3e16f8b4c82f7 0x34f21f5c3111995 0xcac03e88a1080a)) (q (w 0x11bc1a2843302aa 0xf7c2b0434588e2 0x19845498740880b 0x2a2c15c870089eb) (w 0xd1215cc6df0d7a 0x1a8c38d43458bda 0x156c1c886fc89ef 0x9ac60b4391898e))) (q (q (w 0x1b9c14f81c289f3 0xbcc18a864a8387 0x39cc3d287990f8e 0x3ea27fc50b0a0a) (w 0x1ff44d980771d92 0xcfc43f89871082 0x22a400f88b5086e 0x1a6468387948a13)) (q (w 0x25c406e824f063e 0x2b442118459070e 0xcfc01a84210a1a 0x229426186df0d7a) (w 0x7c45a88a90a12 0x486090828c81bb 0x1574127c15109d9 0x120c04d88410a2a)))) (q (q (q (w 0xcfc43f87fd00ee 0x22a428488a50986 0x374453801f116a 0x16e46ae859881bb) (w 0x18d41cd86d90b02 0x1c9c3498098863f 0x1614364831f1676 0x34c3ef88a5113e)) (q (w 0x22cc1f788b51856 0x305c05382108133 0xe2c0d882e10f22 0x35f476f81c7134e) (w 0x158c2ad85070e46 0x22d2053c01907de 0xb043a8826f133e 0x374532822b14a2))) (q (q (w 0xa7443f80d30fbe 0x1d4409441b1913a 0x21fc1158a510582 0x2a2c283895a8253) (w 0x22cc1f780a70ab6 0xa8c0d880190252 0x227c457829d053e 0x229406e88a31152)) (q (w 0x2d2053c89d01a6 0x1bdc5b1875704de 0x2b4c2dd41b18e3e 0x18d43858207135e) (w 0x26411a86c9039e 0x177c0d888b51676 0x2a9408786d90b02 0x13e416f82e105ca)))))) (q (q (q (q (q (w 0x156c28a884101ca 0x21fc44f88b307de 0x640538c2b114a 0x1ff406e88a301a6) (w 0x21a00cc8a9113a 0xb2c2c28bc1040a 0x22a445a87510002 0x21fc44e822b0cca)) (q (w 0xb7c0ad8aa4810f 0x14c3ed83f10696 0x3944d780f31c02 0x4a404389871082) (w 0x228c454887f0032 0x1ff406988a501ba 0xaec5114019913a 0x1054017839d03ca))) (q (q (w 0x8ac310816702b6 0x26bc4c38840805f 0x21fc06e88a9005e 0x34c3ef86df153e) (w 0x227411585c50ffa 0x646028a6510fe 0xe7469c402f81ba 0x22d44d582e7176a)) (q (w 0x17642eb85d1005e 0x227400c85c514ca 0x34c06e88a310fe 0x73c6798bb28033) (w 0x26ac36486d90b02 0x17642eb8c05035e 0x22d445185c514ca 0x208405788b4805f)))) (q (q (q (w 0x12cc45284c3098a 0x21e06988a90032 0x130c45a861d0001 0x22a400c88a5010e) (w 0x394079400181a6 0x1ff407a8841010f 0x22ac5528c1700a6 0x1314410802f014f)) (q (w 0x6425988a50986 0x22cc06987df10fe 0x37445188a90002 0xa8c0e3838a815f) (w 0x43c4e689c71dbe 0x177c45680f58736 0xbc26080af0b0a 0x229426184c51042))) (q (q (w 0x34c43f80190966 0x22a400088b307de 0x3d2057c0dd1146 0x3d645983ef0b4a) (w 0xe2c18f81c71af9 0x161445983ef0c0e 0xa8c14f88b50d92 0x189c1978eb8821f)) (q (w 0x3b7c31a831f0b72 0xa944208a7d021e 0x22d436488b307de 0x3d445685810db2) (w 0x434099410f8b0a 0x6145558eb90502 0x18d42dc85bb065e 0x200404c8b3b0c4e))))) (q (q (q (q (w 0x1b642c081cf021e 0x227c2c280f5115a 0xbc45a84b50982 0x229426184c51042) (w 0x34c43f80190966 0x22a400088b307de 0x29c05780dd1146 0x208401780011166)) (q (w 0x6425984c3098a 0x21fc06988a50fbe 0x606e88a31152 0x256c00385f50229) (w 0xa7c15183bf0722 0x29941f789710992 0x228c44f88af1166 0x6636f86bd0a1a))) (q (q (w 0xfaa017c2511659 0x3543fe809984d6 0xbc533831108ba 0xe4426480190cca) (w 0x25c41518b850dbe 0x37445188af113e 0x143429f88b50d7a 0x29e4548001114e)) (q (w 0x299c34284b71535 0x1af41518b850c6a 0xf7c4b886650dbe 0x227c45783dd07ce) (w 0x227400c822b0a1a 0x14fc45a85d10b8a 0x228c4548001114e 0x2be06e80a710fe)))) (q (q (q (w 0x229c29f8e8d1169 0x2c6a069c8a90002 0xecc1158e23077a 0x12dc2658a671042) (w 0x21046958391170a 0x2bc06982a50546 0x174436785811d8a 0x29c2e28c05035e)) (q (w 0x229444e80190cca 0x22d435e86df0712 0x4453853f0a1a 0x227c45780dd1146) (w 0x156a000c87f1152 0x208422e84cb076a 0x1d2c58c8e9701b6 0x445b86650456))) (q (q (w 0x142c228853f116a 0x156a00cc87f1152 0x22cc053c3e30a16 0x35404c40af9152) (w 0x228c532831108ba 0x2bc26188a51c8e 0x14fc45a887f0032 0x2274454850b08a2)) (q (w 0x1d2c0ca40198ffa 0x22da057c89d0133 0x132c41080010cf6 0x114429f88b51152) (w 0xb3447482f281a7 0xc3c5438b4681bb 0xa2413c80d501ba 0xabc4e9813104de))))))) (q (q (q (q (q (q (w 0x2bbc281850f1082 0x24c4518a6507de 0x21fc06988b3113a 0x20842598001116e) (w 0x1e5c3fe84c30996 0x22bc44f84c70f0a 0x14fc45a88a9096e 0x2aaa049c01908a2)) (q (w 0x1cb445081670476 0x6542cd85b90b7e 0x177c36785810006 0x1bfc47488ab113a) (w 0x21fc22c8693083e 0x208445284b30d7a 0x22cc3fe84c30996 0x5c00088b70daa))) (q (q (w 0x24c2aa8813052a 0x22a425b84c706ea 0x22bc228853f116a 0x862069c89f0032) (w 0x10bc081818502ee 0xa2458d82790952 0xabc4e981311142 0x21fc44e8003032a)) (q (w 0x132c41088a50966 0x14fc45a88a90986 0x22dc36a87fd08a2 0x36c42080d50002) (w 0xe4639866a81bb 0x5c06e80d30df6 0x2d1c18b8315052a 0x22943fe8001061e)))) (q (q (q (w 0x1e943e383750986 0x6444f84b7098e 0x176419f8559115e 0x114429f88b51026) (w 0x22a404985551166 0xd2400e81ba802f 0x176400b845d0686 0x22d425b84c706ea)) (q (w 0x227c45784510a7e 0x24c2ac85550032 0x21fa00bc8b31152 0x22a426188a50106) (w 0x1ff4228853f116a 0xe405780168073 0x21fc45484cb1042 0x14fc45a8001116e))) (q (q (w 0x372c410401788a2 0x21fc3a580991632 0x5c4548001116e 0xd2201cc89d0cca) (w 0xfbc2ad845504d6 0x35445988a314ca 0x5c45480d51bea 0x20e43f87fd0072)) (q (w 0x24e3fe8df510fd 0x21fc53885a317d5 0x391c01c84510a7e 0x1ff443f8093158a) (w 0x2b143b188a08127 0x18ec1c984fe815f 0x2d1c58185cf059a 0x20840578321115a))))) (q (q (q (q (w 0x22bc10781531156 0x1ff40018019113e 0x29c4041833f10fe 0x176435e8563006a) (w 0x143c42082af0a06 0x114429f88b50ab6 0xe445983ef002e 0x227400088b71152)) (q (w 0x7a40f58252815f 0x1a5436e88f709c6 0x9bc36a87010e06 0x1f6c00481b9115a) (w 0x143c42082af015e 0xfbc2ec80830ab6 0x1af400088b7113e 0x22a4228853f116a))) (q (q (w 0xe445980170032 0x210200cc87f113a 0x228c454850f0126 0x24c45140838032) (w 0x302445240938032 0x1ff443f8beb069a 0x210400c88a30072 0x237a057c0830126)) (q (w 0x29c422c834d0d26 0x24c42080db015e 0x14fc45a887f0106 0x22cc00b87fd08a2) (w 0x5e00c88a30072 0x5c7488e4514e1 0xe400c88a300ee 0x5e43f84510ffa)))) (q (q (q (w 0x5c453824f1151 0x21040728ba88033 0xcfc43f855d0032 0x22a400f88b50986) (w 0x5c4538061114a 0x22cc04c88208033 0x156c2ae83ef029e 0x21fc76688b50986)) (q (w 0x228c4528001116e 0x229c03088a90032 0x22ca00fc89d002e 0x22d475e84c318be) (w 0x7c4208c4d055e 0x22dc43f88a9113a 0x229c03088a50002 0x1ff400c88a3002e))) (q (q (w 0x2ea45a282ec8033 0x21fc00b88a70906 0x2a3c451401f8ffa 0x22d42618039803e) (w 0x22a404c88b31d9a 0x229400088b710fe 0x5c45387fd00c2 0x1ff2041c821113a)) (q (w 0xd12049c87f1c02 0x229c36b887f0906 0x140c00088b7002e 0x31a057c7fd0032) (w 0x229404184c50126 0x22a400b88a700c2 0x24e05788a30ffa 0xbb403581651299)))))) (q (q (q (q (q (w 0x8ac06081b30126 0x22dc43f889d0006 0x140c00b88a70002 0xffa049c7fd0032) (w 0x120c19488690972 0x29947488beb00ee 0x229c00088b710fe 0x1ff400c8503002e)) (q (w 0x24c01c88b2815f 0x22944548083098a 0x5c45387fd00c2 0x394157837a8073) (w 0x1fc17680f28107 0x1f6c4108229099e 0x20c4208265029e 0x22cc2aa8001116e))) (q (q (w 0x229c45480190072 0x21fc3fe889d002e 0xab456684dc80ff 0x8a457180a303ce) (w 0x9940a787db1042 0x22cc2aa889f1082 0x1843ef88a90032 0xc00f8017114e)) (q (w 0xe444e8ecd116a 0x21fc00088b70ffa 0x5c453808700fe 0xc3c68740618ffa) (w 0x1ac1a482ed1142 0x2274001806100a6 0x21fc057801f1146 0x140c00088b70dae)))) (q (q (q (w 0x155c00b88a70ffa 0xe45480190072 0x1d2c410814f1631 0x22dc43f88a90132) (w 0xc33280390002 0x97c4534001913a 0x42438481114a 0x5e020818c8007)) (q (w 0x1ff40018ecb15b9 0x229c29f88b50256 0x3dc6d682ec8033 0x643fe800315ba) (w 0x15e41ce84468033 0x3ae412f88a50196 0x1942958535114e 0x6445b874d02f6))) (q (q (w 0x15443fe8003113a 0xe0409240018002 0x19bc0e380508007 0xf4c02440198cd6) (w 0x21346fb8e6c803f 0x2e409e8e4c8073 0x222a024cb59057a 0x23fc0398049155a)) (q (w 0x2d643a8892b07de 0xf744608437050e 0x54c3f288090ab6 0x14649184c50aba) (w 0x24aa030cb7b156d 0x5d411789250bfe 0x2684030823f0582 0xf7421b80731c9a))))) (q (q (q (q (w 0x3932032c84d16b2 0x21e5ae807f9342 0x1234039804900c9 0x2134028828f010e) (w 0x53c1ee88090fca 0x15742ad88c102a6 0x248c41684c5086e 0x17fc2ce892480a3)) (q (w 0xa3c059808f005a 0xa1c15f89bb012e 0x24ac5ac8ab70506 0x122c5a289a080cb) (w 0xa3a047c1371d5a 0x35944928dc913aa 0x2c4918911014a 0x192005c3b9011e))) (q (q (w 0xd6c2038363098a 0x2d641428061105a 0x4dc043891100e6 0x1961dc808f1246) (w 0x8fc005816f135d 0xb02005c92b00ca 0x8bc207804900c2 0x23c1dc807316b2)) (q (w 0x124005807e8093 0x2e09b83b9011e 0xa1c3668c2716b5 0x12614387510596) (w 0x2a72030cdf712e1 0x196141822b037a 0x356424385bd0709 0x24941bc8911027e)))) (q (q (q (w 0x37fc47f80650bd2 0x20b416481fd040a 0xa3c4fe8285156e 0xda032c22b0092) (w 0x34cc7118df70072 0x23fc03b85ed149e 0x24bc11589271c2a 0x244426186bd0e96)) (q (w 0x248c024828f027e 0x6b201bc0650eaa 0x379c0b585e9070a 0xde1158037124a) (w 0x2032c5351681 0x2adc000407390be 0x21e41e800080ff 0x33c2047c2870001))) (q (q (w 0x33c2049c52b0a6a 0x15cc2bb84d907fa 0xa3c40b40998322 0x8fa057c0270147) (w 0xaac4d78ab702e2 0x95c1188010818f 0x34e19a823c8197 0x3762c085db04e9)) (q (w 0x247a07ac47913d5 0x1d3c5224103898a 0x43e1f78a78821b 0x2092c0e70291) (w 0x3c4200412994ee 0x37c145412b8da6 0x24b41a0891e8263 0x56e29d8002827b))))))))) (q (q (q (q (q (q (q (q (w 0x2472083c52d020d 0x27820b2c027017e 0x42e377853b0216 0xa2a0b3c4e513f5) (w 0x5de5a28d2f05e2 0x391c5dc8d9f0515 0x5dc495825f123a 0x2054000848b168a)) (q (w 0x15fc098417b9216 0x2ab43f7418d8b5e 0x15744b1815112f6 0x130c42c850f1672) (w 0x6320cac16512c2 0x6540d7c23f02d2 0x293c513824904ee 0x242c44b8ea70316))) (q (q (w 0x5ec49c84370002 0x205449580350b8a 0x2054723889682f7 0x5ee485817b123a) (w 0x2be20bbc48302ed 0x20520cac6d31b62 0x5ee0bd890b02ee 0x8fa0d8c0e11751)) (q (w 0xa1c64989c11842 0x6e603b818a8367 0xf6a0ddc3ab0c65 0x24820dec3230a5e) (w 0x20aa0e3c92f04be 0x59a0e7c82d04be 0x4e41464167890a 0x250c2ae839103e6)))) (q (q (q (w 0x73436f851512e2 0x4e626186c11516 0x2be49680af0279 0x1324545839103e5) (w 0x1af45b1827304e2 0x8fa0e6c4cb0dbe 0x30a45b1416f82de 0x132c41541e592e2)) (q (w 0x7ce5b181eb8986 0x21720fec0351225 0x242449142079b96 0x8462638b64841f) (w 0x104a10cc25d0025 0x522118c3a30796 0x1b0c397414981d6 0x46c09742358c12))) (q (q (w 0x2fc75083408237 0x7860f08632847b 0x27fa123c239048d 0xdc2124c6090d86) (w 0x93e1b7841d1dd2 0x212a128c0e70515 0x352212bc0bf004e 0x654000425d84a2)) (q (w 0x9740708d48832b 0x9ae0728c8484bb 0x2c1213ccc1d0001 0xb42140cb090fda) (w 0x8d2146c50f01b6 0xa563048cc90b12 0x3074151c26f189d 0x35ec6a142bd8986))))) (q (q (q (q (w 0xfdc71d81a6859b 0x12c12742d18806 0x4421d424f807e 0x2fc46042e18026) (w 0x2c9c5a642e7917e 0xbb62ea82e51b16 0x69a178c8e50fdd 0x18f44ad41a78022)) (q (w 0x137c27782e085e7 0xc5e6b382e08623 0x20b210cc23b0431 0x100c170431f8996) (w 0xcbe3c28ee28643 0xd1621980e908e1 0xa1a5c4211105 0x137c4c840038dae))) (q (q (w 0xd6e1428000869b 0xd8e0b882830481 0xa1411b82a716d1 0xa9e74c8000850b) (w 0x4e6261813916c5 0x2e42135c32304d5 0x3a423743758bc2 0xe1e58a82cc86f7)) (q (w 0xe2e31f8c910cdd 0x1ce2086c4090219 0x21c9c6551bc2 0x14ec294439b88d2) (w 0x8e400043818702 0x18fc646866e8473 0xe8e3a88520873b 0xa1c12581af1095)))) (q (q (q (w 0x1bdc00084450f52 0x2fc403866508a2 0x32bc24c84d4850f 0x25c40fc8a8b1cba) (w 0x5c448a8bf70c12 0x247448c88d702be 0x2421d9c6bd0dbe 0x2048c9370e9a)) (q (w 0x904000416382c6 0x91612280008483 0x21dac96d0001 0x9dc00042438486) (w 0xa0e141800084ef 0x211fc23f0001 0x1b4c00043bd8d9a 0xf8e368800087a7))) (q (q (w 0x20b4c1690001 0x9f40004237846e 0x9fe13f800084fb 0x20b5c16b0001) (w 0x5d4000417182e2 0xa4e149800082eb 0x2148c2910001 0x2f4c00043eb9572)) (q (w 0xffe5b5800087e3 0x2200cbdf0001 0x1eac00044039716 0x105657a80008827) (w 0x220fca730001 0x2c140004421973e 0x10ee5c080008847 0x2222cb890001)))))) (q (q (q (q (q (w 0x2f640004455987a 0x11766f3800088b3 0x21f0c3e10001 0x16f4000446998fa) (w 0x12665dc800088e3 0x2254cc8b0001 0x2dc400044b59382 0x133e58b80008993)) (q (w 0x226ac6170001 0x304c00044dd96b2 0x13e66e7800089db 0x227fcdb10001) (w 0x285400045099b52 0x145e71780008a27 0x2290c9ed0001 0x306c000452991ce))) (q (q (w 0x14fe5c180008a5b 0x22a3c76d0001 0x21f4000454b9a76 0x153e58380008a9b) (w 0x21a7c34f0001 0x4fc0004553944a 0x15564c08000827f 0x22abcbaf0001)) (q (w 0x37c4000435786ae 0x158650d80008ab3 0x22b4ce150001 0x1814000435986b2) (w 0x15be2ff80008adb 0x22bcced90001 0x1c7400041c98392 0x62e0c580008af7)))) (q (q (q (w 0x22c4c6490001 0x1dfc000458b9126 0x164663680008b1f 0x22c9cd810001) (w 0x1fa4000426384c6 0x16665ee80008b2b 0x22d3c8550001 0x118400045a99426)) (q (w 0xea61d4800088c3 0x22d6c95d0001 0xd7c00045b39422 0xdb61b6800086bf) (w 0x22decdc10001 0x33e400045bf9756 0x170e57380008b83 0x20c4c1890001))) (q (q (w 0x2f400045c9910e 0xe5e1cb8000817b 0x22eac8e10001 0x26ec00045db8ef6) (w 0xf561ea80008bc3 0x21a3c3470001 0x9d4000427b84f6 0x296052800084eb)) (q (w 0x2253c4a70001 0xa3c0004497892e 0x10d621a8000851f 0x2258c4b10001) (w 0xde400044ab8956 0x6be0d7800086f3 0x2028c0510001 0x12400040a38146))))) (q (q (q (q (w 0xde01b80008093 0x2005c00b0001 0x31c00040af815e 0x91e1238000818f) (w 0x20b7c16f0001 0x6e4000412b8256 0x37606e80008373 0x20d9c1b30001)) (q (w 0xaf400042818502 0xbb61768000857b 0x21b1c3630001 0xecc0004285850a) (w 0xece2c083c28003 0xee2be86370075 0xd6c5b184d1039d 0xbb449284f904de))) (q (q (w 0x71c495826711fe 0x2b74404858f006e 0xf0e2c9813d1222 0x140c0498971125d) (w 0x40404c892d053a 0xf0c243859714a2 0x222c404892b0eaa 0x138427882e08127)) (q (w 0x222c0b589248133 0x323474241018ba6 0x39743368e6704aa 0x3a2c4ee89e9022a) (w 0xc8212ac6df0d7a 0x12cc6c7432187ee 0x8d21fbc4ed047e 0xfde30483f704de)))) (q (q (q (w 0x902278c47f19f9 0x45a13ec23704fa 0x2c5400144a5894a 0x14c42bb8da70642) (w 0x9ec3598a388007 0xf541b483730086 0xda6222859e84f7 0x1d022cbc48713a1)) (q (w 0x19642f2864f16de 0x1acc357846f064a 0x17c619486d908da 0x17ce215847b18b1) (w 0x182c3c3879b0075 0x148c28d84530bee 0x114e05489648077 0x146e23f842b0a41))) (q (q (w 0x1d5411581e11b39 0x38456e87ff068e 0x136400984751d06 0x78628d84e709ca) (w 0x91e16f8525048d 0x254c49f81ef129d 0x9bc123452392a2 0x2512123c6df0e02)) (q (w 0x91e12388511c3a 0x2584152803b148d 0x91c4a3803b90b6 0x91e5fd82df00f2) (w 0x114e4a4845312c5 0x148c51382df048e 0x12e4741844b03c2 0x11d4297882701d2))))))) (q (q (q (q (q (q (w 0x1144009807d0be6 0x12cc215847f067e 0x146c27284d909ce 0x7862158a3881d3) (w 0x5b64a3816d10a1 0x2052123c17b1199 0x2fec0b6803b0736 0xcfc2288a2708a6)) (q (w 0x78403c88b10be6 0x10ac25c844b05be 0x1140de86350a46 0xbf4145887301ce) (w 0x209c25c81e10896 0x1f42f984750a5e 0x10ac23f82e10642 0x139426c84e70966))) (q (q (w 0x20fa01dc0e90a36 0x206405189e9054a 0x139c076803f1616 0xec2f980e90a36) (w 0x5b623f832308ea 0x12e421589a906fd 0x5b443981bd8646 0x5b629780e908fe)) (q (w 0x18d421280450379 0x14bc23a80e902da 0x5b601d832308fe 0x14bc0b68de50379) (w 0x8ca0b6c0e908fe 0x4400782d905ae 0x3a401d840d02da 0x11fc28d84d909ca)))) (q (q (q (w 0x247414389108077 0x9436d40e982ee 0x182460a8249190e 0x1bbc29d873682db) (w 0x1ac412041bd8dae 0xf8c04787510aca 0x8ce05f834083c3 0x4d2143c0371255)) (q (w 0x46e0da82890236 0x14c449b839f1385 0xd06016808a8513 0x10dc26183c31245) (w 0x4fc1c28d588737 0xe16460888b08ba 0x90a212c42f1a01 0xc7c60a44538526))) (q (q (w 0x1d1c496860907ee 0x5c408082cb124a 0x248c0af81631456 0x1cc267823f1256) (w 0x6b2080c2a912f6 0x1fc08042a98b8a 0x34844924101855a 0x248c3f283f50a9e)) (q (w 0x1d34105822913f2 0x24ac03f82c50582 0x3b3449681011d7a 0x15bc492431f925e) (w 0xd6c09f81b903d6 0x165407e44759246 0x24442468daf06f2 0x23fc1ad813f105a))))) (q (q (q (q (w 0xb043a6892308ea 0x24b418f82130592 0x40475e892b1d9a 0x6e4492431f925e) (w 0xc7c2ec85d311fe 0x24bc0808ebd1256 0x8e456f41019116 0xc7e38886308373)) (q (w 0x23041c283c31c99 0x26842468b5c88eb 0x14401c85150016 0x1c7c1e189231222) (w 0x13e444544b9905a 0x40425c84cf86b6 0x11d61c288c108ea 0x1b7c54587bf0e01))) (q (q (w 0xfb44958049125a 0x1444283856307ea 0x20b402884c502a6 0x248c36088db124e) (w 0xf0c4888585099e 0x40423a87e5070a 0xdc44543ed9182 0xde404892b1182)) (q (w 0xca23ac4a30175 0xce0b985a103c6 0x5d40c4831f0481 0xc9c16c89f30066) (w 0x1acc35b86cf06ee 0x12241b985e706d6 0xce17d887b02aa 0xcc19e804d01f1)))) (q (q (q (w 0xdac1b985dd0856 0x21ec0aa848905f6 0x1361cf84fc8067 0xdbc1d083c7034d) (w 0xbec36785eb13ae 0x55421686b30912 0x23420aac03310f6 0x1342bd888d1a56)) (q (w 0xe1425983dd004e 0x1342bd875e82e7 0x5cc39b8385004e 0x69c1fc83cb0792) (w 0xb440aa89f3073e 0x1adc216842b0066 0xce43d86a90d5e 0x10020aac3f51b29))) (q (q (w 0xce17d84890066 0x5ce217842d034d 0x16220c4c2390d71 0x16720d3cadd05f6) (w 0x1af437e41e3911e 0x1c34340841e85a3 0xc645808456863f 0x73218cc50b0c72)) (q (w 0x9bc14a41cd8a1a 0x16602c8196852b 0x18dc1ce81e906a9 0x7a63768284832f) (w 0x1b7434880b10e35 0xa162758a2c8163 0xc9e48383f31281 0xcf61de808f0485)))))) (q (q (q (q (q (w 0x5a411f43558472 0xe1631a83da86ef 0x23021d0c59305cd 0xe8401383c78b26) (w 0xe261c482328743 0xf2640685d71009 0x1b6186815900d9 0x138a0acc5cb06b9)) (q (w 0x261c3fb430d9526 0xbbc11d8d7886bb 0x125a11dc97b16fa 0xbbe2ef80871556) (w 0x40e0f581031071 0xf2e56c869305a1 0xad2150c3290541 0x12046d642b58cb6))) (q (q (w 0x230438f810087b7 0x3f409589a08203 0xa1c445412b81ee 0xfb449285d3050f) (w 0xe6c0f7828687e7 0x24ba0f7c3ed124a 0x4fc44541018202 0x4040f782879222)) (q (w 0xee448841ef8aa2 0x1c7c535803911fe 0x24ac4268c250fca 0x4040f7892d0092) (w 0x57c15280568073 0x213401c882d0b5a 0x1afc1f9810100f2 0x12449583ed124a)))) (q (q (q (w 0x1f9201cc1ef125a 0x156c47f83f50016 0x15b40af84b30732 0xd7c2d385ad1222) (w 0x24ac1f6892507e6 0xe40f7892d0092 0x15e09f8adc8073 0x154401c8051050d)) (q (w 0x1462a880568073 0x23fc028849d1221 0xfb449283f30016 0x40438f80391bee) (w 0x1314143400b82be 0x1f941fa81530ac6 0x12449585510016 0x23c11f81ef125a))) (q (q (w 0x222a005c1ef125a 0x37dc005882d0b4e 0x2e080871f0072 0x3bc1ab82670aad) (w 0x367c255813708b2 0x121c6ac812b01ee 0xfb400589230786 0xf641958aae8017)) (q (w 0x1264254803b05ae 0x100c72380330b86 0x340201cc42b08fa 0x11f41e980519792) (w 0xe600580390856 0xd6c13b84a50a2d 0x15341e984ff05ae 0x40623e8d910806))))) (q (q (q (q (w 0x371408083050071 0x6ca01cc00b0806 0x2b72080c3bd09aa 0x35c446412b835a) (w 0x3ca09bc00d01fa 0x10d4100874108ce 0x5a403582130346 0xa0c03f897b111a)) (q (w 0xbb449c41ef8dae 0x8fc0ba893100e6 0x8fa0f7c28f03de 0x23c080820182ea) (w 0x22320f7c6d703de 0x3aa2133c08f06ee 0x24c42aa83790966 0xa1e11f837702ea))) (q (q (w 0x9bc1ad8b25105d 0x24f4133828f050e 0x244c09b89cf03de 0x2b7209bc0390016) (w 0x4de005813707b6 0x98c1378b250029 0x2b74145875513fa 0x34bc3e287a1051e)) (q (w 0x1cc14541ef8902 0x1f3a131c4811a5e 0x1204697826303de 0x2b7422e893083df) (w 0x792133c5d704c7 0x3344178b5b09a2 0xa1e4b9884f08aa 0x24c41f1858104d1)))) (q (q (q (w 0x1b6423b830f06a6 0x90c5d1882e84d3 0x8fa16bc3e30af6 0x20bc0af835386b6) (w 0x24c417283791476 0x140c134893305ae 0x8e4024828f050e 0x14c36085170866)) (q (w 0x1d5c38f826701e6 0x99e11c833d0e3e 0x99c49e82ed1d6d 0x142412183e31262) (w 0xa3c28b891307b2 0x34bc4e78239067a 0xe409b81ef11aa 0x15bc13142678016))) (q (q (w 0x2d8c49e80731272 0x9bc1ad882f09a2 0x8e419e828f04ce 0x4dc0f7891311aa) (w 0x324a01cc0390016 0xef404784b50756 0x7be0b58adc826f 0x98e34f86b50485)) (q (w 0x99e073814701e5 0x1dac64386f90f15 0x39c0ab40cf819e 0x2c133803882af) (w 0x1d5410d82ca8073 0x212c4c3892084cf 0x1fcc6d7883a84d3 0x1adc1214287921e)))))))) (q (q (q (q (q (q (w 0x261c3ea42d78d42 0x8e412243578fe6 0x5be141816e8737 0xbc21d5c139108d) (w 0x4e448742f19582 0x39c442843b99092 0x258a1ecc9491062 0xf6e41b88591cde)) (q (w 0xfce4248e6f1051 0x9b407980c504a1 0x27e40cd82370de2 0xddc0b1897b0582) (w 0x1d02062c35b06a6 0x119c03f82bf12ce 0x36b41bb897b086a 0xa2c0b7816900d6))) (q (q (w 0x164436b80e101ce 0x196c32f833a84a3 0x9b636b874108ee 0x10b628185450de9) (w 0x12bc08b808305c1 0x18b41d8842d04da 0x9dc03f82bb0112 0x10cc2a8841b0506)) (q (w 0x20e0bb828b0a2e 0x58c0cd897b0581 0x11741858083047e 0x17c03580710516) (w 0x7ac27d825101e6 0x1644766828f018a 0x20e2a8813f02ee 0x62c0b489e11a7d)))) (q (q (q (w 0x120c03b85ed146e 0x1cc04140898362 0x20e01c8add0016 0x27dc4a482f91241) (w 0x17a40f580c596c6 0xddc51b835304de 0x45e2a8813f02d2 0x17a4062826f047d)) (q (w 0x20c0058089146e 0x154456e813f03d6 0xfcc487418b8072 0x9a42aa83d88363) (w 0x3141378e230362 0x58c0b581b183d6 0x4fc044822b0316 0x2b74041800b0aa2))) (q (q (w 0x15543e2418b8072 0x39c2ea87bb0f72 0x13e40798aa901c2 0x45c0c5835b06a6) (w 0x154409f80890106 0x45e0058add0072 0x45c0c5c049051d 0x8fc0b181b0822f)) (q (w 0x154409f80890456 0xa0c0d841eb88ba 0x22411581b183d6 0x7ae22e8551027e) (w 0x9463e783ab0f89 0x6ec31983af0269 0x8142b183dd0d0a 0xb040b1819f037e))))) (q (q (q (q (w 0x7ac1ad83530212 0x1e4128851708ba 0x1ac02f813f0456 0x20c0058add022e) (w 0x4d614780390aa2 0xa3a0d8c45d0361 0x1f820ddc5a703d6 0x5600a87bb1b5e)) (q (w 0x20c09a85a70376 0xe42a8813f0112 0x1c4035805f0016 0x4d61478add022e) (w 0x8ac2d381b10029 0x17c2a8813f0112 0x23f200ac07100d6 0x54442841b18772))) (q (q (w 0x212a0a8c39906ae 0x6c40a8892119a6 0x67c5d9829d1206 0x98c160815f02c6) (w 0xd6c1a981090b32 0x94410e851708ba 0x1e41478135002a 0x154409f80890456)) (q (w 0x45c038806b00be 0x2c01c8add0106 0xa7466940158092 0x169c490884b0582) (w 0xa3c08184c306b6 0x4fc11580150092 0x20c01c855115ba 0xd6c284853e802b)))) (q (q (q (w 0x12cc2a887570206 0xddc0ab828a8113 0x224084c355011e 0x35f2044c551027e) (w 0x45e490891d16e6 0x15544a4813910a1 0x6742664117822e 0x8741a98263031e)) (q (w 0x8a404486d90ac6 0x27e413b80b50426 0x45c2a881090eae 0xbc405a8bf30362) (w 0x27e41148277010e 0x1d5c04480790416 0x154409f8109051e 0x31413782ca810f))) (q (q (w 0x1b205ac551027e 0x13740d8885d06ce 0xa1c371860f0c22 0x2d8c380870312c6) (w 0x1af42a8875718fe 0xb2c137807f03ce 0x21c05a816b06a6 0x1d5c044813f00f2)) (q (w 0x5dc084828f0aa2 0x2c56e8083002a 0x17c145400b8072 0xb1411b8a2a802b) (w 0xd4c2bd80398596 0x10c16b847280db 0x8ca041c0e701f2 0x1b1406740878696)))))) (q (q (q (q (w 0x2d60718b1e8113 0x58c0d7822b1c45 0x8fc0058451027e 0x90a067cadd018b) (w 0x15ba084c69d0d62 0x244c48a891d0206 0x91c2b78850822f 0x2fe4081833f1b96)) (q (w 0x45c01a8e5117e6 0x35434b80c8826b 0x169c2d7858d1096 0x174c30484c307ee) (w 0x2c228815f0ade 0x8ec0ae87b88193 0x2fcc20b816306ee 0x245401a85c5144e))) (q (q (w 0x174c06481fc82a3 0x15a40bd40c98016 0x5440648939123a 0xd64131859900e6) (w 0xcf414785c1047e 0x2c12183e30d76 0x5460b183008193 0x55e2b4824715ba)) (q (w 0x55e0ab80731239 0xa3c0ab80731289 0x24e40a8888c82af 0x31420b415182ae) (w 0x199408b8135006a 0xd6400580c902a2 0xcf414785c1047e 0x2142062c24307c6)))) (q (q (q (w 0x32649888310a92 0x24e441b854910b1 0x12cc167844c82a3 0x54409a81578ade) (w 0x5c40b184170192 0x4d20a8c6f702be 0x1cc37b813f09f2 0x57656e800b06b2)) (q (w 0x4bc4bb82250681 0x1cd477289c50582 0x76c08d419d8a02 0x11440ce874112f6) (w 0xd6408485990016 0x31411c8237047e 0x6cc72a8a6c8237 0xa3c08d815c833b))) (q (q (w 0x3143518073033a 0xd64067411b8b32 0xb0208dc11b02bb 0x31411b81bf03f6) (w 0x744160419d8236 0xa3a0cec23f033a 0x5c4713810102a2 0x25ec1568a2b0e66)) (w 0x1cc08d815d033a 0x31435186b7046e 0x8fc2cc800b06b2 0x18b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4868303243745187598886812091318334),(1,9445881507353825304777),(2,807168341448901064183173947460),(3,314468809833471633322033012780),(4,3837386685927331012624),(5,12953264214),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,8855198347840048930948),(11,126455515504777),(12,279807698249713506401535770640),(13,4280131071041754701829),(15,126457260597391),(17,9408979014206107541697),(19,16980287575),(23,3837386689776091471935),(24,139649050722388),(25,125908377215129),(26,6980034645),(27,14362214486),(28,1153027620096860325),(29,123709488275657),(36,16980517057),(38,9298167940976811319452),(40,73752887684684622807498905),(43,123159598080153),(44,118207768830087),(48,76774685463631068784238654),(50,9445881516150522314959),(52,1148557009375387855),(54,1153047411641778333),(57,17114734785),(60,67),(61,4612140924325849178129),(62,981902929958609095),(63,12953559214),(64,19275956131821324398311097261646716932),(65,9076770979994729128071),(67,522470888928092228),(68,170159960956072918314806489109727451070468),(70,10201579644),(71,16980123837),(72,77077323008161510090875033),(73,1013427576855461974),(76,1080985420899664029),(77,972895727683575944),(79,454914145604223049),(80,141303419248764),(81,2064508),(82,125906698944625),(83,508960090381541455),(84,563012082741321796),(85,4612194980717128228937),(86,1085494519158989007),(87,16913186940),(88,5132053810960900491415657569361988),(90,110511590154375),(94,17181450399),(95,16979255381),(96,9408924967162288283820),(97,38387896246746154290192452),(98,140200686092441),(99,125907034955935),(100,68917036571033396258308183),(101,74357239914028594649202823),(102,118210050646163),(103,1008912432020840601),(105,631419243840523382536120090759),(107,8264902537481343279200),(110,132506655170733),(116,626470203249904113740531359828),(122,1153045214363574485),(129,1135023664799686749),(131,9224385467181551575197),(132,2056380),(133,631415919036265033522105000068),(134,9335137992517187469517),(135,4612194978517903646793),(136,118758464233607),(137,16175145161),(138,69827377856572),(139,623994323761732756786430058580),(144,37782400260717318534078493),(146,8523368657784918974599),(147,1031448024223228109),(148,140204578439324),(149,127555161325704),(152,8855153311844110745732),(154,5111761500256114743595536632225879),(155,140204712763585),(156,4686035998007666163743),(157,1031445275377049733),(158,138552828133500),(159,1008923427472744601),(160,1148557009375371469),(162,77380661434359821083853020),(163,10268778631),(164,8523368657784919023751),(170,508960090381066257),(171,604179122219355576195145834532),(172,486445391383535689),(173,77380661402831324217827543),(176,160531650748420),(177,11611218085),(178,139104327958615),(179,123709353992393),(180,11342749829),(181,15369314469),(182,20771540473459823357984574472934752285),(183,12953428101),(184,15369347237),(185,117112150016204),(186,15369281669),(187,131955825385625),(189,131954348261448),(191,508963939410526255),(196,9224480056518695862419),(197,132504104411260),(198,594278926599042270773457920132),(200,9445818456959042101453),(202,972895731307741318),(203,4685981958661636489263),(204,77078356160951921304895701),(211,132506520821961),(219,131956831617129),(220,959354142341644435),(222,1153061708313092311),(223,12483674284),(225,69823015378970),(227,1144038014773264510),(228,9408924967160610447532),(230,38388006936217796339056669),(231,1013427578130890780),(234,9445872513900143747292),(236,126457260212329),(239,9445818460806795747517),(240,1139543212245393572),(241,70126147029229946415054908),(242,7121235915813681872988),(244,1139516821147476125),(247,1876133),(248,20937612818534210775861838628795260994),(249,7822122118622097449020),(250,77078282337941882249027756),(251,7933050298088102748294),(252,38388006967747942472499229),(255,67705712652168438530211936),(256,15369470085),(257,9408942992007232037030),(259,76772619284163130349510685),(263,139103255052384),(264,2576175538225075449395465035399212),(268,74357940935334443680751763),(270,711654512695975969),(272,74357940935342691024519315),(274,106115355779217),(275,1139543212379906212),(280,8855513638850856026253),(281,8322211925),(282,4612194982366663901220),(283,1532083),(284,1466515),(286,53332153114644),(287,1540260),(288,134153036513444),(289,16376103090),(290,16376021156),(291,16107044936),(292,4612194982366664163396),(293,8523538463),(295,574474001738252496559116836999),(296,5152256973662138216521460869767234),(298,314474553079809162984198832194),(299,139098824826910),(300,37783211994021602703802396),(301,4686036006804833181781),(302,72544072572557683256926340),(303,15100207189),(305,1859772),(306,508960090381082641),(307,1085491218207965359),(309,7969961827575354613913),(314,1085495068914892973),(315,12953559227),(316,6936444201607549853764),(317,594281345004101860834147901636),(318,134152969289885),(319,16980091067),(320,140754602696849),(321,12953559213),(322,9445872508951267483836),(323,76774168945799151578226785),(324,77077323008161509956657305),(325,131951194325124),(326,279806489139394929687171162116),(327,16912687228),(328,16980091053),(329,16980091037),(330,65289853423414432337035365),(331,69823435981488475943780484),(333,9408965510005369061569),(336,9408879932815282159817),(337,851249055560015940),(339,118761551528089),(340,792726454156722281),(344,125357748912233),(346,77077839584536922911359134),(347,139650795937950),(348,4686035995257410535452),(350,4612154448320481894468),(358,70125999554385140944257157),(359,7268580177124371767332),(360,68727664902236),(361,16980090908),(362,954849990944677972),(364,109411205955716),(365,116008275722372),(366,124804368744580),(368,131956026753228),(369,1085487370991116421),(371,139102583947456),(373,123709421158592),(374,563012082606973001),(375,1040457420957384873),(377,2576175538829833561149505236582446),(385,1080922741421121609),(387,75566940564456010818404530),(388,563017030140862524),(390,347128891874316298711202260550556442034224),(392,1139542661952872654),(393,149741855825782718108923087000120150310956),(395,77077876410483721310404806),(396,4169432591650964299855),(397,572025878663061551),(398,2150158273188931589491075288940550),(399,626470506366942359921186431165),(400,1080987620258488521),(402,9408884439714182586569),(403,1026930673384751189),(407,2150183033198864486649485104529412),(409,9076811516241478590662),(411,125357211328585),(412,963883583378350214),(413,1035941177416278150),(414,16980123826),(418,9076798002144061153427),(419,14295728275),(422,1139531116745236690),(423,990909030104375495),(425,12953354397),(429,12953559197),(430,711652312532099169),(431,16980287645),(433,1099004216113250477),(434,572019281996062765),(435,9371657643955940237345),(436,1099005867796758692),(438,139103590490304),(442,8892402627247341117606),(443,12617851013),(444,563005484463366173),(445,8191327264457341788307),(446,3837377684775725842509),(447,113809252466820),(448,77078097834465200302645448),(449,69827377619015),(450,8191291231262276173935),(451,574474001996506921287833665669),(452,572010484829167689),(453,4685981958661032509487),(454,8523395679932774604932),(455,468425493705203782),(456,4612235521360111845453),(457,633902378359595188228338614447),(459,132506252222623),(460,3837377681477190885412),(461,16375906451),(462,4686022496006152257583),(464,16980386006),(465,1139543211641413805),(468,1153061709319749796),(473,9003051565391755378821),(474,11611119749),(475,69827377635407),(477,4686035998007800537120),(478,2072821),(479,572019280922140745),(480,900825486174462033),(481,1013427578131193942),(482,563012082607079492),(483,139103322161238),(484,125357748584553),(485,563009333223923780),(486,76473561187221734990266525),(487,5756068751473229094943),(489,2007253),(490,118761551593619),(491,1148541614467260563),(493,76775644694338843727110236),(496,1148557009375387807),(497,2007269),(498,436900846203306001),(500,83019436843090),(501,12685000861),(502,125908443930710),(504,140753663172781),(507,564551438591397871006945943588),(511,12617588869),(512,118761551708356),(513,118211795779737),(514,436900846203641888),(517,9003096602489420095689),(521,140754468348077),(522,9298257997024627933340),(523,131956697530473),(524,1148550411634614491),(525,1080987069898621072),(526,1071984270166769830),(527,16980091054),(528,15369388165),(529,140750441922705),(530,73752887684684622135976068),(532,131956831944809),(538,2056356),(540,131956697727081),(541,15235252388),(542,9076798001594171441305),(543,1040457422434017446),(544,9408852906269715611783),(545,123709487833241),(546,1859748),(547,120960776315076),(551,1130537661654302933),(553,139104596934813),(554,118208171581587),(556,963868737152409734),(557,9371648620263943970909),(558,15369314451),(559,1153027620096778385),(560,2023588),(561,563013732343971899),(562,846779544820146316),(564,68916889244808477935108253),(565,1031448024424554697),(567,999917878962077846),(568,1026939476592099475),(570,76171071419347652396064904),(584,74357461301979076927676551),(589,9335137974922853712048),(592,77077913376038258994585776),(593,138554371768461),(595,123709756711065),(597,972894627769163909),(598,999917878961709191),(600,1728676),(605,38388006981257641843245101),(606,574474001627545014367587459225),(612,117109935161501),(617,9076784491345179041942),(619,9445872500154771898583),(622,140750441668753),(630,1026941673937371293),(632,70126220946838673564442760),(633,139102583783508),(634,5172623587974540044265836049186988),(635,9335178530961013309619),(640,1153027620096917669),(644,140750441906331),(649,1153060609606779073),(656,120960776315090),(659,2555846082063747991168796903096350),(660,14295646372),(662,73752887684678023589863574),(667,8302025743848468717727),(671,120959232352410),(675,117108324352147),(677,118211795820677),(678,120960709206169),(681,140754468692125),(683,972894630923542675),(684,9002857874870361989254),(688,16577429668),(691,77681785922458677188673678),(692,563005485268770889),(695,68727060865116),(696,1148557007496159389),(700,77380661434346623454306462),(701,125907034849437),(703,92919404109959),(705,15436906723),(709,1148513574035120285),(711,140202833617065),(713,16980385985),(715,1099002018432000153),(716,2023612),(718,1062977070777794724),(721,9298240002967754580101),(724,11678285981),(726,16979886237),(727,8265105231901711605910),(729,16376103059),(730,77380144848956314797605031),(731,126459139588201),(734,16979828883),(735,1044961022799585413),(736,14295728306),(740,127558718496901),(743,4169428079254102941764),(749,990910679573217476),(752,1080994216388599997),(760,77077544396112542662516937),(761,1148536116775346377),(768,6494042136800291659911),(791,1080994217999302828),(792,1135039063399170220),(814,131956832010345),(817,633894821650777292974023311559),(820,58337607344201802940522545),(827,572025878663045180),(830,131954818482281),(833,140200551743647),(835,77380144848943670346776751),(839,508962288800735305),(892,563012082002665501),(897,68726725247036),(903,4612109407376003186714),(926,1153061708313116862),(946,1751958533056086060),(948,1153027620096827559),(951,3984965149814021595204),(961,3350821),(963,14499618272979467206722),(965,1819512527466643500),(966,1842030525603495980),(969,37783101295547713162223652),(977,15101141145),(978,14942340130748496445506),(982,4169401060405856100425),(997,105562915258500),(999,1143994578694602878),(1004,1148540514217754783),(1009,15638241481),(1013,7121289985947379646558),(1024,572019281593229374),(1025,83572682702980),(1038,572010485164728352),(1039,995412629462950021),(1042,86871619854359),(1043,8523409190731657134287),(1049,9408884439714182652111),(1050,106113073660028),(1067,74357830281905344559308966),(1074,56631627399206),(1076,1040449724912705683),(1078,1139543210634780829),(1079,9445881518899099844731),(1080,1013428126947205273),(1082,9445872508951536099516),(1090,108312969576589),(1096,9371657627461319581781),(1098,1010196854899879905402200621122),(1101,76772619284178523847843869),(1112,999917878962077875),(1130,1008886589873487968),(1137,117660629925973),(1144,139102583783528),(1145,4685981958111478079561),(1146,972885831676248197),(1149,20771540473460729793991271328740917277),(1165,8523595835),(1172,59847953106111429574983815),(1197,309519165997544756919495245870),(1205,1148557009375502524),(1207,2150170653798176453410861072367660),(1208,69827377741886),(1213,140200686117036),(1214,69825297276990),(1215,436900845800628241),(1218,463922444504735766),(1219,69827377766431),(1222,572024230469492798),(1223,1153061708313116883),(1225,9445746394417000456393),(1230,1148536116774953113),(1238,563000536660934676),(1239,106115691282591),(1240,495453140528439366),(1247,423386199030833174),(1251,8523726907),(1252,977365238222061640),(1254,508967237945262128),(1262,69827377872990),(1263,77077913376038260135559344),(1264,968384434159108228),(1267,463922444773285961),(1268,69827377872958),(1272,8191327264457543114887),(1275,68725651431484),(1276,106115355779241),(1281,9335178535359059820653),(1282,60480052568102),(1284,137997232881726),(1285,262470492037476332793191841836),(1287,1148557008704381135),(1292,122604070346783),(1295,9408852893621573304462),(1300,8560262140434176327816),(1304,972894631259349149),(1305,131956697399401),(1306,1134990675491397717),(1310,8449622213886123122823),(1311,77078097766906256881344662),(1315,572019281996005438),(1317,72846562326919316090921136),(1323,8892235973167320187016),(1326,287234733948715501341150314518),(1329,1135030266232430748),(1331,2271904730338006202848682145497134),(1342,1139531116677685405),(1345,9335097462319832735908),(1349,69827377856604),(1350,1026930679088848965),(1352,9445818464106941382829),(1353,140204578291884),(1354,1153027619291390109),(1361,74357940935341591244529842),(1367,9076770979996407218326),(1370,4538421519069932724292),(1374,563000536661000252),(1379,69825297104947),(1383,436900846605959197),(1387,8560320698775009263749),(1389,563017031214735452),(1390,168),(1392,9408947493956987871391),(1397,508960090515677213),(1399,508960090515644448),(1401,1035941177416278183),(1404,1098997070764351684),(1405,9445818464106941358256),(1406,1026918033095172228),(1418,1040455223679312073),(1421,106115557081245),(1424,68726255427661),(1425,4686036008453026578461),(1429,314470321470415540720478142508),(1431,118760477499525),(1436,69827377684511),(1441,9445818456959042117839),(1442,118760745934981),(1445,7121289985947379671134),(1447,9076843046387410083975),(1448,9408965512752537133215),(1449,4685981954812271992864),(1453,132504104681649),(1457,69827377725500),(1459,563007134804353069),(1462,436891499951816733),(1465,8855473099851636269140),(1466,463918595878494230),(1467,4169450606599229276177),(1468,572025879736934494),(1471,77380661366797577248817318),(1474,572025879535558743),(1478,1085493418036633764),(1480,8781695141207319584934),(1481,9408852906269715513494),(1482,508966136420106257),(1484,4058752127208035786790),(1488,76473782561672966145056988),(1491,117658348609669),(1499,7859218307238809895077),(1501,1153027619291496607),(1502,1080973871933423697),(1503,1135039063399170237),(1509,118210990121110),(1514,77380661375799826956148886),(1517,125355601207437),(1520,999917878961578119),(1521,508967237945434150),(1522,633902378470275642222282490014),(1524,9003002016999761240217),(1527,1144039663100477545),(1528,1026930676807311390),(1529,131956697792617),(1533,16913301621),(1534,77380144799411771899838671),(1541,69824827531295),(1543,4949452701287430391396619166228550),(1544,131400163344446),(1547,4169432588350818648072),(1553,9445818460256972906672),(1557,69825498669118),(1558,123314603042287727034376258),(1564,5172633493308612027649046307135638),(1568,522470889196527684),(1569,572010485097168925),(1570,572010485097603104),(1571,9445777906967457898660),(1577,69826371133471),(1579,77380661434362020106969276),(1580,9408812373322977894601),(1584,702645114417979425),(1585,7674750854955835465861),(1591,4685981960860727042128),(1592,486445941139210276),(1594,9445881514501254660255),(1596,572025879736918076),(1597,4169432591651232735311),(1600,1139531666433941705),(1601,9371662145907978174590),(1604,9408965508355497582782),(1611,8523395679932775022793),(1619,1004420927289540638),(1624,75564874335441879278280851),(1630,631425591586592153365460287678),(1631,9408924972110828986569),(1632,1098999269787607236),(1633,72846340826363998915141768),(1634,42374132388109497791028127430919815206),(1638,108312969494662),(1640,9408979023553500029150),(1642,126455716831366),(1643,797199263834374224),(1646,623995532539951399431013286044),(1651,468430992672546863),(1655,8892393620597372223599),(1658,9408947495606255362220),(1661,1040453574143418569),(1664,73752887684684622807498884),(1672,896324634721984520),(1676,563003286043754525),(1677,604183655986736918782690312392),(1678,122408425186410819356295234),(1680,4612194982366664065072),(1687,118761685459091),(1688,702645113142878293),(1689,103912372674652),(1696,1153061705292939436),(1700,8523395679932774531204),(1703,124809335447748),(1705,4612154448320548937801),(1706,9076798003793396162695),(1708,123709353566344),(1709,468430992672694351),(1715,1148538315999994054),(1716,77078097884011393944461510),(1726,4169459613798484222000),(1727,495453140528439343),(1743,14496768135),(1744,454914145604149268),(1745,4280153591239049781284),(1750,118758598451333),(1751,563003284634443793),(1754,990910679573143685),(1758,9445881505701805940886),(1761,1139528917520589001),(1765,436899747228540957),(1766,864778549898436740),(1768,9445881521099398504670),(1770,1139532215585317016),(1771,8781695141208057897161),(1775,563003286044237904),(1783,1153027620096802975),(1787,1144031963700273247),(1790,9076770979996205965462),(1793,1098997070630109389),(1794,9408879927867479834831),(1796,9076798002144061571207),(1797,8302007728900203028615),(1798,8191327264457945768071),(1799,74357129229057803179778183),(1800,9335137996365948010660),(1801,4169432579004164341805),(1803,572025879736934462),(1804,1139528917520195737),(1809,869298093988085919),(1811,1153027619291512989),(1818,4990042282019735149658621567631494),(1820,119860593524888),(1826,117111478493320),(1831,131957436235919),(1832,1080989269927731296),(1833,126459139260521),(1838,4686022496006420889679),(1840,74357498236005668642668679),(1844,7084198295983431950367),(1845,972888033316823193),(1846,436900846605951005),(1847,572010485164269597),(1857,125908511531209),(1859,4612194981816908292169),(1860,508967238012370989),(1862,572025878663061566),(1863,468426593351049284),(1866,9335115478367811158180),(1869,9076870068535266394247),(1870,110511187476613),(1873,106115624304689),(1883,1157565304919687264),(1895,17114833089),(1902,5608458778882962325536),(1903,508967238280806473),(1904,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a40a78b5311f9 0x95c01381651056 0xc40058451041e 0x8fc005828f0466) (w 0x132c1ed40e9818a 0x322080c939106e 0x170420b86b702ae 0x57c09a83d3027e)) (q (w 0x3a408086f7047e 0x213a064c00b018a 0xe4121411b9672 0x1bdc3ab80c907c6) (w 0xe6062823f01d2 0x2f6c1d6845f0115 0x6d429f812f005a 0x8fc03685010a12))) (q (q (w 0xb40628756805b 0xb54018402d8072 0xe401680bf06be 0xb6062823f0016) (w 0x71c01ccb391095 0x2c036c45104be 0xb0205fc4870117 0xf8c57e8179056e)) (q (w 0x3dc01484590486 0x2c2288d9f01fa 0x31405f80c5047e 0x2fe0168593051e) (w 0xa3c06285c10115 0x356404540c98b26 0x32411c828b00be 0x164c14780bf06ee)))) (q (q (q (w 0x32c2016c0c5005a 0x388c14589f90472 0x58c1bb857f135e 0x17e016823f0212) (w 0xa7412f8001038d 0x114457e81790582 0x2c19e828f0b82 0xb406280cf0aa2)) (q (w 0x17c11f824307c6 0x24640fc89148003 0x114412f81c7123a 0x15ac27681cf0117) (w 0x5bc1ff8def01fa 0xa3c06783e30002 0x1e419e85c10486 0xb4062800b08a2))) (q (q (w 0xfdc0e7400180be 0x97c045891d122a 0xa3c0af845100f2 0x19f4062800b0b26) (w 0xa9a02fc23f00be 0x159c6cf408b890e 0xa2c0df80e3013a 0x8e41008171018e)) (q (w 0x8fc00082370a02 0x2d14145409d805a 0x27402f80b50916 0x411c802d0116) (w 0x182000c02d019e 0x92c427402d88a2 0x2d6c160829d005a 0x10dc2e08031046e))))) (q (q (q (q (w 0x314228802d891a 0x33c0008049051e 0x235202fc00b047e 0x2ce45f8406184a2) (w 0xc2045c03517de 0x16cc1f1808b0072 0x17c1538d9f00c2 0xa3c062800b00f2)) (q (w 0xa406780010092 0xb407e4029847e 0x12414780cf0052 0x31411f800b08a2) (w 0x46c49e40298002 0x8ac5a5402d8016 0xb400584511bee 0xe60628001019e))) (q (q (w 0x15ec57e8ba71d39 0x2d6c1178237043a 0xeec3f5800b08a2 0xa9a02fc6df0016) (w 0xe402f82d50912 0x33c0168df7047e 0x114406280010052 0x224401840298016)) (q (w 0x2c11f802d0052 0x40c580c5019e 0x140411b80c88053 0x40148755072e) (w 0x97c0054001847e 0x212c59c89208053 0x155c25580148063 0x271a00acd59090e)))) (q (q (q (w 0x454177895b16e6 0x2d8c1df8915097e 0x2464490891d03f2 0x540e7825f11fa) (w 0x1d343aa807f03ce 0x9bc005845100f2 0x23c147828306b6 0x5656e87a30002)) (q (w 0x2eec07785570061 0xc614184510336 0x1b201ccc4700fd 0x2c22880ef0aae) (w 0xb244d7808f051e 0x3dc01880390342 0xa0c0058d9f01fa 0x54014808f051e))) (q (q (w 0xa600087a315ba 0x121c4fc8bbb00d9 0x9dc141800b0052 0x54000808f051e) (w 0x5656e858f15ba 0x111c2248bb70961 0x132c0aa402987a6 0xa0c4bd82c88063)) (q (w 0x5343f340398002 0x17e10e884f105e 0x132c38180a711f5 0x9dc4fc8adc80c3) (w 0xa3a01cc0010072 0x1fca018c08f0062 0x9bc265803116c6 0x452018c08f051e)))))) (q (q (q (q (q (w 0x277414f8ddf05e6 0x1f4c2868e8d07ea 0x2c03c80311076 0x23c147835b04de) (w 0x244a018c07f03ce 0x20ba018c03100ae 0xd6c137893d1646 0x5401c80310d8a)) (q (w 0x1b6000808f051e 0x19dc41d81550fe5 0x9bc018806d0986 0x54047828f06b6) (w 0x20ea018c0010072 0xd9c68c406d840e 0xa3c1ad89711076 0x37dc211829d011e))) (q (q (w 0xb4005845109ba 0xa3c018808b89ba 0xe400a8001011e 0x23c045828e8063) (w 0x22e01c80150002 0x24e44aa81cd106d 0x26bc164821b12c6 0xd6c005807900fe)) (q (w 0x4047828f0506 0x2760188039002a 0xcfc0168e8d050d 0x2c047828f06b6) (w 0x3a3422d855c814f 0xa205fc4511bee 0x27245b1813f0966 0x2fc49e89131202)))) (q (q (q (w 0xa0c137800b014e 0x17c01c808f051e 0xd6c00a808b013a 0x2d6c164829d0002) (w 0xd6c04e810104ee 0xa3c01c80150062 0x1b2014c001011e 0x2c01684c3103a)) (q (w 0xa4047828f06b6 0x22c04e805f0072 0xa6000835b002a 0x23c147871f0059) (w 0x15a016c0150002 0xbbc4994031802a 0x4d401a85cd111a 0x1d2c75b80311226))) (q (q (w 0xd6c005802d127a 0x4047828f0506 0x3ba016c029002a 0x4d40b5845d0c02) (w 0x2c228813f0b5e 0x54047828f06b6 0xa43a5807f057e 0x206a01ccadd0002)) (q (w 0x15e5b1824b0996 0xe402b889b1075 0xd6c137800b005a 0xb6000808f051e) (w 0xd6c137813f03e5 0x4047828f002a 0x36b4098403995ba 0x15e016857f01ee))))) (q (q (q (q (w 0xa2c02fc1690359 0x45a036c0df01e2 0x1b42d185c5006a 0xd6c02b818d091a) (w 0xa415f808f051e 0xb42d7857f0002 0x540058451027e 0x1ac0b482a880af)) (q (w 0x1d2c4908c83006a 0x114409f85af00ae 0xa415f80150016 0xe456e802d0002) (w 0x14741db8c0e8073 0x2b7406b805e80af 0x362e282bf001a 0x22342bf81ff0b5d))) (q (q (w 0xc44898035001a 0x54014802d0072 0x6000800b08a2 0x2b72005c1a915b9) (w 0x21a414b400d94ae 0x1ab414d40158906 0x202a014c5411066 0x19441ba402d8002)) (q (w 0x370c1a6807c8063 0x120404840398856 0x1b63078c6e80bf 0x315a045c74f0509) (w 0x150417040918dd2 0x39451f409d8a76 0x103419040a78dae 0x3160008834817f)))) (q (q (q (w 0x3832063c48304d5 0x171c63d40c98a86 0x35e36b815a819f 0xe02074c4851325) (w 0xf8c1b140ef8dae 0x4562a085f08203 0x114a001c47f0005 0x12041444117877a)) (q (w 0x4be12d82328237 0x39aa098c3e306d1 0x190c6bf41358002 0x53635f84ba827f) (w 0xc7a0a8c5f914cd 0x1a34058415b8e22 0x57610f8adc8163 0x2b720b2c22315b9))) (q (q (w 0x84c56e416382c6 0x5be1148adc82d7 0x2b720bcc22b15b9 0x177c56e418b8bd2) (w 0x66e2f18adc831b 0x2b720cec5e515b9 0x63c56e419f845a 0x68610b8adc831f)) (q (w 0x2b720d4c21515b9 0x1d456e407180e2 0x1de03b8adc80eb 0x2b72035c06b15b9) (w 0x16c56e406780ce 0x18e0318adc80b7 0x2b720b4c16915b9 0x61456e41838306))))))) (q (q (q (q (q (q (w 0x61e0c38adc830b 0x2b72037c06f15b9 0x69456e41938326 0x68e0d18adc834b) (w 0x5b20d5c1ab15b9 0x43e5416d8d86 0xf8c0f7859e835b 0x120c03b836e835f)) (q (w 0x44c03a8cc28363 0x22f401988be8367 0x1b546b441bb918a 0x73e0c581ae838f) (w 0xa2c32682d90b71 0xa2c0cd87cf05ba 0x200a0edc6d503a3 0x76c3e741eb835a))) (q (q (w 0x7ce20684f083b7 0xed421a8b510b15 0x5940d081be83f7 0x1dc089837083fb) (w 0x2ec01e80b683ff 0x205c0138806807b 0x8060a381ea816f 0x36d2102c4d905c1)) (q (w 0x13840854207903e 0x42e2f982071ace 0x38c06fc0df03d5 0xcb40c3841c840f) (w 0x8560cf812a8427 0x6342c0817515ad 0x85e1828af882eb 0x8fa10dc3050805)))) (q (q (q (w 0xac57c421d82d2 0x8e40f782448057 0x2a10fc3d308e2 0x4aa111c12b19aa) (w 0x4461416582ca 0x183c1c782d08453 0x2774673896e8457 0x15f459587271362)) (q (w 0x8a4405422d8dbe 0x107c1cf8392845f 0x1ba431180910e26 0x25ac2c1423b877a) (w 0x9460b1897a8497 0x95e089864d0425 0x1040df81630255 0x94411f425b8306))) (q (q (w 0x23c11f42518586 0x66c0c2885684d3 0x4400981ea84d7 0x13ac26d800f801e) (w 0x4e2978bfc8023 0x1f2a136c593117d 0x384213bc21d0b66 0x62c0f7815b10ea)) (q (w 0x14c42208e3482b7 0x2a440fa42858dae 0xb820fac64d13be 0x17e02f80d70236) (w 0x1b5c23c86630665 0x380c102411b8a62 0x96c0d242058892 0x1364295857484b7))))) (q (q (q (q (w 0xa261fe800e850f 0x66c0bc84a115f6 0x3a14bc64d0832 0x11e45a180f50322) (w 0x15cc26c80be81eb 0x3a14dc4850aee 0x3a414d85350a56 0x2e411880b281d3)) (q (w 0x18d472789cd0416 0x18a40b8859a8167 0x77409541718d92 0xc0c48341d783ae) (w 0x8c647188be83bb 0x17ba0e2c1c51c25 0xa6e0d181ab03de 0x16a2153c4350e6d))) (q (q (w 0x56446242a982c6 0x1c6c2d6860703de 0x12cc26282d31046 0x16413b42ad877a) (w 0x9940a787dd05a6 0x1ba41de82ad0ac6 0x2cc153405987de 0x140c3ee81ef00e2)) (q (w 0x15a40878265118a 0x1643af828f0986 0x1b5c46683ef118e 0x58c11f4059917a) (w 0x30e43418291021f 0x1c7c65386d70dd2 0x99602c884301ca 0x393c00f898f014d)))) (q (q (q (w 0xe6c0da81190286 0x7bc5ea8dbd0b52 0x35c2b488c507c6 0x394132875f051e) (w 0x8c402c8843194e 0x197438f88bf117a 0x92a00fc7ff0452 0x15e45f286b904fe)) (q (w 0x8ec007853b0862 0x1a41de874307c2 0xa8a02cc6d70dd2 0x7bc098823f05be) (w 0x1ac0f540a78316 0x68412d812b0233 0xe6c0c585a904fa 0x7a098c1ef07c6))) (q (q (w 0x231c2e8823100b2 0x29c4624059917a 0x22f445f801f0ad2 0x7e4618059119e) (w 0x12b402cc11901f9 0x25417040a78902 0xf601e80b9010a 0x14c43ff83d7014d)) (q (w 0x51200fc01f05d6 0xaa42c540858022 0x29e0ae8d40812b 0xc3205cc001003d) (w 0xb04105815d02d6 0x51638f80c48287 0xb040ae816b0b15 0x51400f41b5855e)))))) (q (q (q (q (q (w 0x53c1a987f48497 0x20341f781ef0ac6 0x202c2618569102a 0x6040444265900a) (w 0x33143fa81e701a2 0x9bc1ad807f135a 0xfbc15785450286 0x1e436b88150fee)) (q (w 0x99440581dd0986 0x2e4125880f100a 0x7c039801f0cba 0xd6c05382ca8113) (w 0x17c40b40a78e9a 0x21ba05cc5930e9a 0x9bc141870112f6 0x134440681ef047e))) (q (q (w 0x205440787f51d0e 0x17c05c80a70d82 0x22436b85310e9a 0x1d3402f8805003e) (w 0x94202fc089003e 0x7c0bc874d0506 0x224298805f0182 0x18d4644405f803e)) (q (w 0x5740b58d7d1526 0x201a044c2c10416 0x17c00f80b98002 0x30601a880880bf) (w 0x7c000805f0cba 0xdc0ec803481a3 0x402f80d10cca 0x7c0008807003e)))) (q (q (q (w 0x17e29d82e0803f 0x88c068c16903d5 0x5920a1c0e701c2 0x5fc040416582c6) (w 0x962be83c5004a 0x1dc241814301f5 0x19940bb87fe8103 0x1c0c371802481f7)) (q (w 0x963c9860915b6 0x233408980810ffd 0x8c4040c01f01f6 0x166c35a824081f7) (w 0x18c20a1c60707c6 0x166c17b836103ae 0xf8c0f787e3035e 0x2af416f81e28303))) (q (q (w 0x7760d0812a83b3 0x9020f1c1310ffd 0x7f40a581c904c2 0x4ac0258683008e) (w 0x88c3ec81650016 0x372c3ff884300ee 0xf8c5c681e31046 0x16dc21484c303de)) (q (w 0xb9c46088c3119e 0x20407d85c5003e 0x3ee26881d8808f 0x22fc04082eb008d) (w 0x2c0278222808f 0x35c048800e809f 0x8e3a380230d92 0xf0a040c16f0581))))) (q (q (q (q (w 0x23c011409184be 0x278462c83168047 0x16fc0c086b705ee 0x10ec2d98241035e) (w 0xf8c0f787e306b6 0x5bc03a812a8297 0x7666308edc8393 0x9bc0a141038206)) (q (w 0x724081880a8287 0x1f8c0f780230296 0x400f833f02f6 0x130c0124023808e) (w 0x3144078811101a 0x6d2012c6c10002 0x1c7c012410386b6 0x11c00f833f02f6))) (q (q (w 0x6dc0238023005a 0xa011c0470002 0x11c00f80230e9a 0x6dc00080c08007) (w 0xe02380030002 0x1cc00180b9008d 0xbfc00a4003808e 0xca40ce80770362)) (q (w 0xb8200fc43f030e 0x120c6b381151452 0x8e194819d00ee 0xb34219824f05b5) (w 0x2c5419482a11726 0x359c171402588fe 0x1dc24184bd002a 0x19341ba82570336)))) (q (q (q (w 0x5665f86b30652 0x7d44198409001d 0x1d242988dd10d5a 0x2ac40640478832) (w 0x3a060c805102a 0x19343a581bd0052 0x960ce80248053 0x45640a85d91009)) (q (w 0x58c0c980d303b5 0x16b410e8263046e 0x1c7c14981170b7a 0x52e385823e81a7) (w 0xef42c081ef0b36 0x6fc32d8e9a8327 0x98c11b816303b6 0x45c2de85ad043a))) (q (q (w 0x45e36a871f0526 0x167c1d38bbf047d 0x6340f783e30b36 0xb7c1e541b18b02) (w 0xf8c2cd859f0c0e 0x3a0dac58103de 0x1a43a1823b037a 0x6fc11b8244837b)) (q (w 0x3740f783e304d6 0x17c1d441e38b02 0x7bc0c988331506 0x90202fc581031a) (w 0x53c2934193846e 0x27c2b18e8f0d1e 0xfbc62084c50ab6 0x22f44628a8d1046)))))))) (q (q (q (q (q (q (q (w 0x1e4228871f119a 0x17c5f986c1064e 0xa3c069805f8046 0x17a04fc2290006) (w 0x27c1148003022e 0x1c7c046405f851e 0x1bc0ed405f80be 0x6340da408d80c6)) (q (w 0x130c05588c5013f 0x22f401187fe8157 0x17c00188cd0156 0x6f405140239186) (w 0x231202fc6d50c9a 0x130c45e809f0ad2 0x2ac00a87fe8157 0x56001802300be))) (q (q (w 0x66c0d081850355 0x5600a88c28047 0x17e00a82331181 0x10e2055c4c30add) (w 0x17c2618231013e 0x34e46180150006 0xc940df821903b5 0xf8c20583b304d6)) (q (w 0x1c7c2c080dd03de 0x45e12b819b0daa 0x27e45e809f066d 0x140c2878ae11085) (w 0x11942518684836b 0x48c07e882306a2 0x80c0e3818f0aba 0x9dc11f826303b6)))) (q (q (q (w 0x161c381826f043a 0x66c38f8087047a 0x231412b84c30dee 0x1b5432681b500ee) (w 0x1dc0b28023037e 0x27c3ff81170336 0x17c26188c10462 0x34c00a86c10006)) (q (w 0x17e0a280159186 0x167c1d385e1047d 0x6340f783e30b36 0x17c06080878b02) (w 0x27e00180150002 0x60419283a7062d 0x7bc1f1859b0b3e 0x306194819d0b02))) (q (q (w 0x1bdc06080ab1019 0x27c19f817b00be 0x17e00180150002 0x19340cd8afb0051) (w 0xb2014c1790e96 0xc00a802900be 0x75c11c808c80bf 0x167c1d386310202)) (q (w 0x16040f783e30b36 0x1bdc055880d033a 0x27c19f817b028a 0xc00a80010e3e) (w 0xd40438e50811b 0x54001808d1246 0x5600a807300be 0x1d141de8a0f0109))))) (q (q (q (q (w 0x24a202fc5310daa 0xcd40c3805b01d6 0x5402f88ce80b7 0x6c400140858006) (w 0x22f417688cc811b 0x2140468025118a 0xbac00a800300be 0x11c175405f802a)) (q (w 0x54001805f0336 0x20341768804808f 0x9404380c5102a 0x43a68091052e) (w 0xc38f8015008e 0x25c0d482088007 0x5632d81850566 0x2efa012c0b9117d))) (q (q (w 0xc0124047874e 0xa2c4f08e0e8007 0x32f415a873680bf 0x2a8a042c6b1046e) (w 0xd6c052408d846e 0x2314000880c8123 0x1c340418194812f 0x1b5c3af847d0a9a)) (q (w 0x333415340838006 0xb8421e8e0907a2 0x15341d2821f013a 0x1b5c07780830806) (w 0x20e001847d0856 0x370c04e80390879 0x100a04fc47d0dae 0x1d7c06b82e105ea)))) (q (q (q (w 0xc04185f3013e 0xe423640838ffe 0x10ac36b8dc3013a 0x18c1b5403988f6) (w 0x26402689e10516 0x10ac2a585db07aa 0x13617082f508f6 0x66404ec4df001d)) (q (w 0x1a636b814100d2 0x87c0f5802b01f9 0x10ac36b847d1c12 0xae00187ff07a6) (w 0x27e579804b08ed 0xf5c0d6821b1189 0xb7c46687ff0492 0x28c2248af90966))) (q (q (w 0xccc1e88cd107a6 0x20c23c82850882 0x1974001842b0dae 0x5ac4bd84f48107) (w 0x10c14d40a582ba 0xa6a021c33b15e6 0x10c23b809f007e 0x7bc11a8096813f)) (q (w 0xd1c122826f02be 0x1d02055c3d30472 0x1f4403382af0166 0x40c21a87f51b5e) (w 0x2ac14580ed02d2 0x2940218477013e 0x1974001842b0dae 0xfbc407871f018a)))))) (q (q (q (q (q (w 0x440288151016 0x35f420d83848087 0xfc14d820b02de 0xcc423b804b008a) (w 0x1974001842b0dae 0x132c2b78096807f 0xd4c53187f50276 0xfc055828b02d2)) (q (w 0x3b3c001880b0086 0x3140008815100a 0xfe32e871f0106 0x20c01f874d0235) (w 0x160c0c4403f8006 0x13474189e10dde 0xe423683d30a96 0xfc01d847b0be6))) (q (q (w 0xe6001842b0dae 0x11f470283110891 0x14a201dc6cb0856 0x11f412e808502d2) (w 0xec3af86d7133a 0xee00180390ffe 0x7bc66082cf012d 0xf4c1a9809902be)) (q (w 0x22201fc001102a 0x1fdc157801500fe 0x132c0ec8563029e 0x31440a83ef0fea) (w 0x33ec00088050e3e 0x1d0200ac0030072 0x58c084865912f6 0x541a9835b007e)))) (q (q (q (w 0xec00080c51016 0xc01c86d70e3e 0x11e44138204802b 0x398201dc3d30856) (w 0xc1c11c81d1030e 0x20cc2cf8ee10dde 0x2fcc0ba81ef0b02 0xf4c01d80150b8a)) (q (w 0x1b5c38f803919f6 0x1f200ac0030856 0xe623d810b1462 0xd3c11c822119b9) (w 0x11b42c189e10072 0x1b5c23d81a70a96 0xac1e980690856 0x33d2015c003002a))) (q (q (w 0x1b5c015874b07e2 0x87c02c402b802a 0xe6215847d024a 0x5401c80290ffd) (w 0xa6015800319f6 0x54014874901e9 0x1b3c10b40158006 0x13bc2a687fe8053)) (q (w 0x150429d800f026e 0xae0518003002a 0xf4c215847d1c05 0x14ec00787ff0073) (w 0xee00180150a82 0x2bbc0a7803f0fe9 0x140c40a87f7022a 0xe4015833f0a8a))))) (q (q (q (q (w 0x542a0853b001e 0xec039803b0006 0x3c01c880a8057 0x14c400185410a76) (w 0x210a015c02b002a 0x380a01dc823029e 0xf4c01c880508f6 0x14ec00780030856)) (q (w 0x5601580150a82 0xa743918ea30cdd 0xfe35884f68057 0x3f2021c18d0b35) (w 0x4c007404580ee 0x1363a7810d09ae 0x22fc46184c3119d 0xe8c4d783cc80b3))) (q (q (w 0x1a651a880680cf 0x1242041ce4f0e79 0x34c440340858db2 0x2660bf83128113) (w 0xe1a04fc4d3001d 0xc3c43840a58652 0xfe419181fe8157 0x120470540b38906)) (q (w 0x2a540ae8dee8173 0xdfc0738dfc8183 0x3474616806c818b 0x5c095406d8a0e) (w 0x1a742274017834a 0x35e19c8b7e81a7 0x10e2c086cf0085 0x2a54060816b1635)))) (q (q (q (w 0x3a63a680e88183 0x3ae28c80ff0e1d 0x4ac2cd815d0c61 0x231c47988bc81db) (w 0x164c46640ef919a 0x14e4157808281ff 0x20e06a8825143e 0x18dc5cc824d1c2d)) (q (w 0x42e1fd800e8203 0x1be037806303d5 0x4360ea86ad1c21 0x7c208bc42503d5) (w 0x203208dc5050a16 0x2de2091c805034e 0x1444392406d80da 0x12dc3d641258c7a))) (q (q (w 0x4ee136891e826f 0x31d20a0c3c71259 0x205a0a2c74d055e 0x8943e8417b8b26) (w 0x10746888d4e8303 0x5446041898b76 0x1024144418f91a2 0x347420287a4832b)) (q (w 0x1c0a0cccb6d1886 0xf9c2638343072a 0x276277809c834f 0x248a0d6c19d1721) (w 0x2fc27841418282 0x3a520dac19d162a 0x42a0dec18d0b02 0x9c09d410b880e))))))) (q (q (q (q (q (q (w 0x4ee107814104be 0x318c0f5805d0079 0x248201ec10b044a 0x131c44a405d8006) (w 0x506166838c8217 0x24e49180931181 0x34c0b98107001d 0x13a424281670a6e)) (q (w 0x41e0bc8a4a81a7 0x150c064837b03d5 0x137c04e82fd00fa 0x10ac23d8c810896) (w 0xca40a0407d8d96 0x14cc23f819d162a 0x2de11980b68283 0x59e0cd807703e5))) (q (q (w 0x22f20b9c4830089 0x210a0e3c8bf0712 0x31c04f41d1930e 0x66204fc48301ca) (w 0x370c03e40c782a6 0x644143800e80fb 0x121c208874900ca 0x87c23080c480cb)) (q (w 0x10ac23e803303de 0x153404e80c58436 0x9c1f64191851e 0x6fa0c8c191051e) (w 0x9ac0e78ee1011a 0x1b642c080dd015a 0xe6c0f5408d87c6 0xd1c5a781ea815b)))) (q (q (q (w 0x6bc1d38bbf01da 0x16040c6804302ea 0x3760f783e30db2 0x620bac191102d) (w 0x271c744878b018e 0x31e1f78637032e 0x1ffc04781ef047d 0x4320bac1750322)) (q (w 0x4360f7874f0316 0x3552077c0ef1185 0xe6c00781eb093e 0x11f42a6821b08c2) (w 0xfb440440c5818a 0x7bc1f180c48323 0x1d5407a40c58072 0x4c413a829881eb))) (q (q (w 0x12c07c41cf8316 0x74c0f581470346 0x100411b8299060a 0x12c412285970736) (w 0x1bdc1f18487047e 0x9ea07cc1ef02ea 0x1f8c2358485017e 0x2d3c2ac40bf85f6)) (q (w 0xe9c2f080ed0ac2 0x16040c68043035e 0x5441c1805681db 0xe4415c84b3096e) (w 0x3a340e6831b170a 0x1af440886df0a1a 0x4145bb818080af 0xb1c099895b0416))))) (q (q (q (q (w 0xae41ad84b3096e 0x1d5c48d829d0fea 0x3a340e6831b024a 0x1e437b85510a1a) (w 0x1fdc40886df0e3e 0x41600088151672 0x63402180470b3d 0x7bc0ba86f707c6)) (q (w 0x8dc0e780ef0087 0x111411f824507da 0xcc0f780c501f2 0x5d437b83e30002) (w 0x6940c180ac808f 0x62c0bc80170b92 0x2360f783e3011a 0x200a077c079018d))) (q (q (w 0xa409382390196 0x10ac1f18461048a 0x203c077880b08f2 0x23440a80dd022a) (w 0x5d437b8e83100a 0x7bc1a987f51022 0x4ac02080ac8053 0x62c0bc85c9034a)) (q (w 0x3b2046c1ef07c6 0x7bc0ba86f707c6 0x40440240ad811a 0x6dc0e6880b017e) (w 0x23440a80ad101e 0xd4c3fa80291012 0x11c40887ff03de 0xcba014c07902ea)))) (q (q (q (w 0x240d3834900aa 0x1e418a83190b9e 0x2fa023c13707de 0x1562c288050246) (w 0x32e21384bf01d5 0x23244668047118d 0x10c000865d0376 0x8a411b826f039e)) (q (w 0xfb4122823f088a 0xcc0f780c501f2 0x10dc1f185850002 0x182019c1750dee) (w 0xb04137807f03ce 0x5bc1e787f7055e 0x1af403c84cb03b2 0x10e3fa80151012))) (q (q (w 0xd2400e822b065d 0x32c2e7851f0d26 0x1fdc5de898516ea 0xc5405e82810106) (w 0x202c02a874d017e 0x203c0db87f50086 0x2b44048353102a 0x1ffc00a81ef011a)) (q (w 0xa401988111032 0x1e40ba84370b0a 0xa63a68280803b 0x2a2a019c1a104b5) (w 0x44411140478286 0x7bc00f80770016 0x88a00fc4830316 0x6fa02ac1eb00d6)))))) (q (q (q (q (q (w 0x104c0c1841f0326 0x1860a3812b0016 0x8740058185083d 0x1840f5805500d6) (w 0xe6c03740618736 0x7c3ff81790256 0x7e0c581ef07c6 0x22fc02c80470611)) (q (w 0x11e36f8551003a 0x36bc0a382150fb9 0xe6c45e882300aa 0x78c1f180010262) (w 0x20e0c581ef08c2 0x69413780410ab1 0x1ffc0bc8b630256 0xf8c051808300d2))) (q (q (w 0x10600e818b03de 0x107c13f803300a9 0x38443ff843b0736 0x11840f1804103c2) (w 0x62c0f783e3003e 0xce0008818803f 0x7c0c84041831e 0x7e00e80030082)) (q (w 0x20e40480011181 0xe7406382b91c2d 0x1640d886df118e 0xfbc46485510146) (w 0x22f400e88cd0bb2 0x208c06388c6811b 0x23403085ad031a 0x7bc0bb88bd0bb2)))) (q (q (q (w 0x2334464807907c6 0x1544000875d0002 0x7c00e80030082 0x3040ec408d8106) (w 0x1d5c03489870fee 0x7400185510146 0x20540f787e30392 0x6fc0c1800a815b)) (q (w 0x5c42df806f03d6 0x90421d8239046e 0xf8c3f180ad011e 0x375401f40ad83de) (w 0x1b412080c90146 0x181c3fb835b0122 0x3a243fa878d0f16 0x65c76f8c53138e))) (q (q (w 0xfbc4078637018e 0x12544028115010e 0x1e41f181ef015a 0x204400180410aa2) (w 0x1ffc041801f102a 0x107a00fc01d011a 0x15421d814703ba 0xe6c0c582271c22)) (q (w 0x11a01fc1ef07c6 0x8c42e282e703de 0x8cc00188d108a2 0x11e00e8001117e) (w 0x15641ad8c611039 0x5e40e4812b00c6 0x130c3ff83e303de 0x171405b801d100e))))) (q (q (q (q (w 0x20641c48805006a 0x2b400e88070006 0x20643ff8389100a 0x740018047100e) (w 0x7a401e401f803e 0xd4a023c45514fa 0x3340f5406d83de 0x23600e8024810f)) (q (w 0x43400883fd02b5 0x7c01f880b0e9e 0x1f8c51e8054807f 0x2460f783e30736) (w 0x7c01f80ff1271 0x3ec417403f8146 0x120408840ad83de 0xe6c02a81470016))) (q (q (w 0x642005c1ef07c6 0x9bc056800b04be 0x4ac0fe82370482 0x4c41cd8055028e) (w 0x7bc2d2801f07c6 0x34cc3b4400b8316 0x1b40d280170112 0x20643ff875502f2)) (q (w 0x7bc2d2801d0006 0xfc005880b0316 0x2332005c01f011a 0x15640a803f8002) (w 0x7c117400b8016 0x2b636c81e280db 0x644000800b118e 0x2f6046806d04be)))) (q (q (q (w 0x203c12f80ad1011 0x1b4005808d017a 0x6340a580608017 0x1861f181ef037a) (w 0x210a005c00b00a9 0x90a046c85b0b26 0x10840f540ad86b6 0xc3c23788b101ce)) (q (w 0x1c9c28186910b56 0x23205ec637148e 0x93415285b10156 0x19744638637017a) (w 0xe6c1b6848100c2 0x2c33283e30ffe 0x1b4051859303de 0xbfc1a2805e80c3))) (q (q (w 0x167429986a70d66 0xa9430387f70b36 0x1e41f189e904aa 0x1b423f800b0cca) (w 0x7bc33281b71022 0x203c31b80610fc6 0x17e005806d0122 0x2f415284431085)) (q (w 0x4240839b118e 0x19740f7806d07c6 0xaa048c00b0cca 0xd6c015c081177a) (w 0xaa040c29d0cca 0x2040448b6304de 0x27743ff8e17053a 0x1974048880f0c6e))))))))) (q (q (q (q (q (q (q (w 0x2c0308665003a 0x18437b81b100be 0x6fa015c00b0cca 0x40dd405f846e) (w 0x97c00e8585100e 0x186015806d0322 0x97c2ec8101122d 0x6441d0813d0362)) (q (w 0xac0058665003a 0x24f2005c06d00c2 0x102015c00304be 0xac00e800b0006) (w 0x2c00f801d00ba 0x7609c80a28017 0x10ac1e980b300a1 0x7e005854d013a))) (q (q (w 0x11f400f81d10145 0x230c46088cd0ffe 0x27c40f5401f917e 0x14b2015c54b08f6) (w 0x23d4680809f0d56 0x100c01c847d01ca 0xe6005842b07a6 0x7c45f88c10ffe)) (q (w 0x157c3338ab4803f 0x145462982a50e52 0x2c46288430076 0x9240518e190072) (w 0xb7c2a684b3118a 0x230c00587ff0806 0x231435f86650872 0x7c45f88c10016)))) (q (q (q (w 0x12cc5018c70803f 0x16b413c810902be 0xf9201cc3bd0526 0x1ac10040418a22) (w 0x5cc3ff405181e6 0x15a401c80a280c3 0x18415888bd151a 0x7c00588c51186)) (q (w 0xee09a803a8073 0x2b3c28a809b1085 0x230c24180770076 0x47c0e1403b9046) (w 0x1df43c087650332 0x9bc20f816103ce 0x9e46d080210396 0x15a405183990ede))) (q (q (w 0xec15888bd151a 0x13143ff88c9118a 0xe400588c31046 0x7e460801f00f2) (w 0x388a010c1131029 0x5ac1ae803986b6 0x90c0518237037e 0xd4c1ad835f02c6)) (q (w 0x18ba01dc3d30002 0x23c289871b0ea2 0x166455740618016 0x152c047834713c2) (w 0x5740b181a280db 0x12cc50480608103 0x20400087f70a2a 0x7ac036804b0aba))))) (q (q (q (q (w 0x152c23d8dc300de 0x1454047834707a6 0x1fd43fb814f054a 0x144a025c0010076) (w 0x1ca473786dd0966 0x201457788150ea2 0x1454152814f0096 0x401d87f50fee)) (q (w 0x7041c58a0a8097 0xfbc57588011856 0xb0440a829d135e 0x25fc3e8816f0092) (w 0x440880791236 0x5e424d4061811e 0x58c4d7406d811e 0x246134806d0113))) (q (q (w 0xd1c04dc21d03d5 0x140c042880e813b 0x201440a8061018e 0x12c03e80910792) (w 0x1e4051808f013a 0xec3fa842b1022 0x28a2025c00b0002 0x203c0078b790042)) (q (w 0x52406485030a7a 0x27403789e10056 0x862a5842b068e 0xae03181830019) (w 0x132c23d8d330041 0x141c11640218fea 0x1bf40f2880f0c26 0x1f4404e816f00b6)))) (q (q (q (w 0x36bc137827304e2 0x841e4880516c6 0x1b7c2658e6f0fee 0x1afc01d87f50096) (w 0x1e440380971022 0x5a010c00b0002 0x5e15589af02c6 0x2b2010c021003d)) (q (w 0x84016403b87a6 0x6b44074021803e 0x400688150c6e 0xc74432404b8c6a) (w 0x98c6eb405b8c82 0x36402d880f033a 0xdf4025817d04a6 0x2b1c4be86350d22))) (q (q (w 0x1e46298c2b0e52 0xa9428a8811012e 0x43fa835b067e 0x154c71c404b8016) (w 0x5e43a8886d1846 0x1bc0258a331ca6 0x2c00087f50b7a 0x14547368079003a)) (q (w 0x9e425980b0803b 0x28c1de808f0e52 0xf24402813905ca 0x428a82a5003a) (w 0x76005809700f2 0x5e408981650071 0x1154060806f0eae 0x311428381208097)))))) (q (q (q (q (q (w 0xf7467789e880b7 0x31840208563000e 0x203c19481b30fa2 0x44c303805b045a) (w 0x205437e82df02f2 0x9cc1388b21057a 0x1e43608b6303f2 0x1fd436f8811012e)) (q (w 0x32020c00b0002 0x6fa006c063030e 0x58c0b4826b010e 0x16e36c823f04c6) (w 0x16a018c1850061 0x394c006803100fe 0x1a402580411466 0x10dc000871f0146))) (q (q (w 0x20401c40318016 0x19bc502820b02fa 0x20543e8863707ea 0x7a4024806f007a) (w 0x25c000845514fa 0x44c00b403d8016 0x6200bc17900da 0x5544e380991ab6)) (q (w 0x205431b817f06ca 0xf43fa84c5002e 0x204404b880f0afa 0xcfc000801d0fee) (w 0x15640b240178016 0x1b400689af02c6 0x67404783bd0002 0x18d466b81aa801b)))) (q (q (q (w 0x26c0ce8213030e 0x11c03787d107ea 0x3440a808f08aa 0x22416040198002) (w 0x13140ec816f0392 0x3440a80190fea 0x743fb8017033a 0x394a00bc08f0002)) (q (w 0xc400b8a33001a 0x4010801d0fee 0x2732006c00b003e 0x140ac86370cd2) (w 0x1e1c40a879b07de 0x2c43fa80c300ce 0x9e425984c50982 0x28c1de808f1882))) (q (q (w 0xf2440282e50ad2 0x204400e87f7001a 0x843608001012e 0xb40058079003e) (w 0x6fa002c083003e 0x2740b182370056 0x361a9835b0076 0xb9a00bc00b1189)) (q (w 0x28c013800508a2 0x84415c4019800a 0x277409f829f029a 0x23242db8971039a) (w 0x169403c80050a1a 0x5c00c800b0afa 0x59402f84c8803b 0x210a00fc19b0046))))) (q (q (q (q (w 0x7ac0788b390372 0x1ac0a38077022e 0x8600583d3003e 0x231c01081cd1045) (w 0x8600280791192 0x2d4079816901bd 0x16d2015c0770b52 0x67c20781ab08ea)) (q (w 0x208c40e81530fba 0x302c01188430056 0x22fc02c819d00ee 0x1bdc00281c7118e) (w 0x1bdc3ad80210016 0x643ff88cd0e3e 0x9c467401d803a 0x114401380ae8043))) (q (q (w 0x7343fa402b800a 0xb60008811001a 0xf2402b802f12e1 0x143440a802d100a) (w 0x2c03c83d30002 0xbe35b8d00805b 0x74015802d0009 0xec0b4802e805b)) (q (w 0xc600583d306a6 0x1400e8001016d 0xd6c0878038807b 0x2ec44283728073) (w 0x318403a840f0392 0x302c40e87f70072 0xd42e283c902f2 0x440a880700d2)))) (q (q (q (w 0x123c01e800b0dee 0x40028451005a 0x2fa41e0401d803a 0x131c0038c79038a) (w 0x397442184b3096e 0x25c459c856f1192 0xf4c36f850d0ba6 0x1ffc00b860900f2)) (q (w 0x1e00c801d000a 0x1c45f812f002d 0x6aa003c01d000a 0x174c08240178352) (w 0x140058665012e 0x660158007003a 0x404b812f100d 0x7400380190016))) (q (q (w 0x342002c22f000a 0x2f2c195804f01c2 0x10340ff811300ee 0x367c08c40078902) (w 0x25a00cc0fd1a5e 0x1ac103401d8016 0x7aa015c0f701fa 0x8742d9800f0172)) (q (w 0x1d3c26b83bd0116 0x59c003402d8902 0x1c441fe8686800f 0x4620f874f0022) (w 0x1ca431186dd1741 0x1340098503001e 0xb420f81a10022 0x3e24084d7077a))))))) (q (q (q (q (q (q (w 0x462068113020d 0x1d541ad82671c4d 0x136468d401382f2 0x10ac1e988270a42) (w 0x7da016c00b08f2 0xd664b8d4917c2 0x663ff84810031 0x3402009c0050026)) (q (w 0x1ffa01cc403165e 0x2342c982a5001e 0x3e00280a30142 0x22fc1e9842b0071) (w 0x1c41188bd06f2 0x1e00580010902 0xe63ff80f50009 0xde44028c110021))) (q (q (w 0x1fd41528039100e 0x1b7c00387ff0fee 0x740098005001e 0xe5c22187fe800f) (w 0x15440498007000a 0x205401f8007800a 0x121c0154007800e 0x3c59c8842801f)) (q (w 0x447882eb0146 0x2ba008c451000a 0x11442a880138276 0xe635b84688057) (w 0xf63fb80011085 0xfe3fa80011045 0x10640880011191 0xf2022c4850089)))) (q (q (q (w 0x1400780479672 0x1ffc1cb80468093 0x1401580050092 0x1c002825f004a) (w 0x13a401c803a800f 0x15201cc00b06b6 0x640024007800e 0x14000817a8033)) (q (w 0x9345f140478032 0x1b7c4c680070c6e 0x12600e8007008e 0xf40528a190069) (w 0x11fc0a0819d036a 0xd60008047000a 0x92016c02d0009 0xd4402802d05da))) (q (q (w 0x640008047101e 0x20c003801d0092 0x6401580048033 0x1fd406980388057) (w 0x7e459c87ff0fee 0x97c02080250022 0x1e40158019000a 0x1600e80070ba6)) (q (w 0x2062003c0771c89 0x460028809002a 0x2c2e0821d005d 0x7c408d89e68033) (w 0xae1e98596804b 0x622016c1b900a1 0xb4096884917e2 0xfac0788547030a))))) (q (q (q (q (w 0x51c04e811703d6 0x193400f805300d6 0x1b5400183d30336 0x77c00c402f8016) (w 0x1d240ca80450e72 0xf4c36a819b0c9a 0x5a01ac4a7090e 0x5a40df81eb0306)) (q (w 0x5e11b823902c6 0xce002803311a1 0x1743ff80071179 0x124c0184007800a) (w 0x1a006c001001a 0xc6123803300e6 0x1c008c0010021 0x57c2878a5c8073))) (q (q (w 0x40c1a9803d104a 0x25c51986090086 0x2bc5fd80010cca 0x10e0058015004e) (w 0xd4c35b815f02ad 0xee2e983d30076 0xcc00380430071 0xe6002803100ba)) (q (w 0xbc038850f1cd1 0xf200fc33f003e 0x261406a80db005a 0x231c2be8d530236) (w 0x5401b87ff003e 0xcfc15888c5119a 0x8403c800b000a 0x7e0198015006e)))) (q (q (q (w 0x246a983df0049 0xfa2004c0050afa 0x1d044fb85470a06 0x7ac20a826f04c2) (w 0x61c0b4801704ee 0x5940d5812b037e 0x8c0cd86d50c9a 0x1c40948009118e)) (q (w 0xdc01383d30ffe 0xcfc15888c5002a 0x1f740cf88230996 0x208c6d7800b119a) (w 0xdc03c8021003e 0x2052004c033002a 0xcc004800100e6 0xba43c181608013))) (q (q (w 0x33c0548da30216 0x7ec06b40178c12 0x38c159818502d2 0x1b5401680951b9a) (w 0xba400d8c16803f 0x1ffa00dc6bf0bb2 0x96400b88c7003e 0x1afc19f8079023a)) (q (w 0x18d46908b6703da 0x210c2ec83ef0cd6 0x2324304801b051a 0x2c00a88c1118a) (w 0x208c265816c802f 0x19ac0f68b67002e 0x13cc3af86091a42 0x230446288c90042)))))) (q (q (q (q (w 0x17641f786650aa2 0x5402e80390012 0x5e002800b0066 0xcc00b80430021) (w 0x1401c805d0012 0x7c428f89848013 0x36c06588c7002f 0x1f74421803500f6)) (q (w 0xac007803f0252 0x231401087ff00ca 0xdc03c88c3119a 0x2c0028033002a) (w 0x29c0068938801f 0x1ec00b400d8066 0x1f4440788250196 0x1e404b803f007a))) (q (q (w 0xe5c14b800b000a 0x5401b822f0052 0x20540198eb70002 0x3c00080af001a) (w 0x5401b80270062 0x14004805d0066 0x3e37c816c801b 0x29c057803b1261)) (q (w 0x2c01980150ae2 0x6e004822e802f 0x6c00080e91009 0x14019805d000e) (w 0x121c14a8018800f 0x231401087ff07a6 0x2402e88c31182 0x176419f8033002a)))) (q (q (q (w 0x2c002800d000e 0x6613884628017 0x64505851f137d 0x51425f803d104a) (w 0x2d9c1068635001e 0x2ef45ca807b0cd6 0x202c01f80290fa2 0xcfc33280790082)) (q (w 0x176400e86090002 0x5c00980110d7a 0xcc00a80070016 0x14006800900ba) (w 0x421b80028003 0x66 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  intro h27 h28 h44 h60 h64 h74 h80 h81 h91 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3926 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1168 85),Z2047,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,(R (R Z4019 u20 20) u32 32),Z285,Z285⟩,Z1536,Z2256,Z2906⟩,⟨⟨(R Z644 u5 5),Z4105,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1755,Z2381,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u27 Z956 27),(R u101 Z1895 101),(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3944 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1220,(R u57 Z2067 57),Z2792⟩,⟨⟨(R Z349 u69 69),(R Z4037 u26 26),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1569,(R u101 Z2307 101),(R u121 Z2933 121)⟩,⟨⟨Z674,Z4123,Z674,Z674⟩,Z1791,Z2401,Z3225⟩,⟨Z1034,(R u101 Z1934 101),Z2592,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3964 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1336 u92 92),(R (R Z2143 u44 44) u170 170),Z2823⟩,⟨⟨(R u1 Z411 1),(R Z4069 u32 32),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1653 u80 80) u92 92),Z2340,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z771 u80 80),Z4142,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1819,Z2425,Z3263⟩,⟨Z1076,(R u37 Z1972 37),Z2645,Z3817⟩⟩,⟨⟨⟨Z176,(R Z3983 u26 26),Z176,Z176⟩,(R u85 Z1481 85),Z2198,Z2855⟩,⟨⟨Z542,Z4086,Z542,Z542⟩,Z1723,Z2362,(R u57 Z3111 57)⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4163,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z1859,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3317⟩,⟨(R u85 Z1111 85),Z2017,Z2679,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3930 u12 12),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,Z2051,Z2764⟩,⟨⟨(R Z294 u69 69),(R Z4023 u20 20),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1540,Z2264,Z2910⟩,⟨⟨Z650,Z4109,Z650,Z650⟩,Z1761,Z2386,Z3198⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),Z2560,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1225,(R u57 Z2080 57),Z2797⟩,⟨⟨Z383,(R Z4041 u26 26),Z383,Z383⟩,Z1583,(R u101 Z2316 101),(R u121 Z2937 121)⟩,⟨⟨(R Z697 u142 142),Z4128,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1799,Z2409,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z1039 u92 92),(R u101 Z1938 101),Z2606,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1340 u74 74) u92 92),(R Z2166 u74 74),Z2830⟩,⟨⟨(R u65 Z447 65),(R Z4073 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1657 u80 80) u92 92),Z2344,(R u121 Z2977 121)⟩,⟨⟨(R Z775 u80 80),Z4147,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R Z1843 u44 44) u164 164),Z2429,Z3298⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u60 Z2649 60),Z3825⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,(R u85 Z1490 85),Z2205,Z2863⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,Z1728,Z2368,(R u121 Z3132 121)⟩,⟨Z923,Z1865,Z2472,Z3322⟩,⟨(R u21 Z1130 21),Z2024,Z2686,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3934 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1203 u20 20) u32 32),Z2057,Z2768⟩,⟨⟨Z331,(R Z4027 u20 20),Z331,Z331⟩,Z1544,(R Z2273 u124 124),(R u57 Z2923 57)⟩,⟨⟨Z657,Z4114,Z657,Z657⟩,Z1770,Z2390,Z3204⟩,⟨Z1018,(R u37 Z1908 37),(R Z2567 u178 178),Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u121 Z2102 121),Z2803⟩,⟨⟨Z398,(R Z4045 u26 26),Z398,Z398⟩,Z1595,Z2325,(R u121 Z2941 121)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4133,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1809,Z2414,Z3242⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,(R (R Z2619 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,(R u27 Z1358 27),Z2170,Z2839⟩,⟨⟨Z477,(R Z4078 u32 32),Z477,Z477⟩,(R u37 (R u1 Z1672 1) 37),Z2348,(R u121 Z2981 121)⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1849,Z2435,Z3305⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),(R u60 Z2655 60),(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,Z1510,Z2219,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z600,Z4095,Z600,Z600⟩,Z1735,Z2373,(R u121 Z3144 121)⟩,⟨Z927,Z1869,(R Z2483 u80 80),Z3352⟩,⟨(R u21 Z1142 21),Z2029,(R Z2695 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3939 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1216,Z2061,Z2777⟩,⟨⟨Z335,(R Z4032 u20 20),Z335,Z335⟩,Z1550,(R u37 Z2278 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨(R Z669 u69 69),Z4118,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1782,Z2395,Z3208⟩,⟨Z1025,(R u37 Z1915 37),Z2588,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),Z2135,Z2812⟩,⟨⟨(R Z404 u80 80),(R Z4065 u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1634,Z2333,(R u121 Z2945 121)⟩,⟨⟨Z727,Z4137,Z727,Z727⟩,Z1813,Z2418,Z3259⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z2641,Z3773⟩⟩,⟨⟨⟨Z172,Z3977,Z172,Z172⟩,(R u21 Z1456 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2849⟩,⟨⟨(R u27 Z529 27),Z4082,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u101 (R u65 Z1698 65) 101),Z2356,(R u121 Z3039 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1854,Z2450,(R Z3312 u124 124)⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),(R u60 Z2664 60),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z190,Z4009,Z190,Z190⟩,Z1529,Z2250,Z2895⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4101,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1751,Z2377,Z3167⟩,⟨(R Z932 u81 81),(R u101 Z1890 101),(R Z2487 u80 80),Z3449⟩,⟨(R u85 Z1158 85),Z2043,(R u37 (R u21 Z2716 21) 37),(R Z3920 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3927 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1169 85),Z2048,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z287,(R Z4020 u20 20),Z287,Z287⟩,Z1537,Z2258,Z2907⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,Z1756,Z2382,(R (R Z3182 u64 64) u190 190)⟩,⟨Z968,(R u101 Z1896 101),(R Z2537 u81 81),Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3946 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,(R u57 Z2070 57),Z2793⟩,⟨⟨(R Z352 u69 69),(R Z4038 u26 26),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1571 27),(R u101 Z2310 101),(R u121 Z2934 121)⟩,⟨⟨Z683,Z4124,Z683,Z683⟩,Z1796,Z2402,Z3231⟩,⟨(R Z1036 u92 92),(R u101 Z1935 101),Z2593,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3966 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1337 u74 74) u92 92),Z2154,Z2824⟩,⟨⟨(R u1 Z414 1),(R Z4070 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1654 u92 92),Z2341,(R u57 Z2951 57)⟩,⟨⟨(R Z772 u80 80),Z4143,(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1839 u44 44) u164 164),Z2426,Z3292⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),Z2646,Z3820⟩⟩,⟨⟨⟨Z177,(R Z3987 u32 32),Z177,Z177⟩,(R u85 Z1482 85),Z2201,Z2856⟩,⟨⟨Z543,Z4087,Z543,Z543⟩,Z1724,Z2365,(R u57 Z3112 57)⟩,⟨⟨Z920,Z4164,Z920,Z920⟩,Z1861,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u85 Z1112 85),Z2019,Z2680,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3931 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2052,Z2765⟩,⟨⟨(R Z296 u69 69),(R Z4024 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1541,Z2267,Z2911⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,Z1762,Z2387,Z3199⟩,⟨(R (R Z983 u81 81) u91 91),Z1905,(R Z2562 u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3950,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1226,(R u121 Z2093 121),Z2799⟩,⟨⟨Z385,(R Z4042 u26 26),Z385,Z385⟩,Z1587,(R u101 Z2317 101),(R u121 Z2938 121)⟩,⟨⟨Z706,Z4129,Z706,Z706⟩,Z1800,Z2411,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z1040 u92 92),(R u101 Z1939 101),(R (R Z2615 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u27 Z1344 27) 28),(R Z2167 u74 74),Z2832⟩,⟨⟨(R u65 Z450 65),(R Z4074 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1658 u80 80) u92 92),Z2345,(R u121 Z2978 121)⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,(R (R Z1844 u44 44) u164 164),Z2430,Z3299⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z2650,Z3854⟩⟩,⟨⟨⟨Z181,Z3995,Z181,Z181⟩,(R u85 Z1493 85),Z2214,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,Z1729,Z2369,(R u121 Z3137 121)⟩,⟨Z924,Z1866,Z2473,Z3325⟩,⟨(R u21 Z1131 21),Z2025,Z2689,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3935 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1213,Z2058,Z2770⟩,⟨⟨Z332,(R Z4028 u20 20),Z332,Z332⟩,Z1545,(R Z2274 u124 124),(R u57 Z2924 57)⟩,⟨⟨Z660,Z4115,Z660,Z660⟩,Z1771,Z2391,Z3205⟩,⟨Z1019,(R u37 Z1910 37),Z2577,Z3598⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3954,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2106 121),Z2804⟩,⟨⟨(R Z400 u80 80),(R Z4046 u26 26),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1599,Z2329,(R u121 Z2942 121)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4134,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1810,Z2415,Z3246⟩,⟨(R u85 Z1060 85),Z1958,Z2621,Z3752⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2181,Z2840⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4079,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u37 (R u1 Z1677 1) 37),Z2349,(R u121 Z2982 121)⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,Z1850,Z2437,Z3306⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),(R u60 Z2658 60),Z3896⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1520,Z2220,Z2888⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z4096,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,Z1737,Z2374,(R u121 Z3150 121)⟩,⟨Z928,Z1870,(R Z2484 u80 80),Z3380⟩,⟨(R u21 Z1144 21),Z2030,(R Z2698 u124 124),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1217,Z2062,Z2778⟩,⟨⟨Z336,(R Z4033 u20 20),Z336,Z336⟩,Z1551,(R u37 Z2290 37),(R u121 Z2930 121)⟩,⟨⟨(R Z670 u69 69),Z4119,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1785,Z2398,Z3209⟩,⟨Z1027,(R Z1931 u166 166),Z2589,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1280 121),(R (R Z2138 u44 44) u170 170),Z2813⟩,⟨⟨(R Z405 u80 80),(R Z4066 u32 32),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1636,Z2335,Z2946⟩,⟨⟨Z765,Z4139,Z765,Z765⟩,Z1814,Z2420,Z3260⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),Z2642,Z3774⟩⟩,⟨⟨⟨Z173,Z3979,Z173,Z173⟩,(R u21 Z1462 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2850⟩,⟨⟨(R u27 Z531 27),Z4083,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u101 (R u65 Z1703 65) 101),Z2358,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4159,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1855,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3313 u124 124)⟩,⟨(R u85 Z1108 85),Z2009,Z2674,(R Z3901 u26 26)⟩⟩,⟨⟨⟨Z262,Z4013,Z262,Z262⟩,Z1530,Z2251,Z2899⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4102,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1752,Z2378,Z3178⟩,⟨(R Z934 u81 81),(R u101 Z1891 101),Z2488,Z3475⟩,⟨(R u85 Z1159 85),Z2044,(R u37 (R u21 Z2719 21) 37),(R (R Z3922 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3928 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),Z2049,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z288,(R Z4021 u20 20),Z288,Z288⟩,Z1538,Z2260,Z2908⟩,⟨⟨Z647,Z4107,Z647,Z647⟩,Z1758,Z2383,(R (R Z3184 u64 64) u190 190)⟩,⟨Z969,(R u101 Z1898 101),Z2541,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,(R u57 Z2074 57),Z2794⟩,⟨⟨Z353,(R Z4039 u26 26),Z353,Z353⟩,(R u27 Z1572 27),(R u101 Z2311 101),(R u121 Z2935 121)⟩,⟨⟨(R Z695 u142 142),Z4125,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1797,Z2406,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z1037 u92 92),(R u101 Z1936 101),Z2594,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3967,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1338 u74 74) u92 92),Z2164,Z2826⟩,⟨⟨(R u65 Z443 65),(R Z4071 u32 32),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1655 u80 80) u92 92),Z2342,(R u57 Z2952 57)⟩,⟨⟨(R Z773 u80 80),Z4144,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1840 u44 44) u164 164),Z2427,Z3293⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),Z2647,Z3823⟩⟩,⟨⟨⟨Z178,Z3989,Z178,Z178⟩,(R u85 Z1487 85),Z2202,Z2859⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,Z1726,Z2366,(R u57 Z3117 57)⟩,⟨⟨Z921,Z4167,Z921,Z921⟩,Z1862,Z2463,Z3319⟩,⟨Z1128,Z2020,Z2683,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3932 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1192,Z2054,Z2766⟩,⟨⟨(R Z297 u69 69),(R Z4025 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1542,(R Z2270 u124 124),(R u57 Z2915 57)⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,Z1763,Z2388,Z3200⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1906 37),(R Z2563 u178 178),Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,(R u121 Z2096 121),Z2801⟩,⟨⟨Z386,(R Z4043 u26 26),Z386,Z386⟩,Z1588,(R u101 Z2320 101),(R u121 Z2939 121)⟩,⟨⟨Z707,Z4131,Z707,Z707⟩,Z1801,Z2412,Z3239⟩,⟨(R Z1041 u92 92),(R u101 Z1940 101),(R (R Z2616 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 (R u27 Z1346 27) 28),(R Z2168 u74 74),Z2837⟩,⟨⟨(R Z455 u74 74),(R Z4075 u32 32),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1659,Z2346,(R u121 Z2979 121)⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1845,Z2432,Z3300⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R u60 Z2652 60),Z3866⟩⟩,⟨⟨⟨Z182,Z3997,Z182,Z182⟩,Z1496,Z2217,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z559 u91 91),Z4093,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1732,Z2370,(R u121 Z3138 121)⟩,⟨Z925,Z1867,Z2475,Z3327⟩,⟨(R u21 Z1133 21),Z2026,Z2692,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3936 u12 12),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1214,Z2059,Z2771⟩,⟨⟨Z333,(R Z4029 u20 20),Z333,Z333⟩,Z1546,(R Z2275 u124 124),(R u57 Z2925 57)⟩,⟨⟨(R Z666 u69 69),Z4116,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1773,Z2392,Z3206⟩,⟨Z1021,(R u37 Z1911 37),Z2583,Z3613⟩⟩,⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2109 121),Z2806⟩,⟨⟨(R Z401 u80 80),(R Z4048 u26 26),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1600 u91 91),Z2330,(R u121 Z2943 121)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4135,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1811,Z2416,Z3247⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2627,Z3756⟩⟩,⟨⟨⟨Z154,Z3975,Z154,Z154⟩,(R u21 Z1449 21),Z2188,Z2841⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,(R u37 (R u1 Z1678 1) 37),Z2351,(R u121 Z3036 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4154,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1852,Z2439,Z3310⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),Z2659,Z3897⟩⟩,⟨⟨⟨Z186,Z4005,Z186,Z186⟩,(R (R Z1521 u26 26) u32 32),Z2221,Z2889⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4099,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1749,Z2375,Z3155⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R Z2485 u80 80),Z3412⟩,⟨(R u85 Z1156 85),Z2031,Z2700,(R Z3918 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1218,Z2063,Z2790⟩,⟨⟨Z343,(R (R Z4035 u26 26) u32 32),Z343,Z343⟩,Z1553,(R Z2299 u173 173),(R u121 Z2931 121)⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,Z1787,Z2399,Z3210⟩,⟨Z1028,(R u101 Z1932 101),Z2590,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1319,(R (R Z2140 u44 44) u170 170),Z2814⟩,⟨⟨Z406,(R Z4067 u32 32),Z406,Z406⟩,Z1641,Z2336,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z767,Z4140,Z767,Z767⟩,Z1817,Z2421,Z3261⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),Z2643,Z3810⟩⟩,⟨⟨⟨Z174,Z3980,Z174,Z174⟩,(R Z1470 u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2851⟩,⟨⟨(R u27 Z532 27),Z4084,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u101 (R u65 Z1704 65) 101),Z2359,Z3105⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4160,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1857,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3315 u124 124)⟩,⟨(R u85 Z1109 85),Z2011,Z2676,(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4015,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1532,Z2253,Z2901⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z4103,(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,Z1753,Z2379,(R (R Z3179 u64 64) u190 190)⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z2490 57),Z3488⟩,⟨(R u85 Z1166 85),Z2045,(R u37 (R u21 Z2720 21) 37),(R (R Z3923 u12 12) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3929 u12 12),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1171 85),Z2050,Z2753⟩,⟨⟨Z290,(R Z4022 u20 20),Z290,Z290⟩,Z1539,Z2262,Z2909⟩,⟨⟨Z648,Z4108,Z648,Z648⟩,Z1760,Z2385,Z3196⟩,⟨Z972,(R u101 Z1901 101),Z2553,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3948,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,(R u57 Z2076 57),Z2796⟩,⟨⟨Z370,(R Z4040 u26 26),Z370,Z370⟩,Z1582,(R u101 Z2313 101),(R u121 Z2936 121)⟩,⟨⟨(R Z696 u142 142),Z4127,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1798,Z2408,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z1038,(R u101 Z1937 101),Z2600,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3968,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1339 u74 74),(R Z2165 u74 74),Z2829⟩,⟨⟨(R u65 Z446 65),(R Z4072 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1656 u80 80),Z2343,(R u57 Z2954 57)⟩,⟨⟨(R Z774 u80 80),Z4146,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1842 u44 44) u164 164),Z2428,Z3294⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2648,Z3824⟩⟩,⟨⟨⟨Z179,Z3990,Z179,Z179⟩,(R u85 Z1488 85),Z2203,Z2862⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,Z1727,Z2367,(R u57 Z3118 57)⟩,⟨Z922,Z1864,Z2467,Z3321⟩,⟨Z1129,Z2022,Z2685,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3933 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1198,Z2056,Z2767⟩,⟨⟨(R Z298 u69 69),(R Z4026 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1543,(R Z2272 u124 124),(R u57 Z2917 57)⟩,⟨⟨Z656,Z4113,Z656,Z656⟩,Z1765,Z2389,Z3203⟩,⟨Z1016,(R u37 Z1907 37),(R Z2565 u178 178),Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1228,(R u121 Z2100 121),Z2802⟩,⟨⟨Z389,(R Z4044 u26 26),Z389,Z389⟩,Z1589,(R u101 Z2322 101),(R u121 Z2940 121)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4132,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1808,Z2413,Z3240⟩,⟨(R u21 Z1049 21),(R u101 Z1941 101),(R (R Z2618 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1353 27),(R Z2169 u74 74),Z2838⟩,⟨⟨Z466,(R Z4077 u32 32),Z466,Z466⟩,(R u37 (R u1 Z1666 1) 37),Z2347,(R u121 Z2980 121)⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,Z1846,Z2434,Z3304⟩,⟨(R u21 Z1086 21),(R u101 Z1995 101),Z2653,Z3868⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1500,Z2218,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z564 u91 91),Z4094,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1734,Z2372,(R u121 Z3143 121)⟩,⟨Z926,Z1868,Z2482,Z3328⟩,⟨(R u21 Z1140 21),Z2028,(R Z2694 u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3938 u12 12),Z35,Z35⟩,Z1215,Z2060,Z2776⟩,⟨⟨Z334,(R Z4030 u20 20),Z334,Z334⟩,Z1547,Z2276,(R u57 Z2926 57)⟩,⟨⟨(R Z668 u69 69),Z4117,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1774,Z2394,Z3207⟩,⟨Z1022,(R u37 Z1913 37),Z2586,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3957,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1268 121),Z2117,Z2811⟩,⟨⟨(R Z403 u80 80),(R Z4049 u26 26),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1605 u91 91),Z2332,(R u121 Z2944 121)⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1812,Z2417,Z3258⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),Z2640,Z3769⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3976,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u21 Z1452 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2842⟩,⟨⟨(R u27 Z528 27),Z4081,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u101 (R u65 Z1692 65) 101),Z2354,(R u121 Z3037 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4155,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1853,Z2444,(R Z3311 u124 124)⟩,⟨(R u85 Z1106 85),(R u101 Z1999 101),(R u60 Z2661 60),Z3898⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,Z1527,Z2222,Z2894⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z4100,(R (R (R Z614 u74 74) u80 80) u92 92),(R (R (R Z614 u74 74) u80 80) u92 92)⟩,Z1750,Z2376,Z3158⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R Z2486 u80 80),Z3415⟩,⟨(R u85 Z1157 85),Z2042,(R u37 (R u21 Z2710 21) 37),(R Z3919 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3943 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1219,Z2064,Z2791⟩,⟨⟨Z346,(R Z4036 u26 26),Z346,Z346⟩,(R u27 Z1566 27),(R u101 Z2304 101),(R u121 Z2932 121)⟩,⟨⟨Z672,Z4122,Z672,Z672⟩,Z1788,Z2400,Z3211⟩,⟨Z1031,(R u101 Z1933 101),Z2591,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3963 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1335 u74 74) u92 92),(R (R Z2141 u44 44) u170 170),Z2815⟩,⟨⟨(R u1 Z408 1),(R Z4068 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1647,Z2339,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z768,Z4141,Z768,Z768⟩,Z1818,Z2424,Z3262⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),Z2644,Z3816⟩⟩,⟨⟨⟨Z175,(R Z3981 u20 20),Z175,Z175⟩,(R u85 Z1475 85),(R (R Z2196 u59 59) u171 171),Z2852⟩,⟨⟨Z539,Z4085,Z539,Z539⟩,Z1712,Z2361,(R u57 Z3106 57)⟩,⟨⟨Z883,Z4161,Z883,Z883⟩,Z1858,(R (R Z2459 u64 64) u176 176),(R Z3316 u124 124)⟩,⟨(R u85 Z1110 85),Z2016,Z2677,Z3904⟩⟩,⟨⟨⟨Z284,(R (R Z4017 u20 20) u26 26),Z284,Z284⟩,Z1533,Z2254,Z2902⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,Z1754,Z2380,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u27 Z954 27),(R u101 Z1894 101),Z2511,Z3491⟩,⟨(R u85 Z1167 85),Z2046,(R u101 (R u85 Z2736 85) 101),(R (R Z3925 u12 12) u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
