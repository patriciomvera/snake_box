import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2695201 : Store4 := (node (node (node (node (node (lf 57349) (lf 123705863905425) (lf 14027432133) (lf 1007707)) (node (lf 7379382255801213173892) (lf 3154436111) (lf 120960574849172) (lf 3522847)) (node (lf 99516071190661) (lf 12819341499) (lf 6510338139) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 9445602264933595480224) (lf 7047258185) (lf 116561118134336))) (node (node (lf 10000343173) (lf 125906229502117) (lf 14027448519) (lf 210014909087838)) (node (lf 113810124955783) (lf 35737416605713) (lf 6376104027) (lf 3522869)) (node (lf 2080563219) (lf 68723570810909) (lf 123160269275294) (lf 3457383)) (node (lf 86441664369572614550798350) (lf 125908377215173) (lf 13429788193594314162220) (lf 86441664369572614550798350))) (node (node (lf 4765048839) (lf 127554490237064) (lf 62128917192777) (lf 3227907)) (node (lf 1543675923) (lf 12953460881) (lf 53332555767885) (lf 3547567)) (node (lf 88520954929289) (lf 139100905971869) (lf 141302345441489) (lf 3449251)) (node (lf 35736342749209) (lf 1646665) (lf 132507191861423) (lf 35736342749209))) (node (node (lf 84122371432583) (lf 11879686309) (lf 132505178546321) (lf 3178773)) (node (lf 46730922074117) (lf 103915996881045) (lf 139103053766869) (lf 3375445)) (node (lf 10404369013426366930962) (lf 12819325087) (lf 128108474179749) (lf 3539327)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 88521357631633)))) (node (node (node (lf 1106053) (lf 8265006124671624773784) (lf 14832738501) (lf 1711436586065690684)) (node (lf 86321394720901) (lf 7449468943) (lf 188022797254678) (lf 3326247)) (node (lf 117108525670533) (lf 1548349) (lf 6510338127) (lf 3490145)) (node (lf 121508719730829) (lf 46734412161093) (lf 16175145189) (lf 1736788))) (node (node (lf 13221601413) (lf 1368103) (lf 14966972615) (lf 1720442135247568958)) (node (lf 1187857) (lf 12953460911) (lf 8255135771) (lf 3326265)) (node (lf 10268893331) (lf 139101174472891) (lf 12986944728738600452128) (lf 3285391)) (node (lf 87421577519247) (lf 1026932878649892996) (lf 139104396091565) (lf 87421577519247))) (node (node (lf 13355786375) (lf 163831125229612) (lf 101553901283135817486237712) (lf 3326211)) (node (lf 10403094675) (lf 3959857203) (lf 53332555702301) (lf 3408201)) (node (lf 119307817394313) (lf 1564735) (lf 8302034753247350751392) (lf 3391869)) (node (lf 53330676293663) (lf 44535120437257) (lf 62129856716849) (lf 53330676293663))) (node (node (lf 110511187370119) (lf 12684992677) (lf 745555) (lf 3424537)) (node (lf 46732801187861) (lf 12148048020) (lf 139103322218709) (lf 3490133)) (node (lf 120407194837147) (lf 35738356260897) (lf 1062977070777794724) (lf 1179664)) (node (lf 106113677910169) (lf 1794253) (lf 9445818464106941382832) (lf 106113677910169)))) (node (node (node (lf 1089541) (lf 55528894275589) (lf 14832738445) (lf 141304224653533)) (node (lf 918828892453707908) (lf 11745419407) (lf 123709622493337) (lf 3211569)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 778319) (lf 3391845)) (node (lf 8117414157133615939724) (lf 55530236715013) (lf 68727060930661) (lf 1966192))) (node (node (lf 7231862348606289805445) (lf 1368199) (lf 16040714383) (lf 141303419248833)) (node (lf 97316510998665) (lf 132504104607919) (lf 122060556427418) (lf 3309887)) (node (lf 10671546515) (lf 106115557138605) (lf 1585320401323032608) (lf 3457393)) (node (lf 8191210140627843104918) (lf 598087) (lf 1135039063399170220) (lf 8191210140627843104918))) (node (node (lf 7305658333200028598407) (lf 12483674284) (lf 132506252353743) (lf 3514795)) (node (lf 29138736029715) (lf 4094074931) (lf 68725718556701) (lf 3162443)) (node (lf 972861642219094152) (lf 4228341791) (lf 9445746396616225063072) (lf 3506557)) (node (lf 35736342732817) (lf 12101532530700077023240) (lf 13577312605488510795824) (lf 35736342732817))) (node (node (lf 110510650499205) (lf 15906349229) (lf 1531274456545771540) (lf 3293467)) (node (lf 99516071190675) (lf 20938489908) (lf 139103322218653) (lf 3424599)) (node (lf 981886983952629915) (lf 106115691323553) (lf 7449894983) (lf 123155772080156)) (node (lf 123708011454623) (lf 6241787981) (lf 1007667) (lf 123708011454623)))) (node (node (node (lf 4630618117) (lf 12148056197) (lf 7449747535) (lf 140754468831420)) (node (lf 9961593105863934074886) (lf 8781505959783715618958) (lf 123159866671256) (lf 3375413)) (node (lf 1237015) (lf 68723839311917) (lf 123710025195679) (lf 3539301)) (node (lf 52229017165847) (lf 11953940561512800755716) (lf 68727060930605) (lf 52229017165847))) (node (node (lf 1543626759) (lf 11879620745) (lf 53331750395977) (lf 141303352131776)) (node (lf 7674638247921714299016) (lf 16174686381) (lf 53332555816989) (lf 3440961)) (node (lf 18143619768341) (lf 139101174472877) (lf 141302345474265) (lf 3391859)) (node (lf 18144022470681) (lf 581639) (lf 7584211023) (lf 18144022470681))) (node (node (lf 13745036271621) (lf 7315267629) (lf 114912724066449) (lf 3293455)) (node (lf 46732801122323) (lf 4094074901) (lf 105181121517887267174711324) (lf 3293515)) (node (lf 17044376608787) (lf 106115691405471) (lf 13134568226422340206660) (lf 3408255)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 132507057660081) (lf 53328528744465))) (node (node (lf 10268844169) (lf 4228259887) (lf 121510599237781) (lf 3440925)) (node (lf 117110136283283) (lf 4228341811) (lf 139103053652125) (lf 3391835)) (node (lf 51131384569883) (lf 141300197728417) (lf 1612345847780524070) (lf 1294366)) (node (lf 106113677893777) (lf 7315628109) (lf 1666398938913718322) (lf 106113677893777))))) (node (node (node (node (lf 155653) (lf 123708011454617) (lf 14832771277) (lf 1007675)) (node (lf 15944059559941) (lf 7449468967) (lf 990910679573102740) (lf 3227941)) (node (lf 117108257235077) (lf 12685107355) (lf 6510338127) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 1153027620231053472) (lf 7584161865) (lf 1572928))) (node (node (lf 11074084997) (lf 125905692565637) (lf 14966989007) (lf 210014909087806)) (node (lf 113811198828687) (lf 62126769446957) (lf 6241869907) (lf 3211577)) (node (lf 2080563207) (lf 68723570745373) (lf 122610177917086) (lf 3506535)) (node (lf 86441664369572614550765582) (lf 117111478853765) (lf 13429788191944442740780) (lf 86441664369572614550765582))) (node (node (lf 9597689991) (lf 127555161342088) (lf 53331750363153) (lf 3252619)) (node (lf 1812111379) (lf 16174817457) (lf 68725987057749) (lf 3178821)) (node (lf 119307817394327) (lf 139100905906333) (lf 141302345441441) (lf 3187075)) (node (lf 53328528793625) (lf 44535120453701) (lf 16040706222) (lf 53328528793625))) (node (node (lf 9731907719) (lf 12685025453) (lf 132506252353681) (lf 3211543)) (node (lf 46732801155093) (lf 103366241058964) (lf 121510733455517) (lf 3391829)) (node (lf 10404369013426501148690) (lf 12819226783) (lf 130307497435301) (lf 85771570872336)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 106113677910173)))) (node (node (node (lf 1204357) (lf 8265006124671624773776) (lf 15906480325) (lf 1711436586065559612)) (node (lf 95117487743109) (lf 11879702695) (lf 188021991850006) (lf 3195179)) (node (lf 117110136348821) (lf 35738222026805) (lf 6510338079) (lf 3514795)) (node (lf 6936696433977169445004) (lf 55530505183301) (lf 15638241481) (lf 1835104))) (node (node (lf 11074183301) (lf 161631296610310) (lf 16040714439) (lf 141304224686305)) (node (lf 44533509398541) (lf 11879702673) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 87421443301511) (lf 103916399665309) (lf 1585320401457348640) (lf 3375473)) (node (lf 105014032031895) (lf 1026937276964839556) (lf 139104127590605) (lf 105014032031895))) (node (node (lf 11208351879) (lf 1433773) (lf 123709085573321) (lf 3350935)) (node (lf 10403111059) (lf 3557187603) (lf 68725987057693) (lf 3424585)) (node (lf 720660063086346376) (lf 4362592315) (lf 9445746397716005191840) (lf 3416479)) (node (lf 18143888220177) (lf 57729796874249) (lf 62129722499121) (lf 18143888220177))) (node (node (lf 13490004103) (lf 11611185293) (lf 679955) (lf 3473689)) (node (lf 46732801122309) (lf 1564839) (lf 123709890928797) (lf 3539285)) (node (lf 102814874558611) (lf 4362592305) (lf 127558718357668) (lf 1245208)) (node (lf 123705863954585) (lf 1794255) (lf 9445818463007429755056) (lf 123705863954585)))) (node (node (node (lf 2483101701) (lf 1315106069726666756) (lf 15906480269) (lf 141304224653501)) (node (lf 17043571204103) (lf 12819226767) (lf 119311307448473) (lf 3244337)) (node (lf 7822230220957885309074) (lf 35738221977645) (lf 6375989279) (lf 3424613)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 62129722662989) (lf 2064508))) (node (node (lf 1105927) (lf 11879637157) (lf 1712209) (lf 141304157569248)) (node (lf 114910844690577) (lf 132503030849681) (lf 1810525) (lf 3350935)) (node (lf 10671546503) (lf 106115557138589) (lf 141302345490653) (lf 3482023)) (node (lf 8191210140627843104910) (lf 4899528711) (lf 1135037413527748780) (lf 8191210140627843104910))) (node (node (lf 1122313) (lf 1417261) (lf 123709085573265) (lf 3547567)) (node (lf 46730922074131) (lf 3557187621) (lf 68725718491165) (lf 3195211)) (node (lf 972865490711134344) (lf 4228243487) (lf 827491) (lf 3539325)) (node (lf 53328528777233) (lf 12101532530700077006856) (lf 13577312605488242360368) (lf 53328528777233))) (node (node (lf 10268778629) (lf 15906218125) (lf 1531270608053633044) (lf 3326235)) (node (lf 117108257235091) (lf 20938391576) (lf 139103053717709) (lf 3473751)) (node (lf 981886983818403986) (lf 141300197744817) (lf 7449665575) (lf 1277980)) (node (lf 88521223381137) (lf 5436448781) (lf 811091) (lf 88521223381137)))) (node (node (node (lf 2483200005) (lf 15369412773) (lf 5436465167) (lf 140754468700348)) (node (lf 87420906365063) (lf 1450033) (lf 119311240331416) (lf 3391797)) (node (lf 1677910035) (lf 68723839311901) (lf 123710025097375) (lf 3359079)) (node (lf 34636696838159) (lf 11953940565911115702276) (lf 68726792429645) (lf 34636696838159))) (node (node (lf 2617368583) (lf 15637717129) (lf 62127843418185) (lf 3162371)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 68725718605909) (lf 3473729)) (node (lf 2214797335) (lf 139101174472861) (lf 123709890961569) (lf 3424627)) (node (lf 18144022470673) (lf 113812943986823) (lf 7584210991) (lf 18144022470673))) (node (node (lf 40133852209157) (lf 4094009381) (lf 123709085556881) (lf 3457297)) (node (lf 29139004497941) (lf 3557072917) (lf 123709890978005) (lf 3342667)) (node (lf 32437673631771) (lf 12953575599) (lf 13134568226422340206628) (lf 3441023)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 141303419314385) (lf 53330676293657))) (node (node (lf 110511187435657) (lf 3288719375) (lf 120960776315076) (lf 3522845)) (node (lf 86321931657349) (lf 8254906427) (lf 9298167940976811278492) (lf 3178845)) (node (lf 33537319477269) (lf 869299194305052832) (lf 1612349146718060582) (lf 138549069316126)) (node (lf 123705863938193) (lf 6241755149) (lf 1024123) (lf 123705863938193))))) (node (node (node (node (lf 155655) (lf 123708011454609) (lf 15906513101) (lf 2072701)) (node (lf 24740152582149) (lf 4228243471) (lf 6375923735) (lf 3227943)) (node (lf 117110136316053) (lf 12819325083) (lf 794719) (lf 3440993)) (node (lf 86322065875085) (lf 1153027620096835744) (lf 62129454227529) (lf 1638472))) (node (node (lf 13221568645) (lf 125906229436549) (lf 16040730831) (lf 210014908956734)) (node (lf 927837190414786694) (lf 62126769446929) (lf 6241869851) (lf 3227961)) (node (lf 10256524826167014998022) (lf 106115557187765) (lf 1843297) (lf 3195245)) (node (lf 105014166282395) (lf 125907571875973) (lf 139104396091621) (lf 105014166282395))) (node (node (lf 10134560903) (lf 127555161325704) (lf 62127843385361) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 16174686353) (lf 53332555767837) (lf 3227973)) (node (lf 119307817394325) (lf 7084401006900703232156) (lf 141302345375905) (lf 3219847)) (node (lf 35736342749201) (lf 44535120453641) (lf 1974385) (lf 35736342749201))) (node (node (lf 110510650499207) (lf 11879686285) (lf 8855446076609906966672) (lf 3375385)) (node (lf 29139004465157) (lf 12617949348) (lf 139103053766813) (lf 3424597)) (node (lf 87421711769747) (lf 864796144299262110) (lf 129757943210180) (lf 86871082516496)) (node (lf 123705863954589) (lf 181425459019852) (lf 8892402629997261095088) (lf 123705863954589)))) (node (node (node (lf 1204359) (lf 1351717) (lf 13758931085) (lf 14020088513050138345532)) (node (lf 95118293082253) (lf 12819243183) (lf 188022797156374) (lf 3244331)) (node (lf 117110136283269) (lf 68723839311931) (lf 778331) (lf 3539297)) (node (lf 8117288054694580748428) (lf 55531042054213) (lf 16175145161) (lf 138553498501216))) (node (node (lf 13221666949) (lf 1433767) (lf 13893165199) (lf 141304224686273)) (node (lf 82209907356971112272592904) (lf 16174686383) (lf 14967087323) (lf 3211583)) (node (lf 10671562903) (lf 139100906021045) (lf 12986944728738600452128) (lf 3408241)) (node (lf 7010483411371519295630) (lf 1630279) (lf 139104127590573) (lf 7010483411371519295630))) (node (node (lf 13355901063) (lf 1532077) (lf 132505178595529) (lf 3416479)) (node (lf 84672462880915) (lf 1378133375302656018) (lf 68725718556749) (lf 3457353)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 9445746397716005126304) (lf 3441021)) (node (lf 35736342732825) (lf 12101532530700077023300) (lf 13577312605488510992464) (lf 35736342732825))) (node (node (lf 84122371432581) (lf 15906218149) (lf 1744981) (lf 3522841)) (node (lf 83417800140907063963435012) (lf 12752044182) (lf 139103322218701) (lf 3359063)) (node (lf 102815008776339) (lf 11806208975238779502624) (lf 7449944103) (lf 86871887822876)) (node (lf 106113677910161) (lf 14631420108) (lf 1007715) (lf 106113677910161)))) (node (node (node (lf 4630585349) (lf 12148121765) (lf 8707854109071898083468) (lf 139104127525053)) (node (lf 25840603766799) (lf 16040583343) (lf 123709622395033) (lf 3227955)) (node (lf 7822230220957683957892) (lf 35738221977629) (lf 778271) (lf 3457381)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 62129722662957) (lf 8117414157133615890572))) (node (node (lf 1006706695) (lf 11208532105) (lf 53331750412361) (lf 141304157569216)) (node (lf 6493974569610265067656) (lf 12953460909) (lf 53332555817045) (lf 3375425)) (node (lf 711652314142883974) (lf 139101174472885) (lf 141302345490649) (lf 3539313)) (node (lf 8191210140627843072142) (lf 4899528711) (lf 1957999) (lf 8191210140627843072142))) (node (node (lf 13745036271623) (lf 3288703013) (lf 123709085556937) (lf 3383707)) (node (lf 29139004465171) (lf 33538661834773) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 972865490711117960) (lf 11732417495893935505438) (lf 1876069) (lf 3359103)) (node (lf 53330676293661) (lf 128107668906183) (lf 13577312604388730732592) (lf 53330676293661))) (node (node (lf 110511187370117) (lf 1433647) (lf 12544200348022960848916) (lf 3375389)) (node (lf 99516339626131) (lf 4228358203) (lf 121510330736797) (lf 3490135)) (node (lf 1286173) (lf 106115557105825) (lf 1612349146718289990) (lf 98966650126366)) (node (lf 106113677893785) (lf 6241755205) (lf 811059) (lf 106113677893785)))) (node (node (node (lf 4630814725) (lf 15369281669) (lf 7449731143) (lf 139104060407996)) (node (lf 96217938927759) (lf 35737416622097) (lf 123159866572952) (lf 3424565)) (node (lf 2080579607) (lf 33538661785629) (lf 123160269373646) (lf 3408231)) (node (lf 86441664234464075638292494) (lf 117111747322053) (lf 68726792429613) (lf 86441664234464075638292494))) (node (node (lf 2617434119) (lf 96768164659336) (lf 44535388905489) (lf 3187075)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 51133398294557) (lf 3506497)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 141302345474257) (lf 3506547)) (node (lf 35736342749213) (lf 13826064583) (lf 909391) (lf 35736342749213))) (node (node (lf 40133852274697) (lf 3020201997) (lf 132506252353737) (lf 3522833)) (node (lf 46731190542357) (lf 33538661720085) (lf 139103322218715) (lf 3391821)) (node (lf 50029859676187) (lf 12953575583) (lf 13134550210374361710628) (lf 3473791)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 141303419314353) (lf 53330676293649))) (node (node (lf 13490069641) (lf 7449485359) (lf 120960776315028) (lf 3359007)) (node (lf 99516339658901) (lf 8254873627) (lf 1826911) (lf 3277149)) (node (lf 85835946946058649289785356) (lf 1153027620231151792) (lf 1908841) (lf 123157382692916)) (node (lf 123708011454621) (lf 7315496973) (lf 8389615707) (lf 123708011454621))))) (node (node (node (node (lf 141838207991812) (lf 8264866511433774596240) (lf 14027432077) (lf 1711436586065690716)) (node (lf 42333143965709) (lf 7449600047) (lf 188022797254726) (lf 3309863)) (node (lf 99516339626117) (lf 104466222637210) (lf 6510338079) (lf 3473761)) (node (lf 121506572181645) (lf 1613893) (lf 132506789388489) (lf 123159530176596))) (node (node (lf 10000375941) (lf 1026919682631049348) (lf 14027448463) (lf 210014103650366)) (node (lf 927837191354310790) (lf 11216124826914795126800) (lf 6376087579) (lf 3309881)) (node (lf 87421443301523) (lf 106115557187741) (lf 1585320401457348688) (lf 3309933)) (node (lf 122608365609119) (lf 125908377247941) (lf 139104396091597) (lf 122608365609119))) (node (node (lf 11208302727) (lf 483373) (lf 62128917192721) (lf 3293443)) (node (lf 10134659219) (lf 132504104607889) (lf 68725987057741) (lf 3375433)) (node (lf 119307280490633) (lf 9298023808194401632412) (lf 9445746397716005191888) (lf 3375485)) (node (lf 53328528793617) (lf 57729796874309) (lf 62129856946257) (lf 53328528793617))) (node (node (lf 10268778631) (lf 15906250925) (lf 696403) (lf 3408153)) (node (lf 46731190509573) (lf 12617949332) (lf 123709890928845) (lf 3473749)) (node (lf 102815008792731) (lf 1581121) (lf 129757943210148) (lf 123154966773776)) (node (lf 88521357598865) (lf 1695949) (lf 9445818464107209818288) (lf 88521357598865)))) (node (node (node (lf 9798992004) (lf 55528894341157) (lf 15906611405) (lf 1711436585126035516)) (node (lf 112710479126669) (lf 12819226791) (lf 123709622493385) (lf 3309867)) (node (lf 6641530511650192507012) (lf 33539064504349) (lf 6376087583) (lf 3375461)) (node (lf 8117414157133615939732) (lf 46734143692805) (lf 1941613) (lf 1867876))) (node (node (lf 13221798021) (lf 11745419399) (lf 14966972559) (lf 141304224555201)) (node (lf 82209907429036952849055752) (lf 106114751783057) (lf 14832853147) (lf 3244351)) (node (lf 10268893319) (lf 139100906021021) (lf 1585320401457250336) (lf 3441009)) (node (lf 8191075032088930599054) (lf 5302198343) (lf 1080994217999302828) (lf 8191075032088930599054))) (node (node (lf 13356032135) (lf 1532079) (lf 114912858284177) (lf 3449251)) (node (lf 1220629) (lf 1482805) (lf 51132995575837) (lf 3490121)) (node (lf 972865490711134356) (lf 4362592287) (lf 9445746397715736690848) (lf 3473789)) (node (lf 53328528777241) (lf 12101532526851584983048) (lf 13577312605488510992432) (lf 53328528777241))) (node (node (lf 9731907717) (lf 12684992653) (lf 1531274456545771588) (lf 3277083)) (node (lf 86321931657363) (lf 4362510361) (lf 123709890863261) (lf 3408215)) (node (lf 120407194820755) (lf 106115691421857) (lf 7047012391) (lf 98966515908636)) (node (lf 123705863954577) (lf 5436448837) (lf 1007699) (lf 123705863954577)))) (node (node (node (lf 2483134469) (lf 15369347237) (lf 5436465223) (lf 140754468831452)) (node (lf 43432789811215) (lf 16040452239) (lf 123159866671304) (lf 3309875)) (node (lf 7822230220957885309060) (lf 68723839311925) (lf 6375989279) (lf 3506533)) (node (lf 1302559) (lf 11953868503918762827780) (lf 68727060930637) (lf 1302559))) (node (node (lf 2617319431) (lf 15637815463) (lf 62128917192783) (lf 141304157438144)) (node (lf 7674566190327676371080) (lf 11879686289) (lf 68725987057755) (lf 3408193)) (node (lf 1253401) (lf 106115557073053) (lf 141302345490641) (lf 3359091)) (node (lf 1318945) (lf 647239) (lf 925807) (lf 1318945))) (node (node (lf 40133852209159) (lf 4094042157) (lf 132505178579145) (lf 3227913)) (node (lf 46731190509587) (lf 29140480991253) (lf 105181121531399715726917660) (lf 3260747)) (node (lf 1269787) (lf 12953575611) (lf 59930430971973) (lf 3383707)) (node (lf 35736342700049) (lf 119310502109321) (lf 141303419347121) (lf 35736342700049))) (node (node (lf 13490004101) (lf 3288719399) (lf 1531274456545656852) (lf 3391773)) (node (lf 117108525670547) (lf 4094124083) (lf 139103053717661) (lf 3539287)) (node (lf 51129237069845) (lf 141300197728433) (lf 1612349146718289958) (lf 123155906297886)) (node (lf 123705863938201) (lf 7315497029) (lf 679987) (lf 123705863938201)))) (node (node (node (lf 9463472261) (lf 99517413499013) (lf 7449731087) (lf 1153060608667254972)) (node (lf 113810124972175) (lf 62126769446959) (lf 1794139) (lf 3506485)) (node (lf 1677910023) (lf 68723570810925) (lf 123160269373598) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 125907840344261) (lf 13429734148748914294828) (lf 86441664369572614550798358))) (node (node (lf 4764917767) (lf 127555161342116) (lf 62128917192781) (lf 3195139)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 68725718605853) (lf 3522881)) (node (lf 88520954929301) (lf 139100905971885) (lf 141302345474209) (lf 3252619)) (node (lf 53328528793629) (lf 13826056326) (lf 909359) (lf 53328528793629))) (node (node (lf 9740205138888510980100) (lf 7315365933) (lf 123709085524113) (lf 3522835)) (node (lf 29138736029701) (lf 11363464594523139899412) (lf 123709890977949) (lf 3211601)) (node (lf 32437673615379) (lf 106115691307167) (lf 13134568226422339960868) (lf 3506559)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 141303419117745) (lf 88521357631641))) (node (node (lf 13490135177) (lf 4228243495) (lf 118761551593620) (lf 3440927)) (node (lf 117108525703317) (lf 94905178124558541550665754) (lf 6510338139) (lf 3318163)) (node (lf 85837127537679366701088780) (lf 1153027620231151776) (lf 7584161893) (lf 1474612)) (node (lf 106113677861009) (lf 100344827939109294114897932) (lf 8389615675) (lf 106113677861009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a3cac3b1090d 0x1c123cbc3b70a06 0xb8a3ccc6690e82 0x1e6e083821f067a) (w 0x1e76083821905c5 0x12223cfc5fb0c49 0x17bc31247a188ce 0x1c463a587108f47)) (q (w 0x141c24647a58e5a 0x1ea619982e68f4f 0x1b1c3d5c7570dd9 0x1ebe3a587488f5b) (w 0x14ac30387b18e06 0x1ed62cd84c70f67 0x64e20684090325 0x12223dbc5b70c45))) (q (q (w 0x119c23847b98bee 0x1ef63ab87548f77 0x182c31287bf8e8e 0x1cb23e0c5fb0a2a) (w 0x1cb62e686070f5e 0x54a3d3c11d0f4d 0xd7c12847c383d6 0x7a40a9435f86b2)) (q (w 0x1f1e2a985748f8b 0x1f263c284930f11 0x12543c247cb8ed6 0x1f3e3b587cd8f16) (w 0x19de381874b0ced 0x1b823e8c10508f9 0x1e0a3e9c6ed0eae 0x1f563c5877903e2)))) (q (q (q (w 0x1b8432a87370bf1 0x1f5e3ab87008e6f 0x1f6e29787d98eaa 0x121c3eec7d308e5) (w 0x1934381852c8fbf 0x1c8439986f28fc3 0x1f963a586e28fc7 0x162c2b247e78e06)) (q (w 0x1f5e3eb86ec8fd3 0x1c2c38447eb890e 0x12a417e81628e13 0x12a63f086e285fb) (w 0x1b923f0c5fb0c41 0x11d433c87ed8e82 0x17bc31044758306 0x1fbe3ed86248cf3))) (q (q (w 0x1ad23f8c39d08f5 0x1d5c3a347f38eae 0x49633181248feb 0x129e25384a50a59) (w 0x942331c1df0359 0x77c0d747f7856a 0x1fee3ab872a8ff3 0x1ff63bf81050f11)) (q (w 0xf9434786ff0db1 0x3e417347ff8492 0x200e2f882de9003 0xbb2402c3350c35) (w 0x20261ae88078462 0x186a405c23100a1 0x16dc313480d8682 0x20461308250901f))))) (q (q (q (q (w 0x187a34dc74b0d35 0x1c2c34f45a78b4e 0x1ccc37348138dd2 0x20562ae84730e2a) (w 0x42c40bc34105cd 0x206e11682ec9033 0x1cb23f9c7f30ea9 0x17ec2c885b70afe)) (q (w 0x207638586e88e5b 0x207e0fb81df0eed 0x1892410c7570e35 0x16942f148238c02) (w 0x1a3e3478248904b 0x188c3fdc7fb0ea9 0x12b420483ec904f 0x12b62a785510852))) (q (q (w 0x20a615a82150489 0x17aa415c2c30705 0x1222416c5a90572 0x195437687550f46) (w 0x20c61618242905f 0xcec1c248338b1a 0x1d043a6483583ea 0x20e6265860a906f)) (q (w 0x54a41dc1d30a59 0x33c0a8483d80f6 0x210607d8154907f 0x1bc2421c3a10ad5) (w 0x211e3ad88458e82 0x1d043654849890e 0x14bc1e887051097 0x1a3439f8640909b)))) (q (q (q (w 0x9b42d8484f800e 0x912428c5650ad6 0x16c4429c26704da 0xcb419f825090ab) (w 0x19343a4860a90af 0x216e3d8860a90b3 0x121a42ec73f0da9 0x1d2c364485f8a0a)) (q (w 0xd0c12848618dc6 0x1f64312432f865e 0xd3c28587ee8687 0x192632586488fdf) (w 0x1d1a325c5f30ab1 0x1c2c37a48638f56 0x219607a82e68deb 0x14ac30583690f3d))) (q (q (w 0x193c38087470eb6 0x121c37686f10caa 0xda626185fb08ce 0x1bc626280e908e1) (w 0xdfa433c5fb0c15 0x1fac295486986ae 0x21ae3f3852a8fd7 0x14aa436c0e30f75)) (q (w 0x99c2f0486f90b6 0x1f5c29548718bd2 0x178443885b290e7 0x1b3e38586ce90e3) (w 0xd7a336c6530cd9 0x78c1c28383066e 0x21d6223852e8e17 0x1dba43bc38d08dd)))))) (q (q (q (q (q (w 0x1fb43a6476f81ba 0x182c2f7847090f3 0x193c328874d0dd2 0x1a328c69d0d3e) (w 0x11c2320c6430c82 0x6c2321c64f0dca 0x163c2f2464f82ce 0x1b960b381908d3b)) (q (w 0x922329c6530d41 0x88417246a1909e 0x1a3634682488443 0x181c374c87908e1) (w 0x21ee2f78606909f 0xf9243ec5ed0ab1 0xc9412846d58daa 0xcf4195825090ff))) (q (q (w 0x22062f7860a8657 0x1934371874908de 0x1b8e39987308c9b 0x5a425847318e0e) (w 0x220e01582e68e93 0x1b32442c26905cd 0x38c3b746cd8e66 0x221e04481948edf)) (q (w 0x199a444c5f10c49 0x18ec003488b8fca 0xd741bd463b8c7a 0x2236262852a8c7b) (w 0xda2447c1cf0a55 0x222c23843698a0a 0x22460f6837a9117 0x1b8432a86ed0915)))) (q (q (q (w 0x1d04334465588e2 0x224e28287ea8cd3 0x63a44ac46710bd 0x23405d489782ca) (w 0x226e3eb852e9133 0x594066489d891a 0x2da450c0f7113f 0x4640a548a380da)) (q (w 0x229e06481ae914b 0x22a619081bf10dd 0x1822455c5910c0d 0x121a456c599063e) (w 0xa4405a48af908a 0x228e04488a29163 0x552052c2910149 0xa941b648b380fe))) (q (q (w 0x21fe198887e916b 0x173a134c269068d 0x173a45bc6210ff6 0x1d5c38748b98b1e) (w 0x14541a786249177 0x1eec43c860a917b 0x22fe19080e909a2 0x18a2413c8270b9d)) (q (w 0x1232460c5750bda 0x15d2461c3b10a2a 0x21fa462c48b0be6 0x231e1c1837f055e) (w 0x232606e84d10f75 0x1882465c44507a1 0x134423848cd8b6e 0x56c0ae87fe919f))))) (q (q (q (q (w 0x1d5645d875491a3 0xd92469c7410eb5 0x4d21b2c24b049a 0xf4a46ac00b0012) (w 0x20dc389486190c2 0x220e44182e4906f 0x1f4e3d087d308e1 0xcde193833704a1)) (q (w 0x4f246bc66d0279 0x1fd438d488b9116 0x154c2c885770c12 0x1ba6374860a8e37) (w 0x23662fd87f589a2 0x236e2bd87e30915 0xb8a46ec0dd11b1 0xac00748df841a))) (q (q (w 0x238617382e5018e 0x238e2de85bf0ffd 0xf3a472c5f30af1 0x1d0439747ad8f5a) (w 0x15dc38f85cf0e5f 0x17ec2db871a91cf 0x119c1d886548e37 0xe141ad83368cab)) (q (w 0xcdc43448e98706 0x23a415e82b104a2 0x23ae2f6857490d3 0x23b627684550aa1) (w 0x1c4a306c8790c19 0x234c38f47138e82 0x1c86399872091a7 0x1a82477c09511a1)))) (q (q (q (w 0x56c0ac8093012a 0x2560dd819f0346 0x1c52478c5910c11 0xc0413447158e66) (w 0x1b2a134c2e905ce 0xa2c1c146cb8e5e 0x1cbe198887f06be 0xdfc1c282bb06bd)) (q (w 0xa6604e829891e7 0x21fc397835f055e 0x186a397c8f30662 0xaf412848f58966) (w 0xdfc1c2835706b6 0x23e61ab825091ef 0xf6a47dc167060d 0x8c17148fd870e))) (q (q (w 0x33c46f48ff8042 0x24062d2861891bf 0x122c2ae88bb0dd9 0x1bb62a983b1071a) (w 0x242408c28d1021 0x192400348bb8826 0x240e158887e8c93 0xe141c1835b10fd)) (q (w 0x241e1d8857a920b 0x1f02484c09b0179 0x1344305490b869e 0x243e11282e8921b) (w 0x16dc1b687f30c4d 0x174c36583d08fe7 0x15da365c4450b6e 0x221417449118aa6))))))) (q (q (q (q (q (q (w 0x14541a787f2910b 0x8a41a482ec9227 0x23f647e8784922b 0x245e18d84d11215) (w 0x1afa48cc53f02a9 0x1d841b686bf8d82 0x24761a7836c9237 0xd8c17682910369)) (q (w 0xbb2490c1eb123f 0x11142ea49238516 0xec42a985788bab 0x22f44238488924b) (w 0x236a493c5fb0a2a 0x237246dc5b70762 0xd7c1c1492988ce 0x234c313492b83e2))) (q (q (w 0x1c7e3a0871e925b 0x942497c4e908f9 0x233a498c3390652 0x248c1c1493381d2) (w 0x119c3e9492386b6 0x24d61ae82ec8fa7 0x22be3ad8515115d 0xd3c2fd891b1179)) (q (w 0x1a0636086809237 0x1b1249bc5fb1179 0x21761cc83e510ba 0x240e482890311ed) (w 0x241619882bd0709 0x1e7a49cc33505cd 0x12c052493b8a2a 0x29609988088097)))) (q (q (q (w 0x2492404c1f31145 0x47446148a38b02 0x23ce0f688f29187 0x22a238dc57f0e35) (w 0x160c46d48a98996 0x1cbe0f6872e91b7 0x1a365c5830d95 0x18fc00346478c8e)) (q (w 0x1e32280068c7f 0x922062c65f0189 0x1a5416642498d16 0xb3634b82cc8c8b) (w 0xf9217fc6ab05fd 0x1b4c1f2465f8da2 0x1a5636b83e48d17 0xf9234bc6d907c9))) (q (q (w 0x1b741ff43e58db6 0x12ae37c84aa87ff 0x17e2355c7390bf1 0x1cf42fc46d18e76) (w 0x19f63ab867c8bf3 0xffa17fc74b05fd 0x1d2c25543ff8e96 0x1aae3a586aa8957)) (q (w 0x1b4232dc7330cb5 0x1b0433d46d18e82 0x1976360865c8cf7 0x197a062c6c10189) (w 0x1d14392465f8e86 0x18fe3a2863e8d83 0x1a2a124c7450491 0x1cfc32b468b8e8a))))) (q (q (q (q (w 0x1a0e39f86828caf 0x1a92342c73f0d09 0x1cfc36246a58e7e 0x191639f86448d8b) (w 0x1a52003c729000d 0x1bfc32c46958e52 0x19c637f86708cb3 0x1a5a323c6ff0c8d)) (q (w 0x1acc33946978dfe 0x1a2635986888ce7 0x1fba354c6b30d51 0x160437646b38392) (w 0x11741d283e28da7 0x4a400746d78b0e 0x9c430d46d9825e 0x86c17446db8b5e))) (q (q (w 0xa942c885d48dbb 0x11742c683e08bab 0x9641fb87fe8ddb 0x19021fbc55b0aba) (w 0x1224246846b0766 0x21c21e83fe8df3 0xffe2cd84d30716 0x185a21ec21905d1)) (q (w 0x23bc0d146db8db6 0x1bfe0d18097033e 0xdfc15782bb11f1 0xd6c1c14725870a) (w 0x1c9449882af0e53 0xa3414980b48e67 0x1cee36183968e73 0x17cc171820d0ab9)))) (q (q (q (w 0x11de23b846f019e 0x11da39ec26d0b5d 0x1cf223bc7e50e22 0x186430d82e5081e) (w 0xaec15782508e7b 0x1d061a4837a8e7f 0xf923a1c5011045 0x17323a2c437087e)) (q (w 0x1cfc3b4474b8b26 0x1a5c39385a28eaf 0x1fbe3ec852a8b47 0x208e25a85010e86) (w 0x12d4477c5010a55 0x1ef43d18470924b 0x14ac38187010fca 0x23be25c88ee927b))) (q (q (w 0x2442206c40d0121 0xeec1ed493f8b6e 0x1fc627987f09283 0x250e2a985b70ae9) (w 0x25160448071017d 0x2d2484c0651211 0x252604d8947811a 0x19924a5c3510c49)) (q (w 0x1a040cf494d8f7a 0x17ec478494f8ec2 0x254e2ff860a92a3 0x24264a28909001d) (w 0x251613c827d0c45 0x255613c827d0c4d 0x1a3214cc3630531 0x15e217cc2f90c8a)))))) (q (q (q (q (q (w 0x9dc4884645807e 0xf4322427784fa 0x255e2a985588c8b 0x18924acc33505c9) (w 0x68a4adc34b0c06 0x156213dc27904f6 0x154c322495d87f2 0x25862c7861692bf)) (q (w 0x95e2ce82570c11 0x3a4b1c87d0c11 0x110c1e94965805e 0x1a5c393859e87a7) (w 0x1c9e2c785ea8b3f 0x1ffa484c1e11211 0xe441e7495b92b6 0xccc08582e692cf))) (q (q (w 0x181c41b855892d3 0xfb241bc59b07de 0xea24b5c44d08ae 0x25b623e847f0812) (w 0x181a4b7c00b01f2 0x1e7a2abc46f0aae 0x16a430c47ef8fde 0x25c612888570c33)) (q (w 0x1a5a4b9c5fb10dd 0x21fa280c5090a02 0x23cc39788c7052a 0x130c295472f83da) (w 0x25d6261893c91e7 0xaf615e82b104a1 0x25de07c810d001d 0x25e61f0802507b1)))) (q (q (q (w 0x11c24bdc0f908fd 0x25fe295897d8fce 0x18824c0c30910dd 0xb9a3ecc52b0fb2) (w 0x261608589838656 0x15621e9c05d07a5 0x11ba4c3c38b0b36 0x15d238bc717103a)) (q (w 0xba24c4c419082e 0x7c05d498b841a 0x1104293498d817a 0x264607e8816931f) (w 0x264e0e784cb0f65 0x26560ec84430a5d 0x2ec05e801f0121 0x22360ea888c803f))) (q (q (w 0xbb24cbc5ef0f29 0x112c2a749998232 0x17ec45b454f8a36 0x1ebc47848b78b6e) (w 0x61c048499b8eb2 0x2f413280270822 0x10a41df4187816e 0x16442fd88268823)) (q (w 0x16943158616904f 0x267e2d28616933b 0xca449882bd0e51 0xec436548f791ee) (w 0x26863d584888d97 0x17ec45449a38e02 0x26963d8852c9153 0x14aa4d3c5ef0911))))) (q (q (q (q (w 0x33c16f49a39346 0x22a628588a89353 0x24cc19085ef10dd 0x130c29587030fca) (w 0x23de31688f69357 0x1e824d6c4c50fa5 0x142c40749af8f56 0x41417349b1869e)) (q (w 0x21bc2f789a29367 0x896112856a936b 0xe6631d86c30731 0x1bc2361c42d014d) (w 0x23943ca49b78fca 0x11cc16d855c91cb 0x1bbc4dcc7e50e22 0x1c042f789a09377))) (q (q (w 0x179a359c52f0d66 0x12324d0c58f0866 0xd0c29549bd8762 0x26fe07184708687) (w 0x270608d811f0c91 0x270e36a83e50df2 0x12344e2c7e30ae9 0x1fee3fd85cc938f)) (q (w 0x20524e4c38708f5 0x154c2c089cb871a 0x273e1d0847a939b 0x17436549d1891e) (w 0x1eac41088c493a7 0x4f44d78664918b 0x47428a87d2935f 0x231436383d093ab)))) (q (q (q (w 0x276622e85ea93af 0x236a399c2050e65 0x41c48749db88ce 0x154c2bf855a93bb) (w 0x278623489a293bf 0x11f24f1c4b709fe 0x21024f2c47b005a 0x1414446484180e6)) (q (w 0x279e14b81b4911b 0x1f424f4c1c710e9 0xe8c24149eb8922 0xcec30d44838212) (w 0x27be03f815093db 0x52a4f8c3a108fd 0x27d60f389f380f2 0x102623e840908fd))) (q (q (w 0x159a4fbc3490705 0x1e942e649f98b4a 0x76443a47a58ab2 0x27f61af837a93f7) (w 0x16c236bc0750dad 0x18bc40249ff84e6 0x28060f58522900b 0x280e15284450ba5)) (q (w 0x189a502c84b0d71 0x10942f14a078fb6 0x141c2954a098bd6 0x283607886dc9417) (w 0x27c2507c45d07c5 0x1a40a94a1181e6 0xb5c3554a13825e 0x285e274847a942b)))))))) (q (q (q (q (q (q (q (w 0x54250cc10505d1 0x54a012c025005a 0x52a50dc49500fe 0x5b41834a1d83ee) (w 0x288603883da943f 0xf644bc840b0755 0x3c4080800e92f3 0x289610d82e49447)) (q (w 0x1fda513c3b71129 0x1241df47f78552 0x28a61ec83e30856 0x131437881bf10d5) (w 0x130c2fd87b29457 0x15e4141822a945b 0x17ec3ec42838aea 0x1d92518c4c3145f))) (q (q (w 0x18723b2c1dd0392 0x3ac3244a33865e 0x3e40664a3581b2 0x229e06388a6946f) (w 0xfb20b9c30502e5 0x942182c44b08aa 0x8411e444b8602 0x5cc0d744558056)) (q (w 0x17ec190883882e7 0x110c0e3852e9073 0x53c03d84969473 0x119c3694a3b8296) (w 0x228c3f1848c8da7 0x12cc3e94a3d8762 0x132c18d886e947f 0x290e080890e9483)))) (q (q (q (w 0x10f2522c2630479 0x40421e4a47821a 0x86401082409493 0x29361ad881a9497) (w 0xdfa33cc6790911 0x3241834a4f83d2 0x294e08082e294a3 0x1882496c92d0aed)) (q (w 0x1eea52ac5fb0a0a 0x7a44fe4a578986 0x29661928a2493fb 0x282a52dc3a10901) (w 0x9cc2d74a0b8386 0x125445945af8826 0x52c03f84969167 0x13c430d4a5d829e))) (q (q (w 0x29860b680cc94bf 0x13620a6c07f0299 0x138423d4a6387e2 0x299e24987f094cb) (w 0x178c2f584250b85 0x178e029883e884b 0x27fa41fc8d31199 0x124c50844138826)) (q (w 0x1b5e24a86d693ff 0x250a508c48f125d 0x16142ea49438afe 0x20de1f888368bab) (w 0x1aca399c62f0e65 0x2c08b46b38a0a 0xfac290400b8226 0x1f43b441138a3e))))) (q (q (q (q (w 0x147e035800e822f 0xf92290c21512b1 0x2032534c4b50982 0x2854239480d89ee) (w 0x187c2d78194942b 0xe34430846e8b5f 0xafc2f5486188ce 0x117c2a84a6b8b52)) (q (w 0x11ac08d848a88bf 0x21e44674a6d8762 0x29be2f885f70c16 0x102401785610751) (w 0x15861d885748813 0x123c2a34a718aa6 0xdc1154a7388ba 0x29d608d8488806f))) (q (q (w 0x29de03382310481 0x3b253cc3b10915 0x552076c63b0cc2 0x120231dc4910406) (w 0xea4240466189f6 0x29f652386d894f7 0x198253fc1050db9 0x8bc17646618752)) (q (w 0xdbc523887f001e 0xdbe0828a7d0296 0x5c41f484af14f5 0x7a41b78171946e) (w 0x124c52381050296 0x29fc53e8333064a 0x12be19a863286df 0x279e2f2851d13cd)))) (q (q (q (w 0xe0c2078403095e 0x279c31944af87ce 0x12bc240840b0802 0xd7c1c1866107ce) (w 0x3c51b817102de 0xdbc0a4823b00ce 0x29fc50c887f0fee 0xcd4192833314fa)) (q (w 0x124c52381050662 0x27ba0a4c10505ce 0x414506896f0252 0x4bc0a8416f8292) (w 0x3c0a4810500ce 0x5420a4ca4702de 0x9642d1416f8db2 0x23320b8c5cd0ba6))) (q (q (w 0x9bc225423b8fb6 0x1fe40c6818f0526 0xe8c510418d8362 0x1804286862086df) (w 0x6be0f781ae8803 0x102e08e85150cf1 0x112e08e850f0911 0x12be22d845307d9)) (q (w 0x168e29783f10a55 0x1122330c4330bd5 0x1ffc36f82a10f2a 0x168c2e484190d16) (w 0x3a224c27d0a5e 0x8c412145c981de 0x89a3fcc0670dbf 0x11241b649e786ca)))))) (q (q (q (q (q (w 0x1a6c3d587090d6e 0x1e8c0e486990d3e 0x189430187430c4e 0x1562224c34f0a16) (w 0x14b234fc7ff0716 0xe2c21c855907f2 0x16f42df820f0ffe 0x16342c487850f1e)) (q (w 0x1c4438487f30f22 0x15f41b686b70d7a 0x27be2858a388717 0x1c04506c7ab0f29) (w 0x16344f7c78513de 0x1a443d18791054e 0x180c313827d0492 0x26c41a7850b0c4a))) (q (q (w 0x1d0c313838b04aa 0x112416f86030bda 0x72428588890c4a 0x27bc3b4438b869e) (w 0xa6c122807900fe 0x1dac285834f0f46 0xfec12e87fe9363 0x1e14221852d015e)) (q (w 0x3a057c05300fe 0x82c12ec0ef01f6 0x12221fdc15102a6 0x14941fd852d8232) (w 0x48400e864087f7 0x122423986d5007e 0xfec3e585a310be 0x16f42df80af1472)))) (q (q (q (w 0x1dac53b850b032e 0x912054c0a9041a 0x1e443b48079058a 0x196c38485b70152) (w 0x1aec35e87ab0fca 0x26c41b686b50d6e 0xb7c106876b0716 0x7241b382ef0892)) (q (w 0x1d0c31388890f46 0xd3c28586250c06 0x1da451c87848153 0x1bf2057c07900fe) (w 0xfee531838b8d2a 0x67c0d080390c91 0x356072817701aa 0x5840cf80390341))) (q (q (w 0x35453180d9146a 0xf9432f86730df6 0x14ac29785a30832 0x1c2435a867d0073) (w 0x24c0d040d58d7a 0x24e338864702c2 0x7cc34682a10ed1 0x464091814b0c82)) (q (w 0x1a3a072c7730912 0x1da434082a10126 0x39405780790e1a 0x72407480d901d6) (w 0x1e543c24093819e 0x3963b5807f015f 0x14b40a887950f95 0xdb413e809301ca))))) (q (q (q (q (w 0x724422876b01aa 0x1d0c3cf86270f46 0xbbc05480cf0c06 0x24e1a7850b0c4a) (w 0x24c33f87050071 0x1d0c3cf86270392 0xd3c28586250c06 0x1a1c11540398152)) (q (w 0x30432280938c8e 0xee01d80928153 0x2a40cf81a30186 0x48c24440938ada) (w 0x30e16482de8153 0xee42398a3507c9 0x208c44a8467144e 0xf841ee87cb070e))) (q (q (w 0x1dca06ac3c1077e 0x13142b187931466 0x1f2c01783ab0986 0x12cc1f083dd0926) (w 0xbe3b5807f0782 0x4642fb89a902a1 0x2254246885f0f92 0x3541f3802f075a)) (q (w 0x914121820d045a 0x1dac3fc83c100fe 0x24421880b8805f 0xf9c2d28a330bca) (w 0x17ec393860881ab 0x89a072c7930c6e 0xf0c2bc40d581aa 0x1c442c085530aba)))) (q (q (q (w 0x5863ad871f0eb2 0x169406a85c30bc9 0x5843c78217043a 0x834114822d01ca) (w 0x1e4403c82450486 0x1e1451c84410ed2 0x168c2598433005e 0xb3c1b3852b0a5e)) (q (w 0x1f94329850b0a4a 0x1d6c42287590f5e 0xdb414d875f0e12 0x1d8435f82ef0ed6) (w 0xbe0e4834f0072 0x16243c284410f21 0x30c12440d58b16 0xa9c2ba86910126))) (q (q (w 0x157412c83910786 0x154c0b082770ab6 0x1a0428584410886 0x1d6438887610ca6) (w 0x1e3c2be875b0e3e 0x172c4ef409381aa 0x24c3c2858d0f22 0x3543c787590e22)) (q (w 0x1e44114893e8127 0x15f403f858d047a 0x17fc0af82fe8187 0x156436082490b42) (w 0xf0c34886930c82 0x9dc2bc82a7076a 0x1e411e85530452 0x110422184390ed2))))))) (q (q (q (q (q (q (w 0x95410880c30f0a 0x1e3c049820d05a6 0x1c7c3ac871101aa 0x14bc2be829b0eb6) (w 0xdb4177876b005e 0x1d843af86bf0e12 0x724285834f0072 0x16dc2bf892c805f)) (q (w 0x1e40a940398aa6 0x1a14115409383e6 0x24c3b440c38d1a 0x24f2049c7730ed6) (w 0x12d44bf40e58a0a 0x1414313415f89fe 0x3c033815282c3 0x95642081778db2))) (q (q (w 0xf9212cc5531395 0x16942f5427d8c92 0x90c011823e854f 0x197c37d84d4876b) (w 0x1cfc04580b48787 0x88c2b4441980da 0x49631f81248447 0x1222224c0c101d9)) (q (w 0x1eda26ac515023a 0x16dc413452d8bf6 0x15b62cc87fe8ac7 0x5522ccc1030c75) (w 0x3ec0a545a18206 0x172e079814e8b87 0x125431dc12d0f85 0x4b4176463f80fe)))) (q (q (q (w 0x19c62ca80c28cb7 0x96e12d825f0ab5 0x1e5212fc2870ffd 0x19ce3d587bd0f46) (w 0x19f60c88027031d 0x1cda2b1c57f0ac5 0xc6c46784d114de 0x1a361d888e48cff)) (q (w 0x181a348c3490cb5 0x2662349c5fd0976 0x208434646b78692 0x8cc2b4468d8f56) (w 0x12dc4714233846e 0x1e542f985608d77 0x29543ad88450e3e 0x266c31146bd8a0a))) (q (q (w 0x149a360c5b70bf6 0x164c3ff46fb8a0a 0x21e443b45938b2a 0x1c9e42488cc8e0b) (w 0x1d6c2f9871f0ac1 0xec42db88cd0e4e 0x1cde1c684728be7 0x18823a1c0530485)) (q (w 0x2282284c5090b7a 0x144436a47a38262 0x21262358640904f 0x17fe2ff83110c11) (w 0x223a444c5fb1199 0xb2417f488f8996 0xd341a5868e85ff 0x23961ae83829143))))) (q (q (q (q (w 0x15da49fc4630bcd 0x26662db88cd0bda 0x15da2e1c0730b85 0x5424cdc27f050e) (w 0xd0452f49a98206 0x257423749b18c56 0x10743f0495d8726 0x135a4e5c511090e)) (q (w 0x182226bc6950dfa 0xac08846fd8b3a 0xb324acc93912b2 0xebc1f242cd8c8e) (w 0x47c08d89c10732 0xe3c1d7827c93df 0x266448a880e871f 0x28863248a68922b))) (q (q (w 0xf924a5c6031295 0x189c312841d0c02 0x133425d86d48c03 0x16942c38568944f) (w 0xe241d9838e9467 0xece0f5876c871f 0x492523c12d0295 0x18c448141258182)) (q (w 0x297e09982ec9207 0x2392224c1230891 0x5640624a638586 0xb0c482892a818b) (w 0x163450749058c62 0x8b443f4a6f80fe 0x29f63fb837a94f7 0xca43fb4a7f86be)))) (q (q (q (w 0x27f410b82449503 0x2a161ab87f69507 0x1ca2543c38506fe 0x2a1c19489310fee) (w 0x156a544c2030e53 0x5cc0da4a8b8aa6 0x5320b9c12b0142 0x1fc376414d892a)) (q (w 0x125453746ed892a 0x2a362a9855c94df 0xece40f83b30ee1 0x276240fc07902a9) (w 0x16442af4a8f8b1a 0x1fc24a81508abf 0x2a4e04e80b49523 0x942403c12f100d))) (q (q (w 0x94254ac2ad0572 0xa0a54bc36306c2 0xcec5434a998aa6 0x2a044724a9b83fa) (w 0x29f60b38a7c9503 0xb9254ec0eb0249 0x5940c64a9f842a 0x12ae2fe84aa831b)) (q (w 0x17a2550c4950f85 0x312551c45d0b1a 0x24c41be40c58596 0x2a1c4918930954b) (w 0x270420b83e49247 0x38429789250b46 0x29fa070c5050272 0xad40c7813982ce)))))) (q (q (q (q (q (w 0x8b4128441786f6 0x24961af8935060e 0xb0c2c68a291545 0x2a9e1188a5e94ff) (w 0x18bc0f88a81150d 0x8b443f82e69553 0x2ab611489989557 0x206a557c30704a1)) (q (w 0x2ace42b8ab1952e 0xab43a14ab5867e 0x2a6a3a1c13d045a 0x4ac0a54a9b8c5e) (w 0x49c0c64ab780ce 0xe1415a835e831b 0x1fdc4954a4f949e 0x18bc52783390652))) (q (q (w 0x23e61ad88f89257 0x8f41218589044d 0x2aee24a8a129573 0x4c455ec133001d) (w 0xb9c4428ab3157f 0x247c4c14ac1887a 0x2a5c1958a9e9587 0x188a562c91f153f)) (q (w 0x2a5c32d4ac78b76 0x2b2e42b8a249593 0x2b362b085ed0f6d 0x8f2567c3631035) (w 0x2a82568c857051a 0x19243004aa180fe 0x1f942a9895c95a7 0x17b4312495d8e22)))) (q (q (q (w 0x3a41d9814a95ab 0x18c44344ad7819e 0x2a5c327825090d3 0x29f619b8a7c8c9f) (w 0x289a2ddc5bb0b9d 0x11bc06c80eb0c82 0x1eb42434ad988e6 0x80c49147ad8762)) (q (w 0xed4113823e95b7 0x20461b0881095bb 0x2b7e4038a770ff2 0x2b86161862d06f9) (w 0x2b8e11586850da9 0xf320a6c1f70299 0xaa419b4ae587e2 0x2ba654388e915cf))) (q (q (w 0xc843064aeb83ea 0x1dfa306c93309a2 0x7dc096891f1306 0x1c143c749838ef2) (w 0x134418d86dd10ce 0x4dc3e787730efe 0x4b40f5814e95db 0x260c576877915df)) (q (w 0x2afc56149838f16 0x7943bf8ac3887a 0x2bce06784fd15e3 0x2bd63b980dd0ed5) (w 0x14544c1877915e6 0x119c06784fd0a0a 0x1dea4c1c5050f16 0x1e323bac775102e))))) (q (q (q (q (w 0x2bc43be877b9582 0x248442b47758eea 0xb9c3c98af5157e 0x33c1748219019e) (w 0x1dda3c6c77f0ef2 0x1dd43c6877d0ef6 0x33c28285151306 0xe1c1ee477589fa)) (q (w 0xc620980308ef7 0x2a32209c7310ba5 0x1d641ca801b0e22 0x249c45e811d0892) (w 0x5d436e878f08ce 0x33c40b87930bf6 0x2214558832a8893 0x1de421e8abf05ce))) (q (q (w 0x112606784490efb 0x1e4a3c6ca490db1 0x150c29d855912c2 0x52c0a8871115da) (w 0x1eb424380530dde 0x2a443c283b1071a 0x119c3c685530a4a 0x180229dc6dd0f1e)) (q (w 0x1ef40928649069e 0x1c043f5803f12ba 0x223426289a30e06 0x14ec52e878b036e) (w 0x37407380d70f1a 0x1e3c224877315ea 0x1b743ba846708da 0x38424340d7819e)))) (q (q (q (w 0x119c37a87090f42 0x35e06b877e81c3 0x196a073c1c91345 0x2b0c1ae8af51556) (w 0x33c3ea87830ef2 0x49627e85050a2a 0x1e4443b88791155 0x80c45989030f0a)) (q (w 0x24e43c986dd0f1e 0x268c0df87788893 0xb9a29dc119025a 0x14ec52e81b71302) (w 0x2bd426884490f16 0x1e4c2fd87a90ee6 0x119c23687831272 0x35c3bf8125019e))) (q (q (w 0x14c1c687ac81af 0x1df40a587850a2a 0x1e3c23381f71166 0xd3c3bc41258dba) (w 0x130c0db81df01ca 0x1e34092878b14ba 0x49640b879308da 0x1df4224c11d124d)) (q (w 0x205c3c981250ed6 0x2a9a092c0d708ce 0x1de40f28abf158a 0x135a29dc4fd0a2a) (w 0x189c20f84a507ea 0x1d7c0d1819f08e6 0xd3c0e086810fca 0x1bdc37786f5124e))))))))) (q (q (q (q (q (q (q (q (w 0x2afc3e987a10ef2 0x2a7a252c4670232 0x24543c844d786c6 0x1bd44d887210ebe) (w 0x11243d087930de6 0xbb426b8779023a 0x119c292853b094a 0x23f2252c23102ea)) (q (w 0x10cc09e84730792 0x1bbc359866d0fca 0x1343d087790dee 0x119c08c8abf008a) (w 0x2a2a1e4c1db0a0a 0x1bbc3c7820d0e22 0x1e8451282e50b1e 0x12cc08e83410c3a))) (q (q (w 0x25d407287790f26 0xf24176834909ae 0x1e2c24c850503b6 0x1dac0078231094a) (w 0x49407e80f5020e 0x962092c0d708da 0x1e3c54887851316 0xf26233878d0dba)) (q (w 0x119c44684c512f9 0x135e2fd867e894b 0x1e4c17388851565 0x1e3c55f855309ae) (w 0xfda26bc43d0dba 0x252c313841f0bda 0x1d7c1b681a3117a 0x9d435f86810e22)))) (q (q (q (w 0x1bbc37a8309041a 0xba442b84bd0dee 0x1e4c3e987a105ce 0x14541a78917023a) (w 0x1dac0e684d70ef2 0x119c36e878f0792 0xf263b984a50f16 0xfde10a8a4505c9)) (q (w 0x203a170c2e115a1 0x18ac3c8855b0eaa 0x154c30e861b0b1e 0x29bc29f873c89af) (w 0x1e1450d84d7070e 0x8342a98259102a 0xb8451282e50f1e 0x1de428a89170f26))) (q (q (w 0x8c41a483f7152e 0x3c40078067100e 0x1e2c233878d0202 0xc6c3fa42e1894a) (w 0xdc09e43f78bf6 0x1ae441086690aee 0xdc46b44d78d6a 0x16542e788e70e6a)) (q (w 0x154c26b836d1142 0x1b5434b86850b6e 0xe4c0438474806f 0x144401b4475899e) (w 0xedc01b44d78a1a 0x135c3e989c7097a 0x162c3c7855308ea 0x1da42db89d30f0a))))) (q (q (q (q (w 0xa6c54a82ab0f22 0x9d41168a4b08aa 0x220c1848857065a 0x1dac0e68119157e) (w 0x119c1fb879305c2 0x2a5c40d8aae806f 0xb9408882150192 0x11b401b8ab51106)) (q (w 0x1dcc1fb879305c2 0xd413e403788ce 0x189c00a8159083e 0x4f40cf81a308e6) (w 0x19b434087e50ebe 0x12f437b86ef0dea 0x4743e987a1099e 0xdc3bc8515069e))) (q (q (w 0xf24170876b039a 0x35c23381250ee6 0x240978110806b 0x215c1344037818e) (w 0xd4c338412585ce 0x834407899913be 0x1e14419879105ca 0x1d7c239894b071a)) (q (w 0x1bd43f287110e42 0x14543d086ef0de6 0x3c0198231008a 0x2afc3bc87a901ea) (w 0x1e3c3ce84670232 0x23e2170c333144a 0x8c417682e5042a 0xb8417380f5001e)))) (q (q (q (w 0x35c3c183330f3a 0xc2443342e1806a 0x20743a882e70793 0x24e43c984d1119e) (w 0x1e44455878e883f 0x1f541e48905144a 0x207428287510f16 0x17ec26888cf0fa6)) (q (w 0x23544ac81970f26 0x31c01b800f0202 0x1dcc20f846d0232 0x206a01bc4670f06) (w 0x135e198887f11f2 0x8c418380c9001d 0x23e440d82ed04a2 0x135c44182e5042a))) (q (q (w 0x1e0c3b9841f006e 0x35c01a82e108ce 0xde26187d2806b 0x35e3d087d710e9) (w 0x1dfa170c8af126d 0x31c1764035806a 0x8fc120828d0a3e 0x86c36e858b1496)) (q (w 0x1e145128857045a 0x3a20fc7930f1e 0xfb226bc1270256 0xb043b4453b89be) (w 0x39e28380e68a7f 0x150e156822f0485 0x1e4a300c51b07d9 0x17042f3465b9362)))))) (q (q (q (q (q (w 0x215c30a82ad0bcf 0x19c64ae87028cd3 0x1da233fc1d90ed1 0x1cc00746b9817a) (w 0x252239acab70296 0x16dc475473d80c6 0x16942c485668eab 0x148e1f485228eeb)) (q (w 0x904122828b1595 0x86c03f858b0efb 0x1ea60fc837a8f1b 0x22aa382c7050c15) (w 0x19c00747d790fa 0xcac17147f580e6 0x28042a342e381fa 0xf9c1f484050aa2))) (q (q (w 0x15722a3c6db0c2e 0x1f9c43b45518e2e 0x280a38bc4c5111a 0x86c3be48758e56) (w 0x21de15289128efb 0x154243ec9450b75 0x211c3db45518726 0xadc39e488d94f2)) (q (w 0x10dc1db889c8e7b 0x70c4d148a18a06 0x15b62cb856c915f 0x186a457c507115d) (w 0x1d7c46048cf8c56 0x121c37986f50e42 0x235e1db85110b7a 0x1de2473c1fd15d1)))) (q (q (q (w 0x23ae08c811d156a 0x1e42334c4510cd1 0x117425648fd8586 0x240e53786ed0406) (w 0x1e123bac21b0ee9 0x13bc29d49058762 0x1bbc3f28a148a77 0xe342338a790da6)) (q (w 0xb5c2ae49218aa6 0x1f9438886ab08e6 0x83451a825885af 0x8a411e893987ca) (w 0x228c32280531312 0x1b2438e83cf079a 0x133425d892105ae 0xe341d887050aa6))) (q (q (w 0x119c2c685dd0f0a 0x24e412045dd806a 0x191402989890452 0x1c741e783cd1146) (w 0x24841d882d70d92 0xe3401a84670aa6 0x1b26177876a8c8b 0x1c1426684bb0c89)) (q (w 0x17ec2ee84670f0a 0xd22eec035062e 0xb426b46458d92 0x7ac5378aa102aa) (w 0x1de432287cd00fe 0xf042928467124e 0x1de455086c88c8b 0x119c16b8759126e))))) (q (q (q (q (w 0x4642a985fb006a 0xe1c53786c885af 0xb5e01a864505ae 0x1de40fb89170ee5) (w 0x1e3a322caa11436 0xb5e3c785dd05ae 0x1c3c2eec7ab14f1 0xe3449085ed0ab2)) (q (w 0x54a2acc59108ce 0x7dc42089218db2 0x14943e6893980fe 0x33c4f947cd8f0a) (w 0xe342ea84730ed2 0x1fb423387cd03ee 0x17563a786e30e9a 0xd9c3c982d70c69))) (q (q (w 0x16ee14f85ba85af 0xf7c1f18421077d 0x25161d889428f9b 0x252628883b7138d) (w 0x1cd24acc2ef0069 0x85c54b4961831a 0x3ec007880714ee 0x25d6096896101de)) (q (w 0x24dc3ad88450f29 0x25d24bec7850a2a 0x25d60fb85390a6a 0x25d412a80ef15dd) (w 0x1dcc0fb897d0ef2 0x16242fd8467117e 0x191436b86d892eb 0x175c2b446d792ea)))) (q (q (q (w 0x1dc10e83a5048a 0x1b5c36449758b12 0xb5c1b380350c6a 0xe942b442d78f26) (w 0x632364c58b043a 0x53c39a85390a6a 0x38c3b5818d83ca 0xc436446d7819e)) (q (w 0x2232018c21d074a 0xbb42b083490bda 0x276c37982290e42 0x1cd62db846714f2) (w 0x1b6409783a50f99 0x1dca446c07f0b16 0x53606780e9029a 0x18da4bec2291145))) (q (q (w 0x1e8216bc2d706ce 0x130c282886710c6 0x1d3454e86428c6f 0xda40178867007e) (w 0x18dc261831708ce 0x8344ef4637862e 0x218e4dd87948c87 0x1e52433c0e90949)) (q (w 0x1f76233838d0fba 0x1e8437a875f1199 0x46409687790a2a 0x17240c649818bf6) (w 0x63610185c3014a 0x6343bc85150be5 0x286c3c288bf0ee6 0x80c3c885fb1302))))))) (q (q (q (q (q (q (w 0xd43c587830c62 0x105c0d5818e831b 0x4642ac8034831f 0x63616b818c8357) (w 0x8a40c783770479 0x119c32a88db0966 0x6ac3c7821d0232 0xd42fd88bf0ee6)) (q (w 0xa6c2e941ab957e 0x1cac2a484550866 0x231427e84b30452 0x17cc1d8865511b6) (w 0x275a20bc4670b6e 0x1da422285b70762 0x105c0d5805300de 0x18c43c88119157e))) (q (q (w 0x17ec45f877303fa 0x126c3b580e3006a 0x6ae01a846d0782 0x252c1a985b90ffd) (w 0x1d7c456893b0c42 0x1bd426684bb0f5e 0x14543d087d30dde 0x190a20bc5fb01c6)) (q (w 0x8b43a6823d0e26 0xc241bb83370c12 0x213c3b984b3031e 0xc43c785910c1a) (w 0xc655f80770f22 0xad41bb81390321 0xdec1168336831f 0x10b41ed419188aa)))) (q (q (q (w 0x14f429c853b0366 0xddc0c781390a66 0xb40138191056a 0x2afc03b80310016) (w 0x18c4167846d06ba 0x1e142fd876b01c6 0x105c3bc87d50356 0x1e0c3b586310f22)) (q (w 0x63416b803508ce 0x12ec3ff400b8232 0x2c3c5402d899a 0xb0428d804a8017) (w 0x29f41bd81b1035a 0xc8446e4031866e 0x24d440d8030831f 0x105a018c1fd06ba))) (q (q (w 0xc43bc4191823a 0x1e440c787730322 0x119c3c1876b0c62 0x2c3c582d7006a) (w 0x1d02005c793031a 0xc6305879f0612 0x1bbc37a87af0ebe 0x268c3d082c3036e)) (q (w 0x119c2fd85050c66 0x1e4c26187830a4a 0x63616b800b0232 0x20743de87510061) (w 0x297406784710dc2 0xc62fd846708da 0x6dc0fa89ab0ee5 0x18cc28282c30062))))) (q (q (q (q (w 0x1dac3c984c30a4a 0xb5c3c1800b006a 0x6dc1bd4031831a 0x182c47983490612) (w 0x17ec282879f0586 0x1ef43c185250c66 0x1d443f287030dc2 0x130c0718471103a)) (q (w 0x2c01884670f26 0x213a005c2d7006a 0x119c2fd8a550b8e 0x1ef438185270986) (w 0x119c23886e10fca 0x17b44e240318986 0x6362f983b10f2a 0xc20c7c5b70a0a))) (q (q (w 0x111c29840318a0a 0x1d7c48a419183b2 0x6ae37986f50e42 0x1bc426281cf10d5) (w 0x4b4493877885af 0x9643c743778232 0x90c11e8589041a 0x201c1188361152a)) (q (w 0x52c56b80ef001e 0x1de43c581f70b86 0x3c077889e84b3 0x170c3c2825900ce) (w 0x9663bc878b03ee 0x1dcc18b85d511e1 0x17ec2338377117e 0x1da43718a0286c3)))) (q (q (q (w 0x16dc3db82b70eba 0xd2454b8217047a 0x3bc00788070462 0x105e3c885c30296) (w 0x1e43b482a50d95 0x1e3c20b842d80a6 0x1de412c879106c2 0x1e1445f877303ee)) (q (w 0x1e2c23383770c8a 0x2b6212cc7930bf6 0x211424383af071e 0x1d643ad84bb0fca) (w 0x145448581210246 0x1e1412c8927126e 0xc5c23383770c8a 0x1dac3c580350f26))) (q (q (w 0x12b453742598f06 0x9621b0c45d0dda 0xd43c987830c6e 0x96601a878305de) (w 0xe3e4998a0d0dc1 0x145423388690ee6 0x1dca20bca630ef2 0x1dac2fd88bf15d6)) (q (w 0x1bc422184a8888b 0x7d40ff87730ed2 0x1f3c4814455836e 0x12a63c2876b0f16) (w 0xc24256c0e911b1 0x1e4c4738a870ee6 0x11c43f385268977 0x14ce1498382899b)))))) (q (q (q (q (q (w 0x1e4c00584450069 0x7c4531444584b2 0x1dcc0fe84168a77 0x47428a87d309a2) (w 0x105e071853b0ef2 0x181c29385b51341 0x14ee2fd850514aa 0x4f443089ef07a1)) (q (w 0xf4c0438083094e 0x60c0c0805d0886 0x7b43b987690642 0x19b453181b703c6) (w 0x1b9c36686eb0cf6 0x38c23887e50e06 0x105c3c584c308ce 0xf142944083806a))) (q (q (w 0x141c0e187a71116 0x1c0c0418779023a 0x11c437087e50f56 0x119c20b878b0986) (w 0x298a041c03501c6 0x17ec306877303fa 0x18a21e2c4670b1e 0x1e8437a875f13ee)) (q (w 0xf143bc811d0a2a 0x17ec306877303fa 0x16d42c782c308ce 0x16341618aa313b2) (w 0x20743a8853a878b 0x1b843de87e50e06 0x130c23380e308e2 0xb0c3c983c50f16)))) (q (q (q (w 0x1e4c00580830f0a 0x20e01a844504b2 0xd423381f10975 0x12ea1e2c2590016) (w 0x144c3e943d388ce 0x1924043815d07ca 0x15402c81830302 0x1bac445867b018a)) (q (w 0x1da449984d10642 0x6dc0fe82050ee6 0xf143bc811d07a6 0x9643c9800b08ce) (w 0x21e01a844501c6 0x1da416081ed11c9 0x1c0c50581910ef2 0x1e2c26184710fca))) (q (q (w 0x38c0418791010e 0xd42338259088a 0x29c2005c7930016 0xedc13e40838b6e) (w 0x1b5c3b940878772 0x2084041425981d2 0x4b412c84730dc2 0xf163c8838d08ce)) (q (w 0xd3c04188d3101d 0x1e441e287790a2a 0x1e2c317862b0f06 0x20e3c2800b006a) (w 0x119c3ee85e30f59 0x1e140968505071a 0xf162368525092e 0xd4233855310c5))))) (q (q (q (q (w 0x1de42838785071a 0x20e3b58083078a 0x1bbc1e2c9b70ee5 0x46426b87a11082) (w 0x16b430e43d388ce 0x247c29c864f065e 0x105e0f5812d0a6a 0x17b411486910f6d)) (q (w 0x20843de85610af6 0x8f2222c5b70762 0x1e45648217056e 0x16b4137861c894f) (w 0x45406481b1152e 0x22e41194027804e 0x129c01380bf0536 0xe1c3b4807913ea))) (q (q (w 0x1b8439584731406 0x14d42db8417088a 0x119c23685410a72 0x18ac3c8862f0f06) (w 0x1f0a013c1eb025a 0x4b412c8027085a 0x1e443178783059e 0x6ac24340278c56)) (q (w 0x203a08ac7910762 0x1e84119c6f50ebe 0x14541a781150232 0x1e0c3c880270ef2) (w 0x9e233862f0c56 0x1e540ee84431135 0x18b43c188670126 0x1414233812d022a)))) (q (q (q (w 0x24e3b580270f16 0xec43f584b30c39 0xbc31c83090b4a 0x14143c283670392) (w 0x95212cc78b08ce 0x18b40fa81150252 0x28ac3b982590f06 0x119c28280930ef2)) (q (w 0x1e1401384970f16 0xf3a013c46d0ed6 0x9c3c740138026 0x9e00580350106) (w 0x20e1a785150465 0x1dcc3b4831510ed 0x6dc049c1f70402 0x20c3d081191436))) (q (q (w 0xd431f87790a2a 0x18ac3c180838f22 0x3a119c00b0c5e 0x29742e180ef15be) (w 0x256a20bc12d03be 0x68c313841b0512 0x1bdc37a86810ebe 0x1acc07387a107e2)) (q (w 0x724411850508ce 0x279c53b40e7869e 0xa26077800f100e 0x106e20b8a5d0b86) (w 0xf740b581930755 0x91400785df152a 0x64e2c6807f14ee 0x24b447184c10aa1)))))))) (q (q (q (q (q (q (q (w 0x89c1b282ed0452 0xeae2a98555041a 0x24b43f584c111c5 0x9040c98229075a) (w 0x1fc233846d0756 0x208c2c685050aaa 0x19c429541938aa6 0x443248a6907ca)) (q (w 0x119c46b81450326 0xd3c0e488230a0a 0x484091830b0612 0xc4c07381190836) (w 0x163420b8779005e 0x1e2c43387730c72 0xb3c2aa823306ce 0xa220a2c46d006a))) (q (q (w 0x4640a2815101f6 0x1de4017831301ce 0x1fc167846d082e 0x1e2c43387730aaa) (w 0xd9c31c858d006a 0x105c1e241458466 0xdec2bb82370e3a 0x8a449885530b6e)) (q (w 0x7a41ae89351036 0x1e2c233846d025a 0x9fc57141938f22 0x26644a484010772) (w 0x16dc4ae8943101e 0x1c8437784670aa6 0x1e8437a875f0de6 0x1e442828119046f)))) (q (q (q (w 0x2882144c00b0c5a 0x1f9440a8471072a 0x203c11e8759041a 0x201c118834906e6) (w 0x3c05487970242 0x3bc2a981ab046e 0xa242e18a5d019e 0x1de4515877303ea)) (q (w 0xd4233846d0326 0x8cc3c5850500fe 0x5143c1862d0f22 0x125444640a98016) (w 0xeb41c387de828b 0xf841f185150327 0x286c55085450ef2 0x119c24a8145029a))) (q (q (w 0x1b62119c58b00fe 0x902144c63912ea 0x1e4436c821d155a 0x1c843af82890c5a) (w 0x4643d086f30dea 0x1e2c282858b00fe 0x25ac3bd42898466 0x1f9425984e508de)) (q (w 0x14ac44983ad0e06 0xbc184861d0966 0x11b420b87790392 0x14142c5807f08ce) (w 0x1e2c43387730b4a 0x8cc3c186390757 0xdcc3fc43c58f1e 0x170c2e44373900e))))) (q (q (q (q (w 0x2452216c1f514ba 0x1bc437088210f7a 0x11b41b9842d0ee6 0x1e443c5850508ce) (w 0x8cc14483c50c5a 0xd4054878f0b16 0x9e3b580270016 0x1e2a054c09f0179)) (q (w 0xa263c1862f0a0a 0xd4013800b05de 0x129e1778782878b 0x9c005878b0c5e) (w 0x256401344bb806a 0x18b411b879089cb 0xf1400584e50f06 0x1fdc53e8306846f))) (q (q (w 0xd740f1837b1036 0x46408e87790a77 0x13943c1833b046e 0x12ec16b87730016) (w 0x119c01a83c5004e 0x1de4160863c846f 0x6dc0ec81c30ed2 0x110421b885c89cb)) (q (w 0x139409e852f002a 0x19b43f2870108e6 0x12d437b86ef0f56 0x1f4c3c887a10982) (w 0xbbc3c1862d0676 0x119c16b877301c6 0x1e0c19d853a8883 0x46408e877905de)))) (q (q (q (w 0xb5c3b982370882 0x119c01383c50976 0x1b4a013c00b006a 0x4b44b0423785b6) (w 0x13c427e85150ef2 0x8dc3e742db83ee 0x1dcc27881f70a96 0x9c005803501d2)) (q (w 0x8de3c584fd0ed6 0xe3423985dd0dc1 0x1de21e2c4670f0a 0xf1431f84b58a2a) (w 0x20542fa82de878b 0x1e2c1e2876a8977 0x13b41f64237846e 0x24ac25a43c589ba))) (q (q (w 0x14ee3b587830406 0x33c07482db0ee5 0x1da415b8ac885b7 0xdb40cc81d10ef2) (w 0x12ec106823d0536 0x15342788773062a 0xbb421980530692 0x1b344be83cd079e)) (q (w 0x1b9c35f86531042 0xe3423986eb0dc2 0x13f42338a1b0f0a 0x66616d84850232) (w 0x84423988130975 0x4841f28649072a 0x11d428785130246 0x1dcc3b48779062a)))))) (q (q (q (q (q (w 0x6dc0fb820103d6 0x66429d451388ce 0xfb20ccc76b0f16 0x23b42a5854f09ba) (w 0x66229ec7850f9e 0x14ec11b82db0a26 0x9c00580350f16 0x2b5a0ccc5050ed6)) (q (w 0x1eb211bc197025a 0x119c11b851380a6 0x7dc06788b30f0a 0x8de3c580e90ee6) (w 0x1bbc2338ad51371 0xe343d086f50ebe 0xe3411b8779069e 0x7dc06788b30f0a))) (q (q (w 0x1e2c01a80e90ee6 0x20a11bc1990ed6 0xe343c2808394de 0x1bbc3f28473070e) (w 0x23b229dc4670f42 0x15063c587850f9e 0x6643c582370a75 0xb0c2d742378ed6)) (q (w 0x1dcc41a84f10676 0x14ee10180cf01d2 0xe3425487cf0a8d 0x14ec3e984730966) (w 0x1e0c3d086ef0fca 0x2c01a8467046e 0x6642aa876b004e 0x144c0a542378f16)))) (q (q (q (w 0x7dc067819908ce 0x1e141c680e90ee6 0x1e2c11b8119029a 0x2b4a289c0350ed6) (w 0x1ef425d84870422 0x1bac37086530f56 0x12ee01a846708e6 0x11d425d83870105)) (q (w 0x4843b98769062a 0x7dc100834f0246 0x18fc50d8779036e 0xd423387dd0f0a) (w 0x14641f640838232 0x20c3b544758a9e 0x144c11b878b0332 0x20c56d87828107))) (q (q (w 0x2c3c582370232 0x39a041c76b004e 0x1de4073c02f0626 0x11b452e812d046f) (w 0x8da25dc0350a4a 0x8de433877303be 0x106c2c681ab0f21 0x3ec12a86d9092e)) (q (w 0x1dcc11b84bb01de 0xb3c23687a110ce 0xd9c2928555006a 0x1e444f4877884ab) (w 0xb041618a4f0ed2 0x1dcc0fa88350676 0x1eac3f287010de2 0x1e0c23387a10dde))))) (q (q (q (q (w 0x9c005803504aa 0x95604181990ed6 0x77c3bc82d9005d 0xb6652e88670ee6) (w 0x149423684bb819e 0x106a289c0350232 0xd9c2aa82cf0b1a 0x3c0338153092e)) (q (w 0x1dcc2e18a5d01de 0x11b4292803510ce 0x163c2dd822a8a77 0x12cc534861f0d12) (w 0xcbc3f286e308e2 0xe414987590eba 0xd243cb8051101e 0x201c11881ab07aa))) (q (q (w 0x9c00584670836 0x54c24b803306ce 0x2974077800f00ce 0x1dcc2e1846d0a4a) (w 0x155401a82cf10ce 0x24f20d5c53b0f22 0xbc1a7830911ea 0x6ac0db81df0ef2)) (q (w 0xd443387730a26 0x6ae08c80270016 0x3a452e81f50ee5 0x244220dc46d019e) (w 0x16342f482290b6a 0x111c3c882c31066 0x1e14294807f0866 0x1f9422a88210e06)))) (q (q (q (w 0x1bc426287690dc2 0x248c3b981b703fe 0x293a289c46715d6 0x1e0a29dc1e91502) (w 0x95408c81ab0a26 0x2c01a81990106 0xd2041c76b004e 0x1e2c3b5800b05b6)) (q (w 0x6ae09684b48333 0x9564cf87350f21 0x1bbc3f284710966 0x286c3c2846714f2) (w 0x12d60f584b48a27 0x1e3c3b580270a26 0x6640d5800b0106 0x5c20ccc78b0ed6))) (q (q (w 0x1b1c39583cd0712 0x26743c884450b6e 0x1e3c302854d0866 0x2a5c21881b482e3) (w 0x1694228882d0bc2 0x11143c841ab8b12 0x11c41f686e10356 0x5c425984dd09da)) (q (w 0x144428a850d0ef2 0x1e1427e878f08ce 0x46416d84b51436 0x7ac29e4171890a) (w 0x66216dc78b0ed6 0x1dac013803502e2 0x5c63c5800b0106 0x1e441a785b71181))))))) (q (q (q (q (q (q (w 0x1f3c27883b1133a 0x33c07481550ee6 0x203a0ccc76b0f16 0xf363c88389869e) (w 0x1d7c3e984b3133a 0x1dca222c7a10dea 0x1114074819903ee 0x1bcc37a87210ebe)) (q (w 0x1b643bc80730f42 0x6663b5878b025a 0x1dcc12ac4f104a9 0x1e2c31f878501d2) (w 0x12cc4cf8114888b 0x18fc3c284450fa6 0x1e12222c78b08ce 0x3a40a6877304aa))) (q (q (w 0x12cc4cf83cc829b 0x1bd43af814d0fa6 0x66422287790f42 0x1dca0a6c76b0f16) (w 0x12cc278847101d2 0x121c37786170fca 0x1e1408a85a50762 0x1fca0ccc4670c7e)) (q (w 0x1dcc3b48315054a 0x286c0db81f70402 0x9563c881150f0a 0x10ac3d586ed015d) (w 0x114423885e10dc2 0x13b43b983ed01d2 0x267425984f109ba 0xd3c12a85890b4a)))) (q (q (q (w 0x4640cc877908ce 0x2be3c5876b029a 0x1f3c16d854108e9 0x1e2c3b581eb0f0a) (w 0xd40b880ae829b 0x2c041878f004e 0x2bc5448782815f 0x1dac013800b0f16)) (q (w 0x1e120b8c505015f 0x105c2c4858b022a 0x46425d4115825a 0x186c25989a301ca) (w 0x724017834f0612 0x219c3b981150ef2 0x2c01a846708da 0x1494041878f004e))) (q (q (w 0x3963b58171015e 0x111c3c882c3054d 0x1c0c294843301aa 0x1de43b487e50a0e) (w 0x7a40ff86f1098a 0x2bac3948773036e 0x3943c180d588ce 0x1dac041878f015e)) (q (w 0x20e013800b006a 0x2a3a057c03505de 0x165430f879106ea 0xb7c2fa855b0b1e) (w 0xd4c0bc868f041e 0x25c0d1819d06a2 0x1924323878507ca 0x4f402a805900ba))))) (q (q (q (q (w 0x1a0432980c50e22 0x12f437b86ef0cda 0x119c3e987a1099e 0x2a6c3b9803501c6) (w 0x1ca40db87330ed2 0x1454041811d004e 0x2bc3c18aa90ef2 0x1741cc40e58016)) (q (w 0x4f4239805500b2 0x1bbc33680c50fca 0x1f4c3d084cf0dee 0x15608e80e308ce) (w 0x1dcc041803501ca 0x6dc39987691536 0x1de428a80270e52 0x2c05787831552))) (q (q (w 0x1de408e8515147e 0x20c071800b1552 0x1e2c0578783006a 0x25e42e083be818b) (w 0xdf42f485a51262 0x1e14161858d0bd6 0x10cc22384430f22 0x13143f287030a52)) (q (w 0x78c3b487730de2 0x11b4052835d03da 0x141439481b708ce 0x45647c837c81cb) (w 0x187c0b8c2c30b52 0x1f4c06b84b30f22 0x6dc19d81f90ed2 0x1dca06bc5050e52)))) (q (q (q (w 0x1de408e80d7135a 0x1264071850501ca 0x35e23681370a4a 0x20c0578783018a) (w 0x2e0058035004e 0x632013c07d0489 0x1cc429740838b6e 0x207437840c58b9a)) (q (w 0x122408c891481cb 0x5e63d588210f7a 0x1c941c183290e7d 0x1dca0c6c35d03da) (w 0x11540fa8199898a 0x9564f48768841f 0x7a43b98a2b0ef1 0x80c3c542a783ea))) (q (q (w 0x1e3c2c2879085b7 0xdd6034800e86a3 0x90a112c3a50449 0x1c0c29343998fee) (w 0x14a40b88660879b 0x119c37887e50e06 0x6dc29d87790a0e 0x20d43b984c5070a)) (q (w 0x20a447c43e58586 0xb0c1be83e50efe 0x1dac3c2807f0952 0x1ca406a82da87cb) (w 0x15fc3c7878d0efe 0x2c2be83e50f22 0x266206ac7850ed6 0x95216dc8210f7a)))))) (q (w 0x105c1bd87790582 0x1bc440787730692 0x1bd43f287010ebe 0xa9c23686ef0f56) (w 0x12ac4670f16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,852053),(9,99135754459968184181366789),(15,515044718053547161499015979150),(18,972885831676248197),(19,1044945626281050257),(22,37782363340203724858834988),(23,436884902009806879),(24,563012082338537492),(26,6980018228),(27,4612122919273993781268),(28,508962289538809894),(29,207187024543866884),(37,113260906021007),(42,2028473718784181859701321791381521),(65,508963938806415433),(67,405365752670076932),(73,557121682587873241579588419615),(74,5801001898111737049873366395265028),(82,12953313415),(84,62871780364728738858016904),(87,6980018241),(97,261234070108037126),(98,279807698323500492044639010848),(106,77380587377135652094672920),(107,77380587377085624315453465),(112,15827743316089401188373),(114,15827743311141397766173),(115,3579051192005664432150),(118,15717068780756244143063044),(137,15034212510),(138,1153027620096835756),(139,13490003984),(146,7084410011350776119444),(156,58337607546884679980523675),(162,1031448023216103575),(164,1008923427472842905),(166,9445872463862632611864),(175,3579078224600491098132),(176,210014103674942),(183,972861642084778116),(184,9445872508952072691900),(185,4503234736435614099234905578946695),(187,972865490711101572),(188,1860048775491076178),(195,66800826099900788803485832),(198,1153060605781074065),(199,508963939007742025),(200,12987016787981905371153),(201,7342691402145744961556),(204,85768417288277),(213,42540427911503350046300060701942866070),(215,68010268423848631332905102),(263,3914903716442413976265302322257973),(272,125906699329709),(273,8707908163811694452869),(274,1044961021121699973),(281,77681933532446110794817589),(283,48664909380071276866347030),(285,4501514514075646296096),(292,216057927548972),(298,56995356392961790445600737070800347189),(299,14020088513049668231213),(300,5213205735017625916422743749206047),(301,13134550210374361653293),(302,86321931657350),(303,33551012259561783922475052),(308,9298023809293577584788),(315,1612345847981678639),(317,86441664311034065799340054),(318,3320765255821304053764),(321,13209192872247667769350),(324,141304223490112),(332,8781442908838572581009),(350,132504104681649),(358,2140056527769685770244),(363,29319919496391666742566937),(364,37222684131668610795671528933794684949),(365,1860048775491076134),(368,562995038096203807),(369,815247201072816281),(380,2324523968508660645906),(382,1270082716897075218),(383,126035017979635242799374362),(386,123709689569481),(405,103915996954781),(407,139100905914525),(411,106115557081245),(417,4501442454832206561312),(424,131956697014345),(431,106115691282591),(432,77380144799408472089428121),(434,105565935476894),(436,563003285440086081),(439,65289853509024612403519621),(441,1157552660536303751),(442,905307647540011140),(443,689133764504862785),(452,1720437186371264543),(453,191870819483724),(455,37782400233694072307884061),(460,1044941228905644168),(469,5132046386042076390141341530071093),(473,725163659088871452),(474,127555161342085),(481,29017651170518961356374044),(482,139103322218702),(484,208919893876828),(486,1873550777609060432),(489,4381396663261778846725515170717749),(507,4612068869480053448724),(509,307037240588872628475169177628),(511,126035128835749417312296977),(512,25636487259),(516,70427898945368676967424148),(517,1720563081526108185),(518,887303695062114436),(520,14966907014),(521,13023910283276955811888),(523,8560298173076667080857),(524,477901076598062975933941399685),(525,67706967030764897734926357),(527,99514124632136),(530,9445818463007429492910),(534,67707668187187536647602310),(542,12147916933),(544,5213205696025082283474669332013078),(548,562995037760380953),(549,1540281105842954265),(559,77379554481080115246923921),(571,1032498818955718821412696924228),(577,8117540287063193264261),(594,436895897461432340),(595,12885336089),(597,126035128804232467466305562),(598,4612068869479718101021),(599,123709689569425),(614,29319919527918515348176916),(618,188021991530521),(619,87421443301508),(626,869298088685346841),(640,222657614962764),(644,210014908981327),(655,110510717608068),(656,139101174407341),(657,122609372602526),(662,210015110438974),(665,9445602257236141539471),(671,12953460752),(673,1085495065290276999),(683,7708157486397782161131526119137362),(687,107599010140684363212816420),(688,1612349146718289993),(689,563012082606784560),(694,37783101318059662709833774),(713,34156176249234388490338350),(716,8301994206003068993669),(719,33853944789827131569438764),(720,7969952794534355206277),(721,1585320401457225760),(723,9445872508950931939516),(741,7969952794534355320979),(755,77380144848943670346776751),(761,549501283926261833),(764,1927607717301207090),(767,1711436585125765173),(768,1013432526336262303),(774,37783433354946641343717405),(780,1153060609002537133),(797,1013428674085724296),(798,869298093987987615),(799,123708548309145),(800,218254266122244),(801,1603372184637374565),(803,222652312633348),(805,13134568226422340083780),(806,15385147558010427047996),(807,67101803230256677629698198),(808,11400650838089163833364),(809,3547445),(810,414377899861393428),(811,3252489),(812,3318031),(813,1085491217402404988),(814,3547409),(815,213861052039244),(817,57429843203460139597349006),(820,633901773564549400997741961397),(822,3547417),(825,227055459967038),(827,2892061),(828,1720563081526624278),(829,3547421),(830,8117414157133615939717),(831,79171347030041),(832,3547423),(833,3252517),(834,3252519),(836,3350823),(837,216060075294796),(838,1860043827017490470),(839,222105241501740),(841,1711436585126027349),(842,220458121805900),(843,222657145061452),(845,3416373),(846,8892402627796626964589),(847,484580037182980160625842359096784976199724),(848,2140029502323630850052),(850,3252537),(852,3350841),(853,1878068121400131634),(857,3579028674006118293526),(859,11140587543),(860,7674638256168051474448),(861,37783027477041821476405292),(862,563010433540956233),(863,3547457),(864,563012082606784572),(865,896311993962717318),(866,3252549),(868,129757741654149),(870,3481929),(871,3514697),(872,1896082519909613618),(874,217709342736460),(876,10268893316),(877,9445872508401713119436),(878,15369412756),(879,127555161096327),(881,3481969),(882,66497856896837421320347788),(884,37783433282889047305846804),(886,1085491218744918169),(888,12544222866021097578525),(890,3514711),(892,14648255077279890325508),(893,193520556802128),(894,14020088513049668321325),(895,47521807583999111658370392702410997777),(898,309521885785499995704404811836),(900,3514721),(901,1153027619291390109),(904,3416421),(905,3449189),(906,3481957),(907,30528955996470739517055005),(909,563012082606768166),(911,3449191),(912,3481959),(914,1153027620096704657),(915,549501283255074886),(916,140754468479136),(918,563012082607030352),(919,1153027619626934417),(921,139103321989265),(923,12544240880419607224340),(924,7047444454062500708488),(925,14315051745353585434628),(926,6383294112865595826311),(927,106115355779217),(929,693319268340522133081171345428),(930,1837530776884428881),(932,999920078253449373),(933,111225344864159682825683021),(938,1612356294147899462),(939,106115355779088),(946,711647912471830561),(951,810733700538114069),(954,139104396026037),(958,1139538264442970248),(966,1139536613296480409),(970,188022797254729),(971,188022998581327),(972,2892057),(973,99517413433477),(974,103366241001605),(975,210015110283326),(976,188022797279254),(977,117108659953811),(978,279807698323500494243930701892),(979,1540284403572531225),(980,7121298999746992775313),(981,3383639),(983,3416445),(984,3121505),(985,37783433354953239219109920),(986,37783433323428041827393568),(988,188022797000726),(989,186923151433748),(990,3383679),(991,3137917),(992,563000535117430815),(994,7969862721992052097160),(995,1612349146718314566),(996,119307279958088),(997,119302649348120),(998,8560262138234817020038),(999,119303454654488),(1000,990910679572979865),(1001,423388948212138004),(1002,88517129011230),(1003,7708197100478707265419444872773700),(1004,4501501003276764282912),(1005,1724931989905735712),(1006,454915245115777044),(1008,210015110414430),(1009,2941271),(1010,3416405),(1012,129757741654212),(1014,3449173),(1015,4612122919274463871008),(1016,1139529467276402889),(1018,10268852361),(1019,12953534641),(1020,127555161235591),(1021,14130714927699797540944),(1022,84122639433780),(1023,3320765255823988736044),(1024,117110606307475),(1025,11363748325148156264468),(1026,1139534415548391605),(1027,12751937671),(1028,7674552683927042113669),(1029,891795199122014343),(1030,1153060607123431581),(1031,210014304976958),(1032,105015240073375),(1035,139100368904340),(1036,139102516584605),(1037,12752117910),(1038,3514709),(1039,972865490711117969),(1040,3383655),(1042,77380587593335931865440432),(1043,217709678379084),(1045,1153054008711561376),(1046,9445872508951737270445),(1047,227055459876886),(1048,1085495066498482312),(1050,9445872482559699689625),(1051,37783433336941040001228877),(1052,1711436584387518493),(1053,106389051217826614903808017),(1054,7969898751338826875025),(1055,197370525392990),(1057,1044961021927170212),(1058,3449175),(1059,3137879),(1060,218258628198404),(1061,3449161),(1062,257520848090832965900962103304),(1063,37783433354950489835978772),(1064,9298240004618901356740),(1065,130307698565256),(1066,9298240007367881752712),(1067,139100905971886),(1068,1878069772278267964),(1069,1589839396126556220),(1071,188022998581318),(1074,103366241001619),(1075,436895897461628957),(1076,1085491218207735965),(1078,1531274456545533977),(1079,37783433305411993916112928),(1080,633901471333153050184327495884),(1081,1544788004811014176),(1082,124523528879920601868279825),(1084,3121493),(1085,1711436585126035539),(1086,115465993126336620609208367),(1087,106115557138606),(1088,1711436584052219964),(1089,12617949317),(1090,12148121748),(1091,66497856775238581375606917),(1092,210015110439006),(1095,12987070831177568067609),(1096,7121298999746992791697),(1097,436899746893316128),(1098,188022998605894),(1099,66497856775239681491239059),(1100,62870636653085369849487502),(1102,3579091732649788833814),(1103,716158662482231443),(1104,508960089508675606),(1105,196819359965222),(1106,720660062952030231),(1107,8191075032088595030158),(1108,563003283292282909),(1109,14020088513050473963612),(1110,14020088513050473570349),(1111,3579082726547428417558),(1112,53199193175658590463164552),(1113,1013420427815624852),(1114,96718234826099057001496593),(1115,4612194984565888761904),(1117,1067447680156934276),(1118,210014908719135),(1119,563017029335293981),(1121,188021387550745),(1122,1860047126223437846),(1123,9445602264933125587089),(1124,1531292598487195673),(1125,99136086640974748803276808),(1126,210014909112414),(1127,1139543211977179324),(1128,23576857594774246954082331),(1129,3137895),(1130,86871620378757),(1135,103366240018453),(1136,103366240952454),(1137,499949041762123820),(1139,140752589430941),(1140,1153027619291398301),(1141,1139514621720469527),(1143,1585320401255530525),(1144,14020088513050473963580),(1145,12987070831177568526368),(1146,140754468438109),(1147,139104395731104),(1148,12953575596),(1149,855787295844065437),(1150,12953460848),(1151,103366240837765),(1152,1153060609002873020),(1154,1638471),(1155,1612349146718085158),(1156,62871559003799304453374097),(1157,563000535318757407),(1158,14020088513048594579485),(1159,125906229297285),(1161,4169256927622708068383),(1163,562996687027822621),(1164,77681785940487368946647176),(1165,4611978785391737307167),(1166,11806208974138462437407),(1167,999895335282401430),(1168,972865490711019652),(1170,7121289983750504136854),(1171,562995037760380950),(1172,562996686692261913),(1175,1139534415280119956),(1176,139101174472878),(1178,106114013454486),(1179,210015110045727),(1180,1013428676904329369),(1182,29319919527918514005606420),(1183,77380144857966263972266129),(1184,65289669037080275546341511),(1185,196820165500998),(1186,196820165501001),(1187,53199119357155448965939336),(1188,495453140192714774),(1189,210013029621791),(1190,3137817),(1191,115758115495227372037423126),(1192,1711436585461653564),(1193,1711436584052031547),(1194,210013029539887),(1195,1603340847951945796),(1199,1612345847981465607),(1201,940942028867007175288410374204),(1202,108312969494662),(1203,99135754586070623149162501),(1204,117110941851805),(1205,132505782591689),(1206,8412688192242478907524),(1207,8412688192242479177875),(1208,9445872508948650041518),(1209,4612122919274463854624),(1211,117110136283270),(1213,972894630655205523),(1215,29319919527918515347783700),(1218,117110136488093),(1219,107599010100150317097787465),(1222,7674638256168252850309),(1223,12987016787982040137801),(1224,139100368904345),(1225,37783433354953239218593817),(1226,12986944728737324933137),(1227,188024743510089),(1229,1612345847780466735),(1230,1139543212245655772),(1231,1153060609002873052),(1233,3579091739247663906838),(1234,14056855885013754445856),(1235,188024743510038),(1236,7969952790685863182469),(1239,28412892851565249677131784),(1240,1139543211976859805),(1241,117110606307481),(1242,37782510954696407897079830),(1246,188022797180950),(1247,12544200348022960726041),(1248,224851805790212),(1249,846779399948726307641601761284),(1251,4058752124459726454806),(1252,120960776314949),(1253,1720563082533158991),(1254,3726625153942531899412),(1255,1031445275444158665),(1256,1031448024491663561),(1258,414377897042845716),(1260,77380144848956865694474416),(1262,125906229371013),(1263,1603343596999450660),(1264,3579091739248267886614),(1265,563003285842427926),(1266,120960776315013),(1268,12987016787982039638033),(1269,1013430876733087897),(1270,1153060607593291933),(1272,1031443076219478164),(1273,720660063086346385),(1274,716156463458975889),(1276,1139543212447015076),(1277,12987016787982039588881),(1278,7121289985950399848601),(1279,1031441426146336915),(1282,2695489),(1283,4058720597062372016160),(1284,9445818463007429746864),(1285,1585320401322631193),(1287,72846340934460285912645768),(1288,1139534415078695060),(1289,972888031169290375),(1291,1139534415280120004),(1292,117110136406169),(1293,1013420427815624854),(1294,8301741982433502462088),(1295,855787295844065427),(1297,99516071190662),(1298,15369470133),(1299,1783494178157273166),(1300,8818588621107931717828),(1301,29319919496391666742583325),(1302,4612172460519766794272),(1303,4612181467719021592608),(1304,4612181467719021535264),(1305,9335137994714801275044),(1307,959366236768223379),(1308,12986944728737324982289),(1309,67707668038566549719777425),(1310,454915244310183958),(1311,995347200399818772),(1312,37783433305411992103944221),(1313,125906229338245),(1315,720663361822556296),(1318,12953444502),(1320,855787295843983507),(1321,846776246755074181),(1322,210015110414433),(1323,1531292599292960788),(1324,125907034923189),(1325,1031445275242733716),(1326,8265096196114080776340),(1327,104464746012807),(1328,842260551560233107),(1330,1139531116745236676),(1331,1139527817472057497),(1333,77380587593332631719485585),(1334,188021387501587),(1335,1085491218744901785),(1336,1612349146718314569),(1337,77380144799411771899814089),(1338,1540282755110346771),(1339,127554355929223),(1341,106115557138599),(1343,633898146196754207207637680321),(1345,574473396352879371022972952712),(1346,12953575601),(1352,1013420427345838228),(1353,53199193144132843315757192),(1354,16174760113),(1355,12819202207),(1356,13209192872247869095942),(1357,139103321989277),(1362,9445872482560639369390),(1363,12751986823),(1364,139103321989279),(1370,1139514621721567382),(1372,72844422252376046773010564),(1373,1013420427815624839),(1374,87421309042820),(1375,10671546500),(1379,1720442135448633391),(1380,94569141362841),(1382,115465624150921100235710526),(1383,11745353878),(1387,378854991757508693059210297365),(1390,8560316169884131492006),(1392,1139543209829449916),(1394,99135754550044025355288644),(1395,106115557105821),(1399,1013428674085724308),(1402,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695201,get4 s2695201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de40e9853f1505 0x1dcc2628a2b12fe 0x122408c841b085a 0x1e343bf837304aa) (w 0x15f42bf878f00fe 0xa243c8878b0016 0x1e1406a862d0c5e 0x356233846d0ed6)) (q (w 0x1fc12ac22d0731 0x1dac194800b0afa 0x35606a89310f0a 0x83a12ac2551261) (w 0x7a43c587790a0e 0x23f2107c4670406 0x83c00583850b06 0x1e42153c76b01aa))) (q (q (w 0x16042c1878f0eea 0x354153877f006a 0x1e4414a8824806b 0x16042c183830f1e) (w 0x83c00587f70afa 0xca419a89310efe 0xd63b580d5006a 0x1e443c58583031d)) (q (w 0x119c01a862d0c5e 0xd743bc403581aa 0x63e29088f881ab 0x15fc3c882c306fa) (w 0x1e42107ca250f1e 0x15430f857f02e2 0x14543b98769147e 0x6dc54d8733023a)))) (q (q (q (w 0x35c394878b0faa 0x156005803501c6 0x2c02a820f0efd 0x16b409c892480ab) (w 0x12cc3bc861d03c6 0x25fc3b98119023a 0x38c16b84e50882 0x15fc3c78a250efe)) (q (w 0xa243c8878b0016 0x119c02a862d0c5e 0x14c4d74055806a 0x1f5412181190a2a) (w 0x23e4116881b036e 0x1fdc2be80d70e52 0x24c419483390016 0x1dfc01a833b0ede))) (q (q (w 0x1e2a06bc055066a 0x35c317828905ae 0xcec19a87730efe 0xd601a846700aa) (w 0x2b7202ac0450101 0x16043c74081845a 0xd601a878281af 0x94209cc07506e9)) (q (w 0x18742d68a9711f6 0x83e197861a82e3 0x1052144c3010689 0xe7c27c8459011e) (w 0x13c422f42a78b56 0x7143e787730ed2 0x1e140db81c1037a 0x3ec44342d78f16))))) (q (q (q (q (w 0xa6014840c81f7 0x21a219cc4690895 0x12541b0434583fa 0xdce0e486b286c3) (w 0x57a0b9c00d02e5 0x160c2f9415f88d2 0x20e2c18082873f 0x1bfa1f2c62b0cd1)) (q (w 0x160453841bb8376 0x7860f0873c881b 0x5ca20ac1ff0831 0x474457417387d6) (w 0x5c619781708833 0xe22197c2ef0069 0x1464300441b8a2a 0x1dfc197876a885b))) (q (q (w 0x105c4338772865f 0x15f43bf846d0f16 0x11061978035015e 0x13b421681ab07d9) (w 0x1e444ce862b09ba 0x1e142c0878f0b06 0x4b422081eb0c7e 0x6ae01a80af065e)) (q (w 0x11cc42f8395010d 0x1d643ad87e5108a 0x39c09088e30c4e 0xc2c189815f069e) (w 0x7244bf84c1005e 0x1e420afc51508ce 0x57c3c5430b8afe 0x6ac3bc80350efe)))) (q (q (q (w 0x1bb40c98a6e82bf 0x1e14185819388ce 0x2bc197815f0fba 0xd40d587790a2a) (w 0x18e41d5825882bf 0x24f418484b30c36 0xd9c3c581c9005e 0x1e3c197834f0a2a)) (q (w 0xd40d5877902be 0x12cc4cf42598efe 0x1e5437787e508e2 0x119c31581930f0a) (w 0x57c3c7832f0a2a 0xc4e12c81ab0ef2 0x286c11982d70125 0x1e4429283c1028a))) (q (q (w 0x20c3c24093806a 0x96418987910126 0x119c28a815f0f1e 0x6ac3bc832f0efe) (w 0x264425287728127 0x83a0a2c0350126 0x150c30e82430bae 0x219428f800f0462)) (q (w 0x1dcc25983410f3a 0x141423384a512fe 0xd4057857d0126 0xd040cc889282bf) (w 0x1f743c78a25120a 0x76c28284670f0a 0x24c01a81450ed6 0x57c185841e8333)))))) (q (q (q (q (q (w 0x76c05781990782 0x18143c581450ed6 0x4420a2c093006a 0xb9c441897114a2) (w 0x1dac08c88eb1036 0x19b43a1885682bf 0x122425986f7119e 0x163404984670fa6)) (q (w 0x57c54b87788333 0x196c4168199023a 0x24c23686050b1a 0x1dac0a2845d0c56) (w 0x7344d8877282bf 0xed455f41998ed6 0x215c55a822d055a 0x32418389708357))) (q (q (w 0x220c47081111036 0x2a5c55381ab05ce 0x1de44d8858d105a 0x11b40cc815f0a2a) (w 0x11743158093006a 0x14540c94111828a 0x44409b814d0ef2 0x5141e0862b0a4a)) (q (w 0xd42c080ae8223 0xf12088c1110f0a 0x1e3c512899d07ca 0x4460a280930222) (w 0x1e4401a857f015d 0xf0420f41458222 0x24e0a280930c0a 0x1e4401a8583015d)))) (q (q (q (w 0x24e04987850222 0x33c236811905b1 0x2be3c580e30ed6 0x2bc07384170ef1) (w 0x2c2be803508da 0x1dac07487730f16 0x446049877f01c6 0x24c067881715e9)) (q (w 0x2a541168242828b 0x1fc173832d10ae 0x24c0678145029b 0x4443c2800b0afa) (w 0x1b742bf878e828b 0x33c08881450f22 0x2972088c00b0126 0x39c11b877907a6))) (q (q (w 0x1e2c06780af0a0a 0x1dac23683c1092e 0x444049803501c6 0x205c38b8772815f) (w 0x33c23387750f1e 0x4443c580350126 0x1e4201ac0af0efe 0x44401a80af8b06)) (q (w 0x26743c740358016 0x22cc3c284f10b02 0x3a43b9800b03ee 0x38c3b580cf006a) (w 0x2bc3c240e78126 0x1dcc0fb88b301ce 0xd4071876b01d2 0x1dfc04980cf0016))))) (q (q (q (q (w 0x24c0678816815f 0x5343c240e7815e 0x2c067857d0b02 0x39c57a87750f1e) (w 0x1b62088c0af0126 0x1e1454882e90432 0x2bd408887910b06 0x2c01a80af01ce)) (q (w 0x186a01ac093019e 0x114c2a4409390ae 0x39e209852e815f 0x117a088c41d04bd) (w 0x4240ca4145891e 0x12bc05b41098112 0x6d20a6c1690352 0xfb20afc51b013e))) (q (q (w 0x9420c9c4e109e6 0x7940a64195851a 0xc74347414d8112 0x14544d34199861e) (w 0x13a44e841a9917a 0x79607b88968357 0x2a204cc6590131 0xf9c29140a980fa)) (q (w 0x8de1d383ec8467 0x9663d587bd0351 0x173a12fc4f70e91 0x48c37c428d8b26) (w 0x26c05b41238c82 0xe14147893085af 0x12c41f6428f8706 0xc2e0f488f685b3)))) (q (q (q (w 0x1763b4805d0f09 0x179a187c4f713d9 0xc4e1948931057a 0x2ae218ec9310c35) (w 0x206c2c688d500aa 0x1ccc47c8081045a 0x15612582c31552 0x190a040c0c7021d)) (q (w 0xac449840c78e22 0xcb610183608563 0xcbe21c84c90a61 0x7e05d826f003d) (w 0xd52159c2b304a1 0xbee40788cd05f6 0x5e646685ef02f1 0x20e1cf85ef0105))) (q (q (w 0xd061d0849308f5 0x48a1b0c49313e1 0x1362090c6f90242 0x1840a541238716) (w 0xec44e483ce8717 0x14ac25c8744873f 0x16dc20043a78a5e 0xd4e1a986268757)) (q (w 0x27d21dac12d0f89 0xf163b1876d025a 0x1fc1e9c58b07c5 0xf721f2c3a10926) (w 0x1df2209c58b0742 0x1ef40bc44178b16 0xcd40c78ae082f3 0x10762c58842831f))))))) (q (q (q (q (q (q (w 0xf7c2108a6707d9 0x124c03f83e514ca 0x8dc2b2441f8742 0x1086564820a846f) (w 0x1eac45e8515132d 0x1241ec44398f7a 0x15418e444187c6 0x11163f886da80ab)) (q (w 0x1232225c05b12cd 0x29d2228c11f0772 0xee4462445388d6 0x13a44ce4455823e) (w 0x11d615185ce88bf 0x16dc41087bd1599 0xc1e1ab8306890b 0x1e0a24cc2c11121))) (q (q (w 0x1b341cf44a58c5a 0x22c411e439f8cd6 0x22410c82e30556 0x26a2155c07903e6) (w 0x434487407580ea 0x132c190886e85c7 0x2ba25ac1cf0953 0x77429740af8a36)) (q (w 0x12f631787288977 0x13a4317818f00a9 0x63e041879080ab 0x63a260c78500aa) (w 0x1e14260818f88be 0xd9c3ea8515091e 0x63c3c2445f8a4a 0xe7c09e418f8356)))) (q (q (q (w 0x13a43c2805d0b02 0x15422241ab8f1e 0x36c0d584e90c5e 0x63c0fe87730efe) (w 0x1f5408e851508be 0x8143b5852506ce 0x13a440284bd036e 0x12f202ac0350f12)) (q (w 0x2fa02ac0550406 0x287a0c7c461057e 0x5b41a341ab8652 0xd1e21f874a82db) (w 0xba1cfc5050105 0xc5c017443f862a 0x117e221884c888b 0x12f639186cf0895))) (q (q (w 0xdc405980ff0841 0x1fe45098151042e 0x13c026880714ee 0xe841f283df0f9a) (w 0x2b921b8c07f0b16 0x161c421442187ea 0x14b435b88c48983 0xcda262c7bd0b6e)) (q (w 0x25dc24044cf813a 0x16dc2b044d98966 0x146c0f5817289bb 0x1396081847e82e7) (w 0xb5a278c0fd1439 0x17dc37444f380ca 0x13e632882df0be2 0x92c130826d0849))))) (q (q (q (q (w 0x1026204847e84c3 0x7e405f84270169 0x10961578336816b 0x11fe28184351139) (w 0xe6a281c5f111e1 0x140c16f43ef87de 0x1c6438a86530e9e 0x1392281c59113be)) (q (w 0x3e423e44e58746 0xf9c1f584fa8a27 0x146e282897287d7 0x43a14bc297014d) (w 0x15fc4ab45218012 0x119c4bf45238b22 0x130c20c453b8986 0x216c293453d88ce))) (q (q (w 0x1506184851a8a7f 0x109647484250e49 0x190214bc431052d 0x1262218c05b00ae) (w 0x133c0d9454386ba 0x111c41d44cf86f6 0x7b404e801e8a8b 0x104061401f855e)) (q (w 0xe8407b84808083 0xb1c318893e8187 0x1e5442486d48a8f 0x14822a5c5050b7a) (w 0xcdc3724521801a 0x12a22a6c2af0e7e 0x1ebc4b144a98bf6 0x192c39b454f8e22)))) (q (q (q (w 0x1c443f2838d0b22 0xe2446989428aa3 0xc0413181948713 0x98e22c84f2832b) (w 0x152a180c1d51481 0x12341c8846912be 0x1c7c4c3855d0f2a 0x1d643ad8711108a)) (q (w 0x1af41d885530a0a 0xe4400944598b02 0x261c01e84690a96 0x228c3ca840d091a) (w 0x14141d884590b02 0x212c42287590e22 0xf62a9875b0e3e 0x15cc1c8c8950f95))) (q (q (w 0xbdc166440d908a 0x182c16e801b0182 0x130c1dc84710da2 0x1f2c2ba84670f42) (w 0x1ebc3f285050bf6 0x103438f88450eb2 0x15bc1c8401b8eb6 0xbdc16a82cc85bb)) (q (w 0x1b4430583950182 0x130c1dc855d08e2 0x15d400d84670f42 0x17ec20682dd0f96) (w 0x1ebc38887e50a0a 0x1d6c38f88450eb2 0x5ec076401b8aa6 0x182c06082d5072a)))))) (q (q (q (q (q (w 0xee423886d108de 0x119c47987a10986 0x1ebc3f287cb0af2 0x1d6c38f88450eb2) (w 0x3b62a9875f0e12 0x1f2c23384c30aad 0x14142fd801b01da 0xf43ac87af0fca)) (q (w 0x5600a83968037 0xf60fd84eb0289 0x3b60b48519035d 0x51647c887f0441) (w 0x5ee07a8107001d 0x6be3b381c50eed 0x1d2110c0350f11 0x40c00740758926))) (q (q (w 0x115c1f142cd81e6 0xfa428e42d5873a 0x4ac1c542dd87ce 0x1e7c14387e08257) (w 0x136c27383ec85ef 0x6ce0b381b28717 0x3ea1c8c24d0829 0x7bc0af40fb83e6)) (q (w 0x7be318832c82bf 0x5120d5c3590355 0x18b4480414586b6 0xc76316831c865b) (w 0x13721acc62d061d 0x16f44a4435b8b06 0xc4e3168312872b 0x267a1cbc5830909)))) (q (q (q (w 0xebc23f43e98c5a 0x10560fc854c881b 0xdc21fdc3f107f5 0xb1405443718926) (w 0x115e2fd88aa8153 0x11f2047c08f04c5 0xb04013426381ee 0x9fc143857a804f)) (q (w 0xf441f783ce84ff 0x1166233873687df 0x120a23fc201103d 0x137c258448589d6) (w 0x136c4e844b182d2 0x29643fb823e89bb 0x33c45244df8436 0x152e10e824489e7))) (q (q (w 0x2c439f816b0315 0x136e26d89ea82d7 0x5522a6c5050a55 0x7fc41e455781fe) (w 0x156e32f873a8ab3 0x21c2159c2bf0565 0x10d429742bf8856 0x15be03b854a8ac3)) (q (w 0x22ea2b9c11d0919 0x101c048427384e6 0x92c1578739017a 0x15d643f877e880f) (w 0x1dfa2bcc45d14fd 0x10545494335866a 0x171c1e64415866e 0x130c238884f0fca))))) (q (q (q (q (w 0xaec1af81b2879b 0x1d5446641b38e7e 0x6e00d879e8af7 0x14ea2d4c4c308e1) (w 0xfc35045af8a0a 0xd0c18f8311050e 0x28c44d180d901d6 0x16bc44985fb0a36)) (q (w 0xfe26184670a0a 0x14144d185ef0685 0x3ae26889d481b3 0xf62143c5190961) (w 0x29ec26f43438776 0x1c404484148963 0x6c421781ac882b 0x10be20785b28363))) (q (q (w 0x116023804505d9 0x1dfa26fc5ff0ffd 0x12c4512451992d2 0x87e10f8a528963) (w 0xd522dcc4c70d75 0x295a124c2490d5a 0x1ef452a45bb81c6 0x170e23389268b83)) (q (w 0x3a246c8730919 0x297a0f2c10903ca 0x74c25445c786ba 0x1b841e685c08b93) (w 0x141423385bb01c6 0x216437743cd8bf6 0xd452b87928b83 0x174e13885b28b9f)))) (q (q (q (w 0x164438887af0fad 0x12dc2fe853e8bab 0x137e45684de896f 0x153a2eec0350f0d) (w 0x1a7a2a7c591071a 0x374427425b84b6 0xc6c49440dd89a2 0x2dc13280908bbf)) (q (w 0xc2446f4091817a 0x1c442a785510abe 0x278205bc585071a 0x2542132c4ff0972) (w 0x247227fc8890f7e 0x13ac131454f854a 0x119c261846e84c7 0x15461d187cc88df))) (q (q (w 0x88a241c4f70905 0xacc4c6422384ce 0xace199877e84cf 0x1dfa199c4d90efd) (w 0xac41bf44d99106 0x16d434e42b18706 0x42e085877e8abf 0x1dfa07ec0fd0efd)) (q (w 0x8543bf433d867a 0xb96172877e842b 0x1dfa174c2e90efd 0xb9c3bf45858f36) (w 0xc96192877e85cf 0x1dfa198c3310efd 0xb3c0874105820a 0x41e083877e821f)))))))) (q (q (q (q (q (q (q (w 0x1dfa07ac0f50efd 0x3e43bf40f181e2 0x406080877e81f3 0x1dfa086c10d0efd) (w 0x86c3bf42198432 0x89e16782268437 0x1dfa19fc33f0efd 0xcac3bf45e18fa2)) (q (w 0x178e47f877e8657 0x1dfa2f3c8850efd 0x215c3bf426984d2 0x17ce463877e8be3) (w 0x1dfa23bc4770efd 0x25bc3bf45fd8dba 0x186e4c2877e8c03 0x1dfa30fc72f0efd))) (q (q (w 0x27743bf462193d6 0x18be511877e8c4f 0x1dfa31bca190efd 0x5243bf4643946e) (w 0x1916406877e8293 0x1dfa324ca430efd 0x4943bf464b9322 0x1946432877e824b)) (q (w 0x1dfa32cca250efd 0x8943bf465b9032 0x197e4d9877e844b 0xa22049c0930efd) (w 0x105c3bf4289859e 0xaae155877e882f 0x1dfa040c2cf0101 0x144c3bf44f189e2)))) (q (q (q (w 0x19864bd877e8a27 0x1dfa334c8010efd 0x5ec3bf4145828a 0xb3e167852082f7) (w 0x1dfa171c2e30efd 0x10f43bf44db89b6 0x12c6258877e887b 0x1dfa10fc21f0efd)) (q (w 0xcdc0b540b7816e 0x13d41f6416b855e 0xdbc00742af89c6 0x162c428436f80ca) (w 0x1ffc1c985d48a43 0x16443d78693005a 0xa2c14880bc805b 0x15d20fdc32b03f6))) (q (q (w 0x111c35c401f803e 0x6a43bc428b8866 0x1ef43d58119157e 0xa4601a87928353) (w 0x149a1c9c3211219 0x1f94380846f078e 0x119c3ca86ef0f56 0x141c00582910986)) (q (w 0x11be28a8082878f 0xf1c3c583450f22 0x1dcc233838e878f 0xe3e28a8291078e) (w 0x2c2be84b101ad 0x52a06bc38f0017 0x1d5c4a3438f84ba 0xac2126c24d0ed2))))) (q (q (q (q (w 0x86c2b442b18c5a 0x25ac1f143c78b16 0x3fc1b044b18b0e 0xc144a083ec86c3) (w 0xd041d084dd09ce 0x13944ff800f00d2 0x2cc12145278926 0x134027846502a6)) (q (w 0xf941ef83eb0806 0x149c034858b083e 0x124c27289ff001e 0x1361d083610682) (w 0xdc2034c37507c5 0x27fc272806908ba 0xe84249804d0b0e 0x13ec2d28236809b))) (q (q (w 0x73c190851a80d3 0x1dac3c9878b0ee6 0x1a4270845d009a 0xf64201845d089a) (w 0x1a625985870742 0x2ce1d086310af1 0x129a010c02113e1 0x2ce1df83eb0166)) (q (w 0x8de026876b00d2 0x10ac3e682390bc9 0x29942d2819312d6 0x1a42c383a1046e) (w 0x8dc51980b2846f 0x1a402683a10ed6 0x1a416789f080d3 0x1a61d0847b009a)))) (q (q (q (w 0x2ce1f6844d0685 0x2cc4f880f7001d 0x1a44e784f509c6 0x12c2059c3a10b0e) (w 0x273c27180b30042 0x90a010c3a100d2 0x12402783c70bb2 0x1984112800f0882)) (q (w 0x1261d085870042 0x3c024806b07bd 0x161c0108661044a 0x157c3d940218742) (w 0xba2024c5fb0fb2 0x86c260404f81f2 0x2ce19684a680d3 0x11340598313094d))) (q (q (w 0xf043e585a50326 0x2ce034802108da 0x146a112c4a70f95 0x2a43bc4237839e) (w 0x6dc0ec81c30ed2 0x122054c3ed12d6 0x25ac28280a90586 0x12d43b984e309ea)) (q (w 0x161c25985fb0a0a 0x1e2c23683c10f96 0x2cc3c98069091e 0xf043e584a70042) (w 0x126034802108da 0x8423683c10449 0x132c28d40a980d2 0x3c28f86de8167)))))) (q (q (q (q (q (w 0x1dcc167c0c3044b 0xb0c2fd8505096a 0x11b41e087cb043a 0x1e4c034848f0f16) (w 0x161c02480a907d2 0x862c388430042 0x2bc1f682a70c69 0x123c26e84eb007a)) (q (w 0x1e2c3b987690ef2 0x76c0e681d70382 0x1343b580210f06 0x162c220403d836e) (w 0xe842428263001e 0x1e2c26e8305091e 0x1a64e8878a8093 0x6dc038818713e1))) (q (q (w 0x27c26e8305091e 0x1da43c580690716 0x1dcc0dc87790396 0x1c6026876b0092) (w 0x19400788a713e1 0x10b404f80710122 0x1da403484e70716 0x1dcc0dc81cb0ef2)) (q (w 0x123c26e83050092 0x6dc026876b0f16 0x1a607b89f08093 0x6cc214836f07b5) (w 0x1c6227809f1212 0x1a403882af08f5 0x1da401e81b70742 0x1dcc0e1877903b2)))) (q (q (q (w 0x1343b58049039e 0x1eac3de867880d3 0xd7c09981ac80e3 0x1941f6824d02d2) (w 0xf40db809b011e 0x70c3bc81d90ed2 0x1dac02481cf0ee6 0x10540f2408f809a)) (q (w 0xeec2094091801e 0x244032808f089e 0x7643b4803d036e 0x73c3b981c30ef2) (w 0x196026876b0092 0x10a40c580b10825 0x1cfc0d9832702ce 0x11e4227809f1212))) (q (q (w 0xf40db8065055e 0x70c3bc81d90ed2 0x1dac02481cf0ee6 0x104a032c069009a) (w 0x6dc05e81b30852 0xabc04f844f007a 0x73c3b980650186 0x70c3bc81d90ed2)) (q (w 0x1a6026876b0092 0x6241af86330701 0x1a40b580bb1132 0xabc27b844f013e) (w 0x1dcc03280f70186 0x70c0e787690ef2 0xf4024852503b2 0x1343b58021036e))))) (q (q (q (q (w 0x1261d08520807b 0x30c27a802109ee 0x1960358077001e 0x45c0c884b314b5) (w 0x843c8804d0ed6 0x126010804880d3 0x185430882390229 0x147c330847b094e)) (q (w 0x210c2b2802304da 0x1343b583a10b16 0x103c3f440498092 0x12602483a108f6) (w 0x20409e879900d1 0x1e2c029803d0232 0x36c0248077091e 0x1343b580650ee6))) (q (q (w 0x24d411a841c80d3 0x4f43cc89fa811f 0x23c3bc811d0a0e 0x129c06d811700d2) (w 0x14c01e804d0ed6 0x123c3c580650ee6 0x12601087910092 0x147c02480f90bf9)) (q (w 0x86c2b5404980ee 0x1961d0847b07aa 0xf1c20b840510a9 0x162c1ee80210742) (w 0x19603280490742 0xf1c20b840f10a9 0x841d080650b16 0x16dc51740658092)))) (q (q (q (w 0xc141e940698a0a 0xe843c5848f09ba 0x12cc034408f8092 0x23c01e80210f22) (w 0xefc20940698f26 0x8442a83e7080a 0x2943f480918b16 0x1343b583a1094e)) (q (w 0x106204fc0650092 0x2a6263859710f6 0x4f44f4865700bd 0x131c33687010daa) (w 0x114c4d186f70f56 0xc002846b01a2 0xe08e89e30a0e 0x141c2d187b10151))) (q (q (w 0x2a63de8888800b 0x843c887930e02 0x23c04f87790a0e 0x1dcc16082ce815f) (w 0x2bc4f4888f0ed2 0x843c887930022 0x23c04f87790a0e 0x1942c584a700d2)) (q (w 0x3a057c04d0ed6 0x2443b986c90186 0x190424680330996 0xc2838049010e) (w 0x19400286d50782 0x1de408e89e31142 0x843c88793013e 0x1a4026876b011e))))))) (q (q (q (q (q (q (w 0x892001c0af007a 0x129c22387690582 0x8ea002c011113a 0x1c043d584890bde) (w 0xeb420984330a5e 0x23c024803d000a 0x1dac03280210f22 0xc27b80c3009a)) (q (w 0x18e410740058b16 0x4743bc8acf014a 0x1dac01080050232 0x3c0478525009a) (w 0x4400184f70186 0xc542a18782800b 0xca412a40698612 0x8b410b82508123))) (q (q (w 0x27e3fb8399048a 0x29629586770301 0x5f446680171005 0x1c04329867b0f7a) (w 0x8c436140178e1a 0x104c057c2430172 0x1da421982c10932 0x9cc00b89fb0a5e)) (q (w 0x4405284b30c3a 0x55c1ab824f01be 0x162c048809f060e 0xf404780050ee6) (w 0x12400180210f22 0x1343b58065094e 0x104c13980ae802f 0x10cc30e80690582)))) (q (q (q (w 0x27ec29784b30ed2 0x1dac032803d0a56 0x843c8808f009a 0x27c12780910ee6) (w 0x1a600180490b16 0xd5c55381ab001d 0x16404c8198814b 0x67c450813d050a)) (q (w 0x2943bc811d033a 0x1a4386866d0d02 0x27c1838157002e 0x1dcc2c584a70122) (w 0x44024803d000a 0x1e4404780df0002 0x1dac00180650042 0x60478505009a))) (q (q (w 0x9c160821d0449 0x1c438089fb0ed2 0xc1c06585050b6e 0x129c2c58091013e) (w 0x843c8808f0092 0x1343b5800300ca 0x129c03240058232 0x296a00bc04d0ed6)) (q (w 0x15bc11283070192 0x162c1608091013e 0x14ac4fd84b30ed2 0xc024803d0a0a) (w 0x1e44047804d0ed6 0x1a600b87010042 0x6d41f680a302e1 0xd242d5825f03c6))))) (q (q (q (q (w 0x102c0b0861d0ef2 0x1e4427b833b0b6e 0x5fa048c7bd0f56 0x1b542e884c907fa) (w 0x25543cb867b0dc6 0x17bc17e870d0e0e 0x23341d382fb0e8a 0x19bc28285b70802)) (q (w 0x191c00386410d62 0x47c08d811d1382 0x16dc038400786ce 0x1dcc06d80070a0a) (w 0x23c000803d0122 0xc03280210f22 0x1eac002804d0ed6 0x19425380690f7a))) (q (q (w 0x1192002c04d0ed6 0x15f41ee84230932 0xeb413a899b1262 0x180c1a4848706aa) (w 0x23340b085ed0bde 0xb7408985b70816 0x1eac27e87910a4a 0x5c1b387bd1042)) (q (w 0x114422986410d5e 0x402483a10f56 0x1dac0018021011e 0x600284fd009a) (w 0xa9c091849f07d9 0x1e302846d02ea 0x24003810f14b5 0x1342088429001a)))) (q (q (q (w 0x10cc21b84130966 0x168c4fd852f0ed2 0x13f400087010a56 0x1940478003000a) (w 0x1e443b5803d0092 0x12ea000c021009a 0x142c4a540058886 0x3648b8290800f)) (q (w 0xb200bc0a100a1 0xa7c151802d861a 0x266c563403d8eb2 0x13627685a68093) (w 0x1da2028c9bd0f09 0x2022034c2a508fe 0x59428e800f0846 0x1c60d681b502d2))) (q (q (w 0x3a047c83f1285 0x2b3c195865109b2 0x41c21e4091954e 0x2a62048c091157e) (w 0x1efc49b40998d0e 0x74c298409f92a2 0x170c3c440a1888e 0x12c33140a38922)) (q (w 0x188a025c1df0362 0x25c0d040a58ff6 0x253c31240978a2e 0x2c607882e8815f) (w 0x6d205cc331043d 0x7c13382dd09ae 0x15d404e83250566 0xcd40f485f30c66)))))) (q (q (q (q (q (w 0xc240e9851a803f 0x1e4c15987730996 0x10cc29f40c3866a 0x132c0618769003e) (w 0x1e4c3b9835f0bf6 0xc2419a82b30662 0x3a00fc5050a4a 0x135c0958a3b0cd2)) (q (w 0x33c2e787fc8187 0x18943ac87e50186 0xdec2fd80b90692 0x18b4163879313fa) (w 0x187c28281e90a4a 0x18cc0a482208173 0x7c292861f0172 0x2563408094803f))) (q (q (w 0x1b6205cc0010f1d 0xb9c2ba8a4d087a 0x2aec00587848187 0x3c400782030ffa) (w 0x1de2005c0c30202 0x74c0df8769003e 0x1dcc3fe87930b5e 0x3f4067878b0442)) (q (w 0x2e00580c3020a 0x29a00fc5fb0725 0xaec1c880bf084e 0x1b603681ff0496) (w 0x29e19084cb0c1d 0x30e30b83790c39 0x3263b682ab001d 0x1de2065c2ab0ee5)))) (q (q (q (w 0x1da2068c773037a 0x186030877303a2 0x202a078c46707ed 0x1dcc0e887690136) (w 0x5cc55d83bd00c2 0x186068812d036e 0x1dcc0e889f50ed1 0x34409680610c5e)) (q (w 0x1142f38a9680c3 0x8e01182e881a3 0x13c444f80d1001e 0x3de03080fd025a) (w 0x1e43b481c50ef1 0x28c3bc410f81ee 0x43c0a581550232 0x192c07e879301ee))) (q (q (w 0x6ba030c1b700c2 0x6f406540a38eca 0x4bc094800f0146 0x322065c061025a) (w 0x28c065877703aa 0x184096812f0252 0x404011814a8193 0x3a011c0c9036e)) (q (w 0x52c065c0d1113e 0x27d43b340f781fa 0x8c07b877103a2 0x40603081b70192) (w 0x1e1c2ee80f10f25 0x1dc408080cf020a 0x1840db877701ee 0x1dca078c0230192))))) (q (q (q (q (w 0xf1207bc1d501fa 0x3c407b81dd03aa 0xd8c04e80708203 0x186c3bc876901a2) (w 0x6dc0a581dd00c2 0x40406480f101ee 0x28ec06580a280e3 0x3dc0a5810100e2)) (q (w 0x32403081b701e2 0x3f44f940238046 0x6f40e480a30ee2 0x1840648023032e) (w 0x116c16b4023836e 0x57c0d683ed030a 0x26c14382eb008e 0x1860f08a96808f))) (q (q (w 0x2242f1814d0315 0x1e2c0ed876a80e3 0xd8c04840a38046 0x2afc08380708193) (w 0x1daa038c0c90656 0x6dc03887790382 0x1daa038c0a30046 0x75c3b440c98046)) (q (w 0x1c603880cb8192 0xcac2c28651001d 0x2460488363152e 0x11402381fb05cd) (w 0x3b4257806105da 0x7043bc80910136 0x28c03880cb0192 0x7343b54047836e)))) (q (q (q (w 0x8e01180470ee6 0x132023c21505c9 0x2324148404d8c56 0x1c61b4829080c3) (w 0xa42048c131113d 0x16bc14840a38b76 0x32e318882a8193 0xa42068c8bf0521)) (q (w 0x23cc14840ed9252 0x3de0fc842481e3 0xa42080c53b0521 0xf3414841078a7a) (w 0x44e2ef8290821f 0x101a036c00900d9 0x7142a741158526 0x38628280e08237))) (q (q (w 0x133a01fc03f0521 0x119c072411f83da 0xa442fd83930ea2 0x7c41ae80ca81cb) (w 0x4be03f82428257 0x3a098c07f0481 0x16242f241338462 0x5362de87c68293)) (q (w 0x57e3af87230af5 0x2600484930aa1 0x5863c283b10ae5 0x1e143b4805d1195) (w 0x5c6489877882d7 0xbb411e8abf0536 0x2ea0b9c231008a 0x1662021c0bf0086))))))))) (q (q (q (q (q (q (q (q (w 0x4a42e5417f80e6 0x6140bf8176830b 0x5fe10c863682ef 0x5440a780790415) (w 0x62e03989a8830f 0x140a040c9e50101 0x24820ccc2d305a2 0x86c31b419d8b42)) (q (w 0x1b6045806c8343 0x20d2045c4090479 0x8c441841ab8586 0x1e020d6c06b0b1a) (w 0x80c0bb41af80aa 0x85c2b341778922 0x18c11e41b18b5a 0xcfc02340638462))) (q (q (w 0x6ce1148906808f 0x16a20dac4951271 0x130c3f287af1102 0x73616087a88383) (w 0x71c26684f31345 0x7462838467088e 0x152a0e9c31112a5 0x17fa0ebc0770b16)) (q (w 0xb520ecc2470b3e 0x6aa0f0c58d00fe 0x162411341ab8c5a 0x7c6116893083cb) (w 0xdea025c1670095 0xd4c3ff41fb83ea 0x2e43c2420b91c6 0xa2205cc5830afe)))) (q (q (q (w 0x20423e420f86ca 0x2962db80a48103 0x87e16d804102bd 0xe6a112c4a5133d) (w 0x9e410f4235803a 0x1c0438486030b2a 0x8ec06280e7140e 0x3162bf85b70a5e)) (q (w 0x39e21a87db0a11 0x1e143b4805d08bd 0x8b42ed8830843f 0x2240378337017e) (w 0xb0c0fc80f70212 0x22654288e880df 0x16242d28a090325 0xd9c25282c3044a))) (q (q (w 0xbb40f8837c8213 0x8b447c8aa483e3 0x118403e883114d6 0x16c203ec2c30b1a) (w 0x162c0eb85690446 0x151a10ec3a5043a 0x9c402180bb052e 0xe0c1ae88f904de)) (q (w 0x18c423182050e4a 0x9144b28a0e8177 0x8162c6800f00ee 0x452111c0f30fe9) (w 0x52c11e89310056 0x1e414782b1070a 0xdfa015c2c303fe 0x3bc3fa411586be))))) (q (q (q (q (w 0x452112c153029e 0x45638581e3056a 0x8e63c2839f0f21 0x8ee3c2846f0fa9) (w 0x6ce41081b30989 0x4a123c3b10b6e 0x5f2009c213046a 0x1bd400c848b0276)) (q (w 0x58c39183cf07de 0xb24165835b0862 0x4c16f85f50bee 0xc8434186c50cde) (w 0xf0c36a869501b6 0x1a6436388ad0842 0x128428887470cea 0x160c1d88083048e))) (q (q (w 0x1543c985fb0f0a 0x4e23685550f16 0x1dcc2578169023d 0x126c16080610a92) (w 0x4c0b5835d0f12 0x145436386e10ef2 0xec4041824709fa 0x1dac3c284b30b06)) (q (w 0x8e43c580550f26 0x21f412d40138f22 0x1cac3ae88f10bfe 0x144439087470e1e) (w 0x25142a982470942 0x662c885fb0106 0x1da402e81cb0279 0x1e3c1a8801880bb)))) (q (q (q (w 0x1543c9823b0026 0x1e0c3c882390f16 0xe7c3c540138f0a 0xfd43d2401980aa) (w 0x18609183fb07f2 0x57c2f786f50f2d 0x47e28283b7011e 0xa2c1bd809d1261)) (q (w 0x1543c5835d03da 0x17c108855c813b 0x271c09e83b9002a 0x31404e8779023a) (w 0x73c06d86570d8a 0x154c14880610daa 0xd1c3878665023e 0x1da416085b70e56))) (q (q (w 0x14140bc870113f6 0x563c980550f16 0x21140e6833901a9 0xeac3b9875b0676) (w 0x1da408b80150972 0xf040bc870113f6 0x141411080010f1e 0x2e43c980550f16)) (q (w 0x1e0c3b587930442 0x11541158576802b 0x1a1426f87471042 0x59c33e405f8daa) (w 0xad43278251157e 0x1861ae833706f6 0xaa448f81d7157d 0x13f428a877900c2)))))) (q (q (q (q (q (w 0xfd41f887a48247 0xedc288808e8277 0x14dc1ec408f8bf6 0xbb411680610a6a) (w 0xe1c08c877906ba 0x211423987a109aa 0x1d643ad83ad0fca 0x239c09188890e4e)) (q (w 0x13443c5877303fa 0x1e24071810f08ce 0x181425980030b16 0x1c7c13b415f8bf6) (w 0x295402f88b70eb6 0x16442db85fb0a0a 0x58e04785530afe 0x8a41a4808105d9))) (q (q (w 0x5d4190871b0d82 0x12cc3c483c3091e 0x15fc2a9813b011e 0x2063c585b70b22) (w 0x17c38e87590091 0x38c23381990d56 0x1dac2fd81630102 0x15fc2a9813b011e)) (q (w 0x1aaa024c5b70b22 0xeac27f875905a2 0x154c024850d0946 0x1dac2fd815f0f1e) (w 0x1e4400980150f06 0x135442388888027 0x4a00ac4670a2a 0x272009c76b05de)))) (q (q (q (w 0x1da408b87790582 0x1c040c88a0b0df6 0x1e2c3c2850502f2 0x1dac3c180550032) (w 0x1e4c11080b90026 0x663b582ef0f22 0x1d1a024c86d0f11 0x16dc2fd860b0366)) (q (w 0x17e3c283b10b06 0x1de427e827500c1 0x1e2c27580830a2a 0x10ec0524081873e) (w 0x17ec3ff82490ada 0x1ef413f852c813b 0x38c3dd86e11042 0x1dcc04e80810f12))) (q (q (w 0x17c1908311063e 0x143428885150faa 0x20c2c1839f0762 0x17e3c1876b0f0a) (w 0x277c41b801d0ab5 0x16442a9872d0a46 0x11b400180b90f1e 0x1241e085fb0c0a)) (q (w 0x1fb438988890a22 0x763a3874d0f7a 0xad4327821d157d 0x13f4091837b09de) (w 0x22242b6834904ea 0x1eac3de89cb0a5a 0x1e2c3bc87d50dc2 0x43c233801508e2))))) (q (q (q (q (w 0xc3b9878901c6 0x181c3c783090642 0x7422b81d30c16 0x1e0c2fd86050ed6) (w 0x1e44009801900be 0xc4df8788803b 0x1f943d784570f1e 0x7423483ab0eb2)) (q (w 0x1814009876b00be 0x1dac17787910032 0x110c0c687688007 0x1543c58785113a) (w 0x1e2c3b981cf0a0a 0x1dac252805506b2 0xa62009c7830006 0x78c1bd8337045a))) (q (q (w 0x1da42da8349058e 0x1d7c4ca87e10f3e 0x1eac37a87730e02 0xc2828051096a) (w 0x1e4c2fd876b0f06 0x4e3c283b10026 0xc009812b0f15 0x130c32a40138f06)) (q (w 0x66148876b01c6 0x763c587d50195 0x4c3c4835d0032 0x1e140cb87830006) (w 0xb0c25281f08027 0x78c19b837a8033 0xc8426582368093 0x643c980490ee6)))) (q (q (q (w 0xc16182ed045a 0x1dac009835d0232 0x65c001801d0f06 0x20c2009c78306ba) (w 0x2afc02fc22d00ee 0x1e0c1ae80191262 0x2cc3c940818b1a 0xd741be83090102)) (q (w 0x2063b987830586 0x18b43c985050951 0xc3b981cf0102 0x2063b580130f06) (w 0x1e8c024805f001d 0xb0c2c6835d0102 0x4c3c18003035a 0x1e2407287728027))) (q (q (w 0x78c1e4837a80bf 0x28c40e875100be 0x4c3c482910986 0xd74001876b0586) (w 0x65c1ae801d0f06 0x262009c7830006 0x9943c786970796 0x424197840d113a)) (q (w 0x10d413e401d8762 0x14a40ae815907e6 0xc8426581810306 0x15c02d801d0f26) (w 0x1e0c00180db027a 0x141c3b581c3023a 0xc3a00ec0130ef2 0x5243c74057894a))))))) (q (q (q (q (q (q (w 0xc7c304858f0b3a 0x1c2da85b90866 0x15343f0889d0bf6 0x743b980570f26) (w 0x4743c180030586 0x1de4283876b0386 0x28c3c483b10026 0x1ebc39087010ebe)) (q (w 0x1bd4336867b0fca 0x1bdc37786f30f56 0x1de4283876b02c2 0x81a00ec7850026) (w 0x129402b88f700fa 0x15e3c187930442 0xb7c003831f0415 0x168c0438211076e))) (q (q (w 0x168c04380df0a0e 0x1e9c3dc833908a6 0x1a6c3d587bd0e1a 0x47433386650cda) (w 0x1de4283876b0386 0x4c292801d00ae 0x1dca02dc78f0006 0x1de4283876b096a)) (q (w 0x74009852500ae 0x9ac0c7405f8006 0x9143b4822703f2 0x37c09e805300b2) (w 0x17c3da80870022 0xce422984890bde 0x1dac0e1811d0f4e 0xb0c2c687790a0e)))) (q (q (q (w 0x4c29280570f06 0x74010805b0f1e 0xc7c37e40598006 0x17ec52a800711c6) (w 0x1c043af89e30b46 0x1bbc3d586f50f5e 0x474010878f00b2 0x1de4283876b0386)) (q (w 0x4c292801d00ae 0x38c01b40078006 0xc02b80070f12 0x141c3b58525023a) (w 0x1e00e80130ef2 0x17433287ab1185 0xd1405d877301b6 0x1dac0098779023a))) (q (q (w 0xb0c3c280070f16 0x183200ec0030f06 0x2534314403788ce 0xdf40298349027a) (w 0xe742d985d310a6 0x1e24010848f1452 0x4742fd8515006e 0x27642c780550f26)) (q (w 0x11742c685e90b6a 0x36c1618631003a 0xc1a287730372 0x1de4003878b0f06) (w 0x1dac177876b0026 0x118416289088007 0x4e1dd8016800f 0x3ec00bc6d90295))))) (q (q (q (q (w 0x40c26b401d80f2 0xde0f487c502aa 0x1da41d186d90ab1 0x10cc22383ad07b6) (w 0x1fc24980c5138e 0x16dc000878f0aa6 0x12cc2c780c280af 0x1da422385450b9a)) (q (w 0x1c040fa81ff0ee6 0x141402b40598e56 0x124c03f819d036e 0x1e443c180578172) (w 0x1e4c11082390006 0x7fc29980bc80b7 0xc743b4843300f2 0x1c042598a390a5e))) (q (q (w 0x1414161882f01b2 0x1de40d58773037e 0x90a02ec7850616 0x50c0a0813f0116) (w 0xdf44988019045a 0x129402e83490562 0x89a02ec7830586 0x1634122800904c2)) (q (w 0xb0c252805d00fe 0x8843c181090006 0x16e3c9805b0013 0x132c41c87b1131d) (w 0x1c2c573811480bb 0x29c22389a480bf 0x7fc3b987690996 0x67400181b703ea)))) (q (q (q (w 0x1e3c3bc85910a0e 0xc2498001006e 0x9c2c5878e8003 0x28405387690b22) (w 0x2074381820d0ea2 0x3a437881c109f2 0x43c484c308ce 0x17a013c00300fe)) (q (w 0x1dcc30285250c66 0x16c3c88239004e 0x3dc3b4407d8f06 0x1e44292863303a2) (w 0x1f43bc81f50f12 0x1e2426180270ee6 0x1e4411c807f0002 0xc02d86050f06))) (q (q (w 0x1d1c3d5805080fb 0x291a040c5051072 0x7a4040877301fe 0x49c44f40878006) (w 0x1dcc07f80870fea 0x892043c0030102 0x1dcc0438497025a 0x149400181e90102)) (q (w 0x1da403786d8810f 0x1443d587011472 0x52c3bc85070f0a 0x2d2037c1f501fe) (w 0xd243b481fb0312 0xabc28d87c1038e 0x1de4161806f0966 0x71c1d8889c80df)))))) (q (q (q (q (q (w 0x1e22045c5070886 0x1da403c806f01ae 0x1de404087730116 0x1be0018785010e) (w 0xde3c487c9006d 0x20626185c10f41 0x21e28285fb006e 0x155a045c8a90ee5)) (q (w 0x2043c440998926 0x17ec04581f50132 0x1fc04387790a0e 0x1f4001806f0782) (w 0x52a02dc05b0f06 0x1fd40a5406f859a 0x1c041a4867280fb 0xac3b48a390032))) (q (q (w 0x129418581ab0ef2 0x1e0c3c985050472 0x1e14001805b0232 0x17402f87728033) (w 0x181429286330a0a 0x227c3fa402b8f22 0x1e243b980ff0296 0xc0f484c30996)) (q (w 0x17e03c806e80bb 0x3942e487890ed2 0xb0c02487730a0a 0xbb4118822d0056) (w 0x4643c181e906ba 0x643c2800300b6 0x1ffc04280ac8057 0x76409082f70336)))) (q (q (q (w 0x1ebc3d587bd0ce6 0x131c36a85810cba 0x213438687030e02 0x28e425b851b01ce) (w 0x1e43b48443038e 0x7d407f814b00a6 0x4642fd88a90ee6 0xc06b87890a0e)) (q (w 0x1de411c85c50762 0x1e0c3c280190056 0x1ef402c401980b6 0x2e41a485b7101e) (w 0x8c40d682ed0f22 0x5440a980f3001e 0x88428287c900ea 0xf0408c87930522))) (q (q (w 0xc2015c00300fe 0x1dcc0fa814b019e 0x46400080270f12 0x6015800300fe) (w 0x1740a580cf09f1 0x9e00181e9006e 0x6b404581f5071d 0x91410680270ef2)) (q (w 0x43c882c30b1a 0x641e0807f0056 0x16c08c87830006 0x66044837e8003) (w 0x12941be861911f1 0x9e3c182c30f26 0x1da403c806d002d 0x1c243c48a3901fe))))) (q (q (q (q (w 0x1e7c3bc875f01ae 0x7ec1a4835d11f2 0x9c190877303ea 0x1e0c00182390586) (w 0x14143c280010612 0x23447c837a802f 0x12c15e4027858e 0x4b4176837b058e)) (q (w 0x88201bc1f506ba 0xc015879300ae 0x1263c88783002e 0x18cc3c181f50031) (w 0x1dcc30283090a4a 0xc00080490642 0x1e0c01580088033 0x263c98019002e))) (q (q (w 0x124c0c281390339 0xb1c01380be8057 0x71c3b4807b08c2 0x1de40158789007e) (w 0x6400b8309006e 0x24190877303ea 0x600187830002 0x2f40a5809b0599)) (q (w 0x1da421981e700f2 0xdb4002852f0536 0x141433986b50e02 0x3cc53040098f0a) (w 0x27e42b2825112ca 0x15f43c785a50362 0x8a4410868d1146 0x4b4176822d0462)))) (q (q (q (w 0x1da40f3805e802f 0x8c400b8701000a 0x4b4004834905da 0x12a43bc87890f26) (w 0x75418a843f01ca 0x8e43c285050002 0x1e8c03e40098006 0x5e07f812d03be)) (q (w 0x143b481f30039 0x1e4c184870109ee 0x1de4222802f0872 0x1c43c480ff002e) (w 0x1e1428280010762 0x1600487730006 0x69c0d28a6705b1 0x8c4009819305da))) (q (q (w 0x3cc2e4800f0f26 0x1d40ce81510ee6 0xfc3c487c9002e 0xf04282800103ba) (w 0xc096800500fe 0x1dcc07780068013 0xa4401880e50f22 0x52c0a980cf0f92)) (q (w 0x4b4004876903ce 0xc002807f0782 0x3fc241816e800f 0x1e4c3b987890f92) (w 0x724222843f007e 0xc03f80070ef2 0x600283c10002 0x16287815d0955)))))))) (q (q (q (q (q (q (w 0x7ac57782230339 0xd3c1cb40078922 0x1e0c3c287910d6a 0x1e2c003877902ee) (w 0x1e4408d80030002 0x1c3bc8773062a 0xc3c481770f06 0x1e4a004c0010f16)) (q (w 0x243b440139236 0x1e24248819d0402 0x26000878b0006 0x3cc034892f0025) (w 0xc540de80090fea 0x1e0c24887910ee6 0x1e24003877902ee 0x2600180010f16))) (q (q (w 0x8940ce81290fe9 0x1e24248800903ee 0x2600180010f16 0x18447385390449) (w 0x20c06884fd0ee6 0x4b4176822d0bf6 0x80c06b877906ba 0x1e4400180010f16)) (q (w 0x4e00482910f0a 0x1e0c18b84670959 0x5e00482910026 0x1da42db839710e9) (w 0x90411e857d056e 0x21e422c4019842e 0x2a5c00c878f12a2 0x97411882ed0692)))) (q (q (q (w 0xa4418b814b15ae 0x65c000878b03ee 0x24200cc003025a 0x89400c87f5028e) (w 0x43c581f7025a 0x11bc3bc40198006 0x1e0c00b87730032 0x1e443c280090026)) (q (w 0xa940db81708013 0x12540ce82010ed2 0x5dc0038783062a 0x6d43b9807f0f22) (w 0xc000878b0012 0x145405487468027 0x1e241488791003e 0x1de40da87730026))) (q (q (w 0x43c58495076a 0x5e001800900fe 0x18ec00cc00d0ef1 0x6d43b9849500fe) (w 0xc000878b0012 0x4c3c480170f06 0x20ac06b80d48013 0x80c0bb86310f12)) (q (w 0x24000878b0006 0x162402683a88027 0xbb41218a17041e 0x62c0a882cd0462) (w 0x12440ce81f7000e 0x4404a86f6802f 0x5c08c86d900a2 0x1ad41b6829b0542))))) (q (q (q (q (w 0x241a785150ce6 0x1da40db80070ef2 0x7dc3b983150402 0x43c58491033a) (w 0x1e1400987830006 0x8f40f282428023 0x241b2891b0536 0x8c417687790f06)) (q (w 0x1c0c58151059a 0x7dc3b98315036e 0x43c58491033a 0x5e00987830006) (w 0x134c15086810375 0x1454485891b0ec2 0x5c08c834f126e 0x1dcc18a80110f26))) (q (q (w 0x6dc10081f70ed2 0x1e140098783033a 0x1e2c00387790922 0x1ffa008c0030002) (w 0xa84340809705fe 0x1d6425f84d3053a 0x242c2fd891b0ec2 0xc5c0e2834f126e)) (q (w 0x1e4c0ab81f70ee6 0x1da449780cd029e 0x1fd403c80f30252 0x124400387790022) (w 0x1e0c00180010f16 0x1e3a003c7850026 0x8f41068217139a 0x8c41768a970572)))) (q (q (q (w 0x2b5c3b9814b04ba 0xb8406887790766 0x4c3c180010bf6 0x1c3c4829108ce) (w 0x1e1400180090762 0x4c3c1800306ee 0x1c3c4829108ce 0x97406640118f0a)) (q (w 0x3443bc877302ca 0x4c3c185fb05c2 0x1c3c4829108ce 0x1fd409483b100ce) (w 0x1e3c280030022 0x4c41768365044d 0x1e2401082cd0462 0x1de40da8773001a))) (q (q (w 0x5440f787830c76 0x1fc24a8a0f004a 0x1634000878b0006 0x1e22008c009000e) (w 0x4436c83a3001a 0x1dcc3bc81ef0f06 0x16340da863b141e 0x24003849500fe)) (q (w 0x6000878b0006 0x1e0a001c4e90441 0x147a003c79300aa 0x6bc2ee400980ee) (w 0x158434b4011806a 0x75419788ef0a02 0x90440882428027 0x12fc002401785da)))))) (q (q (q (q (q (w 0x4027400588d2 0x9040ca8044803b 0x8f200fc231047e 0x5142ba80450552) (w 0x411886590436 0x40d0876a8043 0x5ac50288b4804b 0xd240ca80630ed2)) (q (w 0x15f42c4879102e6 0x74184800f003e 0xb8c011821b0cb2 0x1943c283b1004a) (w 0x7400740258002 0x1e0c171821b0042 0x17e200ec001004a 0xc642b8834d05f2))) (q (q (w 0x1fbc51880d301c2 0x1414064851b00e2 0x423381db0bf6 0x96000833c8043) (w 0xba2013c00105c9 0x4173402b8002 0xc60008330805f 0x3e201ac0010215)) (q (w 0x408640378002 0x11600082f2807f 0xcd2024c00105e1 0x42f0404b8002) (w 0x13e00087fc809b 0x15d202ac0010655 0x42f340578002 0x16e000826880b3)))) (q (q (q (w 0x11da02ec0010be1 0x4300405f8002 0x19600082f880c3 0x1362034c0010c35) (w 0x4313406d8002 0x1c6000864280df 0x192203ac0010c89 0x432540778002)) (q (w 0x1ee000812480f3 0x196a03ec0010125 0x428940818002 0x21600083328107) (w 0x1462043c0010cd1 0x426d40898002 0x23600080f48117 0x412049c00101f9))) (q (q (w 0x415940958002 0x266000817a812f 0x86a04dc001016d 0x4005409d8002) (w 0x28600082188017 0x1882011c0010045 0x410a40a38002 0x29e00080b0814b)) (q (w 0x17f2054c0010cb1 0x432f40ad8002 0x11e00080468163 0x1de2000c00102fd) (w 0x1e4a059c76b0c7e 0x2de00e80b58442 0x27403b80a7001d 0x7600e8788814f))))) (q (q (q (w 0x2b4037808d001d 0x2f61fb8772811b 0x119c2c4801f011a 0x33c054809d0f22) (w 0x7e00e80b7015a 0xb0c02b822d047d 0x2a404e85890f06 0x8f200fc791003e)) (q (w 0x19c1188173032a 0xc2404e8077014e 0x1de011801f0152 0x15404c836302e5) (w 0x543b9877900de 0xc24056809d0226 0x74011801f0152 0x7e03b876b016e))) (q (q (w 0x25c3b580ed0ee5 0x2a418487830016 0x2f200ec01d003e 0x2f200fc0cf0126) (w 0x1b4007406f95ea 0xfc007406d810e 0x2840154037806e 0x1b201fc03f0057)) (w 0x1de116823100ba 0x21e0238a9705da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14295441541),(1,16980386013),(2,1878069770197393437),(3,15100510272),(4,13490077833),(5,1581209),(6,46733606510621),(8,139102448779328),(9,14943448020104784650269),(10,563012081532788761),(11,1044926383686598792),(12,86867123380253),(13,65588837855028955102822424),(14,229),(15,5645374791624782659649),(16,4612122918174482505753),(17,532513),(18,12684992669),(19,1540260),(20,108313439338637),(21,1212549),(22,567611759503729303636746327263151112175660),(23,1540244),(24,12953559213),(26,14295474325),(27,14295408774),(28,508962289538809894),(29,207187024543866884),(30,63639325879209188550503830646048661553),(31,1745029),(32,319787462467878951),(33,7674638256168252833927),(34,2555928),(35,2072749),(36,2555968),(37,16980123837),(38,120960776315033),(39,10268876884),(40,188029910892566),(42,12685000861),(43,12953559214),(44,1417364),(45,1135012672032702612),(46,16980091054),(47,126037453139026699012972612),(48,1026939476592099475),(49,96768030285959),(50,283754817158217746),(52,14295613597),(54,14295728262),(55,5756068766865922080833),(56,117108324352147),(58,140754468642973),(59,16980287655),(60,16979828889),(61,864796143493808276),(62,140754468700334),(64,16980287645),(65,120960776315027),(66,117111142793309),(67,139102516404374),(68,14295769245),(69,123709756711065),(71,68727060865103),(72,87421711712403),(74,14295441557),(75,12953559197),(76,10537312390),(77,15385147569556373020745),(79,4612194980714980540447),(81,123709823819929),(82,1417381),(87,36875705765372818387845142),(88,14295728281),(89,123708547252248),(90,1736828),(92,14295113833),(93,1085491218207867025),(98,4169419077553345921056),(99,1878091761906974821),(100,53332018462740),(108,436899745550827542),(110,37783433354946641343520793),(117,4612068841440090988564),(120,1585320401457291296),(123,140750441652369),(128,436900846605959188),(131,53332018454553),(136,33551012250551835888664620),(143,508963939276300367),(149,132506252222623),(151,1044945626281066649),(153,11208376452),(166,1612345847981924422),(176,1540341030031974425),(182,623979815212817127169307402387),(188,227056735289438),(195,554662426678370931948009996436),(212,227059285655617),(214,132504641609863),(218,123708548292761),(240,8892303538159263228057),(258,72846082639502609317249158),(271,495219540881017904787125174297),(272,2072788),(281,14966956190),(299,14020088513049668231213),(300,227053513465878),(306,436899193781723158),(317,86441664311034065799340054),(321,13209192872247667769350),(326,61146779990769587233074341389279821870),(328,1015893),(351,5192920853160968408155732638793927),(368,562995038096203807),(384,4612235510914549817373),(418,132506252222621),(431,106115691282591),(441,436893148682379286),(452,4169419075902467743775),(458,57181181960214),(463,7584096329),(467,123323420617480157859676189),(481,29017651170518961356374044),(511,126035128835749417312296977),(525,210014304739359),(535,1135037413527888044),(548,562995037760380953),(549,99135754586070623149301765),(552,188022796787719),(570,111225344864161882050142253),(582,3579091739246858600470),(606,108504929688083999253274629),(639,563012082607046716),(653,563003285909766176),(662,210015110438974),(672,851249055560073248),(689,563012082606784560),(697,1540282754305089561),(713,34156176249234388490338350),(739,106114013454471),(797,1013428674085724296),(798,869298093987987615),(800,218254266122244),(806,15385147558010427047996),(825,227055459967038),(829,3547421),(831,79171347030041),(832,3547423),(834,3252519),(836,3350823),(837,216060075294796),(850,3252537),(852,3350841),(853,1878068121400131634),(863,3547457),(864,563012082606784572),(876,10268893316),(879,127555161096327),(881,3481969),(898,309521885785499995704404811836),(911,3449191),(912,3481959),(930,1837530776884428881),(975,210015110283326),(977,117108659953811),(986,37783433323428041827393568),(996,119307279958088),(997,119302649348120),(1004,4501501003276764282912),(1009,2941271),(1015,4612122919274463871008),(1031,210014304976958),(1043,217709678379084),(1058,3449175),(1061,3449161),(1115,4612194984565888761904),(1126,210014909112414),(1128,23576857594774246954082331),(1143,1585320401255530525),(1146,140754468438109),(1157,563000535318757407),(1164,77681785940487368946647176),(1165,4611978785391737307167),(1179,210015110045727),(1186,196820165501001),(1205,132505782591689),(1206,8412688192242478907524),(1225,37783433354953239218593817),(1233,3579091739247663906838),(1242,37782510954696407897079830),(1249,846779399948726307641601761284),(1288,1139534415078695060),(1299,1783494178157273166),(1302,4612172460519766794272),(1304,4612181467719021535264),(1310,454915244310183958),(1334,188021387501587),(1337,77380144799411771899814089),(1355,12819202207),(1356,13209192872247869095942),(1363,12751986823),(1374,87421309042820),(1375,10671546500),(1383,11745353878),(1392,1139543209829449916),(1402,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2b8202fc30900bd 0x294013408d8096 0x24e025808d06be 0x193204ec31b0e09) (w 0x124c026405f80be 0xf8415f83ec809b 0x163403f81e112d6 0x4c35340a1803a)) (q (w 0x1f2433980450e02 0x21c3bc8187069e 0x1e400087730db2 0x1e0c3b58789009e) (w 0x13e28287930522 0x25b2053c58d025d 0xbb405383490036 0x4282822d055a))) (q (q (w 0x4ca00dc01d012a 0x1ec18182ed00e2 0x1b6400d825100d2 0x25400080b100b2) (w 0x167403286aa8003 0x268c06087030b7e 0x3c45188a2d0fde 0x1e2423384c30192)) (q (w 0x17ec28285530002 0x1e0c011878f0ed6 0x60278791003a 0x187403585d70485) (w 0x163402e807d00da 0x1ac309806c8037 0xa5412185e50bd2 0x13e2c6801b055a)))) (q (q (q (w 0xa410f82c50085 0x11ec1d88581001e 0x13c24e878500c2 0x2043c7813705da) (w 0x740238221007e 0xdcc06c84330966 0x1de41048349023a 0x4dc282808705da)) (q (w 0x1dc040878303b6 0xf5c24040298442 0x1ac00480370106 0x163400d82ad0486) (w 0x1c8401982828037 0x4c37981350d0e 0x14403083b10b02 0x12cc00d849d0f0a))) (q (q (w 0x6a455f87010a56 0x14142a980290232 0x1e0c0ed878f026e 0x1dc0408773007e) (w 0x1e443c9801d0442 0xf5c04240138002 0x1634121806b08fa 0xa625982ad045a)) (q (w 0x12cc014849d08f9 0x1a401783090a36 0x130c0104029806a 0xc043b980290f12) (w 0x17ec3c8878303b6 0x141400081370026 0x47447a80d88003 0x24c0e783490ef2))))) (q (q (q (q (w 0x1e443b9862d011a 0x1dac3c9804b0102 0x442009c0010016 0x1f6424682f50646) (w 0x9944da87b50fde 0x17ec28281cf0996 0xa6005876a8043 0x73c265854100d9)) (q (w 0x1e440448773035a 0xd2455340438052 0xfc3f78779001e 0x840e784cb023a) (w 0x184044878f0ee6 0x14140148043093a 0x7400980010016 0x2bd40e781008027))) (q (q (w 0xb0c31e40218ee6 0x1de4010809703c6 0xa43c88789020e 0x400585050026) (w 0x61c1cf87ca8003 0x25403c86d9010e 0xa44000876b0f26 0x743c74013807e)) (q (w 0x1d6c42284508043 0x10e01c880f0456 0x10c1a5836b0519 0x1a24259807d04ea) (w 0x1cac1d388ef0a56 0x16dc0bc811f0e02 0x1dcc01185050afe 0x18e4009879300ea)))) (q (q (q (w 0x1e0c01080010b8a 0x13fa009c2910f12 0x1dcc01a802f0612 0x141401087830602) (w 0x10e00985fb0002 0x1e0c3c480231459 0x10c28280210b22 0x1d12009c0010026)) (q (w 0x99406280490d52 0x1dc2e38779023a 0x2040368773039e 0x1dac01087930096) (w 0x2c1b380010a0a 0x264c3b940438026 0xa401085910112 0x17ec00980010a0a))) (q (q (w 0x11e05a80438086 0x1dcc51680f70cfd 0x842c889930f12 0x18142e285050c66) (w 0x10c02380290bf6 0x63c580010026 0x1a43d18abd159d 0x15c0364013807e)) (q (w 0x11e01b8a108087 0x1dcc0da85810f09 0x840008779001a 0x363b5800b0f06) (w 0x6a025c4d10139 0x18ac03e8047045e 0x11e55f80868037 0xc6c01780350ee5)))))) (q (q (q (q (q (w 0x1ac00b40358612 0x5b403840178462 0x1b401b800f00b2 0x2640174037807e) (w 0xac55f402f954e 0xbc04c8055159e 0x94013402b954e 0x960158a97014a)) (q (w 0x10bc2d9823314e5 0x422e858d0bd6 0xc4036402f803a 0x4ac31881ad005e) (w 0x2a62017c2c30002 0xc0264031897a 0x282027c76b0f26 0x146247876b0116))) (q (q (w 0x25403f89190099 0x1814028876b091e 0x12c3b9404d809e 0x254248896c8097) (w 0x7401f804d0ed6 0x6e001801a809b 0x4c55f8017006d 0x2436f4017807e)) (q (w 0x12cc14d8083040a 0x5c3bc890b1236 0x123c00d8793006a 0x401183670b1a) (w 0x68c0ac803a8013 0x112c37b8681033e 0x16041d88161147a 0x964363811d0f0a)))) (q (q (q (w 0x9d428a811d069e 0x11c03e87730ef2 0x84315800300ea 0x134004803f0046) (w 0x23441e140038002 0x9ec2b9859b075e 0x95c34088450c12 0x1d843ad84690e8e)) (q (w 0x964485891b015e 0x4741a789370892 0x17ec00085250a2a 0x5344e140178042) (w 0x1b1c422871f0896 0x16043cf86730eb6 0x190200dc3b10042 0xc62c086850062))) (q (q (w 0x12fc26988270035 0x60c05583d08037 0x1afc33d884b06da 0xee30587530e9a) (w 0xc454c87e314d9 0x1da401d801b0d0a 0x33c11e806300a6 0x16041d880a50572)) (q (w 0x2a9c1a48a9700b6 0x1dcc01b80330462 0x5c3bc8013157e 0xc3c985fb006a) (w 0xfc02680090f0a 0xd9c000802108da 0x643c440038046 0x125403f87730c76))))) (q (q (q (q (w 0x1dac0018001036a 0xebc513805e8013 0x3449b82e10eb2 0x119c010838d0ef2) (w 0x3c048804a801b 0x7ac0a5807300ce 0x119c00f800d025a 0x1e1402287890d4a)) (q (w 0x1dac00480b50bf6 0x2600180010042 0x1bc22480250ef1 0x4dc3c4829108ce) (w 0x1e0a001c0030012 0x3600180098052 0x1bbc00283ff0d15 0x154c2c08161072a))) (q (q (w 0x1e1428a811d0ed2 0x1a8c3b987790176 0xd1409582c3005e 0x181400687830092) (w 0xc0008021000e 0x1de457a80ea800b 0x4ac3b980090f12 0x1e0c3c9800b068a)) (q (w 0x429280050022 0x2001c7910006 0x11d402040058146 0x5740ad82810b26) (w 0x1a04371819f0346 0xe43b0875d076e 0x2e42db841b0712 0x1dcc011878f0006)))) (q (q (q (w 0x1c1a785150102 0x13a4002876b023a 0x1e2401f80470ef2 0x7400087930522) (w 0x2a9c1a486c0800b 0x1de40098abf006e 0xc1b38035013e 0xfc00286050f1e)) (q (w 0x31c0134007803a 0x13fc46683090eb2 0xc00285910bf6 0x10a005c01d0f1e) (w 0xd7455f8aa7159e 0x1e0c00585150ef2 0x22003c03f000e 0x13fc46688b7007a))) (q (q (w 0x16442fd8515002a 0x1e3c2bf8005011e 0xb2004c01d0006 0x1e0c1298759053e) (w 0x2a5c29686c10ac6 0x1dcc015834906ba 0x243bc80b301ba 0x17ec000808f0afe)) (q (w 0x1e3c00180050b22 0x74003878908ce 0x26c38e89448003 0x1c3c480010f0a) (w 0x7400180050f1e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h60 h64 h91 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2695201 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z821,(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z189,(R u21 Z1141 21),(R (R Z2168 u105 105) u122 122),Z3467⟩,⟨Z499,(R u85 Z1475 85),(R u63 Z2385 63),Z3758⟩,⟨Z694,Z1656,(R u51 Z2650 51),Z4068⟩⟩,⟨⟨(R u65 Z63 65),Z927,(R u101 Z1985 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z344,Z1196,(R u37 Z2278 37),Z3570⟩,⟨(R u43 Z525 43),Z1519,(R (R Z2433 u107 107) u127 127),Z3789⟩,⟨Z748,Z1752,(R Z2777 u53 53),Z748⟩⟩,⟨⟨(R u1 Z104 1),(R (R u84 Z1039 84) u92 92),Z2028,Z3321⟩,⟨(R u1 Z408 1),(R u84 Z1225 84),Z2340,Z3620⟩,⟨Z596,Z1545,Z2478,Z3861⟩,⟨Z783,Z1818,Z2842,Z783⟩⟩,⟨⟨Z172,(R u85 Z1103 85),Z2056,Z3412⟩,⟨Z474,Z1331,Z2361,Z3707⟩,⟨(R Z643 u5 5),(R u91 Z1591 91),Z2583,Z3886⟩,⟨Z805,Z1869,Z2906,Z805⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z826,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z284,(R u21 Z1145 21),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3506⟩,⟨Z503,Z1500,(R u63 Z2390 63),Z3762⟩,⟨Z717,Z1723,(R u84 Z2686 84),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z68 65),Z936,(R u101 Z1995 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z353,(R u84 Z1213 84),(R u37 Z2296 37),Z3587⟩,⟨(R u91 Z541 91),Z1530,(R Z2457 u44 44),Z3823⟩,⟨Z761,(R Z1761 u97 97),Z2794,Z761⟩⟩,⟨⟨(R u65 Z118 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2034,Z3327⟩,⟨(R u65 Z437 65),(R u57 Z1242 57),Z2344,Z3653⟩,⟨Z609,Z1553,Z2483,Z3874⟩,⟨Z787,Z1831,Z2869,Z787⟩⟩,⟨⟨Z176,(R u85 Z1107 85),(R u57 (R u43 Z2076 43) 57),Z3434⟩,⟨Z478,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2367,Z3713⟩,⟨Z648,Z1609,(R Z2590 u113 113),(R (R Z3915 u60 60) u124 124)⟩,⟨Z809,(R u101 Z1891 101),Z2910,Z809⟩⟩⟩,⟨⟨⟨Z35,Z903,(R u101 Z1940 101),Z3198⟩,⟨(R Z298 u69 69),(R u85 Z1167 85),Z2262,Z3546⟩,⟨Z507,Z1507,(R u63 (R u43 Z2399 43) 63),Z3776⟩,⟨Z721,Z1728,Z2764,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z87,(R u91 (R u84 Z970 84) 91),(R u101 Z2000 101),Z3310⟩,⟨Z391,Z1217,(R (R Z2325 u105 105) u125 125),Z3611⟩,⟨(R u91 Z550 91),Z1537,(R (R Z2461 u44 44) u64 64),Z3829⟩,⟨Z773,(R u51 (R u43 Z1773 43) 51),(R Z2803 u117 117),Z773⟩⟩,⟨⟨Z139,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2045,Z3337⟩,⟨Z462,(R u28 Z1289 28),Z2348,Z3661⟩,⟨(R Z615 u92 92),(R u63 Z1569 63),Z2487,Z3878⟩,⟨Z791,(R Z1843 u44 44),(R Z2883 u64 64),Z791⟩⟩,⟨⟨Z180,(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3447⟩,⟨Z488,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u60 60),Z2371,Z3719⟩,⟨(R Z668 u69 69),Z1640,(R u51 Z2606 51),Z3952⟩,⟨Z813,(R u37 Z1907 37),(R u57 Z2925 57),Z813⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u84 Z923 84),(R u37 Z1961 37),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z323 u5 5),Z1180,(R (R Z2272 u107 107) u124 124),Z3563⟩,⟨Z512,Z1515,Z2412,Z3783⟩,⟨Z731,(R Z1735 u33 33),Z2768,Z731⟩⟩,⟨⟨(R u1 Z99 1),(R u84 Z1027 84),Z2022,(R (R Z3315 u124 124) u127 127)⟩,⟨Z402,(R u84 Z1221 84),Z2333,Z3616⟩,⟨Z566,Z1541,Z2473,Z3835⟩,⟨Z778,(R u51 (R u43 Z1785 43) 51),(R u63 Z2814 63),Z778⟩⟩,⟨⟨Z152,(R u21 Z1080 21),Z2050,Z3388⟩,⟨Z469,(R u28 Z1300 28),Z2354,Z3668⟩,⟨Z619,Z1582,(R Z2562 u58 58),Z3882⟩,⟨Z795,Z1865,Z2901,Z795⟩⟩,⟨⟨(R u84 Z184 84),(R u21 Z1131 21),Z2156,Z3454⟩,⟨Z495,(R u21 Z1458 21),Z2375,Z3735⟩,⟨Z681,Z1648,(R (R u51 Z2618 51) u59 59),(R (R Z3978 u60 60) u124 124)⟩,⟨Z817,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z822,(R u101 Z1933 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z258,(R u21 Z1142 21),(R Z2169 u122 122),Z3491⟩,⟨Z500,(R u85 Z1481 85),(R u43 Z2387 43),Z3759⟩,⟨Z697,(R Z1657 u92 92),(R u51 Z2653 51),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z64 65),Z928,(R u101 Z1986 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z346,Z1197,(R u37 Z2281 37),Z3582⟩,⟨(R u43 Z530 43),Z1520,(R (R Z2434 u107 107) u127 127),Z3791⟩,⟨Z749,Z1753,(R Z2778 u53 53),Z749⟩⟩,⟨⟨(R u65 Z115 65),(R (R u84 Z1040 84) u92 92),Z2029,Z3322⟩,⟨(R u1 Z411 1),(R u84 Z1226 84),Z2341,Z3632⟩,⟨Z598,Z1546,Z2480,Z3866⟩,⟨Z784,Z1819,(R (R (R Z2858 u115 115) u117 117) u127 127),Z784⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1104 85),Z2057,Z3424⟩,⟨Z475,(R (R Z1335 u89 89) u92 92),Z2362,Z3708⟩,⟨(R Z644 u5 5),(R u91 Z1596 91),Z2586,Z3896⟩,⟨Z806,Z1870,Z2907,Z806⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z827,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z285,(R u85 Z1156 85),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3519⟩,⟨Z504,Z1501,(R u63 Z2392 63),Z3763⟩,⟨Z718,Z1724,(R u84 Z2689 84),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z957 u17 17) u20 20) u27 27),(R u101 Z1996 101),Z3304⟩,⟨Z369,(R u84 Z1214 84),Z2299,Z3591⟩,⟨Z543,Z1532,(R (R Z2458 u44 44) u64 64),Z3826⟩,⟨Z762,(R Z1763 u97 97),Z2796,Z762⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1060 85),Z2042,Z3328⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),Z2345,Z3654⟩,⟨(R Z612 u92 92),(R u63 Z1557 63),Z2484,Z3875⟩,⟨Z788,Z1837,Z2875,Z788⟩⟩,⟨⟨(R u84 Z177 84),(R u85 Z1108 85),(R u57 (R u43 Z2080 43) 57),Z3436⟩,⟨Z479,(R u123 (R u91 Z1385 91) 123),Z2368,Z3715⟩,⟨Z650,(R u28 Z1611 28),(R (R Z2591 u113 113) u122 122),(R (R Z3937 u60 60) u124 124)⟩,⟨Z810,(R u101 Z1895 101),Z2911,Z810⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z906 u17 17) u20 20),(R u101 Z1941 101),Z3199⟩,⟨Z305,(R u85 Z1169 85),Z2264,Z3547⟩,⟨Z508,Z1511,(R u43 Z2400 43),Z3778⟩,⟨Z722,Z1729,Z2765,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R u84 Z1016 84),Z2011,(R (R Z3311 u124 124) u127 127)⟩,⟨Z399,Z1218,Z2329,Z3613⟩,⟨(R u91 Z555 91),Z1538,Z2464,Z3830⟩,⟨Z774,(R u43 Z1774 43),(R Z2804 u117 117),Z774⟩⟩,⟨⟨Z141,Z1076,Z2046,Z3339⟩,⟨Z463,(R u28 Z1290 28),Z2349,Z3663⟩,⟨(R Z616 u92 92),(R u63 Z1573 63),(R u57 (R u51 Z2490 51) 57),Z3879⟩,⟨Z792,(R Z1844 u44 44),(R Z2884 u64 64),Z792⟩⟩,⟨⟨(R u84 Z181 84),(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3449⟩,⟨Z489,(R (R u28 (R (R Z1418 u20 20) u27 27) 28) u60 60),Z2372,Z3721⟩,⟨(R Z669 u69 69),Z1641,(R u51 Z2613 51),(R (R Z3958 u60 60) u124 124)⟩,⟨Z814,(R u37 Z1909 37),(R u57 Z2926 57),Z814⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u84 Z924 84),(R u37 Z1962 37),(R (R Z3207 u122 122) u125 125)⟩,⟨Z331,Z1182,(R (R Z2273 u107 107) u124 124),Z3564⟩,⟨(R u43 Z516 43),Z1516,Z2417,Z3784⟩,⟨Z741,(R Z1737 u33 33),Z2770,Z741⟩⟩,⟨⟨(R u1 Z100 1),(R u84 Z1031 84),Z2023,Z3317⟩,⟨Z403,Z1222,Z2335,Z3617⟩,⟨(R u28 Z571 28),Z1542,Z2474,Z3837⟩,⟨Z779,Z1798,(R u63 Z2815 63),Z779⟩⟩,⟨⟨Z156,(R u21 Z1081 21),Z2052,Z3395⟩,⟨Z471,(R u28 Z1302 28),Z2356,Z3670⟩,⟨Z621,(R u91 Z1584 91),(R Z2563 u58 58),Z3883⟩,⟨Z796,Z1866,Z2902,Z796⟩⟩,⟨⟨Z185,(R u21 Z1132 21),(R (R Z2164 u105 105) u122 122),Z3458⟩,⟨Z496,(R u21 Z1462 21),Z2379,Z3742⟩,⟨Z683,(R Z1653 u92 92),(R (R u51 Z2619 51) u59 59),Z3979⟩,⟨Z818,(R u37 Z1914 37),(R u63 (R u57 Z3106 57) 63),Z818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z823,(R u101 Z1934 101),Z3158⟩,⟨Z259,(R u21 Z1143 21),(R u43 Z2188 43),Z3501⟩,⟨Z501,(R u85 Z1487 85),(R u63 (R u43 Z2388 43) 63),Z3760⟩,⟨Z702,(R Z1658 u92 92),Z2659,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z65 65),Z929,(R u101 Z1987 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R Z349 u69 69),Z1202,(R u37 Z2285 37),Z3583⟩,⟨(R Z533 u27 27),Z1527,Z2435,Z3811⟩,⟨Z753,Z1754,Z2790,Z753⟩⟩,⟨⟨(R u65 Z116 65),(R (R u84 Z1041 84) u92 92),Z2030,Z3323⟩,⟨Z429,(R u84 Z1227 84),Z2342,Z3635⟩,⟨Z604,Z1547,Z2481,Z3868⟩,⟨Z785,Z1825,Z2859,Z785⟩⟩,⟨⟨Z174,(R u85 Z1105 85),Z2061,Z3432⟩,⟨Z476,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2365,Z3710⟩,⟨Z645,(R Z1603 u127 127),(R (R Z2588 u113 113) u122 122),Z3897⟩,⟨Z807,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2908,Z807⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z883,(R u101 Z1938 101),(R Z3183 u58 58)⟩,⟨Z287,(R u85 Z1157 85),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3521⟩,⟨Z505,Z1504,(R u63 (R u43 Z2394 43) 63),Z3764⟩,⟨Z719,Z1726,(R u84 Z2692 84),Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u84 Z967 84) 91),(R u101 Z1997 101),Z3305⟩,⟨Z375,(R u84 Z1215 84),(R u101 Z2304 101),Z3608⟩,⟨(R u91 Z544 91),Z1533,(R Z2459 u64 64),Z3827⟩,⟨Z771,Z1765,Z2797,Z771⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1062 85),Z2043,Z3331⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1256 u17 17) u27 27),Z2346,Z3656⟩,⟨Z613,(R u63 Z1562 63),Z2485,Z3876⟩,⟨Z789,(R Z1839 u44 44),(R Z2880 u64 64),Z789⟩⟩,⟨⟨Z178,(R u85 Z1109 85),Z2117,Z3439⟩,⟨Z480,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2369,Z3716⟩,⟨Z656,(R Z1630 u64 64),(R u51 Z2601 51),Z3940⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z920 84),Z1957,Z3204⟩,⟨Z308,(R u85 Z1170 85),Z2267,Z3557⟩,⟨Z510,Z1512,(R u63 (R u43 Z2401 43) 63),Z3780⟩,⟨Z723,Z1732,Z2766,Z723⟩⟩,⟨⟨(R u1 Z89 1),(R u84 Z1018 84),Z2016,(R (R Z3312 u124 124) u127 127)⟩,⟨Z400,(R u84 Z1219 84),Z2330,Z3614⟩,⟨(R Z560 u107 107),Z1539,Z2467,Z3832⟩,⟨Z775,(R u51 Z1775 51),Z2806,Z775⟩⟩,⟨⟨Z146,(R u21 Z1077 21),Z2048,Z3341⟩,⟨Z465,Z1294,Z2351,Z3665⟩,⟨(R Z617 u92 92),(R Z1574 u27 27),Z2541,Z3880⟩,⟨Z793,Z1852,(R Z2885 u64 64),Z793⟩⟩,⟨⟨Z182,Z1129,(R Z2142 u58 58),Z3451⟩,⟨Z491,(R u21 Z1449 21),Z2373,Z3722⟩,⟨Z671,Z1646,(R (R u51 Z2615 51) u59 59),Z3964⟩,⟨Z815,(R u37 Z1910 37),(R u57 Z2927 57),Z815⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z925 84),(R u37 Z1970 37),(R (R Z3209 u122 122) u125 125)⟩,⟨Z334,Z1190,(R (R Z2274 u107 107) u124 124),Z3566⟩,⟨(R u43 Z519 43),Z1517,(R (R Z2429 u107 107) u127 127),Z3786⟩,⟨Z746,Z1749,Z2771,Z746⟩⟩,⟨⟨(R u1 Z102 1),(R (R u84 Z1036 84) u92 92),Z2024,Z3318⟩,⟨Z404,Z1223,Z2336,Z3618⟩,⟨(R Z587 u44 44),Z1543,Z2475,Z3840⟩,⟨Z780,(R (R (R Z1812 u97 97) u107 107) u115 115),(R u63 (R u51 Z2823 51) 63),Z780⟩⟩,⟨⟨Z159,(R u21 Z1082 21),Z2054,Z3399⟩,⟨Z472,Z1305,Z2358,Z3672⟩,⟨Z622,(R u91 Z1585 91),(R Z2565 u58 58),Z3884⟩,⟨Z797,Z1867,Z2903,Z797⟩⟩,⟨⟨(R u84 Z186 84),(R u21 Z1133 21),(R (R Z2166 u105 105) u122 122),Z3460⟩,⟨Z497,(R u21 Z1467 21),Z2382,Z3746⟩,⟨Z692,(R Z1654 u92 92),Z2647,Z4041⟩,⟨Z819,(R u37 Z1915 37),(R u57 Z3111 57),Z819⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z825,(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z262,(R u21 Z1144 21),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3505⟩,⟨Z502,(R (R Z1496 u89 89) u125 125),(R u43 Z2389 43),Z3761⟩,⟨Z715,Z1712,Z2685,Z4115⟩⟩,⟨⟨(R u65 Z66 65),(R Z934 u81 81),(R u101 Z1988 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z352 u69 69),(R Z1205 u20 20),(R u37 Z2291 37),Z3586⟩,⟨Z539,Z1529,(R (R Z2456 u44 44) u64 64),Z3816⟩,⟨Z760,Z1755,Z2793,Z760⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1046 21),Z2031,Z3325⟩,⟨(R u65 Z434 65),Z1228,Z2343,Z3652⟩,⟨Z606,Z1550,Z2482,Z3873⟩,⟨Z786,Z1830,Z2862,Z786⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1106 85),(R u57 (R u43 Z2067 43) 57),Z3433⟩,⟨Z477,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2366,Z3712⟩,⟨Z647,Z1606,(R (R Z2589 u113 113) u122 122),Z3909⟩,⟨Z808,(R u101 Z1889 101),Z2909,Z808⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z901,(R u101 Z1939 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z288,(R u85 Z1166 85),Z2260,Z3524⟩,⟨Z506,Z1506,(R u43 Z2395 43),Z3775⟩,⟨Z720,Z1727,Z2753,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z968 84),(R u101 Z1999 101),Z3306⟩,⟨Z379,Z1216,(R u101 Z2311 101),Z3609⟩,⟨(R u91 Z546 91),Z1536,(R (R Z2460 u44 44) u64 64),Z3828⟩,⟨Z772,(R u43 Z1770 43),(R Z2802 u117 117),Z772⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),Z2044,Z3333⟩,⟨Z459,Z1288,Z2347,Z3658⟩,⟨(R Z614 u92 92),(R u63 Z1563 63),Z2486,Z3877⟩,⟨Z790,(R Z1842 u44 44),(R Z2881 u64 64),Z790⟩⟩,⟨⟨(R u84 Z179 84),(R u85 Z1110 85),(R (R Z2138 u44 44) u58 58),Z3446⟩,⟨Z486,(R u28 Z1406 28),Z2370,Z3718⟩,⟨Z657,Z1635,(R u51 Z2604 51),Z3944⟩,⟨Z812,(R u37 Z1906 37),(R u57 Z2924 57),Z812⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z922 84),(R u37 Z1959 37),(R (R Z3205 u122 122) u125 125)⟩,⟨Z309,(R u85 Z1171 85),(R (R Z2270 u107 107) u124 124),Z3560⟩,⟨Z511,Z1513,(R u63 Z2402 63),Z3782⟩,⟨Z724,(R Z1734 u33 33),Z2767,Z724⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1022 84),Z2019,(R (R Z3313 u124 124) u127 127)⟩,⟨Z401,(R u84 Z1220 84),Z2332,Z3615⟩,⟨Z565,Z1540,Z2469,Z3833⟩,⟨Z777,(R u51 (R u43 Z1782 43) 51),(R u63 (R u51 Z2811 51) 63),Z777⟩⟩,⟨⟨Z150,(R u21 Z1078 21),Z2049,Z3353⟩,⟨Z466,Z1296,Z2353,Z3666⟩,⟨Z618,(R u91 Z1580 91),Z2553,Z3881⟩,⟨Z794,Z1859,Z2900,Z794⟩⟩,⟨⟨(R u84 Z183 84),(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),Z3452⟩,⟨Z492,(R u21 Z1452 21),Z2374,Z3724⟩,⟨Z678,Z1647,(R (R u51 Z2616 51) u59 59),Z3972⟩,⟨Z816,(R u37 Z1911 37),(R u57 Z2928 57),Z816⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z926,(R u37 Z1974 37),(R Z3210 u122 122)⟩,⟨Z335,Z1191,Z2276,Z3569⟩,⟨(R u43 Z521 43),Z1518,(R (R Z2431 u107 107) u127 127),Z3787⟩,⟨Z747,Z1750,(R Z2776 u53 53),Z747⟩⟩,⟨⟨(R u1 Z103 1),(R (R u84 Z1037 84) u92 92),Z2025,Z3319⟩,⟨Z405,Z1224,Z2339,Z3619⟩,⟨Z592,Z1544,Z2477,Z3854⟩,⟨Z781,(R (R (R Z1817 u97 97) u107 107) u115 115),(R u63 (R u51 Z2824 51) 63),Z781⟩⟩,⟨⟨(R Z164 u20 20),(R u21 Z1085 21),Z2055,Z3410⟩,⟨Z473,(R Z1313 u58 58),Z2359,Z3690⟩,⟨Z630,Z1587,(R Z2567 u58 58),Z3885⟩,⟨Z804,Z1868,Z2905,Z804⟩⟩,⟨⟨(R u84 Z187 84),(R u21 Z1140 21),(R (R Z2167 u105 105) u122 122),Z3463⟩,⟨Z498,Z1470,(R u43 Z2383 43),Z3756⟩,⟨Z693,(R Z1655 u92 92),(R u51 Z2648 51),(R (R Z4047 u60 60) u124 124)⟩,⟨Z820,Z1931,(R u57 Z3112 57),Z820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
