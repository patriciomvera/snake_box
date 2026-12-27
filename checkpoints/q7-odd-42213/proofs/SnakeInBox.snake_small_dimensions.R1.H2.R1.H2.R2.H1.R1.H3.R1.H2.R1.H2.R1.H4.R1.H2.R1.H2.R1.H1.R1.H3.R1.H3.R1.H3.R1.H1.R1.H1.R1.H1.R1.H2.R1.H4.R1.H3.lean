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
private def s2716365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 155653) (lf 155653)) (lf 7449600047) (lf 120960776315076) (lf 3162407)) (node (node (lf 42333143965709) (lf 15772418144) (lf 42333143965709) (lf 42333143965709)) (lf 68723839311917) (lf 69825498701911) (lf 3277149)) (node (lf 10671546515) (lf 55531042086981) (lf 1007723) (lf 98965710602256)) (node (lf 55528894341157) (lf 6241755205) (lf 3080296) (lf 15771877406))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 97318524493969) (lf 123159866671304) (lf 3522869)) (node (node (lf 3422724115) (lf 16108052592) (lf 3422724115) (lf 3422724115)) (lf 139101174472877) (lf 193520556818524) (lf 3359079)) (node (lf 10404369013426366930962) (lf 1630279) (lf 139104396091621) (lf 11275534360)) (node (lf 11745435815) (lf 6375989319) (lf 140754468700348) (lf 14227767331))) (node (node (node (lf 4764803079) (lf 1032259) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 68725987057749) (lf 3342661)) (node (lf 83417800140907063963435012) (lf 106115691405471) (lf 13134550210374361710628) (lf 3482023)) (node (lf 34636696870935) (lf 12101532530700077023300) (lf 69826438291535) (lf 86871887822876)) (node (lf 368675) (lf 53331750412305) (lf 3162371) (lf 16912769148))) (node (node (node (lf 40133852274697) (lf 14227955796) (lf 40133852274697) (lf 40133852274697)) (lf 434201) (lf 123709890928845) (lf 3375445)) (node (lf 117110136348821) (lf 17248559293) (lf 7047274597) (lf 3416479)) (node (lf 12953297041) (lf 12175328519692063703106) (lf 141303419347177) (lf 138548935098396)) (node (lf 7315234853) (lf 123709085556881) (lf 3293449) (lf 16912810108)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885606464) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 990910679573102740) (lf 3309863)) (node (node (lf 113811198713999) (lf 15301656676) (lf 113811198713999) (lf 113811198713999)) (lf 68723570745373) (lf 69825364451415) (lf 3440993)) (node (lf 13745439023113) (lf 97926681115943859833552900) (lf 68727060930661) (lf 109960827043856)) (node (lf 95119098552453) (lf 7315496973) (lf 8523833435) (lf 1376291))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 106114751766697) (lf 8255152219) (lf 3326265)) (node (node (lf 84672462880915) (lf 1925246) (lf 84672462880915) (lf 84672462880915)) (lf 139100905971869) (lf 123709890961617) (lf 3506535)) (node (lf 120407194820755) (lf 47833655336967) (lf 139104396091565) (lf 13087473688)) (node (lf 783718705347707014) (lf 7449731087) (lf 69826438225983) (lf 15033172003))) (node (node (node (lf 10134560903) (lf 123158724870216) (lf 10134560903) (lf 10134560903)) (lf 4094074901) (lf 68725987057693) (lf 3424585)) (node (lf 117108257235091) (lf 12819325087) (lf 129757943210148) (lf 3252619)) (node (lf 10671595673) (lf 110514274869385) (lf 132507191861423) (lf 98966515908636)) (node (lf 1532077) (lf 62128917192777) (lf 3252619) (lf 12886278208))) (node (node (node (lf 110511187370119) (lf 14228111444) (lf 110511187370119) (lf 110511187370119)) (lf 4228358203) (lf 139103322218653) (lf 3490133)) (node (lf 7822230220957683957892) (lf 565315) (lf 7047274569) (lf 3359103)) (node (lf 15101075609) (lf 1925325) (lf 9445818464107210014928) (lf 11275583518)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 3211543) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 12885778496) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 1540282755446358086) (lf 3244331)) (node (node (lf 44533509398543) (lf 138553766936676) (lf 44533509398543) (lf 44533509398543)) (lf 139101174472891) (lf 69825364418591) (lf 3539297)) (node (lf 10268893321) (lf 117111478853765) (lf 68727060930605) (lf 9664512016)) (node (lf 125905424130181) (lf 15906513101) (lf 1711436586065690716) (lf 12885426211))) (node (node (node (lf 13221568645) (lf 1597542) (lf 13221568645) (lf 13221568645)) (lf 106114751733905) (lf 1810525) (lf 3277119)) (node (lf 46732801122323) (lf 1564735) (lf 9445746397716005191888) (lf 3244399)) (node (lf 51129237069845) (lf 98531217785703672605851654) (lf 9298240007368015970476) (lf 123155503644696)) (node (lf 128104984289445) (lf 14027448463) (lf 1720444884026638398) (lf 835619))) (node (node (node (lf 13355901063) (lf 15772221512) (lf 13355901063) (lf 13355901063)) (lf 103366241058964) (lf 68725718491165) (lf 3244363)) (node (lf 86321931657349) (lf 4362592317) (lf 61029942616135) (lf 3449251)) (node (lf 12953313433) (lf 8560262142083443769540) (lf 62129856946257) (lf 109961632350236)) (node (lf 1532067) (lf 101553901283135817486237712) (lf 3350935) (lf 14228455508))) (node (node (node (lf 110511187370117) (lf 876630) (lf 110511187370117) (lf 110511187370117)) (lf 12685107355) (lf 9298167940976811344028) (lf 3424599)) (node (lf 47830433718279) (lf 1614019) (lf 132506789388489) (lf 3473791)) (node (lf 1335331) (lf 1794243) (lf 9445818464106941382832) (lf 13087522846)) (node (lf 15906349229) (lf 5839151123) (lf 3375385) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 12885934144) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 123709622493385) (lf 3211569)) (node (node (lf 14027202705) (lf 16107044966) (lf 14027202705) (lf 14027202705)) (lf 106115557138605) (lf 122610177917086) (lf 3391845)) (node (lf 14563877001) (lf 7822338331541218279556) (lf 110016824881924623630630988) (lf 85772107743256)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 1711436585126035516) (lf 1335363))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8855301943827497320592) (lf 68725718605909) (lf 3547567)) (node (lf 46732801155093) (lf 69823216705567) (lf 59930162520133) (lf 3375473)) (node (lf 10478164998020038557708) (lf 113263053914246) (lf 62129856897103) (lf 15771828248)) (node (lf 8560081976655523119240) (lf 1712209) (lf 141303419248833) (lf 1925283))) (node (node (node (lf 13745036271623) (lf 14227783764) (lf 13745036271623) (lf 13745036271623)) (lf 103366241058964) (lf 123709890978005) (lf 3490125)) (node (lf 117108257235077) (lf 12953575613) (lf 13208337187768711561254) (lf 3187075)) (node (lf 15101075615) (lf 8560262142083443769480) (lf 13577312605488510992464) (lf 125354795368476)) (node (lf 3288703013) (lf 123709085573265) (lf 3514795) (lf 1376358))) (node (node (node (lf 110512261243017) (lf 1032278) (lf 110512261243017) (lf 110512261243017)) (lf 68723570860085) (lf 1826911) (lf 3359067)) (node (lf 10268893331) (lf 55530505183301) (lf 1925227) (lf 85771570872336)) (node (lf 811043) (lf 5436448837) (lf 1007667) (lf 123155906297886)) (node (lf 4228259887) (lf 1531274456545771540) (lf 3522845) (lf 15772057652))))) (node (node (node (node (node (lf 548869) (lf 13087801408) (lf 548869) (lf 548869)) (lf 11879702695) (lf 120960776315028) (lf 3211559)) (node (node (lf 42333143932933) (lf 131956428636256) (lf 42333143932933) (lf 42333143932933)) (lf 68723839311901) (lf 53332690001951) (lf 3318163)) (node (lf 10671546503) (lf 55531042021381) (lf 1941739) (lf 105562780467216)) (node (lf 55528357404677) (lf 7315497029) (lf 8523849851) (lf 131951999451166))) (node (node (node (lf 4630585349) (lf 704579) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 123159866671256) (lf 3178809)) (node (node (lf 3422740499) (lf 16912449643) (lf 3422740499) (lf 3422740499)) (lf 139101174472861) (lf 1585320401457348688) (lf 3408231)) (node (lf 87421711769747) (lf 47834058006599) (lf 132507057823949) (lf 98966247473176)) (node (lf 96218610196615) (lf 7449731143) (lf 139104060407996) (lf 14228414548))) (node (node (node (lf 2617434119) (lf 1597566) (lf 2617434119) (lf 2617434119)) (lf 4094074931) (lf 53332555767837) (lf 3211591)) (node (lf 83418980840616371454885892) (lf 12953575599) (lf 128108474179749) (lf 3359091)) (node (lf 34636696870927) (lf 12101532526851584983048) (lf 69826438291503) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 3187075) (lf 1032227))) (node (node (node (lf 9739988966106397196292) (lf 15772319828) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 532505) (lf 139103322218709) (lf 3391829)) (node (lf 117110136283269) (lf 17248559281) (lf 57731273498697) (lf 3441021)) (node (lf 15101075613) (lf 1695949) (lf 141303419347153) (lf 10470015004)) (node (lf 7315365933) (lf 132506252353737) (lf 3522833) (lf 1376382)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 12819226767) (lf 52232641470535) (lf 3326247)) (node (node (lf 113811198828687) (lf 15301697636) (lf 113811198828687) (lf 113811198828687)) (lf 95507501207548606221221916) (lf 52232909938719) (lf 3473761)) (node (lf 1677910037) (lf 117111747322053) (lf 62129722662989) (lf 116557896908816)) (node (lf 125905692598437) (lf 100344827939109294114897932) (lf 8523833403) (lf 1376419))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3178813)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (lf 139100905906333) (lf 15101305049) (lf 3178861)) (node (lf 981871590655615122) (lf 56630687948871) (lf 132507057627309) (lf 109961363914776)) (node (lf 97318121824421) (lf 100949364644900102929432590) (lf 1720444884832075870) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 3557072917) (lf 68725718556749) (lf 3490121)) (node (lf 99516339626131) (lf 12819226783) (lf 1062977070777794724) (lf 3375481)) (node (lf 12953313437) (lf 128107668906181) (lf 131407344681134) (lf 105563585773596)) (node (lf 1925293) (lf 53331750363153) (lf 3260675) (lf 1376323))) (node (node (node (lf 110512261111943) (lf 15033172054) (lf 110512261111943) (lf 110512261111943)) (lf 4228341811) (lf 139103053717709) (lf 3539285)) (node (lf 1237015) (lf 581699) (lf 7584161893) (lf 3383707)) (node (lf 15101075601) (lf 1695939) (lf 9445818464107210014896) (lf 98966650126366)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 3227927) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 15772155968) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 1540282755446358038) (lf 3309867)) (node (node (lf 10035389090457605750796) (lf 15301853284) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 103916399665309) (lf 123710025195679) (lf 3309923)) (node (lf 14563877015) (lf 125907571875973) (lf 62129722466349) (lf 15771762704)) (node (lf 125906229502117) (lf 14832738501) (lf 1711436586065690684) (lf 12886237248))) (node (node (node (lf 11074183301) (lf 1925187) (lf 11074183301) (lf 11074183301)) (lf 132504104607913) (lf 53332555817045) (lf 3309887)) (node (lf 15944596496389) (lf 69823350956091) (lf 6913040483) (lf 3260783)) (node (lf 51131384569883) (lf 113812943986823) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 128104447385737) (lf 14966972615) (lf 141304224686305) (lf 1335398))) (node (node (node (lf 13356032135) (lf 131954818023496) (lf 13356032135) (lf 13356032135)) (lf 12617949348) (lf 105180088500219139439820828) (lf 3260747)) (node (lf 99516339658901) (lf 4362592305) (lf 61029808365639) (lf 3473785)) (node (lf 15100797081) (lf 7969930299079227113608) (lf 62129856913489) (lf 116558702215196)) (node (lf 1925307) (lf 123709085573321) (lf 3416479) (lf 1376342))) (node (node (node (lf 110512261111941) (lf 1925206) (lf 110512261111941) (lf 110512261111941)) (lf 104466222637210) (lf 9298167940976811278492) (lf 3473751)) (node (lf 47830836371475) (lf 1630403) (lf 132506789388457) (lf 3506559)) (node (lf 303139) (lf 1925339) (lf 9445818463007429755056) (lf 109961766567966)) (node (lf 15906218125) (lf 1744981) (lf 3408153) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 11215908654132681342992) (lf 123709622493337) (lf 3309875)) (node (node (lf 7674638247921714299016) (lf 16912449638) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115557138589) (lf 1843297) (lf 3424613)) (node (lf 972861642219094152) (lf 8412634141899923931268) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 139104127525053) (lf 1597603))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 51133398294557) (lf 3178821)) (node (lf 46731190509573) (lf 69823216607263) (lf 59930162274341) (lf 3408241)) (node (lf 10537361557) (lf 1646665) (lf 62129856897071) (lf 131951596797976)) (node (lf 1044928033423917192) (lf 53331750412361) (lf 141304157569248) (lf 16107044899))) (node (node (node (lf 40133852209159) (lf 123159530176596) (lf 40133852209159) (lf 40133852209159)) (lf 1368215) (lf 139103322218715) (lf 3359055)) (node (lf 117110136316053) (lf 12953575601) (lf 13208364209916567142438) (lf 3219847)) (node (lf 10537345169) (lf 8560262142083443753096) (lf 13577312605488510992432) (lf 10469818396)) (node (lf 4094042157) (lf 123709085556937) (lf 3547567) (lf 1376363))) (node (node (node (lf 6198790635083801870468) (lf 125359358771296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 68723570860061) (lf 53332690034775) (lf 3391835)) (node (lf 87421443301511) (lf 55531042054213) (lf 893035) (lf 86871082516496)) (node (lf 1351843) (lf 6241787981) (lf 811091) (lf 125354929586206)) (node (lf 7449485359) (lf 1531270608053633044) (lf 3522847) (lf 131953475846196))))) (node (node (node (node (node (lf 548871) (lf 109964048269376) (lf 548871) (lf 548871)) (lf 12819243183) (lf 118761551593620) (lf 3227943)) (node (node (lf 918828892453707908) (lf 138553498501216) (lf 918828892453707908) (lf 918828892453707908)) (lf 68723570810925) (lf 69825498701903) (lf 3375457)) (node (lf 711652314142883974) (lf 97926090784102505085681668) (lf 1958123) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 5167947789) (lf 8389615707) (lf 138549069316126))) (node (node (node (lf 1409392645) (lf 1597526) (lf 1409392645) (lf 1409392645)) (lf 132504104607919) (lf 123159866572952) (lf 3211577)) (node (node (lf 10134659219) (lf 16913358972) (lf 10134659219) (lf 10134659219)) (lf 103915996946589) (lf 193520556818512) (lf 3424615)) (node (lf 102814874558611) (lf 56630151028807) (lf 132507057823917) (lf 105563317338136)) (node (lf 11342766215) (lf 5302181903) (lf 1153060608667254972) (lf 704547))) (node (node (node (lf 4764917767) (lf 116561655005256) (lf 4764917767) (lf 4764917767)) (lf 33538661834773) (lf 68725987057741) (lf 3227975)) (node (lf 86321931657363) (lf 12953575583) (lf 130307497435301) (lf 3391859)) (node (lf 10551960982613777399830) (lf 12101532530700077023240) (lf 110620845065368920025317422) (lf 10940022812)) (node (lf 1433773) (lf 62128917192781) (lf 3195139) (lf 1335422))) (node (node (node (lf 9740205138888510980100) (lf 131955623329876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 171528109326360) (lf 123709890928797) (lf 3424597)) (node (lf 6641530511650192507012) (lf 1153027620231151792) (lf 7584161895) (lf 3506557)) (node (lf 12953264273) (lf 1679555) (lf 141303419347121) (lf 10603487262)) (node (lf 90673421238059478307602444) (lf 132505178546321) (lf 3178773) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 47834326425623) (lf 3162411)) (node (node (lf 927828394321764486) (lf 15772450916) (lf 927828394321764486) (lf 927828394321764486)) (lf 106115557187765) (lf 69825364418639) (lf 3490145)) (node (lf 1261021641035644936) (lf 112713432342661) (lf 62129722662957) (lf 9664380944)) (node (lf 99517145063557) (lf 14027432133) (lf 2072701) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 15302418532) (lf 10000343173) (lf 10000343173)) (lf 132503030833321) (lf 14832853147) (lf 3211583)) (node (node (lf 46730922074131) (lf 16107159664) (lf 46730922074131) (lf 46730922074131)) (lf 7084401006900703232156) (lf 15101305041) (lf 3309933)) (node (lf 981886983952629915) (lf 56630687883271) (lf 139104127590573) (lf 116558433779736)) (node (lf 92919941079177) (lf 14027448519) (lf 1720444884832075838) (lf 15301640227))) (node (node (node (lf 13355786375) (lf 13422608456) (lf 13355786375) (lf 13355786375)) (lf 11363464594523139899412) (lf 51132995575837) (lf 3162443)) (node (lf 117108525670547) (lf 864796144299262110) (lf 127558718357668) (lf 3408249)) (node (lf 15100797085) (lf 119310502109321) (lf 1974385) (lf 10469531676)) (node (lf 1532079) (lf 62127843385361) (lf 3293443) (lf 1597608))) (node (node (node (lf 92918464454789) (lf 15301640278) (lf 92918464454789) (lf 92918464454789)) (lf 8254906427) (lf 121510330736797) (lf 3359063)) (node (lf 47830433718291) (lf 680003) (lf 7047258185) (lf 3408255)) (node (lf 1008893188419813520) (lf 1794255) (lf 8892402629997261095088) (lf 105563719991326)) (node (lf 12684992677) (lf 5839167571) (lf 3277079) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 1540278906820018198) (lf 3326251)) (node (node (lf 11879456911) (lf 876646) (lf 11879456911) (lf 11879456911)) (lf 139100906021045) (lf 123160269373598) (lf 3342691)) (node (lf 10268876937) (lf 125908377247941) (lf 68726792429645) (lf 131951059927056)) (node (lf 125906229436549) (lf 15906480325) (lf 1711436586065559612) (lf 548899))) (node (node (node (lf 13221666949) (lf 1597547) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 68725987057755) (lf 3350935)) (node (lf 46731190542357) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 10478164980977407000588) (lf 113263121064130) (lf 1957999) (lf 10201382936)) (node (lf 792726454291169416) (lf 16040714439) (lf 141304224686273) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 138551887888456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12617949332) (lf 105181121531399715726917660) (lf 3293515)) (node (lf 117108525703317) (lf 4362575921) (lf 13208364209916567371846) (lf 3506553)) (node (lf 12953313425) (lf 8560226109437932765320) (lf 62129722695729) (lf 10469687324)) (node (lf 1053944579064430754) (lf 132505178595529) (lf 3449251) (lf 15033761888))) (node (node (node (lf 92919001391241) (lf 16107044950) (lf 92919001391241) (lf 92919001391241)) (lf 1548349) (lf 9298154428528259072156) (lf 3490135)) (node (lf 47830836371463) (lf 1613893) (lf 128108474212521) (lf 3539327)) (node (lf 319523) (lf 1053962173398220994) (lf 1007715) (lf 116558836432926)) (node (lf 1433647) (lf 51132995510293) (lf 3522841) (lf 12080431156)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 11216124835161333678124) (lf 119311307448473) (lf 3424565)) (node (node (lf 1204243) (lf 1032294) (lf 1204243) (lf 1204243)) (lf 139101174472885) (lf 53332690051153) (lf 3457381)) (node (lf 32437673631771) (lf 8412670170696942895236) (lf 110016824881924623630434348) (lf 10200834072)) (node (lf 1368103) (lf 6376005711) (lf 140754468831452) (lf 13422362659))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (lf 3959840787) (lf 68725718605853) (lf 3227973)) (node (lf 46732801187861) (lf 11732417495893935505438) (lf 13134568226422340206660) (lf 3441009)) (node (lf 12684861595) (lf 44535120453701) (lf 69826572574799) (lf 138548666662936)) (node (lf 1044931881915957384) (lf 62127843434569) (lf 141304157438144) (lf 16107462768))) (node (node (node (lf 13745036271621) (lf 125358553464916) (lf 13745036271621) (lf 13745036271621)) (lf 12752044182) (lf 139103053766869) (lf 3178833)) (node (lf 99516339626117) (lf 17248559295) (lf 1908841) (lf 3375485)) (node (lf 12953297049) (lf 647245) (lf 13577312605488242360368) (lf 15771861020)) (node (lf 7315267629) (lf 132505178579145) (lf 3383707) (lf 1925288))) (node (node (node (lf 7379382255801213173892) (lf 15033221216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723839311925) (lf 69825498701915) (lf 3178845)) (node (lf 10671562903) (lf 46734143692805) (lf 909419) (lf 10939924496)) (node (lf 1368227) (lf 7315529805) (lf 679987) (lf 10604036126)) (node (lf 4228243495) (lf 1531274456545656852) (lf 3227941) (lf 138550545711156))))) (node (node (node (node (node (lf 548883) (lf 116561118134336) (lf 548883) (lf 548883)) (lf 12819226791) (lf 120960574849172) (lf 3260711)) (node (node (lf 113809185431687) (lf 15033417824) (lf 113809185431687) (lf 113809185431687)) (lf 68723570810909) (lf 69825498701855) (lf 3408225)) (node (lf 1253401) (lf 97926681079912863791333380) (lf 1941613) (lf 13087408144)) (node (lf 99517413531813) (lf 7315628109) (lf 8389615675) (lf 10604232734))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 132503030849681) (lf 6376104027) (lf 3309881)) (node (node (lf 10403094675) (lf 1032299) (lf 10403094675) (lf 10403094675)) (lf 139100905971885) (lf 193520556802128) (lf 3457383)) (node (lf 102815008776339) (lf 56630687899719) (lf 139104396091597) (lf 10201096216)) (node (lf 11745419399) (lf 7449862223) (lf 69827243663423) (lf 1335382))) (node (node (node (lf 4765048839) (lf 13422477384) (lf 4765048839) (lf 4765048839)) (lf 4094074917) (lf 53332555702301) (lf 3342663)) (node (lf 99516071190675) (lf 106115691307167) (lf 129757943210180) (lf 3506547)) (node (lf 10551960982613777399822) (lf 12101532530700077006856) (lf 110621361578709332567638062) (lf 11275567132)) (node (lf 1417379) (lf 53331750395921) (lf 3227907) (lf 12080971828))) (node (node (node (lf 92919001325703) (lf 138552693194836) (lf 92919001325703) (lf 92919001325703)) (lf 1531963) (lf 139103322218701) (lf 3473749)) (node (lf 7822122132367603810436) (lf 1597507) (lf 62129454243913) (lf 3539325)) (node (lf 15100747921) (lf 1794253) (lf 132507057660081) (lf 10940039198)) (node (lf 11879686309) (lf 132506252353681) (lf 3227925) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 12885737536) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3195179)) (node (node (lf 927837191354318991) (lf 131956697071716) (lf 927837191354318991) (lf 927837191354318991)) (lf 106115557187741) (lf 52232641437727) (lf 3514795)) (node (lf 10268893333) (lf 125908377215173) (lf 68727060930637) (lf 125353990062096)) (node (lf 125906229469349) (lf 14832771277) (lf 68727732019293) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 835651) (lf 11074084997) (lf 11074084997)) (lf 132504104607917) (lf 122060556427418) (lf 3244351)) (node (node (lf 46731190509587) (lf 16912466044) (lf 46731190509587) (lf 46731190509587)) (lf 9298023808194401632412) (lf 17248821469) (lf 3211631)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 8855504637150434525356) (lf 10201251864)) (node (lf 128104447402149) (lf 16040730831) (lf 1720444884831944766) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 13422649416) (lf 11208417415) (lf 11208417415)) (lf 103915996881045) (lf 68725718556701) (lf 3195211)) (node (lf 117110136283283) (lf 1581121) (lf 129757741613220) (lf 3424633)) (node (lf 10671562897) (lf 119311039013001) (lf 62129856946281) (lf 13087506460)) (node (lf 1925295) (lf 62128917192721) (lf 3326211) (lf 13423149128))) (node (node (node (lf 92919001325701) (lf 835670) (lf 92919001325701) (lf 92919001325701)) (lf 12819341499) (lf 8265136760400524181660) (lf 3408215)) (node (lf 47830836387863) (lf 811075) (lf 7584161865) (lf 3441023)) (node (lf 1008911880251736208) (lf 1925327) (lf 9445818464107209818288) (lf 10603749406)) (node (lf 15906218149) (lf 6107619411) (lf 3326231) (lf 12080300084)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 1540282755446259734) (lf 3522861)) (node (node (lf 14026940553) (lf 1925222) (lf 14026940553) (lf 14026940553)) (lf 139100906021021) (lf 123160269275294) (lf 3375461)) (node (lf 14563877013) (lf 125908377182341) (lf 68726792429613) (lf 9664708624)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 14020088513050138345532) (lf 1597475))) (node (node (node (lf 13221798021) (lf 1925315) (lf 13221798021) (lf 13221798021)) (lf 132504104607889) (lf 53332555816989) (lf 3522881)) (node (lf 46730922074117) (lf 69823350956063) (lf 1876069) (lf 3342703)) (node (lf 10478164998020038606868) (lf 109964519030918) (lf 69826572574823) (lf 10201423896)) (node (lf 1044931881915957412) (lf 8781650092566125265038) (lf 141304224555201) (lf 1335403))) (node (node (node (lf 1122313) (lf 13422805064) (lf 1122313) (lf 1122313)) (lf 12148048020) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 99516071190661) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3539321)) (node (lf 15100797073) (lf 8560262138234951729288) (lf 62129722499121) (lf 123155772080156)) (node (lf 1417261) (lf 132506252353743) (lf 3482023) (lf 15302197348))) (node (node (node (lf 110512261177481) (lf 16912449622) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311931) (lf 9298167940976408625308) (lf 3539287)) (node (lf 10256524826167014998022) (lf 46734412161093) (lf 132506789159081) (lf 83572547584016)) (node (lf 417827) (lf 1679437) (lf 1007699) (lf 10603905054)) (node (lf 3288719399) (lf 1531274456545771588) (lf 3326235) (lf 12080472116)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 106114751783081) (lf 123709622395033) (lf 3506485)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 106115557073053) (lf 1585320401457348688) (lf 3506533)) (node (lf 50029859676187) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 10939990040)) (node (lf 1324083581831888902) (lf 7449747535) (lf 140754468831420) (lf 13423108168))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 11289668610479358230546) (lf 53332555767885) (lf 3293509)) (node (lf 46732801122309) (lf 12953575611) (lf 13134568226422340206628) (lf 3457393)) (node (lf 1302559) (lf 57729796874311) (lf 69826572574767) (lf 10201579544)) (node (lf 1044931881915941000) (lf 62128917192783) (lf 141303352131776) (lf 16912449571))) (node (node (node (lf 40133852209157) (lf 14227914836) (lf 40133852209157) (lf 40133852209157)) (lf 532533) (lf 121510733455517) (lf 3211601)) (node (lf 117108525670533) (lf 12953559217) (lf 62129454243941) (lf 3391869)) (node (lf 15100780697) (lf 647235) (lf 13577312604388730732592) (lf 131951865233436)) (node (lf 4094009381) (lf 132506252353741) (lf 3178761) (lf 16107503728))) (node (node (node (lf 24740957921293) (lf 15033262176) (lf 24740957921293) (lf 24740957921293)) (lf 35738221912093) (lf 53332690001999) (lf 3195229)) (node (lf 10268893319) (lf 55530236715013) (lf 876643) (lf 11275468816)) (node (lf 1351717) (lf 5436448781) (lf 1666398938913718322) (lf 10604077086)) (node (lf 7449468967) (lf 121510330671253) (lf 3326245) (lf 12080627764))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042458c3270821 0x942459c32b08fe 0x16ba45ac0dd031a 0xfb420948b78b06) (w 0x22ee2bb85ae9173 0x105a45ec6e10d31 0xa6c12a48bf8906 0x230e375866c9183)) (q (w 0x1a1c462c6e10dbd 0x23262508591118f 0x26a465c5370b59 0x2161ba8085010e) (w 0x100c29080350635 0x17c2043c59d0802 0xfb41fc409b9186 0x233e37586e8919b))) (q (q (w 0x16542d788d18dba 0x1012469c5830922 0x235e07188d58622 0x164446cc8c50d75) (w 0x3bc45f48db8ab2 0x181e35a8606917f 0x1fec3fe85210fe5 0x205c0ac878491bb)) (q (w 0xb1c0ea48df910a 0x12cc26a42c18582 0x1fac20e87ec858f 0x1ba437586ca91c3) (w 0x239606d840291c7 0x239e33686eb0cc1 0x1b0e2ee86c30afd 0x1de2474c6db0c9d)))) (q (q (q (w 0x1f52475c16902a2 0x1a12476c7d10836 0x1294477c6e90dd6 0x104447383fa91e3) (w 0x107442d48f387da 0x106c42248f59092 0x157247ac8f5083e 0x1a3425248f789ca)) (q (w 0x107c42348f98bb2 0x23ac40548fb90d6 0x23fe0a9876c91fb 0x240e47e890182d2) (w 0x19ca482c57b0821 0x198a339c6a70d82 0x242634389078dc2 0x1f2440284f51019))) (q (q (w 0x201420e88069217 0x243e27a84c6921b 0x198c2e98687094d 0x1a36347868c9223) (w 0x1992489c5830b55 0x15dc2d546658da2 0x100248bc411122b 0x107c40549198616)) (q (w 0x107c443491b900a 0x107c3bc491d90ae 0x22340ea491f8ee6 0x24860bd8187031e) (w 0x1d02491c4e110f5 0x17a407b492582ba 0x1d2406d8752924f 0x24ae11481d49253))))) (q (q (q (q (w 0x1f1a496c30b0811 0x1faa497c7d101b6 0x1ae2498c84501b6 0x15d426049338dd6) (w 0x24de29085a4926b 0x21a249cc0db0235 0x219249dc7ff01b6 0x195249ec7fb01b6)) (q (w 0x70c1b086130d06 0x25060678254927f 0xea61d283a9122d 0x168248bc23305c9) (w 0x174430a4943853a 0x14c0dd46158386 0x251e0d2825c928b 0x69402a4949858a))) (q (q (w 0x253615485a09297 0x1fb22f5c6c90bd5 0x24a649480d301aa 0xd624a7c5370b61) (w 0x17ba4a8c357071a 0x79c0ea45ef8ba2 0x1a74360866692a7 0x255626083fb0ccf)) (q (w 0x255e39d84eb0e65 0x9524acc4810949 0x2576070895b8552 0x19a24afc1a104b9) (w 0x110439e49618d1e 0x1fc40b487e492c7 0x21ac0b4880892cb 0x25a611981be92cf)))) (q (q (q (w 0x25ae0af815d1015 0x25b60af81490ef1 0x25be0bd817d0375 0x1b3a4b8c5070b49) (w 0x241c36649738da2 0x1a8637586a092eb 0x15a24bbc5890b5d 0x25e62d983e30a42)) (q (w 0x1ba2309c6130385 0x24ce2d686e99266 0x152a2ebc5d70da5 0x25d42c0497b876a) (w 0x25fe26885b092fb 0x8a61148187037d 0x2606294822d0ae5 0x1dc63b387710039))) (q (q (w 0x13dc0df81ef0ad5 0x3fc07c801c9307 0x13dc11981bc930b 0x26164218984930f) (w 0x16524c4c6d10dc5 0x10c42ca498b8892 0x263e18784cc931b 0x15141b088e90d5d)) (q (w 0x2646368867091d3 0x265620889938dde 0x192634486d10c91 0x18444cbc6c90b8d) (w 0x7bc29849998012 0x7524cdc4c7099a 0x19424cec295054e 0x265e1b08009132e)))))) (q (q (q (q (q (w 0x267e2e986df0b29 0x129c4d0c8c70b29 0x269636486509347 0x10424d3c575097d) (w 0x1b40df49a98902 0xa5c15581d49357 0x26b647785ae852f 0x12f22e7c5d10b9d)) (q (w 0x198c34c83f70af6 0x32c4ad45d18ba6 0x26be06e895a8d33 0x19b42ee86850941) (w 0xfb44d8c4110bbb 0x160c2c849b38882 0x110c05e83f8936b 0x26e62c18594936f))) (q (q (w 0x20124ddc8c7094d 0x12824dec80d05f6 0x268425049bf9212 0x15c40f585689343) (w 0x164a0f5c5690a66 0x1a3c32549c18a22 0x17d62ed85f48c97 0xfda4e1c3cf0949)) (q (w 0x2d43a449c585f6 0x272633286e2938f 0x19a42ca857707f1 0x187c2ea85d90dc6) (w 0x171c00445d58c3a 0x239c4d445c78b92 0xb922e4c3ed07f2 0x14ca2ecc2070406)))) (q (q (q (w 0x18762b585710722 0x15b230fc6150d6d 0xe0c2c846698a0e 0x273601b831c9397) (w 0x70a2edc5db0c41 0x64c12946219332 0x273e1e483409333 0xfe2308c6110385)) (q (w 0x274e2c889d19392 0x752328c65106c1 0xa4c0ea49d5851a 0x204c3a58293854a) (w 0xfdc2bb8594854b 0x174e2e986630dbe 0x1a2c36fc6c10d7d 0x2766019825493af))) (q (q (w 0x271a4edc1ed04a9 0x15e42d749c78172 0x17ce48385f293bb 0x17062e185c10011) (w 0x26ca2e1c4430941 0x17cc1fc49b38902 0x12042ee89a88be7 0x277e1f689a88bbb)) (q (w 0x278625084430ea9 0x1d1a4f1c3170999 0x12043f149e58892 0x48c05449e78fa6) (w 0x110c2e44123819a 0x24444db49e9817a 0xfe2488c3ed0886 0x2682333c4bf0cce))))) (q (q (q (q (w 0x26f41fb49eb850e 0x27be284859093db 0x15fc2a281790c3d 0x9e4122839f0402) (w 0x22dc27d81e30aa2 0x16442ca849f0b56 0x1b7434286ef0d8e 0x19d437586d10d1e)) (q (w 0x277c2e4866d0ce2 0x1204220858307da 0x187e4c88410848b 0x1d2a336c0eb0829) (w 0xa644ea4671850e 0x7b60f682ae8ceb 0x1b1e2d586e90ab5 0x1ba626683950991))) (q (q (w 0x264624882b70b5d 0x156a4eac9c90b29 0x124420b49339266 0x15ec26a49f1864e) (w 0x23324fac41513e7 0x27e605a89f7889e 0x26e4f8809b0219 0xfe24fdc5370b55)) (q (w 0x47c49f49fd889e 0x724166411d823a 0x2c08249ff838a 0x262434d4105801a) (w 0x27664ec82528d37 0x239e45c88e707f1 0x280614e88a50ce9 0x752501c0ef0ee9)))) (q (q (q (w 0x432147c28f053e 0x17cc086429f8bea 0x27464e885948be7 0x281e2c18a05889e) (w 0x6641294a09816a 0x5fc12841c98392 0x15042a1893e9417 0x283e2bd84d8941b)) (q (w 0x1352508c6d10d79 0x27242cb4a138aea 0x1a9e36086a68b2f 0x1e1250ac5090b25) (w 0x285e43b88af0922 0x7b234ec6c10d39 0x7b612b825504de 0xfdc360c4310b41))) (q (q (w 0x16544c486ce9433 0x286e2c189898b02 0x105c50ec8c30d95 0x286a50fc3270b02) (w 0x238c2c04a21889e 0x160450e84129447 0x752513c3ed144b 0x264c45c4a29857e)) (q (w 0x28ae51188b69327 0x942516c2f50981 0xfe2517c02d005e 0x167a4bac58112ea) (w 0x12445154a318a42 0x217c1f6886e9467 0x254e1028952946b 0x1d04370866313f9))))))) (q (q (q (q (q (q (w 0x28ac2c084910d9a 0x28742c0466387da 0x28e606d8404946f 0x15c251dc491144d) (w 0x2251ec4f107c6 0x1fc08e45cf8b9e 0x21ca03fc1370272 0x3ac07e87811476)) (q (w 0x28fe35d8558823b 0x234a520c32709b5 0x113c2ca48d3856e 0x29160e682ae9487) (w 0x135a523c19504ad 0x25f44fe4a498966 0x175c2c04a4b87da 0x276c12b45d78d7e))) (q (q (w 0x1b3e50886ce8d7f 0x9724edc6cd0b01 0x29360ce8a118562 0x14dc2ad4a4f8b62) (w 0x282e13a8a0a94a3 0x294e141844f11a5 0xb5c31bc6390c6d 0xadc16b4a558dea)) (q (w 0x296625984d894af 0x12a42b74a5b864e 0x166c2b744a98b3a 0x297e0f785a494bb) (w 0x95c202830f0331 0x28261f68a0894c3 0x1a92531c5090f05 0x118c20146a58da2)))) (q (q (q (w 0xa8414881d48da3 0x299e248876a94cb 0x239a4fec0bd13f9 0xb1412e48e787da) (w 0x1bbc248861e94d3 0x160c52a89908c3f 0x18e42fd4a55856e 0x29ae2c189908bf7)) (q (w 0x44420a832106a5 0x269431e4a6d81d6 0x29be18389a586c2 0x29c620d846311c9) (w 0x22da539c29d04a9 0x14142a54a758922 0xce617983388a97 0xc7a19ac2f30669))) (q (q (w 0xbc418c431f85e2 0xc6e178831a8633 0x6a218ec2f10639 0xbcc19b41a982fa) (w 0x14be281852e866f 0x14ca298c5030a61 0x5ec0cc45338a06 0x65e0bd81968333)) (q (w 0x25ea0cdc17b0335 0xbc44e6497b8a0a 0x254e0bd8952939b 0x146253bc0d31181) (w 0x13ec28f451989f6 0x147627d851c8a3f 0x67a28dc4fb0a35 0x5dc11f419f82ea))))) (q (q (q (q (w 0x8fe174830882ef 0xcba183c2e9060d 0xbac198430985d6 0x6160b98184865f) (w 0xc12198c4fd0a8d 0x13f42a2430585d2 0x12d627f84b48a8b 0x26122a3c1031291)) (q (w 0x1e4c15249498f8a 0x26162718a5a854b 0x260a4f8c0ef13e1 0x7440e44983845a) (w 0x21e1b880868393 0x27aa0e8c48d0751 0x13f450643a98892 0x21600b808493d7))) (q (q (w 0x222e6c5cd0011 0x172c00445c58b8a 0x172e30681c28013 0x7920e1c60f0385) (w 0x186c0bb41e58c2e 0x1836326836082ef 0xd82307c64f06c1 0x19541b046178ca6)) (q (w 0xd8632b83608c37 0xeaa1c5c6590715 0x19e421543ab8cb6 0x10ae33d842a8c9b) (w 0x12d2327c6950969 0x1b142bf44b58d26 0xeae37583aa8aff 0x10aa326c6eb0c99)))) (q (q (q (w 0x1b842bf442b8dc2 0xe2e347838a8aff 0x178a2fcc6390bf1 0x18e40f245e38c72) (w 0x180636c860083cb 0x18322e5c6d90b95 0x1b6c33f460d8db2 0x171636d85c48c73)) (q (w 0x183a0e1c6db0385 0x1b242f3460f8db6 0x17f636485fc8bcf 0x18f2302c6c90c09) (w 0x1b24322463d8d92 0x194e35a86b28c8b 0x185a004c6b50011 0x1a0c2f046178d6a))) (q (q (w 0x18fe341863e8bc3 0x186a2e6c6830b99 0x18d42ff461b8d06 0x17de31a85f68bff) (w 0x18a2305c6350c15 0x20dc00e46298c6a 0xdae1b5801c8c6b 0x72178c2f10039)) (q (w 0x20d400e46558f2e 0xb9e173801c8caf 0x72179c2f30039 0xdc400e436586ca) (w 0x19663e6801c86e3 0x7232dc82d0039 0x208400e4679903a 0x19fe401801c8cf7)))))) (q (q (q (q (q (w 0x72341c83f0039 0x20ec00e468f9086 0x1a56412801c8d27 0x72359c8310039) (w 0x20a400e46b58e52 0x1b263f4801c8d8b 0x7236cc7070039 0x6c1ba401d8e9e)) (q (w 0x1b6e3cd83748037 0xdd2008c01106e9 0x1ee436d4017802e 0x18d63dc863486eb) (w 0x195a32ac1710ca9 0x1e6417346578f6e 0x193e0bc864e85cf 0x196225ac1790969))) (q (q (w 0x1ebc32d46598f16 0x19e63cf86788cb7 0x19fa33dc7a30cf5 0x1f04341467f8f26) (w 0x1a3e3e2868e8d07 0x1a52349c7bd0d25 0x1ecc35946958f4e 0x1ad638f86b48d67)) (q (w 0x1b22362c7ab0d89 0x1bf436c46c98f1e 0x763a2801c8db3 0x287a043c367010d) (w 0x2c04246db89d2 0x3fc07c867e810b 0x13c4187835a8dc3 0xbc0cc46eb87c6)))) (q (q (q (w 0x12fa37ec2570d7e 0xc4c1ad4707917a 0xbc2394c4f107c6 0x29223a7c0ff01f2) (w 0x16823cbc537149e 0x8e23cdc52f03e2 0x63c12b47b9840a 0x32406c86588f9b)) (q (w 0xf8c27b83588fd3 0x7741c1893e9007 0x207625f84c109f6 0x1fac410c3270fe9) (w 0xfc419485c6904b 0x186a414c413082e 0x1fd2416c48f0916 0x215a418c7fb0a6e))) (q (q (w 0xd5a41ac89305f6 0x3e407f874f05e6 0x20ee0c68256906f 0x20fe42b84ed1125) (w 0x210e42e84ed1089 0x283642e84eb10c9 0x287e27084eb1131 0x19623cdc79b0b39)) (q (w 0x1b22527c0ff01f2 0x101a52dc0ff01f2 0xcc1294a7985ea 0x15d42c841c98392) (w 0x29ee45e88c5097e 0x94453ec17f0981 0xff41fb80ab0af6 0x2a060f7852e94ff))))) (q (q (q (q (w 0x29fe48388bd14fd 0x168412983971501 0x72412a4a818b3e 0x25de23e89768393) (w 0x2a0e1df83c506c1 0x2a1630d86ad0a3d 0x25dc543c8ef0941 0x1282544c43308fa)) (q (w 0x2a362198a8b88fa 0xfe24b8c43112e1 0x1a1448388cf1176 0x1b0a547c4a10d0e) (w 0x10dc5454a918972 0x33c07182e69517 0x2a5619983529527 0x135254bc46b1231))) (q (q (w 0x19fa54cc4b30a6e 0x2a6e00880170036 0x2a762d1843107f1 0x1eb254fc2b90b5d) (w 0x2a860b98179097e 0x12f2551c17f04a5 0xbbc415883d0a12 0x160c50a4aa585d2)) (q (w 0x2aa6315828a954f 0x1652555c6151505 0x2abe13d8aad8b0e 0x2ac60fc81fb0b59) (w 0x2ace17682e907ed 0x2ad60fc81fb0b61 0x13ec30686ab0a39 0x197255cc1dd156f)))) (q (q (q (w 0x190232ec3d10c1a 0xba401483050b9e 0x190627f84be860b 0x5f428282091339) (w 0x145418085d09577 0x9de13b8aac8ba3 0x2922556c04509b1 0x1b4a0fdc1fb03ee)) (q (w 0xe9c26a469d8d3a 0xa6c3b04abd8742 0x10c5564abf853a 0x2b0625984bc955b) (w 0x22bc561c29d04a5 0x2ae61c38ab8958b 0x2b1e28084fd0b55 0x2b26159858b0b5d))) (q (q (w 0x2b2e40c85b51159 0x22ba182c3f50609 0xe1c25e4acb9596 0x2b3e2598aac959b) (w 0x1214252839f0b55 0x190627d864095a3 0x76e28b81db0b25 0x1b0a569c03705e1)) (q (w 0x269c0ed4ad58966 0x14a40cc41db8a2e 0x6c00b865a934f 0x121c5154ad78022) (w 0x2b6e071868295b3 0x280256ec64b0da9 0x2b4a500c29d0f82 0x204c54d4ad382f6)))))))) (q (q (q (q (q (q (q (w 0x2b7e2c585ac9537 0x2b86202839308e5 0x146a571c6a70da5 0x78c572c61b0d5a) (w 0x2ba635b854495cf 0x1a52310c2810c41 0x21cc00d8011002e 0x2bb616182e495d7)) (q (w 0xd1a577c2c505c9 0x2982324c4a50c92 0x2bc646b80cf0d7e 0xd0a579c30b06a5) (w 0x38412a4af585fe 0x1a6c25e4af78536 0x1a6e28a83790b22 0xc6a57cc2b105c9))) (q (q (w 0x2bee20184050726 0x22da57ec00d019e 0x121c4574aff950e 0x2ae42504b018f0a) (w 0x2c0e2c189a09573 0x4418d4b05890e 0x121423e8650960f 0x2c2e22084a09613)) (q (w 0x2c36117822503a9 0x174a587c17b04a5 0x7253fca7f04ea 0x942588c0e101c6) (w 0xc341ad4b138536 0x2c5e2c28590962b 0x2c664a8831f06ad 0xfaa588c0cf1621)))) (q (q (q (w 0xd424a8c35912a2 0x101258dc3590062 0x24241fc4b1d819e 0x16aa58fc4a11213) (w 0x952477c4a111de 0x94a590c0e10526 0x269e2cf89d9134e 0x2c8e17c85150979)) (q (w 0x1292592cab3103d 0x11c1844abd957a 0x18fe31f86ac8613 0x2c9e1cf839b09a9) (w 0x1abc1984abd957a 0x2cae0bf82569653 0xbac17483411035 0x6160f08184965b))) (q (q (w 0x2cbe18180b707f9 0x16024c4c5771311 0x2cce3448b3192e6 0x9f42c94b358942) (w 0x11dc1b38470966f 0x291c20e8a6088e3 0x13a435f87d70f9e 0x36c3c5858109c2)) (q (w 0x2ce624187d288ef 0x128459dc68d0da9 0x2cfe1878198967b 0x2d061f684770fa1) (w 0x9d43f088d304c9 0x173412a85210c4e 0xbd401480ab098e 0x1f2c3c483f707f2))))) (q (q (q (q (w 0x34c4ad46278482 0x110c3f087471687 0x1f5c3ef86270882 0x137427084e50fa2) (w 0x3d4332858108ee 0x1c843ec8b4101e6 0x2322313c97301de 0x279c3a387e10892)) (q (w 0x131c57b85070a42 0x1f7c131830f0f92 0x139439087d70f9e 0x15dc5a084e109d2) (w 0x160426e83ed0fa2 0x242f680f69683 0xfdc1fc8029013e 0x1e2408384770fa2))) (q (q (w 0x135a004c7d90f96 0x9743ec819d09ca 0xac415b876901f6 0x1a842d585b10aea) (w 0x14dc3ec40fb919e 0x31c32c86cb01f6 0x269a07dc9d904aa 0x3ec3ef85b31462)) (q (w 0x3ec2e187d481f7 0x1a341208255125e 0x3ee5a187470daa 0x1f6423bc5771161) (w 0x89c2b685350b56 0x131426187df0dfe 0x1f4c0cc83c90796 0x101c20e80370f9e)))) (q (q (q (w 0x129421883b911ca 0x1b2c46788c30942 0x267412b86d50d1a 0x1e2c3ee80fb054e) (w 0x1d1c2e1892f0fa2 0x90436a868d1686 0x76418089ea844f 0x1f5c28384bf097a)) (q (w 0x1f3c1f18a3d0ade 0x1f4c208832709a2 0x169c2c482d70422 0x1f2c3c485750aee) (w 0x1b3445e86d70c6e 0x1b2c4678ac91186 0x29c43e880fb04ea 0x1da2262c5350b66))) (q (q (w 0x13142d782b702a6 0x15c2262c6cb119e 0x80c1f184d709ba 0x9743e7819d1576) (w 0x3ac2ba82b1064e 0x22e42d585b10822 0x29c43e884c507da 0x233c35088c30b66)) (q (w 0x1e2c3ee899d0d96 0x3ee07d87d30fb2 0x674262c0eb04b9 0x2aee26b8413125f) (w 0x16c42ba85770562 0x1f7c29b84e50b56 0x230c3ec87d301f6 0x3ee36588cf0d42)))))) (q (q (q (q (q (w 0x236a5a2c0d304a9 0x1b1a46dc5370b06 0x2852363c5370b06 0x156a5a3c6ed118a) (w 0x2d262848a1505aa 0x24ca5a5c3b30671 0x25d2499c5090b06 0x28ec3f1497587da)) (q (w 0x1f8c51d87d0969b 0x14cc2b784af0812 0x29742584b4f8b1a 0xed45a787e10b66) (w 0x137419c83630766 0x1f7c1f1835b06a6 0x29763e982110432 0x19dc3f1863714ad))) (q (q (w 0x297413a83e314da 0x293c5238257006e 0x3ac08886bf04aa 0x59c37f81690f92) (w 0x1f441f681530ed2 0x43c07f841f0da2 0x13ac5a64a578fa6 0x1b443e88a570fbe)) (q (w 0x3ac20f81530ed2 0x293c52387d70fa6 0x29543f14a57821e 0x9d452e8a570fc2) (w 0x95452387d3006e 0x3fc08882570d7e 0x1f24075810f149e 0x1da40b386ff02d2)))) (q (q (q (w 0x2392527c41f02a6 0x294c46987d10862 0x295e3f182830fa6 0x57c3a381690f92) (w 0x1f1c20f81530ed2 0x14842d9859e94bb 0x139427087df0fae 0x8344bc4a6d8b02)) (q (w 0x138412e87df0fae 0x16040d384dd09ca 0x1f1c06380d70cb2 0x2d362d9859c92f3) (w 0x13943ef8b4f8a42 0x2a4096858108b6 0x1c403486fd0cb2 0x267414a89790236))) (q (q (w 0x1f4c24880fb14da 0x1f243c587dd0fb2 0x54c3b4815f02d2 0x1f843e38a4f083e) (w 0x1f2412f87e314ba 0x3ec2c0497982d2 0x1f643e984e90922 0x5a43b487c90fc6)) (q (w 0x13a42c040fb82a6 0x1f3a52ec7d9149f 0x167207dc97901f6 0x5a43e44a6d8a42) (w 0x3ee07d87c704be 0x29fe17d8a7f13b5 0x2d462278a1b0fc5 0x2d445a9c4e90fb1))))) (q (q (q (q (w 0x1f2414189790f9e 0x1f840af874702d2 0x295c3e3497981f6 0x1f240a9876904be) (w 0x1f840af874702d2 0x126c4bc88ed01f6 0x23b645e89da81f7 0x26324bccb530f9d)) (q (w 0x148c2b9498d84ea 0x176e2ed824c94af 0x2d4634288c30825 0x128a5a9c5830751) (w 0x15dc20948c7918e 0x2d465a884a096ab 0x12f25abc3271361 0x1f5c2ce84b30a0e))) (q (q (w 0x1f7c17a830f0b6a 0xf3c20087e10f9e 0x129421884490796 0x1b5445e868d0942) (w 0x2ce43ec85810d9a 0x2d6e59984a496b3 0x2d625aec4491669 0x1bfc0ae874709ba)) (q (w 0x2d7e0a8876902ca 0x9725b0c48716a5 0x43c3f4835700a6 0x9723f4c405022a) (w 0xc3c3f44b63834e 0x13a427087cf0fae 0x5743a38b590fb2 0x5443b481650dfe)))) (q (q (q (w 0x1bb25accb5f0fd3 0xa1c45b8583133e 0x14a42b9499f8892 0x2d961dc83cf0fbe) (w 0x91c12583850271 0x14f425e84bf127e 0x1f7c3eb84eb0a7e 0x167c28385290a5a)) (q (w 0x16bc4bb85750b16 0x17e445e88cf0b62 0x128c34886870d0a 0x75c3ed87cb0f12) (w 0x2d94360899f0fc2 0x1f8c243899f0fc2 0xb6c16182bf03aa 0x1f745ac82b105b2))) (q (q (w 0x5443b48b5f0f16 0x5743a381650dfe 0x3ec3ea825f0f92 0xe1416e87e8870b) (w 0x1f5412f87c916be 0x15dc4d0438581f6 0x26dc1f687d28a5b 0x1d1c2e18687120e)) (q (w 0x1b063ea89e702ba 0x1b023f4c4ef0b01 0xe161c287d101f6 0x1b0627783c916b5) (w 0x22e25acc443151d 0x97c3e44b5f9186 0x120c5a84385870a 0x124517865896cb))))))) (q (q (q (q (q (q (w 0x110458287e2945f 0x256c12a87e104ea 0x3ec3ea81490ed2 0xe143e380d30fa2) (w 0x14e419284d496cf 0xadc243894e864b 0x241c4b9800896d3 0x2d443438689008a)) (q (w 0x279c1f685c31362 0x2609f84430fa6 0xfb4344862716a1 0x2ce43f187d30b86) (w 0xe143e380090ed2 0x3ec3ea87d10886 0x2972004cb670e8e 0x2a02313c68912e6))) (q (q (w 0x2d045ab49a7934e 0x1f4c4f387d9044e 0x29843e487cf0fc6 0x1afc218829d006e) (w 0x28e4472825504ae 0x36c07d87d50f16 0x29761c287c70012 0x95259ccb33094d)) (q (w 0x13a450d4b4181b6 0x1f3c5abc7e30fb2 0x10c413a803714c2 0x239412a82570d7e) (w 0x2406d878b1472 0x29743f083850f8e 0xe161888b3e8013 0x133252ec9e70fa9)))) (q (q (q (w 0x256c3a34b3f832a 0x1f4422084430fc2 0x3ec3ea8009083a 0x2dae1dc835496cf) (w 0x6624ddc9bb0b31 0xa42e24b6d8d7e 0x241c31283f707f2 0x3cc07a868704ca)) (q (w 0x1da42418b510942 0x1f2c3c482cf02a2 0x10743e883ed020e 0x1f5400482410fa6) (w 0xcba5b7cb6701f6 0x13ac272830706ba 0x4bc0b783e50fbe 0x18ec07b80c1027e))) (q (q (w 0xd542f486430bca 0x27c26e85c50b82 0xfe42c082f50052 0x114483897307ee) (w 0x26c434386890642 0x1f2c3c48b510942 0x4641f6833b0faa 0x1f4c20e87d1020e)) (q (w 0x9045b38b6f13ce 0x45c07d87d50012 0x13943ef41198012 0x241c4db43078fb2) (w 0x57425087470d0e 0x1f4c1f687d514ba 0x17a63e3841d0fa2 0x17a4221815d0e8d))))) (q (q (q (q (w 0x4643e3825f0f92 0x3ec3ea841d0fa2 0x25cc3f440098012 0x17a624386c08233) (w 0x1bfc1e586270949 0x283c458462782ca 0x230c350819d141f 0xac407586cb04ba)) (q (w 0x13a451586db0b02 0x189c3e74a5d864e 0x189e07d87d50012 0x189a5b3c2751435) (w 0x189e07d87d513ce 0xd7628d835d0a89 0x22f41fd824b0981 0x120c252424b920e))) (q (q (w 0x13a4113858096df 0x89e4f387d90fc6 0x1f1a5b8c6cb0b01 0x3ec3ea825f044e) (w 0x189c3e480090f9e 0x189e2188b34844f 0x1f8a53fc4ed14fd 0x1f4c4f387d914ba)) (q (w 0x89c3f080090f9e 0x1962004c0fb0faa 0x1c8207dc0e3019e 0x15ba113c00904c6) (w 0x2bdc3e34b738772 0x1d1c004872104c2 0x2dd622084490fa2 0x1f6421884e51669)))) (q (q (q (w 0x26b42504b778b42 0x269c51887de935b 0x1c8413087c716ee 0x1a8455d4b778012) (w 0x15dc2c086cb1186 0x2cc437785ab0aea 0x1f4c3ec84e50a6e 0x14fc2c58aaa9577)) (q (w 0x16c44bb85af094a 0x1b2c36a88cf0d1a 0x64c3eb84eb0b02 0xb0c15f81d503ae) (w 0x16d43ef8abb0562 0x1e243ee8ac316ee 0x1f243c587db0f96 0x9843e387e3044e))) (q (q (w 0x2a1a0ebc0090e42 0x1f240eb87e116ea 0x13842a24a87844e 0x153c1e383c10a36) (w 0x2aae25b81c88783 0x24c05581430269 0x2aac28d838904aa 0x8dc58686ff0782)) (q (w 0x9843e3878b0fba 0x1f7c10080090e42 0x13a41ae40938a9e 0x5b41f287cf09da) (w 0x1f7c10e80930ada 0x13742a7813f025e 0x1aac2c082bd0516 0x186431686af0c56)))))) (q (q (q (q (q (w 0x172c2fc85e312e6 0x9a434886890386 0x2684250850703c6 0x16ac10085351192) (w 0x160c5ba8a87116e 0x1f6c3c481d70fc2 0x98411387c90936 0x24e00487210fc6)) (q (w 0x1f842c18b751341 0x1f1c0498275053a 0x1f24004872104c2 0x16aa049c7e3044e) (w 0x3c42e741358a7a 0x19441b0882901da 0x7460e883aa8287 0x233c461853d0646))) (q (q (w 0x87633984d483af 0xbec4aa4227882e 0xa2e13187c8846f 0x1f4a049c9e70125) (w 0xa6c3a380b513ee 0x1b8c33280090e42 0x1f843f185830b2a 0x1f5a1aec275053a)) (q (w 0x2984270824f131e 0x1f3c3ec841911ae 0x13741ae87d116ae 0x9d404987d51436) (w 0x1e2c14e87e10532 0xc3c200435d8fc6 0x1da21d5c4190713 0x230c4f883c182b2)))) (q (q (q (w 0x1f5427485810d96 0x1c843ec87d30126 0x7844f5454f8012 0x130425e85ab0572) (w 0x22f4467849114ea 0x40c36686cb0ed2 0x12cc270825d0b02 0x19643eb82f5034e)) (q (w 0x2bc446b83ab0802 0x1f642a787cf0832 0x1f543e587890fa6 0x1f7433a82c30126) (w 0x10c43f185830f16 0x113c3e8843d08a2 0x1d1c14e87e106ba 0x1a844fa435d8536))) (q (q (w 0x2d7c2f8454f9186 0x124447345e3821a 0x17c622787d301de 0x28ac315c4910fa5) (w 0x19ce0778a3a8ccb 0x139452581630e8d 0x16e43ef87d30fb2 0x2ac3e885b70fc2)) (q (w 0xd7404987d504aa 0x242f887208d5f 0x269c3f045f18fc6 0x64c0b187470be2) (w 0xb1415f81d50ed2 0x1abc3c587dd0586 0xd7412a80ab04a6 0x17c604987d50fa2))))) (q (q (q (q (w 0x29412e82030351 0xb940b180e70026 0x2412a89d90be2 0x1abc1ae80930faa) (w 0x17c623185a48353 0x1f3c357c3e30ae5 0x137427584ed0fbe 0x1f5c2f887e10cca)) (q (w 0xafc0ea819303de 0xac416d82530586 0x1f8c1ae878b0fba 0x1f540ac87690352) (w 0x28bc12e41938126 0xccc0ea83530bb2 0x12b4095801704e6 0x10641c2845908c2))) (q (q (w 0x3bc36d87cf0756 0x66431587d30fb2 0x27640f380fb019e 0x1e2c3ee825304aa) (w 0x6a43f180090e42 0x1f540ac876902c6 0xd740c982e50126 0x16ac24883c081f7)) (q (w 0x14dc2c086cb119e 0x1f7c3e987d909ca 0x16dc3f085830b72 0x24c3ea80fb0fc6) (w 0x3ee09981448127 0x1c8404982610f8d 0x9d455140938012 0x1c84049828a8257)))) (q (q (q (w 0x137c25f40098012 0xfbc5a840938966 0x1d32099c43508f6 0x51605580b51182) (w 0x20ac27588ed1549 0x209c0b1874c8327 0x20ba0ccc441089e 0x1b342c081a989c2)) (q (w 0xbb40cc83f7120e 0xa2e415883d05d2 0x94c0db81a10ce9 0x2426e8233031e) (w 0xfdc48386cd0b02 0x1e6441e81990516 0x1f9c17482ed1066 0x2bb4514419984c2))) (q (q (w 0x24119818705ca 0x6642da829d1586 0x9843f388330f32 0xd420141999072) (w 0x1104559428b8802 0xf061fd881e86bb 0x23922ecc4810b85 0xc4420445f18836)) (q (w 0x13bc4e740df81be 0x206a315c2e905d6 0x942332c82b061e 0x2b741a146ff831e) (w 0x1a7634e84c08fb7 0x2c9246bc0790235 0x209c3a689f58886 0x28a640f816902ba))))))))) (q (q (q (q (q (q (q (q (w 0x1012517c69d0b01 0xe4c2024a3b861e 0x2b842014a618806 0x2a8e06d87e6950f) (w 0x13bc32586d50b01 0x19c0de462b8c56 0x2aae479881e954b 0x2aaa55dcae309a9)) (q (w 0x15ca555c0ab01b6 0xc3c2044add8466 0x13cc3e54ae181b6 0x2cc6270858095db) (w 0x14c25abc4f50f95 0x16dc4a141f383e6 0xbac3ed858096bf 0x54c24c47db85d2))) (q (q (w 0x270614089c096eb 0x2dde10c83cd0ab9 0x1bf25bcc8f10b61 0x1bc17346fd80f2) (w 0x120c2504b7b80ce 0x2b8620e8ae096fb 0x16024fac9f5103d 0x36c1e04b7f89da)) (q (w 0x1d340ad87048783 0x1a341a085c30796 0xbac2c086d50c96 0x2dec3e54b8185d2) (w 0x2e1606387cc9707 0x97c3e587e716f6 0x2e1e1f1835a96f7 0x95a5c4c4811081)))) (q (q (q (w 0x2e243e5818f1556 0xba4175825f0fce 0x28e44fa4aab9046 0x1d34208866f120e) (w 0xbb41758a771712 0x21024fac8271046 0x28e641182eb13d2 0x1d325c4cb891045)) (q (w 0x1f9c51c8b8b82ba 0x209c555880113ea 0x102421889b093eb 0x28e641182ed05d6) (w 0x2e2451c80c91705 0x27d64fa881f104e 0xee41e5835b1035 0x27d40b28705094a))) (q (q (w 0x2e2420888c30d0a 0xbac4138aab1002 0x206a4fac82305da 0x139427488390e52) (w 0x230c3658581105e 0x3fc07c841505ce 0x1ca617682eb01d6 0xfec12f8aa3103d)) (q (w 0x2ac17482ed0cc2 0x2a8e12f87e69473 0x1044555c4911081 0x1dbc4008a391186) (w 0x1ca408d815302d2 0x27d441182ed05d6 0x2ac1e0472996f6 0x20021e0c2e905da))))) (q (q (q (q (w 0x1ca64fa872902d2 0x28ea4fac4e9105d 0x2bb441c4a398192 0x2d5e5ab872895db) (w 0x59c59683cd0e09 0x18ac36a88270c96 0x2bb426e881b0b02 0x1052382cb570e52)) (q (w 0x107c40d4729946e 0x2d5e272882e95db 0xbac29b8abb0b01 0x182255dc4e905de) (w 0x2a8a031c0630bc2 0x6ec2f0c801031e 0x6743e58a2909e6 0x15c48386a109b2))) (q (q (w 0x16043ed86cd0d96 0xfcc27482ef05d6 0x2a8e4208abb1072 0x1354198c1ff0661) (w 0x194c36586a109b2 0x3dc2f6862b0b02 0x28dc20a84110906 0x14176835f05d6)) (q (w 0x13a408382ef000e 0x1c51b89a8800f 0x207c20d88271046 0xbb417584e91546) (w 0xd7e4d48840800f 0xbac2c086cb1186 0xbac1af45ed85da 0x97c400435f85da)))) (q (q (q (w 0x256c51487e70c57 0x110c055883d0e9a 0x241c59283fb06ba 0x208c40f835f0cde) (w 0x206c20f841d104e 0x1c1417482ed000e 0x13842f64007905e 0x1c415835d905e)) (q (w 0x194e571858086bf 0x208a125c24b0d99 0x1e41ad435f86be 0x206c3e583e30e0b) (w 0x20ac27584ed1072 0x20f61af8827000e 0x209c514c1690c55 0x137441e4aa386be))) (q (q (w 0x2aee2318400907b 0x22f41e08b2b0981 0x20ac17782e9120e 0x276c55187e7000e) (w 0x2a8e06d82568783 0x20ac2768aed1079 0xf041af8827000e 0x2dec49c87e6800f)) (q (w 0xd74411435f84be 0x209c2f6882286bb 0x29f455143c18836 0x97c1af87e71056) (w 0x23b41e082ef05d2 0xf0606d8a7286bf 0xbac4d48169104d 0x1b2c461882305da)))))) (q (q (q (q (q (w 0x21041af88010b02 0x27d4270866486bf 0xd7e1af8007105e 0xbb417584ed0e51) (w 0xc5c415882301d6 0xd7c3a783111036 0x2e021afc0070f32 0x192c1fb8b2d093a)) (q (w 0x160436686d5120e 0xd7c40f82e905da 0x208a24ec81b13ea 0x261c2f04665882a) (w 0x31c12b45e18376 0x21044f48b8a8e53 0x2e143f3825f1002 0x20e42f081a505ce))) (q (q (w 0x207c17585ed09ca 0x1e4003831306be 0x208c41787cb093a 0x178651487e6893b) (w 0x209c3e582e7170a 0x194c26c449d893a 0x206c0dd84e9033a 0xbac0188313006e)) (q (w 0x20bc3e5800705de 0x1f9c15f862a8063 0x6ec0de818f12a6 0x12740d2806704ba) (w 0x1e643e580310e9e 0x18a018c0071066 0x2cb429d819f079a 0x1a8432584d509b2)))) (q (q (q (w 0x16043ed86cb0daa 0x13d441c881b105e 0x1400182eb09e6 0xc426e810705de) (w 0xd7441540038f96 0x95c3f340058006 0x241c3a683fb017a 0xd420a866f02be)) (q (w 0x3e43a7882315a6 0x1e6417580eb01fe 0x207c00382e905da 0xc6002882706be) (w 0x23ca031c6fd0235 0x208c17482eb1556 0x18c05581530ede 0x209c20f8031103e))) (q (q (w 0x1784001835f000a 0x95a002c005104e 0x1418e8035139a 0x1e003835f0006) (w 0x20ac0028b7f1035 0x1c3f3824b0006 0x207c17782e905da 0x14415881b09da)) (q (w 0x1362001c35f0006 0xbac0ce882f09d2 0x98c393400585de 0xb143b740078006) (w 0x1407580ef04ba 0xbac46186a1082a 0x16001872705da 0x208a018c9f50b01))))) (q (q (q (q (w 0x200401886cb000a 0x1ac0dd4005800e 0x1f340c78a93034a 0x1c9c27a82610fce) (w 0x1440d87cb0006 0xc0a28726800b 0x1b345ab85808063 0x1f9c01883fb120e)) (q (w 0x1440f82610332 0xc39382e905da 0x1a72002c0071002 0x64c561858102fe) (w 0x9840cc87e709d6 0xc39382ef05d2 0xba451740319056 0x3ac332414585de))) (q (q (w 0x2a4c16181a704ba 0x230c12982570cea 0x16040a286cb02fe 0x20cc3cc82eb0352) (w 0xc440f882b05da 0xc413087e68063 0x1c9c0038801000a 0xe5418f40058006)) (q (w 0x19ea003c3511636 0x218c00b80110036 0x31c06b867a8063 0x69e0c78252828b) (w 0x24aa0d4c32b13bd 0x13419c424b843e 0xd761a8835b076a 0xd7e01a83ff063d)))) (q (q (q (w 0x127622189bf136d 0xe1e1c3842706c1 0x178622085831191 0x67a315c2a90e95) (w 0x199626a84d903fe 0x1a7628488ed0979 0x1bf6220858311dd 0x1692192c4e70649)) (q (w 0x173a3ccc2a30b6a 0x174a3e5c0b1017e 0x6c35a45d38882 0x20be39c8011002e) (w 0x5a41ec0cf0151 0x2262495c3d307b6 0x75249cc4e909de 0x16842ce81f104de))) (q (q (w 0xcc01681b4939b 0x160c143898a93bf 0x27d614285949317 0x2462514c3cb0949) (w 0xe6c197491988c2 0x1e243e687ac94fb 0xa0c4d04a9389c2 0x35c5234aab8892)) (q (w 0x2c6e0f481b495db 0x5e40ba832709b1 0x2cae1418a1a964b 0x1ec4596c53709ad) (w 0x2dee071883a96af 0x1a843d88b250f49 0x2e063ce85810d96 0x13025c1c2630f21))))))) (q (q (q (q (q (q (w 0x98c38e4b8985f6 0x137427b8b809717 0x5e40ba8b569703 0x1b4c35387bb09ba) (w 0x2e0426e87c30b02 0x2b8c26b46a78f12 0x2d5e06b883a95c7 0x2e0607f80f90ca9)) (q (w 0x168c45e85071541 0x1efc2c084310d9a 0xb24270866312ea 0x93c0c789530f5a) (w 0x9740de81bb0562 0x1e8432a81a500ce 0x36c06380d301ae 0x1f0c35387b50156))) (q (q (w 0x1ea2331c7b10f4a 0x107c1dc895992b2 0xc8403c806306aa 0x2c9426c82f50f3a) (w 0x22f4350868d0982 0x5d436686cb0daa 0x1f0c353817902e6 0x1eb43d88a930f4a)) (q (w 0x2a4c2c086630f9a 0x2e0226cc7b10cc6 0x6ea26cc4d916ae 0x1602331c18d005a) (w 0x8cc3dd853715c6 0x98c3d6879109c2 0x1240dd81bd031e 0x29412d86630caa)))) (q (q (q (w 0x1f0c353817902ea 0x195626c871d0f62 0x15b41dc83e312b1 0x14d429b87bb0466) (w 0x2c9426b85070f3a 0x22f4350868d1542 0x160436686cb0daa 0x1eb4270817902ea)) (q (w 0x1f0c353818f0f77 0x257a4acc7b10f4a 0x94c33a8a938586 0x19543da817112b2) (w 0x5c626c871d1706 0x1f0a26cc4d91715 0x1e443d287b10f76 0x1a9c0b887cd09b2))) (q (q (w 0x13661f1856c82e3 0x1e2232ac6450d61 0x2454209417182e2 0x1ac63298b248d4f) (w 0x1eee28382750b45 0xc6248ac3830681 0x12044fd4959872a 0x5d45964ae38b06)) (q (w 0x12042d5417582f2 0x11044664b258b06 0x2cb61e584a6919b 0x1ac25c0c28d034d) (w 0xc3c20346b189d2 0x5c4130878c9707 0x6260c481be9717 0x1ea43b28b610e85))))) (q (q (q (q (w 0x1e340b4815102ba 0x1e44130871d02e2 0x1f0c0b8878d04be 0x5a412f8790971b) (w 0x1e425c7c1710f1a 0x5c43c6825f02ba 0x2e2c5c7871c9723 0x26dc5c88742971f)) (q (w 0x2e2c38e8b8f0f52 0x2e2e0b8878d07da 0x1ea43b284830b85 0x2e443a1816902a2) (w 0x5c43c682610e3a 0x241c343825f0f22 0x2e2e0b8878d1716 0x15fa5c7c4690b41))) (q (q (w 0xdec22b4b938b12 0xe6c2bb89a888af 0xee42524ad195a2 0x2e5e22e8400972b) (w 0xd6c1d68339002e 0x1e418784f506ae 0x1ed4358879d083a 0x2e343df8b8b0f42)) (q (w 0x1e34130871d0f12 0x107454b478982e2 0x1e24358879d0f6b 0x1efc5c587a10f62) (w 0x1e34130871d171a 0x5d43e146b182e2 0x160436586a10f62 0x5d635887ad09d6)))) (q (q (q (w 0x12841c18437156d 0x1a3455084c1157a 0x1b2c36a88bd0d42 0x1ec427085810d9a) (w 0x1ac43b287ad0906 0x5d45c881510e86 0x1e4438e81690f52 0x5cc5c6825f04c2)) (q (w 0x1e343ca81c102f2 0xf3c47c417182e2 0x5d621885a482e7 0x1e920bcc3970a61) (w 0xb7412e417182e2 0xe00187268383 0x193a25ac2ef0969 0xe640f942ef85de))) (q (q (w 0xd7e1c9835e83e7 0x28e20a2c0db0289 0x10643754393883a 0x193e2708a588733) (w 0x2b3a358c4e11491 0x98400146eb89c2 0xe1e27d83868e3b 0x2a62043c45d010d)) (q (w 0x64578472789be 0x6660cc80028e87 0x1a6a3b2c4fb1509 0x13ac34e469b86f6) (w 0x76e0ec81da8d3b 0x125a0ebc48d03ad 0x174224ac49506da 0xef40eb44978896)))))) (q (q (q (q (q (w 0xef60c38ac283af 0x1746219843f06c1 0xc9c1f880ed0829 0xdc261831a8f13) (w 0xc9c26a403794c2 0xd023c6c4b30987 0x1e4636a864b14f2 0x16923cac88d15ad)) (q (w 0x12c23cec529054e 0x67a3d0c3e30832 0x3b420947a5807e 0x19c0d281ba8f53) (w 0x4c00580e88f5b 0x3b4195899681d3 0x1ec60b888b90822 0xfda3dfc3270829))) (q (q (w 0x2314483844b1396 0x165401486208f87 0x231448383f907ee 0x1794060462182e2) (w 0x2a8a060c1710b82 0x2ce22f2c0db16da 0x101a47cc4490796 0xdc4178899788e6)) (q (w 0xc6c2034a3986ca 0x121c241887894b3 0x1ddc240878694c3 0x15ec2094a6194c2) (w 0x3fc07c8a3894f3 0x95c0bd829b053a 0x1f32542c0db16f6 0xc6c4cb4a9981b6)))) (q (q (q (w 0x107406d836906e6 0x226a4cbc29b053a 0x68c12e4aa18db6 0x19d414d829d1472) (w 0x2a8c0bd8b7b132e 0x36c54282d91532 0xd9c2168a58932f 0x5444cb883d025a)) (q (w 0xa3420e8b7b01b6 0x10b654c8a850536 0x265e0bd80db1471 0x95252cca611669) (w 0x972216c0db085a 0x2a1616181a10226 0x2e1457e80f900c5 0x46a54cc42d01b6))) (q (q (w 0x10b406d806701fe 0x2dec54c86c5159f 0x2dec55289969533 0x2bf24cbc29b053a) (w 0x63c0de899700f2 0x25424cbc42d05be 0x754104861d0672 0x2bf4543837306da)) (q (w 0xa7414682e11472 0x61c0c7817b16f6 0x5940ae81af0356 0x2a8c0d6811b009e) (w 0x36c12a842d01b6 0x142453d8a3e85c3 0x254643a870d079e 0x1b342418a6314f5))))) (q (q (q (q (w 0x25464a88581166a 0x7544a88535041d 0x2546436887310ee 0x120c37d83cf0f05) (w 0x2344a88b351672 0x2bf4543898706da 0x2b3c4728a390862 0x6cc0b2815105b2)) (q (w 0xa6c16f899709ba 0xb845a0829d051a 0x5ec0bf818f030e 0x2dec2168a991546) (w 0xf2c429408d81b6 0x6c36c428d879e 0xb8638980170022 0x1572216c4690b45))) (q (q (w 0x4d20fbc1f703fe 0x7743b241358aee 0x27ea234c5590aba 0xa042ca476591e2) (w 0x33c3e68afc91e3 0xe0c286893e92a3 0x265e0b884c1097e 0x28e62c484890b55)) (q (w 0x28fe07784910d4d 0x298e077848b0825 0x24fa323c647065d 0x2a1e0b88489091a) (w 0x2a66252837b0941 0x27aa03fc17100fd 0x5c440e49eb82e2 0x17060b885c0903b)))) (q (q (q (w 0x173a2e2c1710b89 0x5c42e345cf82e2 0x17360b885cc8b8f 0x1852309c1710c25) (w 0x5c4308461582e2 0x172e0b885ca8c23 0x20a20e1c1710385 0x5c449f482982e2)) (q (w 0xc160b88304927f 0x1f2a0a1c1710285 0x6940de417182e2 0x6044f547cb80ce) (w 0x2b3e2e68612954b 0x2b5e32e8215127d 0x16fa578c4a51532 0x2d062d185a10a42))) (q (q (w 0x2db60f781e70ad9 0x19603285c10bbd 0x17063088605033d 0x1b1211bc4b3046d) (w 0x220400d8011002e 0x18462e783608bbf 0x2e2e1f185210ae5 0x10c422085a30e79)) (q (w 0x6f401781b6971b 0x183433e8452805f 0x16ac1ce85589723 0x1b7c36588cf0a7a) (w 0xc8c208453d8da6 0x5c41774b99891a 0x249a177c3270652 0x73415645c58b8a)))))))) (q (q (q (q (q (q (q (w 0x27c06041cd838a 0x11fc23d86508183 0x249e17b8610855b 0xc4406c841d0811) (w 0x102401683529737 0x3bc2094b9d8622 0x8cc3ee4b9f8922 0x140c2cf4ba19142)) (q (w 0x1944322832e9747 0x218c525875c974b 0x2e9e05580db01a6 0x2ea607c80ff0c69) (w 0x232a5d0c4e51741 0x9843fc4bab8b06 0x2ebe18784c6975b 0x14dc4994bb18a06))) (q (q (w 0x1446288893e9267 0x2eb25d9c3210e4d 0x140c0e7859f1402 0x175c47b4bb5914a) (w 0x175e2db85df079e 0x229428182df0b3d 0xb841088ba10bae 0xda41b9836f0462)) (q (w 0x8cc45088a90a6e 0x1e022ebc8a50fba 0x21cc51f8bb782b2 0xf3c440841f105e) (w 0x230c46786df11ee 0xda42c086cb0da6 0x20be29b837306de 0x2ec4258816308e9)))) (q (q (q (w 0xf3c446888109ea 0x23dc23c85090772 0x233c36f89fb14a2 0xdcc1b486cb0da6) (w 0x11d62c1858d0a6e 0x16025dcc1690119 0x22a45d0882f08ea 0x8c417082331142)) (q (w 0x1f741b4837306de 0x1af223ac5d70422 0x21441e688f70232 0x8c4170821108ea) (w 0x14dc1b4837306de 0x22a43ee82331142 0x173c323411985c6 0x46608c889685c3))) (q (q (w 0x22940e78a011745 0xf362188b3885c7 0x11d606380d70c69 0x175e21885a31149) (w 0xb8c2db846f0b45 0x140c1b98369114a 0x191e12f87f888df 0x73c44689210991)) (q (w 0x1ce235ec50303a6 0x54c39c482f84c6 0x2ea412e82cd04c6 0x98c3fc873913b2) (w 0x204c0e981cf04be 0x175a47bc2750232 0x220424084a1116e 0x21cc281827511ee))))) (q (q (q (q (w 0x464409821105ae 0x1a3436b8637119e 0x3f412e45d78daa 0xadc3c0882f11ef) (w 0x46440985d70562 0x1fe427086bc8baf 0x464409825f0b02 0xfb454e4ba1912e)) (q (w 0x36c1418863114a 0x2d1412a875d0156 0x101a54ec2750a06 0x2e8e0bf8a2d945a) (w 0x2e8436585d71151 0x77c0f184be8baf 0x22345d8885083bf 0x22c25d0c4e109d2))) (q (q (w 0x2ec646188cf1176 0xaba499c4df1265 0x72c129825701a6 0xc9c50741cb83a6) (w 0x175e2eb87dc855f 0x22ea507c2b111ed 0xb5a5ddc0eb1422 0xac431b8907153a)) (q (w 0x160412e86d70d9a 0x1ce45518863023a 0x97c13181b10ff2 0x175c26e82110012) (w 0x21cc45481191026 0x131615884c48363 0x175e46186a1055d 0x13843ee86bd0c8d)))) (q (q (q (w 0x2142323c89709ba 0x2a7620f8873064e 0x95a5dec6bd0fb9 0x1fe439c81a508ea) (w 0x2412f82630356 0x4660d881191026 0x21ca0d5c5830b25 0xc0c3d841b18902)) (q (w 0x19942e68608977f 0x2f0e21a89ea9783 0x16b25e2c4490eb9 0x2d1e29b8583168e) (w 0x27ea5e3c481093d 0x1a942614995932a 0x27ec4ca86ef0af6 0xfea4cac3270a6e))) (q (q (w 0x5843ae4bc985f6 0x22041f48b390892 0xda61dc836f06d2 0xb8a1b7c4f70fb9) (w 0xdbc2b5436986d2 0x2f2e08c85030a0a 0x13745e583691759 0x140c282856f0ad6)) (q (w 0xda645088130232 0x192c1a2832710e5 0x15ac26e85810daa 0xf9c38980610772) (w 0x14142b783e310a2 0xda445081190a06 0x12921b4c739112e 0x160459d83b90362)))))) (q (q (q (q (q (w 0xf9c2708bbc87cf 0x140c28281190ada 0x29fa1f3c897175a 0x120452e4bad8882) (w 0x2ef644b887314bb 0x16e444083e71151 0x12f21f3c8a11026 0x286a5e5c4c1030a)) (q (w 0x2f1613a829b178a 0x22a42da8bbd1149 0x228440985b91102 0x12142a085aa977b) (w 0x2ef41b78850979b 0x228439c836907ce 0xfbc244841086d3 0x404091436f864e))) (q (q (w 0xf9e01384c08247 0xf0c17c8acd094d 0x1ce41318368977b 0x2f3e1598ade86d3) (w 0x2f461cd81350821 0x10b628182a90859 0x2f4e07680f10b9d 0x2f562c382790b25)) (q (w 0x2ed25ebc4e5112d 0x1ce441788130b6e 0xda2417c8a51102 0x160c4fd4bb597ae) (w 0x233c44b88a917af 0x20bc5da85810d96 0x189c2d1482f86d2 0x98440987f91402)))) (q (q (q (w 0x140c0e78bb504c6 0x2f664528739105e 0x1d745edc4490941 0x1a34585886315ee) (w 0x2cd25eec5810daa 0x2f743fc4bdf8882 0x2ed413182611026 0x20be39c882f17b2)) (q (w 0x22025ecc4811151 0xb8c2db88a90362 0x98c13088130ff2 0x6c6452882f0e72) (w 0x143c2c8837b0ab1 0x1b4c36f86cd118a 0xad4159861285c7 0x22a42488bb697bb))) (q (q (w 0x20bc39c82631026 0x2bbc3c04bb790e6 0x22042dd8487178a 0x1fe45da88a9176e) (w 0x163413182611026 0xda42a6882f0362 0x22320d8c1190e72 0x69432784750f9a)) (q (w 0x1f0a1b4c1b1033a 0x5a40d845bb87da 0x1f0e5d381b08e73 0x15d40ce8a111195) (w 0x14dc54e84c309b6 0x20be0d8841f10a2 0x12a2446c19b0369 0x46428185050b66))))) (q (q (q (q (w 0x7fc305819e8953 0x16b41b089850dd6 0x72c2c185bb1242 0x122415884a9114a) (w 0xda420888a104ba 0x2e64193882f0f7e 0x230c35088cf112e 0x4741f686cd0d96)) (q (w 0x106c42888630b02 0x13e40e981cf083e 0x18d20e5c1b11066 0x69423a83698152) (w 0x54c166812d04ba 0x73c2168b571752 0x10b60d8837303a6 0x19c037812d06d1))) (q (q (w 0x74c08d815302be 0x218a1b4c1b106e6 0x6c408e8ba916f6 0xda43e188a4823b) (w 0x21cc08e81cb085a 0x204a0e5c7390012 0x72c3fc825f02d2 0x72e45488810362)) (q (w 0x13a445084d910a1 0x464281850509ca 0x225c0e584dd1102 0xf0453b846e8397) (w 0xda60d8858d053a 0x10b62b68b950395 0x14dc4fd857509ad 0x23dc0ce889708df)))) (q (q (q (w 0x233c35081cb0902 0x253c44b44a98362 0x72c24084a90562 0x13dc21644a9919e) (w 0x10b608c85030a0a 0x23dc0ce82af112d 0xabe0d886a11186 0xac445d88b1112d)) (q (w 0x22842168851055e 0x230c0e584810952 0x1b5434686cb119e 0x5944e18712855f) (w 0x2292216c1cb0362 0x1602254c56f0b6a 0xabe4548009055e 0x22943e18bc504a9))) (q (q (w 0x2a21b4c1cb06d2 0x11d431a895b025a 0x97445281a516ae 0x2415b811d1456) (w 0x73c1b48813059a 0x12040d8837303a6 0xabc3c081cb1152 0x204c240842c823b)) (q (w 0x160436a868d04be 0x4743fc81cb1152 0xee44c584a8825b 0x22840ae84a50eba) (w 0x4642818505025a 0x97c40984810362 0x1b5434686cd118a 0x22a408e87f90b02))))))) (q (q (q (q (q (q (w 0x80426b41198396 0x36408d411d83fa 0x5742e1875c825b 0x21ca0e7c1cb0362) (w 0x74e32381198232 0x74c409815d0361 0x1af427088968363 0xabe3ee811909ba)) (q (w 0x241c3438bd9039d 0xfb43ae87f9136e 0x21cc0d882af0396 0x225a0d8c1d31026) (w 0x13740d888631742 0x11406041198232 0x173c19684148363 0xaa45c741cb97a6))) (q (q (w 0x2b341fb41cf8b66 0xe8c48941d38602 0xb362468411055f 0xda630b868108a9) (w 0x12841cd84330ca1 0xfb425284111532 0x10b628b859286e7 0x5da22ac29d0c55)) (q (w 0xcc073447584d6 0x1d8a254ca731586 0xa6c3b144d99182 0x140e2c3859289f3) (w 0x227a282ca690f09 0x58c3bc45878ab2 0x29cc44846178296 0x9a410082bc8c57)))) (q (q (q (w 0x18d650d89131456 0xd82323c5cd02ed 0x122424685830b76 0x1af6140842c8d03) (w 0x19140518ad5065d 0xe8c1b086510b9e 0x11446789130b06 0x1ce603486828e27)) (q (w 0x1d7629084f10ae5 0x1e0617e83230c21 0x16fc2b1856106a1 0x126c2188b8d129a) (w 0x1cf422187190552 0x2d0c3b145618882 0x17bc00080f68b7f 0xe0400185d114de))) (q (q (w 0x29344a747c38866 0x113430847dd88de 0x1bea3fcc0bb0876 0x1cfa409c15302ce) (w 0xe8c2ac482f8b7e 0xbdc1b048338736 0x218e2c58a9e90a3 0x16bc1d1858906c1)) (q (w 0x28e453748738b62 0x2206193832b0a6e 0x16c42c483a306d1 0x162436148978b5e) (w 0xbec17b878105de 0xd42177c0b107da 0x228620f83e309e2 0x186a452ca730e45))))) (q (q (q (q (w 0x27742d584750746 0x129223acac70af2 0x9a42d748a98736 0x22a42e849218b16) (w 0x186c25a494d958e 0x19424eec323064e 0x132a508c44b0872 0x51a54ec52109e2)) (q (w 0x4c609887f9074a 0x205440688a11009 0xfda1d2c80b0e4a 0xe0c2cc485190a2) (w 0x104401481b0953f 0x1b2c48388c307ee 0xfb42c08a270d9a 0x1a342e141b18006))) (q (q (w 0x6c42e1c5810daa 0xbdc19487808363 0x2b360a987408f03 0x2b562d985b51015) (w 0x2bbe40c85b7110d 0x22144058ac30fe1 0x3e407f8682971b 0x1fe605787f8971f)) (q (w 0xb86014878105c1 0x20621a3c021068d 0x7525d0c7ff14e6 0x46404241d58232) (w 0xb0608c82c0810b 0xa5a30ec1190c39 0x46414942978232 0x266e08c899a8527)))) (q (q (q (w 0xa3a33ac1190ce9 0x4640f5428f8232 0x254e08c895283d7 0x2672532c11914c9) (w 0x464008499d8232 0x5e08c80168023 0x2c1a00dc1190035 0x4645904b078232)) (q (w 0x2c3608c8b0c9643 0x92a4e6c1191399 0x464495424b8232 0xd1e1bd83468233) (w 0x173c1b08379094d 0x1712495c0290006 0x1c6a5d3c003013e 0x2ea6475873102b2))) (q (q (w 0x2ed60ae81690ead 0x25d25dbc8c10ead 0x443644bc58882 0x2f86081825c97b3) (w 0x9dc47885bb127d 0x282c2cc4be3918a 0x163c5484a0b94f6 0x172e2e58aa88b1f)) (q (w 0x285a548c7f907f5 0x2aa639e888502a6 0x2b418081cb06c1 0x2cbc1fc83f71566) (w 0x52c3af4b2f87da 0x2d426c4be5902a 0x22bc40c8bc50156 0x5fc58944d98e7e)))))) (q (q (q (q (q (w 0x2ac05a8a7b0ec6 0x14242c089750d9a 0x1e1c0ac88189627 0x171a26cc4d9110e) (w 0x105405d80af065a 0x125c46183f90ca2 0xfb436686cb120e 0x282e4628a0a892f)) (q (w 0xd5411483950a65 0x8cc1f184f70ae6 0x2f9c190841497cf 0x18433088571186) (w 0x17cc38b83f900ae 0x58c3b1816b016a 0x1cfc1f688ad0b72 0x221c40c80ef1626))) (q (q (w 0x1364241873f115e 0x1ff226cc009096e 0x98439245f384c2 0x1cfa5f3c7e51627) (w 0x13645f4c7ff04c2 0x160450586cc89b3 0x2ac4ba4a0b8a12 0x1e1c0a8881897d7)) (q (w 0x5a44434bed89b2 0x2fb424184d917df 0x1e427b8b8689b3 0x46c190866c97db) (w 0x19b620f80791006 0x133226cc4d91031 0x1d025f8c18f09e6 0x2fce30b875702b2)))) (q (q (q (w 0x224c05a84f90dfd 0x2426c80ab0e7e 0x13e60d0867489b3 0x2f6226cc4d912e9) (w 0x2fa25ecc01b002e 0x149426444d989b2 0x95a5fac4f30316 0x14942654bf782f6)) (q (w 0x29825fcc4f30316 0x13645f7cbef02a2 0x242c3df880e89b3 0x2ff605587cc97f7) (w 0xc6618c806f037d 0x95226cc4d91031 0x2fa414e89750156 0x63c56144d989b2))) (q (q (w 0x24960a8892497ff 0x1d2a26ccbef09b1 0x6440dd4c0192b6 0x136626c88189807) (w 0x1992602c0790369 0x13d42664aad955a 0x1bac4954c07831e 0x22743b180af092e)) (q (w 0x29843e688930292 0x2ac45787e30e7e 0x1a3436586a112ea 0x2acc1f683f70daa) (w 0x98c2c086cd120e 0x125e26c847f08f6 0x125c495c25f0ffd 0x98c26c449789b2))))) (q (q (q (q (w 0x19b44564ab38e7e 0x2714505888710ae 0x25d4055849707da 0x1b2c46186cd120e) (w 0x224c55980090b02 0x25d405580090f9a 0x19b613a8254892f 0x98c604c25f0e45)) (q (w 0x303613187229817 0x136412f84970ffd 0x107c03c8802892f 0x125e24b88ae981f) (w 0x304627985210995 0x1052609c2630e7d 0x107c5f64c158652 0x305e25984c097db))) (q (q (w 0x68453082cb11ed 0x9545fb899d0fc6 0x18a60cc9750156 0xfdc4e28835123a) (w 0xfb43e6897d1126 0x2d5c4a48beb106b 0x125c5598c190012 0x1cec05c87fa892f)) (q (w 0x1c6405e8722938b 0x2b343ab4ab3938e 0x53c37c496d92da 0x56c37d4acd8292) (w 0x1aba37dcacd0e82 0x3c3b84acd89ee 0x125c4954beb8032 0x13dc0de449789b2)))) (q (q (w 0x13d40dd4235846a 0x98c40b44d9831e 0x1e420f811a9833 0x307613187e49837) (w 0x25aa60fc2610e61 0x3fc4a34c2184be 0x31406886c4928f 0x88c11681d4818b)) (q (w 0x6e627b81b901a3 0x1db2611c25f0e49 0x1a0a612c9250292 0x1f843c288170a8e) (w 0x184f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(2,67),(3,586853704731496090487578239174),(4,168),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,1044931881915957381),(24,981901280825409620),(27,70427898945368676967424148),(49,68916741616796746657218708),(50,21763099804354644795244548),(63,3166850113202627131669033295454382120826470417),(66,4422080338314117699579800034803847),(67,77380587593325485431103688),(70,8265100717857529208985),(73,13134590746619634556964),(77,2576121061608684873056210097700872),(96,163423802254450953630540414980),(98,8264848494286016135264),(104,1085469776657326242),(111,8117540287063193264261),(116,954862087519248519),(125,708130115659372115451963482134),(130,86871620378757),(140,1013429776953188487),(142,13208337187768711503919),(145,117108659953811),(149,12147204133),(150,7969952790685863182469),(152,26125523834747035747821853432657438059536396206086),(153,563003285842878486),(154,14093884491595489370191),(161,465523892125557326400555437718122614956036),(162,815235655193903188),(184,15089819494550180372486),(185,1932106369059242001),(186,1153060608666992733),(187,1819486138784964626),(188,1135039063399309484),(194,1315111018065862660),(196,8560081978854747472005),(201,138553766846531),(203,810742502202318980),(204,106110388969539),(205,1026919682631049348),(207,161631296610310),(211,125906699329705),(212,103367843513969610435764303),(213,1711437685778645052),(216,2109610787560546441577093042208789),(220,596747854320938922644857962632),(224,141300197539990),(225,1769972931565568044),(228,1026924081684324520),(229,8296352310013454361379438493581316),(230,864795044384989340),(231,1139543211976859805),(232,68629144009654251201440942259461283910),(233,881516070503235683983752314957),(234,102266259734690),(235,15237582624165011775561),(237,114861087508177387602190381),(239,13134550210374361653293),(242,130870204740245898366582796),(245,633901471333153050184327495884),(246,9298023809293577584788),(249,138554573168781),(251,13577312602188096593959),(253,13208337187768912715823),(270,12654961887705280823366),(275,272378244514564324466885181462),(276,8560158544446727987336),(282,8892235959972979155080),(283,257522661737839327822798422036),(287,11953940565911115702276),(290,314474552673922235021151223861),(293,869296994543542434),(315,1711436584052072507),(325,120960776315013),(326,1080973868241920017),(327,869298643609600157),(329,851279847053607069),(331,1139514621251829917),(335,1950072384023330824),(338,7084401004151520624668),(342,119687567288493311217205314),(343,14093884498192559104071),(352,869299742987010207),(355,13208364209916567396422),(358,115465033918169381509677135),(368,1182078345683406502083690742530483288358928390),(369,113945870734198511432958029),(371,80273342496835),(375,37726427255218218923819748748294928732881879736326),(376,887298196832829572),(377,896305396087570564),(386,28110329535436439895031814),(387,16107503721),(388,12027664488512367419431),(396,4706043976286440924873786215661721),(397,1026932878649892996),(398,1026937276696404100),(399,1026937276964839556),(402,13208377720165357969481),(407,12027736546106405347334),(408,13503584177088541343783),(410,13826064583),(411,13423403142),(412,13826056326),(419,812120101273960655710389968901),(430,8818588621107931717828),(431,125359158239381),(432,15053020595190753755202),(434,923326993851793540),(436,2515281263158786803703400460992540),(437,932334193106534532),(439,12618144960200965808201),(440,986377388634980484),(441,8032705816200787119291908095647810),(442,119860593524899),(450,7859218307238809895077),(451,15053034108739421585474),(452,1031445275444158665),(453,129661279064764051601522700),(457,1031441426146336915),(460,8892362091552025682056),(466,4016402432051002475596771664330776),(468,4612235510914549719069),(469,1031448024491663561),(478,1139516820744937641),(480,1139527816666587289),(486,121503014985808),(499,107598235323386771133341701),(533,126035018123768025208995866),(534,14020088513049668321325),(554,1139514621720789020),(555,105181121517887267174752284),(564,500916249433740747871160036878566971506754),(567,945894393560867997995703713830),(568,1135030266232471708),(570,63473212897509327714118340331534966802),(571,12618126945802657652809),(586,15034212510),(587,38085074496031039651766357),(590,3579091735399373381661),(596,76472380379406792505098386),(602,222108194734179),(609,108202919607636519910301769),(610,11140587543),(620,8449514108801221181576),(636,7121294492298605027490),(641,1711436585125773371),(642,9298028299147228971038),(648,20771479616327491572077834781940203566),(652,13429788193594314358860),(653,13429734148748914294828),(654,13429788193594314162220),(655,13429788191944442740780),(662,4612122919274464043068),(663,1080994217999302828),(664,1135039063399170220),(665,1135037413527748780),(670,113945944521174806136946767),(674,13503521126143398363182),(675,106114214781063),(677,16040706222),(679,124825649627337670324174870),(688,294037365889487360497210729440112649347096),(703,1878068121400131634),(707,111230030337156604477898832),(711,1022576255403432186992227033138),(715,12581242475300793319484),(733,15385147574503235821645),(735,1139510221795737628),(736,3910970977696532979718),(737,468427693869408285),(738,19948382936384840604368900),(739,1787965337157812228),(740,38386973855493776128655380),(741,262462633392378466706752110620),(742,1823994134176776196),(743,1842008532686258180),(744,123314344747336099095494722),(745,15385147560759206117436),(746,11400650838089163833364),(747,124825428261900238379884582),(748,12987079838376353505309),(749,15975150612950527803412),(750,4685909894469455069254),(751,1008926177124515936),(752,4686036004055785652309),(753,28412966877232324765974536),(754,8412674663849263308932),(755,3252501),(756,572019281593180191),(757,3252503),(758,57181114916931),(759,3350807),(760,1013430876733087897),(761,138550545711129),(762,3547417),(763,3350811),(764,3547421),(765,3547423),(766,3252517),(767,3350821),(768,3186983),(770,3252519),(771,3285287),(773,3350823),(774,14352044320389790793794),(775,14499618272979467206722),(776,262470492037476332790507159556),(777,1819512527466643500),(778,1842030525603495980),(779,106113408958494),(781,14942340130748496445506),(782,633901471333153050184327233708),(783,14130777965448451899423),(784,38091780385586974664184160368549709326000882597894),(787,121503014985822),(788,3350841),(789,8412584591855373484132),(794,7748667836847930531011633986666526),(795,3547457),(796,3219805),(798,3252549),(799,2990405),(800,1603340298196131876),(802,3252551),(803,19949416080169151068422148),(804,31435650401713008532815880),(805,3514697),(806,124826092304153396034289690),(807,1612345298226036774),(808,14610298737421724516418),(809,2941032),(810,3006791),(811,80273342496875),(812,92368775725188),(813,1026900988382969956),(814,2271892346101135253292025345753104),(817,8560104494653659848837),(818,108209708009455645025157126),(819,2190757759251544686369216355663892),(820,8892402627796626964589),(822,12147916861),(824,7084252354570109820981),(825,4685941416917932957721),(826,869298644079460514),(828,900800198816596040),(829,954843394345042004),(831,864771401797632064),(832,8458775002182810373307018299220034),(833,1134987379439861884),(838,3514721),(839,80273342496894),(841,1080944183911415920),(842,80273342496854),(844,139100368904339),(845,37783433336941040001228877),(846,563012082607079492),(848,3383655),(850,3449191),(851,115465033918161135642271766),(855,77380144848956865694474416),(856,1612349146651205670),(857,80273342496870),(858,684627416702812184),(862,14020088513049668362285),(863,12148121748),(864,62128917299273),(865,1860053722890649650),(866,1008886589873487968),(867,314474553079800153585719427120),(868,810728206269186100),(871,3088753),(872,1139534415280119956),(876,657604719426961424),(877,463922444504735766),(879,3481969),(880,864775251229179968),(884,127558718431396),(885,1612345298225651719),(893,84114653020176),(894,4686036005155297280085),(895,1031427680908943508),(898,70125667467947571225632921),(899,15385071003414905503780),(905,309054892286630592928740262131003897905269026316279812),(910,548917),(915,13208440776058035019846),(916,99516809420947),(924,76169742915970285777748092),(929,7969952817076222886035),(935,887298197302730884),(942,77380587593330982452273328),(946,38387896287281850679541840),(952,711649014467035166),(960,2150158273491421285300415744196626),(964,12618036865012607426579),(966,108202919607636520111628361),(968,933473288400235097203642277958),(970,1026940575633997924),(971,7748766879002470651731933452345438),(972,9335137998564367016093),(973,9445872508401713119436),(974,9445872508950931742893),(976,77380144799411771899814089),(978,161631296610313),(980,12617996332616565071891),(982,1044928033289609351),(984,31240779577655527425639675988981227375052806209540),(986,1139527817472057497),(988,8855301951524280041616),(989,139102985756733),(991,12618036865013211799574),(993,1182075624587667325345406371240467051877425158),(997,1044931881915850887),(998,125906229469332),(1005,57179504140296),(1006,945894394409481280728995782750),(1012,25233858633),(1020,262471398990104467994314973190),(1025,72846082639502610793832584),(1033,123705326026768),(1038,484579372508127609298420768501293839138852),(1040,810695766582026292),(1042,900818887359651892),(1044,983027757818548728225922727940),(1046,122407650373614628820762655),(1047,1139510219982995480),(1048,1080962875139153972),(1049,13577312604388730724423),(1050,246392516695750500000693871326146041929813),(1051,574469467638996422422275620996),(1053,99517144924293),(1054,959366236768223379),(1055,125357748371561),(1057,1026937276695650388),(1064,67797524066767048029186841210625007682),(1073,1720444882952609823),(1081,8276168942867201469388755357417534),(1088,4259615215139240487698559814562109314013085700),(1094,564555066070044689668406050948),(1099,4259615216966928964569845422441027113862021148),(1104,72846230253987597116801177),(1106,9334921779597931872280),(1108,1585320401457242183),(1112,12618036868861838114889),(1113,12618036870511105556559),(1114,846776247090651269),(1115,1720444885033271358),(1116,1540282755446382614),(1117,1720444882952806462),(1118,3416421),(1119,12618009843414641926169),(1120,106115020071060),(1121,3383639),(1122,3416445),(1123,1715924790651093072),(1124,4612235516962065334364),(1125,14093884496544566927422),(1126,12544348973408069525524),(1127,3383679),(1128,3137917),(1129,38388006873161902521286687),(1130,972894630990479493),(1131,7969898756286629200020),(1132,3121521),(1133,314474553079800153585719410768),(1134,8744567407048492089396),(1135,1134975282261262366),(1136,8006697660041149349940),(1137,3137913),(1138,990910679572979865),(1139,3468402264857574031380),(1140,2271904730338006202848682145497134),(1141,106113140523038),(1142,2924648),(1143,4686022494356415168604),(1144,14020088513049064382509),(1145,3468379745758919294996),(1146,977365238222061640),(1147,104464746012825),(1148,4612154446119847567377),(1149,977365238222078024),(1150,1008890435613491230),(1151,1013415479542808606),(1152,123705326305310),(1153,84119082500126),(1154,1540285504695230534),(1155,3416405),(1156,1589821251701587988),(1157,1049444273005068352),(1158,8006751703236677795904),(1159,1062975419631304873),(1160,3579060210201847570461),(1161,1720444885033402462),(1162,99135939067026007887781958),(1163,9445818439365111021737),(1164,1013428677710029001),(1165,8006751703237483102272),(1166,977365240235425864),(1167,8006598580850152505374),(1168,1720444882952626235),(1169,1026943867390058592),(1170,106113139982364),(1171,17614096571487847391846150224063021060),(1172,689132662241525788),(1173,12080627777),(1174,8117540287063462060180),(1175,12751003671),(1176,7379386762146062336052),(1177,38388006967746293205024816),(1178,13134635780416750518308),(1179,9445872508951536042172),(1180,16106987593),(1181,689132665060360244),(1182,8855126288044705611828),(1183,262470492037476332793191841836),(1184,117110606307475),(1185,1153060607593291957),(1186,8560185559446818193543),(1187,104464947290247),(1188,84122774044798),(1189,7305671843998910709895),(1190,67798376537047479086968325727190573122),(1191,14093884491596093440062),(1192,7969952816526467080339),(1193,105015844151461),(1194,257522057164249056065618214932),(1195,1080989265095893016),(1196,1067469673342738564),(1197,139100368904340),(1198,139102516584605),(1199,104465350074518),(1200,3514709),(1201,9297843613625530097688),(1202,810732052009189428),(1203,84119082680384),(1204,8892375584755768656008),(1205,86321931223104),(1206,84119082221596),(1207,127554691555464),(1208,1153060605445120093),(1209,3449209),(1210,468424944620576788),(1211,1720444883154198590),(1212,13423149161),(1213,16040648878),(1214,2793576),(1215,115457101719126400442097726),(1216,77380587593332631719485609),(1217,77380144857947019029061768),(1218,13208332683068834390054),(1219,8892235973167320187016),(1220,563007134200651836),(1221,14020097521897922011165),(1222,1711489367120257146),(1223,1044961021927170212),(1224,14093884496542821785631),(1225,1724930340168572950),(1226,314473646385417427664969064521),(1227,3969686470582679748221268326546125840978395172),(1228,125906699329709),(1229,9298240004618901356740),(1230,1139514621721690274),(1231,38388006895683748747452445),(1232,4612235510914550038588),(1233,4612235510914415722556),(1234,11990861078954968186946),(1235,9445872501801958678696),(1236,12618144956902162448454),(1237,8560081976655388745861),(1238,4686022487209388245054),(1239,139100368904325),(1240,3579091739247999860806),(1241,4686035998007800537158),(1242,1711437685778645084),(1243,12544222866021097578525),(1244,1711437685778513980),(1245,4612172460519632535612),(1246,8412616123095850721344),(1247,187473242865756),(1248,14020088513050473668653),(1249,1585329197751713809),(1250,8855247886883912065045),(1251,810733700538114069),(1252,3121493),(1253,14020088513049064480837),(1254,9445872497404113436834),(1255,99136086640987943144570948),(1256,37783433282889047305846804),(1257,37783433354950489835978772),(1258,1535796200598110268),(1259,3023201),(1260,12617949317),(1261,3407976),(1262,2150183035919168982243682177048642),(1263,792726454291046533),(1264,12987210442766017019989),(1265,1044961021926867077),(1266,756690507694612573),(1267,11275083871),(1268,38386973832974677473402909),(1269,314470321470415540720478142508),(1270,841868142865338991989878308928),(1271,14020088513050473963612),(1272,103367843513964111937658905),(1273,13208364209916567248966),(1274,14020088513049064284205),(1275,12544348967910376710164),(1276,12544348967910376710169),(1277,14093884496544566927454),(1278,12544348966810663952413),(1279,105565935476894),(1280,869298644079460476),(1281,7822131103828367581207),(1282,37783433251362199170162708),(1283,38388006841633956014825492),(1284,38388006850642804537008153),(1285,54709354136819870991163484),(1286,1080989269122424916),(1287,91270136668223),(1288,119688268305299409180672066),(1289,13208422760010325221446),(1290,14020088513050473963580),(1291,138549069316191),(1292,102768140539723284663124036),(1293,572025879132864572),(1294,3088727),(1295,16106987621),(1296,4686036001855956811805),(1297,3137640),(1298,468426044132179990),(1299,468426044132204566),(1300,1585320401457192977),(1301,572025879132880958),(1302,881479806750249125659288551460),(1303,468429893160960036),(1304,1153060609002873020),(1305,4686036001856091045919),(1306,14227914835),(1307,2809960),(1308,1720444884026613847),(1309,1031443076219478164),(1310,77380144857962415681773744),(1311,115465033918161135172050969),(1312,108202919607636519171989542),(1313,14020088513048594579485),(1314,9298023808193663434908),(1315,125906229297285),(1316,13208364209916567396390),(1317,4612154440623094734868),(1318,10066845735),(1319,25233776713),(1320,111225861386506744800010288),(1321,38388006850642804872568861),(1322,38388006850631809420886047),(1323,77380144830940816776732848),(1324,86868398710876),(1325,810732055700734004),(1326,4686036001307006525513),(1327,9445872497403912102053),(1328,10603995231),(1329,12617982821817683009561),(1330,1139516821281816738),(1331,6641539505101927538740),(1332,106114013454486),(1333,14093884498192089227295),(1334,1153060609002873052),(1335,2150183033198643116711202311913476),(1336,1139534415078531225),(1337,139101174407316),(1338,14093884498192089202719),(1339,106115020071065),(1340,1540285504695230486),(1341,126035128867289459990429732),(1342,12027736547755672788998),(1343,6678284360167790911561),(1344,9445872508401712857269),(1345,123314603042287727034376258),(1346,977387233756913817),(1347,2576128491667288936085707345477676),(1348,572010485097603134),(1349,1585336894333083677),(1350,1585336894333083733),(1351,38386973864503724162400276),(1352,56494339986559451681841626718876704774),(1353,106114617516182),(1354,65289669037080275546341511),(1355,1139529467276402889),(1356,193520556818509),(1357,981897982156210240),(1358,9335137994714801275044),(1359,14020088496555383365692),(1360,9297717511186293530646),(1361,117110136406169),(1362,21103746035597721608254844369900052517),(1363,14020097521898996146236),(1364,1134975282261516312),(1365,4612235510914549817373),(1366,108209708009455645025157143),(1367,1711436584052023325),(1368,1720444884831576111),(1369,810733705034899477),(1370,1720444882952527919),(1371,307042983687519092713074475052),(1372,58488547110658666822501498481793318961),(1373,1139534415280120004),(1374,108211847831768195333365839),(1375,869298644079050780),(1376,13134568226422474448964),(1377,139101174407332),(1378,869294244891705468),(1379,210015244607582),(1380,1720444882952659003),(1381,1157494381789184064),(1382,77380144848953015792959657),(1383,262463237744553761983627837444),(1384,945892588104301574292467490895),(1385,108312969494662),(1386,1157564208629153856),(1387,1248986025796747394734326425294449235749904430),(1388,4686036001856762134559),(1389,76170185763930494244798588),(1390,77380144848956864553558185),(1391,1720444884026376251),(1392,8449599694788474871961),(1393,115457101809203891151839319),(1394,2271899778577775274351287710793772),(1395,2271899778577775274351287710793789),(1396,15053047628335000698926),(1397,119860593524822),(1398,125906229338245),(1399,1157564200911634496),(1400,32154285007306824286073148460449786158070444204078),(1401,65289853509026811628535944),(1402,99135754586070623149162501),(1403,117110941851805),(1404,1153027620096835647),(1405,8412688192242478907524),(1406,8412688192242479177875),(1407,4686035998008270356542),(1408,1134993975838253151),(1409,4686035998008270356540),(1410,4686035998008135876639),(1411,8412697195593711812805),(1412,119688342092277903713206338),(1413,1585335794821480533),(1414,1085473625552068770),(1415,12617949347),(1416,959366236432547868),(1417,105563317338165),(1418,70125667467949770584162437),(1419,1711436585126035547),(1420,574473094970082794893887996036),(1421,6973648475517619568776),(1422,972894630655205523),(1423,3579091739247865643028),(1424,959366238110498973),(1425,107599010100150317097787465),(1426,14093884498193632993367),(1427,13208337187768711651407),(1428,14462814868921438027822),(1429,4686036001856426614813),(1430,1585320401322975249),(1431,465562772287855141106436279592508826697753),(1432,25233776741),(1433,2891880),(1434,57181114974300),(1435,14020088513050138124341),(1436,57181114957904),(1437,3088737),(1438,207264452165724),(1439,1044961020786155653),(1440,9335083948771768795324),(1441,139100368904345),(1442,103366241001625),(1443,38388006967746293205024828),(1444,7708226811039982178460666096820289),(1445,14966907014),(1446,1139543212715417820),(1447,1139543212245655772),(1448,3579091739247999860758),(1449,4686035998008270037021),(1450,1540298698834763798),(1451,99517144965253),(1452,38386973864499874327928852),(1453,57181114974288),(1454,563007134536286237),(1455,1139534415548391605),(1456,4686035998005518393373),(1457,104465349918855),(1458,3579082729299630088214),(1459,851250156950847580),(1460,115457101755155197662339103),(1461,8560194582591139020881),(1462,8892402627796626940069),(1463,1585320400987488287),(1464,3375208),(1465,9445818464107209556049),(1466,1013432526336278681),(1467,111225344864159680946511889),(1468,4685968444013859700798),(1469,117110136447109),(1470,1585320401323089951),(1471,25233760329),(1472,1031430430090764457),(1473,1031445275242733716),(1474,1031423831812808851),(1475,72846340934460285912645768),(1476,107598235323386772274618404),(1477,633901773564580930594388123824),(1478,8264880003536931782708),(1479,1134991228871409788),(1480,2150173130585465956269840052797468),(1481,15385156568508619440178),(1482,193528073035870),(1483,1139531116745236676),(1484,12618144951404268740681),(1485,990909029500002437),(1486,66498890031625530464845957),(1487,12618144951404268347417),(1488,1139492078041432116),(1489,881479806750325711042411012194),(1490,2150187984958800258232302042628102),(1491,1106912743459423043588),(1492,106109314777112),(1493,14093884498193834369086),(1494,6678284360168126455881),(1495,1062977070777934025),(1496,124826276812127629019258942),(1497,13208765042928458195045),(1498,106113140523036),(1499,8265010639265696841756),(1500,959372835650085017),(1501,14094060139677538213911),(1502,881519697280694527872081698889),(1503,255924466300163609241788862052647153520837195420868614),(1504,7261360160768925103073702306693124),(1505,21104030009139818081447655068085469228),(1506,4612154446120787550228),(1507,12987079838376689066064),(1508,12544240880419607224340),(1509,881501563393400308432514744324),(1510,14093884496543895789647),(1511,1720444884026400827),(1512,945889557857589533980372901967),(1513,15089828501747556081668),(1514,1711436585125765173),(1515,14093884498193834369118),(1516,981897982156111924),(1517,1585335794821480477),(1518,14905541226988472623148),(1519,563007134536286293),(1520,104464746012807),(1521,4649875535349972493188054355566512753055637550),(1522,1080951329260044316),(1523,105565197107264),(1524,12080840830),(1525,89620801962014),(1526,8892344063958235553945),(1527,106113140768863),(1528,1085493417432490153),(1529,106109314777116),(1530,132506520494249),(1531,12148039828),(1532,1085493417432424617),(1533,846821413884192792281891733526),(1534,125906229469205),(1535,1139536612759609513),(1536,9334917291941223202844),(1537,8560320667435773526149),(1538,7416383844085530919065),(1539,1031434828741255337),(1540,98966247579672),(1541,12080840769),(1542,98966247579700),(1543,8892344063958369771673),(1544,9335137994714465509540),(1545,10201579585),(1546,12617964804669790404615),(1547,13134550211474074664996),(1548,138551351017497),(1549,8301940149613401129108),(1550,105565196288025),(1551,123155503644725),(1552,86321931223093),(1553,105563317248024),(1554,707149258431905820),(1555,9297816611271299563550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716365,get4 s2716365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30a60a681630ed9 0x30ae0b4815f0e95 0x221a60ac0f51829 0x113c3b1844102c6) (w 0xb240ea4c2d892e 0x12cc3324c2f8596 0x98c0af873e9863 0x11044438c2d1032)) (q (w 0x30b624b844f0ec6 0x171c07987bf1139 0xfb460a884105fa 0x30d612f88189867) (w 0x151c3b186990d1d 0xa744ec8a610886 0x30dc5af8886986f 0x206445784310ffe))) (q (q (w 0x30b43f1849704c2 0x30de39f82630e7e 0x24aa5f7cbef1031 0x30dc5f784430b7e) (w 0x30e624b8c2d115e 0x1fe460d8c1510ad 0x305642083ed0156 0x1541e9820b011d)) (q (w 0x1364449408f86a6 0x23c19086650966 0x1a3c01d81a5128e 0x215c03c8c1b018e) (w 0xfec17a8c33123a 0x1b3436589070d42 0x252444e888707da 0x13662c087870fc6)))) (q (q (q (w 0x1f8c5ab8949182a 0x109c247865102ce 0x54c3c3882d0c12 0x16fc2268c39110e) (w 0x125c61b8c2d115e 0x2fbc4958a371082 0x54c4434427986e 0x125e0778a26891f)) (q (w 0x242c18187b1101d 0x2fc5d3482d87da 0x6c60d88974923b 0x1e45f7c4f706a9) (w 0xbd4190833d100a 0x61c1294c158772 0x1fc43e6887a985b 0x1f3460d89ec9867))) (q (q (w 0x25d436680ab120e 0x289a4f6c3ed0b02 0x98c3984c3781d6 0x32c06e86b49873) (w 0x16142154c3b8e32 0x1c3c5c286d88857 0x1616033807500de 0x30f61f184f70ae1)) (q (w 0x30fe2c08a1d0821 0xfb419187811521 0xafc0ea4a918876 0x63458c88569883) (w 0xc9c0d781ad031e 0x22745348321158a 0x1a343c384111616 0x1b5407580ef1186))))) (q (q (q (q (w 0xfcc2c08a270d96 0x1ffa0d7c7e307da 0x6bc5f44ac584c2 0x1cfc1f988870846) (w 0x5643c341af884e 0x6bc39f8a2701de 0x6c20d7c819084e 0x22bc3ff882f0886)) (q (w 0x41c213888717be 0x20640d78169035e 0x57424e87628363 0x1842585c81907da) (w 0x2c2c4434b198606 0x6c60d784270362 0x6c2585c3271139 0x6be0d7881902d2))) (q (q (w 0x2c2c42b41b19826 0x230c60d84111617 0x289c44386cb01d6 0x109c1f68bdf0b02) (w 0x310e05587e30362 0x2ac2138b351069 0x6c43f18b571292 0x230c4588856906b)) (q (w 0x130444386971836 0x12cc41a83f50886 0x224c4a4817f113a 0x20bc3e68b5704ae) (w 0xfb40558c43115e 0x1f8c0d88107084e 0x22ba41ac975105f 0x16fe5ef84430b7e)))) (q (q (q (w 0x186c328860909b1 0x21041f684110656 0x59c247889d105e 0x10ec42b8c1b01ae) (w 0x30dc0af8763089a 0x6c42df88870fc6 0x6c651b8835084e 0x22740d88327187d)) (q (w 0x2dba0d8c42707da 0x109e3e184f516d6 0x6be0d781b11255 0x1cf20d8c48117bd) (w 0xd82247c725114a 0x2a3454c8bd30736 0xbac24080b7094a 0x13640d8848e89b3))) (q (q (w 0x1a342408a270156 0x1b2c46189a90daa 0x6c61f681af0b02 0xc0c3d88a731135) (w 0xfb455f86ff0c56 0x1ec660088168b7f 0x12fa2dfc48f0b7e 0x168c259817f0a0e)) (q (w 0x1cf439a87331586 0x2242417cabf034e 0x20d61f6889b177e 0xe4400381b306a5) (w 0x250c2d185b50a5e 0x20bc41a8ac3077a 0x22f41f98abf034e 0x160436588c30d9a)))))) (q (q (q (q (q (w 0x1ac33f41b385ea 0x20b44d780cb06ae 0x6cc39288170e96 0xbd42c086cb1186) (w 0x1dcc2a386788367 0x215407789af0196 0x6cc39588050ea2 0xfcc24d84230b7e)) (q (w 0x26a4022832105d6 0x120451386cb1186 0x10c41fd8381178a 0x6c41fc84430866) (w 0x1604366890707da 0x1c920d9c009035e 0x2e6417e8143105e 0xbac45e84810366))) (q (q (w 0x2f1436588c31352 0x10cc21883fb0702 0xfb40d883f90886 0x6bc2c086cd120e) (w 0x52c3b541b38012 0x1f94391874901de 0x110c2408a270366 0x241c1f681b107f2)) (q (w 0x6c60d785810d9a 0x1a040e588c10eb5 0x1b2c46183ed05d6 0x27e405b80ad0156) (w 0x160436689071752 0x6ce0d784910362 0x64a2dfcbd30d01 0x10542df81990f9a)))) (q (q (q (w 0xfb45d480b70366 0x163424881b10012 0x160436588c30d9a 0x203a0ccc0ab035e) (w 0x1a0405680b70396 0xfb40cc88010e4a 0x160436588c30d9a 0x6c45f94199835e)) (q (w 0x6bc0cc8a4b0922 0x203c11e81ca8367 0x7d42c78517150e 0x95413a82a50b26) (w 0xfb43e6880d0606 0x8f617488c30b06 0xb241528c2d03a9 0x694081825d0596))) (q (q (w 0x8f406580dd0cfe 0x1e4c392876d0e96 0x292c17486810366 0xfb40cc83fb07f2) (w 0x231448384910012 0x1b2c2c186cd0b76 0x1daa065c1af0b02 0x1fc43f280dd82b2)) (q (w 0x12440d880cb0333 0x29cc3b040cb835e 0x2d4539873c8367 0x95211ec0ab17e6) (w 0x1c9440b80b508aa 0x221211ec0ab047a 0x20ec61342c994e6 0x1e140d085050202))))) (q (q (q (q (w 0x141612a829d1402 0x29a413981a103a9 0xd7461e42c18582 0x1dcc416c23309ee) (w 0x2a0425684ab06be 0x1df42db8b5f046e 0x29c16087790ef6 0x12a40d3817f014a)) (q (w 0xfb41f98ac3077a 0x237c14e8b0f0c2e 0x5ec56187c0846f 0x8de11b85048953) (w 0x6bc24880cb047a 0x19fa30bc0090362 0xb2c12e81030202 0x20ec12a899d0342))) (q (q (w 0x16414f482f8f26 0x2f4c0e585cf0cee 0x2554180830306c2 0x39c04e880f0966) (w 0x94c4ec880d02fe 0x12241f683f3034e 0x200439281af091a 0x18243d286b080b3)) (q (w 0x1a8430d810d17f6 0x1b2c22685f51186 0x14dc2c089750dae 0x277c3318223102a) (w 0x203c07580a501ce 0x7d40d082cb04ba 0x1d2c3818059133a 0xfb41f9814d02ae)))) (q (q (q (w 0x20bc3c9848d0912 0x12443b688010e4a 0x6945f04059835e 0x202c02c8816853f) (w 0x6c4004823d0c2e 0x66406581af0922 0x1660d784910362 0x171c3178a110c69)) (q (w 0xbac04f8ba9016e 0x16ac1d18a27008a 0x230c2088583119e 0xfb40d785810d96) (w 0x66633a82548197 0x3bc38f825d0342 0x28ac15880ab0196 0x32e0d78a2701d6))) (q (q (w 0x2ac24784970a09 0x2402c81b10196 0x1b0c26984b48197 0x2484281826b0b1e) (w 0x8f62c188cf0b56 0x1e0436184d31749 0x11415e80f308ea 0xba430d86330402)) (q (w 0x104446785ab0746 0x186c11e83ed1186 0x10442d582e90746 0x231446188cf07f6) (w 0x1b2c2258439120e 0x16044ba8a270d9a 0x6bc1f685831456 0x240d8823684d7))))))) (q (q (q (q (q (q (w 0x8de02c80cb04d6 0x12cc21885070ccd 0x1ccc39a8b5f0b3e 0x16dc56181a702fe) (w 0x125c398873d053a 0x6c400483ed046e 0x32e02c80cb04d6 0x95211bcb190e65)) (q (w 0x3ac12e81a1054a 0x1ec45158a270562 0x752225c0ab016a 0x19fc0d080a704e6) (w 0x61c617829f04ba 0x20bc3c9825313b2 0x2674617895e889b 0x12d6226848f854e))) (q (q (w 0x14163c98a2701d6 0x205c28284970ed9 0x32c392844b04d6 0x16602c8009035e) (w 0x1c8c0ac86730ed5 0x6c402c87f10fca 0x173c4284059835e 0x277436140cb8ff2)) (q (w 0x13d412581be8363 0x162225c18f1702 0x6bc248848111d6 0x2ec05780ca892f) (w 0x125c47f880a8197 0x6bc248848100b2 0x2f7c22181b2892f 0x28820d9c15d166a)))) (q (q (q (w 0x2ed416485058cda 0x261a0d9c1690366 0x1d443af82c9834a 0x743468a291386) (w 0x160422186d50df2 0x163e0ae8165166a 0x251c30bc2c31881 0x1eac3628885077a)) (q (w 0x35c08a826b0b1e 0x5a40d980ab018e 0x125c02c8009035e 0x68c03381b48367) (w 0x2ac282874a8b1f 0x6bc5ef826b12d6 0x9ae0d9849700b2 0x10444028a9113d9))) (q (q (w 0x3d448388c31836 0x1b3436580eb01e6 0xc1f68581144e 0x1db42e1880b020e) (w 0x11542e1880b02a6 0x23c4de450584aa 0x251c0d282f50642 0x230c1fd8411034e)) (q (w 0x160436686cb120e 0x8144af462f87da 0x93c4ce81a3036a 0x202c0a981670c5e) (w 0x43c3a5867f0b86 0x31c06b8117022a 0x205c28280ab01a6 0x125c02c800904d6))))) (q (q (q (q (w 0x1d2208ac1b30f26 0x1f944b2815d0b86 0x6f4279819a822f 0x45408b41b3836a) (w 0x249a02cc059092e 0x40c362411585fa 0x30e402c41178202 0x173a135c1af0902)) (q (w 0x5da056c0ad016e 0x26d425c86c30142 0xa41fa8a6f04ee 0x612050c61b0b06) (w 0x12cc26084bd004e 0x1d6a0bbc7330e6a 0x5dc056832d029a 0xfb405083f7089e))) (q (q (w 0x231445e89070d96 0x16ec135848d0912 0xbac34085ff0b06 0x6bc02c85810d9a) (w 0x1c620c2c0090f9a 0x292c1318277829a 0x230c20a826b030a 0x1642c083ed0d96)) (q (w 0x22240568bc8830b 0x6143df83290e6a 0x1a0400489070f9a 0x1b2c461841505d6) (w 0x6bc2c086cd07da 0x1c6c1318058815b 0x2b60d78491015a 0x257c0c2c1010d69)))) (q (q (q (w 0x1afc4ce8c2f053e 0x1c7c39e883b04aa 0x226c4ad875a892f 0x22444ad87588973) (w 0x125e24b871a8a0b 0x16405685c384c6 0x2b60d784910012 0x2840bbc5ff02ed)) (q (w 0x1b2c1f680030d02 0x123424488c5117a 0x1642c086cd0b76 0x16fa2ffc1af0b06) (w 0x1b342ff80b7000a 0x2b43e681af0b02 0xbec0bb45ff8012 0x22f400187330d02))) (q (q (w 0x5de0d785810d9a 0x42405b87db0b7d 0x160436685ff02ee 0x2405687cd035e) (w 0x1cd43758c308213 0x5343bd41778e66 0x16fc18187cd0eb2 0xba4340860b02ee)) (q (w 0xfb408483fb1496 0x1b2c35086cd120e 0x9ac0d784910b02 0x2405687cd081e) (w 0x124400480590b86 0x301c39940ad835e 0x173c39583610602 0x42617a8029022a)))))) (q (q (q (q (q (w 0x98c39882770e35 0x2ac24884811496 0x14dc39d414d835e 0x6840cf81b90d62) (w 0x276414a899d03ea 0x274073818d005a 0x1cac38f832f0b9e 0x186c304836114de)) (q (w 0x276174860f0c86 0x2940dcc48f034d 0x7c18180e70e66 0x1cd2073c71f07e6) (w 0x1234244809d065a 0x9ac3df873484d7 0x230c1f683f3082a 0x124438d80e70d42))) (q (q (w 0x103c0dc817684d7 0x1c6c39e826b01d6 0x182424886a10e3e 0x6bc24684890c36) (w 0xda4097826305d2 0xe0424086cb029a 0xba4246848912ea 0x241c1f680ab07f6)) (q (w 0x2b40d785810d9a 0x16b2056c00900b2 0x2f7428d814d8a7e 0x23c45f189b505f6) (w 0x23141f683f50142 0x16ec30d86ad119e 0x12444b640a18b06 0xfdc22781778902)))) (q (q (q (w 0x241c36583ed0142 0x41c001848d0912 0x1642c086cd015a 0x292c4b640a1835e) (w 0x124424080a10373 0xd0a050c0ad035e 0x230c1948415007a 0xf636a864b0d96)) (q (w 0x3e44af82cb0ef9 0x9ae01d832d0d66 0xb2c3bc8c1b0ee5 0x9ac20a80eb12be) (w 0x2fdc41d8255133a 0x1fe401e8aa904d7 0x230c1f683f512da 0x124424085810d96))) (q (q (w 0xc00481af091a 0xf605080ad020e 0x5de0568177035d 0x1dea13bc99d04a9) (w 0x103e619832982a6 0x1204247c2fb0f9a 0xfdc05680090922 0x16043668907007a)) (q (w 0x103a2dfc3ed035e 0x9ac2e783610602 0x41c00183ed0f9a 0x5dc05785bf1552) (w 0xfb401e83f70052 0x1b2c46186cd120e 0x122424884810b02 0x2b408381af091a))))) (q (q (q (q (w 0x23da01ec0a10012 0x3fc3b84177985e 0x1de43b98c1b01f2 0x1afc4ce81a102ee) (w 0x9ae5fb883b04aa 0xf41fd848f1552 0x1b3448383ed0142 0x6bc24884810b02)) (q (w 0xf600480ad020e 0x226c050c99d034d 0x30ba180c8890f66 0x251c0d281b503d2) (w 0x1a0c0c781a700ce 0x30ba207c7c11122 0x26744a38253030e 0x31c3d7865b091f))) (q (q (w 0x15d446545bf81ae 0x14dc15885ff8986 0x26740be87bd11ee 0x16fc0c781a71822) (w 0x31c06b840f0602 0x103e165895e8603 0x6d2180c0fd0602 0x6942dfc99d040a)) (q (w 0x63c0d38067128e 0x1e143b3877b0ee2 0xc0606b80c70602 0x1b2c46786a105f6) (w 0xfb405583fb05ea 0x18be2c086cd120e 0x123a31ac1531109 0x54c362448f802a)))) (q (q (q (w 0x251c165848e8c87 0x147a247c6350c86 0xb5c528872704fe 0x23c10c877d0642) (w 0x59c40987830562 0x2fb44a381a501fe 0x1dcc48f877100f2 0x18bc28fc48f0ef2)) (q (w 0x186c35681b906d2 0x25d41fd82f50702 0xf405580c701ae 0x241c36b863707da) (w 0x1b7c36586a10d9a 0x120402c85810da6 0x6bc24684890922 0x2b408380030012))) (q (q (w 0x212c60d887a807b 0x17ac5088620815b 0x160c51580f7056a 0x233c56486cd14d6) (w 0xfb4208804505d6 0x289c2c086cb1186 0x2ec4b6462f835e 0x104402282eb0b8a)) (q (w 0x230c1f68a27013e 0x190e08385810d96 0xd1c44b4663807a 0x45406583f70182) (w 0x198c4c882b70b12 0x192c46786cd120e 0x104402282eb0daa 0x2e64513809f0c5e)))))))) (q (q (q (q (q (q (q (w 0x160436588c307da 0x16401e8107035e 0x264449a85848197 0x9c32480f70796) (w 0xfd42f7811b0042 0x2cd42e884210182 0x27c065849b0bb2 0x233c36688bd07e6)) (q (w 0xbac07586d50d1a 0xf45138411008a 0x2e6419d8009020e 0x160436588c307da) (w 0x6c2010c1af00b2 0xbac1f685830872 0x54c3e6877a8197 0x3cc54888968363))) (q (q (w 0x6c41a3ca6b056e 0x129402282eb1866 0xfec1c082fb067a 0x1b34483802112ea) (w 0x104436a868d119e 0x160436588c307da 0x6bc02c803d144e 0x6e418040218012)) (q (w 0xbd436588cf0d42 0xfb405583fb05f6 0x6bc2c086cd120e 0x11417588cf068e) (w 0x289c36588c30822 0x241c1f683fb0702 0x2ac4ba85810d9a 0x2dbc18041b1835e)))) (q (q (q (w 0xbec19e81b117be 0x8405583fb05ea 0x233c35086cd120e 0xf420886d50d1a) (w 0x160436588c307da 0x8600481af00b2 0xf9a056c7cd0159 0x74c1b085cf0052)) (q (w 0x16242d883a3015a 0x190c4c882b70aea 0x233c36688bd120e 0x11417580eb0012) (w 0x1b2c46183ed0822 0x289c04f80210b02 0x6c60d78059007a 0xb5c13a86ff0a09))) (q (q (w 0x51c26080910373 0xadc09083d10aea 0x17dc32f8b691322 0x17443078ba501ee) (w 0x12941b9839b0bd6 0x10cc06083f5004e 0x176459a8bdf087e 0x17ec31b809f0362)) (q (w 0x1a3436688bd0dae 0xbac4678ac90daa 0x230c1f68411008a 0xf451385810d96) (w 0x2408381af00b2 0x10e438941b18042 0x18d43c2430185d6 0x173c439426b84d6))))) (q (q (q (q (w 0xc0413582b701e6 0x3ac46780ad0606 0xfb4208804505d6 0xb5a056c3811186) (w 0x150c4f58af103be 0x2922135c4b30b62 0xc0615a85a7033e 0x15fc180894f04d5)) (q (w 0x3dc3e180a30966 0xc062198381117a 0x9ac2a18af10371 0xc045b482b70b62) (w 0xe6c2f58605174a 0x2f7c21984a506e6 0xfec1c080ad0bb2 0x1b5c31b81b112ea))) (q (q (w 0x1a8436688bd120e 0x233c56486d50d1a 0xfb4208804505d6 0x289c2c086cb1186) (w 0x41c0d78059007a 0x1832056c0210012 0x123c355877d0656 0x113c21d82eb0a3e)) (q (w 0x1a8436b863712da 0x160436986df0d96 0x13d43e541b1835e 0x6e6424887b0d8a) (w 0x59c3848c0f0e29 0x84410a81b90642 0x253c4f5827f05ae 0xe8c2e78ba50606)))) (q (q (q (w 0x16242d8889710e6 0x29ac4c882b701e6 0x2b2436b86370362 0x104402282eb119e) (w 0x160436588c307da 0xe0417a81af144e 0x168c2b18bee8363 0x253c4ce89cd0ebe)) (q (w 0x252c3ad82b10416 0x1d8400e8079128e 0x17645ef87510e8a 0xfec21882f50362) (w 0x34c06380d712ea 0x241c01080ad0156 0x1b5434688cf0d9a 0xc8451380eb0012))) (q (q (w 0x230c1f6803d0822 0x6bc02c85810d96 0xd8405b8bd28043 0x160c2dd862f0872) (w 0x1b2c461841105d6 0xfb41fd809f07ee 0x289c2c086cd120e 0x98c39a40ad835e)) (q (w 0x230c1f68411064e 0x16401e85810d96 0xe8c05640b78042 0xfb420888cf1226) (w 0x6bc2c086cb1186 0xfec05585c2815b 0x1604366890707da 0x241c25981d28363)))))) (q (q (q (q (q (w 0x1cd43998897117a 0x6c413182b70262 0x2436b85fb0f9a 0x104402282eb119e) (w 0xfdc01086cb1186 0xfb41fd809f0156 0x289c2c086cd120e 0x16401e80ad035e)) (q (w 0x1c644ad873c8263 0x2b409885d909b2 0x1b3448383fb0156 0x104451386d50d1a) (w 0x1b2c46183ed007a 0x840d780590b02 0x27c1fa86208263 0x15fc05184748363))) (q (q (w 0x25d421c8ba509a6 0x16ec15a83a30362 0x1b342c18a2b1226 0x11417588cf1592) (w 0x1b2c46183ed0822 0x6bc02c8a270b02 0x12cc5c98b2e8363 0x1f3425c85050656)) (q (w 0x230c366890707da 0x1145d380b50d96 0xcac08441b98156 0x98c4c887350b12) (w 0x6bc2c086cb119e 0xfd40dc410985d6 0x104402281090052 0x289c04f88c307da)))) (q (q (q (w 0x191c0d785810d96 0x2b24004809f0052 0x104402282eb119e 0x160436588c307da) (w 0x840d78059144e 0xf405b81310362 0x842e180088213 0x16401e80b70362)) (q (w 0xaa40d341b98262 0x1cf438d873301ce 0x1712073c2630606 0x104402282eb04c6) (w 0x74e36588c307da 0x8400480e70371 0x289c05b81b103a6 0x4c402c8581007a))) (q (q (w 0x16cc536873281cf 0x253c2e7873b0606 0x1cc439e873510e6 0x233c0738263056e) (w 0xfb4208804505d6 0x289c2c086cb1186 0xf405b81b10042 0x4244ba83810862)) (q (w 0x39e09881af00b2 0x15fc0e785890139 0x2763cb84b30e76 0x1ccc39d818f1539) (w 0x125c195809d1102 0x1cc439e87350e56 0x407680f30146 0x1a8436683f301ce))))) (q (q (q (q (w 0xbac0758009119e 0x230c1f68411008a 0x8451385810d96 0xf405b81b105ea) (w 0x6bc08489750702 0x158439540018262 0xfb42088321059e 0x108c2c086cb1186)) (q (w 0x413183f30936 0x4c417a810912ea 0x16401e8021016e 0x860a98c0c8003) (w 0x1dac24087f100b2 0xf600081af0922 0x230c20880011041 0xf42c083ed0d96))) (q (q (w 0x79413a8b40813b 0x14644f580910fe6 0x2da42d8814704d6 0x48407b8701056e) (w 0x56c01380250d5a 0x30430d85f70bde 0x10cc2e884a50e92 0x1fc40d485d9087e)) (q (w 0x2743f58c1b0fea 0x17ec31b82cf020e 0x1b5434688bd0dae 0x233c56487c70fce) (w 0x230c208804501d6 0xfec04f80ab0d96 0x241c1fb8431144e 0xfb40d785810d9a)))) (q (q (q (w 0x16401e80ad0ffa 0x1640008c0d0002 0x306c59a87f0804b 0x3ac3e380ab07ea) (w 0xee42344091944e 0x20c41a987971472 0x1f9c607841f0ff6 0xc0204ec7f500f2)) (q (w 0x1b3418185cf01e6 0x1b5434686d70c6e 0x182c08380451592 0x2743f885d10bde) (w 0xbd419d81b10702 0x1a8446786d30dbe 0x3ac19087f50656 0x2444ba87e7144e))) (q (q (w 0x230c1f68411104a 0x943e385810d96 0x6bc02c8001007a 0x28c21387f28147) (w 0x25d41c0809d0fe2 0x1e43fa832b0122 0x1a3446786a1020e 0x3ac36986df0daa)) (q (w 0xbd451380450642 0x1044412833b0362 0x160436588c307da 0x9400087c7035e) (w 0x1640008c0d007a 0xc9c0ac880e8003 0xf612f8000804b 0x201202cc1590e49))))))) (q (q (q (q (q (q (w 0xf4481409184be 0x2760d784810922 0xba43c0823b0195 0x98400040a385f6) (w 0x2de13086b4815b 0x1cc2065c53f0ab5 0x16438d40e780b2 0x120401e80ad0e62)) (q (w 0x16604e81af0922 0x2c405f85c71421 0x1c6204ec3fb07ee 0xe945da873102c6) (w 0xa1407785930a2e 0x97c30982bd17ae 0x1914316823d065e 0x1104307861b0146))) (q (q (w 0x16ec46284391422 0x80419089fd0b06 0x244c1d1809d05ea 0x230c2088045119e) (w 0x2761f6871d120e 0x248405880bf159d 0x27450d83f913ea 0x104448980450402)) (q (w 0x241c46288c3119e 0x1c7451386cd0d96 0xfb42c18a2b0b02 0x27602c8001035e) (w 0x28e3ad8163101d 0xfec05e825f1855 0xfb42c086cd120e 0x303c40a40ad8002)))) (q (q (q (w 0x30843ab40ed900a 0x1142e7894d01ef 0x104405880bd017e 0x230c467868d07f6) (w 0x1b3436586d5120e 0x6bc1f68581144e 0x41c00180590002 0x58c61140ad815a)) (q (w 0x241c1fd80b91566 0x9041f685810d9a 0x1c92084c0ad0002 0x90405c8ab302c6) (w 0x1142e7894c8243 0xfec20880b1017e 0x241c46188cf0d1a 0x289c36686cb0daa))) (q (q (w 0x6bc1f685810e3a 0x307a098c0590002 0x405681310212 0x5a4012876c815b) (w 0xc9c0518a9101e6 0x242a012c04505d2 0xd5c40a880f0f2e 0x201448d8079181e)) (q (w 0xc8412f802502d2 0x230c35088cf0822 0x1b3436580eb120e 0x6bc1f68581144e) (w 0x2b417a80590002 0x2fb440a40258936 0x3cc5d44109900a 0x28c21d8a910286))))) (q (q (q (q (w 0xbf45cc8327101e 0x11424d838105d2 0x30a2051c3ed0822 0x4c6392874b01de) (w 0x58c5f980ef0e31 0x4c6513849b0262 0x3cc290832b046d 0x13dc38d86af0e6a)) (q (w 0x1cac07385b70466 0x126c174873d0e76 0x29a45f540e7808a 0x39a0a3c01502fa) (w 0xfb42088b1304c2 0xaf4077873481cf 0x7742c581c30c5a 0x15742d585b1156a))) (q (q (w 0x2e941cd83a31066 0x4c421d80e70fba 0x1044022803d0146 0x230c35088cf0dbe) (w 0x1b2c36980eb120e 0xfb42c08a270d9a 0x27402c8001035e 0x94056838105d2)) (q (w 0x6743588734804b 0xbc0cd81b68147 0x1e04079892481cf 0x203c43e84330886) (w 0x2b41748327007a 0x1b2c4618411004a 0x16451383ed0b02 0x4c60ae875a807b)))) (q (q (q (w 0x5743a841a9901e 0x12920dcc8050363 0x73e4058815182a 0x1e427b8b9506a9) (w 0x7960ae875e83a7 0x2ed20e9c36903a6 0x6e40e781d30866 0xba417a81a90656)) (q (w 0x66a0e7c3210702 0x173c4c18937003e 0x6841b0854b14ca 0xd540de832b07aa) (w 0x13dc03c81bf10fa 0x2b5442480f30466 0x221447e880b1106 0x73c4db843b0f56))) (q (q (w 0xbd4218824107da 0x114190838105d2 0x6a44db887c839f 0xf412f81cf0fba) (w 0x1a84467868d0822 0x1b5407589071186 0x160451386cd0d96 0x16400081af07da)) (q (w 0xf601280ad013a 0x21f421981430e69 0xfb42088b99064e 0x50e1c082e905fa) (w 0x6a611985b505c9 0x257c3ee8a651106 0x3bc3bc82c510fa 0x1cc43d588851016)))))) (q (q (q (q (q (w 0x52c3b941cf81d6 0x1cac3a8880501de 0x14845ca800683a7 0x1c6439d879909ee) (w 0x2c4c21882610e7a 0xc840e7844303a6 0x1a8445c83ed0822 0x50c04e88cf04be)) (q (w 0x1b2c46186d50d1a 0xfcc21181af0b02 0x164056803d004a 0x22a45d240078002) (w 0x73c21980070fba 0xe04174809d04be 0x1b5434688cf0d42 0xfb4208804501d6))) (q (q (w 0x1b2c46181431172 0x9401e80010b02 0x1e0d78059015a 0x67c012c6050ca1) (w 0x15e40a0864c807b 0x2e64177811510e6 0x233c05883f705ee 0x230c208804502e2)) (q (w 0x1d4204ec3ed07f2 0x11448e809d02be 0x3ac4618c1b0822 0x6bc2c08a270d96) (w 0x2ac130800300b2 0xfb44be83f9017a 0x3da04ec001000e 0x44ba8b35017a)))) (q (q (q (w 0x3de1ea854a815b 0x1c02c809d0159 0x2b612f8120813b 0x1a3405684a10e61) (w 0x1642c089750daa 0x274000800704c2 0xdec1a040018012 0x5641318810800f)) (q (w 0x21fc3bf81530e6e 0x233c2d584810922 0x13f428085810d96 0x600088a70002) (w 0x5fc0c786411115 0x113c143859680b3 0x7cc01c409d93fa 0x2b64eb855c8073))) (q (q (w 0x80408ac1e30b95 0x176422189088243 0x94a0a1c3ed0283 0x16fa0b8c1871636) (w 0xa0c50241af849e 0x187c53541cf8b06 0x7ce19c835483a7 0x8d210ac8d91429)) (q (w 0x68c0de423580ee 0x15242b741a38446 0x8ee29b8a12846f 0x8f629084f30991) (w 0x1e460784f71289 0xaa61b3849884d7 0xf8c258831f0766 0xba62d98bed181e))))) (q (q (q (q (w 0x2fb41748467063d 0x6fc10180a085d3 0x1e427a80a18376 0x19c34142ef831e) (w 0x2dd4258406f80de 0x16741b183670722 0x25bc05042f78f36 0x2ac406540a1831e)) (q (w 0xbf60ec855a8197 0x1334264803512b1 0xc0e28785108603 0x1e4a18fc3650a5d) (w 0x63c11e432f8952 0xc0618086fe867b 0xd1e22d846717b1 0xd5c1ad83ad0671))) (q (q (w 0xdce193872686d3 0x89e246832b044d 0x13d40c883130995 0x644189803906f7) (w 0x64418984cc8073 0x40408186828723 0x2c942a889d2874b 0x127c22083ed0b06)) (q (w 0x198448388cf0d0e 0xece22083ed07f2 0xc9c45885750439 0x12041d9421d932a) (w 0xf461e784a68767 0x19e21f3c3dd0ae5 0xab21fac0f901fe 0x5f40db43fb8c0a)))) (q (q (q (w 0xf5c2a5442382f6 0xcb41958610884f 0x1a8446787dc8867 0x8ac11081d48873) (w 0x8ae15b894e8443 0xb921c8c4f50721 0x10ee11985290c2e 0xf3c10c80ad1385)) (q (w 0x87629b821c887f 0x129222dc0bd0ec5 0x1ef2233c55913ae 0x1f72234c17b047a) (w 0x1a84467841301d6 0x34c53944139186 0x154c51c8ba488eb 0x1a1c24f83c517a2))) (q (q (w 0x241c02288c3119e 0x26dc4f488e70cc2 0x110c24083ed017a 0x125e1898b3e891f) (w 0x6f2254c21f05c9 0x21f2269c96f0496 0x5740b4875b093a 0xfb40a8877d0922)) (q (w 0x1e44b744d98e6a 0x136444e45018f3e 0x28641d182e089b3 0x241c46785b11512) (w 0x1a1c3428045013e 0x2d4425085dd163e 0x29ca04fc3ed0902 0x1d7c2218b1f0156))))))))) (q (q (q (q (q (q (q (q (w 0x2ac31542e187da 0x1d642218b1f0a23 0xfb424082e109d6 0x140438f42e18b1a) (w 0x8cc57c809e8a33 0xbbc43e82e10886 0xa743ad87d902d2 0x1ecc42687f508ea)) (q (w 0x136400080030e6a 0xebc1f4409f913a 0x15ac0b48165071e 0x8cc29089370ae6) (w 0x137449c87351112 0xb8619d84ed12f2 0x834269811104b9 0x2994290856b0412))) (q (q (w 0x1cd43d988890466 0x25e417082911272 0x137404f833b09da 0x123c098409f8002) (w 0x1e4444844b0fea 0x226450f887d113a 0x14640018735109a 0x16d4000800909ba)) (q (w 0x16d449c809f0b6e 0x27e44a8001013e 0x44635088cf08dd 0x4c639d8a310e65) (w 0xb863ef8a310fad 0x1fca237ca310ef5 0x110c24e8b1f0a22 0x1244518875910f6)))) (q (q (q (w 0xfb40ae816908de 0x220a237c1510b1a 0x5740b4875f093a 0x1e0c17784910ff6) (w 0xfb42378853111e 0x28c4449446f82a2 0x14642378475915a 0x426e813105c2)) (q (w 0x1fec24e81e48263 0x223c44182ef0902 0x214c3ef873b0f7a 0x4c42da85b71596) (w 0xfb400084e509c2 0x134a098c09f0b1a 0xb8603c81e58342 0x15cc39883b91221))) (q (q (w 0x1c6412585210d5e 0x1cac390873b0e66 0xbbe00084dd0e3e 0x11be26982090ad5) (w 0x92c03c8a650a42 0x1d7c3a281b90eb2 0x6e615182910e8e 0x50a247c443163d)) (q (w 0x2e2c3ea44d9817a 0x21ea288c7cf0fae 0x82461e856b0a42 0x212228fc07909a6) (w 0x1364288851f02d2 0x136600084dd161a 0xb8642982e10fbd 0x13741488a6509b2))))) (q (q (q (q (w 0x14043c544d98002 0xbbc0dc84d90a23 0x137409882a30522 0x27c00084e109ca) (w 0x4e4040807e85df 0x1c24427877300ff 0x22cc0f2807500f2 0x19ac33085f91186)) (q (w 0x13741f68443136e 0x2060fa80bd0002 0x544040851f10ad 0x138426e8b0d0fc6) (w 0x9d453282e10002 0x427284dd0522 0xbbc39f81b90a22 0x139426e81310006))) (q (q (w 0x20604f800109c2 0x1e4532824b08dd 0x1e3c3e387fb11ba 0x163404087eb0e46) (w 0x1374098829d0522 0x27c00084e109ca 0x1e40f28a648103 0x214c3ef873b0f7a)) (q (w 0x137427280810b6a 0x27c09882910002 0x4c627480008103 0x185a040c09f0102) (w 0x8cc172809f877a 0x7961f1875c8373 0x5d2170c0570bc5 0x1f1c0858b510876)))) (q (q (q (w 0x41c1f680b9138a 0x10ec0ba8b1e85df 0xbbc13087c70ff6 0x12403e417587da) (w 0x4400b867885df 0x10ec357446f8036 0x1fac3fd87f10466 0x13740ba82610f8e)) (q (w 0x6e400441758002 0x69c50f888e8373 0x5d400081b90fbe 0x6e6119842282eb) (w 0x13740ba878b0f7a 0x9843fa41758002 0x136600084e50847 0x13643ec81a71111))) (q (q (w 0x5d400084eb09ca 0x1366272889c82eb 0x15cc16284ad0ef1 0x8cc21d82e50b4a) (w 0x124400084dd0012 0x1e0a256c1750902 0x1244256888302b2 0x1dea256c1750902)) (q (w 0x1fc228fc87b02b2 0x1244130876b02b2 0x147a297c1750902 0x13ac29787d9034e) (w 0x124400084ad09ca 0x1e3a0bac1750902 0x5d458784ad84c2 0x11d626c847482eb)))))) (q (q (q (q (q (w 0x426cc4e11139 0x2040ba800108ea 0x39e0d080e682eb 0x257c0de80eb05c1) (w 0x14842b5820d0412 0x271c00084dd01ce 0x79408b877885c3 0xbc024809700fa)) (q (w 0x185c0d0895f037a 0x120407385210ae6 0x137408382e10922 0x13943fa407d8002) (w 0x79613080978ff6 0x92c03e82e18002 0xa441508a650012 0xa74256829d0546))) (q (q (w 0x1f414e8ac480fb 0x20203ec08102ea 0x5d603e85b505c2 0x1f42da8a1f0001) (w 0x223c272888885c3 0xb8418381a708eb 0x1f42da800102ea 0x108a03ec175053a)) (q (w 0x1f4040800109d2 0x22240c783008103 0xa7419d83f312f2 0x427484dd09da) (w 0x203a03ec07d0102 0x5d6000808189c2 0x20540ba8a311019 0x139440742e180fa)))) (q (q (q (w 0x1f400082e10603 0x108e274880e85c3 0x6ca0bac07d02e9 0xa5c15582230342) (w 0xf8c4bd8568852f 0xaae2a6880501da 0x2f415581411015 0xdec14b874b039a)) (q (w 0x13743c983ed0a42 0x5d440682e10fca 0x43e4872500f2 0x20520a0c07d100a) (w 0x40a081cd8602 0x1f43f2826100fa 0x1f400084231032 0x1f240c784c88283))) (q (q (w 0x13740ba880d0a42 0x7340a0807d0002 0xfda0a0c07d0002 0x12041f682f5137e) (w 0x10c400084dd098e 0x15345658ad50b46 0x2034290858d0282 0x1d2a155c07d02ea)) (q (w 0x1e41558297093a 0x20141bd82610e4a 0x14843f2879307da 0x2b542408175101a) (w 0x16340a0854d1596 0x4211807d0f92 0x1f400081cd00fa 0x206040880c82eb))))) (q (q (q (q (w 0x123a155c07d0002 0x94c3e684550156 0x5d41f682ab031e 0x2b54240807d0f92) (w 0x16340a0854d1596 0x1f603e8001039a 0x50610482030ad5 0xc120bac12f1849)) (q (w 0xfbc53142038702 0xb862728a508557 0x302180c0030b89 0x1cc01c40c18006) (w 0xc1624389c28073 0x20ba211c2eb1749 0x13ec181445594e6 0xbae17584328607))) (q (q (w 0x2652219c5b50875 0x139c10e443b89ce 0x123e3208996843b 0x1e32174c41f05d1) (w 0x3bc5b244ad89c6 0x139e2758a0a89c7 0x147e43e81430eb5 0x14be1ea85490ae1)) (q (w 0x1faa115c4910455 0xc0229fc751017a 0xfb44d488b9065a 0x233c4bf43018902) (w 0x1d6a2b0c6850bba 0x6f22b1c735016a 0xa544ce80d10342 0x1364449456f84aa)))) (q (q (q (w 0x1fcc27087f489b3 0x21f22bfc25f0ae3 0x97c03e45859246 0x169612f87f28b2f) (w 0x169e03e857f0001 0x10422ddc5970ffd 0x10c458f45bf89a2 0x50c3a482970b46)) (q (w 0x12042a6846907da 0x98c39180790fe2 0x169c2dd852106f6 0x1fd427487eb00fa) (w 0x170e00485970002 0x2bc34288c30601 0x5243a485d90176 0x1282057c723027e))) (q (q (w 0x1d2205dc4810ac2 0x10c422185a3052e 0x2bc3b582b70176 0x98c39180790b86) (w 0x16ec2a6846907da 0x1fac1bd87f100fa 0x165c00087f509d2 0x2be00485a70a42)) (q (w 0x303205dc1030d1d 0x2d3c1a383b5181e 0x13a43f583e30ad2 0x2bc2d985970fea) (w 0x426e85a70a42 0x1cd2057c00900fa 0x214bc73309c2 0x13843ac430189b2))))))) (q (q (q (q (q (q (w 0x98c14b8b430a3e 0x42c2807d0286 0x2d427085048287 0xd1e05582970ac6) (w 0xd1c0bb807502dd 0x1afc12b856f035a 0x50c055895b17ee 0x1f416784dd0b1a)) (q (w 0x418080af0012 0x50e0578009067a 0x1eca1a3c99d0b41 0xa5a1bdc7af09c2) (w 0x1f4000850584c6 0x13b4270884c8a3f 0x212c27488888ac3 0x54c17445618ac2))) (q (q (w 0xfcc28f8b570ac2 0x50c05780090002 0x1ebc27685008287 0xcf40a142e989ba) (w 0x11d2057c009015e 0x40578143943e 0x1ef427587ae88eb 0x412f80968a03)) (q (w 0x133228fc07d015e 0x1e44294563831e 0x1e439a45978e76 0x98c2cb84e5109a) (w 0x2426e807d0142 0x449c851f08ea 0x19c178407d815e 0x214c272884c815f)))) (q (q (q (w 0x2b605684a488eb 0x129228fc4810e7d 0x16cc44345a795a2 0xbc0f7819a8b77) (w 0x8140ea45c3836e 0x8cc21985728b8b 0x174601184c08b97 0x17664c8849116a9)) (q (w 0x2ea22f1c4630755 0xd8c15445eb8936 0x5c00d82f08553 0xc5e18b831506ea) (w 0x8fa1bacb07080d 0x3ac52645ef8c76 0x187e60587e48bef 0x3d62e380f51051))) (q (q (w 0x3ac07e85d90ef1 0x2064248876c8b8f 0x364362462182d2 0x1854574462b8192) (w 0x18d618d8aba8c5f 0x18ee53282d916c5 0x29942cd82df046d 0x166e130873a846f)) (q (w 0x2b0228cc5190f15 0x261a320c50705ea 0x324057464380f2 0x100414584030366) (w 0x13dc1ea85ca815f 0x5b403b81bc8b97 0xf2c42646478342 0x15ec51646498e22))))) (q (q (q (q (w 0x21602680848c9b 0x100a32fc79d185d 0x29942d04663950a 0x3640cd858e8ccf) (w 0x71411986630c56 0x1fc460f87ab0cce 0xec411b458f9286 0x68430b8917041e)) (q (w 0x177c2a481c50466 0x8de3d5846b08ba 0x29943d584330b3d 0x1fc211bc7ab046e) (w 0x11ac2ef454984be 0x12b4395459f88ba 0xbbc0d946638e6a 0x6844af84f7020a))) (q (q (w 0x5640b5861701ce 0x2b0a082c1c50466 0x149c1ba41b382f6 0x12c2177c0870b3a) (w 0x30721bac49907be 0x36c177459d84c2 0x304a177c4630836 0x19ae23188190be2)) (q (w 0x54c04383751535 0x1f9458984630836 0x32413582f286eb 0x303c5cd819b0806) (w 0x26045f3826b8832 0x118c1ba83e309ee 0x26c40743758f26 0x2ac12781b500ae)))) (q (q (q (w 0x2dec0d0831b080e 0x19fa04dc80501de 0x2dec336cc2f053e 0x1db4249842f0252) (w 0x88c1b385a10136 0x118c3ce8793068e 0x2a6c2938b4c8137 0xdd417787250136)) (q (w 0x24ac40c409b88c6 0xedc04283368253 0x4a63358128810b 0xa2e231828b0c69) (w 0xbbe1b18be70836 0xdb41b180890109 0x118c20d82f6810b 0xc941f786108113))) (q (q (w 0x11d217bc7bf0f12 0x250c3ff43259272 0xede05280e4866f 0x10be20c83db0961) (w 0x108a23ac169101d 0x2e6c2f244239532 0x36c2e380628927 0x9b415e4527883a)) (q (w 0x104a136c94f13f6 0x8722f2c9fb0aee 0x100210ec43b0aee 0x1cea21dc30f083a) (w 0x1e3a308c7fb0782 0x107451d4635961e 0x19ce06d84068cd7 0x1c9c209840d0d4d)))))) (q (q (q (q (q (w 0x233c35088c30a6e 0x67c3038630881b 0x28fc19681fd04da 0x14dc39386b1129e) (w 0x20a407980f483fb 0x14e419582c681e7 0x233c46185a681eb 0x9b636a868d0d96)) (q (w 0x1512209cac7114d 0x10222a2c5ab0402 0x2ab420b45a781aa 0x181e45883270af6) (w 0x18c623d84370941 0x19de0be86430f3d 0x1e436c82310369 0x5f43de879f079e))) (q (q (w 0x64007801502f6 0x128421b8a828d03 0x59438b46a7894a 0x1ac615d85b08d5b) (w 0x270c387840d0e21 0x1b6636a868d0d96 0xfbc301863908ad 0x1a8446188b10c0e)) (q (w 0x1b6c0ce8bba88af 0x230c40785d71162 0x2f343284639919e 0x181c2bb83ef0c0a) (w 0x2b1c35088c31162 0x53c38846eb919e 0xfbc55246ff8efa 0x12cc20882c70982)))) (q (q (q (w 0xd6c407832105ea 0x243403c84f706b2 0x41c001880d100a 0x1a8446186cd117a) (w 0x12941dc8a990d96 0x97c387c6d50d1a 0x1c4636588cf10c6 0x13dc2b7c0db0add)) (q (w 0x1e4c40287e500f2 0x203c20688188e27 0x1c56365880d102a 0x214c3fd841d11c9) (w 0x10243a7811a8e3b 0x1d3e2da8adc8813 0x1c1231cc6391031 0x1d3c402890d061e))) (q (q (w 0xd6a3aec4f30a42 0xc3c20e807909ea 0xa340b287088f03 0x1e0403e875d100a) (w 0x1bac324428d8772 0x41c00181650e2e 0x203c324c3cb0676 0x1b2c03e858d08ae)) (q (w 0x181c40747098b02 0x192440883610c16 0x2a641dd8709086e 0x1a8434684a50942) (w 0x160436586d51186 0x1fd2324c1070006 0x2272384c7ff0dd6 0xbfc26085751322))))) (q (q (q (q (w 0x182c07986071112 0xc02c83610ca2 0x2a8c476817f020e 0x230c35088cf0e12) (w 0x97c08380030012 0x12941dd8a990c92 0x12e43ff405996e2 0x163446784571322)) (q (w 0x10a44948b7100fa 0x97c03e8059086e 0x16625084a50c92 0xd8430586070fe9) (w 0x230c08380030fee 0x182c30340f38d42 0x5dc3bf877d06c2 0x2fdc13b81c50342))) (q (q (w 0x41c00180f301b6 0x1bfa079c6a11186 0x230c07983ef1162 0xeec1e5805916e2) (w 0x97c00484a51532 0x1d2202ccb330c92 0x1d2a079c08d02ba 0x3ce07987e512ba)) (q (w 0x1d3c1dc83cd14d9 0xf3629084f30b6a 0xf342c086390d95 0x2262214c0590012) (w 0x1a3454c88ad0dd6 0xc2c086cb0daa 0x10a621486c1020e 0x1ffc15b8bb116e1)))) (q (q (q (w 0x115e12f833d0fea 0x12e63fd893d0f99 0x97c22b86078d82 0x164004807d0852) (w 0x2ec40ce8a0e88af 0x53c38046398bae 0x18e434284a50796 0xcf43b587f50ffe)) (q (w 0x10a412f860704be 0x164004807d08ae 0x1fac046880480b3 0x2a140d080ae8853) (w 0x16d433381c50466 0xb0c4e640af8cee 0x324349894705ba 0x165c20e8b9b0812))) (q (q (w 0x1b6222bc10710a6 0x115c1e786ad02ca 0x16400480af0d02 0x128421884a50482) (w 0x115e2c086d50d1a 0x115c38a87111031 0x160402c800900fa 0x1b5434684a5051a)) (q (w 0x165e02c80090b02 0x1fdc38e86a701e5 0xc24d808d015e 0x2be2508431020e) (w 0x1a3405787130e29 0x18a402c85810daa 0x2be083800904ca 0x2841d687b517b1)))))))) (q (q (q (q (q (w 0xc3c27a8b9706ae 0x1e405780f38f02 0x2424d8429083a 0x10a622b80af80b2) (w 0x99c17980d10f95 0x46c38783590192 0x1e45cd881909ee 0x1c543c9876d01fa)) (q (w 0x1f42148805121a 0xee42cb80590012 0x1a342508431094a 0xa3405785810daa) (w 0x160436a868d094a 0x235a057c0590012 0x207416b428d883a 0xac42598abd10c6))) (q (q (w 0x5fc42688570ee6 0x2a8c0bb825d0c62 0x6843a8827507ea 0x9545bd81c503ea) (w 0x1fac498827712ba 0xc03e884b0f3e 0x1a84057825f020e 0x22f436b8637119e)) (q (w 0x160436a868d0d9a 0x1c021fac00900b2 0x2adc4a583cf012a 0x5fc0f08321036a) (w 0x182c26084bd0cca 0xec0d2836105ea 0x18c42598abd0802 0x32449487f50d92)))) (q (q (q (w 0x1e3c3f98a5b0812 0x97c08380030fee 0x1b5434686cd117a 0x2e6c03c841d0b02) (w 0x2a641fa841d11ca 0x160436a868d094a 0x2403e858d0d42 0x2563138b71015e)) (q (w 0xfd63f589310f99 0xfd420e807901e5 0x1f4057825f012a 0x225202cc0590012) (w 0x161a04ac4fd095a 0x2ca2057c4fb09fa 0x12b44c2860f03fe 0x8c11f4095812a))) (q (q (w 0x1e92079c3450682 0x14ec1a28bbd07f6 0xc9c25689850966 0x12cc5de41ff8792) (w 0xc2a6889d012a 0x7fc44e43f5820e 0x192c34683f5115a 0x1b2c36a88bd0d42)) (q (w 0x229c44985810d9a 0x11fc24081070006 0xab20ffc05908f6 0xd041c080f30c7a) (w 0x160436a864b1672 0xf2c0a78716855b 0x1f444e8327055a 0x229c25b81070006))))) (q (q (q (w 0x1640ff8a610902 0x46c12f893a829f 0x1e40a880fd1032 0x53c5308857083a) (w 0x2403e80590902 0x199c4c080e680b3 0xf342da823309ee 0x53c2f2873a829f)) (q (w 0xee421886eb0e56 0x1a3425284a11532 0x1b2c36a8735119e 0x1c7c00182410b02) (w 0x2439f87250a3e 0x261c30841ff80b2 0x1b2c36d840d0e56 0x9742c080eb0092))) (q (w 0x69c35a8733034a 0x27c5bd80cf0e6a 0x1c7c39188a5053a 0x2439f87250a3e) (w 0x97c0ffc1ff00b2 0x55b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,67),(3,99135754550044025355288644),(4,168),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1013408882875703348),(18,10884056434532395089986),(23,1044931881915957381),(24,981901280825409620),(27,70427898945368676967424148),(28,76171182104311845520310405),(30,262470492037476332792386478086),(44,9335011852137282674775),(49,68916741616796746657218708),(50,21763099804354644795244548),(55,9297920205609078169724),(62,16979255381),(63,386578382959305066761281567924922548912145),(64,125357211328576),(66,39549036084578883523095986988001755281),(67,77380587593325485431103688),(68,77380587588826834210037913),(70,8265100717857529208985),(71,2509127872200584590782962731572205651737247879),(72,109964048269365),(73,13134590746619634556964),(74,487305287043602413890328299680920874065986),(75,131953475788852),(77,23386847569632150088820496018313588349838568382528),(78,37783433354946641343717405),(79,9334921801040624165026),(80,9335097462316812542088),(81,13208620941484076343320),(86,34156213156237184156172336),(87,1657456611449176144),(91,684627416702812213),(93,716155363678781566),(96,15717068780757343856017412),(98,8264848494286016135264),(101,945897415875457571913424764975),(104,1085469776657326242),(110,1013416031110463518),(111,8117540287063193264261),(115,70126110063690805383889065),(116,954862087519248519),(118,557132866590802964610403598400),(121,6653432566578965862614287772098630),(122,108203030288100962368938063),(123,1085498915863208110),(125,708130115659372115451963482134),(130,4888625283147165312856136061567128),(132,557132262127893157295816245312),(136,124826276857169123925016614),(138,269902967459890680502558244892),(139,1008893737839919200),(140,1013429776953188487),(142,13208337187768711503919),(144,2251617368972795316747496375877660),(145,117108659953811),(148,1139534415078621310),(149,12147204133),(150,7969952790685863182469),(152,56630687998025),(153,563003285842878486),(154,14093884491595489370191),(160,9445818463007429484711),(161,16107995241),(162,815235655193903188),(163,106113812054046),(166,14093884496544566591535),(167,344405802780007902230960230959814141608033),(184,815246651652620424),(185,1932106369059242001),(186,86321930960926),(187,774710406245769369),(188,1135039063399309484),(194,5866749245605119295512),(196,8560081978854747472005),(201,138553766846531),(203,810742502202318980),(204,869294245563089044),(205,1026919682631049348),(207,161631296610310),(209,8892375574860163776647),(211,125906699329705),(212,9335137974922853712041),(213,1711437685778645052),(215,5131922579947303091869184766943368),(216,900826038614425628),(217,139101174407331),(220,1085495066498506915),(224,141300197539990),(225,1769972931565568044),(228,1026924081684324520),(229,8296352310013454361379438493581316),(230,131954281095232),(231,38388006841633956350369812),(232,68629144009654251201440942259461283910),(233,38388006850641155940950047),(234,102266259734690),(235,15237582624165011775561),(237,114861087508177387602190381),(239,13134550210374361653293),(242,131953475788825),(245,633901471333153050184327495884),(246,9298023809293577584788),(249,70125372311035192617795718),(251,13577312602188096593959),(253,13208337187768912715823),(254,520010946544903902532153505409177292898329),(255,76472416872028388968628248),(257,3431418694817707868166),(266,13614260143428863828028),(270,4685981958111276752969),(272,837766848812695697),(275,314470019275912684101796749334),(276,8560158544446727987336),(277,115457101755155196991250463),(282,1085478022457639057),(283,5192923329040751799488653531881568),(285,108203546882508916916019270),(286,1139543212245196964),(287,11953940565911115702276),(290,314474552673922235021151223861),(293,869296994543542434),(309,328070089273751467702698589113666761932953),(310,13909417042062300864591),(315,1139510223205318804),(325,76472970819351584565723336),(326,7859218291844371890324),(327,869298643609600157),(329,851279847053607069),(331,125354526973976),(335,104464947339399),(338,7084401004151520624668),(340,14966956190),(341,1540281106178498585),(342,76472416872028388968538136),(343,14093884498192559104071),(352,477901681024119832446497931414),(355,13208364209916567396422),(356,8892235973167319941255),(358,115465033918169381509677135),(368,13577375657532561612848),(369,113945870734198511432958029),(371,80273342496835),(372,1026913634713018473),(373,262474421489161483201370275844),(375,5132014198391723349317386837065792),(376,887298196832829572),(377,896305396087570564),(379,267918644973839529901292241562628523247377052640264196),(382,111225344864161882049978405),(384,125352781996117),(385,309519165997544756919495245870),(386,12987079847173117173777),(387,16107503721),(388,12027664488512367419431),(395,1031444175731146949),(396,4706043976286440924873786215661721),(397,1026932878649892996),(398,1026937276696404100),(399,594282856124284704547885072516),(402,16107765865),(404,1026944420367073310),(407,99516742074432),(408,13503584177088541343783),(410,13826064583),(411,9445872497404247261236),(412,13826056326),(414,1139543212245295273),(419,9445872497403442348194),(430,8818588621107931717828),(431,125359158239381),(432,15053020595190753755202),(434,923326993851793540),(436,8560262138234817020038),(437,932334193106534532),(439,12618144960200965808201),(440,986377388634980484),(441,108203546837467422882717769),(442,348491185451032967698879480630433356783680),(445,15302156393),(450,7859218307238809895077),(451,15053034108739421585474),(452,1031445275444158665),(453,129661279064764051601522700),(456,125907571646597),(457,1031441426146336915),(460,8892362091552025682056),(466,1134994527406293116),(468,4612235510914549719069),(469,1031448024491663561),(473,38388006967742993730805780),(475,6641530511650326749316),(478,1139516820744937641),(480,1139527816666587289),(488,1585329197751697425),(499,77380144848956864352297136),(516,544758907138869153593524551812),(518,1022576860013929463194206322775),(519,96218610131094),(521,25636462686),(529,58488182002523373418568932607524397062),(531,1085498916937015470),(533,126035128804232467466305562),(534,14020088513049668321325),(535,77379554490089514330595529),(537,76473450488728050480783522),(540,124827125470451857217085534),(541,1031445275242733721),(543,34156213156237184156049425),(549,69218419633349396719222920),(550,626455695254534937466092306496),(554,9334867745748991246400),(557,702630816807034901),(563,34156213174255431157792848),(564,1139536611148849264),(567,981897982156275784),(568,1135030266232471708),(570,123705326616640),(571,12618126945802657652809),(583,484580867950477526198262923972349360717860),(585,68916889244803528857551001),(586,15034212510),(587,1044961021121699973),(590,3579091735399373381661),(596,9445602264933595472041),(598,13208364209366677250121),(602,626455694996226473390339440704),(604,72543998546855966639030324),(609,108202919607636519910301769),(610,11140587543),(617,8560158547195238596744),(620,15301853289),(625,3579082729299630088217),(627,6678387956154769383516),(636,7121294492298605027490),(640,131956697489513),(641,1711436585125773371),(642,125354526974017),(648,127554288820296),(652,127554288156696),(653,13429734148748914294828),(654,13429788193594314162220),(655,684600476050317336),(659,4259907877084838530895872374890376583166222401),(662,4612122919274464043068),(663,77380144830928721678827695),(664,1135039063399170220),(665,1135037413527748780),(670,113945944521174806136946767),(671,7379508363184359145493),(674,7748786679091591283086777245089855),(675,106114214781063),(676,123157382692929),(677,16040706222),(679,124825649627337670324174870),(688,15302459497),(689,1044961020786155689),(695,5132046386948364836419500514680968),(696,125356406022196),(703,125356406022209),(706,125359358812256),(711,42540427911503047777942664998724903008),(717,131951596798005),(718,12886376473),(719,9335061429123894853728),(722,125356405981249),(723,8117540287062857719961),(733,1157564208629399648),(735,103367253227169749989515346),(736,3910970977696532979718),(737,71637415128336662732808358),(738,860289795288826018),(739,7748727287287300584275039063040065),(740,38386973855493776128655380),(741,5192923329040124520107159407894690),(742,1823994134176776196),(743,1842008532686258180),(744,107598235323386768985759749),(745,15385147560759206117436),(746,11400650838089163833364),(747,124825428261900238379884582),(748,115465033918148489311936534),(749,15975150612950527803412),(750,4685909894469455069254),(751,1008926177124515936),(752,4686036004055785652309),(753,1139536614907355337),(754,1022653929551479262814497652823),(755,3252501),(756,572019281593180191),(757,123708010381336),(758,57181114916931),(759,14315123807345938309124),(760,1013430876733087897),(761,138550545711129),(762,3547417),(763,4228177943),(764,3547421),(765,3547423),(766,3252517),(767,63477898215838766420811390550945636414),(768,3186983),(770,3252519),(773,3350823),(774,14352044320389790793794),(775,14499618272979467206722),(777,1819512527466643500),(778,1842030525603495980),(779,106115691282594),(781,14942340130748496445506),(782,633901471333153050184327233708),(783,105565197107252),(784,8301746486029438345280),(789,8265100695865148883040),(791,277332120402588641210264829996),(792,1585320401255981085),(794,12617801780),(795,3547457),(797,9334921799939837313159),(798,3252549),(799,2990405),(800,13135149241901763059813),(801,8892235973167320187033),(802,3252551),(803,4706073685939803866490833024024728),(805,3514697),(806,881479806750249125659288428580),(807,1612345298226036774),(808,14610298737421724516418),(809,2941032),(810,3006791),(811,80273342496875),(812,92368775725188),(813,1026900988382969956),(814,2271892346101135253292025345753104),(815,633901773564526866505185640607),(817,108206240237746418235400216),(818,108209708009455645025157126),(819,9445872497404247654562),(820,8892402627796626964589),(821,1031441426146336916),(822,475420965131558622090211917888),(824,7084252354570109820981),(825,990909029164687513),(826,869298644079460514),(827,8892199931175758929992),(828,900800198816596040),(829,954843394345042004),(831,864771401797632064),(833,1134987379439861884),(838,3514721),(839,80273342496894),(841,1080944183911415920),(842,80273342496854),(844,139100368904339),(845,37783433336941040001228877),(846,563012082607079492),(848,3383655),(850,3449191),(855,77380144848956865694474416),(856,14093884489946221633567),(857,80273342496870),(858,684627416702812184),(862,14020088513049668362285),(863,12148121748),(864,62128917299273),(865,1860053722890649650),(866,1008886589873487968),(867,314474553079800153585719427120),(868,810728206269186100),(871,3088753),(872,1139534415280119956),(877,463922444504735766),(879,3481969),(880,864775251229179968),(884,127558718431396),(885,68623971405938607291108791166635155522),(893,84114653020176),(894,4686036005155297280085),(898,70125667467947571225632921),(899,15385071003414905503780),(910,72543666703621023471304756),(915,13208440776058035019846),(916,99516809420947),(924,76169742915970285777748092),(929,7969952817076222886035),(935,76473450484245892672528553),(946,38387896287281850679541840),(952,711649014467035166),(960,8449568166842304110745),(964,12618036865012607426579),(968,933473288400235097203642277958),(970,1026940575633997924),(973,9445872508401713119436),(976,77380144799411771899814089),(980,12617996332616565071891),(982,1044928033289609351),(986,1139527817472057497),(988,8855301951524280041616),(989,139102985756733),(991,12618036865013211799574),(997,1044931881915850887),(998,125906229469332),(1012,25233858633),(1025,72846082639502610793832584),(1033,123705326026768),(1046,5192893613643810465444967877189801),(1048,1080962875139153972),(1051,574469467638996422422275620996),(1053,99517144924293),(1054,959366236768223379),(1055,125357748371561),(1057,1026937276695650388),(1073,1720444882952609823),(1094,564555066070044689668406050948),(1104,72846230253987597116801177),(1112,12618036868861838114889),(1113,12618036870511105556559),(1114,846776247090651269),(1115,1720444885033271358),(1116,1540282755446382614),(1117,1720444882952806462),(1118,3416421),(1119,12618009843414641926169),(1121,3383639),(1122,3416445),(1123,1715924790651093072),(1124,4612235516962065334364),(1126,12544348973408069525524),(1127,3383679),(1128,3137917),(1129,38388006873161902521286687),(1130,972894630990479493),(1133,314474553079800153585719410768),(1136,8006697660041149349940),(1137,3137913),(1138,990910679572979865),(1140,2271904730338006202848682145497134),(1141,106113140523038),(1143,4686022494356415168604),(1144,14020088513049064382509),(1145,3468379745758919294996),(1146,977365238222061640),(1147,104464746012825),(1148,4612154446119847567377),(1149,977365238222078024),(1152,123705326305310),(1153,84119082500126),(1154,1540285504695230534),(1155,3416405),(1158,8006751703236677795904),(1159,1062975419631304873),(1161,1720444885033402462),(1162,99135939067026007887781958),(1163,9445818439365111021737),(1164,1013428677710029001),(1165,8006751703237483102272),(1168,1720444882952626235),(1170,106113139982364),(1172,689132662241525788),(1174,8117540287063462060180),(1175,12751003671),(1176,7379386762146062336052),(1177,38388006967746293205024816),(1181,689132665060360244),(1182,8855126288044705611828),(1183,262470492037476332793191841836),(1184,117110606307475),(1185,1153060607593291957),(1187,104464947290247),(1188,84122774044798),(1189,7305671843998910709895),(1191,14093884491596093440062),(1192,7969952816526467080339),(1193,105015844151461),(1195,1080989265095893016),(1198,139102516584605),(1199,104465350074518),(1200,3514709),(1201,9297843613625530097688),(1203,84119082680384),(1204,8892375584755768656008),(1208,1153060605445120093),(1209,3449209),(1211,1720444883154198590),(1212,13423149161),(1213,16040648878),(1214,2793576),(1216,77380587593332631719485609),(1218,13208332683068834390054),(1219,8892235973167320187016),(1220,563007134200651836),(1221,14020097521897922011165),(1222,1711489367120257146),(1223,1044961021927170212),(1224,14093884496542821785631),(1225,1724930340168572950),(1228,125906699329709),(1229,9298240004618901356740),(1230,1139514621721690274),(1231,38388006895683748747452445),(1232,4612235510914550038588),(1233,4612235510914415722556),(1234,11990861078954968186946),(1235,9445872501801958678696),(1237,8560081976655388745861),(1238,4686022487209388245054),(1239,139100368904325),(1240,3579091739247999860806),(1241,4686035998007800537158),(1242,1711437685778645084),(1243,12544222866021097578525),(1244,1711437685778513980),(1245,4612172460519632535612),(1248,14020088513050473668653),(1249,1585329197751713809),(1252,3121493),(1253,14020088513049064480837),(1255,99136086640987943144570948),(1256,37783433282889047305846804),(1258,1535796200598110268),(1260,12617949317),(1261,3407976),(1264,12987210442766017019989),(1265,1044961021926867077),(1266,756690507694612573),(1267,11275083871),(1269,314470321470415540720478142508),(1271,14020088513050473963612),(1272,103367843513964111937658905),(1273,13208364209916567248966),(1275,12544348967910376710164),(1276,12544348967910376710169),(1277,14093884496544566927454),(1279,105565935476894),(1281,7822131103828367581207),(1283,38388006841633956014825492),(1284,38388006850642804537008153),(1286,1080989269122424916),(1290,14020088513050473963580),(1291,138549069316191),(1293,572025879132864572),(1294,3088727),(1295,16106987621),(1297,3137640),(1298,468426044132179990),(1300,1585320401457192977),(1301,572025879132880958),(1303,468429893160960036),(1304,1153060609002873020),(1305,4686036001856091045919),(1306,14227914835),(1308,1720444884026613847),(1309,1031443076219478164),(1310,77380144857962415681773744),(1311,115465033918161135172050969),(1312,108202919607636519171989542),(1313,14020088513048594579485),(1314,9298023808193663434908),(1315,125906229297285),(1316,13208364209916567396390),(1319,25233776713),(1321,38388006850642804872568861),(1322,38388006850631809420886047),(1323,77380144830940816776732848),(1324,86868398710876),(1325,810732055700734004),(1326,4686036001307006525513),(1327,9445872497403912102053),(1328,10603995231),(1330,1139516821281816738),(1331,6641539505101927538740),(1332,106114013454486),(1333,14093884498192089227295),(1334,1153060609002873052),(1336,1139534415078531225),(1337,139101174407316),(1338,14093884498192089202719),(1339,106115020071065),(1340,1540285504695230486),(1341,126035128867289459990429732),(1342,12027736547755672788998),(1343,6678284360167790911561),(1344,9445872508401712857269),(1345,123314603042287727034376258),(1347,2576128491667288936085707345477676),(1349,1585336894333083677),(1351,38386973864503724162400276),(1353,106114617516182),(1354,65289669037080275546341511),(1355,1139529467276402889),(1356,193520556818509),(1359,14020088496555383365692),(1360,9297717511186293530646),(1361,117110136406169),(1363,14020097521898996146236),(1365,4612235510914549817373),(1366,108209708009455645025157143),(1367,1711436584052023325),(1372,58488547110658666822501498481793318961),(1373,1139534415280120004),(1374,108211847831768195333365839),(1376,13134568226422474448964),(1377,139101174407332),(1378,12080627737),(1379,210015244607582),(1380,1720444882952659003),(1381,1157494381789184064),(1382,77380144848953015792959657),(1383,262463237744553761983627837444),(1385,108312969494662),(1386,1157564208629153856),(1387,1248986025796747394734326425294449235749904430),(1388,4686036001856762134559),(1389,76170185763930494244798588),(1391,1720444884026376251),(1392,8449599694788474871961),(1393,115457101809203891151839319),(1394,2271899778577775274351287710793772),(1395,2271899778577775274351287710793789),(1397,119860593524822),(1398,125906229338245),(1399,1157564200911634496),(1401,65289853509026811628535944),(1402,99135754586070623149162501),(1403,117110941851805),(1404,1153027620096835647),(1405,8412688192242478907524),(1406,8412688192242479177875),(1407,4686035998008270356542),(1408,1134993975838253151),(1409,4686035998008270356540),(1410,4686035998008135876639),(1412,119688342092277903713206338),(1413,109959619207239),(1414,1085473625552068770),(1416,959366236432547868),(1418,70125667467949770584162437),(1419,1711436585126035547),(1422,972894630655205523),(1423,3579091739247865643028),(1424,959366238110498973),(1425,107599010100150317097787465),(1426,14093884498193632993367),(1427,13208337187768711651407),(1429,4686036001856426614813),(1430,1585320401322975249),(1432,25233776741),(1433,2891880),(1434,57181114974300),(1435,14020088513050138124341),(1436,57181114957904),(1437,3088737),(1438,207264452165724),(1441,139100368904345),(1442,103366241001625),(1443,38388006967746293205024828),(1444,7708226811039982178460666096820289),(1445,14966907014),(1446,1139543212715417820),(1447,1139543212245655772),(1448,3579091739247999860758),(1449,4686035998008270037021),(1451,99517144965253),(1452,38386973864499874327928852),(1453,57181114974288),(1454,563007134536286237),(1455,1139534415548391605),(1456,4686035998005518393373),(1458,3579082729299630088214),(1459,851250156950847580),(1460,115457101755155197662339103),(1462,8892402627796626940069),(1464,3375208),(1465,9445818464107209556049),(1467,111225344864159680946511889),(1468,4685968444013859700798),(1469,117110136447109),(1470,1585320401323089951),(1471,25233760329),(1472,1031430430090764457),(1473,1031445275242733716),(1474,1031423831812808851),(1475,72846340934460285912645768),(1476,107598235323386772274618404),(1478,8264880003536931782708),(1479,1134991228871409788),(1480,2150173130585465956269840052797468),(1483,1139531116745236676),(1485,990909029500002437),(1486,66498890031625530464845957),(1487,12618144951404268347417),(1488,1139492078041432116),(1489,881479806750325711042411012194),(1492,106109314777112),(1493,14093884498193834369086),(1494,6678284360168126455881),(1495,1062977070777934025),(1496,124826276812127629019258942),(1497,13208765042928458195045),(1499,8265010639265696841756),(1500,959372835650085017),(1504,7261360160768925103073702306693124),(1505,21104030009139818081447655068085469228),(1507,12987079838376689066064),(1509,881501563393400308432514744324),(1510,14093884496543895789647),(1511,1720444884026400827),(1514,1711436585125765173),(1515,14093884498193834369118),(1516,981897982156111924),(1517,1585335794821480477),(1518,14905541226988472623148),(1520,104464746012807),(1522,1080951329260044316),(1523,105565197107264),(1524,12080840830),(1526,8892344063958235553945),(1528,1085493417432490153),(1530,132506520494249),(1532,1085493417432424617),(1534,125906229469205),(1535,1139536612759609513),(1537,8560320667435773526149),(1538,7416383844085530919065),(1540,98966247579672),(1541,12080840769),(1543,8892344063958369771673),(1547,13134550211474074664996),(1548,138551351017497),(1549,8301940149613401129108),(1551,123155503644725),(1552,86321931223093),(1553,105563317248024),(1557,123705326305308),(1558,103366241132713),(1559,105014904504479),(1560,108209708009455645226483718),(1561,8264902534729476866100),(1562,12885934133),(1564,123155503644737),(1565,6678405983748827086872),(1566,77380144857960215047700649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd2050c4f50141 0x1ad21e5c6eb088e 0x257c0d28277019e 0xf365bd871f04ba) (w 0x176438d829f0309 0x230c5bd83cd01d6 0x9fc16b4185919e 0x129454c8ad713d6)) (q (w 0x1b5c36a86370d1a 0x16c445985430b02 0x61415889771176 0x230c4678ac90796) (w 0x1c640ff87370006 0x1c8c39f800912ba 0x1cd45b88059055a 0x10345b8427f80b2))) (q (q (w 0x1bdc03b80a10e66 0x87429b872b087e 0x1c8c39f827f0e6a 0x7fc02c8009055a) (w 0x15ec20584d480ef 0x16428f807683ff 0x1faa03bc26100b3 0xee421886eb029e)) (q (w 0x1a3425284a11532 0x242c086cb0daa 0x17920a7c78f0fce 0xab65b8827f919e) (w 0x1ffc3f2814f0ff6 0x1dc3fa414f80ee 0x1cc3494077829e 0x98c03b414f80d6)))) (q (q (q (w 0x2b1402c407780b2 0x6a203bc0770902 0x1db20d4c29d013e 0xcbc07580ef096a) (w 0x2cc08643cb8b1a 0x105c0de82eb00ae 0xfc42fa88c309ee 0x289436b86cb100a)) (q (w 0x684059c5810db6 0xf2c14a899d01a2 0xf362c6832f0352 0x2cc2d085650b45) (w 0x954067867f034a 0x1d2c54583cb079a 0x2dec02c81a91032 0x1dc4ae858d065e))) (q (q (w 0x12842188a990012 0x1b3428387068167 0x223c25985810b46 0xa7456181a702fe) (w 0x128421880b3102a 0x2ce59980770012 0x224c02085d100c9 0x230c13f810d082e)) (q (w 0x15ec1f885f5117a 0x289436b86cd0d96 0x1061e783c90b02 0x9742d181a5063d) (w 0x33c0bf804101d6 0x27c56181a70156 0x16414e8a73077a 0x2403b8b7b0a9a))))) (q (q (q (q (w 0x1062508431094a 0x2cc02082ad1031 0x2ccc03b858d065e 0x227c346804080cb) (w 0x204420981a90de6 0x1dc00480650f6e 0x1a3a020c05904c6 0x2dec22a8547019e)) (q (w 0x263a032ca611032 0x98c03240b389ea 0x1dc02080658902 0x2ea020c0590012) (w 0x30bc14f40bb8202 0x1062f68040863f 0xcbc40781a91131 0x1dc00480410b1a))) (q (q (w 0x105c1558422865f 0x9b407788c30d1a 0x1b043be86cb0daa 0x1acc01d85470b02) (w 0x203c44e8a73019e 0xcbc5bd8059112a 0x98c00480770082 0x164004806500b2)) (q (w 0x5044c3404180ee 0x1cd4272873a80b3 0xce43da801680cb 0x1e045cb8357075a) (w 0x1de187841d00f2 0x13740a1832500ca 0x172c2a5856a8283 0x16d40d08a650866)))) (q (q (q (w 0x20403c89870466 0x10426e856106f6 0x11ac1f4426d8012 0x5942b583af14da) (w 0x148411985b50e9e 0x203c2748804865f 0x9b403b832f0797 0x10426e80090936)) (q (w 0x6a4130857084db 0x241bd8081052e 0x131a1e6c26d0082 0x21c1d78317862e) (w 0x8cc2da874f0ad6 0x137421283cb0a42 0x9b41e68521175e 0x10426e80090936))) (q (q (w 0x15bc020857f010f 0x158426e800900f2 0x104282804106f6 0x13a442b426d810e) (w 0x13a43f543af913a 0x13a439543cd8fea 0x97c1e643e98e6a 0x302a1fac0870082)) (q (w 0x10426e83f500ee 0x21e004826d010e 0x3441fac1a1036d 0x63c0d38295133a) (w 0x241368469010e 0x21e2a6804109ba 0x792136c17702dd 0xc940a0830f0ac6)))))) (q (q (q (q (q (w 0x10426e80090286 0x10742d34041810e 0x26442488476810f 0x3720f2c8cf1186) (w 0x1f943ff8831147e 0xd6c026835081bb 0xfee49d873e852b 0x202c56a82370b1d)) (q (w 0xdcc44342378082 0x21242c086cb0d42 0x104441887b0b0a 0xb7452f81b48817) (w 0x251c30b82db05b2 0x2e6c204862b034a 0x1e4020880b0f56 0x235436242dd883a))) (q (q (w 0x1e408d80ff01f2 0xec41a9440d883a 0x43c0d2833300aa 0x1e420683ff0c56) (w 0xb74020859f083a 0x10439882370816 0xbbc1ba40558012 0x29c4087c04115aa)) (q (w 0x2604135423782d2 0xb7627b83e314e2 0x118c0b48793046e 0x199a11bc04115aa) (w 0x6a4231871f020a 0x1c9438f804115aa 0x8de02a8009046e 0xdca044c5b70111)))) (q (q (q (w 0x203440288190ca6 0x8dc0a18089102a 0x1ee444642ef80aa 0x19fc0d2894713fe) (w 0x54c0b384090192 0x2e6c03c841b0482 0xdd6044879308c6 0xdd43f280db0811)) (q (w 0x1e45cd80890f26 0x118c004841b05de 0x198a044c23700aa 0x2a5c3cd42ef8ca6) (w 0xbbc2db841908c6 0x1cec392873f0a6e 0x8dc0a180890e66 0x1eac0d4405580aa))) (q (q (w 0x8de13087f08113 0x154004880b0112 0x6cc3c740898082 0x41c0d4810485df) (w 0x15413082ef0cce 0x2b5404484630012 0xb2c10741058082 0x27c404d876d0116)) (q (w 0x43c1a382231032 0x12b44c28535033a 0x10456a8009100a 0x230c3c9808908c6) (w 0x2042c086cb0d42 0x22e082880d00aa 0x30f42b9864106b9 0x9843f283470446))))) (q (q (q (q (w 0x22c27b841907c6 0x2042c086cd117a 0x118c0828793101a 0x240208ad50112) (w 0x16a436d408980aa 0x118c19b408b895a 0xa74540409b8b6e 0x15402082610fe2)) (q (w 0x2dec11b41058112 0x6743bc8a69022e 0x2bbc29b8a49147e 0x230c35088cf020a) (w 0x21ec44185810d96 0x50c02a80090082 0x118c4a141058112 0x98406e410f8b6e))) (q (q (w 0x160436588c3119e 0x50c02a8105021e 0x10bc3cd40dd8112 0x7f41b98479100a) (w 0x202c23188151032 0x233c35088c30082 0x41640685810d96 0x15640fb850b0079)) (q (w 0x40c0d7844c807b 0x33c33f806b053e 0x2e7413087e508aa 0x1db420c803d0772) (w 0x2014190832d033a 0x1c9c5248a3f1472 0x414577853706e6 0x1a8446786df01ea)))) (q (q (q (w 0x160436586d31186 0x204440a880d08c6 0x37440587931002 0x10402a80890286) (w 0x167c472403d8012 0x212447a84f70a5e 0x1eac06d82770446 0x1de40ce817680ab)) (q (w 0x71402a81e5130a 0x97c3f880db04ee 0x1f42c086cb0d42 0x21ec44380410f56) (w 0xb2c3bc40558082 0x9dc424895f03ca 0x97c3f880db0a4e 0x1b2c46188cf0b8e))) (q (q (w 0x1542dd87ab0b02 0x149c2a440558082 0x220c44383731092 0x2401e873100aa) (w 0x1b2c46786a11186 0x1042c2887b0b02 0x1e1c1b9877280ab 0x38c35a40898f06)) (q (w 0x1e845a58c0e81bb 0x2614497808a820b 0x1b2c35081050ee6 0xadc3bd89470b02) (w 0x29c43f5408b8562 0x97c2088321181e 0x230c24881e51176 0xa2a087c6cb119e))))))) (q (q (q (q (q (q (w 0x2ec423c84b107be 0x106c2d984630ee6 0x43c3b382dd02a6 0x118c01e80090d96) (w 0x22c2c081530b66 0x16cc231803d0012 0x29c4135408b82a6 0xf8c0828981002a)) (q (w 0x4162d9846309ee 0x2d34190864106a1 0x104420c84f707c6 0x12440f288bb0e56) (w 0x233c4618463056e 0x1c7c32f8184821f 0x22f4087871b1812 0x118c2c086cd0d96))) (q (q (w 0x4a404587330b66 0x15401e82cf0012 0x118c2f887fe8117 0x1cfc02a803d04be) (w 0x79412f871c821f 0x222094c8cf0456 0x97c3b5408982a6 0x54c3b3840901b6)) (q (w 0x4a404480791736 0x106c2c086cb0d42 0x36c2d2408988c6 0x212c03c8b9b0812) (w 0xca2094c7af0836 0x223c094821d0922 0x1c8a044c4630112 0x6142e0848f0302)))) (q (q (q (w 0xc15882b3056a 0x1eec17041298e6e 0x55c37b821905ae 0x28e4196871b0252) (w 0x1c9c07a8a490456 0x22f435088cf0dbe 0x1b3436586d30c6e 0x12cc23185810dae)) (q (w 0x224399873b0a6e 0xf4004808b021e 0x41414b408980aa 0x15404481430ac2) (w 0xf7400840558012 0x17c57a408987aa 0x3c419684168117 0x3d61f887a881e3))) (q (q (w 0x41619387891781 0xf601e826300a9 0x1cfa02ac463169d 0x104443881902d2) (w 0x4a627a8076821f 0xcba087c25f021d 0x29a43bc415789e6 0x136c24880eb033a)) (q (w 0x220c29b821d0a9e 0x104424832702ae 0x4a42c086cb0d42 0x24020880b0e62) (w 0x1dca0abc10f007a 0x67447b418582a6 0x14dc13f84db0c42 0x1a841938169102a))))) (q (q (q (q (w 0x614248827e835f 0x160436581af10a6 0x2401e80550252 0x1c6c24882ac835f) (w 0x6bc392873b02b2 0x55c02a810f0562 0x5a440a41af807a 0x15d4261818483fb)) (q (w 0x14dc4a785ad0922 0x1b2c35088cf03fa 0xf402a81290b02 0x12442f541858012) (w 0x1cec5b888cf129e 0x1540d781850e4a 0x43e087803d02ae 0x85c307851305c1))) (q (q (w 0x10c0cf85c10c06 0xc9c0eb854f09b6 0x233c29b8a390d42 0x43a021c2b50566) (w 0x1dc398410f84be 0x50427480551092 0x36c619414189ba 0x43c25b87310fe2)) (q (w 0x104004803d0282 0x1f41fd8ba082af 0x6be0b48804830b 0x6bc10e81530c41) (w 0x504087818503fa 0x4a40ab80550082 0x1b420c2c009007a 0x1faa0d7c41b07f6)))) (q (q (q (w 0x1b3c02141d78be2 0x1a8426184ff0b02 0x2ddc40940438a6e 0x124429b80430d72) (w 0x233c2ff4043843a 0x10c5b885370d42 0x6140d781d70972 0x43c001807d0252)) (q (w 0x15423180410282 0x10e004803d02ae 0x874248831f0e35 0x33c15386b50e7e) (w 0x1cac3e68b7b034e 0x1c7c39d87230756 0x55c23180550086 0x240208141021e))) (q (q (w 0x63c5c64043807a 0x1042c682610fe2 0x26c40c410f84c6 0xf40218261021e) (w 0x564533409b8012 0x2d7c3fd821d0253 0xa9c336876c8283 0x2dec0d38491019e)) (q (w 0x20543f2821d0f9a 0x15423181410f26 0x201202ac261021e 0x178c3f541418756) (w 0x26c02a814116be 0x10c087846304c2 0x10c1318009007a 0x10423a887c807b)))))) (q (q (q (q (q (w 0x10e12f803d0e6a 0x118c02185f10fe9 0xf4020887d0e6a 0x9845af87f48087) (w 0xf4020887d08c6 0x98c40740418086 0xf6021803d0082 0x412020c1b30f25)) (q (w 0x2ba021c8c30d42 0x4b202ac89f0792 0x38c523409b80e2 0x43e2798008815f) (w 0x146a096c4f70011 0xe7448241418706 0x5c46174157964e 0x3a64a381a501d2))) (q (q (w 0x1cba0c2c263100d 0xf440441af80fa 0x98439741d7900e 0x1fb403e87ee83fb) (w 0xf403e867a841f 0x3c00a87a7042f 0xf43f642198032 0x9ae01e87a2846f)) (q (w 0xa2e14e81a91501 0xf413585b70fa2 0x8de130823684d7 0x9ae01e872d04d6) (w 0xf43968bff046d 0x8de01e87d104d6 0x8dc0fe426b8fa6 0xd1a16ec2370fde)))) (q (q (q (w 0xb7414e809f0952 0x9ac11b85b70f4e 0x27e11b885908c6 0x8de16c895f14c9) (w 0x1fba135cbff0515 0x16dc3d3826b03fa 0x27e004809f00fa 0x2baa0a6c2bb0299)) (q (w 0x27a018c03100fa 0x13d4004409f82d2 0xa2e0da800884d7 0x19e216cc06b0011) (w 0x2e140c78aed0f5a 0x278a16ec4dd0ac2 0x10d41b04195832a 0xca60008808863f))) (q (q (w 0x24a412a432d83ae 0xcbe12082750506 0x216a10ec4810439 0x9b219bc07d007a) (w 0x62c16d809901aa 0x251c3d687cb0236 0xd5c1b4805300a2 0x1e427a830f0f02)) (q (w 0x1fbc01e820e84db 0x3c00c8658841f 0xe040034373802a 0x14242ab80f2800f) (w 0x97c551878e86eb 0x433d838382f6 0xba400087a28763 0x241c1851109ea))))) (q (q (q (q (w 0x6400a867f0676 0x13a41d842e9801e 0x6433f82e90cf2 0x1c7c3d98015001e) (w 0x13a44c7879e85d3 0x24fa1c1c17b09ba 0xba434a43b18742 0xba600a800f0032)) (q (w 0x263a1bdc38306f5 0x14621c1c17b09e2 0xffe00084dd09d2 0x1b1c3c582111809) (w 0x102e0be817b0a12 0x12443b380fd028d 0xdcc33b87bd0816 0xdec19d82170f82))) (q (q (w 0x3c3d383ff0cf6 0x1c7c3e280150032 0x5e4267414785d2 0x1ebc1c1830f0876) (w 0x85c0bd81c7028e 0x1c7c3d383ff0cf6 0x51e00a8019001e 0x14dc5d584c50a9d)) (q (w 0x29d43b84179919e 0x3c00c82b1058a 0x12443b84373802a 0x97407580fd0db6) (w 0x160436588cf06e6 0x19ec1bd81470cf2 0x1e9c10b83ff0f82 0x5400780190f8a)))) (q (q (q (w 0x51e174871f02fa 0x244a1b9c98907f1 0x5ec374437b9446 0x95a1ffc4c90a62) (w 0x102e0bd80151622 0xffe0bd81c707fd 0x86e0e186190435 0x10363c78b1104b1)) (q (w 0xc2626b830909a9 0x98c13082ef0f25 0x104e21a8b1685df 0x14dc2c182150ab5) (w 0x103210ac50909be 0x5413a827d0506 0xbbc174440d82f6 0x1402020c041059e))) (q (q (w 0x5e2177c4dd07fe 0x19e435987c5064e 0x1ebc28384cf061e 0x5f40bd8a150b26) (w 0x1b3446286cb04ea 0xbbc3e087a70b02 0x6400780410a9a 0x160c3e2417b802a)) (q (w 0x18d402087c102f6 0xbbc12080010cf6 0x5400c800f0082 0x6400786950a9a) (w 0x98c33f4041802a 0x51c3d9417b85d2 0x104364826105df 0x10600a8019001e)))))))) (q (q (q (q (q (q (q (w 0x1e52184c6450611 0x153426e84eb1336 0x11bc20e80b687ff 0x1041b2836b06e2) (w 0x10417884010847 0x11cc06a80b68853 0xdac1b88aeb042e 0x10ce214804106ca)) (q (w 0x196c28488db0d1d 0xd5c1dc84dd09ea 0x1a0c072807906a6 0x10142198abb08ca) (w 0x90423782f305e2 0xdac21484310cb2 0xd4e020837106ca 0xd4a214c4f51335))) (q (q (w 0x1aca1a9c6b30846 0x2bac33d800109ca 0xdac1b2837106a6 0x2c4420343538082) (w 0x1662211c4310892 0x4ae2848a7b0256 0x15344cd84338cb6 0x177c21186cd118a)) (q (w 0x1604000867b0832 0xbc41a986c907fe 0x11bc57582170d06 0x1041b2836b06e2) (w 0x10fc27a8432887f 0x177c36688c50846 0x1a0c23784190b02 0x85c1ff80010cf6)))) (q (q (q (w 0xd941b58aeb05e2 0xd4c364804106e2 0x4ae462812a8867 0x1b3409584290f29) (w 0x10cc20084310b02 0xffc34180010cf6 0x2bac178854d042e 0xd941b5837108de)) (q (w 0x19641a986c90082 0x230c35082f686a7 0x136c2fb8baa85ef 0x14dc4fd81ff0f7e) (w 0x1a8446184ef064e 0xd4c3f486cb119e 0x2bac10b86830b06 0x1041b8836506d6))) (q (q (w 0xa24065893e83ff 0x85e228843d04f6 0x7fe34781ff0d65 0xd4e1e4847b093d) (w 0x6d21ffc5770829 0xa242c94415834a 0x1012214c6150606 0x85c50a443381b2)) (q (w 0x14242c189b50a7a 0x1b2c46786cd118a 0x1d5210bc6d30dbe 0x9545a280ab16b2) (w 0x13dc210811a887f 0x34420a87cb049e 0x30bc530843f04de 0x19c4a382b102e2))))) (q (q (q (q (w 0x21ac3d380ff034a 0x2782210c87910b2 0x1b5409e843f8d1a 0x21bc27085810152) (w 0x95c0c6869501f2 0x21b442c886b04aa 0x97c3f78a610f9a 0x21ac00482630e5e)) (q (w 0x1d542208b2a827b 0x21bc0a4887709c2 0x4f407e840f04ee 0x243d387cd10da) (w 0x97c3f782630e5e 0x1a5209ec85910d6 0x1cbc09e80c701ae 0x4f612f87ef04c6))) (q (q (w 0x298436588cf129d 0x5c42728c2f0b02 0x1084158887510de 0x4f40d28067128e) (w 0x1cbc12f87ef0f4e 0x21e4435800904c6 0x3e407f8694827b 0xeb4042816e82e3)) (q (w 0x21dc4a58b43066a 0x254c515820b041a 0x1254530841d03aa 0x5dc08d82b104de) (w 0x1e9c0d28067128e 0x2a8c0c3825510d6 0x5c443784e110f2 0x36c3e6886d16f6)))) (q (q (q (w 0x2da44bb8ab8810b 0x1a3416b84bf157a 0x18dc45e86a1119e 0x1b5c36686cb0daa) (w 0x138425985811456 0x103c1588a610eee 0x20f413881d512be 0x5c443780850d2a)) (q (w 0x61c436827510f2 0x2dec3e6825502fe 0x21ac09e80db1546 0x1fbc16788230f4e) (w 0x24131872f04be 0x8141108238810b 0x3a44ff826f01a2 0x31c34a8947082a))) (q (q (w 0x95c1298aa30f4e 0x1ca434a40d182be 0x3465ab80d100ce 0xbec42c841b0809) (w 0x1e434a8847018e 0x6340c7886d00ce 0xbec42c40e985ea 0x4f624d841b11f6)) (q (w 0x2fb40478bb310e9 0x6944a38b89108e 0x36c0b3869510b2 0x4f408d8153018e) (w 0x1a8426082f501d2 0x160436686cb117a 0x5c443784e10966 0x5fc0c7818d10da)))))) (q (q (q (q (q (w 0x1fbc167887901a2 0x24131872f04be 0x15f44e84085810a 0x23e2ea824d0af2) (w 0x3ac004828d1615 0xea42bb8b651362 0x346224878714c2 0x34606881511869)) (q (w 0x412074c441115d 0x210443c83270116 0x10a082c03b0966 0x129a021c05f00b6) (w 0x101202dc3c3088a 0x63c3f14037806e 0x2b3202fc2610ffe 0x25ec5b6413d8a66))) (q (q (w 0x182c1c34167838a 0x694347416f8cca 0x12ac443420b9282 0x2c74203843114b2) (w 0x83417a8a2e841b 0x12cc26c80bb014a 0x215a106c893113a 0x1a843258987020a)) (q (w 0x1a5c34f88ad1186 0x41625984c10d3a 0x1b2a110c5b9122d 0x88445687e905ee) (w 0x106442b82f905fe 0x229c2038401049e 0x8e617a84b31082 0x22bc456812b13b5)))) (q (q (q (w 0x12ac12780368257 0x8cc4c38221037a 0xf411c84310256 0x1f140c38617113a) (w 0x160459d8b7c806f 0x41401b88870892 0x834347803b0092 0x1e1c44e84d904b6)) (q (w 0x63457b80bb0ec6 0x9843f188930ffe 0xf4457817f00be 0xde43480eb10f2) (w 0x257c12e86750415 0x1f8c0c3818d0c2e 0x21a43e28037158a 0xdc1318818806f))) (q (q (w 0x10c45be8786806f 0xbd40ce867302ee 0x1a8434684c1130a 0x1b2c36a8887117a) (w 0x12cc2c0841b0d9a 0x215c41f889d15f6 0x6344498949051a 0x1ffc1fd818f030e)) (q (w 0x5fc3e2800904be 0xdc39f886910f2 0x15e42ed869080bf 0x3441d484a10156) (w 0x5743b182870892 0x5fc241803d115e 0x34604687ff110e 0x5a406881510f0d))))) (q (q (q (q (w 0x17c40c887910d2 0xde3f180370e7e 0x6da02fc379047d 0xc4421940d18466) (w 0x4ae0678402820b 0xf9a0bbc4650805 0x13cc2b9420b8a56 0xdb4239420d8a46)) (q (w 0x1204581423986c6 0xf841ec8bd8847f 0x39600580e4849b 0x9de1eb83df17b1) (w 0xab216bca231755 0x12443fa87fb012e 0x9d457c80fa85ef 0x17ec46285930b22))) (q (q (w 0x14d448986f50dda 0x8cc5668c3d0a0e 0x3bc36d87eb05ee 0x1c8c3a4876b0922) (w 0x1f1c0b4816302b2 0x83c3fe85830fea 0x233c0948bd681f7 0x1ff43fa85810d96)) (q (w 0x16e404b87fb041e 0x8942a540fb81f6 0x76404941298ad2 0x26aa0ecc50d05c2) (w 0xfb458f42e18462 0x110427142f78882 0x4a42b942f987da 0xbee1ee8a568253)))) (q (q (q (w 0xbfe1128a651461 0x25a19ac567037d 0x1fea1b6c3cd07c6 0x1fb21bcc7eb09de) (w 0x15c21c3c7ef0002 0xfb43f743a98322 0x129c343890707f2 0x1fc43f683b90862)) (q (w 0xf5e24087fe875b 0xeb408587ef1172 0xee425386851186 0x1c8c3f687f10862) (w 0xa402280c08217 0xfe41fb84111172 0x1a1c34289071186 0x1fbc1f68481093e))) (q (q (w 0x1fc421883b90ffe 0x11c40858107025e 0x3061b687ed041e 0x2f6413b83d306f1) (w 0x42e060838f08b2 0x1ffc4da8507098d 0x129c34388c509ba 0xee42b887f1061e)) (q (w 0x42c10787fd0862 0x9da060c3cd0182 0x84c543410b88b2 0x1c044fd850f0aba) (w 0x9343fd8831155e 0x119422c810b0e92 0x26d40f18bc70fe2 0x2314467868d0dbe))))))) (q (q (q (q (q (q (w 0x1b3436586d50da6 0x1ffc2c18a1b0b02 0x1fd43f780010fda 0x1f9c10787fd0182) (w 0x30621883b90fee 0x128a085c97d06e5 0x13dc3824213879e 0x16d417f424d8f8e)) (q (w 0xbfe2438b3484ef 0x16ba1b6c0470b81 0x13b459a43738a8a 0x1644090891286f3) (w 0x1b2c13488c5119e 0x16045158a1b0d9a 0x13043f941218b06 0x80c01383ad9706))) (q (q (w 0x174364810d019a 0x1fd407882eb003e 0x1fdc00087ed034a 0x9e3f58431082e) (w 0x33406180290759 0x1ac0bf86c9021a 0x261c0db802f00ae 0x194427b85e7004e)) (q (w 0x28a41cd84310fd6 0x105c25284a11532 0x17d445e88c30d1a 0x1b543f6857b07e2) (w 0x289436b86cd0d96 0x1fdc3f385810002 0x58c3f8812f0466 0x2e0c2b8402781de)))) (q (q (q (w 0xea40dd4029819a 0x137401486c900e6 0x21c30f4029879a 0x25c035830f130e) (w 0xa60148571079a 0x1fd42688a3f0ffd 0x16740a5876b117e 0x1c8c3c083cc80bb)) (q (w 0x3042b887ef00ba 0x1a1446188cf0052 0x1760398c028053 0x2df41f680290fd9) (w 0x334203402989c6 0x10c422087ed061e 0x17436487ef0052 0xa610787fd09ba))) (q (q (w 0xa40358987012d 0x1dac0b187f10ae2 0x49413940298296 0x62c364861703aa) (w 0x68414781a50322 0xbe43f7405d8f1e 0x15c402e80b30fda 0x1dac10787fd0052)) (q (w 0xa60b187f10296 0x9c36a81730ff5 0x3bc3fe81330b02 0x9e3f7820f0906) (w 0x128202ec0750011 0xa0415e4075890e 0x244c1008921127e 0x186c31985830b5e))))) (q (q (q (q (w 0x2ce10b8580810f 0x19ea009c01301c9 0x306052802d0092 0x19ea061c39b02ad) (w 0x2172072c0ff01f2 0x7a42e240ff9662 0x18fc02f412584de 0xac0f084bb0282)) (q (w 0x10442bd8aac8057 0x17e35088c3082e 0x1ef2099c1ff0d25 0x19d44cc40418082) (w 0x6bc39641418c2e 0x37606780dc82af 0x45204dc41d0135 0xcc4163411584d2))) (q (q (w 0x98c3c941738c9e 0x26d41be8914835f 0x192c36688c5000e 0x244a003c5810daa) (w 0x1020f0c8b70402 0x19dc02041e98706 0x6e60dc80408407 0x30b206ec0db01b9)) (q (w 0x1184217426f8532 0x6a60d981a88503 0xbea0d9c4191231 0xb0c0a042f989e2) (w 0xbee2da8a308283 0x1602198cae10925 0x13ec08a438389d6 0xe6e27e862e822b)))) (q (q (q (w 0x39a113c541044d 0x5431d40e7838a 0x9b620e826c8753 0xdd210bc4eb042d) (w 0x2b1c04343758aaa 0xb7616e87ea810f 0xeb642a84e91135 0x2bb40c787ad0d65)) (q (w 0x13a43fa8561170a 0x1d221ecc4dd05ba 0x1f43fe8a5302be 0x68a1efc76b0ffe) (w 0x68e61d829300d6 0x97c1ec826307d1 0x1df4270877a8527 0x226c270889087b3))) (q (q (w 0xf840e984d887c3 0x50c607832107b2 0x24149815307da 0xbca0e9c00100fa) (w 0x2bb45c2818f0f5a 0x1eb4607813287cf 0x2bb45c2818f07ce 0x13740a981d307be)) (q (w 0x98c16782e904be 0x74e00080090526 0x1cfc50381a30e31 0x69c055806504ea) (w 0xba400484dd0f9a 0xa5c6058263059e 0x98c14981d30e7a 0x2400083ed00fa)))))) (q (q (q (q (q (w 0x26d446889128347 0x2b3461e85070a6a 0x1c6c395844f0922 0x8cc0ac84ed0e32) (w 0x255c39981630b72 0x74e03e873d0002 0x13a42dc8a3d0e55 0x19d4104873500ca)) (q (w 0x94c38f8b810496 0x2e040c7824b036e 0x137438f872503a6 0x74e0d180090002) (w 0x92c0db84f904a5 0x240c784dd1702 0x113c4ea89f88413 0xa9411183f48527))) (q (q (w 0x69c0e682750526 0x137403e88170b06 0x822149c18f0002 0x426e82930372) (w 0x1d6a149c1a30012 0xa9614d875909c2 0x9d41528a0907c1 0x29d2152c07d0002)) (q (w 0xac424880ef1326 0x50c0ac822107b2 0x2403e82a507c2 0x2040e982930002) (w 0x68c00081d30526 0x6e410484d883a7 0x426e81d31032 0x2fa40e9c1a30012)))) (q (q (q (w 0x2b34283809c8413 0x8cc0b1872b0e32 0x1942c184e90b72 0x3ec130873d0e6a) (w 0x40e983ed00fa 0x74c5f382090012 0x124440c409d8346 0x240c08d80ab11e6)) (q (w 0xc4c1a488370642 0x201448d80ed05ea 0x203c2a684e90212 0x137424d8081039a) (w 0x1e4c04e80090002 0xc645fc40ed8346 0x5a407641098316 0x139444d409d813a))) (q (q (w 0x1cf405c87fc81db 0x3b607688aa8317 0x62a0d1c5bf1225 0x1d6a0c5c0ab0f9a) (w 0x4ca0e6c75109d2 0x114c4da41d38022 0xd842c183030852 0x2912104c60d0cfa)) (q (w 0x1f442e41c5838a 0x201c04e88088443 0xa962c189ee8527 0x8042a8839f0735) (w 0x28ac489849f13d6 0x1f401e885e8607 0xabe1d082ae8627 0xc661cf839d1225))))) (q (q (q (q (w 0xd264af8bf503a9 0xe761e7848316b5 0xeaa1cfc46501bd 0x92c0db43a188b2) (w 0x13cc125c18f1702 0x2df4218864c8757 0x1b5443388bd0d1a 0x16040008a250d9a)) (q (w 0x22441f08785014a 0x92c0bf83a50d06 0x261c03581b7005e 0x120436d885509ee) (w 0x8cc3e0889b10ee 0x1534565825d01d6 0xf7e2dc8885059e 0x21545808aa110ed))) (q (q (w 0x974075864311ee 0x17ca1f3c5b9110a 0xf7e1f3873d07be 0x12403680a50d05) (w 0x2bea036c1b504ae 0xb94127816b084a 0xab445583df046a 0xe940008a1710ce)) (q (w 0x1b40c7818d07c2 0x22bc44d823104ba 0x306408385f310ee 0x626039818880db) (w 0x4004818b07c1 0x69c1f0418b820e 0x243b087fd0536 0x2c7c40b844304c2)))) (q (q (q (w 0xfb4240818b04c6 0x22bc000809d110a 0x63c3d686828317 0x97c3fe8aed170a) (w 0x426e83e10fc2 0xf820dac18b0e7a 0x12743fe8b1f17fa 0x1f840ae87610886)) (q (w 0x41f681b5102e 0x22bc240818b0e7a 0x6fa0c5c09d110a 0x1c439c41918322) (w 0x6d641d8b8e80e3 0x1afc13881c503a9 0x1a0a054c0a91282 0x2a441d81ed128e))) (q (q (w 0x62c43381b50f82 0x1f840c588671772 0x71622c85f08153 0x106c06d81770151) (w 0x1c2054c88510ee 0x36c08d828d0e86 0x2544037811a80e3 0x1be03887e101b6)) (q (w 0x1bc06d81b50fc1 0x175c2fb841680df 0xc9c24088c31762 0xeb40dacb7100e3) (w 0x107442a88af1136 0x1be03780a910ee 0x2a6433818b10ed 0x77c0d5406f80de))))))))) (q (q (q (q (q (q (q (q (w 0x77e46288bd0a2e 0x1b5434684350941 0x12040f043e78902 0xfd604b858087e3) (w 0x2c520f5c3b503d5 0x121c4d643b580e6 0x134437e43f7856e 0x16521fcc4811366)) (q (w 0xfee2c189b5022a 0x101e077849114f1 0x1ffa1ddc3bb0949 0x2740c587f107f2) (w 0x1fd43f7820f070e 0x15341fa438787e6 0x10560a98c0a881f 0x20c459288e307e9))) (q (q (w 0x1dac15b8a3287eb 0x25c1fa87f1082a 0xade10787fd0fde 0x1b243d681670335) (w 0x13dc60787810192 0x1fb40048c1b0136 0xf3460583e3070e 0x5243a4409b8b02)) (q (w 0x1c8c535876b0293 0x1fbc2408aab04c6 0x59e10787fd0b06 0x1604004828d0799) (w 0x1b2c4678166851b 0x1c8c5558929051a 0x160c3f782630902 0xe1c3f6820f0ffa)))) (q (q (q (w 0xa36167859c82cf 0x233c53580210ed5 0x59c3f8809b0d96 0x83c3fe87ef056e) (w 0xf8c188824c8043 0x1dac24886db0fd6 0x1fd407e841b14b6 0x3ac1c387ed0fde)) (q (w 0x1fca04dcc0b0042 0x1b7c3f58b490072 0x1bc436d8009118a 0x36411584910dda) (w 0x1c8c07e8a5b0ed6 0x1fec04b8831051a 0x160c3f787f50136 0xe1c3f6820f0ffa))) (q (q (w 0xfda01cc02101d6 0x23843b580df0862 0x3f452d87490fd6 0x12043918aab0db6) (w 0x3ac01c87f104c6 0x83c3fe85830042 0xe1c3f687f50fde 0x28743df40218ffe)) (q (w 0xdf42c84039949e 0x1f9204bc445093e 0x11243a4802102ba 0x120c250820f0ffa) (w 0x1c0401480268137 0x11243f5874902c2 0x240778b7d0db6 0x1f943fa809b0e46))))) (q (q (q (q (w 0x83c3fe84830042 0xfb40d187fe804f 0x126c3c7826d0fda 0x1f1c2b8820f0ffa) (w 0x2c943ff40298fea 0xa439188bf09a2 0x25cc52785810fd6 0x1a1434488c3119e)) (q (w 0x120c10787fd004e 0x1f1a013c7ef0fea 0x1f9400f86c90a8e 0x1fb43a481230042) (w 0x83c3fe84490882 0x15dc5e687fe803f 0x173c17583610822 0x1fdc07880f5003e))) (q (q (w 0x233c46187f50fce 0x1c8c21a84450d96 0x1124013876b0292 0x7e1eb820f0ffa) (w 0x25c2ca83e7010d 0x9c3f383190b06 0x1b2c46786cd118a 0x1a3424f820f0ffa)) (q (w 0x7c1eb87ff0daa 0x1cc0c8401f8fde 0x1d2422489a08053 0x49c1608275051e) (w 0x404549834917ea 0x1fbc24080290d92 0x103c3fd85830466 0x293c3f582c50f1e)))) (q (q (q (w 0x1f1c2a3857109ba 0x7c10787fd0b02 0x1f94013876b0fea 0x1ffa00fc7ff0042) (w 0x843f287ef01f6 0x105a00fc01f0fe2 0x77410d402181de 0x21aa013c5590aba)) (q (w 0x724586409b887e 0x37e119829d04ee 0x1e44c382070331 0xde454788470156) (w 0xcf442c886d0886 0x21e453087d3011a 0xb943aa82b102a2 0x5a406f886b02ba))) (q (q (w 0x3c63d3829d0b6a 0xac443c8a6115fd 0x1bc16789670892 0x5440ae875501e2) (w 0x2c1443c40fb922e 0x5444b387770892 0xa6c3aa8275059e 0x3ee078806f01f6)) (q (w 0x49e0e1862504c9 0x26b40f1827b0402 0x21c42f086fd1342 0x298422088790b06) (w 0x59e0ae87548293 0xb3c12081510292 0x1bc0468859020e 0x3ec2dc886b01e2)))))) (q (q (q (q (q (w 0x52633a801e81f7 0x7a0c8c3e31059 0xe044e541c9853a 0x6644a08ada83bb) (w 0x4f2103c7c10cea 0xf7c125816d0366 0x1b457b84f70466 0x9741d2806f0e7a)) (q (w 0x2dec3e0826f0c2e 0x22ac07682ac80db 0x9741d28a1700da 0x2dec13788af0c2e) (w 0x1b601e889b0f82 0x3ac1d28a170db5 0x2dec137861704ba 0x226c03688550f82))) (q (q (w 0x694103406d807a 0x1b601e806d0342 0x211a09ec03d0441 0x8ec4fd41b3807a) (w 0x26dc2bb89a2840f 0x129c3438907050e 0x109c2b5420f8882 0x120417b421b8ae6)) (q (w 0x15cc07b856a8443 0x3dc1a7805881ef 0x2b3a02cc2330ae6 0xa1413c8201008a) (w 0x2d4405880bf135a 0x17742c1823f0dfa 0x11041f684810442 0xf403e88648163)))) (q (q (q (w 0x8ae230892c817f 0xd4211dc41f01b6 0x287c2c0424d8666 0x1124250868912e6) (w 0x21d405f84831156 0x9de0ae875f111e 0x19aa146c0790895 0xc1c0008865127a)) (q (w 0x10413b828d10ea 0x13e41254277803e 0x1f7c0d384f5051f 0xb7c32342b78082) (w 0x219216fc29b0cea 0xbae4a088750002 0x5b412a813b04e5 0x6f426982db0462))) (q (q (w 0x10416f82eb029e 0x22d4170816c8277 0xbac0994273831a 0xb7c09d81a504e6) (w 0x4ee09f80410286 0x21945ae8af70ebd 0x298405f80011156 0x4ec26e801f10ea)) (q (w 0x214c13b801f056e 0x296209dc883027e 0x4ec3ef42738892 0x120c17b818a8277) (w 0x220c05e8875017e 0x2d7213bc15d0ebe 0x120c15bc8ab0286 0x10443a826d017e))))) (q (q (q (q (w 0x1d7c13b88651106 0x4ec3ef859b02ba 0x120415b413b90a6 0x19d443a81a7017e) (w 0x22b41308041003e 0x9de3c182cf17ca 0x7a15bc0bf1155 0x2a4c13b42db84c2)) (q (w 0x54439d88830fbe 0x50c00042778f06 0x2dec225886505c3 0x1f7c175c041029e) (w 0x21d4099873b05b6 0x54413b81030202 0x4ee429813b0f06 0x145434d80830715))) (q (q (w 0xd842e6845103ba 0x185430982ab01ea 0xaec46281df1186 0x1b2c36a82270572) (w 0x16042598a2b0d9a 0x223c0a185830922 0x151c2258783115a 0x104099814f0076)) (q (w 0x1cec4558839113e 0x286c45640839132 0x28ec13a84310286 0x20c05289410256) (w 0x2bdc3af88ab01d6 0x69406781328107 0x20c549825d0332 0x219420c826f0c2e)))) (q (q (q (w 0x5a404f8041013a 0xbac43a408390ea 0x98400f8083001a 0x4ec0b4873b0012) (w 0x624299400d90a6 0x13dc3578029076a 0xf8c2dc80090466 0x1cfc46281aa8107)) (q (w 0x53e1cb853281eb 0x82a13bc09d1405 0x2743e8420b845e 0x1cc0f942eb8fa6) (w 0xc341b1800b09ee 0x1cb404e872e83e7 0xf8c0f982ea85ef 0xa040ac849883e7))) (q (q (w 0xd8c1b381f30503 0x106404141f38b72 0x2744344083813e 0xa4299430790f2) (w 0x8cc27b8acd0312 0x20c17585b9013e 0x1e9a014c00d03e6 0x1d4a041c7a3013a)) (q (w 0x9720c4c755013a 0x642025c04b0092 0x27c1378533061e 0x10642dc8233159a) (w 0x1064187835c83e7 0x28c07a86a2861b 0xa1c18685c30e66 0x7c130873d0e32))))))) (q (q (q (q (q (q (w 0x5a41f1809f03e6 0x30f429a84f702c6 0x241198acd0a0e 0x113c42c40a38b72) (w 0x231408689b504ee 0x16b437a86ed0bea 0x2ac18382b10b06 0x8a4128891700ae)) (q (w 0x141c0ac81ef03e2 0x58c0c4809f0152 0x96c1a440f58b72 0x185c2998b810496) (w 0xbdc130801f01ea 0x30f456685350146 0x8cc27b81690372 0x342dc809f0012))) (q (q (w 0x3d627b81b88147 0x106411541ef8f16 0x21bc04e885e83e7 0x7ce05281f30453) (w 0x124114841915e5 0xf8c0f9836500a2 0xd8c2dc828080a3 0x200c17541f386ce)) (q (w 0xd2c1ca81288457 0x4b41aa412986c6 0x8ac1f185b90252 0x1244c382ea8253) (w 0xce4094404f809e 0x2d407f412986c6 0x1b8c2fa8973021a 0x9d418381ab0dce)))) (q (q (q (w 0x624283861705ca 0x58c1068acd0416 0x15c175823309ee 0xd9407c82f70252) (w 0xf8c2dc8051009e 0x27c0f980a901d6 0x30f2027c1f30106 0x16e41198a930a96)) (q (w 0xa0402782eb06c6 0xa4051836306ce 0x24fa014c00d0b72 0x185c48b404f83be) (w 0x98400f826f0cea 0x13a028c79f1526 0xae43668451087a 0x28ac2c08a1b044e))) (q (q (w 0xeac42585610966 0x96c0fa88570922 0x185c17282750cea 0x213c40d879f04de) (w 0x14416d8233109a 0x27c42a85b90f9e 0x1d443b9872b01de 0x211c0b4816302b2)) (q (w 0x146130872a809f 0xa6014804f0019 0x14fc2c18a7300dd 0x121c54789ad0156) (w 0xb943b982b110ae 0x13e3a8844302a2 0x15cc5fc838d0211 0x2408584dd0ac2))))) (q (q (q (q (w 0xa640f888550a7e 0x8bc02782750542 0x13e3a8844307e6 0x5443b98b0510ad) (w 0x15e13a87510886 0x15c42a807d108d 0x25e4000884680af 0x13c30b8057122e)) (q (w 0xa1c085404f8f3e 0x26dc4e4898a80af 0x41f6897905ba 0x16d442a8857108e) (w 0xbfa027c751009e 0x57402740838882 0x13e014800d1092 0x1dcc0d98b6110a9))) (q (q (w 0x215c0ae875102a2 0x9cc42a40a39092 0x7c04683c112f2 0x5440ae87510146) (w 0xa402788451092 0x28e57b801e809f 0x1f3c05ac1a9003d 0x250a07cc72b04c2)) (q (w 0x13c02841098b6a 0x215c041877280a3 0x21240d385610296 0x1f3c57b88450536) (w 0x2cd40d385608217 0x7c11f848104ea 0x215c3e788470253 0x7c08587510892)))) (q (q (q (w 0x13c07c885500a2 0x13e014800d1092 0x8cc2b683e502d9 0x18b415e8009027e) (w 0x80459a81c309ba 0x13f4144827b0a0e 0x268446489ad0a6a 0x160c08382cf11de)) (q (w 0xa3c0d34051825e 0x42e350830881f3 0x9ec36589eb1612 0x286c2c0869b0512) (w 0x21b425984e11672 0x12042c1882310de 0x3d407c848508fa 0x279c240887109ee))) (q (q (w 0x13c014800d00a2 0x52c3aa4051803e 0x2cd209fc48114c2 0x6ce3ad875909c2) (w 0x23244d682010229 0x4562c18b0511de 0x52c1ec877f0241 0x13dc07a80f90366)) (q (w 0x4861678115003e 0x4543b4814b0e8d 0x14409f8121059e 0x2794028c04f001a) (w 0x40454941158296 0x2dec588801d0332 0x3d42a3814b0ea6 0x1442208449022a)))))) (q (q (q (q (q (w 0x3d6006804f003e 0x24fa08ac1a70fa1 0x28ac0ef82b90576 0x3fc27082270d9a) (w 0x45442e885f0966 0x121c40f886101de 0x45457b8858822b 0x45657b829b0eea)) (q (w 0xd341c281a1130d 0x95c33a84030846 0x112458886bf04aa 0x1ac16441218862) (w 0x1d4c0908747027f 0x10d407a81150e8a 0x14422284410892 0x14600f804f001a))) (q (q (w 0x21dc054806d0fc1 0x14600f805100db 0x1cba07ac06f0e79 0x1c6457b872d0002) (w 0x69c3904115803e 0x1c6414d8115052e 0x12043974115803e 0x26d404b83028243)) (q (w 0xf9c46288cf0d1a 0x9ec36686cb0daa 0x160c50d85810512 0x3e439041998892) (w 0x6ce00f871f09e2 0x6cc14b81990e5d 0x45600181150242 0x13f410081e3024d)))) (q (q (q (w 0x23bc46489a104d2 0x4862c182cf135a 0x1e40ae83310ea5 0x110422489290236) (w 0x45453081210862 0x29dc3a94127803e 0x48400f84410892 0x4545308127083a)) (q (w 0x13c006811502a2 0x63408988368243 0x13dc1018079037e 0x11243a941138466) (w 0x44c00441278882 0x14407a81150242 0x14600f804f001a 0xa3442d85850001))) (q (q (w 0x21ac3d587d51772 0x4565bd87d48227 0x1f52090c0a504a9 0x4843628049130e) (w 0xb7a090c25b13b2 0x1eac08b87d509ee 0x282442d8115003e 0x48413a829b0eae)) (q (w 0x456398801f10d6 0x1eac33a8a930fa9 0x1b1409f87d4822f 0x3e42c241219282) (w 0x216c00084dd0faa 0x45c3d5886b0242 0x44c08a811713b2 0xa40068051110a))))) (q (q (q (q (w 0x1f8a028c01f009e 0x44e0be86750342 0x1f8c27b818d01a1 0x14b45b240bb8176) (w 0x21e405d8a610f0e 0x185c224825d01d6 0x44c3e288af0ec6 0x221c13a829b0532)) (q (w 0x44e01b82528177 0x1f1426c80f90fc5 0x443c411589ba 0x2ec0898115022f) (w 0x1440068029009e 0xbec4d34051803e 0x1442da81a9053a 0x3da028c00d003e))) (q (q (w 0x2c34294800909ee 0x342da804f0c2e 0x340f782c3057e 0x245c00440bb809e) (w 0x342da80bb01ef 0x44e189886e8177 0x3da08ac33710d5 0x4f443640f78b6a)) (q (w 0x4041b880308243 0x1640b683b71476 0xbc035852105f2 0x14bc0738643046a) (w 0x13dc11b81a109a6 0x299414882250012 0x13c01480bb0546 0x342da80510482)))) (q (q (q (w 0xbe027800d03de 0xaf2027c4451785 0x21aa02cc1c30c5a 0x1f43aa40bb80fa) (w 0xb145f040e78ea6 0x1c6c0a58718827f 0x129425384830892 0x6a61d1839a82db)) (q (w 0x6ce03e88cd0315 0x74a05dc0bb10b5 0x20220e1c01b002e 0x70a0e9c80700fa) (w 0x18342f741e387b6 0x2f5c4688aa683df 0x230c46781a283e3 0x1f44fb818a8347))) (q (q (w 0x7d6188836883e7 0x3ca101c29b003d 0x7a079c5090a1e 0xbf425f420b93b2) (w 0x14d4334420d8a1a 0x89e193805e844b 0xeea070c0e1003d 0x34c00f422b88fe)) (q (w 0x2f5c468898a81a7 0x228c01e8860845f 0x217c272827e846b 0x7a11bc03d00fa) (w 0x94c00f4187830e 0x94612b801e8497 0x7a129c255003d 0x36c00f42558532)))))))) (q (q (q (q (q (q (w 0x95e12c801e81b7 0x7a063c0c7003d 0x35c00f40cf819e 0x38e071801e81af) (w 0x7a0c6c18d003d 0x9040cb418f831e 0x66e120819a832f 0x7a127c24f003d)) (q (w 0x239400f4259854e 0x9ce4d7801e84b7 0x7a13bc6bf003d 0x267400f41ed83da) (w 0xa063e6801e84ff 0x7a147cac3003d 0x2c8400f429195fa 0xa6e2f8801e8533))) (q (q (w 0x7a0a2c145003d 0x18c00f429d9546 0xa8641e801e80c7 0x7a151c3bd003d) (w 0x29fc00f408d811a 0xaf65bd801e854f 0x7a164caed003d 0x2d0c00f42db975a)) (q (w 0xb7e273801e85bb 0x7a175ca77003d 0x2fc400f42f98896 0x69e0d3801e85f7) (w 0x7a17ecbb7003d 0x125c00f43038d32 0xc361208c0a8613 0x7a188c347003d)))) (q (q (q (w 0x28400f426f84de 0xc4e197801e8143 0x7a0cac195003d 0x4ac00f432f8816) (w 0xcc6339801e8257 0x7a199cb1d003d 0x50400f433d9282 0x37606e801e8283)) (q (w 0x7a009c2410025 0x71400f40af815e 0x1be037801e838b 0x7a07cc0f9003d) (w 0x3c400f40f581ea 0x3ee07d801e81e3 0x7a036c06d003d 0x42400f40df81be))) (q (q (w 0x906146801e8213 0x7a11dc23b003d 0x2cc014401f8756 0xa3622782a709c2) (w 0x3e40d384dd16cd 0x21b4146886e854f 0x240fe8307054e 0x5a40b18189089e)) (q (w 0x216441187a710e2 0x15a146c09f0152 0x40434a4057889e 0x5a40fe42a78206) (w 0xd26274886e868f 0x2ac2598ba304a1 0x3ac00f810d10da 0x286c54981a10862))))) (q (q (q (q (w 0x17d445e82750292 0x185c36b86cd122e 0x9bc2c0887910de 0x1cbc38680610fa6) (w 0xd241a3816902d6 0x1e9c04f802910ee 0x7e43a85b9051a 0x1dd2030c2cf12cd)) (q (w 0x78a086c03d00fa 0x106c0bb41e387a6 0x1124463898a82ef 0xd1e130873c84df) (w 0x2b321a4c2610e31 0x20521a5c5b90466 0x8dc434434d801a 0x219442e83830d96))) (q (q (w 0x21640e481a70906 0xd7604f885a846f 0x4cc05280a70581 0x94c15185470416) (w 0xd7411b87750392 0x62a053c0b50f46 0xa1c52140b580fa 0x1f4c07d88748317)) (q (w 0x13d40c784ca81f7 0x1104146886a846f 0x5a404642a387e6 0xd6a160c8090fa6) (w 0xb02044c4f10112 0x59440442c1810a 0x2b9c2ca435d810a 0x3c443b8583136a)))) (q (q (q (w 0x129c1e783c710ea 0x26c221848508fa 0x21ac41188710eaa 0x1b5434686cd118a) (w 0x293c272805086cf 0x21bc43c83670b02 0xa3442c84b705d6 0x1c3416080851012)) (q (w 0x35433542c186ba 0xd7606d811a85d7 0x118408c8a950385 0x1a421d830f0742) (w 0x107408283930266 0xfac04c81bc8233 0xd5c11c838f00a6 0x2427a80770f02))) (q (q (w 0xe4c099811900d2 0xbac21d841d020a 0x1a41794077861e 0x9b2034c35b06a2) (w 0xe4c082806907c6 0x107403b84f103d2 0xc5a034c009061e 0x26ea03bc4730a42)) (q (w 0x307c1a48347050e 0xee4034890f0a0e 0xb403d830f07c6 0xf5403b845d1476) (w 0xd441c783e307ca 0x13c4034830f06ae 0x8e419c40998862 0x26624d8099007a)))))) (q (q (q (w 0x26604c806903f9 0x264082c069183d 0x4662dc81908133 0x5ac51d802d00f5) (w 0xe64034830f0232 0xb60168a3a80f7 0x264130807b1845 0x4c51d407b80d2)) (q (w 0xc3c200806900f6 0x5c1ea824c8027 0x28ec06680b680f7 0x11b422f807b00d2) (w 0xc3c27880130712 0x26401680888133 0xc3c009838908be 0x4c0708a3a8027))) (q (q (w 0x10041f18076805b 0xbcc1b2836b06a2 0x4c19984f103d2 0xa52016c02d061e) (w 0xc3c016807b07ba 0xb627880130612 0x2411b85670379 0xdc414a804d00a6)) (q (w 0xb419981e90612 0x13618784f10026 0xdc402682d906ad 0xccc0f48309005a) (w 0x4e18784f10026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,67),(3,4686036001855420047430),(4,168),(6,131954348261448),(8,119860593524869),(9,1085493418774929609),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,123708011053142),(16,12617996332615759814681),(18,10884056434532395089986),(19,61146779990770191806619569453269368848),(20,123708011053128),(21,4132561611055247695909),(23,139101173841992),(24,1139530566720929996),(27,11073994836),(28,463918595878494230),(30,16980287575),(32,1966243),(33,8376892688969767052955846304800777),(37,12751806599),(39,2576175538225075449395465035399212),(40,106110388863028),(42,13577884560991651110985),(43,4612154439521435623444),(44,32038895686787773401235486),(45,1585335794821341257),(46,10268844169),(47,124832438029156795909070918),(48,106113140523094),(49,68916741616781353293086772),(50,131951596740632),(52,125908377215129),(54,138551418126388),(55,138548733771828),(56,124826276816636177120157769),(58,1585336894333091871),(62,16979255381),(63,386578382959305066761281567924922548912145),(64,125357211328576),(65,4686036001856762322975),(66,704577),(67,63473212974262819592171896764212158494),(69,99135754586070623149301765),(70,8265100717856723771444),(71,37782326446705681499455508),(72,109964048269365),(73,13134590746619634556964),(74,487305287043602413890328299680920874065986),(75,114860939934234693262360653),(77,15828315307327542181973),(78,15100207189),(79,16980385985),(80,9335083936123962064948),(81,117110941655092),(83,9335007370532249829428),(84,16913170556),(86,34156213156237184156172336),(87,125908376657972),(88,314474552821496187610827604021),(89,314474553079791146386330239005),(90,8322211925),(91,684627416702812213),(93,139103255036000),(95,139104327958615),(96,954846144130785364),(97,108211478896886720404004943),(98,8264848494286016135264),(99,84122639949876),(101,945897415875457571913424764975),(103,117107988783156),(104,8892375584755768672420),(105,86321931657268),(107,84122639835188),(109,117108257234996),(110,959348643239198744),(111,9335137974921981083700),(112,117108525670452),(113,117107988668468),(114,954847243776589908),(115,139102449270812),(116,1134976381840236629),(118,138554572243049),(120,9335137974920369848372),(121,54504919637412299927881258994663759942),(122,138546787024920),(123,1139543209829449916),(124,8560320680630114598964),(125,869278848238927924),(127,1693478818444795988),(130,8449617709186983657525),(132,1139543211641413684),(133,8377618123948629903122762037837896),(134,139098824826910),(135,16175145189),(136,124826276857169123925016614),(137,2072678),(138,16980377696),(139,8456568917),(142,13208337187768711503919),(144,16980410468),(145,117108659953811),(146,105016045478050),(147,954848891298914397),(148,495227097516066826050417123380),(149,990910679572701236),(150,16175145161),(152,56630687998025),(153,131951194325124),(154,14093884491595489370191),(157,1080987068824158280),(158,139103522553943),(159,106114013454471),(160,1031430430359044148),(161,16107995241),(162,689132665597231156),(163,10939588632),(164,869298643609600052),(166,14093884496544566468639),(167,1135037413527888044),(171,139102449238040),(179,106113140441116),(182,871568123936077321079941103640),(183,487302462271852093208375145450702344044550),(184,84122774044758),(185,7424248318089935564405844560429126),(186,86321930960926),(187,1013427024684064916),(188,8377046200789189599088324385628230),(189,864780748451790980),(194,116561118134297),(195,95119098552372),(196,123709286481948),(197,14020088513048594522141),(198,92919806599220),(199,125905424130100),(201,138553766846531),(202,1044961021926613044),(203,774711505958502453),(204,314474552747709215164414312477),(205,1026915284114505781),(207,161631296610310),(209,1022576860456655824562393112658),(211,125906699231284),(212,33854018585800178959499308),(213,1711437685778645052),(215,12886237209),(216,900826038614425628),(217,1531277205459083284),(218,4685941425714831745097),(220,127556302217379),(224,141300197539990),(226,1013430326977044532),(228,139101174472756),(229,8296352310013454361379438493581316),(230,109961632620572),(231,38388006841633956350369812),(232,68629144009654251201440942259461283910),(233,139102449565760),(234,102266259734690),(235,139101106503744),(236,111234310058345647269781549),(237,114861087508177387602190381),(238,1711436586065436741),(239,126035202730826948493983789),(240,1720444885033271343),(241,1080987620258488521),(242,124826276812123779788972063),(244,125908377215139),(245,5192920853160968408155732638793927),(246,9298023809291899797556),(247,2150183033198864486649485104529412),(248,38388006967746293205286972),(249,1531271707766267924),(250,70125667490465565335666821),(251,13577312602188096593959),(253,13208337187768912715823),(254,10201251893),(255,80273342496881),(257,106115556941876),(259,945894393560867997995703713862),(260,34712080154089011957989825642064308485680303390766),(261,12617556020),(262,911231467481445198121057140781),(263,4612122914325856165917),(265,12987016787982040137745),(266,38388006967746293205008432),(267,933445177628144475216412164125),(268,2072739),(269,77380144848956865694269614),(270,4685981958111478079561),(272,4686035998007800537108),(274,8892375593002575192173),(275,124832438029156795909070921),(276,15101231206),(277,1585320400987480137),(279,314474553079777631738687561757),(282,68176902283348),(285,8301994212603360124980),(286,1139543212245196964),(287,4686035998008136097852),(288,69218419633342799179620404),(290,314474552673922235021151223861),(293,12617809972),(295,103914923008052),(296,11007066164),(297,12617678900),(298,106115557072948),(299,103365100077108),(300,139100905906228),(301,990910679572750388),(309,15638241481),(311,38388006895683749955411997),(313,139098758094900),(315,11611045940),(319,1139514621251829812),(320,125905423990836),(325,96768164659336),(326,123709286785110),(327,139101174267956),(328,8412688192242478899252),(329,123709286776896),(330,8560262142083443753095),(331,125354526973976),(332,959362389014454324),(333,1013430876732858420),(334,117108995465268),(335,104464947339399),(336,959351393092788276),(337,869263453801070677),(338,14020097521898996146268),(339,87421308928086),(340,14966956190),(341,1540281106178498585),(342,4685981958661636603991),(343,1720444885033148487),(347,131949717749847),(350,117109330845748),(352,125904349741108),(355,13208364209916567396422),(356,125904350126132),(358,115465033918169381509677135),(363,4686036006805034557502),(364,13490004103),(365,4612140935321771122740),(366,139098758258740),(367,5460799257900634308660),(368,131956696866901),(369,113945870734198511432958029),(371,80273342496835),(372,12886237208),(375,1335320),(376,887298196832829572),(377,896305396087570564),(379,123709286449176),(380,69218419633342799179481140),(381,1085493417432391732),(382,8265010621120264962076),(383,572014333791010847),(384,125352781996117),(385,139098758209588),(386,12987079847173117173777),(387,15101231230),(390,10201079861),(392,9445872497402972487732),(393,5645266682692395049012),(396,1720444885033164879),(397,1026932878649892996),(398,1026937276696404100),(399,1010196854899879905402200621122),(402,16107765865),(404,105560096284736),(406,139101106667584),(407,117108927528988),(408,990909029164458036),(410,72846525433422369961312392),(411,139103254085719),(412,13826056326),(414,117110606028852),(421,8892393616748611903657),(422,131948912115776),(425,106389641527147773230243913),(430,7969952790685863182388),(431,125359158239381),(432,15053020595190753755202),(434,923326993851793540),(437,932334193106534532),(438,3911029531088892821543),(439,12618144960200965808201),(440,986377388634980484),(441,945896811412547764048678862926),(442,54504919637412299927791182603600052273),(445,572025879535616094),(449,25233858661),(456,125907571646597),(461,33854018585804027250196524),(462,4169432588351757869073),(463,8302007727800288780421),(464,1031448024424554697),(468,1139516821281620103),(470,138551887888489),(471,13422805097),(472,2150170653798176453410861072367660),(473,38388006967742993730805780),(485,109964048539712),(488,1585329197751697425),(496,138553766936681),(500,109961364185112),(504,14093884498192760496175),(508,38388006931717495917830229),(509,7707630123939939599821518391328796),(511,1540298698364862486),(515,12618144958001673658393),(516,544758907138869153593524551812),(518,959356339216719933),(521,1711436585126076507),(533,126035128804232467466305562),(534,14020088513049668321325),(540,124827125470451857217085534),(557,702630816807034901),(563,34156213174255431157792848),(570,123705326616640),(598,13208364209366677250121),(620,15301853289),(641,1711436585125773371),(654,13429788193594314162220),(665,1135037413527748780),(670,113945944521174806136946767),(679,124825649627337670324174870),(688,15302459497),(706,125359358812256),(740,38386973855493776128655380),(743,1842008532686258180),(745,15385147560759206117436),(756,572019281593180191),(764,3547421),(766,3252517),(768,3186983),(770,3252519),(773,3350823),(774,14352044320389790793794),(775,14499618272979467206722),(777,1819512527466643500),(779,106115691282594),(781,14942340130748496445506),(782,633901471333153050184327233708),(789,8265100695865148883040),(792,1585320401255981085),(798,3252549),(805,3514697),(806,881479806750249125659288428580),(807,1612345298226036774),(808,14610298737421724516418),(810,3006791),(811,80273342496875),(813,1026900988382969956),(814,2271892346101135253292025345753104),(824,7084252354570109820981),(828,900800198816596040),(829,954843394345042004),(831,864771401797632064),(833,1134987379439861884),(838,3514721),(839,80273342496894),(842,80273342496854),(848,3383655),(850,3449191),(856,14093884489946221633567),(857,80273342496870),(858,684627416702812184),(862,14020088513049668362285),(865,1860053722890649650),(866,1008886589873487968),(877,463922444504735766),(879,3481969),(880,864775251229179968),(893,84114653020176),(946,38387896287281850679541840),(952,711649014467035166),(964,12618036865012607426579),(968,933473288400235097203642277958),(976,77380144799411771899814089),(1051,574469467638996422422275620996),(1057,1026937276695650388),(1073,1720444882952609823),(1104,72846230253987597116801177),(1112,12618036868861838114889),(1115,1720444885033271358),(1116,1540282755446382614),(1118,3416421),(1119,12618009843414641926169),(1121,3383639),(1122,3416445),(1124,4612235516962065334364),(1126,12544348973408069525524),(1127,3383679),(1128,3137917),(1129,38388006873161902521286687),(1140,2271904730338006202848682145497134),(1141,106113140523038),(1143,4686022494356415168604),(1144,14020088513049064382509),(1146,977365238222061640),(1148,4612154446119847567377),(1152,123705326305310),(1155,3416405),(1158,8006751703236677795904),(1161,1720444885033402462),(1168,1720444882952626235),(1170,106113139982364),(1172,689132662241525788),(1176,7379386762146062336052),(1177,38388006967746293205024816),(1182,8855126288044705611828),(1183,262470492037476332793191841836),(1199,104465350074518),(1200,3514709),(1201,9297843613625530097688),(1203,84119082680384),(1204,8892375584755768656008),(1208,1153060605445120093),(1209,3449209),(1212,13423149161),(1218,13208332683068834390054),(1219,8892235973167320187016),(1220,563007134200651836),(1221,14020097521897922011165),(1222,1711489367120257146),(1223,1044961021927170212),(1224,14093884496542821785631),(1229,9298240004618901356740),(1231,38388006895683748747452445),(1234,11990861078954968186946),(1242,1711437685778645084),(1244,1711437685778513980),(1248,14020088513050473668653),(1249,1585329197751713809),(1255,99136086640987943144570948),(1269,314470321470415540720478142508),(1272,103367843513964111937658905),(1273,13208364209916567248966),(1277,14093884496544566927454),(1286,1080989269122424916),(1293,572025879132864572),(1300,1585320401457192977),(1301,572025879132880958),(1305,4686036001856091045919),(1306,14227914835),(1311,115465033918161135172050969),(1312,108202919607636519171989542),(1322,38388006850631809420886047),(1326,4686036001307006525513),(1328,10603995231),(1333,14093884498192089227295),(1338,14093884498192089202719),(1342,12027736547755672788998),(1345,123314603042287727034376258),(1347,2576128491667288936085707345477676),(1356,193520556818509),(1359,14020088496555383365692),(1363,14020097521898996146236),(1365,4612235510914549817373),(1367,1711436584052023325),(1376,13134568226422474448964),(1385,108312969494662),(1388,4686036001856762134559),(1391,1720444884026376251),(1393,115457101809203891151839319),(1394,2271899778577775274351287710793772),(1405,8412688192242478907524),(1407,4686035998008270356542),(1414,1085473625552068770),(1425,107599010100150317097787465),(1426,14093884498193632993367),(1430,1585320401322975249),(1435,14020088513050138124341),(1438,207264452165724),(1443,38388006967746293205024828),(1449,4686035998008270037021),(1454,563007134536286237),(1456,4686035998005518393373),(1465,9445818464107209556049),(1468,4685968444013859700798),(1470,1585320401323089951),(1471,25233760329),(1473,1031445275242733716),(1475,72846340934460285912645768),(1480,2150173130585465956269840052797468),(1485,990909029500002437),(1487,12618144951404268347417),(1492,106109314777112),(1493,14093884498193834369086),(1496,124826276812127629019258942),(1507,12987079838376689066064),(1509,881501563393400308432514744324),(1510,14093884496543895789647),(1511,1720444884026400827),(1514,1711436585125765173),(1515,14093884498193834369118),(1517,1585335794821480477),(1518,14905541226988472623148),(1547,13134550211474074664996),(1552,86321931223093),(1557,123705326305308),(1559,105014904504479),(1560,108209708009455645226483718),(1562,12885934133),(1564,123155503644737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2022016c18f0011 0x120453087550296 0x9840278734809b 0x160c34288cf0b56) (w 0x2f541dc804d094a 0x262c2c18b37136a 0x1a428381ab050a 0x16004818f000a)) (q (w 0x97c397816d0e49 0x14372868d04c2 0x240c783b900d2 0xdc18784f1098e) (w 0xcd4265400587e6 0x241a784f1000a 0x205a002c013061e 0x1cf4130826305f2))) (q (q (w 0x14004834f03d2 0x282002c0690026 0x1a4002803d03fa 0x160098009069e) (w 0x98413182f91015 0x1a4398834f03d2 0x1360098419000a 0x4c20c80050fa9)) (q (w 0x10640824005809a 0x63c266404d8026 0x1f54278830f009a 0x205a009c0130832) (w 0x1a4186404d80da 0x23bc11288c880a7 0x8cc39f84810b06 0xf439e80530e4a)))) (q (q (q (w 0x1427880690e5e 0x2413084310026 0x14e17d8008800b 0x1c62002c30f000a) (w 0x1204130873d16a6 0x148403480cd03fa 0x131c00983f3006e 0x2dc278898f061e)) (q (w 0x13c44c7803300d2 0xc344c387248027 0x694035826100d2 0xcc29281970026) (w 0x13c4187898f098e 0x22002c0051706 0x1401640138502 0xce0d38008800b))) (q (q (w 0x13c418780050999 0x1ae0678250800b 0x97203bc2330011 0x1cc004407b8282) (w 0x226118800880e7 0x230c35089f30821 0x26623f85390656 0x23a2050c4810331)) (q (w 0xae401083230412 0x27c451f84910576 0x218a066ca750556 0x2ac12b4105890e) (w 0x5ae10f80088233 0x22031c0db00c5 0xe44395416d831a 0x1cb400084e9052e))))) (q (q (q (q (w 0x1cfa0c6c735057a 0x23344b086e51372 0x2d404e87310882 0x6dc092825c8323) (w 0x64439680dd034a 0x63c27982750156 0x97c38f81a70502 0x186c3048c308323)) (q (w 0x1b2c21e848d0d42 0x2dfc50d8a2b000e 0x6dc27b872b064e 0x97439f82b1024a) (w 0x93c01d81a50e32 0x1c7c00180dd01c2 0x1cf439987350e6e 0xa5c000872d007a))) (q (q (w 0x1cbc12f80090322 0x1c6a0cbc2750e4a 0x69e1588c2f1466 0x9dc01e873d0e3e) (w 0x1c9412f80010e5a 0x1ad413882a08387 0x9744af81a503aa 0x65c13b873f0386)) (q (w 0x4396818d0e3e 0x1cbc0048191052e 0x9720c6c72504be 0x3740d2873f034e) (w 0x6341258253030e 0x4396803d0e7a 0x1c7c3978191052e 0x636392825f0012)))) (q (q (q (w 0x1c9404282970001 0x65e01e80848323 0x1bbc4b982970b01 0x70e39f8a6b034f) (w 0x1c6c39781970e7a 0x1cb415e86b50202 0x1c94004825f0322 0x70c38d41e9831a)) (q (w 0x1cf439781e90206 0x1c940c8872d032e 0x1240dd4191831a 0xd42664049834a) (w 0x13cc05280490d6a 0x6340c88281031e 0xd6392825f0012 0x19439680010109))) (q (q (w 0x29aa024c725006a 0x2eaa052caa711a2 0x233c30d89c117ba 0xb8c244848d118a) (w 0x160415686cd0d96 0x1cfc0c6c5370b06 0x1cbc01e873d0e6a 0xd439d80650092)) (q (w 0x12639287370006 0xb8c5e782b5150d 0x233c29b8bab17ae 0x1b3446289c10d96) (w 0x12340e841918b06 0x233c46183190a82 0x55c01e872e832f 0x1cfc0d38a7482af)))))) (q (q (q (q (q (w 0x1c6c158872f0e7a 0x86a0d3c157058a 0x2c34292800909e6 0xb5a0e1c71f0b72) (w 0x1cd40e1873b00ca 0x185c0ab873d034e 0xac416182bf0e3e 0x19456c41c38e7e)) (q (w 0x74639f873d0e62 0x1439584e915b1 0x1cd40e1873103a2 0x1c6c39f82b1034e) (w 0x69e0ab873d058a 0x1cb4220848715fd 0x1c6c0ab873d034e 0x55e158873f058a))) (q (q (w 0x69c0ab82f70e61 0x10c446941578092 0x70e5ea8612834f 0x746434807d10f1) (w 0x7a6385807d0e19 0x3ea046c08d0011 0x86e160886d09d6 0xa8c46282a501f5)) (q (w 0x21b410d85810d9a 0x23442c40fb8582 0x3ee24d887901f6 0x59453089c30e19) (w 0x160436a868d02a2 0x21dc07888750436 0x55438640f181f6 0x5560aa8a6081f7)))) (q (q (q (w 0x22078c0f100c1 0x13a435941bf837e 0x61e0c380088437 0x1d8a10fc0670011) (w 0x89642b871711f2 0x28aa118c0c704a1 0xc643c842338902 0x161211bc6cb119e)) (q (w 0x426e87d501f2 0x3e6078885b0f56 0x158411cc33b00a1 0x21a2126c1430a9a) (w 0xa0412680011436 0x724037827501e2 0x3e4093800904a6 0x94c0e4806f0406))) (q (q (w 0x2046c169011a 0x8e407880f989ca 0xe0c10b8868824f 0x2184053885d00de) (w 0x90411c81271252 0x23406d80030012 0x1a12053c107028e 0x1c2c1588a291762)) (q (w 0x16d406f816505ca 0x24f40cc806f0392 0x13a4434821d0902 0x24a408381470006) (w 0x36c42d80a71262 0x1be0788169011a 0x25a206fc3af0001 0x15844bc8067031e))))) (q (q (q (q (w 0x19e400084dd064a 0x23406380d701e2 0x1bc098806f014e 0x63c444406f81e2) (w 0xc94033806f12d2 0xcec276821b0012 0x137404680c701ae 0xc94120888880cf)) (q (w 0x10409d84eb0012 0x19c078809d00de 0x1042a680508083 0x106078800100ce) (w 0x36c020806f10bd 0x3540bb4041811a 0x1be51486f880cf 0xd5a046c1bb0011))) (q (q (w 0x9a456f40a7825a 0x35e20c839e818f 0x122078c09d0e59 0x694004412784c6) (w 0x4ee14f80088263 0x19fa0a3c1870495 0x5de00482630372 0x3343b38159035d)) (q (w 0x1b3446283f30936 0x160436588cf1186 0xb9c32b82ef09da 0xf4341865b06ee) (w 0x1a5418583150cf2 0x5ec17840cd85e2 0xbc406687c482f7 0xc6c27981b8819b)))) (q (q (q (w 0xbc400480cd0676 0x14cc1a541878266 0x240c3879f000a 0x33417881c70266) (w 0x19ea066c17b013e 0x33634a80cd013a 0x240bdc4f702ed 0xc74178813305de)) (q (w 0x63e17782f0830f 0xcbc22481290d1d 0x33436282f104c2 0xf43418009031e) (w 0x4cc0bd81870d2a 0x4a6004818f05e2 0x1374178817705dd 0xff413a811882ef))) (q (q (w 0x46622089070ba6 0x4641fe80b905dd 0x11042c086cd120e 0x1f0411e80088173) (w 0x4a456981330233 0xbd433d80b905e2 0x5dc06686c515a6 0x112419740b985e2)) (q (w 0x141c206859882f7 0x13cc06884c90f26 0x9840bd800902fa 0xbc405c8ad30266) (w 0x231406686c50252 0x5dc2c086cd05de 0x2b4c099811905e2 0x1a0a05cc12905e2))))))) (q (q (q (q (q (q (w 0x41c17740cd8432 0x1a5401e868281a3 0x4a612f867e8233 0x1a0c1b881190061) (w 0xc6066836b06ca 0x78a066c0b50469 0x88405a411987c6 0x5ee12280b482ef)) (q (w 0x23a20bec27d0625 0x13ec572418789fa 0x18e0348062831f 0x2d20b9c4e102e5) (w 0xcac0cb40b18162 0x66627282ac832f 0x220d2c50f06e9 0x88c00441af845a))) (q (q (w 0x1e603c80088373 0x220d0c1a10011 0x6dc00441ad835a 0x260de8008836f) (w 0x220ddc02d0999 0x14433f41bd80ee 0x71e0ff826304c2 0x20344028069100d)) (q (w 0x80e098867e83c7 0x4a2053c079014d 0x1b14107801d02ba 0x1e41aa88a10772) (w 0x13a432d86790376 0x2e401884dd09c2 0x19ec09980d105e6 0x29e20e80a6803b)))) (q (q (q (w 0x1a52094c1bb0cb5 0xc4359868f14ba 0x97c0b4867e8377 0x29c33c81bb0d8a) (w 0x2e409980d105e6 0x2dfc26e8128814f 0x1bea068c0b90b02 0x1b543468b2d16fa)) (q (w 0x19e4362812f01a2 0x107420d843108e6 0xd941b884050662 0x10406d82e90d2a) (w 0xc42c680b9014e 0x7435940a7820e 0x29c33d86950002 0x1ada053c0b7003b))) (q (q (w 0x2540b983ef0396 0x230c3c483270d42 0x1b140ac8770816f 0x30c05b8a5d13e2) (w 0x192c59183450116 0x22f446186a10086 0xb9c36686cb0daa 0x19fc276803103fe)) (q (w 0xc9c32d84b304c6 0x7435a81c70d66 0x196c0e38b7f0d2a 0x29c029801d0d6a) (w 0x132018c1330172 0x205a026c26104c6 0x1e4004405384be 0x2de03c808c814f))))) (q (q (q (q (w 0x2e60d781b903a9 0x3460d0820504b9 0x4a637986a9040d 0x2e005841d03e9) (w 0x4be03c812d06b1 0x4ce39e803d0e59 0x259a0b9c03d1089 0x97c1ae41af84be)) (q (w 0x1e43d5800b106e 0x71e0b6829c8377 0x2eac06582b906d9 0x1aec37684d509ae) (w 0x7562c185370d46 0x7d6201898d04a5 0x20dc098862b0235 0x220c096800b037a))) (q (q (w 0x23d409681ba83ff 0xa720ddc85b1092 0x21ec12f8205805a 0xd1405c8b72841f) (w 0x14d44f5803f04ce 0x261425686bd1862 0x83c01fc3270b06 0x1eac14181ab0a0e)) (q (w 0x1a8436688c510b6 0xb3c2de86d50c96 0x230c1b783610c16 0x6ec1938007032e) (w 0x21fc41381911106 0x221400085810d96 0xfc0c741ab822a 0x2e444da88f10a0e)))) (q (q (q (w 0x1c1b0860b0356 0x1eac0dd832706de 0x1b3446280010b06 0x192c0cb86a11186) (w 0xb3c2de86cb0daa 0x160441381911106 0xfe08a888510fe 0x182c113849111d5)) (q (w 0xc9c1b7800706c2 0x65c461887f104e 0x45444285810d96 0x7fa0c7c03f1016) (w 0x5443bc849117ae 0x63c42488f500f2 0x233c000885b0f56 0x45444285810d96))) (q (q (w 0x10201fc03f1016 0x258440586e50316 0x22142c181f3039e 0x4a0c5c3ed022a) (w 0x216c0c580ab017a 0x1614274884900d2 0x6f4405418b807e 0x34c062825f0262)) (q (w 0x3146108012818b 0x220c03c818b0eae 0x13a42c284e51092 0xfe43e803f09ba) (w 0x34e61c80c5910e 0xb1c489811d0761 0x160c25989eb0b5a 0x145c0c084be823b)))))) (q (q (q (q (q (w 0x4b409881bc8303 0x141d6418b85b2 0x27c403418f87c2 0x5c00880308323) (w 0x12c14540118036 0x6e1308048802f 0x51a024c055109d 0xca4403405584b2)) (q (w 0x6ae062886a828f 0x15a0ddc19d1481 0x9240d94057817a 0x6f604e828c8367) (w 0xa4a0e7c1ab0e61 0x49c40541f384be 0x2034020873283ff 0x3c00a8030841f))) (q (q (w 0x97c1e5400f8032 0x6606c801c802b 0xdb200ec27d0ce1 0x110440b40d983ee) (w 0x110443241f79016 0x110442f42199156 0x258c396421b9136 0x4441b68128843b)) (q (w 0x3a607488688443 0x4a4082820d01b1 0x121c29b84b30222 0x88206cc4df119e) (w 0x1a342c5850d03f2 0x119c0568b790d0a 0x137c29b84a50eca 0x240f3819a815b)))) (q (q (q (w 0x2b624380ac8253 0x47c1bf807f0cb9 0xaec09b8139179a 0x9bc4cf85f9119e) (w 0x160c24386e70dba 0x52203fc2871316 0x3c13f4137801e 0x52600788368273)) (q (w 0x185a0cdc00f0531 0x3c61741e7801e 0x836007831083f3 0x502110c00f0811) (w 0x3c0924141801e 0x1ee007807a824b 0x5e2007c00f0171 0xc9c29b86a10376))) (q (q (w 0x22dc0f080588173 0x122446188cf0556 0x27ac142842c80b3 0x5e62c18b25020a) (w 0x157407985391349 0x32400c40f38abe 0x122c08f842a8033 0x6ee098825c823f)) (q (w 0x4fa069c0d31015 0x88e09180310262 0x1ce03982d90061 0x2ea081c1030061) (w 0x25203ec07d0322 0x1cca04ac47b08fe 0xce205dc72b000a 0x1cd2116c351052a))))) (q (q (q (q (w 0x44c44d423584c2 0x8e621a83528227 0x7ec0d281db0385 0x186c07981ef0c7a) (w 0x8e1a280230ca2 0x219a04fc09f1011 0xdb426b40f38322 0x27c43b419189aa)) (q (w 0x13f4592887e813f 0x70e19b8884834b 0x89c03884911751 0x1c1b7860f0c06) (w 0xc9c39b8003032e 0x1b2c46180010266 0x8d427481fd0b02 0x98439f82610e4a))) (q (q (w 0x111454f834083b7 0x97c0ed41ef8786 0x7ee24386b083b7 0x216a04fc09f10d5) (w 0xbc404423581e6 0x9060178806847b 0x2112066c0cd10e1 0x3ca122c847016a)) (q (w 0x45404f809d007a 0x5ce0b98846822b 0xc7a076c18f01d9 0x30c252418f888a) (w 0x7c40440c388fe 0xa4402401f90d6 0x200408e880c8493 0xd3400280290102)))) (q (q (q (w 0x1454560424d8492 0xa3440441dd83ba 0x123409a82cc849f 0x4ce05a8132826b) (w 0x76c014854d00c9 0x1c6a12bc2610036 0x22f4111873f03aa 0xa1438c84bf01ae)) (q (w 0xbdc39b8287048e 0x1cd425982570e56 0x6c0ed80290a12 0x35e13081fd0266) (w 0x1b344628aa70e7d 0x76c01480d70b02 0x95c0fe81330036 0x266a06bc2610e62))) (q (q (w 0xe8408c822d06c6 0x35c399826b061e 0xbdc20c80290a9a 0x16340ed872b0e62) (w 0x9840fe81330036 0x466130829681af 0x1439680b10e7d 0x35c39b80030232)) (q (w 0x9840fe81db0e56 0x5e40a5871a800b 0x286c04b8719086a 0xc24085831316) (w 0x1cb405d81330036 0x1b3446281db0002 0x1b5434686cb119e 0x7f406b80050b02)))))))) (q (q (q (q (q (q (q (w 0x47200dc2610e6a 0x90c13c86c307de 0x12042c1801b012e 0x1cd425981810e7e) (w 0x231435088cf0d1a 0x1b2c36a80bb117a 0x42c0872d0d9a 0x1cdc00181db000a)) (q (w 0x7f406b82610266 0x141308064800b 0x233c571873e8037 0x160409987350d96) (w 0x6c002873b01ae 0x6bc002c26103fa 0x19648080048037 0x6c062825f08e9))) (q (q (w 0x2240df401b800a 0x120c037405d80ba 0x14492815d02ca 0x2a412f81d280df) (w 0x2c60d985948113 0x2c205dc6dd0cc2 0x2c62208907118a 0x882062c15d0009)) (q (w 0x1d2c21880d51736 0x1a342418b5d0942 0xf440b85810daa 0x46a06ac005083a) (w 0x25444940d78032 0x7bc4c4810f1162 0x894224828700ba 0x1408380030ec6)))) (q (q (q (w 0x1a8446186cd118a 0x160436a864b0d96 0x227442b83270a9a 0x6ac1f9803702ba) (w 0x1760028c3502d2 0x2644e7805b0045 0x22b419382390792 0x174024889d10ae)) (q (w 0x1a84325868d0dbe 0x1b5436988bd118a 0xc2c086cd0d96 0x5a40d583f3020e) (w 0x22bc1d78005186a 0x2d743b14023807a 0x5740b481ab14c2 0x13640028c3502a2))) (q (q (w 0x22bc002802300d2 0x203a011c879007a 0x2974048404984be 0x65c012822680b7) (w 0x1c50d86cb087a 0x30ac19385810922 0xc408880500ca 0x140af801d020e)) (q (w 0x16c0d5801504be 0x1e00280230092 0x2043a580d502e9 0x1a412f848116a6) (w 0x2da00ac00500f2 0x46c06482030252 0x2054096800b0292 0x1940f1849103e2))))) (q (q (q (q (w 0x1a420e833b07e6 0x57c00e801b00f2 0x1c01180150356 0x1ba003c25f000a) (w 0x1b54462868d1316 0x5642685810d9a 0x73200ec1510009 0x743be8b6102ba)) (q (w 0x6c200ac005002a 0x297400e877316c2 0x35a00ac005002a 0x4b40c5800b0292) (w 0x1d6c0cc800d004b 0x107403c815d16a6 0x6ac24080150676 0x14011800702d2))) (q (q (w 0x3601e8053000f 0x215420e80790049 0x66436588ab00e2 0x5a40d584810b02) (w 0x1c08980ed001a 0x1e0118005007a 0x1b34462898b02cd 0x8c42384e90b02)) (q (w 0x97c404806110de 0x46a006c007000a 0x4b4055800b0292 0x8bc224887500fe) (w 0x5443aa877714c2 0xcec20e807902ba 0x97c4048061001a 0x8c00281070006)))) (q (q (q (w 0x2e003886f10e2 0x1c12f801d1011 0x28a40b2870c801b 0x1b54346800d14c2) (w 0x97c404809f0b02 0x1c437884709d2 0x25c2006c0050016 0xea410985590382)) (q (w 0x6434286b90262 0x14dc002811b0872 0x1b7c06c4015879e 0x1a14345868d117a) (w 0x2e6c21884a30d0e 0x1c341e7801502e2 0x5440b2877714c2 0x97c404809f047a))) (q (q (w 0x1a403c886d09c2 0x21dc006833b083a 0x1c438886f0016 0x21a2003c0050046) (w 0x68c05d400b81be 0x23a00ac3ed001b 0x116c3b18019850e 0x1dc0df815d02fe)) (q (w 0x22b4074825f1032 0x3e40d5807909ba 0x22740058001016a 0x1c43481d1060e) (w 0x7dc00a400b800a 0x160c2c68807028e 0x12412f84810936 0x6aa00ac00b000e)))))) (q (q (q (q (q (w 0x14003801503e6 0x762748070802b 0x5600380150111 0x29f42a9865506e5) (w 0x2c941668045067e 0x1a1c37688b9178e 0x120400080b10cde 0x217c51a821b02f6)) (q (w 0x160c2c680070036 0x2d4c3a9401b8016 0x14240800702ba 0x32011c0150016) (w 0x8c1f680010882 0x6c00585830902 0x6ac0b48014801b 0x6d2006c005001a))) (q (q (w 0x12040cc802f09d2 0x2a408980b5046a 0x2c00a82cf001a 0x15c3aa400b800e) (w 0x216442384e9018a 0x2c12f880910de 0x5443bb400d800e 0x140d588790106)) (q (w 0x1d5405e8018802b 0x1dc0df817f02ba 0x5426e84e510ea 0x2024151800d00f2) (w 0x2164002825f049e 0x36005886f000e 0x14054815103a5 0x56003825f001a)))) (q (q (q (w 0x8f40b28a2903d1 0x2a0a00cc1d3000a 0x1624023819f0c16 0x81c08881fb004e) (w 0x6429b89c313f6 0x543bb8a61020a 0x1a84467868d0dbe 0x160436586d50da6)) (q (w 0x21e400281070006 0x27c054886f10e2 0x34003800b04be 0x13a4272802e800b) (w 0x2a412f81d3000a 0x1c005886f001a 0x1e2188b3c800b 0x1cf2005c0050409))) (q (q (w 0x1332006c00b009a 0x14016830f04d6 0x75c016828e802b 0xfcc006803d010a) (w 0xb04397400d800a 0xabc11b4019800a 0x10d40c386cb119e 0x1c641fd80e10862)) (q (w 0x2841f88b25012e 0x23142c184810466 0x1a3436588cf0d9a 0x47a00dc0050daa) (w 0x1aa011c3ef087a 0x11444da4025800a 0x1caa017c50f004f 0x14016829d002a))))) (q (q (q (q (w 0x61c2748226808b 0x6940c784350c16 0x25c250822b07e2 0x231424d8481164a) (w 0x1a3436588cf0d9a 0x372023c5830daa 0x4c0ab825d0262 0x5bc2c94049800a)) (q (w 0xffc2bd8989074e 0xc9c01c803b0a9e 0xfa413a80dd0db6 0xcc00980eb0e6a) (w 0x230c350800b0092 0x3436686cb118a 0x64022833b0006 0x2c1f44039800a))) (q (q (w 0x11419d80390b02 0x234092804a8017 0x82201cc131036e 0x29d4011814d0572) (w 0x8e462802f0b06 0x4dc025816b0515 0x4c4019802d0282 0x2e440c402f800a)) (q (w 0x2024402880f102a 0x43c2c086cb005e 0x2bc0188039002a 0x94131800d0066) (w 0x2e002800b005a 0x65401880390065 0xb4012800b09ba 0x14125400b800a)))) (q (q (q (w 0x560028250801b 0x952017c00504a5 0x140704045800a 0x12e00280ce8093) (w 0x992029c00501c5 0x140e44057800a 0x176002825a80b7 0x4da030c00504e5)) (q (w 0x1413b4065800a 0x1ae00281ec80d3 0xa3a037c0050271 0x141484071800a) (w 0x20e002819a80ff 0xa72044c0050415 0x14164408d800a 0x24600282da811f))) (q (q (w 0xb7a04ac00505b9 0x1417e4099800a 0x2c60028302815f 0x4aa05bc0050419) (w 0x1419e40b9800a 0x2f60028bca8177 0x1b2062c00501e9 0x14028406d800a)) (q (w 0x326002810880a3 0x28a067c0050475 0x140e240a3800a 0x35e002814481ab) (w 0x1ea06cc00501b5 0x14016407b800a 0x1060028040805b 0xa6a06dc00502d9))))))) (q (q (q (q (q (q (w 0x1403140dd800a 0x37e002823080c7 0x4a019c0050065 0x1402a4013800a) (w 0x38600281f480ab 0x83a071c005038d 0x43c01c4005800a 0x2c432872d01ae)) (q (w 0x3a60098033005a 0xb404780df0061 0x5dc01c873f01bf 0x27400081cf09ba) (w 0x4c0558033005a 0x98c07480198032 0x1940d081b68073 0x201c08780e980ee))) (q (q (w 0xcc016800b10ca 0x1c440440eb8072 0xb400580b50152 0x2062076c0eb0072) (w 0x3ac00980ab02ee 0x43c074880b1012 0x3d601c802d0066 0xd3419385c91159)) (q (w 0x220c44c88750432 0x4c055800b01ea 0x3ac076858d0072 0x43c074829281db) (w 0xe4019802d0016 0x27443a403981da 0xe607580ed0072 0x39410f80d10515)))) (q (q (q (w 0xb4005808f01be 0xcc03781270342 0x13940c6408f859e 0x216440f886110d2) (w 0xe4047886710be 0x98c00c408f8016 0x1c40e94019811e 0x1c600c802d0016)) (q (w 0x68414580c100f5 0x2c403806502d6 0x640098033005a 0xa8c2728a1a805b) (w 0x1ee437880910f2 0x3e443e83b31139 0x2ac019827500f6 0x2a400c80390026))) (q (q (w 0x4e016800b00e2 0x2c00981bd0525 0x22005c02d0032 0x224018400980e6) (w 0x14c01840138176 0x36c00a40198096 0x214404401580a6 0x2c40308030805b)) (q (w 0x7e415381ba8067 0xce02a80610066 0x1e1201cc05b01ed 0x1a3403a877b054a) (w 0x2c36686d5118a 0x14e10b83828097 0x23e45ae81550e19 0x2c436805109da))))) (q (q (q (q (w 0x21c4436882300a6 0x42c32840538016 0xefc1e286cb086e 0x2b42c085e905fe) (w 0x21d43bb84b30a6e 0xe409f886f0286 0x15400981e70262 0x1d54029887700b6)) (q (w 0x21b443888230146 0x52c025405b8016 0x14c02887550706 0x21b405482a30122) (w 0xb4435805b10b2 0xc14386404b8016 0x21d401981610eee 0xce02a81e70072))) (q (q (w 0x110c53083d101f5 0x1a3401987550136 0xe443a83830daa 0x2164025805503ce) (w 0xb4436886b00b6 0x107402e402d8016 0x460f580108067 0x305c56081830a39)) (q (w 0xc841aa82f5017a 0x17f430286ab00be 0x1e4328860d0772 0x18c454c84a5025a) (w 0x7434680c302e6 0x1b5445e88c30d42 0x3fc25986cd0d96 0x33405a848109c2)))) (q (q (q (w 0x254073813d017e 0x4cc089800b007a 0x7601680c50006 0x6e401cc12d014d) (w 0x20c425804b8342 0x1282029c00b14ba 0xacc0ef868d009e 0x28ac1bd86cd0daa)) (q (w 0x120427084b30b02 0x16e1fc8000809f 0x16c399805310b9 0xc027888f0eb2) (w 0x2c2c184811556 0x14e0058888809f 0x2134023c04716fd 0x20c0d081b90072))) (q (q (w 0x2aac029875b1132 0x8fa02dc5830902 0x120410d8aff05a2 0x13c39a805b0b1a) (w 0x524031404f8006 0x2434071812d00f2 0x29740008147100a 0x203c005880d09c2)) (q (w 0x7402788150e4a 0xb2c12e401d805a 0xf4026404f8342 0xb400e80b5030a) (w 0x1a40dc861c809b 0x1d2c29a80490106 0x20145ae837b025a 0x16342408a5d09c2)))))) (q (q (q (q (q (w 0xb4407800b101a 0x16c040814680b7 0x16f400e8263102a 0x76005804d0b1a) (w 0x1b2026c03d102d 0xb400e805b807a 0x13b400d8b7e80bb 0xc002805114ba)) (q (w 0x6e0058041059e 0x11a02fc33b00a1 0x11e00587590e9a 0x1df41cd82af117d) (w 0x9a414488c3119e 0x8fc47786850402 0x11c2248bdb15fe 0xb452e85830902))) (q (q (w 0x4c409f801d00a2 0x28c00e80150062 0x6c02f842500fe 0x174016801d0082) (w 0x1c5bf401b8016 0xadc42e82410192 0xb3c24080b50152 0x2c00d802d003a)) (q (w 0x14c048885e800f 0x6c003805114ba 0x312003c01d005a 0x484448401b807a) (w 0x664089401d8016 0x11e003802d0902 0x14e240819900a5 0xe74392815b0e05)))) (q (q (q (w 0x85c04386bd0e96 0x104c4908097127e 0x1a3410084fd154e 0x28ac1bd88c5119e) (w 0x1b3436586d50a7a 0x160c240838309d6 0xb402985090006 0x2032029c047000e)) (q (w 0x77a02ec00b04c6 0x25c49f8087080e 0x13f455384131242 0x230c467868d0402) (w 0x14f4515837b118a 0x13ac36686cb0daa 0x163424081930706 0x17e00585090b06))) (q (q (w 0x1c016805300ba 0x16c0164053808e 0x28c38c405b80a6 0xc00284eb0142) (w 0x1760058041059e 0x50c05180a10eb1 0x17402f800b1056 0x14c003854d005a)) (q (w 0x2ac04c405b80b6 0x14396821d0766 0x2c2c68041059e 0x2c170885c80bb) (w 0x11c02e854d00be 0xb4003805300b6 0x1c0e1802c800f 0xb400380d2808f))))) (q (q (q (q (w 0x1de44f8887c80a7 0x540188131027e 0x230c003802d039e 0x2dfc21286cb00fe) (w 0xb401f80510676 0x2c029800710f6 0x124057805280b7 0x13ac2c082170eae)) (q (w 0x11c02d887f104e 0x11e005800710f6 0x4276805103fd 0x11c42d803f10f6) (w 0xfe0058007005a 0xfc000c4eb0001 0x1c43d804710b6 0x21b2003c00b005a))) (q (q (w 0x234c3bd402d8016 0x54c141803f8862 0x1ccc033875901ba 0x27442e801d000a) (w 0x16005802d000e 0x20c0918103009d 0x1b6c444401d802a 0xa43bd849101de)) (q (w 0x14131880d02b2 0x16005802d000e 0x7a016c4e103b9 0x7e003849b010a) (w 0x7e4017813b01ad 0x13c054805500de 0x160c070404781fa 0xa4c062841b01b2)))) (q (q (q (w 0x14e0038041065a 0x3cc08a806d0099 0x1dba026c09d0936 0x1dfa02ac2ed173e) (w 0x6a202dc4fd147e 0x28fc010886303c2 0x77a010c01f0922 0x865cf80210af6)) (q (w 0x10c405c82030011 0x541338aaf001e 0x1641264009825a 0x1c12484190012) (w 0x204446786a1003e 0x14cc15487a08013 0xf8c0968573029e 0x4a007c00b000e))) (q (q (w 0x16e40c5800f008a 0x3e03b800702b2 0x11638d80410ed9 0x17638c80410e95) (w 0x2042013c515004d 0x47202fc7370082 0x12030c4b303be 0x4ba010c01f0042)) (q (w 0x35406780118022 0x4b41f182cf024e 0xca031c00b0832 0x18c01a8033895e) (w 0x6e167801b0b1a 0xd406c841b15f5 0x2c00a82cf0036 0x6e003801f04c6))))))))) (q (q (q (q (q (q (w 0x2dc037835f005d 0x18e00580c50b66 0xe40ce864f10bd 0x295437782110d4a) (w 0x1404e877514d6 0xf8c0978321003e 0xa0c003841f02a6 0x6245c3804b00c6)) (q (w 0x4b40af841f00f2 0xb3c01a801b000e 0x1b2c0f281128073 0x914023877516fe) (w 0x12e00f8005016a 0x30c4034803b01ad 0x194412e860503f2 0x65c016836f033a))) (q (q (w 0x2742c183270c9e 0x1b3446288bd000e 0x160436586a11186 0x8a407e801f000a) (w 0x1b2c46789910eea 0x210c43088450b02 0x160c003801f013a 0xd401c804b0016)) (q (w 0x98c00d82cf0006 0x33c01980108037 0x106409683e301aa 0x1c00787250016) (w 0x11424882268023 0x14c01a81590e6a 0x13b436686cb118a 0x1804008824916fe)))) (q (q (q (w 0x1342c680570c46 0x14003801f0036 0x16401689ea8023 0xae445e88c503be) (w 0xdec51586cd0d96 0x160c25984e10b02 0x12444088801000a 0x243a54033803e)) (q (w 0x23140ef801d005a 0x1b34365876d117a 0x203c2c084b30066 0x6c19d800f0102) (w 0x2c00285830b1a 0x3e01980208013 0x10c401d80190c99 0x2abc0e585cf0056))) (q (q (w 0x1841b0827b0a06 0x1e240458343068a 0xc9c021819706de 0x22f427683f30966) (w 0x1b2c46786a11186 0x231401386d50c96 0x1400f8b7f0d9a 0x743a5880f0033)) (q (w 0x2004408800f0eda 0x233c46186cd09da 0x241248b7f0d96 0x3e002801b000e) (w 0x1b3427689f10041 0x2dfc36588cf1186 0x1d0200ec005003e 0x16c00e877d0032))))) (q (q (q (q (w 0x3c0b1815900aa 0x2dfc36588c3119e 0x7c00280090492 0x134008801b000e) (w 0x1600d8007003e 0x26149804101e1 0x274014801d0ee9 0x564004801f000e)) (q (w 0x1403e82930152 0x6c003801f0936 0x5f40d38782800b 0x219415b815301ba) (w 0x1400f8007013a 0x2262004c2cf024e 0x1cec051875f0032 0x2440a834d0082))) (q (q (w 0x1c15b809d10ca 0x1444f8839003e 0x24cc16a8b46800b 0xb4c10a4009800a) (w 0x2416880050012 0x3e059805c8013 0x202405180b30ea9 0x13ac4388823049e)) (q (w 0x126c04f886d000a 0x460058007010a 0x11c08684910331 0x2740628133007a) (w 0x98c0088005000e 0x44c0088007009a 0x20440ac805a8033 0x13a00dc011000e)))) (q (q (q (w 0x4c01880650202 0x8c3bd82c50276 0x1b2c46188cf026a 0x1243ad40138d9a) (w 0xfc06e401d805e 0x27442e815302fa 0x49c00380190022 0x1df200fc00b059e)) (q (w 0x140a9817d014a 0x49c0038011013a 0x6400f8009059e 0x1d6400985808013) (w 0x222c40681430146 0x142a6849b1056 0x2400c8011013a 0x4e0058007002a))) (q (q (w 0x1ac12e81ad0235 0x106c03386e1011a 0x7e00a872501b2 0x17c00f80a3001d) (w 0x1c00c858d0006 0x1400984eb0012 0x85c049801c8007 0x9d4006801b02fe)) (q (w 0x231446188cf154e 0x160436686cb117a 0x142427580030326 0x642c680050026) (w 0x642001c00b0012 0x14dc25981d9018e 0x2a9c35088bd10c2 0x1b7c06586cd118a)))))) (q (q (q (w 0x217428485830da6 0x642c086cb119e 0x142a68003141a 0x2c0088007013a) (w 0xe00380030452 0xc39f400590f2 0x1c01b808c800f 0x21a2003c00307e6)) (q (w 0x2c00280070602 0x5a002c2630006 0x194098816b0586 0x5400680250062) (w 0x1440c8869006e 0x443c40078006 0x2c00180071126 0x14427681168003))) (q (w 0x1440c88930002 0x58003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h60 h64 h80 h91 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2716365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4065,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R (R Z2164 u105 105) u122 122),Z3498⟩,⟨⟨Z262,Z4136,Z262,Z262⟩,Z1515,Z2388,Z3746⟩,⟨(R u91 Z550 91),Z1729,(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z901,(R u37 Z1910 37),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z3976⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1214,(R (R Z2270 u107 107) u124 124),Z3570⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1541,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3784⟩,⟨(R Z643 u5 5),Z1765,Z2790,(R Z3922 u20 20)⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R (R Z3207 u122 122) u125 125),Z3995⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4101 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,Z2341,Z3641⟩,⟨Z480,Z1582,(R Z2565 u58 58),Z3830⟩,⟨Z736,(R Z1839 u44 44),Z2823,Z3940⟩,⟨(R u21 Z1045 21),Z2020,Z3317,Z4014⟩⟩,⟨⟨⟨Z159,Z4118,Z159,Z159⟩,(R u60 (R u28 Z1410 28) 60),Z2366,Z3707⟩,⟨Z504,(R u80 Z1648 80),(R u60 Z2649 60),Z3875⟩,⟨(R u80 Z817 80),(R u37 (R Z1888 u5 5) 37),Z2896,Z3959⟩,⟨(R u21 Z1083 21),Z2052,Z3357,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4069 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R Z2169 u122 122),Z3505⟩,⟨⟨Z336,(R Z4141 u115 115),Z336,Z336⟩,Z1520,Z2394,Z3760⟩,⟨Z567,Z1737,Z2764,Z3906⟩,⟨Z921,(R u37 Z1915 37),(R u57 Z3117 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1219,(R u37 Z2284 37),Z3587⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4161 u127 127),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1545,Z2472,Z3791⟩,⟨Z657,Z1774,Z2794,Z3927⟩,⟨(R Z985 u115 115),(R u37 Z1974 37),Z3231,Z3999⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4105,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 Z1300 28),Z2345,Z3654⟩,⟨Z489,(R u91 Z1591 91),(R (R Z2589 u113 113) u122 122),Z3854⟩,⟨(R u80 Z804 80),Z1848,Z2842,Z3944⟩,⟨(R u85 Z1062 85),Z2028,Z3322,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z176,(R Z4123 u127 127),Z176,Z176⟩,(R u21 Z1449 21),Z2371,Z3713⟩,⟨Z510,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3880⟩,⟨(R u80 Z822 80),(R u101 Z1892 101),Z2906,(R Z3963 u20 20)⟩,⟨(R u85 Z1104 85),Z2059,Z3424,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨⟨Z363,Z4146,Z363,Z363⟩,Z1530,Z2401,Z3764⟩,⟨(R u80 Z596 80),Z1753,Z2768,(R Z3911 u115 115)⟩,⟨Z925,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4090 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1225,Z2329,Z3610⟩,⟨Z469,Z1553,Z2482,Z3821⟩,⟨Z678,Z1788,Z2803,Z3931⟩,⟨Z1028,(R u101 Z1988 101),(R (R Z3236 u59 59) u64 64),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1335 u89 89) u92 92),Z2349,Z3665⟩,⟨Z496,(R u28 Z1607 28),Z2600,Z3861⟩,⟨(R u80 Z809 80),Z1865,Z2862,Z3949⟩,⟨(R u85 Z1069 85),Z2034,Z3328,(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z182,(R Z4127 u107 107),Z182,Z182⟩,(R u85 Z1481 85),Z2378,Z3719⟩,⟨Z521,(R u101 (R u65 Z1692 65) 101),Z2685,Z3884⟩,⟨Z830,(R u101 Z1898 101),Z2910,Z3968⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),Z3432,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z2260,Z3546⟩,⟨⟨(R u80 Z399 80),(R Z4150 u115 115),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1537,(R (R Z2434 u107 107) u127 127),Z3776⟩,⟨(R u80 Z609 80),Z1760,Z2774,Z3918⟩,⟨Z932,(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,Z1232,Z2335,Z3620⟩,⟨Z475,Z1569,Z2547,Z3826⟩,⟨(R Z697 u16 16),(R (R Z1817 u107 107) u115 115),Z2812,Z3935⟩,⟨Z1038,Z2011,Z3310,Z4008⟩⟩,⟨⟨⟨Z146,(R Z4114 u107 107),Z146,Z146⟩,(R (R Z1339 u89 89) u122 122),Z2356,Z3677⟩,⟨Z500,(R u80 Z1635 80),(R Z2618 u59 59),Z3866⟩,⟨(R u80 Z813 80),Z1869,(R Z2880 u64 64),Z3953⟩,⟨(R u21 Z1077 21),Z2046,Z3337,(R (R Z4027 u20 20) u115 115)⟩⟩,⟨⟨⟨Z187,(R (R Z4132 u107 107) u127 127),Z187,Z187⟩,Z1507,Z2382,Z3733⟩,⟨(R u91 Z541 91),Z1724,Z2700,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u57 Z2925 57),Z3972⟩,⟨(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),Z3458,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4066,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1156 85),(R (R Z2166 u105 105) u122 122),Z3500⟩,⟨⟨Z265,Z4137,Z265,Z265⟩,Z1516,Z2389,Z3756⟩,⟨(R u91 Z555 91),Z1732,(R u101 (R u85 Z2736 85) 101),Z3903⟩,⟨Z902,(R u37 Z1911 37),(R u57 Z3106 57),Z3977⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,(R (R Z2272 u107 107) u124 124),Z3581⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1542,(R (R Z2459 u16 16) u64 64),Z3786⟩,⟨Z645,Z1770,Z2791,Z3923⟩,⟨Z968,(R u37 Z1970 37),(R (R Z3209 u122 122) u125 125),Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4102 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1289 28),Z2342,Z3644⟩,⟨Z484,(R u91 Z1584 91),Z2583,Z3833⟩,⟨Z738,(R Z1842 u44 44),Z2824,Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,Z3318,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4119,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u60 (R u28 Z1413 28) 60),Z2367,Z3708⟩,⟨Z505,(R u80 Z1652 80),Z2650,Z3876⟩,⟨(R u80 Z819 80),(R u101 Z1889 101),Z2899,(R Z3960 u127 127)⟩,⟨(R u21 Z1085 21),Z2054,Z3399,(R (R Z4033 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1169 85),Z2181,Z3506⟩,⟨⟨Z346,Z4142,Z346,Z346⟩,Z1521,Z2395,Z3761⟩,⟨(R u28 Z568 28),Z1749,Z2765,Z3907⟩,⟨Z922,Z1931,(R u57 Z3118 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1220,Z2299,Z3598⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1546,(R u80 Z2474 80),Z3810⟩,⟨(R Z666 u69 69),Z1782,Z2795,Z3928⟩,⟨Z1016,Z1983,(R (R Z3232 u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1302 28),Z2346,Z3658⟩,⟨Z491,(R u91 Z1596 91),(R Z2590 u113 113),Z3858⟩,⟨(R u80 Z806 80),Z1858,(R (R Z2858 u115 115) u127 127),Z3946⟩,⟨(R u85 Z1064 85),Z2029,Z3323,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z177,(R Z4124 u107 107),Z177,Z177⟩,(R u21 Z1458 21),Z2372,Z3715⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u60 Z2658 60),Z3881⟩,⟨(R u80 Z823 80),(R u101 Z1894 101),Z2907,Z3964⟩,⟨(R u85 Z1106 85),Z2061,Z3425,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨⟨(R Z377 u16 16),(R Z4147 u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1532,Z2412,Z3773⟩,⟨(R u80 Z598 80),Z1754,Z2769,Z3913⟩,⟨Z927,(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1226,Z2330,Z3611⟩,⟨Z470,Z1557,(R u57 Z2490 57),Z3822⟩,⟨Z681,Z1798,Z2804,Z3932⟩,⟨Z1031,(R u101 Z1995 101),Z3304,(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2351,Z3666⟩,⟨Z497,(R u28 Z1611 28),Z2606,Z3862⟩,⟨(R u80 Z810 80),Z1866,Z2865,Z3950⟩,⟨(R u85 Z1073 85),Z2042,Z3331,(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨Z183,(R Z4128 u107 107),Z183,Z183⟩,(R (R Z1496 u89 89) u125 125),Z2379,Z3721⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),Z2686,Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2911,Z3969⟩,⟨(R u85 Z1112 85),Z2117,Z3433,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1203 u20 20),Z2262,Z3560⟩,⟨⟨Z402,(R Z4152 u115 115),Z402,Z402⟩,Z1538,Z2435,Z3778⟩,⟨(R Z615 u92 92),Z1761,Z2776,Z3919⟩,⟨Z934,(R u37 Z1959 37),Z3204,Z3992⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,(R u57 Z1245 57),Z2336,Z3632⟩,⟨Z477,Z1573,Z2560,Z3827⟩,⟨(R u80 Z698 80),Z1818,Z2813,Z3936⟩,⟨(R Z1039 u92 92),Z2016,(R (R Z3311 u124 124) u127 127),Z4009⟩⟩,⟨⟨⟨Z150,Z4115,Z150,Z150⟩,(R u123 (R u91 Z1387 91) 123),Z2358,Z3680⟩,⟨Z501,(R u80 Z1640 80),(R Z2619 u59 59),Z3868⟩,⟨(R u80 Z814 80),Z1870,(R Z2881 u64 64),(R Z3954 u115 115)⟩,⟨(R u21 Z1078 21),Z2048,Z3339,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z188,Z4133,Z188,Z188⟩,Z1510,Z2383,Z3735⟩,⟨Z543,Z1726,(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R u57 Z2926 57),Z3973⟩,⟨(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),Z3467,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4067,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1157 85),(R (R Z2167 u105 105) u122 122),Z3501⟩,⟨⟨(R Z298 u69 69),Z4139,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1518,Z2390,Z3758⟩,⟨(R Z560 u107 107),Z1734,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨(R Z904 u20 20),(R u37 Z1912 37),(R u57 Z3111 57),Z3979⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1217,(R (R Z2274 u107 107) u124 124),Z3582⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3787⟩,⟨Z650,Z1771,Z2792,Z3925⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),(R Z3210 u122 122),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1294,Z2343,Z3645⟩,⟨Z486,(R u91 Z1585 91),Z2586,Z3835⟩,⟨(R Z747 u16 16),(R Z1843 u44 44),Z2829,Z3942⟩,⟨(R u85 Z1060 85),Z2025,Z3319,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4120,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2368,Z3710⟩,⟨Z506,(R Z1654 u92 92),(R u60 Z2652 60),Z3878⟩,⟨(R u80 Z820 80),(R u101 Z1890 101),Z2900,Z3961⟩,⟨Z1102,Z2056,Z3412,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),Z2185,Z3517⟩,⟨⟨(R Z348 u69 69),Z4143,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1527,Z2399,Z3762⟩,⟨(R (R Z587 u16 16) u44 44),Z1751,Z2766,(R Z3908 u107 107)⟩,⟨Z923,(R u101 Z1932 101),Z3158,Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1221,(R u101 Z2311 101),Z3608⟩,⟨⟨Z463,(R Z4164 u127 127),Z463,Z463⟩,Z1547,(R u80 Z2476 80),Z3816⟩,⟨(R Z668 u69 69),Z1785,Z2797,Z3929⟩,⟨Z1018,(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4107 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1313 u58 58),Z2347,Z3661⟩,⟨Z492,(R Z1603 u127 127),(R (R Z2591 u113 113) u122 122),Z3859⟩,⟨(R u80 Z807 80),Z1859,Z2859,Z3947⟩,⟨(R u85 Z1066 85),Z2030,Z3325,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4125 u107 107),Z179,Z179⟩,(R u21 Z1462 21),Z2373,Z3716⟩,⟨Z516,(R u37 (R u1 Z1677 1) 37),(R u60 Z2661 60),Z3882⟩,⟨(R u80 Z825 80),(R u101 Z1895 101),Z2908,Z3966⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3427,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R (R Z2194 u44 44) u59 59),Z3525⟩,⟨⟨(R u80 Z387 80),(R Z4148 u115 115),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1533,(R (R Z2431 u107 107) u127 127),Z3774⟩,⟨(R u80 Z602 80),Z1755,Z2770,Z3914⟩,⟨Z929,(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),Z3989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4093,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2332,Z3613⟩,⟨Z472,Z1562,Z2511,Z3823⟩,⟨(R Z693 u16 16),(R (R Z1812 u107 107) u115 115),Z2806,(R Z3933 u115 115)⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),Z3305,Z4006⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2353,Z3668⟩,⟨Z498,(R u28 Z1617 28),(R Z2615 u59 59),Z3863⟩,⟨(R u80 Z811 80),Z1867,Z2872,(R Z3951 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2043,Z3333,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z184,(R Z4129 u107 107),Z184,Z184⟩,Z1500,Z2380,Z3722⟩,⟨Z530,Z1712,Z2689,Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3970⟩,⟨Z1129,Z2135,Z3439,(R Z4043 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1204 u20 20),Z2264,Z3566⟩,⟨⟨Z406,(R (R Z4153 u115 115) u127 127),Z406,Z406⟩,Z1539,Z2437,Z3780⟩,⟨Z621,Z1762,Z2777,Z3920⟩,⟨Z936,(R u37 Z1960 37),(R (R Z3205 u122 122) u125 125),Z3993⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1254 57),Z2339,Z3635⟩,⟨Z478,(R Z1574 u27 27),(R Z2562 u58 58),Z3828⟩,⟨(R u80 Z700 80),Z1819,Z2814,Z3938⟩,⟨(R Z1040 u92 92),Z2017,(R (R Z3313 u124 124) u127 127),Z4010⟩⟩,⟨⟨⟨Z152,Z4116,Z152,Z152⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2361,Z3689⟩,⟨Z502,(R u80 Z1642 80),Z2647,Z3873⟩,⟨(R u80 Z815 80),(R u37 Z1873 37),(R Z2884 u64 64),Z3956⟩,⟨(R u21 Z1080 21),Z2049,Z3341,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z189,(R Z4134 u115 115),Z189,Z189⟩,Z1513,Z2385,Z3742⟩,⟨(R u91 Z544 91),Z1727,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R u57 Z2928 57),(R Z3974 u115 115)⟩,⟨(R u21 Z1140 21),(R (R Z2143 u44 44) u58 58),Z3491,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1166 85),(R (R Z2168 u105 105) u122 122),Z3503⟩,⟨⟨Z333,(R Z4140 u127 127),Z333,Z333⟩,Z1519,Z2392,Z3759⟩,⟨Z565,Z1735,Z2753,Z3905⟩,⟨Z920,(R u37 Z1913 37),(R u57 Z3112 57),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1218,(R u37 Z2278 37),Z3586⟩,⟨⟨(R u65 Z437 65),(R Z4160 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3789⟩,⟨Z656,Z1773,Z2793,Z3926⟩,⟨(R u91 Z979 91),(R u37 Z1972 37),Z3226,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4104 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1299 28),Z2344,Z3651⟩,⟨Z488,Z1587,(R (R Z2588 u113 113) u122 122),Z3840⟩,⟨(R Z748 u16 16),(R Z1844 u44 44),Z2830,(R Z3943 u20 20)⟩,⟨(R u85 Z1061 85),Z2026,Z3321,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1447,Z2369,Z3712⟩,⟨Z507,Z1659,Z2653,Z3879⟩,⟨(R u80 Z821 80),(R u101 Z1891 101),Z2901,Z3962⟩,⟨(R u85 Z1103 85),Z2057,Z3415,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,Z2188,Z3519⟩,⟨⟨(R Z350 u69 69),Z4144,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1529,Z2400,Z3763⟩,⟨(R u80 Z592 80),Z1752,Z2767,Z3910⟩,⟨Z924,(R u101 Z1933 101),Z3166,Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4089 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1223,(R (R Z2325 u105 105) u125 125),Z3609⟩,⟨⟨Z466,(R Z4167 u127 127),Z466,Z466⟩,Z1550,(R u80 Z2477 80),Z3820⟩,⟨Z671,Z1787,Z2802,(R Z3930 u107 107)⟩,⟨Z1019,(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1331,Z2348,Z3663⟩,⟨Z495,Z1606,(R (R Z2592 u113 113) u122 122),Z3860⟩,⟨(R u80 Z808 80),Z1862,Z2860,Z3948⟩,⟨(R u85 Z1068 85),Z2031,Z3327,(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z181,(R (R Z4126 u107 107) u115 115),Z181,Z181⟩,(R u85 Z1475 85),Z2377,Z3718⟩,⟨Z519,(R u37 (R u1 Z1678 1) 37),(R u60 Z2664 60),Z3883⟩,⟨(R u80 Z827 80),(R u101 Z1896 101),Z2909,Z3967⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3430,(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1197,(R (R Z2195 u44 44) u59 59),Z3534⟩,⟨⟨(R u80 Z397 80),(R Z4149 u115 115),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1536,(R (R Z2433 u107 107) u127 127),Z3775⟩,⟨(R u80 Z604 80),Z1758,Z2771,(R Z3917 u127 127)⟩,⟨Z930,(R u101 Z1939 101),(R Z3183 u58 58),Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,Z2333,Z3619⟩,⟨Z474,Z1563,Z2541,Z3825⟩,⟨(R Z694 u16 16),(R (R Z1815 u107 107) u115 115),Z2811,Z3934⟩,⟨(R Z1037 u92 92),Z2009,Z3306,Z4007⟩⟩,⟨⟨⟨Z141,(R Z4113 u127 127),Z141,Z141⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2354,Z3670⟩,⟨Z499,(R (R Z1630 u16 16) u64 64),(R Z2616 u59 59),Z3864⟩,⟨(R u80 Z812 80),Z1868,Z2875,Z3952⟩,⟨Z1076,Z2045,Z3335,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z186,(R Z4131 u107 107),Z186,Z186⟩,Z1504,Z2381,Z3724⟩,⟨(R Z533 u27 27),Z1723,Z2692,Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u57 Z2924 57),(R Z3971 u107 107)⟩,⟨(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),Z3449,Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,Z1213,Z2267,Z3569⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1540,(R (R Z2456 u44 44) u64 64),Z3782⟩,⟨Z622,Z1763,Z2778,Z3921⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1961 37),(R (R Z3206 u122 122) u125 125),Z3994⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1256 u27 27),Z2340,Z3639⟩,⟨Z479,(R u91 Z1580 91),(R Z2563 u58 58),Z3829⟩,⟨Z724,Z1824,Z2815,(R Z3939 u127 127)⟩,⟨(R Z1041 u92 92),Z2019,(R (R Z3315 u124 124) u127 127),Z4013⟩⟩,⟨⟨⟨Z156,(R Z4117 u115 115),Z156,Z156⟩,(R u60 (R u28 Z1407 28) 60),Z2362,Z3690⟩,⟨Z503,(R u80 Z1646 80),Z2648,Z3874⟩,⟨(R u80 Z816 80),(R u37 Z1878 37),(R Z2885 u64 64),Z3957⟩,⟨(R u21 Z1081 21),Z2051,Z3351,(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,Z1514,Z2387,Z3743⟩,⟨(R u91 Z546 91),Z1728,(R u37 (R u21 Z2719 21) 37),(R Z3900 u20 20)⟩,⟨Z883,(R u37 Z1909 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3975⟩,⟨(R u21 Z1142 21),Z2161,Z3496,(R Z4049 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
