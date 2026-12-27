import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 16644923512) (lf 123708011454623) (lf 123708011454623)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 92919001325701) (lf 10940022812) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 6375989319) (lf 141303419363537)) (node (node (lf 99516339626131) (lf 16912449571) (lf 99516339626131) (lf 99516339626131)) (lf 12953510057) (lf 118761685827734) (lf 141303419248833)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575611) (lf 9298167940976811344028) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 12101532530700077006856) (lf 1941739)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 53331750395977) (lf 2072789)) (node (node (lf 30238650343447) (lf 16644374648) (lf 30238650343447) (lf 30238650343447)) (lf 1116998272919437480) (lf 136903762026697) (lf 3383707)) (node (node (lf 34636696870935) (lf 116561655005256) (lf 34636696870935) (lf 34636696870935)) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3178821))) (node (node (node (lf 1006706695) (lf 116557896908816) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 82209907429036952849055752) (lf 136350046027806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11215908654132681342992) (lf 132505178579145) (lf 17249018073)) (node (node (lf 100615985488007) (lf 138550545711156) (lf 100615985488007) (lf 100615985488007)) (lf 33539064504349) (lf 1810525) (lf 3424537)) (node (node (lf 720663361889681550) (lf 131955623329876) (lf 720663361889681550) (lf 720663361889681550)) (lf 1613893) (lf 59930430971973) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 7315628109) (lf 16040911055)) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (lf 169328817643556) (lf 51132995510293) (lf 17249050873)) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557073053) (lf 139103322218715) (lf 3309861)) (node (node (lf 35736342732825) (lf 136354475212896) (lf 35736342732825) (lf 35736342732825)) (lf 125907840311429) (lf 130857387475110) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 138554572243056) (lf 106113677893777) (lf 106113677893777)) (lf 118211393151111) (lf 128108608430249)) (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 14027448519) (lf 141303419117745)) (node (node (lf 117108525703317) (lf 12886278208) (lf 117108525703317) (lf 117108525703317)) (lf 16711606441) (lf 119311441764553) (lf 3195139)) (node (node (lf 103914654638235) (lf 15301640259) (lf 103914654638235) (lf 103914654638235)) (lf 12953575599) (lf 53332690034775) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 10773132750418740527108) (lf 114912455614601) (lf 62129722662989)) (node (node (lf 87420906365063) (lf 100066161770526) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 62128917192777) (lf 1745077)) (node (node (lf 47832447000599) (lf 12080144436) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 123709622395033) (lf 3326217)) (node (node (lf 86440483642843358226989070) (lf 126457259802696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3342663))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 132505178579089) (lf 208915598770236)) (node (node (lf 6715326495144419672198) (lf 109963377180726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311925) (lf 53332555767885) (lf 3244315)) (node (node (lf 855771350710796430) (lf 125358687682646) (lf 855771350710796430) (lf 855771350710796430)) (lf 46734143692805) (lf 1603340847951945796) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 116558433779736) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 15906513101) (lf 62129722695761)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 17249018097)) (node (node (lf 10404369013426501156891) (lf 123158187999296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905906333) (lf 139103053766813) (lf 3162411)) (node (node (lf 53330676293661) (lf 15772450916) (lf 53330676293661) (lf 53330676293661)) (lf 8412634141899923931268) (lf 57731273498697) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 8486466157489704943750) (lf 136905372803241)) (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218125) (lf 13893165199) (lf 9445818464107209818288)) (node (node (lf 117110136283269) (lf 14228455508) (lf 117110136283269) (lf 117110136283269)) (lf 12148088985) (lf 136904298930391) (lf 3293443)) (node (node (lf 121506840682645) (lf 1925187) (lf 121506840682645) (lf 121506840682645)) (lf 12819325087) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 843863)) (node (node (lf 87421443301511) (lf 117659824472116) (lf 87421443301511) (lf 87421443301511)) (lf 12819341499) (lf 9150562459341049888920) (lf 3457297)) (node (node (lf 86441664369572614550765582) (lf 136352864600136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12953460897) (lf 141302345474209) (lf 3490121))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 15637749925) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 1543675923) (lf 12885426211) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 132506252353681) (lf 17249050845)) (node (node (lf 1261025489527685140) (lf 125356540198966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661785629) (lf 53332555702301) (lf 3440925)) (node (node (lf 35736342749213) (lf 131955757547606) (lf 35736342749213) (lf 35736342749213)) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3244381))) (node (node (node (lf 9740205138888510980100) (lf 126454038577176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288703013) (lf 15906611405) (lf 13577312605488510992464)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 12819292327) (lf 990910679573102740) (lf 17248952513)) (node (node (lf 102815008792731) (lf 15772155968) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244511) (lf 139103322218701) (lf 3309867)) (node (node (lf 53330676293649) (lf 15435915366) (lf 53330676293649) (lf 53330676293649)) (lf 56630151028807) (lf 66528037642341) (lf 3342697)))) (node (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (lf 303139) (lf 12101532530700077023300) (lf 9150666052579047833768)) (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 53331750412361) (lf 2040037)) (node (node (lf 17044108140563) (lf 15436415078) (lf 17044108140563) (lf 17044108140563)) (lf 16711688361) (lf 136903762043033) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 16643981379) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819226783) (lf 12913148743045081579550) (lf 3473729))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 647245) (lf 132507057823917)) (node (node (lf 26939175837705) (lf 126454441230366) (lf 26939175837705) (lf 26939175837705)) (lf 62125695688721) (lf 132506252353743) (lf 2039929)) (node (node (lf 118209782161559) (lf 12080472116) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 6376104027) (lf 3211543)) (node (node (lf 87421577519247) (lf 125358553464916) (lf 87421577519247) (lf 87421577519247)) (lf 565315) (lf 1153045214430625952) (lf 3260747))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 7315529805) (lf 132507192058063)) (node (node (lf 10134659219) (lf 1597603) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 8855446076609906966672) (lf 17181819070)) (node (node (lf 84122774184073) (lf 131953610063926) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3522847)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 112713432342661) (lf 130857454854342) (lf 3318163))) (node (node (node (lf 110512261111943) (lf 136349643374616) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 46732801122309) (lf 16107044899) (lf 46732801122309) (lf 46732801122309)) (lf 12953510069) (lf 1540282755446259734) (lf 141304224555201)) (node (node (lf 120409073885339) (lf 13422362691) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148511) (lf 121510330736797) (lf 3375413)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 98531217821735768159698950) (lf 13282196226605860044900) (lf 3244399))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 16912449643) (lf 88521223381137) (lf 88521223381137)) (lf 118210990497927) (lf 132506789404841)) (node (node (lf 110511187370117) (lf 11275567132) (lf 110511187370117) (lf 110511187370117)) (lf 11879686285) (lf 7449731143) (lf 141303419347177)) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (lf 12953510041) (lf 118761685827734) (lf 9482761497348356702400)) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691372703) (lf 9298167940976811278492) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 114912455614661) (lf 1958123)) (node (node (lf 918828892453707908) (lf 10940039198) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 62127843418185) (lf 2072757)) (node (node (lf 47830836387863) (lf 16912810108) (lf 47830836387863) (lf 47830836387863)) (lf 1116998272919437464) (lf 119311307448473) (lf 3178761)) (node (node (lf 52231030431771) (lf 117661166649416) (lf 52231030431771) (lf 52231030431771)) (lf 1441187619047702576) (lf 1585320401457348640) (lf 3227973))) (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 1695949) (lf 139104127393965)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11216124826914795126800) (lf 114912724066449) (lf 2072701)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 53332555817045) (lf 3473689)) (node (node (lf 855771900802187414) (lf 136353669906516) (lf 855771900802187414) (lf 855771900802187414)) (lf 46734412161093) (lf 59930430971941) (lf 3424597))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 7315496973) (lf 16040911023)) (node (node (lf 15944596496403) (lf 14362001443) (lf 15944596496403) (lf 15944596496403)) (lf 169328817643540) (lf 186923151433796) (lf 17249050865)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 123709890977949) (lf 3326245)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 125908377182341) (lf 1908841) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3228023) (lf 1597573) (lf 1597573)) (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 127008023044231) (lf 132506789388457)) (node (node (lf 110512261177481) (lf 13087506460) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 117108257235077) (lf 1376323) (lf 117108257235077) (lf 117108257235077)) (lf 16711606425) (lf 136903762043093) (lf 3227907)) (node (node (lf 121506572230805) (lf 15302418532) (lf 121506572230805) (lf 121506572230805)) (lf 12953575583) (lf 53332690034719) (lf 3211583))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 114912455598217) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 105563719991326) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 53331750363153) (lf 991335)) (node (node (lf 84023517546408279781031942) (lf 13087703092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228358203) (lf 136904298930329) (lf 3244301)) (node (node (lf 86441664234464075638292494) (lf 13422649416) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1441187618913386528) (lf 123709890961617) (lf 3408201))) (node (node (node (lf 4764917767) (lf 9664552976) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 12080930868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 132506252353737) (lf 208915598639164)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 68725987057749) (lf 3277083)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 55530236715013) (lf 1603340847951945764) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 1532067) (lf 14027432077) (lf 62129722695729)) (node (node (lf 15944596496389) (lf 15301640227) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 1531274456545656852) (lf 17249018081)) (node (node (lf 10404369013426366930962) (lf 125357211287616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298023808194401697964) (lf 123709890928845) (lf 3195179)) (node (node (lf 35736342700049) (lf 131956697071716) (lf 35736342700049) (lf 35736342700049)) (lf 8412670172895966150788) (lf 66528037642343) (lf 3424613)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1646665) (lf 132506789159081)) (node (node (lf 9887797121271134789636) (lf 123155772080156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707709976289488437388) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 14362673238) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711590057) (lf 123709622509721) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 1597547) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015642808479) (lf 52232909938719) (lf 3375425))) (node (node (node (lf 11074117765) (lf 86871082516496) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 8560262138234951729288) (lf 68726792429613)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 123709085573321) (lf 843831)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 12685107355) (lf 9150593986187843141784) (lf 3522833)) (node (node (lf 88521357615255) (lf 138551887888456) (lf 88521357615255) (lf 88521357615255)) (lf 17248559281) (lf 1153045214430691536) (lf 3162443))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 1679437) (lf 62129856700463)) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 8855446076609906966728) (lf 1153060608667254972)) (node (node (lf 1261021641035644936) (lf 126456051843126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810925) (lf 68725987057693) (lf 3490077)) (node (node (lf 53328528793629) (lf 136353804124246) (lf 53328528793629) (lf 53328528793629)) (lf 97926681079912863791333380) (lf 1892455) (lf 3277149))) (node (node (node (lf 92918464454791) (lf 10201423896) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 15906480269) (lf 13577312605488510992432)) (node (node (lf 46730922074117) (lf 1925155) (lf 46730922074117) (lf 46730922074117)) (lf 12819292311) (lf 1761367) (lf 17248821441)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211759) (lf 123709890863261) (lf 3326251)) (node (node (lf 88521357631641) (lf 15772467302) (lf 88521357631641) (lf 88521357631641)) (lf 56630687899719) (lf 62129454227529) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (lf 319523) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 3288719375) (lf 62127843434569) (lf 2040021)) (node (node (lf 30238247673875) (lf 1376363) (lf 30238247673875) (lf 30238247673875)) (lf 16711688345) (lf 123709622493385) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 16644595832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084410014100092207262) (lf 1843297) (lf 3506497))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 10847144907794593103878) (lf 876621) (lf 139104396091597)) (node (node (lf 82209907356971112272592904) (lf 10604077086) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416605713) (lf 123709085573265) (lf 25233924200)) (node (node (lf 100615985488019) (lf 15772057652) (lf 100615985488019) (lf 100615985488019)) (lf 35738222026805) (lf 6376087579) (lf 3277079)) (node (node (lf 105014032031895) (lf 126458065109076) (lf 105014032031895) (lf 105014032031895)) (lf 581699) (lf 1153045214162190496) (lf 3293515))) (node (node (node (lf 11208417415) (lf 11275534360) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 5436448781) (lf 132507192058031)) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 8855446076609906933904) (lf 2097342)) (node (node (lf 10805780631) (lf 136351656640566) (lf 10805780631) (lf 10805780631)) (lf 139101174472891) (lf 105181121531399715726917660) (lf 3178789)) (node (node (lf 35736342749201) (lf 15033262176) (lf 35736342749201) (lf 35736342749201)) (lf 117111478853765) (lf 130857454854310) (lf 3375457))) (node (node (node (lf 84122371432581) (lf 138548666662936) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 83418980840616371454885892) (lf 16107462768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405033) (lf 119311441649815) (lf 141303956250849)) (node (node (lf 837756402579759250) (lf 13423370312) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307647519) (lf 139103053717661) (lf 3391797)) (node (node (lf 88521357598865) (lf 16107044971) (lf 88521357598865) (lf 88521357598865)) (lf 118211393167559) (lf 132506789404901) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 16913358972) (lf 106113677893785) (lf 106113677893785)) (lf 127007083520135) (lf 136904835915977)) (node (node (lf 110512261111941) (lf 98966515908636) (lf 110512261111941) (lf 110512261111941)) (lf 15906250925) (lf 7449862223) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 12080971828) (lf 117110136283283) (lf 117110136283283)) (lf 16711688375) (lf 14430027926) (lf 3162371)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 12953575607) (lf 9298154428528259072156) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 119310502125765) (lf 1941613)) (node (node (lf 1171471) (lf 11275583518) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 44535388905489) (lf 1876181)) (node (node (lf 30238247673863) (lf 100067638165556) (lf 30238247673863) (lf 30238247673863)) (lf 1116992775226982552) (lf 136903762026649) (lf 3211529)) (node (node (lf 34636696838159) (lf 123158724870216) (lf 34636696838159) (lf 34636696838159)) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3293509))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 1679555) (lf 9298240007368016167084)) (node (node (lf 7674566190327676371080) (lf 1376291) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977645) (lf 68725987057755) (lf 3490073)) (node (node (lf 855771900802187406) (lf 138552693194836) (lf 855771900802187406) (lf 855771900802187406)) (lf 55530505183301) (lf 57731139018789) (lf 3473749))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 29138736029715) (lf 14362632278) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 186923151433748) (lf 17249050849)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472861) (lf 139103053766869) (lf 3211559)) (node (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 8412670172896167502018) (lf 62129454243941) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 7896134315035445444742) (lf 128108474212521)) (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 12684992653) (lf 14027448463) (lf 9445818464107210014896)) (node (node (lf 99516339626117) (lf 1597608) (lf 99516339626117) (lf 99516339626117)) (lf 12953493673) (lf 119311441764505) (lf 3252619)) (node (node (lf 103914386186381) (lf 15435874371) (lf 103914386186381) (lf 103914386186381)) (lf 105015911309471) (lf 53332690001999) (lf 3277119))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 8560262142083443769540) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 62127843385361) (lf 991319)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 4094124059) (lf 136903761928345) (lf 3326221)) (node (node (lf 86441664369572614550798358) (lf 15772221512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421857) (lf 141302345474257) (lf 3424585))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 11342766245) (lf 1925327) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 12214255651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 123709085524113) (lf 1711436585126035516)) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311917) (lf 53332555767837) (lf 3293467)) (node (node (lf 18144022470681) (lf 14362173526) (lf 18144022470681) (lf 18144022470681)) (lf 55531042086981) (lf 1603338648727093284) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 14832738501) (lf 62129722499121)) (node (node (lf 29139004497941) (lf 15302156388) (lf 29139004497941) (lf 29139004497941)) (lf 4228309015) (lf 14564368581) (lf 17249018049)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 139103322218709) (lf 3244331)) (node (node (lf 53328528744465) (lf 136354743648356) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 62129454243913) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 57729796874309) (lf 136904835670185)) (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 1071971074416623758) (lf 9445818463007429755056)) (node (node (lf 7822230218758660702340) (lf 15033761888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590041) (lf 136903762043081) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 16107044931) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292335) (lf 52232641437727) (lf 3408193))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 110016382146554406048989228)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622097) (lf 132505178595529) (lf 712759)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 9150593986187708924056) (lf 3391763)) (node (node (lf 105014166282395) (lf 117661971955796) (lf 105014166282395) (lf 105014166282395)) (lf 9445602264933595480224) (lf 1013430876934635680) (lf 3195211))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 1812127763) (lf 1597475) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 8265082710607389065360) (lf 17248936127)) (node (node (lf 1261025489527685128) (lf 12214689846) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570810909) (lf 68725718556749) (lf 3522845)) (node (node (lf 18144022437905) (lf 138552827412566) (lf 18144022437905) (lf 18144022437905)) (lf 117111747322053) (lf 131407277777095) (lf 3293533))) (node (node (node (lf 110510650499207) (lf 15771828248) (lf 110510650499207) (lf 110510650499207)) (lf 3288702989) (lf 8707854109071898083468) (lf 111225344864161882050265136)) (node (node (lf 46732801155093) (lf 1335403) (lf 46732801155093) (lf 46732801155093)) (lf 12282290327) (lf 52232641372183) (lf 141304224686305)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211743) (lf 139103322218653) (lf 3178801)) (node (node (lf 88521357631633) (lf 131956831289446) (lf 88521357631633) (lf 88521357631633)) (lf 47833655336967) (lf 66527500738633) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 1351843) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 95118293049477) (lf 136349911810076) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 62128917192783) (lf 2039989)) (node (node (lf 47830433718291) (lf 1925288) (lf 47830433718291) (lf 47830433718291)) (lf 16711491737) (lf 136904298930389) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 16912449603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1581121) (lf 53332690051153) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 745551) (lf 139104396091565)) (node (node (lf 82209907429036952849072140) (lf 15771877406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446957) (lf 132505178595473) (lf 2105593)) (node (node (lf 118208171532435) (lf 131953475846196) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026781) (lf 14832853147) (lf 3375385)) (node (node (lf 105014031999119) (lf 14227955796) (lf 105014031999119) (lf 105014031999119)) (lf 1614019) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 876589) (lf 6241755205) (lf 16175194319)) (node (node (lf 10403111059) (lf 13423108168) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 8855446076609772716176) (lf 17181819070)) (node (node (lf 14563877015) (lf 138550679928886) (lf 14563877015) (lf 14563877015)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3195173)) (node (node (lf 53328528793617) (lf 15772418144) (lf 53328528793617) (lf 53328528793617)) (lf 125907571875973) (lf 127558852591782) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 86871887822876) (lf 92918464454789) (lf 92918464454789)) (lf 4094009357) (lf 7449747535) (lf 141303419363565)) (node (node (lf 86321931657363) (lf 16643981347) (lf 86321931657363) (lf 86321931657363)) (lf 12282405017) (lf 14497276102) (lf 141303956250817)) (node (node (lf 981886983952621714) (lf 14227767363) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732412989545260630046) (lf 139103053652125) (lf 3424565)) (node (node (lf 106113677910161) (lf 16108052592) (lf 106113677910161) (lf 106113677910161)) (lf 127007486189767) (lf 128108608659657) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 136355548954736) (lf 123705863938201) (lf 123705863938201)) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 6375989263) (lf 141303419314353)) (node (node (lf 86321931657349) (lf 12215189558) (lf 86321931657349) (lf 86321931657349)) (lf 12282306713) (lf 123709622509781) (lf 3187075)) (node (node (lf 88521223397517) (lf 15033983072) (lf 88521223397517) (lf 88521223397517)) (lf 106115691307167) (lf 9298167940976408625308) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 119311039013063) (lf 68727060930661)) (node (node (lf 9961593105863934074886) (lf 98966650126366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11745419407) (lf 62128917192781) (lf 1876149)) (node (node (lf 47830433718279) (lf 105565196386356) (lf 47830433718279) (lf 47830433718279)) (lf 1116998272785121432) (lf 136904298930377) (lf 3293449)) (node (node (lf 52231030431767) (lf 125357748158536) (lf 52231030431767) (lf 52231030431767)) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3211591))) (node (node (node (lf 2617368583) (lf 125353990062096) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 7674638247921714299016) (lf 1376419) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 123709085556881) (lf 208915598770268)) (node (node (lf 118209782145159) (lf 13087719478) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977629) (lf 68725718605909) (lf 3522841)) (node (node (lf 855771900802154638) (lf 123159664394326) (lf 855771900802154638) (lf 855771900802154638)) (lf 55531042054213) (lf 59930162274341) (lf 3490133))) (node (node (node (lf 40133852209159) (lf 109961363914776) (lf 40133852209159) (lf 40133852209159)) (lf 1433763) (lf 14832771277) (lf 1974385)) (node (node (lf 46730922074131) (lf 15033172003) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136010772) (lf 186922681532436) (lf 17249050817)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 121510733455517) (lf 3309863)) (node (node (lf 53328528777233) (lf 15301697636) (lf 53328528777233) (lf 53328528777233)) (lf 7822338331541218279556) (lf 66527500755045) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3309943) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 8486430125394151096454) (lf 136905372803273)) (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 117108525670533) (lf 13423149128) (lf 117108525670533) (lf 117108525670533)) (lf 16711688373) (lf 123709622509769) (lf 3260675)) (node (node (lf 121506572230797) (lf 15436636262) (lf 121506572230797) (lf 121506572230797)) (lf 12819325111) (lf 53332690001951) (lf 3326271))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 109961766567966) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 62128917192721) (lf 991287)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (lf 4228341787) (lf 9150593986187843240088) (lf 3162383)) (node (node (lf 86441664369572614550798350) (lf 131954818023496) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17248559293) (lf 123709890896033) (lf 3457353))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 1794243) (lf 62129856897103)) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 68725987057741) (lf 3326235)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3178845))) (node (node (node (lf 9739988966106397196292) (lf 125354526933016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 13758931085) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 15435874339) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036613654) (lf 14564368533) (lf 17248952545)) (node (node (lf 87421711769747) (lf 12885778496) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 123709890928797) (lf 3260715)) (node (node (lf 53330676293657) (lf 138553766936676) (lf 53330676293657) (lf 53330676293657)) (lf 47834058006599) (lf 66527500755017) (lf 3539301)))) (node (node (node (node (lf 873787397950718084) (lf 3473785) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 44535120437257) (lf 9150666052579048063144)) (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 1712209) (lf 2072825)) (node (node (lf 1237015) (lf 15302197348) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 119311441666201) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 16107724912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819292319) (lf 12913153249393756454942) (lf 3440961))) (node (node (node (lf 11074183301) (lf 11275468816) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 125354929586206) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 114912858284177) (lf 1684412238180040758)) (node (node (lf 118207768879239) (lf 126455917625396) (lf 118207768879239) (lf 118207768879239)) (lf 104466222637210) (lf 1794139) (lf 3277077)) (node (node (lf 105014166282391) (lf 123159530176596) (lf 105014166282391) (lf 105014166282391)) (lf 1597507) (lf 1153045214430691488) (lf 3244363))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 6241787981) (lf 16175194343)) (node (node (lf 1234000593027235859) (lf 1335363) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607913) (lf 8855378520966094717072) (lf 2097390)) (node (node (lf 1261025489527668744) (lf 15772074038) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 3359007)) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 125907840344261) (lf 131407143297191) (lf 3211615))) (node (node (node (lf 92919001325703) (lf 131951596797976) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 46732801187861) (lf 1925283) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 6376054807) (lf 141304224686273)) (node (node (lf 120407060603027) (lf 138551351017536) (lf 120407060603027) (lf 120407060603027)) (lf 35738356146207) (lf 139103053717709) (lf 3211569)) (node (node (lf 106113677910173) (lf 136354877866086) (lf 106113677910173) (lf 106113677910173)) (lf 56630687948871) (lf 66528037642313) (lf 3342701)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 1368227) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 3154436111) (lf 53331750412305) (lf 2072805)) (node (node (lf 17044108140551) (lf 16107503728) (lf 17044108140551) (lf 17044108140551)) (lf 864791196094234776) (lf 123709622493337) (lf 3547567)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (lf 35738356260913) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 876635) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 131951999451166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 123709085556937) (lf 2040041)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311931) (lf 14765744282) (lf 3408153)) (node (node (lf 7010483411371519295630) (lf 15772319828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1630403) (lf 1876069) (lf 3342673))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 7315497029) (lf 16175194287)) (node (node (lf 84672462880915) (lf 14227767331) (lf 84672462880915) (lf 84672462880915)) (lf 33538661720085) (lf 1744981) (lf 1949886)) (node (node (lf 14563942553) (lf 12885450816) (lf 14563942553) (lf 14563942553)) (lf 139100906021021) (lf 123709890978005) (lf 3227941)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 117111747289221) (lf 1071984270166769830) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 10469269532) (lf 110510650499205) (lf 110510650499205)) (lf 7315234829) (lf 5436465167) (lf 132507192107217)) (node (node (lf 117108257235091) (lf 16644333688) (lf 117108257235091) (lf 117108257235091)) (lf 16711606453) (lf 14497276054) (lf 141303956119745)) (node (node (lf 1286173) (lf 14228676692) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 9298167940976811344076) (lf 3506485)) (node (node (lf 123705863954577) (lf 16643981419) (lf 123705863954577) (lf 123705863954577)) (lf 113812943986823) (lf 128108608659625) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28360e883750749 0x283e4a985eb12b1 0x28463a088150fbd 0x284e38c88250d8d) (w 0xe061c0838904d9 0x1fa250ac6090861 0x1f2c27c4a179046 0x1c860aa873d0e42)) (q (w 0x1f2a50cc0f505c5 0x20b43c14a1b905a 0x208250ec73d0f07 0x28863ee8a1f9046) (w 0x28962d18a238d8e 0x289e237846d0335 0xe5436c82a905ed 0x1b4c1af836904da))) (q (q (w 0x1c1c3ad822a9453 0x5ea515c0030e0a 0x5f206dc18501b6 0x28b60ca819d0666) (w 0x5a517c13509fd 0x140a098c12d0262 0x3b41714a3187f6 0x92a51ac3471467)) (q (w 0x242251bc2a505e2 0x282a51cc975063a 0x9b251dc69d0d46 0x25d21bfc37f070e) (w 0x28f64f088c10402 0x1d463be88150ea1 0x28e251fc8230f29 0x1b844bb4a418636)))) (q (q (q (w 0x207c3da4a438dda 0x290418b8920948b 0x20b43ed4a399472 0x80437985b68fb7) (w 0xc4418a89209483 0x292640a877c948f 0x169a525c81f0ed5 0x29363cd871d0fc6)) (q (w 0x25d2527c40300c1 0x29465218a0b0dce 0x1f74529c8230f81 0x2424183894294ab) (w 0xc0c18b890694af 0xc044304a5794ae 0x296652b885f10b6 0x16a23e5c7db0f95))) (q (q (w 0x1f6e3e087170fba 0x296e0c1875105cd 0x100452ec2410bb9 0x258c4b6894314bf) (w 0x1772530c9671212 0x297c42d4a638802 0x217c438886b10ce 0x299e3f287e294cb)) (q (w 0x28fc3bd4a698f36 0x2984304896c94d7 0x2992530c90912c6 0x21c4433885b0c12) (w 0x29b6200850094cb 0x216c430831910f1 0x20543e14a6f9472 0x241418e893e94e3))))) (q (q (q (q (w 0x100c2814a47948e 0x29d62f389d694e7 0x70253bc3d509e1 0xdb41d441c183e6) (w 0x29ee37089b294f3 0x29f634e86971281 0x270a38ec71d0ea5 0x29fe34b87538d42)) (q (w 0x2a0635186a1125d 0x11043b887d90f75 0x197c1364a8384be 0x100c00b4a858c46) (w 0x97c38a8772950f 0x2a260f988a48ee7 0x2a2e48283071249 0x2a2c18882fd120d))) (q (q (w 0x10cc232843485fb 0x2a36411877a9517 0x266e47f899b002d 0x2a3e48d830712a9) (w 0x2a46183831d12b5 0x2a4e2be863b0da5 0x1f1c54ac7e50efd 0x2a6627382e5152f)) (q (w 0x2a6e28b852d13a5 0x2a763f688050f89 0xf542bc810309e1 0x21dc2f8886e953f) (w 0x2a8e1c7826c9543 0x2a9638b87c109cd 0x13aa553ca6b0755 0x1f943e34aa98fb6)))) (q (q (q (w 0x2a1e1df8a869557 0x8464e3821112cd 0x1e5c556c8151025 0x2ac62b885b2955f) (w 0x14fa3b8c77104bd 0x22b400b4ab382ee 0x4dc09788a39146 0x4c445948ad826a)) (q (w 0x4c645688e51306 0xb8c456ca491049 0xd5455ac6cb1493 0x209255bc0ed0aa6) (w 0x22b43654ab9902a 0x1b3a55ec2e91577 0x154c3654abf8c4e 0x2b0e2bc8a769583))) (q (q (w 0x244a562ca6b05c5 0x72c1d54ac7863a 0xbfc42f4ac98566 0xc544924acb90ba) (w 0x2592565cacb0616 0x28fc4104acd8dda 0xb82567c3a5147f 0x90448848ad915a)) (q (w 0x217c184885a95a3 0x2b5635a885e95a7 0x2b5256bc1df10a9 0x2b56435885b0482) (w 0x1f7c56cc8150f59 0x169c56ec41f15b7 0x1c5c41086ca95bf 0x2b8e51086ca95c3)))))) (q (q (q (q (q (w 0x20843644ae58b52 0x20343db4ae78e2e 0x1c5c3f485c895d3 0x2bae20c87ab0fd3) (w 0x10643e088230f55 0x29542714aed89c6 0x5cc2b4853e94ab 0xd7c1b4826c95df)) (q (w 0x1c4e38a871286bf 0x17cc38ac6e910ed 0x1f042714af190de 0x1a645784af38e2e) (w 0x21bc1e38aec95e3 0x152c1f68af10d32 0x1c52576c86910f6 0x1b8434d8aed0952))) (q (q (w 0x219c2008ad48e2b 0x3dc27247158e2a 0x28842d44ad58a9a 0x1c643e184e295db) (w 0x2bd63658af1904a 0x1c562eb87150dad 0x258a57bc6b51261 0x259a57cc96b078e)) (q (w 0xc644894afb8d6a 0x2bfe35a894295fb 0x2c064a8862712b1 0xd24567cacf0d95) (w 0x29ae53583a49607 0x3d42724b0585c6 0x209438c87c3160f 0x2c2625485a88e33)))) (q (q (q (w 0x1b5a585c6b51249 0x2b8c2d14b0d8bae 0x1a4c142868a961f 0x2b4435a894a9623) (w 0x1a2c588864a95a3 0x2c4651f86c88d17 0xeaa589c3490756 0x1f943d84b158566)) (q (w 0x1d1e38f87468f63 0x138a58bc4af0b4d 0x3bc4424b19878e 0x2c7653888249637) (w 0x286258fc6c709d6 0x1392590c3491576 0x1b2c591c8291556 0x3d42a58349164b))) (q (q (w 0x1c343858002964f 0x1c3638c86c68e17 0x26ba38cc1710385 0x24d2594c9a70c4e) (w 0x2ad2595c92d078e 0x2c844824b2d8692 0x25441e38948965f 0x117e22f86c69663)) (q (w 0x1e1a599c2b30751 0x5c40cc47878e3e 0x2cde07a82e4966b 0x1c3238fc71f0f01) (w 0xc14484470d8c4e 0x2cee18c89169673 0x247a59ec3191209 0x2cbc4844b3f8952))))) (q (q (q (q (w 0x2d062a586ed165f 0x1f0638b87c109c9 0x2d162d48b438fba 0x17cc5a3c4a90831) (w 0x1f1438d87af12c6 0x25ac57c897309d6 0x3d459086e90dda 0x152c200871507da)) (q (w 0x97a5a4c699161a 0x12a45a2476d8eda 0x1f0e50987c29697 0x152c509cb230d8d) (w 0x1ede3db84409647 0xd761b3835d04d9 0x200a5a6ca3f0d9d 0x2d3e3f08803900a))) (q (q (w 0x10625a8c5a90cf6 0x12a42f985a915b6 0x1ba4493893d03de 0x24b449a8b2b0dda) (w 0x152c34c8b490d3a 0x100438a83ed161a 0xf1c2f9841895b7 0x2d4e37089ee9693)) (q (w 0x2d5637086e91411 0x248a5abc1730a7d 0x54407a89410626 0x2d6e08b84fe96b3) (w 0x1c6c3a186c116b2 0xf1c27346c18f5e 0x7bc3608b488e37 0xfb45218b550952)))) (q (q (q (w 0x2c345a98a7b0dc2 0x1cfa360c6990802 0x1eba521c77b1046 0x29ee3a187af900a) (w 0xa4a58dc0f51635 0x29ec0ab4b538132 0x2d6604a819c96ab 0x20da5aec7970751)) (q (w 0x28442d44b5f80da 0x139a5b1c15716c3 0x78c4444b658782 0x2b6c3604b6783de) (w 0x294c39f46c18e2a 0xa5b4c4e715b7 0x248a382c7070e0a 0x5bc0e147078482))) (q (q (w 0x2db618c892296d7 0x25725b7c54d09c9 0x27543838b718d6a 0x2db44bb47078d82) (w 0x2dce1c286d896db 0x2d06120869d1681 0x27425bac71f166d 0x2c844b386fd0e1a)) (q (w 0x1a742a589311392 0x1bb44a1470d8d32 0x2c2c2a58b210d6a 0x1c3634e8b410e1a) (w 0x13945a0cadb02a1 0x13925bcc11716ef 0x86459b4b7b95b6 0x2c8457e896696fb))))))) (q (q (q (q (q (q (w 0x1c345864b7f8a96 0x1b0638387150d82 0x1142383c2411211 0x20543a0470d82e6) (w 0x5445c0c7970e83 0x5425c2c3a91707 0x1ad44834b8781c2 0x1b0637086c09713)) (q (w 0x2e2e50c836d14d5 0x22a2360c6c11619 0x1b845864b8d8246 0x2e460318154971f) (w 0x1dee38b877b05c5 0x244a5c4cb891225 0x12a45724b938d6a 0x2e5e1cb86de972b))) (q (q (w 0x2b425ccc0f102ad 0xd243644ad18d82 0x97c52587d69737 0xdbc29c84850b32) (w 0x169c2d4867106ea 0x1e543ee87ff074a 0xaf415b88210e2e 0x7bc1a48b130d92)) (q (w 0x27044de88df159a 0x26e431385f30dd2 0x1ba44e084a90d32 0x268448882411296) (w 0x2c3456889b50802 0x1b0438a89c5125e 0x65a360c69d171e 0x264064471582de)))) (q (q (q (w 0x1b0634d86c08e2f 0xb8a410c627122d 0x2a563a28a4b952a 0x1f2c2d34acd82a2) (w 0x29ec0aa47cb89f2 0x2e3e072815095a3 0x37a1f1c3e309e1 0x1b7a5cec10302de)) (q (w 0x1c1c4a14b9f8722 0x2e8618489048e0f 0xc245d1c69d1209 0x2e9e3bf82e2974b) (w 0x30c065809b09a5 0x29a42d44ba98406 0x2eb635c8a469757 0x32c061846b09a5))) (q (q (w 0x2ec637086d6975f 0x2ad23edc7db15a9 0x26d25d9c35501ee 0x3842724bb58d6a) (w 0x2ee653582e0976f 0x1b225ddc6270d8d 0x1f5a5dec62f06a6 0x16662cc8441148a)) (q (w 0x1b7a522c33306d5 0x87c1348249071e 0x1f1e52587c6977f 0x1e6c1d54a4b89ca) (w 0x1f8e2d487e30fca 0x1b7a5e0c2bf1075 0x87c18e8249054a 0x1b042eb805f0616))))) (q (q (q (q (w 0x2f0e35a89c68d83 0xd245e2ca490d91 0x2f263138bc781ea 0x1c325e5c6b5129d) (w 0xefc0e381c30922 0x205441286c88e1b 0x13c23bec3490efa 0x12242da4bcd8782)) (q (w 0xf1c57886ce979f 0x2f461a483aa95e3 0xeaa5e9cb830755 0x2eca5eac34f03c2) (w 0x1f0c2714bb38aae 0x2c7a3e1c627078e 0x3bc2ab8627078e 0x2f5e31386c8963f))) (q (q (w 0x2f6640a87eb0b91 0x2f763648bdb904a 0x10044d285f3078e 0x253c5e183490c4e) (w 0x1a6c4db89150482 0x1ba44ef869913ae 0x1bb44b4869d1266 0x2c3437086eb13c6)) (q (w 0x1e041724b0d8d82 0xa9c05a47818f3e 0x2f862ab84e497bf 0x2a0a5f1c4ad083d) (w 0x185a0b2c16502ce 0x143c21784330996 0x1b2455c87ea82cf 0x2f9609f85009573)))) (q (q (q (w 0x1b6a5f3c13f1335 0xd841364be9870a 0x2be4273435986b2 0x2fb62c285b297d7) (w 0x1b325f7c8151001 0x20543f54bf1963a 0x205654e85c88fd7 0x16f25f9c4b90b75)) (q (w 0x16da5fac4c50ae6 0x193436b4bf78ac6 0x2fee20b85ce97f3 0x1fb25feca9709d1) (w 0x2fbc3d647ed900a 0x2ffe0b883368f5b 0x2fa2600c50709fd 0x14c2ee4c038de6))) (q (q (w 0x18662f08618980b 0xa603c4ad0841 0x1ab44e747138e26 0x302e05681c69813) (w 0x2a8a606c0a90195 0x2fbc4094aa3872a 0x1e763cf879c9027 0x3325f7c4ad0cf5)) (q (w 0x2bc24a4c0f89a2 0xd8c1ad826c9823 0x304e07b8be086b7 0xe9e3138b4d074d) (w 0x1b6a3acc79f0eb1 0x2ba43d14c1586da 0x1b6a574c3d30882 0x27ba60bc26d0722)))))) (q (q (q (q (q (w 0x2f7a60cc9b3078e 0xefc208405780ae 0x199631186648823 0x1032207c3bf081d) (w 0xef41f2440d877e 0xfae1de83ea87cb 0xfa21f3c3bd07cd 0x143c51843e9877a)) (q (w 0x92610f82489463 0x191a125c21f0495 0x188432446478c42 0x191631086448c93) (w 0x8d2310c6210c95 0x87411b4235843a 0x192e10f8a36846f 0x18d231bc61d0c6d))) (q (q (w 0x86c11d46358c3a 0xf4e1dc83d28477 0x8a21fcc3bb07f1 0xee41e842298432) (w 0x195630f865487a3 0x29ca115c2190455 0x50c5394a378a1e 0x1c360fc870c97bf)) (q (w 0xa515c2191455 0x1c2400147118e22 0xe38780028e13 0x97a06bc73501ad) (w 0x1dac12f470f8ed2 0x97e3b7825e8e6b 0x11023b4c7b30881 0x1ee4220476b8f6a)))) (q (q (q (w 0x1ece3dd84408edf 0x1ada220c7bd0881 0x203c35b47b59016 0x1d5e41687568d6f) (w 0x1cc206bc82301ad 0x1f943a24731900a 0x1d563cf87548e8b 0x1cba399c79f0e65)) (q (w 0x2074387472f903a 0x1da640e87688e1f 0x1c223aec81f0eb9 0x207c39a4709903e) (w 0x1dae40f876a8e6b 0x1e8a3afc80d0ebd 0x20343da479f901a 0xe3fd80028f47))) (q (q (w 0x1dba12fc7fb04bd 0x1f64393476f8ff6 0x1d363ec874c8e4f 0x1f523d2c7d90f49) (w 0x1f6438847b58fb2 0x1ece3ec87b28e23 0x1d8a3c7c7910f1d 0x1e443a747638f22)) (q (w 0x1ca63c887288e9f 0x5a396c7910e59 0xef400b44498892 0x1e4646a8016877b) (w 0x5a3dcc993002d 0xefc00b43b7876e 0x11162228016877f 0x5a227c44f002d))))) (q (q (q (q (w 0x262c00b47bb921a 0x1f564bd80168f7b 0x5a3ecc97f002d 0x267c00b47e592c2) (w 0x20164cb80168ff7 0x5a405c983002d 0x263c00b480d928e 0x20764328016901f)) (q (w 0x5a40fc987002d 0x20fc00b48239256 0x5e4458016905b 0x114200ac01508a1) (w 0x2c228483f91b2 0x4600884508017 0x1e42228c8f7107d 0x23d43dc4791842e))) (q (q (w 0xede46b83b68f73 0x1ef23ddc8c70f75 0x23743ea47bd91da 0x1f6647087d88fab) (w 0x1fea3f2c8d30fc9 0x23ec40247fb9206 0x202e472880a900b 0x203a406c8cf1019)) (q (w 0x216440e480f91e2 0x207e474881e903b 0x20b2411c8cb1045 0x220400b482d906a) (w 0xd1c1a4889e802f 0x4400a899a906b 0xe9241fca010016 0x189c5f74865955e)))) (q (q (q (w 0x184c21a488b857e 0xfcc49b48d58996 0x195c34643f3925a 0xab41cd48d98c06) (w 0x24d247bc6d70db6 0x2562486c93d0be2 0x269a495c9510be2 0x25224a3c5f10bee)) (q (w 0x28224b0c9510bea 0x27024bdc9ef0be2 0x27d24bfc9b90be2 0x22124c1c5e70be2) (w 0x16ca4c3c349069e 0x17d449a498b8972 0x17d44d9498f925a 0x287c5eb499393de))) (q (q (w 0x267e32b86d8932f 0x195c5f7c2410bb5 0xb8260ec60b1837 0x7bc5844aa7954e) (w 0x30863d083d0983f 0x13aa611ca170b95 0x12a42104c2581de 0x2d565aa8420984f)) (q (w 0x55c56dcadb09d5 0xb44164826c9853 0x30ae08d870a85a3 0x30b624e84a70881) (w 0x19ca617c58b0b45 0x37a618c61d0c3e 0x30ce080816f027a 0x23fc50082d1109d)))))))) (q (q (q (q (q (q (q (w 0x153407784e4986b 0x4ac001873a986f 0x1ecc3fa86368e77 0x30e62a184e28feb) (w 0x30ee1c2838b1151 0x54261ec543185d 0x168a61fc0e70232 0x4845bb4b439686)) (q (w 0x310e1c586da9883 0xc39b4c458dce 0x311e23780a28e6f 0x312641e81f51111) (w 0x1082625c3fb09f9 0x38c3884c4d8f5a 0x4400a87e4989f 0x2540664c518016))) (q (q (w 0x25403f80cc98a7 0x315e37386da98ab 0x30a606c0751819 0x129c2d44c598132) (w 0x8642e588ea98b7 0x317e242867098bb 0x22aa615c1251855 0x100444b4c61828a)) (q (w 0x7dc4194c63911a 0x189c2e44c658412 0xee44c4899d18cf 0x31a62a585a89313) (w 0xfa2635c6271845 0x266a636c46f006a 0x266a637cc55181a 0x2f9a638c13d0286)))) (q (q (q (w 0xe5c36d4be7828e 0x13f263ac6e318e7 0x142427f4c778802 0x31ee37186d698f3) (w 0x1b6a63ec6570dad 0xa5c1774c7f8dc6 0x187436342978532 0x320e13986ce9903)) (q (w 0x1b1a642c33f0d95 0x1cdc07d4c878c62 0x1cde079815681f7 0xf42644c7471035) (w 0x38c2ae43d188aa 0x1dbc38587d301ce 0x1b9c4b94c8b8f6e 0x1bc44bb4c8d8dc6))) (q (q (w 0x6c2646cc8d1412 0x172214dc2990536 0x322435d4c8f88c2 0x324e20085d89923) (w 0x1b2264ac6570c02 0x3ea139c63304e6 0x1b142e7463381a2 0xcfc1b883a4992f)) (q (w 0x326e25584209933 0x1ef264ec0e709c9 0x327e00580150022 0x1c0a641c2771905) (w 0x328636d86df0cae 0x2062651c50914d9 0x195c2ef4ca58f62 0x32a608b8502994f))))) (q (q (q (q (w 0xeac557caaf0d75 0x32b60a282f69957 0xea2628c97118a1 0x1cb43df4caf86ee) (w 0x12c622d80910962 0x1b5a396c61d0b91 0x12f406447bf8cba 0x541df4cb1815e)) (q (w 0x32d63788c429967 0x180465bc6570bb5 0x91612285da9973 0x444054cbb8cb6) (w 0x273e4e780150016 0x31ba65ec0b5018d 0x1e341be4c6f83ea 0x32fe20085048f1b))) (q (q (w 0x13fa660c6570bb1 0x51c2804cc397ce 0x100c27e4cc58806 0x2b7656e85a8998f) (w 0x33263a087970749 0x1b6a5c0cb8102ad 0x1082665c6f10702 0x172a666c7430f5e)) (q (w 0x1b62667c27704e2 0xb4e37882d30702 0x31da668c3cb0839 0x31044604cd38a12) (w 0x138c2e086c699ab 0x52266bca53143e 0x336627f84fd00ba 0x1b6a66dc6e918f9)))) (q (q (q (w 0xd3c5674cdd8732 0x2c441d24cdf8aa6 0x287650e82ee99c3 0x19ea370c6e10db5) (w 0x12242694ce38c4e 0x339e2a585a299cb 0x1412674c5530b45 0x169a675c11707da)) (q (w 0x2572676c1571422 0x152c5794cef8a96 0xfec2018cb299e3 0x33ce61685a89967) (w 0xeaa082c105077d 0x2d361a6862f169a 0x10ca67ac0750869 0x92267bca8b07d6))) (q (q (w 0xaa62ee85d90552 0x10b25aec74116b9 0x10b267cc435005e 0xab433243eb87d6) (w 0x33f636d86d719f7 0x1a2a67fc04f085d 0x2b40644d018cba 0x197c1cc86d89a07)) (q (w 0x341e05480c29a0b 0x169a64dc06d1935 0x342624c84190902 0x321a657c2b5195d) (w 0x1a439b4c87943e 0x342e03182588e6f 0x1a3e30186570d1d 0x169a15dc2bb0755)))))) (q (q (q (q (q (w 0x9046534d0d8b22 0x542687c6130802 0x9ec1144d118e7e 0x306e3018c1a9a27) (w 0x1f7c5568cd70d75 0xdd417747df8fba 0x3cc2754cd78242 0x2c342ed4d15879e)) (q (w 0x111c2c04b0d8bb2 0x299c40c45818b0e 0x7b425585a68b0f 0x346625985ba9a2f) (w 0x241a68dc6b3120d 0x1ab44894d1d8d5e 0x348635689209a3f 0x222a691c3c715e9))) (q (q (w 0x2462626c4ad189a 0x15042db4d258d62 0x13a655584e89a4f 0xb4a694c6390701) (w 0x1ac448942d38cae 0x18c631886cc9a57 0x1072696cd1f1241 0x144c5174d2f878e)) (q (w 0x34ce31285d09a63 0x220a028c0511809 0x122427e4c0581ee 0x34de1a48bd69a6b) (w 0x189c5edcbdb0d9d 0x13fa69dc3491a73 0x161c2d34d3d8272 0x245c2f8891e9a7f)))) (q (q (q (w 0x350e37386d89a83 0x19ea0dfc0ad037d 0x1acc48c4d45895e 0xafc2578b509a8f) (w 0x3526355891896a3 0x16a461e87631859 0x1b1a3b1c3cf0452 0x17bc48c4d4b943e)) (q (w 0x1abc4904d4d921e 0x35466a489209a9f 0x1e8638287a107a5 0x247a576caed0d9d) (w 0xf1c5794d538bee 0x176436085da9aab 0x1f143f685cc8d83 0x30961e38c249aaf))) (q (q (w 0x1eda511c6271445 0x1bb436d4d598ebe 0x301e0368c069ab7 0x13aa6aec4cb0d29) (w 0x17942e54d5f878e 0x2c2451086ce9ac3 0xeaa510c54f0c5a 0x358e1a68c839906)) (q (w 0x143c6b2c4cb0b75 0x35a629c84e49acf 0x5426b5c31d1215 0x78c2d44d6d95b6) (w 0x35c607681509adf 0xea26b9c1ef02a1 0x13a45d34d7586ea 0x2c5e0ee8b1689d3))))) (q (q (q (q (w 0x16ca6bbc0dd0291 0x13c26bcc4cb0a1e 0x2d1a6bdc10f07b6 0xeee1dc83bb0bee) (w 0x1bd46bec4d10b71 0x360635789989aff 0x360e33083fd0bb1 0x28b26c2c50d145d)) (q (w 0x2bcc4084d87813e 0x362e07b82e29b13 0x1aea1b2c3650da5 0x1aac4c64d8d994a) (w 0x364620084329b1f 0x16ea1f5ccf907d5 0x1d440c04cf98976 0x144427f475185c6))) (q (q (w 0x365641586ca9b27 0x168a6cbc40709f9 0x8342dc4d9983be 0x36760ff85ba9b37) (w 0x367e27e805d09fd 0xea26d0c4090a05 0x28626d1c37503be 0x50c2824da58692)) (q (w 0x36a618989289b4f 0x1a6c34c805119ed 0x1460028605080a 0x139a67bc1f90b6d) (w 0x5526d5c3b901ea 0xd1c1714dad80da 0xeec2fb8d8c9b5f 0x102620485048777)))) (q (q (q (w 0x25f26c6c35505c5 0x7841d24db19b56 0xdd40eb83a49b67 0xee45b481509b6b) (w 0x36e615186909b6f 0x29ca6d0c1371b41 0xa443244a73826e 0x36ee24586dc8c93)) (q (w 0x19e26dec4010bbd 0xb826dfc2bf095a 0x26c0664dc18692 0x36ac6d44dc38992) (w 0xd2434b899c9b53 0x24a450c831912be 0x36a43e4871f0626 0x218c485869b12fa))) (q (q (w 0x12d43494d6b9ad6 0x36a63718d04896b 0x10d26e2c2210ba1 0x7a41d24dc787fa) (w 0x372e20784fc9b93 0x25164a28d6b1b01 0x10da6b5c3071215 0xcc43694d818996)) (q (w 0x373e40886ba9b9b 0x251211ac2890469 0xe5c17b42899ad6 0x141c5298db09ad7) (w 0xeec35d89851022 0x218c35689810bee 0x18242ee49858512 0x26144bc8db18802))))))) (q (q (q (q (q (q (w 0x251412086ad1302 0x24a24bcc6ab131a 0x242c4a2897905f6 0x26161a483a492f3) (w 0x26544a28c1b1215 0x25e6355898d12f2 0x34024c6c07f085d 0x340637784430972)) (q (w 0x4400580150fb1 0xe445ff4dd1937e 0x3d4351892697ff 0x37562a58a249ba7) (w 0x2b5a608c4b71821 0x3e43894ad783de 0x17dc35d4dd781d2 0x4400a881c9bb3))) (q (q (w 0x14fa6edc8750016 0x17dc4fa4ddd8ac2 0x2a8c36c4ddf8bde 0x378e198826c9bc3) (w 0x169a6b8c1cd1ae1 0x9626f2c4ab03ba 0x379e03e822d059a 0x37a609c85130a05)) (q (w 0x1b3a6f5c5ff14b9 0x124c332427b84f6 0x9ec1704ded855e 0x9ee50f8a8d06a6) (w 0x37be130826906d5 0x37026f8c3131189 0xd245358dc18432 0xc744624a6b9192)))) (q (q (q (w 0x37d61f684f89be7 0x2b72664ccc902a1 0xf042e84add8952 0x37e609c85009bef) (w 0x17326fdc6ab11dd 0xe926fec219078e 0xbec4624dff83a2 0x380e2008dfa9c03)) (q (w 0x1e42702c6af1199 0x1e460058011002a 0x37c4703c6af11f9 0x13926f8ce01119a) (w 0x12ac2d44e018a96 0x23ac3138c5c9c13 0x176c247840c9c17 0x383e32686709c1b))) (q (q (w 0x23ac62e862711f1 0x37c46e088c898bb 0x15e42b387909c23 0x17c4705479191e6) (w 0x17fc62e4e1391d6 0x19642ed4c5d8c06 0x2312705ce0b11f2 0x34a446c4e158602)) (q (w 0x1e445e648d9933e 0x12d632e84b48f23 0x234416986f111b1 0x23bc46288f911d6) (w 0x17bc2fb85f51c22 0x231210bc8f3042e 0x17c447548d98612 0x1c7c17048f391f2))))) (q (q (q (q (w 0x11cc14886469a53 0x38662a48c5a9c2f 0x23245be8df310ad 0x236447e4df39be2) (w 0x236635a86ad119a 0x240460a8df114d5 0xbbc4664a6b8d2e 0x1b6c08b82f306da)) (q (w 0x238c10d851109fe 0x1464517421b91b2 0x77c42b88a1182b 0x86c4738a6b03de) (w 0x23246e087790f06 0x240446c88e31be2 0x16f210dc6e90d2e 0x23423bccd5d1592))) (q (q (w 0x231410d88a18632 0x239e28584fc8437 0x2402535c54b1569 0x1a6434b88eb1a6e) (w 0x37c4464821b11f2 0x2314450871f1056 0x1a6c6f988de8437 0x2334703821b8436)) (q (w 0x236c53688ee9143 0x236a564c5f50bce 0x204450b8dfd1c06 0x23f446c88e30d76) (w 0x4e42808ac90436 0x23ac46c88e31142 0x237c10d88fd0d3e 0x17d46fe48a18d42)))) (q (q (q (w 0x23f2564c21b11fa 0x23ba6e0c21b1bb2 0x86c47e86ab18fa 0x285c4088dc09be7) (w 0x2b2434f88ea9bfb 0x237c6f988f91bfa 0x228428b88db0a1a 0x237a450c8d911c6)) (q (w 0x37c44648b7d0d42 0x37f633182449593 0x231434f8c1b11e5 0x2b2454688110d76) (w 0x1abc35588cd11de 0x86c47e88a110ae 0x23ce31e86d29143 0x2b2631d84c50d29))) (q (q (w 0x29b2701cc1d11d5 0xc1c4624a6d8a2e 0x381e10d88fd1c0a 0x31b2450c8a11201) (w 0x31b60ce84f10d4a 0x231270dc06315bd 0x178c46d8e1d94be 0x2a3440886bb1b82)) (q (w 0x37cc47c88d911c6 0x1aac47786af119a 0x23426e0c21b11fa 0x23346e08e111c2a) (w 0x86c47e88a10d5e 0x23bc70188f89143 0x1aac2fb85f5119a 0x86c47e86bb0d5e)))))) (q (q (q (q (q (w 0x85c37189009b83 0x23f42fb88f91142 0x384448042178436 0x1c7c37886e311a2) (w 0x22844628dc11036 0x24043528e129143 0x2df446f8811142e 0x23146e0881b0e3e)) (q (w 0x37c4464821b11fa 0x2df446f86a111f2 0x23146e0881b0e3e 0x22864508df11192) (w 0x22864508e0710ad 0x23bc35d85e31c39 0x2a3446686ab1022 0x215c46f8b7d0d5e))) (q (q (w 0x228446d85170a12 0x86c47e88d911c6 0x1732450cdf11192 0x16fc2fa8e0b0f22) (w 0x228410d88fd0432 0x1e4435288ea8f23 0x297c46d47918482 0x204435d8dc10bc6)) (q (w 0x2df43558a8d11de 0x86c47e88d911c6 0x236a450cdf11192 0x238c6e088cd99a6) (w 0x85c46648d191b2 0x236a10bc8d911c6 0x240462e8cd30f22 0x3b443f82170d42)))) (q (q (q (w 0x1c7c50b82e501c2 0x864468881b1022 0x37c446488d911c6 0x23f46fd88a111be) (w 0xc1c42b42178436 0x86c47e8e05042e 0xa244314217918a 0x86e23986488433)) (q (w 0x267a144cdab0431 0x1bbc4c546498dc6 0x215e2ff8a5e8f23 0x321a431c5f31115) (w 0x76c657487f8aaa 0x228628b8a729117 0x1fd2226c44d1a01 0x7a466f47f58c3a))) (q (q (w 0x23262848cc6918b 0x2d32466cdb70431 0x17cc62648d1857a 0x137422184da91b3) (w 0x2484045884e89b7 0x248403c899a89bb 0x150c2a4844091b7 0x85c0758c4e91bf)) (q (w 0x23ae630894291c7 0x23be3698e170339 0x1e8247cc22705c9 0x1b9436b47a1842e) (w 0x24063778d7c91fb 0x16dc2dc84cb0a61 0x12a43138aec94e7 0x2df635889f6969b))))) (q (q (q (q (w 0x27a464f4c4d8d5a 0x132c28d85b293d3 0xd963738364989f 0x189c5848c230fb9) (w 0x1dac3eb85969847 0x1dae31485c88b2f 0x138a082c1110209 0x117c27141118a8e)) (q (w 0x117e50f8a530aaa 0x25723ebc6af12ad 0x17d44d74c5d8d5e 0x25324a3c94713d6) (w 0x1b7a630c6ad0d5e 0x1ad44e94c878cc6 0x32be6308c9f92b6 0x271a663c6ad13c1))) (q (q (w 0x79c43e4cdf8d5a 0x77441841e79066 0x16e20e9c1e703a6 0x1fd20f3c4c50ae6) (w 0x3406338867904ee 0x378a15dc1eb0575 0x6540cb82ab051a 0x140a0e0c1c30382)) (q (w 0x140a146c05b00be 0x26326bec04f00a6 0x12ec005498d87b6 0x1b946394dab898e) (w 0x48c0eb81549b6f 0x169c22b85a29b83 0x59610b81649bc7 0xa382c2170e09)))) (q (q (q (w 0x85c3844003842e 0x1c4e10b87128e13 0x1c42385c2170e15 0x85c3b84711842e) (w 0x1dce10b87728ee3 0x1c3a3b6c2170ed9 0x85c39a470f842e 0x97e10b825e8e6b)) (q (w 0x2a0a39dc2170e75 0x85c6454a83842e 0x3ee10b80fa9917 0x30aa319c2170c65) (w 0x85c6eb4c2b842e 0x375e24c8a82842f 0x274a6f8c1030f75 0x21aa6f9c8790a1a))) (q (q (w 0x14966f9850b0a4a 0x37ce07e81071335 0x1d9e38887670475 0x27226fdc76f0fa5) (w 0x1c443b84e038d4a 0x34406981ac9c0b 0x381e3ad822a81a3 0x244a705c3091221)) (q (w 0x2c12708c94d0612 0xc7442f4e1381ea 0x248270bc3091c2b 0x387e43c8e1d9522) (w 0x388612085ff0bb5 0x1c8e03887050e45 0x19e2711c7110ec1 0x150c5a14e258952))))))))) (q (q (q (q (q (q (q (q (w 0x4440f4e278b12 0x38a64ee80150016 0x376a715c7130881 0x33a2716c57d0ad2) (w 0x8241da4ce983d2 0x38c6357885e9c5f 0x4fc27f4e3390f2 0xa44147819c9c6b)) (q (w 0x4dc6be81609c6f 0x1da43e785589afb 0xb8c0138a2a8ab3 0x195c26b47cf85c2) (w 0x1742515c489081e 0x102c2ee42338466 0x16243db4e398486 0x2a8c36f4e3b8b1a))) (q (q (w 0x38fe1a38d8a9c7b 0x13c21e1c3c31c55 0x148e1ed810b0a46 0xf6c278802d085d) (w 0x1e063c0881a9c57 0x255a720cc931811 0x390e31186af17de 0x1762722c5fb0bb5)) (q (w 0x2802723c5db00be 0x102c6d34e498d5e 0x392e0ea81569b4f 0x2802726c6b312ad) (w 0x188c7204e4f8d56 0x41c07e83be9c83 0x2fba728c20302c2 0x188c36f4bef8c46)))) (q (q (q (w 0x395601382289ca7 0x393272bc6230dad 0x39664f98e4d8612 0x396e19d83450ee5) (w 0x39760cc8031032d 0x2a0a72fcd9f1b95 0x7bc1d44e61869a 0x39962a386c69cc7)) (q (w 0x4d428143d187a2 0x1ff63b987fc9ccf 0x2a0a734c05f081d 0x393448e46518ca2) (w 0x39363118b0d13e6 0x2a0a735c0f50ef5 0xeaa736c62b0c52 0x181c72c4b819702))) (q (q (w 0x103a726c91d1c9a 0x3d438d4e5980b2 0x39c63118b729cdf 0x344e2e68d130b91) (w 0x18ca727ce4d1c9d 0x180c72146338052 0x27cc48e8e4d1402 0x16d24fec9fd1c9e)) (q (w 0x39ce2b78e438a0e 0x16a25cec13b1739 0x323e25083c5191e 0x1ac03387090eed) (w 0x143c2da47778586 0x327664e873a9ceb 0x1b1a73bc4cd0b69 0x15146164e798a72))))) (q (q (q (q (w 0x1c4a73dc5a30b4e 0x1b2273ec11d024e 0x2fbc4f94e7f8686 0x394a5f7c5e30bd6) (w 0x2fbc5004e8186da 0x2fbe48e89fd1c9a 0x28144ee86e51cad 0x3a163118b969d07)) (q (w 0xe941a482fb1275 0x75c35d881b0f3a 0x300c7428971117a 0x3a0c4ee891d10ea) (w 0x3a045f78e4d1402 0x3a1e7268a010fae 0x3922720c6091c81 0xe8a4abc9571c9a))) (q (q (w 0x3a261a68e49857a 0x178c2f58c9313e5 0x324e7268a010c46 0x3a2e33c82770ce1) (w 0x27ca746c6a31275 0x12a44d68e411c9e 0x350c4b881ef0b4e 0x188c35d881914ce)) (q (w 0x280474389fd123a 0x2fbc1b688751c9a 0x39c2727c957140a 0xcec7464e718dce) (w 0xadc2a1849d1506 0x169c6f183a5057a 0x186c0f78e630b46 0x21d474389fd1322)))) (q (q (q (w 0x206c3ce8e4f140a 0x26fa727c81914ce 0x28147278e8d8d42 0x25c47388a049c9f) (w 0x393450086bb1c9e 0x393e7268a010fae 0x393c5f7cbef12ad 0x7bc1c289709c9f)) (q (w 0x2612747cce71ca6 0xe1436f4e9183de 0x24ec74889711d27 0x3a0474789bf0d52) (w 0x206c3ce8e4f0c46 0x21d435d881914ce 0x1f5c7268a011d0e 0x30224dfce4d1402))) (q (q (w 0x30262fb89ad1926 0x1c2a4dfcbef137d 0xbec48e4bef87ea 0x393e2a485a89927) (w 0xd1419d82b71505 0x22f41d283a90b22 0x1b7c1cb8d6906da 0x188c649893b01ea)) (q (w 0x1e744df89910c36 0x38644088a531036 0x1aec40c8a6703de 0x27f47268a0110ea) (w 0x186e7268a010fae 0x186e30d8e7112e1 0x255a4c8c4850b31 0x3a345028e830c36)))))) (q (q (q (q (q (w 0x39345008c09140a 0x1cd43b2461b93fa 0x11ec24084188e6b 0x280464987d68ecb) (w 0x1cd411d49579c9a 0x39345578a008477 0x22f474287d68e6b 0xd2439a83a503ae)) (q (w 0x394c379836d12e2 0x27744ab893b1cae 0x3934500861b10ea 0x1c0c1c287d68e6b) (w 0x199c31186d70dbe 0x186c39a859b0d86 0x186e7268a0113fa 0x17dc4f98e411359))) (q (q (w 0x27f448e861b0bd6 0xf8a30dce4d1402 0xc1c48e4623821e 0x393450087d70c36) (w 0x1cd643286ba8c37 0x9623ebc71f1c7d 0x3e43854237846e 0x121423d867890cb)) (q (w 0x22f637286da90eb 0x1f4e3b787d30ab5 0x1c221ec43d0ab5 0x15cc62847298e52) (w 0x39f446f491d8ac6 0x255e33889fa9277 0x229c4a08db71265 0x97c3c44971924a)))) (q (q (q (w 0x10fc2ad435786ae 0xd1411282e8887f 0x1e263778a728ab7 0x26b64a48db7115d) (w 0x17724dfc33f0d91 0x120c33849dd848e 0x2a403049f388f2 0x27f62fd8cc080c3)) (q (w 0xb8221dc43b087d 0xddc3b6443f8686 0x10e421e4a0186e2 0x139c22e87a08873) (w 0x15d444c443d89ca 0x124c36f47a193b6 0xcc11a4a05838e 0x29ce1c28c56846b))) (q (q (w 0x25a2557c95112d6 0x3912373c6e70dca 0x198c47e4c098cae 0x24dc604893c98af) (w 0x1a7c49a4c93926a 0xe0630d83809983 0x28a2136c61b04d9 0x186c1bf4a298c36)) (q (w 0xd7e30d835e86ff 0xd621aec61b06b9 0x186c38643598c36 0x1a2e30d868a8e1b) (w 0xd6a551c61b1545 0x186c60b435b8c36 0x2e30d800a982f 0x42168c61b05a1))))) (q (q (q (q (w 0x186c00a40118c36 0x332e30d8cca802b 0x32ca169c61b05a5 0x186c6f04cb38c36) (w 0x36ae30d8daa9bc3 0x38f20e0c61b0381 0x2c411461b8c36 0x39061b987709c7b)) (q (w 0x391600580151019 0x203a726c0150ff5 0x394e00580150022 0x31240fe81f71061) (w 0x395e304842c9893 0x38f2653c603194d 0x174271ec0150022 0x39c6305822f0c72))) (q (q (w 0x3a0600580150f75 0x9b2741cd05182d 0x19fc4774e858732 0x16e4369869f11fa) (w 0x3a3607a885e9d0f 0x3d44534e8f924a 0x25401e4e9590aa 0x3a661a486ce9d2f)) (q (w 0x393600580111c99 0x3a6e19d83450ee1 0x24ca74ec34f1105 0x235274fc86d01ea) (w 0x24f2294c529011a 0x217246ac87701ea 0x3a8658d885301ee 0x20c2643c399190d)))) (q (q (q (w 0x20ca418c1f303f6 0x20c6418887d0406 0x3572419c35f0da5 0x2a244414ea38c26) (w 0x203404f8e449513 0x3a9e1e784e69d4b 0x1cd2754c2ab0dbd 0x189c2e74eab867e)) (q (w 0x3abe05680c29d5b 0x552758c3c909cd 0xb3c1364eb380ca 0x184c12c8eb5858e) (w 0x2640b8826c9d6f 0x3ae61af819d032e 0x9b275dc3771505 0x1b5a1c6c393071a))) (q (q (w 0x3af62088393891e 0x20ca514c63d1451 0x12d2419c67f0cbe 0x1b8c51444b59d6a) (w 0x5400880169453 0x5bc0e04eb58016 0x3a060088e808383 0x1072722c0111c89)) (q (w 0x182452e4ebf8792 0x702761c80f1d83 0xf241e1412d825a 0x39c07987128383) (w 0xf2676187d48787 0x16e2096c0130259 0x1c641364ec38972 0x1aac4384ec5871a))))))) (q (q (q (q (q (q (w 0x3b2613c822a9d8f 0x2fc222bc4570831 0x2fc6609855706aa 0x3b2e0a0813b1335) (w 0x1772766c6b1126d 0x3bc43c4e0d9c1a 0x1ac44074ecf913a 0x174410d803c9da3)) (q (w 0x3b565a786789da7 0x236276bc45d0fa5 0x71246cc3c700da 0x2740c94ed99bda) (w 0xc2417d893e9db7 0x196c2ed4edd8d5a 0x3b862b1883e9dbf 0x16ec2db81e70972))) (q (q (w 0x131c41f4ee38dde 0x2ffc1364ee58976 0x3b8e1058ee297ff 0x2f82704c1f11c11) (w 0x2dda5a0c1e11682 0x2f8644e8ecf03c2 0x3b9e44e854d10f2 0x3b74774c4f3195d)) (q (w 0xe9e15f83a69dd7 0x2c3630386631619 0x2022776c70b1c75 0x1ad44a94eef8f3a) (w 0x15cc00a4ef18d62 0x3bbc1d44ef38ac6 0x356e1c58d5a9deb 0x19ca775c3131dd5)))) (q (q (q (w 0x370277bc67b08fa 0x842734dc18e8e 0xafc5ae81549df3 0x9540654efb80da) (w 0x197441f4efd84ae 0x1e240f386dd0ac6 0xadc1d44eff8dde 0x333666681549e03)) (q (w 0x107a781c2ad06bd 0x7ac77d4f058f5e 0x337666e8c169df7 0x3b7676e8eeb1615) (w 0x3b82775c66111f9 0xe4425a4ee18ae6 0x7e43c48eff1dc2 0x20e225ac61311fe))) (q (q (w 0x82c0aa878980da 0x15c471e4eff8396 0x1ad44ad4f078ac2 0x2aac4148e989e13) (w 0x2862609cc130aae 0x2a4441588790e3e 0x1bbc50386b517ae 0x1ab450589ed0692)) (q (w 0x19c0a94f0b9dba 0x3c3e73e84409e1b 0x34ca785c6eb1e15 0x1032699cb9b0782) (w 0x37ac710805d0cc2 0x1b7a206c4f3189a 0x1742788c1c71bda 0x3c4e306823107ba))))) (q (q (q (q (w 0x90471086d505ed 0x1036785840d189a 0x18944608f131d95 0x20ac0a88b9b03ae) (w 0xb8c3bf871f0e8a 0x3d41a486ad022e 0xf5c2184f159dba 0x236c02c80b30022)) (q (w 0x321c76240b39336 0x1c3424886410822 0x2141ee8f130862 0x183447f80b3000a) (w 0x70c0b78173038e 0x20fa059c1f9072e 0x5cc05984b3097e 0x2ce1cb81f90386))) (q (q (w 0x48c208c1d71599 0x3c5405988c10e1b 0x2c842ab889d081a 0x13cc183887901ea) (w 0x1ab450583491e16 0x1bac2798caf1dba 0x13cc1838cae8167 0x3b745058b2710f2)) (q (w 0x103635680b313c2 0x3c2e30386151351 0x366278ac6b113b1 0x1eac5a44d998b1e) (w 0x2d460f88b509e2f 0x3c6635a830910bd 0x257278dca971c7d 0x103278ec6b50612)))) (q (q (q (w 0x2cc5e54f1f8612 0x1ad470a40b39e3e 0x2cc5938f1f081a 0x3c7c5b840b39dba) (w 0xacc33c40b38166 0x151c541440d892e 0xc046574b718aaa 0x25d470ac4f31797)) (q (w 0x16a278fc6ad0166 0x250a790c1ed095e 0x3c8e35a83190612 0x21e2059c0b31e3e) (w 0x3c7e77486ad060e 0x280238cc3910e31 0xafc5c04f258e16 0x16da5c0c1eb00da))) (q (q (w 0x3c9e0a584130a62 0x3ca60a88e6b0e7d 0x2274771884f03d6 0x14c407a83491682) (w 0x137c0a584f30826 0x3cae63988c09dc7 0x1ad44ad8ee30246 0x3b8e35689e11dba)) (q (w 0x227425a84111181 0xd2427984df1682 0x26c44f080f50296 0x48c795895a8823) (w 0x3b7477184110252 0x7e479344118d5a 0x2d061cb895a896b 0xafc5e981290db6)))))) (q (q (q (q (q (w 0x26c4266884f03d6 0x23040fc84b50b72 0x15042ab889d0e1a 0x27842088a071642) (w 0xd2405984f309be 0x25d478f80f51416 0x3c7c5938edd0d5a 0x1ab45058edd12ea)) (q (w 0x104626285bc8167 0xc24059ce150165 0x1c3618e8f18896b 0x336c4a94e158166) (w 0x2cc35a83090d62 0x3c662938d649dc7 0x2b32793c1d702a1 0x2a3471f4f2d8246))) (q (q (w 0x3cc618e887a9e5f 0x20ac5eb869912a1 0x1ad417189590e3e 0x3b7407a80b30692) (w 0x385477184b515fe 0x348a25ac0b31e3a 0xc6425a4aff8692 0x1b944f040b38166)) (q (w 0x19e225ac6ad0166 0xac2734d23895e 0x2a3452982e5087a 0x7c415f83a8887b) (w 0x42a48ae89c2b 0x294c21e84e709ca 0x10f63d686708003 0xb8c17283450455)))) (q (q (q (w 0x2ba6056826c8f5b 0x3b8e16682c504d9 0x12bc0f88a4d1c29 0x3cd63618a509e67) (w 0x1074251806b1e1d 0x139c3e287af0832 0x5a20e0c11d0382 0x1c4c06b82e30676)) (q (w 0x294c3a784e7079e 0x5fc39f88df151a 0x2664773815116ee 0x35e0f780f50296) (w 0x1f7447c8e191dd9 0x5a63e48a530e3e 0x139c27283cf1275 0x3b7427b80d6879f))) (q (q (w 0x3cd478f85890b1a 0x1ab405984b50b1e 0x13de15b867a81af 0x2cdc19d85c71506) (w 0x139c07a855b05c6 0x16745468a531006 0x2ddc39f87430a92 0x266406b812702a2)) (q (w 0x16242c68edd01ea 0x281c79a8f1f03de 0x1ab405984b50dc6 0x19345cb8cae81af) (w 0x15242ce88031a02 0x13cc0a88b770e86 0x3b7407a89990d86 0x3c7c0f785890b1a))))) (q (q (q (q (w 0x281c2c788c11e6a 0x1ab405984b50dc6 0x2dd43e4474f81ae 0x167438584e5003e) (w 0x55c70c8d011c76 0x439f87dd0ffe 0x3b7407a80b30d86 0x2e5c32685890b1a)) (q (w 0x49c27a895b0382 0x35c3a78129023a 0x7bc46086e3140e 0x12d42c7858d0b12) (w 0x1ab44cc80b31e6a 0x676e8f1f01ea 0x168a06bc2bd0755 0x1c7c3ee88f91276))) (q (q (w 0x3d41e787c914a6 0x1b8c50341c183de 0x26c227ac6ad0166 0xf1c1f684971cae) (w 0x139c27c85a70782 0x1d1c5298a1b0fce 0x544626873f0e7a 0x52c279859b0a5e)) (q (w 0x13dc3b8452f89be 0x139c388833b0b8e 0x156c47c82e3166e 0x1f8438f8a531006) (w 0x12742d387e70fba 0x4740f780f50382 0x7bc27a852f024e 0x3b7407a86ad1332)))) (q (q (q (w 0x3cd478f84b50002 0x37d2000c6ad0166 0x313439e8deb1436 0x7bc35a815112b6) (w 0x1a7c4f641c181ea 0x13d61808974896b 0x1ab405980010969 0x15842b8883e8003)) (q (w 0x1d3e15f8d4489ef 0x6723d7c36f1c81 0x2a8c36d493b8672 0x27846db80b296eb) (w 0x165476b4d018d5a 0xfb47604d458b26 0x26c46a284f9189a 0x294c50d84e7078e))) (q (q (w 0x5445bb873f0e7a 0x3404460812303ae 0x266405986c302fe 0x1ab476e8f1f01ea) (w 0x48c54a8d709437 0x22741a38d011182 0x3c7c07a86ad1436 0x46394a1b9dba)) (q (w 0x14ba000c6ad12b6 0x446081230b1e 0x3c7c07a8a1b03de 0x12d4356895b1dba) (w 0x702000c6ad0166 0x20e0c1230b1e 0x1ab427a80018d6a 0x1f4a27ac4f3195e)))))))) (q (q (q (q (q (q (q (w 0x14ac2dd47d38946 0x2cc34b84f49437 0x13d60918f268167 0x2a563388b4f0b4d) (w 0x3c8c35a8305120d 0xe025a7cf231212 0x17142734d018c7a 0x25226facb371a8b)) (q (w 0x9b271dc94f0a4e 0x340434640b18162 0xb4e16986570c92 0x19264f685f3140d) (w 0x350a680c05b0bb9 0x17c44eb4d438cc6 0x17444f64e4193be 0x13cc5e589209caf))) (q (q (w 0xe046a14bcb969e 0x1f521adc35b06c6 0x350e00a800b0022 0x3b0659b8ec91431) (w 0x3b02764c69f1255 0x1ab45e54ec18eb6 0x3b5e18088ce9797 0x3b9e4f585eb13c9)) (q (w 0x3bb62b0857118a1 0x2f2c787c6ad12e9 0x28441f4b4f969e 0x65e0cb819d02e6) (w 0x37825e5c1790a7d 0x3c7e1af83690cbe 0x3a12791c6971241 0xfb45754e858722)))) (q (q (q (w 0xd7a575c4970c4a 0x37861b48de10cc6 0xd7c13686430da5 0x3cd615b8e9a9e4f) (w 0x3c22327c64f0ca1 0xeaa328c9e11b6e 0x2d62526c1f1149a 0x2b141d14b59820e)) (q (w 0x311e01a8c469e6f 0x34f279cc50f18ed 0x1b943df4f3b8a1a 0x310e3798c429e7b) (w 0x39ca564c6f51591 0x1bec78c4e7383f2 0x2ffe1ae8bfe9e33 0x3c7a169c6f105a5))) (q (q (w 0x1b8c4194f1f8dc6 0x28a61318a289067 0x193a736c61d1cd9 0x15d4743464f8c3e) (w 0x308e2f98c229d0f 0x3a1a07ec0fd0259 0x1e7453c412d8dca 0x2a342e28b369d0f)) (q (w 0x3cfe39f8a5309ce 0x3d060f5806d02ad 0x4740938169079d 0xadc33b41698b1a) (w 0x15242ce88031506 0x5a40a88b770e86 0x389c2c68b970c9a 0xf3e19d834503de))))) (q (q (q (q (w 0x48c2c7852f13d9 0x3ca20e0c1ef0382 0x2df20b4c1ef02d2 0x1a5c35a895b1836) (w 0x389e2e084e696fb 0x1cfc0b48a53079e 0x35ac08b81510a5e 0x281c2f289f70482)) (q (w 0x7bc000899916fa 0x2d3c4ff86b512b6 0x5a634b869f13da 0x27840b481c11181) (w 0x5a634b8879169e 0x13d20e0c6970ca1 0x27b40e088c11e7e 0x24fc0b4859b0d3e))) (q (q (w 0x21e45a78f230002 0x3c8c183869713fe 0x2a42000c6971dd2 0x302c76241698d6a) (w 0x198460841c1871a 0x14be0f08150879f 0x13cc00082fb195d 0x1952000cf230d2e)) (q (w 0x5cc0e146518ffa 0x2a4607788828ffb 0x7c42578bab1c29 0x2a46548885a969f) (w 0x407a8edd1e45 0x2df43868f2296fb 0x21e40b48f228e1b 0x1c34000893f01ea)))) (q (q (q (w 0x5a635989f68003 0x438682fb1e11 0xadc3b940019e46 0x17d448b470d857a) (w 0x354c4874b7d921e 0x635680009757 0x302e49a85e7126d 0x54253aca7513b1)) (q (w 0x179c4384c119912 0x179c44a4d5390de 0x23b42f388f09d8b 0x17d42f389a89e47) (w 0x269c2f789e49e53 0x87c65b4f299e52 0x260e4c18ee69e7f 0x3b9e49e85eb126d))) (q (q (w 0x96e12d833b0f9d 0x1f3e4d785eb1351 0x16d27a1c00114fd 0x3b542d34f458976) (w 0x50403a80609dab 0x54203ac247080a 0x48c2d38f479422 0xdc2784f498b1e)) (q (w 0x324664881569e97 0x3cd61d28f350751 0x3d3604a810f0339 0x5cc0dc8dab0189) (w 0x3d3e05781c68373 0x9b212fc25f0f19 0xce456642a38546 0x12b478287428f1b)))))) (q (q (q (q (q (w 0x256a782cf4100da 0xefc52e4f518d2e 0x2540fc81b894bb 0x3d4e74d82e28373) (w 0xcf619e834b0ee1 0xd061a083510ee1 0x17321a5c46507d1 0xad473143518042)) (q (w 0x3d5e3568f429eab 0x208a7acc4cd086d 0x40c38a4f5b8206 0x3d76081899a8e2b) (w 0xd1417482710755 0xba61058d7e84e3 0x1c426bfc1ef0e69 0xfd43904f5f80ce))) (q (q (w 0x12a469f43f580ce 0x49c1fa47219bb2 0x34fe0f58dac87eb 0x28027b0c3c10e59) (w 0x2acc00a4f63857a 0x3d9e3718c7c9ecb 0x2e327b4cf1f1525 0x161c60f4b8d8252)) (q (w 0x15dc71e4f6b9bb2 0x2e8449245658aca 0xd401780c48aef 0x3ae60fa8eb89edb) (w 0xbf27b7c2bf106d 0x135c2da4f7185d6 0x119424580109ee7 0x3dde07084f09eeb)))) (q (q (q (w 0x3c8a012c0250455 0x3b45664f238d3e 0x3dee35789589ef3 0x3df6427806d1361) (w 0x31a7bfc6b51019 0x9941cd4f818146 0x2b4420f4f8384c2 0x311e62380c695a3)) (q (w 0x16ca3e7cddf0f9d 0x3640894ddf8966 0x243c2f689188227 0x1640e345ed923e) (w 0x12842a885a89f0b 0xa9615285da8aa3 0xeac1d282bd0f5d 0x315460687ba9f0f))) (q (q (w 0x37ec2ae4c0d83ea 0x130c25b8e8098ab 0xd061a082e29bf7 0x187e30e861f12ad) (w 0x6722c3c5870d75 0x12dc6e3408f811e 0x371e1a3873492af 0x3c47c4c0e50e25)) (q (w 0x2e6411383509f17 0x7c01085ce844f 0x25642fb894886a3 0x21c42f588769f1b) (w 0x225c2f5889a9f1f 0x24dc2f7892c9f23 0x93612682f69f27 0x371a6ffc3471bfd))))) (q (q (q (q (w 0x1ac6684dc783c2 0x39de1058e7699a3 0x3e5647685f511b9 0x3e5e161870f0ee9) (w 0x15fa7ccc3c719e1 0x64c23385ab0a7a 0x27327cdc0cd033a 0x27c44fd89ab1a1e)) (q (w 0x1aac2f8891b12aa 0x29b27cec6af0d5a 0x143c27e4a6d8272 0xe14378899e9f3f) (w 0x26ac42b89e6933f 0x27ec48d85f70be2 0x2554180891a9f43 0x3e9617d891a9f47))) (q (q (w 0x306c48d4fa79272 0x3d8450a4fa993e2 0x100442b808b13ce 0x12a425789ab1096) (w 0x27ec30f891b092e 0x205c50b88031f52 0x27c44e686bb1022 0x3e8460e891a942b)) (q (w 0x279c2fa8f9c9ec3 0x1bbc63e4f619ec2 0x280a7d0c9f11f3b 0xbec49c8b9b0d3e) (w 0x82c2dc4fa98c3a 0xdb46ff88990f42 0x36dc37286db1176 0xac1148b9b1406)))) (q (q (q (w 0x3ea44f3872d0b96 0x246c24b82bf1096 0x3e844fd861f1862 0x1e7450b8a1f1006) (w 0x1aec40d8811102e 0x3e8c4b78a1513b6 0x3d844aa825d0c3a 0x27344aa87610d6e)) (q (w 0x1a844de402b93e2 0x5445cd80f51406 0x206c4088747143e 0x3e9c0eb861d0d76) (w 0x22ec4398fa312de 0x3d8408b81450272 0x9764aa89cd13e2 0x255448d824105ed))) (q (q (w 0x294c21d84e48d6f 0x1cd407a88110692 0x30044de86bb1b8e 0x12a430f443b93b6) (w 0x200c60d861f93f6 0x75c21d86bb102e 0xc044b78a8f10e6 0xe5c45d836d1236)) (q (w 0x26aa21dc9550d6e 0x3e9449c843b197e 0x27344aa8f6104ba 0xae01587b513e2) (w 0x255412ec3091235 0x1b6a015c02b13fe 0x204c35d443b85e6 0x1cb640a871a8d6f))))))) (q (q (q (q (q (q (w 0x255412e86ab13fd 0x141c27e402b8056 0x24e45cd896e84bb 0x196632c85d88f43) (w 0x16923dac0f502a1 0xdd446248138b22 0x2462318090902b 0x22b2231c1f10b4d)) (q (w 0x212e1a98bbd044a 0x5ea439c6e519f9 0x6cc06e83330312 0xa2c06d803c8667) (w 0x10a41df82650522 0x13f46cf86470846 0x6cc19986d30d3e 0xa4627f80db81ba))) (q (q (w 0x6d436d48999bba 0x6d62b085b70a7e 0x19ea456c1891bb9 0x274415f85f10d6e) (w 0x14fc13182911392 0x1b4c34f86250c8e 0x16dc2238215115a 0x132c00081b5092e)) (q (w 0xe742b085b3099a 0x36c135817a915b 0x377406dc4ff01ba 0x16cc26581b5088e) (w 0x22ee2b085b7040e 0x1abc4a683071225 0x22b645688bb0002 0x16dc2cd88bb0421)))) (q (q (q (w 0xeb436d42118ac2 0xae43888340875b 0x55c33d804300d2 0x1d1c38f88031ae2) (w 0x33c35d881b102e 0x27242f8826502f6 0x1a7c31286470a7e 0x260445984470da6)) (q (w 0x24c444889d1139a 0x83458d83ad0d46 0x72c4b3886b0d46 0x15842d984970b6e) (w 0x16da15cc001036a 0x36e2d984cb01b6 0x36c10688d30521 0x22b410882b91bba))) (q (q (w 0x40da85b7088e 0x36e2b085b30996 0x16cc26686ab1091 0x133406d88431e72) (w 0x36e00085610b66 0x83c26b8c7d1cbd 0x112c2d985b70423 0xa4606d84470ac2)) (q (w 0x31f415cc6ab1395 0x112c10784d70522 0x15842db85b3088e 0x9b2107c0db0002) (w 0x103c2ed8cbb043e 0x13fc27e8d9f0292 0x1b4c31e86850cfe 0x112c6ee81790312))))) (q (q (q (q (w 0x2acc0da85b30b6e 0x20cc36b41898ac2 0x8540c4800111ca 0x83c06d81b50b6e) (w 0xa462b085b309a2 0x3740a4830110b5 0x21ac6ee84ff1b3e 0x83c1488001036a)) (q (w 0x19fc17a85da8683 0xccc0a486d30d0a 0x397c27f8d9f01ba 0x6d42d9844b1bba) (w 0x2d5217ac5610b6e 0x268c03685f5078e 0xd0417a88431392 0xa44351820d1d42))) (q (q (w 0x16dc0e5869f09a2 0x42b085b3092e 0x2802148c0db041e 0x24c21a0cdc704e2) (w 0x19c385834105f6 0x1c7c0ab8c3f00d6 0x206c489879d0e8e 0x17dc6ec80ef18c2)) (q (w 0x27344e889a31122 0x259c459886b1302 0x1a7c32343418002 0xccc0bd86d304ca) (w 0xd046ee84ff01ba 0xa4426b82130416 0x111c22580db041e 0x15842db81cb0b66)))) (q (q (q (w 0xbd432340db836a 0x5ec36982650d3e 0x111c27f80dd0666 0x37740da85610b6e) (w 0x82c0c484d6841f 0x16dc223844b041e 0x274a0c4c5610b66 0x36c00081890d2e)) (q (w 0x23fc44c89d2841f 0x111c10784cb0d2e 0x42b085b30b6e 0x2b1c4e9420f81b6) (w 0xbd60ad84fe8523 0x406d820f0522 0x62206dc5610b6e 0x16cc223844b0422))) (q (q (w 0x26d20c4c5610b6e 0x36c350820f8d5a 0x1ab44b341898312 0x36c0c48a7e8423) (w 0xccc27f820e8313 0x1a8453f853f0b6e 0x26d2148c0db0ac2 0x5ec35680dd09fe)) (q (w 0x202474386da8667 0x8344b282bf0cf6 0x189432382650666 0x14fc4bf82910da6) (w 0x21044e0869f14fe 0x62426584cd0d42 0x72c24b81b501b6 0x158422385b70b66)))))) (q (q (q (q (q (w 0x554675841e81b7 0x206c40c87470f62 0x46408f87128313 0x2d406141b58882) (w 0x318418089128523 0xd06357894a8667 0x1b4a1d6ca970e35 0x134631e836386c6)) (q (w 0x2392323cf4313a5 0xc04490467f8d5a 0x20ce1e385c88d0b 0x44894899942e) (w 0x22ee2878c4a915b 0x24424edcb5f121d 0x46e848ad915a 0xc6c6a749e7939e))) (q (q (w 0x256a4f8cc03120e 0xc5c4f849fb82d2 0x2856002814893e3 0x1b6c245868109a5) (w 0x842754a8f8dbe 0x1f9c3a380f302ae 0x2d5a563c7dd14a6 0x101c2ec4b1b8ace)) (q (w 0x4fc1de4b558cc2 0xd545194c31828e 0x55400e81509467 0x358c642876c803b) (w 0x3746355896c9977 0x27626eec6ab126d 0x93c17b4e878d56 0x30221c6c38d028a)))) (q (q (q (w 0x13f202fc9fd00be 0xc643dd49fd877e 0x3d8618e87ba9e87 0x3e862a586a90fb1) (w 0xf5e5d583d71a81 0x3e8e4a680011295 0x18de3b987f70c6d 0x19c23fbc4ab15bd)) (q (w 0xd24171464f8c9e 0x100410f85dc95bf 0x1ab44984fa591ca 0x3ea62b184509f4f) (w 0x3c00480131ec1 0x3eae1a483a29ec3 0x2162588c6271621 0x1eea7b0c8ff1ec2))) (q (q (w 0x3eb600780090026 0x3ea27d7c6af1019 0x342c4634fa98ae6 0x12a4712841f0566) (w 0x20643d8821f043a 0x115a685c8171006 0x77c39a445788ba 0x3ec61a7873488bb)) (q (w 0x3eba7d9c5ff11d9 0x4c4638fb5860e 0x1eea7dbc00f0012 0xdd45824fb98c12) (w 0x219607488649f77 0x3d8642c8fb71ec1 0x14127dbc40f04b9 0x12242074fbd881e))))) (q (q (q (q (w 0x15ac25984509f7f 0x1bcc2db85bb0abe 0x16862c885a09f83 0x38927e1c6b3101d) (w 0x1a7c4814ef59dea 0x193436f4fc58d8a 0x16627e4c36d1f8f 0x23d446b8a8306e2)) (q (w 0x342c5a48fb29f97 0x3f2c23b84810cca 0x199c35086df11c2 0x7bc390853904ce) (w 0x231c1b688190f62 0x118471282b7057a 0x1aec40b88030ce2 0x3d847b584a90bee))) (q (q (w 0x1a944764d0b8d5a 0x240c2a586270fb2 0x12a47e486711a16 0x1aec40b88031ed6) (w 0x244cd85f71ec2 0x2a0a685c00f0026 0x3aac2a786c518be 0x7bc39a88f511ae)) (q (w 0xaf440b88030a72 0x206c3ce8e63056e 0x232a62fcf610d76 0x1ecc74d8eab8d46) (w 0x23827d9c8f511ae 0x3f1435087bd1692 0x4c24284810ce2 0x3f16254800f0012)))) (q (q (q (w 0x15247e4c6a10fb1 0x317c4818fc51f66 0x1ec44018e63056e 0x206440b85390f3a) (w 0x1aec3908f6b1036 0x2400985f70e6a 0x3d840f784a9001e 0x3ece18487ba98bf)) (q (w 0x3eca7e2c6b3101a 0x3f2e00780090026 0x3f3662f869711fd 0x2400983130f75) (w 0x3a447e7c8cb001e 0x23fc7b087e70f3a 0x3f467e6890318be 0x1f6462f869b11fd))) (q (q (w 0x7bc7e88b090a96 0x247e689031ec2 0x3f3a62fc00f0026 0x23843708903164e) (w 0x342c1b68f610d36 0xc043dd4c5f98be 0x3c00480131a17 0x4c4068c5f11a6)) (q (w 0x3f36357800f0012 0x234c7e8c319118d 0x317e7e688ff18be 0x1b1a7e6c6af1335) (w 0x1ab44cd4fd38c5a 0x3aae07a8eaa9fab 0x1aac4788fb91f49 0x266c62f88dd0d5a)))))))))) (q (q (q (q (q (q (w 0x3ee600780130012 0x1b227ebc5450d8d 0x1abc76b4fd98c4a 0x304435d4ed7918e) (w 0x1eec18c8fb89823 0x3f6e00780090026 0x3f767dc869911d9 0xd443f7871f11f1)) (q (w 0x2a3447c435181e2 0x1cfc1a881569fbf 0x1f940f78fdd1fbe 0x3c400780090026) (w 0xd467dc8fcf1fb6 0x240c34c86270f79 0x3ee400780090026 0x3ee41a886971fbb))) (q (q (w 0x18147ab8fa486a3 0x3f2e7e58fb89fc3 0x1d1c6158b9104b1 0xdbc415876d0566) (w 0x1b244258b1306e6 0x235c10f821d19c2 0x1854189882311ea 0x3f744818351118e)) (q (w 0x23747dc86990f7a 0x7bc7e5880d18be 0x3c0048fdb0fca 0xd247e7421d8026) (w 0x1f947dc8903043a 0x3c00480131fb6 0x317c7f088dc843b 0x4c10e8fc31f72)))) (q (q (q (w 0x3ee210ec00f0012 0x2410e880d1f66 0x8767b08013001e 0x203435a8fa51f85) (w 0x3c00480130612 0x23747dc821d0bc6 0x2400987bb18be 0x8042dd421d801e)) (q (w 0x13fc27e81491f7e 0x2c840db8d2686a3 0x13fc41182f30292 0x1a6c34e88e10db6) (w 0x1f9434b86eb1206 0x52c00780090026 0x23a42888fd11ec2 0x119c2db484b843a))) (q (q (w 0x3eb41848f7e91af 0x24009884b11ca 0x1acc406484b801e 0x23d618687ba91cb) (w 0x3eda5c8c55f0b6d 0x212c7ea4c5f8896 0x349e00780130012 0x35aa7d6c62717b9)) (q (w 0xdb417b4fb3828a 0xafc0f583aa9f6f 0x244258fcc9f73 0x20327e1c00f0026) (w 0x231c7e18fcb85f6 0x3f0e00780090026 0x231a7e7cfaf1335 0x17dc47888dd1b62))))) (q (q (q (q (w 0x212c4cd821f0bd6 0x87e00780130012 0x11427e0c51b1f81 0x266a7e8c56b0abe) (w 0x4c004884b1dae 0x1aac4074ed7801e 0xea415f882c9fb7 0x4b41b681cb0416)) (q (w 0xd1c4818881117a 0x1c7c17183390692 0x1aec08a881b0f3a 0x1f947b0814b01ea) (w 0x212c4cd88e11dae 0x202c10f8fc31046 0x3c00980091a4e 0x31b276bc21d11d2))) (q (q (w 0x15bc10585b5099a 0x20b407080ed1102 0x1e7438f8fb905c6 0x141c10f86bb1036) (w 0x266c7b0821d11d2 0x9ac131836b1096 0x1a8448187e50692 0x208c693880b1dae)) (q (w 0x4c004800f1f86 0x19945b98148843f 0x3f0466988bb0402 0x3004133800f0026) (w 0x123c5b942638de6 0x99e379840f06a2 0x228c1068d71002d 0x101c7e88a410b6e)))) (q (q (q (w 0x376440d874704ce 0x199c0a582630faa 0x9742838fc31046 0x202c76b8c01022e) (w 0x24425899b1a4e 0x87c379800f0026 0x5e7b0821d11d2 0x70210ec4cd1ce9)) (q (w 0x144427e421f828a 0x99e0a28fae84c7 0x228c00b83bf0a0a 0x266c289881d03ae) (w 0x13f400b83bf04c6 0x1412135c017077e 0x4c41a8c017077e 0x38a40f781df1bb6))) (q (q (w 0x1114224844f04d6 0x1412135c4f3002e 0xd343d741318262 0x1fec7e5884b9f0e) (w 0x208c3dc836d117a 0x1c443dd879d01ea 0x206c3a3815500ce 0x304407380f31bb2)) (q (w 0x1f542fb8505022e 0x9ac131899b1f3e 0x1f644fe8513103a 0xedc00b83bf04ba) (w 0x4b419f87fa9103 0xaf415b83390eda 0x82c44083a9074a 0x1b4033882d0e16)))))) (q (q (q (q (w 0x3ad43ce874702aa 0x3bc07380f31036 0x20746088dd901c2 0x266c3ec85130bee) (w 0x9744fe81170faa 0x1ee42828f9f04c6 0x11241df844f076e 0x20b61358017088a)) (q (w 0x104c35c853509f9 0x240e34b883e9103 0x137c1df814b1102 0x113c2228449105a) (w 0x4e47d74b73802e 0xc744cd85051a4f 0x207275ac017077e 0x2dce3dd8eb516e6))) (q (q (w 0x1ed43578fcb1045 0x3ad635d881b0e8e 0x3ad476bc1170a09 0x266c27e8517103a) (w 0xefc5b98d430d2e 0x1114224826b0f76 0x2dce7e48017089e 0x17dc2f583c91f5d)) (q (w 0x2dcc4818017077e 0x113c22284490f76 0x1a944f44903802e 0x112422786bb0be2) (w 0x14125b9c017088a 0x3ad600b83bf0272 0x2dca7e0c2fb0f75 0x3a443ec8797155a)))) (q (q (q (w 0x38a448187fb164e 0x113c2228449105a 0x3f044114b73802e 0x3ebc75a881d16e6) (w 0x2dcc34e883e96e7 0x5c222844f0892 0x207459387d89f5f 0x13f428cc5190a16)) (q (w 0x38a41df8faf1046 0x20fc48187fb105a 0x1114227844916e6 0x39c7af4903802e) (w 0x1d1c3d78d7302aa 0x2c2456387e711a2 0x145428587d50fb2 0x38a413583b70f72))) (q (w 0x113c2228449105a 0x4d440e89fd022e 0x228c00b83bf0a0a 0x3e847e6890306ea) (w 0x1114224882d1c52 0x5b9c017089e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335409),(14,1261025489527685125),(18,1315106069726666765),(21,7181353014),(40,1121523315305422983),(43,113260906135695),(47,132506655170695),(48,59847953106111429574983815),(58,8523301086194899755143),(71,8117414157133615890445),(72,9887945740058032709636),(88,6862963503626974257287),(89,761166618121920597),(104,86441664369572614550757395),(107,11806425149670160703520),(109,1153060607929049304),(125,207993875794555023565875363844),(126,8117288055794293743763),(130,7859209291242790887558),(136,1531292598890307652),(137,6641530511650326749316),(150,9335065914578023194772),(152,7932991748542825152542),(178,2150128559605231334346751075393563),(179,41210733388109899868707539066578862216),(180,136354877866039),(196,933471773221264109028178599944),(203,41210530509533317509903960959219826808),(218,2150158270771006118226982751887364),(220,557121078272726585324201902213),(223,57430433512784046031290513),(224,453138044166158352911577563281),(233,711654512695975969),(243,9445818456958303469725),(263,117661972242516),(264,117660630065216),(267,15089819494550180372486),(268,548888),(269,138554573168781),(270,8302025743298309914769),(271,532369531595370519958687817873),(275,881497936615941439803562860549),(276,1315079681447600132),(277,1315106069726666756),(281,8707908163811694452869),(282,98967322140813),(283,4706083583113257583045430704406660),(285,32040297616812779986280454),(290,1071984270166646959),(292,819750800968704134),(293,1035927981531652230),(294,855784545857085590),(301,762601289780547599211818008582),(302,123709488275654),(303,32038858770779428822024222),(305,136904298913990),(307,64985629549025574853312633),(309,64985149857110766748442657),(310,102266259734690),(312,96725429056282854917668884),(313,1711436584655921197),(317,1878069770264682541),(324,186922681524277),(326,118761685573767),(328,4178612185840249384178319526789254),(331,1396146124343336982),(333,86441664311034065799340054),(337,860289795288826018),(338,1071984270166712495),(340,8560329690579020873862),(348,126458199482454),(349,11806208974138261053457),(360,869296994543485073),(361,9335137996366081958050),(372,9335137992517052768401),(378,118761685524633),(382,10268098612),(409,117660697174102),(414,14905446628856040898589),(416,116560447348820),(421,1026935627428962436),(424,7932775571912555266161),(427,307041168638452088749129302044),(428,869298643609600157),(429,1139537712271302818),(430,851279847053607069),(431,1139514621251829917),(433,9445872506202152771757),(434,1139540462862344349),(447,869299742987010207),(448,106115691282594),(454,64986515109848999223640223),(457,17181565127),(467,2535581005434108737882547497992209),(470,1391667815899537428),(475,80273342496835),(477,544997683828957251),(478,887298196832829572),(479,896305396087570564),(481,15089819494548301324294),(484,490279570148915054280358805576),(487,8523328117690885988497),(488,7708117872316008457067274237943812),(489,11953940561512800755716),(491,8855360501617366343785),(497,8449599696438547349637),(498,1026937276964864197),(499,954875284611965060),(500,1026932878649892996),(501,574473094970082798742581878982),(505,8486403092793753395252),(506,3468379739159299039239),(508,12027736550504854511622),(516,118211392749703),(518,13577744987886713684072),(519,1035941177416278150),(520,77380144799410672119685280),(540,12839492374438441771036),(541,17181368471),(542,12138466567739165966416),(543,1387177408666705956),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,9298244508218461790415),(551,986377388634980484),(552,119860593524899),(555,12101532537847171063878),(558,36573843402994766265679903),(559,229256563695693),(561,12986944728737795022865),(600,277323052425788736680382013444),(602,139104864895076),(616,9445872508950931841197),(621,1080987069898621072),(622,1117003217701371920),(628,3394583752918306299924),(634,10330568530181138620436),(635,9335169517714511872120),(652,41376623184047846586064399107214549045),(657,990909029500002437),(658,977398225181523992),(660,8892344063958369771673),(663,10330469431197724491796),(680,12986944719391476154397),(684,2150173130585465956269840052797468),(685,11363649248705133256724),(690,9335047913926496256052),(699,136901277696052),(704,1135030266232471708),(707,23690420328),(715,262472306053458110236139733022),(716,262472003637517751443241058334),(720,12986944727638283509791),(758,1080990367829262441),(780,614090803816425121863823589542),(781,130854166036642),(783,13577884560991651110985),(784,1135037413527748780),(785,8449599696438547423365),(792,14020088501504192389180),(793,207994783005536658841307095046),(794,13429734148748914294828),(795,307042076882518952194490089516),(802,1135039063399366828),(803,139104865665144),(804,9150666049822886010953),(805,126456656355462),(807,500914421643819640010504582637496452988972),(808,33551602663459632861003820),(810,1648378493358686254),(812,1085495069048955078),(818,1080995317645164718),(831,14362632313),(834,136352395354232),(837,633901471333153050184327495884),(839,8892393620047616409769),(859,24764162152),(864,1121527164670107745),(880,16980582590),(883,141304223498304),(898,1751936540138848260),(899,1040437078246555702),(900,1769950938648330244),(901,1787965337157812228),(902,15089945617330784911409),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,66498779238544706425299091),(907,62870636653085369849487502),(908,842261101920100502),(909,1531279404348022804),(910,3514653),(911,3547445),(912,4464621025928227135520),(913,21763099804354644795244548),(915,3318025),(916,15089760920264280948740),(918,32644834507272615811907604),(919,3186959),(920,3481873),(921,3547409),(922,4464580475937247166496),(923,10330559504839539302405),(925,212945636025492529259076435972),(928,3449113),(930,3514649),(931,3547417),(934,3318043),(935,111225344855152483302383633),(936,27807507699133690547486740),(937,139104864895060),(938,3547421),(939,3383583),(940,3547423),(942,3219749),(943,3252517),(945,263407994123715282749315435502526718220154641978753055),(946,12101532538946816909380),(947,30830043577577798159613956),(948,14352044320389790793794),(949,13134590744420476887108),(950,1783483730447679532),(951,14794766178158820032578),(952,1819512527466643500),(953,1842030525603495980),(955,18610672720312785016853349397329739785),(956,3568467720956407339791542307979041972538581052),(957,229252201357332),(958,1391681011582509109),(960,207261498900500),(961,3383607),(963,3547447),(964,6641476425017444212745),(966,6973107968236325093396),(967,3350847),(968,1085491220020134095),(974,3547457),(975,3252549),(976,14020390286112150356075),(977,1787995029609562166),(978,3318085),(982,93098061459261193252405252),(983,14905446628856175190060),(984,3514697),(985,14942340130748496445506),(986,10330559516384881221654),(987,14610298737421724516418),(988,80273342496875),(989,92368775725188),(990,1026900988382969956),(991,17181843663),(992,229254349103124),(993,4612194980716792684617),(995,187470759501844),(997,29319919505397767626555414),(999,1080990367828877417),(1001,168798831488399070400004514319924462108700),(1002,900800198816596040),(1003,1950105372258115613),(1004,954843394345042004),(1005,29319845709414272392757277),(1007,13023964332519596982357),(1009,29319845686888028388589600),(1010,864771401797632064),(1012,1878060425221546052),(1013,3449189),(1014,3481957),(1018,307042076661112988414421516332),(1019,257520848090801439051752808456),(1021,1134987379439861884),(1022,8080529676185585819798),(1025,3481969),(1026,1080944183911415920),(1029,963850593599782998),(1030,819735405523927094),(1031,1035908187637710950),(1033,106389051208812818512216095),(1034,4612122903329061986333),(1038,684627416702812184),(1039,1008886589873487968),(1040,1026913082406740077),(1041,810728206269186100),(1046,68010010110873807918866497),(1048,725163654659670032),(1049,13134568226422340100169),(1050,1134992872366907445),(1055,1117012568181407864),(1061,8194885799283518799185743884771360),(1067,8523427204579471057065),(1073,111225787599526599590420497),(1074,14647097636781151133702),(1081,1139542662556950734),(1082,13577312602189103489072),(1087,1878069770868924493),(1088,67707778953242911745974345),(1093,1441187618040832017),(1100,15385071003414905397321),(1104,118210990121095),(1105,711649014467035166),(1110,139102583947432),(1117,123709488226505),(1118,16980385982),(1122,563003284097843229),(1124,118211795820679),(1126,382842804113686548),(1128,4612194975767178092576),(1130,8855247886883912065045),(1131,9445746394416732020896),(1132,309519165702374330993159118865),(1133,9150490364358582894712),(1135,123314344747336099095494722),(1137,14942159953224739758086),(1138,819735405523927143),(1139,136903627808966),(1141,7932964725840985636894),(1143,5192923328738667914020240177209492),(1145,9445872508950931800237),(1146,869294243683811460),(1147,1153027070206853278),(1148,1387164214124249093),(1150,16980492513),(1152,1085491220019675281),(1153,64985149857110766748442686),(1158,8855464075059792781364),(1166,8302030241949530955840),(1173,8855464076159304409142),(1181,8117288054694178029629),(1186,1491011),(1187,1080989268317249641),(1195,70126220906301878401376392),(1200,8412616117600708796470),(1208,6641386365669414961182),(1212,14563614787),(1213,9298240002412830990441),(1215,8855464092651978825812),(1217,1080990369707925609),(1218,11806479192865823432736),(1219,810733703222796349),(1220,13135216812939207835715),(1221,9445818456959310561487),(1222,65289853509024612403519621),(1223,8412616116501197168692),(1224,274854728760860953956114251806),(1225,9298185943824139755625),(1227,1878069771674361916),(1229,1116972980930379896),(1231,132506654875831),(1238,9335065921169186537502),(1247,1711436585125814331),(1255,981902380337037398),(1261,900812294114713609),(1262,1044962120432017543),(1267,9335034403677772824780),(1268,1026940575633997924),(1272,15101075609),(1273,13577312604388730724423),(1277,136354878374008),(1278,7969961802832651796612),(1280,14610298723676822274079),(1282,932349587209052310),(1286,11806208974138932191261),(1287,8855473083358559150134),(1288,2892057),(1289,563009333223923732),(1290,6715326495144419672197),(1291,3416421),(1292,1387155418501259289),(1293,9445854485755523760281),(1294,1265545583842869270),(1295,3416445),(1296,37783101264009320020279328),(1297,1589839395522650204),(1298,4612172460519766851616),(1299,7564052382712138514580),(1300,76473450412161358250614934),(1301,72241029379841192283472006),(1302,544759509646406076895413289100),(1303,118761685508249),(1304,1013428127551529110),(1305,1387177408263856153),(1306,1387144422915022873),(1307,1013428127148458119),(1308,10268639296),(1309,12147720312),(1310,9150310206077084893214),(1311,3121473),(1312,1013430876934512799),(1313,2531609),(1314,9298023808193998979227),(1315,10268639284),(1316,209460992057364),(1317,414377898989232148),(1318,29319919473864323226796049),(1319,64987179143083960426365063),(1320,141295566651456),(1321,3416405),(1322,194069977014340),(1323,10268180534),(1324,4295409688),(1325,227799103071321209012989624332),(1326,574474000446768720772995268740),(1327,8560329699926144901289),(1328,7084009138750291968054),(1329,1044962121573015718),(1330,5608269612853527756824),(1331,3514721),(1332,2892097),(1333,4612122914324513988628),(1334,1040449724912951449),(1335,8053587992),(1336,3449173),(1337,16980123831),(1338,8486529217774857560160),(1339,8117540287063462060180),(1340,1441256888481480736),(1341,2695449),(1342,16711122996),(1343,16979525716),(1344,16979230772),(1345,262470492037476332793191841836),(1346,1085498914319466658),(1347,7933005284632488460420),(1348,756693258352181276),(1349,8560262140434176327816),(1350,3416373),(1351,1008921229187940542),(1352,756690509506453525),(1353,9445872508949925167261),(1354,279807698323500492044639010848),(1355,2793781),(1356,382843355278901268),(1357,977391630326628438),(1358,2924885),(1359,7969952819276588228755),(1360,8855464059666629992472),(1361,105015642783906),(1362,229253879201812),(1363,2398346974700163596320),(1364,29319845709414273399390228),(1365,3514709),(1366,3449209),(1367,1139536056761712694),(1368,9445872500154570506445),(1369,120960977182867),(1370,563000534983155732),(1371,563003283292266521),(1372,196271215050812),(1373,169882935853116),(1374,4612100382582011887636),(1375,14020088508101866258492),(1376,1711436584387575837),(1377,7969952819276588228756),(1378,176475643224084),(1379,13023815693936053395461),(1380,9335137996365679403184),(1381,136892821962776),(1382,2213847997219260776468),(1383,4612100385331395133472),(1384,257515709381291294091886379016),(1385,136899398647832),(1386,1531277205324603421),(1387,711652310518341665),(1388,3449161),(1389,1265562078530797588),(1390,279805884528888644087987830792),(1391,1387177409069359124),(1392,229256563753020),(1393,194072191664188),(1394,4612122918174146920480),(1395,229256563884092),(1396,6862963503626974273679),(1397,71636566447463096423882820),(1398,37782916796576829731733536),(1399,139102919057565),(1400,37782916814591228576866364),(1401,229254349103172),(1402,563000536661000252),(1403,117659824218164),(1404,8412616123095850721344),(1405,117660629598263),(1406,136903560536150),(1407,37782658519637950900740149),(1408,8855464076159572877366),(1409,4612100385331395076128),(1410,2398355985748044546068),(1411,1531274456545533977),(1412,12987016787981905764384),(1413,100067638435892),(1414,136904701239465),(1415,4612122919274463854624),(1416,1445724207446794300),(1417,4612172442924828983328),(1418,1441249191900184608),(1419,12987016787982039638033),(1420,1531279404817883209),(1421,120410818732189),(1422,3121493),(1423,37783101282028116576018457),(1424,4612100396326712680473),(1425,563009333559468052),(1426,563000536660934676),(1427,4612122914324849532953),(1428,8855464086055177527368),(1429,8412616116498780954676),(1430,563000535318700052),(1431,58035080926042198874169369),(1432,8412616117598292582454),(1433,1441249191900200992),(1434,66497856896837421320347788),(1435,1387155418031357977),(1436,136901479956544),(1437,136904500060260),(1438,136902151143476),(1439,1080956276055875657),(1440,1116997721619628086),(1441,3579091739247865233428),(1442,3579082728199984250900),(1443,99136086640987943144570948),(1444,99136086627470547662479430),(1445,34155733486841473699938324),(1446,309519165702428384634585186336),(1447,4169401060404111065105),(1448,34156139369260889183625233),(1449,71333560125763489279221905),(1450,127558852731087),(1451,120960977199261),(1452,66497856775238581711151237),(1453,14497275927),(1454,1265547233580154912),(1455,756683907134595081),(1456,1265564827779727392),(1457,29319845686869884097691656),(1458,186930197864468),(1459,864776896871931929),(1460,154487088513044),(1461,7010483411371720622227),(1462,138555176222784),(1463,1531277205324406804),(1464,2535563671855448907461402672087084),(1465,4361166243210067186697769419546679),(1466,140749770686626),(1467,3394583733124747935764),(1468,5571331088157394542612),(1469,154487558414356),(1470,1026930677478531177),(1471,616558821707591674436558168089),(1472,34154847921514998585786385),(1473,1445673074249875476),(1474,19647332181193240051105812),(1475,1261089811427696662),(1476,14362788008),(1477,57729344125858038400942105),(1478,819741999438700567),(1479,10330415389651463487507),(1480,9445746396066469290144),(1481,14362673207),(1482,37783101264017566357487648),(1483,15973408927),(1484,10330415389651463372805),(1485,1711436585125814325),(1486,959367336615452819),(1487,15973441695),(1488,136901480054836),(1489,16711483444),(1490,16711606324),(1491,235299515310100),(1492,39881383643390443131807643919503704200),(1493,1080973873006977129),(1494,16711360564),(1495,4868332964281059952614886513688712),(1496,16980582638),(1497,68725181423645),(1498,117661971939383),(1499,186926976696405),(1500,2398355985748044578848),(1501,1711436585461653596),(1502,1711436585461260333),(1503,1071959526927032454),(1504,6715263423303387627569),(1505,123159664394295),(1506,563009331076177940),(1507,4612172453920750608409),(1508,37783101282028116039344153),(1509,120960977428637),(1510,990910679572709445),(1511,8302025743848468701344),(1512,11806479192865219412000),(1513,19647258394216945212899348),(1514,11806479192864883712025),(1515,1711436585461653564),(1516,1896074823731028036),(1517,37782916828106975731023932),(1518,4612172464368527114300),(1519,972895730502197383),(1520,5030423864941480082096185101459478),(1521,99136086640974748803276808),(1522,972895730301067411),(1523,9150553435095270719608),(1524,17181450423),(1525,102767107283366575700705300),(1526,5192920848324748566822155634442396),(1527,119989097659022580941733892),(1528,563009332753899549),(1529,9445818456959042052256),(1530,77380144799408472357863581),(1531,9445746396066468855965),(1532,2097263),(1533,881445952805698026144964837385),(1534,1391662868097171476),(1535,6678505075586893078685),(1536,123709488275606),(1537,15101075639),(1538,756690505009897493),(1539,99136086640974748669124625),(1540,132506655170726),(1541,8486529193585601749044),(1542,515043811359164435578936770705),(1543,72846082459336082153635976),(1544,4464580457792821968916),(1545,4612172453920750608413),(1546,136903627366553),(1547,1153017173662515359),(1548,9298185943824139460677),(1549,132506654793897),(1550,1085494519158726825),(1551,106389641527147772022104089),(1552,14315051745353585434628),(1553,309519165702428384634584989728),(1554,102762421323924269040902169),(1555,99136086640987943144554504),(1556,27808430103891370167140360),(1557,14647012062339038109700),(1558,123314603042287727034376258),(1559,12986944727639021322271),(1560,7932987261437885997188),(1561,968373436358566035),(1562,9150454357554480742416),(1563,1531277205324406809),(1564,1531277205727518788),(1565,106115690315806),(1566,12986944727088862855199),(1567,10330559504839942021139),(1568,27808430045344575414018068),(1569,15101075615),(1570,16980123807),(1571,515042602433362833698198765704),(1572,725166955476254736),(1573,118761685901513),(1574,16644882519),(1575,9445818456959310536905),(1576,981897982156210240),(1577,62870636594536924620849285),(1578,2515281262251981731506388558430236),(1579,139103724904623),(1580,53199119357155448965939336),(1581,12987016787981905797152),(1582,138550679928953),(1583,69521536649080877033783430),(1584,14362787961),(1585,7932996253789706584092),(1586,869283249304879120),(1587,13134644792564009181252),(1588,12987070831176964505632),(1589,15385147569556574478372),(1590,544758907139040309621623595156),(1591,5030552625516973389041000359534712),(1592,9150553421901131186296),(1593,17181368479),(1594,139104395649183),(1595,127008090284233),(1596,118211795820694),(1597,16980517102),(1598,17181843687),(1599,16980517054),(1600,208915598762076),(1601,940931148534558564588571697184),(1602,1711436584052072507),(1603,15503581343),(1604,3088665),(1605,168797668150216573936684183442075429158916),(1606,141295566585920),(1607,881519697280694527320983674912),(1608,4464580457792821952520),(1609,6641575525653079162932),(1610,132506655056073),(1611,881451090740431394915691765796),(1612,11806479192865621934111),(1613,99135754568056224505602065),(1614,462799306878925532512718438117670727499780),(1615,136353804632184),(1616,9298276032865828864190),(1617,1040449725718405270),(1618,3088713),(1619,1085494517078237350),(1620,118761685827607),(1621,4464580475937112850464),(1622,968378385771577503),(1623,16644751542),(1624,72845418376549429549342860),(1625,65894390187793823386845316),(1626,16174817439),(1627,132506722295974),(1628,132506654941350),(1629,8032775134194596109512938606673952),(1630,4219251282054889266484086431613062),(1631,127008023060630),(1632,139100301328436),(1633,9150557956289231618168),(1634,972895730502393991),(1635,136354475016279),(1636,19647332235236435579551764),(1637,132504104566946),(1638,257515709381282286892631638024),(1639,1603338648726937645),(1640,99135754586070623149301765),(1641,127008023158985),(1642,5030428807029197617490431284813844),(1643,11437274089914821238809),(1644,7969961813828573528210),(1645,16712081639),(1646,140749032407199),(1647,123159664599136),(1648,4612172442925433061408),(1649,111225787599528250737033264),(1650,8855446076609772716231),(1651,12987070831177568526368),(1652,12987070831177568362525),(1653,14428987415),(1654,29319919473846178935898120),(1655,9297978721614351212598),(1656,1878069770600489028),(1657,8276094662233603991440655548694560),(1658,70125667467947571359654023),(1659,9445746396616224661661),(1660,9445746394416597434513),(1661,1080995317645164735),(1662,140753596367054),(1663,65289669010057028514799751),(1664,1044962120431755399),(1665,62870636662092569238446220),(1666,140753663025311),(1667,53198639737299335484866695),(1668,871608923411475773052359835680),(1669,869295343195439236),(1670,12986944721041146249247),(1671,8892371093252916830377),(1672,1873515038850072596),(1673,107605171312670934074556420),(1674,12544240884268098854917),(1675,12986944728737324933137),(1676,9445746394416597770400),(1677,12215189607),(1678,12215189625),(1679,14362673273),(1680,16644374615),(1681,111225344864159682556985361),(1682,15436415063),(1683,64985408188096690338693241),(1684,238048294379556),(1685,14362673255),(1686,16644751528),(1687,99135754586077220420763656),(1688,123709487833241),(1689,940904556003774102237438550069),(1690,118761685917903),(1691,14020088508101866037301),(1692,37783101295547712826540092),(1693,309519165813126863475016474677),(1694,118761685704857),(1695,10330505479785952755729),(1696,1080989266169765993),(1697,981897982156275784),(1698,12544258903614410760212),(1699,15436415031),(1700,15436415097),(1701,229256563884124),(1702,1035937876733272169),(1703,16644374583),(1704,16644882600),(1705,8486529178192438960152),(1706,1878056576125411401),(1707,1535784654316535844),(1708,10810269458237556883522),(1709,16711688351),(1710,77380144848956865694474416),(1711,12544240884268099248148),(1712,13134590746619634556964),(1713,114859759342597481028755488),(1714,9445818456959042003104),(1715,9445818456958974894240),(1716,1531276106215890964),(1717,100616455315606),(1718,27808430103891370167156756),(1719,12986944727638283100185),(1720,10330415389101976133654),(1721,10330613566177009647636),(1722,11806208971389683367967),(1723,6715326496793754263686),(1724,9445818456959310553289),(1725,8117540287063193264261),(1726,7969961801733610045575),(1727,36573843402994766265679897),(1728,72846340934460285912645768),(1729,127558852665545),(1730,118211795476633),(1731,4462669916623847844076646281920645),(1732,207264116547652),(1733,1387155418501259293),(1734,1387177408263856148),(1735,15436030019),(1736,70126220906306276448305288),(1737,136904298913942),(1738,237502900961340),(1739,127008090284239),(1740,12986944727638753157151),(1741,9445746396615688069277),(1742,9445746394416664535185),(1743,14497276039),(1744,972895730904801415),(1745,11806353092075787255839),(1746,11363757346092111798297),(1747,127008022716551),(1748,139104395583647),(1749,1013429776952729733),(1750,10330505461644010897425),(1751,1387144422915022868),(1752,1040449724912836774),(1753,11806208975238779346969),(1754,11806208974138932191257),(1755,139103321907359),(1756,77380144857966262831538351),(1757,140751515803838),(1758,8781695141207319584934),(1759,111225344864159680946511889),(1760,15975272216736261414920),(1761,72845344589573134576918664),(1762,1062977070777794597),(1763,36573843258877928318148633),(1764,11806353092076257116189),(1765,8486475169637231820934),(1766,9445872506202152755387),(1767,27918278760),(1768,126456723087424),(1769,9334917239159027605525),(1770,4612172460519766794272),(1771,17614238560735380151456110419145769004),(1772,206716307120201),(1773,981897982155882520),(1774,126455917781044),(1775,9445746396616225054921),(1776,77380587548272994267971741),(1777,1585320401457225760),(1778,12986944728737324982289),(1779,8560068465856640852101),(1780,1013428126947401881),(1781,1040457421293019305),(1782,131957436235919),(1783,1135012671898681519),(1784,7859069666459330330756),(1785,9150292209824074612856),(1786,841892317876440079152028262420),(1787,1062977070777532485),(1788,972895730301067417),(1789,981899631222128785),(1790,127558852468911),(1791,11806208975238309601309),(1792,1531292599292960788),(1793,117662039179350),(1794,262463237744553761983627837444),(1795,1747451633954234372),(1796,12986944727637813633041),(1797,136903426236500),(1798,8560329699376321839238),(1799,13577880060690827116624),(1800,136903559659574),(1801,25692072022796618007052313),(1802,11806425167262682431505),(1803,136900539498520),(1804,12987016787981436035104),(1805,339227006414595908330892869664),(1806,136349710483510),(1807,136347495350296),(1808,1071983720276615337),(1809,1319590975911280644),(1810,111225344864159682557190192),(1811,12544276920213017632788),(1812,1008926177124515936),(1813,66498890031625530464845957),(1814,9335047910074916995096),(1815,77378373754336014173970577),(1816,100065759666200),(1817,136351656902680),(1818,118761685704851),(1819,8744747577974843482260),(1820,1044962121572753543),(1821,9187455929888497270838),(1822,981897982156111924),(1823,1387155418836803613),(1824,8855464099249048592480),(1825,8302025743299115614368),(1826,981897982156128310),(1827,130857454854279),(1828,11806425149670295044141),(1829,10330316306611035054088),(1830,1135026966690889852),(1831,12986944723789992796192),(1832,4381493223491685054086858595696774),(1833,1035947774888738918),(1834,1315079681447600149),(1835,74962108724252676436459620),(1836,1035941177416278159),(1837,15089914069593136472110),(1838,8117414157133615939717),(1839,1035946675981107400),(1840,20771337592410081520240230993746149422),(1841,11806353092076257017881),(1842,1711436585126027349),(1843,972895730300870809),(1844,1035941177416278183),(1845,1878047777884643353),(1846,279807395833728110513388732462),(1847,12544240880419003080729),(1848,1085493417432424617),(1849,8302003224201131188381),(1850,8302025743298780012704),(1851,8302025743848065704081),(1852,1711436585126060123),(1853,8276094665860639745236720700375072),(1854,15089828501747556081668),(1855,1711436585125765173),(1856,119860593524904),(1857,1153054007302045855),(1858,105014904504479),(1859,126458870571104),(1860,11806479219254303899693),(1861,13577312605488242360365),(1862,6715299436706505596949),(1863,6715425574331791884309),(1864,96718677692073663508422681),(1865,15973490871),(1866,6641539518845151330325),(1867,59243416400319521383055493),(1868,14020088505352482988085),(1869,14905446628856040955950),(1870,756690507694350397),(1871,8264952076524132671509),(1872,810733705034899477),(1873,77380144848953015792959657),(1874,539804123523457941504101761078),(1875,1531279404347588613),(1876,15973343375),(1877,1139500321626857493),(1878,107599010140684363212816420),(1879,53199193144132843315757192),(1880,1531270607449260037),(1881,10330320810210796642311),(1882,64986515001748312166531185),(1883,596747854320938922644857962632),(1884,626464157218677831915835392145),(1885,17614096554156082120668585983861948447),(1886,1153047962806968454),(1887,99135754514013029111234565),(1888,117277168147375130568499204),(1889,9445818456959310487712),(1890,8412417925680926089244),(1891,126454038732824),(1892,9335133465271281197110),(1893,9150409306713055330424),(1894,126455917502516),(1895,9150287705672744869909),(1896,1035908187637710935),(1897,5111761501465224958596606862622853),(1898,279807698175895012607363776544),(1899,14430027799),(1900,72544367756477362286616730),(1901,56825896815999337094086789),(1902,11342110772),(1903,1085495069048692902),(1904,9150598491985956544632),(1905,837766848812695697),(1906,9150598490336890331256),(1907,8855473082259047522356),(1908,16644489303),(1909,139103724904655),(1910,9335065932723052347456),(1911,3023169),(1912,15436529751),(1913,1013431426018943123),(1914,2292184663456931848695686485114912),(1915,13577312604388730724400),(1916,1531270603892400133),(1917,34154847921516098097430545),(1918,8597119579990615269518),(1919,5679631816447748581184259464830998),(1920,11806425149670294937632),(1921,9335128966624020021405),(1922,279805883643345844957060694033),(1923,9335065932723052249140),(1924,136351656640599),(1925,1121524411662123080),(1926,10330505457795518857223),(1927,136352327458880),(1928,8855473087759223349398),(1929,1062975419631083653),(1930,126458870366295),(1931,125732454658992389506015302),(1932,1121528813467541664),(1933,1535774206540029981),(1934,1135044006637437015),(1935,9335137972723360481437),(1936,12987016787981905371153),(1937,1139537160501665897),(1938,2150098845719631791801134055735300),(1939,633901772789696058665725083805),(1940,1035953272043544681),(1941,1153057856330596382),(1942,26296350424615404213313556),(1943,1878047778220187677),(1944,1135044006637436952),(1945,4169401061503622692881),(1946,1000352269977598010409617891360),(1947,2398355985748044677140),(1948,127008694264009),(1949,118211795673241),(1950,139104395993295),(1951,132506722295971),(1952,10330505479785952739345),(1953,1121502419886325892),(1954,8302025743848468381841),(1955,1589788262325731348),(1956,29319661219429147404869652),(1957,8117540287062857785477),(1958,66498779238544706290983045),(1959,7637807818416556523665),(1960,139100435710006),(1961,122112871452844249915441172),(1962,96717644530288697423372305),(1963,2072663),(1964,70125999545369695016329352),(1965,64381941429492603098791988),(1966,74961259836229473207877752),(1968,1335320),(1969,119687825583426245512011807),(1970,990905181410664595),(1971,16980517095),(1972,77380587593317786634698909),(1973,36574175444402937182822425),(1974,7674732831760427630725),(1975,756683909819277361),(1976,12282175540),(1977,4868335444392969322969178897121424),(1978,1076480171736342663),(1979,990910679573102613),(1980,2213847997219529236502),(1981,131953610137712),(1982,9150485859658302169097),(1983,819735405523927127),(1984,4219246330294658328979492876386436),(1985,864796144030818462),(1986,7342659913237203697799),(1987,1000352269977598010409483690016),(1988,123615100264518088329838596),(1989,15089733919008555704326),(1990,8855337975369738035254),(1991,8855473066865884733464),(1992,8855473069064907989020),(1993,8486403092796035375156),(1994,1026930677142986857),(1995,33853833920188962826453008),(1996,15385147562959034818633),(1997,343040685466027991641699281211697637982344),(1998,16175128801),(1999,123709488177350),(2000,54709280390386419569008733),(2001,1139528367697477686),(2002,1044962120633180246),(2003,117659824758836),(2004,1013431426018992285),(2005,11806479192865823432752),(2006,4612194982366663966780),(2008,37783396443433098956505117),(2009,118209782268063),(2010,6235688627930158628985),(2011,100616455241791),(2012,11806425149670160539665),(2013,19647258425753687946420244),(2014,8486470661089399062662),(2015,1035942826683719814),(2018,1121476580557750375),(2019,1556591),(2022,1116972980930379831),(2023,1116992772945002628),(2024,1013431426489106595),(2025,1711436585461579853),(2026,1116972980930379863),(2027,1711436585126076507),(2028,208923115102268),(2029,1035908187637710969),(2031,1878056573507633157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc3fd86e11f99 0x33ca5b9c90306da 0x3f4c1e94cf3987a 0x288c52a8ac7143e) (w 0x1dcc3cf8cf30fba 0x228c1b883771402 0x3e844688351028a 0x207448183b70f72)) (q (w 0x2dcc4068eb51102 0x113c22284491c52 0x5c1df826b105a 0xbfc4cd86a90fb2) (w 0x2dcc40686a30ff6 0xede00b89fc86a3 0xedc28c87030db5 0x11241ce882d1c52))) (q (q (w 0x199c00b844f088a 0xd44411890306da 0x3d460843b78d86 0x1ef43ec85f107a7) (w 0x1b844cd869f0d42 0x1fec481836d04d6 0x45c1a88823076e 0x9ae00b83bf0a0a)) (q (w 0x3ad440683750261 0x240c00b84f3077e 0x4c4135881c8263 0x9ae3038a5c8263) (w 0xd4607380f30e21 0x31421dbc1d90f69 0x113c22481311e86 0x203228cc017088a)))) (q (q (q (w 0x1eec40789e91bd6 0x1aec2f585f10d5e 0x113c2228449077e 0x23d4411479f802e) (w 0x1a943ec87b50f73 0x113c224813118a2 0xefc2828117088a 0x20b640d8747002e)) (q (w 0x20b40ec82671145 0xefc28285191336 0x349c6ed482d802e 0x11142278449105a) (w 0xefc28285191336 0x342c0a4482d802e 0x310c4514881833e 0x20b471485131102))) (q (q (w 0x113c224813118a2 0xefc27e8505088a 0x31140a4482d802e 0x226431387fb1806) (w 0x3e7c28387d50fb2 0x113c224813118a2 0xefc27e8505088a 0x14644cd85f1002e)) (q (w 0x311453981489103 0x99c74981489133 0x200c25486710c9a 0x14644cd85f1102e) (w 0x189c40888811c52 0xefc28288990ff6 0x113c224813118a2 0x20b43de8017088a))))) (q (q (q (q (w 0x1b3c16f87b884cf 0x1f642a58c6b1426 0x189c1338d430a12 0x220471488990ff6) (w 0x113c224813118a2 0xefc27e8505088a 0x17c44088a1f002e 0x14644cd882d0f7a)) (q (w 0xefc27e850502ba 0x14644cd879f002e 0x99e30282a882bb 0x10b4219808b09b1) (w 0x57435889ce8a33 0x5c2228449089e 0x1e7c1e48f7e8f3f 0x113c0ae89cf077e))) (q (q (w 0x1eec00b84450892 0x273c1358f7e8793 0x113c222844902ba 0x5744e78ed1002e) (w 0x5c22784450892 0x3e6478b426b8f76 0x9ac7ea479f8952 0x1124222815d139e)) (q (w 0x55a0aec017089e 0x2b32135c1550c66 0x24fc1a4863381ea 0x270c0008a0b0d4e) (w 0x25d40eb81230d4a 0x1ef635289c28f73 0x36a3dcc7b913a5 0x1bac67b47d98dca)))) (q (q (q (w 0x149c37585b6905b 0x226607a8f2c9103 0x16a2451c29906f9 0x240e25088f58a9e) (w 0x3d2a32cc4070cb1 0x1234061403b8076 0x27a610489cf819a 0x1f2a52ec3491771)) (q (w 0x1fba5b9c58d0932 0x1fbe3138d611a52 0x2ee6313882b1d31 0x552628cd4b1021) (w 0xaa2024c0670092 0x159c0054cf39a02 0x157c0054d018af2 0x104201dc03b0ad6))) (q (q (w 0x7cc07e4d0b8ad6 0x654522819c81fb 0xd3c0f283aa948b 0x1f4e24d87d283cb) (w 0x349e25c86fb0b65 0x12d23ebc7d70fcd 0x10ec27f4d298d2e 0x110c22585829a97)) (q (w 0x32cc1fd800a8b07 0x131c25d8e3c9967 0x111c2b98d869ac3 0x38a608381609b0f) (w 0x2412157c2af0169 0x11342074e939dba 0x1afc27e8c7d1b3e 0x3ad635989368d7f)))))) (q (q (q (q (q (w 0x31e2768c3091249 0xc7442e4f17828a 0x12ac5b08f409e5b 0x50c09e89fc96c3) (w 0x131471e4f4389fe 0x4fc41144b98972 0x15cc71e4f4b828e 0x82c2db856319f2)) (q (w 0x3dfe75a89249ebf 0x155c3668b1d1849 0x20e47af8885130e 0x189c34d892f11b2) (w 0x2eb442e8a7d126a 0x1afa58ec699124e 0x24f453e86c30d32 0x2cf458ec413163a))) (q (q (w 0x12b40ea8ccc9ebf 0x24c418c8b1c9f43 0x3ebe37589051dba 0x13f41fd840119f9) (w 0x30027e0c50f0dd6 0x152c3e14fc3828a 0x3f2e2f285c89f93 0x2cf449f4fcd8c4e)) (q (w 0x3e643ee8b08967b 0x3f5624e85989fa7 0x302a7eec6af1249 0x302e352898f19a6) (w 0xaba7f0c1450a09 0xdc40d442af8926 0x3f8e033870a8927 0x132c7734fe580d6)))) (q (q (q (w 0x17dc49e4ee79f26 0x1a941f44f93925a 0x10ae27884650856 0x16a27f3c0871209) (w 0x1b4436b45878b0e 0x143427e46d18916 0x229c28b8e669fd3 0x7760f681dd10ba)) (q (w 0x1f745298b191981 0xc0c49381e90b52 0x13fc2828427125a 0x125c35789250272) (w 0x15a44428fa70a82 0x159449784671c7a 0x2c663688f071266 0x2d12660cd3d1fb9))) (q (q (w 0x2c6442e8ea103c6 0x15a44978933110a 0x1b4471e85651e0e 0x15962338541092e) (w 0x1b460a281f70385 0x13fc28284270a69 0x9b455183369633 0x37f419c86250466)) (q (w 0x24d41e086cb0d8e 0x1f743ef8a55143e 0x229c22781d90b52 0x2c640a38145027e) (w 0x1abc49b8931124a 0x232c42e86ab0d5a 0x178c35c8541092e 0x14f449789331282))))) (q (q (q (q (w 0x8ce2b284670afe 0x134c4c78c1d1209 0x24dc498892514da 0xcde35586ad0d5e) (w 0x8ca3efc5171a79 0x119c2bf844b066e 0x3e7449e42338aca 0x3e9c79c892d0bee)) (q (w 0x3e9a119c2331dce 0x229a119c2331816 0x24d219bc7cb0b1e 0xc9431286271e26) (w 0xe2c36f864d0ce2 0xf2440b8803092e 0x3f8409e81430d76 0x141420989410d72))) (q (q (w 0x159420084fd0a2e 0x8cc49e86ad1262 0x7640f788a7124e 0x13f428b885d0b0e) (w 0x24c479c84011266 0x8cc2a084970d5a 0x25403e89e88793 0x2414224892705aa)) (q (w 0x288c0a1813d183e 0x15fc35289350a0a 0x339426d844b0b06 0x1504465893309a6) (w 0x24f42b2894108ce 0x3f7226dc3c9125a 0x136c2d584ff028a 0x24d226dcfa710ba)))) (q (q (q (w 0x15fc51185838d4a 0x134c0ec844b0b52 0x119c2a084971266 0x21742b28941127a) (w 0x288e26d88a70792 0x288c2d58d971f4d 0x13fc08b8c1094ab 0x3a8435681cd1262)) (q (w 0x157c2b1892f110a 0x288c2d58a551c7a 0x119c42e84db114e 0x330449844db8466) (w 0x288e2d584db0d5a 0x24c252aca1f1775 0x112c2bf86ad1fd2 0xf245118ce509a6))) (q (q (w 0xf262b284db08ce 0x136e1e485ad18f9 0x288e49381ef0b0d 0x288c536c6f118f9) (w 0xa42511ccc110ba 0xe5428280990816 0x249409c8b971546 0x195c54786890d5e)) (q (w 0x14d47f3820318fa 0x125c46584d51446 0xf2411986b90a82 0x15fc22585811266) (w 0xa462b2846709b6 0x100441c81dd0b0d 0x150424b8291099e 0x136c49983c90466))))))) (q (q (q (q (q (q (w 0x21742868cc083bb 0xa462b3888503c6 0x20e442e81ed0b0d 0x125c24484bd1fd2) (w 0x136c49982330a82 0x161a1cac3c903ba 0x7741ca8e3d0522 0x8cc2338541092e)) (q (w 0x7767d384db1266 0x3772119ced90dbd 0x3a8459241dd83ba 0xe565928a7c8523) (w 0x24f449a83a71071 0x150478c8699099a 0xdb453e89870b5e 0x22140f085ad0db6))) (q (q (w 0x217459e89270ac6 0xe9e0ee893f175a 0x24bc4c38ea10729 0x29f42a0855f0ac6) (w 0x24cc5d68b3d124e 0x24921cac1dd127e 0x48c09488a7072e 0x24b41b68efb0793)) (q (w 0x12cc6dd893d1072 0xe5471e84b91ac2 0x16b459e892708ce 0x24fc4998bad10ba) (w 0xe9c496439583ba 0x24c469a8e3d1f5e 0x119c49985ab072a 0x24921cac1dd127e)))) (q (q (q (w 0x24dc1d3cba10d66 0x77426ac93f0802 0x336c7df44db89fa 0x367c27e84db09a6) (w 0x112c1ca859b08ce 0xcda26dc1dd127e 0x2494565839703de 0xf2442e43378d6a)) (q (w 0x160419b81171ca2 0x136421480510d36 0x125c4658cdb09a6 0x1b0c59e892708ce) (w 0x166c0ee893f14fa 0x1dca1e4c3ed072a 0xea46428d63056a 0x1e7450f887f0882))) (q (q (w 0x112c1e48ecc8853 0xf2626d89310db6 0x249413381291e59 0x181402885dd05e2) (w 0x336c269833704cf 0x249c23384971d9a 0x112c1ca859b167a 0x77449f83c90db6)) (q (w 0x1e1219bc4db1262 0x146417783c115e6 0x8e41788249124a 0x14430282670bba) (w 0x119c2a08cdb09a6 0x77449f83950b36 0x10a43ee426786da 0x20e40f885a90fce))))) (q (q (q (q (w 0xfcc67e83f7099e 0x24a419b8267126e 0xe542a084971272 0x14dc2258b3d124e) (w 0x1b6c36b82ad06da 0x29f41e484db1262 0x24ba133c1dd127e 0x77449f82670d36)) (q (w 0x77449f8699126a 0xab61848b0a84cf 0xe9c49f42f1920a 0x14542698cdb126e) (w 0x166c22582f11262 0x24fc1ca826708ce 0x8c0ab426783ba 0x2bda011c0690176))) (q (q (w 0x15fc71e848911ce 0x119c1ca859b04ce 0x77449f8a7d0d86 0x1a60ee893f0aee) (w 0x1ad40ee8577127d 0x112c473857e8177 0x1ba423384d319ca 0x1b0c1ca859b00d2)) (q (w 0x24c40ee893f14fa 0x100475a40698176 0x145426a84fc84cf 0x24fc05d893100d2) (w 0x1a6c49f406983ba 0x261a05dc92f0d56 0x30420eec3391e9a 0x43c42e888503c2)))) (q (q (q (w 0x77219bc0e10216 0xf045ee89870416 0x374227833709e2 0x141c6008d9f022e) (w 0x334c31384d309ae 0x302c35289350a7e 0x111c22580691196 0x2a044a08fa70cce)) (q (w 0x2ee49780bb126e 0x5fc1488f711fb9 0x229a0eec34f0aae 0x297c7d34291871a) (w 0x18243618a7d127e 0x29f449f8fdd120a 0x13346ce438d8d86 0x24fc1c68ddc872b))) (q (q (w 0x11d21c6c6c314fa 0xb6c71743a7813e 0xfce32e8c7a8793 0x16ca1fbc5fb0cb1) (w 0xdd422e44298972 0x108402283f889ab 0x7d410f44d98832 0x136e03e8c52843f)) (q (w 0x249228cc5ff1c71 0x16da2b2c6af0602 0x2cf22bbc5bb00d2 0x9ac64d45658aca) (w 0xfc49487450f62 0x15428245ab80da 0x232449645af80b2 0x189c3f487fe8cb3)))))) (q (q (q (q (q (w 0x2a0a344c5e910c6 0x1abc5234a238b16 0x13fa523c139124a 0x3d6a523ca470a1a) (w 0xb644824a5f821e 0x14fc06e844e9503 0x3002565ccb307b6 0x3f8c3db4af7822e)) (q (w 0x2c660f68dac9617 0xb2416883591669 0x13c41ea8aca8593 0x31e432c84fd14be) (w 0xb4646584130a12 0x13c22b2c5651209 0x196428483d514be 0x11fc5414659925a))) (q (q (w 0x1a3e347890488ff 0x398c1d583771cc1 0x250259ac1ef1932 0x1bbc2144b458d42) (w 0x31a214c5410a0e 0x16602980591502 0x2a0628281471fb9 0x217464d883900b2)) (q (w 0x1a6c49f8c0b148e 0x2e86675841c80b3 0x1a0c19a82a504d9 0xa9623a819b0c7e) (w 0xacc15284730d1d 0xdb46bf83a90672 0x103c32b8c7d1942 0x110c27f850509da)))) (q (q (q (w 0x1e7452f82d10d86 0x302c5a286bb1036 0x232c2a0869b127e 0x111c214893303de) (w 0x15944938a4710ba 0xabc130861a854b 0x33c0fa80b50292 0xb6406380fb019a)) (q (w 0x241403180670136 0x2c6400e81551072 0x24a4152811702a2 0x1d1c0bf844309be) (w 0x302c32c86bb1036 0x232c2a0869b127e 0x111c214893303de 0x15944938a4710ba))) (q (q (w 0x13243c48188854b 0x24cc0f782a5092e 0x196435d84470852 0x15944938a4710ba) (w 0x150434d893f1816 0x19c43818bf8854b 0x1b5a239c497098e 0x24cc38184a91c1e)) (q (w 0x82c2da463f927a 0x11cc31f85070d07 0x24f431388631072 0x1aec40b8803054a) (w 0x24fc3618c0b0cb2 0x249c5a285410d36 0xa9635289350aca 0xf0427883370225))))) (q (q (q (q (w 0x45c49e862717ba 0x24cc28384ff0852 0x302c44289870aa6 0x1a6c49f8447148e) (w 0x15944938b450a82 0x18fa239c6a5126a 0x18fe361893d0c4e 0x241416c85af018d)) (q (w 0x132402c826b00c6 0x16ac41c809b0c7e 0x1d1c3d8880303de 0x206c40c88171266) (w 0xfc6cf86bb0a0e 0x11cc0bf8659054a 0x24a45a286a5126a 0x24fc605892709be))) (q (q (w 0x21742b285410d36 0x102c6ee403f948e 0x24fc540869b127e 0x2a3c06340598d36) (w 0x52430d8aa3055e 0xf41168a4503ea 0x3ec0678823012a 0x2414031806705b2)) (q (w 0x2c6400e81551072 0x232c49481171822 0x206c3a381ef02fe 0x24b449389330d76) (w 0x2a8c126426b90ba 0x25401e822d1fba 0x19c07d80cf1046 0x55441c890500c6)))) (q (q (q (w 0x137c4948c111632 0x206c3a381ef02fe 0x24b42b289270d76 0x302c523885d05a2) (w 0x232c2a0869b127e 0x93624c8d0c81f7 0x46408f870b0f6e 0x7bc49c892901f6)) (q (w 0x249c35d881914ce 0x2174168892d0aca 0x1a6c49f8c0b148e 0x2e5c7ee40fb8a82) (w 0x229c58d8e3d091e 0x14141f68cd101f6 0x137c27784ed04d6 0x1aec40c87b1007e))) (q (q (w 0x2174168892d0aca 0x1a6c49f8c0b148e 0x15142a786c30a82 0x3aa207dc93300b2) (w 0x7d424880b5055e 0x125c16c84db018e 0x20e41f68419120a 0xfa401a8c9b005e)) (q (w 0x3ec27884fd0782 0x1ec401f805914be 0x24b449986bb1032 0x302c523885d05a2) (w 0x16fc2a0869b127e 0x3ee542861a80b3 0x1a844a080590b05 0x367c63e8c5e80b3)))))))) (q (q (q (q (q (q (q (w 0x16428384290dde 0x16d202cc54105a2 0x1d1c2838af71dfe 0x2ec4968dd91036) (w 0x24fc1688a4710ba 0x16449e85410d36 0x2ee26f8565124e 0x2d12135c2ab0169)) (q (w 0x200c35289350c7e 0x24f46ec80bb102e 0x1a6c49f8c0b00b2 0x1504168892d0aca) (w 0x18fc6478c548177 0x24e449486a5126a 0x204450b817f09be 0x205c401881914ce))) (q (q (w 0x3764390853908ee 0x7bc6058059127a 0x38f44998565124e 0xb44496803f0176) (w 0x21742a0869b127e 0x45c77f42a5948e 0x141c27f825d179e 0xfc05d8e3d054a)) (q (w 0x24b46ec881b0e8e 0x24f4523885d05a2 0x150434d893f00b2 0x24cc2a98b4480b3) (w 0x24f205dc059110a 0x10645ee8bd50cda 0xf043ce87b10dde 0x13c440d88190db6)))) (q (q (q (w 0x3ec419b86bb06da 0x3744a08823130e 0x1a9429f87d9126a 0x150434d893f1816) (w 0x217402c888503c2 0x367c2b28927148e 0xfb428384ff022e 0x3772152c0bb04ba)) (q (w 0x24fc1528e3d1b2e 0x2ec283803f0d36 0x2b2c7bb8c10854b 0x24fc60582a5125a) (w 0xfc46585410d36 0x217402c888503c2 0x9742b28927148e 0x141c27f81171b3e))) (q (q (w 0x1bac58e403f8176 0x2ee19a82a280b3 0x16cc2db820b1455 0x2b9c3ff42a58daa) (w 0xaae31385f30ce2 0xb461ed8c311945 0x361a19ac5f31b7d 0xcde1038007020e)) (q (w 0xd601a846f07cd 0x248a1f4ca530e35 0xa0415144299e62 0x276c0a942a38662) (w 0x21ac076889088df 0xf7c04b847488e7 0x46408f8f24812f 0x46408f870a89b7))))) (q (q (q (q (w 0xddc1b8870e8acb 0x16ae20289dc8b07 0x27722d7c15d1009 0x5c47d463f8816) (w 0x21e43dc88c08cb3 0x1a3e78789668cdb 0x1b5615b82bd04bd 0x14123c4c1d710f9)) (q (w 0x3d8c1d247b9827e 0xbda402cfe50756 0x2ecc44849db870a 0x27764da893113aa) (w 0x24444918bb31105 0x291e5d589209457 0x24fc5058bb31139 0x102c6964a5f9386))) (q (q (w 0x3e9c49f4a818616 0x16bc1838a80950b 0x270c00089d29503 0x1a9c34c8326951f) (w 0x17412389db1502 0x1ab44ee49db8b5e 0x19b42e88281144e 0x5f4320822f04b2)) (q (w 0xbdc6b58aa3071e 0xc0435281150d3e 0x2a044ed85ff0612 0x1a9c205805300ba) (w 0x16bc00882470cb2 0xf1c6c486ba80bb 0x157c2b58e8082fb 0xa061a48bdc848f)))) (q (q (q (w 0x1b3c14c84591505 0x358c64283ab074a 0x19b61098cf888b3 0x25ca1b1c64306c5) (w 0x231a321c9691f3a 0x23c64788f3f0c06 0xe141c086af119d 0x1a7c38d88ec93b7)) (q (w 0x3c8a46eceab11ba 0x204435d85e31e7e 0x1a8447088dd14a6 0x23ea46ec01711f6) (w 0x240200bc01711e2 0x1aac00b48e18416 0x169c2a28dd6802f 0x2a0a476cde30b46))) (q (q (w 0xd4438d48f19206 0x20fa3b0c0670ec2 0x196247dc55f0ad6 0x1a5c32349019e7e) (w 0x24613f809093bb 0x2d62513c2dd1db9 0x15d41744a818406 0x2b2e2878dde85d3)) (q (w 0x3c9a10ec1ff0439 0x17d46974af78afa 0x18de30e8636963b 0x7021c1c3830da1) (w 0xfbc5b941c183ea 0xb2610482c887df 0x2d82368c1d91e91 0x1b47d04b4583da)))))) (q (q (q (q (q (w 0x2d866408cba96b3 0x2a9235fc6eb0d7d 0x320422c4aa581ea 0x2dce0818a7688b3) (w 0x2f3e4d985ef13f1 0x179e4fc85e713dd 0x2fe64a485ef12a5 0x2b82605c5eb13f1)) (q (w 0x672570c34909c2 0x8d611a8a45050e 0x86e10d8e371489 0x3a52605cc0b1411) (w 0x1e82618cea103f2 0xd3415d461d8c3a 0x5e00b8aa28577 0xbc12c864b0db5))) (q (q (w 0x1a5426283e7000a 0xb3c31c8e71045e 0x178c7ce8d4d1e52 0x17dc504402f8dde) (w 0x1bcc6cd43e79366 0x314e00585ae8f43 0x203262fc17302de 0x1b2a640c3bf1bf2)) (q (w 0x4941e14cbb8a72 0x393a660c15702aa 0x322c6b944a18942 0x330403580671856) (w 0x152c0f787b70882 0xf2668c5490a86 0x1194522819d050e 0x199430d4ce588ce)))) (q (q (q (w 0x3ef2675c26504d2 0x298a696c00d027e 0x1b942db4a638bfa 0x358646b85ba9a5f) (w 0x361e25d84c71ca5 0x300c6c4c6af12a5 0x1b942dc4d9b92da 0x361e10585751b0e)) (q (w 0x361c22582e910e5 0x435089ba9b0f 0x13144394d9d9396 0x36b62ba84430b66) (w 0x36b47298d350b65 0x1b946ce857501b6 0xf1c552873e9b5b 0x1a7c07a89e51e82))) (q (q (w 0x21c44d486a3126e 0x143c28389bb0a26 0x361c4248dad1b3a 0x24de34b89f71b36) (w 0x37a6c3c69f1e51 0x1ff206fc177025e 0x1acc4fc417783e6 0x144427e84011b37)) (q (w 0xeb61d68a189b3b 0x27bc4e28dad81ea 0x36ee4d986990d36 0x39326ebc4071b35) (w 0x82c2db8bf70ae6 0x27bc2f98f0510a2 0x103c66d86991412 0x20d437580f51bae))))) (q (q (q (q (w 0xfb42888d9f1b76 0x2712131c9b304c6 0x2db46ce82630d36 0x103e69a85ba84c7) (w 0x13fc21d826312b9 0x10a4375851114fa 0x1bac2888d4a84c7 0x98c78e89d48877)) (q (w 0x20c71442639246 0x10b423683ea8107 0x149c375839487d7 0x20d62b78d7a872b) (w 0x36760b985630a7d 0x8ca6ddc6ad1415 0x195c360423382e6 0x36ec78e89229baf))) (q (q (w 0x377e0ec8c109b77 0x13fa6f1c6ab13f1 0x38a62898df9825e 0x16242208c2d11e9) (w 0x313a2c6ce7b0b1a 0xafc0f248f58dde 0x30863b48c2083cb 0x31a2202c40519e9)) (q (w 0x1e941e84c4f83de 0xf4622a87711506 0x11562a5803f125d 0x13c23d2cb7109c5) (w 0xd4427243df87be 0x94e1298ea299eb 0x13f434c848f0d15 0x241437d85110c22)))) (q (q (q (w 0x29f436185631c7a 0x24c428886fb0b66 0xb64751468b9d26 0x6dc7c182150c42) (w 0x1a6418486db0d7e 0x15dc3458d93120a 0x1ae459e8a7d0d86 0x3a4c4988511175a)) (q (w 0x94c6c045778df6 0x16cc129c46d08e2 0x18442bb86fb0a22 0x24b2236ce931262) (w 0x24c4288846d1ebe 0x11b648286fb1d26 0xc2429f81b31aed 0x24142db84ff1b3e))) (q (q (w 0x1bec23680690972 0x3a4c4988511175a 0x24c4288805880d3 0x16635c8b3d1d26) (w 0x24c402c8fc11259 0x24ea02cc0691d26 0x99c27e406981c2 0x11b623485d084cf)) (q (w 0x372a25cc1df1ba9 0x3c022bbc44b19b6 0x3f943888b611096 0x35cc0aa80e700ce) (w 0x1f743ce8747143e 0x29f2310cb090fce 0x115602c893308aa 0x13f2133c2671da1))))))) (q (q (q (q (q (q (w 0x397a345c79f07da 0x24f466d86e90f7e 0x24bc34c89350d16 0x24cc133892d0d36) (w 0x3942133ca7d00b2 0x15fa044c4030112 0x24122bfc4430896 0xab4498426784ce)) (q (w 0x24c2133c90504ce 0x154c3f142ad85e2 0x398a178c1e9069e 0x30ac3b682b706e6) (w 0x1e744688ac70c42 0x1f7450f8c850fce 0xc2449281ef1612 0x24bc66d893d120a))) (q (q (w 0x24e4156850b08aa 0x24b41338a7d1252 0x249c02c893310ba 0x1665d686b9167a) (w 0x3f941fa859d15a1 0x3dfa22ace7d0e26 0x166482830900b2 0x99c02c85150559)) (q (w 0x22144c38db280b3 0x101c6f44267924e 0x188602c8a84855b 0x1a2e6ec8c891a7d) (w 0x16449f813f1f4d 0x1efe65f86208f3f 0x51c542479f8f3e 0x24ba3dfc0590f7e)))) (q (q (q (w 0xf6c150847d0f4a 0x26fc339867b0782 0x287c401803d0752 0x205c070879d14a6) (w 0x1aec608881b1022 0xe344a089291272 0x11f60f58059127e 0x45c3ce8fb70751)) (q (w 0x189c35d847d1036 0x7ac7898935121a 0xacc1418285127a 0x379c12c8eb71072) (w 0x1efc411822d010a 0x232c132826f0f3e 0xe344a086090482 0x16449f8301124e))) (q (q (w 0xa1617582fd10ba 0x11f646586630c35 0x1e7e46582850c35 0x127415e82b707a1) (w 0x24cc33986710b92 0x215c49a8f390c4e 0x193432b893d0c42 0x11f413683290f3e)) (q (w 0x205c50b8a1f1006 0x24a449c86bb1022 0x249c1c689410826 0xa1402c893f0602) (w 0x3e9a1c6c0191196 0xf4602c893f1a1e 0x215c098890d0719 0x3a4c4988147027e))))) (q (q (q (q (w 0x2a8c17b83d1127a 0x16449f88cb050a 0xa1618089270482 0xfc1c6cc1f1265) (w 0x30c49788851dfe 0x1dc4019835111c6 0xacc15e82b704b2 0x206c3a389291272)) (q (w 0x24fc6ec881914ce 0x22f44a0403380b2 0x389433989330c4e 0xabc13683290066) (w 0x200c465864d0cc6 0x18c6088005102e 0x229c0eb815500ce 0x24fc6ec881b0e8e))) (q (q (w 0x1a2c41c861b00b2 0x2a8c65682f7022e 0x90402c893f1196 0x249c17582fd10ba) (w 0xce142892d0602 0xcac0d2c1a504bd 0x3ee405f83a90542 0x1b415f81eb066a)) (q (w 0x379c41c84ad0d16 0x90449c803304de 0x200c40d87330f3a 0xbf442e8dd9102e) (w 0x24fc180892705d6 0xce142892d00b2 0xa84195827d0349 0x3ee406080bf0752)))) (q (q (q (w 0x1b415f81eb066a 0x1ccc3ce84ad0d16 0x376440b88031036 0x18ac24d867a817f) (w 0x1fe450083770caa 0x229c0eb85650752 0x24a449c864d172e 0x200c40d879d0ba6)) (q (w 0xbf442e8dd9102e 0x24fc180892705d6 0x696142892d00b2 0x25c445e81d714f1) (w 0x19cc49986271282 0x206c3ce81a51c4a 0x21746ec88171006 0xc0449382eb05fa))) (q (q (w 0xa144968059127e 0xa4c55182f6834b 0x94412a82411196 0x95431285ca84ab) (w 0xce419e8885012a 0x28043ad87350452 0x4642b287050e22 0x285c49481d7023e)) (q (w 0x2fc41c8dd91022 0xbf442e8285125a 0x24e402c893f05d6 0xadc15e81170066) (w 0x249c49a8019034a 0x35ac453893d0602 0xe320d2c241022e 0x344a01fc03f1802)))))) (q (q (q (q (q (w 0x24bc59582558ec2 0x229c0eb8155007e 0x1d1c12089291ad6 0x204450b8a531036) (w 0x24b46ec881914ce 0x21741808927050a 0x16449f82eb05fa 0x69449a893d0032)) (q (w 0x19ec13c8bfa84fb 0x9e615e862b0756 0xadc0d48765014d 0x1c141d480d301a2) (w 0x322a053c72f0b06 0x161c3908d090b16 0x250445e89330952 0x8a42e78ead0c52))) (q (q (w 0x24a449c80a70eb6 0x206453387b10eb2 0x55413c80671822 0x205c40181d70e8e) (w 0x206c3ce8811142e 0x24d402c893f1bb2 0x28041338940814f 0x22140718fe50d42)) (q (w 0x2cac01e892f012a 0x38413c80a70782 0x229c0eb8c1102aa 0x69413e82f3028a) (w 0x64019825104ae 0x206c3a3879d1252 0x205c4018811142e 0x24f405f88391bb2)))) (q (q (q (w 0x249c142892d126a 0xbac17e885d0602 0xce49c8059127e 0x10843d4847907f1) (w 0x47c0a683c3083a 0x29c12a8154814f 0x3cc2e984f30f62 0x294c50b8b2b0e36)) (q (w 0x24a440d87471022 0xcc7a5803f125e 0x24d46ec881914ce 0x24fc49e8285125a) (w 0xc0449381d700b2 0xfe17582fd10ba 0x3d2c01f8d6b114d 0xce60d82410066))) (q (q (w 0x280201fcf4b05ed 0x55461f83a91fca 0x45c317829103ae 0x96415982f70ce6) (w 0xfc1188de700fa 0x17fc49489391196 0x1d1c3ce86a5125e 0x200c6df88391036)) (q (w 0xbf442e8dd9102e 0x249c02c893f05d6 0x324c710864d0602 0x174c12080330b7e) (w 0x324201fc285125a 0x1cd41058ef300d2 0x9640eb853500c6 0x264453882309fe))))) (q (q (q (q (w 0xbcc1178de7059a 0xfc1b68017072e 0x14642ff81dd110a 0x20e4352892f0cc2) (w 0x376440b88031b7e 0x24fc17582fd10ba 0x1934180892700b2 0xcc2df8c931c42)) (q (w 0xa1449685d30482 0xfc34f8940807f 0x30244c740338066 0xfe02c893f1f26) (w 0xa1401f80331f4d 0xce02c893f0482 0x1da201fc5531add 0x1a673286710936))) (q (q (w 0xa4a019c0331209 0x47c1e140a7806a 0x1edc7f2815702aa 0x12841268c3f0882) (w 0xcc6ee40bf987a 0x16a2019c059127e 0xdcc38740d188b2 0x5366848cd081a7)) (q (w 0x3c3205fc1d9017d 0x15bc34141a5824a 0x9462258cfc83bb 0x16449f80331fb9) (w 0x1662488e588067 0x272212ac0f71b19 0xc3401942578be2 0xa60148c2084cf)))) (q (q (q (w 0x2ac213cc5071721 0x2c6c6d5427d8dea 0xce404742859ce6 0x1ccc0708fb90182) (w 0x1b440d8c910f3a 0x23e15f8dd903d6 0x3061ac82c91d5d 0x7d40c681bf06b1)) (q (w 0xa461c38358837f 0x1862164c9791331 0xb4421942498492 0xc362b583de85a3) (w 0x248c25486270ce9 0x247a194c91f122e 0x36ec4ea43358632 0xc3e1878032867b))) (q (q (w 0x14420083050551 0xe1e29383190c0a 0xe3608781030b5d 0x2e221e1c0f514d5) (w 0x76462043d18632 0x10762a580f507f3 0x248c20e8d5b1149 0x1a5c34d89071222)) (q (w 0x11f61878319060a 0x216a2c1c319121d 0xc6c23e85cb8632 0xc6478c891488fb) (w 0x11f619a847d0b06 0x28aa2e7c69b1221 0x244420e88a503ee 0x18945f846199246))))))))) (q (q (q (q (q (q (q (q (w 0x24541068d5d1106 0x183c37e83b10c32 0x1a5c48389231222 0x1a6c182847d0b06) (w 0xc3c18d85cb0632 0x4f463c430f866a 0x35ec6258d00866b 0x14245ef83350b5e)) (q (w 0xec65598a86866b 0x11f6106856f0b6d 0x172e18786af140d 0x29da30cc6ad13a1) (w 0x1aac4fa46218ad6 0x195617c80328c5f 0x172c4ac8301123d 0x19d607a8e008b97))) (q (q (w 0x10da37ec81114a6 0x38ac01684010c2e 0x143c25f856b061a 0x4fc2d7472f87b6) (w 0x9742c2479f828e 0x189450945859596 0x112c1fd85848f4b 0x1ab415c45858886)) (q (w 0x1ea6356886a8573 0x37123c0c0f50f01 0x38d23dfc6250782 0x18047d247e38a1e) (w 0x188628d86208ff3 0x1102411c6ab1351 0x28fc5cd48398b16 0x2c9c4a1484b9f56)))) (q (q (q (w 0xc4c18c8e170066 0x2176593885e90af 0x2702442c33b1431 0x229e43b8a09164e) (w 0x2a465c5151b21 0x98c4f143e187c2 0x24165c18e6291c7 0x572486c5f315b9)) (q (w 0x284a0aecf4d0e2a 0x1f0c4a4852d1d1e 0x7bc5a649258c4e 0xc644a149278692) (w 0x148442f8949124e 0x2544492894b063a 0xdf2492c0330d32 0x1b445e98cc9056e))) (q (q (w 0x2fbc22a437d83de 0x26fa22ac0f101ca 0x5441be873f143e 0x1edc220878f08aa) (w 0x250c1a481ef07de 0x25242f984a90632 0x142c290885f129a 0x15142a7894b063a)) (q (w 0xc4c01989250a96 0x25443138955128a 0x25644a7895d0d32 0x1eac613437d8612) (w 0x1ac1e580f11fbe 0x26fc45143cb8be6 0x1e7450f8e910756 0x1e2c2c687e70fba))))) (q (q (q (q (w 0x48c1e587091cfa 0x142c4a6811d024e 0x251459381ef1296 0xcc1a4862712aa) (w 0xc7442f83131286 0x253c4ac869912a2 0x49e184837d12ba 0x217c59383130065)) (q (w 0x2524290852d1296 0x250c4a7895d024e 0x49e34b83190612 0x36ec74786270e59) (w 0x3e8c2f983c7144e 0x144471d894b129a 0x49c2cd851d0a56 0xc244ac869912a2))) (q (q (w 0x257442b894e824f 0x252a1bec6970612 0xdf6184837d0d36 0xf2e7478b3109cd) (w 0x72c1058bc117a5 0x150467b8881171a 0x3a3c5d98b21110e 0x3f0434d894d1296)) (q (w 0xc4c01983490dd6 0xdf434b895d024e 0xc2418c894312b2 0x391222ace170296) (w 0x365c2de8bf7098e 0x1504443894d0416 0x20ec5908bb30166 0x1af4131894b11b2)))) (q (q (q (w 0x17cc4aa869b0d2e 0xcc70b869912a2 0xdf422a89490626 0x256409383191286) (w 0x131c2de40b38612 0xdf65b48156824f 0x241a22ac5891449 0xc2c42d450b8166)) (q (w 0x2f5a28ec0b30a16 0x20a4364452d9492 0x1626313871b1556 0x173a2c6c3490f8d) (w 0x142c59c89171792 0x2e9428e86990166 0x1a5c13145bd8a16 0x30a22dec5bd0d7b))) (q (q (w 0x1b262ab80ef03c2 0x16f605985bd123d 0x24244918b270b9d 0x147417f80330166) (w 0xbfe28583050d2e 0x2452285c54b1fa5 0x2ce05985bd05fe 0xbfe4a783091229)) (q (w 0x14762b985630015 0x1de209fc13f0f75 0x1b2c5cd85410c4a 0x2a3438f87951056) (w 0x2ca2dec3490996 0x3d5c4d140b399b6 0x1ad405945cf9366 0x3d41a485888da3)))))) (q (q (q (q (q (w 0x2b64533814c8b13 0x202440088070e8e 0x5360f782eb128a 0xf1c2f98aa90ce2) (w 0x2d62396c1ef0952 0x34041ef47798242 0x1e6c64143df8016 0xd3439f8745143e)) (q (w 0x1e3e15f8a4c8f17 0x10cc2ef8f750869 0xc7434d88689003 0x1ad418e886a900f) (w 0x1a5c43d48578166 0x2496403854b1147 0x36423583310335 0x2c34152839b02ea))) (q (q (w 0x367c27f81491f82 0x13f436b85b30db6 0x214c375882d19b6 0x144434b88e31766) (w 0x201c175892510da 0xc4c019839d10ae 0x219a0bac5410166 0x3f04437862715e2)) (q (w 0x201c66d869910ee 0xc4c019834902ea 0x22c465419b90ae 0x1a6443787c310ce) (w 0x336c43b84e30782 0x29c41d281f1105e 0x181c41588250f3a 0x5d41a4819b10da)))) (q (q (q (w 0x201c42b83130066 0xcc0ba83490d96 0xd246ca42a58626 0x11ae34c886e8663) (w 0x1fc7a149258c4e 0x1d3c28a88cb105e 0xf041e385c510ce 0x3d8442b88070c0e)) (q (w 0x29c41ba885509c6 0x3a644138803104a 0xcc438f82e1124a 0xd241528dd710ee) (w 0x66c43680b3100e 0xc4c01981750c0e 0x29bc18e88a308d6 0x4dc2d741758d72))) (q (q (w 0x5d418d885a8337 0xcc60ba8914854b 0x216a235cb930165 0x235c50d45c582ea) (w 0x1b6a403ce810a56 0x5d448a836d0dd6 0x26e471f889490af 0x5409889e69147)) (q (w 0x15c42b6800b0022 0x5d466d891e8263 0x66e0cd84fe8adb 0x91c28e8c051221) (w 0x35f467c85b70f76 0xb8c48980e11c52 0x3dbc0e5871f0d6a 0x2f5c4258ce11056))))) (q (q (q (q (w 0x1a6448b86270692 0x14ac37583150066 0x1a5c471856d0166 0x1714198817510ae) (w 0xa960ba82a51212 0x24220cdcdf90335 0x5d442d831b02ea 0xcc61fe83ce8637)) (q (w 0x22921e7c17508d5 0x30541e7446b82ea 0xf3e0ba885b08d6 0x2f5c2a5869b1371) (w 0x1e5450f86990d96 0xdd40198349074a 0xc6c1e781df0166 0x5d442d8315054a))) (q (q (w 0x5d666d8175123e 0x5d60ba86970851 0x2442152c57d1459 0x71218ac90f078e) (w 0x2ffa0e2c0ad0732 0xc6e0e281930132 0xf3e28e8ef3077d 0x248a214c8210d9d)) (q (w 0x16c400446b9d3a 0x11ac484404f809e 0x31414180a28adb 0x4462940a38196) (w 0x15cc77985630507 0xa0e00a82828b8b 0xa0a093c20b024d 0x82c0938bf719f2)))) (q (q (q (w 0x1a0e26386829003 0x1eac24d89f30831 0x17cc48b48218ffe 0x1a74019484b923e) (w 0x232e1f48d1090af 0x235e4b4851112cd 0x248a492c6610dad 0x14544d949278d2e)) (q (w 0x15f41414929867a 0xc64488492d8ad2 0x2e6452188f8925f 0xcec1d6493180d6) (w 0x3c449843ad81ea 0x24ce19d8b049263 0x11be2a08b7b08dd 0x259c49acb271369))) (q (q (w 0x215c0ba833d0da2 0x24e60598bc30d2e 0xbac18c80510551 0x24e2028c6050166) (w 0x14634d805109fa 0x26d459383d112cd 0x100419e8bc30da2 0x215c175869b00a2)) (q (w 0x14634b81750166 0x249a154c2eb07a1 0x2bec05943d18632 0x286437d85bc924f) (w 0x5d436889b513a2 0x98c42b83490c0a 0x210a2dec69700a2 0x36d47dc88b3072a))))))) (q (q (q (q (q (q (w 0x26d450c8a8d0f2a 0x249c1a485bd0da2 0x98c0ba80b310ae 0x3ce434d869700a2) (w 0x12fc141439580a2 0x2cc1c38b928b7b 0x14602883950632 0x26d21c3c54f0c61)) (q (w 0x149c0ba89c716fe 0x14449485150a42 0x1ad442b84130d2e 0x2adc42b40518166) (w 0x105c2d4439582ea 0x2aac533815709d6 0x1444d981750e8a 0x38fc5b644178d2e))) (q (q (w 0x27142a684170efe 0x3b434b81e3072a 0x215a1cac85702ea 0x45c6c944179766) (w 0x244418c89650a5e 0x3b420b89b7136a 0x238c519877f0e8a 0x5d442b8697072a)) (q (w 0x30ac46543958d36 0x389415b83ad0eda 0x1cb4554862b029a 0x53650484a90be6) (w 0x1a5c49186070d81 0x193432b814c875b 0x25dc0f78931075a 0x280c05982eb128a)))) (q (q (q (w 0x215c0ba80f51366 0x14434b8c1913de 0x1a6c34b89c507a2 0x3d1c634414d8d32) (w 0x336c7e48972875b 0x2c9c4b1869912d6 0x534028885702ea 0xf4434d896487a3)) (q (w 0xd243be82e0882f 0x5540728fe48a43 0x20ac3a38d730c0b 0x8943b68c2b17ae) (w 0x375c4e086270a42 0xbac4a2836f06e6 0x26840f789310692 0x5d442b8051137a))) (q (q (w 0x12417745218166 0x11043db87131856 0x1b2c2e385451a12 0xbac4a28ce1070e) (w 0x1444d08931137a 0xd2458280e514ba 0x1e4c3c180b303de 0x1d0456c8795143e)) (q (w 0x3a443cd8a670f2e 0x33821c3c85702ea 0x7bc52e83870b86 0xe1e42b834902ea) (w 0x24441c386070a41 0x105c34c869b1372 0x21f21c3c14d07a2 0x4840368c651892))))) (q (q (q (q (w 0xe740e5815102ae 0xacc326832887a3 0x336c1da86dd1096 0xc6437686970716) (w 0x4840ec8d6c8653 0xf4418c8329114a 0x1c7c40182e30672 0x357c3e487c50e8e)) (q (w 0x215c07a854b078e 0x2cec0ba814d0166 0x1442c1869b125e 0x5361ca83870d32) (w 0x32a4336846f0b6d 0x2fdc6b08e81080e 0x215c07a8051041a 0x220c37f851102ea))) (q (q (w 0x24ba194c319122a 0x226a194c3290d36 0x1a6c447858919b6 0x5d44468889112a) (w 0x218a1c3c85700a2 0x26e44e088411006 0xe9470987991342 0x17cc3bc43d18692)) (q (w 0x25cc455883d078e 0x105e4b1896b12ca 0x11be07a873f1e81 0xdb40e583d1082d) (w 0x1b6c41685b71002 0x1bac6cb8cdb0b8a 0x1440ba80b310ae 0x238c19483870a22)))) (q (q (q (w 0x5d2059c69b0d2e 0x275c02889a51b5a 0x1a5c47188570692 0xe1c34d89b6870f) (w 0x1a6419480b312d2 0x2bf4059c395029a 0x1a6438d89c8829b 0x3d450c877f1556)) (q (w 0x1444d18175136a 0x215c0a689670692 0x1a6c34b80b313aa 0x2ce7f2815480a3) (w 0x1420a6c0490ecd 0xb647c040518da2 0x3e0c05a80070116 0x24740db8149042a))) (q (q (w 0x197c36d8d9f09fe 0x16cc36b844d04a6 0x235c34c84cb1ace 0xc742cd896712c6) (w 0xc24333830f0dd6 0x357431286cc82eb 0x15041b683a10566 0x3c642d986db0396)) (q (w 0x1bac18980330692 0x272a129c5270996 0x1a6435f43298d66 0x20ac12989a30a22) (w 0x2864546871f0f2a 0x1ad436181750692 0x26ea0bac3130066 0x98c0ba82538d66)))))) (q (q (q (q (q (w 0x5d634d80510d2e 0x1c04582d9046d 0x52432582151f06 0x35e436d83cf036e) (w 0x13f46b3840309fe 0x8dc778894c846f 0x233c34c8697089a 0x1440ba89491c76)) (q (w 0x1bac189831d0b36 0x5d61848667061e 0x21c411bc6b310bd 0xc74028830902ea) (w 0x144435a89a282eb 0x33f21c3c3091292 0x1ad44d184fd0726 0x1441848949070e))) (q (q (w 0x27421c3c1750dd6 0x26d44b389c91792 0x34642e2439590d6 0xe8629386eb1102) (w 0xc740288ef10729 0xc6418980330d36 0xc240ba8fc10d32 0x5d61c3869704c6)) (q (w 0x98e27e83931cbd 0x3c2c18486b31291 0x2fb20bac1750c2a 0x33f436b84430916) (w 0x265c4d3431384a2 0xe4e2f28d3a870f 0x28ca1cac13d09fd 0x3f2a1e8c3551576)))) (q (q (q (w 0xdbc06944178782 0x110e0288d2481a7 0x2fdc7408573024d 0x346a093c51119f2) (w 0x148642d830b8616 0x160e48380511a8d 0x181e07b835509d1 0x189436286d31245)) (q (w 0x13ac41983390a82 0x17a45298a171cd6 0xc1468d461581ea 0x33f2182c0511232) (w 0x294c700462b9896 0x192e7a385a88c63 0x19b62bc850916e5 0x7dc1c5813d16d5))) (q (q (w 0x1b7c3138e0e8d7f 0x152c48886a5122e 0x1a9419c84288d83 0x20da214c5791e9a) (w 0x1aa401946cd9e42 0x1b4615780c28d53 0x3482376c3051a9d 0x200c36046ff860a)) (q (w 0x247c5d58dd9102e 0x24844878385196a 0x1b065398923060a 0x1edc3898565171d) (w 0x3532396c5910882 0x1cb23b3ca47133e 0x206c03580670e8e 0x1b0445286bb0312))))) (q (q (q (q (w 0x1bfc489830310b6 0x248c2a782f90066 0x16742cf853914e6 0x1d9c487891b1216) (w 0x167e1828921120e 0x1de61ce81d914b1 0xd6432f8fd90d21 0x154c44183c90672)) (q (w 0xb6e16d86f1118e 0xb6c348ca731245 0x1c842d3891f092e 0xe146f288370ef2) (w 0x299c4088a1f0b3e 0x241c3b386bb1032 0xb6e1828921121e 0x229465a8b3f0d81))) (q (q (w 0xb6e487890705b6 0x31e42848d7b0f3d 0x35ec71a87ba8b3f 0x244c360c509198a) (w 0x152c44189110dfe 0xb6c53989230aa6 0x141216dc9070a82 0x141237fc8c71966)) (q (w 0x371459b47798806 0x267c38f8d4107ae 0x178c70089190f92 0xc1449086bb0d56) (w 0x2acc37f43d781ea 0x284c31286fd07ae 0x1eec181885b01ea 0x244417c80330ef2)))) (q (q (q (w 0x51c09f46ff8d82 0x3d45bb413f8dfe 0x386448f414783b2 0x162c4cf87dd0882) (w 0x2d0c48c8a530b22 0x46438986ab1c02 0x3d40a381d9023e 0xc14490891b1216)) (q (w 0x1bfe1ce8a58828f 0x20642618a670d99 0xf5c1ec809f08ea 0x32d4502891f18be) (w 0x18940fb81450706 0x3d40a38a13114a 0x1400c86550dfe 0xe143608911027e))) (q (q (w 0x20da04fc2db120e 0x884790803d00fe 0xf5c40c878114ce 0x317c3dd83d908e2) (w 0x62c0c7891f0066 0x24442bf885b0ef2 0xe0c65a82f90d7e 0x166c78b87df028a)) (q (w 0x267c48f413f8d86 0x16a435586691232 0x1bf45638a130d76 0xc14490814701ea) (w 0x3a020a3c65503b2 0x14242bc85671896 0x229437f81471222 0xb6c483809f027e)))))))) (q (q (q (q (q (q (w 0x20dc1b083c8813f 0x247c25586f116ea 0x231c0ec8b090b0e 0x1aec40c8a67070a) (w 0xe7452c83051242 0x243c483876705b6 0x4fe1828921013e 0x1eec21486751221)) (q (w 0x3a0479088370152 0x1ff448f803310b6 0x1afc0e38a050606 0x7dc0a28cb505f2) (w 0x287c533813f114a 0x1aec408881914a6 0xc14490809f0ece 0x1a4416d8907070a))) (q (q (w 0x2adc32a409f920e 0x29cc491830310b6 0x347c483809f1106 0x27e18289210dda) (w 0x27e04f8c031229 0x4fe03580f102a5 0xc14490809f1a39 0x220c5488b6e813f)) (q (w 0x62e1fd8e66828f 0x3efa0c7c6011b79 0x26438b80c300a6 0x1a84491405380b2) (w 0xbe634f892285b7 0x37c21c1ccbb08b1 0xd2435443c9821e 0x30b4257872887af)))) (q (q (q (w 0x2464028892087b3 0x2fcc2bb88068853 0x56c2218913026e 0x14ac0ad8d650a56) (w 0xc7c21d8d2a88b3 0xc1402889190d3a 0x49e1058126863f 0x2fcc74085710821)) (q (w 0x11c6262827c8823 0x1b62295c3f31d02 0x14822bbc65f1b72 0x24240288919164e) (w 0x14865d18911060a 0x14822bfcd591a25 0x2e62290c9230d36 0x6140e346019fca))) (q (q (w 0x18b457641858392 0xc2c48c462d894e 0x112c72f430b80a2 0x197e2a28b0e8cab) (w 0xc3628f810b0619 0x26ea268c6f709a1 0x2d9c608451f8d56 0x46c00d87108ceb)) (q (w 0x5440ab8183024a 0x1e743a387551f0e 0x68412f469183c2 0xe9429782b7065e) (w 0x1e74468869117aa 0x7843aa81810e8e 0x1d540c141a1869e 0xca348c5571b2a))))) (q (q (q (q (w 0xb7408a436786ce 0x4360868032822b 0xca080c1010065 0x1a9c019469d8d46) (w 0xc4618880328d47 0xc9a17dc2fb0065 0xb74192432785ba 0xc8e16e8322864b)) (q (w 0xdaa190c2dd0641 0x28ec019436b85ba 0x1b3616e8b2e8d4f 0xca1aec35d0065) (w 0xb746f746ed9866 0x41608280328def 0x3a8237ec2dd1d3d 0x2ffc01946ff85ba))) (q (q (w 0x1d5616e88d48e53 0x2912089c2dd0225 0xb7452f476785ba 0x8d616e82348ef3) (w 0x30c230ec2dd0c39 0xb74672477d85ba 0x86e16e821a9003 0xca16ec2dd0795)) (q (w 0x18945e240338636 0x270c02889ba8637 0x201e28986548797 0x202a0dec1bd04d5) (w 0xa0a0a0c1410276 0xca2135c5670af2 0x46c388432980a2 0x22c30489569017)))) (q (q (q (w 0x21dc5508fac905b 0x5d442d484190de 0x28c2425c41310f2 0x22b445e887305e6) (w 0x218e209817500a2 0x2206372850f0c55 0x2a3c2878f390c55 0x1af450586a10dca)) (q (w 0x10dc77e86168c57 0x28c4c68f6d07fa 0x27dc20b842e8147 0x281c051882d0922) (w 0x79442740a393da 0x1e743f589210146 0x23ec367882b104a 0x188428d85b50a82))) (q (q (w 0xd3c50389ed0c4e 0x792051c975113a 0x22741a789970f2a 0x37fa0f2c84f12ea) (w 0x266c35480dd1f6e 0x1014120853f07b6 0x256c47d883f086e 0x24846da882d0c12)) (q (w 0x188428d89970f2a 0xff64ba834f13da 0xf6c6618c4d13a5 0x36d44ad88fb09e2) (w 0xd3c28d89970f2a 0x2ae47e5440592ea 0x3af220bc34f0c4e 0x10bc2d883ff07f6)))))) (q (q (q (q (w 0x101420b83c109e2 0x7fc46083fd13ee 0x146c42580a303ca 0x227435289ed140e) (w 0x1372051c62b12ea 0xff64f681e5016e 0xff405184cd03c9 0x18ac50386a513da)) (q (w 0x265c3ca8fb88147 0x15bc73b884f03cb 0x28c1eb89750a36 0x1a944f6884b12ea) (w 0x327a051c62b140e 0x16cc5f484231f3e 0x1bcc28d88fb09e2 0x274c5f48f0887af))) (q (q (w 0xf5c23e86c30b0a 0x18ac051851b0de6 0x12cc2de40a38d36 0x144361831287af) (w 0x2462189c6eb0a4e 0x28c18943fd9a36 0x5d448443ff8c56 0x79441b44058826)) (q (w 0x7961a4891f122e 0x10140f28ba507f9 0x5d41ff83a10416 0x18ac425841300a2) (w 0x2a0c1e68fcc83cb 0x24821fec2a10ca2 0xafc58941e583ca 0x5bc22243ff83d6)))) (q (q (q (w 0x71c0e1883f0152 0xe5c76582331e9e 0x3ce412840a98cb2 0x10162dd8d6707ae) (w 0x1b4a20bc4f512e9 0x23fc5058a5106b6 0x7141ae4423873a 0x8943f740338066)) (q (w 0x153c316435386a6 0x12466bd8f5c86bb 0xf8a259c5091895 0x40c22243e38216) (w 0x98465e44f59af6 0xc404b8ee30c8a 0x1cbc10a8ceb005a 0x1f7c2da86590b5e))) (q (w 0x1a9466988f50b3e 0x22ec2878cc51f86 0x1a8425f87e31806 0x33aa130c69b0c42) (w 0x10dc10a80c70d0e 0x63c5b30b6a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,105015642783865),(14,1261025489527685125),(17,693328631907169929454030012421),(18,1315106069726666765),(20,2150158272584468679683760567369749),(21,7181353014),(23,72846082621487660850421865),(25,401140935628019559487767715892),(26,116561655931021),(29,8302007727800624390277),(31,12987070831176628543513),(36,10330505465492771381255),(39,574474001738252496559116836999),(40,2040039),(41,569512871704852527901645709457),(43,113260906135695),(44,126457260597391),(46,4868350302393597628638938247872644),(47,132506655170695),(48,59847953106111429574983815),(52,35536996200111713604464201476677827555177620119618),(58,8523301086194899755143),(65,65289410570969868984828037),(68,4381532849361518494536726897410193),(71,299475070634979469584038736476118171459601),(72,1207024624592855044),(75,71334740884036637108084869),(79,1581224),(81,72543851171088151530864760),(83,584371778990724007074964283556),(84,41210936217145000792116324196542349432),(88,6862963503626974257287),(89,983009018693486852242999001106),(93,860284847150874779),(95,7140101458947501073167453675315225),(96,36557684857128993526488914619855372424),(99,775191037360953498027311617357122514860220376270262297093493262221448),(104,4237620758465098451033610514185888561751359520),(105,14352044306644888641580),(107,11806425149670160703520),(109,1153060607929049304),(111,8080642264526599913619),(125,1085469777060004002),(126,990879339733262483),(128,86321663205428),(130,7859209280796557885492),(134,86321663090740),(136,1531292598890307652),(137,5756068781163868618805),(138,7822104116319625445429),(147,77380439947313099471822993),(150,9335065914578023194772),(152,76472860120873842840051777),(159,10330505473188882989061),(160,7896030709700805820502),(163,12544542660632001650773),(166,46525048839010822730981764006708133892),(174,4462657532085520261415322724122737),(178,2150128559605231334346751075393563),(179,41210733388109899868707539066578862216),(180,136354877866039),(186,136904298537032),(187,8080529675635695755414),(190,4464580495730469937225),(194,7010478906672111853710),(196,933471773221264109028178599944),(197,7969961827575354613913),(199,8892402627247341117606),(203,41210530509533317509903960959219826808),(205,1080982672254378116),(208,71947000852865516886935463218454405140),(210,10330505474288394600455),(218,2150158270771006118226982751887364),(220,557121078272726585324201902213),(222,927846536733384838),(223,3914975527847423274356054047203469),(224,55314702657001202174312593),(226,788217906391629969),(233,711654512695975969),(238,8302007727800758542481),(242,4868342873543808844376714259890296),(243,9445818456958303469725),(263,117661972242516),(264,117660630065216),(267,15089819494550180372486),(268,548888),(269,5111761502976050173704969630416949),(270,8302025743298309906577),(271,64986515087325502857519249),(275,881497936615941439803562860549),(276,1315079681447600132),(277,1315106069726666756),(281,72544035665544439613612189),(282,5111711971772144704848539717632053),(283,100065759518744),(285,32040297616812779986280454),(290,1071984270166646959),(291,1013431426489106600),(292,41210936236967154469342771487685542022),(293,1035927981531652230),(294,12986944720490987782175),(296,140753596367067),(297,126458064961591),(298,1387177410411536413),(299,8412679134459850465366),(301,762601289780547599211818008582),(302,123709488275654),(303,32038858770779428822024222),(304,68010194889106354911912119),(305,1153047962941317320),(307,12953395252),(309,1080985420899664029),(310,102266259734690),(312,96725429056282854917668884),(313,1711436584655921197),(316,9445746396066402181280),(317,1878069770264682541),(318,9335137992516784750797),(320,37782916828106974120386613),(321,131956026753228),(322,68010010412628728526020741),(324,186922681524277),(326,118761685573767),(328,7121303503895436451997),(331,1396146124343336982),(333,86441664311034065799340054),(337,105016045478050),(338,5131989433544352968066905574359180),(340,136903560536119),(341,37783101322569309785497660),(342,8523409190181364228249),(343,131402243891334),(348,15436791929),(349,11806479192864682352657),(356,16644776003),(360,38552297649236088443385209427043041416),(361,9335137996366081958050),(365,14295564412),(366,841868142865293988978953207861),(372,1139543211976663185),(376,4612122911576070422557),(378,118761685524633),(380,15369306236),(381,12282306612),(382,10268098612),(383,136904230830134),(386,16711688360),(389,16711483545),(390,1013427027905290373),(391,136902150586440),(392,11342651444),(393,75264487721592524591300733),(394,954873083440439365),(397,1067421835190509588),(399,136904298528920),(400,1116998272919339061),(401,1116998272919207989),(402,1116992774421545013),(403,1116998271979683893),(404,136903559659575),(408,1040445326866243729),(409,117660697174102),(410,8855405546411947974813),(411,8301958157964865118341),(414,16913186940),(416,116560447348820),(421,1026935627428962436),(424,14942245541958624911366),(425,4612194981816908029997),(427,307041168638452088749129302044),(428,869298643609600157),(429,1139537712271302818),(430,4612194978516762591264),(431,1139514621251829917),(433,9445872497405053116589),(434,1139540462862344349),(435,103915459944500),(437,9298023808194401632309),(446,3136252754899148898312),(447,869299742987010207),(448,106115691282594),(449,517282369375194297971451155817807286337568),(451,126038929310911355553382460),(454,1080981019094589574),(457,309519165776233375327597371445),(458,118761685508243),(464,9187559536326473941149),(467,71334740861516989099909253),(470,309514329408777521576945041428),(472,544759813907196506535418372228),(475,84628386424209449347653654),(477,544997683828957251),(478,887298196832829572),(479,896305396087570564),(481,4612122914324513988633),(484,959359090143961222),(485,116556286443604),(487,68010231742054406217244806),(488,563000534513197081),(489,36573843348944971653914646),(491,1080987620258488521),(492,18777495616067495222833151020562956292),(495,65894427121817113412665477),(496,1031444175261311109),(497,8449599696438547390597),(498,1026937276964864197),(499,9298239987019668201577),(500,1878056575655550996),(501,574473095154568256077478568134),(503,3579060206902842753046),(505,16980517071),(506,3468379739159299039239),(507,1085494519158989007),(508,29319845709400527020957716),(510,32519805381013573130869543782491151484743605239852),(511,37783101313542317509124113),(514,9445746394417134641312),(516,118211392749703),(518,13577744987886713684072),(519,9445746394417134690464),(520,633901773564549399349078327456),(523,693321382484719265042930016276),(526,37782510914143669815861273),(529,74962108719762272894812280),(532,11275272294),(533,66498890031626076663390340),(540,12839492374438441771036),(541,136904298913975),(542,12138466567739165966416),(543,1387177408666705956),(544,15053020595190753755202),(545,16711483479),(546,923326993851793540),(548,932334193106534532),(550,9298244508218461790415),(551,986377388634980484),(552,119860593524899),(554,37782916796576830470152224),(555,12101532537847171063878),(556,77380440019376191067857047),(558,36573843402994766265679903),(559,229256563695693),(561,12986944728737795022865),(565,1134999475543613501),(566,8560320689428623818916),(567,125731421515212475276140561),(568,1139543211977146573),(569,7895909108658213396501),(574,9445746394417000358045),(575,2150158271677700482952799449350159),(584,5030582340612753309935096401281144),(585,708121349692666187896366219278),(592,12986944723789791436832),(600,277323052425788736680382013444),(601,118211795869897),(602,139104864895076),(604,37782916796577929578946591),(616,1139543211641413805),(618,36573843402994766131421215),(620,6653437518339196800118881595760708),(621,2150098845719631791801134525636612),(622,1117003217701371920),(628,3394583752918306299924),(634,4462664967283202742408972254486662),(635,9335169517714511872120),(645,37783101282034714451451936),(652,1040457422433755271),(654,1013431426018943109),(655,126458065264724),(656,138555176583265),(657,990909029500002437),(658,977398225181523992),(660,8892344063958369771673),(661,9335137992516919034024),(662,4612194980714644938772),(663,10330469431197724491796),(680,12986944719391476154397),(684,2150173130585465956269840052797468),(685,11363649248705133256724),(690,14647012049144898576388),(694,1135012670489198653),(699,1153054011597389999),(703,484579704875981211978579763048045030572036),(704,1135030266232471708),(705,16711598248),(707,4464580493531446640672),(708,309519165702374330993159348249),(710,1535796196772585492),(715,262472306053458110236139733022),(716,262472003637517751443241058334),(720,12986944727638283509791),(725,1044962120633344135),(727,131951194325124),(738,1080987620459790493),(741,131954348261448),(743,117661166960712),(755,9298194966416557285481),(758,1080990367829262441),(768,8052809881137044388154088483864581),(770,8052809881137044388154088483897365),(771,4612100396326914007069),(778,69291201993126261469107471575190773785),(780,131955757621360),(781,130854166036642),(782,1711473419906539573),(783,13577884560991651110985),(784,1013427027905683604),(785,8449599696438547423365),(791,131956831363184),(792,1878069770600488980),(793,3136216737647471829014),(794,13429734148748914294828),(795,37480722248663321169739820),(799,1044962121572868231),(801,1040437074555830336),(802,1135039063399366828),(803,139104865665144),(804,9150666049822886010953),(805,29319845686869884097708052),(807,500914421643819640010504582637496452988972),(810,1035948325315731656),(812,1966243),(815,4612122919274396745760),(818,1080995317645164718),(822,7933059331129169125523),(826,475416127657131489626027114516),(831,14362632313),(833,8302025743848334139537),(834,136352395354232),(836,309519165776233364882236907537),(837,36574175336301699497377809),(839,136353804714048),(840,37782068079683264107937804),(846,2072628),(849,1876020),(851,8322482228),(852,1744948),(859,24764162152),(863,968380033428332691),(864,66498853138133533546840221),(868,37782068115730203068801032),(870,58034638010511503456116761),(872,591788537418144567137638875270),(874,279806487811076218048559325214),(880,16980582590),(883,141304223498304),(886,968361341596360756),(891,1135012671898640437),(894,8264825944947502260245),(895,702645110458195989),(898,1751936540138848260),(899,1040437078246555702),(900,1769950938648330244),(901,1787965337157812228),(902,15089945617330784911409),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,66498779238544706425299091),(907,62870636653085369849487502),(908,842261101920100502),(909,1531279404348022804),(910,3514653),(911,3547445),(912,4464621025928227135520),(913,21763099804354644795244548),(915,3318025),(916,6420241645857945133108),(918,25577460724831667964970106829236722201969593204740),(920,3481873),(921,3547409),(922,4464580475937247166496),(923,10330559504839539302405),(925,212945636025492529259076435972),(928,3449113),(930,3514649),(931,3547417),(934,3318043),(935,111225344855152483302383633),(936,27807507699133690547486740),(937,139104864895060),(938,8855121764102300934165),(939,3383583),(940,3547423),(942,3219749),(943,3252517),(944,841887784256970507512711421961),(945,263407994123715282749315435502526718220154641978753055),(946,12101532538946816909380),(947,5111711971772292256281481385705525),(948,14352044320389790793794),(949,13134590744420476887108),(950,1783483730447679532),(951,14794766178158820032578),(952,1819512527466643500),(953,1842030525603495980),(955,18610672720312785016853349397329739785),(956,9298276022415904407605),(957,229252201357332),(958,68008017889508501714354197),(960,1697903792319922201),(961,3383607),(963,3547447),(964,5829873724570430832665),(965,10367633169960086642720),(966,6973107968236325093396),(967,34155733495845923638968337),(968,1085491220020134095),(974,3547457),(975,1080982120351064196),(976,1013430876397641885),(977,1787995029609562166),(978,1067421837338255380),(980,117657945710616),(982,93098061459261193252405252),(983,14905446628856175190060),(984,3514697),(985,14942340130748496445506),(986,10330559516384881221654),(987,14610298737421724516418),(988,118210789040275),(989,92368775725188),(990,136354810757204),(991,1044961014946766885),(992,229254349103124),(993,4612194980716792684617),(995,187470759501844),(997,29319919505397767626555414),(999,1080990367828877417),(1001,20605326109423714648438051064108302364),(1002,900800198816596040),(1003,1589817402068475933),(1004,139103322202328),(1005,29319845709414272392757277),(1007,118210990366873),(1009,1013428127148728467),(1010,864771401797632064),(1012,1878060425221546052),(1014,3481957),(1018,307042076661112988414421516332),(1019,257520848090801439051752808456),(1020,1085494517279514710),(1021,1134987379439861884),(1022,8080529676185585819798),(1024,343039356096065238184764968019451538612277),(1025,3481969),(1026,3568273057008499690310134700855043786350411785),(1027,8486515704233505390745),(1029,122406174453910658544091140),(1030,819735405523927094),(1031,1035908187637710950),(1033,106389051208812818512216095),(1034,4612122903329061986333),(1038,684627416702812184),(1039,1008886589873487968),(1040,125732454690528032190963780),(1041,126457259958344),(1048,725163654659670032),(1049,13134568226422340100169),(1050,8302007727800288780421),(1052,1010191112170186327141122588703),(1055,1117012568181407864),(1056,594280133237073780700680257560),(1067,2039860),(1070,450656118093146690296769593397),(1073,76473745650161622512640183),(1074,14647097636781151133702),(1081,1139542662556950734),(1082,13577312602189103489072),(1087,1878069770868924493),(1088,9335133491666540486857),(1090,11363577191111498047513),(1093,1441187618040832017),(1100,26297272793355832021737497),(1104,118210990121095),(1105,93095700780472947628843061),(1107,623994323171112632275012427829),(1110,139102583947432),(1117,123709488226505),(1118,16980385982),(1122,563003284097843229),(1124,118211795820679),(1126,382842804113686548),(1128,4612194975767178092576),(1131,9187455935386055524416),(1132,309519165702374330993159118865),(1133,9150490364358582894712),(1134,1139520667827249177),(1135,123314344747336099095494722),(1136,1085491220019650705),(1137,138555176222816),(1138,819735405523927143),(1139,136903627808966),(1141,7932964725840985636894),(1142,479138343962291102634094280808997119688736),(1143,5192923328738667914020240177209492),(1144,3925101313739088702876491449669232917922283552),(1145,9445872508950931800237),(1146,1085491220020109513),(1147,1153027070206853278),(1148,1387164214124249093),(1149,9150598491986426708088),(1150,16980492513),(1152,15571148963),(1153,12987070831176427577376),(1154,240180014953544966570481205268),(1158,279804977834523933116106801160),(1170,17181761743),(1173,8855464076159304409142),(1174,1139542661952815261),(1176,3726571094801333297157),(1177,2398355985198288732180),(1178,529902414494705247877689942041),(1179,1139537164662710374),(1186,1491011),(1187,1080989268317249641),(1195,70126220906301878401376392),(1200,8412616117600708796470),(1213,9298240002412830990441),(1215,8855464092651978825812),(1217,1080990369707925609),(1218,11806479192865823432736),(1220,13135216812939207835715),(1221,9445818456959310561487),(1224,274854728760860953956114251806),(1225,9298185943824139755625),(1227,1878069771674361916),(1229,1116972980930379896),(1238,9335065921169186537502),(1255,7637744768020833730696),(1261,106115691282553),(1262,16980295800),(1267,9335034403677772824780),(1268,62569032400989367489888392),(1272,15101075609),(1273,13577312604388730724423),(1277,136354878374008),(1278,7969961802832651796612),(1280,14610298723676822274079),(1282,932349587209052310),(1286,11806208974138932191261),(1287,8855473083358559150134),(1288,2892057),(1289,563009333223923732),(1290,6715326495144419672197),(1291,3416421),(1292,1387155418501259289),(1294,1265545583842869270),(1295,3416445),(1296,37783101264009320020279328),(1297,17614238573113873849913672600012554271),(1300,76473450412161358250614934),(1303,118761685508249),(1305,1387177408263856153),(1306,1387144422915022873),(1307,1013428127148458119),(1308,10268639296),(1310,9150310206077084893214),(1311,3121473),(1312,1013430876934512799),(1316,209460992057364),(1317,414377898989232148),(1319,64987179143083960426365063),(1320,141295566651456),(1321,3416405),(1322,1878069771674361948),(1323,10268180534),(1324,4295409688),(1325,227799103071321209012989624332),(1328,7084009138750291968054),(1329,1040457422434017446),(1330,5608269612853527756824),(1331,3514721),(1332,2892097),(1334,16175128769),(1335,8053587992),(1336,3449173),(1337,16980123831),(1338,8486529217774857560160),(1341,2695449),(1343,16979525716),(1344,8117414155484079988869),(1345,262470492037476332793191841836),(1347,7933005284632488460420),(1348,756693258352181276),(1349,8560262140434176327816),(1350,3416373),(1351,1139547059529613432),(1352,756690509506453525),(1353,9445872508949925167261),(1354,279807698323500492044639010848),(1355,2793781),(1356,382843355278901268),(1357,977391630326628438),(1358,2924885),(1359,7969952819276588228755),(1361,105015642783906),(1362,1878047778421514265),(1363,2398346974700163596320),(1364,29319845709414273399390228),(1365,3514709),(1366,3449209),(1367,1139536056761712694),(1369,120960977182867),(1370,563000534983155732),(1371,563003283292266521),(1374,4612100382582011887636),(1375,14020088508101866258492),(1376,1711436584387575837),(1377,7969952819276588228756),(1378,176475643224084),(1379,13023815693936053395461),(1380,9335137996365679403184),(1382,2213847997219260776468),(1383,4612100385331395133472),(1384,257515709381291294091886379016),(1385,136899398647832),(1386,1531277205324603421),(1387,711652310518341665),(1388,3449161),(1389,1265562078530797588),(1391,1387177409069359124),(1392,126035128763687424691183637),(1393,194072191664188),(1394,4612122918174146920480),(1395,229256563884092),(1396,6862963503626974273679),(1397,71636566447463096423882820),(1398,37782916796576829731733536),(1399,139102919057565),(1401,229254349103172),(1402,563000536661000252),(1403,77380587431177754084917405),(1404,8412616123095850721344),(1407,37782658519637950900740149),(1408,8855464076159572877366),(1409,4612100385331395076128),(1410,2398355985748044546068),(1411,1531274456545533977),(1412,12987016787981905764384),(1413,17614096554156082378927485722017472516),(1415,4612122919274463854624),(1416,1445724207446794300),(1417,4612172442924828983328),(1418,1441249191900184608),(1419,12987016787982039638033),(1420,10330613570575056158737),(1421,120410818732189),(1422,99136381775375726545518600),(1423,37783101282028116576018457),(1424,4612100396326712680473),(1425,563009333559468052),(1426,563000536660934676),(1427,4612122914324849532953),(1428,8855464086055177527368),(1430,563000535318700052),(1432,8412616117598292582454),(1433,1441249191900200992),(1434,3568289390562598732611920067987327424508715033),(1435,1387155418031357977),(1440,1116997721619628086),(1442,29319845655362828647956497),(1443,99136086640987943144570948),(1444,99136086627470547662479430),(1445,34155733486841473699938324),(1446,309519165702428384634585186336),(1447,4169401060404111065105),(1448,34156139369260889183625233),(1449,71333560125763489279221905),(1450,127558852731087),(1451,120960977199261),(1452,279805883643336819066108297233),(1453,14497275927),(1454,1265547233580154912),(1455,756683907134595081),(1456,980563370873363775201135149088),(1457,29319845686869884097691656),(1458,186930197864468),(1464,2535563671855448907461402672087084),(1466,140749770686626),(1467,3394583733124747935764),(1468,5571331088157394542612),(1469,154487558414356),(1470,1026930677478531177),(1472,34154847921514998585786385),(1474,19647332181193240051105812),(1475,1261089811427696662),(1477,57729344125858038400942105),(1482,37783101264017566357487648),(1483,15973408927),(1484,10330415389651463372805),(1485,1711436585125814325),(1486,959367336615452819),(1487,15973441695),(1488,99139849776765785417637896),(1490,16711606324),(1491,235299515310100),(1492,39881383643390443131807643919503704200),(1493,1080973873006977129),(1494,16711360564),(1495,4868332964281059952614886513688712),(1496,16980582638),(1497,68725181423645),(1498,117661971939383),(1499,186926976696405),(1500,130568600713360667660787765),(1501,1711436585461653596),(1502,1711436585461260333),(1503,1071959526927032454),(1507,4612172453920750608409),(1508,37783101282028116039344153),(1509,120960977428637),(1510,990910679572709445),(1511,9298194951023394496617),(1512,11806479192865219412000),(1513,19647258394216945212899348),(1514,11806479192864883712025),(1515,1711436585461653564),(1516,1896074823731028036),(1517,37782916828106975731023932),(1518,4612172464368527114300),(1519,972895730502197383),(1520,5030423864941480082096185101459478),(1521,99136086640974748803276808),(1522,972895730301067411),(1523,9150553435095270719608),(1525,102767107283366575700705300),(1528,563009332753899549),(1529,9445818456959042052256),(1530,77380144799408472357863581),(1532,8486403093895547002934),(1534,1391662868097171476),(1536,123709488275606),(1537,15101075639),(1539,99136086640974748669124625),(1540,132506655170726),(1541,9298240003512342618217),(1542,515043811359164435578936770705),(1543,72846082459336082153635976),(1544,4464580457792821968916),(1545,4612172453920750608413),(1547,1153017173662515359),(1549,132506654793897),(1550,1085494519158726825),(1551,106389641527147772022104089),(1552,2150158272584468679683760567369732),(1553,309519165702428384634584989728),(1554,102762421323924269040902169),(1555,99136086640987943144554504),(1557,14647012062339038109700),(1558,123314603042287727034376258),(1559,12986944727639021322271),(1562,9150454357554480742416),(1563,1531277205324406809),(1564,1531277205727518788),(1565,106115690315806),(1566,12986944727088862855199),(1567,10330559504839942021139),(1568,27808430045344575414018068),(1569,15101075615),(1570,16980123807),(1571,515042602433362833698198765704),(1573,118761685901513),(1575,106390084249001693230407705),(1576,207266331328604),(1578,2515281262251981731506388558430236),(1579,139103724904623),(1580,53199119357155448965939336),(1581,12987016787981905797152),(1582,138550679928953),(1584,14362787961),(1585,7932996253789706584092),(1587,13134644792564009181252),(1589,15385147569556574478372),(1590,544758907139040309621623595156),(1591,5030552625516973389041000359534712),(1592,9150553421901131186296),(1593,17181368479),(1594,139104395649183),(1595,127008090284233),(1596,118211795820694),(1597,16980517102),(1598,17181843687),(1599,16980517054),(1600,534855082711522775972787028022),(1603,15503581343),(1605,168797668150216573936684183442075429158916),(1606,141295566585920),(1607,881519697280694527320983674912),(1608,4464580457792821952520),(1610,132506655056073),(1611,881451090740431394915691765796),(1612,11806479192865621934111),(1613,99135754568056224505602065),(1614,462799306878925532512718438117670727499780),(1616,9298276032865828864190),(1617,1040449725718405270),(1618,3088713),(1619,1085494517078237350),(1621,4464580475937112850464),(1623,16644751542),(1624,72845418376549429549342860),(1625,8043748802220925706402),(1626,16174817439),(1627,132506722295974),(1628,132506654941350),(1629,1711436584253612092),(1631,127008023060630),(1632,1012719580079057849254460727304),(1633,9150557956289231618168),(1634,972895730502393991),(1635,136354475016279),(1636,19647332235236435579551764),(1637,132504104566946),(1638,257515709381282286892631638024),(1639,1603338648726937645),(1641,127008023158985),(1642,5030428807029197617490431284813844),(1643,11437274089914821238809),(1644,7969961813828573528210),(1646,140749032407199),(1647,123159664599136),(1648,4612172442925433061408),(1649,111225787599528250737033264),(1651,12987070831177568526368),(1652,12987070831177568362525),(1653,8855473096557128507554),(1654,29319919473846178935898120),(1655,9297978721614351212598),(1656,1878069770600489028),(1657,8560329690579020873879),(1658,122416283436329225825755142),(1661,1080995317645164735),(1662,140753596367054),(1663,65289669010057028514799751),(1664,995412629462950021),(1665,62870636662092569238446220),(1666,140753663025311),(1667,53198639737299335484866695),(1669,77380144799408472895103136),(1670,12986944721041146249247),(1673,107605171312670934074556420),(1674,12544240884268098854917),(1675,12986944728737324933137),(1677,12215189607),(1678,12215189625),(1679,14362673273),(1681,111225344864159682556985361),(1683,9187564039927376838863),(1684,16979525732),(1686,8486470661089399333011),(1687,1139534415548580000),(1688,123709487833241),(1689,940904556003774102237438550069),(1690,118761685917903),(1691,14020088508101866037301),(1692,37783101295547712826540092),(1694,118761685704857),(1695,10330505479785952755729),(1696,1080989266169765993),(1697,981897982156275784),(1698,12544258903614410760212),(1699,15436415031),(1700,15436415097),(1701,140751985631415),(1704,16644882600),(1705,8486529178192438960152),(1706,1878056576125411401),(1707,1535784654316535844),(1710,77380144848956865694474416),(1711,12544240884268099248148),(1713,114859759342597481028755488),(1716,1531276106215890964),(1717,100616455315606),(1718,27808430103891370167156756),(1720,10330415389101976133654),(1721,10330613566177009647636),(1722,11806208971389683367967),(1724,9445818456959310553289),(1725,8117540287063193264261),(1726,7969961801733610045575),(1727,36573843402994766265679897),(1729,127558852665545),(1730,118211795476633),(1731,1139537162984693865),(1732,126456051998822),(1733,1387155418501259293),(1735,15436030019),(1738,237502900961340),(1739,127008090284239),(1740,12986944727638753157151),(1741,138553901154359),(1742,123709756268701),(1743,14497276039),(1744,972895730904801415),(1745,11806353092075787255839),(1746,11363757346092111798297),(1747,127008022716551),(1748,139104395583647),(1751,1387144422915022868),(1752,1040449724912836774),(1754,11806208974138932191257),(1755,139103321907359),(1757,16912449623),(1759,111225344864159680946511889),(1760,15975272216736261414920),(1761,72845344589573134576918664),(1763,36573843258877928318148633),(1764,11806353092076257116189),(1766,9445872506202152755387),(1767,27918278760),(1768,126456723087424),(1769,9334917239159027605525),(1772,206716307120201),(1773,981897982155882520),(1775,36573843402976072084668436),(1776,77380587548272994267971741),(1777,138553901154425),(1781,1040457421293019305),(1782,131957436235919),(1785,9150292209824074612856),(1786,841892317876440079152028262420),(1787,1062977070777532485),(1789,981899631222128785),(1790,127558852468911),(1791,11806208975238309601309),(1793,117662039179350),(1794,262463237744553761983627837444),(1795,1747451633954234372),(1796,12986944727637813633041),(1797,136903426236500),(1798,8560329699376321839238),(1800,136903559659574),(1801,25692072022796618007052313),(1802,11806425167262682431505),(1804,12987016787981436035104),(1805,339227006414595908330892869664),(1806,136349710483510),(1807,136347495350296),(1808,1071983720276615337),(1809,1319590975911280644),(1810,111225344864159682557190192),(1811,12544276920213017632788),(1812,123709487784083),(1814,9335047910074916995096),(1816,100065759666200),(1817,136351656902680),(1818,118761685704851),(1823,1387155418836803613),(1824,8855464099249048592480),(1825,8302025743299115614368),(1827,130857454854279),(1828,11806425149670295044141),(1829,10330316306611035054088),(1833,1035947774888738918),(1834,1315079681447600149),(1835,74962108724252676436459620),(1837,15089914069593136472110),(1838,8117414157133615939717),(1839,1035946675981107400),(1841,11806353092076257017881),(1842,1711436585126027349),(1843,972895730300870809),(1844,1035941177416278183),(1845,1878047777884643353),(1846,279807395833728110513388732462),(1847,12544240880419003080729),(1849,8302003224201131188381),(1850,8302025743298780012704),(1851,8302025743848065704081),(1852,1711436585126060123),(1855,1711436585125765173),(1856,119860593524904),(1857,1153054007302045855),(1858,105014904504479),(1859,126458870571104),(1860,11806479219254303899693),(1861,13577312605488242360365),(1862,6715299436706505596949),(1864,96718677692073663508422681),(1867,59243416400319521383055493),(1868,14020088505352482988085),(1869,14905446628856040955950),(1874,539804123523457941504101761078),(1875,1531279404347588613),(1879,53199193144132843315757192),(1880,1531270607449260037),(1881,10330320810210796642311),(1884,626464157218677831915835392145),(1885,17614096554156082120668585983861948447),(1887,99135754514013029111234565),(1888,117277168147375130568499204),(1889,9445818456959310487712),(1890,8412417925680926089244),(1891,126454038732824),(1892,9335133465271281197110),(1893,9150409306713055330424),(1895,9150287705672744869909),(1897,5111761501465224958596606862622853),(1898,279807698175895012607363776544),(1899,14430027799),(1901,56825896815999337094086789),(1903,1085495069048692902),(1904,9150598491985956544632),(1906,9150598490336890331256),(1908,16644489303),(1909,139103724904655),(1910,9335065932723052347456),(1911,3023169),(1912,15436529751),(1914,2292184663456931848695686485114912),(1915,13577312604388730724400),(1916,1531270603892400133),(1921,9335128966624020021405),(1928,8855473087759223349398),(1930,126458870366295),(1931,968391031363395743),(1933,1535774206540029981),(1935,9335137972723360481437),(1936,12987016787981905371153),(1940,1035953272043544681),(1941,1153057856330596382),(1943,1878047778220187677),(1945,4169401061503622692881),(1946,1000352269977598010409617891360),(1947,2398355985748044677140),(1948,127008694264009),(1949,118211795673241),(1950,139104395993295),(1952,10330505479785952739345),(1953,972895727884951684),(1954,8302025743848468381841),(1958,66498779238544706290983045),(1959,7637807818416556523665),(1960,139100435710006),(1961,122112871452844249915441172),(1962,96717644530288697423372305),(1963,2072663),(1964,70125999545369695016329352),(1968,1335320),(1969,119687825583426245512011807),(1970,990905181410664595),(1971,16980517095),(1972,77380587593317786634698909),(1973,36574175444402937182822425),(1974,7674732831760427630725),(1975,756683909819277361),(1976,12282175540),(1977,4868335444392969322969178897121424),(1980,2213847997219529236502),(1981,131953610137712),(1982,9150485859658302169097),(1985,864796144030818462),(1986,7342659913237203697799),(1987,1000352269977598010409483690016),(1988,123615100264518088329838596),(1989,15089733919008555704326),(1990,8855337975369738035254),(1991,8855473066865884733464),(1992,8855473069064907989020),(1994,1026930677142986857),(1995,33853833920188962826453008),(1996,15385147562959034818633),(1997,343040685466027991641699281211697637982344),(1998,16175128801),(1999,123709488177350),(2004,1013431426018992285),(2005,11806479192865823432752),(2009,118209782268063),(2010,6235688627930158628985),(2012,11806425149670160539665),(2013,19647258425753687946420244),(2014,8486470661089399062662),(2016,1121528263711842505),(2017,1013428127954034847),(2018,1121476580557750375),(2019,1556591),(2020,4612194980717128228937),(2022,13134644792563942072388),(2023,1116992772945002628),(2024,1013431426489106595),(2026,18777495616069006712212121279420448798),(2027,1711436585126076507),(2028,208923115102268),(2029,1035908187637710969),(2032,118210789040287),(2034,14647043593583743614985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d406384cb19d5 0xb4018817b04d2 0xf6c00584f10a7e 0x3f0c00488350a46) (w 0x300c45d850f198a 0x2072018c2610fc6 0x16ba063cf611902 0x143c662803111ea)) (q (w 0x27da018cf390fc6 0x3ce44a9869b0d5e 0x33fc280417b8062 0x80419142618806) (w 0x16bc29181491c86 0x1a6c310803101b2 0x12fc1ea82610d52 0xefa0a4cc010a1e))) (q (q (w 0x52c29180ff1ec2 0x52647a81488403 0x44c0d9853f0015 0x6ce0a488bb1802) (w 0x189c1ff8c4312e9 0x282c43c8a07109e 0x98626586ab13da 0xc4134c50f19b1)) (q (w 0x143c06c84fe897f 0x1a6c13085b481b3 0x87435486a10366 0x1a9428780d9097e) (w 0x5640b340d982f6 0xef428085290d36 0x143c6cf82010b5e 0x3fc29185d30d4a)))) (q (q (q (w 0x3fe0bd814b1ec2 0x9a42d784cb1ce5 0x3646bd81031b3e 0x366018850f01fe) (w 0xf6c34d80311f9d 0x143c06c8d9f09e2 0x13fc06e853e8063 0x52445d8031002a)) (q (w 0x22ec00a40318a1e 0x366018856b0abe 0x15ac2af88bb0505 0x184c12340dd8062) (w 0x2c1df83bd085a 0x132c45d80111fa2 0x157c2b580d901ba 0x32ca018c50f0062))) (q (q (w 0x79a06cc5610ae2 0x46dd40dd83f2 0x374c34f8bea81ff 0x25ac57c8c668293) (w 0x1d6c362806882b3 0x193411582e309ca 0x388459b80f5177a 0x117c0ac85bf0d46)) (q (w 0x25bc4af814912ee 0x285c529881b0e3e 0x205c4018811143e 0x166c32185f70d76) (w 0x1a6028897512c6 0x17242a0810f1799 0x35c43138bbb1112 0x1a9417d897712d6))))) (q (q (q (q (w 0x1a44b285070d42 0x20443a38a17143e 0x1e7c00c86bb1036 0x17dc7ce894311d6) (w 0x36c44b1859b0c86 0x1444ba86af0e0e 0x285c4088dd882cf 0x25d44b185f702b2)) (q (w 0x1abc52c415980a2 0x1a20bdc05112ea 0x294c0bd80f51d62 0x56435186bb1022) (w 0x190c2fb894312ee 0x1c1c6d889630b36 0x1a602889750d5e 0x1c1c6d8814902f5))) (q (q (w 0x1a402889750d5e 0x37846c588888293 0x172431286d30672 0x1f243e2871f0fda) (w 0x1a7c4b58af90292 0x1b9c7758eed0d3a 0x17dc4a188d300d2 0x1abc3838db112c6)) (q (w 0x1444ba859b0c86 0x45c0b3886080d3 0x1a44b28c011e76 0x1444ba86af1286) (w 0x1abc4a140699212 0x566342895a8293 0x9944278c3518b1 0x285c64b8d5482cf)))) (q (q (q (w 0x292474c417b878e 0x2e6c23086348367 0x381a0f3c3490d96 0xca44e940d381a6) (w 0xafc0f88ef48403 0x9861a48ae4843b 0x99636c82a30d19 0x152c5968ae119e1)) (q (w 0xa8e68e892084d3 0x225a1dec3550ef5 0x3f6c4cd445f8d56 0x3a0c33e86de897f) (w 0x2532291c8a51d0a 0x99c04f45278d5a 0x14a63528b7c84cf 0x161660081391a39))) (q (q (w 0x16ca2cfc0310a51 0x3e746a445b18dde 0x7fe0ff85b48b7b 0x1a844418a331245) (w 0x9746cf81050792 0x206c38f8507118e 0x161442d859f0d76 0x84c6368882820b)) (q (w 0x20dc484833906aa 0x245c6038d37132e 0x248c35486a50782 0x91c08286a109e2) (w 0x1ec44088a1f0a0e 0x216c2cf86bb1032 0x247c018890f0b0a 0x365c6a441058b7a)))))) (q (q (q (q (q (w 0x41668f81050a0e 0x2002123c4ab08c5 0x245203dc09b00f6 0x24241a481051582) (w 0x93448743c9813e 0x153c2a28a830d82 0x2e6c36582770a82 0xe9414c8375120e)) (q (w 0x246c0ef8c990756 0x244c08289151216 0x27c48483490d5a 0x1f743ca83c91106) (w 0x241c78b85288793 0xf2445286bb0d5e 0xf2635689131022 0x2e6c2e186a5122d))) (q (q (w 0x24241a486bb05c2 0xf261e48a8d013e 0xe941ba8d3d120d 0x14346c288a503be) (w 0x1ab44898105122a 0xeac13b8b9a88c7 0x118c19342778692 0xd241e4881b0f3a)) (q (w 0xf2635c809f1212 0x1022231cf711a39 0x329464d44098286 0xf2435445858d76) (w 0x24641b68ca08793 0x27c3558909118a 0x1b0c08289150d72 0x34045f287ba820b)))) (q (q (q (w 0x14243608cc50802 0x1aec2f18b550a52 0x1abc35589071232 0x209455681051106) (w 0xb6c35689130792 0xb6e04f8908820b 0x416082869b1241 0x24821e4c3d70b65)) (q (w 0x167e35585298d32 0x23a2dec6ab1241 0x3d47a0408f895a 0x18861a48e6a895b) (w 0x1ab4221c4431241 0x206c38f8da48c57 0x244431acdd90c5b 0x1a8c04f8909020a))) (q (q (w 0x1a7c49180511242 0x190e487885b123e 0xbe2328c5131a79 0x1a8c04f8a61164e) (w 0x145c679885b05d6 0x41448884fd0a0a 0x17f420985d309e6 0x1a1679c89150802)) (q (w 0xa8a343c6cd0d45 0x195c5d542a380a2 0x1a8c13488110d76 0x41448880511242) (w 0x37dc27146bd9246 0x20941368a710c72 0x80c3658bbf046a 0x382435d88371756))))) (q (q (q (q (w 0x1f74408888301c2 0x2ecc1a48b2d10b6 0x1a8c1228b2704d2 0x144490890f118e) (w 0x41448889230a96 0x242435e85db1c8e 0x14449086851a3a 0x190a11ac69f013e)) (q (w 0x8d448a86511f3a 0x1444908d1d0d0a 0x1443288326846b 0x91615186a3013e) (w 0x1b6c0ef83971149 0x1b0c2a587030b52 0x91448a84a905f2 0x206453385fb123e))) (q (q (w 0x1aec04f89090546 0x1a1448782350bc6 0x41448880511242 0x9162888e5e846b) (w 0x51e08281471221 0x8d611a859f1231 0x8d448984431a3e 0x1442258244846b)) (q (w 0xa8e0d08d94848b 0x2444441834f1649 0xb6c11a8541020a 0xc9c2318a90864f) (w 0x1a6449088831766 0xc9e17c81051222 0x3a0420786eb1aa1 0x144c11a85730ac6)))) (q (q (q (w 0xc9c3158913040e 0x92415384948887 0x2d5433082ad0bc2 0x1bbc2d68443080e) (w 0x144c6d0840f0dd6 0x3a04103862b1226 0x8d419385730ac6 0x248c343885a8493)) (q (w 0x24441ce85410aea 0xc9c1248235020a 0x18e4291424985b6 0xf0457285d103be) (w 0x8842f18bab082a 0x29c417086bb09c6 0x20ac412871f155a 0x243c1a488c70d96))) (q (q (w 0x148449081051222 0x150412489150d86 0x1a8c04f8909046a 0xdb463f424985f2) (w 0x12a46e4891f054f 0x1f5c3e085a90f2a 0x24440f480f7068e 0xab604f8909020a)) (q (w 0x160445687df0491 0x51a17cc105046a 0x41448888831e36 0x34742cd82f90d46) (w 0x248c366885a828f 0x2d5463b892d0a2e 0x1a8c48c85fd192a 0x150408289110d56))))))) (q (q (q (q (q (q (w 0xe0a11ac249046a 0x8d217cc47b0692 0x14a468f8147073a 0x1ab4294414785b6) (w 0x244c79c8d48846b 0x9240a38915046a 0x3ce46a341478a52 0x1eea11ac139120e)) (q (w 0x145c11a80831c52 0x4dc51b4235840e 0x3a643b14235846a 0x152c6788c6b11a2) (w 0x9260ef8a1f0c4e 0xc82193c51718ed 0x145c041869d0272 0x229412489230336))) (q (q (w 0x299c04f8e671212 0x350435d88111032 0x245c485891b123e 0x24544908517028e) (w 0x10040828911046a 0x20e4908d49192a 0x2a4c190c57706bd 0x20a1c1c4c10c76)) (q (w 0x1a5c29040838616 0xdc42c88e6c8617 0x38544458b170e9e 0x150c3ce8a671006) (w 0x161c40d8819102e 0x247c6a084af0d76 0x24440a389171216 0x32546a4440f820a)))) (q (q (q (w 0xc2c490840f082b 0x80c5448909106e 0x5fc04181cb040a 0x2482041c235122a) (w 0x13f2102c4150616 0x8d62b985631966 0x143c26586ef0b66 0x8164638205122a)) (q (w 0x1ae41d0819103c9 0x32cc63b83eb0c2e 0x41446385730ac6 0x27c1028083028e) (w 0xff433941918a1e 0xea415d8e651dee 0x285c50f88031932 0x206c40888170f3a))) (q (q (w 0x22943138d410d76 0x72c0fc89231242 0x1b9437588371ede 0x6442d98e770b6a) (w 0x414488890b1236 0x20c42d8147122e 0x27c4848205123e 0x1adc49041918a1e)) (q (w 0x179437586270cf6 0x1f6448c82511246 0x13341eb8f6f1e72 0x245c2878191092e) (w 0x2424102891f028e 0xcac7364191813e 0x19ec33c88750542 0x206c3ce8e631956))))) (q (q (q (q (w 0x299c2d388171006 0x7960f786bb1032 0x13fc08b87b50d39 0x152c40d89230e8e) (w 0x51c6a085870d76 0x27c48481ef040a 0x4144888191122a 0xa8624b808310b6)) (q (w 0x1b845d8848b19f5 0x124a195c0510a42 0x5545418c8b0082 0x45c2c8801d1822) (w 0x2bbc2828163114a 0xaf42d38dfb0a7e 0x1d6453382b71ede 0x206449181e50e8e))) (q (q (w 0x152c2a185491036 0x161c35d84270a82 0xcac4908d410542 0x51c48b890b1236) (w 0x24240f78205123e 0x24440c88915013e 0x125c041885b020a 0x1061858914803b)) (q (w 0x33c39142a18322 0x3dbc15f88a5181a 0x169c0f2872d0566 0x1394021854307b2) (w 0x3d43da82271922 0x51c48b890b1236 0x294c40d87470826 0x299c70c8811142e)))) (q (q (q (w 0x41448886bb1032 0x51c6a0869d03de 0x245400e82a11242 0x247c04f89090322) (w 0x76041885b040a 0x339c1248fd71fa9 0x204450f8627189e 0x1aec40c8a671c32)) (q (w 0x7449141e583de 0xa844908d4103ca 0x27c4848191122a 0x51c48b890b1236) (w 0x216c27981051222 0x76102891f0106 0x245c6a085e50851 0x1f4a041c91f028e))) (q (q (w 0x91c03741918952 0x1c243db87250eca 0x3d4037c0e910ca 0x294c2f98c3907d2) (w 0x3c0c36940e98c52 0x15d437288fd117a 0x106402280e883cb 0x23e2074c5f30952)) (q (w 0x309c074820581f2 0x248c34e81e5122a 0x231c48d86250c4e 0x206c38f83151216) (w 0x206453387b11022 0x17cc08289110d76 0x51c48b801d121e 0x1ba124c09f1212)))))) (q (q (q (q (q (w 0x309c2a48419008a 0x1722037c4a91872 0x1aec4088a170492 0x243c2f98105062a) (w 0x9260a38917003a 0x1a2441b86eb024d 0xc5448786971246 0x14448c8917020a)) (q (w 0xc14484801d028e 0x248402082491242 0x135445242498492 0x3c7c1b4890719ba) (w 0x27c48488c70672 0x74185892116fa 0x92448f86e3028e 0x23dc31e80168543))) (q (q (w 0x2bbc0bc86d30db6 0x2a4c74085690a7e 0x247c37183f30542 0xc2c490809f0492) (w 0xa8467889228543 0x24845be86bb1022 0x51c48b83150616 0xa860828911003a)) (q (w 0x15d442d8b211245 0x2fcc69382070a82 0x1bec12285111d02 0x247c00e81051222) (w 0xcae15089150492 0x81c28980db0821 0x11846aa436990b6 0x41400e890f1222)))) (q (q (q (w 0x1aec4088147122e 0x1724229832b1242 0x248435d8811142e 0x41400e83150656) (w 0xcae2298147122e 0x245c5be85e90851 0x20421d0c90f028e 0x23f435d892310fe)) (q (w 0x244402886571242 0xf660a38917020a 0x1294210887f0f55 0x14ac41b8b5f1246) (w 0x914288812710b6 0x24643558921175a 0x244419586ef07b2 0x245c0828315121e))) (q (q (w 0x2454124891f028e 0xcae00e83a10542 0x3a021eccba51a35 0x247c37d8bf317ea) (w 0x144400e82450492 0x11ba1f5c2a1122a 0xc5448789110c2a 0xf640a38917020a)) (q (w 0x20dc1f5820710b6 0x92448f86fb024e 0x16f400e82a1122a 0x108423c8b1c824f) (w 0x216c35782fc87b3 0x285c4858d130ec2 0x245c38d8027062a 0x1aec4088a53028e))))) (q (q (q (q (w 0x243c08289110742 0x24640288921003a 0xf642bf42fd824e 0x1a74491811105fa) (w 0xc54485891b004e 0x20643d88a170656 0x294c0a389170e36 0x14449086bb1022)) (q (w 0x24441d081271232 0x173400e890f020a 0x51c48b8105062a 0x248435d8811142e) (w 0xe84093891900a2 0x1bbc2db42fd803a 0x1504195c2070a26 0xd247358af310b6))) (q (q (w 0x245c08283151222 0x2454124891f028e 0x248435d88110542 0xe84093891900a2) (w 0xda21f5c2fd003a 0xfac49186f5154a 0x248435d881105fa 0x2444093891900a2)) (q (w 0x51c48b8105062a 0xa8448a8249123e 0x13aa00ec01d0742 0x7416d41278d8a) (w 0x743158912803b 0x740828312803b 0x92443189228493 0x1060208583020a)))) (q (q (q (w 0x92654880f71759 0x248c2b685571a71 0x20c02083150d2e 0x24440a38917123e) (w 0xc1400e8883020a 0x30ac39580908083 0x35b4348806d00d6 0x216c48381e10d92)) (q (w 0x2f6c2748bad174a 0x244448589230ada 0xc14484801d1106 0x245c0828315121e) (w 0x144429583a1028e 0x1043158913048a 0x155c29589228123 0x220c08289110122))) (q (q (w 0x9142888041003a 0x2444124862b1226 0x24600e8883020a 0x14842a682ad0d39) (w 0x24444878091122a 0x24600e8883020a 0x145418f845909fd 0x24418589150df6)) (q (w 0x106020862b1226 0x248431584151225 0x155c57940918082 0x2424797869d1246) (w 0xc5400e8883013e 0x1aec4088147122e 0x10449081051222 0x2afa048c0910742)))))))) (q (q (q (q (q (q (q (w 0x51c48b892308d6 0x27e048891f003a 0x143c37287d90791 0x248c2ab809e828f) (w 0x7444181051222 0x20447978a1f0d3a 0x20c02089210d76 0x244400e88830122)) (q (w 0x1584098401d820a 0x7600e82da8083 0x22042b886610505 0x27f2041c14711fa) (w 0x5422880110016 0x36c26583f304fa 0x36c04186f90a1e 0xcca041c6f90a1e))) (q (q (w 0x1abc4ee40918002 0x1c50a40838106 0x27e18b801c800f 0x72082c6ad0665) (w 0x3bac0b441318632 0x5d448742498262 0x926357824882eb 0x20c34b86af1361)) (q (w 0x20c34f894684fb 0x1a7c7ca82d28543 0x361c15085e30106 0x14472942a18106) (w 0x31f44fb42ad907e 0x1be42f482ad048a 0x20c124827d0542 0x742f182d71592)))) (q (q (q (w 0x17b2169c2a11a52 0x27b216dc0510632 0xbf6503869f0be6 0x9f404182d305b6) (w 0x191c154827d8542 0x1b6a13ec2a104fa 0xaa637c82a18702 0x23fc12484f709a2)) (q (w 0xaa2169c6af0d2e 0x196437c857106c6 0xf1c4f642db85a6 0x270c090869f16b2) (w 0x26c4503884f147a 0x84c16d8283048a 0x924041839d0b36 0x1cfa109c2d304fa))) (q (q (w 0x59a16dc1510fd2 0x454002807d055e 0x73444e812d1566 0xf1c19280b705b6) (w 0x27b4156862509ae 0x174c211835b06c6 0x21cc154869f0b72 0x1be436182eb11fa)) (q (w 0x84c169865904fa 0x20c4d8824909ee 0x48435089c301ea 0x29bc62286971182) (w 0x802041c6af073a 0x2ed404180010122 0x99c4f880830d42 0x1ad41948cae8003))))) (q (q (q (q (w 0x3f44cd408385d6 0x4b60998ee88123 0x357c1e385e91aad 0x1f4039899a8267) (w 0x73615980c3003a 0x277c50481ef17a1 0x274a100c97310ee 0x135a096c135025a)) (q (w 0x72109c44b088e 0x182c00e4249845e 0xaa61a4899684fb 0xaa4169c2fb0039) (w 0xe14430886f1022 0x1c5c42942db8d76 0x18c20f84971766 0x146412c82af07da))) (q (q (w 0x17fc7108deb045e 0xacc00e8a650482 0x1e743d8882f1f56 0x206c40c81cb03b6) (w 0x1ab443586bb0e6a 0xd242e9885505d6 0x1a94434422f8d46 0x21841b682db045e)) (q (w 0x21645518397070a 0xb6e2878e76845f 0x2992117c22f1d8d 0x8bc2f585f70d5a) (w 0x307400e422f85d6 0x219c20087a885f7 0x216c2fa8241194e 0x21dc76382fb10de)))) (q (q (q (w 0x93451142fb845e 0x90400e430591da 0x11747ce886c8483 0xbec76382d30692) (w 0xe5c42a822f10ee 0xbee1c2886106da 0xbce28882f309fd 0x1e92185c5e91065)) (q (w 0x1fc74b85d101c2 0x494382431387ba 0x33bc4a543158236 0xc6610b87f0862f) (w 0x144505854b0795 0x1c7c760431f8ba6 0x16a41d687e7062a 0xc5607a82eb128a))) (q (q (w 0x2aac4158d3309cd 0x3d4171877f0e3e 0x21c00e43258692 0xca6184801c810f) (w 0x2ff2199c0831c21 0xd8e2e88a190782 0x721b4c6030039 0x1e7406843858c26)) (q (w 0x299c4088a1f1036 0x1abc4a740d19032 0x1de03b801c8743 0x252a121c2430039) (w 0x294c1d6c6af09ca 0x4bc09b899a8793 0x8f611e801c87d7 0x26421fecd5513d9)))))) (q (q (q (q (q (w 0x2d3c79985430a92 0x73c422421d843a 0x73e0e988b51126 0x720e9c6a513d9) (w 0xc7400e43018602 0x382c359894a863b 0xd542a986ce881f 0x105635589528823)) (q (w 0x306c02883a113c1 0x119c0054421803a 0x64c4f480cd0a7a 0x2541d783b3033a) (w 0x1bc41c083b48327 0x75c63988b2875f 0x7840e888548767 0xed43c48852876b))) (q (q (w 0x22d40eb886c876b 0x4e40a2842395ae 0x23040eb8878884f 0x8fe11f801c8853) (w 0x78644e81e110f1 0x396c5418c2d1a19 0x2042221c1df068a 0x99c07a86bb0792)) (q (w 0x3dac4a1894b0bee 0x294c34f82dc8793 0x1a7435d881105bb 0x52c4ad85f70826) (w 0x252c4ad83c9062e 0x1ecc10b8f528793 0x106402289f311be 0xa742a18549184e)))) (q (q (q (w 0x85e254867b0ce2 0x72152c4470549 0x32ec32f425984b2 0x112e308801c888f) (w 0x16bc3fc8697097d 0x3d843fd88dd09e6 0xc24472880e88a3 0x7422888ff00a2)) (q (w 0xc24041880c88a3 0x74228867f11fe 0xc2635087fa8107 0x1a5c4cd8c951fb5) (w 0x113c18489e70b5e 0x1fec0418449088a 0x113c22284491a86 0x27f44f344518106))) (q (q (w 0x11143fd844f0612 0x52c29a80830892 0x166c22884130612 0x4d428243098d72) (w 0x376c7da801c88a7 0x1124222844f0612 0x31f47ed43098106 0xc2440f85af0dea)) (q (w 0xf1c55243098ff6 0x20fc7e282ac88b3 0x1124222844f0612 0x1540de42ad8106) (w 0x6f626583d680ab 0x62a041c0130105 0x5140a0418b8a2e 0xc263778ec28283))))) (q (q (q (q (w 0xf3a1ebc10f07bd 0x15cc34143cf9f52 0x1016287840487bf 0x2dd2222c05119f9) (w 0x75c6ba44498dde 0x118e0288ca0889f 0x30820bec5f502f9 0x145c044446b8772)) (q (w 0xa61dc80288113 0x6fa0aec1f502b9 0xd243bd41bf8522 0xee62a284548523) (w 0x302047c5f7011d 0x12bc3c740c183fa 0xce0fa803283fb 0xf62132c6e304c9))) (q (q (w 0x7bc48243d98bea 0x11be0798ef888ab 0x72165c2cb0039 0xb3c00e42cd859a) (w 0x8b6116801c859f 0x7216ac2d50039 0x17fc00e42d785ae 0x124e306801c88f3)) (q (w 0x7224ac6090039 0xb1c00e42d985b2 0xb16162801c858f 0x72127c24f0039) (w 0x23400e408b8116 0x206040801c811b 0x7203ec07d0039 0x1e400e407380e6)))) (q (q (q (w 0xc1e183801c80f3 0x72118c2310039 0xc4400e4085810a 0xc462a28c2e803b) (w 0x1772252c1191fc9 0x203c40684bf8482 0x16bc1c286ab0d5e 0x1f92260c3bf0faa)) (q (w 0x1f9226ac943047e 0xab61568349013e 0x13a61208369196d 0x1abc355880d101e) (w 0xefc2ec44f78b5e 0xefe2d786571202 0xf1c18581271cd5 0x49e50b8a5301ea))) (q (q (w 0x266c0288fc5101d 0xda41df44f789ee 0x32ec06843bf8b5e 0x16a423d8811143e) (w 0x303a28cc81914ce 0x7bc65545218416 0x148616c85208a47 0xf9c4c98c09179d)) (q (w 0xcf45318de28a53 0x195c0c7452b8a52 0x14ac4bd85e7067a 0x1d743d6418f8a52) (w 0x294c2378ebe8a53 0x14ae40c87b11022 0x204435d8241031d 0x1aac6d789f9151a))))))) (q (q (q (q (q (q (w 0x9046b5418f81da 0x3b3c1a782a28a7b 0xa8e43c89ff113a 0x3a140dd83671db5) (w 0x33020dbc10d036e 0x30da0ddc37316ba 0xe941b3c79514a6 0x1dbc3a5816d065e)) (q (w 0x16a429d847b08b6 0x38120b6c54d0b46 0xcbc14c82750086 0x1d1c1d283ab02ae) (w 0x5b43f38ac70f3a 0x25d406a854d01de 0x296a077c99913fe 0x25da0b6c01f0036))) (q (q (w 0x14ee187845b8d2e 0x15b616782c704d9 0x15de0f981351e21 0x28ba2bfc49d1025) (w 0x137c07f8a8f1536 0x2b147c345819416 0x8c41ee8ed28b07 0x2341c284348b3f)) (q (w 0x169c14d847e886b 0xa6e0d88c3d170a 0x3aea23fc6e31ed1 0x1d5c2d3829b093a) (w 0x1d1c3f38c3d0e7a 0xa8a14dc1d902a2 0xa8e44e89990aae 0x349a2d6c14b17c1)))) (q (q (q (w 0x3df45f145bd8a22 0x340a2e4c9b1109e 0x13406445cd858a 0x9c115404d819a) (w 0x157c2b58dda8193 0x17861a28e488bb3 0x35ea2f5c0e505c9 0x159c1d845ed9a02)) (q (w 0xec625985ed09fa 0x6022b3c6b3129d 0x9620b2c1d102ca 0xa3412545f38566) (w 0x125420082d08497 0x1abc4a78e87051b 0x269409889e111d2 0x17ee16c8dc285a3))) (q (q (w 0x13da2ffc0511e29 0x71c0b781710162 0x17fc66340b18386 0x180e1a182e28bff) (w 0x904304c4790bb9 0x18360398d068c17 0xb8a308c3491131 0x1a9453a461381ca)) (q (w 0x2bbc5e588f68c2b 0x3c04146178ad2 0x8b412c40838012 0x1f7c09c8fbc8c53) (w 0x179e35285e68c57 0x18f61b4823d1dbd 0x2c008801509ed 0x562b885610023))))) (q (q (q (q (w 0x177c3468aeb0d25 0xda411e865b058e 0x4601894a858f 0x11a46e6456192ca) (w 0x36c2d9800b11ee 0x27c40cd8d310ca2 0x249400a88bd0a26 0x1403e86d08017)) (q (w 0x2acc08a88ee8ae3 0x51c06c8f9e8bbf 0x2dd206cc6c30106 0xb3c34a464391e6) (w 0xbd213ec27d0c72 0x32cc7cf42f58a1e 0x20c6bc85730ac6 0x158e1a584f08107))) (q (q (w 0x4c004800f09ed 0x9e468580108013 0x16ea007c50717e6 0x20427b40138a1e) (w 0xe5c788407780ee 0x21c473789e484f3 0x15ce35589a91376 0x194626d87111e69)) (q (w 0x218445581d907a5 0xfb422b43d392ca 0x187e30f89aa88af 0x22e232cc3070829) (w 0x17fc4e3465f8d56 0x19fe38684408bff 0x13840374683966a 0xde41bd835680df)))) (q (q (q (w 0x152c28c8b0e86af 0x378c1bcc6bb0692 0x8ac3af87f289c3 0x28143fe80108457) (w 0x187630e8a028d0b 0x15ca32cc6af0cb1 0x204452985738d3e 0x1a1e34e86590d76)) (q (w 0x2044529828909c1 0x109c27f44e18d76 0x1abc20a82b909c2 0x1a1c32c86b90a6a) (w 0x13861698414884f 0x1382343c3c119e1 0xb4c29346898d5e 0x109c344468d8d5e))) (q (q (w 0x1a4e5938ec6884f 0x1a4c34acd87179d 0xb4c3578bf88d27 0x147c32c84270d26) (w 0x168624c85a0884f 0x1e0459187bf09d5 0x3a1c2138dd08d27 0x1ade183895c884f)) (q (w 0x1af64ac899712a1 0x16e216ec2dd12b9 0x21cc47e85750916 0x63c44f448b8dca) (w 0x15cc4fc46c190f6 0x1aec4088a530d56 0x21c22b9c7cf0cb2 0x20442b986ab0c42)))))) (q (q (q (q (q (w 0x37443e786590d76 0x1b2635784148ae7 0x32c04d80ab0505 0x12ec141404d809a) (w 0x136a026c04d098e 0x9b2055c2bd00d6 0x15cc34446cd858a 0x11c400845738a3e)) (q (w 0x3cf428988070d13 0x1aec408895d05ba 0xdb46ff88b88da3 0x24dc45e8db7112e) (w 0x206c3ce86ab13f2 0x3cf400a46d98d76 0x1b6435786d08dc3 0xae434a84270ae6))) (q (q (w 0x79e11581e68d2b 0xc1c763862d0d75 0x3622115c6c90d2a 0x8ac01785ef0892) (w 0x208c0048573084e 0x8ae0578010805f 0x147c357802f09c1 0x1d1c05f402f9ba2)) (q (w 0x109e40c8a671036 0x1abc355830112a5 0x17be35789488ae7 0x193a017c573005d) (w 0x193e2a2854f0d8a 0xfcc30b83830021 0x193474543838dc6 0x1b1624e8d0c8d2b)))) (q (q (q (w 0xdc4221867f0755 0x1b143d98f3506ee 0xa2440d879d1c32 0x299c61e881114a6) (w 0x222c3b846d19032 0x47c23787110e46 0x1ed461f8c9104e2 0x1b4443b8755110a)) (q (w 0x206c38f87470f3a 0x1aec4088a530512 0x1b6601584230cbe 0x9e2373c2bf1a45) (w 0x217c417814503ea 0x11bc02180708de3 0x1ed479a8c910e4e 0x385437881ef01ea))) (q (q (w 0x1d1c3ce84f30056 0x1aec4088a531036 0x1be60fa88488de3 0x19340a286e704f2) (w 0xdb435586df12a6 0x1aec40b88030de2 0x114411f8a4e8de3 0x88427383c1007a)) (q (w 0x1cec0b781870bd6 0x11bc02181850392 0x324413c8ded00c6 0x1ed41cb8145172e) (w 0x21dc4ac875503de 0x13cc20986c30de2 0xa2440d871f0e8e 0x67c35d881114a6))))) (q (q (q (q (w 0x217c593895c847f 0x117a378c70318e6 0x38fc36c86f1047e 0x1c7c27984130d72) (w 0x159211fc6bb1036 0x386464887b708de 0x22ac0ec8c3d0d8a 0xa2440c8a6707a6)) (q (w 0x3d435d881114a6 0x293c22843d390c2 0x6140c3803d09aa 0x2b5427388890782) (w 0x1cec06785eb0442 0x724031846f0086 0x72c6f687b51922 0x1c0c3618279172e))) (q (q (w 0x67c6398397028a 0x25cc43080f507a6 0x104c35c823f1286 0x1d1c279802b005e) (w 0x294c144881b0e3e 0x3a1c32c86bb1022 0xfcc7168642819f 0x217c43d8f1f0dc6)) (q (w 0x1c8c445876c830f 0x47e61f811f0aca 0x28a429f817901f5 0x11fc1f985410022) (w 0x47c45488c309ca 0x3244138811708de 0x61c07a88850f6a 0x1e74279802b0012)))) (q (q (q (w 0xde440d871f0e8e 0x1aec4088a530512 0xde6237811e847f 0x21f46488271110a) (w 0x8fc37f88530cea 0x1e74279802b0846 0x1c7c71f82890e8e 0x1aec4088a531036)) (q (w 0x241348186847f 0x1b8c6398382830f 0x240c38b271bc6 0x1b020c3c6bb1022) (w 0x214c4438b2718ea 0x104c71f823f030e 0x374435d881b0e3e 0x196401780cf1d0e))) (q (q (w 0x2c9c34f8c0a819f 0x190a0c3cf8f1306 0x11fc78f80110ad2 0xde211fc6e307e6) (w 0x3d413888850512 0x27e411f889686f3 0x243558e3f07a7 0x1aac56a83d288a3)) (q (w 0x1144004877f1556 0x10540c38ec7164e 0x19640678e871ba2 0x41c2cf40cf8d5e) (w 0x228424980c7030f 0x52c28788870d7a 0x2ecc1a48307011a 0x204471480d90d6e))))))))) (q (q (q (q (q (q (q (q (w 0x18ac44343d38d76 0x81c20183fb1e5e 0x132c37785bb086a 0x1aec408850f07a6) (w 0x61c7c843d38d5e 0x302c4508bb30982 0x2420980d91306 0x2362f18e29011a)) (q (w 0x132c37782f50b75 0x33c28783d3011a 0x1bfc272408d805e 0x61e0a385750a82) (w 0x2142cf80e115bd 0x38d443784c10926 0x217c43d82a9198a 0xbd6004841310ee))) (q (q (w 0x143c17a862d1bc5 0x294c0c3881b0e3e 0x39d20c3c6bb1022 0x1abc0c342f5837a) (w 0x31c28e8852830f 0x331471a88bb1766 0x31e287885f10f6 0xf4e4ae80830d81)) (q (w 0x1b8435d80c70c5a 0x1df2063c6ef1af2 0x72c56f898506ea 0xfec041889e87f7) (w 0x16ec37080c71c7e 0x61c26586ef1af2 0x1aec40d879d0e3e 0xd2418d40838a1e)))) (q (q (q (w 0xf741188c0b0ba2 0x38d445d84c110e6 0x143c0048413198a 0x283a063c9830bc6) (w 0x3e3c07a80c70d5e 0x1b841e940c7805e 0x11220c3c6ef1af2 0x2c8442f8d5304fa)) (q (w 0x15042658009030e 0x31c35786ef1af2 0xbc067808d0106 0x162c0b5402f9ba2) (w 0x147a041c1b10352 0x77c368402f805e 0x31e14c825e811b 0x7ec0bb8f4f0021))) (q (q (w 0x5de3ba82c2819f 0xbe270802f0571 0xba0c3c3cd0ed5 0x2411a402f8d5e) (w 0x6a63778d790a1e 0x333c541854f01a1 0x285c0f78523088e 0x34635d8811143e)) (q (w 0x294c4ae83170d25 0x3a3442f869f1022 0x1b1461e81b483f7 0x206c3a381d90f6a) (w 0x2c8a0dac81914ce 0x22a4622895d1602 0x217c1028187036a 0x25544a78e8d12a2))))) (q (q (q (q (w 0x285c40d871f128a 0xba0c3c6bb1022 0xeda017c6c90602 0x85c0be41b58242) (w 0x200c1028c2701d2 0x205c38f87b114ce 0x376440d88111032 0x25644a789511662)) (q (w 0x25144a489551286 0xa4c23484d281d3 0x85e04c80cd139e 0x2044134869f12b9) (w 0x253c7c680e91bb2 0x3a64a4894312b2 0x176c2ee840b055d 0x1abc074405780ae))) (q (q (w 0x9a434f887a81d3 0x219c43b8dd91022 0x5142814235860e 0x2345a4885507da) (w 0x14d443b886f0952 0x20643d8830710ce 0x1ae411a89470d76 0x8d617584f30056)) (q (w 0x8d611a830710d9 0xbac11a8a5710c1 0x8842f9423581d2 0x4ac03885eb1c4a) (w 0x18c015808d0dce 0x11bc40b88030086 0x206c38f881114a6 0x1c434f88a680e3)))) (q (q (q (w 0x11bc29487250e72 0x206c408871f14a6 0xbac35d8c911822 0x16fc07a814b09e6) (w 0x90423c85db0c9a 0x2c9c1f381ef005e 0x18d44f140718d3e 0x1a7c03889a513be)) (q (w 0x7d4166821680e3 0x211c45188b70382 0x1d1c0048f410e36 0x3244031881114a6) (w 0xce40f78c11022e 0x1aec40d871f05c6 0x22ba095c0f5128e 0x17ac110812b1f66))) (q (q (w 0xbc120808d0e76 0xa2417584f30056 0x1c7c4088a5308de 0x304402186bb1036) (w 0x251c07a81ef1922 0x39bc4f5412b80e2 0x2044529812b135e 0x4ae03889470d76)) (q (w 0x4ac4d2871b13ad 0x251c35d881114a6 0x22aa038c0f500e2 0x25a46ec84271f66) (w 0x1c44af896312e6 0xbac279802b046a 0x1c601780e90482 0x1ab4095c30710d5)))))) (q (q (q (q (q (w 0x1d941e389c8846b 0x20642cc87b10d3e 0x1c842fb85430a92 0x27447b58dd9084e) (w 0xcf42e78981139a 0x337c0f78b2701fe 0x3a40388211046a 0x18947b685d080e3)) (q (w 0x19e4339883b092e 0x19340ad82b31b7e 0x8c423c85db04b2 0x2e372800a81d3) (w 0x84c12780350185 0xcdc2da8ed30022 0x221c10385c5020e 0x200c07486b71766))) (q (q (w 0x38a403b86bb102e 0x8c427f813500ae 0x11e45aa85130336 0x17bc357802f0016) (w 0x3e3201ac0711c62 0x3dec01a80e98d5e 0x1adc1548950806b 0x2c35786bb1022)) (q (w 0xe4457b801082b7 0x251c0ad8e308427 0x1c401780351ef6 0x52c31682dc806b) (w 0x3a435d86af1022 0x93e22c89ea82b7 0x32bc0a4815b0069 0x90417b40358d72)))) (q (q (q (w 0x16d420682588293 0x1e7c27d823100fa 0x36fc417820b0292 0x214c40b83cf1006) (w 0x2ecc17d8dd90bee 0xc1c43d886710ee 0x18fc5aa85dd0d3e 0x90423c85db0c9a)) (q (w 0x9c403386508293 0x75c61f8c911822 0x1d1c3ce85f701ea 0x56e6ec881b0e3e) (w 0x230c13ec1450a79 0x14ac4ce815b82b6 0xa4e6ec85f70c5a 0x9243cf801705ed))) (q (q (w 0xa4c50483250462 0x90423c85dd07da 0xdb43cf82f6802f 0x19ac2e88fab0462) (w 0x139c5cd83c10c4a 0x1c7c55587951056 0x1aec171877f151a 0x26bc4d9862d0692)) (q (w 0x1a7c0a480f5002e 0xac017824108f2 0x1c4356803505d6 0x52600586b6802f) (w 0x14dc0be81910ce1 0x2bdc0f280110c4a 0x3cbc1c7864d10a6 0x22f447e8eeb18ae))))) (q (q (q (q (w 0x524437887b0dca 0x200c35682eb0056 0x20445298289102e 0xc1c43741498d76) (w 0x20440a48349132e 0xc1c43388770d76 0x15c42ef4149928e 0x82c04c82cd0022)) (q (w 0x22544238de115ee 0x1041c78aa308b2 0x23f46db8eeb18ae 0xc1c00486e5117a) (w 0x27bc102815a82fb 0xac0be8adf0512 0x204452986ad05d6 0x3d47a0871f146a))) (q (q (w 0x206c3a380090292 0xbc00b89470d76 0x20441278071006a 0x5c0a489470d76) (w 0x240178071006a 0x324408f8c1082b7 0x26cc4d681d7023f 0x269c31682050ab6)) (q (w 0x52407a888502b6 0x1d1c38f8a530512 0x1aec40d88110f3a 0xac0048017128e) (w 0xd401786ad05d6 0xbc038806900e2 0x1f64316833c802f 0x174183853110d6)))) (q (q (q (w 0x3834330800d000a 0x1ae423c85dd0bb6 0x27446ec802f0482 0x4aa006c6ad1346) (w 0x344e483c7154a 0x268c4e88dd91022 0x1ab401a80170d1e 0xa0a006c6b900e2)) (q (w 0x1ae419140179516 0x100424a84bf064e 0x318401ac02f001a 0xc1c01a87a880bb) (w 0x1a7c19e407180ba 0xd435689c7164e 0x45c17b412b80e2 0x7bc4598c11072e))) (q (q (w 0x271c4e689d1011a 0xbc12086ad0d76 0x95c4e8408d81ea 0x2347208b2701fe) (w 0xd402e80710256 0x32ba01ac0350422 0x3ce402ec6b9060e 0x1c601a802f001a)) (q (w 0x16ac1df813b05ed 0x22cc65784950482 0x3eac11881d706da 0x189433585d10756) (w 0x20ac2738b9b0782 0x2a3438f8aab0f2a 0x18b435d82e30efe 0x1ae434f833d0692))))))) (q (q (q (q (q (q (w 0xbc24a8f390d5a 0x47c459408d81ea 0x27344c08db70766 0x1aec40d87470f3a) (w 0x81465786e50d5a 0x1c7c19e88850ab6 0x17c435d881b0c5a 0x21ac07a808d1392)) (q (w 0x274420986b900e2 0x1ab4017800d1e72 0xd479c868f006a 0x3601786b9001a) (w 0x4474b80df09ed 0x138c6e182210782 0x21c16c820305c2 0x209441d871f14e2))) (q (q (w 0x1b2c0708e091056 0xc5c1348b2d0fba 0x2ecc4a4894f110e 0x17c62e86af0692) (w 0x1a7c604824107ee 0x904718802f001a 0xd6006802f1812 0x195c02fcc7b12b9)) (q (w 0x1c618386af005e 0x195c0388c7b10f5 0xc5c57a4071805e 0x236361894f1662) (w 0x23406fc2410bb5 0xd403883490d5e 0xbc00683690cae 0x195c06f805e806b)))) (q (q (q (w 0x108202fc6af06d2 0x3401a805f164e 0x1abc3834035805e 0x17e017800d1812) (w 0x1c63338c8d18f9 0x17d40388f991b9d 0x258c4b4805f12d6 0xd6017800d006a)) (q (w 0xd202fc85d129d 0xd6017800d192a 0xbc32b8c7b0679 0x30241208cae80e3) (w 0x8d4046411f8d72 0xd240178b27023e 0x342ff86af00e2 0x90465c4071806a))) (q (q (w 0xbc35c8caf011b 0x84401a800d00e2 0xbc0068f9d006a 0x3404f885e801b) (w 0x1ae44ac89490792 0x253a01ac00d0602 0x1abc00680350602 0x1a7c25f895c806b)) (q (w 0x1c4495818680e3 0xc0420985cb064e 0x3401a84950802 0xefa038c6af005e) (w 0x76418988a90d7e 0x3c842d482211076 0x294c38f87dd05ca 0x1aec1d686690f92))))) (q (q (q (q (w 0x2c0453181fb0486 0x3a3442f88871646 0xc045d984130b96 0xbc193800d092a) (w 0xd403886af0a96 0xd600683010742 0xd400683010a4d 0x340178a6d0d5e)) (q (w 0x18943f48810806b 0x51c3698b310d76 0x5434f8aaf1d92 0x1bcc1ce8eeb06b6) (w 0x1f45598114802b 0x2640618283033a 0x392a038c5c5098e 0x15c038883b00da))) (q (q (w 0xe2c61d82cb06c2 0x171436d87a113b6 0xfa44a8847916aa 0x1aec40d88110e8e) (w 0x8342028f8d1292 0x544ae8bb3110e 0x3e740048e8d10be 0x41404f83010de6)) (q (w 0x1abc017800d006a 0x257200ac69d001b 0x3400a803585a6 0x258c7e4896a802b) (w 0x2c0462886ba820b 0x253c18b86a31256 0x3400a82d30d86 0x1aec6788810802b)))) (q (q (q (w 0x253c35189611662 0x31ec01a82d3192a 0x3401780150cae 0x1e404283be802b) (w 0x26416680cc806b 0x1abc00a407983ea 0x456006868c802b 0xc046574015802a)) (q (w 0x1cc0a18060823f 0x3172030c40b0486 0x4ae006869d05a6 0x1da20a4c00d0d45) (w 0x8a43ad876107b2 0x294c1f487b1004e 0x204440c834d02f6 0x7442f86bb17ba))) (q (q (w 0x209473286c70aaa 0x2524580895117b2 0xac4a289431662 0x3ce416989470d5a) (w 0xbc00a800d0292 0x3e7408a86af0256 0x341338015005e 0x3434f89c4801b)) (q (w 0x3f942e385ea802b 0x12143e8841f0ce2 0x31542ae87650902 0x28d43908539191e) (w 0xc1c43481ef1ed6 0x1c7c4dc897d137a 0x1ec44088a171036 0x205c401881914ce)))))) (q (q (q (q (q (w 0x2684254897f0d76 0xd0400689b71382 0x560068965002a 0x4562008495097d) (w 0x341a0802f002a 0x16442a7867e802b 0x161c65583710a72 0x12a42fb845d0e42)) (q (w 0x299c362412b83be 0xdc41bb881901a2 0x26e44bf8d7f0d76 0x26841938a6310d2) (w 0x31cc45881df0256 0x25f44de802f0482 0x1c0c1a0800d1382 0x1ae400a86c30692))) (q (q (w 0x83c0068965136e 0x85c1364015801a 0x34180834081a3 0x195c06f4015802a) (w 0xbc27480148293 0x110200ac00d0682 0x14dc3b984a30936 0x189414182b70ce2)) (q (w 0x200c0f28af70752 0x205c447833b0f3a 0x371c39a826f1036 0x2a8c326897f1bb2) (w 0x75c62b836d071e 0x22f447e869f1342 0x36dc4da81471162 0x15843568eeb0082)))) (q (q (q (w 0x26f401780090dca 0x21a44e0801512fa 0x322020c00d060e 0x1d7c17082e317ae) (w 0x75c13b87351402 0x1c7c3ce85f70692 0x37644088a1f1036 0x3247d988b08193)) (q (w 0xc0479c80691342 0x9044e08015137a 0x27141838869005e 0x34107800d0082) (w 0x547ce800d0682 0x341a082d3005e 0x2b416282b0801b 0x56331823d0732))) (q (q (w 0x13da017c0571751 0x1067b285050816 0x56e63983030e05 0xc120bec14509fd) (w 0x153c62d41879206 0xce0b980328323 0x30f4250824d0f65 0x3cf406d868883f7)) (q (w 0x7ec3b842058dde 0xce45a941fb86e2 0x8461a186ca841f 0x1c441a8811b1ae5) (w 0xc12114c2eb128a 0x1a5436f423586e2 0x141422b87b6847b 0x1dda127c1170aca))))) (q (q (q (q (w 0x1f42d7425780da 0x12cc67e428980e6 0x3479d8ec68527 0x200c32742a98d92) (w 0xac6350800c855f 0x1c4415e8a011e69 0x1184072867b1fca 0x93c0c78c5502a2)) (q (w 0xbac01586c50192 0x206c3a3879d09e6 0xeec40b88030f62 0x299c58487210a72) (w 0x62403580671032 0x63e35d81ef0952 0x208c00684df0cbe 0x1c0c639862f05a6))) (q (q (w 0x1f3c36486b90562 0x326434142c38552 0xb8608c865085bb 0x1c7c3ce82711822) (w 0x2802171c6bb1036 0x1c4479a836d047a 0x1ac17180e51fca 0x206c3ce818900ce)) (q (w 0x8f635d88171006 0xb0e6e882c31d0d 0x1ae4350870319f9 0x260a171c00d0966) (w 0xb8c16142e58d4a 0x6540b784f68587 0x15e404d807300fa 0x1462039c2d91b86)))) (q (q (q (w 0x299c1a78ce90aa6 0x184c12b42e39032 0x126440d871f0312 0x39a402d850485f7) (w 0xc4e04a89ce80b7 0x1b0434581dd10a1 0x211a18dc14b12ee 0x15bc0ee8623132e)) (q (w 0x544076845e864b 0xd243458325076a 0x206c3a388110296 0x141c18d8dd10d76) (w 0x223219ecfc3022e 0xd246b88fb9064a 0xcf44b189b3115e 0x1e7440881170a0e))) (q (q (w 0x3f0c35d881b0e8e 0x21340ee889a864b 0x26bc45f8d3f1ae2 0x3f0c3cf832512e6) (w 0x1aec40d87470d92 0x300408b82a90f9e 0x97424788fd0912 0xb0c00685071cbe)) (q (w 0xc9635989588553 0xaa600682a90d51 0x93c2208f891bbd 0x8458481910622) (w 0x2d1c0ec86c5083e 0xac4a788a90952 0x206453387b109e6 0x2eba19ec9450d76)))))))) (q (q (q (q (q (w 0x2adc44343418412 0x3945854351929e 0xc4436281550322 0x206453381d91bbe) (w 0x1aec40d8747027e 0xa2475280c0827f 0x4f40a18b1b02ba 0x2c6441d813f1152)) (q (w 0x1d1c279802b129e 0x45c4a286bb1036 0x4f6004800d04d6 0x50e16a82890625) (w 0x2c240c4806b049d 0x1ec40ec813f0622 0x12a435d881914ce 0x2c640a1883a827f))) (q (q (w 0x1afc50285af022e 0x22a461d840903ee 0xac4a78351027e 0x1aec40d874709e6) (w 0xaa20a1c477128a 0x3f3444a42a98ae6 0x64436286a508d6 0x76450b8a670622)) (q (w 0x318c43e88111032 0x378c7638ab70d76 0x3c5c27e86a109be 0x6427982eb0056) (w 0x172c79d808505a2 0x17b401882c30826 0x12cc63c86c90f3e 0xb9400682a90a12)))) (q (q (q (w 0x64600686a9001a 0xaa64438a351285 0x250c45483490255 0x1abc4a2802b12ba) (w 0x36141d085ef1ef6 0x340c88cd309e6 0x7a417142c38562 0x96e5eb825a85a3)) (q (w 0xadc033825f0c26 0x7bc29182770312 0x12a40648e910692 0x25644a4895d1286) (w 0x206c38f879d128a 0x6440068cd31c62 0x1aec4088a1f0c3a 0xe8435782b10586))) (q (q (w 0x340c88cd301d2 0x572161c09f0313 0x20ec19e801506b2 0x102c20f806d00ce) (w 0x4f4135850507da 0x2574254814306a2 0x334c4ac894910be 0x340c881890d42)) (q (w 0xb0c35d88190f62 0x3a41d086af0012 0x3a6006819119a6 0x250c580828112a1) (w 0x13c41e086af12ba 0x42c35282830abe 0x27c350819b061a 0x3a40c885071b2e))))) (q (q (q (q (w 0xa14154409f801a 0x32441d88a91e86 0x300408b80690d16 0x1a844ae84f30056) (w 0x42e004800d0a0e 0x1bcc23e8a33110d 0x376440d871f0216 0x25644a4885f12ba)) (q (w 0x64428386a119a6 0x1abc04f800d01d2 0x3a63528946813f 0x340c88cd3013e) (w 0x3cec350887a813f 0x2152085c00d013e 0xd24381812b18e6 0xbac01586b90d86))) (q (q (w 0x218443b821909e6 0x334c433810b10da 0x3404f8f3b0322 0x31cc0c788c28217) (w 0x1c0c4f189771366 0x334c26f86b90562 0x42c006809f0322 0x4f41588a08827b)) (q (w 0x2ca409588b6827b 0x1a945cd8bd71312 0xac0c88cd30692 0x287c50b84f305d6) (w 0x31cc00686bb1022 0x27c35c86c30e06 0x764362813e8257 0x4ac4af89631156)))) (q (q (q (w 0xbac015819119a6 0x1aec40c8a6709e6 0x1c0c639800d0216 0x4ae04f86b90d86) (w 0x326409fc277030d 0x22fc0f78e910532 0x26544b989af0402 0xac0c88cd30256)) (q (w 0x206c3ce84f305d6 0x20645338811143e 0x3479d810b0d76 0x1ae4361870318e6) (w 0x32445a412b813e 0x4ac4ef89a512d2 0x1ae4361870318e6 0xbac015819119a6))) (w 0x3408584f3013e 0x42e04f8301027a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139103321989175),(1,1805979735667294212),(3,819742003801809029),(4,163),(5,9335133492216296300697),(6,1736825),(7,9445818456958974992544),(8,14631420108),(9,9445746393866909065376),(10,127005338362001),(11,594281344598273487363777282184),(14,1253428),(17,693328631907169929454030012421),(18,1315106069726666765),(20,262470492258846274375459053589),(21,7181353014),(23,21925111760864703105396965052742980491800378220680),(24,123709488275657),(25,66194666085139491557875764),(26,127007083085961),(29,8302007727800624390277),(31,12987070831176628543513),(32,571994797002952296987073101956),(36,10330505465492771381255),(38,4868335443787030466444542472159367),(39,574474001738252496559116836999),(40,2040039),(41,569512871704852527901645709457),(42,113262516691087),(43,8560329699926480240783),(44,126457260597391),(45,8486470661089399201927),(46,14362550393),(47,554652149333016023876988485685),(48,1040449722094067847),(52,1040455223410688064),(55,17678402926233532644006181446561602998717124935318933508104196),(56,179609875926159817745582409394634463387999843218735157),(57,596751481799333505087938134161),(58,8523301086194899755143),(59,10268852361),(60,7674624744820420255880),(61,343039356096065238184764990541848325955637),(62,9731907717),(64,10268778629),(65,389329885011952274136308944037612114558990),(66,13490004101),(67,10268844169),(68,532374972757682964120619630737),(69,13490069641),(70,132506654941367),(71,4462526301070741855843290250944529),(72,614084756272399185657342230648),(75,71334740884036637108084869),(79,1080982120283709493),(81,72543851171088151530864760),(83,584371778990724007074964283556),(84,41210936217145000792116324196542349432),(85,153825243599987664419887988331581316194313),(88,470469204716153676760165302404),(89,983009018693486852242999001106),(93,860284847150874779),(95,7140101458947501073167453675315225),(96,4462608014786254088084278891085960),(99,32038858770779429023350814),(100,2535600816102031307675343092178969),(103,61662227279252760223203473),(104,21925022515682913370462834552267274997268980310152),(105,262473513872351470606270898180),(107,11806425149670160703520),(108,1139542662221324489),(109,1153060607929049304),(110,9445818456958303461533),(111,130857454854327),(116,1080981021980041321),(119,22655416413519708907631435691055055124420672806925),(125,1085469777060004002),(126,990879339733262483),(127,8322211925),(128,86321663205428),(130,564561111289226873199542313024),(133,8855446079902736777269),(134,86321663090740),(136,1531292598890307652),(137,5756068781163868618805),(138,127008023060663),(143,16644751553),(147,1032479775496354295908254785561),(150,1116980129031184504),(152,2040001),(153,31133566511757490439618580),(159,284381915163411142192508092637931331491839840658653215),(160,824246153117728854),(163,9335133488917425873097),(164,132506722295991),(166,46525048839010822730981764006708133892),(172,136352394838070),(173,76171477301769266097545369),(178,25942836127355921462632722268036149248402267545620),(179,5030515478852723785504544193970192),(180,136354877866039),(182,227799103071303192964608630789),(186,136904298790984),(187,14315177831297999798288),(189,1032479775533247784055673954340),(190,118761685704863),(194,7010478906672111853710),(197,968387732828315801),(200,131956832133241),(201,636359516767147117257975464069),(203,41210530509533317509903960959219826808),(205,1080982672254378116),(208,71947000852865516886935463218454405140),(210,10330505474288394600455),(212,1085491219684466845),(217,37782916774043986845671444),(218,84628386424210550335725593),(219,57732185347837087536160820),(220,557121078272726585324201902213),(221,67958505452747866653790152214800703496),(222,123709689569481),(223,477901982886594815883943747725),(224,55314702657001202174312593),(226,788217906391629969),(230,614066621905435571060833452081),(231,1008893188419747873),(233,136353737015396),(238,8302007727800758542481),(240,9150287705672744706081),(242,1139540463197634717),(243,7707625168251068696956154862149636),(253,3925075450783577785286405647814001984174030879),(254,4169401061503622676497),(255,8302025743848535482513),(258,139104395993304),(263,71333117390389973095686205),(264,1711436584052023349),(265,5192923322088764118788450855149725),(267,326708294684930341953505692676495208751240),(269,5111761502976050173704969630416949),(270,1260136400722486237292116237292924389730533393),(271,64986515087325502857519249),(275,881497936615941439803562860549),(276,8215069165220513699564082417418244),(277,981896879624298639),(278,11611185285),(279,57732960079545391746261016),(280,15369281669),(281,72544035665544439613612189),(282,32154429962150614369998101988517061029858499624991),(283,100065759518744),(285,32040297616812779986280454),(286,19640277600543763294839104722732702187530729283609),(287,1139543209158131869),(288,15503646887),(289,15503515783),(290,1121520016971981000),(291,12986944728737325260817),(292,15369347237),(293,8486475169635620995239),(294,12986944720490987782175),(295,29963181039689357290073312498640416895888104022020),(296,140753596367067),(297,126458064961591),(298,1387177410411536413),(299,2271810634803806764752606127603721),(300,1044931881714614408),(301,517280375533245178580447869423022504034310),(302,123709488275654),(303,32038858770779428822024222),(304,37782510945682611908288544),(305,1153047962941317320),(306,76473450493255292561105058),(307,1581108),(308,15385147560759206092853),(309,1080985420899664029),(310,102266259734690),(312,96725429056282854917668884),(313,1711436584655921197),(315,114859759342582636816474144),(316,8855473083910932652182),(317,1878069770264682541),(318,127008022913183),(324,131951194415241),(326,571993588077164205907767476360),(328,1878069768452743188),(329,9445813956108126691529),(331,1396146124343336982),(333,84566322259478138890712066092735627650650727017267220),(336,140750441775266),(337,614065413200886801227185823809),(338,626459623230327427493937692812),(339,16980516927),(341,37783101322569309785497660),(342,5645361285776856817717),(343,4739078514648672952913756274100571299570466860),(344,2072697),(348,15436791929),(349,11806479192864682352657),(354,11879702673),(355,633898146417930431326113570884),(356,16644776003),(357,12953460909),(358,11879686289),(359,16174686381),(360,13909408034861166895133),(361,1499188),(362,12953460881),(363,16174817457),(364,16174686353),(365,8302025743298309890193),(366,29231426697018210614844962595620083348570378592281),(368,29231292883012466368212186667717929857543634468868),(372,1139543211976663185),(376,4612122911576070422557),(377,1121520016703348919),(378,8302025744948517216416),(380,63144820480370397701593152072028954656),(381,2311164167957669016306953170960032499330774889303699095577),(382,9335169525954070257737),(383,136904230830134),(384,1581239),(386,3925101313739088668212658934113614508121653279),(387,1499289),(388,1085491220020060320),(389,13134568225872584286281),(391,136902150586440),(392,12987070831177366765599),(394,170157800778038081394164535987384625602564),(395,9298113876332685008950),(396,13318932063474063417350),(397,188589342030527820522345976206323501368234149505343510),(398,2039961),(399,9298199461219823001693),(400,633901773564598933445609275549),(401,1116998272919207989),(402,131953610063975),(403,127008023060633),(404,2039991),(405,8892344074404870987929),(408,1040445326866243729),(409,16711860310),(410,8855405546411947974813),(411,8301958157964865118341),(416,39881383643390443759082513017571754120),(421,1026935627428962436),(425,4612194981816908029997),(427,2515281253486273311524908765011996),(428,869298643609600157),(430,4612194978516762591264),(431,1139514621251829917),(433,39216931961709172784092778260320165908),(434,1139540462862344349),(435,1445708812404367385),(436,16175145191),(437,9298023808194401632309),(444,254447438494006092497924071500942832394249528083144713),(446,3136252754899148898312),(447,869299742987010207),(448,106115691282594),(449,76473450326597913736921245),(450,16175145161),(451,126038929310911355553382460),(454,1080981019094589574),(457,309519165776233375327597371445),(458,118761685508243),(464,123157517115488),(467,71334740861516989099909253),(471,72844901921767358175920288),(472,66196658585731821204684957),(474,711654513232584737),(476,4612172460519565484064),(477,544997683828957251),(478,1878069767647240212),(481,4612122914324513988633),(485,116556286443604),(488,563000534513197081),(491,8043753310768690602117),(495,1013428677172764817),(496,1031444175261311109),(497,8449599696438547390597),(498,1026937276964864197),(500,1878056575655550996),(501,9150553418602596302968),(503,3579060206902842753046),(505,16980517071),(506,3468379739159299039239),(508,29319845709400527020957716),(510,126039667306772343313571913),(511,37783101313542317509124113),(514,1153045214095024288),(519,136903425581140),(520,14020088505352818434077),(523,693321382484719265042930016276),(526,37782510914143669815861273),(529,1008893188150665249),(532,9150296712871999447073),(533,66498890031626076663390340),(540,12839492374438441771036),(541,136904298913975),(542,12138466567739165966416),(543,1387177408666705956),(544,15053020595190753755202),(545,32154296157679423470220414865566514355998795612191),(546,140754200428750),(547,14020088499305101885472),(549,16712081641),(550,9298244508218461790415),(551,11806208971389683359769),(553,118210788843673),(554,29318849481633906582274068),(556,15385039467770274029593),(557,136902083575872),(558,36573843402994766265679903),(561,1135034114724331710),(566,8560320689428623818916),(567,1531270604227944453),(568,1139543211977146573),(569,7895909108658213396501),(572,15638257893),(574,9445746394417000358045),(581,9335133491666540036253),(584,5030582340612753309935096401281144),(585,15638241481),(586,15638257865),(594,119988581118641326698717193),(598,84627943648315083336130577),(600,277323052425788736680382013444),(601,118211795869897),(602,139104864895076),(604,37782916796577929578946591),(616,1139543211641413805),(620,6653437518339196800118881595760708),(621,2150098845719631791801134525636612),(622,1117003217701371920),(628,16175128759),(634,4462664967283202742408972254486662),(635,9798992004),(645,37783101282034714451451936),(656,8892344039765556953224),(657,36573843402994766131363865),(658,977398225181523992),(662,4612194980714644938772),(663,10330469431197724491796),(669,1121464484452958272),(670,127005875232918),(680,12986944719391476154397),(684,2150173130585465956269840052797468),(689,564567156804165031434153787524),(690,14647012049144898576388),(691,123157516968032),(694,132503634845858),(696,72239811696550850480668805),(699,72544035647530041037004953),(703,106389641527147772424486943),(704,74960817123381101785448533),(705,8194373286363085913980289862074388),(706,36573843402999164714557457),(707,4464580493531446640672),(708,309519165702374330993159348249),(710,1535796196772585492),(715,262472306053458110236139733022),(716,262472003637517751443241058334),(720,12986944727638216351775),(725,1044962120633344135),(726,614065412020146542477396090902),(727,131951194325124),(728,1085491220020134096),(734,9187564039927376830671),(740,6653244428708837631189820144926745),(742,7674633752569565028492),(748,8302030245798761136152),(752,11806425149670294986797),(755,9298194958170220077161),(757,1387137824704372755),(758,7969952819826344042629),(765,8892253969423082332296),(768,8052809881137044388154088483864581),(769,1387177408666705940),(770,8052809881137044388154088483897365),(771,4612100396326914007069),(772,127008962560166),(773,127008962560183),(774,6493974577307047788679),(776,309511307094160942554939645977),(778,8486511197329034125408),(779,9445872496854424797341),(780,131955757621360),(781,130854166036642),(782,1711506409751666741),(783,13577884612119143186529),(784,15385147554160794050585),(788,8560081978854546145413),(792,1878069770600488980),(793,3136216737647471829014),(795,37480722248663321169739820),(798,16175128751),(802,1135039063399366828),(803,139104865665144),(804,9150666049822886010953),(805,29319845686869884097708052),(810,1035948325315731656),(815,126454441386014),(818,1080995317645164718),(822,7933059331129169125523),(831,2292174755704676234238833057022001),(834,7527127353974299271318),(835,1878109354898235477),(840,37782068079683264107937804),(846,2072628),(849,1876020),(851,8322482228),(852,1744948),(863,968380033428332691),(866,12987016787981033013279),(868,15436529785),(870,837766849014022289),(874,279806487811076218048559325214),(883,111225344864159682557124625),(886,968361341596360756),(891,1135012671898640437),(892,8486227440868111728656),(894,8264825944947502260245),(900,1769950938648330244),(901,1787965337157812228),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,66498779238544706425299091),(908,842261101920100502),(909,1531279404348022804),(910,3514653),(911,3547445),(912,4464621025928227135520),(913,21763099804354644795244548),(916,6420241645857945133108),(920,3481873),(921,3547409),(922,4464580475937247166496),(923,10330559504839539302405),(925,212945636025492529259076435972),(928,3449113),(930,3514649),(931,3547417),(934,3318043),(935,111225344855152483302383633),(936,27807507699133690547486740),(937,139104864895060),(939,3383583),(940,3547423),(943,3252517),(947,5111711971772292256281481385705525),(948,14352044320389790793794),(950,1783483730447679532),(952,1819512527466643500),(956,9298276022415904407605),(957,229252201357332),(961,3383607),(963,3547447),(965,10367633169960086642720),(966,6973107968236325093396),(968,1085491220020134095),(974,3547457),(975,1080982120351064196),(976,1013430876397641885),(977,1787995029609562166),(980,117657945710616),(983,14905446628856175190060),(985,14942340130748496445506),(986,10330559516384881221654),(987,14610298737421724516418),(988,118210789040275),(990,136354810757204),(992,229254349103124),(993,4612194980716792684617),(995,187470759501844),(997,29319919505397767626555414),(1005,29319845709414272392757277),(1014,3481957),(1018,307042076661112988414421516332),(1019,257520848090801439051752808456),(1025,3481969),(1026,3568273057008499690310134700855043786350411785),(1029,122406174453910658544091140),(1034,4612122903329061986333),(1040,125732454690528032190963780),(1041,126457259958344),(1048,725163654659670032),(1052,1010191112170186327141122588703),(1055,1117012568181407864),(1056,594280133237073780700680257560),(1067,2039860),(1087,1878069770868924493),(1090,11363577191111498047513),(1093,1441187618040832017),(1118,16980385982),(1122,563003284097843229),(1124,118211795820679),(1126,382842804113686548),(1128,4612194975767178092576),(1131,9187455935386055524416),(1132,309519165702374330993159118865),(1133,9150490364358582894712),(1135,123314344747336099095494722),(1136,1085491220019650705),(1137,138555176222816),(1139,136903627808966),(1144,3925101313739088702876491449669232917922283552),(1146,1085491220020109513),(1148,1387164214124249093),(1149,9150598491986426708088),(1150,16980492513),(1153,12987070831176427577376),(1158,279804977834523933116106801160),(1174,1139542661952815261),(1176,3726571094801333297157),(1177,2398355985198288732180),(1178,529902414494705247877689942041),(1186,1491011),(1195,70126220906301878401376392),(1200,8412616117600708796470),(1218,11806479192865823432736),(1221,9445818456959310561487),(1227,1878069771674361916),(1255,7637744768020833730696),(1268,62569032400989367489888392),(1273,13577312604388730724423),(1277,136354878374008),(1280,14610298723676822274079),(1282,932349587209052310),(1286,11806208974138932191261),(1288,2892057),(1289,563009333223923732),(1291,3416421),(1292,1387155418501259289),(1294,1265545583842869270),(1295,3416445),(1296,37783101264009320020279328),(1305,1387177408263856153),(1306,1387144422915022873),(1308,10268639296),(1311,3121473),(1312,1013430876934512799),(1316,209460992057364),(1317,414377898989232148),(1320,141295566651456),(1321,3416405),(1322,1878069771674361948),(1331,3514721),(1332,2892097),(1334,16175128769),(1337,16980123831),(1341,2695449),(1343,16979525716),(1344,8117414155484079988869),(1345,262470492037476332793191841836),(1347,7933005284632488460420),(1350,3416373),(1353,9445872508949925167261),(1354,279807698323500492044639010848),(1355,2793781),(1356,382843355278901268),(1358,2924885),(1359,7969952819276588228755),(1361,105015642783906),(1363,2398346974700163596320),(1364,29319845709414273399390228),(1365,3514709),(1369,120960977182867),(1370,563000534983155732),(1371,563003283292266521),(1374,4612100382582011887636),(1377,7969952819276588228756),(1379,13023815693936053395461),(1382,2213847997219260776468),(1383,4612100385331395133472),(1384,257515709381291294091886379016),(1385,136899398647832),(1388,3449161),(1389,1265562078530797588),(1391,1387177409069359124),(1393,194072191664188),(1394,4612122918174146920480),(1395,229256563884092),(1396,6862963503626974273679),(1398,37782916796576829731733536),(1399,139102919057565),(1403,77380587431177754084917405),(1404,8412616123095850721344),(1407,37782658519637950900740149),(1409,4612100385331395076128),(1410,2398355985748044546068),(1411,1531274456545533977),(1412,12987016787981905764384),(1416,1445724207446794300),(1417,4612172442924828983328),(1418,1441249191900184608),(1420,10330613570575056158737),(1421,120410818732189),(1423,37783101282028116576018457),(1424,4612100396326712680473),(1427,4612122914324849532953),(1430,563000535318700052),(1433,1441249191900200992),(1435,1387155418031357977),(1440,1116997721619628086),(1442,29319845655362828647956497),(1445,34155733486841473699938324),(1446,309519165702428384634585186336),(1447,4169401060404111065105),(1448,34156139369260889183625233),(1450,127558852731087),(1451,120960977199261),(1453,14497275927),(1456,980563370873363775201135149088),(1457,29319845686869884097691656),(1458,186930197864468),(1464,2535563671855448907461402672087084),(1467,3394583733124747935764),(1468,5571331088157394542612),(1469,154487558414356),(1472,34154847921514998585786385),(1475,1261089811427696662),(1477,57729344125858038400942105),(1482,37783101264017566357487648),(1483,15973408927),(1484,10330415389651463372805),(1486,959367336615452819),(1487,15973441695),(1488,99139849776765785417637896),(1491,235299515310100),(1492,39881383643390443131807643919503704200),(1499,186926976696405),(1500,130568600713360667660787765),(1502,1711436585461260333),(1507,4612172453920750608409),(1508,37783101282028116039344153),(1509,120960977428637),(1513,19647258394216945212899348),(1514,11806479192864883712025),(1515,1711436585461653564),(1518,4612172464368527114300),(1519,972895730502197383),(1523,9150553435095270719608),(1528,563009332753899549),(1536,123709488275606),(1537,15101075639),(1539,99136086640974748669124625),(1540,132506655170726),(1545,4612172453920750608413),(1547,1153017173662515359),(1551,106389641527147772022104089),(1553,309519165702428384634584989728),(1554,102762421323924269040902169),(1557,14647012062339038109700),(1558,123314603042287727034376258),(1566,12986944727088862855199),(1567,10330559504839942021139),(1568,27808430045344575414018068),(1569,15101075615),(1570,16980123807),(1571,515042602433362833698198765704),(1573,118761685901513),(1575,106390084249001693230407705),(1579,139103724904623),(1582,138550679928953),(1584,14362787961),(1590,544758907139040309621623595156),(1591,5030552625516973389041000359534712),(1592,9150553421901131186296),(1593,17181368479),(1596,118211795820694),(1597,16980517102),(1603,15503581343),(1610,132506655056073),(1612,11806479192865621934111),(1613,99135754568056224505602065),(1614,462799306878925532512718438117670727499780),(1617,1040449725718405270),(1621,4464580475937112850464),(1623,16644751542),(1624,72845418376549429549342860),(1625,8043748802220925706402),(1626,16174817439),(1631,127008023060630),(1633,9150557956289231618168),(1634,972895730502393991),(1636,19647332235236435579551764),(1637,132504104566946),(1638,257515709381282286892631638024),(1641,127008023158985),(1642,5030428807029197617490431284813844),(1643,11437274089914821238809),(1646,140749032407199),(1647,123159664599136),(1648,4612172442925433061408),(1649,111225787599528250737033264),(1654,29319919473846178935898120),(1658,122416283436329225825755142),(1661,1080995317645164735),(1666,140753663025311),(1674,12544240884268098854917),(1675,12986944728737324933137),(1684,16979525732),(1686,8486470661089399333011),(1687,1139534415548580000),(1688,123709487833241),(1690,118761685917903),(1695,10330505479785952755729),(1698,12544258903614410760212),(1701,140751985631415),(1705,8486529178192438960152),(1710,77380144848956865694474416),(1711,12544240884268099248148),(1713,114859759342597481028755488),(1716,1531276106215890964),(1717,100616455315606),(1718,27808430103891370167156756),(1721,10330613566177009647636),(1724,9445818456959310553289),(1725,8117540287063193264261),(1726,7969961801733610045575),(1727,36573843402994766265679897),(1729,127558852665545),(1730,118211795476633),(1735,15436030019),(1739,127008090284239),(1740,12986944727638753157151),(1741,138553901154359),(1742,123709756268701),(1743,14497276039),(1745,11806353092075787255839),(1746,11363757346092111798297),(1747,127008022716551),(1748,139104395583647),(1754,11806208974138932191257),(1760,15975272216736261414920),(1761,72845344589573134576918664),(1764,11806353092076257116189),(1772,206716307120201),(1777,138553901154425),(1782,131957436235919),(1785,9150292209824074612856),(1786,841892317876440079152028262420),(1790,127558852468911),(1793,117662039179350),(1796,12986944727637813633041),(1801,25692072022796618007052313),(1802,11806425167262682431505),(1804,12987016787981436035104),(1805,339227006414595908330892869664),(1806,136349710483510),(1807,136347495350296),(1809,1319590975911280644),(1810,111225344864159682557190192),(1811,12544276920213017632788),(1812,123709487784083),(1817,136351656902680),(1818,118761685704851),(1823,1387155418836803613),(1829,10330316306611035054088),(1834,1315079681447600149),(1835,74962108724252676436459620),(1837,15089914069593136472110),(1838,8117414157133615939717),(1844,1035941177416278183),(1851,8302025743848065704081),(1852,1711436585126060123),(1855,1711436585125765173),(1858,105014904504479),(1859,126458870571104),(1860,11806479219254303899693),(1864,96718677692073663508422681),(1868,14020088505352482988085),(1869,14905446628856040955950),(1875,1531279404347588613),(1879,53199193144132843315757192),(1881,10330320810210796642311),(1884,626464157218677831915835392145),(1890,8412417925680926089244),(1893,9150409306713055330424),(1895,9150287705672744869909),(1898,279807698175895012607363776544),(1899,14430027799),(1904,9150598491985956544632),(1906,9150598490336890331256),(1909,139103724904655),(1911,3023169),(1912,15436529751),(1914,2292184663456931848695686485114912),(1928,8855473087759223349398),(1931,968391031363395743),(1933,1535774206540029981),(1936,12987016787981905371153),(1940,1035953272043544681),(1941,1153057856330596382),(1945,4169401061503622692881),(1946,1000352269977598010409617891360),(1947,2398355985748044677140),(1948,127008694264009),(1949,118211795673241),(1952,10330505479785952739345),(1953,972895727884951684),(1954,8302025743848468381841),(1958,66498779238544706290983045),(1960,139100435710006),(1962,96717644530288697423372305),(1963,2072663),(1964,70125999545369695016329352),(1969,119687825583426245512011807),(1970,990905181410664595),(1971,16980517095),(1977,4868335444392969322969178897121424),(1980,2213847997219529236502),(1982,9150485859658302169097),(1985,864796144030818462),(1986,7342659913237203697799),(1989,15089733919008555704326),(1995,33853833920188962826453008),(1997,343040685466027991641699281211697637982344),(1998,16175128801),(2009,118209782268063),(2012,11806425149670160539665),(2013,19647258425753687946420244),(2016,1121528263711842505),(2017,1013428127954034847),(2019,1556591),(2022,13134644792563942072388),(2028,208923115102268),(2032,118210789040287),(2034,14647043593583743614985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed412c87951629 0x384087802d0522 0x1b7c1e085d509e2 0x21ec11783491082) (w 0x1a9412088770bb2 0x8f2016c00d0076 0x230c18d81d7092e 0xac4ce8a091366)) (q (w 0x3f0c28384f305d6 0x343508c01022e 0x43e4cb88b68077 0xd2408780c9070d) (w 0xacc2b886de821f 0xeac04a820b06da 0x34fc0eb884d074a 0x43c4d788bf1136))) (q (q (w 0x1c7c51a803b0692 0x206c408879d0e8e 0xbac0158cd30d76 0xb4352811709e6) (w 0x1e7c18080690d42 0x9746cb8fc31802 0x27c79d810b0a0e 0x334c074800d0322)) (q (w 0x30a016c00d0322 0xb4354403b859a 0x2a7c659402d801a 0x14242f683b1150e) (w 0x4fa034c0090966 0xddc3ce8a1f14ce 0x206c408881906e2 0xd240ef86bb08ba)))) (q (q (q (w 0xac4a489431152 0x13cc62e86af128a 0x334c0168a6d0d42 0x27e36483a1001a) (w 0x3a600686a118b9 0x16643b4824702ed 0x111c481829905f6 0xd240f78e910a46)) (q (w 0x13cc4a4894310be 0x206c3ce89450cce 0x287c30e881914ce 0xb435086bb1022) (w 0x29b407486af001a 0x346c2819f19a6 0x195c5cf826d04de 0x1b24016809f0c7a))) (q (q (w 0x3435483a10012 0x3a63528f28813f 0x1a455b8ec5112d 0x142435284fd1aa6) (w 0x42e00686a10bce 0x334c04f86a512c1 0x27e357800d0d92 0x43e00686a11bc5)) (q (w 0x1cd414c82350cbd 0x206c3ce82771956 0x240c1a48811143e 0xac35d881914ce) (w 0x363c41184f305d6 0x43c0068f3b0846 0xc044b6412b813e 0x4ac09fc6ab027b))))) (q (q (q (q (w 0x1be2095ce87013e 0x26a443888970b0a 0x9c0f385c70d56 0x97c21f86031cfe) (w 0x1e7438f8a1f04ee 0x1cd440d88110532 0xd2435d82d11956 0x4fc0e5819f05d6)) (q (w 0xac79d802d0cce 0x13fc16484f305d6 0x3f8402c81c70d72 0x43c0a28397001a) (w 0x9e04f812b1d0e 0x1d1c2788b8710a5 0x161c40d85410aa6 0x125c0068f3b0d76))) (q (q (w 0x133c0e78de31d0e 0x1a41ed8085086e 0x13f471a811709ee 0x142463c8f171b3e) (w 0xb43508027070a 0x55a013c09f001a 0x13a4013405985be 0x39a2013c09f005a)) (q (w 0x42c074410f8cba 0x27c0068f3b0c2a 0x9c2f18149004e 0x27c169809f005a) (w 0x3e743778262804f 0x9c04fc5070062 0x11f2013c00d005a 0x15fc0b2402d8de6)))) (q (q (q (w 0x2e9c1bb87dd0e3a 0x154c1a488c50ef6 0x10ac27a811281d3 0x10b4027808508ce) (w 0x14242008ca30866 0x13e24a800907aa 0x6c40d780d502d5 0x8ac065410b814a)) (q (w 0x42065c1f51b86 0xb646e180cb097a 0x4fe11885d08257 0x50e194830710f1) (w 0x164467684a50535 0x150c15b867f0eda 0x5760f784a90a92 0x1e6c3a08a67017d))) (q (q (w 0x17840ae41658f2e 0x26640aec1650752 0x3d40f789330652 0x14d40be88c082ef) (w 0x9c40fd417d8652 0xddc0f780f502ca 0x1d1c3f3873f151a 0x7bc07a87b5119a)) (q (w 0x1c7c13884da830f 0x1f9c03589990f3a 0x69c2d38ced0652 0x7bc0be8177030e) (w 0x12a40a1814b01ea 0x281a0bbc4df0b36 0x5de0bb81878652 0x3d40f7893302b9)))))) (q (q (q (q (q (w 0xac0bb8f5082bb 0xca44ae417789e6 0x152c0bb8a0b0313 0x63e20982eb02ef) (w 0x5140fa81151e21 0x3bbc3734115872e 0x45442781919c2a 0xca44608b970c9a)) (q (w 0x26c20bec59b02fa 0xde43da41af8652 0x1e743a3871f14a6 0x169c67687e70fba) (w 0x55a0e7c1ef01ea 0x1594529874108de 0x3cd422a87950f2e 0x24cc3d987b70cfe))) (q (q (w 0x73a0ebc0f503de 0x5f40eb8591093a 0x13cc175802b09be 0x5f60a583291332) (w 0x1cac33285d30f45 0x8c12f8093052a 0x11dc4428271017a 0x1e743a3871f0e66)) (q (w 0x3b544048599090e 0x193415f84af0dce 0x230408a86df109e 0x13cc175802b02fe) (w 0x3d40d783291332 0x24e0be836d03de 0x1594546822305cd 0x396c1d58bd30f2a)))) (q (q (q (w 0x30b43db867f1506 0x6be0f780f5093a 0x237c33f8e5b17a5 0x6bc0e78591034e) (w 0x24c1b8837703cf 0x150c07a81ef02fa 0x13cc175802b0a92 0x21e40c783291332)) (q (w 0x24e0c38329060e 0x1c7c11482710f5d 0x1ac0bec79d0e8e 0x169c67687e700ce) (w 0x3cd20c3c1ef01ea 0x63e3ce87470452 0x33b43f3806700d6 0x7bc07a84a90b4e))) (q (q (w 0xdc05680d083f7 0x5c427b8289039a 0x6740cc860d02de 0x20fc77a809b0566) (w 0x7ec2cc8477090a 0x23044278aef03ea 0x2c140ae8339043a 0x7bc07a859b09e6)) (q (w 0x104c0bb869713fe 0x150c2a48093128a 0x2b32068c0090a82 0x8a20aec39f16b6) (w 0x6940ab8e9b00d6 0x20243ce87470756 0x1664242815d1c4a 0x3441b98375030e))))) (q (q (q (q (w 0x7bc34b89ff0a6a 0x166c279814b01ea 0x25142a4854309be 0x104c0bb84a90126) (w 0x2b46f98eb881a3 0x2415981cd0c1a 0x15dc16680ba82bb 0x66415680610c1a)) (q (w 0x2407e83391502 0x3f40ae8f370177 0x26474280b0830f 0x1ba058c009012a) (w 0x1e6c5298ad914ce 0x1be07c87950f2e 0x57405d81870746 0x20c409a80fd0162))) (q (q (w 0x13cc10e88c1109e 0x21e44ff817f0a82 0x34404989450d2e 0x2ea43ac810a8177) (w 0x164404387e70e9a 0x213c221877108ee 0xacc15f82b70cfe 0x77c4ff817f0b36)) (q (w 0x1c6c3fa40fd868a 0x200c533867b0d8a 0x1e543cc879b14a6 0x2c141a280fd1b46) (w 0x77c25484131266 0xe9419d80fc8217 0x77c085806f0752 0x15242a186c30176)))) (q (q (q (w 0x5dc34b887913fe 0x34404989450826 0x65c6d38df280df 0x1c64502835f04da) (w 0x7cc09a8577190e 0x1bc1b683751182 0x5dc068869710f2 0x1be00484130a82)) (q (w 0x2ee02886b313e9 0x1bc068c959140e 0x2ccc066406f8126 0x7d4261809b0f3a) (w 0x169c26e884f0fce 0x5c436640fd9e66 0x26c03c8199019a 0x137442781f50986))) (q (q (w 0x20fc07e84850322 0x42e0048477093a 0x1e546158a5308dd 0x2a0c79a84550376) (w 0x237c3d987b70cfe 0x3d449985490a86 0x5760f78e13068a 0x73a085caef0215)) (q (w 0x42c46081778b22 0x384c19c815d093a 0x26c44ff81ef0a82 0x1ed42378c2a8217) (w 0x1ffc3a38a5302ae 0xe7c3b686791012 0xdcc0f780f5068a 0x7c54c418786de))))))) (q (q (q (q (q (q (w 0x1d1438881570042 0x160c3bf811b024a 0x3d40c38a190c66 0x396c2c1401f83de) (w 0x127461680218f66 0xdcc36f864d003e 0x1a5c4ff810b06da 0x15242a180f503de)) (q (w 0x5a200fcf51128a 0x1a5c4d88879064e 0x1bc0498f51003e 0x9c200fc09301a2) (w 0x4aa037c79d0e3e 0x5a2049c06303ea 0xf1c549835f058e 0x185c4f689b1107e))) (q (q (w 0x1a7c37183f30706 0x7c34b839d12b6 0x24c42740d18012 0x2c12049cf4102ae) (w 0x342085c8df1cb6 0x7e004801f047e 0xd7c132865b13ed 0x20fc31d8a930bd2)) (q (w 0x1b8c1f9861713da 0x7c00485e30d3e 0x346004823f073a 0x3444d8839d0705) (w 0x346004823f0012 0x7c06882fd1361 0x3b5c50e8d728257 0x21e407a85dd0472)))) (q (q (q (w 0x1acc4fb83270802 0x61e095801f0bc6 0x9fc2f58d450c6d 0x2f433b80650e76) (w 0x1cc440181570046 0x1e645468a530e82 0x121c22a87950f2e 0x193407e82bf1c2a)) (q (w 0x4545cb883f109e 0x12740bb88c115de 0x3d4085893308ee 0x13cc0c3895b0286) (w 0x27fc00f85490d86 0x104c0688a071332 0x8446f40238256 0x1c42010c5490a86))) (q (q (w 0x46c0928aab1d4e 0x286431985830efe 0x23e4615406581ea 0x3d43a3871f0f6a) (w 0x20247138676817b 0xe7c3b680bd0f92 0x12746948065068a 0x1b7c07a864d0042)) (q (w 0xdbc460858110f2 0x26644ff86c306ea 0x79a010c36d140e 0x3d42a4854306e2) (w 0x27dc2f284b480cb 0x23040a28cbf140e 0x256c0a1806501fb 0x27fc00f80230042))))) (q (q (q (q (w 0x104c0688a071332 0x194c33b40218256 0x2cdc0ae85c3093a 0x2a34401887913da) (w 0x1e543cc83270d3e 0xdcc35983a913ee 0x4ac4cc89ff003e 0x3445038021056e)) (q (w 0x179465f89f68047 0x3d422a8117096a 0xddc07e40658286 0xadc011895b00ca) (w 0x344503801f0042 0x62c00b40218256 0x4b4044851715de 0x137442788791182))) (q (q (w 0x840f881ef03be 0x7c2f180d10256 0x21c200bc6970012 0x5c53f401f8d66) (w 0x86359895a802f 0x546d3838d1d71 0x1c7c51a40238012 0x27dc2f281d280cb)) (q (w 0x22742a68a7e8113 0x387a00bc697002e 0xf5a068c9f70d66 0x13fc1cd83eb1796) (w 0x118c6cb83070c7a 0x13cc43c8d850a4a 0x22742cd839d01a2 0x181466440d19386)))) (q (q (q (w 0x9343db824f01fb 0x2b643a08a67044e 0x1e543cb879b142e 0x15142a783491d22) (w 0x164470d410b83de 0x2a0c01e849907e2 0x3ec137809d045a 0x27fc1d3883f1796)) (q (w 0xbda01ec0091332 0xf45f384f700b6 0x197433e86811a5a 0xddc1b886db0dbe) (w 0x27b42f4810b06da 0x27fc35284ef09da 0x26c44fb81ef1332 0x227406889fb1182))) (q (q (w 0x15142a589c30aa6 0x150400b8a0b0a9e 0x4643008564807b 0x299c12687b701fa) (w 0x3a443cb879b0e82 0x3eca02dc1ef0692 0x2767f08b97021e 0x330c1eb865d0dbd)) (q (w 0xf402d865506da 0x26c44fd809d1182 0x15142a7899913fe 0x154c06889c3113a) (w 0x150400b8a0b0a96 0x1244561883e807b 0x14244648c4b0762 0x37c4ad409d8012)))))) (q (q (q (q (q (w 0x26644ff805b06ea 0x3ee32b83691362 0x9f40a5839d0645 0x27401e80fb1182) (w 0x15142a7854101a2 0x154c44e854b1386 0x261201ec0171416 0x256c460837503be)) (q (w 0x80c0b08307026a 0x1ffc3a7884f010e 0x192431389970f2a 0x149408486a513da) (w 0x281c1a484f310f2 0x1a9415589ec81a3 0x19fa07dc6dd0c9a 0x338c2d38671090a))) (q (q (w 0x200c53386271cfe 0x1e6c4f68649143e 0x261435287950f32 0x26644ff80fb06da) (w 0x7bc50384a90692 0x3ee4e189b101a2 0x2f9c0708fbb12b5 0xec441f85011586)) (q (w 0x14240ef8c4b00d2 0xcd446040fd8012 0x3ec2848d7b01fa 0x270c44e803d0e06) (w 0x154c1a4854f0a8a 0xe742a08a0b0a96 0xc5a01ec0170b36 0x152c1e583290d66)))) (q (q (q (w 0x3ee00b803d0d36 0x3d4319880b0b05 0x62207ec633024a 0x3ec02889f90d66) (w 0x174200bc03d002e 0xb3c31c8249014e 0x2411f8382807b 0xddc1b881ae814f)) (q (w 0x159a07dc49d03ae 0x35e412241098652 0x34d4222410b8df6 0x2762087c6eb0b66) (w 0x45602881098212 0x9b474280ad0309 0x240fa87190ece 0x45600b8114815b))) (q (q (w 0x4ae25d84c70021 0x42c00884c50b61 0x43a085c5110b7a 0x454085c10b0a22) (w 0x4563a9810f8a82 0x1bdc096c0b50399 0x2d5c559867b012a 0x3b9424b834b18da)) (q (w 0x213c0ee820b1e8a 0x265c3ca87ff1f72 0x1a944f686490c4e 0x27c1c68a0709e2) (w 0x45450583491b3e 0x270c01885071362 0x5c4f0839d0a82 0x213a08ac10f10f2))))) (q (q (q (q (w 0x57643c84ad05d2 0x5de2568a7b180d 0x1e402987b90511 0x14e004821f059a) (w 0x273c026809509ed 0x42026c2890416 0x3b9402680cd0136 0x42026c2890416)) (q (w 0x7e418486ef01ba 0x3bac62b821281bb 0x367424588bd0dca 0x820c2c00903f2) (w 0x2e044278ee500a6 0x7e443c80f51362 0x6145058349140e 0x14e4fb8d9d01ba))) (q (q (w 0x31c41f08fd908e9 0x2d942e841878022 0x61c05682490c82 0x1dfc38f8aab1056) (w 0x2d54008809b1b4a 0x2e0442784791dca 0xd2407a839d00a6 0xbd44d8858913da)) (q (w 0x6145058a0703f2 0x150443c8d9d01ba 0x5c08789e1022a 0x8fc3108a0a80a7) (w 0x3e744fb86b312b6 0x26c442784ad0e7e 0x2443c81a911c2 0x125c2e984d88137)))) (q (q (q (w 0x16e424587a70872 0x3f9410587090fa2 0x30fc427806b00ce 0x1cfc3d5817706fa) (w 0x27b43248459078e 0x51c34f86e51362 0x5fc4cc84f30d86 0x26c503887901ea)) (q (w 0x45402988c10852 0x43c2a0801713c2 0x5440558156815b 0x1e5439f83a50756) (w 0x27fc4d880ab8522 0xd2443c80f51332 0x124c1ee813e81bb 0x2f241ff89ed0c4a))) (q (q (w 0x331471a884f09ee 0x256c06e850f05b6 0x2b450583491f76 0x2304214809b140e) (w 0x21e408a80f500a6 0x43c00b89e10a82 0x26e04385fa80a7 0x5c4f0832b00a5)) (q (w 0x50a056c10f0a82 0x2d401d40dd8296 0x2a0404a86f706d6 0x14fc6cf81790336) (w 0x34bc2da8f451dca 0x38a403b8513040e 0x11e45aa84d68077 0x2f5c4fb89ed1e72)))))))) (q (q (q (q (q (q (q (w 0x35f427b83370d66 0x3eec3ca80e1143e 0x213c0ed82bf0752 0x34bc50583490076) (w 0x3744ad83751c52 0x23040568a070b6a 0x14c28982071a62 0x43c4f0839d0a82)) (q (w 0x262c0084053802e 0x2b637a847101b6 0x282c2ab809f1385 0x2784029889d015a) (w 0x2b62a0810f002e 0x155c5058b8b1179 0xd1c05685071386 0x14c44e887903c2))) (q (q (w 0x2b6087801713c2 0x1a8445e8b8b1385 0x14b44f640db868e 0x282c2ab89c30d4a) (w 0x3b40568a0701b6 0x5c4f0887903c2 0x43c029889d068e 0x447ce8654815b)) (q (w 0x16c43c884cb098a 0x2c2478cfa81bb 0x37447e88bd09fa 0x2c444f641158a26) (w 0x7441ba8985028f 0xfac460895b07c6 0x270c6008d851e76 0x281c08a8a0b0aae)))) (q (q (q (w 0xd1c056851301ba 0x43c4f08053113a 0x25da00bc541002e 0x14e4b289690a96) (w 0x1cfc3d58ba1029d 0x43e1628eae815b 0x1d0a029c69b00a5 0x2b340a88343055e)) (q (w 0x1a5c0988052822b 0x37d43384053802e 0x1cfc3e48809151a 0x256c32681b5017a) (w 0x164453986d70f6e 0x150c4cc89ff0b3a 0x189469480f50a92 0x15042a6889d06ca))) (q (q (w 0xa7c11d40bd83b2 0x6b41778047065a 0x89435983570362 0x2a343ab8783166e) (w 0x6d4319873f0e7a 0x256c05e81d90242 0x1b0c4ff8a070602 0x11e4ba854d1a52)) (q (w 0x11c00484d11995 0x270c5288c451182 0x27842a086c30d42 0x14c43c801712ea) (w 0x3f946158154808f 0x25403e80c0817b 0x30600481f71e9a 0x5bc38a81bf0329))))) (q (q (q (q (w 0x40e00481f70206 0x26c44278f7d0fed 0x5e62848d7a829f 0x1204324843d0b91) (w 0x3042cc89b1090a 0x27fc279819f066a 0x61e3528a071332 0x3e2c104878d1e99)) (q (w 0xfb456880671efa 0x21e44cc80070a0a 0x1a9432483010826 0x7b47e38a948317) (w 0xe2c0608187109e 0x26c43248a070952 0x62a0c3c6a502f2 0x164422087b70aca))) (q (q (w 0x12a400c899913fe 0x76450381791362 0x53a0c5c8791182 0x1dd44f982c1016e) (w 0xa74139870f1506 0x287c4018e7f19c6 0x2a542d387dd0fc2 0x61c46081d90316)) (q (w 0x26644ff801712ea 0x189c2a2854f10f2 0x192450384a913da 0x227435281791362) (w 0x282c2a589c30aa6 0x150402989e1008e 0x13dc7c28504816f 0xe2c35f81f718e2)))) (q (q (q (w 0x19c414e8304829f 0x1f9c5de8e7f19c6 0x1d0c3a38a1f1006 0x5e631384a90e7e) (w 0x287c0d58e7f02d5 0x1f9c3ee80a50eb2 0x11dc2c886c50682 0x3e2c00184410e96)) (q (w 0x18c03380e505aa 0x2c640aa8151109e 0x1924313893102f2 0x27fc20987bd13da) (w 0x282c503889d1332 0x230409089e103b2 0x10bc24b81148007 0x22446d80e106a6))) (q (q (w 0x19b456183d513ee 0xec44f6883f009e 0x1a9428480690966 0x153c4cc80031362) (w 0x4840ec8a070a8a 0x230443c830112b6 0x154c44e80b7029e 0x11c505854b1386)) (q (w 0x14c00b897513c2 0xc0401040038012 0x226536804793ee 0x14c00b89750006) (w 0x4601895a8007 0x1a9408985628003 0x300c52085b3000e 0x270c01885071802)))))) (q (q (q (q (q (w 0x282c2a0889d0aae 0x5c4ba86f30002 0x119423640078006 0x92402b807109ae) (w 0xe041c582cb06c2 0x5a423c8b550db6 0x256c379820d080a 0x1c2029c0090602)) (q (w 0x1414150805506c2 0xfb416a84bb0db6 0x1eac6038419109e 0x27b432483c707d2) (w 0x141c4e180f500a6 0x10142db84971362 0x1bcc003820d0f42 0x5c4ba88790a82))) (q (q (w 0x1e0048a070006 0x25d40018f9d008d 0xc0858007002e 0xe00b8a390a82) (w 0x20ac208862703a5 0x28cc1e1871f1386 0x29fc6228cd4800f 0x56407681e30006)) (q (w 0x5e44e89e110f2 0x282c5038355000d 0x21e444e89e1002e 0x189c5248410800f) (w 0xd5407686a513da 0x25403e89e8802f 0x7dc05781c718e2 0x5c4574404785aa)))) (q (q (q (w 0x11c72e807d0682 0xdfc16a81f71e86 0xfe446040538012 0x3d44f08003188a) (w 0x56443c86a11386 0x1c6563831480af 0x304638810309ed 0x31c403e8166814b)) (q (w 0x2bc023850506fe 0x184052826b080e 0x29600481f7109e 0x53c060804704d5) (w 0x7b4460884f0716 0x1c458440af83b2 0x308c3a3805880e3 0x3c844f687e7169a))) (q (q (w 0x29435289b100da 0x281c43c800319a6 0xbbc14f808280b3 0x3f943a4876d06f6) (w 0x287c13d81550422 0x3943c387470eb2 0x2c2432587e70fba 0x26c2036c1210952)) (q (w 0x164460806d19a6 0x281c4cc89ff0006 0x1c202cc87902fe 0x32fa036c4a90a16) (w 0x1b44d880f516f2 0x281c00180591386 0x119c029405990f2 0xb5429a84d3042e))))) (q (q (q (q (w 0x18943138e5680a7 0xdc02984951426 0x1b6c06681930072 0x3d427b8359012a) (w 0x18400a8289008e 0x270c1c586bf05aa 0x7b405788c1109e 0x5a402c81cb03b2)) (q (w 0x282c00388790006 0x244f08a0700ae 0x2d8a003c08902b2 0x26c44278f7d0956) (w 0xe60428628806f 0x12cc1d885790021 0x11e0048509013a 0x3f439f816d1731))) (q (q (w 0x14e07683470f82 0x5c02bc6a11415 0x27fc00180531386 0x281c43c81ef1332) (w 0x1c443d78f34802f 0x55c0d2811b00d6 0x12a40f7864b00de 0x307c3f387470f3a)) (q (w 0x2d3c1768d3e80a7 0x307c3f38747109e 0x1664ba8a071362 0x8e2bd802313f5) (w 0x335c35982b70299 0x8c02c406d889e 0x39403688c105d6 0x1e743c3874701e2)))) (q (q (q (w 0x270c0f78c1f0fce 0x281c4d8805301ea 0x27fc4cc89e112ea 0xd245ca40238006) (w 0xc4d880231416 0x27844ba8a0703de 0x1acc02789f68047 0x142425983b10022)) (q (w 0x4940be404f8012 0x3c8432587e7158e 0x3d40f78b4f095e 0x1e42e6826c80b3) (w 0x16a40588719092e 0x7d400c8ac718e2 0x4940c740198012 0x16646b48b770f92))) (q (q (w 0x38642d185a9093a 0x8a2036c0f503de 0x1d1c79a87b5024a 0x7bc03687e70f3a) (w 0x1db46158b7680db 0x3f41b78373068a 0x13cc0cf801900da 0x213c07a81ef1332)) (q (w 0xc4ff8a0700b2 0x3d402c84dd19aa 0x2274011804f1386 0x7bc4ff8003002e) (w 0x1c4ba8a0710f2 0x29fc381401793c2 0x230200cc4df18e6 0x10c035801905c2))))))) (q (q (q (q (q (q (w 0x7bc325806f02ae 0x307c3f3879d0e8e 0x25d44d88a070952 0xc4ff899913c2) (w 0x12c48681d28047 0x256a025c06702aa 0x3a6c06b40198032 0x6446083771402)) (q (w 0x12c388870b1e6a 0x7bc01180f101ca 0x1f9c3ce874712b6 0x25d44d88a07183e) (w 0xc4ff899913c2 0x6458389c28033 0x26c460f87dd14a6 0x27844ba8a070006))) (q (q (w 0x282c0d08bb88033 0xc35289ed0d42 0x3b4503899913fe 0x1f1c583402390f2) (w 0xd1c07680231386 0xa4a011c8790006 0x2bb425784dd051a 0x1c0c4f683490c4e)) (q (w 0x1a8435285091416 0x25d450381ef0006 0x3272025c00913c2 0x13e3ee8ac714a6) (w 0x213c24b80790381 0x18c0278f210b52 0x2dec3da81570086 0xc279819f028a)))) (q (q (q (w 0x2407a895b1332 0x16a461e80fa809f 0x55a02cc1ef1c32 0x1c7c52987b506f2) (w 0x1f9c3ee879d0e8e 0x3d402788c100b2 0x8c44e804b1386 0x5c4ad80190826)) (q (w 0x26644ff8003140e 0x21e4003897503de 0x2ad4505401793c2 0x25d41a380030d42) (w 0x6643c889d01da 0x1c740c080ef0305 0x16b471f81210efe 0x7bc00180191386))) (q (q (w 0x22740768975068e 0x3543a8401990f2 0xef402b40238e76 0x13cc011404b8e7e) (w 0x20e2011c9990006 0x13e2d185510b42 0x1e7403784db1b91 0x464389804f0fce)) (q (w 0x55c021806b0046 0x27fc001804b0a5e 0x3b41a381ef1332 0xa9c709402392ea) (w 0x2c9c505834703de 0x227400c80231386 0x278443c800712ea 0x24a00cc9b1002e))))) (q (q (q (q (w 0x3eec39f88c11636 0x16a2011c3490ef6 0x1e6c3f385a305f2 0x1cfc3a28747143e) (w 0x31c40588cb0809f 0x32c039807d0022 0x15e16c8b1b03ea 0x23041ba858b00b5)) (q (w 0x240c427849700ae 0xc70485a30b52 0x282c0f7899913fe 0x8c0708ae30d42) (w 0xc3508a0b0692 0x8e4f0897503de 0x18ec54984c90641 0x1b8c1f98617107e))) (q (q (w 0x3d459380371416 0x7bc00180231386 0xbac4d889e112ea 0x1e410f40238012) (w 0x16a40d384971182 0x1f740318e910b46 0x1dec0a881570f2a 0x7bc0278349006e)) (q (w 0xde00480031332 0x16a4427849700ad 0x31a02bc0031c12 0x3a441d582111ac6) (w 0x1f9c3ee879d143e 0x27fc001819f00ae 0x8fc505834903de 0x2ca02bc00912b6)))) (q (q (q (w 0xc4402d87b7034e 0x13c2d189030b42 0x136c0aa405983de 0xeac6b1837704ae) (w 0x1f743ce8a1f1d22 0x15c46080590fce 0xdc07080f101ca 0x8fc5058349009e)) (q (w 0x7bc4cc89ff0006 0x26c433389e112ea 0xde004802312b6 0x270c593823f1415) (w 0x256c4f08975006e 0x1c00b80190046 0x31e200cc00910f2 0x25d4025852f022e))) (q (q (w 0x292c4e1402381da 0x25d41a380030046 0x11c44e402381da 0x29c50540378046) (w 0x25d401b89c3164e 0x5c00c8023113a 0x1e00389e110f2 0x21e407680031569)) (q (w 0x1c0008a0b06aa 0x141c0164017913a 0x392a00cc017000e 0x102011c84f1efa) (w 0x3b8405a8251000a 0x27a477284c700aa 0x54c03180cd02ce 0x754427809916f6)))))) (q (q (q (q (q (w 0xb2c46081211882 0x1b6c1c083890716 0x3d4379830112b6 0x21e400180191386) (w 0x1c4ba8017041a 0x3d45bd40058012 0x66004826c802f 0x2a8a016c00906bd)) (q (w 0x2460b40378012 0x11e004861a8083 0x2bda025c0090e51 0x240e0404f8012) (w 0x1660048eb880af 0x337202dc0091e85 0x241d740678012 0x1b600481e480d7))) (q (q (w 0x6da037c0090ad9 0x2401940718012 0xc1e8889c8013 0x1c4ba80011416) (w 0x18c290403390f2 0x8c090809902a6 0x32d403580171182 0x270c07a8ab50672)) (q (w 0xc019820d001e 0x1c38080011416 0x21e44ba800505ae 0x282a007c97502b2) (w 0xc44e1800117e2 0x4c106889d0c4a 0x1c0416b83851aba 0x25d4002800f0996)))) (q (q (q (w 0x36c0034001800e 0x444e887903c2 0x1d7c0128abc800b 0xe9415b832f0eda) (w 0x1e540c0818317aa 0x2e9c3bd88d10e3a 0xc2df80051416 0x3b40f08a0713fe)) (q (w 0x444e834710f2 0x29fc3e38c24800b 0x21e407689b10006 0x27b4000889d068e) (w 0x282c31381b2801f 0xd1c00289ed001e 0x4001889d01da 0x962002ca0710f2))) (q (q (w 0xb3414585d70baa 0x82c01b85050916 0x213c031895b022e 0x5dc0568c411ada) (w 0x230421480f5078e 0x61403689c308b2 0x192435088fd117a 0x1c001869f13da)) (q (w 0x281c4d888790002 0x2c844e1400f800a 0x1bdc0c6812c8027 0x3d946ce853f0cf6) (w 0xe34008849718da 0x3d146cf83df03ba 0x200c7dc884f0416 0x3a6441588270f3a))))) (q (q (q (q (w 0x1a944f686490c4e 0xd2400985070ade 0x281c002800f1416 0x41ce80070006) (w 0x1a002c9b110f2 0x282c009800f813e 0x1443c80030d3e 0x3c6c61240178002)) (q (w 0x270a011c8791362 0x5c4f68023001e 0x140008003113a 0x282c3528012801f) (w 0x21e400080030d3e 0xf1c56d815c802f 0xc35089c301ea 0x8e000800710f2))) (q (q (w 0x1c283856f01b9 0x27b40118a0b0026 0xc002800f002e 0x164d888790002) (w 0x143c102800701b2 0x282a007c007000a 0x4001800f165a 0x1401889c301ea)) (q (w 0x28e4000c879000e 0x40b48e1c800b 0x1a940a38a0c800f 0x3614505800f9182) (w 0xc3ed89c314fe 0x22741a381e90002 0x281c4d884a9000a 0x4e0008e1d13c2)))) (q (q (q (w 0x189c5068a3f1d31 0x1a846c28a0b1182 0x281c00186a513da 0x72200bc001068e) (w 0x1b7c0c08ded02c6 0x23041b6871d026a 0x38fc7dd8b050efe 0xc00b89c301ee)) (q (w 0x38741a381e90002 0x444e89e1000a 0x8e1938000802f 0x3a009c013002e) (w 0x11e409f400f9b0a 0xf041e3862513da 0x3c4e186071826 0xc005819b1416))) (q (q (w 0x26c40008513140e 0xc1c002895b068e 0x22740098001000e 0xc406c87788017) (w 0x29b4005c0130016 0x418189fb12ea 0x3d9c005400f92ea 0x20544604013800e)) (q (w 0x278450580011b0a 0x3c0098779113a 0x1a007c0011c3a 0x2c00780139f3a) (w 0x36a4027883e8017 0x3e1f986e315de 0x5e25581f115c9 0x282c0b080e11659))))))))) (q (q (q (q (q (q (q (q (w 0x1c641ca800f00ee 0x400181f3026a 0x102c282400f8016 0xce30489ec804b) (w 0xca01bc40b08a5 0x23040ef8aa9078e 0x37cc2058243006e 0x278450384a901c2)) (q (w 0x2019c50d1386 0x1234496403782be 0x16403c82cd0186 0x13e38c80190162) (w 0x1a14502857d032d 0x213c043804e80b3 0x6402c836d169e 0xc6438719005a))) (q (q (w 0x2784003800b0002 0x2d54017402d940e 0xacc42783fd08f2 0x256c1ba8da3169e) (w 0x1f743f3879d060e 0xb446081df0b52 0x1c28689c30066 0x1401b80010016)) (q (w 0x26c44f08a070952 0xafc6d1402f8006 0x21c183884f12b6 0x16a43f3879d005e) (w 0xcc01688c103be 0x12a4003800b0006 0x281c00280370002 0x242016c9b113c2)))) (q (q (q (w 0x273c269807b08ce 0x37cc16680b100f2 0x2d340698aa6805f 0xd240f882bf169e) (w 0x213c043802e8067 0x9bc59680f90066 0x321c0ad804112b6 0xdc00589ff0006)) (q (w 0x94002839d0e06 0x14344e1802d1416 0x26c44f08a070002 0x77c5724025800e) (w 0x282c1a480251182 0x281c2548003005a 0x964f080051362 0x16c083808102c1))) (q (q (w 0x368c4ad402d83e6 0x16a43f3879d060e 0xbe0ef80010006 0x270c53f80d11415) (w 0x278400580010296 0x80c5db81608067 0x1f744278a53010e 0xcc01785a9057e)) (q (w 0x9401688c103be 0x12a400580010006 0x278400289b1140e 0x273c15284d2804b) (w 0x26141598a0b019a 0x1e7410180951b46 0x16a45a787e7109e 0x256c6f981df06ea))))) (q (q (q (q (w 0x4dc1f588c100ee 0x9409a812f0272 0xc50384a9000a 0x27844d8800b0002) (w 0x1c5368974804b 0x5e1a48016805b 0x106c2fc80430631 0x1e143d582ef0832)) (q (w 0xf041f286870b7e 0x30242e883ed0472 0x14141478287092e 0x21c7cd807913da) (w 0x2c4067836d15fe 0x38400b884f0136 0x1bc00c8a0b165a 0x195c38c863d18f6))) (q (q (w 0x2c4cc800303e6 0xb41b486670ba6 0xc1c4ad89b113c2 0x14344e18007004a) (w 0x1e544c240178002 0xdd47b38a0b04d2 0x270c00b88c103be 0x256c4f0802d0a1a)) (q (w 0x1c0008025060e 0x77c1ba8ace802f 0x3c50588c10692 0xb400180171ece) (w 0x94183895b13c2 0x282a007c0070002 0x77c1ba8f671606 0xb400781351182)))) (q (q (q (w 0xc012830712b6 0x3e4f080070002 0x200bc03b1ee5 0x3b8400b40259a62) (w 0x1c0cd83371b2e 0x400582070a26 0x3c0028025073a 0x1c011800f0026)) (q (w 0x2594029894a8003 0x26f44be81310652 0x2562002cb4b1382 0x2592003c0bb0652) (w 0x12a407a813104c2 0x21c40a182368017 0x4e0008051001f 0x26a200bc1310001))) (q (q (w 0x2a747e640238d66 0x2012c3c709d6 0x1a64000402d8d2e 0x25dc0828964805f) (w 0x3d400589c48067 0x1a6c01981ef000a 0x4001802f002e 0xca41924005805a)) (q (w 0x14003400b93ea 0x2522002c0130002 0x402883290046 0x1bf46af4005800a) (w 0x1a6c0004007936e 0x21c419482368027 0x8e07a8024802f 0xbe4b68b211375)))))) (q (q (q (q (q (w 0x92019cb21136d 0x27644db89d70dfa 0x2594011896a804b 0x25442c4894a8047) (w 0xbcc01780230d66 0x9437586db0262 0xe4a011c0510d32 0x4c44378861078e)) (q (w 0x8c43888690d32 0x2a5c6d2402380a2 0xf1c4b984eb004b 0x1a6407a89eb0262) (w 0x4c01188771382 0x4001802d11c6 0x5d44d24013800a 0x1600280010026))) (q (q (w 0x2009c56b0021 0x25b2002c005063a 0x8e35980510262 0x4c4016c3291285) (w 0xde0458f58805f 0x1a4473403b8782 0x8e01180008083 0x10e6cd8b2704a5)) (q (w 0x13e34d869700a2 0x3f04027803313c5 0x14400f869b0d2e 0x400280030046) (w 0x8e34b8188803f 0x3a40d184a70b49 0x60415b832f04be 0x1e543ee871d0756)))) (q (q (q (w 0x3b446283bd174e 0xca40208945110e 0x23441a484f30056 0x26ea019c02303de) (w 0x1445938033081e 0x2b4c7e082ff0046 0x14001801f005e 0x4028800b0002)) (q (w 0x2222002c001063a 0x116a005c625041e 0xce41b1401f8262 0x3d401e86390492) (w 0xc2c005883c8047 0x1fb464d82551432 0x1f1411087ab0e3e 0x357c09981270f92))) (q (q (w 0x8c4b58af90bd2 0x10744558067059e 0xb44b280f512c6 0x7c098886112da) (w 0x1ba4225869b00a2 0x4c446b82628017 0xc27986e90016 0x2e002800100a2)) (q (w 0x7e4a5805f12b9 0x8e4dd8b2713f1 0xca434b8043003d 0x2c34d859b00a2) (w 0x1444131402f8002 0x1a019c6e900a2 0x26dc4eb89a5004a 0x1a6c34b88e30066))))) (q (q (q (q (w 0x2c001802f0d32 0x5a001c001000a 0xe000800300a2 0xe2003c329003d) (w 0xe5412584f7059e 0x19c5ef8d051a96 0x145430786e900a2 0x22ac20e802c8017)) (q (w 0x104c187853b12ca 0xc005869b0cce 0x1a00bc001000a 0x166c00b80230d66) (w 0x434d869700a2 0xb646238036800f 0x85402a8f830116 0x101421d84ff0db6))) (q (q (w 0x104c18781a90996 0x312c30786e90cce 0x422005c00b0a2a 0xc0058051000e) (w 0x1440078001000a 0x6000831d0002 0xc044ba4003995e 0x1ac44e940058006)) (q (w 0x190423a40078002 0x163c795400b8142 0x11047c58acc801f 0x97a00bc3f507de) (w 0xeac14c82bd04b6 0x1e7438f8a1f1d22 0x1f9c3ee8123023a 0x3c1fa85a7002e)))) (q (q (q (w 0x274c4ff89990a8a 0x288425482eb0002 0x2e540f78349140e 0xc0f78a071362) (w 0xd242cd839d0e06 0x44e98f571416 0x274a00bc879000a 0x130c04b400f801e)) (q (w 0x7d441f85af0436 0x2c6c5ce833100ea 0x2b9c3ca82dc803f 0x2a52011c62703de) (w 0x8c24e87cb0906 0x3702011c62703de 0x169c3e587e7008a 0x19bc589402583de))) (q (q (w 0xee42208f8b004a 0xb61a481ef159a 0x943f387231b81 0x8c016849d0d8a) (w 0x3c4072801f1182 0x27fc4cc8acd01c2 0x189c1dc841313ee 0x2c9c4e186a513da)) (q (w 0xd240fe884f03de 0x44e9839d1416 0xe3400f4023940e 0x8c09188c100ea) (w 0x227400781fd109e 0xc2a0854f0aa6 0xd242cd839d0e06 0x282c43c8b271386))))))) (q (q (q (q (q (q (w 0x1400089d31eae 0x3e4fb8017140e 0xacc4608b9d18dd 0x299c1d5889d1b32) (w 0x20a4427879d00ca 0x1b3c24b84af1056 0x27b4313800f15da 0x2c9c4e180170d4a)) (q (w 0x281c7ab8a0b0692 0x140f7800113a6 0x3e003800310f2 0x191a00bc00713ed) (w 0x134427401f8002 0x2c4c50382b3057e 0x2c6c35289ed0c4e 0x2b34076889d173a))) (q (q (w 0x3b2c04b883e8047 0x191402380570cc2 0x4ac352804d059a 0x15bc5ce8b1b109e) (w 0x1443c81e103d6 0x3c4f0801f0006 0x278443c8a070046 0x282c1a48003001e)) (q (w 0x3de2011c005003e 0xd2405540258692 0x3f946e0882a805b 0xbe2ac87b70d9e) (w 0x2b9c66687951009 0x189c01784a3078a 0x39435289ed0c92 0x3c2c98595005a)))) (q (q (q (w 0x27fc214802509be 0x26c401188c11332 0x1400f8a0b0692 0x44e98879140e) (w 0x2c4c7b18ce0804b 0x1c2c35289ed0c4e 0x2b341fa80f101ca 0x8c4608429004a)) (q (w 0x281c4e989ff1332 0x282c1a4800110f2 0x26c44fb8005003e 0x48c29e88c08047) (w 0x21e44e98023022e 0x8e4fb80030002 0x105c47d81ff1181 0x137439f8957099a))) (q (q (w 0xffc1488495109e 0x146c4f680e10c4e 0x27dc01186a50146 0xe7443c8a0713a6) (w 0x3c4f08001000a 0x1e003801f1416 0x45c0948b410385 0x213c5ab8ee4803f)) (q (w 0x26c42988b810b6a 0x15041a480f5140e 0x2c842ab889d03f2 0x270c07f800510f2) (w 0x278400089d3000e 0x37b45cb4023801e 0x2a403f8095018a 0x7ac119884f037a))))) (q (q (q (q (w 0x1ad44ad8acd072e 0x22740fc834901ea 0x274c07f8b210aae 0x3fa012c9e10002) (w 0x8c4765402d978e 0x1e421280570ba2 0x17f4427860b09ba 0x22744f6802d0c4a)) (q (w 0x2b340f58b210aae 0x256c07f834901ea 0xb600089d30d6a 0x19dc27c847b0b2d) (w 0x31bc21882b307da 0x1ffc326813b0782 0x11c02b84e70f9a 0x137403c858d0522))) (q (q (w 0x39dc0168627092a 0x2b340f5884f099a 0x266401286b512b6 0x155407a8a0713fe) (w 0x67c2a083490a8e 0x3fc5908557113a 0x964f0800113a6 0x45c094827912b5)) (q (w 0x20fc1ee800a805b 0x16ac6c180190b5e 0x15a005c5fd1bfa 0xd41ff884f00f2) (w 0xb400589ed0c4e 0x256c0b78173037a 0x45c094801f0e32 0x281c0fc8023004a)))) (q (q (q (w 0x22742a0800f13c2 0x1443c8b210aae 0x274c00389c301fe 0x10a4308400b8002) (w 0x270c07f800b1182 0x44e98005000e 0x284468b400590f2 0x7b475940079632)) (q (w 0xda406f80028017 0xc1c00b80050cae 0x3bc419940038006 0x600180510002) (w 0x600083290005 0x271a001c4b70021 0x1abc0004005926a 0x40138c60801f))) (q (q (w 0x5e15880008023 0x275400cc6ad0001 0x5e0008027002e 0x35aa00fc027195d) (w 0x2c6c23b83d70282 0x272c44885990482 0x1ab40cf8001004e 0x1ae40138533001a)) (q (w 0x205c401861f0776 0x4455b85f70826 0x2c242a287211206 0x46ec881914ce) (w 0xc044b34023802e 0x187c01388b30192 0x104c6ec88171006 0x8c35680010bee)))))) (q (q (q (q (q (w 0x8e0088001002e 0xe5c361830108c5 0x7bc0088017027a 0xc0445540258046) (w 0x8c0f781d9004a 0x401386190022 0x337a008c0010d56 0x1ea40088001004e)) (q (w 0x2752008c001004e 0x8e00080270d42 0x9c56f8c4312cd 0x376440d871f0002) (w 0x44000800d0046 0x1d9c04a8140804b 0x2e74144807900ae 0x210c095800f129a))) (q (q (w 0x9c6218967011e 0x15bc0fc80e10d86 0x11cc000800d1636 0x340118027004a) (w 0x259a008c0110002 0x273435c80c9023e 0x9c4598001004e 0x3401180110002)) (q (w 0x4600086ad0002 0x1864011c0270001 0x1ea2008c0010022 0x44012c001004e) (w 0xb601389ca8023 0xaa017c0271299 0x9c4b3402b8d5e 0xc04357802e8067)))) (q (q (q (w 0xba019c0010066 0xb41b4800f0292 0x9c4e340358002 0x1ab401a8010806f) (w 0x4600086ab0002 0xa01ac0271391 0x9c4d140038986 0xd0c5eb8e028073)) (q (w 0x35fc36a8811143e 0xd42f886bb0a46 0x1404686a513a2 0x5c1a4859b0046) (w 0xe4019800f005e 0x4008802b005a 0x111c36280288047 0x206450f829114ce))) (q (q (w 0x17c435d8bdd1022 0x274401a835d0c4e 0x9c002808d0d4a 0x2c9c007802f0046) (w 0xe4019834903de 0x166c008802d0056 0x43568001002e 0xca002c0010d56)) (q (w 0x4a007c0010d5a 0x1a9447a844d0abe 0xec4214013870a 0x189c2f883ff17ba) (w 0x146c01883490002 0x8c35280348047 0x27440078017092a 0xe400280370062))))) (q (q (q (q (w 0xae400c80010022 0xc400b86c30026 0x4401c8005006e 0x400680190002) (w 0x1740004005804a 0x60008027000a 0x413340058d46 0x4600082d2801f)) (q (w 0x25d2009c00110ad 0x4354400f801e 0x400e8e32802f 0x1e0c14b8a828033) (w 0xea439e878b1932 0xdd405f8165187a 0x168c627847b0242 0x36d200ec1ef1206))) (q (q (w 0x4353402382ca 0x9e00086ec804b 0x1a72014c0010095 0x4080402b8002) (w 0xbe000810c805b 0x1c2018c0011ca9 0x400440338002 0x2601784f68003)) (q (w 0x2782006c00d1385 0x43c014402f806e 0xa2409580b100f2 0x6e40e2403583f2) (w 0xd403c8c710052 0x7e401382890256 0xb400440279b3a 0x842e986c88013)))) (q (q (q (w 0xcfc1b783a48043 0x4442e08e78805b 0x21fc50f8a530b32 0xde1b98f54806b) (w 0x168c627849f0069 0x30ac00587470fce 0x152c5298d1519ea 0xb401b876d0ee2)) (q (w 0x2a01ac2bb03de 0x1cfc39b82291856 0xdc3b8876d006a 0x2e0f782bb005a) (w 0x2e400d847b0961 0x55c01f85a304ea 0xa8c39f87dd17aa 0x784318869106ce))) (q (q (w 0x155c1a7814b1d9e 0x82006c00d113a 0x1e4014401b8022 0xe0458003002a) (w 0x222c01682bb11e1 0x1d143a3879b0fce 0x1c69f858b0b22 0x2d82003c12103de)) (q (w 0x1e743a38a1f017a 0x38c3f387dd056a 0x2d1470482f101d6 0x562a981ef0956) (w 0xb41d583731f2d 0x3e5a010c34f1b92 0x1f9c2278787052e 0x594003833f069a)))))))) (q (q (w 0x1e0908023003a 0x16c231803309fd 0x26c429a80071182 0x27fc4a2839d192a) (w 0x282c333814b12b6 0x5c18f80190796 0x195c63d8f9d005e 0x7c4e9801b13ee)) (w 0xf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,986375740105851025),(1,8523377657284169801873),(2,229),(3,9150670528136228814913),(4,10537312390),(5,239463847423919212697241063403535065143890668329050129),(6,5030562515434990457849727179825177),(7,16643981376),(8,183),(9,249),(10,2535541382889411637715663235260433),(11,213),(12,16644489240),(13,2031719),(15,16644489337),(16,435582201118127720759798657704861586661392),(18,1015928),(19,614090803336728688611342557304),(21,253),(22,11806479192865622122528),(23,136354475016278),(24,160531650748437),(36,10330505465492771381255),(48,1040449722094067847),(189,1032479775533247784055673954340),(435,1445708812404367385),(485,116556286443604),(500,1878056575655550996),(532,9150296712871999447073),(551,11806208971389683359769),(604,37782916796577929578946591),(645,37783101282034714451451936),(804,9150666049822886010953),(831,2292174755704676234238833057022001),(840,37782068079683264107937804),(928,3449113),(950,1783483730447679532),(961,3383607),(993,4612194980716792684617),(1040,125732454690528032190963780),(1087,1878069770868924493),(1132,309519165702374330993159118865),(1186,1491011),(1227,1878069771674361916),(1322,1878069771674361948),(1331,3514721),(1332,2892097),(1423,37783101282028116576018457),(1448,34156139369260889183625233),(1464,2535563671855448907461402672087084),(1551,106389641527147772022104089),(1597,16980517102),(1638,257515709381282286892631638024),(1641,127008023158985),(1643,11437274089914821238809),(1804,12987016787981436035104),(1809,1319590975911280644),(1860,11806479219254303899693),(1895,9150287705672744869909),(1936,12987016787981905371153),(1948,127008694264009),(1998,16175128801),(2034,14647043593583743614985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1a441d582750041 0x3b3c1a78367002a 0xf2c003889d001a 0x31ec0f78a0b002e) (w 0x199c7ce8657005e 0x27dc4ad89ff128a 0x640a5801f0036 0x5600f8024800f)) (q (w 0x7670c887f0fb9 0x7bc016867f089d 0x8452a87948043 0x189c25c858b0b22) (w 0x2c5a840218a96 0x2005c54b0c4e 0x600180610012 0x213c7908a690015))) (q (q (w 0x7401088c10002 0x27fc4a280150a96 0x274c4fb895b13da 0x281c0f7801b0796) (w 0x6400b801f000e 0x142c0124001800a 0x27b40f780011362 0xf2c0038a070032)) (q (w 0x1400d801f002e 0xadc5b887c28003 0xfa40738fe48007 0xc24d8821199a) (w 0x113c74482b70eda 0x4841e38627005a 0x124711400386ea 0xd3407980e70062)))) (q (q (q (w 0xfa40bd874119ae 0x1e543cb8783132e 0x230421480030f26 0x192446c884f004e) (w 0xac79c8a0b1362 0x5c1e58001005e 0x256c4f689ff128a 0x52c4e9801b13ee)) (q (w 0x7c0038a070032 0x334c0064001800a 0x20a45338c1f1362 0x27b431385530d9e) (w 0xe002889d069e 0x5c4d88b1f0795 0x54001802f1e72 0x1c5038001113a))) (q (w 0x27dc4f689d30032 0x1ad4002801b003e 0x4c008801f12b6 0x400f800e8003) (w 0x130022 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h92 h111 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z813,Z4157,Z813,Z813⟩,Z1799,Z2679⟩,⟨⟨Z181,Z3942,Z181,Z181⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2893⟩,⟨⟨Z491,Z4013,Z491,Z491⟩,(R u92 Z1425 92),(R (R Z2220 u105 105) u123 123),Z3310⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,(R u127 Z1583 127),Z2378,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R Z1844 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,(R u21 Z1144 21),Z2022,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z518,(R Z4031 u20 20),Z518,Z518⟩,(R u92 Z1442 92),Z2263,Z3341⟩,⟨⟨Z736,Z4103,Z736,Z736⟩,(R Z1627 u28 28),(R (R Z2456 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3907,(R u1 Z89 1),(R u1 Z89 1)⟩,Z971,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨Z379,Z3978,Z379,Z379⟩,(R Z1203 u20 20),Z2049,(R u92 Z3097 92)⟩,⟨⟨Z555,Z4048,Z555,Z555⟩,Z1506,Z2329,Z3434⟩,⟨⟨(R Z772 u111 111),Z4120,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1712,Z2553,Z3708⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u127 Z2849 127)⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2135,(R u127 Z3291 127)⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1540,Z2358,Z3495⟩,⟨⟨Z789,Z4138,Z789,Z789⟩,Z1757,(R (R Z2646 u113 113) u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z817,Z4163,Z817,Z817⟩,Z1809,Z2683⟩,⟨⟨Z185,Z3946,Z185,Z185⟩,(R u85 Z1108 85),(R u101 Z1985 101),Z2905⟩,⟨⟨Z498,(R Z4019 u20 20),Z498,Z498⟩,(R u92 Z1429 92),Z2251,Z3319⟩,⟨⟨Z700,Z4087,Z700,Z700⟩,(R u127 Z1588 127),Z2383,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z904 u20 20),Z1851,Z2765⟩,⟨⟨Z331,Z3965,Z331,Z331⟩,(R u85 Z1168 85),Z2028,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,Z1447,Z2267,Z3359⟩,⟨⟨Z745,Z4107,Z745,Z745⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,Z983,(R u101 Z1894 101),Z2803⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,Z1216,Z2053,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z559,Z4053,Z559,Z559⟩,Z1513,Z2340,Z3445⟩,⟨⟨(R Z776 u111 111),Z4125,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1727,(R (R Z2562 u49 49) u58 58),Z3715⟩⟩,⟨⟨⟨Z152,Z3929,Z152,Z152⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z2871⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2142 u41 41) u58 58),(R u127 Z3295 127)⟩,⟨⟨(R Z642 u5 5),Z4070,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1546,Z2365,Z3517⟩,⟨⟨Z793,Z4143,Z793,Z793⟩,Z1761,Z2650,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,Z1817,Z2691⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2909⟩,⟨⟨Z505,(R Z4023 u20 20),Z505,Z505⟩,(R u92 Z1434 92),Z2255,Z3325⟩,⟨⟨Z710,Z4092,Z710,Z710⟩,(R u127 Z1595 127),Z2391,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,Z925,Z1867,Z2770⟩,⟨⟨Z343,Z3970,Z343,Z343⟩,Z1180,Z2034,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,(R u85 Z1475 85),Z2273,Z3395⟩,⟨⟨Z749,Z4111,Z749,Z749⟩,(R u92 Z1649 92),Z2477,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1030 92),(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨(R u1 Z408 1),Z3987,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1222,Z2057,(R u122 Z3196 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4057,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1517,Z2344,Z3454⟩,⟨⟨Z780,Z4129,Z780,Z780⟩,Z1734,(R Z2590 u113 113),Z3745⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3933,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R Z2880 u64 64)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R u92 Z1372 92),(R Z2165 u105 105),(R u127 Z3299 127)⟩,⟨⟨Z647,Z4074,Z647,Z647⟩,Z1556,Z2369,Z3524⟩,⟨⟨Z797,Z4148,Z797,Z797⟩,Z1771,Z2658,Z3800⟩⟩⟩,⟨⟨⟨⟨Z35,Z3863,Z35,Z35⟩,(R u21 (R u1 Z836 1) 21),(R Z1839 u44 44),Z2698⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,(R u21 Z1131 21),Z2016,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z513,(R Z4027 u20 20),Z513,Z513⟩,(R u92 Z1438 92),Z2259,Z3333⟩,⟨⟨Z721,Z4097,Z721,Z721⟩,(R u127 Z1599 127),(R Z2408 u63 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R u37 Z1873 37),Z2792⟩,⟨⟨Z365,Z3974,Z365,Z365⟩,Z1192,Z2045,Z3052⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,Z1500,(R u37 Z2278 37),Z3424⟩,⟨⟨Z761,Z4116,Z761,Z761⟩,(R u37 (R u1 Z1666 1) 37),(R Z2485 u111 111),Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3921,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u37 Z1908 37),Z2838⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,Z2061,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z593,Z4061,Z593,Z593⟩,Z1529,Z2351,Z3467⟩,⟨⟨Z784,Z4134,Z784,Z784⟩,Z1751,(R (R Z2641 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨Z177,Z3937,Z177,Z177⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨Z479,Z4009,Z479,Z479⟩,(R u92 Z1421 92),(R (R Z2192 u41 41) u44 44),Z3306⟩,⟨⟨Z654,Z4079,Z654,Z654⟩,Z1565,Z2373,Z3563⟩,⟨⟨Z807,Z4152,Z807,Z807⟩,Z1791,(R Z2669 u20 20),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z4158,Z814,Z814⟩,Z1800,Z2680⟩,⟨⟨Z182,(R Z3943 u20 20),Z182,Z182⟩,(R u85 Z1105 85),(R u37 Z1970 37),Z2896⟩,⟨⟨Z492,Z4014,Z492,Z492⟩,(R u92 Z1426 92),(R (R Z2221 u111 111) u123 123),Z3316⟩,⟨⟨Z697,Z4084,Z697,Z697⟩,Z1585,Z2379,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,Z900,Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3962,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2023,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z519,(R Z4032 u20 20),Z519,Z519⟩,(R u92 Z1443 92),Z2264,Z3351⟩,⟨⟨Z740,Z4104,Z740,Z740⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3908,(R u1 Z90 1),(R u1 Z90 1)⟩,Z972,(R u101 Z1889 101),Z2799⟩,⟨⟨Z400,Z3979,Z400,Z400⟩,(R Z1205 u20 20),Z2050,Z3158⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,Z1507,Z2330,Z3436⟩,⟨⟨(R Z773 u111 111),Z4121,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1723,Z2554,Z3710⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u85 Z1061 85),(R u37 Z1915 37),(R u127 Z2850 127)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 Z3292 127)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,Z1541,Z2359,Z3496⟩,⟨⟨Z790,Z4139,Z790,Z790⟩,Z1758,Z2647,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3853,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z818,Z4165,Z818,Z818⟩,Z1811,Z2686⟩,⟨⟨Z186,Z3948,Z186,Z186⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2906⟩,⟨⟨Z500,(R Z4020 u20 20),Z500,Z500⟩,(R u92 Z1430 92),Z2252,Z3321⟩,⟨⟨Z704,Z4088,Z704,Z704⟩,(R u127 Z1589 127),Z2386,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u20 20),Z1857,Z2766⟩,⟨⟨Z333,Z3966,Z333,Z333⟩,(R u85 Z1169 85),Z2029,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z538,Z4037,Z538,Z538⟩,(R u21 Z1449 21),Z2268,Z3375⟩,⟨⟨Z746,Z4108,Z746,Z746⟩,(R (R Z1632 u28 28) u64 64),Z2472,Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3912,(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,(R u101 Z1895 101),Z2804⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,Z1219,Z2054,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,Z1514,Z2341,Z3446⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,Z1728,(R (R Z2563 u49 49) u58 58),Z3716⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,(R u85 Z1069 85),(R u101 Z1935 101),Z2872⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,Z1341,(R (R Z2143 u44 44) u58 58),(R u127 Z3296 127)⟩,⟨⟨(R Z643 u5 5),Z4071,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1548,Z2366,Z3519⟩,⟨⟨Z794,Z4144,Z794,Z794⟩,Z1763,Z2652,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,Z1818,Z2692⟩,⟨⟨(R Z272 u5 5),Z3952,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1128,(R u101 Z2000 101),Z2910⟩,⟨⟨Z506,(R Z4024 u20 20),Z506,Z506⟩,(R u92 Z1435 92),Z2256,Z3327⟩,⟨⟨Z718,Z4093,Z718,Z718⟩,Z1596,Z2395,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,Z1868,Z2771⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,Z1182,Z2042,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z544,Z4041,Z544,Z544⟩,(R u85 Z1481 85),Z2274,Z3399⟩,⟨⟨Z751,Z4112,Z751,Z751⟩,(R u92 Z1650 92),(R Z2482 u111 111),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1032 92),Z1905,Z2816⟩,⟨⟨(R u1 Z411 1),Z3988,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1223,Z2058,(R Z3208 u125 125)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4058,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1518,Z2345,Z3456⟩,⟨⟨Z781,Z4130,Z781,Z781⟩,Z1735,Z2594,Z3746⟩⟩,⟨⟨⟨Z173,Z3934,Z173,Z173⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R Z2881 u64 64)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R u92 Z1373 92),Z2170,(R u127 Z3300 127)⟩,⟨⟨Z648,Z4075,Z648,Z648⟩,Z1558,Z2370,Z3525⟩,⟨⟨Z804,Z4149,Z804,Z804⟩,Z1773,Z2659,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),Z2700⟩,⟨⟨Z288,Z3957,Z288,Z288⟩,(R u21 Z1132 21),Z2017,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z515,(R Z4028 u20 20),Z515,Z515⟩,(R u92 Z1439 92),Z2260,Z3335⟩,⟨⟨Z722,Z4098,Z722,Z722⟩,Z1600,Z2435,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z959 u20 20),(R u37 Z1876 37),Z2793⟩,⟨⟨Z375,Z3975,Z375,Z375⟩,Z1196,Z2046,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z550,Z4045,Z550,Z550⟩,Z1501,(R u37 Z2291 37),Z3427⟩,⟨⟨Z762,Z4117,Z762,Z762⟩,(R u37 (R u1 Z1672 1) 37),(R Z2486 u111 111),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3922 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u37 Z1909 37),Z2839⟩,⟨⟨(R u65 Z437 65),Z3993,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,Z2062,(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u92 Z597 92),Z4062,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1530,Z2353,Z3488⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1753,(R (R Z2642 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨Z178,Z3938,Z178,Z178⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R u92 Z1422 92),Z2205,Z3307⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1570,Z2374,Z3564⟩,⟨⟨Z808,Z4154,Z808,Z808⟩,Z1796,Z2674,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4159,Z815,Z815⟩,Z1801,Z2681⟩,⟨⟨Z183,Z3944,Z183,Z183⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2897⟩,⟨⟨Z495,(R Z4017 u20 20),Z495,Z495⟩,(R u92 Z1427 92),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3317⟩,⟨⟨Z698,Z4085,Z698,Z698⟩,(R u127 Z1586 127),Z2380,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,Z1846,Z2753⟩,⟨⟨Z300,(R Z3963 u20 20),Z300,Z300⟩,(R u85 Z1166 85),Z2024,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z520,Z4034,Z520,Z520⟩,(R u92 Z1444 92),Z2265,Z3352⟩,⟨⟨Z741,Z4105,Z741,Z741⟩,(R (R Z1629 u28 28) u64 64),(R Z2459 u64 64),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,(R u101 Z1890 101),Z2801⟩,⟨⟨Z401,(R Z3981 u20 20),Z401,Z401⟩,Z1214,Z2051,Z3178⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,Z1511,Z2332,Z3437⟩,⟨⟨(R Z774 u111 111),Z4122,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1724,Z2557,Z3712⟩⟩,⟨⟨⟨Z146,Z3927,Z146,Z146⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z2855⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 Z3293 127)⟩,⟨⟨Z621,Z4068,Z621,Z621⟩,Z1542,Z2361,Z3500⟩,⟨⟨Z791,Z4141,Z791,Z791⟩,Z1759,Z2648,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1813,Z2689⟩,⟨⟨Z187,Z3949,Z187,Z187⟩,(R u85 Z1110 85),(R u101 Z1988 101),Z2907⟩,⟨⟨Z502,(R Z4021 u20 20),Z502,Z502⟩,(R u92 Z1431 92),Z2253,Z3322⟩,⟨⟨Z705,Z4089,Z705,Z705⟩,Z1591,Z2387,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1865,Z2767⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,(R u85 Z1170 85),Z2030,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,(R u21 Z1455 21),Z2269,Z3380⟩,⟨⟨Z747,Z4109,Z747,Z747⟩,Z1635,Z2475,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1017 92),(R u101 Z1896 101),Z2806⟩,⟨⟨Z405,Z3985,Z405,Z405⟩,Z1220,Z2055,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z567,Z4055,Z567,Z567⟩,Z1515,Z2342,Z3447⟩,⟨⟨Z778,Z4127,Z778,Z778⟩,Z1729,(R (R Z2565 u49 49) u58 58),Z3718⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z2875⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,(R u59 Z1360 59),(R u122 Z2157 122),(R u127 Z3297 127)⟩,⟨⟨(R Z644 u5 5),Z4072,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1553,Z2367,Z3521⟩,⟨⟨Z795,Z4145,Z795,Z795⟩,Z1765,Z2653,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z824,Z1830,Z2693⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,Z1129,(R Z2009 u111 111),Z2911⟩,⟨⟨Z509,(R Z4025 u20 20),Z509,Z509⟩,(R u92 Z1436 92),Z2257,Z3328⟩,⟨⟨Z719,Z4095,Z719,Z719⟩,(R u127 Z1597 127),Z2400,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,Z930,Z1869,Z2776⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1190,Z2043,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z545,Z4042,Z545,Z545⟩,(R u85 Z1487 85),Z2275,Z3403⟩,⟨⟨Z753,Z4114,Z753,Z753⟩,Z1656,(R Z2483 u111 111),Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3919,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1033 92),(R u37 Z1906 37),(R Z2832 u63 63)⟩,⟨⟨(R u1 Z417 1),Z3990,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2059,(R u127 Z3246 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4059,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1519,Z2346,Z3458⟩,⟨⟨Z782,Z4131,Z782,Z782⟩,Z1749,Z2626,Z3747⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,(R u21 Z1079 21),Z1957,Z2882⟩,⟨⟨Z475,Z4007,Z475,Z475⟩,(R u92 Z1375 92),Z2188,Z3304⟩,⟨⟨Z650,Z4076,Z650,Z650⟩,Z1559,Z2371,Z3545⟩,⟨⟨Z805,Z4150,Z805,Z805⟩,Z1774,Z2661,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3958,Z290,Z290⟩,(R u21 Z1133 21),Z2019,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z516,(R Z4029 u20 20),Z516,Z516⟩,(R u92 Z1440 92),Z2261,Z3337⟩,⟨⟨Z723,Z4099,Z723,Z723⟩,Z1606,Z2437,Z3619⟩⟩,⟨⟨⟨Z87,Z3903,Z87,Z87⟩,Z969,(R u37 Z1879 37),Z2794⟩,⟨⟨Z377,Z3976,Z377,Z377⟩,Z1197,Z2047,(R u122 (R u92 Z3091 92) 122)⟩,⟨⟨Z551,Z4046,Z551,Z551⟩,Z1503,(R u101 Z2311 101),Z3432⟩,⟨⟨Z767,Z4118,Z767,Z767⟩,(R u101 (R u65 Z1692 65) 101),Z2487,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1048 21),(R u37 Z1910 37),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z443 65),Z3994,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2063,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R u92 Z601 92),Z4063,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1532,Z2354,Z3489⟩,⟨⟨Z786,Z4136,Z786,Z786⟩,Z1754,(R (R Z2644 u113 113) u123 123),Z3759⟩⟩,⟨⟨⟨Z179,Z3940,Z179,Z179⟩,(R u21 Z1084 21),(R u37 Z1961 37),Z2887⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,(R u92 Z1423 92),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3308⟩,⟨⟨(R Z670 u69 69),Z4081,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1579 u63 63),Z2375,Z3566⟩,⟨⟨Z811,Z4155,Z811,Z811⟩,Z1797,Z2676,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4162,Z816,Z816⟩,Z1808,Z2682⟩,⟨⟨Z184,Z3945,Z184,Z184⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2903⟩,⟨⟨Z496,(R Z4018 u20 20),Z496,Z496⟩,(R u92 Z1428 92),Z2250,Z3318⟩,⟨⟨Z699,Z4086,Z699,Z699⟩,Z1587,Z2381,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,Z1849,Z2764⟩,⟨⟨(R Z323 u5 5),Z3964,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1167 85),Z2025,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z521,Z4035,Z521,Z521⟩,(R u92 Z1446 92),Z2266,Z3357⟩,⟨⟨Z743,Z4106,Z743,Z743⟩,(R Z1630 u64 64),(R (R Z2460 u44 44) u64 64),Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3910,(R u1 Z100 1),(R u1 Z100 1)⟩,Z982,(R u101 Z1891 101),Z2802⟩,⟨⟨Z402,(R Z3982 u20 20),Z402,Z402⟩,Z1215,Z2052,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z558,Z4052,Z558,Z558⟩,Z1512,Z2335,Z3439⟩,⟨⟨(R Z775 u111 111),Z4124,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1726,Z2560,Z3713⟩⟩,⟨⟨⟨Z150,Z3928,Z150,Z150⟩,(R u85 Z1065 85),(R u101 Z1933 101),Z2859⟩,⟨⟨Z463,Z3999,Z463,Z463⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 Z3294 127)⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,Z1543,Z2362,Z3505⟩,⟨⟨Z792,Z4142,Z792,Z792⟩,Z1760,Z2649,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3856,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1814,Z2690⟩,⟨⟨Z247,Z3950,Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2908⟩,⟨⟨Z503,(R Z4022 u20 20),Z503,Z503⟩,(R u92 Z1433 92),Z2254,Z3323⟩,⟨⟨Z706,Z4090,Z706,Z706⟩,(R u127 Z1592 127),Z2389,Z3612⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1866,Z2768⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,(R u85 Z1171 85),Z2031,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,(R u21 Z1461 21),Z2272,Z3382⟩,⟨⟨Z748,Z4110,Z748,Z748⟩,(R u92 Z1645 92),Z2476,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3915,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1020 92),(R u101 Z1898 101),Z2812⟩,⟨⟨Z406,Z3986,Z406,Z406⟩,Z1221,Z2056,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4056,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1516,Z2343,Z3449⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,Z1732,(R Z2567 u58 58),Z3742⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3932,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1076,(R u101 Z1938 101),Z2878⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,(R (R Z1362 u25 25) u28 28),(R u122 Z2159 122),(R u127 Z3298 127)⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,Z1554,Z2368,Z3522⟩,⟨⟨Z796,Z4146,Z796,Z796⟩,Z1770,Z2655,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z830,Z1831,Z2695⟩,⟨⟨Z286,Z3954,Z286,Z286⟩,(R u21 Z1130 21),Z2011,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z512,(R Z4026 u20 20),Z512,Z512⟩,(R u92 Z1437 92),Z2258,Z3331⟩,⟨⟨Z720,Z4096,Z720,Z720⟩,(R u127 Z1598 127),(R Z2406 u63 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3900 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,Z1870,Z2778⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,Z1191,Z2044,(R (R u59 Z3024 59) u63 63)⟩,⟨⟨Z547,Z4043,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2276,Z3417⟩,⟨⟨Z756,Z4115,Z756,Z756⟩,Z1659,(R Z2484 u111 111),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1035 92),(R u37 Z1907 37),(R u127 Z2837 127)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3991,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1226,Z2060,(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4060,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1524,Z2348,Z3460⟩,⟨⟨Z783,Z4133,Z783,Z783⟩,Z1750,Z2639,Z3752⟩⟩,⟨⟨⟨Z175,Z3936,Z175,Z175⟩,(R u21 Z1080 21),Z1958,(R Z2883 u64 64)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,(R (R Z1393 u89 89) u123 123),(R u59 Z2189 59),Z3305⟩,⟨⟨Z651,Z4077,Z651,Z651⟩,Z1561,Z2372,Z3546⟩,⟨⟨Z806,Z4151,Z806,Z806⟩,Z1782,Z2664,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z3959,Z291,Z291⟩,(R u21 Z1141 21),Z2020,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z517,(R Z4030 u20 20),Z517,Z517⟩,(R u92 Z1441 92),Z2262,Z3339⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,Z1608,Z2439,Z3620⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z970,(R u37 Z1885 37),Z2795⟩,⟨⟨Z378,Z3977,Z378,Z378⟩,Z1202,Z2048,(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,Z1504,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3433⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u127 Z2841 127)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3995,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1305,Z2117,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u92 Z610 92),Z4065,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1536,Z2356,Z3491⟩,⟨⟨Z787,Z4137,Z787,Z787⟩,Z1756,(R Z2645 u123 123),Z3760⟩⟩,⟨⟨⟨Z180,Z3941,Z180,Z180⟩,(R u21 Z1086 21),(R u37 Z1962 37),Z2888⟩,⟨⟨Z489,Z4012,Z489,Z489⟩,(R u92 Z1424 92),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3309⟩,⟨⟨Z671,Z4082,Z671,Z671⟩,Z1582,Z2376,Z3569⟩,⟨⟨Z812,Z4156,Z812,Z812⟩,Z1798,Z2677,Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
