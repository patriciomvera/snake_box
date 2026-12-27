import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (lf 10805813401) (lf 46734412128261) (lf 1908841)) (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 5436448837) (lf 974899)) (node (node (lf 99516339626117) (lf 1376363) (lf 99516339626117) (lf 99516339626117)) (lf 103366241058964) (lf 48934106587207) (lf 2072701)) (node (node (lf 972861642219094152) (lf 116561655005256) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557073053) (lf 16980287693) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 927837191354310790) (lf 126454307012636) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 14966989007) (lf 1859763)) (node (node (lf 47830433718279) (lf 12080513076) (lf 47830433718279) (lf 47830433718279)) (lf 1107986125593821334) (lf 48934106603593) (lf 8389533761)) (node (node (lf 981886983952621714) (lf 138552693194836) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732417495893935505438) (lf 1826975) (lf 3506497))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 10846928735012479320070) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 12013707411) (lf 125354929586206) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 14027432137) (lf 8121147447)) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (lf 12819341499) (lf 14564384921) (lf 3522833)) (node (node (lf 86441664369572614550798358) (lf 136354877866086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819226783) (lf 6913040483) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 46730922074117) (lf 15301640227) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 8043744303020015894674) (lf 8121032761)) (node (node (lf 31337759301641) (lf 14362001475) (lf 31337759301641) (lf 31337759301641)) (lf 35738221912093) (lf 1827035) (lf 3490079)) (node (lf 18144022437905) (lf 1597507) (lf 1062977070777794724) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 10805780625) (lf 125908377215173) (lf 66528037642343)) (node (node (lf 95117487743109) (lf 86871887822876) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 1712333) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 16912810108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93694038668630720082395158) (lf 103366625961301253300994070) (lf 139105000063164)) (node (node (lf 17044376608787) (lf 13422649416) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971885) (lf 1135026967093543068) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3277179) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 56630687883271) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 16040714439) (lf 8121131109)) (node (node (lf 47830836371463) (lf 12214362166) (lf 47830836371463) (lf 47830836371463)) (lf 31339772813337) (lf 48934106505241) (lf 3187075)) (node (node (lf 10478020867438799912972) (lf 14362214486) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115691372719) (lf 122609976598687) (lf 3211591))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 57729259987013) (lf 68726792429645)) (node (node (lf 12013756563) (lf 10604118046) (lf 12013756563) (lf 12013756563)) (lf 797232803100295312) (lf 1728595) (lf 2040055)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 16711885013) (lf 3178773)) (node (node (lf 122606352326811) (lf 16643981419) (lf 122606352326811) (lf 122606352326811)) (lf 4362592317) (lf 1876069) (lf 3440975))) (node (node (node (lf 110512261111943) (lf 11275534360) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915957384) (lf 745539) (lf 62129856946257)) (node (node (lf 46732801122309) (lf 16643981347) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 12544182333624451366932) (lf 16712122584)) (node (node (lf 84628054252196339615170568) (lf 15435874371) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570745373) (lf 16846119067) (lf 3260709)) (node (lf 35736342732825) (lf 811075) (lf 108203214782563847118798886) (lf 3293535)))) (node (node (node (node (lf 106662426886276) (lf 3482023) (lf 106662426886276) (lf 106662426886276)) (lf 303139) (lf 125907840311429) (lf 62129454227529)) (node (node (lf 17043571204103) (lf 100066027552796) (lf 17043571204103) (lf 17043571204103)) (lf 12684992653) (lf 1941709) (lf 2056439)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 93696104730989123407757334) (lf 103367511432038389123694614) (lf 137455464202462)) (node (node (lf 102815008792731) (lf 138551887888456) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697948) (lf 1576312102422429726) (lf 3473719))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 113812943986823) (lf 893035)) (node (node (lf 7674638256168252850312) (lf 98966650126366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 8781650092566125265038) (lf 8389566549)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 66526426865689) (lf 3293443)) (node (node (lf 12684861595) (lf 15301697636) (lf 12684861595) (lf 12684861595)) (lf 12953575599) (lf 1826977) (lf 3375433))) (node (node (node (lf 13745036271623) (lf 109960827043856) (lf 13745036271623) (lf 13745036271623)) (lf 127005875364007) (lf 99135754491495030974873608) (lf 130307497500845)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 6107619411) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 15772155968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 136903762026649) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 16643981424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691323553) (lf 107598678058756990325784612) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 1794253) (lf 7584194641)) (node (node (lf 117108257235091) (lf 12886278208) (lf 117108257235091) (lf 117108257235091)) (lf 93091568007182266614972436) (lf 12544308436063486509076) (lf 8389615707)) (node (node (lf 119307280507029) (lf 1597547) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187741) (lf 16980336853) (lf 3162411)) (node (lf 106113677910173) (lf 1859779) (lf 128108608413863) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 8412670172895966150788) (lf 128108608659657)) (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 6375989319) (lf 2056419)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 105015642742935) (lf 9076770979996205891734) (lf 135255903944894)) (node (node (lf 120409073901723) (lf 14227955796) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 1827031) (lf 3277117))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 127008023109831) (lf 1941739)) (node (node (lf 5570207763) (lf 13087522846) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 62127843418129) (lf 7852433461)) (node (node (lf 118208171548823) (lf 15772074038) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 136903762043093) (lf 3514795)) (node (node (lf 52231030448159) (lf 138553766936676) (lf 52231030448159) (lf 52231030448159)) (lf 12819325087) (lf 1777825) (lf 3539273))) (node (node (node (lf 40133315338245) (lf 126453501706256) (lf 40133315338245) (lf 40133315338245)) (lf 1035927981531652230) (lf 119310502125765) (lf 62129856897103)) (node (node (lf 46732801122323) (lf 1597475) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 14295916691) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570860061) (lf 136903761928345) (lf 3440925)) (node (lf 1318945) (lf 106115624304800) (lf 1062977070778040516) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 117657945423896) (lf 110512261177481) (lf 110512261177481)) (lf 1925307) (lf 1925327) (lf 958563)) (node (node (lf 99516339658901) (lf 14228455508) (lf 99516339658901) (lf 99516339658901)) (lf 103366241173668) (lf 14295802005) (lf 16980599003)) (node (node (lf 119307280490633) (lf 16643981379) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021021) (lf 1745053) (lf 3326251)) (node (lf 10805829785) (lf 55531042054213) (lf 8781695141208057757862) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 55531042021381) (lf 62129454243941)) (node (node (lf 15944059559941) (lf 10201464856) (lf 15944059559941) (lf 15944059559941)) (lf 7315365933) (lf 5167947789) (lf 1007715)) (node (node (lf 117110136348821) (lf 1925288) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 65427317907527) (lf 8389615725)) (node (node (lf 972865490711134344) (lf 117661166649416) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472877) (lf 14295867549) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 47833655336967) (lf 136904835899593)) (node (node (lf 1187857) (lf 10469859356) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 16040730831) (lf 1728691)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220062870) (lf 66526426882133) (lf 8121098305)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 14967070935) (lf 3522881))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (lf 10847144907794593103878) (lf 8486466154191170060422) (lf 68727060930661)) (node (node (lf 14161191059) (lf 126454441230366) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 14027432081) (lf 7986798679)) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 119311441666201) (lf 3358995)) (node (node (lf 86441664369572614550765582) (lf 138553901154406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7084410014100092207262) (lf 106993846205060452603936802) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 85772107743256) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 8560262138234951729288) (lf 16040714415)) (node (node (lf 46732801155093) (lf 15435874339) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 1744981) (lf 113643491687329514818043960)) (node (node (lf 84626873552489231146975240) (lf 14362894422) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661785629) (lf 2056411) (lf 3522847)) (node (lf 35736342749209) (lf 565315) (lf 1892455) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 12953329817) (lf 117111478853765) (lf 62129454243913)) (node (node (lf 95118293082253) (lf 10469269532) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 15906513101) (lf 811059)) (node (node (lf 7822230220957885309074) (lf 100067638165556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93696104730989123407855654) (lf 103367511432038939215151126) (lf 16846282943)) (node (node (lf 32437673631771) (lf 15772221512) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971869) (lf 1826911) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3342715) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 98531217785703672605851654) (lf 1117020816129425608)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 13893165199) (lf 8121131093)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 66526426882073) (lf 3195139)) (node (node (lf 103914654638235) (lf 136353804124246) (lf 103914654638235) (lf 103914654638235)) (lf 106115691372703) (lf 14967038111) (lf 3227975))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 57729259986953) (lf 68726792429613)) (node (node (lf 14161240211) (lf 136350046027806) (lf 14161240211) (lf 14161240211)) (lf 864788446912544912) (lf 5839167571) (lf 16712130791)) (node (node (lf 118209782210711) (lf 125357211287616) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 14564368537) (lf 3375385)) (node (node (lf 105014166282391) (lf 16644923512) (lf 105014166282391) (lf 105014166282391)) (lf 96716463925156082222497824) (lf 59930162274341) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 7584211025)) (node (node (lf 83417800140907063963435012) (lf 16912449571) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93089501971846011145191444) (lf 12544308436063486623764) (lf 136905708339416)) (node (node (lf 84628054252200188107210760) (lf 15436636262) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 95507501207548606221221916) (lf 1794261) (lf 3309861)) (node (lf 35736342732817) (lf 1614019) (lf 108203214755541699262988326) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (lf 319523) (lf 125908377182341) (lf 66527500738633)) (node (node (lf 25840603766799) (lf 105563585773596) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 1679501) (lf 2023651)) (node (node (lf 17044108140563) (lf 109963242962996) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730988573316399126) (lf 9076798002144061571270) (lf 137455464202430)) (node (node (lf 120407194837147) (lf 117661971955796) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 14967070935) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (lf 810742502202318980) (lf 127008023060679) (lf 909419)) (node (node (lf 7674638256168252833928) (lf 100066161770526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 1712209) (lf 8389566517)) (node (node (lf 118207768879251) (lf 125356540198966) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 66526426767385) (lf 3326211)) (node (node (lf 10537312397) (lf 15772450916) (lf 10537312397) (lf 10537312397)) (lf 12953575583) (lf 14967054497) (lf 3408201))) (node (node (node (lf 40133315338247) (lf 116557896908816) (lf 40133315338247) (lf 40133315338247)) (lf 127005875298439) (lf 99135754527523827993837576) (lf 1067481769849749676)) (node (node (lf 46730922074131) (lf 12214255651) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 5839151123) (lf 2023639)) (node (node (lf 7896026205551489900690) (lf 12885819456) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35738222026781) (lf 16711885001) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 16912449648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557105825) (lf 107598678076773038304034852) (lf 3490133))) (node (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (lf 1925293) (lf 1925325) (lf 7584194609)) (node (node (lf 99516339626131) (lf 1376323) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025196665124454420) (lf 14295916693) (lf 8389615675)) (node (node (lf 88520954929289) (lf 1925315) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472891) (lf 16980336797) (lf 3244331)) (node (lf 10805829789) (lf 1613893) (lf 131407143297191) (lf 3375461)))) (node (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 1630279) (lf 128108608659625)) (node (node (lf 113810124955783) (lf 116558702215196) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 7449862223) (lf 2056403)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 9076798002144061472918) (lf 1126035162746568894)) (node (node (lf 981871590655615122) (lf 15772319828) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 14967038111) (lf 3277119))) (node (node (node (lf 4764917767) (lf 3309953) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 118211393151111) (lf 1958123)) (node (node (lf 82814444134824463330082835) (lf 109961766567966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524493969) (lf 62127843385361) (lf 2023543)) (node (node (lf 100615582834823) (lf 12214730806) (lf 100615582834823) (lf 100615582834823)) (lf 4228358203) (lf 119311441764505) (lf 3547567)) (node (node (lf 52228882915351) (lf 15435915366) (lf 52228882915351) (lf 52228882915351)) (lf 105015642808479) (lf 1712289) (lf 3162443))) (node (node (node (lf 40133852209157) (lf 15771762704) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 110514274869385) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 13422362659) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 14698602707) (lf 16577650871)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 9150562459341049888920) (lf 3490077)) (node (lf 18144022470681) (lf 869299194305052832) (lf 1062977070778040484) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 128655344124076) (lf 1794243) (lf 958547)) (node (node (lf 99516071190661) (lf 14362673238) (lf 99516071190661) (lf 99516071190661)) (lf 103366241173652) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 720660063086346376) (lf 16644595832) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138605) (lf 2072781) (lf 3359023)) (node (lf 106113677910161) (lf 46734143692805) (lf 9076843046387410583718) (lf 3506533))))) (node (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 12953329821) (lf 97926090784102505085681668) (lf 66527500755045)) (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 12249124497688531337228) (lf 1007699)) (node (node (lf 117110136283269) (lf 1376368) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680295) (lf 52232641372183) (lf 14020088513050675347516)) (node (node (lf 972865490711117960) (lf 125357748158536) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472861) (lf 16980287645) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 56629748359175) (lf 136904835899561)) (node (node (lf 82209907429036952849072136) (lf 15771861020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040468655) (lf 14027448463) (lf 1126035161941164210)) (node (node (lf 47830836371475) (lf 138550545711156) (lf 47830836371475) (lf 47830836371475)) (lf 9076653868811560468630) (lf 48934106603545) (lf 211114554949696)) (node (node (lf 85835946946058649289785356) (lf 126458199326806) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115691405471) (lf 122610245099679) (lf 3547567))) (node (node (node (lf 13355835527) (lf 11275468816) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 8486466157489704943750) (lf 62129722662989)) (node (node (lf 10403111059) (lf 10604077086) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 14027399313) (lf 7986798647)) (node (node (lf 118209782145171) (lf 109964048269376) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 136903762043033) (lf 3490067)) (node (node (lf 88521357615255) (lf 917611) (lf 88521357615255) (lf 88521357615255)) (lf 1581121) (lf 15504023779) (lf 3391821))) (node (node (node (lf 92919001325703) (lf 86871619387416) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957412) (lf 8560262142083443769480) (lf 1076488969238724782)) (node (node (lf 46731190509573) (lf 1925155) (lf 46731190509573) (lf 46731190509573)) (lf 33538930286629) (lf 48933972254741) (lf 136905708339416)) (node (node (lf 84628054144109948558278664) (lf 15301640259) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810925) (lf 1794203) (lf 3178789)) (node (lf 35736342749201) (lf 581699) (lf 57731273252903) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (lf 12953329809) (lf 125907571875973) (lf 66527500755017)) (node (node (lf 918828891648401540) (lf 11275567132) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 1679557) (lf 679987)) (node (node (lf 7822230220957683957892) (lf 105565196386356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123407855638) (lf 103367511405016791359471638) (lf 16577847487)) (node (node (lf 50029859676187) (lf 13422690376) (lf 50029859676187) (lf 50029859676187)) (lf 139100905906333) (lf 52232909938719) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 118211393167559) (lf 1117020816129425576)) (node (node (lf 7674638247921714299016) (lf 10603487262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 16040845519) (lf 8121131061)) (node (node (lf 47832446984199) (lf 109963377180726) (lf 47832446984199) (lf 47832446984199)) (lf 35737953558553) (lf 66526426865737) (lf 3227907)) (node (node (lf 10805813403) (lf 138552827412566) (lf 10805813403) (lf 10805813403)) (lf 12953575607) (lf 14966972575) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 57729259970569) (lf 139104127590605)) (node (node (lf 7748434236364146507923) (lf 138549069316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 6107603027) (lf 16712130775)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 136903762026697) (lf 3408153)) (node (node (lf 122606218076311) (lf 16912449643) (lf 122606218076311) (lf 122606218076311)) (lf 106115691421873) (lf 107598678076773038304280644) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 1695949) (lf 7584210993)) (node (node (lf 86321931657363) (lf 12080971828) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025198314593337380) (lf 102762974708232082422267924) (lf 16712007896)) (node (node (lf 84628054252200188107194376) (lf 876611) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 95509714830349899919622172) (lf 2072795) (lf 3260711)) (node (lf 88521357631641) (lf 1630403) (lf 108203214782563847118569510) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (lf 417827) (lf 7822338331541218279556) (lf 66528037642313)) (node (node (lf 43432789811215) (lf 10469531676) (lf 43432789811215) (lf 43432789811215)) (lf 15906218125) (lf 15906480269) (lf 2023635)) (node (node (lf 30238247673875) (lf 116560312827956) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 8191327264458147414166) (lf 137455464071358)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 1827035) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (lf 1026915284316102788) (lf 118210990497927) (lf 876643)) (node (node (lf 1204243) (lf 105563719991326) (lf 1204243) (lf 1204243)) (lf 62125695688721) (lf 62127843434513) (lf 7852564565)) (node (node (lf 87421443301511) (lf 126456051843126) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023605) (lf 14564384981) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 15301738596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911309471) (lf 14966988961) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 117657408552976) (lf 40133852209159) (lf 40133852209159)) (lf 819750800968704134) (lf 99135754527527676485877768) (lf 1135037413930401964)) (node (node (lf 29139004465171) (lf 12885426211) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 14430150867) (lf 2023607)) (node (node (lf 7896026202252887867526) (lf 136352327729216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33539064504349) (lf 14564270233) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 138555109113976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 869299194305052832) (lf 130307766132933) (lf 3539285))) (node (node (node (lf 110512261111941) (lf 109961363914776) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 1695939) (lf 974965)) (node (node (lf 117110136283283) (lf 1597608) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025198314593222676) (lf 117112149942421) (lf 13946297033705294348346)) (node (node (lf 88520954912905) (lf 917571) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 1745101) (lf 3260715)) (node (lf 88521357598865) (lf 46734412161093) (lf 9076870068535266394310) (lf 3391845)))) (node (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 47834058006599) (lf 136904835915977)) (node (node (lf 927837190414786694) (lf 117658213859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 100949364644900102929432590) (lf 2056371)) (node (node (lf 47830836387863) (lf 12080472116) (lf 47830836387863) (lf 47830836387863)) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 8389599345)) (node (node (lf 981886983952629915) (lf 14227996756) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148511) (lf 1827023) (lf 3375425))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 56628003266567) (lf 127008023044231) (lf 1925347)) (node (node (lf 10134659219) (lf 116558836432926) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 14027448521) (lf 8121147495)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 4094124083) (lf 14564384969) (lf 3383707)) (node (node (lf 52231030431767) (lf 15772467302) (lf 52231030431767) (lf 52231030431767)) (lf 12819292335) (lf 122060287901856) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 9664593936) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 128106595147913) (lf 13503521126143666798638)) (node (node (lf 29139004497941) (lf 14227767331) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 14430134419) (lf 2039929)) (node (node (lf 13745439023113) (lf 14227767363) (lf 13745439023113) (lf 13745439023113)) (lf 35738221977629) (lf 8255168603) (lf 3522845)) (node (lf 18144022470673) (lf 106115624206496) (lf 1044961022799544484) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 1925339) (lf 958515)) (node (node (lf 117108257235077) (lf 15302197348) (lf 117108257235077) (lf 117108257235077)) (lf 99517749035156) (lf 1761367) (lf 2056411)) (node (node (lf 7969714099905612644488) (lf 16912449603) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138589) (lf 1679517) (lf 3440943)) (node (lf 12953329823) (lf 55530236715013) (lf 9076870068535266164902) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 125907840344261) (lf 57731273498697)) (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 14027432133) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 16644374648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 103367511432038939215151174) (lf 16980484285)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 16980222109) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 56630687948871) (lf 128108474212521)) (node (node (lf 82209907429036952849055752) (lf 10469900316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 14966972615) (lf 8389599349)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 66526426882121) (lf 3162371)) (node (node (lf 10478020867438799962132) (lf 15772336214) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12953575611) (lf 14967038159) (lf 3178821))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 1646665) (lf 68727060930637)) (node (node (lf 14161207443) (lf 15771877406) (lf 14161207443) (lf 14161207443)) (lf 864788446912544936) (lf 941365585509941392) (lf 7986667575)) (node (node (lf 100615985488007) (lf 116561118134336) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 14564368585) (lf 3522835)) (node (node (lf 105014166282395) (lf 1925232) (lf 105014166282395) (lf 105014166282395)) (lf 35738356260897) (lf 1053968771944571074) (lf 3440973))) (node (node (node (lf 110511187370119) (lf 10200834072) (lf 110511187370119) (lf 110511187370119)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 7584211053)) (node (node (lf 46732801187861) (lf 917539) (lf 46732801187861) (lf 46732801187861)) (lf 31339638464533) (lf 12544308436063486623812) (lf 16712122600)) (node (node (lf 84628054252200188107210772) (lf 15302418532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570810909) (lf 14967070875) (lf 3227941)) (node (lf 18143888220177) (lf 680003) (lf 108203214782563847118798918) (lf 3277151)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 125908377247941) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 15906480325) (lf 111830139851395718072385586)) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93696104703966975552176150) (lf 103367511432038939215052822) (lf 16040845503)) (node (node (lf 87421711769747) (lf 136352864600136) (lf 87421711769747) (lf 87421711769747)) (lf 7084401006900703232156) (lf 52232641437727) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 127007486189767) (lf 1049465172316979368)) (node (node (lf 7674638256168252850316) (lf 11275583518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 16040714383) (lf 8389566565)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 48933972287513) (lf 3252619)) (node (node (lf 10537361557) (lf 126459138850916) (lf 10537361557) (lf 10537361557)) (lf 106115691307167) (lf 1827033) (lf 3342663))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 99135754527527676485877828) (lf 139104127590573)) (node (node (lf 1220629) (lf 1376291) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 5704933395) (lf 16712130743)) (node (node (lf 6715326495144419672198) (lf 12885778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 119311307448473) (lf 3473689)) (node (node (lf 8191075032088930599054) (lf 16913358972) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691421857) (lf 107598678076773038304280612) (lf 3424597))) (node (node (node (lf 110510650499205) (lf 105563317338136) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 1679555) (lf 7584194665)) (node (node (lf 99516071190675) (lf 12215189558) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593337364) (lf 12544308434414017740820) (lf 2056315)) (node (node (lf 88520954929301) (lf 1925187) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187765) (lf 1794205) (lf 3309863)) (node (lf 88521357631633) (lf 1728707) (lf 131407277777095) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 811043) (lf 8412634141899923931268) (lf 136904835916005)) (node (node (lf 113809185431687) (lf 13087506460) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 1695823) (lf 2023603)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 100617327796375) (lf 9076798002144061571222) (lf 137454927200446)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808193998979228) (lf 14967038159) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 1026919682631049348) (lf 127007083520135) (lf 1007723)) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 44535388905489) (lf 7852564533)) (node (node (lf 100615985504407) (lf 12214689846) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119897) (lf 119311441764553) (lf 3416479)) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 1777873) (lf 3490121))) (node (node (node (lf 13745036271621) (lf 125353990062096) (lf 13745036271621) (lf 13745036271621)) (lf 1035923583082487942) (lf 99135754527527676485861384) (lf 1957999)) (node (node (lf 46731190509587) (lf 548899) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 14698586323) (lf 16577781975)) (node (node (lf 7896026205551489900678) (lf 138551351017536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570860085) (lf 16711884953) (lf 3391773)) (node (lf 8191210140077751713934) (lf 106115624304816) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 1794255) (lf 1007733)) (node (node (lf 86321931657349) (lf 13423149128) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 119311307415701) (lf 2072827)) (node (node (lf 119307817394325) (lf 1597552) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021045) (lf 2072789) (lf 3309867)) (node (lf 106113677910169) (lf 55530505183301) (lf 9076870068535266394278) (lf 3424613)))) (node (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 10773132750418740527108) (lf 56630151028807) (lf 136904835915945)) (node (node (lf 927837191354318991) (lf 125354795368476) (lf 927837191354318991) (lf 927837191354318991)) (lf 91277957943850287122137102) (lf 14027448519) (lf 1859795)) (node (node (lf 30238247673863) (lf 15772057652) (lf 30238247673863) (lf 30238247673863)) (lf 1107989974220161174) (lf 1777753) (lf 8389599297)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307647519) (lf 14966972575) (lf 3408193))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 14027448465) (lf 8121147479)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 8254906427) (lf 16711885015) (lf 3178761)) (node (node (lf 86440483642843358226989070) (lf 15435956326) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819292319) (lf 1859683) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 136349106503696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104447402121) (lf 8560262142083443769540) (lf 16040911055)) (node (node (lf 46731190542357) (lf 14362001443) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 14698569875) (lf 8121032793)) (node (node (lf 31337759301653) (lf 14228676692) (lf 31337759301653) (lf 31337759301653)) (lf 68723839311925) (lf 12765696389844703002650) (lf 3408159)) (node (lf 35736342749213) (lf 106115489988768) (lf 1062975421309026468) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 10201423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 1053962173398220994) (lf 974931)) (node (node (lf 117110136316053) (lf 15436415078) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 52232775721043) (lf 2056379)) (node (node (lf 972865490711134356) (lf 16913031292) (lf 972865490711134356) (lf 972865490711134356)) (lf 139101174472885) (lf 2072733) (lf 3522863)) (node (lf 106113677893785) (lf 55531042086981) (lf 9076870067985174806694) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ba37ac6370de9 0x182449d49d7865e 0x1a5c19149d9926a 0xb5c18f431b8636) (w 0x40411483008647 0x2776265850a93b7 0xe9e1d383b104f5 0x14224efc82f0fe9)) (q (w 0x1f5c284c50f0cfe 0xbba287c74b0e7a 0x278616786b901c6 0x278e36985a70a25) (w 0x1ec44f2c8390fad 0x1e3641c878c93cf 0xb3c0b3830d0e96 0x20bc41649e981c6))) (q (q (w 0x1ca43b28220905b 0x2724f5c0030e4e 0x1a842fb49ed8562 0x14940b349ef8d2e) (w 0x1a6c38849f18246 0x27943a549f38d2a 0x142a4fbc50b13eb 0xc324fcc6810d1a)) (q (w 0x27f609589fb859e 0x27fe265852109d5 0x4e4500c6d30a2d 0x2816095850c9407) (w 0x281e26586c70a42 0x145628a86950a35 0x13ea28dc597085a 0xbba504c1050816)))) (q (q (q (w 0xccc1ae8a0b81ba 0x1db2506c68d0cf6 0x7f4466476d901e 0x7e40c14a0f92ae) (w 0xe941d7827a9423 0xebe2e085e6874b 0x284e2ab8555131d 0x284c442855310e9)) (q (w 0x1d5e4178756942b 0x1f2a50bc6290dd9 0x255250cc7d71072 0x1d6250dc8cb03fa) (w 0x1e7a50ec785103a 0x2864276479f905e 0x1aac2918507143f 0x204c3474a218996))) (q (q (w 0x1874372473d8e7a 0x1e1640e87849027 0x245426a85ab1401 0x132511c9171162) (w 0xecc38a4a25886a 0x28a640887da944f 0x1e343c04a2b900a 0xc6a517c30b145b)) (q (w 0x285c4964a31877e 0x1a242e84a33927a 0x28ce51988ee946b 0x28de36a83bf063d) (w 0x252a51cc82f0f99 0x28ee47889550c4a 0x23c44a286271295 0x28fe31385d8947b))))) (q (q (q (q (w 0xbca520c32b05e1 0x17ea521c1a9143a 0x1e7c3c14a458866 0x1b6c18f479f8796) (w 0x292651b8926948f 0x1f3a525c4330a31 0x1d663ac87cf903a 0x145a526c1a909de)) (q (w 0x15544a24a4f8b36 0x294e37b870894a3 0x88c11589b304f5 0x295e21a851494ab) (w 0x295a510c6bf1441 0x1aac2774a598b32 0x29760ff888894b7 0x9ea52fc22304f5))) (q (q (w 0xb3c5204a61857e 0xbd433e82ea9483 0xbd636786ea85d7 0x267239cc7390eb5) (w 0x1f023adc92101fe 0x9b423587770fd6 0x299636686e894c7 0x1ba2533c24b0641)) (q (w 0xb6c17d4a698d9e 0x1baa536c0f514d7 0x88c1804a6f8c52 0x13a433d84f094e3) (w 0x7dc1d983dc89d3 0x9b439a877889e3 0xcac5178a408ef3 0x1e0c417881a945f)))) (q (q (q (w 0xb3c3608a2e94e7 0x29d636a831e945f 0x29de1d5824b0635 0xf5a53cc3b303a9) (w 0x29ee1bf8223074e 0x13253ec2df063d 0x16ac5014a7f8496 0x118c24384649407)) (q (w 0x2a0e142827a9503 0x42542c82f0f05 0x1fb43c4497b92f6 0x1f42544c7d3150f) (w 0x13b4545c7f91022 0x183c43d4a8d8ba2 0x91418d4a8f9106 0x2a4e1db827a9523))) (q (q (w 0x1b9a54ac7ed0fa5 0x82c4864a978d92 0x2a6e10589489533 0x13b454eca391035) (w 0x2a862c98a56953f 0x1ffa551c28b04f5 0x2a963f987ff9072 0x13b2553c6d50641)) (q (w 0x1ddc1364aa98d1a 0x2aae36486e88eef 0x2ab60fc85a10b79 0x2abe310824f04d1) (w 0x99c1de82850595 0x934558c31b04d2 0x1c8c4414ab38c42 0xafc111826a956b)))))) (q (q (q (q (q (w 0x7f42d08a78956f 0x22e645c801094f3 0x2ae60ff838507bd 0x20c23c2c7851061) (w 0x3dc0c24abb903a 0x2afe20485dc957b 0x1c42560c68d05dd 0x205c3964ac38dee)) (q (w 0x2b1e0018773158b 0x17642ee828f0ca9 0xa2c147826a9593 0xe2413d4acb8caa) (w 0x2b143df4acd86ee 0xbf2562c46b0006 0xb5c17e4a5f94be 0x2b4636586e6959f))) (q (q (w 0x2b4e3e6882f0f65 0x176a56ac64d0bb1 0x1bec3524ad78c9a 0xe3413d4ad985c2) (w 0x1cd4399437986f2 0x1cd616d80cc8e67 0x139c56dc6890b99 0x1cde39b87cd0fea)) (q (w 0xbec1da828d04f5 0x1f3616b832305fa 0x1f723fac2dd0d49 0x2b7e3c98add8fda) (w 0x9ea535c0f314d5 0x1be43524ae185ba 0x2b8e1d183d88df3 0x2b964a583f91289)))) (q (q (q (w 0xf6a573c6c70a0d 0x190c49d4ae986a2 0x132c5734aeb9266 0x27f636389fc95cf) (w 0x1bfc13d4aed8652 0x2bc656f830e95df 0x1d4a3dbc7ed0f6d 0xe041d247538e76)) (q (w 0x2bce0f883df07ba 0x223a57ac3f909cd 0x1f3c4184af781be 0x1cbc39680029063) (w 0xbc434684ea8e5b 0x2614321898c8e5f 0x244c1fc891895f3 0x2bf6088816695f7))) (q (q (w 0x2bfe49983f91259 0x2c061288ae1063d 0x1a92581c2d705f1 0x1cec3ca4b058692) (w 0x2c1e124827a8f2b 0x38c19482cf05e1 0x1cee39d878a9613 0x2c0a3c5cac704d9)) (q (w 0x1dcc1364ac7845e 0x2c2e0ec816c8ee7 0x9ea3dfc7bf08d5 0xdd413d4b0d86de) (w 0xd1452f4375870e 0x113a52fc63f0d3a 0x176a587c3f90c22 0x137456c4b118ca2))))) (q (q (q (q (w 0x1e0c417874c95b3 0x2c4e4ef87b28f07 0xbea58ac0df1131 0xa3417d4b178052) (w 0xccc196890a9633 0x249c194890c9637 0x38c1784b1b9636 0x20443da4b1d8d72)) (q (w 0x2bda590c74f163f 0x2b4c2764af781c6 0x2c9602e88449647 0x1d32593c64f0bb5) (w 0x1c9c0014b299472 0x27943c047278e52 0x27c44fa850c8e53 0x2cae26586c70246))) (q (q (w 0xb3c578caf10a19 0x1c4a596c6c70246 0x18fc5774b2f875a 0x13ac594816695df) (w 0x2cce59484ea9663 0x2cd610882151639 0x23c259bc1fb07a9 0x23c259cc8ef065a)) (q (w 0xe6c1884b3b849a 0x1bdc3894b3d8d8e 0xc443408308967f 0x22ca188c3990613) (w 0x16c0b64b41823a 0x2d1620985dc9687 0x2c25a3c68d0a19 0x2a1c1774b49809e)))) (q (q (q (w 0x2c840b54a878ea2 0x2d3608e88ba9697 0x2d3e26c82df0d49 0x174a59dcb3b124d) (w 0x2bc25a8c7ed0ff6 0x2fc0e74af18d8e 0x2d5606784ea96a7 0x1a925abc4d50a2d)) (q (w 0x6125acc34d0696 0x2b7c2864b5b80f6 0x2c325aec6c70626 0x9c41cb4b0d86f6) (w 0x155c37643918722 0x2d7e390893a872f 0x1bb25b0ca2d05dd 0x7a45954b638aa6))) (q (q (w 0x135427d4b6581be 0x2d962928b6496cf 0x2caa5b4c8390fe5 0x1a242f34b2b8a4a) (w 0xaf45864b6b8a1a 0x22425b6c3dd07b2 0x37c4ff4b6f81be 0x2dce32783a696e3)) (q (w 0x1bdc1bf870907b2 0xf7c16183a696eb 0x14fc5324b7787b2 0x2de614282f894cb) (w 0x2dee14587090d3a 0x11525bec9f502c9 0x6345314b7f8976 0x2ca40b2418b8316))))))) (q (q (q (q (q (q (w 0x2e0e2a486e89703 0x1b2c30b85c50bf5 0x1c0028150970b 0x2e26330827a970f) (w 0x2e2e1ee828707b1 0xf6415282870591 0x2b4c22b4b8d87ba 0x13b25c7c4ed15a7)) (q (w 0x2e460ed80df1702 0x2c0a55dcabb0fed 0x144a58bc2d7162e 0x25ea5c9c4db0b26) (w 0xa141804b95828a 0x166438a4b9787be 0x13aa5ccc6db075a 0x2e764ee8b9b9432))) (q (q (w 0x2c325b8c6b116e1 0x9ea5cfc37f139e 0x1c525d0c3710702 0x2ccc0b24ba38b42) (w 0x2e9e35a84ec974b 0x22d25d4c94b15ca 0x188c3754a499492 0x28ac2864bab8aa6)) (q (w 0x44408e8a48975b 0xb6411a82f89493 0x8141ef4baf84e2 0x2ece59081649763) (w 0x28a42864bb588aa 0x12c19047b58f6a 0xa44bd4a298092 0xb5c17d8b03017a)))) (q (q (q (w 0x2ee65898452976f 0x204a5ddc5c50bed 0xa9c12b48138aa6 0x2efe0208182977b) (w 0xc8418f8a291779 0x14325dec13f0a32 0x14844ff8bc19432 0x2f0e26586c30842)) (q (w 0x3ec0c2802305f9 0x2f1e55285ce978b 0x1a2c3f688070bd5 0xea45d047dd8fba) (w 0x1c125e4c3dd07be 0x1f745ae4bcb8cce 0x1c123eec6c30a1a 0x2d7627788319062))) (q (q (w 0x1fea3fbc81d0fed 0x2a2c2e64bcd8fda 0x2f463208708979f 0x16f2402c8111009) (w 0x165c2de4bd38b36 0x2f5e049818a97ab 0x1f4e3218b510fa5 0x1fe25a8ca8909dd)) (q (w 0x840bf47f99022 0x185c37248118306 0x3e41804bd98d96 0x2f6e15083dc81f3) (w 0x2f761bd8b0d074a 0xf641ef82c30749 0xaf404c82b297bf 0xdec5868bdd074a))))) (q (q (q (q (w 0xb0c1ef409997be 0x2db41d883a7161a 0x2f442e94bdd841a 0xc0417d82190d3a) (w 0x2f8614583de97a3 0x1c2424885b90ca6 0x8e420d85fa97c7 0x2f9e2d983dc97cb)) (q (w 0x4225f4c9e51031 0x1400585770afe 0x2fb61d1827a97d7 0x2fbe36a83ad0639) (w 0xc025abc53516ad 0x13aa5f8c0210046 0x1aac4d04a9d953a 0x11c12a4bf38d4e))) (q (q (w 0x273a5fac2a70632 0x132c4d24bf78e12 0x10844c64bf9932e 0x2da43eb4bfb9352) (w 0xfe428685d116d3 0x2a0a5fec5c10842 0x10c2fd4a838546 0x2e5e1bd8b9697ff)) (q (w 0xc04600c2d91505 0x13ea601c3df05f6 0x1a8417c4c0581fe 0x302636885fa980f) (w 0xbf2605c4bb08ad 0x13546024c0d8d42 0xf741528712981f 0x1ccc0014c11874e)))) (q (q (q (w 0x6a4042818a8e67 0x1452609c1dd034e 0xe641ec4c158b32 0xea45ed831c982f) (w 0x24ec09588c897b7 0x2a4e1de8a929833 0xbf260dc2750725 0x1f2c2734c1d8462)) (q (w 0xfe428587d71072 0x1f5e35a84cb0a42 0x1c4c60fc2ab0639 0x308636a86f7077a) (w 0xb5c19182a70641 0x1a4437d827b1847 0x309e2e085e8984b 0xbf2614c6d90645))) (q (q (w 0x16645004b199632 0x1c00281589857 0x2c8e5918452985b 0x7523d1c7a50f45) (w 0xaa61dd831b0552 0xc8a617c2a10635 0x5c41478c319526 0x2b3417d82f914a6)) (q (w 0x30ce36a82d71842 0x30d621085c10bd5 0x30d2618c6d51861 0x1b541914c358d86) (w 0x30845664c37875a 0x102411a4c3985ae 0x1d4261dc2fd09f6 0x30c3524c3d979a)))))) (q (q (q (q (q (w 0x2e065c08b70987f 0x1742620c529131d 0x5943448751179a 0x2f360ed86b51722) (w 0x54e0ab800b02a5 0x55e0fe83a507b9 0x310e00580050211 0x13b2622c0470639)) (q (w 0x14844ee47d38fa6 0x200e40e8802988f 0x2bba40ec4cb09d5 0xdcc13d4c49854a) (w 0x39c2754c4b8706 0xe52627c6b9189b 0x2cfa628c26f04ea 0x31566258c53854a))) (q (q (w 0xf7262bc69d0e25 0x2e72617c3a9185e 0x10844e04b9d8996 0x316e04380a698b3) (w 0xc6a62ec4210a0d 0x1e943b14c5f8756 0x17fc4b5847e8ec7 0x1c4431f86990dfa)) (q (w 0x1c7c39189d298c3 0x2334095893e98c7 0x9ec1dc871498cb 0x18e43844c6795de) (w 0xf6417d8c030d3a 0x1a4438c4c0386fe 0x4ac49a47178e2e 0xfe44dc47199186)))) (q (q (q (w 0xb6c0ac4c699322 0x12bc4f64c6b85ae 0x11161f6844493db 0x1102332c63b0cc9) (w 0xfc42e3444187da 0x10fe1f6843e8b8f 0x1062270c3ef09c1 0xfac20a441987d6)) (q (w 0x105e1f58416882b 0x110a28dc53d0a35 0x18e4329444387da 0x195631c86548ca7) (w 0x1b9a636c6cf0645 0x14ec6074c6f8d9e 0x9061098240981f 0x10aa121c2130485))) (q (q (w 0x84410f442b87ca 0x1976319865c843f 0x170a202c3e30809 0x84411045c38c6a) (w 0x278619489e08443 0x2962520c6ad1481 0x51c53b4a598a7a 0x2abe0348aae94ef)) (q (w 0x204a584c6b91611 0x181c61a48138d96 0x28be3568a2e986b 0x13aa59ec12b1679) (w 0xe245bd4c718d62 0x2cb61948b2c96f7 0x2b2a580c6d91601 0x48c5244acb8c72))))) (q (q (q (q (w 0x2f7e0fd8bde9493 0x2624f4c32913d1 0x308c3e6409983f6 0x2f3606f8bcc8f9b) (w 0x27aa5fec6c317f9 0x1cc400149eb8422 0xe39580028e63 0x2ea395c7430175)) (q (w 0x1d1c05d47438e8a 0x1d163b8826c8177 0xa7a136c77504d9 0x1df414f47478ef6) (w 0xa7e3bf829e8ee3 0x11aa3bac7bb08d5 0x1f04235477b8f7a 0x11ae3e1846a8efb))) (q (q (w 0x12123bfc7c50909 0x1f2424e44858f8e 0x1eee3f0855e893b 0x170a2afc7e30abd) (w 0x1fbc2e147bd8fe2 0x1a3e40a868e8b87 0x1bd23e0c8290de9 0x20e439546f59056)) (q (w 0x1d1e41c87468e57 0x1dfa3ddc8390f75 0x20bc2af477f905e 0x1a3e417868e8abf) (w 0x1d823a8c7ed0ea1 0x1fb43a147618fda 0x1d763d2875c8e87 0x2ea3a0c7a50e81)))) (q (q (q (w 0x1e9414f40bb8f4a 0x1d164128744853f 0xa3bac8250ee9 0x209c3bd4003904e) (w 0x1d9e40b87668ef7 0x1da23d2c8170f55 0x203c1364769901e 0x1eae3f587ac84db)) (q (w 0x1cc23d6c7eb0fd1 0x1fac3be47318fd6 0x1f0e4b980108efb 0x4223ac4750021) (w 0xfac00843ef87de 0x1f1646c801087d7 0x423e3c9710021 0xfb400843e187c2))) (q (q (w 0xfc61f8801087db 0x42237c46f0021 0x23d4008447b88f6 0x1f864b380108f93) (w 0x423f1c95b0021 0x250c00847e992be 0x1fb64bf80108fd7 0x423f7c9770021)) (q (w 0x24ac00847f192c6 0x20564b58010901f 0x4240bc8730021 0x213c00848259222) (w 0x4644b8010904f 0x11fa007c00f08fd 0x3423f40098012 0x11fe10b87bc801b)))))))) (q (q (q (q (q (q (q (w 0xc6a2e1c2170b85 0xf3462a47bd9602 0x20ae36d8bbc9053 0x22aa417c60717f9) (w 0x8d241cc35d06be 0x213e17e8b190046 0x24006800f12f5 0x4c44bd48739396)) (q (w 0x4ac18648978276 0x1b642fd48d98736 0xc32488c24d11eb 0x1674006492b8f2a) (w 0xa8c16549438b2a 0x2c641c982fa8597 0xbba4adc69d0dfe 0xb6c17e495f94e6))) (q (q (w 0x2a4c53a49638456 0x25ae54f86e292cf 0x25c629185271301 0x25ce35586a91329) (w 0x25de19783351215 0x25fe48984211235 0x2b0c38a82af0785 0x108c3964a9f8dee)) (q (w 0x2c06285850909a6 0xfdc04384b70efd 0x16343be44b78c92 0x8a417e477f8b1e) (w 0x24625fec2d7177b 0x24ea62ac9210c1e 0x22ea639c9330c1e 0x261263ac8c10c26)))) (q (q (q (w 0x260263bc60f0c2a 0x274a63cc9950c26 0x277263dc9b90c1e 0x267263ec6bf0a46) (w 0x26fa63fc9950c1e 0x26e2640c6050c1e 0x2462641c6a70d52 0x2932642c6a90d5a)) (q (w 0x321e35a84030106 0xb44395c1890e55 0x7045eb81c29913 0x27f20e1c1c3012a) (w 0xe6c19382cf16c2 0x4ec09887c897af 0x323612685f69917 0x1c5c624c2871891))) (q (q (w 0xf741ec8715191f 0x1b4c2d58c918766 0x20a41d883dc9927 0xb0c5f648299896) (w 0x32561ef83d9057a 0xaf464bc3a907b9 0xf6264ccc951896 0xa417c48299052)) (q (w 0x2ebe5d782d91937 0xf645bd82a304f6 0x101264ecc0307be 0x133456244058f4e) (w 0x37c27447a7899e 0x327e59484e8958b 0x8642e84ca182da 0x139c06786890602))))) (q (q (q (q (w 0x194a651c6b509d2 0x277c6514ca5851e 0x12446524ca39472 0x1a4434b870905f2) (w 0x28e455482ee994f 0x14e43744ca9950a 0x1bdc38a4cab8d9a 0x32761bf8c9c995b)) (q (w 0x2ebe16c8baf05f5 0x32be16182bd04f5 0x1c42658c1150e59 0x1e2a659c6570b16) (w 0x50c066478b85a6 0xb541864cb589ba 0x2bf265cc115196f 0x16ac6564afd83b2))) (q (q (w 0x1b4c6564cbb8da6 0x17343208a52997b 0x32fe1f183e912ca 0x33061d683b31165) (w 0x44e069811302cd 0x232a661c4910ca5 0x168c4394cc58766 0x1a3433f830c998f)) (q (w 0x1d2c51c878d09d6 0x332608d81670e9a 0x32f2665c68d0619 0x224a666c5ab0766) (w 0xf820f7c84b03de 0x1182667c0f5020a 0x10b44f14cd18862 0x3356068873099a7)))) (q (q (q (w 0x24006800f0fd5 0x33661fc845699af 0x84410b85cf11c1 0x32c608f8cb099b7) (w 0x337610181f11081 0x295a66fc11b0619 0x190c2e64a578292 0xfa44b2897d19c3)) (q (w 0x9b43cd4ce387c6 0x14521d0c33b0742 0x1b4c38d45a98b52 0x2e560a68b948f37) (w 0x33961f383e309cd 0x339e36b84330a25 0x32b2674c2d705f5 0xffc39b4ceb877e))) (q (q (w 0xec2f547378c92 0x173c3fc881e8077 0x1aa435e85c10dc6 0x13a41ff87a6903f) (w 0x22aa676cce509d6 0x33a2677c37f06fa 0xe401d4cf186fe 0xee3a988228073)) (q (w 0x2332679c6e302d6 0x17042e64cf58b56 0x25041bf8cbe99ef 0xdfc5814cf992fa) (w 0x33f621985f499f7 0x33fe35e85c10071 0x309a680c02d07d5 0x4143f64d038d7a)))))) (q (q (q (q (q (w 0x335e4a88cd69a0b 0x289a683c6a30a2d 0x173267ac8cd19ea 0xc3a684c6310c6a) (w 0x3c1f64d0b8236 0x2400687f09a1b 0xf5a3f8c9a7001e 0x2c6461d4d0f8752)) (q (w 0x30ee50482db01ea 0x1c12688c4cd09cd 0x114a689c5cf0d06 0x13546734d1587fa) (w 0x123420b4ce78a6e 0x1c07a841789f6 0x2c0c58b82349a2f 0x8641a88b02846b))) (q (q (w 0x144c024814e9a33 0x1a642fa4d1b8a2e 0x1e544044d1d8e22 0x347e4ef8d089013) (w 0x58a690c5ab116d 0xa3c58141638ea2 0x3496254871a9a47 0x2645b682af1619)) (q (w 0x1c4204cc1fb17be 0xbf2693c63b0c7e 0x42417e4d298d3a 0x34b64ef85cc9a57) (w 0x343621684351a19 0x271c007800d0fdd 0x34c607a83ec9a5f 0x118a699c4d51411)))) (q (q (q (w 0x95269aca810832 0x34de2fd85f50556 0x117a69cc63d0b8d 0x117a69dc465004a) (w 0x3d427d4d3d8832 0x326e64d82fa9a7f 0x2b0c6a0c2af0cc9 0x12445294d43997a)) (q (w 0x351e01f84609a8b 0x14526a4c657184d 0xfba6a5c435029a 0x30e411a4d4d89ba) (w 0x40c1ba82fa846b 0x8d469187089a9f 0x22fa11ac6f71872 0x37c6384d238236))) (q (q (w 0x354e672895c9aa3 0x1cc4658823f061d 0xc723b9c7770ee6 0x2ba658c245077a) (w 0xc726aac0b1003e 0x8fc2f54d57848a 0x356e140821e9ab3 0x357620180e109d1)) (q (w 0x2e723b9c6c50ee5 0x31c2704d5f8d56 0x1b342a286e89ac3 0x2c400f808e9ac7) (w 0x12f42de401f815e 0x289a6b3c59f1acb 0x23ba513c5630d92 0x1c844824d6994d2))))) (q (q (q (q (w 0x124c0d9808e9ad7 0x2ac0588289004e 0x23e2538444804f 0xb22055c3ad11dd) (w 0xdfc1ef82a316f6 0x1cc07d81848367 0x35b638e89048513 0x24226b7cb97074d)) (q (w 0xa3c5294d6d9ada 0x35c658182d712ce 0xb5c48182fb02de 0x35c20b7c9031872) (w 0x2f126b8c9031872 0x5bc6b88c8b1866 0x29a20b7c90305ae 0x2c0404bc58aae))) (q (q (w 0x20440bf8183021a 0xeb436a88289867 0x23c410589031053 0x23b45e28907066a) (w 0x12fc013416f82de 0x6cc0068061012e 0x3bc07d83d90f92 0x15b44818c0306fe)) (q (w 0x155c55540278af6 0xcac0d9c907012f 0x5bc477802711da 0x23c44eb81b2804f) (w 0x9e0b780270367 0x5bc013820b0365 0x5be6b588f0804f 0x2d720d9c5570dd1)))) (q (q (q (w 0x1c124ebc6830d12 0x20cc2778b5d8d0a 0x17343fd87f9152a 0x35ae36586e89917) (w 0x2a542774d718aae 0x1c7448344ef8ff6 0x24140138909012e 0x35ce1fc8452804f)) (q (w 0x24125ffc04117fd 0x183c4824d758c2a 0x6a26bcc8fd1aef 0x30445d044838906) (w 0x19c1f74c118702 0x196420f85e69af7 0x35fe33f84ea9afb 0x6126c0c12b18f9))) (q (q (w 0x17726c1c17f007e 0x18244824d85981a 0xf626c4c8ff1b0f 0x7fc1ec4d8b875a) (w 0x363e2c587149b1b 0xf7a623c9e5188d 0xc0417d83d91802 0x13b417385d09803)) (q (w 0xb9e35a8a3913be 0x307a57ac6b515e9 0x1b0c4ee4c1f855e 0x1b3c6228c6c9b23) (w 0x12b43324c4585ae 0x175e2eb8ca49b27 0x1422562c3f91589 0x315c5f74ca58842))))))) (q (q (q (q (q (q (w 0x95a62bc2510cc2 0x11c3e44d95808e 0x365e18f831d017a 0x366636586170dcd) (w 0x366e2848a2b0bcd 0x36761018caf07bd 0x33862e086af19c1 0x17aa3b3c7670f7d)) (q (w 0xa945d04d9f9456 0x7c41d983d90e2e 0x1b246564af395e6 0x1c5460f8aee9b43) (w 0x2a326d1ca930e2e 0x17043038da587f2 0x365c6744da78d6a 0x24226d4c2d71936))) (q (q (w 0x16c46d14dab8e3a 0xb5c1bd86d517b6 0x9c434833111de 0x302a6d6c903161a) (w 0x1ffc5b54daf80ba 0x15245554b6b93ca 0x36ce6d689071b63 0x4440918c3711dd)) (q (w 0x23dc0f3805d02ca 0x2aac5ee8553108a 0x132c27587d50ea6 0x23e429280df0d62) (w 0x241c53288fb1b66 0xdfc44689091b5a 0x9c434890306fa 0x16cc15287169b5b)))) (q (q (q (w 0x36ce1d883d907ae 0x2de634e8b7915dd 0x5943a68a3913fd 0x2e5c09181e1019e) (w 0xe9c1e888ef115e 0x1ac438a83ad0766 0x9c434805d0a4a 0x1b244818bdd108a)) (q (w 0x36b45558db316f2 0x1b1c623874a93ff 0x4740f088ef02ca 0x35bc45783ad019e) (w 0x162c2d985a107b2 0x21a402e85251b5a 0x240c5ee8845004e 0x48c06f8b8096f3))) (q (q (w 0x76410288ef111a 0x14941eb83df075a 0x36a25c0c02710d2 0x27fa5cbc3ad0daa) (w 0x211402e8b8116f2 0x241c555890317ba 0x36b45cb88ef0662 0x2f8a4ffc02710d2)) (q (w 0x1bdc656870916e6 0x240c4ff8b791212 0x2aac2a988f70d92 0xcc44838a6511f6) (w 0x21a46d68b9711de 0x152447c49ff804e 0x241c55589ff16e7 0x21a45cb88ef0662))))) (q (q (q (q (w 0x2e3a4ffcdad004e 0x23fc30b88fd07f2 0x2e063d8845496f3 0x2aa5c7c54914d1) (w 0x21a44ff88ed0652 0x2f3c27640ab804e 0x241c1948d68972f 0x21a44ff88ed066e)) (q (w 0x5842864c47804e 0xb94382416188a6 0x20d42e685d30d06 0x13b43e88a950ff2) (w 0x38c35c83f90c86 0x132c2a988f70a3e 0x2e0c47c853f11f6 0x1b9c3008c47120a))) (q (q (w 0x241c19488ef0d9e 0x21a44ff88ed066e 0x2c7c0b042e5804e 0x13b43e587d113ca) (w 0x1a7438a41618996 0x4442c5831f1ad3 0x1b0c4f2850d0a0e 0x36b602e8b7e9b53)) (q (w 0xf741b88caf108a 0x313c446820507b2 0x10846d487b10f96 0xb9447e861711fe) (w 0x132c48286e70c02 0x154c29f88f711f6 0x23e44818c470a3e 0xca447786cf1706)))) (q (q (q (w 0x27fc4768337120e 0xb96055802710d2 0x2e02623c20d1931 0x12ec5bc84211b52) (w 0x132c623884500ba 0x23dc47d89050c02 0x147c2a9853f0dce 0x2ac17289090dd2)) (q (w 0x2e0c47c86b901c6 0xca448388ef0d9e 0x240c4ff88ed066e 0x20ba055c02710d2) (w 0x33c0af8acf0432 0x132c35a83f902c2 0x2b0a172c4210d86 0x179c48486570b5e))) (q (q (w 0x108436186790d62 0x2e0c47c855311ee 0x299447d86cf0dd2 0x241c59c8c6f0c02) (w 0x21a405588f10672 0x33c58c49ff804e 0x16bc5e18da316f3 0xe1c5634b8185ae)) (q (w 0x27fc4818b809933 0x147c28687db100a 0x1ba42a988f70842 0x1b3c5c188f90996) (w 0x299447d86c31672 0xce4483833311da 0x9c43480ab11e2 0x9ec64c810893ff)))))) (q (q (q (q (q (w 0xed43e6800b000a 0x308c19088af04ae 0x27fc088811d18da 0x240c2f182e511fa) (w 0x23ec637860105ae 0x2e0c47c851f14ca 0x1b3c374855311ee 0x241c19988ed1672)) (q (w 0x21a405588f10672 0x8d448442e5804e 0x185c48289030e42 0x23b463782e511fe) (w 0xce44838b390666 0x9c43480ab11e2 0xb962978ac48157 0x1f362e086030b9d))) (q (q (w 0xc3465c823b0f15 0x351c28d478b8612 0x13e42ba800d097a 0xc2a4ffc4350ad6) (w 0x1432185c213042a 0x343c5f64ac58246 0xd1c5414b3987ae 0x20625c0c3df07b2)) (q (w 0x327c0b34bed8f1a 0x327e0388abc9933 0xc0417d82db1a01 0x351e06e81669a1f) (w 0xf826d4c6010dcd 0x14945624db3817e 0x36d636383e707ca 0xbba6dbc6b119c9)))) (q (q (q (w 0xac40ea4db99512 0x3f46d94dbb8e2e 0x36f630a89749b67 0x25f46dfc71d12e9) (w 0x370e0ed8cc89b83 0x25826e2c60f12e9 0x1c8c4ba4dc7958a 0xf9c1f28a049b93)) (q (w 0x197c21785f4940b 0x8ac1804dcb8da2 0x8040fc819a9b9b 0x33f636b8cfc9b9f) (w 0x1f7a6e8c07b11e5 0x1c44794dd38ec6 0x37266e489409bab 0x33926ebc59d0e2d))) (q (q (w 0x1b042918a051432 0x241f04dd98d56 0x2a2452d4ddb801e 0xb3c073835d05de) (w 0x1aac19783e307ce 0x377e11488f29bbb 0x25726f0c40d08c1 0x1aac4be8de38aee)) (q (w 0xd1c1ec4de58d4e 0x2fc0d7819f0686 0x82c1ec41af8416 0x67c1a183471bcf) (w 0x2e065c083009bd3 0x37026f5c5971ac9 0x37a66f48ded8afe 0x37be4b0851b12b1))))) (q (q (q (q (w 0x5fa6f8c5230a5a 0x36f44ac4df38416 0x37c43718df30aaa 0x1aac360896f001e) (w 0xbba6fac0c512ba 0x22541b38df781ce 0x37d42bd857d12fa 0x1f5451c873b1036)) (q (w 0xcac167895d0d56 0x3c2be88949beb 0x139c52d8df101ce 0xf8c1f3896f1bea) (w 0x296e062895d0d56 0x184c040896312c9 0x2c7c45b84530132 0x25644b087d11bb2))) (q (q (w 0x147c2aa854119ca 0x243c0bd817f009e 0x37a400380c514b6 0x25bc1f2820b035e) (w 0x6be4ae86ab07c6 0x296e1a1837d033d 0x37ca6f4c54b02fd 0x6ba6f8c0c50a96)) (q (w 0x24a42b28dc90a96 0x37566ea81849beb 0x13f41f0815903ee 0x7fc0fb819a9bf3) (w 0x37a46fa8df89bf7 0x6bc6d98df11bf6 0x37a62b28dc91252 0x37a44b0853b1ba9)))) (q (q (q (w 0x36cc6f883e11bf6 0x24a42b28dc9035e 0x292e36b8a4a835f 0xf826d9c37f0601) (w 0x32417d4dd59bbe 0x13ea6eac37f1baa 0x37546d94ddf8812 0x375611588f29b67)) (q (w 0x1c5a6d9cdb31b81 0xd2c64d4de98b42 0xf8452d8101033e 0xd2e2b28db3017e) (w 0x292c06281cd029d 0x25644b4853719ce 0x13540d786130c0a 0x36fc2c2897c94b7))) (q (q (w 0x1b7c52d8dc69b67 0x1cf43fc87030b9a 0xbbc3c0878713ca 0x3742bb897d06ce) (w 0xf9c1f28db3112a 0xcc436083e907c6 0x24a416781af10e2 0x25941a5890f0d5a)) (q (w 0x1c0e69d8d3c8dbf 0x28e440d8dc50dc5 0x257429880e309da 0xf8c1f389650dbe) (w 0x6bc43883310d82 0xd2c48786ad1252 0x1bdc1c187088dbf 0x46c1cc830c94b7))))))))) (q (q (q (q (q (q (q (q (w 0x296e3278a5a9a7b 0x1b4c2cc8715074e 0x25d438e897d0dee 0x225236fc6df12de) (w 0xbbc4ae80dd0b0a 0x22526d9c2cf13c2 0x1de46d983630afe 0xa646df897d0dea)) (q (w 0x1cec347830d067e 0x48c3ef87d90f2a 0x25842958b2d158a 0x235c1f383e50dbe) (w 0x1b0423483e912da 0xb3c0d788710662 0xd2c48786ad1252 0xd2e49587de835f))) (q (q (w 0x220d7c1af1b91 0xd0c6338d450b5a 0x67c0cd827104ea 0x2e8a2d6c6c912de) (w 0x1b7e36486f70782 0xcb40f480df1931 0x155c4b088710246 0x1bd61f1851f0a7e)) (q (w 0x25e42b2857f0b59 0x16f22d6c3e1035e 0x1cec3fe48d7897e 0x25b64fa81669257) (w 0x3264595852f1bdd 0x243a596c3e307ca 0x2cb41948c9985f6 0x2cb606f811b03b6)))) (q (q (q (w 0x25745968de710e1 0x65445b88950aee 0x31405f8347032e 0x25bc248800f0192) (w 0x65e2ab8df2832b 0xf641ef82a31545 0x7f40ce4aa392de 0x14320d6caa3035a)) (q (w 0x2a8e1f383e50d8e 0x65638481950359 0x32620d6c4a91585 0x167c46b4b2d864e) (w 0x77c0f588b7109a 0x28740d341eb83b2 0xd7435c80e705de 0x7ac17d890f059e))) (q (q (w 0x15fc2bb889512ba 0x2fc0648b2d030e 0x15fc37a88948193 0x3c064854912ba) (w 0x25bc0ca89411a8a 0x65629f8a4e8193 0x46c0f5c3290619 0x1bdc06446f5859e)) (q (w 0x7d403b817a8193 0x7240e38da083eb 0x31405f855702fe 0x72636586e4838f) (w 0x1ae40738b5105dd 0x672426c3e307ce 0x6c61a181c70362 0x71e0ce81b71a41))))) (q (q (q (q (w 0x1e220d8c1b10191 0x78c4f081c10ec2 0x22dc487839b0236 0x25740e3818f0716) (w 0x162c253800f0b02 0x61c4b785170a32 0xd0c1a880c50196 0x22520c3c53f0d9a)) (q (w 0x2784487838b16ca 0xf946da87df0e76 0x25846f1832d06a2 0x32a43ec4187830e) (w 0x25746da85250d72 0x37419483e30aee 0x25843668194831f 0x22540ce890f031e))) (q (q (w 0x61c4a0838506fe 0xd441a181b110e2 0x16b406580c50192 0x6bc4bc85651252) (w 0x32e24684fa8193 0x61e1a683470e29 0x25e20c7c61f11e5 0x371a0cac1af012e)) (q (w 0xf9c1f2851f0a7e 0x71e31288f28363 0x2aac6718b690361 0x29944b086c712ea) (w 0x25f435785c90c02 0x2a5a0d8c6c90dce 0x16b64b2834d838e 0x3240ca88710362)))) (q (q (q (w 0x32649481af12f2 0x65628980490a2d 0x159c0d0c5ab0341 0x135429c819516b2) (w 0x16f20d7c6cd0016 0x14bc6db41b18b32 0x1fec54a81af12ba 0x171c4ba86af19c6)) (q (w 0x18a430f896512b2 0x3244b788f30c4a 0x60a0d7c97d0c02 0x145426d80431b9e) (w 0x4f4366800b032a 0x6bc43885990a8a 0x2d640d041af8192 0x6542b3800b0b8e))) (q (q (w 0x32429c84d50d9a 0x66a0d0c1c712de 0x10f428c81cd0b0a 0x14e40ca85670342) (w 0x1b34064800b09aa 0x10ec28a41a1835e 0x66c0068149038f 0x736005857f0af6)) (q (w 0xe3440089df197d 0x195c13d819f0bce 0x350c38882af08ee 0xf9437b8cbd030e) (w 0x25a436683e912de 0x18944b286b50b32 0x6844ae818f11e6 0x3240058601035e)))))) (q (q (q (q (q (w 0x68636686e6830f 0x63c0d04187830e 0x24a40c386c512d2 0xe6c0f281c0830f) (w 0x28e428f8ce48343 0x155c4388db50fb2 0x1ae407184ec835f 0x1b9a0e0c3e307ce)) (q (w 0x338a0c7c6cb031e 0x154c4ac860b069a 0x21c46da87d913be 0x257435887010aae) (w 0x34aa0f2c9750a92 0x8ac37386970afe 0x6bc35a89650c4a 0x243c47981e512fa))) (q (q (w 0x36d43ec8a390382 0x15242ab895d10e2 0x2aac002800b0a3e 0x4d40ea41c192d2) (w 0x5aa0f2c00b1b9e 0x7044b0434d80ba 0x1c446a087148383 0x70228cc6c90877)) (q (w 0x24a40648187031e 0x63e6b38518830f 0x29ba0e0c4090bb1 0x28e46a945458ab2) (w 0x37c50f8db48b8f 0x7923b0c3e307ce 0x67c00683470136 0x281445b85650af6)))) (q (q (q (w 0x28843e5858b13ca 0xf9c4b783e509da 0x21c400586c107c6 0x225435585230ec2) (w 0x243c1bf8b8083cb 0x82c0f280cf01ce 0x148c3b0887112de 0x25746e488950d56)) (q (w 0x61c4bc80c90aee 0x93c60441e59252 0x259450ec4370b8a 0x183c4ac896911e6) (w 0x1b8c30086150c12 0x7962bf81e4949f 0x29be2b3859b0335 0x5241a3809b03a9))) (q (q (w 0x15ec0cd819f001a 0x29bc2b281cd0b72 0x2584005896f0afe 0x652064c0c903ca) (w 0x295a0cdc6910d36 0xb3c17741cd8b36 0x4f4551896083cb 0x3246e04a578222)) (q (w 0x1182064c18712f2 0x354a0c3c4c1080e 0x1f6444a8a390af2 0x257456286ab0ec2) (w 0xf9429e854712c2 0x147c49486c107ce 0x29be6de86e28ec3 0x2a8e4ac8a391036))))) (q (q (q (q (w 0x2b144f2881914dd 0x2a8c6a9853512c2 0x147c36083e707ca 0x1d844ac89290662) (w 0x171c40d47619bca 0x2574355851f0b8f 0x1bdc5ba8be294df 0x1b8c195890f06fe)) (q (w 0x1b044b789750c2a 0x1aac2aa89590a3e 0x152c537820b12ba 0x1d844388dc91b82) (w 0x138c2e347619252 0x13740664a6f8d56 0x2a8e09980ef05b6 0x2a8628d8aa10019))) (q (q (w 0x281443881f9116d 0x22de1f383e5158a 0xcc44a0820b10e1 0x346ed4a05865e) (w 0x99415383dc965b 0x2cb64b78b2c96a3 0x11820e3c13d038d 0x61c5504b658982)) (q (w 0x61e033813d086a 0x5f25b4c62711e5 0x13b445b8a57019e 0x206c40c8a3913ca) (w 0x99a45bc3e307ce 0x28141158183008e 0x2da445b8a4f004e 0x19c36086ab0a46)))) (q (q (q (w 0x9e4b7818712c2 0x102459684bd19a1 0x9c4ae856b0aea 0xa5432a402780ce) (w 0xa545b485e0852b 0x32665b484669703 0x15b45c04cbf897a 0xf8407d8231005e)) (q (w 0x32fc59680c91546 0x24a43b08975004e 0x17146ea85dc8193 0x2da423180c9088a) (w 0x1d844ba8027197e 0x130464c40c99252 0xbf2064c7610192 0x3bc551c2db1baa))) (q (q (w 0x9c064840d07c2 0x9e494876112ea 0x32635585230dc5 0x9a5c0c4d91bbd) (w 0x17142ee40279ba2 0x8c420689691933 0x293c37183e10c12 0x1b0455185c712d3)) (q (w 0x2da4271833112ea 0x1aac01388710a62 0x30c61545c79252 0x25a44b08aa3817a) (w 0x28e44f2881b158a 0x171c06784ed0f96 0xf94355853116d2 0x1d8436083e307ce))))))) (q (q (q (q (q (q (w 0x9c438833112ea 0x379452745c79252 0x14ac5628add1042 0xf9466789ff12c2) (w 0xcc436083e712de 0x1a7c5b48ac892d3 0x25a46ef85770aea 0x21c42e3895d0812)) (q (w 0x1d84494896f004e 0x15dc4be402792ea 0x25a64ba85c78e3a 0x10624ffc71d12f9) (w 0x25a4013802b091a 0x10d45b28aa096d3 0x3bc1f08067027a 0x25aa21ac96f01f6))) (q (q (w 0xf8c1f383310a62 0x2da421a496b8d82 0x33c4b588710ec2 0x25d4307896912ba) (w 0x24a401389650d52 0xcbc3fc8cf8886b 0x22dc2768a4f0fa2 0x1b041f183e70a46)) (q (w 0x1aa4307896b10e2 0x10d44b048b792ca 0x19c3b08701116e 0x21c407780fb07c2) (w 0x25a44ae80cf12d6 0x259435489750c1e 0x338a21ac929004e 0xf9c067843509de)))) (q (q (q (w 0x259430786a907c6 0x25a44ae8975004e 0x82c3918940886b 0x13bc6e8818489df) (w 0x10d621a89750ec2 0x14c4277ca6f0dc5 0x257421a88710662 0x2594354860f12d2)) (q (w 0x25d449486c1004e 0x1b0435584ee804f 0x24a419889750c2a 0x378c01389590a66) (w 0x300a21ac97513fe 0x25f439189410416 0x10d443889751b7e 0x21c407f895c886b))) (q (q (w 0x60a277c5330a5a 0x114c371804f140a 0x2c7c40d83e114ae 0x28e407d80ef13ca) (w 0x13b443887cb0fa2 0x171c4ae86ab12d6 0x185421a80cf09de 0xf944ba802712b2)) (q (w 0x24a436083e307ce 0x1da43e040278ec2 0x11a4000860f0442 0xf866dc84ec8003) (w 0x1b8a21ac3e307ce 0x1cf440d8a410002 0xd9c1aa83630e76 0x10d43ea87cb1472))))) (q (q (q (q (w 0xf8c1f380e709da 0xcac16786c107d2 0x37b444a40018d5a 0x24a44ae89750002) (w 0x1c5a000c027121e 0x21aac4a10946 0x37744a0400192d2 0x10d6100820b112a)) (q (w 0x2254234c3671099 0x13be2bd857d12fa 0x37042b68bd51659 0x2584438843509de) (w 0x25a44ae85230a62 0x256221ac32b059e 0x2574596852d097a 0x13be24485770ada))) (q (q (w 0x225425e856f1659 0x1224296846912b2 0x2572234c4ef12fa 0xb3c21a846912d2) (w 0x9c48780010656 0x25e2000c9290ec2 0x1952013c0011556 0x136c0ca44358526)) (q (w 0x13be30f86ea88d3 0x25740d786b50b59 0x9c29f854912c2 0x6494800112f2) (w 0x213a013c4dd1495 0x2ca40b441af80f6 0x171e69687d88b5b 0x144a375c2190bc1)))) (q (q (q (w 0x136c28b47618882 0x1f0637b8b988ed3 0x20a2426c24d04cd 0x25044be884f8416) (w 0x44b787230e3a 0x22de0788b80912b 0x4ec487c0670305 0x25d444a89789253)) (q (w 0x258636d8324912b 0x25961df8d69146d 0xc6a4b4c559142d 0x2f14000496b875a) (w 0x9341904895912a 0x94015818092df 0x281626e8c2a93ff 0x292e11580ef05f9))) (q (q (w 0x1554527c07b0305 0x6be0d7818094af 0x2b3a537c5990e21 0x13dc2ee4aa18456) (w 0x26b429089a0965b 0x1b0c4d74b659322 0x1c844d04b699346 0x1c844ea4bd5928e)) (q (w 0x27c265fc9d112aa 0x27e41874ccf81c6 0x2400787e899c7 0x353267cc99b001a) (w 0x1b5c28a8517087a 0x34ae16c82f89a43 0xae45304d2d8456 0x350636c831c94c3)))))) (q (q (q (q (q (w 0x119c25480430889 0x13e420c4d5388be 0x1b442fa4d698056 0x1fd636c87f49b67) (w 0x9026dac5490dc9 0xa6e2f385eb0536 0x35f26dbc5c51221 0x19d41864d7d8c16)) (q (w 0x7f464946758cfa 0x36407487329927 0x3400788169b7b 0x1cd26dfc8810012) (w 0x2d4a6e0c4d901ea 0xd1c0cf4b53817a 0x12f4260800c868f 0x183430a89be9b8b))) (q (q (w 0xcdc35686e29b8f 0x373e4fc830c9b93 0x27943c681230d8e 0x229c2c2899c9ba3) (w 0x34ba6eac0dd01c6 0x351a697c9c70012 0x841314ddb83b6 0x1b4c5c94ddd8052)) (q (w 0x73e1a381ce9bc7 0xd1e03d854f0309 0x14526f2c0fb1631 0x36da6f3c13f0a82) (w 0x12bc3324db78c36 0x1a745ed4ded8562 0xf645d08c111bdf 0x1432608c6d5075a)))) (q (q (q (w 0x1e544f2830f007a 0x37c609688231032 0x1b8a6f9c625119d 0x20ba6fac1670076) (w 0x28ac284482f8996 0x2e726fcc421186a 0x18a44674dfb819e 0xbec05e87c49bfb)) (q (w 0xc741228acd162e 0xb5c4728c6d188a 0x88c11a4dff8d9e 0xef456682f91526) (w 0x30fa700c2d711ca 0x9ec3e28d390692 0x2394111824b049a 0x233a61fc6cf05ae))) (q (q (w 0xbe47008e038456 0xb5c47283bd159a 0x38046ff88ce9c03 0x38062a98aaa9bff) (w 0x2394702c2231525 0x1c844734e07988a 0x382e6ff8e0991d6 0x17aa706c61f119d)) (q (w 0x38344714bad975a 0x2f470387c49c1f 0xb5c58b82fb05f2 0x38461d48d569c0f) (w 0x23544678e07161a 0x1b3c16b88e51c16 0x2c3470488d49c0f 0x381c6ff8c2311ca))))) (q (q (q (q (w 0x8ac61f4dff8d9e 0x2c5c17d82f9119e 0x31b461183211bfe 0x2c5e36782d71c0e) (w 0x17aa5bccb7909d5 0x85c10986c30842 0x2ef60828bbc987f 0x34ca533c14d14cd)) (q (w 0x16646f34c6d8a6e 0x2c5c38f88e89a67 0x8441fc85d09bcf 0x2c341eb4dff842e) (w 0x2fbc467824504ba 0x23946f388d5075a 0x98459c4de785ae 0x23941bf8cfb0446))) (q (q (w 0x2ce64678de711d6 0x23a46f3c72311cd 0x2ce659c88d5162e 0x2ff2703cde711a9) (w 0x4c43e24bfd81f6 0x1c7c46a4e098276 0x38265fe8e089c17 0x382e5868e0b11d5)) (q (w 0x239456782231861 0x3ec3e24e139c12 0x92c7098e1581de 0xb5c36a8e090642) (w 0x9ec69c8b049c13 0x2c1647282230456 0x384e16b834105f1 0x382a01dc03b02d9)))) (q (q (q (w 0x384c13d82f90712 0x308c47280c3160a 0xb5c190824d0646 0x326a582cb1711d2) (w 0x9ac709827b050e 0x2c143e282290042 0xc8461183230496 0x2c1659c82d711ca)) (q (w 0x382e114802104cd 0x1f1401f8e0504cd 0x2ce447283191c16 0x1c7c4754b39817a) (w 0x37d430488e69c0b 0x384e35e833903d2 0x23ac70bc71d11cd 0x14c470988d519f6))) (q (q (w 0x40446e888b0d56 0x1f144718bbd0452 0x2ce418e8047049a 0xb5c5828111017a) (w 0x38244338b1711d2 0x2a42582c6d5019e 0x2b347024b398752 0x2c5e58b88e911ca)) (q (w 0x31612580c502a1 0x2c1416b8b1705f5 0x2c5e16b86d51962 0xb5c4728b0d05f5) (w 0x2c1658b88d5160a 0x2354582824517dd 0x2eea582c2d7162e 0x2c144674b1784a2)))))))) (q (q (q (q (q (q (q (w 0x19403082c8960b 0x2dec151813d0306 0x300c1ef83d91c2a 0x23a2030c37f0416) (w 0x16646564bbb9ac6 0x1847034cb18da6 0x1a8c17e40619776 0x4ac50888ac9777)) (q (w 0x2fb41874e058222 0x382610a82130dc6 0xf7c1308d2b14c1 0x34ae472837f0416) (w 0x233c695872311a9 0x34ae55588e911ce 0x1940fc8e1502fd 0x4440958e05115a))) (q (q (w 0x2372702cb0511a6 0x20640648e138aee 0x854109830f0f1a 0x23a458288d30d8e) (w 0x237c4678e051556 0x194c384406180c2 0xd246968e058af6 0xf7c1ec8b7b14c2)) (q (w 0xcbc46a837f0416 0x234c47288cf00c2 0x18655588e9160a 0x38565668e151a1d) (w 0x23a470cc60f11cd 0x385270dc0611556 0x99c2ee8249049e 0x236c471807b0b8a)))) (q (q (q (w 0x8ac47386150c12 0x23a44728e1b11c2 0x233c0308d2b1556 0x3400787c480c3) (w 0x1b445d147c58012 0x1bbc61f839911c6 0x1e5434787ff0616 0x208c40d8819115a)) (q (w 0x85470480c90256 0x1aac26586c1042e 0x18544734d2b865e 0xd246968be29c2b) (w 0x82c1ef8a6107b2 0x385469588d506fe 0x2c1446988e5119e 0x236c2ab88e90a3e))) (q (q (w 0x237c2a588dd0aaa 0x2382030c0610a82 0x17ac4714d2b9c32 0x166c28a841b0866) (w 0x1ffc46f88ad0a7a 0x206408881230236 0x14c435586e31c12 0x85c109857711ba)) (q (w 0x18443383310d82 0x305a70acb0511a6 0x1e54456830b03fa 0x1b8c70488230236) (w 0x2c1446983310d82 0x1aac7094c178a66 0x219c70a88db182e 0x379c46a837f00c2))))) (q (q (q (q (w 0x29841248264982f 0x238c1158d2d04f6 0x193c4738609119e 0x3826300837f11ca) (w 0x1c2434c8e030bb5 0x379c46a837f1c12 0x305c6958c170c02 0x34ae3008a96982f)) (q (w 0x305c6f3ca9711d1 0x3826091830e9c07 0x2b7456284cb1c25 0x30d42108529100e) (w 0x238447188df0d8a 0x189430f8a6511b6 0x23a470188cf0c52 0x84c0308867182e))) (q (q (w 0x2a5a030cb0511a6 0x187c4714c178c52 0x380e35d86c50dce 0xf62709c22f164d) (w 0xe6465d4e1583ee 0x84c685830b115a 0x1b4459f48ad842a 0x386611182649977)) (q (w 0x233a4f7c2a513dd 0x380e58288d31c06 0x386e32b858b0e2d 0x17a270ec48f0829) (w 0x37cc54b4e1f8ffe 0x12ec02e8cd89be7 0x210c46e886711b6 0x2e0c28f85570aa6)))) (q (q (q (w 0x1edc3648aab17ba 0x1abc32185cf0ff6 0x2a5c3008df311c2 0x23ac10b821111ca) (w 0x82c1ee484380c2 0x210e42188e697bb 0x219c091832d061d 0x234c10a8213012e)) (q (w 0x299446f8e03160a 0x236a421c84311aa 0x38344718c3f1c02 0x201454b8601160b) (w 0x299446f88430f22 0x1abc5e38c3e8f23 0x239c47088e30c86 0x236c46786250c3e))) (q (q (w 0x85c10886011bfa 0x210e3688714842f 0x23a4030871d11d5 0xd1a030c8e70f22) (w 0x30ea1a3c20b01fe 0xdbc696479189b2 0x30ee0f3816c978f 0x23a266cc64311cd)) (q (w 0x12a421f4df39c2e 0x336466d4e038bee 0x1acc300862511c2 0x1b9c66cc06111a2) (w 0x380c4884cdb919e 0x93c21b85fa9c07 0x336666c88ce9c43 0x37cc4ef86c919b5)))))) (q (q (q (q (q (w 0x122e24585d899b7 0x379a707cc3f1c1d 0x37f446d4de79c2e 0x20045828de69bfb) (w 0x2c1670b88e919b6 0x85410983291c11 0x234a6f3c06111a2 0x336c3c78de718de)) (q (w 0x2c143008e1711d2 0x219c2a886ec99b7 0x23a4582860119b6 0x37fa582c8dd1c2e) (w 0x277c66c4aa5954a 0x33644008e0e99b3 0xe5c6fe83970c02 0xcac3714cd99be6))) (q (q (w 0x1b9a6f9c52319b7 0x28b46f34217842e 0x18446882111612 0x33644338b051bcf) (w 0x234c36782169bfb 0x2a5427542179bfa 0xcdc59a8dfd8f12 0x38c292821711d2)) (q (w 0x2c142658cd910ce 0x85e03088d10d66 0xe641e48d8d11a9 0x2b8c5304b0586a2) (w 0x381c4728ab903fe 0xc2e582830b11a6 0xcac46988e51051 0x184468833511aa)))) (q (q (q (w 0x234419a88d50416 0x31344454ab980c2 0x18446886b90afe 0x2c162aa8b5a95c7) (w 0x2ae619b8ab910cd 0x132c10b8ae311d5 0x233a571c8e90a46 0x39c1a8888b0616)) (q (w 0x2cd417882ed10ce 0x234435c8211042a 0x1844688ab900c2 0x2b8c3ea87950e76) (w 0x85610b88eb11d2 0x238446d8aa5187d 0x187c312862911c6 0x18446886b90c02))) (q (q (w 0x234c46786cf0dce 0x219c04b821485db 0x85610a82ed1bce 0x237410b857711d5) (w 0x1ec0be4215842a 0x85e36c8b1682fb 0x238c35f8e0d11d1 0x23a437382150d86)) (q (w 0x85610a86bb0d7e 0xbb610a8a6511bd 0x1f12185c0710309 0x4cc01347c591ca) (w 0x15ec25187c4804f 0x82c38885bd0ada 0x235436986f70b32 0x23a410a88df0e46))))) (q (q (q (q (w 0x237c2a088e705da 0x161446e47c5842a 0xbb44748337166a 0x23522c2c06111a2) (w 0x85446f87231732 0x233e47382ed11d2 0x28b42c248d58dee 0x235446986c1115a)) (q (w 0x219c19b821511be 0x234417688e90f8a 0x13c585458580c2 0x28bc46788d2915b) (w 0x84c2cc8cad0732 0x219c2c2888b01ba 0x234417688e90f8a 0x237c369821100c2))) (q (q (w 0x385c47586f7042a 0x21c2030c2ed11d2 0xfa42e14211912a 0x8561f4847e8427) (w 0x35a214ac4950529 0x14f40e642ed891a 0x11fe2a788b6839b 0x340a013c543004d)) (q (w 0x181467f44958c0a 0x32635f80c88b0b 0x299a2e1c6c90e29 0x35464447c58db6) (w 0x219e36388d881ab 0x207a438c6f712b5 0x1b1c562481f8c0a 0x61e2a181869117)))) (q (q (q (w 0x20ba44ac329199d 0x1ae4654482f8a42 0x1cde3588736916f 0x275a467c6d31a85) (w 0x1afc6af48d18cf2 0x235615c8b5091a7 0x2daa46cc6d918ad 0x7fc60848db8d86)) (q (w 0x237e3638df091bb 0x368a470c0e5190d 0x1b1c67148e38daa 0x586294816091cb) (w 0x42e0858007021d 0x43e2fc86930bf9 0x345a2fcc2db1495 0x1ad441745fd89b2))) (q (q (w 0x234e29188d2905f 0x34d246cc3bd11b1 0x217a473c4630056 0x25ea474c90700f2) (w 0x33ea475c90700d2 0x36c66a495b8446 0x22dc40d49d780c2 0x257a516cdc9066e)) (q (w 0x257e3568dc9066e 0x44418a8d8f13b9 0x8741784a2f8d3a 0xfe456984e69497) (w 0xbaa533c4cb0a42 0x1c241a884eb1512 0x2ae62bf8892954b 0x2392562cd390d49))))))) (q (q (q (q (q (q (w 0x1432472c78d13ca 0x108429484d3022e 0x24ac2e84ae38d86 0x33aa495c6b705e2) (w 0x27d44ee4b0b8daa 0x48c5e149f582ce 0x1afc36189c0962f 0x2d4621085e6966b)) (q (w 0x48c0b44b5b8b82 0x1bdc4214b6b8662 0x1bdc36a86a49823 0x1941258266987f) (w 0x2c002810c989b 0x1dec3f2859098af 0x1b0c210850c8fcb 0x322632285cc990f))) (q (q (w 0x32a6344867b07ee 0x3aa667c1051a61 0x3ae03087270e92 0x1d2609980ef02fd) (w 0x2fa663e8be90191 0x33562a5820b0309 0x2632017c295005d 0xa5663b89b50c26)) (q (w 0x24c263bc661021d 0x1c6a66cc6bf0d82 0x1b1c4d54ce38cc2 0x2e22675ccd9127a) (w 0x2e2636885ff0c76 0x34004800f104d 0x4b40754cff90b6 0x2e8a075c123024e)))) (q (q (q (w 0x9345f74d038766 0x3d44b185fc9a2f 0x11c02585149a63 0xfc02185149a87) (w 0x1b5c2198b929abf 0x4742c6850a9727 0x36363d7842a9ad3 0x59c01b80e10e66)) (q (w 0x44e030811302d6 0xc070840109d9 0xf421587a90ef6 0x44c0dc83091972) (w 0x1d4c51c89e51116 0x206c40c858d0f2a 0x132c0648be91046 0x184198811d0d56))) (q (q (w 0x130c25f80088007 0x44e030818a81c3 0x1c9a0c5c0611825 0x1843d3440180c2) (w 0x1cce03087328e4f 0x1cc2396c0610e59 0x1843bb473180c2 0x70e03081c28eef)) (q (w 0x1d123bcc0610ef1 0x184136474580c2 0x1e9e0308b0084db 0x298a3d4c06119d9) (w 0x1841d04a6380c2 0x1dce03087728743 0x36f23c5c0610f15 0x18944d7406180c2))))) (q (q (q (q (w 0x1dbc1214b018c3e 0x1dbc1204c138e62 0x2de05b80390e62 0x1714126861b0bed) (w 0x33b603d826a8483 0x1cfa6c7c06108d5 0x2b0a02fc05f0802 0x368e49f873f8d92)) (q (w 0x2d6c1fc82e71001 0x3692173c6c30b82 0x48c4fa4da58b82 0x379e06f8dbd8d8e) (w 0x205a6f8c73308d5 0x2fc617c8bf105b6 0x36fa5d8cba11761 0x21a26ffc4910ada))) (q (q (w 0xa2c329827b178e 0x37fc33183d71102 0x37fe1bf8a530922 0x1584703c59d1b7d) (w 0x294c2488dff0e2e 0x381c5614dff86fe 0x294c2488ca70ada 0x37fc1d38a5b06fe)) (q (w 0x2f8c3744e079102 0x118443a4e0986fe 0xbb45f58bc317e2 0x22041808be3019e) (w 0x1aa42bb887706fe 0x128c43e8e09110a 0x1bdc6df865f0952 0xdfc529828f0922)))) (q (q (q (w 0x22041d38a5b10f6 0x21b40958e070e1a 0x37fc1d98865075a 0x2f8c68d4beb8ada) (w 0x1bdc17c86a305b6 0x1c343878beb10f2 0xdfc529828f1c0e 0xe9c52d83ad0766)) (q (w 0x2192386c8811bfe 0xeb41d9886d13fa 0x51428b470f8732 0x336a5f1c4dd0db6) (w 0x8c1324beb8d82 0x79c4444bf184d2 0x14bc47b4cdb83c2 0x14bc4cf4dff91f2))) (q (q (w 0x37444d4e078a66 0x1732706c0e31c13 0x357c5124bb99772 0x2772512c13d1a86) (w 0x2240544e0f8a4a 0x85270bc06b195e 0x856210842300c2 0x388e0f1811d13e9)) (q (w 0x38961378275071d 0x1b5c127843d0bf5 0x259c1228ae09c4f 0x3ec60e4ae18636) (w 0x38ae549871a9c53 0x38b635c835d1bed 0x38be391871d12ad 0x25c44c1852d1325)))))) (q (q (q (q (q (w 0x38c61fa8df092e3 0x240a4b7c6d912dd 0x38ce36586e70c3e 0x1b1c19481230619) (w 0xeb449c4e35859e 0x271c38e8bf69c6f 0x2fde1e686390c7e 0x38ce7198e399396)) (q (w 0x206c39d8a390e5d 0xb14481472f9046 0x18e431f87089c77 0x272c38e89c69c7b) (w 0x39063688d269c7f 0x902721c615138d 0x18640e042418db2 0x10fa722c63d0c72))) (q (q (w 0x1b646464e478086 0x1efc3d2842a991b 0x39266c088c68f4b 0x38e455585571c71) (w 0x60c05e81849c73 0xd9c3218c8a9c97 0x18244e34c8b8d72 0x393e0f0816c9c9b)) (q (w 0x70631e86390381 0x27a40f08e3b10b5 0x38ee54b89ca90b7 0xe6442d4e5197ee) (w 0x11f471c8dbf0236 0x173242dc47308f2 0x1741fc8165187a 0xc044c581e1019e)))) (q (q (q (w 0xb14130862919fe 0xf3442d891f1206 0x272c71989bd0b82 0xeb449c811b17ee) (w 0x38e46df83b3118e 0x3944239847908fa 0x14942cc87f084c3 0x11f471c8dbf04c2)) (q (w 0x38cc31f851908e6 0x98623c8bf71396 0x1b241308b831335 0x190c3578bf71396) (w 0x11ce3628e3684c3 0x26f42398261138d 0xf3471e89cf1c66 0x98430189c684c3))) (q (q (w 0x2a5a130ce33137a 0x9844d984738c4a 0x9864818bf71396 0x273c48f837f0e11) (w 0x18e431f86a70d5a 0x216e071816888fb 0x24e25fbc75302d1 0x162c2d089a71c92)) (q (w 0x1c4c38b86d30daa 0x2d8a61ec63b0c7e 0x1a2c5a84b638c46 0x38ce364871299ff) (w 0x365618e8d95063d 0x9dc4e78b9f1c79 0x38e607e8cd49c6f 0x1d446ed4e3d80e6))))) (q (q (q (q (w 0x257c06e88a49c93 0x394e2bb899a9ca3 0x30f47294e5581ce 0x3954177878113ca) (w 0xd441c282cf114a 0x2cfc36a87091272 0x98471989cb0c72 0x38fa452c63f0c76)) (q (w 0x18fc31d82611c66 0x24e419588a4987b 0x2cfc48f847d0daa 0x272c61e89cf1c6e) (w 0x98431d863f1c66 0x2296210844e84c3 0x239261ec6d10e25 0x1ccc6c64e538246))) (q (q (w 0xc3c346888a9b1b 0x395e093850a9cab 0x2efa72cc6cb1705 0x18841634bbf808e) (w 0x9ce130827704e6 0x176a163c5a10785 0x9e413b89b314aa 0x323252ac63d0c72)) (q (w 0x222a646c63d0c76 0x208c3ca81231996 0x2b4272dc81913ca 0x1c8c4e34ad18c3e) (w 0x254430f89cb1cbb 0x17da72fc90304c2 0x18ec0258e5f0da2 0x1664720404b8c7a)))) (q (q (q (w 0x12e23c804b087e 0x397e31d8e5f021d 0x18ec72f825d1b65 0x30f272fc9030c7a) (w 0x9dc31d863f058e 0x3234720826104f2 0x240c72f804b04e6 0x9ce17484e88097)) (q (w 0x173a13bc2d70639 0x262a13cc27f0506 0x14ac293888100f6 0x18fc3698a6e8507) (w 0x39744a842c78c76 0x38ec130c26105d3 0x1f0e01487c294df 0x1aa44cd81c11365))) (q (q (w 0xefc5d141c18d56 0x19a45ad4c3d8daa 0x20142e68c8d961e 0x1f643ed89df163e) (w 0x1ad429084cb0a0e 0x266c2e0842107f2 0x2e0c4d9898b138e 0x1b0c30086250c52)) (q (w 0x162c481804b137a 0x9844e586c90e22 0x18ec31f82c7134e 0x1a5c17c404b94de) (w 0x29be32d8a6284c3 0x38ee14d87310edd 0x11e428c85af1555 0x11e631f8a970c3e)))))))))) (q (q (q (q (w 0x39062e68b13089d 0x348223cc4791205 0x39760fc81391022 0x397e3c48a9505c9) (w 0x272c1a883851ca1 0x1b545974e5188f2 0x38d2597c63b0c7e 0x356c2e64e618732)) (q (w 0x9e45314d5b8ba2 0x38c1fc88b69cc7 0x34461fc8d109ccb 0x161428281230535) (w 0x28b2733c5c10d7a 0x13243524a2d81c6 0x45c09087329cd3 0x38c0918b9c9cd7))) (q (q (w 0x247c49c89a719d6 0x2cbc163847d0a62 0x15dc4a8899b1c6e 0x11e44e589cf0e46) (w 0x26f223ec9c71102 0x18ec300860919fa 0x18ee23c89cb0c7a 0x11e44e5871d08f9)) (q (w 0xb3c728447d938e 0x38dc2988939123e 0x266c35d86d514a6 0x1c8c2bb8d2712a2) (w 0x220423c89cb0c72 0x273c23e858b138e 0xdc01a8e5488fb 0x38dc48f46bb8246)))) (q (q (w 0x272c19c833712a2 0x2a924a8c88108f2 0x38c4d385310996 0x18ec0e0899b0432) (w 0x262c72285db123e 0x18544de89b314aa 0x11f430086090c1e 0x18e431f89cf12a2)) (q (w 0x220423c89cb0c7a 0x1cca0e0c903138e 0xeac1ee447d807a 0x271c38e81c08c73) (w 0x17b20e0c4791396 0xba44e5463b8472 0x11e471f463d88f2 0x31fc63d1c6e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,90553729192580482933780585564332394368246109331251225),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(15,515044718053547161499015979150),(19,1040449724912705683),(23,76171071275208273185276037),(28,108203214755541699262603271),(29,113944505377854945593819144),(37,1925297),(47,21763099804354644795244548),(48,15089819494550180372486),(71,1035950524204638342),(75,2039961),(76,1053948427824783505),(85,1376313),(91,3991994021096221501338927721835645101815275524),(93,130869245464505973024653331),(98,529893651406141811864989008023),(100,13872496536164938457144),(101,972894631594926228),(106,124824616379946375282081811),(112,1053962173599064197),(117,215421516141055859897210675204),(124,846776246755106969),(133,954862087519273109),(135,1071984270166769830),(137,2150128559605231334346751075393563),(169,963870386419859607),(171,1053948427489345695),(176,160632553102207862073846506903507935895572),(177,129659360333134167904780296),(183,12886278269),(190,65289410611503914898604180),(195,8634107669021728120967),(197,386578382675346380550001040468561434411025),(199,619045283761463339900103557279),(202,9076798002144061571207),(203,1121502420356219028),(205,1130525566757953671),(208,708130114626322905633826979857),(214,1139545960554815687),(215,564565947324798962360032346260),(216,118761685909664),(217,16712122521),(224,1925272),(225,3189150858733424164177580376726053472253952017),(227,8191327264457945718919),(228,136904768807128),(230,118210990170247),(231,4503234731599910820776388678795406),(242,93091568025198314727579668),(245,767558489956258394258014412822),(247,7084274891259944075280),(250,6235715653377287422097),(264,548888),(265,222108194734179),(266,2028486098790218399601680219283477),(267,8781695141208258961583),(271,1315079681447600132),(272,1315106069726666756),(282,9335106468966445785256),(288,1071983720276615337),(289,1324114368627269638),(304,135802303979684),(310,1806001728584532012),(313,102761941677043808547020837),(315,1107989974220185766),(316,107598678058756990325727277),(321,8670730898305182277719),(324,7969898762884168753285),(330,125357748330601),(333,7261830582517546880698291272990726),(335,130870278536229392593764366),(340,8191178623676855869590),(355,1925335),(357,864796143695265936),(370,12544240880419002884121),(371,149741523498496407493868425085578671235125),(372,15772156025),(373,11363464596172608667668),(374,15302434965),(378,136904768684215),(388,11437260579666835849238),(389,7969754636150751002757),(392,11437841544018766643222),(397,104465886920854),(401,1107989974220185750),(419,7859218305040390627481),(421,103669742742809814099181590),(422,693273021061321329719944331281),(426,14027448510),(442,1053946228801650845),(444,1139539361270186141),(456,1135012671898681500),(459,16712007833),(464,32038895686789422668677150),(466,1053948428495978655),(467,128655814025388),(471,108203214782563847118823494),(496,19275591001400993670946697155134767124),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(512,1751936540138848260),(514,14315051745353585434628),(522,954875284611965060),(523,68916741670855888258367620),(524,1026937276964839556),(533,12027736546106405347334),(538,138554371571901),(541,1126035162209697998),(543,963883583378350214),(544,1035941177416278150),(545,1035945575462789254),(546,1035945575865442438),(564,9076798003793396162695),(565,15053020595190753755202),(567,112709740839044),(569,16711983273),(570,113809252466820),(572,2040043),(573,120406322233476),(574,15089756444154457636868),(575,1031441426146336915),(577,85836574302007384460206100),(578,15495751454661412421644),(581,8560320698774741164228),(586,13208413752811003355174),(590,126941269766614630185615374),(603,126035128835749417312296977),(624,981902380739747986),(628,1531272257522401300),(631,1121531562649387177),(632,106114684543129),(644,12617996333166656798742),(647,10367493556174091501590),(650,999917878962077846),(652,1126036811477139662),(653,118211393167510),(674,1121531560635736217),(687,15385134048311459332122),(706,13208413748962577801223),(724,7969961827575153287318),(726,103064173001319434529439752),(737,137455665397950),(739,103669669163025493486485572),(747,130307765928101),(764,1031423831812808851),(766,8412688192242479177875),(796,869295345208918175),(797,108205022599515166275854406),(798,1925312),(799,1925301),(809,130307430383788),(810,138554371571884),(814,1648379043718479918),(818,131407076245678),(826,11437508280944943357974),(839,126035018231867610875183154),(861,56830784658962734433836142835762536455),(879,139104932454559),(885,1062977070777794597),(890,93696104730988573517668377),(892,9335160511064878760114),(897,574473094970082798742581878982),(902,1139516820744765464),(903,767581162075073007428059963416),(907,15973728446),(908,8486322015906839584791),(915,262468981064678267941168398340),(916,2810165),(917,1022563257273840241868556894227),(918,1787965337157812228),(919,933441851716955345251096363028),(920,1823994134176776196),(921,1842008532686258180),(922,7748447747163028619411),(923,126035128849273411341033549),(924,3514653),(925,3547445),(926,124826092412252981700476978),(927,139104932970718),(928,3547409),(929,129660319644891343849947155),(930,1751958533056086060),(931,124825649438156246720233486),(932,7969961813278951940243),(936,3514649),(937,3547417),(939,3416349),(940,2793757),(941,689132664120836148),(942,3547421),(944,4990042282019735149658621567631494),(945,3547423),(947,10810269458237556883522),(948,9076798003793396162710),(950,3285287),(952,126941269622481847775969294),(953,28317776302989068642133190450579977017154502541316),(954,14352044320389790793794),(955,1819512527466643500),(956,1842030525603495980),(957,14499618272979467206722),(958,14942340130748496445506),(959,122407650373614628820762655),(961,2531609),(962,3121461),(965,28317910111549796070677938874462989585784925896708),(966,3383607),(968,7969952817076222886035),(970,3547447),(973,1126030763626258622),(975,93391917921215851992055840),(977,3547457),(978,2150187984958800258232302042628102),(979,65969876167093161339265914265216925700),(980,56494542842846765144636671431842775044),(981,3318087),(982,3318111),(986,99438502491269246541676566),(987,3514697),(989,15237560095721782919194),(990,8634116662475879710870),(991,14610298737421724516418),(992,139102650900663),(993,1058436632141774982),(994,968374537145360519),(995,80273342496875),(996,92368775725188),(998,107598678099293235598630948),(999,3449173),(1001,170160459558577920281278480998888993226772),(1003,35667038344320649416744982),(1006,17282053251296826546188019068156821526),(1008,1026900988382969956),(1009,900800198816596040),(1010,32040039506528530462162974),(1012,954843394345042004),(1013,864771401797632064),(1014,1134987379439861884),(1015,80273342496880),(1016,981902380337037398),(1018,9224412492627606724791),(1019,3449189),(1020,3481957),(1023,3383655),(1025,3449191),(1026,3481959),(1028,2941239),(1031,819735405523927094),(1032,972865490711134341),(1033,16711999689),(1034,1035908187637710950),(1035,684627416702812184),(1038,12544308436063620866068),(1039,36573991003988746660413476),(1042,810728206269186100),(1043,657604719426961424),(1044,1139539361538695328),(1045,569517707998579924663146971289),(1046,3416445),(1047,31133566489239492302766102),(1048,12581242475301330321468),(1052,1134992872366907445),(1057,137454457438398),(1062,8560329682331811217544),(1063,1139539361538695321),(1069,693273021504043199033845661704),(1075,93694961046367352297766943),(1080,1130509071734243476),(1081,1117012568181407864),(1093,103366404595866019574505497),(1098,84628017489329076144701465),(1099,9150409303414520447096),(1106,812120101642945084477869203524),(1110,84630747841657307924733972),(1115,1032468592268291441402105470996),(1116,711649014467035166),(1127,1139537164461859022),(1128,37782916805580179890470932),(1129,4464535452037144559636),(1130,8560158541147924627616),(1131,999917878424895633),(1132,127006546518191),(1133,1022571721747150195846537592854),(1134,1053948427958984857),(1135,933433389199311043900706537479),(1136,250089580634849888059726635013),(1137,1053964370877759660),(1138,1022566885453503851782761398294),(1139,574473094970082794893888102536),(1140,1117003217701371920),(1141,9150490364358582894712),(1146,8560329705973257527462),(1159,7969898751338826875015),(1160,8560329705973257527465),(1172,7969898763983680381063),(1173,2109620692288900960889202582781972),(1185,128657827397767),(1197,9334921796642577686697),(1199,2454463747326441678224943078383636),(1200,7932955736241568268438),(1201,1031423831812767891),(1202,1108007566406049942),(1203,1053942930065424534),(1204,136902687924377),(1205,106115154362518),(1206,103668635911130597608833044),(1207,1040432131183288470),(1208,963886881912594521),(1209,125358553636981),(1211,819754096348635193),(1213,1116972980930379896),(1215,8486403092793753395252),(1259,14942159953224739758086),(1260,1035927977974374454),(1261,846776247090651269),(1262,103367511432038939215175702),(1263,3416421),(1264,11363577188362450542617),(1265,972895731106570438),(1266,3383639),(1267,2810185),(1268,2393542236369772647757286555721750),(1269,30225580658762184805892100),(1270,131401304367238),(1271,8560329680133324923046),(1272,693272719272588296476533399572),(1273,15973728467),(1274,19608019702233996569353263451172159508),(1275,84931392682915844300881942),(1276,12617996333166656643094),(1277,93696104730989123407880214),(1278,93694961032856553415680031),(1279,972885831676248197),(1280,999917878962176150),(1281,972895731106177177),(1282,118761685434515),(1283,103366367693365725098336287),(1284,7969952822025367494789),(1285,762606125262424593148619759641),(1286,11363568183911840456729),(1287,1134995625105424414),(1288,972864940955320456),(1289,119307280253000),(1290,119305065267224),(1291,136903694819497),(1292,2810197),(1293,1116981226327506974),(1294,8560329707622726180999),(1295,103669669072943054303297556),(1296,36573474423088291454156820),(1297,65288635762643739615854622),(1298,67103352950436192794558599),(1299,1121518367704359071),(1300,1107994922022486151),(1301,2941271),(1302,2454463747326441790823180771172377),(1303,6937193206263160553941303896498261),(1304,100616455315606),(1305,972877583123808310),(1306,107598678058756989319151652),(1307,100617260621974),(1308,3416405),(1309,1049444274347475008),(1310,1049444273005068352),(1311,8707894651363880632489),(1312,11363739315200122454036),(1313,2352908082848419961259257281806348),(1314,74357498236005668642955430),(1315,968378385771675798),(1316,7084351412871190749207),(1317,762606126775057607192802918405),(1318,2352969988615760613352108355387404),(1319,7969898756287098986646),(1320,977386682523910208),(1321,16980476092),(1323,905316444572688534),(1324,118210990096519),(1325,139103590424749),(1326,7121168378863580069916),(1327,9261116804849248575636),(1328,1053948428160475305),(1329,262470492037476332793191841836),(1330,2040023),(1331,287233524912152366926663327752),(1332,16711876791),(1333,103366241001619),(1334,117110606307475),(1335,18777597050402363529304283675741339692),(1336,846776247359185044),(1337,3088693),(1338,104465887019158),(1339,869295344739147911),(1340,106113543618702),(1341,76473192036146037067686053),(1342,1107989974219931795),(1343,59848580340445931772117127),(1344,8560262140434176327816),(1345,1053947328648847525),(1346,3416373),(1347,84931318742799567664070676),(1348,2793781),(1349,2924885),(1350,19275915559573569796066474858350149652),(1351,1026904286045216792),(1352,855784546259771542),(1353,128655679742124),(1354,3514709),(1355,2040040),(1356,810736453880905780),(1357,963858841211682880),(1358,13909367497517993443348),(1359,76473634888614243275817118),(1360,1031424932129874068),(1361,118761685426323),(1362,344407298485793898796376122307242885414932),(1363,100617260679318),(1364,102762974708232081482604564),(1365,2040024),(1366,118761215746201),(1367,1040442026653720711),(1368,574462213420027480337833656456),(1369,571989053756655298074501054600),(1370,83571004416024),(1371,8560158544446727987336),(1372,139101106339868),(1373,3121509),(1374,7969714102104837128325),(1375,8560320698775009566884),(1376,93091568128783305247465492),(1377,139104731644126),(1378,9224480048822248685746),(1379,1031427681043259565),(1380,76170960756909156876255428),(1381,9298226493818341236872),(1382,1139539361270243502),(1383,100617461989524),(1384,16711999657),(1385,103064763441275221303656456),(1386,9335097462319832735940),(1387,9335097462319832735908),(1388,9335160511064610136211),(1389,107598678076773038304157764),(1390,3514711),(1391,2810167),(1392,8633932011042128601238),(1393,12618036865012607426579),(1394,8412616123095850721344),(1395,103366625961301253502320695),(1396,869299193499615293),(1397,1026920778988101686),(1398,93694961032856003525468185),(1399,16845750444),(1400,1785067471473744751977227037753366),(1401,1053964371548692637),(1402,12544240882069076066377),(1403,810733700538114069),(1404,1026930674592751688),(1405,8412616116498780954676),(1406,84630747904707702707920916),(1407,8412616117598292582454),(1408,1121524411662123108),(1409,103366375415972),(1410,905316444572688532),(1411,8634116660276118233255),(1412,11363577185613537116185),(1413,139103120580767),(1414,1053948428361834670),(1415,812122821652252239999162458182),(1416,8560320698774472466596),(1417,2924873),(1418,7379400237759766667285),(1419,287233222164179615407499583508),(1420,99517749108884),(1421,864791196093325337),(1422,93090424309049696622772249),(1423,3481929),(1424,2695449),(1425,19275915527383199544317861489042161672),(1426,756683907134595081),(1427,9335097462319832473764),(1428,2793753),(1429,215427259092119380839597547540),(1430,70126147164367078200475797),(1431,15772164279),(1432,2352977417163207181164394720706580),(1433,10367592635365759533076),(1434,136354877857879),(1435,7121298999746992791697),(1436,869295345141883030),(1437,1040437078246555702),(1438,93694961046367352297668639),(1439,139104731644094),(1440,6715326459403781218327),(1441,693273021061321329719944314885),(1442,8560320698775009263749),(1443,103367511405016790554009622),(1444,7674638256168252850185),(1445,99437395542479395497361416),(1446,7379409246058533036055),(1447,9224480046622218576019),(1448,886400735498763035597200875593),(1449,8191075032088595030158),(1450,12544457070244553990226),(1451,1108007568553975958),(1452,1108009767241474203),(1453,886400735498763035597402202185),(1454,14020088509751603388476),(1455,100063947268150),(1456,93998262389909286474366996),(1457,16711983305),(1458,9298122900031526633561),(1459,972895731307806868),(1460,1035953272983052388),(1461,693282995252875096854754394120),(1462,8633945525689905315985),(1463,6715317451105014849557),(1464,102763306745121808962527257),(1465,136903761657940),(1466,9335106469516872687776),(1467,1053948428294553745),(1468,841853937175216225655276085330),(1469,139100369068205),(1470,103668635803040358059900936),(1471,812122821762932697843678453768),(1472,8449581680389965119635),(1473,16712122581),(1474,1121523316177813670),(1475,963857191877664901),(1476,8523413684433733386406),(1477,106115624181920),(1478,8818412966426128416912),(1479,16711852215),(1480,19275591001400993670816077920654770184),(1481,1040451924943102153),(1482,9150553435095270719608),(1483,19275996696640531701773557191911440404),(1484,137453383458999),(1485,12654988900505743933460),(1486,292188911588502819581324345364),(1487,869298644079460476),(1488,1053948428361777309),(1489,137455463809183),(1490,2352977417163207073074155171774472),(1491,102762421305909871135719444),(1492,6896583826352857004366684597256212),(1493,136905708314825),(1494,19608222563471558921442954922405707798),(1495,1026924081684324520),(1496,1053948427489362077),(1497,99437395434389155948429320),(1498,17281748995341499459303909360840900616),(1499,74960337616136971368841336),(1500,19275996696640531701773550594036367368),(1501,116010624778388),(1502,959366238378991749),(1503,972869339471618183),(1504,103065279950113134065795094),(1505,35062649189963331958652948),(1506,16711606425),(1507,1031430430090764457),(1508,8633945521841279074461),(1509,114852565098911132782813244),(1510,141574247927619700844751997859378682314760),(1511,103065206253218178899132484),(1512,7221164273386064983183097988948036),(1513,972895730971967647),(1514,1135023667215736916),(1515,287228385649131817761157406740),(1516,136904701681880),(1517,9076667379610442653856),(1518,106115624206489),(1519,1053948428294545553),(1520,1067459227176771744),(1521,999917878961954963),(1522,9076843046387409543207),(1523,1004422026868801712),(1524,36573843389496063554945046),(1525,113643491678315717419524149),(1526,3088695),(1527,106115154460838),(1528,1044931881915957381),(1529,138552693170293),(1530,105014636109975),(1531,130869466852455905547681800),(1532,1035945576267300947),(1533,963880278937100359),(1534,824258248953766021),(1535,9076843046387410083975),(1536,8633945524590393688212),(1537,1139516820744831124),(1538,7969952822025031950489),(1539,124807187701924),(1540,1044962122311188646),(1541,812122821762932697843544236040),(1542,124806717800596),(1543,968391031027835033),(1544,139103724880062),(1545,30830043577577798159613956),(1546,118761685827734),(1547,16711753897),(1548,819742001116930071),(1549,9298023808193663434908),(1550,1031423832416747653),(1551,1108016912255041711),(1552,139100503294127),(1553,1107986125795221654),(1554,76473819410093227761827990),(1555,108203214782563847118823462),(1556,1040435979809628310),(1557,118761685926038),(1558,963870386419851397),(1559,869295345141809302),(1560,1053942930266751126),(1561,35893456252259126297394106196317880464),(1562,13208332683068834390054),(1563,106115154485398),(1564,1139539361270259893),(1565,693273020434010430175254290440),(1566,16778715295),(1567,1139534964633034930),(1568,9150485846462082768921),(1569,954848893111279751),(1570,1121500773102297223),(1571,1139539361538695313),(1572,138004749852849),(1573,1139539361538744494),(1574,8560113501852780404871),(1575,12544182333624451244061),(1576,1135011022027219100),(1577,1139545958407086255),(1578,1026919679208005684),(1579,954862087519248519),(1580,9150620954450769551431),(1581,673463562728653939856134774792),(1582,846786653983331405525146026057),(1583,869295344537821334),(1584,609138438605956388100018323558),(1585,16912425025),(1586,9297978755151536250903),(1587,9076852048635373125791),(1588,9298185943824139460677),(1589,7896021713497137275014),(1590,968391031363379333),(1591,16712007863),(1592,12544348968460132958228),(1593,1026920778719633462),(1594,8412616104406569263134),(1595,1044962120431952038),(1596,8412670170691841892436),(1597,1135032458745421929),(1598,12618117933655130808342),(1599,1026937271394050132),(1600,126451958227045),(1601,138553766912117),(1602,125356406153333),(1603,103366958002694580072947734),(1604,881448370989392170525762625604),(1605,20771479603946580317128939724305834004),(1606,32704756618123566560166246141011056930231182499910),(1607,1130525565012910257),(1608,1108007567077146783),(1609,14429986975),(1610,8633945524590527905937),(1611,869295345209041056),(1612,1044962122512498852),(1613,103366241173637),(1614,76473192193778621430956192),(1615,7969754636151019479173),(1616,217903139096903152449704067080),(1617,1032498818955718821412428488772),(1618,103366958029716727928528918),(1619,1139546510713127093),(1620,107598567378292547061915721),(1621,16711868629),(1622,139104731513022),(1623,1053948428160475281),(1624,16980304062),(1625,137455463161951),(1626,7932901679850289528979),(1627,93696104730989123407626259),(1628,93696104730989123407650835),(1629,139104194715838),(1630,139103120842942),(1631,138555109671032),(1632,106115690315806),(1633,15906668716),(1634,1116998823278739486),(1635,9150589481488167305336),(1636,19275591001394948599104235046479011860),(1637,93696104825568014184669206),(1638,139102650900639),(1639,959376134184804486),(1640,65289669037080275546341511),(1641,972895731106570441),(1642,959372833770864776),(1643,981897982156210240),(1644,117659958976631),(1645,711654505246302225),(1646,869283249304879120),(1647,767558489956262898957153460249),(1648,107599010140684363347304516),(1649,9224480049371601682607),(1650,1531287650886656067),(1651,1040453574143418569),(1652,103366375415956),(1653,136353804632183),(1654,8560194570494699405465),(1655,869298644079050780),(1656,1139516820879220884),(1657,20106967047813607907177487843408920584),(1658,76171551115762211568451614),(1659,107598678076773038438522948),(1660,981901280825409620),(1661,1139516820879220900),(1663,886400735498763035596462563379),(1664,108312969494662),(1665,137455463833759),(1666,76170185763930494244798588),(1667,9076798002144061317270),(1668,13134604256868827963460),(1669,767558489734897463723427094553),(1670,70730204196258027646017668),(1671,887312492832915590),(1672,102762974766782176515760201),(1673,7708197100478817945883887129821220),(1674,812120101569158100485777981445),(1675,1040437629077045417),(1676,100617461145637),(1677,4990022473165680938130737479221394),(1678,9076870068535266361542),(1679,15385107033861393260612),(1680,8523395679932774531204),(1681,7895918079571503816727),(1682,9224480044422792798398),(1684,138000857333908),(1685,2039913),(1686,1031427681311695017),(1687,119860593524848),(1688,7969952816526467080339),(1689,118210789040281),(1690,574473094970082794893887996036),(1691,609136625549358428175966994566),(1692,15436906723),(1693,8560262142083443769477),(1694,767580554918506202195061628953),(1695,7969952822025031950483),(1696,1040435979809603750),(1697,999917878961823879),(1698,16980222140),(1699,693273020434118520415205924886),(1700,108207678930658481849278502),(1701,8191327264457543311495),(1702,118211661054084),(1703,8634035592734449189021),(1704,102763306749625409193877529),(1705,591805464962424588981524570308),(1706,7674638256168252850309),(1707,9076653868811560542377),(1708,886400735277397600362400505863),(1709,7221260810945623479514783197593604),(1710,12544240882069075599365),(1711,999917878961578119),(1712,981902380739747991),(1713,16711868569),(1714,999917878425231520),(1715,972891332455694495),(1716,846786653540582525608260788249),(1717,16711999704),(1718,16912810105),(1719,8633945526239661129876),(1720,16711999641),(1721,812120101569158107083049582600),(1722,92367097765961),(1723,92367097765989),(1724,125355600846953),(1725,7785431306752970793092),(1726,108203214796074095909396553),(1727,12544321962255732875284),(1728,103367622112502831582208031),(1729,972865490711117959),(1730,8560320682280187363476),(1731,92367097765991),(1732,126455112474729),(1733,106115490046112),(1734,252563344724350999821138575364),(1735,2150158272886700134584118252052486),(1736,103366958029716727928627222),(1737,131407076384942),(1738,74357424264358147099312296),(1739,74355948493304303493226628),(1740,16711999717),(1741,19608344260406572436277187413438677014),(1742,8633945524590729207953),(1743,103669742931986839857840166),(1744,139104932839614),(1745,9187550527476676395062),(1746,19275915564526236647572706930163220500),(1747,255046176716743414041964478484),(1748,16712122473),(1749,138549740380273),(1750,812122821762932697843678519313),(1751,812122821762932697843544301585),(1752,2040021),(1753,1071984270166999238),(1754,136905708339413),(1755,1040457421293019305),(1756,103065206037019005284663316),(1757,8191210148874247463062),(1758,1906764406487444022121956890583060),(1759,981897982155882520),(1760,959366236768223379),(1761,19275591001394948599104234496588980244),(1762,1053962173599522951),(1763,126451958227017),(1764,113643491687322916674248729),(1765,1044962122311262409),(1766,1031427680908943508),(1767,56830784658964547859598668365763633174),(1768,1022566885453503855081363529753),(1769,2810143),(1770,1139472281932865557),(1771,15973605566),(1772,4464503925739033649183),(1773,693273020434118519865450110998),(1774,792726454291046533),(1775,8449581680390569533588),(1776,69218973103236599478550661),(1777,120411020517574),(1778,815249400700018821),(1779,1906764406487444022121956890615833),(1780,15973466271),(1781,972895730905194656),(1782,16040902799),(1783,9261373516625682489504),(1784,262470492037476332790507159556),(1785,7626485628130126933109549048455221),(1786,20106967047813607907177487843408920596),(1787,762606126184779812882075762717),(1788,255046176938117856474140295190),(1789,368941799298789965330532442134),(1790,11400610303493494423572),(1791,954873083440341017),(1792,2040009),(1793,40878466961410820634091620507504132230),(1794,1139548159980568748),(1795,1117009261793714201),(1796,7822122094977765023765),(1797,8560104494653659848837),(1798,954848886466486293),(1799,103367511432038389324652566),(1800,9076667379610442653865),(1801,9335097462319832539309),(1802,869299194304913561),(1803,4746561748331088942179590742327429),(1804,8560104498502420471974),(1805,12751593567),(1806,1067469673342738564),(1807,124825944802264998271008806),(1808,74357498236005667703169159),(1809,19608019702233996569393809042360705044),(1810,864795044384989340),(1811,8560329705974398263431),(1812,1031423832416788613),(1813,75566940595983957592826028),(1814,93090424349583742737989661),(1815,138551350993009),(1816,17614096571487847391846150224063021060),(1817,137455665529022),(1818,11437373172956055117849),(1820,959372833770766469),(1821,487303957653347351237809703419572113162244),(1822,959377234501771397),(1824,19275996696640531701773554442528407620),(1825,129200737296457),(1827,963883583378350217),(1828,1062179152141161841785389129750),(1829,972865490711109768),(1830,129200737296487),(1831,693273020434019437374509031432),(1833,1022566885453503851782761398297),(1835,846786653651262990050518294547),(1836,16711999701),(1837,7646760601025529179849719768604697),(1838,8523395679932774604953),(1839,11400542747849010683929),(1840,11437841561061196996633),(1841,32519705018131110293363342434643316902232599248942),(1842,8458014895210186520411667782082585),(1843,59488916139411384282406208302726979607),(1844,1126035161940901971),(1845,15089828501747556081668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641d989fd118d 0x220623c89cb0656 0x33c1418cd51335 0x20641778beb1be6) (w 0x22043c7878d150a 0x240c1ef83dd06a2 0x2cbc49c832b059e 0x247c356863d0416)) (q (w 0x272c02586bf0c7e 0x269a141c1c108f2 0x272a141c283058e 0xb1e14184791c9a) (w 0x2abc72587c304d5 0x12c2aa807b160a 0xb1c4de82830c02 0x12e48181c10416))) (q (q (w 0x272c0258e431315 0x272c174828308f2 0x9420a404b88f2 0x7062a18a4e804b) (w 0x2c2a141c3f91469 0x10a428642c78b42 0x270a174ce6b0e66 0x139a20ac8a10afe)) (q (w 0x15fc631447987fe 0x2b0a31fc8a70c7b 0x1c8c31f47c38da2 0x24ec16388c88c7f) (w 0x10aa440c72318c6 0x1ccc3d7846b1a22 0x132c35584ea8f5f 0xb1c45a48c78a46)))) (q (q (q (w 0xa40844903924e 0x240a48fccf119f6 0x28e446349398b1e 0x262e1d98c1092a3) (w 0x37c446857f1ad9 0x32440d8a39118e 0xdfc1ef499b8156 0x227c2bf89b8934f)) (q (w 0x26f606f863e9367 0x22c24e3c6d11a6d 0xb1c49249cb946e 0x1e624e7c90b1162) (w 0x22ea136c36d04da 0x309a1b6c92d058e 0x10746f8429d853a 0x13c4466479987f6))) (q (q (w 0x221a51ac20b134e 0xc7a52ac86b0e1a 0x12c6124b2f875a 0xe8c1d4827a9823) (w 0x2242612c04b063e 0xb5c5534cfd8afe 0x18dc31a873c9a23 0x38de10589a69a4f)) (q (w 0x38fe49982c71181 0x84a597c6d5165d 0x390e20e84210efa 0x2a4a722c6d50649) (w 0x15fc44f4a938096 0x39462bf88989c9b 0x34464868d11124d 0x395637983590e09))))) (q (q (q (q (w 0x228a735c7070bbd 0x108c3cc4e6d8afe 0x4a4030479987ea 0xfd43cc846b0a1a) (w 0x1634737c0d90996 0x23744534e718b1e 0x12c44189531276 0x39d62bf88629ce7)) (q (w 0x39de36a83ad1959 0x24da73cc9331296 0x21fc4a789cd109e 0x2374455484f8096) (w 0x12c4ab8887127e 0x1b541d687149cf7 0x62409287429cfb 0x242c73b890c8e87))) (q (q (w 0x1b443308ac29cff 0x32de0938cb69d03 0x3006025820b1801 0x34ba741c64f0465) (w 0x1b445618e858cbe 0xe9e02583a69d0f 0xe9213dc04b04f5 0x12c53d43a58096)) (q (w 0x1ef602587bc94f7 0xdd21bcc04b06f1 0x12c56443758096 0x2c360258b0c9593) (w 0x2dd25d0c04b1741 0x12c5e44b758096 0x2a0e0258a829793 0x55a5efc04b17bd)))) (q (q (q (w 0x12c62541578096 0x2b360258acc9897 0x30e2633c04b18cd 0x12c6184c398096) (w 0x2db60258b6c9863 0x224b3c04b12cd 0x12c64e40098096 0x32560258c94993b)) (q (w 0x32ba5bbc04b16ed 0x12c0064caf8096 0x3e025800e801b 0x353a4a1c04b1285) (w 0x12c6b74d4f8096 0x26602580989adf 0x20a211ac04b0469 0x12c68648298096))) (q (q (w 0x238e02588e29a1b 0x2bca0c3c04b030d 0x12c6234af38096 0x36760258d9c988f) (w 0x298246ec04b11b9 0x12c6e24a618096 0x38602580e09b8b 0x38aa5d8c04b1761)) (q (w 0x12c70b4e2b8096 0x2c1e0258b069c2f 0x1cf2025c04b15c1 0x262c48d4ae185a6) (w 0x2e7a4c5c8b1121a 0xecc38b83d90cc2 0x5fc09787ec9d13 0xf741528b0c9d17)))))) (q (q (q (q (q (w 0x2b22600c20b1802 0x2b82746c5c50c32 0x7f44324ae18de6 0x2f6c6ca4e8f8416) (w 0x3a4616b86d5075a 0x1c5a749c37d19d1 0x294274acd6f1802 0x5ec0bf804f08aa)) (q (w 0x3a6600488249d2f 0xf6213cc27906d5 0x262c492436b86fa 0x233474489c29317) (w 0x39fe73f89249d37 0x3a76004800f101d 0x2474fc00f0fd9 0x3a8626084bd1b8a))) (q (q (w 0x24007800d1029 0x3a8e2b6857b1d0e 0x11aa4cdc99b10d1 0x339406983ff05d2) (w 0x132c6ae84eb09ce 0x3a9629186bf0d56 0x1182753c2d71a2d 0x7c441f4ea980f2)) (q (w 0xf620f7c1ef03f6 0x1b545ed81fb961a 0x21b474783b305ae 0x3225edc86f10ca) (w 0x2b7440c850d02be 0x126c1d788070ffe 0x33941ff87e50932 0x1aac26584eb09ce)))) (q (q (q (w 0x1c920afc5230d7e 0xffc2e686450c92 0x399c28683e50fca 0x1f9c3d6876d1076) (w 0x1afc35584cb0b22 0xeba2c8c5c10a46 0x1fe42c884990936 0x1f2c3e889e50ffe)) (q (w 0xdaa0afc6bf02be 0x24ea2c8c1f30766 0xefc6a046499d4e 0x22d44938b3b05ae) (w 0x3a6a324c9bf0c92 0x192438e8e2f141e 0x57e2c5815f0c93 0x254c4648591114d))) (q (q (w 0x2fbc49d476d81be 0x1c5c32b85e90472 0x8e46a447ad9982 0x1b541df831d0e2e) (w 0xb343d688b5124e 0x13ac3e587ff0e7a 0x1afc35584cb0eda 0x2e7a39ec5c10a46)) (q (w 0x18e41ec876d8572 0x283c466893f1982 0x192439e871d1c5e 0x2f6c2c5815f0aba) (w 0xdbc530415f9336 0x1cf61ee83d90c93 0x21bc4328e8f0766 0x23342c888aa8f5b))))) (q (q (q (q (w 0x1ddc182829c8b23 0x9e4382864b0f16 0x100439882d30f2e 0x42e084290d1e) (w 0x20b44ef81230606 0x7641cc873c84f3 0x1aec01e816b0612 0x1afc2c882790f5e)) (q (w 0x48c181800105c6 0x1ffc41187530f2a 0x20644f2888b1aba 0xffc27580d301be) (w 0x32440d8a3909ce 0x148c35584cb0662 0x16444ab40d392a6 0x13ac06f80d30e3a))) (q (q (w 0xcc4064881b1472 0x157426585230d56 0x222c1ff84990fca 0x206451c89e509ce) (w 0x1eb419880c91036 0x132c0af83030002 0x34e4cd85230d56 0x238c111837b1605)) (q (w 0x62405d415f85ae 0x9e638e88828177 0x57c49d429d910e 0x57c38e893e860b) (w 0xa2aec99b060a 0x28e44f28af51d4a 0xcc4064881b1032 0x148c35f84cb1bb2)))) (q (q (q (w 0x164671789528007 0x162c14e80030aba 0x34e069858d0b1e 0x39f41ee86ff14c1) (w 0x1aee4368e8f0abb 0x1cf657b8af31161 0x1c74490478b81c6 0x1ebe6e48797924a)) (q (w 0x1f9e2758a391036 0x132c66086bb0f16 0x266c29186bf0d56 0x1e2e07187968d77) (w 0x32440d8a3909d6 0x132c35d829d0662 0x34c2c585230d56 0x38c54e8dc88d77))) (q (q (w 0x2f6e355890d10de 0x218c4008a39189d 0x21f411c8bb1184e 0x345c5f78c1f14c2) (w 0x1c5c34e86ff0cae 0x21b436a83ad1cfa 0x1cdc6c784ea984f 0x2fac46f881b1472)) (q (w 0x21ac61382cf0656 0x266c3558211110e 0x132c35f852317b6 0xf6415c8ba0984f) (w 0x814672c3ad07ba 0x38c57b890b1a93 0x163461380030fce 0x34c5ed86bb0b1e))))))) (q (q (q (q (q (q (w 0x1afc35584cb1336 0x3a52069c58b0a46 0x385235dc15b1d1e 0x23241d984f10c92) (w 0xecc3b68e148c93 0x192438e88cd146a 0x28e440d80c90156 0x132c35d80cf09d6)) (q (w 0x34c2c585230d56 0xb3c19588de8c93 0x39c57988a68d77 0x22323b6c9211192) (w 0x22bc47680e715e6 0x1c7458289908fcf 0x237e40d8a3915ea 0x24940738df31cf5))) (q (q (w 0x1f9c3b688df0e3a 0x148c35f86ab0996 0x56c74786490b16 0x319a3f3c0cf01a6) (w 0xafc464893b0daa 0x37cc66083dd0572 0x2ac35f86ab1242 0x27b453c48df8192)) (q (w 0x1c5c162813714ee 0x37cc1d984f1127e 0x237c38e8925119a 0x28e440d80c90156) (w 0x192474787e709d6 0x148c35f86ab0996 0x1926069815b0b16 0x39ca3f3c71d12a5)))) (q (q (q (w 0x206c6f988df8e3a 0x19242c849ed9472 0x3a5451c8b548c93 0x2ac064820b1036) (w 0x28d629186ab0996 0xe9a53bc20b1d29 0xf741ef8b5586f6 0x2c341d383d8984f)) (q (w 0x309e61382b9057e 0x28d651a8d5d8416 0x18446e86bb11dd 0x13ac627846b111a) (w 0x32440d8a390e6e 0x132c055890911da 0x56c10885230d56 0x1aee1d683dc80c3))) (q (q (w 0x1cde51c881b17d5 0x26340738af51ce6 0x321a46ec6ab1242 0x1cdc57a4a199432) (w 0x148c26588dc8e6f 0x56c0678b050e3a 0x15761d6855c91bb 0x1aac4908df31276)) (q (w 0x1c7440d8d8f8d7e 0x82c46e84eb1472 0x162c29186ab0996 0x39ec39b899091bb) (w 0x1aac06780e7160a 0xafc1ca473782b6 0x68c1ee83d90dfe 0x24fc73d83ad1cfa))))) (q (q (q (q (w 0x13ac51c881b1be6 0x2374492820b0e6e 0x148c35f86ab0996 0x162c51a806102b6) (w 0x34c324858f0b1a 0x249c1258d1080c3 0x1642069c9270276 0xdf4453406180c2)) (q (w 0x26d44418dcd01be 0x37c6774649819e 0x1cde4dc88871b9a 0x237610281fd1111) (w 0x1cdc4cd871d0c91 0x1864cd8061019e 0xc1644183310609 0x221c198815f127d))) (q (q (w 0x206c06483050e3a 0x132c03084eb1472 0x266c2c585230d56 0x3c0068e9880c3) (w 0xf7c15f83a6860b 0x1e2c14e464987b2 0xa723c5c0610e6f 0x13ac51c881b0f5e)) (q (w 0x1aac26580610f16 0x1152030c5230d7e 0xe9c38a478b80a6 0x162c0678a768f5f) (w 0x279473884e6946b 0x206c40c898d1472 0x7fc3b68d8f160a 0x132c49080e7114e)))) (q (q (q (w 0x162c29186bf0d56 0x28d4067815b0422 0x24923b6c0611ada 0x2bcc4554a778e3a) (w 0x34462c5871d119a 0x28e44f28e6f09cd 0x2fac4c8881b1032 0x163438e8e7b160a)) (q (w 0x1aac2658d110b1e 0x56c10885230d7e 0x1db41058a7701ce 0x1846b680cf146a) (w 0x8ac46a8b0c8edb 0x208c3ca89fc91ab 0x2a6438e8d8e946b 0x363a688cd5d124a))) (q (q (w 0x206c2c58d5d0416 0x132c29184eb1472 0x82c2ae4d8f8d56 0x37cc6c7871d127e) (w 0x206c2c586bf1a22 0x148c35584eb1472 0x1846b6876d0996 0xefc02540618b22)) (q (w 0x4dc4b2455d826e 0x37cc436476d8daa 0x33f2688cdc912cb 0x33f606f86f71cfa) (w 0x33c46e8c030e79 0x1634001473d81be 0x23762bf8af68007 0x33f439e858f0005)))))) (q (q (q (q (q (w 0xe380858b14aa 0x1cf607180e71ce9 0xbb45e840038006 0x174496846107e6) (w 0x14345d2841b009e 0x16ec42488b3023a 0x7642dc820d03fa 0xcc473f837f0c92)) (q (w 0x266c38086bf14aa 0x279437b8e7d0b92 0x3243e887f90f96 0x1aac2758a391036) (w 0x206c68884cb0a46 0x39f400184eb1472 0x1afc35584cb0dee 0xe030858b0a46))) (q (q (w 0xe94424ca6107a9 0x39d40738a5499fb 0x37344d94d118e02 0x344406f88dd06fe) (w 0x29524d9c701019e 0x259635f86ab12ca 0x8ac1d382611959 0x39fc499837f14b6)) (q (w 0x3244b28dc90662 0x26cc2758a391036 0x1aac26586f71cfa 0x1c042c585230d7e) (w 0xe001899b00c2 0xbec53d82d914c1 0x29824b2c37f0602 0x13c432489b386e6)))) (q (q (q (w 0x2400787c894f7 0x12f46c7cdc51a23 0x15542bd85bd0ada 0x206c51c8af511ee) (w 0x132c05580c90416 0x29841ee4dd98a46 0xe0c1b98e15874e 0x39be1058e678c92)) (q (w 0x39ce1bf820b0c91 0x376273aca991ccd 0x162c03080031cde 0x399c0fb8a5c9bb3) (w 0x39fe2bf888c94bb 0x30044768e9581ce 0x28e438b84eb019e 0x32452d881b074e))) (q (q (w 0x1aac26580ab11fa 0x162c6ec8e6f0a46 0x3812001c00300c2 0x2dec5308bc70df6) (w 0x298237dc37f134e 0x30061ef83d90746 0xdcc6258a61192d 0x88c4714c979802)) (q (w 0x249c16b8c391606 0x28e440d80c90662 0x15fc44980df09d6 0x1aac265886f17b6) (w 0x23c42c585230d7e 0x33a25edc0610006 0xb6454f4dd99872 0x11e46f84e998d2e))))) (q (q (q (q (w 0x1f643ee8a39047e 0x106c38b850d0732 0x335c20c84610cc6 0x1ec2b6857b0b76) (w 0x2534417894514a2 0x2b344a58a9f0da2 0x864115822906ee 0x4ac74c82fd05f6)) (q (w 0x7e445a858f0b1a 0x1afc35584cb09c6 0x249c4a0858b0a46 0x330a74dc8f11bb2) (w 0x37341808a530446 0x3a96417894a9987 0x75410c822b0222 0x1b4415882fd129a))) (q (q (w 0xf0465687170d2e 0x8ac752894c9d57 0x4ac17e86d10432 0x3aac45a8e99153e) (w 0x25146618377159a 0x37644938e9b160a 0x15fc44980e501ae 0x35e06788f10b16)) (q (w 0x35c48680e71571 0x118457285d281af 0x8ac20d894b05da 0x4ac17c850d0432) (w 0x5dc2dd88b51d32 0x1afc35584cb03f2 0x19452986410a46 0x3bc3f580d30606)))) (q (q (q (w 0x23c41718cc301f6 0x26c0e781d481cb 0x88c329409b826a 0x3a6417c822b02ef) (w 0x34c18180e50136 0x3bc07d8cd70fd6 0x330c529856d0af6 0x34e2bf82e311e2)) (q (w 0x22d4043858f0315 0x8240fc81a91096 0x67a072c94103b2 0x7540e9812f0ada) (w 0x73e1e087170562 0x1fac25e856d0019 0x15ec1448e4b0b7a 0x10844a28a5100f6))) (q (q (w 0x4ac368850d129a 0x3940e788b5153e 0x30e45668927052e 0x224c069835106ee) (w 0x23c42c586bf0afe 0x1f2c4f287d50eba 0x35c27587d10ff2 0x1aac030800317b6)) (q (w 0x98a069c4cb0a46 0x12544a2823900f6 0x252c32f894d05ce 0x193c147828b19ae) (w 0x132c529856d0af6 0x73e32b88f10a46 0x1ec0c0831904c5 0x73a74dc94514a2)))))))) (q (q (q (q (q (q (q (w 0x2b0c06487cb0ffe 0x1bdc36a87151526 0x206c6f989270b16 0x148c06b84eb1472) (w 0x73e35586bf0996 0x1c9401e82b5053d 0x1dfc235883b0e66 0x62404180870a1a)) (q (w 0x6a442580930376 0x76410480e5034e 0x3962c6875d1282 0x212c08884bb1d2d) (w 0x25340578bc30842 0x128c32f84af12a6 0x3a6c2b6857b19ae 0x1c543e88b1f11e2))) (q (q (w 0x249c36a8ac30dee 0x13ac51c881b1be6 0x1aac35f84cb0a46 0x108431d8262853f) (w 0x16f44a68a5102f2 0x15ec66b84a30cbe 0x224c072829f0ada 0xe341438291051a)) (q (w 0xe6454981cf06a2 0x1b5456187150cae 0x37cc4818939124e 0x1ffc40d80d3121a) (w 0x1f543e58a3913ca 0x1aac26580d709d6 0x1c042c585230d7e 0x1845ed86f711e2)))) (q (q (q (w 0x38c43640038006 0x71406240619216 0x9ec16e834f063a 0xa6a062c6d50096) (w 0x11f428640398072 0xe6c0958b3d196e 0x3612069c7e508d6 0x186c64c40d78c4e)) (q (w 0x240068e9e81cb 0x716631800282f3 0x9ea0bec55502f9 0x36fa0e7c3c10772) (w 0x1b44561865f0af6 0xa7e55a80028537 0x206c51c89bd09d5 0x132c14f83390192))) (q (q (w 0xa7e00185230d56 0x14321c6c64d1b7d 0x359c6c7447d8846 0x18ee2aa81f9155a) (w 0x22bc2c7858d01a5 0x27942b6857b0c76 0x32441188190f2a 0x132c05588ef11ee)) (q (w 0x71400185230d7e 0x1c9614f815b0422 0x2c123bfc7231275 0x3c3f188b903f2) (w 0x15b42bd800d0012 0x1f961fc84970b1e 0x7e441dcb051319 0x34c2c687231192))))) (q (q (q (q (w 0x20643ca89e50fca 0x1dfc19780c91046 0x148c35f84cb019e 0x56c10881c50006) (w 0xfe41ff84030e4a 0xcbc49d40d3853e 0x28e4391881b0192 0x132c06984eb0e4b)) (q (w 0x34e00185230d56 0x139a3f2c5c10ba1 0x1aac26580d30e4a 0x32b2069c0030a46) (w 0x1a5c74c87258782 0x8ac6e682fd159a 0x24e612382669207 0xee438b8ded03a9))) (q (q (w 0x756633827b0da2 0x1c2259ec3c11b75 0x2cf456681d50c9e 0x26d20eac6f703f2) (w 0x33c39189051206 0x32440d8a3909d6 0x132c069877f065e 0xf142c585230d56)) (q (w 0x2de2069c1c50006 0x32440d88e31472 0x148c35584cb0156 0x37b453f477f85ae) (w 0xfc4032813b1452 0x15ec2708e87187e 0x3bc3918ac30ada 0x13f427186d51bb2)))) (q (q (q (w 0x1dfe3bf8bfd05ae 0xc2c5829f01a6 0x38c49040d3838a 0x39c435429f9106) (w 0x21ea53fcaf710c6 0x338a5bcc91901c6 0x229a5edc6d10782 0x195c38b4c998e46)) (q (w 0x11f6096847c996f 0x34c671c7231241 0x1c8c4824d858006 0x36ee2bf88a69b1f) (w 0x36146dfc0e70e46 0x206c51c84eb038a 0xc06989770192 0x361626585230d56))) (q (q (w 0x206c51c829f09d5 0x132c49083350192 0x37ce39185230d56 0x39c74bc201114d) (w 0x20ee41d89049d37 0x33c74d88c91ce2 0x28e44f284eb09ce 0xcd4064881b1032)) (q (w 0x1aac2658b0b1242 0x56c10885230d7e 0x7140698d851be6 0xc391858b0006) (w 0xce4197886c8007 0x7161028c2681a7 0x21ba585cc6312ad 0x2cf45664d85956a)))))) (q (q (q (q (q (w 0x39c611580e49be7 0xe1c1ba8a931aad 0x355e1258aa6870f 0x3a6e03d85550301) (w 0x19241b883811c29 0xe0608e8dda86e3 0x29764558a5d1125 0x38560f982051169)) (q (w 0xdc274fc69d1cf9 0x218c4378ea5840a 0x3ab60fe88b29d57 0x3abe08e81db1be9) (w 0x249a758c6bf066e 0x3ace477889106e2 0x224a75ac8910402 0x251275bc20b0402))) (q (q (w 0x2bba527ca51149e 0x1c844c64a51857e 0x23bc16388ae9d73 0x399c49f4ebb9212) (w 0x39dc4784ebd924e 0x251275fc90911de 0x2c0a760c89906e2 0xed413d4ec38456)) (q (w 0x26cc31c43b58776 0x18e60c888488777 0x2922424ca5510dd 0xafc06249b3986e) (w 0x3161d683d70572 0x2956091833117d1 0x23c45f48111186d 0x3b1605588ed11de)))) (q (q (q (w 0x255c4938dd91219 0x3b2625487109d8f 0x12a765c445094e 0x88c581404b9526) (w 0x249c1028eb29d9b 0x7144a94eb38346 0x2dbc4364ecf853e 0x229c06f888296df)) (q (w 0x234c4cd8ecf1da3 0x25944554ecf8006 0x3b1c06f8ea514fe 0x33c767871d1092) (w 0x3b3e4cd800311a6 0x26ce08882d71365 0x242c613811d1d59 0x21ba756c86d124e))) (q (q (w 0x26ce0888c371366 0x272c458869d1745 0x21ac486811d075a 0x44475686d51366) (w 0xf5a4e5c99b1d9e 0x309c58680c514a2 0xb5c1d68bef048a 0x3ab608e89ce94a3)) (q (w 0x272c52a82791091 0x357448542798006 0x1f9c76349cb924e 0x3b1446980cf1aba) (w 0xc8c58c8a929d8f 0x1faa767c2d70daa 0x92c76780ef01f6 0x3b1c0888aa7186e))))) (q (q (q (q (w 0x272e76289cb05ae 0x2a9e4868e750f2d 0x7ea4e5c9cb1d8a 0x22bc2d083b3167a) (w 0x2fa410581110256 0x7ee05588f111da 0x119c02486210889 0x39d62ce85b508c2)) (q (w 0x3b162f386670f99 0x11842e082190836 0x3a642dd894d05fa 0x3a6c2aa8e751d02) (w 0x13f44a58ae500f6 0x255c1f986bf0d56 0x335a73acd5d03f2 0x16742ca85df0c9a))) (q (q (w 0x3b1e1158903181a 0x2c146618e751599 0x255c4a98ec715ca 0x139c1f98d5d0fce) (w 0x33c51c89df100a 0x277446987d90fb6 0x148c35f86ab0996 0x299c25d89528fcf)) (q (w 0x212c3f585f91296 0x7d4027807100ca 0x7d60fc86ab02f6 0x88c1318b7b0b21) (w 0x2534368824f18ce 0x1944f285070842 0x3ec27587eb0f96 0x2cf40fa80cf01de)))) (q (q (q (w 0x22d42d081f9149e 0x1f9c088812b1aba 0x148c35f86ab0996 0x198459f41f58606) (w 0x7d40fd45918da2 0x2a9c00182791396 0xc13c89cb03f6 0x33c6ec888683eb)) (q (w 0x2fa4469833901a6 0x233408e888681a7 0x24ec16b8a371bb2 0xce444141fb8222) (w 0x13ac51c881b0192 0x1c8c06981fb019e 0x148c35584cb0e3e 0x35a069c00303ea))) (q (q (w 0x1c7c4e740d78456 0x21ac19c8be9023a 0x34e0fa800301a6 0x7d20fdc6f10abd) (w 0xc0698a55156a 0x9e62aa8a1081a7 0x157e49d8dd918c5 0x234c1978723019e)) (q (w 0x343e447e797d2 0x16742ca857b01de 0x30c43bf8b191bca 0x1dfe477890905ae) (w 0x30344e5c61b0bb9 0x157e391855e939f 0xb5c190824b0fdd 0x3ec391893b0daa))))))) (q (q (q (q (q (q (w 0x4443bf855f01de 0x75447e455f8fce 0x15ec31d88f715ea 0x242445785a10ada) (w 0x22ec57a88c083ab 0x30344e589c28c77 0x31a44c8822b0842 0x37cc661477f87e6)) (q (w 0x1c624e5c5a103f2 0x18ec210822b139e 0x1dfc4e584cb1176 0x33c1f981d51d36) (w 0x279427584e70a0e 0x32440d88191472 0x157c181832f0256 0x1aac26587e70222))) (q (q (w 0x34c38f85230d7e 0x7d4671800303ea 0x7562d088b281a7 0x98a05dc2d10175) (w 0x39c46941f5807e 0x266c5f483371d56 0x38c0738eaa85a3 0xf742d88e7c8abf)) (q (w 0x12c53a82bf0d3a 0xcdc437886d075a 0x1c6675988908c77 0x4445248cc114e9) (w 0x37b438b477f823a 0x273e51c84ea8fcf 0x44431d8a9d0191 0x157c265800305a2)))) (q (q (q (w 0x1aac29180d31336 0x157e5d0863885a3 0x2cf42af8a7f09d5 0x3a3c38785a103a2) (w 0x4ac3ca8a3910ca 0x2fa4411881b0222 0x29541958beb10de 0x148c35584cb05a2)) (q (w 0x266c06982e30006 0xb440718ab485a3 0x206c51c84eb01a6 0x132c16883350192) (w 0xb4606985230d56 0x39c31cc15b11bd 0x3231dc2d101a6 0xf6c657809d0afa))) (q (q (w 0x12bc5d081910326 0x29e459e81d10e2e 0x22bc44685a10766 0x3adc760409d91e2) (w 0x854378868e8327 0x64c2738af50f32 0x2794283809d02fa 0x206c40c81110256)) (q (w 0xcac1678beb17d2 0x1afc35584cb0c76 0x56c10880030a46 0x39c75b80d9019e) (w 0x1aac4f682d101a6 0x34c073815b0d7e 0x20a455c40d985a2 0x3adc0ad8eb51cf6))))) (q (q (q (q (w 0xdc455c895682fb 0x4ac04e8a5d1d6e 0x5f41958be90222 0xc0738eb701b2) (w 0xf7204ec2d101a6 0x254a06cc3ad057e 0x36402541938416 0x2ac0c989531276)) (q (w 0x234c40d81110192 0x18e4627871d1472 0x34c00185230996 0x2faa0c9c09d05a2) (w 0x132c0c981d1953a 0x27406985230d56 0x85610588288327 0x18e647888ef1212))) (q (q (w 0x2b0a31dc11111a5 0x188425e85b50cca 0x1732387c46308c2 0x12562e084950cce) (w 0x125451e85bb08c9 0x25bc190894d0472 0x1f4406087ff0ff2 0xac276810d0f96)) (q (w 0x138c4a9870f07e6 0x12c13786d50d56 0x3a6c03d84470416 0x188455848298aaa) (w 0x315c4148ecb1676 0x13f4271807b1d36 0x1b5410485230996 0x20a637b820b124e)))) (q (q (q (w 0x15b42bd865f19ad 0x2cec4b786a10bfe 0x141c20d8421129a 0x237e27587cb13ca) (w 0x1b5431d8829128a 0x132c105892712ae 0x18e429186bf0d56 0x255c46f8a4e8c77)) (q (w 0x234c088804b01b2 0x18e431d8ebd0daa 0x1aac265817d0346 0x64c0e885230d7e) (w 0x148c35584cb013a 0xb4406982e30006 0x12fc26181788007 0x18f4001409d90c2))) (q (q (w 0x34c00180e71932 0x64e0068d1082fb 0x13aa0e8c00d1d39 0x32440d8a3902fa) (w 0x132c0698003066a 0x9ea001c5230d56 0x30bc62540c98746 0xb5c4b740d39802)) (q (w 0x90e14c824282fb 0x2442168c6410b9d 0x350231cc8150c42 0x64467e463b849a) (w 0x124c162808c8323 0x6441d281b507aa 0x48c1988df4811b 0x6d66538c248323)))))) (q (q (q (q (q (w 0xeee0fe83bb1801 0x2f1c3138a6104d5 0x4d40bd44938456 0xafc1d2463d80ca) (w 0x55e53081569053 0x32246fc38306e6 0x155449440c98752 0x266e1fd8e3092df)) (q (w 0x18e61f886390fc5 0x27b656682a304c5 0x28f6127861b04cd 0x11e213cc07b04f1) (w 0xeec4e144799472 0x38c4414a4f929a 0x297662583d894ab 0x26ea533c27f0441))) (q (q (w 0x18cc11c824d0bd2 0x1c8c4e24a9d8c6a 0x57c55ac94f154f 0x2474480858b126e) (w 0x2fbc55a415f8006 0x30dc55a4b3b85ae 0x201c56e8c7d0222 0x24dc0af8b3b153a)) (q (w 0xc48e89010d7e 0xc38e89c482bf 0x2a765538002900f 0x764067819110fd) (w 0x253c61389651ce6 0x1aac40389cd153a 0x247448085230d7e 0x23120afc15f0006)))) (q (q (q (w 0x7fc67241919d62 0x349c40c4807929e 0x2732462c2cf17d6 0x39c451871f0afe) (w 0x228c403800302be 0x240407180e710fe 0x148c0af88c5126e 0xc26586ab0d7e)) (q (w 0x313c1b38830900f 0x213c16381909063 0x3a944518831139a 0x2a744a786370c62) (w 0x1afc4628937100e 0x148c480815f0996 0x114a001c0030d56 0x37c442415f8f66))) (q (q (w 0x28a42fd41919152 0x17042e38c868c6f 0x155c0bf48078c86 0xbc2f0484f8402) (w 0x98c1438a92805f 0x2192451c6d5063a 0x2c32462c88901be 0xbdc4f649379c22)) (q (w 0xffc0438a4c85ef 0x225c6ab897a93db 0x54254ec0fb01de 0x88c61841f583ea) (w 0x4ec0844aa79606 0x24da55ac0bd000a 0x37b40e9493785ae 0x2a7616b8a9c95bb))))) (q (q (q (q (w 0xa8c47580bd0635 0x189c705826504ce 0x2cee122822b1542 0x15fc05e8ab502a1) (w 0x26e45e28dd9058e 0x2cf63128c6e956b 0x26e455a8c39154d 0x2cec5664aa7967a)) (q (w 0x27544db898f1d86 0x2cee1138b26956b 0x2fa6097813512f5 0xbec10c80cf1519) (w 0x29c40464c3185f2 0x21ca046c37d13b6 0x2ca44f849db8ade 0x222a538c4cb09da))) (q (q (w 0xa245f44b299b3e 0x263c4428a1503f2 0x32660ad898f04f2 0x3bc07d809b12f5) (w 0x330e0f48b308137 0x339644288a90322 0x2bd267ec0cf1661 0x207250cc4cb1432)) (q (w 0x25ea688c78f1472 0x5ee31e817b00e2 0x1654693c57b10e5 0x240e4818d578b3a) (w 0x3e26cfc62708c9 0x26c43940f98716 0x15b42bd85af0137 0x3ec4bd80651422)))) (q (q (q (w 0x3e42fc81f902f6 0x2c9c13d40f98456 0x284639089d082f7 0x11c13182a318a5) (w 0xbf4566869718d6 0x1ec27e83011d36 0x188421b88e698a7 0x37ce31089c09bcb)) (q (w 0x5ea07ccbe901f1 0xa845668d2d180e 0x189c0bdc26704d6 0x1c925f4c22b00f6) (w 0xc0417e8acd0d2e 0x75e15881d68e4b 0xfac13d88eb1271 0x177459382db0056))) (q (q (w 0x34b41808c0705f2 0x3a2a158c6270456 0x1fb231ec1f90c7a 0x3aa49cc07100ca) (w 0x13b42e88c870036 0x1ec451c89df13ca 0x1704210844f0f66 0x106423340eb8996)) (q (w 0x2c9e69a846d093e 0xddc1bf8725153d 0x1c9617e86970602 0x139a227c669089d) (w 0x2a7e35a8bd11516 0x17443fd8a9515e9 0xfe435a84cb0b82 0x35143298a5297a3))))))))) (q (q (q (q (q (q (q (q (w 0x5ee115817a9c17 0x2a54643815d09d9 0x2ee43f987fb13ca 0x24d42e084210b9a) (w 0x21b454b861f15d6 0x132c49f892d15fe 0xf3c2e1415d8d6a 0xbf4613869d0b66)) (q (w 0x2162718caab0602 0x764106816500ba 0x39d643e8c270246 0x10844458a070f59) (w 0x1f2c3a989e51cea 0x38c406784ed0faa 0x2e5a3d6c4cb078a 0x2f4443e4b978d6a))) (q (q (w 0x1f4e35a87d297a3 0x2a7a5fbcbf70fbd 0x2a7e0678b6f0716 0x1f443ff8b1f1919) (w 0x2a7c5cb84ed0f96 0x1b0c2e084211276 0x1ad42658ad1126a 0x7a45384a9f87f2)) (q (w 0x13ba538c0df065a 0x37c72844ef8d96 0x132c1968cc2991b 0x16e437d4e318246) (w 0x39ee06f8e4c9ceb 0x3a2e149848f0ca9 0x17742ed802b1c39 0x1a4c34b82fd1c3b)))) (q (q (q (w 0xb64111827a9d1f 0x10d274ec2fb0602 0x17a2755c5db080e 0xfaa2f4c65b0476) (w 0x211a06bc0d712c6 0x33c25d81850412 0x2ee45cb8e41009e 0x132c48d897f0b82)) (q (w 0x155c57d89191226 0x246a4bfc0031246 0x201e30f8921100e 0x2ee62b7857d001d) (w 0x139a5e7cbcf09cd 0x5c2d64e418d6a 0x1e3433a45ad89da 0x1bdc5d14eb38e96))) (q (q (w 0x275454e8dd89d6b 0xc1e28cbe953b 0x35744aa4ebd8e02 0x221454e80031d7a) (w 0x220a6aec003127a 0x26cc50c4ec18e42 0x220c43a887b0e42 0x21f46378c170c4a)) (q (w 0x3b1e568809710da 0x30c40888c231599 0x1ad42e08a1907f2 0x305c312887510f6) (w 0x221c63782d70d9e 0x3b1c04b886d10fa 0x35766ae84cb15a2 0x13f43808a51197d))))) (q (q (q (q (w 0xb42763c00302b6 0x270438487f90b82 0x13ac0be8c110fa2 0x88c08486b5017a) (w 0x2c0c64d89b70432 0xb5c2718ec319d2 0x27542bf8c390322 0xc265893d1d8e)) (q (w 0x28dc46442d182b6 0x263450c8111023a 0x2b4439089bf136a 0x31bc314862505ae) (w 0x17041fc8c309d8f 0x25345248a189d9f 0x3b1c52889451476 0x18a416b8ad10006))) (q (q (w 0xb440ad84fd18de 0x18940ae89329493 0x1c045248c17152e 0x3b3a0aec2d102b6) (w 0x274c4df898d1872 0xe1a524c6b505ae 0x382c634438785ae 0xe1c5818c310446)) (q (w 0x2b440d184150b82 0x18a431286cf05ae 0xeba1c3c6b518de 0x13b433387cb0ffe) (w 0x1b0c2e080df172e 0x270c63488ab0842 0x294635a84cb1322 0x30c63ff866716b5)))) (q (q (q (w 0x30fc2b680c309c1 0xe1c5288dd99bb2 0x34e416b84cb1492 0x31bc3148ad10c4a) (w 0xe1e27184fd154e 0x18941158e8f0dcd 0x24b454f89331493 0x5741c3893f182e)) (q (w 0x138c6ae815b05a2 0xa2444b8a5682bb 0x284454e42d18416 0x22144c782d112aa) (w 0x1b3c51942d1927a 0x149429082d10dd2 0x576001815d0a3e 0x2e5c1ff8e630315))) (q (q (w 0xc0c00085c10bd2 0x363416a872a85a3 0x26dc3218e5505a2 0x1fe441a84931116) (w 0x263c3ae89e50ffe 0x2a542c7858d009e 0x15c3ea87cb0fa2 0x2e745d2805d00a2)) (q (w 0x64442f852518e2 0x82c106812b110a 0x309c45481d91436 0x3af44aa89d1038a) (w 0x436384cb0d62 0xe1e001815d0606 0x48c26586b519c9 0x1f0a519c885065a)))))) (q (q (q (q (q (w 0x21cc4e087c38cbe 0x162c2b6857b1432 0x29464db86c70fae 0x272c2b6857b0135) (w 0x4ac46581f90b42 0x26e2bf8a510222 0xbe432b82f70e2d 0x19e474c880516a2)) (q (w 0x2f0c4a187db0472 0x15ec2108c870fba 0x28f4095839b1382 0x3e44bd88cb00ca) (w 0x17e448180cf01f6 0xc0c265809b0456 0x26e1e280030d8e 0x1f6c4ef88051d89))) (q (q (w 0x86420d850d0fb2 0xa9c15682630962 0x270438b85c10596 0xe245668e810cc6) (w 0xbe207cc59d13a2 0x3e40bbca5302ee 0x12f474c85bd0412 0x15b42bd88730b3a)) (q (w 0x232c4db812b0d6a 0x284c64c807b17d2 0xc0c265809b131e 0xc4ea83c50d8e) (w 0x171430d8e1c8137 0x3e64c784211382 0xe6c38b81d71195 0x2f405f83cb0732)))) (q (q (q (w 0x23a403a88eb056e 0xac40bd8351159a 0x8ac39280f90c4e 0x1d443d08a33136e) (w 0x379c59589f10b16 0x22140c8832d03d2 0x22a418184e30136 0xc4ea89d10afe)) (q (w 0x11ac04384848137 0x19ac333823f0e66 0x1fdc3ff83af0bd6 0xc0c00085d10fe6) (w 0x1ffc6ac40bf8b82 0x62c23587550e66 0x405f84e507fe 0x2fe2e086b50606))) (q (q (w 0x6342888dd30341 0x11d405a80bf0b1a 0x864114841b0862 0xa9c15682630962) (w 0x198c4e087170596 0x2b3447082971d02 0x1b1c26583510712 0x2fa44db807b078a)) (q (w 0x326446581df0256 0x217c24b857f1152 0x263c25e85bd0412 0x27442ce851f0a42) (w 0x5dc0018525110a 0x15ec439859d1d32 0x263c64c8be90ada 0x26c2928521110a))))) (q (q (q (q (w 0xc4ea8303078a 0x15ec32f88728137 0x1bdc38880bf8ada 0x162c07cc9c10da2) (w 0x1d2c4f289dd190e 0x1494265805d02ca 0x13c254870e82ef 0x2e9443987110762)) (q (w 0x16e42d8871505da 0x1bdc4b2856d0af6 0xac44db86b5194e 0x64442f8177131e) (w 0x81410685250246 0x1bec1bf888503b2 0x275404d89551ce6 0x57436384cb070e))) (q (q (w 0x15f44ed409b8006 0x16542ce887282ef 0x37346038e1c8343 0xa9e0918a1883af) (w 0x220c4da82ad8a52 0xbde39089bf131a 0x3ac64386710b8d 0x48c35a85c114e2)) (q (w 0x26e46348b651322 0xbdc44389c313a6 0x25c54b86250c52 0x426584fd09c6) (w 0x2bd2075cad10606 0x1f2a17bc5250996 0xe1e57a8bcf1862 0xe2643e8a710829)))) (q (q (q (w 0x1ad426583871105 0xbda1c3c5c107f2 0xe1c44587d91472 0x1ad41fc83890842) (w 0xbde38086c70996 0x39321c3c473135d 0x39ec1968b2b03d2 0xbdc1c3842110f6)) (q (w 0x2924075809715a2 0x226217bc4e3182e 0x323435a857f1c62 0x25c17b8875130a) (w 0x305c524815d01d6 0x2aaa075c4e30136 0x26c07582f78a3e 0xe260f38b3081d7))) (q (q (w 0x26a20ac3f9179d 0x37c3e944b1812e 0x1eb40e282191142 0x270c4a689bf07f2) (w 0x1ad4265898710fa 0x2f4410c87ac89cb 0x26c568815d10de 0x57415383f90d6a)) (q (w 0x25140e28898854f 0x21442c682d08a23 0x1b1c0fe820d1176 0x1f2c3ff87d50eba) (w 0x132c27587d10ff2 0x222c24c8c270d6a 0x2e743e589e515c2 0x48c28880df09d6))))))) (q (q (q (q (q (q (w 0x25144c8898d15f2 0x13942e082a710ea 0x57436384cb0d6a 0x2dc2153c09b15a2) (w 0x222c44f87d91472 0xe1c43d8421038a 0xa9c4c289b91296 0x26c568815d0996)) (q (w 0x2a5c312862905ee 0xa9e075809b0962 0x252a168c22b04c1 0x2e42258c94d1432) (w 0x16e437444e580ba 0x12c41bf86fb194e 0x12c62718a4915a2 0x12c44a28e751555))) (q (q (w 0x21240918c1705ee 0x3ac1538701012e 0x25fa0aec09b02ba 0xc49183970c3e) (w 0x246a153c9130a42 0x2e5c2e084b195a2 0x24642658d4915ee 0x244c290847315f6)) (q (w 0x14460018923182e 0x242c0918807152d 0x2434153886b0a22 0x148449087210c86) (w 0x305c48c8afb1226 0x248c35884cb08e6 0xa9e0ae89250006 0x1e544028cff0619)))) (q (q (q (w 0x1b1c64387df0fb6 0x28640918eac8a23 0x2b4404b891b10d6 0x246400189230e02) (w 0x248c60b89130a42 0x195c28845c78006 0x1b246d08ac30732 0x15b42bd83048a23)) (q (w 0xa9c23985c68bf3 0xa9e001815d1246 0x18f22e3c05502d1 0x24e2185c1f90616) (w 0x155c0c1884f01da 0x127c222463d8402 0x1f823aac46308ce 0x327c4278d830262))) (q (q (w 0x2de444f85570402 0x1e8617180cf01ce 0x33c14f8e971075 0x1f4e32f843e8f5b) (w 0x189c116840d0bc1 0x201e2118df08fbb 0x1e2440eca951039 0x1fb2427c9e11077)) (q (w 0x155c09a812f193e 0x21343aa41f383e6 0x225c09d822d081a 0x1772470c07b0c4e) (w 0x18a44c349038d26 0x8643e649198c3e 0x25fe51483ec9287 0xc3a150c2a104b1))))) (q (q (q (q (w 0x190c5cb49cb8472 0x27c631286e493b7 0x1d94110801d0b59 0xa641d045ad8e8a) (w 0x28ce0018cbe9427 0xf823b6c5a10ed9 0x345c6c943e18d72 0x2bbc16e8e7d0e26)) (q (w 0x1b541d680d9072a 0x35246008c51147b 0x1b4456e4a5185c6 0x319c38b8343153b) (w 0xecc2d082bf14c2 0x2a7e105864909e2 0xafc1e68aef0e29 0x1dc605885e879b))) (q (q (w 0xc4c11c8263009e 0x1e641e683dd0732 0x27042c5858d0da2 0x281c5e180bb173a) (w 0x86454f88cb0256 0x1cec4f28b1f05e6 0x1f543e587d10f2a 0x31441a880e7189e)) (q (w 0xb3c1b886491152 0x82c528893d19d6 0x1ae417184cb09fa 0x28cc4e8888512f2) (w 0x5621e6c003054e 0x19246288c57153e 0x2c145288e4b06e2 0x138c50a820b14ae)))) (q (q (q (w 0x263c03d82e309fa 0xc15383cd110a 0x1745d243cd9466 0x162c73e893c8f33) (w 0x159454e8d02953f 0x12241aa88730dfa 0x168438b81fd0b7a 0x157c0e94a9d8766)) (q (w 0x7f40bb8663095e 0x157e1d985a10e2e 0x2784528ca511279 0x313c1b387d50e76) (w 0x132c0fe855f1152 0xf3451989d5054e 0x1e54576455f8006 0x2e7459887d50372))) (q (q (w 0x38c35c84cb09d6 0xca45284aa7823a 0x3a9445481db1662 0x47407186b90996) (w 0x188410c884c94a3 0x2e744fc8b3505e6 0x21c0c6846b0b1e 0x69c4c78733127a)) (q (w 0x14402b83290352 0x2ec4f2804f00ba 0x2e94598873b0eba 0x313c1b387d50f96) (w 0x81410688a910be 0x232c08e8a5103b2 0x25e435c84cb0abe 0x38c519800313aa)))))) (q (q (q (q (q (w 0x5621e6c2a7079a 0x19246288c57147a 0x2c147258a9d06e2 0x1ec519820b0306) (w 0x14942908885131e 0x13f427183cd0a3e 0x56615382e30006 0x213a1e6c80116a1)) (q (w 0x59a2afc0e30d72 0x1d34461884f83c6 0xd7c0718e651432 0x25b464349f98666) (w 0x27e4460838703c6 0xe1e19980e30996 0x8e473288011869 0x47419088c11186))) (q (q (w 0xfe41f0496d8222 0xd7c4b6838693f3 0x78c59843878666 0xe1c45d896d823a) (w 0x38c35c84cb0666 0x48c5984387854e 0x56404b8ec09467 0x29460988320947b)) (q (w 0x2c044df83f913b5 0x21ba4edc61f1232 0x56451e8add812e 0x281c56f8866947b) (w 0x20e40f9863c90cf 0x233418580cf07c2 0x24fc19382cf10ce 0x270c6348421178a)))) (q (q (q (w 0x1bb44c8861f0c4a 0x255c4438557182e 0x56415384cb147a 0x28dc0888a1883e7) (w 0xb343678387137e 0xccc4da83f907c2 0x132c153835f01c6 0x56460b8b3d15a2)) (q (w 0x305c75c81f30e42 0x2b444a6430b82b2 0x2b943218b970b82 0x305c18589531296) (w 0x38c0ac84cb167a 0x2d7a185c2a703e6 0xe1e153835f0abe 0x27941878be51115))) (q (q (w 0x1f2c2df861f0f2a 0x2ea45cb894d0faa 0x132c22383f91432 0x48c16786c701c6) (w 0x16840c7463d8b92 0x18f460b8944831f 0x254c0ac86430d92 0xb8c58d8387124e)) (q (w 0x18f6153830b03e6 0x38d418782990b59 0x34441ab83651612 0x48c31e855f1076) (w 0xe1c49386c7059e 0xb8c265830b1636 0xa9c0f980e30d72 0x2d6c2278b968617))))) (q (q (q (q (w 0x270c36185c10842 0x1f443ff8b1f15a2 0x31a44c884ed0f96 0x132c59e8c171372) (w 0x78c1cd89e8870f 0x38d41e38b3083c7 0x24fc091855f1a22 0x255c4e98333070e)) (q (w 0x132c0f980e30616 0x7ce0ac82a70d72 0x284a185c6250dcd 0x2854374444f86ca) (w 0x39c46889da8b5b 0x19241b883511142 0xe5c10589bf0c86 0x19221b8c4cb10fa))) (q (q (w 0x2344645463d9742 0xfe456883709073 0x285448c86ec86e3 0x2c8a1b8c00306e2) (w 0x65c0c180cf009e 0x29fa0cbc5570416 0x190c5cb88d19d4a 0xfe42e084cb1106)) (q (w 0x1ae417184cb032e 0x2864088842107f2 0x25c0ac419786e2 0x65c50a8a1710ea) (w 0x5640f982a70006 0xdc60ff863c832f 0xdc41d882b907b9 0x38cc6c985c286e3)))) (q (q (q (w 0x18f615f82b9074e 0x284e5688d491141 0x1a0c4188ea51141 0x132c4df89db0c86) (w 0x7cc0cb80e30d72 0x276e0ac861f054e 0x190c5758c5f1191 0x222c088811d0472)) (q (w 0x108450c8c35172e 0x1ffc4f285c90b82 0x132c1fc84ed0f96 0xe8250bc0e30d72) (w 0xc3c14c81b906ca 0x38d444a89e11c1e 0x1b1c16781230652 0x1f5439d87530f2a))) (q (q (w 0x20c251ec7cb13ca 0x2bac38c85cd0d06 0x1f443fc85c9147a 0x38c35c84cb09da) (w 0x285c4ed8c6f054e 0x5640f983c507f2 0x2aaa38cc2a7032e 0x39f41d6863d17ce)) (q (w 0x352444c88310dde 0x276e2658ad10d72 0x28f47528c4f1131 0x132c57c89db125a) (w 0x5640f983c5054e 0x305c38c81970b92 0x25a44c2419782b2 0x1894376471990f6)))))))) (q (q (q (q (q (q (w 0x276e04b887a8ddb 0x65c0ac8a970c4a 0x2bae60b8984942f 0x3a7a576cc171259) (w 0x321c283877f0b16 0x2b445b489af0842 0x1f2c51e89e51266 0x13f4752889f189e)) (q (w 0x28f623983c50996 0xa9c51e847315d5 0x285c0cb815903e6 0xe1e1c389d2832f) (w 0x270a1b8c1ff06e1 0x9fc1d04a1795a2 0x376c51ec30f0532 0xca471a89e11612))) (q (q (w 0x24fc36382cf0246 0x1e543a9873b070e 0x31a445584ed0faa 0x1ae42658c171d4a) (w 0x25c44380e3078a 0x5640f986c90616 0x37c20cbc2a7032e 0x14620f9c429084e)) (q (w 0x2aac0ac43878946 0x28720acc1970a3e 0xd6c11041978c4e 0x1e3a178c2ef05e2) (w 0x132c186835b939e 0x9ea50ec2cf0d72 0x277215dc2c10576 0x1a2c179434b8696)))) (q (q (q (w 0x22a2546c6b9151a 0x2bd60738aeb8afe 0x2bee0018159054e 0x270258dc56d1a4d) (w 0xc26582e7017e 0x2fe36a8ac30cae 0x16f42b684a310e5 0x2e5a173ca150af6)) (q (w 0xbbc1e5868b0ce6 0x132c17383f9017e 0x232c0ef8ac30d72 0x1b546568399058e) (w 0xc2bf88a906ba 0x14c02c87329647 0x99a029c3f91816 0x1d1c11c823d1be6))) (q (q (w 0x1ccc04881bf0226 0x1664bc8219043a 0xfcc286841b0e1d 0x1641798a8d0d02) (w 0x14c4c78a1500f6 0x217c15b89ed08d6 0x2c7c13e8b230412 0x1e8c3b1873b13ca)) (q (w 0xe641de8a9306ba 0x16342c780d50cae 0x1f543e587d103be 0x232c5618cad1152) (w 0xb1c36a857f09d6 0xa9c35c84cb13a2 0x162c442897902b2 0x38b2029cafb0006))))) (q (q (q (q (w 0x15fc45480599bfa 0x6fe16783270227 0x2bec029823d927a 0x56415386b90996) (w 0x39bc4aa40538006 0x2bd25afc8850e8f 0x2a245464b658006 0x1ccc201821d09da)) (q (w 0x163c094812508d6 0x232c1ae89ed0b1a 0x8240fc88a910be 0x1ae426581d90402) (w 0x2742544c00312f2 0x1e8c39d8b239646 0x263c1fc84ed0faa 0x162c35c84cb14ae))) (q (q (w 0x22145af8b650222 0xd745754b698006 0x15b44394b7987c2 0x263c50a857b1ace) (w 0x232c5bc83f91723 0x24f416783270256 0x14c5b28a8916d2 0x56415384cb16be)) (q (w 0xc32029c003110a 0x15fc0ac43c98792 0x1a0405f83e09513 0x132c17383f90fae) (w 0x22a4153835d1586 0x2bec0ac86d50afe 0x1d7a05fc00300a6 0x217c4f681c3139e)))) (q (q (q (w 0x77c13e80bf0412 0x22a41cc8a9306ba 0x1ae4265857f195a 0x232c36a8979054e) (w 0x14c57d8159058e 0x5646ab8003110a 0x38b457540bf8006 0xc9c4ee87df0e76)) (q (w 0x2fc49e8ceb059e 0x14c0ac82a709fa 0x22140ac87470006 0x167459140538006) (w 0x1cec2b6857b10e6 0xfe427687d50f46 0x1ae42658a57131e 0x14c08882a715f6))) (q (q (w 0x2fe0018159110a 0x21cc0c6849708d5 0x25e42b6857b034e 0x1d74546821d0e66) (w 0x132c27687d50e76 0x25e40ac82a70d72 0x2acc76542e78006 0x1ec74d870f18ae)) (q (w 0xfcc1fc898f142a 0x82442f89ed05ce 0x22a41ae81df017e 0x9bc09481250afe) (w 0xb1c36a804b1196 0xb8c26584fd09c6 0xc44282a70d72 0xf1457d80530222)))))) (q (q (q (w 0x132c11e81590dee 0xc0ac82a70d72 0x4ac49e40bf95f6 0x82c53d80d31196) (w 0x14c08880bf12aa 0x14e001888502b2 0xc6432788a314a5 0x1b546568a93062a)) (q (w 0x24f444b8071045a 0x132c08940bf8b16 0x2fc19382cf0d72 0x1b1c1cd8a1c817f) (w 0x2fc4db40d3864e 0x21cc32f89c0817f 0x2b0c2b6857b1786 0x162c52b898f0daa))) (q (q (w 0x7ca089c003127a 0x6a42868083010e 0x2ec4f28b351382 0x1f543e5865f0eba) (w 0x15b42bd84eb10e6 0xd742c686d51586 0x7e4454885f1196 0x44c0ec82010412)) (q (w 0xa9c35c84cb127a 0x564001888512f2 0x2bec05f81bf0b16 0x221415386b90996) (w 0x2ee001815900a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(15,515044718053547161499015979150),(18,954875284611965065),(19,1040449724912705683),(23,623991905946860888497117528197),(28,7261830582517546880698291272990743),(29,113944505377854945593819144),(37,100616858050710),(41,5030456037479264321138785654579224),(44,19275591001400993560248216664899035156),(47,21763099804354644795244548),(48,6715425574331791884309),(70,58337349278956849164689556),(71,1035950524204638342),(75,2039961),(76,106115020087441),(77,74960079298628309811388501),(78,1135026966891560976),(85,1376313),(91,3991994021096221501338927721835645101815275524),(93,337588190077174850333966362196367110242326),(98,619034704295329509908898128024),(100,106115691372716),(101,972894631594926228),(105,1785067472380254644742761409069076),(106,124824616379946375282081811),(107,69218419579299602711494788),(108,869295345007665312),(112,119860794368133),(114,1040457421158686884),(117,448185375248364543418246373428),(124,1139547060065730662),(133,954862087519273109),(135,1071984270166769830),(169,963870386419859607),(171,869296994207998111),(172,9297920179767735935061),(174,54710128814497624928985140),(175,125732122559045669837373448),(176,160632553102207862073846506903507935895572),(177,129659360333134167904780296),(183,12886278269),(187,136353267556472),(188,1135026966690889852),(189,9335097462316812542088),(190,1040432131384615062),(195,1031442525657964679),(197,386578382675346380550001040468561434411025),(199,75567051240409705817047199),(200,9150287705672744869909),(201,119860593524904),(202,9076798002144061571207),(203,1040457421494231175),(205,1130525566757953671),(208,136354408792184),(214,1139545960554815687),(215,564565947324798962360032346260),(216,118761685909664),(217,16712122521),(218,5132014188719394347099830604890262),(224,7933005268139679883414),(225,3189150858733424164177580376726053472253952017),(226,106115020169373),(227,8191327264457945718919),(228,136904768807128),(230,118210990170247),(231,12819202207),(232,981897982156128310),(234,122607760752670),(235,574473397053909695618010652836),(241,2393542236369883328221728745922582),(242,93091568025198314727579668),(245,767558489956258394258014412822),(247,725166955476254736),(249,2150190460839210870385628521054212),(250,4340871461158526861009240978546834),(253,15385147559110341443610),(264,548888),(265,222108194734179),(266,139101174423705),(267,8781695141208258961583),(271,1315079681447600132),(272,1315106069726666756),(282,1139536062332706984),(288,1071983720276615337),(289,1324114369768120326),(304,135802303979684),(310,307041168638452088749129302044),(313,102761941677043808547020837),(315,1107989974220185766),(316,905316444505579670),(317,12483674284),(321,881448370657337257603008897060),(324,7969898762884168753285),(330,125357748330601),(333,9335092954871377362968),(334,138548666638360),(335,810731503327289365),(336,1035927981732978822),(339,6235476935654773530676),(340,8191178623676855869590),(342,31133566489239492302921753),(344,626472621728732638758105849976),(349,102266461036689),(355,16980041887),(357,864796143695265936),(360,1112515014659842217),(370,12544240880419002884121),(372,556758779173054506858215528194726961496068),(373,11363464596172608667668),(374,15302434965),(376,51181200588555842052587914225921458180),(378,136904768684215),(379,2039897),(386,981897982156111924),(388,11437260579666835849238),(389,136905708314793),(392,11437841544018766643222),(397,104465886920854),(401,1107989974220185750),(419,7859218305040390627481),(421,19608019702233996569380298245089411094),(422,693273021061321329719944331281),(426,14027448510),(429,11474397279788332630036),(437,869299193835159709),(438,1139520661719793694),(440,106114214764697),(442,103915996954781),(444,139100905914525),(448,693273021577830175329086578713),(451,9224493564569067438289),(452,19275591001400993228085210753146191889),(454,76473302878760408888573976),(456,1135012671898681500),(459,16712007833),(464,32038895686789422668677150),(466,106115691282591),(467,12953575596),(471,108203214782563847118823494),(474,105015642783903),(477,1139516820879122591),(484,767558490066965881947639136278),(486,1030001780055867147485499285577),(496,1785062519713513841494781069770772),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(512,1751936540138848260),(514,14315051745353585434628),(522,2353026940507877405001654930653257),(523,68916741670855888258367620),(524,1026937276964839556),(533,12027736546106405347334),(538,138554371571901),(541,1126035162209697998),(543,963883583378350214),(544,1035941177416278150),(545,1035945575462789254),(546,1035945575865442438),(551,309517048717031858147919454238),(564,9076798003793396162695),(565,15053020595190753755202),(567,112709740839044),(569,16711983273),(570,113809252466820),(572,126034796794362138660061261),(573,120406322233476),(574,846786653429897554816993255431),(575,1031441426146336915),(577,85836574302007384460206100),(578,15495751454661412421644),(581,8560320698774741164228),(585,8449514115399096279176),(586,59490173648810437832379733591890362406),(590,126941269766614630185615374),(600,1121495274603986996),(603,126035128835749417312296977),(624,981902380739747986),(626,157905641483476941663847652915143331987473),(628,1531272257522401300),(631,136904701575337),(632,106114684543129),(644,12617996333166656798742),(647,10367493556174091501590),(648,2821383225739763590786320800326418810460889110),(650,999917878962077846),(652,1126036811477139662),(653,118211393167510),(674,1121531560635736217),(686,824253301151490201),(687,26599578147829624672264217),(706,13208413748962577801223),(712,139103724617903),(724,7969961827575153287318),(726,1121531555199123480),(737,137455665397950),(739,693273021061321325871452291079),(747,130307765928101),(756,886400735609443500039457923119),(764,139102046814260),(766,8412688192242479177875),(795,609136625549358419929361334407),(796,490279570148915054280358805576),(797,1040435979809603753),(798,9224493559618781716649),(799,8120705052),(804,106115489931424),(809,130307430383788),(810,138554371571884),(814,1648379043718479918),(818,131407076245678),(826,11437508280944943357974),(839,126035018231867610875183154),(861,106115154444448),(879,139104932454559),(885,1062977070777794597),(886,136904567357609),(890,93696104730988573517668377),(892,9335160511064878760114),(893,1139516820744904864),(897,574473094970082798742581878982),(902,1139516820744765464),(903,42041825374311315591020557562434297992),(907,15973728446),(908,9187505462337841201176),(914,9335052400482015543444),(915,262468981064678267941168398340),(916,2810165),(917,1022563257273840241868556894227),(918,1787965337157812228),(919,933441851716955345251096363028),(920,1823994134176776196),(921,1842008532686258180),(922,7748447747163028619411),(923,9297969744653545283605),(924,3514653),(925,3547445),(926,1139494274313134101),(927,139104932970718),(928,3547409),(929,1062178850868924119162109984787),(930,1751958533056086060),(931,9335169486923622187072),(932,7969961813278951940243),(936,3514649),(937,3547417),(938,574473699433001609407595872390),(939,3416349),(940,2793757),(941,689132664120836148),(942,3547421),(944,4990042282019735149658621567631494),(945,3547423),(947,10810269458237556883522),(948,9076798003793396162710),(950,12282224793),(952,126941269622481847775969294),(953,28317776302989068642133190450579977017154502541316),(954,14352044320389790793794),(955,1819512527466643500),(956,1842030525603495980),(957,14499618272979467206722),(958,14942340130748496445506),(959,55314923680107880920588311),(961,2531609),(962,3121461),(965,812120101089506725772310749191),(966,3383607),(968,7969952817076222886035),(970,3547447),(971,138550545686580),(972,19275591001400993855288020058153058321),(973,1126030763626258622),(975,93391917921215851992055840),(976,616563055088106905058729697301),(978,2150187984958800258232302042628102),(979,65969876167093161339265914265216925700),(980,56494542842846765144636671431842775044),(981,3318087),(982,6641332316427780325397),(983,1126035161672589484),(986,99438502491269246541676566),(987,3514697),(989,15237560095721782919194),(990,1040435979809554582),(991,14610298737421724516418),(992,139102650900663),(993,139103724880079),(994,968374537145360519),(995,80273342496875),(996,92368775725188),(998,107598678099293235598630948),(999,3449173),(1001,8818584116408255832198),(1006,1062975419631083653),(1008,1026900988382969956),(1009,900800198816596040),(1010,107598678058758090038738980),(1011,126458736918671),(1012,954843394345042004),(1013,864771401797632064),(1014,1134987379439861884),(1015,80273342496880),(1016,981902380337037398),(1018,9224412492627606724791),(1019,3449189),(1020,3481957),(1023,3383655),(1025,3449191),(1026,3481959),(1027,17614096576439607659686152916426702852),(1028,2941239),(1031,819735405523927094),(1032,972865490711134341),(1033,16711999689),(1034,1035908187637710950),(1035,684627416702812184),(1038,15827828881183921053716),(1039,36573991003988746660413476),(1042,810728206269186100),(1043,657604719426961424),(1044,869299743322611871),(1045,569517707998579924663146971289),(1046,3416445),(1047,31133566489239492302766102),(1048,2535603292888878097688151082835997),(1052,170159960996667452919457032913773574463508),(1053,11400610303493628665876),(1057,137454457438398),(1060,684615317376630808),(1062,8560329682331811217544),(1063,693273020766173423990835691540),(1069,693273021504043199033845661704),(1075,1764780107389852886432211284672543),(1080,1130509071734243476),(1081,1117012568181407864),(1088,66524815999006),(1093,103366404595866019574505497),(1098,84628017489329076144701465),(1099,9150409303414520447096),(1106,812120101642945084477869203524),(1110,84630747841657307924733972),(1115,1032468592268291441402105470996),(1116,711649014467035166),(1122,5829873772402676318229),(1123,1531290399598616596),(1127,1139537164461859022),(1128,7121253953303747403797),(1129,4464535452037144559636),(1130,70126147015732895187017888),(1131,999917878424895633),(1132,127006546518191),(1133,1022571721747150195846537592854),(1134,1139509667475693589),(1135,1139516821281775775),(1136,41210713075986410211594133488553615480),(1137,122058073063596),(1138,1022566885453503851782761398294),(1139,574473094970082794893888102536),(1140,1117003217701371920),(1141,9150490364358582894712),(1146,8560329705973257527462),(1153,1112516666678870180),(1159,7969898751338826875015),(1160,8560329705973257527465),(1164,1121524411662123080),(1167,626461740068109465145184551058),(1172,7969898763983680381063),(1173,2109620692288900960889202582781972),(1179,9076667382909313130665),(1180,9297920205609078169724),(1185,107600485893726007131431013),(1192,1878067570906144788),(1197,9334921796642577686697),(1199,2454463747326441678224943078383636),(1200,7932955736241568268438),(1201,1031423831812767891),(1202,1139516820744904852),(1203,100617260728470),(1204,136902687924377),(1205,106115154362518),(1206,19275591006353661038984281287139991572),(1207,905324141154082951),(1208,963886881912594521),(1209,125358553636981),(1211,819754096348635193),(1213,1116972980930379896),(1215,9076694401208206639236),(1221,67102024374980887817125918),(1229,2150158272886700121074969509773318),(1235,1139516820744962208),(1241,6752323566078972657687),(1246,544982288518291477),(1251,70126220951332925597876358),(1253,93697912764109926076661782),(1255,15385107023414757572628),(1259,14942159953224739758086),(1260,1035927977974374454),(1261,136904499298328),(1262,103367511432038939215175702),(1263,3416421),(1264,11363577188362450542617),(1265,972895731106570438),(1266,3383639),(1267,2810185),(1268,2393542236369772647757286555721750),(1269,30225580658762184805892100),(1271,8560329680133324923046),(1272,1121531562515169449),(1273,15973728467),(1274,19608019702233996569353263451172159508),(1275,84931392682915844300881942),(1276,16783288509304276593719499654204637204),(1277,93696104730989123407880214),(1278,93694961032856553415680031),(1279,972885831676248197),(1280,999917878962176150),(1281,972895731106177177),(1282,118761685434515),(1283,103366367693365725098336287),(1284,7969952822025367494789),(1285,762606125262424593148619759641),(1286,11363568183911840456729),(1287,1134995625105424414),(1288,136347831435329),(1289,9187347844052095385628),(1290,119305065267224),(1291,1135044006637437030),(1292,31133566493744192247373846),(1293,1116981226327506974),(1295,103669669072943054303297556),(1296,36573474423088291454156820),(1297,65288635762643739615854622),(1298,67103352950436192794558599),(1299,1121518367704359071),(1300,1107994922022486151),(1301,2941271),(1302,2454463747326441790823180771172377),(1303,6937193206263160553941303896498261),(1304,100616455315606),(1305,19275591006353661038943748340804952084),(1306,113944468511401592092008479),(1307,100617260621974),(1308,3416405),(1309,1049444274347475008),(1310,3456776136663002444256443202947879458272690198),(1311,8707894651363880632489),(1312,11363739315200122454036),(1313,2352908082848419961259257281806348),(1314,74357498236005668642955430),(1315,968378385771675798),(1316,9187509989583680348329),(1317,762606126775057607192802918405),(1318,2352969988615760613352108355387404),(1319,69519986897367911763853376),(1320,9076622340864584392851),(1321,16980476092),(1322,684608721716158485),(1323,905316444572688534),(1324,118210990096519),(1325,139103590424749),(1326,1139516821348925600),(1327,9261116804849248575636),(1328,106115355779241),(1329,262470492037476332793191841836),(1330,2040023),(1331,1315106070867517444),(1332,16711876791),(1333,103366241001619),(1334,117110606307475),(1335,18777597050402363529304283675741339692),(1336,2352977417767780825497491048996889),(1337,3088693),(1338,104465887019158),(1339,1135006070264963124),(1340,106113543618702),(1342,1107989974219931795),(1343,810733705034899477),(1344,8560262140434176327816),(1345,105015844151461),(1346,3416373),(1347,84931318742799567664070676),(1348,6235706620336421920853),(1349,2924885),(1351,1026904286045216792),(1352,855784546259771542),(1353,12819292332),(1354,3514709),(1355,2040040),(1356,810736453880905780),(1357,963858841211682880),(1358,1117011467796996216),(1359,9224489035673289613366),(1360,1031424932129874068),(1361,118761685426323),(1362,344407298485793898796376122307242885414932),(1363,2393542236975084112296692330782745),(1364,102762974708232081482604564),(1365,2040024),(1366,118761215746201),(1367,1040442026653720711),(1368,574462213420027480337833656456),(1370,614073574520278516832366526536),(1371,8560158544446727987336),(1372,139101106339868),(1373,3121509),(1374,7969714102104837128325),(1375,8560320698775009566884),(1376,93091568128783305247465492),(1377,139104731644126),(1378,9224480048822248685746),(1379,1031427681043259565),(1380,9298203974172413624516),(1381,9298226493818341236872),(1382,139100905971886),(1383,100617461989524),(1384,16711999657),(1385,103064763441275221303656456),(1386,9335097462319832735940),(1387,9335097462319832735908),(1388,9335160511064610136211),(1389,107598678076773038304157764),(1390,136902083084312),(1391,2810167),(1392,1022576255735541137062188507191),(1393,12618036865012607426579),(1394,8412616123095850721344),(1395,103366625961301253502320695),(1396,869299193499615293),(1398,1121496374115369014),(1399,16845750444),(1400,1785067471473744751977227037753366),(1401,122058743996573),(1402,9335169459981023354901),(1403,810733700538114069),(1404,1026930674592751688),(1405,74959636293042663605313557),(1406,84630747904707702707920916),(1407,8412616117598292582454),(1408,1121524411662123108),(1409,103366375415972),(1410,905316444572688532),(1411,1040433780048076967),(1412,11363577185613537116185),(1413,138551351017593),(1414,106115557138606),(1415,812122821652252239999162458182),(1416,8560320698774472466596),(1417,2924873),(1418,7379400237759766667285),(1419,287233222164179615407499583508),(1420,99517749108884),(1421,139104865599608),(1422,93090424309049696622772249),(1423,3481929),(1424,2695449),(1426,756683907134595081),(1427,574473094970082798192624205956),(1428,160630559239959010684460686724348699263001),(1429,215427259092119380839597547540),(1430,70126147164367078200475797),(1431,106115154460822),(1432,2352977417163207181164394720706580),(1433,10367592635365759533076),(1434,136354877857879),(1435,7121298999746992791697),(1436,869295345141883030),(1437,9335097462319832473769),(1438,136904567087273),(1439,139104731644094),(1440,6715326459403781218327),(1441,693273021061321329719944314885),(1442,8560320698775009263749),(1443,103367511405016790554009622),(1444,7674638256168252850185),(1445,99437395542479395497361416),(1446,7379409246058533036055),(1447,9224480046622218576019),(1448,886400735498763035597200875593),(1449,8191075032088595030158),(1450,106115691421877),(1451,1108007568553975958),(1452,1108009767241474203),(1453,886400735498763035597402202185),(1454,14020088509751603388476),(1456,93998262389909286474366996),(1457,16711983305),(1459,972895731307806868),(1461,693282995252875096854754394120),(1462,869299193835159697),(1463,6715317487940734992405),(1464,102763306745121808962527257),(1465,136903761657940),(1466,1139536612759609504),(1467,106115489857681),(1468,2821381847662314397653475636521708727984078868),(1469,139100369068205),(1470,103668635803040358059900936),(1471,812122821762932697843678453768),(1472,8449581680389965119635),(1473,16712122581),(1474,1121523316177813670),(1475,963857191877664901),(1476,8523413684433733386406),(1477,106115624181920),(1478,8818412966426128416912),(1479,16711852215),(1480,76473708396349214845108248),(1481,1040451924943102153),(1482,9150553435095270719608),(1483,2190757759251544668354817846444052),(1484,137453383458999),(1485,12654988900505743933460),(1486,292188911588502819581324345364),(1487,869298644079460476),(1488,106115557081245),(1489,137455463809183),(1490,2352977417163207073074155171774472),(1491,102762421305909871135719444),(1492,6896583826352857004366684597256212),(1493,136905708314825),(1494,19608222563471558921442954922405707798),(1495,1026924081684324520),(1496,106114684666013),(1497,99437395434389155948429320),(1498,17281748995341499459303909360840900616),(1499,74960337616136971368841336),(1500,13825712275),(1501,116010624778388),(1502,959366238378991749),(1503,972869339471618183),(1504,103065279950113134065795094),(1505,35062649189963331958652948),(1506,16711606425),(1507,1031430430090764457),(1508,869295345208918173),(1509,114852565098911132782813244),(1510,141574247927619700844751997859378682314760),(1513,972895730971967647),(1514,1135023667215736916),(1515,287228385649131817761157406740),(1516,136904701681880),(1517,1126026915335233695),(1518,106115624206489),(1519,106115489849489),(1520,1067459227176771744),(1521,999917878961954963),(1523,1004422026868801712),(1524,9335083936124767641753),(1525,113643491678315717419524149),(1526,3088695),(1527,106115154460838),(1528,1044931881915957381),(1529,138552693170293),(1530,105014636109975),(1531,103668635911126749116792840),(1532,1035945576267300947),(1533,963880278937100359),(1534,824258248953766021),(1535,9076843046387410083975),(1536,869298094457823392),(1537,1139516820744831124),(1538,7969952822025031950489),(1539,124807187701924),(1540,1044962122311188646),(1541,812122821762932697843544236040),(1542,124806717800596),(1543,968391031027835033),(1544,9335183005420965167254),(1545,30830043577577798159613956),(1546,118761685827734),(1547,16711753897),(1548,819742001116930071),(1549,9298023808193663434908),(1550,1031423832416747653),(1551,1108016912255041711),(1552,139100503294127),(1553,1107986125795221654),(1554,9076667379610442629270),(1555,106115020169376),(1556,1040435979809628310),(1557,118761685926038),(1558,963870386419851397),(1559,869295345141809302),(1561,35893456252259126297394106196317880464),(1562,13208332683068834390054),(1563,106115154485398),(1564,139100905988277),(1565,693273020434010430175254290440),(1566,16778715295),(1567,1139534964633034930),(1568,9150485846462082768921),(1569,954848893111279751),(1570,1121500773102297223),(1571,139101174423697),(1572,138004749852849),(1573,139101174472878),(1574,8560113501852780404871),(1575,12544182333624451244061),(1577,5131947336329794415865258583425111),(1578,1026919679208005684),(1579,954862087519248519),(1580,9150620954450769551431),(1581,673463562728653939856134774792),(1582,846786653983331405525146026057),(1584,609138438605956388100018323558),(1585,16912425025),(1586,9297978755151536250903),(1587,1108007565802176671),(1588,9298185943824139460677),(1589,7896021713497137275014),(1590,968391031363379333),(1591,16712007863),(1592,12544348968460132958228),(1593,1026920778719633462),(1594,8412616104406569263134),(1595,1044962120431952038),(1596,8412670170691841892436),(1597,1135032458745421929),(1598,12618117933655130808342),(1599,1026937271394050132),(1600,126451958227045),(1601,138553766912117),(1602,125356406153333),(1603,103366958002694580072947734),(1604,881448370989392170525762625604),(1605,20771479603946580317128939724305834004),(1607,1130525565012910257),(1608,1108007567077146783),(1609,14429986975),(1610,869298094457749649),(1611,1139516820879122592),(1612,74960079298657450158129224),(1613,103366241173637),(1614,9335079428127093751968),(1616,217903139096903152449704067080),(1617,1032498818955718821412428488772),(1618,103366958029716727928528918),(1619,1139546510713127093),(1620,107598567378292547061915721),(1621,16711868629),(1622,139104731513022),(1623,106115355779217),(1624,16980304062),(1625,137455463161951),(1626,7932901679850289528979),(1627,14899724399),(1628,93696104730989123407650835),(1629,139104194715838),(1630,139103120842942),(1631,138555109671032),(1632,106115690315806),(1633,19275591001400993560248203469081722900),(1634,1116998823278739486),(1635,9150589481488167305336),(1636,19275591001394948599104235046479011860),(1637,93696104825568014184669206),(1638,139102650900639),(1639,959376134184804486),(1640,65289669037080275546341511),(1641,972895731106570441),(1642,959372833770864776),(1643,981897982156210240),(1644,117659958976631),(1645,711654505246302225),(1646,869283249304879120),(1647,767558489956262898957153460249),(1648,107599010140684363347304516),(1649,98964167204916),(1650,337586031014712162041767409148219131101206),(1651,1040453574143418569),(1652,103366375415956),(1653,136353804632183),(1654,8560194570494699405465),(1655,869298644079050780),(1656,1139516820879220884),(1657,20106967047813607907177487843408920584),(1658,76171551115762211568451614),(1659,107598678076773038438522948),(1660,981901280825409620),(1661,1139516820879220900),(1662,3022366259632717448732247423393814),(1664,108312969494662),(1665,137455463833759),(1666,76170185763930494244798588),(1667,9076798002144061317270),(1668,13134604256868827963460),(1669,767558489734897463723427094553),(1670,8043748802220925706372),(1671,887312492832915590),(1672,11474397279788466872340),(1673,7708197100478817945883887129821220),(1674,812120101569158100485777981445),(1675,1040437629077045417),(1676,100617461145637),(1677,4990022473165680938130737479221394),(1678,9076870068535266361542),(1679,15385107033861393260612),(1680,8523395679932774531204),(1681,7895918079571503816727),(1682,9224480044422792798398),(1684,138000857333908),(1685,2039913),(1686,1031427681311695017),(1687,119860593524848),(1688,7969952816526467080339),(1689,118210789040281),(1690,574473094970082794893887996036),(1691,609136625549358428175966994566),(1692,15436906723),(1693,8560262142083443769477),(1694,767580554918506202195061628953),(1695,7969952822025031950483),(1696,1040435979809603750),(1697,999917878961823879),(1698,16980222140),(1699,693273020434118520415205924886),(1700,106115154387101),(1701,8191327264457543311495),(1702,118211661054084),(1703,959366238379032733),(1704,102763306749625409193877529),(1705,591805464962424588981524570308),(1706,7674638256168252850309),(1709,7221260810945623479514783197593604),(1711,999917878961578119),(1712,981902380739747991),(1713,16711868569),(1714,999917878425231520),(1715,972891332455694495),(1716,846786653540582525608260788249),(1717,16711999704),(1718,16912810105),(1719,869299743590973588),(1720,16711999641),(1721,812120101569158107083049582600),(1722,92367097765961),(1723,92367097765989),(1724,125355600846953),(1725,7785431306752970793092),(1726,108203214796074095909396553),(1727,12544321962255732875284),(1728,103367622112502831582208031),(1729,972865490711117959),(1730,105563317805080),(1731,92367097765991),(1732,126455112474729),(1733,106115490046112),(1735,11275280449),(1736,103366958029716727928627222),(1738,74357424264358147099312296),(1739,74355948493304303493226628),(1740,16711999717),(1741,19608344260406572436277187413438677014),(1742,869298094659051665),(1743,69218973103236599478821000),(1744,139104932839614),(1745,9187550527476676395062),(1746,19275915564526236647572706930163220500),(1747,255046176716743414041964478484),(1748,16712122473),(1749,138549740380273),(1750,812122821762932697843678519313),(1751,812122821762932697843544301585),(1752,2040021),(1753,1071984270166999238),(1754,136905708339413),(1755,1040457421293019305),(1756,103065206037019005284663316),(1757,16979460124),(1758,1906764406487444022121956890583060),(1759,9334597483585551638549),(1760,959366236768223379),(1761,19275591001394948599104234496588980244),(1762,119860794826887),(1763,126451958227017),(1764,113643491687322916674248729),(1765,1044962122311262409),(1766,1031427680908943508),(1767,56830784658964547859598668365763633174),(1768,1022566885453503855081363529753),(1770,1139472281932865557),(1771,15973605566),(1772,76472896982833492789731506),(1773,693273020434118519865450110998),(1774,792726454291046533),(1775,8449581680390569533588),(1776,69218973103236599478550661),(1777,120411020517574),(1778,4685801184391266585330841166086279),(1780,15973466271),(1781,972895730905194656),(1782,16040902799),(1783,9261373516625682489504),(1786,20106967047813607907177487843408920596),(1787,762606126184779812882075762717),(1788,255046176938117856474140295190),(1789,368941799298789965330532442134),(1790,11400610303493494423572),(1791,954873083440341017),(1792,2040009),(1793,40878466961410820634091620507504132230),(1794,1139548159980568748),(1795,1117009261793714201),(1796,7822122094977765023765),(1798,954848886466486293),(1799,103367511432038389324652566),(1800,9076667379610442653865),(1801,9335097462319832539309),(1802,88521222651934),(1803,477901076598062975933941399685),(1804,8560104498502420471974),(1805,12751593567),(1806,70126147164364328548991125),(1807,124825944802264998271008806),(1808,74357498236005667703169159),(1809,19608019702233996569393809042360705044),(1810,864795044384989340),(1811,8560329705974398263431),(1812,1031423832416788613),(1813,9224480053219892322476),(1814,93090424349583742737989661),(1815,138551350993009),(1818,11437373172956055117849),(1819,1139516820744962201),(1820,959372833770766469),(1821,487303957653347351237809703419572113162244),(1822,959377234501771397),(1823,1139536056761630750),(1824,12544240882069076066372),(1825,2150183035919168982243682177048642),(1826,855784546461073558),(1827,963883583378350217),(1828,1062179152141161841785389129750),(1829,972865490711109768),(1831,693273020434019437374509031432),(1832,139101643276316),(1833,1022566885453503851782761398297),(1834,14020088509751603191837),(1835,846786653651262990050518294547),(1836,16711999701),(1837,7646760601025529179849719768604697),(1838,8523395679932774604953),(1839,11400542747849010683929),(1840,11437841561061196996633),(1842,8458014895210186520411667782082585),(1843,139101174309024),(1844,1126035161940901971),(1845,9335083949869669785764),(1846,16979419164),(1847,139101174309017),(1848,1040457421158785193),(1849,1139516820744904857),(1851,139103120662711),(1852,9335079444064575684662),(1853,9335079376993359437845),(1854,137453853221047),(1855,16979918876),(1857,76473302878739515617616004),(1858,1076487319165960304),(1859,9335092954871377789040),(1860,69823657306407806503739516),(1861,138554371514557),(1862,9298199470571309834436),(1863,74659729681894429093699748),(1864,8486371569251938271392),(1865,869295345544437908),(1866,1139503070406156309),(1868,76472749309785218502516894),(1869,905316444102901908),(1870,846776247426293908),(1872,1135026966892191868),(1873,1139532765340762214),(1874,12953395357),(1875,1040437629077069993),(1876,65289669010057028514947217),(1877,623991905946996016830192525476),(1879,164716274055689075976741786635465931300884),(1880,20106926453279003920802055338839973908),(1881,10367597124669789364246),(1882,139104731250847),(1883,88520954216476),(1885,92367298674718),(1887,999891484575006774),(1889,1031427681043259561),(1892,1126035161672704199),(1893,9224480048821309071494),(1894,846777347407716521),(1896,702645112270397461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec0d3875909d5 0x22a4465835d03be 0x2bd435c857f0eda 0x2fe00184cb127a) (w 0x44e44281f91721 0x1cc43b58dfd05e1 0x2bec5bc811307f6 0xc9c09681271196)) (q (w 0x2ec05f82cf0256 0x25e415386b90996 0xc0ac8053110a 0x285403d8d9e8177) (w 0x27042838421131e 0x128c32f84a9166a 0x1f2c2ce89e51586 0x15b42bd84eb10e6))) (q (q (w 0x1b542bf88a901ce 0x221435c84cb127a 0xfcc1f040bf8006 0x22a40738058824b) (w 0xc9c02cc6b90afe 0x2ec05f8127859e 0x14c4db82a70996 0x5643a3800302b2)) (q (w 0x294a029c003110a 0xb1c0ac40bb8c9e 0x232c08e8ce4817f 0x1ae42658a89017e) (w 0x14c199815b0006 0x2fe001893d054e 0xf1c3ef873b13c1 0x38c6de8e0f0696)))) (q (q (q (w 0x48c16786c70666 0x38b43c188948253 0x69e167833303d2 0xb3c19984cb00b1) (w 0xc0ac80bf00b3 0x39da05fc2a700a6 0x16c473b41bb8b16 0x2fc4aa8159192e)) (q (w 0xe6457441bf8006 0x217c71a89e1058a 0x1f540f387950e76 0x15fc59884eb1152) (w 0x38c35c84cb03fa 0x232a11ec3290246 0x8f6194823d154e 0x8f2136c27f04d9))) (q (q (w 0x6fc173c93d19d6 0xa9c029815909fa 0x14e00180bf12aa 0x31664b86f70189) (w 0x4d609781350fd5 0x24d20dfcbc51105 0x21f2178cad1178a 0x1ae45e143c795a2)) (q (w 0x24ec59e89b487c3 0x24b44b4886c8e8f 0x220c2a2898c8eb3 0x261a2a2c7590d9e) (w 0xf1a3afc87d12d2 0x29a43ac42f185e2 0x154c0e443c7942a 0x2464637892d126a))))) (q (q (q (q (w 0x6fe0df893a8393 0x2da3acca391c81 0x200461a83af0cb6 0xfe42e08a190eb2) (w 0x3a421086c30996 0x1db659e87a0816f 0x2dc3b6809700c1 0x6fc17182f10422)) (q (w 0x2c3c33483ae816f 0x2e5c3ac87b31002 0x276a108c3f90b82 0x25c4364669967a) (w 0x6fc05b82110cd2 0x132c17886c30842 0xb1c4b688c2816f 0x38c35c84cb15a2))) (q (q (w 0x15ec0e841bf8666 0x368c49a865f0ada 0x162c0df82f18e02 0x20043b78038837f) (w 0x1d6408b81210e62 0xfe42e08a19043a 0x38c35c84cb1b4a 0x1d1c01cc4210d86)) (q (w 0xf8208bc0b712ea 0xf321f0c0e3023a 0xd741f985bf116e 0x89c44885e10bb6) (w 0x1b7c633857f0c9e 0x368c45986c90cae 0xf8471f8625167a 0x1b0c21081170422)))) (q (q (q (w 0x1c04265858b037e 0x14c05b833301c6 0x213a08bc2a702b2 0xb1c46141bf823a) (w 0x754178421195a2 0x132c4b641d58422 0x84619980e30d72 0x1b0c2108b9b0a0d)) (q (w 0x38c08b821103aa 0xa9c35c84cb016e 0xf1a08bc15900a6 0x75608b80530006) (w 0x31bc314896d06d9 0x38c1998aed0996 0x1ae40ac8053022e 0x29fa08bc1d5054e))) (q (q (w 0x15b414d41d58afe 0x21f430f86e50b5e 0x2b0a14dc6c9012e 0x2b9c5ad858b0cae) (w 0xfe43ac87d91002 0x108436486c70996 0xb8c04b81d485e3 0x17841ae812486db)) (q (w 0x1894327822710c6 0x1b7c2d08c670afe 0x219c04b886510f6 0x16b421082f106da) (w 0xc265829b0d92 0x14c0ac8327059e 0x38d2092c2a7022e 0x1b24656839906b6)))))) (q (q (q (q (q (w 0x49407181290b16 0xa9c35c84cb022e 0xf1a08bc05302b2 0x4961538003016e) (w 0x4a636e8a151555 0x21f423982f110f5 0x25c092812915a2 0x18943148ba8824b)) (q (w 0xd4410c826707b2 0x27845848239009e 0x1cec51c830f02d2 0x1f641cc87950ea6) (w 0x142c1a581d90fbe 0xb3c07184cb13ea 0xf62094c3290246 0x1ae45ce41599052))) (q (q (w 0xf7a14dc6c701c6 0x7f446f815982b2 0x2aac2dc8e668697 0xd6c288894486b7) (w 0xca409184cb182e 0x49436381290b16 0x7f40ac4129854e 0x56455388c282b3)) (q (w 0x4a44a6855f06a2 0xa9c09286c70652 0xe451d412995a2 0x4741fc84e48073) (w 0x311c4618b0110b2 0x7245278a1318de 0x1c04265894d126a 0xe44a241c995a2)))) (q (q (q (w 0x72454b835b1282 0x1ae436e8129182e 0x21a201cc2a7024a 0x10fa092c8ff1ae2) (w 0x30bc52e4045808a 0x1ba42ac88f68253 0xdb652d83a68393 0xe443443c78e2a)) (q (w 0x72636481c8879b 0x32b21e6c0970799 0xf8637b8713095a 0xe922acc5b91939) (w 0xe964d383d916f6 0x27722d6c0bd0641 0x7f409445bf97ee 0x266a094c8bb0756))) (q (q (w 0xaac18d466987c6 0x7462b081d08dcb 0x28e426586b909d5 0x2ac0ed81670e9a) (w 0x4742bf888d01be 0x1bdc3648d03115e 0x16e45ba85588e8f 0x1b243a388ed0dd2)) (q (w 0x319a1e6c3cd0072 0x32b41e08acd0176 0xe41e688f08783 0xf361fc8b968073) (w 0x19923a3c6c316a1 0xc2c480476d8556 0x154c4c483cd1362 0x18d431884cb0dd2))))) (q (q (q (q (w 0x1e860d9887f01c6 0x24023d1c0df1cd9 0x1e8c1e689b11492 0x138c37485531312) (w 0x21fc31a86310996 0x1e8448e43cd8366 0x36a43648039079a 0xf362a9892c8073)) (q (w 0x2caa318c1fd115d 0xe642f283d903b2 0xbbc71a830f06a2 0xb3c1948d111076) (w 0x1e8607186b90246 0xe2119c28d0465 0x14c48340398d92 0x1f5e01c80030f47))) (q (q (w 0x20a62ec8e830bb9 0xe44428e6f120d 0x26dc30889d0909f 0x103411885dc90cf) (w 0x228e02385fa912b 0x17146e6822b1c39 0x18043088907136e 0xe3452948b3888e)) (q (w 0xf843308c4b0ac2 0x296c1d38cad1976 0x1b44441860f10f6 0xe3642787d710fa) (w 0x9a245bc2dd1a81 0xfac41448df94c2 0x1584006800f0012 0x12441b68cad07c2)))) (q (q (q (w 0x35e42e286d114a6 0x164462548298c02 0x20a64148d7906da 0x20a248cc6610bed) (w 0x23fa4cdc2e31cde 0x1f5c1c6899b1cde 0x2c1c132438d909e 0x2f1c1158b3b14c2)) (q (w 0x82c5ba499b8b8a 0x39bc47f88291af2 0x1f5c380838d1092 0x39bc441438d909e) (w 0x8b407247d7920a 0x39bc4804849881a 0x1f5a1c6c38d10fe 0x232a3ebc0030c12))) (q (q (w 0x21c0c549a78226 0x1f5c427418b8352 0x182c4e8438d871a 0x241c06282e68faf) (w 0xe41c6815b09fa 0x2776217810e909f 0x9344ad80c91a81 0x13c55b49ed85ae)) (q (w 0x7640678ba50ca6 0x294c73389650922 0x1ad44f6893d0246 0x241c31082b1136e) (w 0xe34265884f1246 0x194e01c89c1131e 0x312c1c183a70b21 0xe44e086530b23))))))) (q (q (q (q (q (q (w 0x26dc30189d08ca7 0xac649182b1109f 0xac214dc1230535 0x14c062893d047a) (w 0xe340ad84fd120e 0x263c36180391392 0x27d2158c6530072 0x325c54881d90222)) (q (w 0x27d614d893d13db 0xe9c4fa823d153d 0x2bdc62583830dee 0xdfc491838d070a) (w 0x2df46c8423d8072 0x9a408881bb009e 0x3241228a9103b2 0x8f4194893d192e))) (q (q (w 0x241c0298a610c02 0xe0c32986c31392 0xe1457b8c4b06e6 0xac41bf8923071a) (w 0xdb4656423d8072 0x20a447f42b18da2 0x2400687e28ca7 0x3246cb4829801e)) (q (w 0x33c416b88951c26 0x23fc47785c50db2 0x27d630088f711fa 0x18044ec899b18e5) (w 0x284e6fd89649337 0x24ec091829b1242 0x56c27e8905018a 0x2bda14dc6ab0d7e)))) (q (q (q (w 0x299c4f04a1d9d4a 0x28744694a3b9612 0xa6c30486530246 0x12440e84a1d8006) (w 0xdb4529871507c2 0x276463986f70da2 0x194c50e81d1818a 0xa6c304815b09fa)) (q (w 0x12440c94a1d8006 0x1b44529856d07c2 0x284c47e88ff06da 0x182435586bf0246) (w 0x266a509c0030c1e 0x287450989f5018a 0x183c304815b09fa 0x28ea14dc0030536))) (q (q (w 0x1e8475f49f58eca 0x1afc380865311da 0x8f414d858b0006 0x197c75147a1871a) (w 0x284e37b86d10e22 0xe3414d858b1902 0x8f4001860f0c0a 0x293e0628c72943b)) (q (w 0x157c5848a3d1c69 0x1aac35f883b1a22 0x20ee16781230662 0xac64dd82b11361) (w 0x210a4c5c83b1315 0x2a9c62a891b06da 0x1c04158898b0dee 0xcc42c580030d7e))))) (q (q (q (q (w 0x2a9c41d42b1871a 0xac430489c51242 0xc35f833111ba 0x28741c6823d0536) (w 0xc0ad84fd03a2 0x1e863d0838d047a 0x399c4b281d919f9 0x1aac26583310246)) (q (w 0x13f42e48d77149e 0x23fa41dc00302b6 0x1bdc304836d1086 0x28ca421c90511fa) (w 0x266c0ec80cf0662 0x210c0628e6712ca 0x56c26584fd1076 0x1e842c586ab0006))) (q (q (w 0xa6e1c6823d0536 0x231a3d0c0c913d9 0x20ee4f08789152a 0x210e48d86091241) (w 0x2bdc001883b0b22 0x231e1a8837f070a 0x2762329cd870ca5 0x6ec3d048dd8b22)) (q (w 0x30820ddc6bf066e 0xfc0dd882505be 0x9141348a9117e2 0x194c53088dd0192) (w 0xc3008c4b118e 0xe1457b83730706 0xe3411e829b06fe 0x26d430489ae847b)))) (q (q (q (w 0x11342258a208537 0x48c19880030b7e 0x75e11581d686e7 0x112e459860b1381) (w 0xb9a2dfc1d71369 0x1f5c4e042e789fa 0x14c17380c50b22 0x56c27e8923120e)) (q (w 0x112c4e842e79392 0xb9c1bf890700a6 0xe3401c84e31392 0xac41b942e7847a) (w 0x183449080e30d7e 0xb9c00186150c26 0x13f40e8838d047a 0x1854482838d02b6))) (q (q (w 0x7461738003047a 0x24ea158c0e31075 0xe0c62582b10376 0x248407181d106a2) (w 0x8f430a8905071a 0x16fa0ddc2e70006 0x180448281bb06fe 0xb9c00186150c26)) (q (w 0x6ee271823d088e 0x7462b6857b19ad 0x79211ec61512a5 0x2c1c48c42b18656) (w 0x2b52173c6d104f6 0x137c66b8373880e 0x372c17382e10d4a 0x171442487eb1676)))))) (q (q (q (q (q (w 0x252c4a681970da2 0x1bdc4a9860f0c12 0x1804478823d128a 0xe40dd89550006) (w 0x65e0348de48073 0xba20ddc665167d 0x1d644f2846b0806 0x16342c780d508f2)) (q (w 0x388c08e874d0e96 0x132c0d38ebb037e 0xe405586b90e02 0x8f636188f31202) (w 0x2f5c45781f9031d 0x8f44348bc511de 0x23fc2a986b90dee 0x223401c835d1026))) (q (q (w 0x3a5447e88f70afe 0x12343758aa4831f 0x23da11ec6b90c9a 0x63e476818f16c6) (w 0x31720ddc3e10375 0xe1c56142e18d86 0x3aea1c3c5a1155a 0x69e38081a70422)) (q (w 0x84601c857f111a 0x23bc47e82cf13f1 0x21a42ab8bc517b2 0x15fc446835d0422) (w 0x84601c80ab0996 0x22ba0d3c1a70071 0x2f144778bd7070e 0xd740d388690aae)))) (q (q (q (w 0xe4108857f111a 0x3a5436486f70d72 0x3860708d54834f 0x23b2108c2cf1c59) (w 0x85a0c7c18f034e 0x196453741a78cc2 0x119c2f78460842f 0x2cfc2ca88730982)) (q (w 0xe1e3688cad07c2 0x2e4a1c6c18f120d 0xb5c5de444b8a7a 0x137e16b8e2888f3) (w 0x2faa2c8c6111951 0x150c51245bf8d5a 0xac635682b08ca7 0x35a2375c3e70e4d))) (q (q (w 0x1adc525472789a2 0x1e863618b5a8eb3 0x38aa3ebc52b16d5 0x134c3a1483b8daa) (w 0x11f6363847c8e87 0x28b22f4c6c50bd1 0x1ae439748b38a62 0x231e3638e5a8e5f)) (q (w 0x1e9246ec59b1cb9 0x14bc73247a587ca 0xfa61f48e4291e7 0x20c248cc2d71d31) (w 0xf940f948318d66 0x78e08d81e283e7 0x366a10bc633042d 0x39c645491b8d86))))) (q (q (q (q (w 0x266e06e8eb09317 0x3a223bfc3030efd 0x1ad43d449ed83fa 0x27e634b8a2e8f53) (w 0x1252174c6c305d1 0x7740e144958d52 0x1aa630387a08387 0x23723d0c2071c2d)) (q (w 0x18d41f448dd8a82 0x2360f8808c87d3 0x27b20f8c52b1335 0x183c24a46358b42) (w 0x2a5c30b8234892b 0x1ad4598499b831e 0x132c0918cc293db 0x204c47b4a1d8072))) (q (q (w 0x28961fc8ba69443 0x49401c8a711cfd 0x4962f183f90d6a 0x23bc0928d9911f9) (w 0x1ba2092c99b1442 0x2ec549499b8aa6 0x30846ca82351872 0x4940c782d70d9e)) (q (w 0x23f40f489ec8177 0x48c2bf8bab111a 0x23dc47780ab10d2 0x2ec36480390996) (w 0x16841e0418f8392 0x2cac0f48e7e8393 0x21a211ac0ab0072 0x108411a83c1812e)))) (q (q (q (w 0x2ec0c788ff11de 0x7e46b340bb824a 0x63e4c48116824b 0x1c644b4875f0c06) (w 0x11cc0ad80390a8a 0x1804314818e846b 0xe405d818f952e 0x63e0c780388a8b)) (q (w 0x45a38cc4711ac1 0x45a3afc6011a12 0x1d7c54b49699362 0x1ad451287d10ff2) (w 0x2ec01c84cb07f2 0x18944b445458a8a 0xe42a28a970c02 0x266a05dc2f70176))) (q (q (w 0x1a7419245458d9e 0x2ec02c46918d22 0x232a02cc5250072 0x1ae426582c712da) (w 0x24f429280390666 0x2ec491888500b2 0x2cec42789c080b3 0x28dc51886a1049a)) (q (w 0xe405f86010aba 0x4dc1c680bb1392 0x49c49e413780b2 0xe449184cb026e) (w 0x12402541278176 0xe1e0168386826f 0x9a41428a93046e 0x180c4e0824d109a)))))))) (q (q (q (q (q (q (q (w 0x11922aec6010b92 0x16ec426875f9d96 0x15fc52b8c57044e 0x26dc4708e9b0096) (w 0x180403d85550aba 0x274449e86d50dee 0x197c09b843e8abb 0x17141208db71676)) (q (w 0x182c30889c1136e 0x24f44e8855d131e 0x4ac06941378c02 0x49c05f88cb026e) (w 0x13f4491838d00b2 0xe405d89c909c6 0x49e05d890680b3 0x2209bc0bb13a1))) (q (q (w 0x921c6c4c1097a 0x8ac738817b15ae 0x20242f540258b8a 0x4ac09189a68abb) (w 0xb640cc834e909f 0x2b3413d88730772 0x2f6c6e58e1306e6 0x270437b86190b8a)) (q (w 0xd3e0f481668333 0x56c4b4c4cb19c9 0x2a4c5668ecc92db 0x2704126831d077a) (w 0xb5c36a8ab50c06 0x213c49e499b8e02 0x272401c80bf1336 0x2e72427c0bb00b2)))) (q (q (q (w 0x22145f489b70d6a 0x142c3ef8753069e 0x266c675898f0996 0x13f44e48039017e) (w 0x22a409b8127109e 0x269e05d80590afe 0xc3c4db85e50331 0x1d2c33e86b50f1a)) (q (w 0x7a41a7896d1656 0x33ac49e898f0226 0x272401c80bf1336 0x4dc093884f09fa) (w 0x2ec02c857f1152 0x25a20ccc9a70b16 0x4dc093857f109e 0x3e24b4c0390176))) (q (q (w 0x3e65f489b70c06 0x22144b48eb3037d 0x664465839b01f2 0x24f442789a70b16) (w 0x263c09380bf1336 0x16401c80bb1392 0x944e04199826e 0x1804308860b136e)) (q (w 0x111c09380bf004b 0x272427181370332 0x4de02c80390176 0x2ec093884f13a1) (w 0x3e42c58b9c8333 0x22145f489b70d6a 0x266c49e8ceb065a 0x13f44c7819913a2))))) (q (q (q (q (w 0x49c05f813700b2 0x4de05d89c90072 0x2744012c4470049 0x16409380bf026e) (w 0x2ec4e484e30072 0x614176846080b3 0x4de2ce8d64817f 0xe1a0ccc98f1636)) (q (w 0x2ac414288971526 0x1884126884d04d2 0x9bc387438780f6 0x1b5403d804b13fe) (w 0x358418a8c3e909f 0x1bdc2d8856d0e2a 0x213c2718d390daa 0x1b5437b80051d96))) (q (q (w 0x24f410484fd070e 0x804454835d17ae 0x82c4aa81131196 0x49c0cc89230d72) (w 0x14944428521131e 0xc5605d80590a3e 0x9bc76582ed0e1d 0x225c74d804b18ae)) (q (w 0x138c37b807b062a 0x24f427e83870daa 0x804454835d17ae 0x1ae44aa81131196) (w 0x664104820b1246 0x2214290898f024e 0x2ec02c851f0a4a 0x16ec62b875e85db)))) (q (q (q (w 0xbb431388e11d36 0x2f5c49e86d5070e 0x13f449186b906ba 0x263c093807b09c6) (w 0x44c46582090dee 0x82c4aa82011152 0x221428f85210332 0x44e05d80590a4a)) (q (w 0x3ac4e885b101f1 0x82c4aa811305c6 0x22144c781270332 0x16428f85250a42) (w 0x223202cc0bb1392 0x1a2c57840bb81be 0x3ae09186c71652 0x21d207cce7b10f5))) (q (q (w 0x2ec4344113962a 0x16404b857f0177 0x6ec1a083c2824f 0x49c48342ed9c4a) (w 0xa9a18ac18f024f 0x75402c43879a56 0x8d430080b683ab 0x2de0ad8ad1152e)) (q (w 0x45c4dd82f11361 0x1b2454b830b0c02 0x63c05b803915a2 0xe1a05bc12703aa) (w 0xbdc09380b7123a 0x21f406f88a0816f 0x45c091887e831f 0x63c07c8607105e)))))) (q (q (q (q (q (w 0x15fc17e8b6f0432 0xe5c3738c6f0d2e 0x292401c8059019e 0x2dc5688c1709c6) (w 0x200207cc315024e 0x1aa435a83f91a3e 0x45c31989bb1362 0x2b4418a80f90c02)) (q (w 0x138c01c8c171492 0x2de17b8127016e 0x248a07ccacd1d39 0x63e05b805915ea) (w 0x9a454182a51975 0xddc5668b0703ab 0x12411acc6b05f6 0x88c3018d351382))) (q (q (w 0x2fa462989b70452 0x326450a8e9b00f6 0x37c4e88025131e 0x63c2bf88a90322) (w 0x138c27e80530c02 0x27240938059019e 0x8d42224025816e 0x88c5938d350092)) (q (w 0x2fa462986010452 0x22a407389230136 0x2c1474d820103f2 0x1484442898f00f6) (w 0x2724012851f0a4a 0x1640678127016e 0x23da012c4e309fa 0x15b469740599aea)))) (q (q (q (w 0x1a4c350831e8137 0x372c391809a816f 0x17141b985230072 0x180402c8d8711fe) (w 0x49e01280031af2 0x22020c7cd110791 0xce43ea8753037e 0x8d6640829a83f3)) (q (w 0x132c18181f909d5 0x148c01c8a8f0d56 0x18fa14dc0250006 0xe419c86ab143a) (w 0xa6c63980250a46 0x26f40128003151e 0xc2918039151e 0xb2c656429b804a))) (q (q (w 0x2c1423382090b6a 0x8dc014802d0aaa 0x1b642918039078a 0x18044268269050a) (w 0x8d4126829500f6 0x49c01280030536 0x4ec1f68638805b 0xb40be8bfd0262)) (q (w 0x178c14a8447024e 0xa6c0128003046a 0x227c30788a6805b 0x230430788c882fb) (w 0xa54088812b04f2 0x142c2c58a1284f3 0x1c8c27587cb13ca 0x132c0168c7304f2))))) (q (q (q (q (w 0x148c01c86ab0d7e 0xc14d82350bc6 0x3152016c127004a 0xc29180391b7e) (w 0x99a13cc02d004a 0x3e413a824903aa 0x1ec01680cf04f2 0x180414a82350536)) (q (w 0xb609380250006 0x1fd404d87191c89 0xb9c2548a9305ba 0x36dc120824d1676) (w 0x220a0eac6f70b8a 0x13ac14381f919da 0x2a4c327822714a6 0x132c11e809b07c2))) (q (q (w 0xc0c29180390d56 0x371c4c686d50dee 0x1804093802d03aa 0x9400184fd09c6) (w 0x9e407387ac84f3 0x1b8449081d51b8e 0xe427184fd0e46 0x9400186010a46)) (q (w 0x2e8a0eac02d024e 0xd745eb88c90772 0xb9c2bf88a701ce 0x1aac2e286d11676) (w 0xb409380030c02 0x1c8c49d89210dee 0x75401285230072 0x157c091818e84f3)))) (q (q (q (w 0x49404d418f859e 0x34c464409b8aaa 0x63c441809b1832 0x1aac35f84cb047a) (w 0x1bdc4bb802d0c02 0x26340ea893b1242 0x1c8c00182791b8e 0x26e01285230072)) (q (w 0x36ea069c5951a5d 0x1c8c490809b01ce 0x26e01285230072 0x3b0c11587070bc1) (w 0x220c03d898c824b 0x261c03d887c831f 0x13b40fc818f0c12 0xc0c0bd812507e6))) (q (q (w 0x148c01c86ab0996 0x26c01681270c02 0x49601280031b8e 0x5ee4c68609130d) (w 0x2cec17383771a59 0x49c00186010b8a 0x63e012809b005a 0x7a40928a3313b1)) (q (w 0x26345f4888301be 0x18fc370818f1b8e 0x49c016809b0e46 0x148c00186ab0072) (w 0x27da012c4cb004a 0x23e2016c1bf023a 0x143c0b34039804a 0x15c42c081928137))))))) (q (q (q (q (q (q (w 0x49e1d683e0824b 0x33e20c7c25104f5 0x9ea0dfc56d0af6 0x1b6470141d58546) (w 0x15fc44d41f9849a 0x244213cc577047b 0x1dda142c3f107da 0x1efa14dc35306c2)) (q (w 0x1e9c26882a58b22 0x17442042cb8a16 0x5b4088811d0252 0x311c64b81d902ce) (w 0xb7419241298696 0xf840df42f19526 0xc562958c4085ef 0x103c006800f07d5))) (q (q (w 0xccc4aa43398826 0xfdc4034353866e 0x114a1b0c45708aa 0x48c5a043738902) (w 0xe1e25d878a86ef 0x321dcc4d31cad 0x1ef21e4c4870946 0x1b5409344538192)) (q (w 0x8640278266824f 0x121e07887ee8903 0x28321d0c3630741 0xe04016874d150a) (w 0x1e0c158402d81ba 0x33da287c32b02ce 0x1a8c18e455f87e6 0x28d42df45718d2a)))) (q (q (q (w 0x39243c945818656 0x16d60958e350652 0x20643ca89e51b9d 0x18ce35f86e31046) (w 0x263a31cc22305f1 0x219231fc85f00ba 0xf0a345c12b0246 0x37e2383c26f04e2)) (q (w 0xc7418f82390222 0x1c665a584548e1f 0x2bc418786890ab9 0x1d7e4e585fa8abb) (w 0x3ae075868d0ab9 0x375a2aec52b1d5d 0x79c1a647778762 0x1e2e06e82b0869b))) (q (q (w 0x1e9e295852710e9 0x207a3d6c7951cc1 0x199c11c84550902 0x12063548c350cd6) (w 0xb42075c12301d5 0x198c3bb42d186fe 0x5ee6e3817a8cc7 0x231c46d8399196d)) (q (w 0x1c5a333c1231032 0x2f408347778cca 0x1efe32b88da8f7b 0x38d2403c61b05cd) (w 0x15dc01c481f96c2 0x20be4ef89428073 0x12023e1c59d0f85 0x206441087ff0f6e))))) (q (q (q (q (w 0x2674309832b0b7e 0x10842bb8025132a 0x22f4198855c8903 0x226c1a58877019e) (w 0x940e28e7312ca 0x18ac240484d8d7e 0x251c42689150bc6 0x13f44b8899d0e46)) (q (w 0x260430989730072 0x942bb899f132a 0x213e3e181be8903 0x942408897932e) (w 0x49c0df44818aee 0x251c2408127925e 0x15dc4cf899d0e46 0x16d413c4481804a))) (q (q (w 0x1aa2463c0250736 0xe6432b8e351012 0x22f42d08ba30e7e 0x265c36486f7118e) (w 0x1cfa354c577004a 0xe042c5874b0f7e 0xb608e86c3005a 0x1efe32b858b1235)) (q (w 0xb1c45e802d04f1 0x265c21086a9125e 0x944ce89950c22 0x25c43b884f0aee) (w 0x942bb835b128e 0x231e04b88768d53 0x942bb86a90a52 0x275c14d83ca8d53)))) (q (q (q (w 0x374404d866d0f3a 0x8ec09181e91236 0x26e36180eb047e 0x162c48c8e690a21) (w 0x257445e839b0136 0x1b2437b84211332 0x48c2bb8025128e 0x16e45a981088137)) (q (w 0x3e46f68b7b1bba 0x168436f873f18ce 0x1b0c07582390136 0x1b2456889970842) (w 0x2aac28f809710ee 0x944ce857f1136 0xb5c6ec409b8aee 0xd6c04d892f01f3))) (q (q (w 0x265c69c86070b82 0x13f4354891515a2 0x26e0128577132a 0xccc49780f91229) (w 0x251c04b8877065a 0x26c5688d3906b6 0x260427e84810072 0x142204dc0250aee)) (q (w 0x206433389e50b16 0xb4417b40f98246 0x3524704429b86da 0x3e43a9892f0252) (w 0x245419b8dc91046 0x108473788770536 0x267430a884f132e 0xe404d80251302)))))) (q (q (q (q (q (w 0x15dc27e89710d7e 0xb46391899c8253 0x15dc0128129128e 0x26c23980388253) (w 0x15dc0128129133e 0x4a61f98d5a8137 0x7c4158c3a10561 0x38d42f4827901ba)) (q (w 0x1cec3ca85c11332 0x372440c87ff1046 0x251c73788770a56 0x942bb80390e46) (w 0x7c444d42f78d7e 0x24bc1dd8d49117a 0x39bc43b82f706b7 0x15dc01c8723128e))) (q (q (w 0x31449742f7804a 0x39bc27e837f109a 0xe6e01285770072 0xe6c48a82f7112d) (w 0x267463f8723128e 0x15dc4b98025132a 0xbdc60b899e85ef 0xe404d8577004a)) (q (w 0xe6e5b1899e85ef 0x226c06e8ddb0561 0x38d418782990afe 0xcdc4cc82cf0246) (w 0x208c39d87530f2a 0x213c4cb86091b92 0x21dc14d89150a56 0x267416889471cde)))) (q (q (q (w 0x942bb803905ee 0x1ab4304835b0d7e 0x213c43b8915132e 0xb444a38e6f0536) (w 0x9401c82f7133a 0x26c17b839b0aee 0x386a04dc0250aee 0xa4400f429b8732)) (q (w 0xf9c283401f815e 0x2a4c1f040af87ca 0x94c6a042918daa 0x196421383ae8563) (w 0xbde11c831085a3 0xb2a188c0fd090d 0x14143af42cb883a 0x108407c435b8836))) (q (q (w 0x236081808c8737 0x1fba1d0c7ab0edd 0x2afa1d7c06900ea 0x8ac67d43cb8c4e) (w 0x5c00c85d287cb 0x24ec30a892c87cf 0x21f4304888288e7 0x23942f285088903)) (q (w 0x1854453448793ca 0x241f745059132 0x254c304894c8a0f 0x237c1d188b68a23) (w 0x18c631888f08ccf 0x14ac091833102cd 0xcdc06e8df48d53 0x1d7e6658c868e7f))))) (q (q (q (q (w 0x38ea3cec05b1a29 0x17b23d5c42115c6 0xc1e3ff88db060e 0x2cda069c59d01a5) (w 0xb2c284484d858a 0x1a543108e208597 0x2d0c398484f8d3e 0x12ec5da489793ae)) (q (w 0x93436c8276916f 0x8c420985de84ef 0x27943ff87aa91c3 0x2446254866491cb) (w 0x1a4428e82ab0be6 0x1b5438a87170d36 0x166429e85128be7 0x1b6c5cc869b0d23))) (q (q (w 0x10cc31085fa9237 0x257660f86649287 0x175a4b2c1051839 0x30e45818a531a8a) (w 0x14d428945d798de 0xec371496989aa 0x6e40de81668077 0x25b61fc898a837b)) (q (w 0x1c124b8cac109d5 0x1acc07382ef0f0a 0x148440e478586ce 0x39c6dc8c4e903b) (w 0x168457949738d62 0x262e3498ac892ef 0x266e4a487231351 0x21b24d3c11b1be9)))) (q (q (q (w 0x242a4d8c3370656 0x26ee4d8886b0662 0x26f6298852d10e9 0x26724e5c09b1325) (w 0x9448b49ed8c2a 0x165473e49f7922a 0x214c02e8980943b 0x7c635681f09443)) (q (w 0xb5c1bf895b0369 0x256e2168512836b 0x26c2bb87c11325 0x14c4703898e945b) (w 0xf3c5488c4a945f 0x28be2718a2e9463 0xea519c3f919ed 0x260a51ac61500ba))) (q (q (w 0x14c429789ab0a8a 0x1f040624545804a 0x247c05e81b4818b 0x9920daccf107ca) (w 0x1a0410c873f0c02 0x1d3454282ef05d6 0x7d2175c33702ce 0x2cf418e823705be)) (q (w 0x2e1c17589ab0d9e 0x312c51882450222 0xd441c183cf07a6 0x6d448b80c50d72) (w 0x22740ec80df0a8a 0x21e46a483bb192e 0x28b401284e30f82 0x6d601288fa818b))))))))) (q (q (q (q (q (q (q (q (w 0x256a062c0c5145a 0xfba0fac5970a7a 0x7d46a58be31a76 0x1b6c29e84bd085a) (w 0x1f0406242eb8b2e 0x17140c785fe818b 0xe0e59288f6831f 0x64c1ddc53d1bd5)) (q (w 0x85406243cf8af6 0x6d60da88f8818b 0x8563f8802519f1 0x20608680810309) (w 0x1b5c289869f0bfd 0xf9634f851287a7 0x128c2a2c6d31585 0x20400485970b7a))) (q (q (w 0x82c619813d0266 0x15b42bf857b0a82 0x127c00684408103 0x15b42bd81928d03) (w 0x165c0c947c1897e 0x15ec2a0820b0b7a 0x1f04040491f8ada 0x2023e0c91f09c6)) (q (w 0x15dc0df859711ae 0x2063e085410416 0x64c0dfc59711ad 0x15ec151856d0592) (w 0x38dc1bf8b7b07b2 0x39bc2a0820b0102 0x82c2b683cf0103 0x1bec2bf810c8547)))) (q (q (q (w 0x3c2bb82a3160a 0xeec2b6857b0012 0x1a42040c20b0102 0x1ab448a42a38da6) (w 0x14c46fa43cf8d56 0x1f0629886e28d23 0x235e1dd8afd0a35 0x229248fc005029d)) (q (w 0x10e46d948a58c16 0xd9c3c5495b8cbe 0x5ac00a81668f17 0x8fc21480ea802b) (w 0x8340584a2d8d8e 0x28f61d58a469463 0x2d12523c6a30195 0x55a525c231181a))) (q (q (w 0x2ac0ac837b06de 0xd401b85ea82af 0x144a01bc58502d6 0x144a2c2c6970d46) (w 0x35ca2f5c3ed07de 0x944974a4f8a5a 0x2b4447c4a579262 0x2684016823c94b7)) (q (w 0x108430385290e42 0xb65e288770666 0xb445e82c717a9 0x175c5ea402d878a) (w 0x26541e2802d122a 0x96c49b8b02805b 0xb5c6378bef0c5e 0x37445b423d8d9e))))) (q (q (q (q (w 0x226c0ec88531442 0x97c6a480d91462 0x1b9c12b835504ba 0x1c5c1378ded0cca) (w 0x1c3c023858b11c6 0x111c3678bef063e 0x178c5e288770a52 0x95e1d684210c0e)) (q (w 0x1a742e187bf0e25 0xeb411e891504ae 0x111c367802d128e 0x178c5e288770a52) (w 0x10844ca86070b82 0x236c6598508805b 0xb44ce423d93ca 0x95e34e831e805b))) (q (q (w 0x47445e83bf1746 0x21dc367802d0222 0x2e841ec402d978a 0x2f40a8425b840a) (w 0x97e52d899684bb 0xb3c40f402d805a 0x27945068c868c5f 0xd3c3a6874b150a)) (q (w 0x1c3e199852901ba 0x18aa3dfcb0d1d39 0x98c1338a61178e 0x22de04d8916903f) (w 0x16f2506c6c90375 0x16642a24a318a82 0x297632685de94b7 0x1b1411f84250bd9)))) (q (q (q (w 0x299e24f84408bdb 0x27ea518c5991461 0x1ca444549fb8656 0x29be60b87c88e53) (w 0x2f4a538c59916ad 0x53c5338a7b83fa 0x25ea533c5170a26 0xeb438b4a898e46)) (q (w 0x1b4c2208a670952 0x14fc2894a678b32 0x16645448a8d8d9a 0x3aa2544c3ef07da) (w 0x2c3417d4a91898a 0xb3c0f54a9f85ae 0xfb42cc8a8c83d7 0x39dc0a74a8d87de))) (q (q (w 0x1c743f68541199a 0x25ec2cc85130a3a 0x2a2466b86d3151a 0x11bc23a83ed08f6) (w 0xa1c4714a8987de 0x7f434e83dd07b2 0x5440aa8d030766 0x95c73e41558d92)) (q (w 0xf6212bc6c9075a 0x1e62546c3dd1892 0x44413879981be 0x1ac40ec8205041a) (w 0x2a365468716904f 0x20546308ad104a9 0x1e5437a42558d92 0x321c3e487df054e)))))) (q (q (q (q (q (w 0xecc38588b904aa 0x209c54683990762 0x380454b87e30c02 0x11bc23a83ed0f8e) (w 0x132c40781230d8e 0x1b245c187e90a4a 0x20942da801084ab 0x209c3e48c271d4a)) (q (w 0x1494265880f0246 0x340c45c8b830fd2 0x187469b47c78d92 0xe643e38829182e) (w 0xfc412a85c30a32 0x1b243908cd707da 0x26c3f6871d10e6 0x11bc23a8a890fe2))) (q (q (w 0x335c0aa825708f6 0x1fb438e88730e42 0x11d454487f10136 0x55640b847b08de) (w 0x1fb438e8a6f10e5 0x11d454487f10136 0x20e212ac47b08de 0x1466321861107f2)) (q (w 0x19243f0801106a2 0x38c3e4830b1d4a 0x1f8c29484cb104e 0x1b245c187e904aa) (w 0x22e408e871d10e6 0x335c40b81550b42 0x1fc404d87ed0e42 0x11ec23784751512)))) (q (q (q (w 0x209461387c88023 0x1fa426588270022 0x1b243908cd71706 0x22e408e871d10e6) (w 0x26c3f681550b42 0x205c12a87e30a52 0x11bc23a8a890fe2 0x1c74439809708f6)) (q (w 0x2a243f8809b0fda 0x4623d846f08ea 0x21320aac6231591 0x15a400742558766) (w 0x11be2e284390d4a 0x11d66e084d916b1 0x11ee01286b113a9 0xc2230ec09b13a9))) (q (q (w 0x92c131462395be 0x1f1e04d8cbe8c93 0x1052245c48b1591 0x105634286830cee) (w 0x2fba33bc0fd09f5 0x1f8616b8c37008e 0x2aa23f1c71d1359 0x28e45428e2d01ce)) (q (w 0x1dc640187708fd3 0x203e69780090021 0x20562608dc5001e 0x1494265872913c1) (w 0x205e1b389728e53 0x28e44ef828309cd 0x1b0c47242838d6a 0x3a72413c05b00aa))))) (q (q (q (q (w 0x2a2414c2fb13de 0x2a610180b3094a 0x1da2101c2bd1741 0xb7413d42bd8b4a) (w 0x15d434045a5984a 0x1452340c5bd0ad6 0x34da256c4a9095a 0x14cc6e448399146)) (q (w 0x228e2e288f4909b 0x1da245cc4d91a7d 0x102c33b45938b26 0x119c2608aca8817) (w 0x75a33bc40d0fba 0x1a34418476991aa 0x1a143c246878d0e 0x14c419b8687102e))) (q (q (w 0x23561bf84348fbb 0x2396686842d0011 0x250c4128ad9160d 0x212471386d71676) (w 0x315447688430b8a 0x122418248498c02 0x37a2250c5610942 0x2e3438949438cae)) (q (w 0x4f4099882492e7 0x249465588b6904b 0x29be0e585bc93df 0x24944f78a6513ed) (w 0x5240a185ea93df 0x1408341439a42 0x5263de8416820f 0x12c6490860b0961)))) (q (q (q (w 0x248a2f5c60319ed 0x46c51149f794ca 0x12c41534a238222 0x248c48988ed123a) (w 0x154c4fb8917122a 0x12c649185491246 0x12c62588aab1245 0x80e5e482031929)) (q (w 0x247648986151241 0x339c21984a108bd 0x180448e84091086 0x14dc48e484398aa) (w 0x11a422048439086 0x15439644419bc6 0x8b41e5446980b6 0x128c2508544954b))) (q (q (w 0x12863cb85f9116e 0x278a20fc41f0cd1 0x1284258454593e6 0x128c24f85448943) (w 0x102434f8154954f 0x22da0aac54d1bbe 0x1c044f789231092 0x1b4c1b683e08a9b)) (q (w 0xf1e36983c69093 0xcc408d8af70d21 0xf3c0ec88b10d82 0x29ec485886b122a) (w 0x15dc2bf85f90776 0x128429e80c50102 0x1c044f78923116e 0x14721e7c90d0a9a))))))) (q (q (q (q (q (q (w 0xf3a18bc6a3062e 0x27bc49189210e46 0x166446743cf8e02 0x17e60398d7a8a9b) (w 0x107e26784cd083d 0x16f245bc8b714ed 0x51419044a18942 0x12824f7c6db05be)) (q (w 0x1354615859902e6 0x25c4914a778a76 0x2ace2cc84a09563 0x1c7c07e8a990309) (w 0x14ec53b88251562 0x20942bb8924904b 0x14ec26a8c2a904b 0x1b742584825904a))) (q (q (w 0xc162ba830494ef 0x10ea083c00b020d 0x15ac1824ab18dfa 0x147c26a8cd3060b) (w 0x244c29989f6956b 0x2096412886b156a 0x27de2e2861b1675 0xfe43218adb1449)) (q (w 0x75255ac9df1472 0x21da0eac341050e 0x13740a74ab79c0e 0x1b4c2cc8513182a) (w 0xe0e1c181689583 0x2b2e43c80dd1139 0x374489834d108d 0x10fc2538d24869b)))) (q (q (q (w 0x129e60b8908887f 0x30a2423c34119d1 0x30e0618847018e 0xd2467480bd1851) (w 0x1b6406186a5068a 0x2c0a061c2d70b8a 0x9ec11785db0526 0x94606185c504a2)) (q (w 0x1b6412882d70b59 0x176c14982fe8693 0x307c13d4293845e 0x9442fb83490526) (w 0xb5c2e286d90186 0x225470e8c1c8187 0x94c31b42518462 0xd2616b85c50db2))) (q (q (w 0x30c1a482850f91 0x94616b85c504a2 0xa162ee8b4507d5 0x17d412983ed0462) (w 0x94406185c50bee 0x443f743498db2 0xa1614282310b5b 0x8bc14984f50bb9)) (q (w 0xc943858a930d4a 0xa1412988f50092 0x94406182d70b8a 0x2a4a061c3490db2) (w 0x186c48242518ca2 0x136c37c42938186 0x242088a5c8693 0x27bc54444118462))))) (q (q (q (q (w 0x171436c83490822 0x10f406185f105ae 0x241a1a4c2930872 0x30c30d86171b56) (w 0x5421a4c2930692 0x350451483210756 0x23e2208c2d70db2 0x25fa26dc0c30c36)) (q (w 0x137e16b84df14a2 0x241a27ac00311f5 0x180427a861b0c2e 0x136c1a480c30c36) (w 0x1240a083ec8693 0x8c411783b5064a 0xea458643b585ae 0xb5c2088a6d1a82))) (q (q (w 0x185c39189068823 0x23c414980c30c36 0x17c426f861b0822 0xa4e1a486d90186) (w 0x23842b184910011 0x160c1da819c8823 0x15a420782510bbe 0x370423a896108de)) (q (w 0x1a9420883ed028a 0xa4c21e843909aa 0x171436c85f10692 0x260a128c0c305ae) (w 0xc544d587a70a66 0x63e60f818e8527 0x33a458c836f161a 0xd2612882d70db2)))) (q (q (q (w 0x26aa1dac6ff1711 0x2c3456343ed8f8e 0x318c4a944118192 0x307c208446f9c5e) (w 0x94c2ff82d70562 0xac612885c50db2 0x74223ac99b1355 0x3a8a0e8c7230f86)) (q (w 0x137e3e184db8b32 0x2c6a0e8c5e303a2 0x11d40e884f58f86 0x16b405e845283a3) (w 0x33ec1588231045e 0x185c01c81d119e2 0x104201cc0c30c36 0x74636c8c291846))) (q (q (w 0xdbc586837b031d 0x74405e85ad1936 0xb5c36c83490562 0x11bc65f418f84a2) (w 0x30c30b803903a3 0x4042d64039831e 0x9443c40c381e6 0x8cc73540f390ee)) (q (w 0x1bdc080c709091a 0x2a4c4fb864d031f 0xe42e286d9064a 0x12342ef425184a6) (w 0x2a4c4fb81008563 0x193437b80390b8a 0x176c2f78b3e8203 0x201a1a4c64d0b8a)))))) (q (q (q (q (q (w 0xd245298233051a 0xe42e286d90202 0x36dc0c741018c9a 0x171412882dd0202) (w 0x406006864d0072 0x2e1430c85770ab5 0x12409d814d0bf6 0x94c2e286d90202)) (q (w 0x63e2ba855a8203 0x2e14006813b029a 0x171436c85fb0c32 0xeb40e8423384a6) (w 0xd2612982518636 0xc96352870b0649 0x8cc1298b850691 0x26a2119c5ad0202))) (q (q (w 0xbc413d44538fc6 0x186c07281a7044e 0x10dc0c740e58db2 0x205a0c7c00d087a) (w 0x274c45389a90996 0x36640c741a7933a 0xd220c7c5ad0466 0x8cc02481010aa2)) (q (w 0x241a080c18f0b5a 0xc47c42f180b2 0xd26178890711f6 0x366421b843d0202) (w 0x3132080c5ad0466 0x40430d804b044e 0x16b41198049031e 0x267c01289aa8203)))) (q (q (q (w 0x15d4100810c831f 0x3401c81830302 0x16b402480430202 0x10f45ec83488403) (w 0x8ce2d68101086e 0x41a1a4c0e311f1 0x8cc4bf8a470b06 0x40400680390db2)) (q (w 0x392080c2010b5a 0x89c17342018672 0xc9424782dd0bb6 0x186c2e286d901ca) (w 0x40410084e10482 0x34129843d0092 0xb7454140e58b5a 0x10ac1d082428203))) (q (q (w 0x6fe10681be8403 0x8ce0fe837f0749 0xb9a129c0dd1875 0x42173c6990dfe) (w 0xc0411882fb05b6 0xc963698a708023 0x90e1868243061d 0xeb468b85990eed)) (q (w 0x216a1d0c6db1c22 0x15d443943a5866e 0x1aac23d442b8ad6 0xa4e0ad8292887b) (w 0x57223dc2710f41 0xdec31c415d85c6 0xee636383b889c3 0x28c22a8c1051495))))) (q (q (q (q (w 0x1bf450e45638416 0x160e0a58a3c8ad3 0x10422f7c5a7154d 0x1b0c16843a98752) (w 0x10463098a4e85a3 0x1f022f8c6b51465 0x1b5c0a145f58d56 0x15162d385448287)) (q (w 0x8021dac6990769 0x14c41d24201807a 0x66650a8198874b 0xa0a2ffc3290c5d) (w 0x1afc2ae428387f2 0x3ae36180ea8abb 0xc1a309c6ad0e7d 0x1aac34843078d8a))) (q (q (w 0x18be362875e8c2f 0x19da31bc5331469 0xbb41c8463980ea 0x62e0ee818a85db) (w 0x110a1adc50306b5 0x1494688439194ce 0x2be05782ca8a07 0x1eaa01bc605006d)) (q (w 0x18344e142cb8d86 0x1b84001460d9322 0x270c30289b88c9b 0xdec58384808c0b) (w 0x298470c4677978e 0x93413b83a30192 0x18ec4fc896a8747 0x432348c3ad049a)))) (q (q (q (w 0x313a370c4e31d4a 0x239c0be841b1782 0x1b8431c80f718aa 0x60c72581850222) (w 0x9427186bf00f6 0xc30085230996 0x2f8231cc20b0aaa 0x17842608655086a)) (q (w 0x94015802908ce 0x82c0c280030c02 0x12460440298aaa 0x392c01485ad177e) (w 0x82c2aa86010306 0x18e46c48d790b8a 0x4c44e340298006 0x36246bc85c50c02))) (q (q (w 0x2cbc477402b8006 0x3044468817059e 0x306484817f01da 0xb3c40b8bb91119) (w 0x4c401588ef085e 0x1cc03385ad0182 0x193429184cb0052 0x23b46c4820b0aaa)) (q (w 0xc01286391212 0x180400589c68053 0x17642488ac88057 0x10dc2d68e4b08b6) (w 0x17142aa8601004a 0x1ce0018d791b12 0x362401c85c50055 0x3022015c0031af2)))))))) (q (q (q (q (q (q (w 0x1cc01585ad177e 0x18046bc8d890b8a 0x16b2015c5550006 0x124c7258235032e) (w 0xa24015807b160a 0x138c2aa820b0052 0x3a9408440298006 0xdbc414802909c6)) (q (w 0x8d41278aaf11be 0x18042d680690926 0x37c598402b8006 0x714613817d03b2) (w 0x8d41d18c730246 0x10f406b8039951e 0x180429184cb0dba 0x2c014864d0006))) (q (q (w 0x10f401c40738056 0x180429184cb0dba 0x270a01cc64d0006 0x2ccc3eb40c18c12) (w 0x2ce433b824913b2 0x298413d804f04ca 0x2f1c24984e105f2 0x33c05e80390456)) (q (w 0x10f401582db00e6 0x180429184cb0dba 0xe2015c0290006 0xa401580750926) (w 0xe624c82008057 0xc3c039c88b18fa 0x182409182cf1c6a 0x1afc49289d3127e)))) (q (q (q (w 0x148c26580250006 0xe2084c7d90f1e 0xc3c4458c7d0bca 0x248409182cf1c6a) (w 0x1f64084871d1276 0x132c00186bf0f1e 0x38c49240398a46 0x1cdc4a84109910e)) (q (w 0x5f60158029004a 0x27e463e858b11c5 0x148c35f804b0222 0x364456826a8097) (w 0x8d402582bf044e 0x180446886910902 0x1d3401580290006 0x193435f817d0fb2))) (q (q (w 0xe414e404b8a46 0x94015817d0096 0xa601484470c9a 0x148c26587d900e5) (w 0xc3c18689cf0246 0x1afc07182cf0a06 0x148c26586dd087a 0x946b6402b8246)) (q (w 0x1b7401281d10052 0xe606089d28053 0x205a025c34303a5 0x1407240738d0e) (w 0x17146db81f90016 0x2642060c47108da 0x14140d388170c2a 0x18544e940d989c6))))) (q (q (q (q (w 0x1ebc4a9417d9322 0x176432882e70e3e 0x18040be86d10b8a 0x1b74178829502f6) (w 0x65e00180250052 0x21d438f83711289 0x3640cb86150056 0x132c738891d059e)) (q (w 0x5f42f1864d0a46 0x5ec0608473004a 0x180436e82f1052a 0x1234001802909fa) (w 0x1c7410588828057 0x24743b486dd03a2 0x306446980e701be 0x5f427181d10e3a))) (q (q (w 0xa540bd80c1004a 0x180401486dd05e2 0x16842c584fd0006 0x1f646c040d98056) (w 0x309c464829f12a2 0x1b740e8871d06e2 0x18544644197804a 0x8140cb41a79176)) (q (w 0x168406c850503a2 0x304239802b0b16 0x1b74178860109fa 0xa40be817b052a) (w 0x17da015c003004a 0x306368871705ee 0x27f448e8b0d03ad 0x1bf438a839901b3)))) (q (q (q (w 0x30432f86611a5e 0x1e540e8871d01a6 0x138c0958d810fbe 0x1b74178864d0c02) (w 0x5ec36882950b8a 0xc012802902fa 0x12412840c18056 0x1b746db824d03f2)) (q (w 0x3a120cbc5c509fa 0xecc68187170dfa 0x69c2d081d10e3a 0x18040cb84730182) (w 0x1b4414a86dd05e2 0x94014817d02f6 0x139a060c02b0006 0x8e4184878f1472))) (q (q (w 0x281c20d84490bf6 0x180429184cb087a 0x5ec36882950b8a 0x5f438e898d0dba) (w 0x3620cbc003004a 0xe640cb87df0f2a 0x1c5413781a71832 0x138c37e87af1a06)) (q (w 0xa54178864d0c02 0x3042c5817b0da2 0x5f438e86dd03a2 0xc0c00180250052) (w 0x30643118a0681b3 0xecc20d8239034e 0x1c5c6d985f70732 0xc0c06c8d2f0cbe)))))) (q (q (q (q (q (w 0xa542e2864d0c02 0x162c015817b0da2 0x263436e81d10182 0xc012817d0e3a) (w 0x1244b5402b8052 0x11cc6db824d03f2 0x9427e81d10056 0x171436e82f10c02)) (q (w 0xa4001817b052a 0x3061378c1a8057 0x29ec2cd838d0285 0x265206cc44b0a7a) (w 0xbba0a1c9a3004a 0x65e16783290d66 0x25544a3802b1291 0x1acc1b38a0a834f))) (q (q (w 0xcf419d830c838b 0x171430c8a4483f3 0x14b437142018dae 0x16640ca42518d56) (w 0x149459841958da6 0x21d40d181130996 0x244c0ec8c26853f 0x3a9444c8817053e)) (q (w 0x944c886b10996 0xbde0678382853f 0x242219dc48917a5 0xac4d6433d8136) (w 0x152c2a0836f9342 0x58e0b18788885f 0x16f2224c5ef0b79 0x834600445b8912)))) (q (q (q (w 0x24fc1a8886112ae 0x2c241798daf0666 0x1a3439d87b71256 0x1f946d387fd0ff6) (w 0xbce29780e30b82 0x5a2238cbb31b5d 0x11ce02e8daf1642 0x12062658a1f190d)) (q (w 0x139e26585211449 0x221c0918c6f127d 0xb2a1cbc9ad072e 0x23cc10e87d91002) (w 0x48c090816105e6 0x10844be88870212 0xa9c35a86c30b82 0x25c48489cd02ba))) (q (q (w 0x45c4ab815906a2 0x264448489cd18d2 0x29a449f41179372 0x152404b88870246) (w 0x221a08bc1171342 0x45c090c529012e 0x18944c889c313a6 0xe5c30086290c3e)) (q (w 0x221a08bc9ad1212 0x2334632811d178a 0x2c2208bc9ad022e 0xc2c481893f0432) (w 0xfcc6348625167a 0x28e435c80e309da 0x1f7c3ec82a70e76 0x132c4e68c870c16))))) (q (q (q (q (w 0x221c4848a171322 0x45c4d08097094e 0x45e6d889d3135a 0x45c60b81211321) (w 0x45e53289ad1212 0xf7c5d78a830601 0x1a7451b412186d6 0xcfc3474159987a)) (q (w 0x100416980b91972 0xa046ad87650e8a 0x17043f28cf70036 0x2e0422140b993be) (w 0x2594492415d8016 0x22ac21880dd0fda 0x15ac2bc86a302f2 0x33c2ba815d1bbe))) (q (q (w 0x275401589a10a8e 0x2eea0aec9ad022e 0x1fb46678a090462 0x2422118c4091172) (w 0x151c23382818c4e 0x26842b58ea10812 0xb2e08b89d50056 0x24944fd83990e2d)) (q (w 0x23c3a5878d0462 0x117402187d71aa6 0x15ac75082cb009e 0x1b0c2f1840902ba) (w 0xac4d085470246 0x5764d6811713aa 0x181407cc0f90dc5 0x106c0ae8c830463)))) (q (q (q (w 0xcc429586c30bc6 0x5764d6811713aa 0x320c29585e30461 0x45c4ea83310d86) (w 0x26842b58ea08463 0xb2e08b89d50056 0x13c23083f30171 0x206c6fa8cf30c26)) (q (w 0xcc437188230f2a 0xb4c0ec85bc85a7 0x25f44e685791156 0xac4d085470246) (w 0x274c2f482cb145a 0x20643ff89b90b82 0x1b0c641852b0dc6 0x45c4ea86050662))) (w 0x2d38bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,8449455562004655816817),(10,84628054252200188107210757),(15,515044718533180521813973803150),(18,16979255381),(19,1040449724912705683),(20,110509039476821),(21,8120885333),(22,75264044941172009836642377),(23,623991905946860888497117528197),(27,3992214526894900009040233110836279870994194439),(28,1135033558257049705),(29,20106967047813607907177487843408904200),(34,963883583378350223),(37,67102393602643073474748558),(41,74959636293042663672438869),(44,109962438058089),(47,21763099804354644795244548),(48,6715425574331791884309),(57,309517654065484471737440968733),(64,139102650900633),(70,7859182269645496508573),(71,1035950524204638342),(75,2039961),(76,106115020087441),(77,2072663),(78,1135026966891560976),(84,62569032400989367489888392),(85,1376313),(87,3969998171224803875597914686913573309043097604),(91,124807321936022),(92,171559418036464195340501874451304574965174212374362478506680688646),(93,756690509506453525),(95,564565947583143462380099543176),(96,1135012671898640540),(97,99516339626118),(98,16980123831),(100,106115691372716),(101,972894631594926228),(105,14966947952),(106,124824616379946375282081811),(107,69218419579299602711494788),(108,1040449724913033375),(112,8043573137642443882629),(114,571997517196726891597939228804),(117,2109625641027444592700574591664153),(121,1139528367697231896),(124,164716274055689080510250643311503492964377),(128,860288146155643045),(131,810733705035423879),(132,9297969744653746610197),(133,954862087519273109),(135,1071984270166769830),(137,7379400274594278998037),(139,16913473660),(144,564558995521720826828741124244),(146,139102516789416),(147,1139527266909978678),(148,7221260835426814062081243177451524),(154,7084265880767993774144),(155,118761148981408),(161,1139536064413335652),(164,37887379407770423859180202151822680196),(169,963870386419859607),(170,76171514145711771711250580),(171,106115020087353),(172,12282224790),(174,623986464747668443343725453337),(175,125732122559045669837373448),(176,160632553102207862073846506903507935895572),(177,93391585744695292663595016),(183,12886278269),(187,136353267556472),(188,1135026966690889852),(189,126457259958377),(190,1135017065582633065),(195,1031442525657964679),(197,47189743978921096183509524786616369169),(199,1139547059529613432),(200,9150287705672744869909),(201,119860593524904),(202,118761685926023),(203,93091900066591091609247764),(204,9335169481973604876312),(205,1130525566757953671),(208,136354408792184),(211,1117010369560707136),(214,1139545960554815687),(215,564565947324798962360032346260),(216,118761685909664),(217,16712122521),(218,139102583947432),(221,1139545961091547310),(222,693275137234939515924220420116),(223,972895730905129105),(224,7933005268139679883414),(225,389300641935232441916208542080267184160785),(226,93091900048575593386844185),(227,8191327264457945718919),(228,1139545961024364703),(230,118210990170247),(231,12819202207),(232,16913465536),(234,12819341489),(235,70126147101307335890870441),(241,292180448775620523464566497305),(242,93091568025198314727579668),(245,93696104730988573517619222),(247,725166955476254736),(248,36573843357952170841579545),(249,262474421489161483201370275844),(250,1108003719927685321),(252,93696104726487173115076630),(253,15385147559110341443610),(256,1040457422434017446),(257,869295344135151761),(264,93090424349583742872231965),(265,222108194734179),(266,9335034403677772824780),(267,279808000370424893023302664236),(271,1315079681447600132),(272,1315106069726666756),(280,623990693146806141287158702105),(281,139101174407327),(282,126459139006569),(286,8377254210680557868213836144230422),(288,1071983720276615337),(289,6288274921542192701679705044205574),(296,113643491687322916473086008),(297,693273020434118518765669982216),(298,869298093518217361),(299,1121518365959446678),(301,106115624190109),(302,7895918115861831000198),(303,136903425572948),(304,135802303979684),(310,307041168638452088749129244700),(313,102761941677043808547020837),(315,1040435979809628329),(316,16979230748),(317,12483674284),(320,1135035214571577468),(321,126034354072504369630748708),(322,70126147164364877029589126),(324,7969898762884168753285),(328,139102113947820),(329,1117010368754556953),(330,125357748330601),(333,7449862207),(334,138548666638360),(335,272257964590252665254786695377620442693654),(336,1035927981732978822),(337,118211594494150),(338,65804006608978724842772776996427079746),(339,6235476935654773530676),(340,8191178623676855869590),(342,31133566489239492302921753),(344,1062975421309100196),(349,102266461036689),(350,9076784491345179041942),(355,16980041887),(357,1135022018552365143),(360,108203030288100962368938063),(361,41875306806320615847940215716828340249),(368,103366958029716727928602697),(370,12544240880419002884121),(371,1130531065322373289),(372,67963718123630520544414784668303507460),(373,1044953324943122615),(374,609136019647435941129594585244),(376,136352864993385),(378,136904768684215),(379,5679569915818564072930309405089814),(386,117111814258740),(387,8376907544552654404374835960995895),(388,11437260579666835849238),(389,136905708314793),(392,959350843269759088),(394,1117002664724062233),(395,74357129229051205103542439),(397,104465886920854),(401,1107989974220185750),(402,14430150806),(412,1031444175731146949),(413,972895730770641055),(414,11275305047),(419,7859218305040390627481),(420,954855483536252949),(421,139101174309023),(422,46527036780094724604840236670653743125),(423,693273020766173422891324063764),(425,1116998264529788953),(426,14027448510),(429,421991013448925105510827770778019084820530),(432,245448422574926069058715598029328151317532899547348996),(437,869299193835159709),(438,139103590424767),(439,1135024768069632121),(440,106114214764697),(441,812120101089511231571163136008),(442,103915996954781),(443,819741999438700567),(444,139100905914525),(448,693273021577830175329086578713),(449,5679569915818379353270398910382100),(451,812122821762932697843678453767),(452,19275591001400993228085210753146191889),(454,119860794826885),(456,4665489062412840605506578630721670),(461,7646725943237937982812270396629017),(464,7933027799333499977897),(465,8560329687830309019817),(466,84629271867924987003453448),(467,12953575596),(468,1031430430359216309),(471,905316443633033328),(474,1130530513351966886),(476,12617996333166656675859),(477,118211393167520),(480,16711483416),(483,9335178527112857051329),(484,1076480171736342663),(485,8449626716386238996644),(486,1121515616441270326),(487,139101711269940),(489,71939609662750368669941926),(496,139104731390142),(498,9076820523440800456902),(499,107598678076773038303551493),(500,30226798351064124178899015),(501,108311694327940),(502,136353804714104),(503,116008275722372),(504,124804368744580),(514,14315051745353585434628),(517,7969952822025367265413),(520,99136381775375726545518600),(522,37178453918299660875374665),(523,68916741670855888258367620),(524,1026937276964839556),(527,262474421304676026416498253830),(533,136353737719928),(535,1135026413377650809),(538,138554371571901),(541,1126035162209697998),(542,136347294294101),(543,75566940487878873294815366),(544,609136020754375712235035672776),(546,1035945575865442438),(548,999917878962151584),(549,127008291610825),(551,309517048717031858147919454238),(553,138552827387990),(557,122060287877280),(564,14647043593583743614985),(565,15053020595190753755202),(567,16913006713),(568,153824911597242194311795372549936297156616),(569,18777455028960228797934669954281537553),(570,136353804714070),(572,959367338091946117),(573,7121222419309793493125),(574,103366404595866019775832071),(575,1031441426146336915),(576,2353014556271264705351282738774036),(577,85836574302007384460206100),(578,15495751454661412421644),(579,8376895164849698054275101964558358),(581,9298203974172413665476),(585,8449514115399096279176),(586,886472666990899008051553533990),(590,126941269766614630185615374),(592,999917876612956212),(598,1076479072627450006),(600,12080578612),(603,126035128835749417312296977),(621,1139528917050064998),(623,1139537713747066982),(624,869294245831614633),(626,157905641483476941663847652915143331987473),(627,12544240881519320178708),(628,1531272257522401300),(631,136904701575337),(632,106114684543129),(634,139104865804408),(641,11474397279238576349204),(642,900805695502098460),(643,8043730788922128744582),(644,12617996333166656798742),(647,2454389457624683023001919437324308),(648,1035933475532513344),(650,999917878962077846),(652,2535581005433850519493212601819156),(653,118211393167510),(674,1071975473000079558),(678,139103657713870),(680,1044961021927006341),(684,9335079441322038698152),(686,2454458795566247625189201516109844),(687,107601666485343975495229541),(689,118211460210841),(692,14698422455),(696,116011228913830),(704,299612924825390811113144623135),(705,968380035039117471),(706,999917878962077875),(712,13134590742770001485897),(713,1108005919353659542),(722,9076667379610174193814),(724,7969961827575153287318),(726,9798992004),(730,217903743338447538825424248857),(735,13872496536165005320245),(737,137455665397950),(739,693273021061321325871452291079),(747,139104932520117),(756,108203030288100962167349295),(757,107598678099293235598630980),(758,108202919607636518232317959),(759,118761685917903),(760,107598382910852910686052425),(761,999917327528419478),(762,113643491687322916472946713),(764,950370032562618505),(766,8412688192242479177875),(767,287228385538451353318900047892),(770,9298194966416557285481),(774,9298194951023394496617),(777,2454463747326441646688199405412374),(779,2454463747326330979734555761754132),(782,136347764326487),(791,56830784621824533255351299632825557014),(792,92369781784606),(793,20106926453280817346578104861594148886),(794,1040437628942671996),(795,20106967047816327436869298547765444625),(797,1040435979809603753),(798,9224493559618781716649),(799,9150485859658302169097),(804,6752301057431852613767),(809,8191322753158112985223),(810,138554371571884),(814,1648379043718479918),(817,13893116079),(818,131407076245678),(819,70126220802705890685010056),(820,262470492295739760873408970758),(826,11437508280944943357974),(832,69521425955104535510311072),(837,711652309847171095),(839,126035018231867610875183154),(852,84629271876933286239608852),(861,106115154444448),(879,139104932454559),(882,1076464776828543126),(885,32039670540121858879045636),(886,136904567357609),(890,93696104730988573517668377),(893,1139516820744904864),(897,574473094970082798742581878982),(899,864796144030818462),(902,1139516820744765464),(903,255041944922882352690147565590),(907,15973728446),(908,17281748995341499459411999600389832712),(914,9335052400482015543444),(915,103367511418528140332621849),(916,26297272838395678129823769),(917,1022563257273840241868556894227),(918,1787965337157812228),(919,113944505508472530806276116),(920,1823994134176776196),(921,1842008532686258180),(922,7748447747163028619411),(924,3514653),(925,3547445),(926,1139494274313134101),(928,3547409),(929,129660504112334830194294803),(930,1751958533056086060),(931,108202919607636519910301769),(932,7969961813278951940243),(936,3514649),(937,3547417),(938,574473699433001609407595872390),(939,3416349),(940,93091014604860055328292869),(941,689132664120836148),(942,3547421),(944,4990042282019735149658621567631494),(945,3547423),(947,10810269458237556883522),(950,131407076245671),(952,108505150873358752861700110),(953,28317776302989068642133190450579977017154502541316),(954,14352044320389790793794),(956,1842030525603495980),(957,14499618272979467206722),(958,14942340130748496445506),(959,6752310019544418820119),(961,2531609),(962,309521886043722871594081992733),(965,93091900341310668878880793),(966,3383607),(968,7969952817076222886035),(970,3547447),(971,138550545686580),(972,19275591001400993855288022257377656849),(973,1126030763626258622),(974,812120101569158100485778120709),(975,93391917921215851992055840),(977,74957828512123440136380501),(978,262474119257666047147497807878),(980,6896281739058520399835554216198148),(982,15975740603193746694169),(983,1126035161672589484),(986,99438502491269246541676566),(987,3514697),(989,15237560095721782919194),(990,6641530511650326749316),(991,869294245563146388),(993,16980435151),(994,968374537145360519),(995,136352327729239),(998,107598678099293235598630948),(999,3449173),(1001,8818584116408255832198),(1003,84629271876933285769805832),(1006,37783396461458491978260505),(1008,106115154485383),(1011,126458736918671),(1012,8458052033411365059304665398026269),(1013,864771401797632064),(1014,1134987379439861884),(1016,981902380337037398),(1018,9224412492627606724791),(1019,3449189),(1020,3481957),(1023,3383655),(1025,3449191),(1026,3481959),(1028,2941239),(1031,981897982155833478),(1032,972865490711134341),(1033,16711999689),(1034,119860794867913),(1035,309511609325692409056575504413),(1038,15827828880634030923796),(1039,5030607094577097779253734966329480),(1042,968391029953339444),(1043,68623504908040331697814292930874253321),(1045,569517707998579924663146971289),(1046,3416445),(1047,126036604642849102045700197),(1048,309521886043736398337828888605),(1052,609136625549358428175966994583),(1053,1126030763625996460),(1057,7933059317379904643124),(1060,1139536614236217537),(1062,113643491687322915667615769),(1063,1040447525889581191),(1075,1117018059967373385),(1080,1130509071734243476),(1081,1117012568181407864),(1088,66524815999006),(1093,103366404595866019574505497),(1098,8560320698774204096645),(1099,551303959176805587182643363222837224685574),(1105,8560329707622524969126),(1106,812122821726039217393512292420),(1113,299617156656046268773577433113),(1115,963869284424884276),(1116,972894630655205523),(1122,5829873772402676318229),(1123,136903425425432),(1127,1139537164461859022),(1130,1067465274826399925),(1131,693311409400474558684775784468),(1132,127006546518191),(1133,1022571721747150195846537592854),(1134,127008022716569),(1135,8560158547195238596744),(1138,981902929958609095),(1140,1117003217701371920),(1141,9150490364358582894712),(1145,1032472521277227706945060118553),(1153,1112516666678870180),(1159,7969898751338826875015),(1160,131407076188334),(1164,9335052405979573805214),(1165,968384434092384439),(1166,900818889641631796),(1167,6715326495144419672197),(1172,7969898763983680381063),(1179,9076667382909313130665),(1180,9297920205609078169724),(1185,12751986799),(1197,1044962122311327951),(1198,9076874571033704063154),(1199,2454463747326441678224943078383636),(1201,1031423831812767891),(1202,1031441424804364421),(1203,100617260728470),(1204,1108007568553976006),(1205,106115154362518),(1206,2535581006341135292618279110483997),(1207,905324141154082951),(1208,6896781871367863517011579679186964),(1209,75566940393297781481275536),(1211,12953313437),(1213,1116972980930379896),(1221,9298271529816292950212),(1235,164716274055689075975598083999846201761812),(1240,819738703185780789),(1241,6752323566078972657687),(1245,819754098429468729),(1246,900803496478711893),(1253,139102583947348),(1259,14942159953224739758086),(1261,136904499298328),(1262,8781695141206782714022),(1263,3416421),(1264,11363577188362450542617),(1265,972895731106570438),(1266,3383639),(1267,2810185),(1268,2393542236369772647757286555721750),(1269,30225580658762184805892100),(1270,954829648503144521),(1271,118209782268051),(1272,1121531562515169449),(1273,15973728467),(1274,960734561463297070718536327172),(1277,93696215663658443332821014),(1279,972885831676248197),(1280,999917878962176150),(1281,972895731106177177),(1282,118761685434515),(1283,103366367693365725098336287),(1284,7969952822025367494789),(1286,1139547610358988974),(1287,1134995625105424414),(1288,136347831435329),(1289,1139537714216829030),(1290,119305065267224),(1292,31133566493744192247373846),(1293,1116981226327506974),(1296,7822320286348798533641),(1297,534844501806385250356085071895),(1299,1121518367704359071),(1301,2941271),(1302,257522661258232974810745610247),(1303,1117002664724045849),(1308,3416405),(1309,762659319474357768217977626628),(1311,8707894651363880632489),(1312,11363739315200122454036),(1313,2352908082848419961259257281806348),(1315,972894631259168916),(1316,9187509989583680348329),(1318,2352969988615760613352108355387404),(1321,16980476092),(1322,684608721716158485),(1323,1139528367697477686),(1324,118210990096519),(1325,16980492503),(1327,9261116804849248575636),(1328,106115355779241),(1329,262470492037476332793191841836),(1330,2040023),(1332,16711876791),(1333,103366241001619),(1334,117110606307475),(1335,8191327260608581329047),(1337,3088693),(1338,104465887019158),(1339,16711581748),(1340,106113543618702),(1342,1107989974219931795),(1343,810733705034899477),(1344,8560262140434176327816),(1346,3416373),(1347,84931318742799567664070676),(1349,2924885),(1350,1130525565214245024),(1352,7969898772232433639569),(1353,12819292332),(1354,3514709),(1355,2040040),(1356,810736453880905780),(1357,963858841211682880),(1358,1117011467796996216),(1359,869295345544577172),(1360,1031424932129874068),(1361,118761685426323),(1362,8449626716386238996613),(1364,102762974708232081482604564),(1365,2040024),(1366,118761215746201),(1368,1108011967070298318),(1369,972895729092919348),(1370,69288544868725441439903952752473612308),(1371,9150539907249797234761),(1372,139101106339868),(1373,3121509),(1374,7969714102104837128325),(1375,8560320698775009566884),(1376,65289927250954462923260038),(1377,139104731644126),(1378,9224480048822248685746),(1380,9298203974172413624516),(1381,7895909108658213396501),(1382,139100905971886),(1383,100617461989524),(1384,16711999657),(1385,103064763441275221303656456),(1389,107598678076773038304157764),(1390,136902083084312),(1392,1022576255735541137062188507191),(1393,12618036865012607426579),(1394,8412616123095850721344),(1399,16845750444),(1400,1785067471473744751977227037753366),(1403,810733700538114069),(1404,1026930674592751688),(1407,8412616117598292582454),(1409,103366375415972),(1413,138551351017593),(1414,106115557138606),(1416,8560320698774472466596),(1417,2924873),(1419,287233222164179615407499583508),(1420,99517749108884),(1422,93090424309049696622772249),(1423,3481929),(1430,70126147164367078200475797),(1431,106115154460822),(1432,2352977417163207181164394720706580),(1436,869295345141883030),(1438,136904567087273),(1442,8560320698775009263749),(1443,103367511405016790554009622),(1444,7674638256168252850185),(1446,7379409246058533036055),(1447,9224480046622218576019),(1450,106115691421877),(1454,14020088509751603388476),(1459,972895731307806868),(1462,869299193835159697),(1464,102763306745121808962527257),(1465,136903761657940),(1467,106115489857681),(1471,812122821762932697843678453768),(1473,16712122581),(1475,963857191877664901),(1476,8523413684433733386406),(1477,106115624181920),(1479,16711852215),(1482,9150553435095270719608),(1484,137453383458999),(1486,292188911588502819581324345364),(1487,869298644079460476),(1490,2352977417163207073074155171774472),(1494,19608222563471558921442954922405707798),(1495,1026924081684324520),(1496,106114684666013),(1498,17281748995341499459303909360840900616),(1499,74960337616136971368841336),(1500,13825712275),(1501,116010624778388),(1502,959366238378991749),(1503,972869339471618183),(1505,35062649189963331958652948),(1506,16711606425),(1507,1031430430090764457),(1508,869295345208918173),(1509,114852565098911132782813244),(1510,141574247927619700844751997859378682314760),(1514,1135023667215736916),(1518,106115624206489),(1519,106115489849489),(1521,999917878961954963),(1523,1004422026868801712),(1526,3088695),(1527,106115154460838),(1529,138552693170293),(1530,105014636109975),(1532,1035945576267300947),(1533,963880278937100359),(1535,9076843046387410083975),(1537,1139516820744831124),(1538,7969952822025031950489),(1539,124807187701924),(1541,812122821762932697843544236040),(1542,124806717800596),(1543,968391031027835033),(1544,9335183005420965167254),(1545,30830043577577798159613956),(1546,118761685827734),(1547,16711753897),(1548,819742001116930071),(1550,1031423832416747653),(1553,1107986125795221654),(1555,106115020169376),(1557,118761685926038),(1558,963870386419851397),(1559,869295345141809302),(1563,106115154485398),(1564,139100905988277),(1569,954848893111279751),(1570,1121500773102297223),(1575,12544182333624451244061),(1579,954862087519248519),(1580,9150620954450769551431),(1581,673463562728653939856134774792),(1585,16912425025),(1586,9297978755151536250903),(1588,9298185943824139460677),(1590,968391031363379333),(1592,12544348968460132958228),(1594,8412616104406569263134),(1595,1044962120431952038),(1596,8412670170691841892436),(1597,1135032458745421929),(1601,138553766912117),(1602,125356406153333),(1603,103366958002694580072947734),(1604,881448370989392170525762625604),(1607,1130525565012910257),(1608,1108007567077146783),(1609,14429986975),(1613,103366241173637),(1616,217903139096903152449704067080),(1617,1032498818955718821412428488772),(1618,103366958029716727928528918),(1619,1139546510713127093),(1622,139104731513022),(1623,106115355779217),(1624,16980304062),(1626,7932901679850289528979),(1630,139103120842942),(1632,106115690315806),(1634,1116998823278739486),(1635,9150589481488167305336),(1636,19275591001394948599104235046479011860),(1638,139102650900639),(1639,959376134184804486),(1640,65289669037080275546341511),(1641,972895731106570441),(1642,959372833770864776),(1644,117659958976631),(1645,711654505246302225),(1646,869283249304879120),(1647,767558489956262898957153460249),(1648,107599010140684363347304516),(1649,98964167204916),(1651,1040453574143418569),(1652,103366375415956),(1653,136353804632183),(1655,869298644079050780),(1657,20106967047813607907177487843408920584),(1658,76171551115762211568451614),(1664,108312969494662),(1665,137455463833759),(1666,76170185763930494244798588),(1667,9076798002144061317270),(1669,767558489734897463723427094553),(1671,887312492832915590),(1673,7708197100478817945883887129821220),(1676,100617461145637),(1677,4990022473165680938130737479221394),(1678,9076870068535266361542),(1680,8523395679932774531204),(1681,7895918079571503816727),(1684,138000857333908),(1687,119860593524848),(1688,7969952816526467080339),(1689,118210789040281),(1692,15436906723),(1693,8560262142083443769477),(1694,767580554918506202195061628953),(1696,1040435979809603750),(1697,999917878961823879),(1698,16980222140),(1699,693273020434118520415205924886),(1700,106115154387101),(1701,8191327264457543311495),(1702,118211661054084),(1703,959366238379032733),(1704,102763306749625409193877529),(1705,591805464962424588981524570308),(1709,7221260810945623479514783197593604),(1711,999917878961578119),(1713,16711868569),(1714,999917878425231520),(1715,972891332455694495),(1717,16711999704),(1719,869299743590973588),(1724,125355600846953),(1726,108203214796074095909396553),(1727,12544321962255732875284),(1729,972865490711117959),(1730,105563317805080),(1732,126455112474729),(1733,106115490046112),(1735,11275280449),(1740,16711999717),(1742,869298094659051665),(1744,139104932839614),(1749,138549740380273),(1750,812122821762932697843678519313),(1751,812122821762932697843544301585),(1752,2040021),(1754,136905708339413),(1755,1040457421293019305),(1761,19275591001394948599104234496588980244),(1762,119860794826887),(1764,113643491687322916674248729),(1765,1044962122311262409),(1770,1139472281932865557),(1771,15973605566),(1775,8449581680390569533588),(1776,69218973103236599478550661),(1777,120411020517574),(1780,15973466271),(1782,16040902799),(1783,9261373516625682489504),(1786,20106967047813607907177487843408920596),(1787,762606126184779812882075762717),(1791,954873083440341017),(1792,2040009),(1794,1139548159980568748),(1795,1117009261793714201),(1796,7822122094977765023765),(1798,954848886466486293),(1799,103367511432038389324652566),(1802,88521222651934),(1806,70126147164364328548991125),(1807,124825944802264998271008806),(1818,11437373172956055117849),(1820,959372833770766469),(1822,959377234501771397),(1827,963883583378350217),(1829,972865490711109768),(1831,693273020434019437374509031432),(1832,139101643276316),(1833,1022566885453503851782761398297),(1834,14020088509751603191837),(1836,16711999701),(1839,11400542747849010683929),(1843,139101174309024),(1846,16979419164),(1851,139103120662711),(1852,9335079444064575684662),(1854,137453853221047),(1859,9335092954871377789040),(1861,138554371514557),(1862,9298199470571309834436),(1863,74659729681894429093699748),(1864,8486371569251938271392),(1865,869295345544437908),(1872,1135026966892191868),(1874,12953395357),(1875,1040437629077069993),(1877,623991905946996016830192525476),(1882,139104731250847),(1883,88520954216476),(1889,1031427681043259561),(1892,1126035161672704199),(1893,9224480048821309071494),(1896,702645112270397461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc23086450abd 0x1d4c6798015009e 0x1b8c40d89df1046 0x1f5a179c6c30a56) (w 0x19140f980170036 0x1d4c2e085d10b9a 0x1b8c40d89df1046 0x6e19886c30a56)) (q (w 0x21840f385791155 0xbcc00d83f31522 0xac4d08547139a 0x13441dc82cb0462) (w 0x20644f281230a16 0x14ac2f186050dc6 0x242419886c31906 0x45c4ea82d30b16))) (q (q (w 0x117a00dc9d31372 0x10242b58ea10502 0x26842a3815d0036 0x26b408b89d50056) (w 0x2f1c53082648037 0x8ac492415d8456 0xd6a118c6ad1906 0x270c368861b0b8a)) (q (w 0x321c19e809b1906 0x19ec353850b0a1a 0x48c19886c10cfa 0x34c43a4836e8503) (w 0x10bc03d81731272 0x6141058b0a82e7 0x2752165c42f01f6 0x9aa169c1170056)))) (q (q (q (w 0x4b45d642f3845a 0xb2219fc6c70852 0xf6414389731bde 0x742164c3ad07ba) (w 0x10bc698893919aa 0xd6e4ea82d31342 0x26841ad834703a1 0x2c0a1adc11705a6)) (q (w 0x4cc3f6436f973e 0x3b244f14397827a 0x82c0608a5f0da6 0x3061ad89ad0b2e) (w 0x3040bf81730309 0x13542cb81c71a1e 0x24241ad89ad181e 0x27542ba81790af2))) (q (q (w 0x3fc08b854b0ad6 0x24e416587ec8183 0x6ac2b3819c82e7 0x1cd43a48a010686) (w 0x26b450181730266 0xc0406089a105a6 0xb4c4d685411776 0x30aa0b9c0c11342)) (q (w 0xe5c3f684dd0a82 0xb4c4d681730452 0x6020b9c0c11342 0x5cc09e80650a82) (w 0x3044d082d3135a 0x5cc6b189d482e7 0x3044d082d3135a 0xb4c6b189ac82e7))))) (q (q (q (q (w 0x27520bcc0c11342 0x82c4ab817918c6 0x1334267866882f3 0x5e42a08182833b) (w 0x3ec07783971272 0x268416989ad02e6 0x67427540c18182 0x150c487417389d2)) (q (w 0x4cc5024179827a 0x304484419d8a82 0x1fb401f86488357 0x2afc4d042cb9672) (w 0x11921a1c6ab0462 0x2aec3e6435b8862 0x10061fc84e8872f 0x486102837d0241))) (q (q (w 0x1152217c24d0ccd 0x20343bd846906e6 0x12821b9c65d1016 0x1dd420244439532) (w 0x117638e84b0880b 0x1e344f28b470619 0x117449044698d8e 0x29dc671892288bb)) (q (w 0x129e391890c8943 0x12c613d8aef0fe9 0xbca291c825122d 0x47428442f380ea) (w 0x3a9410182c88abf 0x1a7421683a08407 0x1e5a164cb991236 0x243453b8923018a)))) (q (q (q (w 0xac48b43a18942 0x248c2a58541122a 0x16c22b44a194ee 0x14ac291891488af) (w 0x148e53b89230a62 0x223c0fa87530699 0x83418288231bea 0x1b8c51181d9040a)) (q (w 0x210c29a8ab309aa 0xcc436084fd0da6 0xe844858a771246 0x22c21a6c4e30a46) (w 0x47c2e345238236 0xac18289148acf 0x110c559859d122e 0x26ec1978a990942))) (q (q (w 0xe844858a771246 0x1740f08cf2860b 0x29dc45b89228887 0x11dc55844a19242) (w 0x245453f86168b8f 0x22c4642834d03b6 0x20466683c710d6 0xc141d0890b0d82)) (q (w 0x247437b84a10b32 0x248c22e8925079e 0x2484253888f14ee 0x24942bf8a771246) (w 0x148c435430588ba 0xf3e55984a0869b 0x11744928ccd094d 0x1504435811b1162)))))) (q (q (q (q (q (w 0x24841d0890b079e 0x29dc49184a1060a 0x2a640fe834c879f 0x1c8c1d0890b121a) (w 0x248453b8923079e 0x399c47d4305860a 0x4dc10a434d935a 0xd3209bc57b0ada)) (q (w 0x1b744d484750e3a 0xd365868304842b 0x269436885b11959 0x14c406f8df50c12) (w 0x7642bb89930d56 0x15dc4c943a1842a 0x185c30789a2879f 0xe844c9836d01be))) (q (q (w 0x3364198811b0aee 0x21e444e88bf1262 0x2a6c10281fd018a 0xf1410a81d91352) (w 0xbba1d0c453042b 0x114e167835d0f3e 0x11762b6857b0fe1 0x11d636e83a108e9)) (q (w 0xb2a1bfc37f0609 0x2a8423c836f01ea 0x1c5a165cbc714c2 0xe6417c8b9f0556) (w 0xc3c184858b059a 0x206409182391ca6 0x270a184c8230f2a 0x189c30d89910736)))) (q (q (q (w 0x14ac35f830902ba 0x8ac06088870662 0x14ac35f83310dc6 0xc2604d80c1110e) (w 0x1043f680f512c5 0x18042a8815d04d6 0x8ac5e38a610612 0x29b468243098136)) (q (w 0x21821b7cb0d0f7e 0x13c03c8cf303ce 0x6a23cc62111be 0x26c060888709fa) (w 0x129e16b8bee8943 0x26c4e184a1127e 0x115433585e68943 0x222c3ed8b1f100a))) (q (q (w 0x207c4e9893f009e 0x19ec64182310596 0x14ac35f86dd0cf2 0x108430680c1110e) (w 0x26c4e184a11322 0xc24165893e8463 0xdca165c09b0456 0x1e74268872d054a)) (q (w 0x14242868ae30936 0x277c4f288db0f6e 0x8ec40d88191042 0xcc451680eb0dc6) (w 0x26e4253893f0246 0x183421082310596 0x1afc4e184a11322 0x221c295897d139a))))) (q (q (q (q (w 0x572060c09b0182 0x31ec37142318c36 0xf2c4c842a59906 0x8ac1658c070502) (w 0x1e344f28821054a 0x79c354874b0ea2 0x1efc12a80cf10c2 0xcc429586bf161a)) (q (w 0x23445581ab110e 0x8c4060408d8136 0x93c124836e8463 0x2bc421089c30493) (w 0x19f433d82310472 0xcc4091852b0596 0x95604d81ab110e 0x2362ae808d1199))) (q (q (w 0x320c0d588870662 0x40c45580cf18f6 0x22aa140c09b0f7e 0x1efc0678103011a) (w 0x9241188c7b1906 0x221c753893f0662 0x1f5a046c09b0356 0x11e406d899100b6)) (q (w 0x540ec83d519de 0xee41cc803d1826 0x1afc31985091ca6 0x48c2f1852b12fa) (w 0x27940d588870662 0x12ac31080448613 0x1c6c15982e7076a 0x162c36883b10cc2)))) (q (q (q (w 0x9d414b82b90612 0x20643a9808d04de 0x24fc19882a51046 0x8c46418c7b1d4e) (w 0x14ac35f84fd0492 0x11604d81ab110e 0x3ac210801b1321 0x270c29584fd18f6)) (q (w 0x6ac44383310472 0x6e02280c10136 0xbcc06b80f507e1 0x9544c886270686) (w 0xae4123801b0596 0x6e02280c10136 0x10412a84931321 0x26c00d836f0502))) (q (q (w 0xdba00dc0450182 0x6c49f82450496 0x6e04d80450182 0x1e3441086750dc5) (w 0x116360874b0ea2 0x1b44046c6fd0e29 0x301c59683008183 0x9261a2827a8463)) (q (w 0x95635c85031c69 0xc12140c5a7198d 0x3a4c768429790e2 0xb4c4d042a5819e) (w 0x359469742b3935a 0x15f42b782cb81a6 0xbce2d185c685cf 0xc2643a8c1710d1))))))) (q (q (q (q (q (q (w 0xd0e4c68c171209 0x15b41dd857b1a5d 0x235c11a8044868b 0x32c42a683c70732) (w 0xcac1b7c6f70b32 0x26a466688c90236 0x15dc4ce43738136 0xdce6ea83730a62)) (q (w 0xbcc2ba8cd31a5d 0x26a44ce86d309aa 0xed628f852b0a62 0xa8c179857511c9) (w 0xb9a1dcc4d50da6 0x28fa1e3c53d040a 0x13a421d83f30d32 0x132454a823503ea))) (q (q (w 0x205c3c4895f0c82 0x229c3c583670fba 0x26740718599078e 0xcac36086d30772) (w 0xed41b989d3059e 0x16f4262885c8773 0x7640f3858b0797 0x1e044af850f090e)) (q (w 0x1b0406e878b06ce 0xf5609182cf0656 0xf541f8c579114d 0x26a4014899d0a8e) (w 0xdcc4e983b50772 0x27444c689bf120a 0x136c4d443738686 0xed62f1809b0f86)))) (q (q (q (w 0x267430b82011af1 0x3740ed884f1a86 0x23245608ce70222 0x14f41518c15114e) (w 0x10cc1e380d90b32 0x56c19586c10606 0x7640f383ca8403 0x1e2c3c487511a8e)) (q (w 0x151c1958579114e 0xee42ba80d28773 0x48c295802b133a 0xed44e982011352) (w 0xdcc4c6834313a2 0x26a4014899c8403 0x9b21b9c53d0a8e 0xc3c18681f90532))) (q (q (w 0x9b6369859283f3 0x1b4c26082f31a5d 0xa66219842d0ac6 0xed62ba856b0595) (w 0x26a41dcc029133a 0x15541058299078f 0xa46f189a88533 0x220c2aa856b133a)) (q (w 0x158c26082ca8797 0x155410580291352 0xf5644182990796 0xf544ce85750595) (w 0x82c2aa82990796 0xd0c4e882011106 0x5e42d64201931a 0x16b214cc2890e92))))) (q (q (q (q (w 0x1d6c1a387911b06 0xa644d48029133a 0xc1410585550512 0x27441dc898c8513) (w 0xeec69742998686 0x362406b82348597 0x44446481db0c2e 0x229c76880cd196a)) (q (w 0x220c225856f0aca 0xb2c26e82db000e 0xcc41da899d0d82 0x13040d840cd9106) (w 0x33405e8c2a81af 0x1622066c4dd01ae 0x1b4c19d80d905e6 0x3404011846081b3))) (q (q (w 0x34bc2c284bd05fe 0x15f42b785ad11ca 0x166c06c837d0186 0x3342d68c6d068a) (w 0x146c13680088047 0x16b4011814f01ae 0xc0c14c89a9019a 0x26341008289060a)) (q (w 0x652004c34313a2 0x14c47688b310992 0x76c08d86a70662 0x652011c883114e) (w 0xb9c011899d09aa 0xd140e689d31192 0x80400483c70512 0x261a189d1131a)))) (q (q (q (w 0x34c3d784f31631 0x1a5434d86a30aea 0x34e3df8904819b 0x16b4300843108bd) (w 0x33c07a84f90aba 0x198c66989a901a6 0x15ac4e98d2f0d4e 0x81445385770b76)) (q (w 0x15d450481fd1192 0x220c1988305019a 0x8e40ae40cd8512 0x10cc68582351b12) (w 0x8c6388ac10d1a 0x232419886c10606 0x26a476888830a62 0xdba011c6010052))) (q (q (w 0x137a069c11b0662 0x8c4e980d30bc6 0x1d343a58a390f1a 0x3b444d4861702ce) (w 0x3344ce85310052 0x8140fe88c90236 0xc14360800903b2 0x80414488830662)) (q (w 0xdcc1a189d1131a 0x264c6834313a2 0xc12011cd0f16cd 0x137441540298fc2) (w 0x20442d682df004e 0x4fc2a181790382 0x35e41d18234804f 0xc440bf40cd8c02)))))) (q (q (q (q (q (w 0xa069c54f1252 0x2ef4249899d019a 0x16b2001c2d7075e 0x29d2066c14d028a) (w 0xc6c12585ad05be 0x1dac09440d7875a 0xdc00a89d71172 0x7c40ed855d060a)) (q (w 0x277c3ff8579114e 0x208c40d88190ea6 0x26d411a85c10dc6 0x2f431d8ddf137e) (w 0x1a9c4ba82df018e 0x26742a386bf13a6 0x26a429583ad0056 0x35c08880c50592))) (q (q (w 0x1dac6ad4015920a 0x275c2e089df006f 0x15744df881b01b6 0x180431086e303e2) (w 0x15ac1f98dc508ca 0x25d46ef84fb136a 0x151c29586bf120a 0xfc4018802b133a)) (q (w 0x8d2063c02b133a 0x1ef42ae82770926 0x31c0678d49114e 0xebc12580490ae2) (w 0x274c35380150b5a 0xb244d483ad02b6 0x5648280d7018a 0x23240a381410b59)))) (q (q (q (w 0x5648280d7002a 0xac4ce85470769 0x7f40a589a9018f 0x31e0fe80c681af) (w 0x1b6c2cd8d070b05 0x35c06389a90a7a 0x35e310842e818f 0x2a94453823503e1)) (q (w 0x267418280b70af2 0x2e1c0158003075a 0x232406b82c91352 0x540038075018e) (w 0x24ec4e8815b120a 0x38f409885ac802b 0x26a4015899d01a6 0x2de105896f004e))) (q (q (w 0x24da063c7e10b59 0x26740638a6d0daa 0x26a2063c9d10056 0x31e06380d38592) (w 0x31c003800301a5 0x540558337060a 0x2449d80b71106 0xe1a189d1131a)) (q (w 0x262cb89690b11 0x5644385311341 0x11b423b842d0011 0xc1457b8e088013) (w 0x1afc35e89a4816f 0x34e071872e818f 0x35e44e802b1135 0x366020803f0635))))) (q (q (q (q (w 0x26b4159801b1211 0x4a60d588868037 0x24c20a3c09b0429 0x2f1443b414f8136) (w 0x5e62ca80c082bb 0x13b2016c02d1301 0x1adc0308aff0a5e 0x2b6c4968933060a)) (q (w 0x24cc18286b715fe 0x197c21c854480c3 0x6c656888ee8357 0x80a0e0cad10781) (w 0x1b2c47881cd840a 0x80656881b10e42 0x20d42e98d190e09 0xb943e88a950ff2))) (q (q (w 0x23e46ff83f9082a 0x18445c186af11ee 0x23f444688f70c86 0x6c46cc86cb1026) (w 0x6c610081c115a2 0x23f447c851911ed 0x2dc44683671026 0x8040d883051cb2)) (q (w 0x6c65688d990382 0x80644d80251139 0x26c10aca6511f5 0x6c656881b1022e) (w 0x8d606f81e91941 0x6c656881b11209 0x264a136cad11209 0x14941c4402d805a)))) (q (q (q (w 0x1ac4357899484ef 0xa6639081168513 0xb2616d80f505fd 0x1adc32183671a25) (w 0xc3c22782ee8597 0x1b1c3c987891c6a 0xb9e35982cf0246 0x4b609684230a11)) (q (w 0x118c08783c908c9 0x190c20a88308623 0x4f42d6433b8c22 0xd1e32f8dd6868b) (w 0xc121a2c3451a41 0x4cc69040238046 0x4e42d44345868a 0x2ddc5aa8b6c86df))) (q (q (w 0xbee17d830486e7 0xe2647b83f911f1 0x348a1c6c38d1a75 0x371428343a38246) (w 0xc421d7c4c1097a 0x203a188c03f008e 0x2ee42b7800d801a 0x3c00643b58afa)) (q (w 0x3e41c8514801b 0xee6482861111f9 0x2522007c3e5001d 0x26721e0c947004a) (w 0x264c04d83c797aa 0x2b0a1e4cd6b0a7e 0x23ea1e5c65f0b4e 0xf565688d6b0a7e)))))))) (q (q (q (q (q (q (q (w 0xf54012816f022d 0x35ac2a48ad10792 0x366456888fc8793 0x3674239884487cb) (w 0xdf40908baf019e 0x147c1fc8905111a 0x1b2c37386010156 0x35ac6cc8ad107ca)) (q (w 0x70409183050792 0x154c56888f70362 0x35ac2a488f91ad6 0x2dcc6b5412195a2) (w 0x26445743e595a2 0x1f540ed87530706 0x132c06f8d511662 0x6c4091812107ca))) (q (q (w 0x2ac2a9851f0382 0x2b442ac81170512 0x152418283c91b32 0x299456888fb1ad6) (w 0x4862b0800c8133 0x2b4447d43839a8a 0x161c00643c98136 0x14fc1e443e58ae6)) (q (w 0x28840b543c99ad6 0x23e439488fa87e3 0x108e5688908882b 0x17466e81ef1111) (w 0x7640b3816d0236 0x1e0c0cb41ef878a 0x260221cc32902ce 0x13bc6da851f053e)))) (q (q (q (w 0xb3c0ad86cb0c3e 0x48c40980990652 0x23dc0d881c107aa 0xa7e3908813128a) (w 0xb9c71a81bd1c1d 0x20743c7874d0fb2 0x23e447e8901156a 0x1acc09186c70652)) (q (w 0x1c841dc83490a52 0xf540e081b11b32 0x26672c829f0132 0xd9c0d8c1db0871) (w 0xb8c05b889b117a 0x108c5688098816f 0x17fa04cc26d0792 0x9414c41c18732))) (q (q (w 0x260c4c08629131a 0x18a43648a651706 0x29bc256426d952e 0x16642a68a5b0bde) (w 0x10ec2368588853f 0x2f9c73e43498b8e 0xca431e892d075a 0x2be441880730dde)) (q (w 0x132c01282a7022e 0x147c29f8a151306 0x3a944c088991556 0x262413689451706) (w 0x2a5c30086290c4a 0x1ce04c86dd0d92 0x9b60068dc506b5 0x30bc153cb8b0b49))))) (q (q (q (q (w 0x23bc08886cf0756 0x171a1adcb171786 0xdf418243b98da6 0x1e243a289f486fb) (w 0x207411d838907f6 0xd5c1b28af10902 0x132c16986b101c6 0x2ac47c81b5082a)) (q (w 0x48c16784471202 0xc121abc8fb0842 0x2ec1ad436586e6 0x21a448486b112ee) (w 0x23fc0fe8097004a 0x36c447c435b8132 0x9da10ac21506b6 0x64a13bc4cb01be))) (q (q (w 0x359c2de8489144e 0x85447b81fd0aa6 0xbdc6b742158b42 0xd5c182836b06e6) (w 0x2234102820311de 0x1f643a98a3916e2 0x1084265850d0fbe 0x21a447d811d0d86)) (q (w 0x1ba428f85570a7e 0x26447f80ab11ee 0x36c447c8215115e 0x6d2101ce010d92) (w 0x36c4101890914ca 0x8bc1bd82f8836b 0x1cc43b58a3a8407 0x17a44048d0a842b)))) (q (q (q (w 0x3382117c6c50476 0x35f40b942f78c06 0x6b44f143578d12 0x4940d6c6d30b4e) (w 0x49604d88fb09aa 0x13ea1adcc9b0609 0x3146d5436b8d36 0x241c2bf8daa86e7)) (q (w 0x32c46d54389836a 0xcf21e4c1b5120e 0xf241eac8fb0e3a 0x36aa1e4c1b5120e) (w 0x10560da89070aee 0x21a405d851f1b85 0x23ec2cc85630b7a 0x105447c802b0d56))) (q (q (w 0xecc1d688af11de 0x241c05583c90732 0xf261c4888d036a 0x17bc0c9856d1b55) (w 0x23ec1e485b70912 0x64e0da89070056 0x23ba1e4c6c1134d 0x2ac0ed83c906e6)) (q (w 0xe2444681b5120e 0x241c29a83d486e7 0xf560c988f9036a 0xf54092c1251b55) (w 0x6d4483819311f2 0x10cc48d800e8327 0x18041788d890a7a 0x23ec2cc86d306e6)))))) (q (q (q (q (q (w 0xac35580bb0a62 0x18c41c481b5120e 0x64c1058869078a 0x6d40928906801f) (w 0x110a05dc00f11f2 0x1afc19e811d0d4e 0x151c47d88f700b2 0x23e405d851f0a6a)) (q (w 0x8344348845001e 0x2ac0c9820b0c62 0x3e0da8907078a 0x166360811b0885) (w 0xdba007c00f1209 0x40c18240ab885a 0x40e35981e48177 0x23ec04d816f1211))) (q (q (w 0x241a092ca65036a 0x23c2092c1251b1e 0x1102007c125001e 0xc12092c4770b46) (w 0x17bc2b1416f85b6 0x6d631389068327 0xc120f2c2230609 0xbf4182422385f2)) (q (w 0xbc6191830485b7 0xc1217cc37b0609 0xbfc18240ff81fe 0xbfe180830485fb) (w 0xc12086c2e30219 0x3d418240ef81de 0x3ee07d830481eb 0xc12082c1050609)))) (q (q (q (w 0xb5c18242298452 0xc06171839485af 0xc12191c2e3071d 0x8ac18242d985b2) (w 0x8de17182368457 0xc1219ec38b0609 0xdd4182436f9606 0xdd661b830486e7)) (q (w 0xc121bdcc050609 0x2c641824389981e 0xe3e56683048717 0xc121cacc390609) (w 0x308c18243d5976e 0x108e60e8304882b 0xc12216cc070609 0x329c1824441981a))) (q (q (w 0x118e6518304889f 0xc12239cce90609 0x353c18244798bfa 0x121e62283048903) (w 0xc120d7c1af0609 0x333c1824493959e 0x12861718c568937 0xc12085c2e30215)) (q (w 0x98418244a78e1a 0x12ae608830484c3 0xc12260c9190609 0x24dc18244c59d22) (w 0x136e1718a7e8993 0xc1226fc9b30609 0x3b0c18244ef8c6a 0x140e613830489f3))))) (q (q (q (q (w 0xc12283c6fb0609 0x3a3c18245199806 0x14ae39283048a47 0xc122a2ca6b0609) (w 0x72418245519492 0x75e0eb83048393 0xbb22acc8950609 0x138418242ed85c6)) (q (w 0x55e0ab830489c3 0xc122aec5d70609 0x235418245618f7e 0x15be54f83048acb) (w 0xc122b8c8b90609 0xb8c0a4457394da 0xea61d483048293 0x422119c2330609))) (q (q (w 0xa14182410985c6 0x30e0618304850b 0xc12083c2e3020d 0x259418240118022) (w 0x160e69483048afb 0xc122c3cbbb0609 0x6c18241298252 0xa9615283048037)) (q (w 0xc12118c2310609 0xb8c03042c98592 0x80e101830480c3 0xb8e2018aa90eb1) (w 0x5c276868d1639 0x11d44d543058032 0x97e12f899e8807 0x37da092c5410249)))) (q (q (q (w 0x12846c14593859e 0x165602e82528943 0xd441c28acb05dd 0xe1654582e485df) (w 0x166e38486410be2 0xbbc3c48a950801 0xca4167815b0b36 0xbbe29786b90c16)) (q (w 0x268c1b683e108b9 0x260c37b89a905de 0x15fc374889d0aa6 0x264c0718099134a) (w 0xc2c47d42ef9706 0x221222ec6c91346 0x22fa184c4470612 0x26922d1c8bd004a))) (q (q (w 0xe3a12fc25f004a 0x17544248a5305da 0x357c13684610832 0x15b42cc8ac1000a) (w 0x12a425e846d053e 0x1b4c29e857f0a9a 0x9b66588a5b055e 0x2b420682bb0c59)) (q (w 0x83c037808908c2 0x39dc17583b71526 0x146c2bf826d019a 0x37b425e83bb0952) (w 0x296c27a854d053e 0x63c65885990a7a 0x1be70089d50aee 0x2b22056c0dd0bfd))))))) (q (q (q (q (q (q (w 0x55414fc69f036a 0x1bc38084091bbe 0x7420aac5750a8e 0x62a15dc06f0e02) (w 0x65c1cf87890e72 0xbae1b380dd0bfe 0xbb61758561120d 0x26dc35789791392)) (q (w 0x83442f8663092e 0xd441b38472876f 0x17ac3fc88330e0a 0x39f41a386ef1382) (w 0xfcc1db893d075a 0x12f42de88a90c86 0x1abc21580091356 0x6842a38579136e))) (q (q (w 0x18b21dbc7010aea 0x197c175845f0ac2 0x39f4388893d0952 0x244d583b706d6) (w 0x27444bc89c90e02 0x198c24b85791152 0x12f42de820d10be 0x1abc54e88cb0856)) (q (w 0x15d40d08547136e 0x24f417689aa85d7 0x217c17586d50da6 0x12f433185bd041a) (w 0x22a4465842b092e 0x1abc15d8579153a 0x27244bc81a1136e 0x15d42a3806f0612)))) (q (q (q (w 0x2052037cdb102aa 0x132c6a84155897a 0x112c1dc42bb8a4a 0xbae2cc85bd02aa) (w 0x126c142869f1bbd 0x15c422f84670086 0xdae4f388a485db 0x1c6a1dbc4410bb9)) (q (w 0x197c31083d317ea 0x1a7c34d85151b96 0xee621986d70a26 0xf4e26a853719a5) (w 0x32001c00312a5 0xf4e2ba856b07a6 0x10662b6857b11c9 0x3225ec02505a5))) (q (q (w 0xeec289c57b0ada 0x11262cc84488777 0x1e8a06bc0d71151 0x272429089d10c22) (w 0x10bc32f8e468a6f 0x182c4e082411b6e 0x274448380530c02 0x27242908537136e)) (q (w 0xac49e844709fa 0x90654a84e880a7 0x241a217c2df165d 0x1aea29bc5a51672) (w 0x1b6c29b8d8b050e 0x59a29bc20b027e 0x28e44b84167950e 0x26aa2b0c6b9150a))))) (q (q (q (q (w 0x14e029893d0a6e 0x2a5441b8b5d09d5 0x162229bc7890e76 0x158a23bc46d08ee) (w 0x17044b644898912 0x15fc4d645718c16 0x16261ae835f113a 0x20422d2c0971355)) (q (w 0x8444c945a9985a 0x16de23a85a48b63 0x3b2a2e3c3a70e2d 0x118423386190862) (w 0x135423f85f90812 0x10c62a786950d36 0x13ce2a784f30301 0x13ca2e8c3c503a1))) (q (q (w 0x186426a84450092 0x153c204846108ce 0xebc23f84310bf2 0x321d7c47f09ae) (w 0x15ac2ba8dc519a2 0x11fc2d680670812 0x19e2a783af0816 0xdde1bb83a31261)) (q (w 0xb6a1d1c1230871 0x26c4d543af81ea 0x10c601088ea8817 0x15d42bb829f1bbd) (w 0xa7e2a384090862 0x262c04786990e21 0x189c6a9845f1592 0x15ac0aa80a300fa)))) (q (q (q (w 0x15d4005800707a6 0x102414f857700ce 0x16f2005c5e30a8e 0x2c47440678342) (w 0x2c74689c08017 0x2e20485750aee 0xbb203ec0f50b59 0x151c2b58155036a)) (q (w 0x6d4233408f8812 0x10242a3856b02aa 0xfd43b3400b8016 0x13a400e8221099a) (w 0x28e407180d309d6 0x33c17e40a39036 0x3a607482e281a7 0x6d651c82730505))) (q (q (w 0x15b40b984970019 0x29cc52042218af6 0x197c00642738b7e 0xf4c52d826d0af6) (w 0x76c3ca81f88507 0x9cc1e4895f1046 0xb3c08d83310b7e 0x1aac30483c883f3)) (q (w 0xa0a14fc3310a62 0x56c18182838ada 0xbb6700840a85c7 0xbb217ec0250741) (w 0x4da171c2e3028e 0x15dc43b85550416 0x204141413785fa 0xc2609b830885db)))))) (q (q (q (q (q (w 0xc241058e010331 0xb8c22382ed026e 0xbf42d241378606 0x1c48f4199804a) (w 0xbb636482ee85c7 0x26aa15cc2b9001d 0xe1a177c98f194a 0x1edc1878173007a)) (q (w 0x206c41087951472 0x1b0430a82511046 0x44444183098a5a 0xcac3568497059e) (w 0xc3e43a887710fe 0x20f418784ad14b5 0x3cc43b81bf09b6 0xc3e2bf8577026e))) (q (q (w 0x51a1c3c04f0305 0xc3e18781478102 0x212443d873d0801 0x3cc43b813710ea) (w 0x15dc187851f028e 0xcac128881b1472 0x4dc43a857710ee 0x220a187c1470d82)) (q (w 0x51c43a830f0c2a 0x29944424147826e 0xc3e0a3857701e6 0x16921d0c6ed001d) (w 0x51c18780810136 0x63c04d845c828f 0xd2c007430f8aee 0xc3a1fac8cb0697)))) (q (q (q (w 0x29944db430f9092 0xc3e2bb830f0286 0x159c375859113a1 0x277c3a880e909da) (w 0x1e3c3c98a851472 0x272435b8329092e 0x1b1466f83f901c6 0x1f0c65e89c10732)) (q (w 0x263c517859707ea 0xb3c09b818f133e 0xc3c0a383290aee 0x9453282ec81d3) (w 0x1bdc2ce85c285db 0x14a40a385b50732 0x29942bf89930402 0x51c074857705da))) (q (q (w 0x1ce03988f6861f 0xbb4187834b1179 0x15dc09b80e900e6 0x15fc70640e9828e) (w 0x38344f681f885db 0x1b041e287010afe 0x3a40a385330d5a 0x9e2187c5771332)) (q (w 0x2f7c510885304a6 0x1d4c176895f06a2 0x267430a884d1046 0xb3c09b830f117a) (w 0x14cc36083290aee 0xbf2129c0e9028e 0x9e607482531092 0xbb642086371191))))) (q (q (q (q (w 0x17d440d8a390801 0x1b0419488c118ea 0x6d2187c0e30a66 0xc3a0dac81b07f2) (w 0x4dc0a38279199a 0x9e6074825305fa 0x4dc187c8490529 0xd2e074825305fa)) (q (w 0x7e41e481db1cd9 0x94c07182790696 0xca41e287010a66 0x3a435686c1028e) (w 0x9e609b8e5104a7 0xd440f38bdf10a1 0x7e445d82cf12be 0x1ab436089890a62))) (q (q (w 0x1c041e2814701c6 0x4dc07485771302 0x27aa0fcc27904a6 0xcc18281150f52) (w 0x9e40fc803b0c26 0x206c13f873b1472 0x17d44af82731046 0x125c16783030002)) (q (w 0x262435686c10652 0x260407180e90a62 0x51c2bb813704a6 0x94c4c082fd061e) (w 0xce09b857701d2 0xee36e852d156d 0xee01d89bd1301 0x3a670684db10ed)))) (q (q (q (w 0x272a019c0330a25 0x82c0cc851901fe 0x31e2040c0330102 0x51e007860103ae) (w 0x141c0ec820d07e1 0x26045328e07001e 0xe64658419990ee 0x26047038199008a)) (q (w 0x51c04088770662 0xdfc4e58a65133e 0x22f2022c1370066 0x21dc022811b0466) (w 0x8ca022c0810066 0x15dc02241478066 0x26f45178884808b 0x46c43384708333))) (q (q (w 0x217c31f819107f2 0x2214465898f13a2 0x22ea0fcc199136e 0xcc436083c905da) (w 0x2ed420d858484a7 0x75c11586010446 0x6440fc811b0976 0x263c4e8885f0c7e)) (q (w 0x66427188851196 0x46c221883e83f3 0x94c462811301be 0x9ce19886ab0d82) (w 0x75e30081d70529 0x7e40eb8273094d 0x51c007850703b2 0x15ec0068597037e))))))))) (q (q (q (q (q (q (q (q (w 0x138c1bf856d0afe 0x1140198a650332 0x141a0a3c1370102 0x3c0a380330b72) (w 0x4dc2a8800e828f 0x138c01982fd031e 0x2f320ccc147008a 0x83410c885500ba)) (q (w 0x3c34e85070446 0x50c1fc86070b36 0x168c1bb82010332 0x2644d282330afe) (w 0xbf44c1818f0a5e 0x138c012814701e6 0xcc1bf8081008a 0x802019c303026e))) (q (q (w 0x181c37b857f0b36 0x97c04d8993008b 0x20604c86dd0aee 0x204079844f0365) (w 0x100a040c5770286 0xda040c0810136 0x5b408a805b112e 0x1f543a9834f0ace)) (q (w 0xcb4181800105ca 0x26942e0860703d2 0x37c35a83f90132 0x25242bb8993070a) (w 0x227443c84030066 0x20419e809b1346 0xf0201bc09b0b6e 0x397c44e405b8aee)))) (q (q (q (w 0x1b7c1a8837913c2 0x21e40f188bf008a 0x97c36285a51326 0x50c04d818f0132) (w 0xdc019805b0aee 0x206c0da88f2806f 0xde23a8036808b 0xd601a803d0821)) (q (w 0x21e201bc09b006d 0x14bc296803d8b4a 0x26c01b83cf004a 0x1b4031897a806f) (w 0x89c007405b801e 0x1b627c800e80c7 0x17c2040c24d001d 0x1f4c2fd40f38c0e))) (q (q (w 0xac49841158bee 0x10cc1514137925e 0x1de03b800e8287 0x51e33e868d1661) (w 0x66601980c51261 0xc8a0dac6c91d69 0xe0c0cc81d787ca 0xf846d0826f04ea)) (q (w 0x1b2404c8399141a 0x9d40eb838283c7 0x28341f08da104de 0x75e1e286c90132) (w 0x15fc2bb85b11139 0x1b140f5878f150a 0x2644d2893106ee 0x169443c833303c6))))) (q (q (q (q (w 0x7c42a41e38dba 0xfe414387b31b5e 0x264c1ae859b11e6 0x15fc2bb85b9113a) (w 0x269470089830c16 0x169443c83331352 0x2cf44d18a930dba 0x78c0078a690a3e)) (q (w 0x1c442518ded03ae 0x264364843b08da 0x78c53485af0dee 0xfcc1208788803f) (w 0x16242f0852f13c2 0x193c1138acb1326 0xdc2bf85770c4a 0x3c36e85a510f2))) (q (q (w 0x24c40e78e011306 0x7e00f81b5077e 0x7e00f81991291 0x157418580371261) (w 0x1b247008983003e 0x158440d401f801e 0x6d6114800e8333 0xbfa0e7c26b001d)) (q (w 0x1b4c04641d786fa 0x78e0f2800e811b 0x3a032c065001d 0x93c00741eb8c4a) (w 0x89e270800e83f3 0x7941d34229874e 0x3a0f2c2ff001e 0x5bc16d422b8456)))) (q (q (q (w 0x4f44bd40ef81de 0x98c007413d8266 0x90651f800e8467 0x3a126c69d05f5) (w 0x140c007424f93e2 0x2984007425f8416 0x9ae00589b684c7 0x1312139c4c9001d)) (q (w 0x155405f42798a06 0x9fe1b8800e817f 0x282151ca8d0b85 0xb0c23d80b3094a) (w 0x1ae035820704de 0x3a050c629001d 0x15040c940b384ce 0x33ac04c89a48327))) (q (q (w 0x2702103c3030d8a 0x214a133c60b0c2a 0xb0e42a885f0056 0xbb616b87c5001d) (w 0x16b4125c24b001d 0x22a40f4888485f7 0x294c147836e83d3 0x32c454982fd872a)) (q (w 0x1bd45f6884c860b 0x2f0c08e8cc08617 0x24d407182d30d62 0x24c452b892f0132) (w 0x14fc1e6854910da 0x1c7449d42d38aae 0xb4c49e814f127e 0x81e3638206829f)))))) (q (q (q (q (q (w 0x2aa169c09b003d 0xaec25e40ab8a86 0xb4630182d08577 0x27ea187c697062d) (w 0x1b4c17943178d82 0xc8e36883ca85e7 0xee2108c3270421 0x14f4175433d8b4e)) (q (w 0xd2e35c859285d7 0x1aa092c6d30249 0x1ae43f44005800a 0x8fe11f833e80d7) (w 0xa9219fc3e30809 0x1b4408a42a594aa 0x2361d3808c822b 0xf22193c32708a5))) (q (q (w 0x14cc02c43718662 0x956071825480b3 0x21b2173c32905cd 0x924126406180c2) (w 0x2862124c69d0716 0xafc00743798a42 0xb06160800e857f 0x3a112c225001d)) (q (w 0x186c00742c5858a 0xe0e313800e86ff 0x3a1c2c621001d 0x1ec007407980f2) (w 0x1c6038800e80f7 0x3a034c069001d 0x91c0074245848a 0x8b6116800e848f)))) (q (q (q (w 0x3a03ac075001d 0x9a4007426584ca 0x9a6303859a801f 0x177205cc6c50171) (w 0x2042fd438b8456 0x5d60ba81ce872b 0x10021cac6d90729 0x25a21dcca3901c6)) (q (w 0x135436985990722 0x57a1c8c53507a6 0x3220afc7cb104e 0xf060598d41044a) (w 0xf261f985df18d1 0xf2e28e84590a2d 0x4c521868d1499 0x4e35c80170032))) (q (q (w 0x5e04c809710f9 0x66116840d005d 0xc32017c08117dd 0x2dfa186c6751afe) (w 0xf3e4c7885f0c7e 0x236c2c586570b8d 0x2794210811d0abe 0xf961e283ec87c7)) (q (w 0x176a05dc0bb03ad 0x38e20ebc5c506fe 0x4ec2d643f180e2 0x16b21face4b0306) (w 0x21d21fac3f501b2 0x8941194405969a 0x92c0a6831a8813 0x1046062886c829b))))) (q (q (q (q (w 0x10c609f807b0301 0x4ee09d824b12d5 0xdfc2e2822d1689 0x9ec16e83c08873) (w 0x2cc15f82b9046e 0x8de1c28081001e 0xbd21e0c0fb0845 0xa8405942f583d6)) (q (w 0x7ac37342a1839e 0xc84080800e8847 0x91413d41018636 0x259c54982dd0636) (w 0x113e11584928887 0x1022002c0890009 0x12c42d682bf00e2 0x20435086a305be))) (q (q (w 0x142a044c02f0276 0x10fa204c50d0932 0x1a845c485f7070a 0x9bc13a86610d3a) (w 0x224017813b0102 0x10ba044c3ad0da2 0x2a4c24341318262 0x9d60da81e30b5a)) (q (w 0x173a059c1010165 0x86e359864b0436 0x1b746e483530331 0x5361d6814c8333) (w 0x10413d81e3039d 0x7941eb4041848e 0xcd4182893a83cb 0x13040694247865e)))) (q (q (q (w 0x8ac1c781c902e6 0x34e1e282110bda 0x3b446fa81190441 0x220469981df1b0a) (w 0x28e43ff80d31276 0x208c40d88190e76 0x26340bd852d04a2 0x195c35589c5078a)) (q (w 0x229c1238cb1055e 0x3425484970afe 0x3a1c4df86bd14b6 0x1664369856d0af6) (w 0x34e391809b08ea 0xe3426e803f07d5 0x146c1c1846508be 0x128c069853d03ea))) (q (q (w 0x15ec2b6800d0952 0x26c23a8a5b0da6 0x1ac1c78a5281a7 0x3cc320857f114e) (w 0x1af4128881b13be 0x91c6588a5b055e 0x14b404d84750e46 0x284c4df406b87f2)) (q (w 0x16644c6829500d6 0x34c4da809b08ea 0xd04702406b8e46 0x184a079c3c30e0e) (w 0x34cc1828d850a62 0x18044df86bd01e6 0x229c74381110396 0x15fc2b68c150e06))))))) (q (q (q (q (q (q (w 0x10640ec85bb0af6 0x34c03583bb0a7a 0x1bdc2cc899d078a 0x1c8c6588a5b055e) (w 0x16b2035c09b08ea 0x137432985f91bc2 0x252c0198e7881a7 0xcdc0628d8483bf)) (q (w 0xcc43641f59362 0x24d2110cd85075a 0x1af4360894d018a 0xcac1678308848f) (w 0x44442583c101ce 0x1fac355820901e6 0x112460a8585124e 0x254c4a389451126))) (q (q (w 0x34cc55681c7129e 0x16640ce81930a82 0x125c65882af0dee 0x128c254806b0afe) (w 0x26c23a8a5b0a9a 0x6641b180a2833b 0x37c35581f51b92 0x193c14889268147)) (q (w 0x22d452981db06e2 0x37c05181c9071e 0x25044a789451126 0xabc36985c91092) (w 0x153424b817b14b6 0x11d46588221048e 0x182051c6ab0136 0x2b942e58033018a)))) (q (q (q (w 0x1cbc51c89df09d2 0x7d46e48e0d1036 0x962030c03b00d6 0xabc18282650082) (w 0x24b2020ccb114b6 0x1020ccc033018a 0x294c138828b051e 0x77c030838f1c0a)) (q (w 0x166436e80a30c56 0x91c2bf82af0dee 0xec0bd8a5b00d6 0x11d4658819d0442) (w 0xcc09340418136 0xc8c2894061928e 0x11d403580610082 0x34c07940418136))) (q (q (w 0xabc37b81931a66 0x144c25781ad0bde 0x30540e5859914b6 0xbac65884190a7a) (w 0x2ae430983048147 0x88406285310a22 0x44412380a304da 0x106460a81d90f86)) (q (w 0x10429e82eb0a26 0x11d4658806b00c2 0x1d82020c5770136 0x1ae3698599032a) (w 0x11ba069c5350355 0x8403f41278082 0xf746218233041a 0x1c5c15c837d0556))))) (q (q (q (q (w 0xe9c57782230b06 0x49c4d882030456 0xdc4507419d8d3a 0x257c1a883db03b2) (w 0x24fc35e8109059e 0x1044e189a1110e 0x6ae3568127078a 0xd9c3a981ef07b5)) (q (w 0x16fc4af882306a2 0x220c52a86bd059e 0x1c744ce89bf1276 0x1fa0d5c1270356) (w 0xdf410680211886 0xf5c1ee82db0466 0xae415581ab0456 0x5ec093870b0cca))) (q (q (w 0xac20d5c03b0d3a 0x49c1d3865100c6 0xc38e8990835b 0x71e09383c50082) (w 0x77e17984890019 0xacc015871d1339 0x1c5a0f7c04108ea 0x71c0d6819d0356)) (q (w 0xbcc006812703be 0x1664369843b0d32 0x16e41ee419d83de 0x6ae38586650572) (w 0x26c40d582290e2d 0x1ac34e812703be 0x1664369843b0d36 0x6ac09341ad83de)))) (q (q (q (w 0x1b4c21d869b00d6 0x17d20d5c1ef0b32 0x26e4022c6bd008a 0x7d64e189a1110e) (w 0x26fc44180451369 0x1040fa871d133a 0x1c5c1d38227008b 0x71c0ce81ad0356)) (q (w 0x49c0ef803b02f6 0x1664369843b0d3a 0x1db438b419d83de 0x49c0ce83ad17de) (w 0x1664369843b0d3a 0x4240b9419d83de 0x1b8c40d8a39139a 0x1aac02088870662))) (q (q (w 0x33d469e87148357 0xd3411182cd0d3a 0x1ffc2f681ab0456 0x1b8c41188190f2a) (w 0x24fc35e86ab0662 0x1044e189a1110e 0x6ae3698599024e 0x5ca0d6c0e302e5)) (q (w 0x8ac1a682ff019e 0x28e43ff85ed035a 0xcc4371881b1032 0x26fc49d88830d7a) (w 0x1c7435389c5133a 0x64c24b86570356 0x6ae093866303de 0xc2a0d6cbed0de9)))))) (q (q (q (q (q (w 0x221c49f88cd0d7a 0x6b42df41f59386 0x24ec44188c90d7a 0x80c0fa871d137e) (w 0xe641d383b30d3a 0x16640d587170e22 0x7bc02081930da6 0x2e420041ab824e)) (q (w 0x1edc24a85e9006a 0x1e5451c89df0ffe 0x208c40d88191042 0xcc42e086e3008a) (w 0x24fc4dc86bd18d2 0x27344e189a1110e 0x6ac641800113a6 0x49c0f781930076))) (q (q (w 0x1040e3817b033a 0x206c1a68462806b 0xcc41fc86e3008a 0x24ec44189b50d7a) (w 0xd438e899d137e 0x5ec0e381ab1906 0x6740c9803b0cc6 0xd609381ef0082)) (q (w 0x221c35e83c91165 0x37d2022c9c31342 0x220c15286bd066e 0x11438e899d137e) (w 0xd3421a81d90d5a 0x8941eb83dd06a2 0x2bbc08880cd057e 0xeb473e85f30d32)))) (q (q (q (w 0x11b40bd8599006a 0x6740c9803b0cc6 0xd609381ef0082 0x3426380050119) (w 0x158c24488dd068a 0x162cc81930a82 0x7640fe820d04a5 0xafc13d4045824e)) (q (w 0x1c5c1ed86ff0cc2 0x1bd4466408d8e2a 0x11404683990766 0x166408489e106a2) (w 0x208c39d87950da6 0xcc40be86c10dc6 0xec4d086ab110e 0x1040f78035000a))) (q (q (w 0x8341b240b9824e 0x233402c88610213 0x1aac19880b909de 0x5f44d08887127e) (w 0x7bc01a8005038e 0x232205cc1270082 0x2341cc83b30dea 0x257c41183510f2a)) (q (w 0x1b4c2cc86e3008a 0xcc436086a70076 0x14441899d01c6 0xb3c09381ef006a) (w 0x67605c871d1276 0x198413d80631621 0x30438b86ff001a 0x13a2060c5c50e2a))))) (q (q (q (q (w 0x28e43a883a5089a 0x46c37a878f0f26 0x3041cc83b31192 0x38c0ce8601052a) (w 0xec3698599038e 0xd40028883133a 0x24ec360812703de 0xf5a0d5c0b90e3a)) (q (w 0x198413d834d057e 0x6b638a87170dfe 0xf7c06781d91991 0xafc17c88c903ca) (w 0x6b41cc83a70766 0xcc4353871d024e 0xa542e2895a83eb 0x7d40ce81ab0c02))) (q (q (w 0x1c744ce893b1106 0xec36985990172 0x49c0f78035000a 0x39f434e802e8077) (w 0x7bc2cc81270076 0x10414e4035806a 0x2e60c981de8077 0xd5408883990c5d)) (q (w 0x15ac22a800d070e 0x152c2de845b0966 0x14220cec4210416 0x6742c585a118ca) (w 0x20843ca89e50f6e 0xcac2df88231032 0x149c4e1893f0842 0x49c02080b908ea)))) (q (q (q (w 0x168460c85088357 0x27943db819d0b16 0x208c40c88210f2a 0x24ec5fd832b0b7e) (w 0x149c0d5871d137e 0x71c09380b908ea 0x8ca0cec17b006a 0xe9c0a4807f00c6)) (q (w 0x96438b83d1000e 0x1a0433181bf0722 0x15e403581950952 0x135429a832512d2) (w 0xd409385990da6 0xe6c49f4007833a 0xe6c49d407f9386 0x372403f871d137e))) (q (q (w 0x14cc0038475018e 0x1040ce803b1362 0x1c42003c17b038e 0x12a424d86630492) (w 0x14d44b4806b032a 0x1fe2cc86d309aa 0x24ec5fd833101f1 0x6c38e86a7137e)) (q (w 0x14cc03f8475018e 0x49c003825f0076 0x5ec01a81c70082 0x1c5c254806a800f) (w 0x166426a853512d2 0xfc409883f480d7 0x3e61d6854b0416 0x283c43082c507b9)))))))) (q (q (q (q (q (q (w 0x10445581f10b2a 0xcdc2938127078a 0x1a343bf8c868293 0x26fc45381c5059a) (w 0x1cec4f281490e3a 0x372441188190ea6 0x149c1d683c5066e 0x52636a8127039a)) (q (w 0xa423981fd04b9 0x524139827905e2 0xeb436a80f90076 0x1ac0638475024e) (w 0x5ec00386d5075a 0x1e01a81c7024e 0x79c2de856b0139 0x1b0406e8613008a))) (q (q (w 0x15e40be893f1156 0xc9408885990a6a 0x1401d8533006a 0x71c0938041000e) (w 0xce424540458d5a 0xa542de856b0b8a 0x143c4af81d90c02 0x1b04167836701ba)) (q (w 0x11438e893b114e 0x166429a857901a6 0x14cc01a83250222 0x10400380050076) (w 0x8a022c1c7024e 0x6b424d83a705f2 0x14d44b48195008a 0xd4093859909aa)))) (q (q (q (w 0x32011c0070da2 0xd1c0bc80458aea 0xecc6328316813b 0x10449f81270732) (w 0x16fc4118795013a 0xd4020817d127e 0x8c23a8527000e 0x27401a40c7838e)) (q (w 0x82c1ef409d800e 0xe042bc850481a7 0x103c21a80d30076 0x171403185dd0bb6) (w 0x1e4c30082950ea2 0x306446483170b02 0xe641d383b3057e 0x1c7449d832b013a))) (q (q (w 0xd40208127018e 0x8c23a8527000e 0xce41c54063838e 0x16430082950b8a) (w 0x5e40d685a11192 0x1b4401a81c7068e 0x97c01d8331000e 0x276093810910ba)) (q (w 0x16b430081f904c9 0x7941648059020a 0xafc0f182f91192 0x217404e83a70766) (w 0x1a9c49d83310212 0x97c00d803b0e3a 0x104093802300c6 0x8e0038035038e))))) (q (q (q (q (w 0x1661a381790019 0xf7408385b3148d 0x1c545cc82bf02a2 0xb7c16e827b1a06) (w 0x23640e6831b0d3a 0x3e43688081005e 0x1c031c3ad00b2 0x27609380350046)) (q (w 0xd342b9835b0b59 0x27401482d711b2 0x49c01a80070046 0x64c092800c800f) (w 0x167c00640238912 0xbac0f740358ad6 0x15ac0aa409d800e 0x482063c5470b7a))) (q (q (w 0x4862ba80c70b3a 0x257204ec007013a 0x2e6438b84330d3a 0x1b4c2cc83ad1236) (w 0x5261cc80c0824b 0x27a44e1860118f6 0x1b0414f83710236 0x233400a8125127e)) (q (w 0x1b4c0048e0d1342 0x7bc01d871d0b32 0x111c1e280410006 0x8140ec86ad000e) (w 0x49c04e820b03fa 0x15ac6e5804482a3 0x180401c8c7b0b8a 0x1c7446688ab03e2)))) (q (q (q (w 0xf1402080030076 0x82c0fe8205088e 0xf4c23a8127013a 0x145201cc151000e) (w 0x112c2198ac10622 0xa7c1b889c30c02 0x2406f8125127e 0x76410281fd1156)) (q (w 0xbac4d08a0f002a 0x1c742cc86d30a7a 0xf1400181ef0076 0xe412f8007088e) (w 0x560208bf3024e 0x10400d871d0005 0xe42238127078a 0x1e003801507a6))) (q (q (w 0x5603280710b59 0x6e145828f039d 0xe6080822505f5 0x16ac1df814b0be5) (w 0x130c25f800c8077 0xe644a183068083 0x2762088886808b 0x1c541ed86ff04c5)) (q (w 0x4060ff8abc81bf 0x3222093c3830031 0x754119414b87fe 0xaac00741518632) (w 0xdb40dd87130572 0xafc0ba400f8dee 0x9c21884430072 0x1ec0988543027e)))))) (q (q (q (q (q (w 0xafc22140278daa 0x640e7875502e2 0x73a00cc22d081a 0x1b201cc2c500f2) (w 0x16b20b8c6d504e6 0x4ec013800f0032 0x1b541c1807b0262 0xf7415c825a801f)) (q (w 0x11dc2224019840a 0x2e4105813b017e 0x55436a81cd00f6 0x86c3b940278ad2) (w 0xcf4540800c8173 0xe1403d85431bc6 0xc441f740bf8866 0x50c60a838d09ba))) (q (q (w 0x4c629e844b0866 0x4ee01786a10729 0x4be0c2812f0029 0x2e62002c0bf0009) (w 0x4c205fc02f0d3a 0x1d42d64131870a 0x1b4468e414380d2 0x123c2b282fe82ab)) (q (w 0x8ac2ed85dd1c3a 0x50a0bac5c506fe 0x1954101801b02de 0x8ac2ed85dd091e) (w 0x2ca0bcc3850b8a 0x228c08a80430092 0x20436885c506fe 0x13c4647808c8087)))) (q (q (q (w 0x1b442d083b31a06 0x6142d4810c8093 0x1b9441d408d9c96 0xc3a059c26f077a) (w 0xc6c53a879b1222 0x382059c69d0166 0x1532070c20d195e 0x30c008410d8892)) (q (w 0x12b4289401186fa 0x97c43640c394b6 0x97c43d4115924e 0x2cc18f417b9296) (w 0x3f42d640b38da6 0x33453e85ac81fb 0x14ec07f80ca819b 0x9ac4c740cb89aa))) (q (q (w 0x5f64e082670c06 0x6160738577133d 0xc6c34e876d0e25 0x190c4db419394ea) (w 0x5341d680cc832b 0x31449e40cd8da6 0xfec22b40c58066 0x2f2415f80c8829b)) (q (w 0x67615e800c8193 0x6ae29a81bf0855 0x1ae05f83ad00d5 0x37419481630205) (w 0x1ac49e410386ce 0x2a7466d81110206 0x217c31f86d3064a 0x275444285350356))))) (w 0x35c8a9018a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,7516782656),(2,127008022995097),(3,121),(4,9298267016869340323996),(5,1117018615965098104),(6,14631420108),(7,8486533708734933688473),(8,8449478066807713439796),(9,210467942521307869116020891653),(10,10268852361),(11,16710942744),(12,12953567389),(13,130307698565256),(15,139104932773974),(17,1035946125218554009),(18,16979255381),(19,623991301447129670973134397593),(20,106115154108468),(21,8120885333),(22,75264044950195159594098772),(23,127006546518194),(25,16980123703),(26,122609842356383),(27,1139536064412196919),(28,1044945627421900945),(29,14429905055),(30,117655797940248),(32,14631444625),(33,1040457422366900407),(34,8377028862676504371641776075169847),(36,1040437627533385881),(37,67102393602643073474748558),(41,74960521948436180108910646),(44,15503818942),(45,1116972981668618360),(47,21763099804354644795244548),(48,139102448681024),(49,1040448624864452661),(50,10268778631),(51,9150557952442350436472),(52,13490004103),(53,5030569960305186440046112507101237),(54,125906699345972),(55,959377231750267000),(56,10268778629),(57,16711745608),(58,13490004101),(59,10268844169),(60,13490069641),(61,13490135177),(62,959348643239854132),(63,8486470664937690112052),(64,15503646887),(68,1040449174620266649),(70,35893496846789498711336975624379105333),(71,9150616501986083668020),(75,2039961),(76,2040039),(77,2072663),(78,869278299288158232),(80,16712016073),(81,139102650966169),(84,62569032400989367489888392),(85,968387732828315801),(86,287228385538451353318900080665),(87,3969998171224803875597914686913573309043097604),(89,8486502191233922162838),(91,35227746895292722031784763275075592214),(92,1199845159569147455658405809903025578970873603324350688500213606400004),(93,959372834509135924),(95,127008022995127),(96,74357498236007318380200126),(97,139102718189718),(98,139104865493112),(99,122060086517920),(100,869299743725191325),(101,968391031631585332),(102,118210453495940),(105,106115489988761),(106,124824616379946375282081811),(107,1117010369560412188),(108,104465886683271),(111,9076797989497999949984),(112,8043649713129760342149),(114,571997517196726891597939228804),(116,954848893110493205),(117,2109625641027444592700574591664153),(119,90170222338100),(121,626473226154708427177962356894),(122,117107988783156),(124,117110941868185),(125,84122639835188),(126,959350843269857414),(127,117108257234996),(128,7969862720892540354693),(129,309501634506863772821818097672),(130,117107988668468),(131,702645114753835061),(132,12953198644),(133,954848893111279669),(134,1139537164059205792),(135,1071984270166769830),(137,7379400274594278998037),(138,819690320177823768),(139,16913473660),(144,14295834784),(146,968387183072780471),(147,9298190447975133675653),(148,138546787024920),(150,103366625961301252696891399),(151,7969714103204348878996),(152,15503909065),(154,7084265880767993774144),(155,963886880704634934),(157,1044962120432099511),(158,9150553418602596302968),(161,13490077833),(163,217903138654158776682537992212),(164,74357498236007318380199999),(165,881448370989392170525762691149),(166,812120101089529247618939691013),(167,65592121789856924073115701),(168,7047507517102942773384),(169,963870386419859607),(170,1071984270166966470),(171,106113542856756),(172,12282224790),(174,1121512867729408024),(175,38002844989234405781991613984824363281728458375193),(176,160632553102207862073846506903507935895572),(179,19275590939496133135402816916963901460),(183,12013690932),(184,125907034890292),(185,6896306499370463381959342223949830),(186,8523427202930136588340),(187,136353267556472),(188,9298199470571108442164),(189,1026875694917255192),(190,9150621005580275163241),(194,9335169459978875674645),(195,1031442525657964679),(197,47189743978921096183509524786616369169),(199,1139547059529613432),(200,9150287705672744869909),(201,9076834025441844453526),(202,9150611950002508800109),(203,93091900066591091609247764),(204,139101644267592),(205,1130525566757953671),(206,74356907868126720044556438),(208,136354408792184),(211,1117010369560707136),(215,564565947324785437817053544500),(216,20770972434753861260879126160298131476),(217,16712122521),(218,11074052148),(222,693275137234939515924220420116),(224,472928157065787804300762882068),(225,389300641935232441916208542080267184160785),(226,93091900048575593386844185),(228,1139545961024184372),(230,135252883726493),(231,127555161325704),(232,16913465536),(235,129757876101284),(241,11611185204),(244,9150287705672744706081),(245,16712016101),(249,262474421489161483201370275844),(252,15503515783),(253,15385147559110341443610),(256,1139528367697264668),(259,14362271799),(264,11363577191111229612061),(265,222108194734179),(266,51177306289149382257757807293560307716),(267,279808000370424893023302664236),(271,1315079681447600132),(273,103366039732276),(274,11611185285),(277,15369281588),(279,18777455066105985320142322010513727513),(280,70126147123832480853164084),(281,96768164659336),(282,217903139096943698040758411272),(283,69823878703372086650404917),(286,8377254210680557868213836144230422),(287,257522661627172376928806428679),(288,1062975421309067460),(289,6288274921542192701679705044205574),(290,12282355879),(293,12282290311),(294,138001326964788),(295,136905708314840),(298,3210116308882340356121),(299,1121518365959446678),(302,7895918115861831000198),(303,12953264180),(304,135802303840308),(306,127555161342116),(307,1117019159009239113),(308,5132068656566829313473156024082457),(310,76473044561289683301482648),(313,1107991623890296884),(314,1121496923603353652),(315,287228386386983552015499706385),(317,12483674284),(319,12953297049),(320,1117015317564457080),(321,1139528916715094168),(322,70126147164364874680680500),(324,125358553669749),(329,1117010368754556953),(331,1130509070056456244),(332,138555176132673),(333,7449862207),(336,8560325178182092259462),(337,1121518365959504032),(339,74356059205296692323942550),(340,8191178623676855869590),(342,31133566489239492302921753),(345,138552828133500),(348,12953460911),(349,1531271707766267929),(351,12953460909),(352,11879686289),(353,1117010369560313872),(354,12953460881),(355,16980041887),(357,7708197100478707247403393874165789),(360,13208377720165559361615),(361,16980582614),(363,12282388532),(364,12550823988),(365,97867541938228),(368,103366958029716727928602697),(369,819742003801809029),(370,12544240880419002884121),(371,71116233338163040485664876147972972564),(372,67963718123630520544414784668303507460),(373,14430052512),(374,118209782014004),(375,6937198167393267421107041015103510),(377,15436832983),(378,136904567357623),(379,13134644792563942072388),(380,106115557072948),(382,139100503253044),(383,103365100077108),(384,9298010295745312423989),(390,56498477585739195491785459921064214548),(394,1117002664724062233),(403,2352920464969080453205648971374612),(413,2535581005433961254012946357854237),(415,262470492258846274375459053572),(417,16711024712),(419,15503843518),(420,76171551115770459852538012),(421,93090424327065744735379485),(422,106115557081140),(423,693273020766173422891324063764),(426,14027448510),(427,32704890422595256285538104873057226106021265702918),(429,103366039478324),(432,245448422574926069058715598029328151317532899547348996),(437,849261022904600625640486019140),(439,103366375276596),(441,103915527053364),(442,106115154231348),(443,963870386418819095),(444,3800484190580992712726),(445,7969952822025031721012),(446,106115556941876),(447,15638257893),(449,15638241481),(450,15638257865),(452,968391031027605556),(453,1044961022799544372),(455,139100905914420),(459,115154464471884667940544548),(464,16711983320),(465,2535519104199723463555937063870484),(467,12953575596),(468,1031430430359216180),(471,959364588171845684),(474,1687709),(475,8560320682279046381620),(476,126034243333491482144710681),(483,138552693751892),(485,74357129229057803381416086),(486,1121515616441270326),(487,54503378359982797874707006628448223257),(489,14430150857),(490,74960337616120477553459252),(496,139104731390142),(497,68625310213332596096957300015343329305),(498,136353804124225),(499,107598678076773038303551493),(500,30226798351064124178899015),(502,136353804714104),(513,16644751446),(514,7379409281793667956759),(516,103367511405016791359545366),(517,139104865665144),(522,1107986125392363572),(523,68916741670855888258367620),(527,262474421304676026416498253830),(529,16712122597),(533,136353737719928),(534,124807187562548),(538,138554371571901),(540,127008962683013),(541,1126035162209697998),(542,136347294294101),(544,124805576818740),(551,125906363514932),(557,122060287877280),(558,136903559774294),(564,1022565072027804383796517068822),(565,15053020595190753755202),(571,138552693874844),(572,8412688192242478899252),(574,103366404595866019775832071),(576,959364588843016244),(577,85836574302007384460206100),(578,15495751454661412421644),(590,126941269766614630185615374),(592,65289816399338940839026741),(597,9335183005420361007156),(603,126035128835749417312296977),(606,8322211925),(608,9335052405979439415348),(623,6752192925954107408407),(626,157905641483476941663847652915143331987473),(627,12544240881519320178708),(628,1531272257522401300),(632,106114684543129),(634,139104865804408),(649,2072782),(653,118211393167510),(657,74659729681894429093560372),(661,9335052400480874561588),(667,765084727490359029293956694036),(674,103364630306868),(678,139103657713870),(684,8560320698774203703348),(686,139104932519988),(688,126033763704621021778059284),(691,693273021061321342364328034311),(692,14698422455),(695,869295345074602036),(696,309519165776233371479642120221),(697,117110606028852),(702,1031441424602669108),(705,137999716352052),(707,116009483796532),(722,117658012811350),(724,65289890285396626838331525),(726,9798992004),(731,14362550358),(744,16913465409),(756,108203030288100962167349295),(758,108202919607636518232317959),(767,287228385538451353318900047892),(782,136347764326487),(799,9150485859658302169097),(810,138554371571884),(837,711652309847171095),(839,126035018231867610875183154),(903,255041944922882352690147565590),(907,15973728446),(908,17281748995341499459411999600389832712),(915,103367511418528140332621849),(916,26297272838395678129823769),(917,1022563257273840241868556894227),(920,1823994134176776196),(921,1842008532686258180),(928,3547409),(929,129660504112334830194294803),(930,1751958533056086060),(931,108202919607636519910301769),(937,3547417),(939,3416349),(942,3547421),(945,3547423),(952,108505150873358752861700110),(956,1842030525603495980),(958,14942340130748496445506),(962,309521886043722871594081992733),(966,3383607),(970,3547447),(972,19275591001400993855288022257377656849),(978,262474119257666047147497807878),(982,15975740603193746694169),(986,99438502491269246541676566),(989,15237560095721782919194),(993,16980435151),(995,136352327729239),(998,107598678099293235598630948),(999,3449173),(1011,126458736918671),(1019,3449189),(1020,3481957),(1023,3383655),(1025,3449191),(1035,309511609325692409056575504413),(1038,15827828880634030923796),(1043,68623504908040331697814292930874253321),(1046,3416445),(1047,126036604642849102045700197),(1048,309521886043736398337828888605),(1075,1117018059967373385),(1081,1117012568181407864),(1093,103366404595866019574505497),(1123,136903425425432),(1127,1139537164461859022),(1133,1022571721747150195846537592854),(1153,1112516666678870180),(1211,12953313437),(1213,1116972980930379896),(1253,139102583947348),(1261,136904499298328),(1262,8781695141206782714022),(1263,3416421),(1266,3383639),(1267,2810185),(1271,118209782268051),(1273,15973728467),(1279,972885831676248197),(1283,103366367693365725098336287),(1288,136347831435329),(1293,1116981226327506974),(1296,7822320286348798533641),(1301,2941271),(1303,1117002664724045849),(1308,3416405),(1323,1139528367697477686),(1324,118210990096519),(1325,16980492503),(1329,262470492037476332793191841836),(1330,2040023),(1332,16711876791),(1338,104465887019158),(1340,106113543618702),(1346,3416373),(1349,2924885),(1353,12819292332),(1354,3514709),(1355,2040040),(1358,1117011467796996216),(1361,118761685426323),(1365,2040024),(1377,139104731644126),(1378,9224480048822248685746),(1385,103064763441275221303656456),(1390,136902083084312),(1392,1022576255735541137062188507191),(1399,16845750444),(1404,1026930674592751688),(1417,2924873),(1419,287233222164179615407499583508),(1423,3481929),(1432,2352977417163207181164394720706580),(1444,7674638256168252850185),(1447,9224480046622218576019),(1479,16711852215),(1482,9150553435095270719608),(1484,137453383458999),(1486,292188911588502819581324345364),(1490,2352977417163207073074155171774472),(1496,106114684666013),(1498,17281748995341499459303909360840900616),(1503,972869339471618183),(1505,35062649189963331958652948),(1506,16711606425),(1509,114852565098911132782813244),(1514,1135023667215736916),(1518,106115624206489),(1521,999917878961954963),(1527,106115154460838),(1532,1035945576267300947),(1533,963880278937100359),(1535,9076843046387410083975),(1541,812122821762932697843544236040),(1545,30830043577577798159613956),(1557,118761685926038),(1569,954848893111279751),(1575,12544182333624451244061),(1580,9150620954450769551431),(1581,673463562728653939856134774792),(1592,12544348968460132958228),(1595,1044962120431952038),(1603,103366958002694580072947734),(1608,1108007567077146783),(1609,14429986975),(1622,139104731513022),(1623,106115355779217),(1624,16980304062),(1634,1116998823278739486),(1640,65289669037080275546341511),(1642,959372833770864776),(1647,767558489956262898957153460249),(1653,136353804632183),(1665,137455463833759),(1677,4990022473165680938130737479221394),(1692,15436906723),(1696,1040435979809603750),(1701,8191327264457543311495),(1702,118211661054084),(1726,108203214796074095909396553),(1750,812122821762932697843678519313),(1751,812122821762932697843544301585),(1752,2040021),(1780,15973466271),(1782,16040902799),(1792,2040009),(1795,1117009261793714201),(1802,88521222651934),(1807,124825944802264998271008806),(1818,11437373172956055117849),(1829,972865490711109768),(1831,693273020434019437374509031432),(1834,14020088509751603191837),(1854,137453853221047),(1861,138554371514557),(1877,623991905946996016830192525476),(1883,88520954216476),(1896,702645112270397461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdfc08d8cc50181 0x35f43b789c10486 0x5340b98731092e 0x2a5433786710ace) (w 0x1e3c3a687b31002 0x14dc33f8689099e 0xd2c40b85610f12 0x25e44e482cf0652)) (q (w 0x27441b380dd0d66 0x19fc3448e1e8183 0x18fc0b28ba50e96 0x37b45f780e10472) (w 0x1bfc0ed81110cae 0x99c05987170d3a 0x2e6406688cb1382 0xec05f83ad0ad2))) (q (q (w 0x267c45480dd0d66 0x263c442806b1c0e 0x3144ea89d10b32 0x3040ca85368077) (w 0xec49e83290696 0x267c70386d30b32 0x22a406e836700d6 0x3144ea86b3110a)) (q (w 0x393a01dc98f13a2 0xc32035c85f0c7e 0x1d343a58a390f1a 0x13c05481768167) (w 0xe6408f80b28153 0xfe41fd80df042a 0x13ac2748351099e 0x1d345428a390ac2)))) (q (q (q (w 0x2fe0718329059e 0x2a540b9849702ed 0x1acc4e481970f12 0x73449e80c513aa) (w 0x267c0718e070da6 0x22c05440c1910a 0x232c08d806b02d2 0x37c1d383b3057e)) (q (w 0x2fc2b380c106a2 0x15e44cf8e0701c6 0x16640e6893d0652 0x25e401d82050da6) (w 0x3144ea86b3110a 0x49a01dc98f12aa 0x6543c2407580ea 0x124416783290482))) (q (q (w 0x494006893d091a 0xd2400486990dde 0xbac17982051152 0x221436985990262) (w 0x27444aa80c513aa 0xee01d83d3133e 0x1e2408f8a9502e5 0x125c35c821102ce)) (q (w 0x15dc289899f1c0e 0x7a419989c9059e 0x22a41ae888501ba 0xb04058408b8076) (w 0x12bc54984a30b72 0x2b0c65885130186 0x444027863f0b32 0x15843a6834f02da))))) (q (q (q (q (w 0x1b6c2bb899f1c0e 0x263c199808b127a 0xd7444280dd03d2 0xf140e8803b1152) (w 0xf140e8857f0076 0x2a6141808b8076 0x89403c83190465 0x83c28d85ad0582)) (q (w 0xb1c6a58be31526 0x32c409882eb0a9a 0xec1e280a90b32 0xec2e8808b0a7a) (w 0xec1e281d10afe 0x14e18180528077 0x8ca011c0230075 0x1401d4079858a))) (q (q (w 0xc9a002c9550046 0x267c42f86b9056e 0x15dc1cc81d90412 0x233c1f08185021a) (w 0x1504369859903a2 0x22a400283c50076 0x30c0e8402393a2 0x1504011893d027e)) (q (w 0x8e00283c50076 0x8c1e284f503a1 0x82c1754005800a 0x742011c03b12aa) (w 0x8c1e2803b0146 0x3b400a4005800a 0x402011c18302fe 0x8c099813d002a)))) (q (q (q (w 0x255401d800503fe 0xf142bf81d08117 0x1401d85410116 0x46402a8bb4800b) (w 0x2b4c274403b884a 0x13a454582f680ab 0x14fc002408b87f2 0x1600286cd0dd2)) (q (w 0x26ba051c6cd049d 0x3ca054c60b0c22 0x296c06182af0396 0x2c637b810d1962) (w 0x2fe071852f0115 0x30610280c90031 0x2fe4a380bf1295 0x217c31f81e702c9))) (q (q (w 0x1430e89aa8193 0x37e00e833e819b 0x2b2070c0dd0361 0x15e41a388a90732) (w 0x2b600289ab0856 0xd9c076c5791151 0x221405680cd01e7 0x24f44e080cd0d66)) (q (w 0xb9c0dc8e34815b 0x20745ce8b310f26 0x2b44cf80e30996 0x24f467583290246) (w 0xa4c4c789ab1392 0x3343598885000a 0x18e03189c0815b 0x10c454833b136d)))))) (q (q (q (q (q (w 0x18c4cf84cb039a 0x26ac4e086d1015a 0xa4c4c7895513a2 0x10e0668885000a) (w 0x22a446d87810389 0xecc6f485790cae 0x33414989551196 0x263c021860b0842)) (q (w 0x24f40918329059e 0x274400289ab110a 0xa4c07080ec80c7 0x3cc00289ab0246) (w 0x24f444280cd00c6 0x2b62ba81a080c7 0x18c4cf80e31785 0x1acc442893d0246))) (q (q (w 0x10c00289ab019a 0x5040cf4063931e 0x232c50d8a7903a6 0xeb438a86ff0ad2) (w 0x2d22070c9550daa 0x5941068041195e 0x76c46d874b0192 0x22a406e80e1023a)) (q (w 0x144d584210526 0x1c5437f8569131e 0xeb438b86570daa 0x1c5c6f681cd12aa) (w 0x274430585e3110a 0x10c36a83ad131e 0x106056806312aa 0x2a74465811d1785)))) (q (q (q (w 0x1044cf855b01c6 0x263c06686b30086 0x255444280051356 0x1641b381c08083) (w 0x15e42ba80cf1152 0x1acc020888500de 0x144d5809b13aa 0xd1c3d687d48087)) (q (w 0x205c45483b509d6 0x267c07184cb0a4a 0x26c4ea86b30086 0xca416780051356) (w 0x10e4e0893d110a 0x8da02cc3850275 0x18e01782df0286 0x270402089550016))) (q (q (w 0x1d407240ad8086 0x164031810b05be 0x15a436881cd005e 0x10c05683ad068e) (w 0x144d589c10136 0x2e2017c04112aa 0xe743c687f90e86 0x15c3c087870f12)) (q (w 0xd9c08181c50bfe 0x33c11788a910be 0x76450d8205041a 0x26dc2e0812100de) (w 0x27244bc800b02fa 0xb3c2f1895513a2 0x33435981230652 0x10400289ab005e))))) (q (q (q (q (w 0x12d424e400b910a 0x1964213858f012a 0xb9c0de8e348087 0x1f5454a87950ea6) (w 0x132c29284eb173a 0x1acc005899f01c6 0x27241948123019a 0x26ac01786c3110a)) (q (w 0x16740c9400b800a 0x39f434e8a7480b3 0x41c12e8059075a 0x48403781fd040a) (w 0xbc2f18041000a 0x24f436a8955075a 0x37b407040598016 0xeb40db85a11bd2))) (q (q (w 0x21c0f9406392aa 0x6a4214801300be 0x76c06a850d02ca 0x18c465811d0e4e) (w 0x27244bc88a906ce 0x1d4c25e86c30bc6 0x1f2c4f287d50eba 0x1ae429280e309d6)) (q (w 0x73400289ab0996 0x24f436a8059133e 0x104223802f0016 0xf92005c88512aa) (w 0x2e0058013800a 0xc02017c4cb1061 0xf646f682bf0096 0x7dc38b84f112ee)))) (q (q (q (w 0x3c407e40418766 0x545df82328097 0xe9a025c0f10096 0x2f74069804b051a) (w 0x102025c54b0416 0x10610580490b42 0x8e432f81490625 0x281c20d85fb02aa)) (q (w 0x279436885c506fe 0x1f2c4e0858b0f2a 0x2f0c5ce89b70faa 0x132c073833b189e) (w 0x2c28f854b133e 0x274435982cf19d6 0x144d5893d0256 0x302c1f487b48093))) (q (q (w 0x1a3c382866f0c8e 0x43c1334059905a 0xc4c60582390c02 0x7ea02fc78f0f66) (w 0x321a031c58d031a 0x1c4436889c106d6 0x16603180590dde 0x20c04880931825)) (q (w 0xc4c05380a50e8e 0x1ec43ca87410ffe 0x19bc3398c0b0f72 0x1a1434487051796) (w 0x25e402f882d00b2 0x1cca02cc1dd0256 0x1ffc05385ed0106 0x11443dc87b10e82))))))) (q (q (q (q (q (q (w 0x1df423583e90426 0x2f2c33786730c8e 0x20b4031868f0e0a 0x3164228405f83ba) (w 0x8e4132860106fe 0x1d63c787b30626 0x1d1c3368c5b042d 0x1ee43d887410ffe)) (q (w 0x2704133842108a2 0x1a0c37987110da2 0x25e4031805f0dde 0x1ee202fc1dd1392) (w 0x191c22881c30ec6 0x140427f87050cde 0x1d4416805f0d0a 0x125c27d83f300b2))) (q (q (w 0x217c25984a3093e 0x19c43980b509b2 0x13c00a80770342 0x33542ba827d0ad6) (w 0x12c1cc83a7051a 0x27244bc8bdd01a6 0x1acc10582cf19d6 0x144d5893d0256)) (q (w 0x104465804906ce 0x3144ea89d10016 0x19a00ac5c912aa 0xe9c215857506aa) (w 0x1241058015057e 0x275400580411196 0x12a00ac955018a 0x27cc1d38417057e)))) (q (q (q (w 0x167403384a306aa 0x16a400a842b0aea 0x82c465898f0092 0x3144ea8041000a) (w 0x16f200ac00b12aa 0x162c03b845b098e 0x14844bd8b9d1c96 0x267c250847701ce)) (q (w 0x263c02485a9002a 0x4ac359820b19d6 0x3144ea80411196 0x26ac49e800b12aa) (w 0x23200ac8a9000a 0x542aa807b0242 0x314020820b000a 0x2c13f800b12aa))) (q (q (w 0x197c4ee401592aa 0x12600283ec8083 0x122009c0130029 0x2c4cf801581f2) (w 0x14c00940498026 0xfb4024898f0016 0x540094049800a 0x3c01340158016)) (q (w 0x124009800b0112 0xfb40028015031e 0x3144aa400b800a 0xafc32a400f93aa) (w 0xb4a009c1cf0bb6 0x48c3874015800a 0x162c0888256804f 0x12e6d8800a8093))))) (q (q (q (q (w 0x1172029c6c90845 0x269402589930ae2 0x1400f89ad0132 0x144d489830016) (w 0x2c00a811680b3 0x182c02280b6802b 0x26044cb85290842 0x1e2454a82bb1b62)) (q (w 0x48c0cb85ff0f02 0xd9c35980dd0132 0x15c40298932808b 0x24b449a8db1125e) (w 0x2172022c099008a 0x7640f383dd058a 0x14a42ff83a30732 0x114001893b12a6))) (q (q (w 0x2c00a86b306ce 0x182022c05901ba 0x12f408b805f8aee 0x2f0c02482e080cf) (w 0x1acc04c833b135e 0x35417440498996 0x340c23588bb080a 0x52c10e86ef0de2)) (q (w 0x180c16882cb005e 0x261c4c28af90b82 0x20d402489591312 0x2a544f287ff0ff2) (w 0x149415d87cb0fa2 0x2e3c211802d0996 0x3740ad8099000a 0xbe00586b30d9e)))) (q (q (q (w 0x25340258423017d 0x1b3c04c802f128a 0xbe005805900ce 0x7f41d582a9054d) (w 0x47417088c90b16 0x1f2c5e189e50222 0x2e3c4ce84cb0576 0x26fc00189530a52)) (q (w 0x1b3c03386b3005e 0x26406e8059008a 0x9402f40038016 0x2c0028117003e) (w 0x16841d987e6805f 0x2f0c088868b14f2 0x21b4025887701d2 0x5c04c809710ea))) (q (q (w 0x1acc002803d0016 0x2c56e8003005e 0x25c441402f8006 0x15c421189da808b) (w 0x2745c7887502ba 0x1b3c1818017012e 0x1245e2886e8093 0x2c0018045005e)) (q (w 0x1400f82988007 0x1c8400a402f8016 0x24ea02cc0030093 0x26fc4d4898d004e) (w 0x2c04c800500b2 0x15dc01640278006 0x45c25e86cf0846 0x1c84017800b000a)))))) (q (q (q (q (q (w 0x23240888158805f 0x2644df870f023a 0x9c01789a9131a 0xe001800b000a) (w 0x16444180970015 0xe0058e010006 0x2c5a013c5770401 0x22c44f402f8d66)) (q (w 0xbc44886cf0846 0x2644508e011132 0x3a404b88630a4a 0x9c4558db11136) (w 0x2c002889d012e 0x26b2001c003114e 0x4bc011401f803e 0x1b3c211402783da))) (q (q (w 0x17e04b886480b3 0xe9c1d882bf1761 0x251c00180678032 0xee44d140758096) (w 0xca466f80530f1e 0x24c445f82cf040e 0x6406089770732 0x21e44c189490a5e)) (q (w 0xc00580050b4a 0x95449a407780ea 0x253400c80c10732 0xba03dc099002e) (w 0x53c555402f81c6 0xbc00289270032 0x1dc005800300f6 0x2fa00cc01500ea)))) (q (q (q (w 0x3dc09a402f80a6 0x21bc2ab8023004e 0x9e70a805f12ee 0x4ac1bc805313b5) (w 0x276a02fc09710da 0x8c17a811106f2 0x30443785571d6e 0x1ec0d1802700be)) (q (w 0x2c001807500ee 0x64060802e8047 0x1dc03d804b0046 0x2c001801500ea) (w 0x2c700800b00e6 0x19c4a940198092 0x181c0af84e68047 0x26d42e083f90772))) (q (q (w 0x2fec4c687290846 0x38c4ba8099137e 0x2674011835f0a4a 0x5400289a90096) (w 0x2c00c86c90006 0x64022800b1c02 0x2682001c0070016 0x91418e400580c2)) (q (w 0x560cc89448017 0x7f406385750069 0x4e4055819c8033 0x2ffc2d640238a86) (w 0x123c21a80130ae6 0xdfc0eb84390716 0xc11586d70b8a 0xbe15c827a804f))))) (q (q (q (q (w 0xbb4227857d00f9 0x28a01ac00305ae 0x15dc00389d50a72 0x14c00389d50816) (w 0x1262db8878808b 0x19411980470301 0xe4c20982870b5a 0x15e4077837b05b2)) (q (w 0x152c17f858705b6 0x8ac022870101fe 0x1c44240478006 0x17e21685da8097) (w 0xdfc0eb8e8b0bb9 0xc11580450e02 0xc12f804680c3 0x134403140478096))) (q (q (w 0x11ac06d873280c7 0x5bc1d7406581a2 0x1d600180ba80e7 0x11203bc00713a1) (w 0x1fa03dc0770e42 0x26ac03d8955004e 0x1c04780450e02 0xc03940278006)) (q (w 0xf3c027807880e7 0x1e63a587b102d6 0x11a446d829b05dd 0x3ac11c807913ca) (w 0x263c13389c10842 0x1e618a812309fa 0x123c1308bff0025 0x75c030838b050a)))) (q (q (q (w 0x11438085c506fe 0x4e001822b00e6 0x8e4162805b0465 0x10840f380eb10be) (w 0x4c13389c100f2 0x1d403988a913a2 0x9c18a807b12aa 0x8ac003808f131e)) (q (w 0x1fa013c003008e 0x23c19689550026 0xc02380270662 0xf8c17c82fe80b7) (w 0x12ec5da87b1019e 0x232c42f863f079e 0x263c21081570212 0xc08440618006))) (q (q (w 0x1840f3885f00f7 0x16c4d582930246 0x274413389c11152 0x2554115801300ea) (w 0xcc4196808f131e 0x4e0018047004e 0xd3406c82b90465 0x92c036822b0752)) (q (w 0x15f44bd83ed0006 0xb5c115803500e6 0xc0038013127a 0x176a013c3a10027) (w 0xedc220840f086a 0xd600180450e02 0xd427b89030845 0x7ac013822b0462)))))))) (q (q (q (q (q (q (q (w 0xa82009c0030026 0x2522013c5ad00e2 0xd6001887904be 0x73c143801b00bd) (w 0x73c01780030456 0x44111806905b2 0xc1c1822b06fa 0x1a8c1e585dc8023)) (q (w 0xc1c1822b0d42 0x15646a686a48037 0x12f400f402f8006 0x116003899e803f) (w 0xb6a023c0030445 0xc17c405b8006 0x1c600182fe80bf 0x3ea03ac00301e9))) (q (q (w 0xc082407d8006 0x20e001821e80ff 0xdba044c00305ad 0xc1b9408b8006) (w 0x23e001834c811b 0xe22048c00306e9 0xc1c740958006 0x28e00183d4813b)) (q (w 0xa5a052c0030829 0xc23c40a78006 0x2b600184808157 0x6ba05ac00306b5) (w 0xc13040b78006 0x2ee00184aa8173 0x137a05fc0030981 0xc29140c18006)))) (q (q (q (w 0x336001852a818f 0x722069c0030a89 0xc0ab40d58006 0x376001855c81b3) (w 0x15ca070c0030add 0xc01440e38006 0x39600185828053 0x3fa073c0030251)) (q (w 0xc11540e98006 0x3b6001825e81d7 0x6d2078c0030499 0xc0f140f38006) (w 0x3be00180ee81eb 0x1b207bc00302e1 0xc227406d8006 0x3ee00182fc81f3))) (q (q (w 0xbb207ec00304e9 0xc13940ff8006 0x40e00181748203 0x452082c00302f5) (w 0xc0bc41078006 0xe00180ca8213 0x3bc1c18187004d 0x3aac481402781d6)) (q (w 0x31c21140b98172 0x1c53289d0818f 0xac02989d08197 0x4c4ce80cb1352) (w 0x32e003893c8057 0x3be358835718e1 0x2642085c11713a9 0x1a4c05c4015802a))))) (q (q (q (q (w 0x2e61c180eb049e 0x436159801f031d 0xe406b82770585 0x1ac407580130022) (w 0x154c05c40398706 0x12419889aa8173 0x31e0f580c681af 0x263c4428131004d)) (q (w 0xba013c049000e 0x30ac00d869b0d3e 0x1b4c1c1853d14b2 0x1c84085401b8b32) (w 0x56c015801304da 0x2a8c2d6402f8262 0xd2417180e50336 0xbc4aa8011153a))) (q (q (w 0x1b4c2cc826d0036 0x1c4c7853d0262 0x56c00980eb0056 0x1f1a00dc403004e) (w 0xbe442802781da 0xbc09180390f8d 0x12f427e8007131e 0x4c022802b0036)) (q (w 0x33403e813c8037 0x7442a085990186 0x26ac075888501da 0x1c840154039800e) (w 0x1c2bf810b0093 0x1f4033895480fb 0x2cc1a7407d800e 0xe64465811b028e)))) (q (q (q (w 0x7a40e88cad01aa 0x1140c888a9078a 0x3ba059c15b0026 0x1d2c01d8a390ffe) (w 0x1b140ed84bb0e9a 0x2704465885f00d6 0x42c649807b04ce 0x2cc4aa80330206)) (q (w 0x381c03e88a90322 0x1b4c2cc803902b6 0xac00389ab1392 0x6c2238013008a) (w 0x1ac003802680d7 0x11402484bc804f 0xb0a03ec06b0026 0x2a7403d88cb03c2))) (q (q (w 0x1f40d3810300f2 0x1c01388850ab6 0x6c223806b09fa 0x6e00980eb0056) (w 0x3434c84070bb9 0x4400482f30692 0x3ac00981310706 0x2ed2006c5990da6)) (q (w 0x2e9401d8055083e 0x99c4e080670322 0x28bc081863f0976 0x46c0f0800d131e) (w 0x42c465885f0d62 0x25540198c9300f6 0x272401c815b065a 0x11401580d7000e)))))) (q (q (q (q (q (w 0xba006c01b0026 0x1c2008c00d000e 0xa8415c8c43011e 0x18fc1c18109039e) (w 0x232c0f08ba5009e 0x19c06c82c30322 0x48c29281a700f6 0x10f4008815b065a)) (q (w 0x13f42658007004a 0x4c022801b001a 0x2bba006c05301d6 0xe9c38b87150cc2) (w 0xecc0fe82a28023 0x2994065401b8b42 0x2e40634027801a 0x4dc49e8a5701d6))) (q (q (w 0x360068013004e 0x542013c0070219 0x29418e8b950042 0x1c4ea809d048a) (w 0x3e403680eb0112 0xac390800d0db6 0x272c010c00d00b2 0xac0098bd50026)) (q (w 0x4c013402b878a 0x4e024802b0042 0x3400380f712a9 0x3600680590026) (w 0x105c0118697016d 0xc29d813913fe 0x3426a80e9012a 0x1d403f85ac8027)))) (q (q (q (w 0x1fc079805a8043 0x1fc07980708047 0x1de2015c0e30b5a 0x36ba017c36906b2) (w 0x1c4db40339626 0xee00689b48073 0x3426a80ab1a35 0x2ec0408ac48093)) (q (w 0x16b426e814513de 0x1b6c07f80fb016a 0x2212027c00d0112 0x20a029c95501da) (w 0xaa02cc7450eca 0x3401c406b8202 0xa0405f86a48073 0x135400186d30dee))) (q (q (w 0xf14003803d110a 0x26c00685e31a72 0x4c442400381ce 0xc04d8007007a) (w 0x1504058400381ce 0x9c00685e3078a 0x39c00180450096 0x1c2bb89d48007)) (q (w 0x56c2f1826c8027 0x1c00189ab13aa 0x27413440278026 0x296c2bf82af1152) (w 0x114013898f1962 0xc01c89ab0026 0x26c00389d50dee 0x2842001c00713aa))))) (q (q (q (q (w 0x2d3a001c003000e 0x2a009c5ad014e 0x2e36a8089077a 0x4e36a80210025) (w 0x2a4c07a81510115 0x92c190831d007e 0x22401180ad0026 0x13a009c00b0daa)) (q (w 0xf1420181d1013a 0x742013c0030016 0x4c0228027004a 0xf142f18d390006) (w 0x1f0c2894003801a 0x1c00189c113aa 0xe00389d10e42 0x11c2d6803f02a1))) (q (q (w 0x39a012c08900e6 0x25c00140278e42 0x21dc2bb80268073 0x7a013c0391106) (w 0x1c8401ec00314ca 0x9e01c8883004e 0x2aac08b853905a5 0x299401b40398006)) (q (w 0x268454b80a11302 0x340018039125e 0xf1c6d88002806f 0xde1e280370e02) (w 0x28ac2044039807a 0x1c841a1403d85a2 0x11e01c8003007f 0x26fc53282ad1351)))) (q (q (q (w 0x12e49d803b0132 0xdc01c80470e42 0x3f2013c003004e 0xc046808b01a6) (w 0xb201bc0270016 0xf140098a651c02 0x9c00180991a72 0xfc085402d801a)) (q (w 0xc36e802701ba 0x58441382348073 0x26a45fd87cb0d86 0x220c76882e50a3e) (w 0x29a453285c10c0e 0x25d404b88a707f2 0xc0c04c803b137e 0x37408586b1006e))) (q (q (w 0xb400186dd004e 0x42c3908039088e 0xc36e802701ba 0xb4406f87cc8007) (w 0x1212013c64305ee 0xb632380870972 0x1040268c77013d 0x324201bc1f9086e)) (q (w 0x334421540398b42 0x6240d2403b8b76 0x11ac1b480850e66 0xe1401b403f94c6) (w 0xda402c403780d2 0x10600e84831caa 0x9c19f88030085 0x190c35787cd003a))))))) (q (q (q (q (q (q (w 0x24c3b8401d85ee 0x8ec32d82b5073e 0x10400e40278bd2 0x20b403182f70f9a) (w 0x190c357875713be 0xee2a3803a803b 0x263c4db82f707e6 0x62a020c00d008a)) (q (w 0x1d74016846b005e 0x6342c687ba805f 0xfcc01784d10de2 0x1ff43f987f70076) (w 0x7440082d10082 0x27040be85c1004e 0x33c0108069006e 0x1bc50d89ab02a6))) (q (q (w 0x263c09083d30032 0x272403b8001008a 0x3c0ad893d136e 0x14c03d885f03ce) (w 0xc4aa80671152 0x12200cc00d000e 0x14d42cc86d31926 0x1ecc4178060803b)) (q (w 0x1abc21083cf0e32 0x111c0f389b70c86 0x217c02e84bb10ce 0x1940b24021801a) (w 0x1d4c4f2847d0812 0x17343dc87b10d12 0x48c02e81e71b5e 0xb54269872a805f)))) (q (q (q (w 0x1d3c20e8b1f06c2 0x27240648bb50e96 0x17422381e7136e 0xde006812310be) (w 0xac2c5805f0021 0x1ccc4f28031025a 0x1b441b0846b0f62 0x2bc4f383ce8023)) (q (w 0x344008858f083a 0x18c01783fd006e 0x111c32186af1392 0x270402e84bb10ce) (w 0x14c4aa81230042 0x26dc25b89df0006 0xe2015c00d10be 0xc4aa88cb1436))) (q (q (w 0xfdc20e8010805f 0x36b439380d101b6 0x1ecc3ec81651b5e 0x1b44017802b0e9a) (w 0xa4c09180211382 0x17400e8ceb1356 0x6422388670976 0x19c42f88a903ce)) (q (w 0x24f40ad807b001e 0x27244db805312aa 0xc0008077000e 0x92000c00d008a) (w 0x35041908a9301ea 0x22401186d50102 0x4c014806a8023 0x436a80111a72))))) (q (q (q (q (w 0x1c12000c00d008a 0x16c1a88219072e 0x30ac68d80bd01e2 0x270434d869d0dde) (w 0x14f400481310876 0x1ad42cc86d31926 0x19c062805302b6 0x26dc4e8864312aa)) (q (w 0xc0008007001e 0x52c01f4009801a 0x1ad42e08603004e 0x1e941ff802c8023) (w 0x163c4458e550022 0x27943fc88350b1a 0x15c02888cb0eba 0x1f2c3e88a950f9e))) (q (q (w 0x2e945ce80d90faa 0x149409182770576 0x2467589ab0996 0x1ad44bc89c9088e) (w 0x79c0ad8191127a 0x22a4029807b10be 0x2744321895500ce 0x4003800f136e)) (q (w 0x152004c00d0006 0x18fc1fc88670976 0x2744004898f145e 0x1ec033885f0322) (w 0x2554029815b136e 0x340018001000e 0xa408080a28003 0x255400086d50122)))) (q (q (q (w 0x249a000c003000e 0x25141bc81230182 0x38044378949128e 0x1b240d98a651b62) (w 0x264001894b129a 0x16b2003c00d0002 0x40405a80e1017a 0x22400580910052)) (q (w 0x2600086c9000e 0x1fe41f3858d0021 0x2e945708b9d0eba 0x1f2c3e8823f007a) (w 0x79c15d84cb0faa 0xddc4c081131132 0x147c1e688511176 0x1b0c2e082890c86))) (q (q (w 0x1ec00d8db100ce 0x25643018aab0012 0x261c00a89851312 0xc1a188751306) (w 0x380453280ed0132 0x2e0068001000e 0x41c3458379118d 0x5c004801b1b62)) (q (w 0x3b40018105006a 0x2c000800714ca 0x36c44ce400f801a 0x86407240118002) (w 0x33c4ef823d0f9a 0x11545da87b30f62 0x79c25d84210c86 0x264c00282891136)))))) (q (q (q (w 0x214c1bb8997132a 0x36c4033851f1442 0x2aac004807b0036 0xc00880a90d92) (w 0x47008a650132 0x34007800b000e 0x4004804a8007 0x16001800f0016)) (q (w 0x227c26581e70f31 0x7c35889a310ae 0x1ec00580030a5e 0x299400d837700ce) (w 0x3c0048001000e 0xcc42a4011801a 0x14bc00f837905ee 0x1ec04c80050152))) (q (q (w 0x1c532801b06ee 0xfe400780090002 0x34001800b0022 0x230c27288a0800b) (w 0xfe40028bf910b2 0x6c03383770022 0x1ac4297800900f6 0x3c00184e3003e)) (w 0x2640038a650016 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h20 h64 h81 h92 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u112 Z816 112),Z1730,Z2647⟩,⟨⟨Z190,Z3935,Z190,Z190⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨Z502,(R Z4028 u20 20),Z502,Z502⟩,(R (R Z1340 u92 92) u122 122),Z2172,Z3158⟩,⟨⟨(R Z615 u92 92),Z4103,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1540,(R u110 Z2372 110),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z906 u20 20),Z1773,Z2683⟩,⟨⟨(R Z352 u69 69),Z3954,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z521,(R Z4046 u120 120),Z521,Z521⟩,(R Z1391 u92 92),Z2225,(R u64 Z3279 64)⟩,⟨⟨(R Z670 u69 69),Z4122,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1577 u63 63),(R u127 (R u112 Z2418 112) 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z957 u20 20),Z1814,Z2753⟩,⟨⟨(R u65 Z440 65),Z3973,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R u112 Z2048 112),(R u57 Z3003 57)⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,(R u85 Z1475 85),(R u112 Z2256 112),Z3399⟩,⟨⟨Z747,Z4151,Z747,Z747⟩,(R u127 Z1599 127),(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,Z1028,Z1866,(R u127 Z2850 127)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,(R u121 Z1280 121),Z2112,(R u64 Z3070 64)⟩,⟨⟨Z573,Z4083,Z573,Z573⟩,Z1514,(R u110 (R u101 Z2304 101) 110),Z3465⟩,⟨Z782,Z1659,(R Z2593 u122 122),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u112 Z821 112),Z1752,Z2652⟩,⟨⟨Z285,Z3940,Z285,Z285⟩,(R u85 Z1105 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z2926 57)⟩,⟨⟨Z507,(R Z4032 u20 20),Z507,Z507⟩,Z1362,Z2192,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1544,(R u110 Z2380 110),Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3870,(R u65 Z69 65),(R u65 Z69 65)⟩,Z923,Z1785,Z2693⟩,⟨⟨Z400,Z3958,Z400,Z400⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u57 Z2948 57)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,Z1397,Z2232,Z3318⟩,⟨⟨(R Z697 u46 46),(R Z4129 u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1584,Z2426,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1821,Z2770⟩,⟨⟨(R u65 Z449 65),(R Z3977 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1231 u120 120),Z2064,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z556,Z4069,Z556,Z556⟩,(R u85 Z1488 85),(R u112 Z2261 112),Z3412⟩,⟨⟨Z754,Z4156,Z754,Z754⟩,(R u64 Z1610 64),Z2541,Z3683⟩⟩,⟨⟨⟨Z177,(R Z3922 u20 20),Z177,Z177⟩,(R Z1040 u92 92),(R u37 Z1882 37),Z2862⟩,⟨⟨Z479,Z4011,Z479,Z479⟩,Z1305,(R Z2139 u46 46),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z589,Z4089,Z589,Z589⟩,Z1520,(R u101 Z2322 101),Z3493⟩,⟨Z789,(R u37 (R u1 Z1678 1) 37),Z2616,Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3830,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z836 1) 21),Z1757,Z2659⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,(R u85 Z1110 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2935 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,Z1366,Z2196,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,Z1549,(R (R Z2406 u48 48) u63 63),Z3577⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z929,Z1798,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z404,Z3964,Z404,Z404⟩,(R u85 Z1171 85),Z2009,(R u57 Z2952 57)⟩,⟨⟨Z541,Z4055,Z541,Z541⟩,Z1404,Z2239,Z3325⟩,⟨⟨(R u110 Z707 110),Z4142,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u127 Z1588 127),(R u112 (R u110 Z2465 110) 112),Z3652⟩⟩,⟨⟨⟨Z146,Z3906,Z146,Z146⟩,Z980,Z1841,Z2798⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,Z1500,Z2265,Z3437⟩,⟨⟨Z773,(R Z4162 u120 120),Z773,Z773⟩,Z1640,Z2565,Z3712⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u64 Z2873 64)⟩,⟨⟨Z489,(R Z4019 u20 20),Z489,Z489⟩,Z1312,(R Z2143 u46 46),(R u57 Z3111 57)⟩,⟨⟨Z595,Z4093,Z595,Z595⟩,Z1529,(R u110 Z2361 110),Z3517⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),Z2630,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,Z1763,Z2676⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1384,Z2220,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z660,Z4118,Z660,Z660⟩,Z1553,(R u127 (R u112 Z2414 112) 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z415 1),Z3968,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1213,Z2027,(R u57 Z2956 57)⟩,⟨⟨Z545,Z4060,Z545,Z545⟩,Z1413,Z2252,Z3337⟩,⟨⟨Z734,Z4146,Z734,Z734⟩,(R u127 Z1595 127),(R u112 (R u110 Z2474 110) 112),Z3660⟩⟩,⟨⟨⟨Z154,Z3911,Z154,Z154⟩,(R Z988 u81 81),Z1846,Z2812⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,Z1510,Z2269,Z3454⟩,⟨Z777,(R (R Z1655 u92 92) u128 128),(R Z2588 u122 122),Z3718⟩⟩,⟨⟨⟨Z186,Z3930,Z186,Z186⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u57 Z2916 57)⟩,⟨⟨Z497,(R Z4023 u20 20),Z497,Z497⟩,(R (R Z1336 u92 92) u122 122),(R u110 Z2161 110),(R u121 Z3137 121)⟩,⟨⟨Z606,Z4097,Z606,Z606⟩,Z1536,(R u112 (R u110 Z2368 110) 112),Z3525⟩,⟨(R u112 Z810 112),Z1726,Z2643,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z817,Z1732,Z2648⟩,⟨⟨Z258,(R Z3936 u120 120),Z258,Z258⟩,(R u21 Z1085 21),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z504,(R Z4029 u20 20),Z504,Z504⟩,Z1341,Z2187,(R u64 Z3160 64)⟩,⟨⟨(R Z616 u92 92),Z4104,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1541,(R u110 Z2373 110),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1774,Z2687⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,(R Z1392 u92 92),Z2226,(R u64 Z3282 64)⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1580,(R u127 Z2420 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3898,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z959 u20 20),Z1815,Z2764⟩,⟨⟨(R u65 Z441 65),Z3974,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R u112 Z2052 112),(R u57 Z3013 57)⟩,⟨⟨Z551,Z4066,Z551,Z551⟩,(R u85 Z1481 85),Z2258,Z3401⟩,⟨⟨Z749,Z4152,Z749,Z749⟩,Z1600,Z2511,Z3670⟩⟩,⟨⟨⟨Z173,Z3918,Z173,Z173⟩,(R Z1036 u92 92),Z1868,(R u127 Z2852 127)⟩,⟨⟨Z475,Z4003,Z475,Z475⟩,Z1288,Z2117,Z3076⟩,⟨⟨Z586,Z4084,Z586,Z586⟩,Z1517,(R u110 (R u101 Z2310 101) 110),Z3467⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),Z2594,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u112 Z822 112),Z1753,Z2653⟩,⟨⟨Z287,Z3941,Z287,Z287⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z508,Z4034,Z508,Z508⟩,Z1363,Z2193,(R u127 Z3252 127)⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,Z1545,Z2382,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3872,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,Z1788,(R Z2694 u120 120)⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u57 Z2949 57)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,Z1398,Z2233,Z3319⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,Z1585,(R u127 Z2427 127),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1828,Z2771⟩,⟨⟨(R u65 Z450 65),Z3978,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1232 u120 120),(R u57 Z2067 57),(R u121 Z3027 121)⟩,⟨⟨Z557,Z4071,Z557,Z557⟩,(R u85 Z1490 85),(R u112 Z2262 112),Z3432⟩,⟨⟨Z756,Z4157,Z756,Z756⟩,Z1627,Z2560,Z3707⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u64 Z2867 64)⟩,⟨⟨Z480,Z4013,Z480,Z480⟩,Z1309,(R Z2140 u46 46),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z590,Z4090,Z590,Z590⟩,Z1521,(R u112 (R u110 Z2356 110) 112),Z3495⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2618,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z842 1) 21),Z1758,Z2661⟩,⟨⟨Z308,Z3946,Z308,Z308⟩,(R u85 Z1111 85),(R u110 (R u101 Z1940 101) 110),(R u121 Z2936 121)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1367,Z2217,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z648,Z4114,Z648,Z648⟩,Z1550,(R u112 Z2409 112),Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z930 u81 81),Z1799,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z405,Z3965,Z405,Z405⟩,Z1180,Z2011,(R u57 Z2953 57)⟩,⟨⟨Z542,Z4057,Z542,Z542⟩,Z1406,Z2243,Z3327⟩,⟨⟨(R u110 Z715 110),Z4143,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u127 Z1589 127),(R u112 Z2468 112),Z3653⟩⟩,⟨⟨⟨Z148,Z3907,Z148,Z148⟩,Z982,Z1842,(R Z2802 u120 120)⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z561,(R Z4075 u120 120),Z561,Z561⟩,Z1503,(R u112 Z2266 112),Z3439⟩,⟨⟨Z774,(R Z4163 u120 120),Z774,Z774⟩,Z1646,Z2567,Z3713⟩⟩,⟨⟨⟨Z182,Z3927,Z182,Z182⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u64 Z2874 64)⟩,⟨⟨Z491,(R Z4020 u20 20),Z491,Z491⟩,Z1313,(R u110 Z2150 110),(R u57 Z3112 57)⟩,⟨⟨Z596,Z4094,Z596,Z596⟩,Z1530,(R u110 Z2365 110),Z3521⟩,⟨(R u112 Z807 112),Z1712,Z2639,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1765,Z2677⟩,⟨⟨Z344,Z3950,Z344,Z344⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,(R Z1388 u92 92),Z2221,(R u127 Z3263 127)⟩,⟨⟨(R Z666 u69 69),Z4119,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1559,(R u112 Z2415 112),Z3610⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3891,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1809,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z429,Z3969,Z429,Z429⟩,Z1214,Z2030,Z2999⟩,⟨⟨Z546,(R Z4061 u120 120),Z546,Z546⟩,(R u21 Z1449 21),Z2253,Z3339⟩,⟨⟨Z737,Z4148,Z737,Z737⟩,Z1596,(R u112 (R u110 Z2476 110) 112),Z3661⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,Z1019,Z1848,Z2813⟩,⟨⟨Z470,Z3993,Z470,Z470⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1511,Z2273,Z3456⟩,⟨Z778,(R Z1656 u128 128),(R Z2589 u122 122),Z3721⟩⟩,⟨⟨⟨Z187,Z3932,Z187,Z187⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R u57 Z2917 57)⟩,⟨⟨Z499,(R Z4024 u20 20),Z499,Z499⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z612 u92 92),Z4098,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1537,(R u112 (R u110 Z2369 110) 112),Z3536⟩,⟨Z811,Z1727,Z2644,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u112 Z819 112),Z1734,Z2649⟩,⟨⟨Z261,Z3937,Z261,Z261⟩,(R u85 Z1103 85),(R Z1931 u46 46),(R u57 Z2924 57)⟩,⟨⟨Z505,(R (R Z4030 u20 20) u120 120),Z505,Z505⟩,Z1352,Z2188,(R Z3183 u46 46)⟩,⟨⟨(R Z617 u92 92),Z4106,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1542,(R u110 Z2374 110),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z1775,Z2688⟩,⟨⟨Z378,Z3956,Z378,Z378⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1393,Z2227,(R u64 (R (R Z3288 u48 48) u63 63) 64)⟩,⟨⟨Z692,Z4126,Z692,Z692⟩,Z1582,Z2421,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,Z1817,Z2765⟩,⟨⟨(R u65 Z443 65),Z3975,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R u112 Z2055 112),(R u57 Z3014 57)⟩,⟨⟨Z554,Z4067,Z554,Z554⟩,(R u85 Z1482 85),Z2259,Z3408⟩,⟨⟨Z751,(R Z4154 u120 120),Z751,Z751⟩,Z1606,(R u121 Z2516 121),Z3672⟩⟩,⟨⟨⟨Z175,Z3919,Z175,Z175⟩,(R Z1037 u92 92),Z1869,(R Z2855 u120 120)⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,Z1299,Z2132,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z587,Z4087,Z587,Z587⟩,Z1518,(R u110 (R u101 Z2311 101) 110),Z3488⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2604,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u112 Z823 112),Z1754,Z2655⟩,⟨⟨(R Z296 u69 69),(R Z3943 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2928 57)⟩,⟨⟨Z510,Z4035,Z510,Z510⟩,Z1364,Z2194,(R u127 Z3255 127)⟩,⟨⟨Z622,(R Z4110 u120 120),Z622,Z622⟩,Z1546,Z2395,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,Z925,Z1796,(R Z2695 u120 120)⟩,⟨⟨Z402,Z3961,Z402,Z402⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u57 Z2950 57)⟩,⟨⟨Z532,Z4053,Z532,Z532⟩,Z1400,Z2237,Z3321⟩,⟨⟨(R u110 Z701 110),Z4131,(R u110 Z701 110),(R u110 Z701 110)⟩,(R u127 Z1586 127),(R u127 Z2428 127),Z3649⟩⟩,⟨⟨⟨Z139,Z3904,Z139,Z139⟩,Z971,Z1834,Z2796⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,Z1235,(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨⟨Z558,Z4072,Z558,Z558⟩,(R u85 Z1493 85),Z2263,Z3433⟩,⟨⟨Z763,Z4158,Z763,Z763⟩,Z1634,Z2562,Z3708⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u64 Z2868 64)⟩,⟨⟨Z486,(R Z4017 u20 20),Z486,Z486⟩,Z1310,Z2141,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z591,Z4091,Z591,Z591⟩,Z1524,(R u112 (R u110 Z2358 110) 112),Z3503⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),Z2619,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z847 1) 21),Z1760,Z2664⟩,⟨⟨Z309,Z3947,Z309,Z309⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,Z1379,Z2218,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,Z1551,(R u127 (R u112 Z2411 112) 127),Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z932 u81 81),Z1800,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z406,Z3966,Z406,Z406⟩,Z1192,Z2021,(R u57 Z2954 57)⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,Z1407,(R u112 Z2250 112),Z3328⟩,⟨⟨Z718,(R Z4144 u120 120),Z718,Z718⟩,Z1591,(R u112 Z2470 112),Z3656⟩⟩,⟨⟨⟨Z150,Z3908,Z150,Z150⟩,(R Z983 u81 81),Z1843,(R Z2803 u120 120)⟩,⟨⟨Z465,Z3987,Z465,Z465⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z562,Z4076,Z562,Z562⟩,Z1506,(R u112 Z2267 112),Z3451⟩,⟨⟨Z775,Z4165,Z775,Z775⟩,(R Z1653 u92 92),Z2579,Z3715⟩⟩,⟨⟨⟨Z183,Z3928,Z183,Z183⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u57 Z2914 57)⟩,⟨⟨Z495,(R Z4021 u20 20),Z495,Z495⟩,Z1314,Z2152,(R Z3129 u63 63)⟩,⟨⟨Z602,(R Z4095 u120 120),Z602,Z602⟩,Z1532,(R u112 (R u110 Z2366 110) 112),Z3522⟩,⟨Z808,Z1723,Z2641,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1770,Z2681⟩,⟨⟨(R Z349 u69 69),Z3951,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),Z1983,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R Z1389 u92 92),Z2222,(R u64 Z3275 64)⟩,⟨⟨(R Z668 u69 69),(R Z4120 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1565,(R u127 (R u112 Z2416 112) 127),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,Z955,Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3970,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R u112 Z2042 112),(R u57 Z3001 57)⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,(R u21 Z1452 21),(R u112 Z2254 112),Z3341⟩,⟨⟨Z743,Z4149,Z743,Z743⟩,(R u127 Z1597 127),(R (R u112 Z2486 112) u128 128),Z3663⟩⟩,⟨⟨⟨Z159,(R Z3914 u120 120),Z159,Z159⟩,Z1022,Z1854,(R Z2830 u63 63)⟩,⟨⟨Z471,Z3995,Z471,Z471⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z3052⟩,⟨⟨Z567,Z4081,Z567,Z567⟩,Z1512,(R u37 Z2290 37),Z3458⟩,⟨Z779,(R (R Z1657 u92 92) u128 128),(R Z2591 u122 122),Z3722⟩⟩,⟨⟨⟨Z188,Z3933,Z188,Z188⟩,Z1076,(R u101 Z1901 101),(R u57 Z2918 57)⟩,⟨⟨Z500,(R Z4026 u20 20),Z500,Z500⟩,(R (R Z1338 u92 92) u122 122),Z2170,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,Z1538,(R u112 (R u110 Z2370 110) 112),Z3539⟩,⟨(R u112 Z813 112),Z1728,Z2645,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z820,Z1750,Z2650⟩,⟨⟨Z262,Z3938,Z262,Z262⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z506,(R Z4031 u20 20),Z506,Z506⟩,Z1358,Z2191,(R u110 Z3204 110)⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1543,(R u110 Z2375 110),Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,Z1782,Z2689⟩,⟨⟨Z379,(R Z3957 u120 120),Z379,Z379⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u57 Z2947 57)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,Z1395,Z2231,Z3317⟩,⟨⟨(R Z694 u46 46),Z4128,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u127 Z1583 127),(R u127 Z2425 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1818,Z2767⟩,⟨⟨(R u65 Z447 65),Z3976,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1230 u120 120),(R Z2060 u120 120),(R u57 Z3015 57)⟩,⟨⟨Z555,Z4068,Z555,Z555⟩,(R u85 Z1487 85),(R u112 Z2260 112),Z3410⟩,⟨⟨Z753,(R Z4155 u120 120),Z753,Z753⟩,Z1609,(R Z2537 u81 81),Z3674⟩⟩,⟨⟨⟨Z176,Z3920,Z176,Z176⟩,(R Z1039 u92 92),Z1870,(R u64 Z2861 64)⟩,⟨⟨Z478,(R Z4009 u120 120),Z478,Z478⟩,Z1302,(R Z2138 u46 46),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z588,Z4088,Z588,Z588⟩,Z1519,(R u101 Z2317 101),Z3491⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),Z2615,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z824,Z1755,Z2658⟩,⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z2929 57)⟩,⟨⟨Z511,Z4036,Z511,Z511⟩,Z1365,Z2195,(R u127 Z3257 127)⟩,⟨⟨Z645,Z4111,Z645,Z645⟩,Z1547,Z2400,Z3574⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,Z927,Z1797,(R Z2696 u120 120)⟩,⟨⟨Z403,(R Z3963 u20 20),Z403,Z403⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z2951 57)⟩,⟨⟨Z539,Z4054,Z539,Z539⟩,Z1401,Z2238,Z3322⟩,⟨⟨(R u110 Z704 110),Z4141,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1587,(R u112 (R u110 Z2462 110) 112),Z3651⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z972,Z1839,Z2797⟩,⟨⟨Z459,(R Z3981 u20 20),Z459,Z459⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z3029 121)⟩,⟨⟨Z559,Z4073,Z559,Z559⟩,Z1496,Z2264,Z3436⟩,⟨⟨Z772,Z4159,Z772,Z772⟩,Z1635,Z2563,Z3710⟩⟩,⟨⟨⟨Z180,Z3925,Z180,Z180⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u64 Z2870 64)⟩,⟨⟨Z488,(R Z4018 u20 20),Z488,Z488⟩,Z1311,(R Z2142 u46 46),Z3105⟩,⟨⟨Z592,Z4092,Z592,Z592⟩,Z1527,(R u112 (R u110 Z2359 110) 112),Z3505⟩,⟨Z805,(R u101 (R u65 Z1703 65) 101),Z2626,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z849 1) 21),Z1761,Z2675⟩,⟨⟨Z333,Z3948,Z333,Z333⟩,Z1129,Z1958,(R u121 Z2938 121)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1381,Z2219,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z656,Z4117,Z656,Z656⟩,Z1552,(R u112 Z2413 112),Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z934 u81 81),Z1801,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3967,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2024,(R u57 Z2955 57)⟩,⟨⟨Z544,Z4059,Z544,Z544⟩,Z1410,Z2251,Z3331⟩,⟨⟨Z724,Z4145,Z724,Z724⟩,(R u127 Z1592 127),(R u112 (R u110 Z2472 110) 112),Z3658⟩⟩,⟨⟨⟨Z152,Z3910,Z152,Z152⟩,(R Z985 u81 81),Z1844,Z2806⟩,⟨⟨Z466,Z3989,Z466,Z466⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨Z563,Z4077,Z563,Z563⟩,Z1507,(R u112 Z2268 112),Z3452⟩,⟨Z776,(R (R Z1654 u92 92) u128 128),Z2580,Z3716⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u57 Z2915 57)⟩,⟨⟨Z496,(R Z4022 u20 20),Z496,Z496⟩,Z1331,Z2158,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z604,(R Z4096 u120 120),Z604,Z604⟩,Z1533,(R u112 (R u110 Z2367 110) 112),Z3524⟩,⟨Z809,Z1724,Z2642,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z904 u20 20),Z1771,Z2682⟩,⟨⟨(R Z350 u69 69),Z3953,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1154,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,(R Z1390 u92 92),Z2223,(R u64 Z3277 64)⟩,⟨⟨(R Z669 u69 69),Z4121,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1570,(R u112 Z2417 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R u112 Z2046 112),(R u57 Z3002 57)⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,(R u21 Z1462 21),(R u112 Z2255 112),Z3351⟩,⟨⟨Z745,(R Z4150 u120 120),Z745,Z745⟩,(R u127 Z1598 127),Z2488,Z3665⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3915,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1025,Z1865,(R u127 Z2849 127)⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u64 Z3069 64)⟩,⟨⟨Z568,Z4082,Z568,Z568⟩,Z1513,(R Z2299 u46 46),Z3462⟩,⟨Z780,(R (R Z1658 u92 92) u128 128),(R Z2592 u122 122),Z3724⟩⟩,⟨⟨⟨Z189,Z3934,Z189,Z189⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨Z501,(R Z4027 u20 20),Z501,Z501⟩,(R Z1339 u122 122),Z2171,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z614 u92 92),Z4100,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1539,(R u112 (R u110 Z2371 110) 112),Z3543⟩,⟨Z815,Z1729,Z2646,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
