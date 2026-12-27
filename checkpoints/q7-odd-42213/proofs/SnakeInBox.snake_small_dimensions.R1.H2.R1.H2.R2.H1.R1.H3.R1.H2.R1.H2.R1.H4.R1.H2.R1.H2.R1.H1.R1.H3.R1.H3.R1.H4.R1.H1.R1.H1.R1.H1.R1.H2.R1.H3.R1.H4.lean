import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2696278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562780467216) (lf 57349) (lf 57349)) (lf 53330676293649) (lf 1441187619047702576) (lf 57731273269289)) (node (node (lf 40134926082057) (lf 126454441230366) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241161) (lf 12101532526851584983048) (lf 13577312605488510992432)) (node (node (lf 10268876947) (lf 2064564) (lf 10268876947) (lf 10268876947)) (lf 11745419407) (lf 53331750395977) (lf 3178765)) (node (node (lf 6789122479188201341064) (lf 15302656096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 2072781) (lf 3457353))) (node (node (node (lf 873787397950718084) (lf 10939990040) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 9445602264933595480224) (lf 1049465172316979368)) (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 647235) (lf 1892535)) (node (node (lf 30238247673875) (lf 13087801408) (lf 30238247673875) (lf 30238247673875)) (lf 62125695639569) (lf 132505178579145) (lf 3522841)) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (lf 1423171021246398492) (lf 123710025195735) (lf 3318163))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 15369543813) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 7315497029) (lf 141304359002337)) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 1761367) (lf 3195179)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 193520556818512) (lf 3285391))) (node (node (node (lf 13355835527) (lf 15771861020) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 127008023060679) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 100949364644900102929432590) (lf 3195139)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 170428463505446) (lf 15101272217) (lf 3326269)) (node (lf 53328528793629) (lf 106115691372719) (lf 129757741613220) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 117657408552976) (lf 548871) (lf 548871)) (lf 88521357598865) (lf 106115691421873) (lf 7047028777)) (node (node (lf 84122371432583) (lf 16912728094) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 119310502125765) (lf 141303419314353)) (node (node (lf 86321931657349) (lf 13087719478) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 62128917192777) (lf 3293455)) (node (node (lf 7969822190145161576584) (lf 131956428636256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1826911) (lf 3244363))) (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 565315) (lf 909419)) (node (node (lf 7379454313395251101828) (lf 14362001443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 385069) (lf 1679555) (lf 17249050813)) (node (node (lf 47830836387863) (lf 15302393920) (lf 47830836387863) (lf 47830836387863)) (lf 91882494649641645491191824) (lf 132505178579089) (lf 3178789)) (node (node (lf 33537319477269) (lf 2064619) (lf 33537319477269) (lf 33537319477269)) (lf 139100906021045) (lf 140202833862863) (lf 3490145))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 56630151028807) (lf 1957999)) (node (node (lf 113811198713999) (lf 17046986878) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 13758931085) (lf 141304358772929)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 7084346957107568115856) (lf 188022327394326) (lf 3326251)) (node (lf 105014032031887) (lf 69823350956087) (lf 1585320401457250336) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 118211393151111) (lf 140203773452463)) (node (node (lf 1812127763) (lf 12215287862) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 14966972615) (lf 3293443)) (node (node (lf 1261021641035644936) (lf 15772221512) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819292311) (lf 1794139) (lf 3440961)) (node (lf 35736342749201) (lf 140200686117039) (lf 1612349146718330950) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 9664552976) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 141300197744817) (lf 132506789404873)) (node (node (lf 110511187370119) (lf 1474595) (lf 110511187370119) (lf 110511187370119)) (lf 101716705222821) (lf 128107668906121) (lf 8892402629997261095088)) (node (node (lf 10268876933) (lf 15302311990) (lf 10268876933) (lf 10268876933)) (lf 62125695688745) (lf 101553310987325458780586000) (lf 3277077)) (node (node (lf 87421711769747) (lf 1867883) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 53332690001999) (lf 3178833))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 1368227) (lf 1613893) (lf 62129722466349)) (node (node (lf 95118293082253) (lf 1867811) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 1794255) (lf 69826438225983)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783057) (lf 8855446076609906966728) (lf 3227943)) (node (node (lf 10478020867438799912972) (lf 139654083887216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115557073053) (lf 140202699612319) (lf 3424615))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 56630687948871) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 11274838056) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 1695823) (lf 141303419248833)) (node (node (lf 118209782145171) (lf 1925315) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 14564384919) (lf 3309873)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 9445746397715736690848) (lf 3375481))) (node (node (node (lf 40134925950983) (lf 100066161770526) (lf 40134925950983) (lf 40134925950983)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 9372022478413690945710)) (node (node (lf 84672462880915) (lf 13423247432) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 14966972559) (lf 3482023)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974313) (lf 14967070875) (lf 3178821)) (node (lf 35736342732825) (lf 105015642808479) (lf 1612349146650951718) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 139647641436176) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 141300197695649) (lf 132506789388457)) (node (node (lf 110510650499205) (lf 12885426211) (lf 110510650499205) (lf 110510650499205)) (lf 128105521225897) (lf 8560262138234951729288) (lf 2089191)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (lf 35737416605713) (lf 132506252353743) (lf 3375385)) (node (node (lf 120407194820755) (lf 17047519358) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 69825498701855) (lf 3473751))) (node (node (node (lf 13221568645) (lf 10201423896) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 15369576645) (lf 132507057823917)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 1053962173398220994) (lf 1720444884026638398)) (node (node (lf 84023517546408279781031942) (lf 13423370312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 1777813) (lf 3424553)) (node (lf 12684894365) (lf 139100905971885) (lf 9371954918371161194702) (lf 3309933))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 110621361578709332567638062)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 6375989319) (lf 1157564758318907584)) (node (node (lf 118209782145159) (lf 2064579) (lf 118209782145159) (lf 118209782145159)) (lf 103366241058964) (lf 14564384921) (lf 3506487)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 130307497435301) (lf 3473785))) (node (node (node (lf 40134925950981) (lf 109961766567966) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707295297670) (lf 57729259986953) (lf 62129856716849)) (node (node (lf 1243006692703223812) (lf 15436513382) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 11879702695) (lf 53331750412361) (lf 3178761)) (node (node (lf 119309428007063) (lf 15772336214) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 1843405) (lf 3227975)) (node (lf 53330676293661) (lf 9371810785588751548590) (lf 62129454243913) (lf 10939924496))))) (node (node (node (node (node (lf 286725) (lf 9664225296) (lf 286725) (lf 286725)) (lf 88521357631641) (lf 1441187619047702560) (lf 7584161865)) (node (node (lf 79790579942186610048679940) (lf 10604077086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 57727649128457) (lf 12101532530700077023240) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 17047126142) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 62127843418185) (lf 3293453)) (node (node (lf 7969714099905612644488) (lf 126458870415456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845495992488) (lf 1679517) (lf 3490121))) (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 9445602264933327044768) (lf 1080992019110232232)) (node (node (lf 110511187435657) (lf 1597603) (lf 110511187435657) (lf 110511187435657)) (lf 8560118005452542083208) (lf 745551) (lf 1761463)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446929) (lf 114912724066449) (lf 3522845)) (node (node (lf 1286173) (lf 16107044971) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 140202833862875) (lf 3375457))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 8412634141899923931268) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 2064419) (lf 113809185431687) (lf 113809185431687)) (lf 1053944579064430754) (lf 1712333) (lf 141304359002305)) (node (node (lf 100615985504407) (lf 1867843) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 52232641372183) (lf 3244331)) (node (lf 86441664369572614550798350) (lf 69823350956091) (lf 1585320401457250336) (lf 3309935))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 118210990497927) (lf 140203907735759)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 14027448519) (lf 3227907)) (node (node (lf 18143619768341) (lf 15302459464) (lf 18143619768341) (lf 18143619768341)) (lf 170428463505430) (lf 14564270233) (lf 3326271)) (node (lf 18144022437905) (lf 106115691372703) (lf 1062977070777794724) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 123154966773776) (lf 548883) (lf 548883)) (lf 106113677910169) (lf 106115691421857) (lf 132506789404901)) (node (node (lf 92918464454791) (lf 139648580960286) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 110514274869385) (lf 132506789224625)) (node (node (lf 99516339658901) (lf 109963377180726) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715618958) (lf 53331750363153) (lf 3440913)) (node (node (lf 7969822190145161560200) (lf 16913268832) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228358203) (lf 53332690034775) (lf 3293515))) (node (node (node (lf 4630585349) (lf 10201096216) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 581699) (lf 1941739)) (node (node (lf 7379454317793297612932) (lf 14362632278) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 483373) (lf 1794253) (lf 16980484285)) (node (node (lf 30238247673863) (lf 126456722931776) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783081) (lf 132506252353737) (lf 3227941)) (node (node (lf 85835946946058649289785356) (lf 17046683755) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115557138605) (lf 123710025097375) (lf 3514795))) (node (node (node (lf 2617319431) (lf 12080873500) (lf 2617319431) (lf 2617319431)) (lf 8412490009117514285188) (lf 56630687899719) (lf 69826572574823)) (node (node (lf 96217938911367) (lf 12080971816) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 1941709) (lf 141304224686305)) (node (node (lf 118209782161559) (lf 876611) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 3522863)) (node (lf 122608365592731) (lf 69823350956079) (lf 193520556703776) (lf 3457393))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 8486466157489772093634) (lf 140203773255855)) (node (node (lf 10134659219) (lf 12886376512) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 16040714439) (lf 3326211)) (node (node (lf 1261025489527685128) (lf 131954818023496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12282290327) (lf 190221820583962) (lf 3506497)) (node (lf 53328528793617) (lf 140200686117023) (lf 1612349146718330918) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 106115557105825) (lf 132506789404841)) (node (node (lf 110512261111943) (lf 1474723) (lf 110512261111943) (lf 110512261111943)) (lf 97318121808009) (lf 8560262142083443769540) (lf 9445818464107209818288)) (node (node (lf 12147957909) (lf 126456051843126) (lf 12147957909) (lf 12147957909)) (lf 62126769446959) (lf 123709085573321) (lf 3293461)) (node (node (lf 102815008792731) (lf 1925348) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 69825498701911) (lf 3211601))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 1459208065340948484) (lf 1639370194860736556)) (node (node (lf 112710479126669) (lf 1867939) (lf 112710479126669) (lf 112710479126669)) (lf 1417379) (lf 1925327) (lf 210015244632158)) (node (node (lf 47832447049751) (lf 16913006656) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 8265082710607389065360) (lf 3309863)) (node (node (lf 88521223397517) (lf 17047715966) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472877) (lf 122609976598687) (lf 3457383))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (lf 30239321546759) (lf 56630687883271) (lf 69826572574767)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 7315234829) (lf 5436465223) (lf 1157564759124345056)) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (lf 103366442524836) (lf 999917878962077846) (lf 3359031)) (node (lf 8191210140627843104910) (lf 69823216672799) (lf 130307766132933) (lf 3408249))) (node (node (node (lf 13745036271621) (lf 105563719991326) (lf 13745036271621) (lf 13745036271621)) (lf 8486322024707362447522) (lf 1646665) (lf 1974385)) (node (node (lf 1220629) (lf 14362771542) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 16040714383) (lf 3514795)) (node (node (lf 119307817394327) (lf 15302574166) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 1843419) (lf 3227973)) (node (lf 53328528777241) (lf 140200551833759) (lf 1071984270166769830) (lf 85771570872336)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 106113677861009) (lf 7121298999747529801888) (lf 128108474212521)) (node (node (lf 92919001325701) (lf 12886237248) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289417) (lf 8560262142083443769480) (lf 2089175)) (node (node (lf 12147925125) (lf 16912924726) (lf 12147925125) (lf 12147925125)) (lf 62126769446957) (lf 123709085573265) (lf 3424537)) (node (node (lf 837756402579759250) (lf 15772467302) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026781) (lf 69825364451415) (lf 3490135))) (node (node (node (lf 10000375941) (lf 15771828248) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 13490495621) (lf 139104396091597)) (node (node (lf 1171471) (lf 1335403) (lf 1171471) (lf 1171471)) (lf 1532079) (lf 1679437) (lf 141304358756543)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 14564237461) (lf 3457321)) (node (lf 10537312397) (lf 139100905971869) (lf 8265145767599913156766) (lf 3342701))) (node (node (node (lf 13355786375) (lf 15302098972) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 118211393167559) (lf 110621361574202983892762670)) (node (node (lf 7674566190327676371080) (lf 15302197288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 7449731143) (lf 1157563658807279808)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 123709622509769) (lf 3522871)) (node (lf 18144022470681) (lf 106115691405495) (lf 129757943210180) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 117658348077086) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 57729796874249) (lf 62129722499121)) (node (node (lf 1243008891726479364) (lf 1474667) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819243183) (lf 62127843434569) (lf 3211529)) (node (node (lf 119307817394313) (lf 131955757547606) (lf 119307817394313) (lf 119307817394313)) (lf 106115288703145) (lf 2072801) (lf 3342663)) (node (lf 35736342700049) (lf 1581121) (lf 62129454243881) (lf 92368640737296))))) (node (node (node (node (node (lf 548869) (lf 13087408144) (lf 548869) (lf 548869)) (lf 88521357631633) (lf 1441187619047604256) (lf 7584161833)) (node (node (lf 79791760533807327459983364) (lf 15771877406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929636) (lf 12101532530700077006856) (lf 13577312604388730732592)) (node (node (lf 10537312403) (lf 105565330604086) (lf 10537312403) (lf 10537312403)) (lf 12819226767) (lf 62128917192781) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 15033262176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 833265998702641304) (lf 2072733) (lf 3162443))) (node (node (node (lf 872488965) (lf 12080840728) (lf 872488965) (lf 872488965)) (lf 8265006124671624773776) (lf 9445602263833815416992) (lf 1925227)) (node (node (lf 110512261177481) (lf 13422362659) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 3080296)) (node (node (lf 17044108140551) (lf 117660629778496) (lf 17044108140551) (lf 17044108140551)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 3490079)) (node (node (lf 18143888236565) (lf 16108052592) (lf 18143888236565) (lf 18143888236565)) (lf 139101174472891) (lf 123710025162959) (lf 3440993))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1630279) (lf 9298240007368015970476)) (node (node (lf 96217938927759) (lf 2064547) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 14027432077) (lf 141304358904033)) (node (node (lf 118208171548823) (lf 1867971) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 188022797295686) (lf 3260715)) (node (lf 122606352326807) (lf 35738356211759) (lf 193520556818464) (lf 3342703))) (node (node (node (lf 13355901063) (lf 16912711708) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 127007083520135) (lf 140203907735727)) (node (node (lf 1543675923) (lf 16912810024) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 14966989007) (lf 3252619)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 170427993604118) (lf 123709622395033) (lf 3350935)) (node (lf 35736342749209) (lf 140200686117047) (lf 1892455) (lf 3359103)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302000656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 106115691389105) (lf 128108608659657)) (node (node (lf 110510650499207) (lf 11274616867) (lf 110510650499207) (lf 110510650499207)) (lf 97318121824393) (lf 128106595147913) (lf 9445818464107210014928)) (node (node (lf 10537345173) (lf 117659958689846) (lf 10537345173) (lf 10537345173)) (lf 1450033) (lf 62127843385361) (lf 3522833)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 69825498701915) (lf 3342667))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 1614019) (lf 1958123)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 385059) (lf 1925325) (lf 140754468831420)) (node (node (lf 47830433718279) (lf 12885778496) (lf 47830433718279) (lf 47830433718279)) (lf 97318524493969) (lf 132505178546321) (lf 3309861)) (node (node (lf 10477894764999764770828) (lf 17047576702) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557138589) (lf 140202833862815) (lf 3539297))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 8412526040113556504708) (lf 47833655336967) (lf 62129856897103)) (node (node (lf 113810124955783) (lf 100066832859176) (lf 113810124955783) (lf 113810124955783)) (lf 4094009381) (lf 1679501) (lf 141304224686273)) (node (node (lf 100615985488019) (lf 1925187) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320592) (lf 1540282755446259734) (lf 3178801)) (node (lf 7010483411371519295630) (lf 69823350956063) (lf 15101321377) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 92369580261406) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 7896134315035445444742) (lf 9372026984762366017710)) (node (node (lf 10403094675) (lf 1474627) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 13893165199) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 16913072200) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552431766) (lf 1827035) (lf 3522881)) (node (lf 53330676293663) (lf 105015911309471) (lf 1612345848116068390) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 141300197728433) (lf 128108608430249)) (node (node (lf 84122371432581) (lf 12214255651) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289445) (lf 7969930299079227113608) (lf 9445818464106941382832)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 132505178595529) (lf 3227927)) (node (node (lf 120407194837147) (lf 16107995248) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 53332690001951) (lf 3359063))) (node (node (node (lf 10000343173) (lf 15302066200) (lf 10000343173) (lf 10000343173)) (lf 10773096719422698307588) (lf 13758963909) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 15435874339) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 1794243) (lf 210015244632126)) (node (node (lf 47832446984199) (lf 139650862661696) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849681) (lf 8855446076609906966672) (lf 3326247)) (node (lf 86322065875085) (lf 139101174472861) (lf 140202699579551) (lf 3539303))) (node (node (node (lf 9597689991) (lf 109961632350236) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 69826438291503)) (node (node (lf 44533509398543) (lf 109962437656616) (lf 44533509398543) (lf 44533509398543)) (lf 11879686309) (lf 6376005711) (lf 1157564759124345024)) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (lf 103366442524820) (lf 15101272279) (lf 3424567)) (node (lf 8191210140627843072142) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3424633))) (node (node (node (lf 22541666164741) (lf 10603749406) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 57729796874311) (lf 62129856946257)) (node (node (lf 15944596496403) (lf 15033860192) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 8781650092566125265038) (lf 3547567)) (node (node (lf 101715094462601) (lf 126458199326806) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719529) (lf 2072795) (lf 3293509)) (node (lf 35736342732817) (lf 140200551768223) (lf 1908841) (lf 86871082516496)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 9445602264933595545776) (lf 132506789159081)) (node (node (lf 110511187370117) (lf 548899) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 2089143)) (node (node (lf 6641530511650192507012) (lf 139650191573046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416572945) (lf 132505178595473) (lf 3473689)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221912093) (lf 69825364418639) (lf 3539287))) (node (node (node (lf 11074117765) (lf 131951596797976) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 125907571875973) (lf 139104396091565)) (node (node (lf 9961593097067841052678) (lf 1925283) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1925295) (lf 5436448837) (lf 1153061708313116862)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 1613973) (lf 3522857)) (node (lf 6936696433977169445004) (lf 9298023808194401632412) (lf 1843297) (lf 3211631))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 88859811084653856798556166) (lf 127007486189767) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 5302181903) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 119311441666201) (lf 3391803)) (node (lf 18144022470673) (lf 106115691405471) (lf 129757943210148) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 123155906297886) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 12101532530700077023300) (lf 62129454063665)) (node (node (lf 86321931657363) (lf 1925300) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 62128917192783) (lf 3227913)) (node (node (lf 119309428072601) (lf 16913186902) (lf 119309428072601) (lf 119309428072601)) (lf 106115288703129) (lf 1843357) (lf 3375433)) (node (lf 53328528744465) (lf 35738356260913) (lf 7047274569) (lf 12080775184))))) (node (node (node (node (node (lf 286727) (lf 109960827043856) (lf 286727) (lf 286727)) (lf 106113677910173) (lf 1441187618913386528) (lf 62129453998121)) (node (node (lf 79791760605864921497911300) (lf 131951999451166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 114912455614661) (lf 141303419363561)) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (lf 16040583343) (lf 53331750395921) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 15772418144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495894168) (lf 1135030266031079580) (lf 3195211))) (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 8265006124671490523280) (lf 1597507) (lf 893035)) (node (node (lf 110512261243017) (lf 13423108168) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 1695949) (lf 17249050861)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 3522847)) (node (node (lf 33537319477275) (lf 2064491) (lf 33537319477275) (lf 33537319477275)) (lf 103916399665309) (lf 123710025162911) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 10940022812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 47834058006599) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 17046683683) (lf 113810124972175) (lf 113810124972175)) (lf 3288703013) (lf 1679557) (lf 141304358904001)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 188022797295638) (lf 3309867)) (node (lf 87421577519247) (lf 35738356211743) (lf 1585320401457250336) (lf 3375473))) (node (node (node (lf 13356032135) (lf 139648446742556) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 127008023109831) (lf 132507191861423)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 15906218125) (lf 16040730831) (lf 3260675)) (node (node (lf 1261025489527685140) (lf 13422649416) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 1008925627905540248) (lf 3375425)) (node (lf 53328528793625) (lf 106115691307167) (lf 61029808136231) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 141300197744825) (lf 128108608659625)) (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289447) (lf 128107668971721) (lf 9445818464107210014896)) (node (node (lf 99516071190661) (lf 123157516910646) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 62128917192721) (lf 3227925)) (node (node (lf 50029725442067) (lf 15436906598) (lf 50029725442067) (lf 50029725442067)) (lf 1414164371881811994) (lf 53332690034719) (lf 3359055))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 1351843) (lf 1630403) (lf 1941613)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 1695939) (lf 2089087)) (node (node (lf 47832447000599) (lf 15772155968) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 132506252353681) (lf 3211559)) (node (node (lf 10478020867438799962124) (lf 16913399920) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139101174472885) (lf 122610245099679) (lf 3359079))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 56629748359175) (lf 62129856897071)) (node (node (lf 113811198828687) (lf 105564391079976) (lf 113811198828687) (lf 113811198828687)) (lf 7315234853) (lf 15906480269) (lf 141304224555201)) (node (node (lf 118208171532435) (lf 1597547) (lf 118208171532435) (lf 118208171532435)) (lf 101716973625493) (lf 14564384967) (lf 3211569)) (node (lf 8191075032088930599054) (lf 69823216705591) (lf 17248821457) (lf 3252619))) (node (node (node (lf 40133852209159) (lf 12080889886) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 8486430125394151096454) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 1597620) (lf 10403111059) (lf 10403111059)) (lf 3288719375) (lf 16040845519) (lf 3449251)) (node (node (lf 88520954929289) (lf 139651399532616) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719541) (lf 1794203) (lf 3547567)) (node (lf 18143888220177) (lf 140200551866527) (lf 13208364209916567142438) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 16912613392) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 141300197695665) (lf 132506789388489)) (node (node (lf 92918464454789) (lf 12215148598) (lf 92918464454789) (lf 92918464454789)) (lf 101716168319113) (lf 8560226109437932765320) (lf 9445818463007429755056)) (node (node (lf 10537312389) (lf 15772074038) (lf 10537312389) (lf 10537312389)) (lf 62125695672361) (lf 114912858284177) (lf 3277079)) (node (node (lf 102815008776339) (lf 2064612) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637210) (lf 69825498701903) (lf 3424599))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 1315075282931302404) (lf 125907840344261) (lf 132507057823949)) (node (node (lf 918828892453732493) (lf 15436374118) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 1925339) (lf 210015244501054)) (node (node (lf 84023517438318590189256710) (lf 13422362691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 1777861) (lf 3375401)) (node (lf 10537361549) (lf 103915996946589) (lf 140202699514015) (lf 3178861))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849072136) (lf 117659019165736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 7449747535) (lf 1157564759124213952)) (node (node (lf 118209782210711) (lf 2064451) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 14564384969) (lf 3473719)) (node (lf 8191210140077751713934) (lf 96114251527134608856825886) (lf 128108474179749) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 13087522846) (lf 40133852209157) (lf 40133852209157)) (lf 8486322021408760414342) (lf 44535120453641) (lf 62129856913489)) (node (node (lf 15944596496389) (lf 1867956) (lf 15944596496389) (lf 15944596496389)) (lf 91277957943850287122137102) (lf 1712209) (lf 3383707)) (node (node (lf 119307280507017) (lf 14362173526) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719513) (lf 1794205) (lf 3342661)) (node (lf 53328528777233) (lf 7084410014100092207262) (lf 7584161895) (lf 9663963152)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 9445602264933595545760) (lf 1080992019110461608)) (node (node (lf 110512261111941) (lf 1597475) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 630851) (lf 1892567)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 123709085556937) (lf 3490073)) (node (node (lf 981886983952629915) (lf 16913317990) (lf 981886983952629915) (lf 981886983952629915)) (lf 1423172670715281452) (lf 69825364418591) (lf 3440987))) (node (node (node (lf 13221601413) (lf 16912678936) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 15369609413) (lf 139104127590605)) (node (node (lf 9961593105863934074886) (lf 16107044899) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532067) (lf 7315529805) (lf 141304359002353)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 14497120404) (lf 3162411)) (node (lf 1302559) (lf 1564735) (lf 53332689952801) (lf 3244399))) (node (node (node (lf 11208351879) (lf 10469859356) (lf 11208351879) (lf 11208351879)) (lf 88859811120685952352403462) (lf 113812943986823) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 7449862223) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 117661166649416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307581975) (lf 15101272265) (lf 3277117)) (node (lf 35736342749213) (lf 140200686117051) (lf 127558718357668) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 15302115358) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128487) (lf 12101424440460528091144) (lf 13577312605488510992464)) (node (node (lf 99516071190675) (lf 16107602032) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 53331750412305) (lf 3326217)) (node (node (lf 119309428007049) (lf 139652339056726) (lf 119309428007049) (lf 119309428007049)) (lf 101716973658265) (lf 16980385949) (lf 3424585)) (node (lf 53330676293657) (lf 35738356162593) (lf 7047274537) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a247c48f0a61 0x26d60ef8531878e 0x24624dbc44b0a89 0x1e924dcc9130bee) (w 0xd6a38dc71b0fae 0x1ada4ddc115047e 0xfa416149bd87a6 0x1e542a543df87be)) (q (w 0x26fe0b587190dee 0xeb44e0c37d06a9 0x27163f387949387 0x12042a589c78efa) (w 0x17b24e4c44b0c02 0x1bc63cc86f10f66 0x112c30082550a96 0x27363f387529397))) (q (q (w 0x27461b189cf8e32 0x16644de49d382ce 0xf44128836093ab 0x1ca43a18235055e) (w 0x1b7437186df0dca 0x192c35a4235801a 0x2e406180dc93af 0x271438c40c38972)) (q (w 0x5ac4edc54713b3 0x1bbc3f486b693bb 0x4cc1b146ef8f2e 0x27863f387e493bf) (w 0x278e09d81410041 0x151a4f2c1330a91 0x116c2a949e78dde 0x10ec29f49e98b4a)))) (q (q (q (w 0x18d447b49eb8236 0x27be47f89ed9202 0x262c49982131111 0xdfc1be88ce93e3) (w 0xf741f382c293e7 0x27de105818893eb 0x23c24fcc2410545 0xdec4fc49fb8ac6)) (q (w 0x27f63f387a293f3 0x28062e489ff8fca 0x280e2b0856312c1 0x1a0a502c69b1205) (w 0x118c0344a078bee 0x282e21c84989413 0x10e4506c6350bb5 0x28462b18922941f))) (q (q (w 0x284e46783791209 0x284c1bb83811199 0x27f64fe87949427 0x1eac3d44a158a8a) (w 0x172450bc76b0f53 0x286e34e89049433 0x1bcc3f64a1d926a 0x208c1bd8828943f)) (q (w 0x264c1614a2193e6 0x288e11782390482 0x242a512c4630aa5 0xf2435b4a278ac6) (w 0x28ae4e687669453 0x212a516c2030399 0xcdc1614a2f8226 0x28ce10181ce9463))))) (q (q (q (q (w 0x23c251ac1131195 0x1f9c3e34a378226 0x28e608988e88f8f 0x27cc47583811195) (w 0x28ee089890293e7 0x1e2a51ec11311fd 0xabc25287470f42 0x29060838354947f)) (q (w 0x107226ec4dd0a89 0x8e41ad4a438686 0x82c1f58422948b 0xabc3768748948f) (w 0x2926133836c8e93 0x27fc4de4a4b87c6 0x1f3c38a45c78b8e 0x28be0868a2e8e2b))) (q (q (w 0x2936465837911d1 0x29341bf83731199 0x293e16a82c2949b 0x464528c3bb06a9) (w 0x2956130836c94a7 0xa9a52bc24106b1 0xa8a52cc2410686 0x1f5252dc22f0462)) (q (w 0x29763b487d58fae 0x297e1a186cd0849 0x2302530c7e70f5d 0x1a3a531ca5b0c3a) (w 0x1d1c1574a658c6a 0x8342d685d08e8f 0x1f1e3e387e494cf 0x1f9630a82690549)))) (q (q (q (w 0xa9a534c2410541 0x151a535c3370472 0x1e8c536c6f70f2a 0x62a538c5c914df) (w 0x82539c2170216 0x4fc43bc86b10ee 0x21ea53ac1450292 0x29d4455893d13c6)) (q (w 0x29de2c98a7093c7 0x29e630e83430549 0xd9253dca2b0805 0x60a53ec6f70ea6) (w 0xf241b04a7f8146 0xf2453d83609503 0x2a0e084818a94f7 0x2a1639c87d70ed1))) (q (q (w 0x13a4543c5710b71 0x177a544c1d5039a 0x1e6c2a24a8b8872 0x164c1b087590de6) (w 0x1f5c3cb46f38792 0x1514546c7e90f2f 0x7b41e68404951f 0x1e563ca85449523)) (q (w 0x1f5c3bf4a938dee 0x120c54ac7a50eff 0x1f5c3aa4a978b92 0x1adc1b087558fd2) (w 0x1e562c987949533 0x176c2ef82e10c89 0x2a761dc82c29537 0x2a7239cc7d70e71)))))) (q (q (q (q (q (w 0x164c2a24a9d8752 0x2a8631f85da953f 0xd52551c3c90809 0xe541fc4aa58732) (w 0x1baa553c1d5039e 0x1eac3cd46eb8dda 0xd52554c7590ddb 0xefc35b4aab8206)) (q (w 0x16641e98a98955b 0x285650a85c4955f 0x1712558c5090b95 0x2aa41b249fd93fa) (w 0x1e0e3d587829553 0x27d2390c6f50e41 0x81c21284230762 0x2ad628785c89567))) (q (q (w 0x3255bc4f70b95 0x742371c6e50dc6 0x1ec0b546e58326 0x2aee3a487c49573) (w 0x1d6a39ec6f50e79 0x2a5423f46f58dea 0x994161475b8b96 0x14243038482957b)) (q (w 0x2b061a0841a957f 0x1d6a561ca950b95 0x142423e475b8a16 0x1d0e3a182ae958b) (w 0x1292563c0810901 0xe8c16147898f12 0xedc1d382c29593 0x1f2e3e687ca876f)))) (q (q (q (w 0xb741aa47a78f4e 0x1e063e687809597 0xd9a566c6410bb9 0x7cc4274acf824e) (w 0x1b740064ad183fe 0xf4c56746dd8dbe 0x2b3e1f1841a8dbf 0x1c7439dc7cd0e75)) (q (w 0x1e6c50f86b28e3b 0x287e0f985c48f37 0x1712569caa90a91 0x1ec4044ad58b12) (w 0x2b66095816a95af 0x2a7a56dc20f0835 0x21c256ec59313fa 0x1dc0b64adf8252))) (q (q (w 0x1e8c37b879495c3 0x19e42e446f78b92 0x2b8e22085de8f2b 0x29f2572c08102d5) (w 0x2c406f4ae7824e 0x235c2c988e695d3 0x2bb60c880f095d7 0xc7c4314aef820a)) (q (w 0x2bce04a80da95e3 0x1d4c57ac7e70e6d 0x2bde05080e08ea7 0xd8257cc0ed039d) (w 0x2bc5794afb878e 0x2bf618080d095e7 0x101a57fc11f0a91 0x4ec0d04b01863a))))) (q (q (q (q (w 0x2b22581c1d503a6 0xd1457b4ac98756 0x2c1603d880a95ef 0x2c1e2cf83cd0d6d) (w 0x2c2630380810511 0x108c20f83311591 0x107c32083de9617 0x1ab2586c3af0d5a)) (q (w 0x3140704b0f85b6 0x2c4e32586b29623 0x1fa23e3c7c70d05 0x155429f4b158fae) (w 0x109416a835a962f 0xebc4d48ac89633 0xad412583529637 0x271e4e38480963b))) (q (q (w 0xd5a58fc56f0341 0x2c86087818b006e 0x108a591c59f1379 0x44c1ab4b258666) (w 0x2c5658a87b0964f 0x107c212833f13e9 0x1ece3e687b29653 0x17423e6c5a70ba1)) (q (w 0x1eba595c5190b4a 0xe429f47af95ea 0x2cb6089835495eb 0xbe42114b2f8732) (w 0x2cc61d58ac913ea 0x107c212833d13e9 0x2cd6062830a9667 0x2b2459889f50662)))) (q (q (q (w 0xb0a598cb330756 0x10941ed83e1067e 0x27143e84b37883e 0xb0a59dc5471673) (w 0x64c1cb4b3d87b6 0x18242ff8964967f 0x2d0e2b081849683 0x18d43564b45843e)) (q (w 0x293e17d8a4e968f 0x2c425a4c1130a7d 0x133c05c4b4b882a 0x1bae375800c969b) (w 0x2b225a7c07f0909 0x18144ca4b518666 0x108c1f08ac896a7 0x4cc4434b55884a))) (q (q (w 0x3140ea4b579232 0x2d6e06080e096b3 0xd5a5aec2bb0779 0x2b2c1ab4b5f848e) (w 0x2d8632586809597 0x2d8e18f831d1029 0x7523b6c76f0ed9 0x2d961f8836d0602)) (q (w 0x151a5b3c44b0bd9 0x2a362cf8b07151a 0x2da63f883211079 0x92a5b5c0c709e9) (w 0x2db61ab853f0872 0x2dbe40b8321135d 0x2dc64ce8321101d 0x2dce10989f50845))))))) (q (q (q (q (q (q (w 0xb0a3d8c7d70f61 0xdb23ebc3b3074a 0x1dbc3934b7587c6 0x2dde52e84048e4f) (w 0x2de6304860512d5 0x2dee44481331235 0x2d465aa8b51166d 0x2d561d5833f0849)) (q (w 0x92a5bec3af06a9 0x2bf25bfc03d05be 0x8bc5bf4afd80be 0x9de118827696ff) (w 0x19c2139c23104e5 0x10bc23846718c5a 0x19be316866e88e3 0x11aa336c62d0cd9))) (q (q (w 0x10bc237446b885e 0x11b6217846c88df 0x27a2221c42d0885 0x8c413849e98ab6) (w 0x9e6118827884e3 0x190a13ac23104e9 0x18ac32246438c56 0x191e31586468c8b)) (q (w 0x922125c22f0495 0x8bc1264249845e 0x2e062ac8b48849b 0x270a527c22f149d) (w 0x189c31949c38216 0x97e116825e8c67 0x10ca12ec22d04b9 0x10ac22a44338852)))) (q (q (q (w 0x1166215845888ab 0x196222bc42b08ad 0x18a432d46598c52 0x195e31486568cb7) (w 0x292a11bc22b046d 0xdf45394a4b82a6 0x1f9604987e494e7 0x2bca535c37b14d5)) (q (w 0xee45874af3842a 0x2c7615f8b1c961f 0x1372599c20f1665 0x83c59844dd8b3a) (w 0x30e00d80c29663 0x3211ac22b0469 0x1b8400646e98dd2 0x36373800c8dc3))) (q (q (w 0xaba373c73f055d 0x1d14157473f8e82 0xbde3a582f6855f 0x12921c7c75d071d) (w 0x1e1c25247418f0a 0x1d2e3c584a48e8b 0x1382252c78d0949 0x1e7c2b544e18f1e)) (q (w 0x13863f384e08ad7 0x1c7a1c7c7e3071d 0x1eac392471f8f56 0x1c8e3b787228e4b) (w 0xbda386c76f0e19 0x1f7c37342f78ede 0x1d063ef87408dcf 0x1cfa370c7e10dc1))))) (q (q (q (q (w 0x1f843a2473f8fc2 0x1bf63e786fc8e8b 0x1caa387c7cf0e1d 0x1f3c398472b8f9e) (w 0x1d763e787728e63 0x323b7c7cf0ef1 0x1f04157400d8f82 0x1c0e3d08702855f)) (q (w 0x1c4a384c7a10e11 0x1e843ba47138f42 0x1ba63d086e88ee7 0x1d8a3a5c7a10e95) (w 0x1d9439a47638eca 0x1bfe3b286fe8e6b 0x1c123b0c7650ec1 0x254401047058eca))) (q (q (w 0x12be25780208ecb 0x82216c42d0041 0x253c0104775913e 0x109e21380208ef3) (w 0x82217c42f0041 0x12d401044a98952 0x1e164698020896b 0x823c3c9450041)) (q (w 0x2484010478b9272 0x1e3e4ac80208f1b 0x823cfc95d0041 0x24f401047a192aa) (w 0x1f0648480208f57 0x823e7c9490041 0x250401047df905a 0x1f8e47780208fc3)))) (q (q (q (w 0x823f3c8050041 0x7c25c402190a6 0x201645184b8803f 0x12e200ac0150971) (w 0x22f4402401b8036 0x1d9645e87648973 0x1de23bac2290ee9 0x228421347799176)) (q (w 0x20161ba8a4a884f 0x1e1a3c2c88f0f09 0x229c3c547879166 0x1e3644d878c8f17) (w 0x1e7a3c7c8c50f1d 0x23043d0479f9192 0x1eae45587aa8f43 0x1f3a3e0c8970f81))) (q (q (w 0x20843ef47cf916e 0x1f8645787e08fbf 0x1f9a3f1c8930fc5 0x211c01047e78ff2) (w 0x1fe63618b0c8043 0x258a061c00f0185 0x10e424e482d8c12 0x92a429c52b0c2e)) (q (w 0x227e1ab8acb006e 0xd8a451c3c713bd 0x234e3f788bb8dea 0x23be09983d31646) (w 0x932484c24106ad 0x18543f282a305aa 0x2974201424d84d2 0x40408887848c2b)))))) (q (q (q (q (q (w 0x23c422588f89243 0x23fc32588f89273 0x250611f8356927b 0x2cf24a2c60312c5) (w 0x109420f8331067a 0x253e1f084229293 0x25464a487d70662 0x14fa4aac1ff1561)) (q (w 0xc1406c49598aae 0x1041a9495d85f6 0xb0c525cb1d13bf 0x109420f8b0f05f6) (w 0x14242424b0d96fa 0x2b0e5618484963b 0xd4c26582e10c85 0x19243404b238d5a))) (q (q (w 0xebc5864b3d8c5e 0x292e5258354961b 0x2e0e19e83310585 0xa2c5c2c06b01c5) (w 0x2e1e13d823316fe 0x17aa5c4c1210dc5 0x2e363258b8b84aa 0x12925c7c58d0d6d)) (q (w 0x1bac5c8c4fd0a0a 0x16343594b93971e 0x1ad25cac6791722 0x3dc0b64b978cf2) (w 0x2e6e2c785c49733 0x2e760b5835f0511 0x49c27b8b8502d5 0x2e7e18f8406970b)))) (q (q (q (w 0x2e8631386290d01 0x2e8e116822b0509 0x6445d2c14f01e1 0x1c845ce41038206) (w 0x83c4064b9d8e7a 0x1c5a5d4c87f174f 0x13c09cc139001a 0x2eae0b183628e2f)) (q (w 0x1ee63a587b90c65 0xd8a5d6c9ff0b89 0x1cec3ec4baf8242 0x2ece2c685c49763) (w 0x2ed648e83eb10e1 0x2ed41f183e51115 0x2ede1b78352976b 0x2ee635684cb0c85))) (q (q (w 0xabe1d082af0ebd 0x219a1d0c58510b5 0x161442b475f8b0a 0x2ef60f983a09777) (w 0x92a006c00d0e21 0x10ec1ac8b8705aa 0x1f7439e827b0a7e 0xcf405c47118aae)) (q (w 0x36c07084950992 0x46c3cf80c108c6 0x2e1e2ab8711020e 0x3d43758b9b1721) (w 0x2e1c445812702ce 0x1f74390881912de 0x1ac0d187db0f52 0x1ec03680750102))))) (q (q (q (q (w 0x132405c4b8789ee 0x36c24a82c50993 0x3042318285046a 0x59c3c3812106be) (w 0x155c07981070236 0x21fc40689630e22 0x13dc5c383d3079e 0x68c39e87210dea)) (q (w 0x1b403a808100d6 0x172c3ee8b9d00f6 0x8d63ed87a90742 0x13dc406871112c5) (w 0x17125cdc50f0a12 0x2f0643f8bbf8b32 0x4ac03a8b93170d 0x2e6c079816702da))) (q (q (w 0x2ebc3e889e10e42 0x8d42e587dd0dea 0x8d63ed87a90742 0x26642878ba71781) (w 0x172c35287db0f52 0x1a943ed87a9046a 0x3d407b8716846b 0x1c840b6816b0512)) (q (w 0x8d448847178e7a 0x1f643e58ba11746 0x1a943ee873d0d46 0x8d634d8605177a) (w 0x2e1e3af8aa3109d 0x24a25c9c3c91251 0x2e4e3b68b93080a 0x2b40c780f50359)))) (q (q (q (w 0x1b45c887030dd2 0xe743a4874700ea 0x101c1e083c5173a 0x1db45c98935080a) (w 0x2e8439e8ba30e46 0x2e1a0c7c5050a1e 0x1f743b6818f0b0a 0x63e35287d90f96)) (q (w 0xe2c1cf83cb0e91 0x1c143b080ad0356 0xf541ce8406873f 0x3a41cf82ab0552) (w 0x1b437580f502ce 0x1c843b6871700ea 0x1d8c39e8ba30e46 0x3a41e6892881d3))) (q (q (w 0x2e44282850f0fba 0x2e843ed87a91766 0x3a635287d90f96 0x1014155c6a31209) (w 0x3a63ee876d01d2 0x17aa1cfc6a31239 0x1a8c42643d58c96 0xe7c07486a48e0b)) (q (w 0x172c0c785850e0a 0x1a943ed87a9177a 0x17b2074c2350c0a 0x1a6c074418f84aa) (w 0xf4c2cc86b881d3 0x41c08d8426846b 0x3a64a180e88e2f 0x25ca3b0c45f0929)))))))) (q (q (q (q (q (q (q (w 0x3d437440e981d2 0x6c00f878c970f 0x2e4c49a4b9b802a 0xaac35287dd0d36) (w 0x1f743b68407124a 0x2b441cc86050d4a 0x3a607483af0776 0xd925c9c69b1269)) (q (w 0x6c3cf4b9d84a6 0x38a5d3c9ad002a 0x2d6a5e0c0af0132 0xfac2104b5b811a) (w 0x2f161b7841a9787 0x2f1e06080b101b1 0x2f125e4c6a31221 0x1a8c3ff4bc587c6))) (q (q (w 0x18a433f4bcb841e 0x4ac5c44bcd8c4e 0x172433c86b29713 0x2e5c1e78748979f) (w 0x2e2c4d04b95972a 0x19e45c5c69b0d3e 0xc7c1554b978b96 0x2e565ca85ca97a3)) (q (w 0x250c45889911792 0x10841f2891097a7 0x266433c86c31716 0xc344948bd30b96) (w 0x298418b8311063e 0x1f6c3d487d113c2 0x24325c5c6050d4a 0x166443d8bc5172a)))) (q (q (q (w 0xc5c188830d179e 0x1f6c3d487d113c2 0x25dc49d88a90d4a 0x24325cac31f124a) (w 0x172c173887b170a 0x160432183eb07ca 0x25fc36186ad0842 0x2e2c4928809172a)) (q (w 0xc7c190830d0ce6 0x1ea43ee872101d2 0x2ef430286a50fb6 0x16643518870970b) (w 0x16645d44b8b8b92 0x2f2c5c586790d66 0x1f444f0832117a2 0x181435287db0f52))) (q (q (w 0x2e561908ba89717 0x8d62cc87950469 0x2e2c11a8b951251 0x1ea43e889e1063e) (w 0x8d630286a50fb6 0x2e5c11a869b073d 0x1ea43e88a61046a 0x8d630286a50fb6)) (q (w 0x25ca3cac12706c5 0x3a45de8b85046a 0x2e3434f892a846b 0x24945e88b93063e) (w 0x1f445308235075e 0x3a418f86050d4a 0x8d60aa8a2481d3 0x1ada512c7270381))))) (q (q (q (q (w 0x16cc2a94b8593c2 0x3a607489969717 0x1ad25c9c0f30a7d 0x1ae25cac2ed05e2) (w 0x1ab25cbc2ed05e2 0x2c44fa4bbd8d86 0x2f2e079816c978b 0x2f0a5e7c2071785)) (q (w 0x1b9c3a64bc38d8e 0x1d043c843298652 0x2f461e783608f23 0x2cd25e9c36f06a9) (w 0x9f41b24b3587e2 0x2f5639086f502d6 0x3ea5e1c20f1785 0xeb4432400d801a))) (q (q (w 0xebc5e94bd7875e 0x2f6e39087dc97b3 0x2041434bdd82d6 0x2f861d786ac97bf) (w 0x2f8e1b783af06a5 0x246c48286cd1231 0x254c366891e97cb 0x18a43594be792ae)) (q (w 0x2fae1e186b697d3 0x2fb635f86c31261 0x2fb449a86cd1361 0x24cc36389b297df) (w 0x1a925f7cbef135e 0x2fc60b58bdb97b6 0x1a925f9c7db0d49 0xa1c5fac73b0fb2)))) (q (q (q (w 0x2fe6040848297ef 0x165c2e484d70d65 0x2ff6072800c97f7 0x12125ffc0450859) (w 0x41c3c34c018a16 0x301631e824a9807 0x27aa56cc06d15b1 0xb41434c078aae)) (q (w 0x263c0b682551813 0x263a605c69f00ea 0x302c3754c0d8d3e 0x48456c89431162) (w 0x140422a85ec9817 0x263c2c68255094a 0x1dec34d869f1332 0x2b644a189911816))) (q (q (w 0x172c5ea845589aa 0x1cf453087a90b8a 0x1f743e887db0e42 0x1e1a5eacbc90d4a) (w 0x302e00a801f0036 0x7cc42d8585132d 0x46c3c74bd597aa 0x30465ed8166981f)) (q (w 0x1c760b6871d0515 0x2c6a609c7830fb5 0x2ffa60ac3af118a 0x29743524bff845e) (w 0x154a60bc40714bb 0x306e08f8c198b12 0x2e6a60ec7dd0d49 0x111460c4b9b925e)))))) (q (q (q (q (q (w 0x307e2cb86b69833 0x308640c83471361 0x308e29f84c70b0d 0xee4612c63d0d59) (w 0x73c0db80de984f 0x30400d85b30a3a 0x147406f4c2982aa 0x119c27a4c2b818e)) (q (w 0x16cc063851d0cbe 0x1fcc2c28816985b 0x30c600f842e985f 0x1a6c4cc83c91791) (w 0x1a943ee876d080a 0x30ce5ea892903fe 0x1c4261ac7c50cad 0x1ec4b1880d1752))) (q (q (w 0x59c0b580f30102 0x24443e88a6108aa 0x1f7439e87210d46 0x172c2e2859909ee) (w 0x1a6c4cc8997075e 0x115635287db0f52 0x1e1a388c76f0f11 0x2d6e2968bc116b6)) (q (w 0x160c61480150f0d 0x263c61689930aee 0x258c040828904aa 0x40c5e4834716b6) (w 0x7f442d887f101a 0x11540ec81f303ce 0x30cc35287dd0e7a 0x3a60748bd5132a)))) (q (q (q (w 0x3a607485ff1819 0x115618783150e8d 0x1eaa5adc6bf184d 0x25e400f80150036) (w 0xdbc1f1841c9753 0x3a607489729783 0x2db25e4cb850ecd 0x2db64f581071596)) (q (w 0xd8a5eac9e11451 0x1ea42e54c0d939a 0xeb408c8bd29853 0x1ebe3d78286985b) (w 0x17b2619c255050d 0x83c21047af8f5e 0x1c6261cc347186f 0x273c36f4ae795ce))) (q (q (w 0x27524e7c12702d6 0x131c22149d58eaa 0x440838c3b8a7e 0x2eb65d686b6987b) (w 0x30fe44485991365 0x30961618a9d1849 0xd8a620c01b17fd 0x1bd43da4c438792)) (q (w 0x165c2c6874a8f6b 0x165c2c68788988b 0x312637a8360988f 0x2e9e4d6801f174d) (w 0x2b2250bca170b89 0x2ccc5988b0b060e 0x141c2e54b31841e 0xcfc19982c29897))))) (q (q (q (q (w 0x31361178352867f 0x1072613cc2707bd 0x46c0104c4f867e 0x118c6184c518232) (w 0x6c3d04c3188b6 0x1d9a629c9a5003e 0x41c6284c55981a 0x30361e48c0c98a3)) (q (w 0x315e046852d0935 0x101262cc4e50935 0x316e1e48c0d0ece 0x14fa5e4cbc90809) (w 0x277c1aa4c5d820e 0x317e12a828493bf 0x27fe2e289ff0d65 0x313a630c12710f5))) (q (q (w 0x30141a94a4b9496 0xa1a602c6ad13be 0x1f460047538ea6 0x11f426c85c89803) (w 0x4641ac44d989f2 0x49c1e38362989f 0xf1412c836098c7 0x135c26985e898cb)) (q (w 0x38401980de89af 0x31a618c840698cf 0x92a635c7a90fb5 0x142c2e44c6d8872) (w 0xcc05c4c6f83fa 0xdb2019c0df01c2 0x31ce1278c71823e 0x1742071c0b901c5)))) (q (q (q (w 0x2e263ac5ab0a26 0xb6401d84cd0376 0x62a01dc0db01c2 0x2c620ddc09d021e) (w 0xb6636483df0756 0xe943eb833f129d 0x112c54b494f966e 0x2c6635088dc952f)) (q (w 0x29bc2e24b378bfa 0x31de63585c894df 0x62a4a7c6cd129d 0x5040c44c79812a) (w 0x1ae263dc0890412 0xf7c20f4c7d8c96 0x17f446e4c7f96aa 0x30145914c8191aa))) (q (q (w 0x1142eb824a980b 0x61402b818a9907 0x31b621d8c6c990b 0xd5c643cacb0495) (w 0x18e412285dc9913 0x323630188e29917 0x152a647c4f70d25 0x93c1b64c918896)) (q (w 0x192418686809927 0x325e0978546992b 0x194422384dd09c1 0x1740ae44dd938a) (w 0x57601e80d880bb 0x120a270c9c50a91 0x17c0ea4c998efa 0x2c5435a4c9b86da))))))) (q (q (q (q (q (q (w 0x25461108950962b 0xd8264ec11516bd 0x4bc2a44c9f845a 0x328e4e687d09943) (w 0x21d2541c09b1505 0x59a652c851032a 0x7cc6524ca783fe 0x3b42134ca583ce)) (q (w 0x164c1e486ee9953 0x32b633286bc9957 0x32be35e830903a9 0x29ba654c1111951) (w 0x29644a94cb183c2 0x180c03588d11286 0x11f423f85f50c12 0x24ea23fc4290856))) (q (q (w 0x180c5624a599942 0x20aa562c4290856 0x155c2b1893b1942 0x250c21c89369967) (w 0x32ce2158cb2996b 0x251a65bc6351285 0x2ce43524cb98d3e 0x279265dcca11673)) (q (w 0x1a644a349e58856 0x10ac32c85f1197b 0x250a2f8c95b0942 0xe4c4768359048e) (w 0x33062138cbf8342 0x91c1ac4cc381de 0x32fe0088cbe998b 0xc8c18c8abb0be1)))) (q (q (q (w 0xa1218cc94b113a 0x1f1446885f10c0a 0xd643a4837f0466 0x101c1cc839d06aa) (w 0x29842a4835f0632 0x1f443b6873d138a 0x252c44e842b0fba 0xc661e083c9078a)) (q (w 0x228435f8cad1849 0x17dc65e45f1929a 0xc6435285f112a6 0x32fc213819711da) (w 0xf244ad8ca9077e 0xc664ab858510a2 0x2aee4a68581003d 0x8240ea80c71982))) (q (q (w 0x330c1df83191006 0x7e465489570b0a 0xc664ab858510a2 0x7e465fc58510a1) (w 0xc642c48a151983 0x6b218cc42b12ae 0x1c0c38980ad01f2 0x252c44e8455063a)) (q (w 0x1624f800b000a 0x14468837f06a9 0x1614428839b11da 0x100c20283990592) (w 0x6343ee876d0e46 0xd6a002cca902c2 0x32f207cc37f0482 0xdfc48441ad8bfe))))) (q (q (q (q (w 0x23b44a181ad11a2 0x1665480050d4a 0x1bba24fc7ed0d6d 0x1bbe2158a9f0b26) (w 0xc64377800512b5 0x241c2b7891f1982 0x28943ce431992ae 0x7b44f285950266)) (q (w 0x63418c8875078e 0x1d4218cc91f120e 0x9fc05f83270e12 0xb2417580d50cfa) (w 0xd840e185c90d4a 0x1e8c3e88403080a 0x27143b686f50e4e 0xf1c00484a10f3a))) (q (q (w 0x90414f467d83da 0x17d4127837f1286 0x1c0e352836111da 0x1cfc0d9839b10a1) (w 0x28438380dd01c2 0x13dc06a8803017e 0x1c0c3ed87a90b92 0x244a5889d0942)) (q (w 0x100c164830d0dea 0x1c9c0e182ef0176 0xf1c3b68405031a 0x1ea42e240bf83da) (w 0x6ce35280d58fb6 0x2fc468836104fe 0xf1c3b686f5080a 0x1eb42e240bf83da)))) (q (q (q (w 0x255a05fc1ed017e 0x2fc2cc895b000a 0x24fc43a83c703da 0x1c543a14005923e) (w 0x1a6c4ad40bf826e 0xb241cd80be826f 0x100c202836318ca 0x1a943ee876d0dea)) (q (w 0x154c23389470bfa 0x109c49b801f0b66 0x131c220843910a2 0x23b42ac8b810b0a) (w 0x22744a689571286 0x58400580091296 0x2649d8145037e 0x42404a85590305))) (q (q (w 0x21444018191084e 0x5140ec81f90402 0x2fe1e481368017 0x24fc002800b0012) (w 0x24fc18c893b123e 0x1202002c56f120e 0x15ec4ab40099826 0x7c00a84268017)) (q (w 0xbbe03584808387 0x682002c00b0009 0x250a18cc393075a 0xebc4ab44a18482) (w 0x1c0e654837d06aa 0x1202384c50b1585 0x1c4e214842b0c12 0x1c5646885ff1971)))))) (q (q (q (q (q (w 0x63a3a8c0a7030d 0x1c0c476489d8856 0xdec1ad4005800a 0x304c35247038482) (w 0x20430487131297 0x285614086a48e27 0x1c843e8836502d6 0x1e744e2812f0dea)) (q (w 0x14fc2ab8cb31276 0x7cc38989370872 0x2c2c2893f10a2 0x1c0c468894312ae) (w 0x250c4ab83af0e2e 0x304e21c853e944b 0x241c0028a251055 0x31962db86bc944b))) (q (q (w 0x27146504ca98cc6 0xecc3564cbd8fa2 0x28944764cc18c82 0xd642508386944b) (w 0x3b41dd8cc386aa 0x30941fa85f0998f 0x330a664c94d1142 0x332e076819f0726)) (q (w 0x247c20183991985 0x271434d8a589987 0x2a2a52cc42b0fa2 0x333e49b8ccd8482) (w 0x17d40d6860311a2 0x17c44a98a590d4a 0xf244ad8abb0b6e 0x178a2f8c197077e)))) (q (q (q (w 0x1aac52cc9370872 0x18d42ee4abb958a 0xd6455d895319a3 0x24ec2fa87150482) (w 0x1f543bf8ca10d4a 0x330c3b38769138a 0x24fc66589430be2 0x331c42881f10016)) (q (w 0x14415856f0856 0x255c512891f120e 0xe1a2f8c8ed01da 0x1c5c1aa8359047e) (w 0x6841c988ed0eff 0x17c4213856f0346 0x255c65f8005144a 0x10ac03e875a800b))) (q (q (w 0x27640b345f18852 0x82453f475b9942 0x824050818093b3 0x10ac0f9875a944b) (w 0x131c29f475b825e 0x2aee330869094ff 0x330e4a3889d11a1 0x1012663cc550805)) (q (w 0x4bc2a64ccb863a 0x334e1e987948a9b 0x154a66ac3c913ad 0x33660aa8cd788d2) (w 0x176a66dc07d02d5 0xf243774cdd8872 0x337e2158ca08ddf 0x28a2670c12f02d5))))) (q (q (q (q (w 0x180c4a54ce38b26 0x1afc4ab494b958a 0x24dc672c94b12a6 0x23c1c082a499cf) (w 0x2b143778be699d3 0x256c54f87990f02 0x1e06215893719ce 0x2344134809313f1)) (q (w 0x23b43258605128e 0x17d43598be71286 0x1bb43e887ed0d4a 0x10ac2c98a9f138a) (w 0x1b0c4ab4799923e 0x1e0448f879912b6 0x27e62b18b488f33 0x18141ab824111a1))) (q (q (w 0x1f4465386a501e6 0x32843ce89c50e42 0x10e44fc882b025e 0x1afc4a9894311da) (w 0x1bbc4ad842b12ae 0x339e30d8a8a958b 0xfec1c38ceb8482 0x10e44fc894311da)) (q (w 0x1e64562894311da 0x1e0648380050f02 0x250c3ccc43912b1 0x256c2cc887492b3) (w 0x17142c4869b046a 0x256449d4ac58aae 0x1c8465380f30f02 0x33944ad4ced9056)))) (q (q (q (w 0x33b449b83630792 0x251a672c9070dea 0x9042fe82a104d2 0xa0c4ac88d1126e) (w 0x101403580f3061a 0x1c7c3b3816b194e 0x7fc1b18759139a 0x23b405f89430bea)) (q (w 0x1467287dd0d4a 0x20ac48387811276 0xa0e2d9801a817f 0x155c2a985810ade) (w 0x5544a5893708c6 0x1b0c4ad83d310ea 0x247c4a6895717ce 0x33b64a58be699cb))) (q (q (w 0x16640e08725093d 0x155c11a449f83ce 0x234c392c6b70b12 0x1b0c4ad849f10ea) (w 0x3394676893712ae 0x140c680bf123e 0x20ac48387811276 0x2f9c2fb8cb8817f)) (q (w 0x3394392449f8d4a 0x49c43a8ced126e 0x4dc24f87d113c2 0x176c34384f4893f) (w 0x154c11385370a3a 0xaec23480cd154e 0x15bc2c081a10036 0x68c08f894d0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x49c43a86d9197e 0xfec2de86af0dae 0x24ec41580bf093e 0x1400b89070f02) (w 0x1e0449d81371286 0x6c2c086d6826f 0x4dc2b885b30b6a 0x49c43a849f07f6)) (q (w 0x144a6882b017e 0x1e0449d85bd120e 0x6c2348b8a817f 0x44c53f856f033a) (w 0x25342ac858511da 0x1b5c49d8149002e 0x67209bc5bd07f6 0x16042a985710506))) (q (q (w 0x24da141c01708c6 0x15642c282831296 0x127e0a4894d17ce 0x10660c18419030d) (w 0x255a2dac9f50835 0x4de49d8137093e 0xa0e0a485850505 0x24ec05f869b026d)) (q (w 0x2c7a05fc0050f02 0xa0c4ab41378726 0x1ab2141c559129a 0x250c2c28635026e) (w 0x24dc4a5895312ae 0x2fc00280170506 0x127e2c0801a8507 0x2d22343c5710b6e)))) (q (q (q (w 0xe4c1ac86ad0bb2 0x250c4ab80170342 0x161447681130ade 0xe4c664472592ae) (w 0x254c31a86870d5a 0x2534377894b12b6 0x247c1be8b7c8d0f 0x250c47681130d0e)) (q (w 0x1c942b1893712ae 0x1c960ec85c48ddf 0xefc1d7837d083e 0x247c1b1895711da) (w 0x271433e86f50f46 0x4cc2ca89e50f3a 0xa0c49d86ef10ea 0x2fc4838005031a))) (q (q (w 0x19f63e886a48507 0x255c4a183af0e05 0x31bc54a847e8ddf 0xe5420e447f8a16) (w 0x200c598819b0726 0x1bbc1a1811908fe 0x252c468895306f6 0x66e4a688a10e26)) (q (w 0x11fe564853b06a9 0x19c131849718ae 0x228430e8a790a5a 0x14ee049837b129a) (w 0x1ea44f28ac51275 0x1a943e887db138a 0x79c29d89530bee 0x2cc43f28875128e))))) (q (q (q (q (w 0xdec4a688a10682 0x118c50589428a77 0x32cc352893b0bea 0x1e944e287d519be) (w 0x11fc24b47818f46 0x29e403382630936 0x13dc28789530c3a 0x200c0fe87810b92)) (q (w 0x22841bd80930a76 0x5c0cd8937129a 0x1f4450a8ad288ff 0x4bc66f89bf138a) (w 0x2f14210453b8856 0x64c5c1808d01b2 0xc6442888030182 0x32940f981fd10ea))) (q (q (w 0x253445081d903ce 0x2f2c60947e5802e 0x1e042ab872100d6 0x14ec2e2893b0f5a) (w 0x11fc46889430fca 0x66e00b819b126e 0x171223fc5b30469 0x66c476453b83ce)) (q (w 0x17c4401419b9056 0x7542ab820f126e 0xe5423480cd0aa6 0x15bc2c081a10036) (w 0x5c4a6885103e6 0x166443a858502aa 0x255c2c4869b12b6 0x234407986ee8be3)))) (q (q (q (w 0x1a9442881ad0eb6 0x1f444ab88ed0b0a 0x337c2c989c512b6 0x20ac0cd85f11276) (w 0x6742d9849e8337 0x5c4a685710b0a 0xd1428e80c2835b 0x252c46889530116)) (q (w 0x89c2ab89370e26 0x11a406681d50aa6 0x6c0aa82b5072a 0x15bc265819d0342) (w 0x16f400b894d0d5a 0x6b400b81371056 0x2fc141819b12ae 0x255c2c28005120e))) (q (q (w 0x23443438cce826f 0x1a9414088750bea 0x250c47688a302d6 0x1bd439087d106ca) (w 0x4bc66f879d138a 0x7fc4ab81371276 0xa0c415819b123e 0x164838005017e)) (q (w 0x16002857b127d 0x2fe4da8a2b1145 0x32e209bc5a70469 0x144ab419b8bfa) (w 0xf1c0f28402800b 0x7961a18696835b 0xdfc141c1131211 0x4fc07f80f0893f)))))) (q (q (q (q (q (w 0x253400d81c28be3 0x1a1e0a48cd68387 0x2d22322c2e70c89 0xf2420046ef8872) (w 0x139427386bc8eb7 0x200e22e84928fcb 0x109a4dfc9cd18c5 0xc7c34149e58202)) (q (w 0x285653085ec9417 0xd8a54ac3c90d69 0x29c44f4ac5823e 0x2cc62c989b6963f) (w 0x24da5e2c5150d29 0x186430b88d10e26 0x315e5a389429797 0x2f9c62b83af11d9))) (q (q (w 0x247e48f867312ae 0x2f9e4838cb313d5 0x250c62bc4410bc5 0x1f5465b86a50bea) (w 0x256c1e484030ed2 0x1dfc1cc89570d36 0x8fc0ff83fb02c2 0x241c48f871311a2)) (q (w 0x24fc4e28be7126e 0x32dc62b477f8016 0x1c544ab8943047e 0x1dfc3e886a50bea) (w 0x1c5425083588eff 0x1f440d686a50732 0x21d44df89070ece 0x1c5c3bf8427174a)))) (q (q (q (w 0x6b648f8907000a 0x24dc6598ad50469 0x247c0ff89070e26 0x1772250c00b127e) (w 0x2f2c25088d10482 0x255c4a188750c6a 0x241c3ed87a918c6 0x27144e681ad123e)) (q (w 0x9040cd8a58835b 0x18d438a819b8bea 0x6b435289571286 0x1c4c66e8936835b) (w 0x250c31a819b11a2 0x1f4435285f512ae 0xcbc534419b835a 0x1ac1408a9d11a2))) (q (q (w 0x2f2c0b586a5168e 0x1c843e886bf049e 0x256c56989571286 0x4bc655879d138a) (w 0x10ac0cd893b19be 0x7fc483894d1142 0x23b4005893f123e 0x1e0455b84948337)) (q (w 0x161442881f30872 0x23b438b845f0a72 0x255c2c085750386 0x66c4a9894b126e) (w 0x6b6005893f120e 0x234438f860517e5 0x6b4035809302da 0x252c49b80f30e2e))))) (q (q (q (q (w 0x7cc476819b12a6 0x24fc4ab858510a2 0x11744a341ad8016 0x13dc2fa85f7092e) (w 0x5ac2e586a500d6 0x271439087a30fa2 0x24ec66f812f0f3a 0x21440f981ad12b2)) (q (w 0x15d42c285810386 0x252c49b843912ae 0x24fc483819b12a6 0x23b20cdc9430016) (w 0x250c21c81ad9702 0x2c49f894b126e 0x124a250c19b1056 0x116c28a86170872))) (q (q (w 0x66c0d6882a8e2b 0x1c5e333868e835b 0x90454c825511a1 0x21d42ee894707a6) (w 0x154c2c485b30d3e 0x23b42f884af0292 0x20ac00289071142 0x256c4a986350336)) (q (w 0x298444e477f8d36 0x1a9446889470fa2 0x241c2fa86190c16 0x109c2f888ec8f03) (w 0x11043c0877f08d2 0x20ac2ac8005035a 0x70c25089530336 0x1882002c5810aea)))) (q (q (q (w 0x144a141ad84f6 0x12863c08942800b 0x13dc35f86630d19 0x1e0c54f847d12b6) (w 0x1a943e887db138a 0x2c49f84290856 0x23b2214c9430c6a 0x182446885dd0482)) (q (w 0x12844a186350852 0x2794609442992a6 0x24dc50789428eff 0x10a64a984a10852) (w 0x1dfa250c1f90805 0x158c24c8091013a 0x924545477f8872 0x12745a480a7013a))) (q (q (w 0x10e42b1877f09c6 0x24dc4a18cdd0c82 0x1449d84291296 0x24fc2c085750386) (w 0x66e0cd882b0016 0x17d430d860d1985 0x1a943e88a611286 0x252c49b819b0bea)) (q (w 0x24fc002893b0852 0x15d40e189070016 0x139424a40058b02 0x66e0a485530122) (w 0x1712002c00512ad 0x1f9434941c38b2a 0x29c2b1818a8853 0x1e06295849c8eff))))))) (q (q (q (q (q (q (w 0x164c3cec69d12b5 0x1a844a34851800a 0x22760808c1290eb 0x51c450c0910311) (w 0x247e5a488ec920f 0x24da4a5c11116bd 0x1a8400249598ac6 0x2ce44288544937f)) (q (w 0x24fc49d85fd0856 0x247c4ac85610ab2 0x1272428c9bf128e 0x10c0c3491f814e) (w 0x17f443a49478072 0x1a8c49d4875800a 0x24fc34e895b153e 0x1a943e889c50016))) (q (q (w 0x2f62005c0050856 0x21d465a49598226 0xd5a005c00b10a2 0x622428c24101fe) (w 0x2c7c0c34875814e 0x27961b88354937f 0x20aa52cc3711211 0x1252389c00b0e26)) (q (w 0xfbc59f4a698132 0x2ce61208352963f 0xa92195c32b1461 0x11c2518c265065e) (w 0x124c24e84eb00b6 0x17cc34f846c967f 0x2f2e0228248974b 0x213a5f3c5db05ba)))) (q (q (q (w 0x145c5b54bf38776 0x315e30186a496d7 0x5400d801f0fbd 0xb9c06f4ca59076) (w 0x41c0784cb385b6 0x2be60758af8996b 0x6a1cac3950341 0x267265bc5130a3e)) (q (w 0xd8a65cc5fd0c06 0x314a661c9cd025e 0x73a629c9a5002a 0x13cc3374cc9872a) (w 0x134c22b44f38612 0x333e2c985468cdf 0xc7c3fb80a11119 0x27845834cd78646))) (q (q (w 0x1bb43f68b0699bf 0x33b652c88b099cb 0x1dd2677c5ff111a 0x252e0a3813d1296) (w 0xa72678c1070ee9 0x8b45b34cf385ae 0xf561ea88b496cf 0x185c3068cf5917e)) (q (w 0x2f7a67bc5f5045a 0x33d25efc22b045a 0x2f7c446860f0c32 0x17d41168cf7114a) (w 0x1f4453087dd0e7a 0x33e608d894099eb 0x2f8c67dc2411161 0x18644584cfd9186))))) (q (q (q (q (w 0xa7404587f699ff 0x305c131830d0646 0x41c1cc8a9d0eea 0x22c41208a5906a6) (w 0x294c67c884503f2 0x230c2fa88b90452 0x22fc67e889906e2 0x164c2e24cfd99fe)) (q (w 0x1f6c45487a919ff 0x7e464186a51702 0x2c9c42288991596 0x17d452989590226) (w 0x207c1b98cfd1186 0x33f634e88c69907 0x33d44584c839906 0x320c34e88c70d4a))) (q (q (w 0xc845d14c838bea 0x253c10f881e99eb 0x33d414388bf00f6 0x25443fb822b045a) (w 0x254645c82290d9e 0x320c456857b1185 0x3406089881e9907 0x340e07f810f0ee9)) (q (w 0x341611f80350545 0x1dd402b8cfb0545 0x320c075836b1a0a 0x2a744614d0586e2) (w 0xdc41a988b90452 0xdb417d829e9a0f 0xdc46418d0704c2 0x4a45464d059a0a)))) (q (q (q (w 0x33b467d8d04951b 0x33ee1b88cf899db 0x22c2682cbd91185 0x2cd43fb494b9296) (w 0x17ac186831d0c92 0x1f4439e8a611746 0x2a3435288690fba 0x341444c894b103e)) (q (w 0x33b4446822d06da 0x1a8c454869d118e 0x252e35088b519de 0x1a4424b85d916fd) (w 0x22fc3fb852d01ba 0xc7403588a5088a 0xa1c5ef85ed063e 0x1f4439e8a611746))) (q (q (w 0x8ac11686a50fba 0x341444c4b7f911a 0x33bc6768c8316fe 0x1a4401e8b4c96ff) (w 0x604296821501ba 0x1ac45288bf0fee 0xa1c5b3831f063a 0x1f4439e8a611746)) (q (w 0x341444c86a50fba 0xbe41b58b7f103e 0x8ac11683030602 0xac4676888d1906) (w 0x33bc35188a906ae 0x100a1b5c6a1116a 0x29443b6884503be 0x21a435288c30fba)))))) (q (q (q (q (q (w 0xefc1f083f11132 0xe64677836b1296 0xdae3508355116a 0x1724a5c56313d5) (w 0x19243fb830b166a 0x2e8c2f5807b061a 0x1c8439e8a6102d2 0x3ac35287dd0fa2)) (q (w 0x3cc116811f06d2 0x1a8445a85ff06d6 0x1a8c0b08ced111a 0x2264546886880bb) (w 0x1741b683e107e2 0x1a8c454869d118e 0x1ac222806880bb 0x17468043698bda))) (q (q (w 0x46c678405d86d6 0x1761b5805d04d6 0x1c84530836902d9 0x47c3ee87d10196) (w 0x2a3460886a510d2 0x7c41358cfd045a 0x46408388450eea 0x3cc1b788990236)) (q (w 0x17fc02e8373103e 0x22d21b4cced111a 0xda61b4836b8d42 0x1efa3bac6a31151) (w 0xda43ba4b358ede 0x2d365fa8bde86d3 0x14b424b84391161 0x1ac22288bf0fee)))) (q (q (q (w 0xa1c2f6831f063a 0x1f4439e8a611746 0x2dfe115822d0fba 0x33bc5a686a5114a) (w 0xda4676888d1906 0xdbc44c8373103e 0x230a02ec36b00ba 0x22c46418369941e)) (q (w 0x181445f8609114a 0x3821b5cced111a 0x2f4a507c52f043a 0x22e41148ac90226) (w 0x18d44584cef80ba 0x126c2b286d719fb 0x1fdc29686950d22 0x22fc6778899063a))) (q (q (w 0x229422286490c96 0x22d45b385ed0bd6 0x1a8c35088c71152 0x1f445308c830d3a) (w 0xa1c0358ba3061a 0x8b435287dd0e7a 0x33b4446836b0456 0x340636588c299df)) (q (w 0x278445685930d65 0x197446386490fa2 0x1ec3fb852d0d22 0xc34115822d050e) (w 0x1cf45d1831f117e 0x22645bf88b50fba 0x207c5a688a50d4a 0x33b44468cef06d6))))) (q (q (q (q (w 0x14b434b8d011906 0x320c44c831f117e 0x2d344528ba3061a 0x33bc40f807b0fee) (w 0x1a943ee873d050e 0x22341b5822b045a 0x25444614b7f99da 0xefc392841a92a3)) (q (w 0x1ea43e889e10d6e 0x1cf45d1830d0fb6 0x22341b586a50fba 0x22e4564836f19da) (w 0x1a74463822900ba 0x231c4a888ad0b26 0x2dfc02ec36f0d3a 0xdac35287dd0e7a))) (q (q (w 0x1724a8cced111a 0xdac35287dd0e7a 0x230a02ecced111a 0xc7c45f8b7f99fa) (w 0x2e8c4a8805d1132 0xdac35287dd0e7a 0x1763ba8ced111a 0x5b21b5c5eb1169)) (q (w 0x44c5be477580f6 0x181418f8ba292a3 0x17fc34f88b49907 0x9046684ced911a) (w 0x231a677c5f51162 0x34065408cfd8d36 0x1ecc2f54d05845a 0x340c1aa4d078eae)))) (q (q (q (w 0xa8c1328269153a 0x180c67788be9a13 0x34364e6867c9a17 0x33344584d0f9502) (w 0x22a2688c8a5199b 0x8b46828365025e 0x3336666888c9a0b 0x342e68586091119)) (q (w 0x2234689c37b1671 0xebc31a88bf0c0a 0x345e1df8c9e9a2b 0x2b3268cc12f06c9) (w 0x82c20f4d1b848a 0x2d365a6881e9a3b 0x1a943ee86f51a01 0x2d34446837b1132))) (q (q (w 0x17444a822d1152 0x22d4307888c969b 0x22c439d844b17be 0x4bc1b2875715a6) (w 0x17444a822d169a 0xd925a6c5f5103e 0x17d41168bdf9a1a 0x22641bd888c9a03)) (q (w 0x231c67b8a8101d2 0x1f4437a8a610d36 0x4bc45486a50fba 0x17d45a688a51a02) (w 0x207c02e8895045a 0x1fda5a6c57b115a 0x2e8c03d830d186e 0x1a943ee873d050e)))))))) (q (q (q (q (q (q (q (w 0x2234676822b045a 0xf2444c83af06f6 0x207c02e8895077e 0x8d46784c379152) (w 0x16242ab8c071826 0x342c45286b71162 0x1bd43e887ef0d4a 0x225461b8c9f139a)) (q (w 0x21a261bc8a900ba 0x22541168c37155e 0x33f42bd88ad00ba 0x2adc24b4aaf9152) (w 0x21140f9816b00d6 0x22c422284390b0a 0x1a9468588a51942 0x1c7c5a6857b115a))) (q (q (w 0x1f443ac87a90dda 0x2abc0978365139a 0x8b402e8895103e 0x22941b488b0955f) (w 0xda635285f51a16 0x1cec3e88c83117e 0x22fa39dc757139a 0x1d5e35283690c0a)) (q (w 0xc743e286ff0109 0x11441438ba30cb2 0x17fc5b385eb0bda 0x320c34c88b508a3) (w 0x1f743e8873d14c2 0x231c34d88a90eae 0x223444c873b1502 0x2abc0b0837f06fa)))) (q (q (q (w 0x8ac0038003045a 0x1cee02e8895055a 0x1c001822d08a1 0x1f7439e82ad0456) (w 0x1fda001c7d114c2 0x13dc29685c90402 0x1c5bf868c800f 0x19242a188a50c3a)) (q (w 0x8b42f585ed16ce 0x1f6c3d487d114c2 0x4bc001888d19de 0x15ec456869b1152) (w 0x1bd41b288c70ce6 0x8b402e88950fba 0x2d1c1a18a4a8007 0x22e411483af083a))) (q (q (w 0xc1b440078e76 0xe1df80071132 0xc1b48ca3193d 0x22d2001c05d112a) (w 0xe46380030d32 0x1a115c22d1501 0x1bd411588991a2e 0x17444a83690fba)) (q (w 0x333445240038006 0x17d46858605000f 0x8ae00188bf0d4a 0x22c405382411a11) (w 0x17dc452888d116a 0x8a42fa8d0b0c0a 0xc45f873b1172 0x22641d7841c855b))))) (q (q (q (q (w 0x1cec5d18c83061a 0xefc39e8003117e 0x8ac3ee86f5193e 0x1146156805d112a) (w 0x1fdc1318d031449 0xc3466b8323053a 0xeec42281f9182e 0x22e41148399153a)) (q (w 0x22fc39d857b115a 0x8b41b2811f0006 0x22344588241055a 0x327c1e3886908a2) (w 0x225411587dd0dea 0x44c07c422b80ba 0x22c4228888d0456 0x22641d78b388457))) (q (q (w 0x114444688b10456 0x1cec59c422b8e76 0x1072156c8b1075e 0x327c5d183bf061a) (w 0x18143ee86f50e7a 0xebc156888d0eae 0x22fc39d805d112a 0x2ec464142ad8006)) (q (w 0x226400188bf0eae 0x1a6c4544003855a 0x342c6884451825e 0x27343e886a50bea) (w 0x2264001888d1a0a 0x2254115881f055a 0x8042e5400380ba 0x1772156c50f0457)))) (q (q (q (w 0x289239dc2410c36 0xc3456d47578226 0x292e67a8ba30fee 0x292c557cb391119) (w 0x327c1df83d310d2 0x1a943ee86f50e7a 0xebc36188c71162 0x292e001805d112a)) (q (w 0x1f7439e8c83155d 0x292c44c86a51162 0x1924334836a955f 0x19e42e5436b845a) (w 0xc2c13288b50bd6 0x21a41df80c506d6 0x22343fb89b50806 0xc8c3b68a610f52))) (q (q (w 0x1f443ed830d063e 0x8b43528c170fba 0x29ec463436b83f2 0xeec42281f906d6) (w 0x22645578399153a 0x22e4114822d1496 0x15ec456805d112a 0x298434f83d48453)) (q (w 0x4bc35288a90fa2 0xf2444c837d103e 0xdae02e8895045a 0x22341bf8451103d) (w 0x1a943ee873d1906 0xdac46386c31132 0x8a46868c9f06ca 0xc02e8895045a)))))) (q (q (q (q (q (w 0x226468788c68453 0x8a445f86cd0d7e 0xc02e8895045a 0x15ec1b486d88453) (w 0x2a044e687d10006 0x17444a83fb045a 0x345439d405d918e 0x180c44688a51162)) (q (w 0xc36688bf0c0a 0x18143018006845b 0x226402e86bf117e 0xc11485f5045a) (w 0x1e2c486bc8007 0x1d5435a405d8c92 0x2c4a116c3c90453 0xdfc51243698b12))) (q (q (w 0xf5610585b486d7 0x11461bd83a31671 0x2d5456483df1649 0xc46145b598fe) (w 0x1cee0f381c28007 0x2bfa3aac6631789 0x1bfc5c847f7888a 0x111454f46ff810e)) (q (w 0x21166558cce903f 0xe0468e4869825e 0x22561968b10911b 0x22662c981ff0b89) (w 0x151a452c4f70b91 0x14bc2e848a9823e 0xc44848ad843a 0x2e005882a8007)))) (q (q (q (w 0x4da322c4cf0c89 0x1b0c66041378ab6 0x22462b1889c9057 0x2502429c55f10a5) (w 0xd1c5e1489d86e2 0x184e3098a309163 0x214238ac5570e29 0x17ec5c6485186fe)) (q (w 0x22e600e8b6c916b 0x93245fc36f16a1 0x189c3dc424d801e 0x230e3048b368f73) (w 0x309a2dac6c70b69 0x167426e48c78d8e 0x936049824c89bb 0x263a26ec4fb09b9))) (q (q (w 0x8e45f149418bfe 0xc07b8b869463 0x29ee00f8c409497 0xd92557cb411901) (w 0x48c2a44ac984aa 0xe2c1b04adb8896 0x2c4617885ea95ff 0x2c9602285d70885)) (q (w 0x5a2549ca930fa1 0x264c6054b37825e 0x246c34e89b2969b 0xd6c0228b8096a3) (w 0x52409f879e96cf 0x2dfe089835a96db 0x1e8a5c3c44b0a91 0x2e8e09785cb09c2))))) (q (q (q (q (w 0x6825d8c7b506c9 0x2f0e0ea81d70406 0x196a5e2c13106c9 0xb1c11b4c0b85e6) (w 0x30de0878c78984f 0x310609f80ff0309 0x31e60898c87164d 0x25fa63fc3af132d)) (q (w 0x222a640c5990b2a 0x3206640887b0b26 0x31fa4a2c9451329 0x31fe1be81131212) (w 0xc24333846b00d1 0x21fc0998a6e88d7 0xd52641c91112e6 0x31fe1be811318fe))) (q (q (w 0x4cc643c59f0a8d 0x328e1be8b2c993f 0x33063fa81f71085 0x33040f081eb0fe5) (w 0x5400f87e69983 0x1ee2666c8130036 0x335e33f86830596 0x31a2500ca011625)) (q (w 0x242461e4c6983f6 0x16c2a94ced820e 0x1f1c35c4cef80ae 0x29a621d8a688f8f) (w 0x321a678c59b0d65 0x1dec22b4c878252 0x149c28d801499eb 0x1b7600186dc99ef)))) (q (q (q (w 0x1baa370c0030dc1 0xc37146eb8006 0x1ba600186e88dc7 0x1d223a3c0030e8d) (w 0xc3a147498006 0x1b9e00186e68e87 0x4e239fc0030e7d 0xc51f41398006)) (q (w 0x11560018454947f 0xaba194c0030651 0xc00642af8006 0x2ff60018bfc801b) (w 0x16ea001c0031711 0x13dc34b4b898ada 0x1ccc12e4697861a 0x39c0e047338dd2))) (q (q (w 0x142c40b40e781ca 0xb5434841c192da 0x1b7437c4cfd85c2 0x1cb2680c0870df3) (w 0x14243414d038dd2 0x5400d87e09a0b 0x1292684c987003e 0xf0422a4d0b8dd6)) (q (w 0x1712686c403080e 0x15ec4194d1183f2 0x345e5a388349a2b 0x329268ec3af0d86) (w 0x1f543524d1f8aea 0x1a04691c7c91a43 0x349641e862f061a 0x9543e88a610bd5))))))) (q (q (q (q (q (q (w 0x10745108d278d4a 0x1b0c1fd86491a4a 0x1a7441383af177a 0x20dc68e883d0bee) (w 0x32c440d4d1d8d32 0x20cc40e81330b0a 0x15b465285a90b6e 0x20c468e86bd0b12)) (q (w 0x1b0c34e869b104e 0x32c61d78bbd0996 0x78468ec5851035 0xf7c41585951906) (w 0xf942a0883b1042 0x345465883eb103a 0x2af21f2c69b1062 0x320e2f98abd8462))) (q (q (w 0x32c60a48cef0305 0x345634f846f0aa5 0xb6e17282db0841 0xb962ce84470a89) (w 0x1e22692c37106a5 0x195a694c5910b16 0xdcc5af4d2b85e2 0xb9c05b4d2d821e)) (q (w 0xd8c51589b4816f 0xd0c47042e7878e 0x18ac3564d2f934a 0x18243018d2e9a63) (w 0x18ac3068cdc9a67 0x34de69889a89a6b 0x20ea204c4110812 0x2044b444118216)))) (q (q (q (w 0x1e243b784569a73 0x624075818a8edf 0x4f40a387649a77 0x34fe12a83609a7b) (w 0x34be2fb85ff1a5d 0x23f26a0c62b19b9 0x350e31589a917c2 0x26a20f1c1e302d5)) (q (w 0x351e6a18d458d9a 0x34ec0c481490ec9 0x352621c86228313 0x8cc2ee85e10bca) (w 0x17ec31582851a97 0x25a26a6c8e1134a 0x32940408d4f9a82 0x35242ee80451a7a))) (q (q (w 0x18ac25b84b3095a 0x95448b836d0bca 0x321a6a4c24f11c2 0x221435287d1138a) (w 0x1a8c4d6815312f2 0x3294075869d0eca 0xadc1248d3d17a6 0x17ec25b84b3095a)) (q (w 0x238412a891706da 0x1e442884d3d849e 0x33c42c9859d097e 0x192c5b085470d06) (w 0x23f23c8c94d0c4a 0x35242f08d3d048e 0xa2a69ec9a50c56 0xc346a68d3d1a96))))) (q (q (q (q (w 0x26942fd84090c56 0x105447089931a8e 0x26942fd8bf5082e 0x10266a188e11a8e) (w 0xa2269ec1010ec9 0x1a8c48b4d4784aa 0x26a460a8d309a93 0x5043b24d4b857a)) (q (w 0x35464a58c789a9b 0x26a460a86c31a61 0x186c6a04d53857a 0x26a43618d429aab) (w 0x143c6918a069aaf 0x34bc6a186cf1a12 0x12cc1a08ccd061a 0x26b432584ad096e))) (q (q (w 0x10241a189a51aae 0x353c4c944099352 0x34be0978a7c940f 0x238403e83411025) (w 0x353e6998bf90906 0x266a67ac6eb19e9 0x16144304d578d42 0x266c3068b4c9ab3)) (q (w 0x12b425984b70812 0x8cc1a988fc9ab7 0x25a46aec0810516 0x105418688e11ab6) (w 0x1a943ee873d082e 0x12dc65285f51a86 0x2d326adc4ad0966 0x12cc25b8d5b0c1e)))) (q (q (q (w 0x356e204899b095a 0x1a7c48b8d1912f1 0x11142f986a1049e 0x33344d2850d1a9e) (w 0x356c31683410686 0x1f6c3c187dd0dea 0x10244cd8d330d4a 0x12b425984b7194a)) (q (w 0x10246ae88e08813 0x34cc35287dd0e7a 0x350c20b8415061a 0x12b425984b7194a) (w 0x10566a08b4c8813 0x12dc6ad840912d2 0x1052204c4ad0966 0x105625b84b3095a))) (q (q (w 0x176a68ccd3512d1 0x11a5e5c5dd1796 0x1782699c0af0882 0x4c42a34d358882) (w 0x3fc08787649a83 0x1940308bc29a9f 0x17c5e14d5b802e 0x6826aec01700c6)) (q (w 0xd526afc10b01fe 0x23f41be8113182a 0x61a204c409057a 0x2a9a6b0c13f0202) (w 0x26a26b1c06500c2 0x3596297868d0d96 0xd241a5862b0c5a 0x359e20482bd056e)))))) (q (q (q (q (q (w 0x11b424485db1325 0x2212244c62b0966 0x152a6b4c40503da 0x2f0c442813319ca) (w 0x119403280610ace 0x16e42448593002e 0x26b448b83f912f2 0x111434c86a10d3e)) (q (w 0xaf425b84b30582 0x359c4c38409125e 0x4cc0f68c5a8913 0x75c10281a09787) (w 0x2214672c1d503af 0x5c031805f1786 0xfe413889790b72 0x1a8434f89ad122e))) (q (q (w 0xb0431685f30d32 0x261c18684b70966 0xaf415b83491ace 0x358a138c409125e) (w 0x5c032806103ae 0xaf416083f9096e 0x316c097883a80cb 0x24bc18681d90412)) (q (w 0x3b421741d78812 0x4bc62d40438086 0x32ac2a540ed83fe 0x10c4ec4c5b8b26) (w 0x127462d811f03a2 0x75c076883b0146 0x22140328ba50a5a 0x1bcc5e185b9049e)))) (q (q (q (w 0x12cc45e862d0a82 0x359c4c3830d096e 0x24bc15b83490696 0x26b41388489088a) (w 0xaf416083f9122e 0x1a7c4bc40438812 0x1a64350804300cb 0x3b65bb86a48087)) (q (w 0x101c0ebc3991a6d 0x9c6204892f061a 0x31e2244c373164d 0x182c4c946f386e6) (w 0xadc1a58043117b 0x264a021c409057a 0x17725bbc0430c1e 0xb0415e89931446))) (q (q (w 0x31243ee4a238c56 0x2f0e51188fc974b 0x2182021cb770086 0x1a644d644118822) (w 0x2e406d4b778792 0x31e60888d3c9893 0x204c1a289d71349 0x24bc4c382011957)) (q (w 0x34de021899b0812 0x278402189d71335 0x34f6204892f0792 0x358e430857f1351) (w 0x26941a2881303ea 0xf242028d371a7a 0x2784204892f061a 0x266a69bc7dd0eda))))) (q (q (w 0x32ae4f080431956 0xc34270844b0f21 0x266c2fb89e1138a 0x8fc3b247918086) (w 0x5140c04d3d8276 0x26b26b3c37f0216 0x281a6b5c3c90d36 0x27144db4d6d8bfa)) (q (w 0x26c11f82a29adf 0x35ce3718c469ae3 0x2a026bac3cd1109 0x1f7437a8d7784aa) (w 0x1af3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012062339038109700),(2,1491011),(3,1153061708312854623),(4,13909313446075121041416),(5,548888),(6,2435096330065307287556),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,515044718053547161499015979150),(29,7674566192526900969608),(33,15772475569),(46,1153061705090981983),(50,15772475478),(91,1067465272343003277),(95,3210026235790281138205),(97,38884340957047103400135936313234882695),(106,207264452165664),(113,4219246330294658346999938901147780),(115,86441664369572614550757395),(116,8412530502476195242009),(118,468410099535577120),(124,8449455562006065258644),(129,968373436358566035),(155,1013428127148531847),(156,212945636025492529259076435972),(174,53198824209243672341971077),(196,581897108391316621175764877444),(199,13208337187766832390185),(205,534855084371945943980223701127),(214,1049465172316979241),(217,57181114974240),(221,65289410679069454651039877),(224,1135017066924613713),(225,1585320400987095071),(235,17181794365),(241,10330316306611169271816),(242,77380144848956864553558185),(276,170982581846078),(277,1585320400517603345),(278,1400689310483095607),(282,8191327264457543114887),(283,160531650748420),(292,810742502202318980),(293,1026915284316102788),(294,69823878703367138647023751),(302,10847144907794660253702),(303,10847144912193109417990),(312,1441292634018947104),(313,1035927981531660455),(314,1035923583082487942),(315,1035927981128999046),(316,1035927981531652230),(321,1031425481885687961),(341,118210385412150),(342,1585329197751476241),(343,3910984495092619116572),(364,42373889006622803336390581270682534036),(365,9445800424966601416864),(370,1540300897388191817),(371,2398346975798534316054),(375,12101681162681919782980),(379,130870278536229392593764366),(396,8043649714781443809426),(404,277330607695589446404865884176),(405,8633945523490613698722),(415,8892384591956164354210),(436,1720497661725778023),(437,54710129053215347442876561),(455,1878035133500973082),(458,981889732597473426),(463,139652406165558),(464,16980410396),(475,8633927506343123763357),(490,4746561748935957752424567479197849),(495,9408893426020367302818),(498,9408978994412616089624),(516,15772164273),(520,1058445428233830424),(522,15772483785),(524,77681453772958617790742664),(531,80273342496835),(532,633902378027517763353822347440),(534,887298196832829572),(535,896305396087570564),(537,178125984538628),(545,1026932878649892996),(552,1031430430090764457),(554,14905446628855839596585),(555,12027736546106405347334),(556,12027736550504854511622),(565,40047841438432966402568670886589694087),(566,963883583378350214),(567,1035941177416278150),(568,1035945575865442438),(575,7969961827575354613895),(580,100617461989529),(583,72544146368541726703468748),(591,125906229469337),(592,11806353092076257116189),(594,15053020595190753755202),(596,923326993851793540),(599,932334193106534532),(602,986377388634980484),(604,119860593524899),(612,887303695062114436),(619,1612345848116158543),(620,871608923411475773052359835680),(622,15237582624165011775561),(624,227054990180374),(633,131957436235919),(664,11806208974138932199455),(669,1585320401456848921),(678,12617996332615760011289),(693,230903750811674),(730,631422266450121243997699850400),(739,38386973864497125079121951),(760,968373436022988947),(777,8892371076208741654664),(778,1697892797807820832),(793,200118431744044),(801,1080994217999302828),(802,138554573168781),(803,1135037413527748780),(811,13503521126143398363182),(812,13503584177088541343790),(813,13503584176538181550126),(822,1144046262788341934),(823,12027736547755672788998),(824,1144045712428351662),(830,3375208),(835,8191327264457945718919),(843,9445818463007428714545),(878,1751936540138848260),(879,11437553313091718209561),(880,1769950938648330244),(881,1787965337157812228),(882,67102393593621030745907350),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,3514711),(887,1031443075414007961),(888,1544791853705510950),(889,8412539555860442194052),(890,3547447),(891,38386973864500975047852064),(892,1193490186344906756),(894,3252489),(895,1260136399559269751729759626670037723579990020),(897,8449478083853298245780),(898,118207969411100),(900,31435650307130816536387592),(902,3547409),(903,3252501),(904,12064648055249806393410),(905,4899495977),(906,1085493418707771593),(907,77380144848956864486310063),(909,2892057),(910,257506036793989633953746812936),(911,3514649),(912,3547417),(913,3547421),(914,193524851810398),(915,3547423),(917,3252517),(920,3252519),(921,252559716987521837668862312452),(922,3350823),(924,3449129),(925,1585320400987086873),(926,3547433),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(936,65289410679062857111486612),(937,11474343210751126437896),(938,77380661380308926490812592),(939,55617266184823383363076241),(941,11806488200064943972400),(942,3252549),(943,139654956302364),(944,65289669037080275546341511),(945,3350847),(946,129202415255684),(950,3547457),(951,2150187984958800258232302042628102),(953,3318085),(954,10330361346455935025169),(956,80273342496875),(959,7416419872882147139732),(960,72846340934460285912645768),(961,3514697),(962,756685010740740136),(963,125354124558468),(964,14610298737421724516418),(965,900800198816596040),(966,864771401797632064),(967,138548264091780),(968,8377546361207976546753378653487120),(970,1396149973036556313),(971,3449175),(972,125908511432852),(973,188574767890526),(974,12281954371),(975,1143994578694602878),(976,1080944183911415920),(979,3023201),(980,3514721),(981,963850593599782998),(983,31435871654534059164729352),(984,3449191),(985,3481959),(986,2941239),(988,4021795574921199894572),(992,819735405523927094),(995,314470926191642825358326612016),(997,3481969),(998,77379554463065167451390111),(999,1035908187637710950),(1002,3449209),(1003,9335106449725394895010),(1007,684627416702812184),(1008,1008886589873487968),(1009,98965845491844),(1010,1153061706366836926),(1011,657604719426961424),(1019,188029844250711),(1020,5172640917321664286063109030035616),(1025,70126220906302428560302276),(1026,869295344739147911),(1039,1540340482491293783),(1045,1148557008569901229),(1046,125357748199465),(1058,4685909891719199383574),(1064,1031423831812808851),(1065,1085493419378811016),(1076,4685909891719199383577),(1082,65289410679062857581273238),(1083,711649014467035166),(1094,77378373754336013704224921),(1096,125907571515539),(1098,62870599741582824055120008),(1100,12987079838376353341465),(1102,824258248953725061),(1103,8412544059460069523593),(1104,65289410679057909309161607),(1105,1396163717603188767),(1106,1585381974309847072),(1108,188026622558295),(1110,77380144799411771630887057),(1112,9408924951217557463185),(1114,13208440776058034642985),(1116,7969898764534845603987),(1117,238048428613654),(1118,132506923639015),(1119,633898146528692003997742284960),(1121,100616589090889),(1123,631425893486019157450353451170),(1129,210560637919254),(1143,69824827285535),(1155,65289410679070554162667655),(1156,1031425481885687956),(1167,70125667467947571225632921),(1168,756688860038086696),(1180,1035937877538299975),(1182,1080990366486749295),(1184,126459138875433),(1186,131956697792617),(1187,7969880750134456926341),(1188,5192876272810820787439669213397137),(1189,110513066549381),(1191,626470506292979722898237571232),(1192,1139516820946329753),(1194,12987016787980630630425),(1196,1139516820879220889),(1198,7047444454062500708488),(1242,11806208974138932191261),(1243,1540287703718486089),(1244,1080990366620786742),(1245,6936804533563372576901),(1246,1720444882952577055),(1247,564565947324812474808181899412),(1248,869298094323474580),(1249,106115020071065),(1250,3383639),(1251,12654934849062871531528),(1252,255044061059611549399232200712),(1253,31133308234815862091358230),(1254,3383607),(1255,38385424085766964454301704),(1256,154485544902678),(1257,2287643980713353723924),(1258,1400689309610598431),(1259,1720444884228038718),(1260,65289410566464070132859025),(1261,154487692648470),(1262,3468379716618840883208),(1263,103366442524805),(1264,3383679),(1265,689133764974657566),(1266,846777347407683732),(1267,572008835561537558),(1268,1013428127551529110),(1269,118760746164357),(1270,16175177908),(1271,15906275440),(1272,1134995623226376222),(1273,101715093749800),(1274,8633945526239057166495),(1275,65289115531152180200521864),(1276,110514073411737),(1277,119309092462664),(1278,188572754493472),(1279,572017632325910560),(1280,38387564200849228897583136),(1281,119307280056392),(1282,14429880446),(1283,15772483656),(1284,64987179143083960426365063),(1285,111225344864159681416273961),(1286,1139543212447015108),(1287,72846082459332233862955144),(1288,977386682523910208),(1289,833250047998476328),(1290,1860043827621445670),(1291,176478126587936),(1292,1445708813008764960),(1293,140200617967670),(1294,105561572507702),(1295,1585320401456832537),(1296,833265441161150488),(1297,129208187003049),(1298,55616823417926319323906193),(1299,977381184965771318),(1300,1720444882952658999),(1301,2629943),(1302,57429843203460139597349006),(1303,10268876828),(1304,9334921796642577686697),(1305,67101249760377172994998414),(1306,92369245610024),(1307,109961431654472),(1308,100065827004470),(1309,139648245604478),(1310,131951664210032),(1311,262470492037476332793191841836),(1312,103366442524819),(1313,77380144655278989490192553),(1314,6936804533563641110676),(1315,77380661164109754017243289),(1316,7010591510957722353799),(1317,14942159953224739758086),(1318,101715093667880),(1319,1053947328648847525),(1320,1139511872942481556),(1321,139100570427549),(1322,7010591510958125162646),(1323,1031427680908943508),(1324,1031424932129874068),(1325,1044936279962443912),(1326,2629736),(1327,76473450290566917828976800),(1328,3383655),(1329,7416419872882348327024),(1330,77380587593335931865440432),(1331,77380661308242536426627225),(1332,7969930299079226695813),(1333,8560158544446727987336),(1334,227055460081686),(1335,436900846740176918),(1336,3579091736498750619670),(1337,7969862734086948462728),(1338,968358042658701342),(1339,4685909891720205828118),(1340,72845197092194933510815880),(1341,8634058124478226407589),(1342,227052842434582),(1343,14497194132),(1344,1396185707835744294),(1345,65288783422205409042309253),(1346,2629929),(1347,9371954918370892693659),(1348,5152286701149998147341654684778638),(1349,127558718398628),(1350,572004985794191385),(1351,210562785665094),(1352,11806488217657465503775),(1353,207264250781766),(1354,1720444884026400823),(1355,2109625643747786017824911181217800),(1356,572008833883758630),(1357,76171182126846890114384068),(1358,9335106447525834768546),(1359,1540300898059345990),(1360,1139538264443166916),(1361,11806488200064608370720),(1362,101167217672253),(1363,5152281742740121736583994464714894),(1364,188569935462422),(1365,846777897163399315),(1366,210019539738718),(1367,126457260343401),(1368,1585329197751541792),(1369,633896029395834128106291191965),(1370,12987016787982039646225),(1371,193528073035808),(1372,10330361346455935041553),(1373,72846488539946319787458735),(1374,8634116660276118233255),(1375,99136086609449551411879944),(1376,58337681405931763667304593),(1377,31435650338658765123092488),(1378,170434436251703),(1379,99135754459968184181399577),(1380,1396172513025007638),(1381,101167217877140),(1382,1139538264442904740),(1383,58337607600940521033564319),(1384,864776896871931929),(1385,391851654179504150),(1386,193529012559904),(1387,7895855029175781105673),(1388,10330424401798990340103),(1389,12618036865012607426579),(1390,572010484829044768),(1391,6715326459403781218327),(1392,10330505461644010881029),(1393,127558718095493),(1394,10330505466592283009046),(1395,1265541734411264025),(1396,62870636653085369849487502),(1397,9371909852130196578344),(1398,716158662482231443),(1399,87421711728787),(1400,8855139752659871146012),(1401,7674552683927042113669),(1402,118757189034117),(1403,72845455238512379174199438),(1404,8191075032088595030158),(1405,1396151622304055327),(1406,113260906021007),(1407,1396149423549374502),(1408,11806208974137992675345),(1409,4503234731298638601069813579325582),(1410,8264789916147530276873),(1411,1720444882482896927),(1412,89464679944432381115809817),(1413,5192876272810894574414864539975825),(1414,42540427894171886084087061399695802528),(1415,1153060604975915181),(1416,13208337187765423038502),(1417,1720444884228038750),(1418,197370860912702),(1419,123709488136340),(1420,100616589066280),(1421,869298644079460514),(1422,99136086640987943144554504),(1423,1148521271623147677),(1424,7969822201690503454853),(1425,77380587588826831726772405),(1426,1049450876786745509),(1427,101167217803417),(1428,5192893616363044919269152202686623),(1429,77380144799408473029337248),(1430,103366442524825),(1431,101167217713213),(1432,12618144960201368461385),(1433,633896029395852146902847185041),(1434,3006791),(1435,10330568524683177787400),(1436,1031427681110368425),(1437,207264250781718),(1438,13577880128860883583024),(1439,591805464962424588981524570308),(1440,126457259827241),(1441,8301863583471933505684),(1442,8301904129062719373460),(1443,1153060609002873020),(1444,118760410620057),(1445,5213094309532466471032427897823368),(1446,125358956986572),(1447,99135754491495030840434705),(1448,16912465974),(1449,131956697014313),(1450,77380144655275690485457056),(1451,8855256897381701705751),(1452,67102393539577835217404049),(1453,1148557009375109293),(1454,9298023808193663434908),(1455,1031425481885515909),(1456,111225861386506744800010288),(1457,1080943079768596521),(1458,67102172214685994126139542),(1459,64986699608819880439218309),(1460,8855121781692070961176),(1461,71939277553794800009076881),(1462,9371914347487110922366),(1463,1135039057156775977),(1464,8855473062466562695209),(1465,5192876282482411811793592086970527),(1466,7121271975399778410646),(1467,1058472910387666999),(1468,131954817966121),(1469,1135007172259405847),(1470,1139516820946329748),(1471,846777897163456665),(1472,118210654806169),(1473,8633945523490613641361),(1474,227057674731582),(1475,1540287703248609302),(1476,1008928926440472734),(1477,7969961827575153287318),(1478,108203546837467972772487209),(1479,1720444883154198590),(1480,123314603042287727034376258),(1481,14497120277),(1482,210015244132399),(1483,1720444882952527919),(1484,10330320812410021150725),(1485,981897982156210240),(1486,1396146123806261255),(1487,11806425149670160670752),(1488,1657386792460812336),(1489,29319661219450039736467481),(1490,207262103035942),(1491,1144034165945630846),(1492,981902380337037398),(1493,11437260579115603533845),(1494,572010485298741280),(1495,1396149973036507155),(1496,197366028484630),(1497,1585336894333083680),(1498,869299739899117598),(1499,869298094457921700),(1500,9445872508401712857260),(1501,139102582915100),(1502,1148557009039663292),(1503,1585336894332600351),(1504,77378373745326066475860127),(1505,15772483753),(1506,1396163716931960851),(1507,435807185773826451725500874887),(1508,4685896368825487982624),(1509,8707908163810620702888),(1510,1657386792460812368),(1511,77380661164111953040498845),(1512,1396185707433091110),(1513,869298094457921684),(1514,1860056471401144375),(1515,106115557138460),(1516,1139516820879220884),(1517,2302056),(1518,1697874653382623240),(1519,57178295943190),(1520,1153060608667033781),(1521,1139516820879220900),(1522,1157525167309062198),(1523,71335183677941553137254565),(1524,210015244607582),(1525,1720444882952659003),(1526,1157565308946219072),(1527,141295700803648),(1528,468391955110477832),(1529,9334917296341484306460),(1530,2433128),(1531,468396903785332744),(1532,99135754491495030974652441),(1533,14094897809208430420000),(1534,2435096331165020241924),(1535,108312969494662),(1536,99135754568056224505602065),(1537,1026920230843105412),(1538,77380587534761645697310888),(1539,118210990350469),(1540,89464347758918367367462917),(1541,13503584176538181550119),(1542,1860056469454905366),(1543,1135006621900095622),(1544,468391955110477844),(1545,125908578541716),(1546,106115557138606),(1547,468410099401359392),(1548,972895727079120967),(1549,972895730300346391),(1550,3539048),(1551,1720444883154100286),(1552,9371815281487770419216),(1553,9298167939327409225876),(1554,633901773564589914151189856418),(1555,160531986292740),(1556,235851754373152),(1557,72845418376549429549342860),(1558,106115154485405),(1559,9663905808),(1560,579421832775745762476176982148),(1561,89464348038150891455676424),(1562,15053047628335000698926),(1563,65288783476248604302254213),(1564,77380144655278989489987729),(1565,1026939475719258244),(1566,1026939475719528595),(1567,1144052854421200991),(1568,65289927187903518518485139),(1569,1396185707835744278),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,4219246329085289787507094672441476),(1573,1585320400316006417),(1574,103366442524835),(1575,103366241058973),(1576,99515802632220),(1577,1080983771162443888),(1578,176475777458198),(1579,25233858633),(1580,70125925758396699048984712),(1581,38386973832966430800666646),(1582,118760410620051),(1583,89464348038150891925479460),(1584,7895918079571503816727),(1585,1396151622303997977),(1586,9445881514500046700703),(1587,7674638256168252850309),(1588,11806208974138261053457),(1589,3088737),(1590,905331838540906661),(1591,12986944728737324933137),(1592,855785096552431639),(1593,855785096551391255),(1594,77379554463060768935116959),(1595,1697910392141512736),(1596,129202885140614),(1597,7969822189595405721735),(1598,14093884491596093440062),(1599,106115020169369),(1600,1144031963700273247),(1601,589330189420618157237992784041),(1602,7969822190145161560199),(1603,1540300897387798553),(1604,8412544059460069523588),(1605,1085495068914524333),(1606,1080956276592681000),(1607,9445818464107209556049),(1608,12618036868861838041110),(1609,855785096552300583),(1610,13577880095875534782568),(1611,1540282755446136857),(1612,15200585535083281694728),(1613,549702808208366602769535254663),(1614,1031425481885589637),(1615,1540300897387995167),(1616,1540278906014588953),(1617,106115490029721),(1618,981897982155882520),(1619,10330613566177009647636),(1620,9445881516149314142367),(1621,124830261642155157078130704),(1622,9445881516150320775343),(1623,633902377326325282232486584470),(1624,67103352950413652806238343),(1625,8744693534779314937998),(1626,99516138307731),(1627,8634089656273023344775),(1628,131956831232073),(1629,468422194700410905),(1630,1697904892972556313),(1631,16979091484),(1632,711654512695975969),(1633,1860034479021023257),(1634,1031427680908771461),(1635,2398355985748178763798),(1636,4503234731599910820776388678795406),(1637,11806208975237504303121),(1638,981897982155816976),(1639,1540300898059345942),(1640,1139543212447015076),(1641,1396185707164459033),(1642,14093884491596093202487),(1643,7464206541841990579492301730054210),(1644,8191327264457945768071),(1645,10330505461644010897425),(1646,129757943210185),(1647,1860056470931382303),(1648,10330568524683647590408),(1649,14093884482798926438455),(1650,4503234731298638596561265478475918),(1651,125907571646628),(1652,70124818773587398310961287),(1653,125907571744937),(1654,7969894260935218241683),(1655,999917878961578119),(1656,1720444884026613847),(1657,57128534157826009028919432),(1658,252563344724350999821138575364),(1659,8634089656273022886021),(1660,101167217844357),(1661,100617462030469),(1662,8892402627796626940069),(1663,1585336894333050912),(1664,178283314408939000453610389508),(1665,1319590975911280644),(1666,111225344864159682557190192),(1667,1400679964231917606),(1668,1008926177124515936),(1669,262470492037476332790507159556),(1670,1000352269719158943043713048608),(1671,572014331643224102),(1672,1585320401457127453),(1673,1031430430157873321),(1674,67103352950438944727810182),(1675,9445872508948784021528),(1676,129208120287304),(1677,1139538264442970285),(1678,139098421690392),(1679,1139523969113849880),(1680,3448936),(1681,3022952),(1682,846777347407683748),(1683,495453140528062505),(1684,119687567288493311217205314),(1685,13503521126143398363185),(1686,1031424932129742981),(1687,1860034478551121945),(1688,140754468823228),(1689,69217054412140212074381445),(1690,129757741351045),(1691,124835500778685269843894327),(1692,1058455866346512393),(1693,7969822190145161552008),(1694,581886528593208969446531719302),(1695,1396172513494884393),(1696,1540282755446136851),(1697,17181794497),(1698,141303419330753),(1699,89464348038150891925479432),(1700,15772344374),(1701,140753260519605),(1702,8670685871107015327876),(1703,1058445428503257222),(1704,8412620622303874842777),(1705,140203504705717),(1706,129207985840297),(1707,15772082278),(1708,16980467740),(1709,549711271242537766876087525511),(1710,549711270910478348705445650567),(1711,8043618185184260858005),(1712,7969961814927749570696),(1713,15772426268),(1714,72846562344939213769416849),(1715,532368927021771240452698349704),(1716,96722736250507049266823216),(1717,1058464114294644791),(1718,129208186380391),(1719,1860043277261791305),(1720,70124486754712069675884677),(1721,2576128492272046993798198600974340),(1722,1058432782374019135),(1723,11437553339481809412137),(1724,13909417045358889328681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac3168d65130d 0xaf415b834b0692 0x333a6b2c4091786 0xefc6724d7b823e) (w 0x394016813899cb 0xa2c0b5816d04ae 0x7fc0408d470512 0x35dc48b42578bfe)) (q (w 0x1a943ee86f50d46 0x10c4cd88e10bfe 0x35de204892f1786 0x27146bb8b3112f1) (w 0x10544b486a50fa2 0x10c4cd85ff1aca 0x35a26b2cbc311c2 0x24bc18683bf07e6))) (q (q (w 0x1a744d64d698812 0x264a6b2cd651aef 0xd826bec62b0bba 0x360648b8d7f877e) (w 0x1cf414282331af9 0x1a9448b87dd04aa 0x23842ff830d1aca 0x35965e180431336)) (q (w 0x1522042c6f90109 0x25e237cc453026a 0x9546c04d7d936e 0x10c4cd8d69122e) (w 0x1a943ee86f50eda 0x1a6c2c48d7c9ad3 0x10126bec62d0d7a 0x35a46be4d8183fe)))) (q (q (q (w 0x266c35287d1138a 0x35a66b285f50086 0x25a46c1c6171325 0xadc13d834b1ad2) (w 0x35a66b28409057a 0x264a208c1f90821 0x35a44708d858c36 0x35f44cd4d699aca)) (q (w 0x1a943e889c50086 0xefc0eb84009afb 0x1a943ee876d1afa 0x24bc1868d6912d2) (w 0x75e6b285f50812 0x17d4497830d01d9 0x1d92076c4091aca 0x2a0e69d8c7b1506))) (q (q (w 0x3f607e813b1449 0x6d40e686bb1465 0x3040a080db0302 0x6f435486da836b) (w 0x2bc0848a25038e 0x3f40da876515e6 0x22144308a83091e 0x7fc0f681f91076)) (q (w 0x24bc25984ad03b2 0x112c5d141098b7a 0x1a7448b8d6b12f2 0x10c4cd892f1076) (w 0xa6c14c810901da 0xadc15e834d0696 0x26944b485090812 0x3b66b281d70d12))))) (q (q (q (q (w 0x305c47e839916fd 0xa542fa892f061a 0xd2c14d82990212 0x1a2415b82bd069a) (w 0x3b42048d6503ae 0x75c344834b1b0a 0x359420482bd056e 0x43c483876481db)) (q (w 0x158464240ff81fe 0x62a084c7650226 0x1b044d441b58ac2 0x4220e3c0ed130e) (w 0x6d447e8851021e 0x7c44304109843a 0x34c41cc84070afe 0x26a4204892f061a))) (q (q (w 0x1f743b681091076 0xa6430c834d0d4a 0x102415e82b70536 0x261c0e38d650bea) (w 0x1a7448b410981da 0x266c18680811a8e 0x272a0ebc73d0086 0x245c44282958266)) (q (w 0x1af434e85890b5a 0xa6e34d89790c5a 0xaf41fb856114cd 0xa6c34e84090582) (w 0x307214dc0431336 0x25a414d883b03ae 0x23841a5868b0c2e 0x102415e82b70212)))) (q (q (q (w 0x261c0e38d650bea 0x154a076c99301da 0x34dc3e84109828a 0x17d435280ed135a) (w 0x17d468741c79aca 0x24bc07689ad1aca 0x71c47082550812 0x2e920e3c0431336)) (q (w 0x71c6a441d784aa 0xc345978400838f 0x17d452e8409125e 0x185c69c429b9aca) (w 0xd2c119824b0516 0x32ac1a989df11c2 0x101420081fb0732 0x1f743e8876d0e7a))) (q (q (w 0xefc14d883b0d4a 0xc3415e82b706da 0x10244978d650bea 0x1252247c0ed135a) (w 0xdc02286210abe 0x26941ab868b068a 0x204c3c88c9d022a 0x7fc0fd8861130e)) (q (w 0x277c1cc840703e2 0x1db43e584710eca 0x1f443ec8153029a 0x2a3435288850fba) (w 0x10c18684b31076 0x10244978d650bea 0x71c4bc80ed135a 0x35d208ac48f023e)))))) (q (q (q (q (q (w 0x24bc08a829b0286 0x123c07689ad0812 0x1db40f88270822b 0x35942fa86a50fba) (w 0x1a246b18409125e 0xaf420482b70696 0x261a138c83b1aca 0x1f6c3d482711132)) (q (w 0xa641b9883b0d4a 0x24bc6b285f5022a 0x25e407689ad0812 0xefc6384115838e) (w 0x45608a88fc838f 0xd2c3528cab0fa1 0xadc15e834d01a6 0x26b42048d650bea))) (q (q (w 0x45448b83c901da 0x102449780ed135a 0x359430c899284e3 0x35e4352427184e2) (w 0x245c13888e10533 0x266c6b285f5022a 0x26b4204892f0086 0xa3413a40ed81da)) (q (w 0x1a8c139411580b2 0x1a9450a87d084e3 0x112c2fe80ed049e 0x3b41278a14851b) (w 0x10c4cd844b0bfa 0x17f434d89790cfa 0xa6e021899b12d2 0x10c4cd828d12d1)))) (q (q (q (w 0x93c5408916851b 0x1bd4204892f01da 0x17f435286a30fba 0x26b4021899b12d2) (w 0xa3614689790536 0x45424a84391325 0xadc1a583490a5a 0xaf4146827500ce)) (q (w 0x456021840901da 0x7fc4428ce51791 0x16e441d85931522 0x4542af8563130e) (w 0x12dc25982c10d5e 0x24bc15b8349061a 0x17c03180170812 0xa34138897904ea))) (q (q (w 0x1f743b682bd01da 0x266c47085ff0d4a 0x3b41398d770086 0x3592021c2bd0086) (w 0x10e0768043051e 0x1042031c64f147d 0x234c35c40ed83fe 0x4562c9812f0792)) (q (w 0x164c62d85e71531 0x45609783c9022a 0x30dc3b280890311 0x21820c4c21b1882) (w 0x164c2e04271875a 0x101a147c509051b 0x2a3c589429b942e 0x2a14145434d8896))))) (q (q (q (q (w 0x1046030846e8813 0x25e2247cd43125d 0x164c2a6457f8d46 0x188651188e08a9b) (w 0x123c4d28d45125d 0x1a2e0178bfc891f 0x7ec4c3852f1025 0x360c34846bb83fe)) (q (w 0x25a4315862d0086 0x1f6c3d48ab7134a 0x261c24781ff0d4a 0x20ec4d289a90d96) (w 0x1e442fa84148f23 0xe6c6ac441592d2 0x172a3c8c3c30806 0x115412b48d38a02))) (q (q (w 0x25343128599188a 0x26b459887910b8a 0x271439e876d0d7e 0x234c3ee87210fa2) (w 0x182435287db0f52 0x123c0ff841511c2 0x26a436589871076 0x22f44cd4257934a)) (q (w 0x35ca12bc9a504ae 0x12142e48051005e 0x95c34884f717f2 0x5ac0b680e511a6) (w 0x1f6c39087830f52 0x20430486a50fba 0x26b44c381ff082a 0x189431686bf0d96)))) (q (q (q (w 0x2694021894d0c56 0x23844d4883b091e 0x10562bd89a884af 0x1a943c8cc290fb5) (w 0x1aec20a8987117b 0x1a3c34985f509ee 0x10c315862d04ae 0x95e41d848f134a)) (q (w 0x26944c986191785 0xf0c35a425784ae 0x123e2698544882b 0x1aee4d4857b130d) (w 0x1ba2288c07b0a21 0x12124c3c16d00ea 0x1d245c84a178102 0x2a0e0f98d589447))) (q (q (w 0x95c2e486750d65 0x19d641d89a91506 0x192c542c69f1335 0x1f643e58683151f) (w 0x2bce12b86050d4a 0x3cc2c281b110c1 0x155c60982d305a2 0x142428289690f72)) (q (w 0x1c8c4a6899315e6 0x16344d48a830fba 0x19d42c989790b2e 0x1f444f087db0f52) (w 0x95c302883b0d4a 0x6c433d85ca8363 0x1a943ed87a91506 0x2384302883b0d76))))))) (q (q (q (q (q (q (w 0x19fa0d8c9a904ae 0x1a943ec87cb151e 0x6ca169c2570c0a 0x2a0c12b86758c0a) (w 0x2a1233dc83b1352 0xb4c4bc4a8596c2 0x1ad41e78d4885a7 0xb4c2828679147e)) (q (w 0x25e45428311062e 0x19ec2c685970b26 0x27844a686250362 0x1a943ec87cb0fa2) (w 0x95c47086050d76 0x95434c899a8363 0x25e448b812f06ca 0x6c44d6869d0d36))) (q (q (w 0x20ec35287dd0dea 0x6c612b88e10c0a 0xb4e091812d0dd5 0x15122c6c6530e85) (w 0x2e143e8467b888a 0x1a0c165867e950b 0x2bce59d86a4951f 0x281e2fa8603140d)) (q (w 0x2a0c2e24b2f84ae 0x2cbc35287db0f52 0x2cbe4d4883b0d76 0x264a542ca850d49) (w 0x164c6bb4b319a32 0x4bc025836496ff 0x1bf44aa80868097 0x20ec4a686251a52)))) (q (q (q (w 0x2cbc0d8827b04ae 0x14142e546fd804e 0xab402586fc9747 0x4bc497816702d6) (w 0x2dfc4d689171aa6 0x1c8437a8b2f0b26 0x1ea45418ba30fba 0x1aec41d86a50fb6)) (q (w 0x1b6237ec2571352 0x100c1cc8d310d36 0x16f433983fb1ad6 0x2dfe41d8a8304ae) (w 0x2944f5820f01c5 0x143c4b488130aae 0x22142e58ab109ee 0x354c4d685850b32))) (q (q (w 0x1a8c48b8b7f125e 0x12b415b86fd12f2 0x1db459781b10086 0x1a943ed87a90fba) (w 0x1aec4d48a8304ae 0x95c50388fd1076 0x97439f872e81c7 0xf2c1e187468363)) (q (w 0xade530867c84af 0x2bf46a7836b04e9 0xdb40ea86a11aba 0x12dc25982c1057a) (w 0x9d6071814306e6 0x34237ec0290dc5 0xaf41b58181011e 0x357c071837f0966))))) (q (q (q (q (w 0x38c25b8aa703a2 0x34615e82c107f2 0x178a397c11301c5 0x1882246c48d0916) (w 0x1f42310c5f50c12 0x158c071483b97aa 0xefc1048274940f 0x38c55a8bc91026)) (q (w 0x29444d442758d76 0x9d40fc80ed10c2 0x221441d891706e6 0x1db4071831f1522) (w 0x1a943ed87a90fba 0x38a13ac6bb135a 0x19ba41dc9a912b2 0x13f41298a9f0e22))) (q (q (w 0x2e9463e8b8f0a0a 0xebc20d83bf0b82 0x164c021894d0c4a 0x82c1be87db0f52) (w 0x1aec4e28c9f110a 0xa3c07187d113c2 0x24bc41d89171352 0x12cc2de85b904ea)) (q (w 0x1ea42c98541096e 0x1aec4d686a50fb6 0x281c07f89be84eb 0x38c0a183730c2e) (w 0x1724100881281ff 0x19be35d84f70a5a 0x19bc34886171aa1 0x164c021862b0c5a)))) (q (q (q (w 0x1aec35287db0f52 0x1c460718373134a 0x355a41dc89f0301 0x1aec4d68593136e) (w 0x1f443888969138a 0x238413a89ad0d4a 0x3040c887648e23 0x74443088130046)) (q (w 0x7e410086e1154e 0x195c2e287bd03b2 0x1ae41288a9f09b6 0x4d40988885174a) (w 0x303464f83c9023e 0x1c4448b83f91af2 0x253416082bd07f6 0x12dc25985bd0b72))) (q (q (w 0x27844e285930a82 0x1a943ed87a90fa2 0x238413a86bb135a 0x26a43668d4a8e23) (w 0x9d44d28711125e 0x2784589427591c2 0x1a94503c7d10e23 0x3fc33786909507)) (q (w 0x18ac31689b712d2 0x1ea43e889c50086 0x2a0c4d286a50fb6 0x26b42c986a11336) (w 0x337c3e840ff8d76 0x18744b4466f8d4a 0x204c27b850b0d22 0x3fc0ec82090b92)))))) (q (q (q (q (q (w 0x2a0c4d2866f110a 0x18ac31686a11336 0x1f6c3d485930086 0x9d435d89ad0d4a) (w 0x1c9406840ff81c6 0x303464f811f110a 0x16e41fd80ff122e 0x150425b84b30b7a)) (q (w 0x1ea43e889c50b26 0x1aec4d686a50fb6 0x31fc49740d184ea 0x23f4071827501a2) (w 0x356207fc69d01a3 0x19be35d827583f2 0x28fc4cd82cd18bd 0x13f42e2858b16ee))) (q (q (w 0x19bc60b8ba30b96 0x253431283c1078a 0x1f6c3d487dd0e7a 0x1aec07f89170d4a) (w 0x9d4202466f863e 0x1f743b6831f0cde 0x172a13ac6bb0d4a 0x13dc1dd886103f2)) (q (w 0x269435f86931a62 0x10c315862d04ea 0x1f6c3d488fd01a2 0x26a413ac6bb0d4a) (w 0x26ec6a6466f91c2 0x21841b583bb01fa 0xdfc35d81f901da 0x171435d40ed81c6)))) (q (q (q (w 0x16442c58a3e81fb 0xbb418d83c101fa 0x25343128c170806 0x1ea45d187dd0eda) (w 0x3fc48b86a50fb6 0x34f41ad40fd8d76 0x3840608d4f06d6 0x3f41cc85cb09ee)) (q (w 0xdfc10480a101da 0x9d415688e11026 0x1ea447e80e30086 0x1bd445188850fb6) (w 0x3fc48b86a50fba 0x24bc4d289a90d76 0x14cc07685ca81fb 0x1a3c349861d09ee))) (q (q (w 0x12cc256862d0d7e 0x1aec2de80430c56 0x221407e866f1352 0x1f6c37a87a91146) (w 0x34449786a50fba 0x354c47e80ff122e 0x1a068c8fd01a2 0x40c3b24007877e)) (q (w 0x3f630a86a481db 0x19207fc0d10afd 0x75c4cd406581a2 0x3444bc8d6b00ca) (w 0x24bc07f89170d4a 0x2846b388fc80cb 0x80444288611026 0x3f40ec81ed03f2))))) (q (q (q (q (w 0x25e46b586bb01c6 0x245c03288e101a2 0x612032c92f01fe 0x106a081c0e30ab2) (w 0x10c0ec81f704e2 0x1714071837d0d76 0x15640c440438d76 0x1f6c3d480431026)) (q (w 0xdf406889790d4a 0x1941df88fd01c6 0x44c39281028087 0x1f6c3d486bb01c6) (w 0xdf406889790d4a 0x19607180650207 0x1943ee811f1175 0x3fc48b80430d4a))) (q (q (w 0x224076404391fa 0x221443088130072 0x7b40fc82010306 0x15645c085c503b2) (w 0x1aec068897901c6 0x23f43ed87a90e5e 0x1a8c48b8d6b158a 0x3444bc87dd0dea)) (q (w 0x38a032c92f0d4a 0x1d92076c0650206 0x52409f8d4f16ce 0x25e4071837d01da) (w 0x194021839901a2 0x19627b84948087 0x38a076c2d10d09 0x14242e040ff98f2)))) (q (q (q (w 0x10e02188fc8207 0x25e20c4c2011995 0x264a0ebc0d10d36 0x356c07f846f1826) (w 0x12cc16082bd07f2 0x15642c486a3096e 0x221407180d112f2 0x1aec02189ad0b32)) (q (w 0x60c245846e84e3 0x82c2598cb10a7e 0x22142a9869f04e2 0x156434d89ad0b32) (w 0x3444bc858901c6 0x73a13ac6bb0086 0x40407f81a100c2 0x9c41058275021a))) (q (q (w 0x1a7c4d68599110a 0xb042ac85530d36 0x25e435d80e3096e 0x3fe021858901a2) (w 0x22142cc81d71359 0x3fc0a280430d76 0x10e07180d112f2 0x35b44cd86091661)) (q (w 0x264a068c0430bea 0x34606888e11aaa 0x3444b4862111f9 0x114c2a440438086) (w 0x1aca068c2d30dd6 0x1af2071c54509b6 0xebc5f940ff8d8a 0x9c603d828a83af)))))))) (q (q (q (q (q (q (q (w 0x246c444836f16e9 0xaf633f89a284eb 0xa261438c270511 0xb064888bd9132d) (w 0x122e35a85e706cd 0x12b6474869d1205 0x1e3a259c69d1215 0xdcc52844b78122)) (q (w 0x1a7448745338216 0x185618f8ba08aff 0x2102310c69d1231 0x1896412883f07ca) (w 0x3022315c69d1235 0xb4145462d804e 0xdcc48d466f804e 0x30403446bb907e))) (q (q (w 0xc5c188874280d3 0x22cc45f8994862f 0x1c9602188f71222 0xd6a397c39b0805) (w 0x176a3b2c37d182a 0x218631a88138c2e 0x221636586cd124d 0x249a367c6cf1319)) (q (w 0x24d2360c6c30d82 0x286a367c6c10d9e 0x4c42a448bf8d86 0x1134038848091c3) (w 0x23f612a85ee889b 0x243c4938be311e9 0x51c3c749179316 0x253630585da925f)))) (q (q (q (w 0x24aa098c13106c5 0xac14349698d32 0x25e65e286eb0062 0x240c4c9c69911f1) (w 0x27bc4a688fe9337 0xf7a4d2c8f711f2 0x10c16143df8086 0x30e02180c28587)) (q (w 0x2aca4d4c04313e9 0x10c1db49ad8086 0x27d60218a9a876f 0x2ca23fcc0430ff1) (w 0x10c5274a9b8086 0x2ace0218b32949f 0x1f5a562c04316e5 0x10c54e47d78086))) (q (q (w 0x2bf60218b0a953b 0x2c3200ac0430029 0x10c4a44b0b8086 0x2c360218b829293) (w 0x7a00dc0430035 0x10c612401f8086 0xb6602182d89653 0x16d219fc043067d)) (q (w 0x10c46345b58086 0x253e021894e918f 0xcaa597c0431861 0x10c65b432b8086) (w 0x2cce0218cf69663 0x29ea1eac04307a9 0x10c6414a7b8086 0x10e0218abc96cf))))) (q (q (q (q (w 0x2af61b7837d104d 0x19fc32d83110d09 0x107c3348c148623 0x19a636483eb0d7a) (w 0xa1a5b9c13b0f1d 0x15fc4c64b759926 0x2dfe186841a96ef 0xdb25c1c0150fc5)) (q (w 0x1a744334bc382a6 0xdcc1aa4bd5909a 0xc7c3424bf3921e 0x30761e287469813) (w 0x30961d78c4d1615 0x309e00a801f0f81 0x54618c01f0f1d 0x2cc628f85131662))) (q (q (w 0x30de28f8513174d 0x316e12086190bbd 0x2e0e00f801b1705 0x107c212833707bd) (w 0x26a4195841a98bf 0x317c1d2832a98e3 0x224c437820b148e 0x290a523c3810d86)) (q (w 0x7c3c248c7918e 0xcac2114a43802a 0xecc1d283df18f3 0x231a62fc6c318be) (w 0x231e1d78c4d0d86 0xe041ea823d054d 0x31361fa8cac87ab 0xb0a63ec355153a)))) (q (q (q (w 0x33240ea4c8387ea 0x3360a080cd1927 0x30c264ec60f0bbd 0x178a618c0150036) (w 0x31f2655c6190c6a 0x13cc0ea4c7d8d7e 0xb0c34c83ef0d7a 0x32b61fa8cae89e7)) (q (w 0x1af2657c3f50d79 0x32b42794cb18c92 0x80c10487f289e7 0x210c10a87f4995b) (w 0x18741524cad995a 0x90464e4cb7868a 0x29260a38a48993b 0x3326197833b0585))) (q (q (w 0x2332150c61d0542 0x9046924cdf8d3a 0xfc41f682c299cb 0x1896312882887db) (w 0x1724032c06b00c9 0x16dc5cd4cf782da 0x6c0104d0f8b62 0x1f9a68cc015003e)) (q (w 0x28404d880d10a2 0x24bc48d480d811e 0x290e00d8a42925f 0xb0a613c01b184d) (w 0x64c63843db87b6 0x13341a080b498e3 0x31c44d481bd0836 0x243c5ec898a816b)))))) (q (q (q (q (q (w 0x54c0a6878c98e3 0x2a7413083f106da 0x34c644d889d13ca 0xa725e1c2671785) (w 0xcac1534d3780d6 0x34e612084510c36 0x223421283371351 0xf6e1f083da911b)) (q (w 0x23dc4f786190d1d 0x54c3f04d3d91fe 0x5343ef4d43829a 0x2a741f68bc314aa) (w 0x20fc44e89e51596 0x1ad244ec81d1042 0x8e41f64d458ca6 0xb0a692ca9d1a4a))) (q (q (w 0x24ca372c3ed0dca 0x1a026a4c6d10d96 0x271c2a24d4b8ca6 0xb3c34249c78896) (w 0x353e047878a9a9b 0x35460a1820d0309 0x15123d3c7a70d05 0x33cc1a94d539272)) (q (w 0x8f45664cf38472 0x32de0528cb6959b 0xeb44dd8a450169 0x291658f82c2816b) (w 0x2c7e30e832f054d 0xa92378c6f11941 0x59a6aac32f04c6 0x199c3494d57825e)))) (q (q (q (w 0x3fe2d680fe9ab3 0x3262045c08b178d 0x17725e3c4dd088e 0x2ce264cc6350c32) (w 0xa8c15382f9153a 0x904053861b0547 0x357609d87c09ab7 0x357e04d808f0f1d)) (q (w 0x358e3c3813b10fd 0xa8a13cc06704f1 0x22a151c24114b6 0x9642f5408b8672) (w 0xed447543398c9e 0xc4c2024d659096 0x35a61208c989acf 0x199415282ff0d79))) (q (q (w 0xd541d48a9d1992 0xfbc66442ff86fe 0x35b604787a09ad7 0x2dca6a5c3131a95) (w 0x19242f94b738282 0x35760a08d5c9ae7 0x1e3a58acb150bd5 0x172a6bac14d02a6)) (q (w 0x125a6bbc1fd0a1e 0xa7a6bcc06b088a 0x35ca6bec22f0462 0xd045674d73888a) (w 0x30761e08c1c959f 0xecc1d289a918f1 0x1072446c20b111a 0x5043cf4c7987b6))))) (q (q (q (q (w 0x36161008ab49b07 0xc8e28783230f4e 0x1e9e09d81410f19 0x361e1178c991181) (w 0xa2a554caa90a8d 0x142c5a74d89861a 0x363641583de9b17 0x2ee255cc1fd1571)) (q (w 0x1dd219ec421067a 0xe94586477583fa 0xf8c10789490846 0x2ee61f5833c9293) (w 0xf7a6c7c65f0be5 0x29444a4d918c7a 0x107431e89a89b27 0x84c4364d958d5a))) (q (q (w 0x366632f86949b2f 0x177a6cdc2f90be5 0x1aca21ec43d048e 0x1fb42e085df8cee) (w 0x36764e286ed0f46 0x22ca6cfc6490d1d 0x36862fa822f19a2 0x23525a9cb5311b5)) (q (w 0x18144314da396f2 0x18144d84da59092 0x29c52d4da791ce 0x18144654a5b914e) (w 0x3cc5ec4da991fe 0x20841c08d7c9b57 0xcac021829e9b5b 0x2b362288241159a)))) (q (q (q (w 0x36be410838114b5 0x138c41a8ce908d9 0x1a543478b670c6a 0xd0c6d687d70cc2) (w 0x10e1d283b30086 0x11b646e86051339 0x21fa5b3cd171079 0x341c1b24ce9968e)) (q (w 0x28c651883da9a0f 0x345e4c48b471301 0x36863028da11181 0x7c00a801b0f15) (w 0x36c635088cc9b5b 0x2d1c4cc4db388da 0x238c2fb8db29b6b 0x26542fb898e9b67))) (q (q (w 0x2f2c16e8b469b6f 0x24a449886350bba 0x36e62fa827b0c0a 0x2a826c7c45d1b1d) (w 0x14546cc4aa1886e 0x1a3c2438d9a9b33 0x2d1c54e86610d1a 0x17fc491892b0bb6)) (q (w 0x18d42fa889b0c12 0x20a45108d5a890f 0xb0a6adc8cf1136 0xbe43474d9b87de) (w 0x36f628a8b829b77 0x36ea6dfc6670d19 0xb542ee4dbb8606 0x93c6b942d59796))))))) (q (q (q (q (q (q (w 0x320e1f78c829b83 0x36a6e1c60b0bb9 0x7ec38e4dc58a2e 0x16dc6d641fb80f6) (w 0x12fc3dc471d8b62 0x1ac43414dc79416 0x18e32680629b93 0x2da264c03f0991)) (q (w 0xde452440b7899e 0x19360a18d5c899f 0x3582524c6111b1d 0xdfc6b84d5d8ab2) (w 0x185630286149ac3 0x231a6b8c37b16f9 0x17dc5b048c786f6 0x351e2ff8d469b1f))) (q (q (w 0x33d2042c00b0109 0xdec69c4cf58856 0xede1db8a449a73 0x1dba446c3811119) (w 0x2f64698442b8856 0x33600b80cc8edf 0x2d244ec3711139 0x183c56640b586f6)) (q (w 0x18e3148062948b 0x2c42235c66108d5 0x84c3344acd84b2 0x2c4627d8bc68cd3) (w 0x123a243c4871b71 0x4641aa448f89aa 0x22e102808a978f 0x3323b7c3710edd)))) (q (q (q (w 0x81c05a40cd8962 0x29161bd8a44816b 0x19a2235c30308d5 0x20459b46698b5a) (w 0x36e61f78b289a63 0x372e459887f07ea 0x2a7263ac20d18e9 0x199c34a4dcd8462)) (q (w 0xefc69f4dcf8a2a 0x1d546b586bc9ba3 0x192c67a4d6b8cc6 0xb443404dd38ca2) (w 0xfb45ac86e49bab 0x375e59a86568dcb 0x1ed61b087b50bd9 0x59a6ecc5fb0509))) (q (q (w 0x7fc40d4ddb83e2 0x31c6e24ddd83f2 0xdcc0a1883a9b8b 0x377e17d86bc9077) (w 0x37866c08cc30ecd 0xa926c9c52d1b25 0xea454e8cc904c2 0x2a741aa4de393ca)) (q (w 0x25064a088da9bcb 0x379e46c85ff1305 0x37a62fb85ff11c5 0x37ae46c86051311) (w 0x37b647385ff1341 0x2de65bc8c8d1b45 0x236a646cda1111d 0x370435c4da38c12))))) (q (q (q (q (w 0x27142c98a9f174a 0xf246e0c7d113c2 0x2f9e5f38dc29bdf 0x1cca6f8c465085d) (w 0x54c3cf473385e6 0x29c3098de482a7 0x258c2fe898e8c27 0x23fc2fb88f89be7)) (q (w 0x25ac2fb89649beb 0x11e423d86f69bef 0x276c0b346f78b26 0x151a091c12313b7) (w 0x16045214df9825a 0x164c4cd4dfb8aea 0x202c4a4887c9337 0x252645781ef03b6))) (q (q (w 0x5b26fec69d1361 0x2043048dff97b6 0x380e35088e89c03 0x23dc4d2843911e1) (w 0x381e34c89029c0b 0x38262ca812913b5 0x3812705c585108d 0x1a9430486a50c0a)) (q (w 0x383e4cd85469c1b 0x1b2e36586bf1319 0x752708ce0d1195 0x2a2a709c5ab018e) (w 0x13940704e158c1a 0xb0a70bc0c703aa 0x16046134e1985f6 0x25c06c4c278aea)))) (q (q (q (w 0x15d42c08d18812f 0x216444c88669a33 0xc6c12b4e1b8b0a 0x90e1218ae29c3b) (w 0x2b8e1cd839d0e8d 0x38762018e1d080d 0x23d22b5c59b0ad5 0x383c47a4e1f8af6)) (q (w 0x4bc3e889c50af6 0x197c2ba8a7a9c1f 0x10fc36683431a7a 0x23dc4d288ff1932) (w 0x1f8a4d2c5e518ae 0x36742a34105820a 0x29b60978a6c9a7b 0x388638c8d9d8b26))) (q (q (w 0x242a671cce31081 0x1a844264e238d42 0x389e301867e9c4b 0x12e400d801f0859) (w 0x243a714c441087e 0x7fc07e4e2b8d42 0x38be3b884329c5b 0x38c662b850918ed)) (q (w 0x333a452c7a31149 0x30343e84e33825e 0x38de129800c9c6b 0x1d643768e331c3d) (w 0x23ac1e4812f06c6 0x330c3e84e399c06 0x38f66ce87d09c77 0x266c71e8d3d0d49)))))) (q (q (q (q (q (w 0x179447f857b11ea 0x2694702499b825e 0x367470f49a58bca 0x266c33989a50fa2) (w 0x266c7078e109337 0x266e2f28e031c72 0x8642068ae91351 0x2ba638c816a934b)) (q (w 0x14466804b1a01 0x2b7e0978ade9a7b 0x255662b8c6b12a9 0x2e0a4cdc99b1c0d) (w 0x36a703c5750b02 0x151a01fc03f0072 0x18c42c64e0f8b36 0xc5c28186850d06))) (q (q (w 0x266c412458d8f12 0x93c6b98a9e8c63 0x27144f08a810d72 0x2a061e48593139a) (w 0x2f226b9c3cf0b19 0x38462cf83cd03be 0x279e1e9813313cd 0x2e7270fc44111ed)) (q (w 0x1d2461a4b9d826a 0x38e61258358986b 0x107271ec25514f9 0x2d326c8cbbd1b22) (w 0x16045a38e3f8aea 0x170e64785c29c83 0x29944884c8f8d56 0x10a42dd4a658bea)))) (q (q (q (w 0x390e35e85750d56 0x7440e684f10b71 0x391e2c989e69c8b 0x392631a860b17cd) (w 0x108271ec1331c79 0x18f41ef8d9102fa 0x2a1c0ea4d91977a 0x7360628e17039a)) (q (w 0xcfc16186651c85 0xecc1d2889307be 0x15042de8a87875e 0x21bc14a88ca9c2f) (w 0x674008824b0eca 0xd0c199833f072e 0x18f45a38d9107be 0x1d944494295977a))) (q (q (w 0x23e26c8c22f0572 0x159c6c882951382 0xa562a0869908e6 0x9da4e0c9c113f5) (w 0x1874248830b0186 0x16ec2968dcf09e2 0x199421086bd0446 0x231c71c42778666)) (q (w 0x27bc248cbbd0c7a 0xb0c1cb819d0022 0xf7c4e0856704ee 0x18f45a385410d32) (w 0x16f414a835d177a 0x4c2488892833b 0x6765a3819d04ef 0x21bc33180150921))))) (q (q (q (q (w 0x6742c485950d7a 0x9dc1ef869d1222 0x2d1c2ba85390c7a 0x16042c28e17177a) (w 0x2a1c5a388f6833b 0x124213bc5410b7a 0x1c644f5816701e6 0x79c4e58e3d12c6)) (q (w 0x189456f887f11b6 0x9dc4638c0506fa 0x15042de8a87168e 0x2d1c34c898f06ba) (w 0x9de2a085bd150e 0x9dc14ac59510fd 0x15042de8a87168e 0xe5e34e891084ef))) (q (q (w 0x6745438277168e 0x2aa20cec5bd0a82 0xdec20e427784aa 0xebc6da44918686) (w 0x272c491463d9206 0xcbc34688cf0c2e 0x4cc2a08e430fca 0x2e6c31a866510e6)) (q (w 0x248a4e0c5810aea 0x1e8c30b89c51922 0x270417d8c8f0d1e 0x16542de89290c6a) (w 0x4cc2c2884f03c2 0x23ac54e866510e6 0x4ce4b489311136 0x24c40998b471251)))) (q (q (q (w 0xb0c2d88c4c8267 0xecc1d288931706 0x39041f58ca9075e 0x27061f585811952) (w 0x4bc279820b07c9 0x9546838a87823e 0xb0c22888e31bd2 0x19ac4ce89951056)) (q (w 0x246435e86990c92 0x1604629869d0b6e 0x270447f88c10aea 0x4bc55c49c187d6) (w 0xd0c1bd8d94977b 0xdf45854c8f875e 0x2d1c1254b0b8416 0xfbc6544b0f961e))) (q (q (w 0x228a1f7cb291736 0xdf44a84b29939a 0x2f044ef8b0e92a3 0xebc647836f17c6) (w 0xac415a83f6961f 0x2f06723888087ef 0x3562648c3bf06c5 0x35661d287d7067e)) (q (w 0x345e33983af1a2d 0x202a6c8c5b71899 0xc743498d958a3a 0x76c4ed4db5861a) (w 0x1a7441349db8b3e 0x15d42c08d089c2f 0xd0c38b87d69c73 0x39060f78cda8e2f))))))))) (q (q (q (q (q (q (q (q (w 0x8bc1d7837b06a5 0x391e5e1878c9c87 0x1d923dfc7310f7d 0x162413b47658226) (w 0x4bc68386490d7a 0x23d41d78ca31066 0x1a644c182551bd6 0x363434e890f11b2)) (q (w 0x392e493898d115e 0x1bc2689c3af1a25 0x112c3784e4d84aa 0x32e46fb4e4f84aa) (w 0x476075811c9bef 0x1742728c58510b1 0x393a729c5190b56 0x27040ce4e4f8c02))) (q (q (w 0x19cc1fd8981033b 0x36446cd4e558d5e 0x39544944d9b9952 0x372c6548e3e9cab) (w 0x1a943e88b2910fe 0x16044b188f71b46 0x5aa1cbce55072e 0x372e040812f03e6)) (q (w 0x38fe15883350065 0x395642e81f3106d 0x171439d81e11035 0x395e0f9884c8e77) (w 0x2b8c6864abd957a 0x396618784049a1b 0x20ea686cd0d078a 0x1cba41dc1130412)))) (q (q (q (w 0x372c41a472f8786 0x271464f887f1616 0x1a943ee87d10e42 0x372e6d188db1166) (w 0x7640798e011069 0x244439282c112b2 0x161442d88db1b96 0x7e40d9472591ee)) (q (w 0x164c42d87251252 0x258c4cc8da30b0a 0xe5e33983971302 0xfba0cec6730339) (w 0x4cc2ba8d0f189a 0x67444d85810ce6 0x20740f988428267 0x31c01943ef8e76))) (q (q (w 0x20840f988468e4b 0x24a40ce89989b97 0x39762c980d49cb7 0x2aa46ce828115d1) (w 0x4bc72e86a50503 0x279c43f8b0b106a 0x2ba62c988db1166 0x3cc43f8e091069)) (q (w 0x24441608b0f12b2 0x20d2160c8b315d2 0x7640f98c2506fa 0x23dc2c2885b0582) (w 0xb064c089291cb6 0x25666548d911b71 0x239c465886d1bf6 0x7b40e14ae9911e))))) (q (q (q (q (w 0x136c6eb8456961f 0xd8454f85e705e6 0x333c1e481350d72 0x7e41d044db8b26) (w 0x2ca43d18b0e9b73 0x256434e887f1222 0x160447b8575169a 0x136a6ebc2c11166)) (q (w 0x136e4e689c513c2 0x1f44352827f1531 0x164c1e48bc909b6 0x14459a845684ff) (w 0x2b7453782f50cae 0x1a942ff89ff0d6e 0x1e9426889e10faa 0x16042e28b4d0f46))) (q (q (w 0x375c4cc85930aea 0x11cc33988db1b72 0x261a160c2c1072e 0x3962091ca4b0246) (w 0xb044c043978796 0x115e1d788ca8583 0x232c4c3c3af168d 0x2cd64a888ca95bb)) (q (w 0x2b761608add119d 0x375e475819d1205 0x286e0ce81331435 0x375c50d89871269) (w 0x37c17180329437 0x224c6ac8b8285c7 0x15d431a8b47075e 0x2a745a34d598b02)))) (q (q (q (w 0x200443980c71c7e 0x213c5cd81f703c2 0x13dc6ac889b11d6 0x16042e285c103b2) (w 0x1f6c3d485850aea 0x286e50d85930d4a 0x18d41d78be711f1 0x17d42ff8487168e)) (q (w 0x121e1608add1436 0x286e4918a111825 0x1f6c18687a90b85 0x1e8a2e1c6a5182e) (w 0x1a7458788cd1652 0x10a256ec8e715d2 0x305c07e830d077e 0x392433188f90bfe))) (q (q (w 0xe6431a89031706 0x3f400385c28853 0x2a742ed86650bea 0x18d47148ba70972) (w 0x232454e40078732 0x1a4a2e1c6670cc6 0x1f6c18687a9156e 0x37b255bc6a5182e)) (q (w 0xbe427187e50be6 0x1a3c3468a9d05f6 0x170c55b85f5191a 0x15d431a8429000e) (w 0x1e56e83990b02 0x382c68c89591085 0x7b40fc88671096 0x1c5a344298b0a)))))) (q (q (q (q (q (w 0x367c35940078852 0x27843ea86a50bea 0xa6c3d187a5061a 0xb8a14dc5930b8a) (w 0x2a74067851d066a 0x382c68c8843185e 0x7b40fc82011096 0x16141cc829b03b2)) (q (w 0x121c0038b470b02 0x23d2003c2c10c6a 0x21f214dc0071a2e 0x243c1cc8959017e) (w 0x216447a88af0d3a 0x18d435685851c72 0x1c14d89270582 0x1a3428a8960817f))) (q (q (w 0x38fa243c5f50c12 0x7640fa880b0a3a 0x1a943ee876d080e 0x384443e80cf090e) (w 0x23d454e86671b6a 0x16142c08e3910b2 0x22bc16086350732 0x263414d892711b2)) (q (w 0xb045a38007017e 0x1af41fa8872800f 0x24a205fc5890b2a 0x21b2067c8f7075e) (w 0x16dc14dc5c503c2 0xfa433586bd0b12 0x2c3406480328583 0x121e33586bc87d3)))) (q (q (q (w 0x170e1d987d707be 0xecc1d283e90fad 0x21cc6878cae8767 0x19ac05f85c503c2) (w 0x10841f5886c817f 0x355a1f4c1d903c2 0x82c2104ab783e6 0xe1420e4add87d6)) (q (w 0x2ee46174add95ba 0x18940f981fd10ce 0x764612837d07de 0x242a574c5850b8a) (w 0x59c7008b3f025e 0x187c07985390a7a 0x150435e869906b2 0x1ab432182e10d3a))) (q (q (w 0xfac43f4b3f8b02 0x1c842e584f7167e 0x16543ed87a90fba 0xfac4214b3f8b12) (w 0x2cfc0ec81f305b6 0xb8415887650c4a 0x16042c286ad0c86 0x1f6c3d48ae90b2a)) (q (w 0x2d4c46d88f70d4a 0x2adc07b86e285b7 0x2ed4694813115b2 0x83c19e8505077e) (w 0x35dc0f988190b96 0x219c6408b0b0c4a 0x26ac464895b1362 0x1bd42c2854105b6))))) (q (q (q (q (w 0x2ba42ca87dd0e42 0x23dc35287db0f52 0x20a216dcb5311b6 0x374104806b19c2) (w 0x143c40080c701be 0x24a2170c5cb09ee 0x2ad43f842db85b6 0x7dc3f84ae9907a)) (q (w 0x7f46174b0b9036 0xcf259fcb0b03e6 0x30941be8b3f155a 0x27843d485c503b2) (w 0x23dc35287d10fb6 0xb6c2c98b530b0a 0x33e4948007019e 0x158c051867b0929))) (q (q (w 0xcf618f88fe85b7 0x1a7451f83c11199 0x238c473831b0a0a 0xbb617688d111be) (w 0x26c462984871539 0xbb418f833d1182 0xefc2c485910b16 0x101c20185c50b96)) (q (w 0x1ea41cc87dd0eda 0xcf65a986a50fb6 0x160419e81f910b5 0x1c06785850aea) (w 0x121e72e86a4867b 0x1614424467b96a6 0x19ec5dcc1f9155b 0x210c41d87f297cf)))) (q (q (q (w 0x23dc2c2884d1036 0x265418f875b1077 0x7b40fc820117ce 0xe6419e867b03fe) (w 0x33c35287dd0eda 0x1a0219ec00716a6 0x1ee451f82f585ea 0x18541ce894317cf)) (q (w 0xc7c35287d90f96 0x14142c585910716 0x1ab459e86bc984b 0x16142e58c2510ce) (w 0x10141df81b30b12 0x1db44ca831f182e 0x1f2c3ed87a90fba 0x236c5a986a50fb2))) (q (q (w 0x30962c28862967b 0x210c06384f71965 0x30bc68c8c090c86 0x1ab431784cb0b0a) (w 0x7b40fc8201184a 0x1f643e58b3d03b2 0x2cf646d8b530d4a 0x28a441d467b8cf6)) (q (w 0x164c35287d113c2 0x8040fc81ed03fe 0xec6bd81829077 0x31c27b85630146) (w 0x170442188551036 0x16146178d19051e 0x2cf441d867a9037 0x1c5a980cf067a))))))) (q (q (q (q (q (q (w 0xcf622b88ce819f 0x24c422bc3af11fd 0x83c171467b800e 0x150c683483b961a) (w 0x95435e864911fa 0x323634c885c967b 0x2e0a659c1d71ac9 0x170e1d788930b86)) (q (w 0x23ac5cd80bf1539 0x32cc2e18ce19136 0x1f6c3d485c50b12 0x20ea68bc6050d4a) (w 0x2e9c40c83a5018e 0x345c49a88c91902 0x17142e584f70a1e 0x150435287db0f52))) (q (q (w 0x16142ba85810c0a 0x21ba41dc33d0cf6 0xebc2e18b830b6e 0x1ea465981e119c2) (w 0x15d430286a50fb6 0x139458145c38b02 0x222c06283b307ce 0x7dc0f088411032)) (q (w 0x2e9c1d287d703e6 0x170c49a88c910ce 0x7642c285750b02 0xe9619e867b1076) (w 0x21b434085b71961 0xece1f481e1061a 0x1d8c1eb8a8706c5 0x2e4443683391196)))) (q (q (q (w 0x172c2c4858b0b2a 0xb0c1c483b30b8a 0x29843d487cb0582 0x1f443ed87d90dea) (w 0x23746f486a50fba 0x37ec34e88cd0d32 0x20ac35688490c5e 0x233c4738d8d0b0a)) (q (w 0x234444788df11c6 0x1a041868adc8583 0xce61f586bd0c92 0x12521d9c2090065) (w 0x10e42b183d78146 0x1fd443c83ef09d2 0x7840fb85411712 0xfa62c485c109ee))) (q (q (w 0x158c051842f0929 0x38a400f8ccd194a 0x1c7425c801b002a 0x13dc28483e90b6e) (w 0x7dc0f985890b82 0x108464a86bc87d3 0x1a7419c886b1b1a 0x18fc31781e107d2)) (q (w 0x7642ba85850d5a 0x38f42db884287d3 0x1a0442e86490d7a 0x2134210830d0d32) (w 0x3464705869d1b1a 0x1614356862f07d2 0x9dc4ce43e983b2 0x2d5c34c89190b2a))))) (q (q (q (q (w 0x24c44e0869d110e 0xe9406780070582 0x363459e888084ef 0x2984438886b0d32) (w 0x170e2c486a50fa2 0x1ffc12a812f1a0d 0xc34210820f16e2 0x1924651868107ca)) (q (w 0xfac19c86bd0d32 0x1654287869d0b86 0x1f2c2e285cb0b12 0x1a943ed87d90f52) (w 0x9dc30286ad0c5e 0x1c06783a50582 0x2e408d8cc48673 0x16541a5887305c2))) (q (q (w 0x1c843d485c5017e 0x241435287dd0fb6 0x23ac4278b9b0d3a 0x1ab431f86410672) (w 0x9dc30285750b0a 0x1c06783a50582 0x382c1be87f8817f 0x7642ca81e10e76)) (q (w 0x1fe41be862485c3 0x764421886b03e6 0x1af42db8d188673 0x1a041f2864903e6) (w 0x108420f830d06fa 0xfa4170833907d6 0x1f6c3ec87a90f96 0x1ab431786a50fa2)))) (q (q (q (w 0xb0413b86050b0a 0x76400380cf074a 0x33143d34277817e 0x21cc0898d0f09e6) (w 0x213c56881e10c4a 0x76413b889b11d6 0x190431f8585017e 0xe9406780070d5a)) (q (w 0x3dc07a86e2817f 0xdbc48e8ab715b2 0x162c2828ab30f12 0x17142e588190b22) (w 0x222c4a888411aee 0x1f6c39087a90386 0x23244d586a50fba 0x161443389b112b6))) (q (q (w 0x24d46d382c11206 0x7cc4a8862484ef 0x24d4481858510ce 0x1c1d280bf04ee) (w 0x28c24e40bf819e 0x10fc16d42778ac6 0x86c1bb84228583 0x164c6d481b285c3)) (q (w 0xcc41704339875e 0x1f6c3d4828c85c3 0x23c21d2c6a506ef 0x13dc28482e30582) (w 0xcc406289c5074a 0x20943fe886f0fa2 0x7dc0f087d70d4a 0x23fc4498da903e6)))))) (q (q (q (q (q (w 0xebc1da85931966 0x33c05f833903b2 0x10e416d42c1800e 0xce6302848685b7) (w 0xe963ed87a90b81 0x28441f2c8a913b1 0x14241bb43e99246 0x2004439811307d2)) (q (w 0x7cc0fb81e11052 0x1f444e28cb311d6 0xce430285930d4a 0x1c19e82c11262) (w 0x36ac46642c1817e 0xcf62c989e71c12 0x350455a80271a79 0x27143d4816b156e))) (q (q (w 0x1f443ed86f50e42 0x4bc1ae85930fba 0x1fb42ef8a7686ef 0xddc35285470dda) (w 0x164c4718e31025e 0x1fec3d48ab486ef 0xdbc3528ab30fb6 0x21b41bb88cd1b66)) (q (w 0x21246518823067a 0x223c47188cb0b0a 0x328c47f433d8b26 0x164c097828089e7) (w 0x170e35089188503 0x1a946f4846d0502 0xcf4279883d1cba 0x19d400380bf0582)))) (q (q (q (w 0x2fc2c98007067a 0x254447f42818582 0x20f40f98c24867b 0x207c24a433d867a) (w 0x2df233ac0a30bbf 0x19ee4f988cb146a 0x27ec3fe84390ce9 0x143c27b895111e2)) (q (w 0x1ea414785930b82 0x1a943e887db138a 0x2ab233ac67b0c0a 0x395233dc82303e6) (w 0x164c31885850e22 0xcc0358d888e3b 0x11741198245092e 0x10e40638e150c1a))) (q (q (w 0x39546ce882f194a 0x2af40ec85930e22 0xfbc55984f706de 0x15d42c08b3f0b82) (w 0xa3c38e85851b96 0x1f443ed873d0f52 0x19ec30286a50fba 0x33c003833d0cea)) (q (w 0xa0416080bf0b26 0x31c01d83e88503 0x78440088730146 0x2e6c27b850f1246) (w 0x16042e0828f109e 0x7644e285850aea 0x1f443ed87a90b8a 0xb062c986050d4a))))) (q (q (q (q (w 0xcf6414858515a1 0x1f6c3d485c50582 0x24c430285930d4a 0x1c05f8281119e) (w 0x1a946f4899c817f 0x17143d287d50d32 0x19ac6574281800e 0x314c47f82c1953a)) (q (w 0x165444385750b02 0x26c446082810b12 0x7e46124281800e 0xfbe34c846c87d3) (w 0xfa414046759bd2 0x341a140c007017e 0x182407e467b84aa 0x1cee1e4827f0e3b))) (q (q (w 0x1e966f486a108d9 0xe6439d8919090e 0x1c14083e911c6 0x13dc16d4281817e) (w 0xb6e71885c911aa 0x38c446a843913f1 0x1af43358dfa8e77 0x16242ca886d07ea)) (q (w 0x33c4658a9d0e76 0xfd6473888f0502 0x2adc2a580531495 0x1f4439089c514fa) (w 0x1a9418d8c1d0fba 0x337c0978c1701fa 0xe642c288490cea 0x1cee41188df11a2)))) (q (q (q (w 0x3f435282ed0f21 0x16442c58675182e 0x1c47383f50e76 0xbb61408399017e) (w 0xfd618f8605182d 0x10e42b18b491195 0x164c718873b91aa 0x232a3f6c39907ea)) (q (w 0xc6c51147f987ea 0x101c5f585c91766 0x1f6c3b689e10f52 0x1a9240fc7dd0fa2) (w 0xddc466881f0f4a 0x161454e884905d2 0x164c3f688230ff2 0x234444788df05da))) (q (q (w 0x2fc067800707ea 0x212a176c2810732 0x1fb60fc87a58b0a 0x2143a185091a99) (w 0xa145e280290dc6 0x217412a8d470df2 0x2f5417486990782 0xea443388470586)) (q (w 0x7e43f685850772 0x1bd40ff800b0402 0x10043e889c50e7a 0x2e841cc87dd0eda) (w 0xc7c35287d90f96 0x1c4442e43b98c0a 0x1f442c2884d0d42 0x1db41dc875b0b26)))))))) (q (q (q (q (q (q (w 0xc7c30286a50fba 0xe6417681f9155a 0xeca140c0bf0502 0xbb61868b63018e) (w 0x25ac1d9c5631825 0x28f41e28a3f0a02 0x305c202839d0736 0x7e44d1895305da)) (q (w 0x1f743b684d110c6 0xd52176c4f70d4a 0xe1c47f8ab701e6 0x37f448c82ed107a) (w 0x2c3c2e288870b16 0x1f6c39087a90b96 0x238c1fd86a50fba 0x18fc2ba8c530c82))) (q (q (w 0x161443181f90d5a 0x33fc176c9b10cea 0x1ea400380cf0502 0xfa405f86a50fb6) (w 0x170a1dcc007017e 0x182423683e904fe 0x238c17683b91bd2 0xa0405f80cf000e)) (q (w 0xd2c17e8dde85db 0x3dc07a8d3c8697 0x208c0978ab702d6 0x23341a580330412) (w 0x172c34e84f70a12 0x21b40fc85b7018e 0x37ec3fd8b0f1092 0xab4320863f0b0a)))) (q (q (q (w 0x1bd41fd88e70d5a 0x1f6c3d487dd0e42 0x1742e243b98d4a 0x176356862f0d02) (w 0x16442c5850517cd 0x18541ce85c50b96 0x1741fa895b0716 0x1f743b68405077e)) (q (w 0x1ea43ec87cb063e 0x1743af86a50fb6 0x1f743b68405077e 0x1f2c18f87db0f52) (w 0xca02ec6a50fb2 0xd2c60483e989ee 0x1ab42db862f0c82 0x30bc4338843018e))) (q (q (w 0xfec2c285811a32 0x7640f681f90402 0x1f643e583b900ba 0x2fc06780070d4a) (w 0x369a02ec2ed0502 0x176003805d0cea 0x36c2067cbb9090d 0xa062e287a31502)) (q (w 0x16146d2434b8b26 0x37a4236834b03f2 0x60a067c0cf0bea 0x7e440d434b9152) (w 0x361419c81d903fe 0x1db44e287a91522 0x1a943ee87d10fb6 0x164c067831f0c0a))))) (q (q (q (q (w 0x1c05f82ed00ba 0x305a05fc98100bb 0xb0447a40cf8732 0x21640ef887d0b6e) (w 0xc7c06785851c72 0x22bc4c680bf1c96 0x1744c48deb11b2 0xebc47a40cf800e)) (q (w 0x17447a42c180ba 0x16241a68a0285db 0x1a840ea81851306 0x31c089814306e6) (w 0x7d443e88331016 0xefc1e681d903e2 0x1d6c2008407121e 0x38e442c82ed14ba))) (q (q (w 0xb04493831f0b0a 0x37ac46c8399019e 0x33e003805d1312 0x26d41df8c6510f9) (w 0xa411b42c18802 0x351c3a182850e56 0x260a014c64f04aa 0xe741cd80290d32)) (q (w 0x192434e890f0582 0x1db439e87cb0d02 0xc7c4c287dd0fb2 0x236405f8e4b0d4a) (w 0x18bc00389891bd6 0x161442c8e390d5a 0x8de02e80cf131a 0x7641078b0502d5)))) (q (q (q (w 0xbb6325867a8583 0x25841ac80f31a61 0x11142f9860d0baa 0x4bc1b2854b049e) (w 0xce43588cc28673 0x1bd431786810c92 0x1f444e287dd0e42 0x260c35287d90f96)) (q (w 0x1ab419cc12f05da 0x59a1dcc9511066 0x252414283db18e6 0xdbc119824501e6) (w 0xee4487891718e2 0x1f7439e8721115e 0x23d44a888330d4a 0x324421043b9924e))) (q (q (w 0x4bc64f887d0582 0x27143ee87210dea 0x254441986a50fa2 0xdbc1228c788b87) (w 0xc342e1890f122e 0x22bc05f88f50772 0x1c4c48deb11b2 0x1744938237019e)) (q (w 0xf5a1dcc05d1ca2 0x2584501843908ba 0x202c2b58a3f0a06 0xe741cd81f5034e) (w 0x1f543b68401080a 0x13444c2893f0fba 0x363c4c186a509ee 0x348c18f8d4b1812)))))) (q (q (q (q (q (w 0xc7c1e483391066 0x44c5f941a78c5e 0x1ac46fc81228673 0xe5c203868115c6) (w 0x1c844e287cb080a 0x1f743e887d90eda 0xce441981f10d4a 0x261449f862f034e)) (q (w 0x23d471c86ad063e 0xee411b80cf1bd6 0x17446c80071312 0x1e02e8e51017e) (w 0xec02ec4170315 0xc6c60e40bf81c2 0x239a067c4070806 0x48e0fc86bf1cba))) (q (q (w 0x3dc0b680250355 0x6bc05687230e42 0x164c50f4025871a 0x1c3668928815b) (w 0x105c07041a78b7a 0x23e20d5cc7b0182 0x254448141af9c06 0xe36350898e846f)) (q (w 0xee6494895111ed 0x266220bc0890301 0x170e2c989290d86 0x17565f780ad1079) (w 0x2e6231fc5050b81 0x287c41a464f80ea 0x2d4c35287db0f52 0x69c1dc83a10b86)))) (q (q (q (w 0x26aa0d3c5bd000e 0x18544d143b997d2 0x19d60628e3e8b87 0x121a358c2d30a91) (w 0x252c379448783f2 0x20b413f891111ee 0x236c0fc84871b46 0x1afc4cc8673034e)) (q (w 0x23da379c5bd000e 0x69c51489110a66 0x1c35f89990b26 0x2784379885b0b7a) (w 0x206e35287f98fa2 0x9fc70685331221 0x368c2ff8db90ff2 0x236c379885b1036))) (q (q (w 0x1afc4cc8673034e 0x1f12379c5bd000e 0x1acc2a3865705a6 0x27144f083970c9e) (w 0x1eb43d1876d0e42 0x17fc0ff8593015a 0x1e5c54f40ad890e 0x17245fd84d30fd2)) (q (w 0x278407144878b26 0x164c24387a3138a 0xe840ff80ad815a 0x1afc4cc86f3106a) (w 0x250c33985bd000e 0x101a071c8db034e 0x2f9a243c39d062a 0x172c27e85c50b16))))) (q (q (q (q (w 0xfd4202839d0736 0xc7c4a1899103f2 0x1db446d81a7132a 0x1f2c3ed87a90fba) (w 0x38c5a986a50fb2 0x36e42e543a18742 0x1f6c3d483a10a0a 0x38c5a989950d4a)) (q (w 0x1c4458c40e3834e 0xb6c4118377119a 0x27143d48ab50ff6 0x38c35287d10fb6) (w 0x15043618aeb11ce 0x1c46786cd11c6 0x1a9c2ed41a78b7a 0x10e40d385f505b7))) (q (q (w 0x1b0c5758e3111aa 0x233c36688e30a82 0x2ab407185bd000e 0xdde2c98d6e834f) (w 0x1c3398cff17dd 0x1a943ed87a90b7a 0x151c028842a8743 0x1e421946f38a8a)) (q (w 0x1fe62848abf08fa 0xc4432d82a90f71 0x1ef43fc844b0cb7 0x18a43a087450ee2) (w 0x319a3b8c50919ae 0x11c4276811100ba 0x28c0d584950f3e 0x82c21c85631122)))) (q (q (w 0x1b0c640896f1032 0x351c37e828480bb 0x1be412a8679178a 0x1a74222890511fa) (w 0x200421c80a3092a 0x17436c89231422 0x179445e84f70a1e 0x1cf437a85bd0a82)) (q (w 0x1f4453089c50fba 0x1f2c2c98bef0ee2 0x1a943ed87830fb2 0x6cc2c8858b0f12) (w 0x33cc1610016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012062339038109700),(2,1491011),(3,1153060607861522519),(4,13909313446075121041416),(5,548888),(6,2435096330065307287556),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,4828497940781381574160117682978280015596298256),(20,402913100031441543406875819648924418146345),(25,515044718053547161499015979150),(29,7674566192526900969608),(31,7674732831760427630725),(33,348491185451042873032619359561676326510616),(37,11437373169105750794247),(46,23478191406993073307067518071149552853649554210832),(49,279808000370424893023302664236),(50,7969898772232432918537),(52,59847953106111429574983815),(66,21761550277852453192908804),(69,6383334645262242160775),(75,53198971783196262018416773),(86,21103766303147812662638784936650448921),(90,58337349278957948676317332),(91,130302598054029),(95,5213114121106714367066431724568712),(97,4422080338314117699579800034803847),(102,67103020661321796974485639),(103,1000352269977598010409483690016),(104,1012738319093439244299231444996),(106,207264452165664),(113,1139536061325385815),(115,86441664369572614550757395),(116,8412530502476195242009),(118,111225344837124888237309997),(124,8449455562006065258644),(126,468410099535675424),(127,9408924975959052370079),(129,1585329197751713865),(130,810734254589788292),(132,8191327264457341788313),(138,38387195238940657437827097),(142,6641530511650326749316),(145,62645082507102802847467968429407141917),(152,1396163717401862163),(153,42540468506036743446202994552841175095),(155,1013428127148531847),(156,212945636025492529259076435972),(169,76773541770015293968515198),(174,53198824209243672341971077),(196,11806353092076256960529),(199,13208337187766832390185),(205,534855084371945943980223701127),(206,5192928284428313463003522011947072),(211,76470756633531058615549984),(213,42705830880106204095035234683678949511),(214,1049465172316979241),(215,12080431158),(216,262474118076930293647676858374),(217,57181114974240),(218,8301863583471933489288),(221,65289410679069454651039877),(224,1135017066924613713),(225,1585320400987095071),(227,828762947890700311),(230,345764107516461582118808967110381446242440),(235,1139514621720789020),(241,10330316306611169271816),(242,77380144848956864553558185),(253,257511174986999933356833144849),(276,170982581846078),(277,1585320400517603345),(278,1400689310483095607),(282,8191327264457543114887),(283,1144053406526283902),(289,127558718136453),(292,810742502202318980),(293,1026915284316102788),(294,69823878703367138647023751),(299,14905541226988472623148),(302,10847144907794660253702),(303,10847144912193109417990),(312,89464347790445215033270289),(313,1035927981531660455),(314,76169447894176891979350046),(315,8560226109437798195345),(316,1035937327917416615),(319,2576143347552223252441372255658016),(320,38552297530367244023830609903323775008),(321,1031425481885687961),(324,89471284018418509091504132),(326,1585336894333050960),(327,12987079847173117632585),(330,1026907582969405527),(332,4685941425712683999273),(333,106391670943718207530532893),(336,596747854320938922644857962632),(337,76473118411300978417803400),(341,118210385412150),(342,1585329197751476241),(343,3910984495092619116572),(347,2941032),(350,111230030337156604477898832),(352,5679629344496678933191097384640534),(353,102266259734690),(361,15089828501747556081668),(362,8707908163810620743848),(364,5172571580286572660634116523557012),(365,1157564208026263748),(368,77378373754333265327759505),(369,515044718533180521813973803150),(370,1540300897388191817),(371,2398346975798534316054),(374,38387564205356124442271766),(375,12101681162681919782980),(378,111225344855152481020543023),(379,130870278536229392593764366),(383,2854842515467903121233029404041251808250855560),(392,61151911480016112704235382378603331625),(395,14610330271413866733609),(396,8043649714781443809426),(401,34156213156237184156049425),(404,277330607695589446404865884176),(405,869296994543542434),(412,8264988121267895533622),(414,9334917275994882048033),(415,1085473625552068770),(421,846816274769106533709467336791),(422,4685981958111276752969),(436,1720497661725778023),(437,54710129053215347442876561),(443,15237582618668124790857),(454,15302320230),(455,1878035133500973082),(458,981889732597473426),(459,11806488200064071442464),(463,139652406165558),(464,626470503857608636966541721632),(466,207264452165712),(473,125907571515540),(475,77075699505508196780597405),(476,210023767433310),(490,38552257027463477718431273704848826504),(491,65289669010057028514816145),(493,869299743725289634),(495,1148524020670759074),(498,6937118935300231758651388607578199),(500,505132735110898818910633705553),(502,860288145685758111),(503,1148549857649959014),(506,508942496047636512),(507,864796144030818462),(516,11843278096073809494024),(520,1035941177416278159),(522,1720444884026400827),(523,55616491349509745386070151),(524,77681453772958617790742664),(531,80273342496835),(532,77380587593274350153244705),(533,262474119257666047147497807878),(534,887298196832829572),(535,896305396087570564),(537,178125984538628),(542,1044961021121699973),(545,1026932878649892996),(550,99135754523020228232028167),(552,1031430430090764457),(554,14905446628855839596585),(555,1139542660073627760),(556,12027736550504854511622),(565,596759340149382546285063635079),(566,1080990365681262694),(567,1035941177416278150),(568,1035945575865442438),(575,7969961827575354613895),(579,11806208965891655467037),(580,100617461989529),(581,945879886450987568304639893526),(582,8707894637619850805385),(583,188022327484495),(584,77380144655278989490167977),(591,125906229469337),(592,11806353092076257116189),(594,15053020595190753755202),(596,923326993851793540),(598,12080627766),(599,932334193106534532),(601,140201154904118),(602,986377388634980484),(603,9298064320797154025604),(604,119860593524899),(612,108313439338637),(615,855784545856987271),(619,1612345848116158543),(620,871608923411475773052359835680),(621,1022576859977004441051356209207),(622,15237582624165011775561),(624,227054990180374),(633,1080970026058719344),(648,6815127335798129937043953392230409),(664,11806208974138932199455),(665,1139511323186667673),(669,1585320401456848921),(678,103367843486942513972305945),(693,1891581668591591450),(703,140202765713462),(710,4416048466056957611287766147088211074752135209),(730,77077913200372033191690400),(737,1657456611448856617),(739,38386973864497125079121951),(746,7140044554206738166223379207028765),(751,6937118937417401663127366964879447),(760,968373436022988947),(777,42041723999401497994653455265624694932),(778,1657386792460492841),(784,140203839586358),(786,83571339952152),(789,17114824758),(790,10920940888539839766533),(792,1139537711398584407),(793,200118431744044),(798,9445877019149038264446),(799,1585329197751713869),(801,1080994217999302828),(802,138554573168781),(803,1135037413527748780),(806,716156463525953590),(807,10330361346456203501573),(811,13503521126143398363182),(812,13503584177088541343790),(813,33618618866503188747918088075599923115071510167593),(820,77077544409610695080321183),(822,1144046262788341934),(823,10920940892388331790341),(824,1144045712428351662),(826,596749970605233053198351302801),(828,192333344117590972386717729738540091566492987303469088),(829,4058752127205888040982),(830,3375208),(835,8191327264457945718919),(837,2545947935142031040518),(843,9445818463007428714545),(856,123625283020393905364606980),(861,1135008823070081048),(864,1157565308946088000),(869,1157564208629399648),(871,1157564200911634496),(878,1751936540138848260),(879,11437553313091718209561),(880,1769950938648330244),(881,1787965337157812228),(882,4503148070054836992469201363058833),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,3514711),(887,1031443075414007961),(888,31435871731111196889497625),(889,6936846558568276579038940359131208),(890,3547447),(891,38387269025916952812716041),(892,1540287703248461831),(895,1260136399559269751729759626670037723579990020),(897,8449478083853298245780),(898,118207969411100),(900,31435650307130816536387592),(902,3547409),(903,3252501),(904,1860056472676524126),(905,4899495977),(906,1085493418707771593),(907,42540427911505465924671241645886611618),(909,2892057),(910,2693517402826260946976),(911,3514649),(912,3547417),(913,3547421),(914,4219253766397522424581977686638737),(915,3547423),(917,3252517),(919,11806488200064876675101),(920,3252519),(921,274853518764904977228000968708),(922,3350823),(924,3449129),(925,1031416683912822824),(926,3547433),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(933,14942340130748496445506),(936,65289410679062857111486612),(937,11474343210751126437896),(938,77380661380308926490812592),(939,55617266184823383363076241),(941,11806488200064943972400),(942,3252549),(943,139654956302364),(944,65289669037080275546341511),(945,3350847),(946,869294245563105433),(950,3547457),(951,76471310414200724954185792),(952,33618195152344416524084196883952906188094800674857),(953,3318085),(954,10330613552982870097937),(956,80273342496875),(959,7416419872882147139732),(960,72846340934460285912645768),(961,3514697),(962,756685010740740136),(963,125354124558468),(964,14610298737421724516418),(965,900800198816596040),(966,864771401797632064),(967,138548264091780),(968,207264452050976),(970,1396149973036556313),(971,3449175),(972,125908511432852),(973,188574767890526),(974,12281954371),(975,1143994578694602878),(976,1080944183911415920),(978,16980017180),(979,7084265880767993774144),(980,3514721),(981,963850593599782998),(983,31435871654534059164729352),(984,3449191),(985,3481959),(986,3837386676580274069542),(988,4021795574921199894572),(991,3006759),(992,819735405523927094),(995,314470926191642825358326612016),(997,3481969),(998,77379554463065167451390111),(999,1035908187637710950),(1002,3449209),(1003,1139516821281816738),(1007,684627416702812184),(1008,1008886589873487968),(1009,98965845491844),(1010,1153061706366836926),(1011,657604719426961424),(1014,1139509668281327649),(1019,188029844250711),(1025,70126220906302428560302276),(1026,869295344739147911),(1030,815244451555385360),(1033,1085497267937943748),(1045,1148557008569901229),(1058,4685909891719199383574),(1064,1031423831812808851),(1065,1085493419378811016),(1072,1139543212245459140),(1076,4685909891719199383577),(1082,65289410679062857581273238),(1083,711649014467035166),(1090,1157564208629153856),(1094,77380587377125211902304409),(1096,125907571515539),(1098,62870599741582824055120008),(1100,12987079838376353341465),(1102,55315034729915877442175000),(1103,8412544059460069523593),(1104,65289410679057909309161607),(1105,1396163717603188767),(1106,1855597951952076832),(1108,188026622558295),(1110,77380144799411771630887057),(1112,9408924951217557463185),(1114,13208440776058034642985),(1116,7969898764534845603987),(1117,238048428613654),(1118,57181114859552),(1119,1157565308945825846),(1121,100616589090889),(1123,9408979020801700700329),(1129,1585320400316342304),(1136,1540278906014588947),(1143,69824827285535),(1150,108202919607636518030991401),(1155,65289410679070554162667655),(1156,1031425481885687956),(1163,1008896482927444022),(1167,70125667467947571225632921),(1168,756688860038086696),(1175,9297848146915528572982),(1180,1035937877538299975),(1182,1080990366486749295),(1184,126459139391593),(1186,131956697792617),(1187,7969880750134456926341),(1189,110513066549381),(1190,1085497268072390852),(1191,76473450290564718738555040),(1194,508960089106292761),(1196,633902378470253115977070035103),(1198,7047444454062500708488),(1204,140200618278976),(1212,556753465871342752221904209435695251767302),(1219,9445872508951535820981),(1225,17114234982),(1229,1139537711398051865),(1234,4219219100147745516543516301467790),(1236,869299742987010207),(1238,77378373727307818400473245),(1242,11806208974138932191261),(1243,1540287703718486089),(1244,1080990366620786742),(1245,6936804533563372576901),(1246,1720444882952577055),(1247,564565947324812474808181899412),(1249,106115020071065),(1250,3383639),(1251,31435871762645741338132488),(1252,255044061059611549399232200712),(1253,31133308234815862091358230),(1254,3383607),(1255,38385424085766964454301704),(1256,154485544902678),(1257,2287643980713353723924),(1258,1400689309610598431),(1259,1720444884228038718),(1260,65289410566464070132859025),(1261,38386604645860834803892244),(1262,3468379716618840883208),(1263,103366442524805),(1264,3383679),(1265,689133764974657566),(1266,846777347407683732),(1267,572008835561480223),(1268,1013428127551529110),(1269,118760746164357),(1270,16175177908),(1271,15906275440),(1272,1134995623226376222),(1273,101715093749800),(1274,9298240004618901356740),(1275,65289115531152180200521864),(1278,188572754493472),(1279,572017632325910560),(1280,38387564200849228897583136),(1282,14429880446),(1283,1697926886091186270),(1284,64987179143083960426365063),(1285,111225344864159681416273961),(1286,1139543212447015108),(1287,72846082459332233862955144),(1288,977386682523910208),(1289,833250047998476328),(1290,1860043827621445670),(1291,99135754491495030840434713),(1292,1445708813008764960),(1293,8449473561010002001984),(1294,105561572507702),(1296,833265441161150488),(1298,55616823417926319323906193),(1299,977381184965771318),(1300,1720444882952658999),(1301,2629943),(1302,57429843203460139597349006),(1303,10268876828),(1304,76471679394125893476884642),(1305,67101249760377172994998414),(1306,92369245610024),(1307,109961431654472),(1308,100065827004470),(1309,139648245604478),(1310,131951664210032),(1311,262470492037476332793191841836),(1312,103366442524819),(1313,981897982156013608),(1314,76473081517817778801025186),(1315,77078355922227602392293406),(1316,1085494517682479270),(1317,14942159953224739758086),(1318,101715093667880),(1319,105015844151461),(1320,1139511872942481556),(1321,139100570427549),(1322,7010591510958125162646),(1323,1031427680908943508),(1324,1031424932129874068),(1325,8560118005452340666440),(1326,2629736),(1327,76473450290566917828976800),(1328,3383655),(1329,7416419872882348327024),(1330,633901773564607926350339973174),(1331,77380661308242536426627225),(1332,7969930299079226695813),(1333,8560158544446727987336),(1334,1860038328989442073),(1335,436900846740176918),(1336,3579091736498750619670),(1337,7969862734086948462728),(1338,968358042658701342),(1340,72845197092194933510815880),(1341,981897982156251301),(1343,14497194132),(1344,1022608598670229528097451417655),(1345,572019282063188062),(1346,69825968455742),(1348,5152286701149998147341654684778638),(1349,127558718398628),(1350,572004985794191385),(1351,13577312605488242360365),(1352,11806488217657465503775),(1353,207264250781766),(1354,1720444884026400823),(1355,2109625643747786017824911181217800),(1356,572008833883758630),(1357,633898145016036472503902929055),(1358,1139514621721690274),(1359,1540300898059345990),(1360,1139538264443166921),(1361,11806488200064608370720),(1362,101167217672253),(1363,5152281742740121736583994464714894),(1364,423386197419933718),(1365,846777897163399315),(1366,139099495530524),(1367,126457260343401),(1368,1585329197751541792),(1372,10330613552982870114321),(1373,72846488539946319787458735),(1375,99136086609449551411879944),(1376,58337681405931763667304593),(1377,31435650338658765123092488),(1378,633893309312739995191319216287),(1379,99135754459968184181399577),(1380,1396172513025007638),(1381,101167217877140),(1382,13208337187765825708079),(1383,477901681466904744458668204177),(1384,864776896871931929),(1385,391851654179504150),(1386,193529012559904),(1387,7895855029175781105673),(1388,10330424401798990340103),(1389,12618036865012607426579),(1391,819741999438700567),(1392,10330505461644010881029),(1393,14905446628856040898589),(1394,10330505466592283009046),(1395,1265541734411264025),(1396,871582328814543361366133309464),(1397,9371909852130196578344),(1398,716158662482231443),(1399,87421711728787),(1400,8855139752659871146012),(1401,57180913590294),(1402,118757189034117),(1403,72845455238512379174199438),(1404,8191075032088595030158),(1405,1396151622304055327),(1406,633883637795502616463772221585),(1407,1396149423549374502),(1408,11806208974137992675345),(1411,1720444882482896927),(1412,89464679944432381115809817),(1413,5756068777312087449624),(1414,869296994543485073),(1416,38387564205347329960124424),(1417,1720444884228038750),(1418,4685968447862754230310),(1419,123709488136340),(1421,869298644079460514),(1422,99136086640987943144554504),(1423,72845197051657589062140040),(1424,7969822201690503454853),(1425,77380587588826831726772405),(1426,1049450876786745509),(1427,101167217803417),(1428,1860034479222349855),(1429,77380144799408473029337248),(1430,103366442524825),(1431,65894390187793823386845316),(1432,1135030815786934473),(1433,1013429776952729733),(1434,1139516819872358440),(1435,10330568524683177787400),(1436,1031427681110368425),(1437,207264250781718),(1440,126457259827241),(1441,8301863583471933505684),(1442,8301904129062719373460),(1443,1153060609002873020),(1444,118760410620057),(1445,5213094309532466471032427897823368),(1446,125358956986572),(1447,99135754491495030840434705),(1448,16912465974),(1450,77380144655275690485457056),(1452,67102393539577835217404049),(1453,1148557009375109293),(1454,9298023808193663434908),(1455,1031425481885515909),(1456,111225861386506744800010288),(1458,67102172214685994126139542),(1459,9445872479809309638680),(1460,8855121781692070961176),(1461,71939277553794800009076881),(1462,9371914347487110922366),(1463,1135039057156775977),(1465,1134994527540666500),(1466,6004063715513162776193889242218504),(1467,123153758814262),(1468,131954818482281),(1469,1135007172259405847),(1471,7121298999747529670705),(1472,118210654806169),(1473,119860593524916),(1474,227057674731582),(1475,1540287703248609302),(1477,7969961827575153287318),(1478,108203546837467972772487209),(1479,1720444883154198590),(1480,123314603042287727034376258),(1481,14497120277),(1482,210015244132399),(1483,1720444882952527919),(1485,981897982156210240),(1486,1396163716931985415),(1487,11806425149670160670752),(1489,1585329197751574560),(1490,207262103035942),(1491,1144034165945630846),(1492,981902380337037398),(1493,11437260579115603533845),(1494,572010485298741280),(1495,1396149973036507155),(1496,197366028484630),(1497,1585336894333083680),(1498,869299739899117598),(1499,869298094457921700),(1500,9334809159365107712033),(1501,139102582915100),(1502,84628386433217748785111057),(1503,1585336894332600351),(1504,69519064370981704043257911),(1505,7010591510957722427527),(1506,1396163716931960851),(1507,103366442524829),(1508,4685896368825487982624),(1509,8707908163810620702888),(1510,1657386792460812368),(1511,77380661164111953040498845),(1512,1396185707433091110),(1513,869298094457921684),(1515,106115557138460),(1516,1139516820879220884),(1517,2302056),(1518,1697874653382623240),(1519,57178295943190),(1520,1153060608667033781),(1521,1139516820879220900),(1522,1157525167309062198),(1523,4103490941773863459829756626242697907696697388),(1525,1720444882952659003),(1526,1157565308946219072),(1527,141295700803648),(1528,468391955110477832),(1530,2433128),(1531,468396903785332744),(1532,99135754491495030974652441),(1534,2435096331165020241924),(1535,108312969494662),(1536,99135754568056224505602065),(1537,1026920230843105412),(1538,77380587534761645697310888),(1539,118210990350469),(1540,111225344855152482161532969),(1541,13503584176538181550119),(1542,1860056469454905366),(1543,1135006621900095622),(1544,468391955110477844),(1545,125908578541716),(1546,106115557138606),(1547,468410099401359392),(1548,972895727079120967),(1549,972895730300346391),(1550,14905446628856175190060),(1551,1720444883154100286),(1552,9371815281487770419216),(1553,9298167939327409225876),(1554,139104327958556),(1555,139102046830646),(1556,235851754373152),(1557,72845418376549429549342860),(1558,106115154485405),(1559,9663905808),(1560,138553096519884),(1561,89464348038150891455676424),(1562,277332120402588641210264829996),(1563,9371959419221405409406),(1564,77380144655278989489987729),(1565,1026939475719258244),(1566,1026939475719528595),(1567,1144052854421200991),(1568,65289927187903518518485139),(1569,1396185707835744278),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,4219246329085289787507094672441476),(1573,1585320400316006417),(1574,9445881516150320652447),(1575,103366241058973),(1576,99515802632220),(1577,1080983771162443888),(1578,176475777458198),(1579,25233858633),(1580,70125925758396699048984712),(1581,1085493417432490153),(1582,118760410620051),(1583,77078355922229801415622816),(1584,7895918079571503816727),(1585,1396151622303997977),(1588,11806208974138261053457),(1589,3088737),(1590,905331838540906661),(1591,12986944728737324933137),(1592,8265010639265696841782),(1594,77379554463060768935108761),(1595,1697910392141512736),(1598,5172640919437026175437630963179668),(1599,106115020169369),(1600,1144031963700273247),(1601,1148522919883980959),(1602,7969822190145161560199),(1603,1540300897387798553),(1604,8412544059460069523588),(1605,1085495068914524333),(1606,140198202359836),(1607,633901773564405263816883191967),(1609,549711269803552101045015560334),(1611,1540282755446136857),(1612,1139543212245196964),(1613,549702808208366602769535254663),(1614,1040457421158785193),(1615,1540300897387995167),(1616,1540278906014588953),(1617,106115490029721),(1618,981897982155882520),(1619,10330613566177009647636),(1620,9445881516149314142367),(1621,9335137994714465509540),(1622,725163654659670032),(1625,139100905013276),(1626,99516138307731),(1627,8892235968219517862033),(1628,131956831232073),(1629,468422194700410905),(1630,1697904892972556313),(1631,16979091484),(1632,711654512695975969),(1633,1860034479021023257),(1635,2398355985748178763798),(1636,1085469776657326242),(1637,11806208975237504303121),(1639,1540300898059345942),(1640,1139543212447015076),(1641,1396185707164459033),(1642,14093884491596093202487),(1643,7464206541841990579492301730054210),(1644,8191327264457945768071),(1645,10330505461644010897425),(1646,129757943210185),(1649,945862962411823154380201713688),(1650,1031427681043259561),(1651,125907571646628),(1652,9445872508948784070686),(1653,125907571744937),(1654,7969894260935218241683),(1655,999917878961578119),(1656,1720444884026613847),(1657,6789217065776767615112),(1658,30830486416546749686530052),(1659,479164099986032014745596246456036520828948),(1660,101167217844357),(1661,100617462030469),(1662,8892402627796626940069),(1664,178283314408939000453610389508),(1665,1319590975911280644),(1666,111225344864159682557190192),(1667,4058752127205888016406),(1668,1008926177124515936),(1669,262470492037476332790507159556),(1670,1000352269719158940293994381341),(1672,1585320401457127453),(1673,1139536612759609513),(1674,67103352950438944727810182),(1676,139102046617628),(1677,1139538264442970285),(1678,139098421690392),(1679,1139523969113849880),(1680,3448936),(1682,626455392838612595821153370271),(1683,495453140528062505),(1684,119687567288493311217205314),(1685,13503521126143398363185),(1686,1031424932129742981),(1687,1860034478551121945),(1688,84628017435285879810891796),(1689,69217054412140212074381445),(1690,129757741351045),(1691,6789194545579406163977),(1692,69218419633349396719222920),(1693,7969822190145161552008),(1695,1396172513494884393),(1697,8264965591174996852832),(1698,1720444884227702831),(1699,10920936392637465042952),(1700,141303419248704),(1703,60452526669359389095264328),(1704,68010047175525681025196180),(1705,12618608884294871662679),(1706,72846340749790159054110855),(1707,10330568524683647590420),(1709,626466878298031264889001279512),(1710,968375085223272584),(1711,1135000025098764425),(1712,8560104494653659881605),(1713,8412404431376664789022),(1715,11806425149670294937632),(1716,1139543212245295273),(1717,42540468476323463933257597833727721631),(1718,72541784865505680842326128),(1719,1860043277261791305),(1720,1139516820744904852),(1721,36176269033938596751669380276946625124369827291177),(1722,1135007722082852996),(1723,1585329197751148561),(1724,8560226109437797523465),(1726,1044936280432255139),(1727,170437120548902),(1728,11806353092076257017881),(1729,76772656299278158145814654),(1731,1139536611148849264),(1733,99135754568056224505733137),(1734,9408979014204631015586),(1735,13577375657532561612848),(1736,9445881516149314019487),(1737,72845197011121893276901521),(1738,8892339564757392293904),(1739,8301904120267162320926),(1740,77380144830941916221218992),(1741,77380661380295180246335647),(1742,15237582615368918556697),(1744,139099160518697),(1747,1144046258022760553),(1750,981897982156275784),(1751,8560158537848986337304),(1752,127004867739688),(1755,131956832239721),(1756,1139536056560394273),(1757,9445818463007429484711),(1758,8892312543159427604660),(1759,77380144848956864553672879),(1760,933476915841682148304714448951),(1761,1085497268072390820),(1762,62569327476838052316414088),(1763,500914421684396838920432223179100360376361),(1764,911162256478245234053829091376),(1765,734172511369699361),(1766,1139514621721690279),(1767,77380144830928721678827695),(1768,1396220894757969961),(1769,314470926228392185669124931588),(1770,111225344864159680141066285),(1772,89464680079540369936924708),(1773,10330469431197724491796),(1774,702645111263600673),(1776,29319661151891647279530009),(1777,42041724001872240101597365494011297928),(1778,9334881263145949872276),(1779,1035951070872674400),(1780,131952670482535),(1783,933476915841682148304714473527),(1784,8523301094991194112132),(1785,126459139653737),(1786,131956831846505),(1787,131956832010345),(1789,139102046715944),(1791,468391955110461448),(1792,328785314934104084),(1794,98963563528264),(1795,16980230324),(1797,16979877916),(1798,206720266453033),(1799,1540300897656692758),(1801,68009715161141307633746065),(1802,127008962584740),(1803,140197933531160),(1804,860289795288826018),(1805,871586563781514597928259518489),(1806,1000352270494138392211066683424),(1807,13221920901),(1808,10367642179909596930073),(1809,127007015370806),(1810,127004062433308),(1811,13577312605488510795849),(1812,125908712800453),(1813,127008626180150),(1814,3837359652233730818073),(1815,213310356627460),(1816,508960090515644448),(1817,12618144956902162227225),(1818,1697926882869567510),(1819,163424709428498567262059511812),(1820,139103254986848),(1821,1697904892435685401),(1823,596749970605233053198149886094),(1824,10330505459994743455761),(1825,1139516820744904867),(1826,5152286702359477369278495146066070),(1827,3894693116733389137702011645493312),(1830,31435871731111196889522201),(1831,3800421132487614603289),(1832,139103254085660),(1833,77380144799408472492081311),(1834,8486204919017993150497),(1835,6715317457702084681753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da32dc65b19ad 0x206430682778872 0x176361805d12de 0x10e4051860d0939) (w 0x248c50888011256 0x196c27b850f00ba 0x15043a287bd0cf2 0x16442c58bef0ee2)) (q (w 0x58400581b30b26 0x1f6c3c187d90f96 0x1b0c4d5465b8d4a 0x164c32d8679925a) (w 0x1c4c3b8465b8366 0x1f643e587db0f06 0x34467a46fd8d4a 0x59c0b580f500da))) (q (q (w 0x1f444e282d30a92 0x1b63ee87210c9e 0x1e7400240d1894a 0x189437e867901a2) (w 0x164c2c8858b17de 0x346352865b0366 0x2154478837d14a5 0x4bc616890a8cb7)) (q (w 0x21544b2882f0c62 0x1dc62c2884e8cf3 0x164c3cec6c30ebd 0xe8406881b30ee2) (w 0x69c07185bd000e 0x164c5d18bee81a3 0x1f6c3d480d10b8a 0x3462de80070d4a)))) (q (q (q (w 0xe865bc843905b5 0x337449147f98bea 0x1fe440dc6cd0c6a 0x69c06885f50c12) (w 0x34607185bd000e 0x115a0d3cb35119d 0x115e36684f30d9a 0x13ce3ed87a90205)) (q (w 0x8cc2f0481f8d4a 0x1a1414584310c5e 0x1a16190807f169e 0x16f4003881f08ad) (w 0x1f142f6831088af 0x8da188c00b12f2 0x1c36184570b26 0xe9435242378b7a))) (q (q (w 0x24141af8dc0874b 0xe9423b82870d42 0x24ac3058dc30466 0x1cf42a289b70a8e) (w 0x1a943e889c50fba 0x24c431a893117de 0x69c07185bd000e 0x26dc4b44457846e)) (q (w 0x1c22b86730db2 0x1a943e889c50b7a 0x9541884457846e 0x11f448280710982) (w 0x584225869d157e 0x1a6449a4071926a 0x162c37e80711256 0x1f6c3c181a70b22))))) (q (q (q (q (w 0x1bd439e87d114c2 0x1c2c98bef0fba 0x115c06885bf0b7a 0x1a943ec87cb046e) (w 0x30b464b891880e3 0x218c4db899d0c62 0x2fbc2ea883d0b26 0x1f6c3d487d1138a)) (q (w 0x1c36680710d4a 0xa3c42041a78b7a 0x1a943ed87a903e6 0xc462c9875e846f) (w 0x1b0c0d3823709e6 0x1c435280d1000e 0x344038833d0b7a 0x233c36688e280e3))) (q (q (w 0x13dc06380be834f 0x28c2c085c118a6 0x7dc0f08815110e 0x1a943ed87a903b2) (w 0x15d43668bef0b26 0x1b344b58c250ac6 0x8de21c8860817f 0x1c05f89231262)) (q (w 0x1c406880e30b7a 0x148c28b8a42817f 0x148c28b8ba6867b 0x44408f841888af) (w 0x6ac222842f0a96 0x28c2ba8457092a 0x222c21c85631122 0x1b0c4b788c91032)))) (q (q (q (w 0xefc0c68e448357 0x1bcc2b48b8f0ad6 0x16f42a085c109fa 0x6362a3811f0772) (w 0x1f540ec88790e22 0x278436181e1138a 0x1f6c3d4863f0fa2 0xf5c3fa44198d4a)) (q (w 0x1c442e0818d09ee 0x10e42b18545088a 0x76431f81ab0832 0x1f6c3d489e10faa) (w 0x1f444e28071017e 0x1c36180e30d4a 0x3440f081f70b7a 0x20642ba8456831b))) (q (q (w 0x6342c9805d12de 0x344071854103ee 0x16f400386c300e2 0x28c28b85de80bb) (w 0x27142c28c2f1a32 0x17020c6c5630872 0x1ea432d818d0a1e 0x1a943e880bf0fb6)) (q (w 0x1c361805d0ebe 0x164c07180710b7a 0x1c361805d0ebe 0xec50d405d8b7a) (w 0x16045cd8517018e 0x78440088730146 0x248c2ba81d903ee 0x344071805d0ee2)))))) (q (q (q (q (q (w 0x164c388405d80e2 0x20dc30682da817f 0x20bc4208439017e 0x1b3436181f3107a) (w 0x2fc33c8546831b 0x27144b7896b0b26 0x16f400386cd0d86 0x1c3668c248357)) (q (w 0x1e7400342db8b7a 0x18342ed43d78b7a 0x161435380bf1caa 0x6ac16d843907ae) (w 0x16f40038071031a 0x34435287d100ba 0x218436c40bf81c6 0x23aa0c6c439117e))) (q (q (w 0x6341ae838714a6 0x2fc491882915a2 0x16f4003807100ba 0xe8202ec0d101c6) (w 0x17d42de80070d9a 0x182440d893080e3 0x17d403888cf0c0a 0x38c2de800700ba)) (q (w 0x1c61198dc280bb 0x1d2c05fcd0d0c41 0x2c35f88e31346 0xc3c57140d182c2) (w 0x7541df80fd080a 0x824686891d0286 0x2e9c40c874b018e 0x3445758c811356)))) (q (q (q (w 0x13e42c485930b16 0x172c2e285090a16 0x150446985750b02 0x1db402e85bd000e) (w 0x1a943ed87a90fba 0x17120c6c1610016 0x1ee417a41ab8b16 0x1d2c68684b285b7)) (q (w 0x25bc35f896b1746 0x259c0d985930b22 0x16f4003818d11aa 0x58400587dd0eda) (w 0x1a943ed87a90356 0x1fdc4ec418d80ba 0x824063803b092a 0x34428388150146))) (q (q (w 0x16042e58c5309ee 0x16f400386bf110e 0x1f444e287dd0eda 0x15d43ed87a90356) (w 0x16542c884390ac6 0x174352818d01aa 0x28ec60940d181c6 0x96417b42f58ac6)) (q (w 0x2b8c60e80630626 0x33c05e839d0736 0x1a7446e88cd0df2 0xcf4383849d0c1a) (w 0x1fec3a587450146 0x584005876d11be 0xe7416d8ae2817b 0xfd43a5840504b3))))) (q (q (q (q (w 0xab405e85c3063e 0xbd435f80d11746 0x3542c985910b2a 0x63421c85630aea) (w 0x38c2de80070356 0x27143ee876d00ba 0x1f2c3ed87a90fa2 0x58400586a50fb2)) (q (w 0x34634c899c817b 0x16f400386bf1849 0xc440d9418d817a 0x21520c6c0bd031a) (w 0x63455882db8b0a 0x2f435287db0f52 0x28c01d853e831b 0x30bc4218517018e))) (q (q (w 0xab465685851a32 0x16543af86bf184a 0x10e42b180d50b26 0x16f400380bd031a) (w 0x1f6c3d4805d01c6 0xb4c0b540bd8d4a 0x234c040864f094a 0x256c42089ab031b)) (q (w 0x1c8435f812312de 0x1f6c3d481ab0fba 0x20f2091c5910b26 0x254c47189a3031a) (w 0x1f74390812312d6 0x16443ed87a90356 0x63635288610247 0x114c6ed8a4b017d)))) (q (q (q (w 0x1b64390876d0a86 0x238c4a9805d07f6 0x16f4003883d1346 0x2fc7268620817f) (w 0x20f41fd86d90fba 0x48c21c818d11c6 0x17405e81b30d4a 0x3442de800701c6)) (q (w 0x48c21c818d0db2 0x38c2de80070366 0x17435280bd07f6 0x28fc0128e2c817f) (w 0x1c8c189831b15c6 0x1d04380874b0fba 0x1a943ed87a91746 0x305c12c8d80804b))) (q (q (w 0x237c411874b004a 0x2e8c3ee876d11a2 0x1f2c3ed87a9055a 0x12012c6a50fb2) (w 0xe741cd8be70d3a 0x170c18f83f5080a 0x1b640d98591004a 0x6ac05f86731746)) (q (w 0x1741fd85bd000e 0x1f6c3d487dd0eda 0x2f435287d90f96 0x2f621c8812804b) (w 0x1d7a05fc0251559 0x3094068c5930d7e 0x1a0412a8c0a8247 0x1d8c3e183d9050a))))))) (q (q (q (q (q (q (w 0x1d2c15482cd05a2 0x14141c58be71722 0xfd420285cb197e 0x2fc091831f0c2a) (w 0x164c2c8858b0b2a 0x16f400380250366 0x1f7439e876d00ba 0x1f643e587db0f52)) (q (w 0x1745dc80258d4a 0x182c6f78e24817f 0x48e225886710ba 0x11dc42e80710515) (w 0x2fac22a85450896 0x27143ee873d10ce 0x1a943e889e10772 0x15140fc812280e3))) (q (q (w 0x48e35287d1138a 0x370c48985331271 0x1cd412f82850466 0xf2c1ff86570f8a) (w 0x48c35b86b31452 0x18d44f087dd0e7a 0x151c02889b70946 0x1a943e889c50a8a)) (q (w 0x48c3a580708247 0x170443384d10a02 0x1f6c3d485851a32 0x940ff800b03f2) (w 0x38c31a80bf00ba 0x16f400386bf0772 0xb6c35287d113c2 0x2f402e802503f2)))) (q (q (q (w 0x7e461280e30c6a 0x304a038c05d004a 0x145c05185630076 0x30bc4218855018e) (w 0x1c408185851a32 0x1a943ed87a901c6 0x8040fc81ed03b2 0x3472038c05d004a)) (q (w 0x347205ec1ff03f2 0x940fc81ff00e2 0x112c646407180ba 0x302437e84c108fa) (w 0x1f6c3c1884910c6 0x164c35287d90f96 0x1b642c2858b0b22 0x7e403885bf01a2))) (q (q (w 0x1c02e83fb004a 0x2f1404240bf8b7a 0x217437c8d4704aa 0x12bc22e884d0046) (w 0x34645b5869d019a 0xc7c50588910c92 0x210c43188550fe6 0x1cf437a8849108e)) (q (w 0x1f2c3e889c50fba 0x2fc2c286a50fb2 0x16f400380d10db2 0x7fc0ec83fb01c6) (w 0x17410081f903da 0x9403885bf0b12 0x940ff81f91a3a 0xa04557402380ba))))) (q (q (q (q (w 0x239c01185f508e6 0x7e42de80070d7e 0x38c39d805d1092 0x25bc13f8e22804b) (w 0x3832038c609155e 0x38c2b180d50dde 0x17403880230bfe 0x16f400386bf0ce6)) (q (w 0x2152038c023004a 0x182403881f919ba 0x8c2fa805d004a 0x1fe42c280e30c6a) (w 0x8c07185bd000e 0x27740978db0804b 0x7fc23986f7155e 0x1c466e88d480e3))) (q (q (w 0x17d402e882311ce 0x1c35f80250046 0x1c607186350b7a 0x20bc42a80ad12dd) (w 0x18242fa8cdd126e 0x8c02e80711bba 0x1c35f8673004a 0x161407186350b7a)) (q (w 0x37a41f786d8804b 0x16f4003802500e3 0x96011805d07f6 0x2bac3048cdd12dd) (w 0x1c42fa86bf0c6a 0xfec01180250b26 0x1c2a080e300ba 0x67431e40238b7a)))) (q (q (q (w 0xa72012c6cd07f6 0x143c05387e70682 0x8bc11888c1114e 0xe0400e80130032) (w 0x1c60888d8280bb 0x33c2042c88d10dd 0x31fc47b40ad8c96 0xe3448840bf8046)) (q (w 0x3461048894819b 0x1d7a071c37f1bc9 0x1614421412383f2 0x8c609988ea831b) (w 0x19cc35f812317dd 0x8c621482308247 0x48c11884291269 0x1d5a091c0bf0366))) (q (q (w 0x27cc47588010f4e 0x195a118c27b10e6 0x26dc172825d0f7e 0x2e9435c813505e6) (w 0x9ec49483c9181a 0x1f444f089c50046 0x48c33980bf0d4a 0x10d42ba8b9a826b)) (q (w 0x14b457b849d018e 0x161442781f71002 0x248c50880a70c3a 0x76409a84db10e6) (w 0x8c09189e70366 0x19cc05f86a50fa2 0x4d605f89288247 0x1a943e88d6f0199)))))) (q (q (q (q (q (w 0x44c6f140cd8246 0x34ec088878c84b3 0x2414053877f120e 0x9ec50989231422) (w 0x9fe2c2884c84bf 0x201c42a810d1449 0xa042b188748503 0x63413f83790286)) (q (w 0x97c0f681f90402 0x48c06681b303b2 0x38a066c0bf0046 0x48e46088ff147a) (w 0x33c57183c51acd 0x50c512425f8e96 0x2fc0f689288503 0x22a41b542a98366))) (q (q (w 0x21cc40088eb0226 0x1f444e281f903ee 0x40c61242cd8d4a 0x2fc06682a9059a) (w 0x1a943ed87a90046 0xa0442140cd8366 0x248a140c84d0fe6 0x44c47542a987ca)) (q (w 0x284443988010552 0x27140fc81e103ee 0xd2a154c6a50fa2 0x8c4b18563014e) (w 0x1f444e282a9145e 0x6cc0ec80bf0d4a 0x1b340f240bf819a 0x35a43668084819b)))) (q (q (q (w 0x8c05f86731b0e 0x2160118d6911d6 0x6cc0f081f9017e 0xa9413287d683cb) (w 0x23e430782cd87aa 0xd040508903069a 0x21bc44987fd148e 0x8c63f838111fe)) (q (w 0x6cc0fb81e1017e 0x33e411842db83ca 0x7dc16d89f311d6 0x9ec0d981f903c2) (w 0x943b842318046 0x6cc04281ed13ce 0x1a52042c0bf0462 0x147433183450d7e))) (q (q (w 0x161468c8c2f10ce 0x37046a942db8c32 0x21410082db0792 0x271401186191ad2) (w 0x11cc05f86a50fa2 0x2672042c1b30462 0x294216dca930896 0xbce43188ff06fe)) (q (w 0x2841bf860f0545 0xbd63f9884b10ba 0x214517810305e5 0x1f6c3d480230462) (w 0x26dc0d740858d4a 0x35a435287d1138a 0x6be04280bf0046 0x1a9448c86a105b5))))) (q (q (q (q (w 0x1ea408181af010a 0x247a042c6a50fb6 0x3344918a110872 0x1272081c6190c6a) (w 0x10e42b180a70c36 0x106c1df8b84835f 0xd0444a87d70463 0x21e4403896f0142)) (q (w 0x13dc02e81af18be 0x79415483810b82 0x6cc0ec81e103ee 0x1f6c3d487d10046) (w 0x17604280bf0d4a 0x170442a84f7035d 0x1ea4011805d0b0a 0x21405f86a50fb6))) (q (q (w 0x23fc366888c80bb 0x21663f886f1126 0x23dc05fcc7f1251 0xaa6529885a83cb) (w 0x19cc6b4808511d5 0x2841a082cc85b7 0x31fc49142cd8c1e 0x158c3a842f391e2)) (q (w 0x31fc523890285ef 0x189c31482bc867b 0x38e08980e2857b 0x23da1a5c86f10d6) (w 0x1afc62688b301c6 0x162401182951332 0x33a071c05d0b26 0xa563a580cf95c6)))) (q (q (q (w 0x294c174884311a6 0x220c443834b06fe 0xdae0b0800b10de 0x2652154c37f0551) (w 0x1a943ed87a91562 0x1a5c60b40e381c6 0x1afc5a383990b96 0x31ac352438d8c6a)) (q (w 0x240c1c6c38d0743 0xb6e30c8d6905b6 0x9ec4f9828311d5 0xee61bf83568507) (w 0x48c40a880d01a1 0x13dc284850b11fe 0x1db43d4836b117a 0xa0c35287dd0fb6))) (q (q (w 0x8c071833d05b6 0x16542c585910b26 0x1a7443840d180ba 0xb6e30c838c8247) (w 0x29344748a391211 0x344011869d04f6 0x28ec52c436b81c6 0x38c1b5891d1206)) (q (w 0x1742c9802301a2 0x38e1bf8a5281a3 0x4d40fc82a911ed 0x1b821b5c0d10046) (w 0xac04186fb11c2 0x112c37c847d0906 0x161417a402b8016 0x1f6c4e287830056)))))))) (q (q (q (q (q (q (q (w 0x7e410086a50fa2 0x9ec1b5833d0506 0x16542c981610046 0xae02e80d10b7e) (w 0x80451785850501 0x293419e8a1d03f2 0x8c13d80d10056 0xae02e85950b26)) (q (w 0xcf44758d5b03c9 0x584011827b05e6 0xac02e85950b26 0x187408982fe8107) (w 0x21e4435886f014e 0xdfc63e40d18d7e 0x79645388f1146e 0x1afc17f8d6b1705))) (q (q (w 0x298a141c61d014e 0x14f4141889306fe 0x15d42e584f7093a 0x7942b180a70c3a) (w 0x346339858101a2 0x210c0f2cba30529 0x221c1bf8a5305d2 0x2c441886f0696)) (q (w 0xba40f2428382c2 0xdfc5298de510aa 0x229c4b588f1146e 0x7960b0800b12ce) (w 0x4ec0a08cf90f41 0x23fc51e837f030e 0xdfc104877e852b 0xba647d88110226)))) (q (q (q (w 0x1e9217acba304bd 0x32b419ec77f06fe 0xab417482f5145e 0x7942b180a7052a) (w 0x2c01180d10506 0x162c2c8858902c2 0x1db4015805d0b2a 0x1a943ed87a90fba)) (q (w 0x38c42a40d18106 0x7e4517833d11e2 0x8c04180d103b2 0x1c43bf40838056) (w 0xe0410589f71a76 0x2c7a038c0a70ac6 0xbd43cf89b1047e 0x1db43d4813b0282))) (q (q (w 0x1f743ed8de5030e 0x240c51d86a506fe 0x24d42c2886703f2 0x23242b180a700e2) (w 0x20c64089ab12de 0x58400580230a82 0x1742c585910b26 0xfcc26740838056)) (q (w 0x4440808a390fc6 0x2d2447440d18226 0x61c32681430876 0x12cc2b180a701a2) (w 0x8c13d8a4d0246 0x20c015805d0b2a 0x50c51d818681a3 0x24742b180a706f2))))) (q (q (q (q (w 0x20c0688c8112de 0x150402e85930056 0x7cc0c6402b8046 0x112c65e405d903a) (w 0x172423b854a8107 0x24b46b888fa81a3 0x234c69480d081c7 0x17146258d2881a3)) (q (w 0x1b8437d80d1010e 0x21e01380f50dc6 0x21c3b88d710f49 0x5ac079804b01c6) (w 0xd74002827b02ce 0xd043f940e3825e 0xfac36185850842 0x7f4659805d0ee2))) (q (q (w 0x38c0ec81f303ce 0x1bd439089c50f52 0x1a943ee87d10fb6 0x1abc01580230c4a) (w 0x140d582f480bb 0x256468f40e386ba 0x79641086bf0b02 0x79441e80e31a39)) (q (w 0x207441281b30b22 0x2ca43ee876d1072 0x1a943ed87a90fa2 0x2642071c02b00ba) (w 0x9ec04389a305b6 0x1ea43e889c50046 0x1f74390816b0fb6 0x161468c41e58d4a)))) (q (q (q (w 0x2652141c6bf1952 0x23fc43183bb14ae 0x2ebc1df818d0506 0x2ca400281e5001a) (w 0x1bd4025802701e6 0x1c84653816b0fa2 0x38c09786a50fba 0x636011805d06ba)) (q (w 0x21c68085091799 0x1ea43e889c501ea 0x9c3ec87cb0fb6 0x1e4428486fe83cb) (w 0xab40f2858510be 0x9c0d9858b031a 0x4bc653816b0096 0x14011827b01c6))) (q (q (w 0x1ea43ee87210dea 0xd7402e86a50fb6 0x176015805d017a 0x8c205ec6cd191d) (w 0x2ba410780e38682 0x20941d78a21017a 0x1f443ed881d0f52 0x8c13d86a513ce)) (q (w 0x21042c988211052 0x240a0c6c02b00ba 0x24d40438867016a 0x164c64089ab1192) (w 0x5ac079804b0a8e 0x1c844e287a902ce 0x1f743e887db0dea 0x15040c6812f0d4a)))))) (q (q (q (q (q (w 0xd74002802304f6 0x38c58540b580ba 0x20941d78a2114a6 0x8c13d86a50fa2) (w 0x164c41480b503b2 0x38e015805d1082 0x6363528a6d0fa1 0x38c0f9831101c6)) (q (w 0x338a05ac05d016a 0x1a943e889e100ba 0x2662071c02b016a 0x219c48183bb14ae) (w 0x3cc4d5804b010e 0x4bc6538e3302d6 0x27143d480e303fe 0x1f443ed86f50e42))) (q (q (w 0x17405a86a50fba 0x8c13d835d000a 0xebc672883480bb 0x209c0118829104a) (w 0xa8a043c02b00ba 0xac70b40b58c36 0x41c3ef40e380ba 0x1ac4e3882e83cb)) (q (w 0x32ac15184310872 0xdc441a82410c32 0x1744138023104a 0x20da118c02b107a) (w 0x209c11882838d42 0x20d2118c02b00ba 0xc8c3f880a5016a 0xdc41a6864b105e)))) (q (q (q (w 0x38c42082310506 0xac4138023104a 0x2092043c08700ba 0x2f0c0f240b58056) (w 0x2d41b88cfb113a 0x1654420881d07e6 0x209c01180870b26 0x294a043c05d0056)) (q (w 0x27c3d040b586e2 0x174256409f8126 0x2462071c1b30b26 0x1a740f2c905118e) (w 0x28c436684908463 0x37341b64283875e 0xe6471683bf14aa 0x344c591429586e2))) (q (q (w 0xab636183af06f6 0x1dbc1f981071c8d 0xab4482837119f6 0x48e09182310ce6) (w 0x1dbc40281070f3d 0x320448e893519f6 0xb6c48841238246 0x8c07185930246)) (q (w 0x8c602e85950a82 0x9044aa8ce71215 0x48c11889191222 0x38c0d985930b2a) (w 0x21c2a0802300ba 0x5340a942318d3a 0x12bc1f68bc282a7 0xd4c5d381070472))))) (q (q (q (q (w 0xa542ba858113ca 0x24741b88cfb02a6 0x48c1188c811192 0x15040d985930b2a) (w 0x38c043805d0046 0x7cc02e827e81c7 0x1a74091c08701c6 0x372c4a7886282a7)) (q (w 0x2b3c40a423183b2 0xed452f8375110e 0x1dc40ec83750462 0x7cc0ff802b0046) (w 0x21c07181fd03ce 0x2ed456042318246 0x2b3c3fe427f9032 0xa561ba8cb310de))) (q (q (w 0x8c414a8a831269 0x7fc0ec802302a6 0x38c0fe81e703e6 0x9fa0a9c123010e) (w 0x219c49a83b506ea 0x8c60ec85930d3a 0x22041da8375159d 0x54c72a892b101e)) (q (w 0xac01186310462 0x7cc0ff81d900ba 0x21c07181fd03ce 0x2014628402b8246) (w 0x2d44f28ad11086 0x79c091802b03ae 0x21c07181ff03e6 0x1abc0ce402b8046)))) (q (q (q (w 0x17dc5f688ff00bb 0xc0c13c40878056 0x10e40538a790932 0x24444858a2714ca) (w 0x1b342fe85e50bea 0x29e2071c3810686 0x18d43eb80a71b76 0x279c43f8ce910f2)) (q (w 0x8c1c0888d01c6 0x1b3401585fd0bea 0x1c5c2908d1e8247 0x20bc5b38635019a) (w 0x17dc3668123106a 0xac2fe85f51b5e 0x48e04389030046 0x6a0a9c5f711fd))) (q (q (w 0x1454290878d0aea 0x304c08188910222 0x20a450889291246 0x17f401181530246) (w 0x21c48141038056 0x21e081859311d6 0x14d202ec6c300b9 0x6bc6c684c30fca)) (q (w 0x86c3618db71bee 0x16f434c838118be 0x40e02e802b0046 0x36ba091c631106d) (w 0x8c47f81030c06 0x21c091802b0bea 0x279c4d0405d80ba 0x212081c9131102))))))) (q (q (q (q (q (q (w 0x2d1a042c023193e 0x17d423989110086 0x3664613419d8d9a 0x240c042819d1216) (w 0x40c2e287a3138a 0x1b346be888d1902 0x17d42a086730686 0x8c09183810056)) (q (w 0x21c02e88ff010b 0x138c0a08470833b 0x29c0d7849913ee 0x37dc08184390ac6) (w 0xe042fa85411b6e 0x1dfc0888d628207 0x279c43f820b13ee 0x25141268563014e))) (q (q (w 0x37c424c41d78702 0x158c05388910872 0x75c17982318486 0xac30180230bea) (w 0x2444118890a83af 0x36bc481810303ae 0x17d4011819d0c06 0x17404281230056)) (q (w 0x180c4b74103810e 0x164c64089b100e2 0x150402e80850206 0x21c091802b0046) (w 0x24a4118892280bb 0x1c644d85f50c06 0x2e0a02ec05d11d5 0x33438b85210aea)))) (q (q (q (w 0x23dc4f788f1168e 0x17f42fb85f51126 0x37d401580230d9a 0x23e402e899b0056) (w 0x176475805d1336 0xe642e58697080d 0x1db435f8635168e 0x2163ed87a90fba)) (q (w 0x23c42ba8dbd035d 0xac2fe802311ee 0xac0a988250b02 0x2464301890a810f) (w 0x385411782308207 0x8c430188f082a7 0x23e444988f711fe 0x21e0438992833b))) (q (q (w 0x164c26d88a5035d 0x23a447b890311e2 0x17f42fb805d0046 0x75e04388250056) (w 0x17243cb8475153d 0x2a0451487a30fd2 0x240c47c85931c0a 0xac2fa867311d2)) (q (w 0x6740eb808700ba 0x17d401181d70246 0x3374478405d8056 0x19cc2fa88f713de) (w 0x17dc47f802b0bfa 0xac02e899b11f2 0x79435f813280bb 0x21e33980230d5e))))) (q (q (q (q (w 0x2fe6b480bf1069 0xcbc6e781c50b75 0x62c0c382ff0aea 0xdfc2b180a71bca) (w 0x20d44598df30226 0xac2f285f50a82 0x48e35f85bd0046 0x8fc2c989e71ac5)) (q (w 0x61c58f8d551332 0x158c0538de50246 0x24446f9811306fe 0x8c6b488351166) (w 0x48e01585e50bea 0x1b342c989e719d1 0x2664099c3af017a 0x25ba0cec9291166))) (q (q (w 0x32ac21c89230266 0x8c0ce82411b0e 0x2f944c341338ce6 0x21c09989051222) (w 0x67601585fd0ce6 0x21fc18683c71bc1 0x15d45a689590eaa 0xac2fa88b31be6)) (q (w 0x35a448886bf0b02 0x67409185e50046 0x4bc4228998838b 0x10e408a896e83af) (w 0x8c0eb82411956 0x48c0ce802b0bfa 0x32aa091c05d038a 0x244448582410872)))) (q (q (q (w 0xac01185fd0246 0x31fc495412380ba 0x296c30941c5906e 0x2fc01141d78226) (w 0x2f45e041e580ba 0x8c649588b71342 0x5ac2e4847b0265 0x164c6ce87190f46)) (q (w 0x24d2099c12f0056 0x29ba012c133004a 0x247405e859315be 0x7940128897120a) (w 0x9602e8023010e 0x75a099cb290fa1 0x263a0ebc37f08e6 0x7960118d690d32))) (q (q (w 0x2032126cd69131d 0x93c2e482a50a16 0x2a0454c837f0f46 0x2f24186883512c6) (w 0x17d44cc85930792 0x9e40eb883484f3 0x35a401585f50046 0x17401181e5049a)) (q (w 0x24420ebc0250246 0x8c0eb81e59ad2 0x93401141d780ba 0x21a46b48998849b) (w 0x794011824d0d32 0x8c091802503ae 0x33ac6fb402580ba 0x75e2f281239b6e)))))) (q (q (q (q (q (w 0x31fc038c0711261 0x20a4522883483cb 0x75c0e281e51042 0x1e1c0498a6a838b) (w 0x46c08385810c86 0xebc3618d710d5a 0x75e4a285f51252 0x26542a386770f35)) (q (w 0x164c6ce87a30b92 0x71409781d71332 0x29120e2c0230056 0x29120ebc9311182) (w 0x75c3018923114e 0x75e09182411c2a 0x8c0eb81c51221 0x716012805d0056))) (q (q (w 0x894232813b085d 0xa9417e832d0be6 0x37940c382651ac2 0x158c053877f14a6) (w 0x26620f2c11306fe 0x79441a88690d32 0x16f46db89451166 0xfec01585f50046)) (q (w 0x20dc2fb883c83cb 0xac6738df6849b 0x9e601181e50482 0xdfc4288d6d0545) (w 0x353c151427f907a 0x180c417837f10a2 0x26c213fc5f504fe 0x1a644b742958d32)))) (q (q (q (w 0x9fc43482950c06 0x90413c82431c2a 0xac2fa802303ca 0x180c21c890a83cb) (w 0x26e448c8911193a 0x17401281c503ca 0x23c2012c02b0046 0x3374015805d8bfa)) (q (w 0x18d401585f511f2 0x67411841c591ee 0x21e01181c5010e 0x38c41385851cad) (w 0x8c04389051226 0x1092043c0250056 0xd0c36683810086 0x150447b815311d6))) (q (q (w 0x2fc31881d90bea 0x21c011802b004a 0x24a445980bc8087 0x266c0f38d6910fe) (w 0x9401180870086 0x21e01287ed0087 0x35a441a8d690551 0x10c0ff81f9010e)) (q (w 0x6a021c0250046 0x126427184710b02 0x158c05381af0aea 0x48c6fa40878872) (w 0x10c05fc02b0046 0x216c1bd8a5281c7 0x18c441a81f31252 0x38c0128023026a))))) (q (q (q (q (w 0x205416688868247 0x21e209ac3811182 0x180c4538807059a 0xe040f081f7026a) (w 0x21543018862826b 0x1c409a819d8b0a 0x48c0eb863102a6 0xac2fa802301c6)) (q (w 0x932038c043004a 0x17d46db8df7010e 0x36e40a9819c810f 0x7fc04381f90bea) (w 0xac021802500e2 0x9fa071c5410046 0x20d412082431c2a 0x7fc04380e30c62))) (q (q (w 0x1504012804300e2 0x9601585f50046 0x10e49585fd1245 0x22cc494828311ed) (w 0x176a038c0250046 0x15d427380879c52 0xd0c36680cd0d1e 0x17d402180cd8c6a)) (q (w 0x8c038863519ba 0x94350802b0bea 0x29c12c88f68087 0x942fa802306f2) (w 0x1c601588b31be6 0x379452a81cb16c9 0xdc4083814d01e2 0x24c67983ec81c7)))) (q (q (q (w 0x89c07187871786 0x2d467d8371196e 0x99c6018de4816b 0x2d467d837104c2) (w 0x1a744cc8a8d10fe 0x22cc038883511ee 0xac01185bd1be6 0x10e02183fb004a)) (q (w 0x1c64d085fd12dd 0xa7a02ec05d11f1 0xea454e8cc904c2 0x7141b8824119ca) (w 0x17d401180431b0e 0x1a8433980250056 0x92011c0bf004a 0x18c2011c0230d42))) (q (q (w 0x9670a81530482 0x2602015c2990d95 0x2d62bd80438046 0x379c487802b1109) (w 0x8c4c1800711b2 0x2fe2258ac68057 0x23d2015c57b0055 0x1aa41aa40e38046)) (q (w 0x48e00383730226 0x166c096864f1a15 0xb944db8b8703e2 0x2fe424084bd1c36) (w 0x48c419808115b6 0x1c844e287830f52 0x112c3ee87d10fb6 0x261449f89610d4a))))))))) (q (q (q (q (q (q (q (q (w 0x221436586bf11b2 0x48e0718023000e 0x4b601182371301 0x48a09ac6e915c5) (w 0x8c4c18de7025a 0x365c467402b8056 0xae2bd802a8247 0x326a096c2b711f9)) (q (w 0x38046a187e103b2 0x3cc08d81071066 0x31c419c83e306de 0x38c1d7812d121e) (w 0x192c2c4859f10fa 0x1c3678927069a 0x8c4b0844b11b2 0x2ddc225818e825b))) (q (q (w 0x1a943e88a610046 0x4b41fd86d90d5e 0x1c46c898912c2 0xac5bc80231306) (w 0x5361698776825b 0x2362096c57b0259 0x23d20a9c0230af6 0x158c02184391692)) (q (w 0x63e011812d1066 0xb3c3c985110515 0x12fc24787b90e8a 0x1f7439e8d8f0d06) (w 0x33c43ec87cb138a 0x1a943e889e10c96 0xa6014857e833b 0x1234336836916d5)))) (q (q (q (w 0x38406f82b105be 0x83c06385170066 0x21f418683211016 0x1b3c3608c87033a) (w 0x261449f8473124e 0x1f444f089c51312 0x1b43dd40338d4a 0x282c34084bf0c66)) (q (w 0x101c1ce87d90f96 0x1f743b6831f03e2 0x101c1cd839d0052 0xfec18f81f10db2) (w 0x1a9c42c84d10066 0x10c2c285811c72 0x1a943ee876d0e7a 0x26140038989031e))) (q (q (w 0x4b42398023127e 0xa60a9802b1bd2 0xae24e805b0925 0xa2019ca3b1081) (w 0x15ec4c140298af6 0xa601180290087 0x32f2036ce431125 0x1bd409783c90916)) (q (w 0x4b63e889e10fba 0x1f8452a81071bc9 0xdc467d8bc31a86 0xfc46924153915e) (w 0x33a0a9c8af02a6 0x33e0f88ddb1496 0x2984270835f0bdd 0x67608983b8831f))))) (q (q (q (q (w 0x2d4419849f11e9 0x6be2bd80230052 0x1bc459b824f1a6d 0x25843ee844b0e42) (w 0x1c0c0798ce70d4a 0xebc1bd89170656 0x249c47a824108a2 0x32ea0e2c023115e)) (q (w 0x339c4b041d78896 0x90434e890f03ae 0x243a0ebc02311ea 0x4b40a9c87d02a6) (w 0x23d40eb898d151a 0x4b601181c50d4a 0x10e4655824111e9 0x17dc2fe898912c2))) (q (q (w 0x6bc2bd8023025a 0x10c014c029016a 0x76c0b540438046 0xc84138412d8252) (w 0x7161e48cc2835f 0x75e5258ae10dd1 0x94c3718d731755 0xfa450b41e59612)) (q (w 0x14fc1ac8431048a 0x15ac0f24227818e 0x3dc07a81a5061a 0x68c720880b044e) (w 0xb044c48985127e 0x34c4097808102d6 0x39444b08ca31066 0x160471c8ca30ace)))) (q (q (q (w 0x1e0c3e58c9f10fa 0x1c8439e89c509ba 0x1f6c3ec87d50dea 0x31c462b87dd0fa2) (w 0x236430480b50a82 0x38c49383af0d9e 0x1c442898912c2 0x34c471541e58046)) (q (w 0x20cc62b87dd0e42 0x26240f280f30226 0x23640038043110a 0x796011896101c6) (w 0x4d612880790269 0xa2a113c6990db1 0x18243ad8285026a 0xc746ca8690826b))) (q (q (w 0x10c42268135061a 0xf242ed82330262 0x1b2c305865f1b86 0x1bd43b68985127e) (w 0x1f6c3c187dd0e7a 0x216411386090d4a 0x38ac2c28e390d4e 0xfec0038043016a)) (q (w 0x8c4b088d903ca 0x249c52288f48263 0x8c45780b50086 0xa8c04787e0826b) (w 0x54a0f2c37f10a2 0x1a644c68a8d038a 0x79441986a50fa2 0x38c6b489890c06)))))) (q (q (q (q (q (w 0x4c43078243026a 0x10c05a802312c2 0x38e1238d348047 0x1a011c57b0045) (w 0x10e42ed857b0d4e 0x2d4021860d004a 0x1b9c3a640078046 0x961e18a3e8047)) (q (w 0x10e0fc82010fe5 0x2d647383c91199 0xaf2098c3cf0d6d 0x2d7a09ac9a30a12) (w 0x1a8c4bb411b8236 0x214c4b64153922a 0xcfa0f2c98b132e 0x2d5454d8ac50746))) (q (q (w 0x8c60038924844f 0x25fa121c37514a9 0x9361e6890d0d3a 0x2472128c30707f1) (w 0x94e49a888b0a62 0x22aa094c12913b5 0xb7c5e54259800e 0x1ec0f142718bba)) (q (w 0x138c00d846e83c7 0x165c32886b884f3 0x5640a8842c84ff 0x5ac013816682a3) (w 0x96c22986f082b3 0x15bc2be8394850b 0xaa61758360852b 0x742156c69b0f3d)))) (q (q (q (w 0xfe40d084b90b66 0xacc1de869b0aea 0x131c21682bf0572 0xeec3c741a1828a) (w 0x368435241a18342 0x100c3b487d50f1e 0x1e1421683c703da 0x368418e8c16857b)) (q (w 0x6e410483bd0fce 0xacc1cc81a103b2 0x21dc3c6842d057e 0x1e143d58399057a) (w 0x1a120d0c7c10f1a 0x1eec31942bd8a1a 0x2c6c1aa42c18e92 0x1c47942cd86f6))) (q (q (w 0xb4e0408bf0859f 0xae411787651125 0xb7e31a8dc285b7 0x2312172c69f0f55) (w 0x7b407e42e9800e 0xbf611785dc85e7 0xef20cec22f0339 0x684457857b0afa)) (q (w 0x2d240ce835906e6 0x15644498113164e 0x1eac15f822f0566 0x67600c8013003a) (w 0x17820d0c6bf168d 0x672159c22f0c6a 0x17ba0cec82105d2 0x12e212dc25b089e))))) (q (q (q (q (w 0x2a2a15fc5af0b66 0x2082174c22f0c2e 0x1eaa17fc19d05b6 0x672181c0070d36) (w 0x226a183c3fb12aa 0x313a16dc30705b6 0x38c46e58893075a 0xc1c44d822f05b6)) (q (w 0x8e011832485b7 0xb6c464859305c9 0xb6e00c801d0026 0x18bc17e806d0c45) (w 0x1a943ec87cb1c4e 0x226c28484730ce6 0x192c2fc88c5060e 0x4c00e82db0f9e))) (q (q (w 0x962036c8c90032 0xf3c35a42db8d36 0xb6c036878685cb 0x231400c801d0026) (w 0x21dc0f389fe80db 0x192c17f8589057e 0x4c00e869f0f9e 0x7f461442bf8032)) (q (w 0x1a943f387db0a1e 0x154c351815b16d6 0xbfc2fb8161057e 0x116c34f87cf0cda) (w 0x155c2c082b90ce6 0x1a6c464806d114e 0x7400980070f56 0x15d425c406d8032)))) (q (q (q (w 0x1b6462858100da 0x2314036857b115d 0xae635187c080db 0x1f3a15fc1570dc9) (w 0x2e043f142db8d3e 0x1f3c2fb86a485fb 0x275c3e743078d3e 0x1f444f083118d3e)) (q (w 0x1a6c3cf83c9060e 0xc862aa8d08860f 0x1e3a183c3070571 0x10b417e43238af6) (w 0x35dc19242fd80da 0x1cfc311874f04f6 0x2d3431782cb0bb6 0x1e2c2848d050cfe))) (q (q (w 0x10b425a87790ce6 0x192c03684a9095e 0x1f643e587db0f52 0xcb63e785f70d4a) (w 0xf441e783070aae 0xbf43ef86a30f82 0x12d425783210d3e 0x3422190c06d0952)) (q (w 0xc1c239832d0646 0xf3c25484b5095e 0x1a7c17e87df07a2 0xc1e03686a30f82) (w 0x10b424c861b0f0d 0x5a2191c06d085e 0x1c84191806b1726 0x1a9417687dd0f0a))))))) (q (q (q (q (q (q (w 0x47c2fb806d085a 0x1624036842f0aa6 0x12bc19083071b5a 0x1f0403684a9096a) (w 0x1f3c17e87df0d46 0x1c443e742fd8d3e 0x1a943e882fd0d3e 0xc4434f87cf0bee)) (q (w 0xb6e2fb82da85fb 0x1a943e889e105f9 0x1e3a156c2ad05b6 0xab45d482db800e) (w 0x1b425a84af0952 0x5ac345816c855b 0xdc4133829c85fb 0xc1e003883e853b))) (q (q (w 0x14fa188c1271571 0x26c3d543218222 0x2c9429f408f811e 0x804580432394fe) (w 0xc740f48406865b 0xcf650a87368673 0x37621a5c75306c9 0x5543cf434d863e)) (q (w 0x15c0ad435f829e 0x12541af80eb0d46 0x2cbc5d38c3713d2 0x155c46485790ae6) (w 0xd9634f807082b7 0x240a1b4c57b1365 0x18241b5c8e70482 0x1c546d3437592de)))) (q (q (q (w 0x15d42c08241174e 0x1a941ba89b31206 0x33dc60d816686eb 0xcc3cc437983e6) (w 0x1e7c23183788067 0x240c08c810710ce 0xcc0b0815b131a 0x1f743ed87210f52)) (q (w 0x3cc21c855706ea 0x2dfa019c7990082 0x222c49a828b1352 0x7640ed81f10e7a) (w 0x23241ba8e010fba 0xcc4b780810466 0xd44473886706ca 0x9041228119069e))) (q (q (w 0x2104481803301e6 0x15cc2bc827882b7 0x28ec0ad43518ba2 0xe061be890282b7) (w 0xd94561438d830a 0x2064285806b12de 0xe040c3439592de 0xe340ec821b072a)) (q (w 0x14fc0228b6d0862 0x2b3451f43818ab2 0xe6c1ce858f080a 0x1c44458867078e) (w 0x85448e82531342 0x2064351869f0412 0x171426a850b0a02 0x1db453087a90b96))))) (q (q (q (q (w 0xdd43ee87d10fb6 0x256c4d5818303b2 0x156429f804516da 0x56c1c0893512de) (w 0x1c61b4898d0066 0x154c277856d14f5 0x26c427b84450d22 0x2c742428481061a)) (q (w 0x1f6c39e87830516 0x8cc47383750fba 0x1764218832314fe 0x156429f804516da) (w 0x2634019815b12de 0x856038806b06d2 0x61440c81d90e11 0x10c410a82970142))) (q (q (w 0x156429f804516da 0x2634019815b12de 0xd94038806b06d2 0x2041b540718066) (w 0xdd43ee872102d6 0x79c08f803312de 0x14fc022835f1116 0x2634038884102b6)) (q (w 0xd14473421586d2 0x13ac24086910102 0x16244d88553088a 0x172c2e28ab109ee) (w 0x1614714886703e6 0x10c460088190aea 0x1a3461086d684a7 0x154a14bc6730d22)))) (q (q (q (w 0x17021c0c4eb09de 0x3721c6c47d1832 0xc2468a80b919de 0x15dc2b682b1066a) (w 0xa5c1c08a7b0ce2 0xe3427b85091362 0x1ea4600881904a6 0x16f41ba87db0f06)) (q (w 0x29fc038884112de 0xc8c1b285d90862 0x11410a869f0066 0x263206ec15b0a7e) (w 0x30ca06ec0dd06d2 0x14dc06e415b8102 0x94e3ed8374842b 0x5aa14bc6351365))) (q (q (w 0x176a184c06f009e 0x27d214bc215052e 0x7cc43385850b06 0x14243ed87a90b96) (w 0x85414b89b118ae 0x1c4420803312de 0x85606e8555131a 0x239c34f8d3f1341)) (q (w 0x26a45da86f5047a 0xdd40ea87dd077e 0x15dc5d385b3018e 0x222c40c89350b06) (w 0x79c0fe81ff10ce 0x210446481d903e6 0x3742aa898d00e2 0x186455889b0847b)))))) (q (q (q (q (q (w 0x1cf43d4815b11ce 0xdd42fa87dd0fb6 0x1a7c35189a1123a 0x2104019896f0466) (w 0x3742aa898d00e2 0x240a10ac23d042a 0x94a11ec35f048e 0x47c040816b0e3e)) (q (w 0x85411e888b03ce 0x15544c6803312de 0xdac038884101ba 0x23424b40339332) (w 0x26ca038c52d08ca 0xce019897f000e 0x38a206ec4bd0865 0xbe403442158b5e))) (q (q (w 0x8f60608a89039a 0x161a129c1e91995 0x5214bc4a70962 0x37d21afcb2f08b6) (w 0x130c5c143658d3e 0x2e0a1b4c56d09ca 0x2e0a1b5c5270a36 0x1f8a1bac5a50af2)) (q (w 0x23aa1c6c149027e 0x2ec445a43958416 0x51443743a384aa 0xee635188e8876b) (w 0x2e0a1dec7e50ba1 0xb3c48043c3832a 0xccc3eb8b4687ab 0xf5e0d18a2e8667)))) (q (q (q (w 0x253202ec69f00b9 0x381c48043d98c6e 0x1a7c6fa871507c7 0x38c21f2c8f700ba) (w 0xa6447543e98b32 0x1fc3fe80d90436 0x954119833d050e 0x23a413885dd05aa)) (q (w 0x1a8c677844500c2 0x23e41f28d150aa6 0x240c4f688cb0d3e 0x1564220838d0d36) (w 0x38a42b6843911e2 0x954316828884e3 0x1a8c08f88e902d2 0x11143c485530e56))) (q (q (w 0x285c24084d30a02 0x1f6c390873d0f06 0x23ec47686a50fba 0x10c434f88f907ca) (w 0xb5621c88f10102 0x15b416a857311e9 0x209471485691196 0x23a2138c53704e2)) (q (w 0x224c08f81511592 0x8cc4f785dc82a3 0xf9435188e902b6 0x1f7439e869f11f2) (w 0xf942ac88250d4a 0x232c21c88f10ce6 0x21bc0f381b285ab 0x16942d988f5067b))))) (q (q (q (q (w 0x154a1f7c3e50b12 0x1e0c240844502a2 0x1a943ee87db0dea 0x546040843107ca) (w 0x110434f88f907de 0x9c4465843911e2 0x9e42a943ef85aa 0x17745e58cfd09ca)) (q (w 0x20941c689ed0702 0x9c425882d507de 0x10e421f84410d3e 0xa4c1488d5c84e3) (w 0x1f8c4f785dd0d22 0x19cc1c0868709c6 0xe342ac855304e2 0x7e45e442798882))) (q (q (w 0x1a4442588eb061a 0x24044f78585019a 0x23a447a886f07a6 0x16242d285b309ca) (w 0xf8c1c082790d46 0x15641c6869b1206 0x9c613884410ce6 0x19243518a9511d1)) (q (w 0x1ff41a2851d0d22 0x27843c189031802 0x1a943e887db010a 0x10c42bd88f503fe) (w 0x9c421c88f1104a 0x1b8a042c3e50c32 0x42213cc07700de 0x7ac412886f0aba)))) (q (q (q (w 0xd943fe88bd03fa 0x144c28a851711ea 0x138c167836909ee 0x23dc22083208213) (w 0xb3c1b48553071a 0x22f20f5c55909c6 0x7ac412429183e6 0x15ec42588f50522)) (q (w 0x13dc084805d0b0a 0x171a02ece07059e 0x17448041098b32 0x7ae31c894c80bb) (w 0x16242cc83b50aa5 0x16bc2d98b828527 0xc860a787e285ab 0xcca1a2c3e5059d))) (q (q (w 0x1c5470343338d9a 0x1a7c49e4365859e 0x83c06282e286d3 0xd7c24942e38662) (w 0x15d42ab85810872 0xed602e82cf1126 0x1624149811d0aa5 0x17ac12a83b8823b)) (q (w 0x47435987e90f62 0x10e42c28495006a 0x232c1a283690f32 0xed430688f90c36) (w 0x116c1b2857b11ea 0xb3c502805d059e 0x79c2e4411d9c0e 0x155c08e42938b32)))))))) (q (q (q (q (q (w 0x293a08ec8f7059e 0x80c51981d50326 0x12140268458859f 0x81415f434588fa) (w 0x21406688ea857f 0x2ac447f89ef0c32 0x3362cc853a810b 0x2bd21b2c57b1201)) (q (w 0xf4c5d643698222 0x387c29f43b58b32 0xe361c681110ab2 0x9c21f7c3e50d49) (w 0x95449e88cb0c32 0x23e41f285ed0bd2 0x2802138c8f70d3e 0x23d4437850903c2))) (q (q (w 0xfc62c485a50b66 0x21bc0ea8cd50729 0x1fac35a83bf07a6 0x111427685e90f66) (w 0x23fc49e83f10aa6 0x1864465439591f2 0x17b413882550bb6 0x18d434f88f907ca)) (q (w 0x111415b88f71202 0x1a8c47483950aa6 0x23c42c2884b07c6 0x240c34f8901023a) (w 0x15641c683e50d36 0x21bc1e98a84823b 0x23a408e85890b66 0x240c1f283e30d46)))) (q (q (q (w 0x45c082411d8d36 0x29fc16a833c820b 0x16241f2811d104a 0x9c41ba88f484e3) (w 0x55419042718ada 0x7cc04288ca856f 0x23e4478884b02a2 0x10e422085851c0e)) (q (w 0x209447b89010d3e 0xfbc3ed87a9023a 0xd9429f827111ea 0x5462c08900810b) (w 0x11a4138c5771705 0x21bc16a81550aa6 0x5440428105019a 0x209435287db0f52))) (q (q (w 0x1e22190c3e5023a 0x23c446980770006 0x23b45c1835f09a2 0xcf60f9889311f6) (w 0x23a419e84b107c5 0x5b408f85530d46 0x3cc60887dd0e42 0x212c0f98bb3010a)) (q (w 0x1a943ed87a90642 0x474412815107ca 0xc8442581f315aa 0x209435287db0f52) (w 0x2e0a190c3e5023a 0xee219ec5a10b4a 0x304408e8825024e 0xf9441281db06cb))))) (q (w 0xea1bac11d01e6 0x1ac3fe836b018e 0x30440b481d903de 0x1c84079811d104a) (w 0xdae1f286a50fba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012062339038109700),(2,1491011),(3,2072663),(4,13909313446075121041416),(5,548888),(6,2435096330065307287556),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,262462633281657466569179332624),(18,21103644591356310488466182758950354988),(20,139103656796247),(21,8560262142083443753095),(25,17047003262),(29,7674566192526900969608),(31,7674732831760427630725),(33,702640713217089569),(37,11437373169105750794247),(46,1712308),(49,279808000370424893023302664236),(50,7969898772232432918537),(52,59847953106111429574983815),(54,1335409),(56,72846340961473637003698311),(65,13909308950172276285465),(66,118761685680276),(67,1062977070777974990),(69,6383334645262242160775),(71,7895967656007152246870),(75,53198971783196262018416773),(79,8855342471824217809008),(86,14093884491596093415511),(90,9371765736939972976680),(91,130302598054029),(94,76473450290563068531589279),(95,812120101642940573180854870041),(97,4422080338314117699579800034803847),(102,1585336894332592153),(103,3568500366793346693032449944603238202729480198),(104,539065762171427619481254119213453514293257),(106,207264452165664),(110,178126320082948),(113,129757741490309),(115,86441664369572614550757395),(116,8412530502476195242009),(118,111225344837124888237309997),(124,8449455562006065258644),(126,468410099535675424),(127,9408924975959052370079),(129,1080973873946370102),(130,98966583812230),(132,4685909887870237409311),(138,38387195238940657437827097),(141,125906430894213),(142,14429880473),(145,8301791526421677801502),(148,4685864824934183936020),(150,10330568511489306730504),(152,1720444882952609847),(153,1697904892637011999),(154,13577884560991651110985),(155,1013428127148531847),(156,212945636025492529259076435972),(166,11990775497364351410180),(168,1679540),(169,7181353014),(172,1261025489527685125),(173,732891939128613175295111102489),(174,53198824209243672341971077),(196,11806353092076256960529),(198,468426044131958809),(199,1022571721747150195295640870967),(205,534855084371945943980223701127),(206,12886237208),(208,1148557009375502524),(211,9482765956958927716392),(213,1585320401255981088),(214,1049465172316979241),(215,89464680084040120937947153),(216,262474118076930293647676858374),(217,57181114974240),(218,8301863583471933489288),(221,65289410679069454651039877),(224,1135017066924613713),(225,1585320400987095071),(226,15237582609869884022809),(227,828762947890700311),(230,345764107516461582118808967110381446242440),(235,8215069157966257656968425051930630),(241,10330361345906179227665),(242,1135039606376104008),(245,1085494519158833325),(253,257511174986999933356833144849),(266,8449613206687204286623),(275,5192893613642961807120188782674079),(276,170982581846078),(277,1585320400517603345),(278,1400689310483095607),(280,139102583783488),(282,8191327264457543114887),(283,139104396026057),(286,345764107516461581816024105375965100703879),(289,7121298996998146695318),(292,810742502202318980),(293,1026915284316102788),(294,7895593808853998157855),(296,9372022455321329352886),(297,11806208975237504294929),(299,14905541226988472623148),(300,16980295843),(301,108202919607636518232317959),(302,10847144907794660253702),(303,435580207154399965940830382033066233430045),(312,113263389343901),(313,1035927981531660455),(314,76169447894176891979350046),(315,8560320688878599217297),(316,14647043593583743614985),(319,14093884491595690663998),(320,3732381837958938151758736755228688),(321,76473450290564168848580770),(322,3837386685925652897799),(324,89471284018418509091504132),(326,1585336894333050960),(327,12987079847173117632585),(328,468427692929425433),(329,12987079838375883300889),(330,123707877187730),(331,138553499181212),(332,4685941425712683999273),(333,106391670943718207530532893),(334,55315034761450421757214855),(336,596747854320938922644857962632),(337,76473118411300978417803400),(340,1396149973036703791),(341,118210385412150),(342,80273342496881),(343,3910984495092619116572),(345,1139543212245418147),(347,968372886602702980),(348,968354193227153462),(350,7464738912278545694705177598435345),(351,549710363957796167558068674705),(352,4021867631414518071340),(353,102266259734690),(358,7121258459653295325332),(359,549698878498368492383027511438),(361,3837251552646520840214),(362,1004420928095289503),(364,5172571580286572660634116523557012),(365,80273342496855),(367,1139543212379906212),(368,77378373754333265327759505),(369,515044718680813029445344657553),(370,1720444884026351671),(371,2398346975798534316054),(372,132506520723619),(374,38387564205356124442271766),(375,12101681162681919782980),(377,3837359652233730818079),(378,3925366735148544090211014647609288722236047389),(379,7416419872881677353108),(382,693267278405315654609350492166),(383,1335320),(385,1148557002999382148),(387,10201260056),(388,10330505465492771381255),(392,84628386289094863456772113),(395,14610330271413866733609),(396,8043649714781443809426),(400,972895729092649057),(401,1049457473856250004),(404,277330607695589446404865884176),(405,869296994543542434),(406,11806353092076122742801),(409,9335137994714264248482),(412,11806208974137992667153),(414,1013432526134935732),(415,1085473625552068770),(418,6653437518339196800118881595760708),(421,31434100636496944452255752),(422,89464680079549715785760804),(424,633894821650777292973150888096),(431,8043748802220925706402),(434,64986404100544809092194324),(436,118757524578437),(437,4564081967666154838256175552897046),(442,968372885930631197),(443,15237582618668124790857),(444,479164099986066677973464834649012591337492),(448,1076479072627450006),(455,1878035133500973082),(459,11806488200064071442464),(463,139652406165558),(464,2891880),(465,4685981958108659130390),(466,57181114974288),(473,125907571515540),(474,572010482681249823),(475,77075699505508196780597405),(476,14429880374),(478,633902377437149884405962490016),(481,7600977391659036942491),(490,1753268),(491,10537345173),(492,1085494519158907076),(493,869299743725289634),(495,1148524020670759074),(498,14429880425),(500,4685981954811332132895),(502,860288145685758111),(506,508942496047636512),(507,864796144030818462),(516,11843278096073809494024),(520,1035941177416278159),(522,1720444884026400827),(523,55616491349509745386070151),(531,80273342496835),(533,262474119257666047147497807878),(534,887298196832829572),(535,896305396087570564),(537,178125984538628),(542,1044961021121699973),(545,1026932878649892996),(552,1031430430090764457),(565,596759340149382546285063635079),(566,1080990365681262694),(575,7969961827575354613895),(579,11806208965891655467037),(580,100617461989529),(584,77380144655278989490167977),(592,11806353092076257116189),(596,923326993851793540),(599,932334193106534532),(602,986377388634980484),(603,9298064320797154025604),(612,108313439338637),(619,1612345848116158543),(620,871608923411475773052359835680),(665,1139511323186667673),(678,103367843486942513972305945),(693,1891581668591591450),(710,4416048466056957611287766147088211074752135209),(730,77077913200372033191690400),(760,968373436022988947),(789,17114824758),(790,10920940888539839766533),(793,200118431744044),(802,138554573168781),(803,1135037413527748780),(807,10330361346456203501573),(812,13503584177088541343790),(820,77077544409610695080321183),(823,10920940892388331790341),(826,596749970605233053198351302801),(829,4058752127205888040982),(830,3375208),(835,8191327264457945718919),(856,123625283020393905364606980),(861,1135008823070081048),(878,1751936540138848260),(879,11437553313091718209561),(880,1769950938648330244),(881,1787965337157812228),(883,1751958533056086060),(884,1823994134176776196),(885,1842008532686258180),(886,3514711),(890,3547447),(892,1540287703248461831),(898,118207969411100),(902,3547409),(903,3252501),(904,1860056472676524126),(905,4899495977),(906,1085493418707771593),(909,2892057),(910,2693517402826260946976),(911,3514649),(912,3547417),(914,4219253766397522424581977686638737),(915,3547423),(919,11806488200064876675101),(920,3252519),(921,274853518764904977228000968708),(922,3350823),(924,3449129),(926,3547433),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(931,1819512527466643500),(933,14942340130748496445506),(941,11806488200064943972400),(942,3252549),(943,139654956302364),(944,65289669037080275546341511),(950,3547457),(953,3318085),(954,10330613552982870097937),(956,80273342496875),(959,7416419872882147139732),(960,72846340934460285912645768),(961,3514697),(962,756685010740740136),(963,125354124558468),(964,14610298737421724516418),(965,900800198816596040),(966,864771401797632064),(967,138548264091780),(970,1396149973036556313),(972,125908511432852),(975,1143994578694602878),(976,1080944183911415920),(980,3514721),(981,963850593599782998),(983,31435871654534059164729352),(986,3837386676580274069542),(992,819735405523927094),(995,314470926191642825358326612016),(997,3481969),(998,77379554463065167451390111),(999,1035908187637710950),(1002,3449209),(1007,684627416702812184),(1008,1008886589873487968),(1009,98965845491844),(1010,1153061706366836926),(1025,70126220906302428560302276),(1045,1148557008569901229),(1064,1031423831812808851),(1065,1085493419378811016),(1072,1139543212245459140),(1076,4685909891719199383577),(1083,711649014467035166),(1090,1157564208629153856),(1096,125907571515539),(1100,12987079838376353341465),(1103,8412544059460069523593),(1104,65289410679057909309161607),(1105,1396163717603188767),(1110,77380144799411771630887057),(1112,9408924951217557463185),(1116,7969898764534845603987),(1117,238048428613654),(1118,57181114859552),(1121,100616589090889),(1123,9408979020801700700329),(1129,1585320400316342304),(1143,69824827285535),(1156,1031425481885687956),(1168,756688860038086696),(1175,9297848146915528572982),(1184,126459139391593),(1186,131956697792617),(1187,7969880750134456926341),(1189,110513066549381),(1190,1085497268072390852),(1194,508960089106292761),(1198,7047444454062500708488),(1234,4219219100147745516543516301467790),(1236,869299742987010207),(1238,77378373727307818400473245),(1242,11806208974138932191261),(1245,6936804533563372576901),(1246,1720444882952577055),(1247,564565947324812474808181899412),(1249,106115020071065),(1250,3383639),(1252,255044061059611549399232200712),(1253,31133308234815862091358230),(1254,3383607),(1255,38385424085766964454301704),(1256,154485544902678),(1257,2287643980713353723924),(1258,1400689309610598431),(1259,1720444884228038718),(1260,65289410566464070132859025),(1263,103366442524805),(1264,3383679),(1265,689133764974657566),(1268,1013428127551529110),(1269,118760746164357),(1272,1134995623226376222),(1274,9298240004618901356740),(1278,188572754493472),(1282,14429880446),(1283,1697926886091186270),(1284,64987179143083960426365063),(1285,111225344864159681416273961),(1286,1139543212447015108),(1287,72846082459332233862955144),(1292,1445708813008764960),(1298,55616823417926319323906193),(1301,2629943),(1302,57429843203460139597349006),(1306,92369245610024),(1310,131951664210032),(1311,262470492037476332793191841836),(1312,103366442524819),(1313,981897982156013608),(1316,1085494517682479270),(1317,14942159953224739758086),(1321,139100570427549),(1324,1031424932129874068),(1326,2629736),(1328,3383655),(1331,77380661308242536426627225),(1332,7969930299079226695813),(1334,1860038328989442073),(1336,3579091736498750619670),(1337,7969862734086948462728),(1338,968358042658701342),(1343,14497194132),(1349,127558718398628),(1351,13577312605488242360365),(1352,11806488217657465503775),(1354,1720444884026400823),(1355,2109625643747786017824911181217800),(1356,572008833883758630),(1358,1139514621721690274),(1360,1139538264443166921),(1361,11806488200064608370720),(1362,101167217672253),(1363,5152281742740121736583994464714894),(1364,423386197419933718),(1365,846777897163399315),(1367,126457260343401),(1368,1585329197751541792),(1372,10330613552982870114321),(1373,72846488539946319787458735),(1381,101167217877140),(1382,13208337187765825708079),(1384,864776896871931929),(1385,391851654179504150),(1386,193529012559904),(1387,7895855029175781105673),(1388,10330424401798990340103),(1389,12618036865012607426579),(1391,819741999438700567),(1393,14905446628856040898589),(1394,10330505466592283009046),(1395,1265541734411264025),(1398,716158662482231443),(1399,87421711728787),(1400,8855139752659871146012),(1401,57180913590294),(1404,8191075032088595030158),(1405,1396151622304055327),(1406,633883637795502616463772221585),(1407,1396149423549374502),(1411,1720444882482896927),(1413,5756068777312087449624),(1414,869296994543485073),(1416,38387564205347329960124424),(1417,1720444884228038750),(1418,4685968447862754230310),(1419,123709488136340),(1421,869298644079460514),(1422,99136086640987943144554504),(1424,7969822201690503454853),(1427,101167217803417),(1429,77380144799408473029337248),(1430,103366442524825),(1432,1135030815786934473),(1433,1013429776952729733),(1435,10330568524683177787400),(1436,1031427681110368425),(1437,207264250781718),(1440,126457259827241),(1441,8301863583471933505684),(1442,8301904129062719373460),(1443,1153060609002873020),(1444,118760410620057),(1445,5213094309532466471032427897823368),(1448,16912465974),(1452,67102393539577835217404049),(1453,1148557009375109293),(1454,9298023808193663434908),(1456,111225861386506744800010288),(1460,8855121781692070961176),(1462,9371914347487110922366),(1463,1135039057156775977),(1465,1134994527540666500),(1466,6004063715513162776193889242218504),(1468,131954818482281),(1469,1135007172259405847),(1472,118210654806169),(1473,119860593524916),(1475,1540287703248609302),(1477,7969961827575153287318),(1478,108203546837467972772487209),(1479,1720444883154198590),(1480,123314603042287727034376258),(1482,210015244132399),(1483,1720444882952527919),(1486,1396163716931985415),(1487,11806425149670160670752),(1489,1585329197751574560),(1490,207262103035942),(1492,981902380337037398),(1494,572010485298741280),(1495,1396149973036507155),(1497,1585336894333083680),(1499,869298094457921700),(1501,139102582915100),(1502,84628386433217748785111057),(1503,1585336894332600351),(1506,1396163716931960851),(1507,103366442524829),(1511,77380661164111953040498845),(1512,1396185707433091110),(1513,869298094457921684),(1515,106115557138460),(1516,1139516820879220884),(1517,2302056),(1518,1697874653382623240),(1519,57178295943190),(1520,1153060608667033781),(1521,1139516820879220900),(1527,141295700803648),(1528,468391955110477832),(1530,2433128),(1531,468396903785332744),(1532,99135754491495030974652441),(1534,2435096331165020241924),(1535,108312969494662),(1536,99135754568056224505602065),(1538,77380587534761645697310888),(1539,118210990350469),(1543,1135006621900095622),(1544,468391955110477844),(1545,125908578541716),(1546,106115557138606),(1547,468410099401359392),(1551,1720444883154100286),(1553,9298167939327409225876),(1557,72845418376549429549342860),(1558,106115154485405),(1560,138553096519884),(1562,277332120402588641210264829996),(1564,77380144655278989489987729),(1565,1026939475719258244),(1566,1026939475719528595),(1567,1144052854421200991),(1568,65289927187903518518485139),(1569,1396185707835744278),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,4219246329085289787507094672441476),(1577,1080983771162443888),(1578,176475777458198),(1579,25233858633),(1580,70125925758396699048984712),(1581,1085493417432490153),(1582,118760410620051),(1584,7895918079571503816727),(1585,1396151622303997977),(1588,11806208974138261053457),(1589,3088737),(1590,905331838540906661),(1591,12986944728737324933137),(1594,77379554463060768935108761),(1595,1697910392141512736),(1599,106115020169369),(1600,1144031963700273247),(1601,1148522919883980959),(1602,7969822190145161560199),(1604,8412544059460069523588),(1605,1085495068914524333),(1609,549711269803552101045015560334),(1612,1139543212245196964),(1614,1040457421158785193),(1616,1540278906014588953),(1617,106115490029721),(1618,981897982155882520),(1620,9445881516149314142367),(1625,139100905013276),(1626,99516138307731),(1628,131956831232073),(1629,468422194700410905),(1630,1697904892972556313),(1632,711654512695975969),(1633,1860034479021023257),(1635,2398355985748178763798),(1637,11806208975237504303121),(1639,1540300898059345942),(1640,1139543212447015076),(1641,1396185707164459033),(1644,8191327264457945768071),(1645,10330505461644010897425),(1650,1031427681043259561),(1653,125907571744937),(1654,7969894260935218241683),(1655,999917878961578119),(1661,100617462030469),(1664,178283314408939000453610389508),(1665,1319590975911280644),(1667,4058752127205888016406),(1670,1000352269719158940293994381341),(1672,1585320401457127453),(1674,67103352950438944727810182),(1677,1139538264442970285),(1680,3448936),(1683,495453140528062505),(1685,13503521126143398363185),(1686,1031424932129742981),(1687,1860034478551121945),(1688,84628017435285879810891796),(1689,69217054412140212074381445),(1692,69218419633349396719222920),(1698,1720444884227702831),(1699,10920936392637465042952),(1700,141303419248704),(1704,68010047175525681025196180),(1707,10330568524683647590420),(1711,1135000025098764425),(1716,1139543212245295273),(1719,1860043277261791305),(1722,1135007722082852996),(1723,1585329197751148561),(1724,8560226109437797523465),(1727,170437120548902),(1728,11806353092076257017881),(1733,99135754568056224505733137),(1734,9408979014204631015586),(1735,13577375657532561612848),(1736,9445881516149314019487),(1737,72845197011121893276901521),(1741,77380661380295180246335647),(1742,15237582615368918556697),(1759,77380144848956864553672879),(1762,62569327476838052316414088),(1763,500914421684396838920432223179100360376361),(1764,911162256478245234053829091376),(1768,1396220894757969961),(1769,314470926228392185669124931588),(1770,111225344864159680141066285),(1780,131952670482535),(1785,126459139653737),(1787,131956832010345),(1789,139102046715944),(1791,468391955110461448),(1792,328785314934104084),(1797,16979877916),(1799,1540300897656692758),(1801,68009715161141307633746065),(1802,127008962584740),(1804,860289795288826018),(1806,1000352270494138392211066683424),(1808,10367642179909596930073),(1811,13577312605488510795849),(1812,125908712800453),(1814,3837359652233730818073),(1815,213310356627460),(1816,508960090515644448),(1818,1697926882869567510),(1819,163424709428498567262059511812),(1821,1697904892435685401),(1823,596749970605233053198149886094),(1824,10330505459994743455761),(1825,1139516820744904867),(1830,31435871731111196889522201),(1831,3800421132487614603289),(1832,139103254085660),(1833,77380144799408472492081311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696278 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f43fe82110075 0xee27684e300d6 0x5b40ec8af91925 0x27a427688f10076) (w 0x1c841b5811f0aa6 0xdd443786a50fba 0x3cc1f2811d104a 0xcf40428b830346)) (q (w 0x15cc0a8832111ea 0x212a01dc32111ea 0xc8447a803b0afa 0x2161e48e2c8077) (w 0x1dc0a8c0030771 0x5b42e48c470643 0x23b40f98c1111a6 0x1c842ab88f111f6))) (q (q (w 0x1a943ed87a90fba 0x23d408e882507ca 0x11a19ec03b0aaa 0x2c408287e30476) (w 0xafc0ab8aef0116 0x17406d41059126 0x1ac2bb8b83018e 0x23c403e87fd040a)) (q (w 0x1ea4149886f0aae 0x20941f286a50fb6 0xec2aa88f5023a 0x73a0abc33d1096) (w 0x81406381b7836e 0x1f43fe80af056e 0x209401d855711e2 0x21bc0ab8271023a)))) (q (q (q (w 0x1a943ed87a90526 0x23d408e882507ca 0xcf4425803b0aaa 0x2c404b87e280fb) (w 0x7540c889a90116 0x15dc5c180c7039e 0x47c47587fd0682 0x5a40ec81ff03fa)) (q (w 0x1c84449807d02da 0x1ea4149886f0fba 0x20941f286a50fb6 0xec2aa88f5023a) (w 0x75203ec33d1096 0x2e0c12a80c71afe 0x23a434f857711f2 0x1ff40ec811f0d46))) (q (q (w 0x2043ba8e0102d2 0xcf4425807d1196 0x474412829310de 0x1c8437a855711e2) (w 0x1a943ed87a90fba 0xec1f2855511ea 0x26a40588c2a80fb 0x13d40c98251067e)) (q (w 0x15442a781cf03aa 0x22e06382050d46 0x9c401d86af1126 0x1ff428488ff09ee) (w 0x155447a807d0a16 0x25e01d855711e2 0x30440b683210f11 0x25c42581f31766))))) (q (q (q (q (w 0x47441288fb11da 0x1f6c3d487dd0e42 0x13e428083e50d4a 0x23c42aa88f500fa) (w 0xd9203ec03b0aae 0x209403e886f03ce 0x155447a83e5023a 0x154401d407d8076)) (q (w 0x55e71a86a4812f 0x38da11dc1fd19b5 0xf0a128c367175e 0xa4e0ea81d1018e) (w 0x6f40e4805d01bd 0x26a458680b10762 0x21bc425829307ba 0x7fc0f381f311d6))) (q (q (w 0x41202ec89303b2 0xefc5d788e90a6e 0x2b9446586f50526 0x23b4006884b00d6) (w 0x1740ac816b00de 0x155c478823b0ffa 0x1f7439080f3012e 0xf942aa88f50d4a)) (q (w 0x1f408e88250076 0x414066886e820b 0x23d435287db0f52 0x209401d83e50aaa) (w 0xf340734105823a 0x86443788eb0b32 0x212c0068105040a 0x1bc0ac872711da)))) (q (q (q (w 0x8ec3fe805d02d6 0x1f7439080f3012e 0x155447a807d0d4a 0xec2ab88f107ca) (w 0x1712073c11d104a 0x234c3718105988e 0x5ac03780e701ea 0x8ec3fe805d02b2)) (q (w 0x47441288fb11da 0x1c84079855711e2 0x1a943ed87a90fba 0xf942aa88f500fa) (w 0x311a02ec0970076 0x234c47d88ed02a2 0x474412805d02c6 0x1f435287db0f52))) (q (q (w 0x23c41f2855511ea 0x23d2073c03b0aae 0x39c01d85550b8a 0x209402e816301ee) (w 0x1a943ed87a9023a 0xbf2073c3e500fa 0x142c600848300a2 0xefc5c7878882a3)) (q (w 0x1c3c102829309f2 0x14407d886f0906 0x23ec4768001024a 0x642580e502ca) (w 0x49c437808b04e1 0x13dc47f86a311d2 0x417e8485163a 0x39c42581510ffa)))))) (q (q (q (q (q (w 0x1740b2816311a6 0x27843c187a9012e 0x1f743e887db0e42 0x224c476807d0d4a) (w 0x23c4357811d104a 0x155447a83e50aae 0x160c42540018076 0x120203ec00100bb)) (q (w 0x1bc0b580510866 0x3dc082875d0dc6 0x1ea403e81f301ea 0x1f743ed87210f06) (w 0x209447d88ed0d4a 0xf942ab88f1023a 0x12ec01d855511ea 0x37fc41240518002))) (q (q (w 0x311c13c83e5023a 0x47441288fb11da 0x155447a855711e2 0x1be00084bb0076) (w 0x171403ec3e50741 0x155447a81f300de 0x14408e88250076 0x304409083b880df)) (q (w 0x47441281f300de 0xec2aa88f507ca 0x6000805d00a2 0x23d403e80cd1049) (w 0x14608e803b0aaa 0x20942e281f300b9 0xec2aa88f5023a 0x21bc16a807d0b12)))) (q (q (q (w 0x6502800100a2 0xee35288bb0fb9 0x3862028c3c90311 0x1a9202ec39105ae) (w 0x7944d7406f8c12 0xf341e38b5080fb 0x228c5838b508117 0x25e3b389cd13c2)) (q (w 0xc7c04b808b0809 0x39e00389af11ca 0x230207dc10706b1 0x2314117806d05be) (w 0x49615687a0823b 0x204304800900dd 0x1b603688c08013 0x23920a8c007135d))) (q (q (w 0xc1c4184163800e 0x8ee0b188d6845f 0xf6c58d8245176d 0x40408884ae84e3) (w 0x15cc2bc8a428203 0x7ae21c81ea8223 0xa4e25384ab0b71 0x1b20a0c141082d)) (q (w 0xba403642ad8566 0xade6f4846c8567 0x90a014c5e50051 0x159463a424387c2) (w 0x8461088e12857f 0xb82141ce430505 0x184403842d587c2 0x9c61f0827080e3))))) (q (q (q (q (w 0xb0216bc6cd168d 0x45c69942c18c4e 0x2fe30080be822f 0x89a170c6291869) (w 0x18040ad42278da2 0x7ee18e81fa82b7 0x1632154c3d10551 0x7e417a42e98c0e)) (q (w 0x25b42fe899e85eb 0x239430289ae85fb 0x26bc2fb899e860f 0xcf60e289b28643) (w 0x49219fc43707b1 0x18244724341802a 0xac45ae436592da 0xdd63628a6686d7))) (q (q (w 0x4600880170155 0x5e2b9831906b1 0x332a055c38b06c5 0x130c3e6431983ea) (w 0xe46160867e871b 0x1202014c02910c9 0x30c206ec48301ba 0x74465485790ade)) (q (w 0x7462d6820d0d8a 0x2d821caccef1a29 0x110458b43a18bf6 0x265a1dcc9970763) (w 0x27ac3c743c38f32 0x23921ecc43918ba 0x1274190861b1c9a 0x10e42af85e510a6)))) (q (q (q (w 0x24021edc5731662 0x157c1ed805b07b2 0x16e4cb844512fa 0x186c472825517bd) (w 0x15cc59884930bea 0x157c02d89970872 0xa7a02dc97d025e 0x33ac47243d98656)) (q (w 0x265c4808bdf04aa 0x90422883d887b7 0x90448043d986f6 0xa844d743dd932e) (w 0x25b447286810482 0x2b6c12a85e7132e 0x15243ec87cb118a 0x93c09787d1138a))) (q (q (w 0x1a943ee86f5178a 0xf8e34c899e8543 0x341db82bb0542 0xe74168890110ca) (w 0x24cc4628957058a 0x1d1c52582ae8543 0x255c4d383fd0542 0xf1c44483c1078a)) (q (w 0xf6c4b642a19266 0x2f1413e825d15b6 0x1d1c3a186e90e62 0xa8420383c1078a) (w 0x1f444e286f50096 0x1c840ac816b00d6 0xec60881571366 0x1db44d38957025e))))))) (q (q (q (q (q (q (w 0x24cc0ff86a50fba 0x364c56d896c84fb 0x1a641db8205133e 0x231407a88651202) (w 0x1b8c0688d00840b 0x239440b89af040a 0xb1418a8c690636 0x12c150840704fa)) (q (w 0x22240b5815900d6 0x1bd439089c50f52 0x1f443ed83c70eda 0xec60889b30fba) (w 0x24cc0ff81570d4a 0x12e0978957134e 0x265a068cced1abd 0x8165938901048e))) (q (q (w 0x1e3c0c9813b01e1 0x231406280c10586 0xd62060c0b10216 0x13940ea82cf00ba) (w 0x42e10488c51862 0x6540de805d1459 0x6041c184c30216 0x3641ae83fb118a)) (q (w 0x434444820901b6 0x160c2bb8c3081b3 0x12da06dc889018e 0x4f4497409d813a) (w 0x43648489968217 0xdac161413b86fe 0x3c45208acb0726 0x267c33089ae832b)))) (q (q (q (w 0x246c5bd89cb1c62 0x1541b6896d0616 0x22242ca80590122 0x1e3c44880a880ab) (w 0x3054209840b00aa 0x239444f83550236 0x7640c38b451316 0x1560c2820b0436)) (q (w 0x9b42f980610615 0x38c44d7846b0c16 0x104c2058a97133e 0x1e3c1aa8c89182a) (w 0x5ec0ec83650a82 0x86c40b807f0382 0x1542b1896d11ca 0x262c10588890b2a))) (q (q (w 0x2dc2f0426d968a 0x265c2208247008e 0x4ec02a821b02f6 0x2de2b7819e808f) (w 0x9b40788a410726 0x11e09d820b008e 0x1f720bdcc770d49 0x2ec62b80d70e1a)) (q (w 0x16d40ea89af16de 0x164c44489b307d6 0x23140bd85890b2a 0x205c0e081f7102e) (w 0x1ac1b2896d11ca 0x67e26680de82f7 0x1df424184f71c7e 0xdb422583011ade))))) (q (q (q (q (w 0x9c42c986d3133e 0x2d4416a869d0d42 0xd944b688c51236 0x3054198889f00d6) (w 0x22404a878f1482 0x158c023818102f6 0x4ec5a2898b00aa 0xa4c0ea426d90ca)) (q (w 0x222417189a9018a 0x26bc2da89b311de 0x150446284f70a12 0x2d6213ecc151316) (w 0x16242ca88891352 0x3054136827d074a 0x2243c78a411596 0x11c0c0817b012a))) (q (q (w 0x1542b1896d06ca 0x21944628b451316 0x304c4cb40478276 0x29c202ac04702e6) (w 0x22242ca80550382 0x87c10d820b1316 0x156023811f03b2 0x38c427b8abb135d)) (q (w 0x5ce19881e1074a 0x38a428d80c901bd 0x27244cf40c98ae6 0x3244c5859502e6) (w 0xc8c21884c90bb2 0x1e3c0548c5d0662 0x219444f83571642 0xd94023811f11ca)))) (q (q (q (w 0x3054642896d0276 0x62c0358ca30756 0x2c845b940c980aa 0x11c064888902e7) (w 0x46c4cb40c980aa 0x42e085891a82f7 0x16d4136c8ef1365 0x7840858e31135e)) (q (w 0x5ec5b988890b2a 0x25b406485611316 0x1540238865118a 0x6ec642878e8193) (w 0x32413ec5631172 0x3f202ac13b00aa 0xe6444483c703be 0x6145968b730216))) (q (q (w 0x32609d836510ca 0x1e3c04481c11179 0x4ec0ca81f906ca 0xa4e49988c510ca) (w 0x205c0e082011179 0x22c17942a186ca 0x3c41cc81911112 0xa84044878f1556)) (q (w 0x22e149893306ca 0x22c6af8851132d 0x254044878e8117 0x93c5248c308113) (w 0x7cc4328aa90aee 0x164c6ce871902d6 0x262c34c812f1366 0x1e642af891b12fa)))))) (q (q (q (q (q (w 0x9240838c130d42 0x385403580990f1e 0x10e4038833f03d6 0x267c1838365132e) (w 0x1532038c8e50bfe 0x1a644d9859313fa 0x246c2bb886503e6 0x26ca04cc4450d42)) (q (w 0x26461841eb8d32 0x125c2ab845d12fa 0xcfc038849d03ca 0x18244cb85f50872) (w 0xd9429685ff133e 0x9dc41f88e5060e 0x265c18385f50a5a 0x104609407186ca))) (q (q (w 0x27424c84650f1e 0x10e470a85631122 0x1c646ce81ea8083 0x262c350891b177a) (w 0x20fc03888170a56 0x23942ff899f0082 0x17d4183899706ca 0x23942ff83e283cb)) (q (w 0x26cc7108bbc8493 0x20fc03888170492 0x267c350891b0082 0x265c1b288e50bfe) (w 0x200c61840718bea 0x1c44c585730abe 0x17d421c833f03ca 0x267c1b28997060e)))) (q (q (q (w 0x25f2038c8e50bfe 0x267c03881e58d3e 0xd2a038c8e50bfe 0x1454127849700d6) (w 0x367433e42499492 0x92461885731316 0xcfc119883f025e 0x25f470a84390082)) (q (w 0x26cc350891b0d3e 0x92603888e50d32 0x30c42b980991315 0x25f4020833f107e) (w 0x106124846108ba 0x2662ed84cb13e9 0x3042020c0410872 0x30545db424983ce))) (q (q (w 0x52409f878e84ef 0xaee03886a48527 0x4ce03881330d49 0x25f409d8b731112) (w 0x1a42167c10b0526 0x30c42eb89b30cc6 0x15cc1ac85d911de 0x22461e8c5d0af2)) (q (w 0x87429781830146 0x10141cc8817061a 0x25c07389b50632 0x1aec47283c703be) (w 0xb561be893302c2 0x65c33a83f90421 0x15cc07885791862 0xdcc297808906ea))))) (q (q (q (q (w 0x65e106818306fa 0xefc1e481d11365 0x274448899683a3 0x2ec06b850d12da) (w 0xf244d985ad03aa 0x1da40fa8319077e 0x26bc18f8d210e16 0x60c035837d1266)) (q (w 0x1c40898561041a 0x58435d837f11ca 0x35e2be88648177 0x9141ac40bb8176) (w 0x1b542008c830732 0x16ac10885d1077e 0x3c40cc8e290a36 0x27640448c3d18ba))) (q (q (w 0x34843b480bb102e 0x24cc46289af063e 0xdfc03888e506fa 0x44c2b0820d0306) (w 0x15842be81968177 0xc6406b41978226 0x65c40b8d210ed2 0x24cc0b086bb03a2)) (q (w 0xdfc03888e506fa 0x26cc32e80fe81af 0x219418c83bf0792 0xc746a3899f0afa) (w 0x24cc0b086bb00fe 0x1cf43b688e506fa 0x1c44b686a50fba 0x310c4d940ff86fe)))) (q (q (q (w 0x3fc40b852f06ea 0x47c35287dd0dea 0x1aec1be893301ae 0x15841bf807102c2) (w 0xafc3448a0e81af 0x29a4618878109da 0x5d406b85790876 0x14bc0cb857316e6)) (q (w 0x297418c40ff8ac2 0x15f44d988650792 0x35c2b0852b06ea 0x58435d80ff102e) (w 0x1c4472837d1266 0xaf44cb40d786fe 0x1f743ed873d0f06 0x26bc69086a50f92))) (q (q (w 0x2dcc2b089ea81ff 0x14fa0bac0d70176 0x30c459980c7007e 0x3fc40b85790ae6) (w 0x2ec5b9817512da 0x1c4472820d01ae 0xfe2b0811306fe 0xd2205dc2cf05a9)) (q (w 0x191c34980d785f6 0x1af41fb853f0882 0x1b142d48663115a 0x1464444856104da) (w 0x1a542e9864681ff 0xfdc29f80d70d26 0x16a433188ad0d7a 0x35e28c85610d8a)))))))) (q (q (q (q (q (q (q (w 0x44c07380ff0175 0x15cc2bc8c310ac2 0xdfc0b086bb06e6 0x24cc01f888903be) (w 0x262c2be886506fa 0x3fe12a87b48177 0x11142a983b90525 0x16940bac99f01fe)) (q (w 0xf1c05d897d0d3e 0x24cc47280711112 0x1aec1be837f007e 0x30c42b0811302c2) (w 0xfe4c585730af2 0x39c05dc69b12f9 0x30c4089835d01ae 0x6fc49985730af2))) (q (q (w 0x24cc43281df0c56 0x61206bc98b0afa 0x1584089820d02e6 0xef2073c03f1316) (w 0x35c10f86c905b2 0x158408988c50b52 0x262c2b985791862 0x35e0738889007e)) (q (w 0x25f402a80c91265 0x61413e8b210526 0x262c2be85610226 0x5d448d40c9807e) (w 0x25c4be86a30d3e 0x24cc40b83cd04a6 0x32410f821d0b9a 0x239403880d71366)))) (q (q (q (w 0x22244c585610226 0x1a6c4d9409781ce 0xfc08680968193 0x3440c5403f8226) (w 0x25e089837f0efe 0x152068c3c705e5 0x34406bc9331386 0x2dcc4be888900e2)) (q (w 0x2c841cc82930216 0xfc0898185165a 0x1a6c61f40e7812e 0x4cc4be810b8b8a) (w 0x58435d81bf03da 0x239403787db0f52 0xfc1be8933012e 0x11044cb417381ce))) (q (q (w 0x44c5b9853f02eb 0x65e4b681731112 0x3c40cc81911845 0x205c0e0822a837f) (w 0x65c0c181bf0112 0x1f6c3d481731112 0x16f4089896d00de 0xfc1be893311ca)) (q (w 0x2720b9c09701ce 0x16f40898183037e 0x2dca0cbc173007e 0x65e0b981971296) (w 0x222409983c312f9 0xdf44998173032e 0x58404b80e70d76 0x44c1e140978226))))) (q (q (q (q (w 0xbdc45c809c81cf 0x25f204ec113030e 0xdf4499813301ce 0x58404e86bb06fe) (w 0x1f6c3d4810a81cf 0x24cc099806f12fa 0x25c0ec803f06fa 0x239444480e712da)) (q (w 0x2240c488168217 0xe643ee8a410eda 0xfc1b280d10d4a 0x6520b9c3c711ca) (w 0x5ca0caca410372 0x42c0c3888901ce 0x15b467741738226 0x2e0401c8c230152))) (q (q (w 0x86c10b804712fa 0x61c04b803f0b7a 0x5cc49940478226 0x2224073810b008e) (w 0x33b46af81868153 0x2a5a085c11306fe 0x267c0e0897d1186 0x1a8404486a3187e)) (q (w 0x11c03581950d3a 0x2a448d86bb030e 0x2314073896d0216 0x76401f811302c2) (w 0x14fa023c889012e 0x4f40a38b2717fe 0x11c0b881131236 0x2a942014089812e)))) (q (q (q (w 0xf1c08f811318aa 0x5c444481d91266 0x2260448097008e 0x25f45c081750525) (w 0x44c0448a7300aa 0x25c023816f02e2 0x5c41028b72808f 0x28fa02ac097008e)) (q (w 0x141c27f80898356 0x1ea40c483c5117a 0xe6c3ee87db0eda 0x1c460b86a5073a) (w 0x76401f8957134e 0x4ec472831d10ca 0x82c49982030226 0x25c0238209102e))) (q (q (w 0x2741b4808a8153 0x58405486bb030e 0x11c105803f0226 0xe52054c055012e) (w 0xa5c02a8187013a 0xfc2de8c230ada 0x25c02382030226 0x3fa04ec0a912fa)) (q (w 0x2741bf88e500e2 0x246c222899f0792 0x15b435185530d3e 0x25f434d8c231366) (w 0x82c49980550152 0x44c04b80470406 0x222023c03f0b7a 0xe6c45e830f09f2)))))) (q (q (q (q (q (w 0x128424388d3080a 0x1ea43ee876d03f2 0x36202ac06f0fb6 0x3040db408981b6) (w 0x1544328089015e 0x255c4d38189102e 0x1c40be817f02f2 0x1aec49981331112)) (q (w 0x1db42ac897d02c2 0xfc1be806f0fba 0xdfc472856312da 0xc546a34097808e) (w 0x1ef4370873f00f2 0x1af436d86730cb2 0x35bc5e2864909be 0x112c12a86f9031e))) (q (q (w 0xf044d98699133e 0x25c1df83c9078a 0x25f42de8957134e 0x24cc0b086bb0ab2) (w 0x1f7439e86f500e2 0xdf403787d1138a 0x23942b1896d007e 0x1a203cc04706fe)) (q (w 0x2e94618824f09d2 0x72c65a878f0aee 0xb0c2db823c80d3 0x6440c98c310f1e) (w 0x3040348a2d0ae2 0x22405980af0162 0x62402a881710ca 0x16f44628957134e)))) (q (q (q (w 0x1c40be817f02f2 0x1aec49981331112 0x1db42ac897d02c2 0xfc1be806f0fba) (w 0xdfc472856312da 0x22202ac079008e 0x344443282a10166 0x26cc2db85b11862)) (q (w 0x1e42c480550792 0x4cc3ed88890f52 0x5fc49988e500de 0x1aec1be837f02f2) (w 0x158c4b6803f02c2 0x156023855912fa 0x80c5b9808b0301 0x44c0998889040a))) (q (q (w 0x1542ac897d0ac6 0x1a6023803f07f6 0x60445e82090381 0x22241028b730116) (w 0x4ec0fc80710266 0x25f42b1811310ca 0xfc1fd80550ab2 0x4340344079808e)) (q (w 0x35c02a811300f2 0x11c2ac897d0226 0xddc33e405580aa 0x26cc350899f05fa) (w 0x15644be856312da 0x11c01f80551236 0x228201fc0550c56 0xa72023c1490aba))))) (q (q (q (q (w 0x156121878f00ae 0x26cc4448c3f1379 0x49c5738ae480d3 0x292c0908c1080f3) (w 0x1db468686e90113 0x1a943ee87210c9e 0x9fc17a408b83e2 0x1d346ff8073064e)) (q (w 0x2b8c37386e91496 0x1ea45518b8f0552 0x4843b686f513c2 0x1f6c1cd839d0256) (w 0x2140ab87dd0fa2 0x1ce1e481ff0d4a 0x267a04bc3dd1515 0x22c039409d8d3e))) (q (q (w 0xd7400281570256 0x34ac5c888bc80e7 0x307c12e87350f8a 0x2e3c1578aff082a) (w 0x4ac16487d113c2 0xaa41ae800502ae 0xf2437a876d1546 0x7fc04286a50fba)) (q (w 0x95458a408580e6 0x2a62cc8bac8117 0x2fe2057c4310a7d 0x340c14440b38c12) (w 0x35e27c85c88183 0x17ba000c00107a9 0x8a06cc2eb05e2 0x8e33f86830596)))) (q (q (q (w 0x104206dcd2f0fa1 0x2d2c58d40e789da 0x38426280b88217 0xeac02e830512ba) (w 0x7b406a405d9636 0xfac3ca887a81ab 0x2b5c6a340e1877e 0x2086c30d068e)) (q (w 0xebc00041339636 0x168c2d48ba88277 0x22e1e4808a82af 0x33ec13b810700a9) (w 0x2314228832b14b2 0xb345208c0e80ab 0x5c61bd88c51636 0x23144cb861b07b1))) (q (q (w 0x32ec48d4173800e 0x20fc4cb83dd00aa 0x25b422582fd007e 0x156003899f02e6) (w 0x231402a860f07b1 0x9940b84173800e 0x112c4cf817584d2 0x4bc0b9824f15a6)) (q (w 0x5e6003803f107e 0x265a0bec007132d 0x5ce003817502e6 0x5e44b6861b012d) (w 0x5c204bc00702fa 0x25c48d826104ce 0x156003817300aa 0x25e040844b0f5d))))))) (q (q (q (q (q (q (w 0x157c2b98b310929 0x164c0f981b282e3 0x25b463681711316 0x30b44328245012e) (w 0xfc41f88e500e2 0x1a744d982770466 0x267c02c8067049e 0x29044ef878f04de)) (q (w 0x265c1b788c51636 0x22246ba827480cf 0x19c09480979236 0x277c079869d1366) (w 0xdbc4628b1b17a6 0x20fc48d8c2d10ca 0x167c5794067807e 0x47c4cb811b012e))) (q (q (w 0xdbc34e836d1366 0x192c03e40979236 0x333c5c385eb00d6 0x1cf44e28a61050e) (w 0x1f635287dd0fa2 0x8cc03e816517ed 0x20fc04b824f16a2 0xdbc0798357007e)) (q (w 0x83c0ae407d9236 0x1a8403e899e8237 0x2394038891b07c2 0x157c0e6407d80ce) (w 0x25b440b88b9041e 0x20fc472808100f6 0x93c5fb415d807e 0x1e3c6ba815c82e3)))) (q (q (q (w 0x57603583e106de 0x1ec0ae811b102d 0x2394119817100d6 0x9ac038803f107e) (w 0x303a08dc2f90602 0x1a7408d415d820e 0xdbc135815d06ae 0x22240948b508237)) (q (w 0xf8404b807d0236 0xfc41f807100ce 0x150448d8c2d10ca 0x19c351897c80cf) (w 0x4dc44440679236 0x7cc0ed896d1316 0x1f60b481670102 0x2c6c1a98245132d))) (q (q (w 0x25e46283e71352 0x222409381db13a5 0xfc41f83bf012e 0x25e079811910ca) (w 0x1ac4ae803d00b9 0x27440f1816b102e 0x30541d683bf118a 0x2f5c0ed81270816)) (q (w 0x26a4444803f107e 0x23141aa83571596 0x1f201ec06711ca 0x25c01e405d93a2) (w 0x1834020403d80ce 0x1041ed899e8083 0x20fc3cc897d025e 0x56a04bc071007e))))) (q (q (q (q (w 0x142445e411b97ea 0x2bf42e7810a8253 0x76c4c588171112 0x23140ec81f303de) (w 0x2fc45eb803f107e 0x267c34f897d025e 0x25b400880810236 0x5ec3c78c89012e)) (q (w 0xd5c119803f107e 0x19c038803d06aa 0x3222008c15d11ca 0x26bc03580f310a6) (w 0xf4c1d189cf00ba 0x4dc444812703b6 0x2194007803f107e 0x95434d89b30afa))) (q (q (w 0x3e472869f133e 0x75202ecbdb00f9 0x22244f880cb0b4e 0x3cc02e811f024e) (w 0x8cc1a98357182a 0x267c007896d0236 0x20fc47283fb0d3e 0xf40388067007e)) (q (w 0x442be88650b7a 0x1c843d48378801f 0x1f6c23185570872 0x3804352896d0fba) (w 0x3cc08c886503e6 0x20fc2a0898b01d2 0x380441f403d807e 0x234c082405d807e)))) (q (q (q (w 0x1f635287db0f52 0x17407b80030192 0x25b44ab89a703e6 0x262c074803d0f32) (w 0x25e01f883f0a82 0xf404b8bd706a9 0x2f5c0f982d2812f 0x1e644b6809706aa)) (q (w 0x3c4c580e9007a 0xfc41f88e50a82 0x3e008806700e2 0xf6a04bc12f05a5) (w 0x7cc04b896d025e 0x1044cb40cb9316 0x32c09bc99f0217 0x262c0f9809712da))) (q (q (w 0xfc41f807111ca 0x20fc02d813682d3 0x3c4be8169007e 0x1b8c174413780ce) (w 0x3d407b859b02e3 0xd8c6988547079e 0x1bd439089c50f96 0x2c443ee87d10fb2)) (q (w 0x89c4d989af0d4a 0xfec44489f10cd2 0x4bc4628957134e 0x393c4cf80810b7a) (w 0x4b20b9c03f107e 0x25b4040817317b6 0x1c44728169026e 0x3c4be80110092)))))) (q (q (q (q (q (w 0x3e01f883f00ce 0x3c5eb8bc710c9 0x49c5ed81e2801f 0x81c10c8889102e) (w 0x1265ed8ab88023 0x2ff4016811b0139 0x25f43cc896d00ba 0x4644ab812f0256)) (q (w 0xfc41f81fd10ca 0xfc41f80491316 0xb640b89971316 0xbc3cc8b1d12d9) (w 0x37fc0978bfd12fa 0x1c844d7895702d6 0x1a943ed87830fba 0x9545e2800c8093))) (q (q (w 0x1044be899f1aae 0x20403a896d0f32 0x1bd44ab8ad90092 0x1c435287dd0e42) (w 0x954697404991ca 0x1044be899f00bb 0x2394040896d0f32 0x18b4006412d8fa2)) (q (w 0x1bd412a8285178a 0x2bc58e400d8e7a 0x267c020896d0ace 0x255c2a08b37001a) (w 0x1e0c3ee8721135e 0x1c4352812d0fb6 0x219408c898b11ca 0x3601f883f00ce)))) (q (q (q (w 0x1624063855103a9 0x160c2bb85c11862 0x142458e84310a7e 0x344be879912da) (w 0x1240f38889025a 0xb443280110232 0x1f6c3d48783135e 0x19c4c580710d4a)) (q (w 0x265c01f883f11ca 0xb1c5cb8328801b 0x4c44d3811b1a8e 0x1e644b6809d0102) (w 0x34c08c8a6d12fa 0x1f7439e867317de 0x1c435287d113c2 0x2be01f883f11ca))) (q (q (w 0xb1c5668bd10651 0x267c12a811b1a8e 0x1e644b680810d3e 0x265c057859312fa) (w 0x1f4437a873d14c2 0x10845f786a50fba 0x34c0068673068e 0x2f5c4d383fb005a)) (q (w 0x21944c580110232 0xfc41f806700e2 0x26a4034400d91ca 0x322a016c8c507be) (w 0x330c07440698c16 0x37444cf802d00d2 0x1f743e886f513c2 0xefc01f883f0d4a))))) (q (q (q (q (w 0x56412840af935e 0x34e09381e70492 0x23940248e3b01d1 0xfc41f88650232) (w 0x13dc14681e48093 0x2c40de81c9134a 0x26cc02481fd102e 0x267c069888907d6)) (q (w 0x27843d48dd1005a 0x1f443ed86f50e42 0x2bc33986a50fba 0x262c008800d077e) (w 0x239403388c512ae 0x3c038803f107e 0x15f4432811917ae 0xe8c4cf400d90ca))) (q (q (w 0x30c4595869f135e 0x462aa85730af2 0xb62a0879901d1 0x25b401681c312f9) (w 0x3cc39087a915ca 0x1a9460887dd0fb6 0xfc41f81db024e 0x27409382ec8093)) (q (w 0x26cc13689af12fa 0x1244c586c90da2 0x12601f883f1112 0x25c057c10b12d9) (w 0x34e03888e50163 0x22240ed869f12fa 0x19c006803f107e 0x25b402d80ca8217)))) (q (q (q (w 0x32202dc97d1c9e 0x20fc44481270022 0xf40ae4011807e 0x32e4b6803d805a) (w 0x16c008898b00f2 0x76c085899f04aa 0x12401f883f1112 0x23940338071001a)) (q (w 0x126079802c8023 0x25f402d80d3133d 0x20fc0338071001a 0x315a03cc8e5007e) (w 0x34e09789af1676 0x3122085c5791861 0x57c122824700ae 0x8440e980ef002e))) (q (q (w 0x31c28d85ab094e 0x1a432285e0802f 0x10344d480df048a 0x14e429b8997002e) (w 0x16ac28d80c70ba2 0x68c007835d118a 0x1c402d899f0022 0x7bc40b88e500ce)) (q (w 0xfc41f800d00f2 0x5c2b9810a802f 0x37e1e7838e802f 0x37c1748b9d0dc5) (w 0x3d407b81a50352 0x1bd439087cb1a62 0x1f4c3ec859d0b36 0x26cc06989af0fba))))))))) (q (q (q (q (q (q (q (q (w 0x5c36486d100de 0x23940338957134e 0xfc41f897d001a 0x16c4cf80af00f2) (w 0x20fc0338071001a 0x2c200bc8e5007e 0x267c00b898b03e6 0x20fc472897d00b6)) (q (w 0x340338071007e 0x20fc01e898a802f 0xc572403d807e 0x38043ee80f70e42) (w 0x1e60f9807d00de 0xf601e896d0192 0x20fc4ab89a71316 0x5743cc407d807e))) (q (q (w 0x304a030c06101ce 0x103c14a8351020e 0x1a7c03081d5039e 0x1862d385550aa6) (w 0x5543c7815d0761 0x1f44cb8061029e 0x1c44728011002e 0x46006800f00ce)) (q (w 0x20fc03d8bdd0575 0x239400881d9007e 0x262c16980ca802f 0x20fc00b88170442) (w 0x1c400881d9007e 0x84c01e401791ca 0x5c093888913e2 0x20fc4ab89a707f6)))) (q (q (q (w 0x1c40068011007e 0x25b200bc8e500ce 0x16c4cf8041012e 0x7644cb801712fa) (w 0x19c038800d0022 0x3601f883f11ca 0x257a008c1e707d1 0x5bc5904017800e)) (q (w 0xc623403d82ee 0x16e4ea8cd28083 0x492030c07b1bfd 0x11e0dd8c41008e) (w 0x124a03ec15112f5 0x15ec4d740af88be 0x157410580468163 0x16044d740c986fa))) (q (q (w 0x8d42d985af18a6 0x32e0008c07024a 0x29040a783af037d 0x1f400080cb020e) (w 0x22f2065c0b112d6 0x118c15b8dff00ca 0x218c0928e1503e6 0x3cc08c8107069e)) (q (w 0x3a4603802d0872 0x1504065837b11c6 0x25ac00080c9107a 0x155c058898900fa) (w 0x11a016c07d12d6 0x26c2023c37d0aba 0x27441e980658d36 0x3cc3cc40c9824e))))) (q (q (q (q (w 0x20f40f3812702ce 0x221c4b5807d008e 0x40588989005a 0x1f4023883d0192) (w 0x4016888712d6 0x34e44ca4047932a 0x44b5806d014a 0x98c08c82cc814b)) (q (w 0x2aac04f8125054a 0x58411183ad1376 0x20f204fc37b00da 0x2c44b5809f18fe) (w 0x2940008047005a 0x27c30d8994813f 0x2ce44ca409f92d6 0x41bd809f0826))) (q (q (w 0x1240b3409f808e 0x76447181270192 0x20f451e87988093 0x265400089890092) (w 0xb44438047013e 0xb64b580b100fa 0xb448c86a300f9 0x11e1b78000805b)) (q (w 0x12602c805706d9 0x202bc0550001 0x15e1ae805700ce 0x15ec4be40678af6) (w 0x19e351806700fb 0x3a04fcc2d0001 0x1a8c007c97d00aa 0x20fa02ac00106de)))) (q (q (q (w 0xb5c60240a5807e 0x1543668283075e 0x156016800106de 0x25d201ac035095d) (w 0x1c4b840b1800e 0x166450c8a908193 0x34e07480008197 0x23a074c58b0a8d)) (q (w 0x2a52077c2a310a2 0x83c0ea410b93c2 0x4b61aa80008237 0x209bc1451715) (w 0x7b406541138226 0x5460978c608197 0x57e00f801b0681 0x75a08cc1190001))) (q (q (w 0x4c20b4cae30256 0x147c0af4131988e 0x1dd438d8d7682df 0x5d63a08e2e82e7) (w 0x20bbc2550699 0x394c5214179875a 0x21b409185730af2 0x2cb4000412387f6)) (q (w 0x1c34d88d682f7 0x626473817f91ca 0xe120c7c6a31199 0x6462108423075a) (w 0x48a0c9c57b11c9 0x62446b855f11de 0x19e03388cd0da2 0x1c54091c57b132d)))))) (q (q (q (q (q (w 0x19e0338111032b 0x8ec38a869f1281 0x278435b81888223 0x15446641978fa2) (w 0x11cc0cb83d30367 0x19c46c85990ce6 0x44608886a50312 0x21b411d845b026d)) (q (w 0x1e12088c5630222 0x8d40cbc553029e 0x16cc22d8557180e 0x4436816311ae) (w 0x6dc02d81b2836f 0x19cc23981111046 0x19e0c4806711b2 0x19e0338dfb11c9))) (q (q (w 0x244343861f18b1 0x44622d85570d3e 0x208c02d847f10d9 0x1a8c46681110367) (w 0x235c2ab818900ce 0x4460c988d902c6 0x65a0a7c14f0aa5 0x1714534886d0b12)) (q (w 0x143c3d487fb019a 0x1a9445e87db09ee 0x62403388e303e6 0x116c0c988d90aae) (w 0x21240b188d71bf6 0x236a066c8e50b0a 0x33441189210f32 0x66a066c16311ae)))) (q (q (q (w 0x233421c81b308b6 0x37ec06686a30222 0x235c2ab88e50312 0x3360c988d902c6) (w 0x235c066869f056d 0xa42033c06702c6 0x2354284867316f2 0x1a7c55740cd80ce)) (q (w 0x101406c8ae28223 0x166406a40d98942 0x65e34d88e681ab 0x236442480731045) (w 0x1e642bd8585146a 0x233415b88e511b6 0x237c47386a30d3e 0x1a6c03388cf0ce6))) (q (q (w 0x42e08587d08337 0x6ce3298b950d05 0x1f743b68dc90809 0x269a0dbc7d90f96) (w 0x17f465d41bb800e 0xdf400041bd8896 0x70611c8000837f 0x20e1c3530001)) (q (w 0xd6400041c986ae 0x7361ad80008397 0x2083c1070001 0xdec000410f821e) (w 0x7461bf8000839f 0x20e9c23f0001 0xdcc00041db86e2 0x7961d3800083c7))))) (q (q (q (q (w 0x2101c3a90001 0x91c00042058482 0x85e1dd80008423 0x210ccb490001) (w 0x2b2c000421b9702 0x88654e8000843f 0x2111c9090001 0x2f8c000422797b2)) (q (w 0x8e65ad80008457 0x211dcbd70001 0x17c400040f981f2 0x8fe4df8000847b) (w 0x2120cc070001 0x2144000424394b2 0x91e6968000848b 0x2124c5330001))) (q (q (w 0x316c0004251993a 0x976672800084a7 0x2130c8c70001 0x346c000426394a6) (w 0x9ae21e800084d3 0x2136cd690001 0x1244000426f9946 0x2f605e800084eb)) (q (w 0x2071c0e30001 0x9c4000427798ba 0xfe01f800084e3 0x213ec4890001) (w 0x3c00040a5814a 0x3ee07d8000801f 0x201ec03d0001 0x2f84000415d82ba)))) (q (q (q (w 0x36006800084ff 0x2034c0690001 0x1a644ba400181de 0xa0e64287aa81df) (w 0x4ca0b7c51302dd 0x192c085428585c6 0x3ac3cc8122851b 0x15e42b9801f13d2)) (q (w 0x1254677803481d7 0x24c201ac4391826 0xd44cb402d805a 0x5bc1af85a500da) (w 0x15ec2ad806d02be 0x65407585790ae6 0x1b62bd88c4806b 0x15cc2bc80351861))) (q (q (w 0x17f435240358af6 0x48e351891a81d7 0x1a8c487415f92fa 0x57c2bd897102df) (w 0x246c02b8932832b 0xf2c1e88195000e 0x65619a869280af 0x60a148c1e1177d)) (q (w 0xa4e048855d0292 0xa5630d82050bc5 0x249214bc13b12f9 0x9be492829704de) (w 0xa5e4da8a2b15f5 0x9214ec64b1415 0x7e42508397090e 0xa860fc8856804b))))))) (q (q (q (q (q (q (w 0x3be46b85ff01dd 0x1dfc2fa812912bd 0x7e41fa88d70002 0x613188570226) (w 0x9546c8829710f5 0x15d446b89751752 0x1afc2c0826d0d32 0x15ec4b8800112f6)) (q (w 0x215c0bd83990442 0x22ac4b9897d04c6 0x1eac4f18aec8003 0x45a136c87b0226) (w 0x5041368211012a 0x8040f6880910f6 0x44c2be897104de 0x25c40f68cc6822f))) (q (q (w 0x62c0c08561023e 0x24341cc808f078e 0x44c12180f9048a 0x45c42b408f84de) (w 0x257a07cc26f03be 0x24341d983c70e3a 0x45e137811304fa 0x9162b188910505)) (q (w 0x936068824d05e5 0x93403ec07d12e1 0x44c122895f0c12 0x91604788d704de) (w 0x235c1228211022d 0x4b2047c0f9011e 0x44c04780f98732 0x1824609895e811f)))) (q (q (q (w 0xc743b487390516 0x1ac4b88809065a 0x6140c3820d0412 0x5ec1cc826f0226) (w 0x433385b8841b 0x314486830b03aa 0xefc161897b06da 0x664186831f049e)) (q (w 0xa2c14384a10726 0x1eac035885701e2 0x8240a0818104da 0x1db439e832d1012) (w 0x257c304806f0fba 0x8342b0856312e2 0x8cc16e821113c6 0xe6413781131156))) (q (q (w 0x44c0e4887b02f6 0x411188d68003 0x44c11140018226 0x23c0ec811681e3) (w 0x45e07888d70002 0xc7403f84090671 0x9344b8821d1012 0x4047826f0c12)) (q (w 0x45c11980f111ae 0x41d9895e8003 0x44c09681130732 0xe640d0897c8003) (w 0x25ec130897c80ff 0x79c2d8887a811f 0x14a43f285c91752 0x2492078c58909ee))))) (q (q (q (q (w 0x2b5435e408f811e 0x1a943ed87a90d8e 0x64442b41178bea 0x38408b81d903e6) (w 0x243435287dd0dea 0x1b1c34a85f51062 0x18dc31d8996822f 0x1b1c34986bd02ae)) (q (w 0x1bd4070811712e2 0x20c448686a50fba 0x38636386950bea 0x21ec3d687210621) (w 0x2ea40fe85b10b92 0x13dc29685211012 0x31bc40441178b12 0x1bc3ed87a901e2))) (q (q (w 0x16243f2811712be 0x25c4292815681e3 0xea078c6bd01e2 0xefc1f5815101de) (w 0x20c448686c701e2 0x2fd4086403b91ae 0x243434c80ef12ea 0xec07040f191ae)) (q (w 0x30201dc83101e2 0x215c404864f00f6 0x10845e788b103b2 0x1c8439e83eb0266) (w 0x1f740a8812b0242 0x3bc12a86a51a0e 0x192432e866512ea 0x23c46b80f10076)))) (q (q (q (w 0x1b1c49d88ab121a 0x9bc418897b124a 0x182403c403b8d3a 0x1ee28b876080f3) (w 0x23e21c85630431 0x21e2c38635010d 0x15ec06440c18aea 0x6c28a80ae81c3)) (q (w 0x3be08c8c12815f 0x12bc249852b010d 0x185c159842f0952 0x21e077843904ee) (w 0x21c05785210055 0x21e30b826b0872 0x2432057c0711179 0x2392077cadf02a2))) (q (q (w 0x24cc40b807103f6 0x814119800d014a 0x3cc015852d1516 0x21c2ba84b51826) (w 0x10e4159827704d6 0x15dc585402b8c2e 0x205a043c08f194a 0x13dc057808703fa)) (q (w 0x283428a85210a5a 0x302043c6170872 0x10e412940af8b0a 0x262a043c0870183) (w 0x4362ab80f18192 0x21e015855f010e 0x436015855f0219 0x164c31a80710319)))))) (q (q (q (q (q (w 0x23c31a810d107e 0x155c31a897c822f 0x45c4be41418056 0x45e31a802b0aae) (w 0x45449981cf001d 0x50441f8251133e 0x23c21c8635022e 0x45e086802b0aae)) (q (w 0x17b20a0c439052a 0x1cf453082871af2 0x95435287dd0fa2 0x54646b89750bfe) (w 0x17fc12a80db0d49 0x45446740db933e 0x1c06d806711ba 0x5040a88007107e))) (q (q (w 0x45c4a685e30466 0x155c30b808f0872 0x19e08680870056 0x20fc038800d0095) (w 0x36003810d011e 0xac2ab823712f9 0x246a006c0c1001a 0x155c025c90d000e)) (q (w 0x2262043c02b001a 0x1c449986a518d6 0x28344d9883f12fa 0x11cc04380550486) (w 0x4342ab8673011e 0x10e430b802b0a72 0x8dc48d402b8d3a 0x882006c00d0056)))) (q (q (q (w 0x1ea015c6a91b7e 0x3140cf4055811a 0x83c09982850662 0x9c4023836c80e3) (w 0x904083812480f7 0x262043c00d0f32 0x134375408d8c1a 0x58c08888d6809b)) (q (w 0x3062c288e48133 0xfec47181a7168d 0x2122062c8e50276 0x64c46c80c1019a) (w 0x63a062c8db018a 0x30442488df00e6 0x233c04c816311ae 0x23640bf88e7018a))) (q (q (w 0x36446e40c58326 0x1a8c34f8445016a 0x37ec26c81370e96 0x1564472821b0862) (w 0x1f4453087dd0eda 0x2ecc35788d30f06 0x1ea4060884903f2 0x1a9406a886d0fb6)) (q (w 0x64c46c88d511be 0x235c062882311a2 0x58c46b819702c6 0x16242d9829a816b) (w 0x60c22282ee819b 0x21b40a2820b026e 0x40429f84310522 0x6246fd80cd0d0e))))) (q (q (q (q (w 0x1f6c46787830f52 0x156404c86a5016a 0x30442480c51046 0x64c46c888f11aa) (w 0x266472816311ae 0x66c471800d11b5 0x26604c816311ae 0x6ca05ac5091c4d)) (q (w 0x1f643e587d113c2 0x26a432086ac8183 0x262062c13b055a 0x9c02640cd84ba) (w 0x1b72013c48508fa 0x412026c1210256 0x59c46980770006 0x36638f87a902da))) (q (q (w 0x26206dc22906c5 0x88c4c04101854e 0x732086c6090132 0x81404c411182f2) (w 0x45e0df812c822b 0x45e08b813b007d 0x21f442c81dd1015 0x19c4b041219982)) (q (w 0x45a033c98d121e 0x23c48541178226 0x15c6a2412b9222 0x51c2be80208267) (w 0x210a01ec03d027a 0x1fd20a0c1f903da 0x210c43b81f5012a 0x8404a87f282a3)))) (q (q (q (w 0x4f40a881df03d2 0x7640c28c850316 0x2560f185610226 0x87c11983ed16e9) (w 0x15846a841518392 0x2560f180950226 0x126024821f07d9 0xf5c0f181d91685)) (q (w 0x68c0f1803d012a 0xf5c0ec81b5012a 0x21da01ec1e3012a 0xfa04ac7e103da) (w 0xf40a581ed0192 0x4f404a824710fe 0x25601e8143028e 0x43c0c080370391))) (q (q (w 0xde04a81e303b2 0x6040248aed0fc1 0x5840ce81e307ae 0x1f7439e81508093) (w 0x1ac08680c980de 0x78c1fd8161033a 0x289405189610132 0x7d440581e30302)) (q (w 0x25401b804910b2 0x44c01e83fb03b2 0x32201bc03d10fa 0x28c04c88550c12) (w 0xd740a080430502 0x7e41fd8161033a 0x7640c0806b0402 0x78c04a80370226)))))))) (q (q (q (q (q (q (w 0x10e124803e806f 0x10c42c4037806e 0xf401b81df03da 0x8bc0ff80f0806f) (w 0xf62be80370d46 0x7c442e802910ad 0xf435086a3045e 0x1c42b4029806e)) (q (w 0xf63898936806f 0x10b2021c3cd0151 0x7cc705404980da 0xbfc46280490fc2) (w 0x2ecc012406d885a 0x85c09d80211136 0x1ea40e588d30732 0x1f6c22480f30eda))) (q (q (w 0x1bc0048e010fba 0x1f3c04c869b0f3e 0x1b464c825905fe 0xacc3c588c5023a) (w 0x10b402487e10f0e 0x1de4092843117fe 0xab43c34009884e 0x1e3a024c78f0012)) (q (w 0x11c3e0406d8606 0xccc3c5841d00f2 0x9d404c80d310c2 0x12400484270ef2) (w 0x15ec3f081250d9a 0x26204ac78f0276 0x1b3405e80c501a6 0x21dc02d82b88147)))) (q (q (q (w 0x49401080950146 0x15ec3f080490012 0x1c3d5806d0f3e 0x1b63c785850f1e) (w 0x12bc03681171949 0x1b602484a9096a 0x2410d80070f55 0x1cc3e040098f1e)) (q (w 0x1de434d879f0d46 0x1b43c6857b0fc2 0x161401080090fbe 0x263c782db0f56) (w 0x242fa80af0f0d 0x1242bd84a9095e 0x262004c1250f1e 0x1b0c13f40218c3a))) (q (q (w 0x1b62d98cd88093 0x22a038c17900e1 0x1aac015408b8bfe 0x25619b80988057) (w 0x262051c33b0131 0xd0c04c40a98382 0x2f630c8098815f 0x262062c61b0131)) (q (w 0xcbc04c40c9839e 0x286050809881e3 0x262053c0a70131 0x24c04c409b8136) (w 0x4360e980988127 0x26208ec1db0131 0x99c04c412584ca 0x50e0e88098827b))))) (q (q (q (q (w 0x9ca04cc29f0131 0x9ec125414784f6 0x54613d83868297 0x1b8c06f856b05d1) (w 0x3dc0d481a501ea 0x3a06fc35d000a 0x32420e41578192 0x28c07882c282c7)) (q (w 0x29c010849a8147 0x29e08c81108043 0x61c0c280a10449 0xf4c09380da8143) (w 0x154c07381d481b7 0x3c6220821a81cf 0x436087810d0399 0x62a087c1150391))) (q (q (w 0x3417e409b8136 0x7cc3af4111932e 0x4ec06481c282db 0x6c00f800882f7) (w 0x6b40514015802a 0x246a00dc68d0d26 0x5200fc99f1c9e 0x84c1c685731656)) (q (w 0x4d44b340a38aaa 0x3b616480ec826b 0x5fe0ff8029104d 0x220c0c1430001) (w 0x4e00e80130032 0xd8a00cc1f90355 0x4bc37c80cf078a 0x61e0f98ba2803b)))) (q (q (q (w 0x97c27e85910b91 0x660fc80191746 0x33e3a18003019d 0x2a82031c0630721) (w 0x1ca414441898c1a 0x136316804d02ca 0x14145c8842b0d61 0x19bc59b418d89fa)) (q (w 0x45c413407580ea 0x45c41a418f920a 0x520c9c9290323 0x2240eb41978aea) (w 0x15640898a7e8113 0x66e2c0883e8333 0x50442781e110e5 0x18a454a81528283))) (q (q (w 0x67e284829c833b 0xb82031ca8f00c5 0x16bc00a41a385e2 0x69e2d98214834b) (w 0x32e18f85090195 0x5aa0d4c2f9028d 0xb0a0d5c2790006 0x4c4d441b38026)) (q (w 0x6fe00989ac836b 0xd7a0e0c0130441 0x4c6c641c38026 0x7460098270839f) (w 0x1c20e9c0130665 0x4c03d40718026 0xae009802a80f7 0x6a0eac0131b35)))))) (q (q (q (w 0x6d420f40138026 0x145422d80208037 0x13c0d840218aba 0x81c04a801a8363) (w 0x1a8c485401b837e 0x6fe28e8724812b 0x192c0568dc70741 0x15400a40ad863e)) (q (w 0x4ac41340158aea 0x25bc006899880ab 0x2224477891a83af 0x20bc006883483b7) (w 0x140f980d883bb 0xb246ea40d986ba 0x1dc0188b1c83bf 0xd14013877a8063))) (w 0x1de058899e804f 0x2ca01bc03710c9 0x58c44709f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1031441974761300054),(1,14647012062339038109700),(2,1491011),(3,2072663),(4,9798992004),(5,548888),(6,16175112393),(7,138552827977912),(8,4685981954811332124697),(9,5192893617573557348049497091539130),(10,76472528002909975883161735),(11,139102583849032),(12,58492522465415955934079103328558964765),(13,77378373745326614755123240),(14,31243166039176475030297335398387464088646855139353),(15,76170812957698510236753945),(16,8892299031260832145448),(17,500914421684389411279827512961182669799440),(18,3568292112821534100119627774984186879459794973),(19,446467747433235197410917116260408625373202),(20,12281454625),(21,9335137996364538568893),(22,131948912115776),(24,812122821762973230238110261253),(25,17047003262),(26,15101255881),(27,14362574876),(29,1148535560240545856),(30,13422321705),(31,2064537),(32,21103644608692608973194863281422131204),(33,572010483352338463),(35,12953526455),(36,140204713017537),(37,14362787894),(38,6003850754158371154743531952857109),(40,96718751479049957876768785),(42,100060390408216),(43,69825431330863),(45,572010482681241625),(46,15237474523478155927577),(48,3837107432510172856337),(49,500914421684384459217807923485390955561006),(50,131955824771184),(51,76775681907619952782475336),(52,132506655170733),(54,972895730904850567),(55,25233530921),(56,936854838050021521),(57,314468810350066029730768068633),(58,6004286520538175549615884430680069),(59,15436791910),(60,2576128492271235292016913336737817),(61,1031430429822206102),(62,14362083414),(63,9408924971010510995517),(65,13909308950172276285465),(66,2576128494387925527115876492705817),(67,125908511432838),(68,67297846618813982036258935121807351814),(69,4685968447310448222249),(70,9298240004069145518276),(71,15369576601),(73,110510113611816),(74,118210922348598),(75,31435281372242196123877401),(76,8560118009300832780328),(77,65288783381669163501133864),(78,16913195110),(79,12953510045),(80,37222765357876624705280241754222788648),(81,9445818456958974828703),(82,2064408),(83,106115221455005),(84,11611185192),(85,1396149423549374486),(86,4259943249667243244344953619902779496704868393),(87,132504104607784),(88,99136086564416853874384921),(90,13577312605488510935113),(91,102265185861787),(93,17114824790),(94,132506789388328),(95,99135717629532080812924953),(96,13909417050859064918063),(97,4422080338314117699579800034803847),(98,128108474212392),(100,12953526312),(101,38387564173814435047350303),(102,125906699345960),(103,239478005799084819327564438349547192587862429046718468),(104,3837359652233596559391),(105,1026874047126118425),(106,1697926885017133087),(107,12986944728737727979552),(108,8701468188776658315394179276152852),(109,572017629506822169),(110,99143871166973854233985028),(111,21093618308843306097826110360489117334444537105238887059595270),(112,16980295776),(113,15839568005),(115,4665503919507254166315983365726358),(116,1540284404982276118),(117,25233776713),(118,13577312602188096708653),(119,963870386418819095),(120,125908511039621),(124,12349243453),(125,12617810067),(126,468410099535675424),(127,3837386676580274069545),(128,8560118009300698333224),(129,1080973873946370102),(130,980554901272097694701622673440),(131,1220755),(132,4685909887870237409311),(133,1697926885889548343),(134,846777895284154408),(135,125906430623784),(136,138554640220265),(137,1253525),(138,15369281576),(139,1581209),(140,1286293),(141,67102504287595721525436558),(142,12416639016),(144,1008893188419747873),(145,16913195062),(146,127005338427432),(148,508963939007668256),(149,100065826373686),(150,12617973908),(152,8032780027623381437812186888495159),(153,1720444884227981359),(154,13577884612119143186529),(155,7969961827575153287321),(156,212945636025492529259076435972),(157,16980123837),(158,100616522227752),(160,864778000343506977),(161,12416393256),(163,1035927981531652137),(165,1026915284114505769),(166,11990775497364351410180),(167,8191327264457341788307),(168,864792845495762985),(169,7181353014),(171,138552827977768),(172,1261025489527685125),(173,89464311009554755215458329),(174,16912654470),(175,16912138294),(177,9445602264933595480104),(180,25577460692159741781977912399438903222636397125650),(182,9372085469425919336473),(183,123159731503158),(184,33615953909756117758072579331456417519918586576900),(185,4169401032363879858193),(186,32039854985043497856811012),(187,89464680079549716725309476),(188,12953559197),(189,139101174267944),(190,1867863),(191,684600474036781089),(192,1031441972680376360),(195,12987016787980898770969),(196,1139537714687353033),(198,31240857634348440055852013311651984294608388538372),(199,100059853537304),(200,15302402072),(201,15301345304),(202,77380144857966262831407249),(203,16980230348),(204,14430085273),(205,13758562328),(206,1720444883825246273),(207,7464241205069784993407111455580201),(208,1148557009375502524),(209,33854018585804027250221100),(210,1004420928229703839),(211,1031446924644360351),(212,1035927981732978729),(213,8052809881137044397161287738605572),(214,1049465172316979241),(215,89464680084040120937947153),(216,262474118076930293647676858391),(217,12483674284),(218,106115691282591),(219,7646782891502649991184493312344096),(221,876631),(222,463918595274367001),(223,4888573283318027548572236979077265),(224,16980091054),(225,981902929958609095),(226,15237582609869884022809),(227,828762947890700311),(228,12349374612),(229,12617810068),(230,103366442385556),(231,1148557008569901247),(232,125907034955959),(233,1139543212245393585),(234,9445881516149313994911),(235,139654150996040),(237,1135007172259733591),(238,132501352284184),(239,13577312605488242204717),(241,12416639129),(242,12685107357),(245,16913326206),(257,16980091067),(264,15369281669),(269,14430011545),(275,139101174423700),(277,139101174423716),(278,1400689310483095607),(280,139102583783488),(282,8191327264457543114887),(284,140204713058477),(285,12953559068),(286,118207836004499),(287,68916741616798395924660372),(288,14430052485),(299,14905541226988472623148),(301,108202919607636518232317959),(305,16980050077),(308,139103792046253),(316,14647043593583743614985),(319,140754468831425),(324,89471284018418509091504132),(326,13909417050858997686327),(327,12987079847173117632585),(328,1585336894332592157),(329,7933005263191407755399),(332,4685941425712683999273),(336,7895909078421643730977),(340,1396185707164606511),(341,118210385412150),(343,3910984495092619116572),(352,490934144717930540),(367,1139543212379906212),(370,1720444884026351671),(371,2398346975798534316054),(382,138553901777001),(388,10330505465492771381255),(395,14610330271413866733609),(400,138554573111401),(414,124830962956154845956333593),(436,118757524578437),(443,15237582618668124790857),(448,1076479072627450006),(459,11806488200064071442464),(463,139652406165558),(464,111225861386506744732450857),(465,4685981958108659130390),(474,572010482681249823),(506,508942496047636512),(522,1720444884026400827),(545,1026932878649892996),(579,11806208965891655467037),(619,1612345848116158543),(793,200118431744044),(807,10330361346456203501573),(826,596749970605233053198351302801),(829,4058752127205888040982),(835,8191327264457945718919),(879,11437553313091718209561),(883,1751958533056086060),(884,1823994134176776196),(886,3514711),(890,3547447),(898,118207969411100),(904,1860056472676524126),(912,3547417),(919,11806488200064876675101),(921,274853518764904977228000968708),(926,3547433),(927,1769972931565568044),(929,1783483730447679532),(931,1819512527466643500),(933,14942340130748496445506),(941,11806488200064943972400),(950,3547457),(953,3318085),(954,10330613552982870097937),(961,3514697),(972,125908511432852),(980,3514721),(995,314470926191642825358326612016),(997,3481969),(1002,3449209),(1045,1148557008569901229),(1076,4685909891719199383577),(1090,1157564208629153856),(1118,57181114859552),(1129,1585320400316342304),(1186,131956697792617),(1187,7969880750134456926341),(1190,1085497268072390852),(1194,508960089106292761),(1250,3383639),(1254,3383607),(1256,154485544902678),(1259,1720444884228038718),(1264,3383679),(1265,689133764974657566),(1272,1134995623226376222),(1283,1697926886091186270),(1284,64987179143083960426365063),(1285,111225344864159681416273961),(1328,3383655),(1338,968358042658701342),(1349,127558718398628),(1351,13577312605488242360365),(1354,1720444884026400823),(1356,572008833883758630),(1361,11806488200064608370720),(1363,5152281742740121736583994464714894),(1368,1585329197751541792),(1384,864776896871931929),(1388,10330424401798990340103),(1393,14905446628856040898589),(1394,10330505466592283009046),(1400,8855139752659871146012),(1417,1720444884228038750),(1422,99136086640987943144554504),(1435,10330568524683177787400),(1440,126457259827241),(1443,1153060609002873020),(1448,16912465974),(1460,8855121781692070961176),(1462,9371914347487110922366),(1478,108203546837467972772487209),(1486,1396163716931985415),(1487,11806425149670160670752),(1489,1585329197751574560),(1495,1396149973036507155),(1497,1585336894333083680),(1501,139102582915100),(1544,468391955110477844),(1551,1720444883154100286),(1564,77380144655278989489987729),(1565,1026939475719258244),(1570,122408425186410819356295234),(1579,25233858633),(1585,1396151622303997977),(1600,1144031963700273247),(1616,1540278906014588953),(1625,139100905013276),(1628,131956831232073),(1630,1697904892972556313),(1640,1139543212447015076),(1683,495453140528062505),(1688,84628017435285879810891796),(1700,141303419248704),(1728,11806353092076257017881),(1733,99135754568056224505733137),(1735,13577375657532561612848),(1736,9445881516149314019487),(1742,15237582615368918556697),(1762,62569327476838052316414088),(1769,314470926228392185669124931588),(1785,126459139653737),(1787,131956832010345),(1792,328785314934104084),(1799,1540300897656692758),(1802,127008962584740),(1806,1000352270494138392211066683424),(1814,3837359652233730818073),(1816,508960090515644448),(1824,10330505459994743455761),(1832,139103254085660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696278 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4ca059c57b134d 0x372099c7d113c2 0x25fa0a6c165029a 0x1a6c48e403b8076) (w 0x2ec4d94165921a 0x24d434d89248177 0x9e422780dc83c3 0x1d1c3a187730dd2)) (q (w 0x3ac3ed87830bfa 0x311406b874a81bb 0x7e406bc8d31766 0x65e2c0819683d3) (w 0x1a6c0f6c57b1319 0x263a0fac0bb00fa 0x7ee4b280770f32 0x7f64cc869b12e5))) (q (q (w 0x54a032c06512f5 0x6ec4bb41538376 0x8062bd89608377 0x1ad2059c0b31309) (w 0xc8202bc65500ae 0x16cc0d241118222 0x257c34d896e834b 0x219c34d8856840b)) (q (w 0x1b40a780088417 0x65c21d81c30b66 0x53e2ab853f0aea 0x53a0e1c1f701ad) (w 0x119c09b414f8b02 0x21e4047887e83ef 0x25bc0478998841b 0x45405e8cd08427)))) (q (q (q (w 0x213414c885c842b 0x166454c42179682 0x3fc2228137041a 0x4ac0fd83c904aa) (w 0xfc0cb85590226 0x7a4571802481ff 0x1ea41cb819d1766 0x1f6c280876d13c2)) (q (w 0x1a9445e87dd0fa2 0x2c10b81f901fe 0x13442c2854102c2 0x2e5a0803f032e) (w 0x72c35481950381 0xe0427b850b1032 0xcc5b681f9117a 0x44c005820b0426))) (q (q (w 0x65c2c285590a82 0x965a0869b007e 0x8240638675154d 0x29d4439851d034e) (w 0x1ea46c582911002 0x213c35287db0f06 0x2d040128923126a 0x45c31a869f042a)) (q (w 0x16140788199011e 0x86c218803f032e 0x50c0e440258d36 0x260a019c113022a) (w 0x249c487898d0532 0x23c34f80251682 0xfc019869b0af6 0x7e40944025822e))))) (q (q (q (q (w 0x2c10582131362 0x1a6c01f85850a82 0x192c69340c79682 0x24c449a892b01e3) (w 0x2d0434d80c7120a 0x192c04540c7822e 0x243c4c689891306 0x45c01280c7124e)) (q (w 0x1a7c019857b011e 0x96351869b007e 0x6fa019c6090531 0xa2c2c28197061a) (w 0x824089818300d6 0x8cc21f89e30a6e 0x1a416f894d01c6 0x21ec404803300ee))) (q (q (w 0x1f402580d500a2 0x1f7439e876d0c6a 0x8c400081e30d4a 0x23c00b8609022e) (w 0x9401f80070302 0x65c6c8887a80a3 0x1fc0d080d10382 0x1f4028897f0d7e)) (q (w 0x5c30481170462 0x78c0258181011e 0x9401f80070002 0x10142c282a08003) (w 0x7e445e40518792 0x1824284858510ae 0x8c4003897b002e 0x1c0c0800101c2)))) (q (q (q (w 0x94047803f022e 0x246c19080728003 0x46435188650d3e 0x441f800d0f32) (w 0x964be80bb134e 0x17f407e83990395 0x25b4000883f03fe 0x45405d83c9004a)) (q (w 0xfc08c8864807f 0x1a7c17e899f00e6 0x25f44d38001107e 0x3f201fc0250176) (w 0x54430480f301f2 0xd741e4803f1c02 0x441f81ff07f6 0x48c012896d0176))) (q (q (w 0x275c042402592fa 0xddc3e8403f8792 0x150403b896d01d6 0x1a9450389ae80ff) (w 0x1dc03f8111001a 0x164c434804b0d42 0x942a08001107e 0x21634c807680ff)) (q (w 0x441f808b837a 0x1fc4d980250a82 0x12a047c00d12da 0x150404780c78d3a) (w 0x23e03f89b3004a 0x25b4068c0c51515 0x26bc2fb86a50106 0x441f8025011e)))))) (q (q (q (q (q (w 0x25544b64083822a 0x45404180771c2a 0x9404789af0a82 0x3b2041c001107e) (w 0xf141578177031a 0x2b6407480190466 0x7346c080ab02b2 0x1cf44e287a90f96)) (q (w 0x3cc3b686f50e42 0x1f743e887db0fb2 0xe6435280971822 0xfd4302831f02a2) (w 0x255c1ae812f0106 0x20fc0ff83fb134e 0x23c4d780250002 0x150403f89b3018e))) (q (q (w 0x2ebc0b44019804a 0x1c8455182a906c6 0x3f43ee876d0dea 0x961e481f10d4a) (w 0x57a03fc69f0221 0x21944b6807f004a 0x25f405d857d006a 0x44d38957107e)) (q (w 0xda041c0191316 0x7c40d981cb03ca 0x2cdc0b5812501e6 0x328422284790be6) (w 0x1d6411686ed0c92 0x7143e883630d4a 0x25b40de807700d2 0x4542a0800d017a)))) (q (q (q (w 0x20c09783c913a2 0x1a92047c001107e 0x17dc04bc64b0216 0x25b43e88c5681ab) (w 0x35403b8e15038a 0x20c2a0808f135e 0x23e08a8001107e 0x1504006808b12d9)) (q (w 0x26cc000883f0106 0x15f401b408b811e 0x1bd439089c5003a 0x1a943ee87d10eda) (w 0x262c4d389570bee 0x26bc00ec0850a82 0x20fc04789b30116 0x20c2a080190002))) (q (q (w 0x1a6419e87d0810b 0x344b6801f00de 0xd74000883f0106 0x5c46e9408b810a) (w 0xd9c32880ab00a6 0x1d6c7078cbd175e 0x1db409783c90216 0x1f2c3e889c50dea)) (q (w 0xc7c39e80750fb2 0x181435287dd0e42 0x14c00e89b280a7 0x255c042808b135e) (w 0x20c2a08019134e 0x71a00cc001107e 0x5742018c11027a 0x334087839901e6))))) (q (q (q (q (w 0x1f743b68029023a 0x12c35081110d4a 0x20fc04185410032 0xbc0a6401d8002) (w 0x2fc700844b02d6 0x1e0c3ee87210102 0x2b2017c6a50fb6 0x192c168868309ae)) (q (w 0x2e7c5a8831f0742 0xbc4b6800d135e 0x29844f087cb003a 0x1f743e887d90eda) (w 0xa403b81110d4a 0x150400c804b0d42 0x255c000883f0106 0x1640ae81c88033))) (q (q (w 0x2f405780990202 0x34200ec0c9022a 0x304031402f822a 0x7cc2848bb3030e) (w 0x1f643e587db0f52 0x57409640538c96 0x39c40b815500e2 0x2a3c0da84f70a1a)) (q (w 0x169c2aa896d058a 0x363c281863280b3 0x1edc0f783250046 0x1cfc37380890e9e) (w 0x27c409980590e8e 0xb9444480531316 0x179432580db04b6 0x2ec4d38957107e)))) (q (q (q (w 0x1f74390807f10ca 0x1f2c3e889e114c2 0xbc4b68c570fb2 0x25f408a80c9014e) (w 0x64499801d135e 0x1a7c4cf81230002 0x4640e5401d92fa 0x1e4432823b005f)) (q (w 0x8cc49989a712ae 0x1bc3ee873d02b6 0x262c6a480a280a7 0x95436f888900a6) (w 0x1bc3ee86f51266 0x20fc006896d013a 0x405d897d0032 0x18140784053803a))) (q (q (w 0x2ec029809d135e 0x25f4091801d12fa 0x14bc0388c38803b 0x15f401b8e41102e) (w 0x36740da898b1a92 0x1f444d9872103b6 0x1bc03486990fba 0x55c006896d003e)) (q (w 0x3c023891b025e 0x7400c89330a82 0x246a029c001107e 0x1f44007804700ba) (w 0x15040ab86050d4a 0x1da02cc83f1266 0x26bc21c8059011a 0x7400c854100a6))))))) (q (q (q (q (q (q (w 0x37c01b40598002 0x269c147898b0afa 0x1f2c3d487d50fa6 0x2c437a8b9d0fb2) (w 0x5ac69887db0f06 0x1a943ee87210102 0x246c09781570c0a 0x7ac2a0800f008e)) (q (w 0x26bc02c896d003e 0x55c007804700a6 0x441f801d0a82 0x1262007c0191266) (w 0x155c06284630126 0x20da00cc439010e 0x2104414828d0d3e 0x315c00388310d36))) (q (q (w 0x70c011401d907a 0x3041728a8f0e8e 0x1ea43e889e10c96 0x14243ec87cb0fb6) (w 0x8540bd801c803f 0x20c400c882f022a 0x76000800f000e 0x74011c6a3104d)) (q (w 0x3c00380011062 0xde10a800e803b 0x1a7c6fb809712c9 0x644b58007040a) (w 0x14c0bd892280a7 0x6408a800f006e 0x161401f886280a7 0x1a943e889e1033a)))) (q (q (q (w 0xa3442e4059800e 0x39442be88630d3e 0x27840ce802500b2 0x1400386a50fa2) (w 0x1a7c65c405986ba 0x1c4aa806480bb 0x17434d805903da 0x74029800f042a)) (q (w 0x165c0ba802680b3 0x2ecc71880f701ea 0x2b440c380d9003e 0x24c42848585109e) (w 0x1e0c1ae8005000e 0x5ec35287db0f52 0x1f2c00c8115026a 0x7e02e86a50fb2))) (q (q (w 0x15ec08a817b124d 0x14c0078215003e 0x78200fc059003a 0x1c02c801f02f6) (w 0x387200fc115001e 0x213418981e915c6 0x5fc2e48585036e 0x1db448c80050a12)) (q (w 0x9e3ed87a90fba 0x594013857b121d 0x14e48c8c57000e 0x40c029817b1209) (w 0x54c10a86a31216 0x3c0008019003e 0x34400b4019822a 0x7e0078019022a))))) (q (q (q (q (w 0x1c4bd895501c1 0x1760f98ab080b3 0x384064826310ae 0x1f6c3d480590462) (w 0x7c01b897b18ae 0x6400e800f000e 0xf4c2cc87c68033 0x20dc40e850f0c96)) (q (w 0x1a7c0368b690fe2 0x20cc0cb80150c0a 0x10e40438557107a 0x20bc0ee819b006a) (w 0x1a6c00780011082 0x5441318854803b 0x259c1ae83fb00e6 0x248c366827e803f))) (q (q (w 0x19c34f8b41003e 0x15ec31a800d03ae 0x1fd201bc35d0d36 0x65c00a806d0eea) (w 0x10e4043855701e6 0x81202cc7990b02 0x1c846318059003e 0x1c35287dd0dea)) (q (w 0x17fc34f899c803f 0x79c0b340638c0a 0x1e6402c80f3024e 0xe8c020871080b3) (w 0x2592020c35d000a 0x61c32780410d3e 0x259c2c2885503e6 0x1c843d48059040a)))) (q (q (q (w 0x1f743e887db005a 0x18c00386a5003e 0x484030401f806e 0x65c00a806d1016) (w 0x21c2ab80f30232 0xd43cc85810872 0x18c00f8201005b 0x3c000801d006e)) (q (w 0x1a8c02a401d8032 0x24640b987fe803f 0x3cc3518015005a 0x10e4043855700c6) (w 0x25400687990b02 0x3c00c801d003e 0x14140ef82c0802b 0x282c1cb83f50742))) (q (q (w 0x1db4014831f082a 0x1f2c3e889e10fba 0x7632586a50fb2 0x1b3400fc13b168d) (w 0x20dc0198829005b 0xce34d88410d3e 0x1a6c4208b8d106d 0x20f435287d114c2)) (q (w 0x8c34f86090066 0x400c8015001e 0x13412a885c8047 0x3804572807904c6) (w 0xfec0ff819d02a2 0x1c84239803d000e 0x1f444f087dd0e7a 0xce1ae86090d4a)))))) (q (q (q (q (q (w 0x24b41318079109d 0xcc016835d02a2 0x2b92019c473007a 0x11cc01e8e01009a) (w 0x1a943ee873d0e42 0x268412a816d0c12 0x95c71640338066 0xf40f4848715c6)) (q (w 0xe5c3ed87a908e6 0x1a943ee876d03fe 0x98c42640358c12 0xfec01a86a302a2) (w 0x8c34f803302a6 0x3c00c869b002a 0xcc15540378002 0xb401b869b0d3e))) (q (q (w 0x5400c80230002 0x1a7c019839f001e 0x8c34d800f0002 0x2bc2016c019002a) (w 0xce0ff8aa30b0a 0xc405a84c10081 0xbc431864b163a 0x1f44040815b0466)) (q (w 0x32cc3ed87830e7a 0x1e43ee876d0066 0x1a943ec87cb026a 0xbe239803d0c12) (w 0xbc34f858510b9 0x11cc09a803d00f2 0x182435287d90f96 0x4d43518052805f)))) (q (q (q (w 0x1a943ec87cb08e6 0x4e2018c02f0c12 0x89c18489190022 0x1cb407980e50512) (w 0x193c06b8e0115ca 0xaac2c2870503e6 0x204003802f0062 0x1f7439e8721007a)) (q (w 0x11cc09a87db0f52 0x182435287d90f96 0x161402e820a8023 0x4016801100ca) (w 0x1f6c3d4800f000e 0x5430480230d4a 0x98c42c40118032 0x18241fd802502a2))) (q (q (w 0x961ae8473007a 0x944938885003d 0x121c39780dc803f 0x3942c288590c9e) (w 0x2040148e0102d6 0x1c843b68473007a 0x263430486a50fba 0x15ec34f89830d36)) (q (w 0x11c0e8841c804b 0x2214014c1d30276 0x7c4878025124e 0x1a7c4c6898300ae) (w 0x4405980010af6 0x8c35287d113c2 0x1a6c00c80150c12 0x1824078401f801e))))) (q (q (q (q (w 0x8c34f89828047 0x54007857b1312 0x5600f80110032 0x4400a857b02dd) (w 0x1c00881f5001e 0x1e45dd4011801e 0x1c49d8831002b 0x1c01a8bba803f)) (q (w 0x8c436680288047 0x6400f804b0046 0x5c0dd80071062 0x4008800d001e) (w 0x1a740ea80ee803f 0x8e40ff819715ca 0x7c4bf803b0d7e 0x5c03787dd0e42))) (q (q (w 0x20c400c8673001a 0x400780070022 0x8c418f8050801b 0xc5a00fc00712f6) (w 0x5ac14580030262 0x1ac6e281968047 0x2e4404820f0046 0x9a41198211035e)) (q (w 0x1dc70a860d0312 0x7cc5d1864f0082 0x21ec00f858510ae 0x1db449d81bb00b6) (w 0x27843ee873d0e42 0x1a943ed87a90fa2 0x64006897b0c0a 0x3c00380111062)))) (q (q (q (w 0x46c640401f8002 0x1ec589805f0b12 0x7cc4048167023e 0x41c42b81af0012) (w 0x744119821101e6 0x8c41158227013e 0x1c843508077003a 0x1f444f087dd0e7a)) (q (w 0x344bd86050d4a 0x1c00888310032 0x763578001001e 0x12c00f8015002d) (w 0x6449d81bb003a 0x3c00380111062 0x193c06740158002 0x215c1c5839d078a))) (q (q (w 0x98c1fa8ad91b02 0x8c40a881ff063e 0x1f74390876d1276 0x1c41886050d4a) (w 0xe2418b401786ba 0x19ec34081b30006 0x1af403b86490cd6 0x193c2e285890d32)) (q (w 0x18bc42b819703e6 0x1b0c2c281cf1056 0x24ec0dd80170092 0x1f6c3d487dd0e42) (w 0x181435287d90f96 0x20c400c800d12f6 0x1c00a897f0002 0x25fc0638011001e)))))))) (q (q (q (q (q (w 0x440078007002a 0x3c003801100fa 0xe06480a68003 0x51c0d482b10185) (w 0xa4c0488a09044a 0xe4c0a580fa801b 0x411e80b7056a 0x1a1c278800c801f)) (q (w 0x145400780090292 0x360cc81130482 0x427b81091221 0x3c01581ca801f) (w 0x21fc00085e5035a 0x65c0068c3b008a 0x44c10d81430aea 0x3e00085e50282))) (q (q (w 0x894333851d0025 0x70410186a90d56 0x30ec1b4810d0316 0x40cb81130042) (w 0x62c28e82248023 0x6b409683690056 0x65c008800d1876 0x3600081130aea)) (q (w 0x292008c0011251 0x156400740138b0a 0x5040218880801f 0xed443940158d3e) (w 0x5040078015031e 0x441a8013014a 0x161434f800c801f 0x3c41a8559014a)))) (q (q (q (w 0x25cc00089950002 0x3600089810002 0x3e000805b1221 0x34000801390fe) (w 0x22006c0011302 0x561208557046a 0x2a00bc001132d 0x50c0a7819703ee)) (q (w 0x5c41a81130ab2 0x8fc61d400b8002 0x86c2ac8145128e 0x20d400cc0010226) (w 0x25ca005c0010016 0x4494800b0002 0x41c0d280148017 0x5600b814f0b02))) (q (q (w 0x27840ce807310b5 0x7600086a50fa2 0xaa41b081b106c5 0x307c0d1401f8792) (w 0x7c37a822d0fde 0x2a8c20182c90736 0x44c883c903fe 0x3dc0278732803f)) (q (w 0x2ebc1b08363152a 0x1dac4e689e101b2 0x26444b1801f0ece 0x746f9885b0bca) (w 0xf2400a80170b0a 0x14488800101a6 0x6ac082401d8002 0x1ea406c88d301ee))))) (q (q (q (q (w 0x3400e800a803f 0x7a005c00112e6 0x24a2006c0d901ea 0x44c080010016) (w 0x2e00089730d46 0x215200ec1430141 0x904485887905ce 0x4fc09680090732)) (q (w 0x44c00e811f0292 0x7e0a180190ab2 0x860c281b90259 0x4b400481b90135) (w 0x44c0108149027e 0x7c010c1430ab2 0x2412089450252 0x50400e8149027e))) (q (q (w 0x15640a180190042 0x2600086730226 0x3fa00cc0011069 0x64004869f0c0a) (w 0x1a7c440401d8016 0x1f2c0c1819f028a 0x22f43ec803903b2 0x142403784430196)) (q (w 0x24302801d08e6 0x44c10d81990ab2 0x26000800b0032 0x258a00cc00110fd) (w 0x3c00c8001002a 0xfc013891a801f 0x180c3e889e1033a 0x584069800f18ae)))) (q (q (q (w 0x400586730012 0x44c0800112e6 0x44b986a30022 0x81c0da841a8013) (w 0x1b340b1400b82f2 0x6d2007c13b015e 0x3e0bd800f0152 0x4a008c0010321)) (q (w 0x2a009c0010d46 0x6c05486d3015e 0x8ec06488650006 0x98c000885a8007) (w 0x258a001c0c90006 0x1f2c09a800d0002 0x1f743ed87d90e42 0x5c00789450d4a))) (q (q (w 0x1abc00a800303e6 0x4400986a3000a 0x1a8c48880010012 0xe00089810002) (w 0x241fd80d30325 0x44c080010006 0x5a001c00112e6 0x265c2bd8003000e)) (w 0x5f40fe40038002 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h60 h64 h106 h110 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3903,(R u1 Z3 1),(R u1 Z3 1)⟩,Z797,(R (R Z1628 u28 28) u64 64),Z2657⟩,⟨⟨Z161,Z3974,Z161,Z161⟩,Z999,(R Z1842 u44 44),(R Z2881 u64 64)⟩,⟨⟨(R u106 Z489 106),(R (R Z4048 u26 26) u62 62),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1167 85),Z2022,Z3372⟩,⟨⟨Z612,(R Z4133 u50 50),Z612,Z612⟩,Z1437,(R u110 (R u106 Z2372 106) 110),Z3656⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z823,Z1656,(R Z2697 u124 124)⟩,⟨⟨Z184,Z3991,Z184,Z184⟩,Z1038,(R u37 Z1878 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z515,Z4066,Z515,Z515⟩,Z1201,Z2049,Z3439⟩,⟨⟨(R Z669 u69 69),Z4153,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1525 u26 26) u62 62),Z2409,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u106 Z1758 106),Z2797⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,(R u85 Z1073 85),(R u37 Z1911 37),Z3293⟩,⟨⟨Z543,Z4086,Z543,Z543⟩,Z1225,Z2170,Z3519⟩,⟨Z747,Z1554,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,Z1799,Z2839⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R u85 Z1109 85),Z1983,Z3319⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2262 106),Z3604⟩,⟨Z781,Z1584,(R (R Z2592 u113 113) u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,Z808,Z1634,(R u60 Z2667 60)⟩,⟨⟨Z172,(R Z3979 u62 62),Z172,Z172⟩,(R Z1014 u28 28),Z1846,Z2903⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,(R u85 Z1171 85),Z2028,Z3388⟩,⟨⟨Z616,Z4137,Z616,Z616⟩,Z1447,Z2382,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,Z830,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z190,Z3997,Z190,Z190⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u110 Z3200 110)⟩,⟨⟨Z519,(R Z4071 u50 50),Z519,Z519⟩,Z1206,Z2053,Z3488⟩,⟨⟨Z683,(R Z4159 u62 62),Z683,Z683⟩,Z1533,Z2416,Z3762⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z930,Z1771,Z2806⟩,⟨⟨Z336,Z4016,Z336,Z336⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z3300⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,Z1229,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3525⟩,⟨Z764,Z1560,(R (R Z2460 u44 44) u64 64),Z3828⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,Z972,Z1809,Z2850⟩,⟨⟨(R u1 Z417 1),(R Z4034 u26 26),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,(R u101 Z1995 101),Z3325⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4109,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u123 Z1386 123),Z2276,Z3616⟩,⟨Z785,Z1588,(R (R Z2615 u49 49) u59 59),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,Z1641,Z2679⟩,⟨⟨Z176,(R Z3983 u26 26),Z176,Z176⟩,Z1026,Z1864,Z2908⟩,⟨⟨(R u106 Z500 106),(R Z4057 u50 50),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1189,Z2033,Z3417⟩,⟨⟨Z645,(R Z4142 u50 50),Z645,Z645⟩,(R u85 Z1475 85),Z2387,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z868 65) 85),Z1712,Z2769⟩,⟨⟨Z287,(R Z4001 u50 50),Z287,Z287⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z3231⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,Z1216,Z2058,Z3501⟩,⟨⟨(R Z697 u46 46),Z4164,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1540,Z2424,Z3787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,Z1782,Z2814⟩,⟨⟨(R Z349 u69 69),Z4020,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),Z1958,Z3310⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,Z1331,(R u123 Z2206 123),Z3550⟩,⟨Z773,Z1571,Z2486,Z3858⟩⟩,⟨⟨⟨Z151,Z3965,Z151,Z151⟩,Z983,Z1817,Z2858⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4038 u26 26),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3335⟩,⟨⟨Z597,Z4124,Z597,Z597⟩,Z1422,(R u101 Z2317 101),Z3632⟩,⟨Z789,Z1596,(R (R Z2620 u49 49) u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,Z1651,Z2686⟩,⟨⟨Z180,Z3987,Z180,Z180⟩,Z1033,Z1868,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u106 Z504 106),Z4061,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1196,Z2045,Z3432⟩,⟨⟨Z657,(R Z4147 u50 50),Z657,Z657⟩,Z1500,Z2392,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,Z920,(R u106 Z1752 106),Z2792⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,Z1220,(R u110 (R u106 Z2156 106) 110),Z3510⟩,⟨(R u110 Z713 110),Z1544,Z2429,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,Z1791,Z2830⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R Z3315 u124 124)⟩,⟨⟨Z558,(R Z4100 u62 62),Z558,Z558⟩,(R (R Z1339 u89 89) u122 122),(R u106 Z2253 106),Z3578⟩,⟨Z777,Z1579,Z2586,Z3862⟩⟩,⟨⟨⟨Z157,Z3969,Z157,Z157⟩,Z988,Z1828,Z2869⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4043 u26 26),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,(R u85 Z1156 85),Z2016,Z3351⟩,⟨⟨Z601,Z4128,Z601,Z601⟩,Z1428,(R u110 (R u106 Z2366 106) 110),Z3645⟩,⟨Z793,Z1601,Z2653,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R (R Z1629 u28 28) u64 64),(R u60 Z2664 60)⟩,⟨⟨Z162,Z3975,Z162,Z162⟩,Z1008,(R Z1843 u44 44),(R Z2884 u64 64)⟩,⟨⟨Z491,(R Z4049 u26 26),Z491,Z491⟩,(R u85 Z1168 85),Z2023,Z3378⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,(R Z1442 u124 124),(R u110 (R u106 Z2373 106) 110),Z3658⟩⟩,⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z825,Z1657,(R Z2698 u124 124)⟩,⟨⟨Z185,Z3992,Z185,Z185⟩,Z1039,(R u37 Z1879 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,Z1202,Z2050,Z3458⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,Z1527,Z2411,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3940,(R u65 Z70 65),(R u65 Z70 65)⟩,Z925,Z1761,Z2802⟩,⟨⟨Z333,(R Z4013 u62 62),Z333,Z333⟩,(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1933 101) 110),Z3294⟩,⟨⟨Z544,(R Z4087 u50 50),Z544,Z544⟩,Z1226,Z2188,Z3521⟩,⟨Z748,Z1557,(R (R Z2457 u44 44) u46 46),Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,Z1800,Z2840⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z3321⟩,⟨⟨Z566,(R Z4106 u50 50),Z566,Z566⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2264 106),Z3612⟩,⟨Z782,Z1585,(R Z2593 u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3909,(R u1 Z16 1),(R u1 Z16 1)⟩,Z809,Z1635,Z2674⟩,⟨⟨Z173,Z3980,Z173,Z173⟩,(R Z1015 u28 28),Z1848,Z2904⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1180,Z2029,Z3394⟩,⟨⟨Z617,(R Z4139 u62 62),Z617,Z617⟩,(R u21 Z1449 21),Z2383,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z191,Z3998,Z191,Z191⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u110 Z3204 110)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,Z1213,Z2054,Z3491⟩,⟨⟨Z692,Z4160,Z692,Z692⟩,Z1537,Z2417,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3944 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,Z932,Z1773,Z2811⟩,⟨⟨Z343,(R Z4017 u26 26),Z343,Z343⟩,(R u21 Z1080 21),(R u110 (R u101 Z1939 101) 110),Z3304⟩,⟨⟨Z548,Z4091,Z548,Z548⟩,Z1230,(R (R Z2195 u44 44) u59 59),Z3543⟩,⟨Z766,Z1562,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3829⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,Z979,Z1812,Z2852⟩,⟨⟨(R u65 Z434 65),(R Z4035 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3327⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4110,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u123 Z1387 123),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3618⟩,⟨Z786,Z1589,(R (R Z2616 u49 49) u59 59),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z813,Z1646,Z2680⟩,⟨⟨Z177,(R Z3984 u26 26),Z177,Z177⟩,Z1027,Z1865,Z2909⟩,⟨⟨(R u106 Z501 106),Z4058,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1191,Z2042,Z3418⟩,⟨⟨Z647,(R Z4143 u50 50),Z647,Z647⟩,(R u85 Z1481 85),Z2388,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R (R Z1737 u42 42) u50 50),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z288,(R Z4002 u50 50),Z288,Z288⟩,(R u85 Z1061 85),(R u101 Z1896 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z531,(R Z4077 u62 62),Z531,Z531⟩,Z1217,Z2059,Z3505⟩,⟨⟨Z699,(R Z4167 u62 62),Z699,Z699⟩,Z1541,Z2426,Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3948,(R u1 Z104 1),(R u1 Z104 1)⟩,Z944,Z1785,Z2815⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,(R u21 Z1086 21),(R u37 Z1959 37),(R Z3311 u124 124)⟩,⟨⟨Z555,Z4095,Z555,Z555⟩,(R (R Z1336 u89 89) u122 122),(R Z2218 u105 105),Z3572⟩,⟨Z774,Z1572,Z2579,Z3859⟩⟩,⟨⟨⟨Z152,Z3966,Z152,Z152⟩,Z984,Z1818,Z2859⟩,⟨⟨Z459,(R Z4040 u26 26),Z459,Z459⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3337⟩,⟨⟨Z598,(R Z4125 u50 50),Z598,Z598⟩,Z1423,(R u110 (R u106 Z2356 106) 110),Z3635⟩,⟨Z790,Z1598,(R Z2643 u113 113),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z820,Z1653,Z2689⟩,⟨⟨Z181,Z3988,Z181,Z181⟩,Z1034,Z1869,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u106 Z505 106),(R Z4063 u62 62),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1197,Z2046,Z3434⟩,⟨⟨(R Z665 u69 69),Z4149,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1503,Z2394,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3935,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u106 Z1753 106),Z2793⟩,⟨⟨Z300,Z4007,Z300,Z300⟩,(R u85 Z1066 85),Z1905,Z3247⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,Z1221,(R u106 Z2158 106),Z3512⟩,⟨(R u110 Z715 110),Z1545,Z2430,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3953 u50 50),(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,Z1796,Z2832⟩,⟨⟨Z401,(R Z4026 u50 50),Z401,Z401⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R Z3316 u124 124)⟩,⟨⟨Z559,Z4101,Z559,Z559⟩,(R Z1340 u122 122),Z2254,Z3579⟩,⟨Z778,Z1580,(R (R Z2588 u113 113) u122 122),Z3863⟩⟩,⟨⟨⟨Z158,Z3971,Z158,Z158⟩,Z989,Z1837,Z2875⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4044 u26 26),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u85 Z1157 85),Z2017,Z3352⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,Z1431,(R u110 (R u106 Z2367 106) 110),Z3651⟩,⟨Z794,Z1606,Z2654,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,Z805,(R (R Z1631 u28 28) u64 64),(R u60 Z2665 60)⟩,⟨⟨Z163,Z3976,Z163,Z163⟩,(R Z1011 u28 28),(R Z1844 u44 44),(R Z2885 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4050,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1169 85),Z2025,Z3380⟩,⟨⟨Z614,Z4135,Z614,Z614⟩,(R Z1444 u124 124),(R u110 (R u106 Z2374 106) 110),Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3923 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z827,Z1658,Z2700⟩,⟨⟨Z186,Z3993,Z186,Z186⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z517,Z4069,Z517,Z517⟩,Z1203,Z2051,Z3465⟩,⟨⟨Z672,Z4155,Z672,Z672⟩,Z1530,Z2413,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,Z1765,Z2803⟩,⟨⟨Z334,(R Z4014 u62 62),Z334,Z334⟩,Z1076,(R u101 Z1935 101),Z3298⟩,⟨⟨Z545,(R Z4088 u50 50),Z545,Z545⟩,Z1227,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3522⟩,⟨Z757,Z1558,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3959 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1801,Z2841⟩,⟨⟨(R u1 Z408 1),(R Z4032 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3322⟩,⟨⟨Z567,Z4107,Z567,Z567⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2267,Z3613⟩,⟨Z783,Z1586,Z2594,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3910 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,Z1637,Z2676⟩,⟨⟨Z174,Z3981,Z174,Z174⟩,Z1021,Z1854,Z2906⟩,⟨⟨(R u106 Z498 106),Z4055,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1182,Z2030,Z3399⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,(R u21 Z1461 21),Z2385,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1049 21),(R u101 Z1892 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z521,Z4073,Z521,Z521⟩,Z1214,Z2056,Z3495⟩,⟨⟨(R Z693 u46 46),Z4161,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1538,Z2418,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,Z1774,Z2812⟩,⟨⟨Z344,Z4018,Z344,Z344⟩,(R u21 Z1081 21),(R u110 (R u101 Z1940 101) 110),Z3305⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,Z1232,(R (R Z2196 u41 41) u59 59),Z3545⟩,⟨Z771,Z1563,(R u110 Z2465 110),Z3830⟩⟩,⟨⟨⟨Z149,Z3963,Z149,Z149⟩,Z981,Z1813,Z2854⟩,⟨⟨(R u65 Z437 65),(R Z4036 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z3328⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4112 u62 62),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1388 u89 89),(R u110 (R u101 Z2304 101) 110),Z3619⟩,⟨Z787,Z1591,(R (R Z2618 u49 49) u59 59),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z814,Z1647,Z2683⟩,⟨⟨Z178,Z3985,Z178,Z178⟩,Z1028,Z1866,Z2910⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,Z1193,Z2043,Z3425⟩,⟨⟨Z648,(R Z4144 u50 50),Z648,Z648⟩,(R u85 Z1487 85),Z2389,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3932 u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z906 u50 50),(R u106 Z1749 106),Z2790⟩,⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,Z1218,Z2061,Z3506⟩,⟨Z702,Z1542,Z2427,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,Z1787,Z2824⟩,⟨⟨Z363,Z4022,Z363,Z363⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R Z3312 u124 124)⟩,⟨⟨Z556,Z4096,Z556,Z556⟩,(R (R Z1337 u89 89) u122 122),(R u106 Z2250 106),Z3575⟩,⟨Z775,Z1574,Z2580,Z3860⟩⟩,⟨⟨⟨Z155,Z3967,Z155,Z155⟩,Z985,Z1824,Z2862⟩,⟨⟨Z460,(R Z4041 u26 26),Z460,Z460⟩,(R u21 Z1144 21),Z2009,Z3339⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,Z1425,(R u110 (R u106 Z2361 106) 110),Z3639⟩,⟨Z791,Z1599,Z2647,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z821,Z1654,Z2692⟩,⟨⟨Z182,Z3989,Z182,Z182⟩,Z1036,Z1870,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z506,Z4064,Z506,Z506⟩,Z1199,Z2047,Z3436⟩,⟨⟨(R Z666 u69 69),Z4150,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1514,Z2399,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3936,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,Z1754,Z2794⟩,⟨⟨(R Z322 u5 5),Z4008,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R Z3261 u125 125)⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,Z1222,(R u110 (R u106 Z2161 106) 110),Z3515⟩,⟨Z718,Z1550,Z2435,Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,Z959,Z1797,Z2837⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z3317⟩,⟨⟨Z560,Z4102,Z560,Z560⟩,Z1341,Z2258,Z3591⟩,⟨Z779,Z1582,(R (R Z2589 u113 113) u122 122),Z3864⟩⟩,⟨⟨⟨Z159,Z3972,Z159,Z159⟩,Z995,(R Z1839 u44 44),Z2878⟩,⟨⟨Z486,(R Z4045 u26 26),Z486,Z486⟩,(R u85 Z1159 85),Z2019,Z3353⟩,⟨⟨Z610,(R Z4131 u62 62),Z610,Z610⟩,Z1432,(R u110 (R u106 Z2368 106) 110),Z3652⟩,⟨Z795,Z1608,(R u60 Z2655 60),(R Z3901 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3906,(R u1 Z10 1),(R u1 Z10 1)⟩,Z806,(R (R Z1632 u28 28) u64 64),Z2666⟩,⟨⟨Z164,Z3977,Z164,Z164⟩,(R Z1013 u28 28),Z1845,Z2890⟩,⟨⟨(R u106 Z495 106),Z4051,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1170 85),Z2026,Z3384⟩,⟨⟨Z615,Z4136,Z615,Z615⟩,(R Z1445 u124 124),(R u110 Z2379 110),Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z829,Z1659,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3994,Z187,Z187⟩,Z1041,(R u101 Z1889 101),(R u110 Z3198 110)⟩,⟨⟨Z518,Z4070,Z518,Z518⟩,Z1205,Z2052,Z3467⟩,⟨⟨Z674,(R Z4158 u62 62),Z674,Z674⟩,Z1532,Z2415,Z3761⟩⟩,⟨⟨⟨Z87,Z3942,Z87,Z87⟩,Z929,Z1770,Z2804⟩,⟨⟨Z335,Z4015,Z335,Z335⟩,(R u21 Z1077 21),(R u110 (R u101 Z1936 101) 110),Z3299⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,Z1228,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3524⟩,⟨Z761,Z1559,(R (R Z2459 u46 46) u64 64),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1808,Z2842⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z3323⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4108,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R Z2274 u124 124),Z3614⟩,⟨Z784,Z1587,Z2613,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1639,Z2677⟩,⟨⟨Z175,Z3982,Z175,Z175⟩,Z1022,Z1861,Z2907⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1187,Z2031,Z3415⟩,⟨⟨Z625,(R Z4141 u50 50),Z625,Z625⟩,(R (R Z1470 u25 25) u61 61),Z2386,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3928,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2753⟩,⟨⟨Z284,Z4000,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z3211⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1215,Z2057,Z3500⟩,⟨⟨(R Z695 u46 46),(R Z4163 u62 62),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1539,Z2421,Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3946,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1775,Z2813⟩,⟨⟨Z346,Z4019,Z346,Z346⟩,(R u21 Z1083 21),(R u101 Z1941 101),Z3306⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,Z1328,(R u123 Z2204 123),Z3546⟩,⟨Z772,Z1566,(R u110 Z2475 110),Z3854⟩⟩,⟨⟨⟨Z150,(R Z3964 u26 26),Z150,Z150⟩,Z982,Z1814,Z2855⟩,⟨⟨(R u65 Z443 65),(R Z4037 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1132 21),(R u101 Z1998 101),Z3333⟩,⟨⟨Z596,Z4113,Z596,Z596⟩,Z1421,(R u110 (R u101 Z2311 101) 110),Z3620⟩,⟨Z788,Z1595,(R Z2619 u59 59),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3916 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z815,Z1650,Z2685⟩,⟨⟨Z179,Z3986,Z179,Z179⟩,Z1029,Z1867,Z2911⟩,⟨⟨(R u106 Z503 106),Z4060,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1195,Z2044,Z3427⟩,⟨⟨Z656,(R (R Z4146 u50 50) u62 62),Z656,Z656⟩,(R (R Z1496 u89 89) u125 125),Z2390,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z908 u26 26) u50 50),Z1750,Z2791⟩,⟨⟨(R Z297 u69 69),Z4004,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z534,Z4079,Z534,Z534⟩,Z1219,(R u110 (R u106 Z2154 106) 110),Z3508⟩,⟨(R u110 Z706 110),Z1543,Z2428,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,Z1788,Z2829⟩,⟨⟨Z378,Z4024,Z378,Z378⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R Z3313 u124 124)⟩,⟨⟨Z557,(R Z4099 u62 62),Z557,Z557⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z2251 106),Z3577⟩,⟨Z776,Z1577,Z2583,Z3861⟩⟩,⟨⟨⟨Z156,Z3968,Z156,Z156⟩,Z986,Z1825,Z2865⟩,⟨⟨Z470,(R (R Z4042 u26 26) u50 50),Z470,Z470⟩,Z1154,Z2011,Z3341⟩,⟨⟨Z600,Z4127,Z600,Z600⟩,Z1426,(R u110 (R u106 Z2362 106) 110),Z3641⟩,⟨Z792,Z1600,(R u60 Z2652 60),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z822,Z1655,(R Z2695 u124 124)⟩,⟨⟨Z183,Z3990,Z183,Z183⟩,Z1037,(R u37 Z1874 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,Z1200,Z2048,Z3437⟩,⟨⟨(R Z668 u69 69),(R Z4152 u62 62),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1522 u26 26) u62 62),Z2401,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3938 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R u106 Z1755 106),Z2796⟩,⟨⟨(R Z323 u5 5),Z4009,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1069 85),(R u37 Z1908 37),Z3292⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,Z1223,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3517⟩,⟨Z724,Z1553,Z2444,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,Z1798,Z2838⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,(R u85 Z1108 85),(R u37 Z1972 37),Z3318⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,Z1358,(R u106 Z2260 106),Z3602⟩,⟨Z780,Z1583,(R (R Z2591 u113 113) u122 122),Z3866⟩⟩,⟨⟨⟨Z160,(R Z3973 u50 50),Z160,Z160⟩,Z996,(R Z1840 u44 44),(R Z2880 u64 64)⟩,⟨⟨Z488,(R Z4046 u26 26),Z488,Z488⟩,(R u85 Z1166 85),Z2020,Z3359⟩,⟨⟨Z611,Z4132,Z611,Z611⟩,Z1434,(R u110 Z2371 110),Z3654⟩,⟨Z796,Z1614,(R u60 Z2656 60),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
