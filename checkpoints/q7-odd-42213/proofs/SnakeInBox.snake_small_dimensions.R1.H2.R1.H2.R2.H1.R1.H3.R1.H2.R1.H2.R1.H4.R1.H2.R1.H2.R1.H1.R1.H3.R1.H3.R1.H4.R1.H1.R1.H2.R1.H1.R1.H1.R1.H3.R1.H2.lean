import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (node (lf 6912532487) (lf 138555109113976) (lf 6912532487) (lf 6912532487)) (lf 1044949476249747592) (lf 66528037642341)) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 114912858284177) (lf 62129856897071)) (node (node (lf 12147990677) (lf 139648580960286) (lf 12147990677) (lf 12147990677)) (lf 171531867422760) (lf 14967087323) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 9371954918371161129118) (lf 140204578824415))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 6241755205) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 8855446076609906966672) (lf 140203773255855)) (node (node (lf 10805747849) (lf 15302156388) (lf 10805747849) (lf 10805747849)) (lf 33538661785629) (lf 68725987057693) (lf 7986798679)) (node (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 15369543813) (lf 123709823778976) (lf 3391749))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 7674638256168252850316) (lf 139647641436176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686353) (lf 120960373522580) (lf 132507057660081)) (node (node (lf 120407194820755) (lf 11274838056) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 9298167940976811278492) (lf 2056315)) (node (node (lf 15100813457) (lf 139652339056726) (lf 15100813457) (lf 15100813457)) (lf 127007083520135) (lf 130307497435301) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3375473) (lf 110510650499207) (lf 110510650499207)) (lf 90673421238059478307602444) (lf 1712209) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 139648446742556) (lf 29139004465171) (lf 29139004465171)) (lf 103915996995749) (lf 135804653068487) (lf 1007715)) (node (node (lf 85837127663781805736230924) (lf 117659824472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1144019321196232862) (lf 123710025195679) (lf 14020088513050138345532)) (node (node (lf 55528894341157) (lf 15772467302) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527523827993837576) (lf 9076870068535266394278) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 1679555) (lf 66527500738601)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 2080563207) (lf 12080930868) (lf 2080563207) (lf 2080563207)) (lf 12819341499) (lf 14967070931) (lf 8121131061)) (node (node (lf 105014032031895) (lf 1925187) (lf 105014032031895) (lf 105014032031895)) (lf 1613893) (lf 53332287299617) (lf 1148555360443678910))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 14027432133) (lf 136905372803301)) (node (node (lf 113811198828687) (lf 10939924496) (lf 113811198828687) (lf 113811198828687)) (lf 11215841098488869093392) (lf 6107619411) (lf 62129856946281)) (node (node (lf 10738647176) (lf 1925155) (lf 10738647176) (lf 10738647176)) (lf 11658617006051033448476) (lf 139103322218715) (lf 16712130791)) (node (node (lf 10805829777) (lf 15772221512) (lf 10805829777) (lf 10805829777)) (lf 56630151028807) (lf 8634112179769926238370) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 7449731087) (lf 909419)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 48934106587207) (lf 8892402629997261095088)) (node (node (lf 981886983818403986) (lf 123156577386536) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341883) (lf 53332690001999) (lf 8523833435)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 7896134315035445444742) (lf 1062975421309026468) (lf 3522847))) (node (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (lf 15906250925) (lf 53331750412305) (lf 132507057823949)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (lf 99517749035156) (lf 999917328870719638) (lf 811059)) (node (node (lf 121506572230797) (lf 12080472116) (lf 121506572230797) (lf 121506572230797)) (lf 12685025441) (lf 140202833862863) (lf 139105000063196)) (node (node (lf 99517145063557) (lf 139653412798566) (lf 99517145063557) (lf 99517145063557)) (lf 110514274869385) (lf 9076870067985174806694) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (lf 1035920284480454790) (lf 1794255) (lf 62129453998121)) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 14429642899) (lf 1597603) (lf 14429642899) (lf 14429642899)) (lf 16845889723) (lf 16846119067) (lf 2023543)) (node (node (lf 8191075032088930599054) (lf 16107724912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 11953940561512599404548) (lf 12986944728738600452128) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 14832738501) (lf 136904835899561)) (node (node (lf 927837191354310790) (lf 13087408144) (lf 927837191354310790) (lf 927837191354310790)) (lf 16174686383) (lf 1728659) (lf 111225344864161882050265136)) (node (node (lf 32437673631771) (lf 16107462768) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 16980386013) (lf 16577781975)) (node (node (lf 123705863954577) (lf 139651399532616) (lf 123705863954577) (lf 123705863954577)) (lf 56630687883271) (lf 107598678076773038304280612) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 16040730831) (lf 1925347)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 52232641372183) (lf 974965)) (node (node (lf 51129505521691) (lf 15771959336) (lf 51129505521691) (lf 51129505521691)) (lf 8523341855) (lf 69825498701855) (lf 16980598971)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (lf 48933166964805) (lf 108203214782563847118798918) (lf 3195179))) (node (node (node (lf 110512261111941) (lf 3473779) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 53331750395921) (lf 139104127590605)) (node (node (lf 12147925139) (lf 117658348077086) (lf 12147925139) (lf 12147925139)) (lf 516119) (lf 53332287348809) (lf 2023651)) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (lf 104466222547104) (lf 122610245099679) (lf 139104060407996)) (node (node (lf 125905692565637) (lf 16644923512) (lf 125905692565637) (lf 125905692565637)) (lf 128107132035269) (lf 57731273498697) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (lf 3288670247) (lf 1053962173398220994) (lf 128108608659657)) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 963857191810515078) (lf 14362632278) (lf 963857191810515078) (lf 963857191810515078)) (lf 1548349) (lf 53332555816989) (lf 991351)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 13490495621) (lf 123709890896033) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 14832738445) (lf 132506789159081)) (node (node (lf 114909770817673) (lf 126453501706256) (lf 114909770817673) (lf 114909770817673)) (lf 16174686381) (lf 14832672917) (lf 132507192074417)) (node (node (lf 87421711769747) (lf 16912769148) (lf 87421711769747) (lf 87421711769747)) (lf 12684992669) (lf 139103322218653) (lf 16712122600)) (node (node (lf 15100813469) (lf 15772336214) (lf 15100813469) (lf 15100813469)) (lf 127007486189767) (lf 125909316706469) (lf 3375389))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (lf 3020201997) (lf 13893165199) (lf 62129722662989)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 4094074917) (lf 103367511405016791359471638) (lf 958515)) (node (node (lf 51131384602653) (lf 139649252048936) (lf 51131384602653) (lf 51131384602653)) (lf 17114325167) (lf 52232641437727) (lf 68727732019261)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 108203214782563297027211302) (lf 3326251))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 62127843385361) (lf 9298226494919463764140)) (node (node (lf 12147925125) (lf 15771877406) (lf 12147925125) (lf 12147925125)) (lf 434217) (lf 1794139) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 14362001475) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 565315) (lf 140202699579551) (lf 14093884496544902398014)) (node (node (lf 8412526040113556504708) (lf 17047576702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1044949476249747652) (lf 62129454243881) (lf 3350935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 139654620758136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1044949476249731208) (lf 62129454227529)) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 132506252353743) (lf 69826572574799)) (node (node (lf 12147925125) (lf 11274616867) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 14832853203) (lf 1126035161941164210)) (node (node (lf 86441664369572614550765582) (lf 15302418532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1630403) (lf 9371950412022486253726) (lf 140204578693311))) (node (node (node (lf 78582687194285503361908741) (lf 3490135) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 92919941079177) (lf 7315497029) (lf 136904835915977)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 8855446076609906933904) (lf 8855513644349823500462)) (node (node (lf 87970997764232) (lf 15435874339) (lf 87970997764232) (lf 87970997764232)) (lf 68723570810925) (lf 68725718491165) (lf 974951)) (node (node (lf 88521357631633) (lf 125357748158536) (lf 88521357631633) (lf 88521357631633)) (lf 8412634141899923931268) (lf 6913040483) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3424613) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 7449747535) (lf 9150666052579047833768)) (node (node (lf 7674638256168252850312) (lf 86871887822876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 14765555860) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 13087604776) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298010295745849426076) (lf 1826911) (lf 8523849851)) (node (node (lf 1843361) (lf 125359358771296) (lf 1843361) (lf 1843361)) (lf 127008023109831) (lf 1062977070778040516) (lf 3440927))) (node (node (node (lf 11342520455) (lf 3408241) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 29139004465157) (lf 10603487262) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 122609976533143) (lf 1007699)) (node (node (lf 88521223397525) (lf 123157382692916) (lf 88521223397525) (lf 88521223397525)) (lf 12819341489) (lf 123710025162959) (lf 114852565098911132447113276)) (node (node (lf 55528894275589) (lf 131956831289446) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527527676485877768) (lf 8781695141208057757862) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 1794253) (lf 57731139051561)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 5838725143) (lf 548899) (lf 5838725143) (lf 5838725143)) (lf 12685107355) (lf 16846151899) (lf 8389566565)) (node (node (lf 122606218076303) (lf 1597547) (lf 122606218076303) (lf 122606218076303)) (lf 55530505183301) (lf 12986944728738600517712) (lf 1148555360443547838))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 128104984289445) (lf 14832771277) (lf 132506789388489)) (node (node (lf 927828394321764486) (lf 92368640737296) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702697) (lf 5839151123) (lf 62129856946257)) (node (node (lf 10738630792) (lf 1335403) (lf 10738630792) (lf 10738630792)) (lf 12685107381) (lf 16980353243) (lf 16712130775)) (node (node (lf 1319071) (lf 131954818023496) (lf 1319071) (lf 1319071)) (lf 56630687899719) (lf 1876069) (lf 3326221))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 100949364644900102929432590) (lf 876643)) (node (node (lf 82814444134824463330082835) (lf 98966515908636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 483379) (lf 52232775721031) (lf 1085498367919390896)) (node (node (lf 981886983952621714) (lf 125355600674856) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 69825498701911) (lf 8523833403)) (node (node (lf 319523) (lf 131956428636256) (lf 319523) (lf 319523)) (lf 8486430125394151096454) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 92918464454789) (lf 3506545) (lf 92918464454789) (lf 92918464454789)) (lf 12684992677) (lf 62127843434513) (lf 132507057823917)) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 1108007568553951382) (lf 679987)) (node (node (lf 121508719763613) (lf 15772057652) (lf 121508719763613) (lf 121508719763613)) (lf 104466222547104) (lf 123710025097375) (lf 139105000063164)) (node (node (lf 125906229469349) (lf 16107044971) (lf 125906229469349) (lf 125906229469349)) (lf 128107132035271) (lf 1908841) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 1925327) (lf 66527500509225)) (node (node (lf 918828892453732493) (lf 3539325) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 10671546503) (lf 13422362659) (lf 10671546503) (lf 10671546503)) (lf 12550824091) (lf 9224371956933029675162) (lf 8523817079)) (node (node (lf 8191210140627843104918) (lf 16643981379) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758963909) (lf 12986944728738332016672) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957412) (lf 15906480325) (lf 128108474212521)) (node (node (lf 26940249612297) (lf 109960827043856) (lf 26940249612297) (lf 26940249612297)) (lf 11879686313) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 50029859676187) (lf 16643981347) (lf 50029859676187) (lf 50029859676187)) (lf 12685058221) (lf 15101304989) (lf 2039929)) (node (node (lf 15100813471) (lf 123159664394326) (lf 15100813471) (lf 15100813471)) (lf 98530627489893313900199942) (lf 107598678058756990325784612) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14027448463) (lf 2056427)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 103367511432038939215151174) (lf 1007733)) (node (node (lf 15944730714125) (lf 131952670539816) (lf 15944730714125) (lf 15944730714125)) (lf 12819325087) (lf 69825364451415) (lf 17114816731)) (node (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (lf 57729259987013) (lf 108203214782563847118798886) (lf 3244331))) (node (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 62127843418129) (lf 139104127590573)) (node (node (lf 10537312389) (lf 123155906297886) (lf 10537312389) (lf 10537312389)) (lf 319511) (lf 66526963769431) (lf 2023635)) (node (node (lf 6936696433977169445004) (lf 139650057355316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12752126112) (lf 140202699612319) (lf 2089087)) (node (node (lf 125906229436549) (lf 16912449643) (lf 125906229436549) (lf 125906229436549)) (lf 114912455598217) (lf 57731273498665) (lf 3522871)))) (node (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 3288670217) (lf 1679437) (lf 128108608659625)) (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 8855446076609906966728) (lf 132507191861423)) (node (node (lf 10805764245) (lf 15033172003) (lf 10805764245) (lf 10805764245)) (lf 33539064504349) (lf 68725718605853) (lf 8523800679)) (node (node (lf 18144022470673) (lf 17046683715) (lf 18144022470673) (lf 18144022470673)) (lf 125907571875973) (lf 123709958095056) (lf 3326211))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 385059) (lf 15906480269) (lf 136904835670185)) (node (node (lf 114910844690577) (lf 15771762704) (lf 114910844690577) (lf 114910844690577)) (lf 11879653521) (lf 14765670596) (lf 132507191877809)) (node (node (lf 102815008792731) (lf 17046683683) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 16980353229) (lf 2040054)) (node (node (lf 10805813393) (lf 131955757547606) (lf 10805813393) (lf 10805813393)) (lf 113812943986823) (lf 130307766132933) (lf 3391773))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234853) (lf 16040845519) (lf 62129722662957)) (node (node (lf 14161240211) (lf 15771861020) (lf 14161240211) (lf 14161240211)) (lf 3557072917) (lf 103367511432038939215052822) (lf 1007735)) (node (node (lf 85837127663781805736280084) (lf 12080144436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114325151) (lf 69825364418591) (lf 14020088513050675347548)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 99135754527527676485877828) (lf 128108608413863) (lf 3522861))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 62128917192721) (lf 1957999)) (node (node (lf 1220741) (lf 131951999451166) (lf 1220741) (lf 1220741)) (lf 991285) (lf 6376104027) (lf 2056371)) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 581699) (lf 140202699514015) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 936859236700815496) (lf 66527500755017) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 139654889193596) (lf 96218610196615) (lf 96218610196615)) (lf 12175328519692063703106) (lf 62129454227497)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 123709085573265) (lf 69826572574767)) (node (node (lf 1237015) (lf 11275624488) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 16846135515) (lf 8389599349)) (node (node (lf 105014166282395) (lf 15435874371) (lf 105014166282395) (lf 105014166282395)) (lf 1728707) (lf 1843297) (lf 140203773386943))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (lf 128104447402149) (lf 7315496973) (lf 136904835915945)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672337) (lf 8855446076609772716176) (lf 9372022478413690945710)) (node (node (lf 10738647188) (lf 15436374118) (lf 10738647188) (lf 10738647188)) (lf 68723570810909) (lf 12839492372788972978204) (lf 974935)) (node (node (lf 10805829789) (lf 126457259802696) (lf 10805829789) (lf 10805829789)) (lf 1630279) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3457381) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 7449731143) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 10469269532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 1761367) (lf 1085498367919587536)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 53332690034775) (lf 8389615707)) (node (node (lf 15100813457) (lf 126458870415456) (lf 15100813457) (lf 15100813457)) (lf 118211393151111) (lf 1062977070778040484) (lf 3473695))) (node (node (node (lf 13490004103) (lf 3441009) (lf 13490004103) (lf 13490004103)) (lf 12685025453) (lf 62127843434569) (lf 68726792233005)) (node (node (lf 1243008891726479364) (lf 10940039198) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103366241173668) (lf 135804116066455) (lf 1007667)) (node (node (lf 121506840682651) (lf 125356405981236) (lf 121506840682651) (lf 121506840682651)) (lf 12819341473) (lf 140202833862871) (lf 14020088509751603462204)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 99135754527527676485861384) (lf 9076843046387410583718) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 1925325) (lf 66528037642313)) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 132506252353741) (lf 110621361578709332567638062)) (node (node (lf 5838659591) (lf 1597475) (lf 5838659591) (lf 5838659591)) (lf 16845873339) (lf 14967070875) (lf 8389566517)) (node (node (lf 122608365592727) (lf 1925315) (lf 122608365592727) (lf 122608365592727)) (lf 55530236715013) (lf 106389051217826615441096736) (lf 1148555359906676926))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 128104447385737) (lf 15906513101) (lf 132506789388457)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849705) (lf 1761491) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 1925283) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 14832853149) (lf 17114783975)) (node (node (lf 15100813471) (lf 136352864600136) (lf 15100813471) (lf 15100813471)) (lf 47833655336967) (lf 59930162274341) (lf 3391763))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 14027448519) (lf 1941739)) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 52232641470535) (lf 1085498367650955440)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 53332690001951) (lf 17114833147)) (node (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (lf 8486466157489704943750) (lf 1892455) (lf 3375401))) (node (node (node (lf 11342520453) (lf 3359091) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 1220755) (lf 13087522846) (lf 1220755) (lf 1220755)) (lf 103366241058964) (lf 1108003719927611542) (lf 111830139851395718072385586)) (node (node (lf 121506572181645) (lf 131953475846196) (lf 121506572181645) (lf 121506572181645)) (lf 12752224432) (lf 140202833862815) (lf 139104999932092)) (node (node (lf 125905424130181) (lf 16108052592) (lf 125905424130181) (lf 125905424130181)) (lf 114912455614601) (lf 62129454243941) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1794243) (lf 132506789404901)) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 123709085524113) (lf 132507192058031)) (node (node (lf 14429708439) (lf 13423108168) (lf 14429708439) (lf 14429708439)) (lf 16845856923) (lf 1810525) (lf 8121147495)) (node (node (lf 8191210140627843104910) (lf 16644595832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 125907840344261) (lf 12986944727638820388896) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 13758931085) (lf 136905372803273)) (node (node (lf 114908697059465) (lf 117657408552976) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833321) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 10404369013426501156891) (lf 16644333688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685058205) (lf 139103322218701) (lf 13872496543863466164312)) (node (node (lf 10805813393) (lf 125358687682646) (lf 10805813393) (lf 10805813393)) (lf 98531217785703672605851654) (lf 107598678076771388835266596) (lf 3277083))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14966972615) (lf 1941613)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 103366625961301253300994070) (lf 958563)) (node (node (lf 51131384569883) (lf 136350717116456) (lf 51131384569883) (lf 51131384569883)) (lf 17114325179) (lf 52232909938719) (lf 17114816699)) (node (node (lf 1466531) (lf 15772450916) (lf 1466531) (lf 1466531)) (lf 40136939708425) (lf 108203214755541699262988326) (lf 3260715))) (node (node (node (lf 13490069641) (lf 3375481) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 12147990677) (lf 125354929586206) (lf 12147990677) (lf 12147990677)) (lf 4228177943) (lf 66526426882121) (lf 2023603)) (node (node (lf 8117288054694580748428) (lf 13422362691) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12617908384) (lf 140202699579599) (lf 14093884496544902529118)) (node (node (lf 6641602578041397330052) (lf 16913358972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128106595131529) (lf 66528037642343) (lf 3227961)))) (node (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 7046832169) (lf 6241787981) (lf 136905372803303)) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 8265082710607389065360) (lf 140203773452495)) (node (node (lf 10134659209) (lf 15033720928) (lf 10134659209) (lf 10134659209)) (lf 68723570860085) (lf 68725987057741) (lf 8523800663)) (node (node (lf 53328528793629) (lf 17047249022) (lf 53328528793629) (lf 53328528793629)) (lf 15369609413) (lf 123709958095008) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 6493974569610265067656) (lf 131951059927056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686377) (lf 14765670548) (lf 132507057856721)) (node (node (lf 120407194837147) (lf 17046986878) (lf 120407194837147) (lf 120407194837147)) (lf 16980091037) (lf 14832738461) (lf 16712122600)) (node (node (lf 15100813469) (lf 136353804124246) (lf 15100813469) (lf 15100813469)) (lf 127008023060679) (lf 130307766132901) (lf 3440925))) (node (node (node (lf 9731907719) (lf 3309935) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 14966972559) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171285) (lf 103367511432038389123694614) (lf 974931)) (node (node (lf 85837127663781805736280076) (lf 13087703092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 140200551866527) (lf 123710025195735) (lf 14020088513050675347516)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 99135164195684672269221896) (lf 131407143526567) (lf 3440943))) (node (node (node (lf 15944059559941) (lf 3473785) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 123709085573321) (lf 69826572574823)) (node (node (lf 1482901) (lf 136350046027806) (lf 1482901) (lf 1482901)) (lf 991273) (lf 6241869851) (lf 1859795)) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (lf 680003) (lf 9371954918371161194702) (lf 14093884494345342271550)) (node (node (lf 6912548903) (lf 138554572243056) (lf 6912548903) (lf 6912548903)) (lf 8560226109437932765320) (lf 66527500754985) (lf 3227973))))) (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 1695949) (lf 66527500738633)) (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (lf 7449468943) (lf 132505178595473) (lf 69826438291535)) (node (node (lf 5838659603) (lf 12080021539) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 14832853147) (lf 8121131109)) (node (node (lf 87421577519247) (lf 15436636262) (lf 87421577519247) (lf 87421577519247)) (lf 1859779) (lf 53332689952801) (lf 1148555360443678942))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 100344827939109294114897932) (lf 128108608430249)) (node (node (lf 113810124955783) (lf 9663963152) (lf 113810124955783) (lf 113810124955783)) (lf 62125695639569) (lf 1728595) (lf 1974385)) (node (node (lf 10067542152) (lf 876579) (lf 10067542152) (lf 10067542152)) (lf 68723570745373) (lf 15101305051) (lf 17114800375)) (node (node (lf 123705863954589) (lf 13422649416) (lf 123705863954589) (lf 123705863954589)) (lf 47834058006599) (lf 15504023779) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3506533) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 5302181903) (lf 893035)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 434227) (lf 52232775721043) (lf 1085498367919587504)) (node (node (lf 981886983952629915) (lf 117659019165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341791) (lf 69825498701915) (lf 8389615675)) (node (node (lf 1335331) (lf 15033262176) (lf 1335331) (lf 1335331)) (lf 127008023044231) (lf 1044961022799544484) (lf 3490079))) (node (node (node (lf 110512261111943) (lf 3457393) (lf 110512261111943) (lf 110512261111943)) (lf 11879686285) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 1243022086335799314) (lf 92369580261406) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 103366241173652) (lf 1108007568553951430) (lf 811091)) (node (node (lf 103914386186389) (lf 126455917625396) (lf 103914386186389) (lf 103914386186389)) (lf 12819243169) (lf 123710025162911) (lf 139104127525053)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 114912455614661) (lf 9076870068535266164902) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (lf 1035923583082487970) (lf 1695939) (lf 66528037642281)) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 123709085556881) (lf 110621361574202983892762670)) (node (node (lf 10671546515) (lf 1335363) (lf 10671546515) (lf 10671546515)) (lf 12819325083) (lf 14698569883) (lf 7852564533)) (node (node (lf 7010483411371519295630) (lf 16107044931) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 11953832472922519257092) (lf 12986944728738600517664) (lf 1148553160883421374))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 128104984289417) (lf 14027432077) (lf 136904835899593)) (node (node (lf 927837191354318991) (lf 9664225296) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702673) (lf 1794259) (lf 13577312605488510992432)) (node (node (lf 17044376608787) (lf 16107044899) (lf 17044376608787) (lf 17044376608787)) (lf 16980091067) (lf 15101305037) (lf 17114783959)) (node (node (lf 10805829777) (lf 138551887888456) (lf 10805829777) (lf 10805829777)) (lf 56630687948871) (lf 107598678076773038304280644) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 14966989007) (lf 1958123)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 52232641470487) (lf 1085497268139327664)) (node (node (lf 33537319477275) (lf 11275165736) (lf 33537319477275) (lf 33537319477275)) (lf 8523341871) (lf 69825498701903) (lf 16980599003)) (node (node (lf 811043) (lf 138553498501216) (lf 811043) (lf 811043)) (lf 1646665) (lf 61029942616163) (lf 3162411))) (node (node (node (lf 13490004101) (lf 3391859) (lf 13490004101) (lf 13490004101)) (lf 15906218149) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 10537312403) (lf 109961766567966) (lf 10537312403) (lf 10537312403)) (lf 516135) (lf 1108007568553853078) (lf 2056439)) (node (node (lf 121508719730837) (lf 136351522422836) (lf 121508719730837) (lf 121508719730837)) (lf 12752224416) (lf 140202699612375) (lf 1139548160517701820)) (node (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147913) (lf 66527500755045) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3457357) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 1925339) (lf 136904835916005)) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (lf 16040452263) (lf 132505178546321) (lf 140203907735759)) (node (node (lf 14429642887) (lf 14362001443) (lf 14429642887) (lf 14429642887)) (lf 9224227824150620029082) (lf 68725987057755) (lf 8121147479)) (node (node (lf 8191210140627843072142) (lf 16912449603) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 15369576645) (lf 123710025212113) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957384) (lf 15906611405) (lf 136905372803241)) (node (node (lf 97317584773257) (lf 123154966773776) (lf 97317584773257) (lf 97317584773257)) (lf 11879686289) (lf 14161584277) (lf 132507192107185)) (node (node (lf 10404369013426501148690) (lf 16912449571) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16980091061) (lf 123709890863261) (lf 16712122600)) (node (node (lf 1319069) (lf 126458199326806) (lf 1319069) (lf 1319069)) (lf 118211393167559) (lf 107598678076773038304034852) (lf 3326235))) (node (node (node (lf 40133315338245) (lf 3211631) (lf 40133315338245) (lf 40133315338245)) (lf 4094009381) (lf 16040714439) (lf 68727060930661)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (lf 33538661834789) (lf 103367511432038939215151126) (lf 958547)) (node (node (lf 51129505521685) (lf 138549740404776) (lf 51129505521685) (lf 51129505521685)) (lf 12819226783) (lf 69825364418639) (lf 2072701)) (node (node (lf 1859747) (lf 131956697071716) (lf 1859747) (lf 1859747)) (lf 57729796874311) (lf 108203214782563847118569510) (lf 3309867))) (node (node (node (lf 13490266249) (lf 3408249) (lf 13490266249) (lf 13490266249)) (lf 1433647) (lf 53331750363153) (lf 9298240007368015970476)) (node (node (lf 1286293) (lf 126454441230366) (lf 1286293) (lf 1286293)) (lf 11437512784544167936022) (lf 66526963769417) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 13423370312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1597507) (lf 122609976598687) (lf 14093884496544902529086)) (node (node (lf 8412490009117514285188) (lf 17046683755) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128107132035209) (lf 62129454243913) (lf 3178813)))) (node (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 89464347790445215167578120) (lf 7315529805) (lf 132506789404873)) (node (node (lf 96216999387271) (lf 3506559) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 10805764233) (lf 15301640227) (lf 10805764233) (lf 10805764233)) (lf 68723570860061) (lf 53332555702301) (lf 1040503)) (node (node (lf 53328528793617) (lf 117661166649416) (lf 53328528793617) (lf 53328528793617)) (lf 125907840311429) (lf 123709957996704) (lf 3375365))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 5436465223) (lf 8855486620552901755048)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 14094467220) (lf 132507057856689)) (node (node (lf 102815008776339) (lf 98967321215016) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 16980353181) (lf 2040040)) (node (node (lf 1319057) (lf 138552827412566) (lf 1319057) (lf 1319057)) (lf 118210990497927) (lf 128108474179749) (lf 3522845))) (node (node (node (lf 92918464454791) (lf 3342703) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 16040714383) (lf 68727060930605)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (lf 93091568025196665124454420) (lf 122609976631447) (lf 974899)) (node (node (lf 85837127663780156267462668) (lf 109963242962996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551768223) (lf 140202833862875) (lf 14020088513050675216444)) (node (node (lf 29140078338053) (lf 15435915366) (lf 29140078338053) (lf 29140078338053)) (lf 99135754491495030974873608) (lf 9076870068535266394310) (lf 3178801))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 132505178595529) (lf 62129856897103)) (node (node (lf 10537312389) (lf 138549069316126) (lf 10537312389) (lf 10537312389)) (lf 8120606761) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 86441664234464075638292494) (lf 15033983072) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 811075) (lf 8265145767599913156766) (lf 115457101795695841518534718)) (node (node (lf 6912598055) (lf 139654083887216) (lf 6912598055) (lf 6912598055)) (lf 1044945627757707400) (lf 57731273269289) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281e1d584f109a5 0x282602e8069002d 0xd44505c7430ef1 0xd641264a0d8e3e) (w 0x1b8c3bc4a0f86aa 0x1bc00b4a118dba 0x222c4204a1380ca 0x135250ac8631083)) (q (w 0x24226ac4db0dba 0xcd417344db886a 0x1cbc2ba84e6942f 0x286e44b881a9433) (w 0x28323f5c8970fd5 0x222c4444a1d8aa2 0x1d6c510c831143f 0x1474512c58f1447))) (q (q (w 0xa740564a278cc2 0x28a633e8776815b 0x28ae37986f90f0d 0x199c516c0350745) (w 0x1d3c3b484bb097a 0x33c0a14a2f895e 0x158420c416382c6 0x1bac26b4a318ad6)) (q (w 0x1be425e46df8dbe 0x1da251ac7691467 0x1cbc2754a378e9a 0x5a51dc1151473) (w 0x225251ec0eb01f2 0x29064438a3f912e 0x1c742ad875f0ef2 0x44c00b4a438e86)))) (q (q (q (w 0x42c26c4a45821e 0x13a437984ee948f 0x13be2b183b709d3 0x40c524c399097d) (w 0x293650f88629497 0x25c2527c6ad0eb6 0x1bbc3b44a518ed2 0x6b40944a538e76)) (q (w 0xd4c1ab824c94ab 0x295e0d5812886af 0x1eea52cc5a30ba1 0x21d23ddc8311116) (w 0x1db252dc895112e 0x3f425e4a5d8e9a 0x26c431a89fe94bf 0x298639d873f0e4e))) (q (q (w 0x23ca531c8851019 0x4a4532c1c30356 0x29a61ad818e94cf 0x20ba535c33714b9) (w 0x29be44a8a6d912e 0x21b43764a718b26 0x1ca439e486d8f4e 0x93253ac62314e7)) (q (w 0x21ec3f24a7786be 0x12b42bc8a388fcb 0x29e64b088e912e6 0x14a53dc5f50d65) (w 0x21a44104a7d877e 0x18ec39f4a7f90a2 0x2a0e31985c29503 0x134c536ca6d1035))))) (q (q (q (q (w 0x20de41c8836950b 0x13b2543c89f0b22 0x159c2754a89877a 0x2a3637187749517) (w 0x6ac5344a8f89a6 0x2a461c984ba94d3 0x1daa549c2f10ef1 0x27541264a958e9a)) (q (w 0x2a5e0e881e503d6 0x221a54cc2050499 0x18d439f4a9b912e 0x2a7e07e88ca953b) (w 0xdd2550c2b30499 0x124c2d04aa3857a 0x2a9e32a876e954b 0x2aa6393872b1381))) (q (q (w 0x257a555c0fd127d 0x225c4304aad81fa 0x2ac607e896e955f 0x49a559c6670ee1) (w 0x3f44b94ab581fa 0x2ae64458862956f 0x204a55dc0fd12d9 0x8f420287d7105a)) (q (w 0x193c34c824c957b 0x1cea55fc32f0676 0x26b44cf8ac18e56 0x2b1616782e69587) (w 0x11245474ac781e2 0x18ec39e4447888e 0x2b2615e836c951f 0x1db2565c3bf002d)))) (q (q (q (w 0xd6c1b94acd866e 0x1e743ec4acf8356 0x12b425e47d9847a 0x2b4e1ad819695a3) (w 0x79456aca0f06d9 0xd043b64ad7866e 0x2b6e38e8a0295b3 0x28ea56ec7510499)) (q (w 0x29bc5064a3b8af2 0x3dc54f4adf8b22 0x2b8629f84bc953f 0x2b8e1ff84290801) (w 0x1f8a572c2630499 0x265400b47e39116 0x70c4b14ae7926a 0x2b2e1c18aca95d3))) (q (q (w 0x8e2575c1c31365 0x2bbe0f58aed857a 0x2bc60e881d30469 0x1062579c87b10f1) (w 0x93257ac52f0a4e 0x159c2744af784d2 0x2bee44b884a95f3 0x1d243bc4afd907e)) (q (w 0x1f5e3eb823c95ff 0x2252580c7270e75 0x1df453d8aaf955e 0x2abc3bb4b038cfa) (w 0x2c1e1048236960b 0x14e456c4b098c4e 0x140421884188a73 0x2c2e2cf85a108aa)))))) (q (q (q (q (q (w 0x2c3615981e50471 0x2b4a587c2bd06e5 0x135a569c1b30ada 0x206c44a8b119422) (w 0x13cc2c9882f0f4e 0x45c08880168f4f 0x13415582369627 0x3541668119049a)) (q (w 0x4aa58acb0d15e2 0x5a58bc1b701ea 0x444476c8e511da 0x23c258cc115022e) (w 0x2c6448c897b148a 0x2c6e29081609633 0x8e458ec26f0d8d 0x152c3d34b1f8c72))) (q (q (w 0x2c8627984d48f4f 0x2c8e31c82bd046d 0x2c960db833d06e9 0x2c9e1e183b9133d) (w 0x29ca594c87b1119 0x14843af45db8bb6 0x2cb60d085909657 0x1d7a597c0750251)) (q (w 0xe8425f4b318a2a 0x2cd6520875c9667 0x2cde149828b06d5 0x15f259cc0f30255) (w 0x63c22a857d8a1a 0x1e944124b3b832e 0x171a59ec7f309ba 0x298c42b4b3f872e)))) (q (q (q (w 0x2d063458a63880a 0x226c40fc87b103d 0x20125a2c4d31687 0x2d1e419880590f6) (w 0x2d2e2c98b4987c6 0x1e525a6c74d0f0d 0x2d3e00187d310e6 0x170c2e3826f0ced)) (q (w 0x9a4137823896a3 0xcfc1264b538cee 0x288c2c54b558662 0x1e8c444875e9447) (w 0x2d5e510875e8f47 0x1b842d84b598b2a 0x1c742a584d296b7 0x2d7e166824c96bb))) (q (q (w 0x16ca5b0c6710b85 0x29bc3bc41dd83ba 0x1e6e3ce879a96c7 0x162a3cec2cf01b9) (w 0x154444f8b65906e 0x20e44114b67943a 0x2da65ab858e9047 0x20225b5c7550499)) (q (w 0x19543634b6d9072 0xdcc19c835696df 0x164a5b8c1a506ea 0x1e540014b7388f6) (w 0xa2c1b647958f2e 0x10b433c47978526 0x64a5bac6c70d9a 0x195c4d54b778276))))) (q (q (q (q (w 0x1e943f94b799346 0x16545a383dc96f7 0x2dfe167801696fb 0xf8a5c0c2070499) (w 0x5e25c1c4750c22 0x1e943f44b858276 0x1fa65a7823c8f4b 0x16525a7c6550eb5)) (q (w 0x11d41ed4b87968e 0x1f4e3e9823c9713 0x10125c5c6e10b5d 0xcac126480f901e) (w 0x219e4348866971b 0x4f42894b8f906a 0x200a5c8c7530ae6 0x9ac1734b939082))) (q (q (w 0x201e4348806972b 0x2e5e23a847b1165 0x17125ccc08502f5 0x4e40c94b9b8ce6) (w 0x2e7e50d87e0973b 0xdaa5b5c65316d5 0x1d343c44ba1835e 0x37c28a84bc9747)) (q (w 0x2e9e0e9820c974b 0x171a5d4c02b002d 0xd445214bab8742 0x2ebe01b8016975b) (w 0x164a5d8c13902ed 0x130a5d9c4d514da 0x152c4ac4bb58742 0xd743c84bb7928e)))) (q (q (q (w 0x2eee08281229773 0x30c05e842f0935 0x4f609e8176977b 0x1c0a5dfc6570eb5) (w 0x1d72189c3150626 0x162a5e0c65f0646 0x29b42c54bc388da 0x2ee63aa8bb8978b)) (q (w 0x5225e3c0770255 0x2f260cb8195021e 0x1aba5c6c3331719 0x12fa5e5c775155e) (w 0x225c41f4bcd895a 0x1b3421686c6979f 0x2f4e13181f697a3 0xdd41b681b306c1))) (q (q (w 0x7dc131823f0482 0x1aba5eac2e70066 0x1b843bf4b05960a 0x1b9c2e84bd78ba2) (w 0xabc5c64bd989b2 0x12ea5edc37306de 0x2f76298873b0de6 0x1bd43b585bd05c9)) (q (w 0x2f7e39f873b0dde 0xdbc1ba82b7141d 0x1bec13182e497c3 0xd5a5f1c2690ed6) (w 0xb941b78bd503de 0x2f9e054819497cb 0x2af25f4c67d0ee9 0x22525f5c1310266))))))) (q (q (q (q (q (q (w 0x2abc3594bed979e 0x226a5f8c77517df 0x187439c4bf390f6 0x9941614bf58e52) (w 0x2fde1b9836f0522 0x139a5fccb291085 0x2b044b04bfb8ac6 0x12cc2ae84e697fb)) (q (w 0x300625684ec97ff 0x300e1ba826305d9 0x2e32602c4b115cd 0x932603c33713ea) (w 0x212a196c32d0672 0x195c2e9875d1536 0x18bc39e4a9b8b46 0x2a6e3858a9a9813))) (q (q (w 0x90416681f705c9 0x3036394873a9817 0x2af2607cbd505c9 0x3012608c6870d12) (w 0xe5c17484bf03e6 0x1752602c935147a 0xe0c51e4c138dce 0x305e01b81f6982b)) (q (w 0x219260cc6230e79 0x306e42786af10f6 0xd241a785531579 0x1dd4220841f0cbe) (w 0x226c35986af0eee 0x213c44b887b10c2 0x1d0c0fe85d71096 0x1372220c67d0e36)))) (q (q (q (w 0x174a60ec5d10dce 0x4a260dc6571836 0x19f454d4c1f8086 0x19f460d4a9b8e86) (w 0xa41744c1b8b46 0x2832610c0f90256 0x30845224c238ab6 0x1bac26e4c25835a)) (q (w 0x309e3f7882105ee 0x1fbc3bf86e505ed 0x214443d88691136 0x3f40924c29909e) (w 0x30b657e85b09857 0xdca617c03f1479 0x2e341ab8c318562 0x30ce0d98be50666))) (q (q (w 0x6cc1ab833317c9 0x42c2ad8c26986b 0x156c6144c2786a2 0x309447f8351186f) (w 0x174c0328129020a 0x276c17485a3147a 0x26bc4cc862f03ee 0x1bd461087110bd6)) (q (w 0x30ee07e82e89873 0x1bd46108c3d83ee 0x1ba43f982f6987f 0x30a445085d30ff6) (w 0xd44085855b1846 0x63c2b081488fe7 0xdcc075828f032e 0x309461a81251853))))) (q (q (q (q (w 0x26a412687f311de 0x30e461f862f12ee 0x1c4437a81c30bd6 0x248261fc67d0e4e) (w 0x24e448a8c1b0c5e 0xcd41958333187e 0x30fe38885eb066e 0x14d4620c4890b41)) (q (w 0xa3c5188bc89887 0x9340e1835706e6 0xd440858c369793 0x29442948bc911d2) (w 0xcf41978c430cea 0x2a6c2e989710676 0x257c31789650b46 0x30fc484895d12d6))) (q (q (w 0x1bbc0e185eb0632 0x2f2633e86a70e22 0x1dac62182690ce9 0x18bc4b28c1b12e2) (w 0x1bbc2f5896b12be 0x23ba61bc6a70e22 0x30e44d48be50fe6 0x2f54131862f17be)) (q (w 0xdd461b82e503a2 0x70c2f5867d1792 0x2f2639387110dea 0x210a5eac13309fd) (w 0x2fe42d8484390f6 0x30de33181db0ec6 0xccc0fb8aad05d1 0x26ac48a8629181e)))) (q (q (q (w 0x70c6108727042a 0x1c2c61b4aad8dea 0x7dc55d82e8986f 0x18d44988c0f0666) (w 0x1c9c10a8aad0c5e 0x2ab637a81c31842 0x30e64d4863513d9 0x2f7c17281d1181d)) (q (w 0x18d44b64c3f866e 0x2f24556caad12be 0x31160fe82150756 0x18a460783331879) (w 0x311e3938215187b 0x70c610872b1232 0x16fc1744c498dea 0x26d407e8c4b897e))) (q (q (w 0x1bd437985eb1836 0x303a626c72b0e22 0x26fc627c33717be 0x258462489bb189a) (w 0x1bd410a8c451232 0x31160fe872b0e4e 0xccc0fb8ab705d1 0x30844d8862f181e)) (q (w 0x27044b9893d0756 0x1cfc10a82f9188a 0x1cac39386f50386 0x31162988a52981f) (w 0x56c41388970f71 0x209e254813317aa 0x12ec25e848d1459 0x213a516c6f30b42)))))) (q (q (q (q (q (w 0x150c2cf4bd597e6 0xcdc5ef4bf388c2 0x1acc5f987749893 0x2fc63a18bf097e7) (w 0x2942626c82109a5 0x294637986ef14be 0x295c0928c2f032d 0x309c47f8c25186a)) (q (w 0x25c449c89f51332 0x165c29881c3137e 0x1cac39386f514a2 0x1ac432a885110d2) (w 0x212c44b886108c2 0x17ac388867d0bae 0x294661388e88d63 0x25744b58a3111d1))) (q (q (w 0xf3c31f8c49185f 0x21a43538bc9184e 0x1c4433e85d710a2 0x313c4b04c498bd6) (w 0x1bd429a8c491232 0x1722624c72b0e4e 0x49421b843105c6 0x18fc6128be51462)) (q (w 0x2f2461383cf11fe 0x25c449c89f51332 0x167c2d08c49137e 0x175c42888690d62) (w 0x1bc40e185eb0cfa 0x1cac39387110dea 0x313c50246b18d4e 0x30fa5e4c973127a)))) (q (q (q (w 0xd5a61fc7270dea 0x31261b783750572 0xcbc1ab8c310499 0x309c4748c490676) (w 0x168c2ea885110d2 0x2ff44b6862912ca 0x17ac61f890912d6 0x21a44284c3f8e22)) (q (w 0x168c61385d5189f 0x18a461989db11fe 0x25c44fe893913ea 0x2f243588c3f137e) (w 0x1c4437a81c30bd6 0x311a358c72b0e4e 0x2f2637a81c31842 0x1ba43738b3d05ed))) (q (q (w 0xd4443488510baa 0x27fc085855b184e 0x1c442f58bc91376 0x1ba60fe872b0e4e) (w 0xcd41958c291719 0x30945f28c35024a 0x70c4f6899111f6 0x1c9c10a86e9187a)) (q (w 0x1ba637a81c31842 0x21ec430889b17e5 0x175c425884f112e 0x12fa425c7430cfa) (w 0xb9c13581f70b7e 0x2adc610821505d2 0x70c2f586e91096 0x1c9c38886f50de6))))) (q (q (q (q (w 0x74461d46e983fa 0x167a374c6f50dd2 0x1064518884b8906 0x28b6516852f0a4e) (w 0x21444348c2711d2 0x18a44b285a30baa 0x1104556896d079e 0x256c4b48bfd12e6)) (q (w 0x1ba44ae896b120e 0x303c0fe82f90d62 0x17ac10a87110e4e 0x30da220c1c30e7e) (w 0x158c2cf46b1864e 0x2e7c16f46e98906 0x12ac16480e109ba 0x28c60378b3881c3))) (q (q (w 0x2592556c2f912e5 0x2645f54b3d85f2 0x25c04c87e8973f 0x6040c18131025e) (w 0x110439d40978336 0x16fc1fa83a28883 0x4ac17484bf0a5e 0x259c61080fd14be)) (q (w 0x1cec37986f505f2 0x1d723f4c73f130e 0x70c3f44bc98cae 0x156c47f44418882) (w 0x1ad23f4c9bf140a 0x21a44224ab99572 0x4a40138124908b 0x2fce01584be97cb)))) (q (q (q (w 0x130a607c0fb0256 0x185c39e4c298056 0x11e455c4c338e52 0x3f417348899112) (w 0x30d628a8a5e9573 0x4a409280eb1411 0x30342204c378382 0x30f614583728883)) (q (w 0x30fe1998b8d06ae 0xdbc1ba82b706ad 0xabc050829e988f 0xccc5c68c3f06ae) (w 0xadc1ba4c3f988e 0x2f6c1ac8a0f171a 0xb9a0e2c1c518a3 0x2ca443c4c538df6))) (q (q (w 0x1d0c43cc7350ebe 0x304c26c4b298e0a 0x315e50d887498ab 0x13d41d5873509aa) (w 0x130c06b8bae98b3 0x296c39a4baf897a 0x1cd462b84d698b7 0x317e09d831698bb)) (q (w 0x316e3898c5b1415 0x3186013802905d9 0x83460fc04d183d 0x2cde0e18215166e) (w 0x12fa631c1c30249 0x2ea638082cf1752 0x70c4f88c3d1719 0x83259bcb3705fa)))))))) (q (q (q (q (q (q (q (w 0x832632c1230086 0x1daa106c293009a 0x3f46324c678cce 0xeac4d54c658386) (w 0x8346324c699376 0x2cde10a8b370526 0x206e2d98bcf1035 0x2b925e7c2fd13e1)) (q (w 0x1142f24ae5851a 0x300e1998c0298cb 0xb9c17682cd15c9 0x20241f14c6b86ea) (w 0x315c39a48099072 0x31b607e84be98af 0x199c1618485017d 0x7dc20c8095008e))) (q (q (w 0xa34134811d147a 0x31ac17285350a52 0x1db43b5837506de 0x14e60e183370a72) (w 0x1dac3338c370585 0xb341888c0b0a72 0x3e41468be3049a 0xcdc1b78c6b06ea)) (q (w 0x85417e89951402 0x14e62208bcf0386 0x28f61738c6116fd 0xcd407a8b170082) (w 0x308c18c8b3496ff 0x7dc4de88fd05da 0x1bc088810f186f 0x1c2c3a189951426)))) (q (q (q (w 0x1d72509c11d13b2 0x1a418c88bf1112 0x2c4c61b488998c2 0x284c4d68889148a) (w 0x195c3858743132a 0xdaa444c11d13b2 0x1bdc3c44a1386c2 0xb9261bc72d0bd2)) (q (w 0x1cb42f24c6f8dfe 0x31ce07e812a98e3 0x2f4c1764c758386 0x31de23c83e497a7) (w 0x31b263cc6ff05d1 0x14140a44c7b895a 0x15b42ce81950f1a 0xa3c4fd88891406))) (q (q (w 0xd5c1b982b10522 0x26b43058c7b0232 0x854003802b00de 0xcd44ec80410386) (w 0xa3e5c683330656 0x1b2c2d084370cf1 0x126424980789113 0xac41b9829b1112)) (q (w 0x31f614887889113 0x7dc63fc2cf05d1 0x854199828f002e 0xa3e020811d132a) (w 0xa3c1ba8c6117a5 0xa3e08e81c3042a 0x30825e9c42d0b41 0x124c3664c819752))))) (q (q (q (q (w 0x10ec04a4c838c56 0x1e424c80c10d96 0xdcc14c829b1906 0x1e6c0014c838562) (w 0x58403f8bea8f37 0x178203fc19b02b6 0x26546024c858e5a 0x106422680c0980b)) (q (w 0x16fc29380950bc6 0x169c63684bd073a 0x1f3410f81fd13ca 0x156c5058895112e) (w 0x280c1a282990536 0x18440e28bdb055e 0x27ec60289ad00f2 0x1c9417481d91906))) (q (q (w 0x23f44de82cf01ae 0x32045228b13002e 0x2dfc51e8c03171a 0x474020828f166e) (w 0x26545e781c3042a 0x71663a80550882 0x1fa10fc55d09d1 0x26c04c8beb064e)) (q (w 0x1ef43e181830302 0x1cc42f2428f8336 0x30aa3dec5a70c2a 0xf920e2c1c3038a) (w 0xd141b747c380b2 0xbf40e247cd8632 0x218c35641c58a72 0x2b9c0158c7a8a73)))) (q (q (q (w 0x4ac02081111582 0x1c6418888912b 0xcdc5c683570232 0x22260208333066a) (w 0xd8439d86f51849 0x2224123898d13e2 0xdd41958373112a 0x27c2444c1c30256)) (q (w 0xdcc4448a0f1602 0x22260e183750666 0x3023f9c67d0fe5 0x149c04a8419090a) (w 0xba445f8baf0a5e 0x2ea415382991842 0x27c44ca89fb171a 0xdd4199833506e6))) (q (q (w 0x70c09580410542 0xba42df81f6912b 0x1bcc37a84bf1842 0x85444a873f0e76) (w 0xa840e183750666 0x71415082151112 0x42c47d41c581fa 0x70c0e28c2a9113)) (q (w 0x7cc17441c585fa 0x26562d185d2912b 0x28e251ecb9505d1 0x1408c4b138aca) (w 0x19ec3c84b37800e 0x2e56017817a96ff 0xeac5d4c5a30ba9 0x2d0e5a184d6975f)))))) (q (q (q (q (q (w 0x1e225d7c721175d 0xe5c0fb4c0596d6 0x1002612c2e9097e 0x23ea615c4930c3e) (w 0xd5c1b94c758cae 0x1c943f94c818366 0x213e43d884e8fe7 0x21ee0e881d51875)) (q (w 0x14c425e41c5838a 0xcec197824c9907 0x316e3828c5a990f 0x322611f82450685) (w 0x303a645c5a70bbd 0xeac2694c0f8de6 0x1f263fd87c8991b 0x2822647cb351415))) (q (q (w 0x2826092812901da 0x324617c82fd12dd 0x1c9c5168a5112e5 0x2ebc42888690e76) (w 0x259c4af8b3d0756 0x25745fa86350c52 0x1c94648873f12d6 0x117457a4a2d838a)) (q (w 0x12542d0859f0186 0x29145044a5180ea 0x21444348c2711d2 0x29444af83ab0bae) (w 0x303c4b989670cfa 0x22b439d87270e52 0x1c94516896d054e 0x1614574896b12ba)))) (q (q (q (w 0x110410c821d0542 0x32445fe81c51922 0x242210cc2f9038a 0x7160e2821905f2) (w 0x30aa10cc71715b5 0x1a645b5421d8782 0xba2220c78f0f16 0x1c043378667182e)) (q (w 0x14c452f84c3146a 0x170433a485181fa 0x1c0421982e9147a 0x14c452f84c3146a) (w 0x193451a4a0981fa 0x214407e85311412 0x184c30789aa90a3 0x28b653b84409413))) (q (q (w 0x291619982b906e9 0x1daa528c6f70b91 0xb9c63586fb0c9a 0x1e3a53bc33706de) (w 0x1db23c6c78d0dde 0x4623c7cbe315ba 0x9b40fb4adb859e 0x117c056402f805e)) (q (w 0x9b601884da815b 0xba106c1d30419 0x74c108402f83a2 0x83e0e9820e8423) (w 0x1a92169c1d505a5 0xe0c1e644db8c9e 0x1a8e32786a2879b 0x16a21e5c3830795))))) (q (q (q (q (w 0xe0c1e445a9870e 0xe8e1c083a28793 0x19d2109c1d30425 0x193433b46758c9a) (w 0x19e632686788cef 0x7d20fbc1d103ed 0x7440fc41f583a2 0x1a96395873683f3)) (q (w 0x285a572c1d115c9 0x1bd41734a1781ea 0x80e0e5820295eb 0xeca1c8c3790721) (w 0xdec1da43b386f6 0x1a36324868c876b 0x1a3a1c7c379071d 0x1924345468f8c92))) (q (q (w 0x169632585a48d17 0x2eba584c0671611 0x1c845034baf8be2 0x2f8e19f8be2940f) (w 0x309a594c7131651 0xad458f4c178e3e 0x2c2e1c08b0a963f 0x302a5a9c64d16a5)) (q (w 0x6bc62342498492 0x306e2f68c1a9817 0x28ba54dc5ed1535 0x1c2c5134a2f882a) (w 0x2c0e38a8b02944f 0x1e9a223c557088d 0x1c8462c47a78e2e 0x2f5e38d8bd6984f)))) (q (q (q (w 0x3042413c555104d 0x6bc61f4c118c92 0x2b5e0e88ad69857 0xa3ccc7990005) (w 0x1e8401140038f26 0x8e3cf80228f27 0x8f2065c7ad0195 0x1f4411e479f8f9e)) (q (w 0x8f63ea823c8f43 0xa22130c7db04c1 0x202c20242898fba 0x1f3e40684048f5b) (w 0x10123e8c8110809 0x205420247d59026 0x109e40b8426880b 0x13fa225c8190895))) (q (q (w 0x20f42d244ff9052 0x1f6e43786ec8b4b 0x1f02376c8710dd9 0x225c22547c1912e) (w 0x1e4e44587928897 0x1f6a065c88b0195 0x21a421347db9116 0x1f1e41c87c6884f)) (q (w 0x9823dfc7fb0f7d 0x220c3cf42618ff6 0x1eb644187ac8f3f 0x1e82001c8850005) (w 0x22143e747a1910a 0x1ec643987b08f9f 0x1ff23eec8730fe9 0x21cc3ff47f590e6))))))) (q (q (q (q (q (q (w 0x8f642d823c8ff7 0x1e623e8c85b0fa1 0x20b43ea4799905a 0x1ede3fc87b68fab) (w 0x1eaa3d9c7f90f65 0x263400b47ab8ff2 0x103e20780168ff3 0x5a1c2c385002d)) (q (w 0x243400b43818702 0x1ffe4c580168ffb 0x5a1bbc377002d 0xe1c00b43838706) (w 0x10262048016870f 0x5a20ac415002d 0x260c00b480b9286 0x20464bb8016901b))) (q (q (w 0x5a409c999002d 0x264400b4815933a 0x20664bd8016902f 0x5a414c987002d) (w 0x257400b482d92fe 0x20f645880169073 0x106200bc8cf002d 0x244420c4015802a)) (q (w 0x2e005841890b7 0x216a008c0110831 0x24b43fc4419925a 0x16a60eb85a88ff3) (w 0x1ffa3fec1c70ff9 0x243c1bb47ff9256 0xe1e0eb838686ef 0x202a2d2c1cf0b49)))) (q (q (q (w 0x2484406480b920a 0x204648a8810901b 0x2052409c9391025 0x24c440b4815927a) (w 0x206648c8818902f 0x20b2414c9251051 0x242441c482d923a 0x20f6454883c9073)) (q (w 0x306a00bc8c7002d 0x1c6c54d485b8e36 0x21be2058a2e90d3 0x309a223c71d088d) (w 0x19542e448718bf6 0x18ac1cb840290e7 0xa40fb48838926 0x2b9a442c2e9147a))) (q (q (w 0x27c40058011002a 0x225e3858bc89117 0xac454cb37024d 0x157c2b480109163) (w 0x19d4139876c918f 0x130c21986f9119f 0x24362988a35097a 0x60444b81550eb5)) (q (w 0x228444c87c9143e 0x1d0c2ad83511846 0x98c0fc41558cae 0x189c5848911846a) (w 0x7ac63f49218412 0x3b407d880a9257 0x124c31c84009287 0x257c1d5896692bb))))) (q (q (q (q (w 0x188434886c692ef 0x12ac1d6879492f7 0x259a4bfc4d709aa 0xba24c1c96d0cfa) (w 0x18044b2498783d2 0x18344d1498b92da 0x18044f1498d8c02 0x233c3b449918bde)) (q (w 0x1c1438389da919f 0x267625883809333 0x2592517c4c314be 0x233a54dc7070e12) (w 0x25925e4c4bb0866 0x55260dc95f0c0e 0x2e7c0c141558e16 0x26e0c1809b0302))) (q (q (w 0x16425cfc35906e5 0xcc1724c278a2a 0x92612482cd187f 0x311e176802f02f5) (w 0x287c2d886e10eb5 0xf9262cc70b1082 0x9bc33a4b87970e 0xb9463fc43718d7)) (q (w 0x1bbc37a876b0eda 0x1db41348adc9927 0x1d343c54add8ee2 0xcc13781f6992b) (w 0x1db437d82e505ce 0x9241734c978ee2 0xabc1264249859a 0x7f42e94c99856e)))) (q (q (q (w 0x2bfa64dc5a30cfa 0x196435645478a8e 0x327e37c84ec993b 0x1e1a650c1fd1329) (w 0x1db2651c67b0a86 0x162c3bc85150e82 0x183c30289d8994b 0x32a621b8674994f)) (q (w 0x252655c56f1115 0x30c1fd8435056e 0x10d404a4cad817e 0x32c60fe85d4995f) (w 0x32ce1a885510ef9 0x32d6078810306ed 0x326a65bc3bb07f5 0xedc50c4c9b8e3e))) (q (q (w 0x10dc295888a9973 0x32ee3a68a950eda 0xdc265ec53b1521 0x19f42e84cbf86b6) (w 0x1de2661c5a31983 0x16c448f434b8696 0x602662c1c9039e 0x195c2d74cc78f92)) (q (w 0xdfc4c089971993 0x1d0c44b4ccb86f2 0xca63fb8328999b 0x10d621a80310745) (w 0x1fde18f87470ebd 0x1df2667c5010a81 0x139a13ec27b04fa 0x16c2668c731077a)))))) (q (q (q (q (q (w 0x6bc65f4cd38c96 0x335e422887c99ab 0x16ba66cc6910d99 0x29ac4fb4cdb8b46) (w 0xef42ef49f393e6 0x2ea638a8ba899bb 0x1d72669c64719a5 0x118c1f14b8b9716)) (q (w 0x338601b838099bf 0x2032671c66f03ed 0x339600580150022 0x21fa673c4ad1511) (w 0x24e46034ce996da 0x7446704c07866e 0x216642c868a99c3 0x1502675c74b0eed))) (q (q (w 0x2a52676c4bf0862 0xe0a19fc33f0cde 0xae41b84cef802a 0x33c61ad81a50882) (w 0x2062345c85f0d15 0x26e400a800b0022 0x2d1e5a383e499e7 0x1bdc3c84cf58b26)) (q (w 0x3c451e8c2499ef 0x165267cca4b059e 0x1b6c3bd4b499692 0x1df65ea877b8efa) (w 0x328267dc71f1942 0x283c2204ca18e46 0xac45078c0499fb 0x14ec4454c058572)))) (q (q (q (w 0x340651f877899ff 0x1002668c4ad19a1 0xe8a681c61f077a 0x341625e84bf0862) (w 0x1daa078c00701e2 0x19bc3b54d078ea2 0x2da2684c24d16aa 0x1e0c3814d0b8e86)) (q (w 0x34360088ce08f07 0x1a443c386f70bc1 0x1bdc2ef4d0f8c3a 0x343c34885db0f0e) (w 0x2dec42a4d0f8c3a 0x1a4c59385e69a23 0x266c2bc88ea964f 0x345641a858c9a27))) (q (q (w 0x126a67ac38919e9 0xa6c5c64d17889a 0x6bc6058c2b17b6 0xae4158824c9817) (w 0x194c3c389f88573 0x7540e882e49857 0x30ae3278c2a9a33 0xba219fc33f141d)) (q (w 0xae41b64d1b8df6 0x283c34f878c9a3b 0x162a68fc333171a 0xefc6774b47968e) (w 0x1c8c6584cef876e 0x5400888169a43 0x2e3c2c84d2393da 0x292a693c6b51a4b))))) (q (q (q (q (w 0x1842004d29895a 0x177c14b8ba680c3 0x2b8c2504d2b8bca 0x19442d44d2d8802) (w 0x100401583f89a5f 0x30fe61f82e69a63 0x1aba699c29b0d45 0x219c2d88995042e)) (q (w 0x34de25a83849a6b 0x34e62c78a6f0ee9 0x28da69dc7430ee9 0x1cda69ec66d0a76) (w 0x92468e4d3f8e4e 0x30fc67182e49a3b 0x30fe37786f50ed6 0x1c2c1c586610b5d))) (q (q (w 0x350e21983a29a83 0x1a326a2c3a507b9 0xf6c4ba485790ae 0x1d926a3c37b06f2) (w 0x15bc2734d498caa 0x1b7437188789a97 0x1b6c579873490f3 0x35362c78b691066)) (q (w 0x176e2ef85db0bc1 0xf226a7c4570795 0x138e027845509c6 0x202a6a8c0d30295) (w 0x6b408781131842 0x35562a688e69aa7 0x252c4a288951849 0x1cd42f785fb147a)))) (q (q (q (w 0x1bd43798715120a 0x20dc43f4d5781fa 0x355c6adc58f1ab3 0x357617d893e9aaf) (w 0x2c426afc39703ed 0x1c9c4ac83510216 0xe5c25f4d618e22 0x30c01280949ac7)) (q (w 0x241442840258182 0x4a403289429acb 0x3ec0954d67824a 0x44c405806f1ad3) (w 0x167a6b3cd67021e 0x1d0c5274d6b88fa 0x1f6c44c4a4f8cfa 0x310c33a8c449adb))) (q (q (w 0xb5454e8c89188b 0x2f2a6b7c73f0c5e 0x2f2e38d867d0e86 0x2f2c6b8cb0112b1) (w 0x35bc19e89570cae 0x17ac54e89530586 0xdbc1b982650542 0x18bc4a58623129a)) (q (w 0x1e226b9c5430e7e 0x15a46bac7270d46 0x255c32b8bcb12b2 0xabc64c8c87061a) (w 0x24144a885431ae6 0x17ac1b78a9d12a6 0x188c4a683730542 0xc3639f862f1296))))))))) (q (q (q (q (q (q (q (q (w 0x4ac0b785311911 0x167424a83f70586 0xdcc132830d0b3e 0xb5454e836f0e7e) (w 0xc3650f889682df 0x195c5e582a106e5 0x35944ab43f78ab6 0x251c4a5895907ee)) (q (w 0x2b042f5862f0e4e 0x2a744a9873f0e76 0x29d44a68d6711ce 0x4920b7c16f127e) (w 0x2c041b043f781da 0xc243ab8c891acb 0x321c19d8d6e9ae7 0x24144a88d7312ae))) (q (q (w 0x35be49f82a106ea 0x19f43a18b350eed 0x255c1ac865712b2 0x1c3c6b78b25065a) (w 0xd144828951127e 0xdd418c862f1296 0x2a744a982a10e46 0x2cd639f8623129a)) (q (w 0x66c0aac10b02a9 0xd64464894712b2 0x2e3419a8ac112ae 0x24144a88b35066e) (w 0xa841ba862f1296 0x2a744a988e70e7e 0xa6402380b0966b 0x167c0948d6f88ba)))) (q (q (q (w 0x22ac24a80750186 0x25259ac2a1166a 0x99c016843902da 0x4a46b780bf0186) (w 0x1d42cf85a10256 0x12e41fd416d892a 0xc2416183749adf 0x2a740b68d650482)) (q (w 0x195c3a18b0482db 0x2c146228956960b 0xd644ac871b0cfa 0x252c59a816d047e) (w 0x17ac311862f129a 0x359c0b783450e7e 0x202a0b6ca9d12a6 0x49409480eb00ca))) (q (q (w 0x1bc07c812a82df 0x283a0b7c16f166b 0x35c67c4c459806 0x2aac09580651016) (w 0xbec49f8b3502de 0x70c0b68955120a 0x5be555812482db 0x1da26b3c5310985)) (q (w 0x16ec4674d738cce 0x2f7437786bd085a 0x255439d873f14a6 0x1684428893f05f6) (w 0x1ab235ec9050a62 0x70c35e4a5390ce 0x35de01b81f68d7b 0x24fc55588850255))))) (q (q (q (q (w 0x195c2e4894a9af3 0x1c046364d7b8caa 0x35fe610802b1afb 0x18fa6c0c8670d65) (w 0x1cfc6c1c73b0e52 0x4ac55582fb12aa 0x30726c2c1c302da 0x156c44d881f109e)) (q (w 0x25641d5867d1846 0x25546198b01129a 0x239c4a3872505f6 0x250c0828113022e) (w 0x251409581291556 0x70c35e895702da 0x311468f836e983b 0x254c60e8d849b0f))) (q (q (w 0x183439f8954983b 0x25144a98c1d0bd6 0x70c0954c1d82da 0x255417d8aaa9b0b) (w 0x283a6c4c5eb0e7e 0x362e36383730cd6 0x30126c4cd891b09 0x25526c6c72d0d22)) (q (w 0x364639f8d8f85f6 0x2e3449f8c050d72 0x70c15c835506de 0x1ae64a889050562) (w 0x24fc35c87271b1d 0xae41aa836f171a 0x70c48289510562 0xbec580895486ab)))) (q (q (q (w 0xdd41ac8b8d127e 0x24144a8835506e6 0xd8235ccc1d0386 0x250c07b81131912) (w 0x4ac094830901fa 0x70c35e837306ea 0x7846084c058d72 0x210c2e882df1a82)) (q (w 0x168c386884f0fca 0xa3c33087628fcb 0x145441387e5111a 0x25344a585a10756) (w 0x1cfc5fa86290d86 0xb1c1a8855b12aa 0xc940cd82fb0e3e 0x45c46488e7128e))) (q (q (w 0x250c07b870d0226 0x4a406f81051556 0x253c4a089030256 0x36240e1816d128a) (w 0x255c35c89590e86 0xc0c16088ab0d7a 0x24144a88c050572 0xc6459846b9983a)) (q (w 0x307602283ca980b 0x3192545c1151515 0x1a446c54c658086 0x254c4a6894b06aa) (w 0x255430685fb0c0e 0x24144a885eb0e7e 0x36260e1816d128a 0xdd41ac8b8d1ab9)))))) (q (q (q (q (q (w 0x3576482895106e6 0x113449f8d870795 0x167c17d8041023a 0x1cbc2b28b1309ce) (w 0x5b44828951095a 0x1722589c6b90386 0x252c2d38a0f04c6 0x195432b894d0f1a)) (q (w 0x1ad41c483ab0cf6 0x11841f283e30d66 0xa8448289510b3e 0x169c02185e89b0f) (w 0x130c4a6894b1286 0xe941d5867b0cae 0xf8c35986b50712 0x154230859707ca))) (q (q (w 0x54005880a8087 0x10c2d0852f118e 0x25446c3855f0ad2 0x31b2021c2a100aa) (w 0x24fc1f085978712 0x1cb44a682fb0756 0x2db443380430de6 0x13d439a887f10fa)) (q (w 0x254c58989470e2e 0x25146c48d5d06aa 0x1ae402a81c302da 0x10e35e89570e0a) (w 0x24fc0b78d5311cd 0x25640e182fb1846 0x1bd435e89570086 0xb9c50f8c0486ab)))) (q (q (q (w 0x24fc555889914be 0x1bcc37a82fb06aa 0x10c4ac87430e0a 0x251c35e895712aa) (w 0x138c42583c886ab 0x25344a585a71a56 0x18342fd860712a6 0x31b2589c9450bd6)) (q (w 0x43c380880b0056 0x28fc61188e71aa6 0x104589873510ea 0x70c17d893f02de) (w 0x1af44ab87050d72 0x13d402189590e26 0xd540b68945128e 0xac405404392aa))) (q (q (w 0x5bc63d80410222 0x255402182fb127e 0x35e2021c6b90386 0x5be49f8aab1896) (w 0x43c1928bad11cd 0x1454299880b1192 0x1c3409284bd0082 0x127c31483a286ab)) (q (w 0x16842ce844f0852 0xd544a184b900ba 0x2b044a38c0f0de6 0xd5639d872712b2) (w 0x224c0ec87a505bd 0x11e4527875f1af6 0x602555c70d0e86 0x22343e487e50262))))) (q (q (q (q (w 0x1f92589c3251126 0x1b2c14782b90606 0x2c4c3b186550cc2 0xd44085819b104e) (w 0x150c22d856b11ce 0x18a4241894b0b3e 0xc944558aab12a6 0x250c00888c900ba)) (q (w 0x149c297853301be 0xd5425d84bf0a2a 0xeac0b7870d058e 0x251c4ac894d0e86) (w 0x1bd438887270e52 0x2b042f586f10de6 0x1ae4021873f0e76 0x251435e89570386))) (q (q (w 0x2504481895102da 0x642021c905129e 0x56c2c8812d0a86 0x251445581a108ee) (w 0x4a4032803f00ba 0x20dc50e88e70226 0x221c44887bf147e 0x14843a1875f1126)) (q (w 0x175201fc70d064a 0x134c26a86e705e6 0x22aa0b6ca1b15f6 0x15402e83e308ee) (w 0x9642368c1082df 0x5842c681310266 0x1e6a12cc19d02b6 0x4bc2028beb03be)))) (q (q (q (w 0x604224851f0a32 0x60c5eb828704b2 0x6743e48c4f113e 0x2094410882306a2) (w 0x41408984d511ce 0x20bc16f816f0252 0x5b43dc87e11002 0x250448184f10756)) (q (w 0xec0218949129e 0x2a1a097c71f058e 0xfec659819d08c2 0x19f428a84b911ce) (w 0x254c4678113009e 0x19431a862f0252 0x3dc4648943197a 0x1ca44a686ef0e3e))) (q (q (w 0x33044a941df8e76 0x252c4108629189e 0x1b5436b870f09a6 0x19f44a942598bd6) (w 0xdd43b58bd70d7e 0xd4418c8c4f113e 0x239c09788211046 0x414089825909aa)) (q (w 0x5b4400816f0252 0x77c4a284f10756 0x2edc3778729129a 0x255c560873b128e) (w 0x2c044ac871f007e 0x10c4a482fb12aa 0x3dc464894301be 0x1bcc39d403f8bd6))))))) (q (q (q (q (q (q (w 0xbec01f8955025f 0x303c39d403f9b22 0x254c23a8b4682df 0x25141d184f10c52) (w 0xe241fa85150862 0x251c5db84bf097a 0x5bc40581110962 0x255439f85eb1602)) (q (w 0x49402a804105f6 0x10c4a4803f0256 0x6a46b088e6807f 0x11dc2f588ab0e7a) (w 0x49c02a83dd07c2 0x20141d584d5020a 0x20cc4a68a1b147e 0xe8c2c78c33105e))) (q (q (w 0xe240cc83cf09e2 0x12fc25e84310a2a 0x11ec543877a82df 0x18d44a689530cfa) (w 0x239c1a8873f0c46 0x6fc0d589591156 0x14540b789451602 0x6640218949097a)) (q (w 0x28842c8416f807e 0x5be097816e83bf 0x252412ccb01176d 0x251a143c4c50086) (w 0x5be0b7828f9582 0x13ac08b81111015 0xa1c4a384ad0e56 0x35c20b7c16f0a86)))) (q (q (q (w 0x13ac08a88e70aa2 0x10c4a484ad0e56 0x10c4a482590a86 0xa1e37184d684b3) (w 0xfc25f81ab1161 0x135a0b7c4c502de 0xd562c782f394da 0x5be147812f02dd)) (q (w 0x19f423d8a871965 0xeac23b8bb2851f 0x254c31a894509e2 0x22ac473810b051e) (w 0x25344ac81bf0356 0x251c38887290e4e 0x2524560873b0e7e 0xfe01f81990086))) (q (q (w 0x10cc33a86350745 0x1da425d833b0b76 0x1cfc37786f30eda 0x145429089570e76) (w 0x3ec0218949007e 0x9640b780f71192 0x1cd46ac8592807f 0x2a5212cc47b02df)) (q (w 0x1a64643836d0d6e 0x1e8c44c428f9746 0x14841928a0b0e86 0x1ade6ac87348893) (w 0x1cd201fc03f1b1d 0x11d40b746b98c1a 0x1a4095416f8c1a 0x28fc54984d68d7b))))) (q (q (q (q (w 0xe1235fc7251436 0xb3c50b47b980ca 0x4940208c611016 0x3d40db8b17066a) (w 0x153427589468fcb 0xeac5d948b18a86 0x13ac22a83ca9287 0x1cac25a8a8789da)) (q (w 0x44c034880a9527 0x6a4092812b021e 0x2c4e08981289557 0x17425a3c05d0352) (w 0x1dea1d4c67f0752 0x3ac4054bd78cfa 0x2d1c5558c0581f2 0x1acc5c785949897))) (q (q (w 0x34ae38088849983 0xdba529ca531069 0x1cd26a9ca45141e 0x287c579875b0db6) (w 0x22aa6aec8311066 0x6740d088e71896 0x358608b81289897 0xbb42e283191a91)) (q (w 0x3e444a81f30dfe 0x35c6398894c9a93 0x24fa61fcc3f1925 0x35da6bcc03f066e) (w 0x1dac636826f0b82 0xb9c17686fb0e02 0xfc49f80fd1af2 0xdc2df81f69aef)))) (q (q (q (w 0x66408981249af3 0x20d42a6859511ce 0xf6c400880702da 0x10c4a484f10756) (w 0x1454636838901fa 0x1c8c01f893f14be 0x2fe65fc876482db 0x28f438185b903ed)) (q (w 0x21c44a645b985d2 0x251c47385e50a9a 0x45c089804f009a 0x11dc0b64d7b820a) (w 0x251c4a688ab0bf6 0x49c2758c6500ba 0x7dc1cb89451af6 0x3f402189491af2))) (q (q (w 0x1c1401f893f18da 0x24fc0f78d7712ae 0x104095416d807e 0x1b8c1aa4c65824a) (w 0x35c45db4d7b96d2 0x1d0c5948b690bf6 0x35c627b870512b2 0xa446ab8acf1aa9)) (q (w 0x283c3c68947129a 0x14046b8872f0e5a 0x2e3446485411896 0x255438284f70fca) (w 0x30946bc89450e7e 0x14542188319006e 0x297c17382e9147a 0x254437986f518da)))))) (q (q (q (q (q (w 0x3f40218949120a 0x35dc4ab803f127e 0x281c65185d0984b 0x45c6a74c4b8756) (w 0x150c458878709ce 0x2322458ca3b11ce 0x355e0ce8ca38fca 0x28ec47388b11a9a)) (q (w 0x1b846258947095a 0x286c57d875f0e82 0x1cd443b8875143e 0x253438a85fb10f2) (w 0x255427b83cf0e0a 0xb842e248b18e76 0x169c3b285b90caa 0x1d044a58a1f1a92))) (q (q (w 0x2da42f586071062 0x13dc3828d4d0b1e 0x150c68f45b98632 0x239c6ab85b9129b) (w 0x25442568c7b1476 0x1cec4aa80fd120a 0x255c61283191162 0x252401f893f1aee)) (q (w 0x25444a645b98086 0x253601f893f120a 0x49414584e3186d 0x6ac1ad8acf0d3e) (w 0x24144a88b8d1a3e 0x28ee01f893f01fa 0x1a442d383a50bbd 0x254c4a58a1b09a6)))) (q (q (q (w 0x17ac303882f0dc6 0x35342c78b6902de 0x253451d88e71aae 0x22c42dc89470e2e) (w 0xf3c6bb89570e0a 0x309439d895509ee 0x10c4a4803f127e 0x355c5b445b98632)) (q (w 0x492458c7430aa2 0x16545db8199022a 0x2aac45584770b16 0x224441b88b111ce) (w 0x16e44ac87430ebe 0x255c38280fd0632 0x1cec4aa84f71aee 0x252401f893f184a))) (q (q (w 0x333c0b645b98086 0x35dc02184310746 0x31b467080370dfe 0x1f9416782ed0e02) (w 0x1cec4aa80fd05ce 0x297c01f893f184a 0x24fc07e82e70e02 0x1484651416d807e)) (q (w 0x35dc4ab80431292 0x5b251dc03f127e 0x5b651d83cf0b72 0x1b8c3e48a270135) (w 0x13cc2c783551076 0x22ac1a289470a9a 0xdb4082811711ce 0x23240cc81ab037e))))) (q (q (q (q (w 0x93c6018263024e 0x252c0fb80650fca 0x292c1cb8ce10e32 0xbb438082cf18da) (w 0x253c4a0890305ce 0x309439d895501fa 0x10c4a4803f127e 0x251451d8d7712ae)) (q (w 0x1e2c4ac45b982da 0x22c4280850506ca 0x251c473854109e6 0x4ac08b811302d6) (w 0x10c44058065024e 0x31b452f8a4b19f2 0x10c4a480fd120a 0x309439d89550e0a))) (q (q (w 0x35dc4ab803f127e 0xc640b689451476 0xe646af47e58b72 0x6646aa83549157) (w 0x49c09581050226 0xf341fd48b180ca 0x101c2158bb7129a 0x5ac082854106aa)) (q (w 0xa461081270332 0x22ac26188b11016 0x28f44a3871709e6 0x12bc25884ad05d2) (w 0x16e43f28701094e 0x255451d816d128a 0x3f46bb8c250e76 0x10c4a4803f127e)))) (q (q (q (w 0xba451e81f6807f 0x1cd436987788087 0x20bc3698d0082d7 0x1cd46ac858a82db) (w 0x281a2dcc7170a9a 0x18344a947e59826 0x23262d385c49163 0x282a473c6290e71)) (q (w 0xcfc147494b8e3a 0x25361d584d4851f 0x195c38586011ab9 0x289e397873a929f) (w 0x28ee19e853f14b9 0x176a555cb630b1d 0x2d8e39486170b4e 0x1a0c1d384470895))) (q (q (w 0x1742223ca3f1436 0x2ede26a844b94fe 0x33225f4c71b17d1 0x1ab2601c5a30e16) (w 0x2abe33e8be9155e 0x3252609c4ad0975 0x28f46bc4c218e4e 0x6bc64c836a947b)) (q (w 0x30de1cb84ba984b 0x2f6650d8afb17b1 0x1dda651c1b306e9 0x17b42d84cc997aa) (w 0x12a41aa4ccf8b46 0x3526300898e9a03 0x12f26aaccd70e69 0x16726abc4bb006a)))))))) (q (q (q (q (q (q (q (w 0xd440c04d5d8386 0x28742a888a10f92 0x2ce60368b389abf 0xbb417382cf19c1) (w 0x35de06783769ae3 0x141c2878d57097a 0x261465889409b0f 0x11d44c7861d0c6e)) (q (w 0xde41bd85eb07b6 0x3626627880706fe 0x16725b1c67b16c5 0x1a643c64d8b835a) (w 0x35de07d8d769b1f 0x256a6c8c19f16e5 0x6741aa4d9385f6 0x365e0858d958a9a))) (q (q (w 0x25044c08aef131d 0x184c303860d00aa 0xdec1ed83dd0bd6 0xe642614aef86f2) (w 0x18345c44d9981fe 0x291a6cdc37906f6 0x177a523c37d06f6 0xee6396869d0772)) (q (w 0x1e1a6cec1eb05d9 0x20926cfc72d0d22 0x6b40a24cc7998e 0x331c26e4da18372) (w 0x2502663c37d06f6 0xf826d1c3e10c26 0x8842f04ce999d2 0x5400583769b4b)))) (q (q (q (w 0x10ac6d4c4831b4f 0x1cc6d14dab9312 0x22bc0df812300aa 0xde41bd8aef08ee) (w 0xc2c19a81489b47 0x36be17e89409b5b 0xddc6d682ed03d2 0x6ac0924dad9aee)) (q (w 0xc2c6d9c1471b63 0x34c06c82e7142e 0x51206ccd771b5a 0x13b26d6c1b70356) (w 0x9bc0fa4db58e62 0x36e615e8ace9b6f 0x49c09580d31b59 0x36f603b81269b77))) (q (q (w 0x4aa6ddc0771b75 0x36fe1bb8dad00de 0x32c2544c7311511 0x36a2658c37f06f6) (w 0x7a41bb4da9891a 0x370617382ed059e 0x361c17d80d912b5 0x370e256897881b3)) (q (w 0x371634b857b0f19 0x1daa3b7c53f0edd 0x371e339874d0676 0x3fe06780ff06ed) (w 0x331e085854d198d 0x7726e4c6231309 0x13020eec37f06f2 0x69407f817b0062))))) (q (q (q (q (w 0x1db437c87510296 0x361c29f833d06ee 0xaf431886749b97 0x21226e6c36d0e7e) (w 0x36b41b74dcf8f4a 0x372c0a4830b061e 0xfd403c4dcb9b0e 0x49c6e684bf016e)) (q (w 0x2de1b6836f0e7e 0x3736275845509d9 0x9041878437016d 0x34c06d80cf000e) (w 0xdd41468af6816f 0x2bde4c4890f06de 0x2bdc0db81ab028d 0xdec39284d895ef))) (q (q (w 0x1cac2754dd186fa 0x1dac05b8af69ba7 0x1c9466340b78eda 0x331e29d8ad095ef) (w 0x2de05b86ef0e75 0x33c185833d1b65 0x361c6e580b701a6 0x12fa05bc0d91326)) (q (w 0x12f26d9c4bd0862 0x36b40954ced99da 0x256c17c803f00da 0xe140a4830b05ce) (w 0x35dc676870101b6 0x36243764dcb921e 0x1d0c27882c70e1a 0x285c4cd897512b6)))) (q (q (q (w 0xdf4580873d1b7e 0x1c0437980ff06fe 0x1bb625689790e4a 0x1bb26dfc02b0255) (w 0x264c05b89971b0e 0x5946df46ed81b2 0x3fc37684bd097e 0x361c05b8dcb06ee)) (q (w 0x34c09246ed92fa 0x1bb406d84bd02ca 0x2dc6c38dcb01fe 0x1c8c2ff8cb081b7) (w 0x26244878a2c81ff 0x1bb60db812482cb 0x1e2a516c9891b51 0x16726d4c315061e))) (q (q (w 0x2f1c4a04dbf8a66 0x37565ea85d09b97 0x18946ebc1c51281 0x1c2c6654dd98e7a) (w 0x2c044cd4ddb9302 0xa841a283729bbb 0x218444e86b30eee 0x19f42e88afb189e)) (q (w 0x263c39d8729130a 0x35742cf84611b56 0x17ac0e1837f06f6 0x265c3a1871f0e7e) (w 0x19f46ea8be89b57 0x37563a1837f06f6 0x14bc25f8c0f0745 0x2a7431485a11aee)))))) (q (q (q (q (q (w 0x26146ea898f145a 0x70c39d86f30e52 0x36ac2a1873f0bd6 0x361c580899b0e3e) (w 0x2dc4cb80d91326 0x17ac39f40b781b6 0x332c57e8cb081b3 0x2bf6560897881b7)) (q (w 0x13aa6bbc4ad09cd 0x52a6c3c4e7009e 0x361c189850d0af2 0x36ae395800d095a) (w 0x344c3148dd5131d 0x514189817d1a5e 0x446d980f70292 0x14341e383c5130a))) (q (q (w 0x12b46c384ed0a86 0x344c48997022e 0x344e2f5872b016e 0x5241ce85a90625) (w 0x331c29d80f70976 0x13b41e383c50022 0x361c286800d022e 0x2dc689872b095a)) (q (w 0xf1427443139312 0x1cac2568d86878b 0xc4e18986a48b53 0x13b2663c04d09d9) (w 0x36ac1e386fd022e 0x1c7c4c2899b0e56 0xc4e05b83130e46 0x50c28381b90b39)))) (q (q (q (w 0x29c5694d138296 0x69c2ce85370022 0x36a400689890292 0x6142ce41a78e52) (w 0x69c28885070f16 0x346d48d130e52 0xdba0c2c729016e 0x514185830f037a)) (q (w 0x34286856d0296 0x6140898d12834f 0x2dc00681a71b52 0x285435641858e52) (w 0x195c38584750b5e 0x185c311898112ea 0x265c33d87370bd6 0xdfc1bc8c210f1a))) (q (q (w 0x69e3948d0f131e 0xcb45f0453786b6 0x67c3c388af0d3e 0x50c57b85110332) (w 0x14dc1a288eb0296 0x26244878da9034e 0x25e405b800d025a 0x6144be87290626)) (q (w 0x13c46c48c4c834f 0xdf41bd862312ea 0x150c288c7390e4a 0x25e40c2897d034e) (w 0x14420c2c7290626 0x25f20d3c7290a96 0x266c39481a71bb2 0x6161898979030a))))) (q (q (q (q (w 0x69e1d184330ed1 0x14c439d8bdd0dde 0x375a29bc3cf0a23 0x25f400285370c62) (w 0x50c2868d8a942b 0x1db418581670292 0x3450a87370dde 0x1cda50ac97d0a62)) (q (w 0x28d46b386f30b76 0x14c450a8c83121a 0x19b41d1473792fa 0x14c451a8d670cce) (w 0xc2c0b381488cdb 0x21bc33685371566 0x1400685310e6e 0x420b3c97d079e))) (q (q (w 0x1684286844f091a 0x44c0cb45378b3a 0x29c187800d1b42 0x440a281490ad6) (w 0x2624283852f0a66 0x37520a2c97d001a 0x15b44c7899b0bee 0x6b42ce85370a86)) (q (w 0x35d22b6c7251312 0x160c1228315061e 0x14dc286844f0296 0x70c006859d0b42) (w 0x59c4cb81450ada 0x25e44c2897d1312 0x1e1c699878a828b 0x375a18ac72702cf)))) (q (q (q (w 0x25f40a289751502 0x51605b8313030a 0x263c4a0870b01b5 0x18bc31a863b1302) (w 0x170a06dc9970bd6 0x44c52b450d872e 0x15b605b853780ca 0x208462780d91961)) (q (w 0xdec1be854d09ba 0x2502336c7250216 0x15b4475866d1502 0x6144c2831312f2) (w 0x99c0b2456d828a 0x6a405f80c31b52 0x22bc4c78727013a 0x1542a188eb1336))) (q (q (w 0x2d74230847708ea 0xf6c1f08a07148e 0x3fc4298b6d1046 0xde41be837b0bfe) (w 0x37720b2c4f10e4a 0x13c41be837b16ba 0x263c15f86cc84cf 0x11dc23a867b115e)) (q (w 0xdec1ed85d108c2 0x8da2ffc37f06f2 0x1b3433d85d903f6 0x11dc45782bf00be) (w 0x263c1bf837b08c2 0x313c6c485ff0bee 0x13c41338821100e 0xaf44c745d98e4a))))))) (q (q (q (q (q (q (w 0xc3c1b6466d8bee 0x8140f3824d0616 0x262448782370472 0x15433685f11302) (w 0x36242ff85d907ba 0x99c4108807189e 0x25d427881651282 0x2dc1bc837b0ada)) (q (w 0x261418989790e4a 0x8da0a2c145030a 0x12b465e416580c6 0x99e07b8ae0830b) (w 0x21fc39a4313895a 0xf766cd860d16da 0x297c09285071b59 0xdaa2b6c4ad01fa))) (q (q (w 0x15b44ad45d986ae 0x15b608b800d05f6 0x7ac4c285ef1301 0xaf411b82390412) (w 0x17ac4a0895b00c6 0x1c6439a82fd05f6 0x264c2b680b68bff 0x141c25e456d828a)) (q (w 0x3f4091450f8a1e 0x25044ad80630356 0x19b608982fd05f6 0x36ea39bc1990b1d) (w 0x6fc061450f8a1e 0x118423b82bd115e 0x368c577898f008e 0x3f428789751b36)))) (q (q (q (w 0xbec01f895b00c6 0x291c410880705fa 0x25e4279866d11d6 0x264c38c80b70ada) (w 0xcdc6ce456d828a 0x1c1438389971302 0x169c1048c708cdb 0x1be46c34a158782)) (q (w 0x2f4c3b84a358dde 0x2b4e0318dae948f 0x41408b8dd112f1 0x2bbe07e8d9295c3) (w 0x25f40e18ad30256 0x5144c980b70ada 0x51615e86ce816f 0x297a2b6c0111459))) (q (q (w 0x1234241856d0a12 0x28b64c485a10b3a 0x3f4569c3970985 0x49c0278a2e95ef) (w 0x3725e9c0fd0732 0x44407582cf096a 0x313625884bc97bb 0x369a516c1c31459)) (q (w 0x10dc22d8c718022 0x14044c486cf0d9a 0x343e3168dae886f 0x344e119829306e5) (w 0x7ac5518b8d055a 0x262448782fd1282 0x341a699cd0f0386 0x10dc2cf4d078cce))))) (q (q (q (q (w 0x120c4c4856c886f 0x17ac594456d8856 0xa6c4cb899b16ea 0xc6419b8b8d141e) (w 0xaf45518a4506e6 0x34cc6d78989121e 0x34ce51685150386 0x25e4475810b09b9)) (q (w 0xdf41bd86e90ad6 0x26246384d678a86 0x31c46b3859e98e3 0x1b41d1456d8ada) (w 0x3f463d852f0256 0x359e4ba84f512f2 0x124c31c82bd086d 0x34cc6d781c31ace))) (q (q (w 0x45c1e24437945a 0xe841bb8563078b 0x14bc63d8bdd18e2 0x359e27a89790a4e) (w 0x358c258806f0709 0xe5c1fc8045196a 0x18ac249890f1106 0x34cc21b8d6712ea)) (q (w 0x19da21bc0b7145a 0x12c46b1488384ea 0xbf40e18dca945b 0x1be45664cb581fa) (w 0x1cd2699c5311906 0x33a61bc837b19d2 0x2f7463d802b06ed 0x10467484f512f2)))) (q (q (q (w 0x70c092812b00aa 0x2dc69989970e0a 0x32d44ba860d0e32 0x10de07e8437131e) (w 0x32d622784510f19 0x1da221bc4371b25 0x10a421684bb0df2 0x34ce0e1859e99d3)) (q (w 0x160a6b3c52f1ab9 0x16845608d75835a 0x14bc580840b080e 0x3fc4c24d679ace) (w 0x362631a861d12ea 0x359e21b8d671325 0x264a658c7231961 0x264a6c5c4370e76))) (q (q (w 0x264a6cdc4370e7e 0x23aa6d0c4371bba 0x1374638810b0ad6 0x167c2d085430a02) (w 0x208c56089790386 0x368433e85d110a6 0xdfc1be837b0e46 0x17ac6b384371326)) (q (w 0x30344c24d9b9b36 0x366e21b89931b36 0x167c2d085610ad9 0x266c60b88eb035a) (w 0x208c5608b0112f2 0x3fc0fe8853189e 0x2a7431b89751282 0x2fd44c287230e7e)))))) (q (q (w 0x264c1bd8d9b131e 0x361a2b6cd67086e 0x36c6e44c178966 0x359e312873c81b7) (w 0x26044ad870f1995 0x303c31880fd0a22 0x1540e1873f0256 0x214c4208b6d07be)) (q (w 0xf3c2fb85d1109a 0x1c441bf837906f6 0x2614393899b0cfa 0x18dc4ba898f0e52) (w 0x25046c5873f1502 0x118421b8993038a 0x4378ada 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,124521868339641412000743429),(18,515044718053547161499015979150),(23,125355601207437),(31,1376296),(33,8412530547011919970436),(48,8560226109437932347527),(63,25942836127355921462632720756362311845709443399697),(75,3189150858733221330172583010611119795462086660),(77,26125523834744210752942738446213621525698821931025),(86,131401304367238),(91,1269827),(101,126033542186047456325828627),(108,2039913),(109,9298280537563423752259),(112,160632552899383761503378287184471839129619),(120,1026936177184645267),(127,1612345296346964009),(151,2040019),(158,66499000599473590939918484),(162,1085497268139327657),(170,314474553079768619037713752093),(177,837758051981418645),(178,1044931881915957383),(179,77078245480486929828659406),(181,7748811437892340124226825084403774),(182,13023973338070658039870),(183,2454463750954141640928244831690784),(194,139102650998985),(211,76473782489603824818888836),(226,1843241),(238,107598678058756988245286953),(239,14056855885013754445856),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(257,10847144907794660253702),(262,105014636109975),(263,126455515512999),(264,126455112851590),(265,126455515504774),(268,139654620700759),(270,8892371098750474584199),(271,1013430327111630998),(286,14794766160564486242338),(292,1026924081684324520),(300,20106967047816328580752112791568252945),(304,130870204740245898366582796),(307,16980263069),(310,108313439240333),(318,14093884494344268161071),(323,103367696007569365969592342),(324,126941269622481847775969294),(327,77078356160951922109882530),(348,1085496165540438178),(361,102266662445202),(377,106692057435979169445593110),(390,15385147574504980783164),(393,16980304029),(394,77078245493997728710770894),(404,14314948152665208881180),(406,1053946228331790493),(415,77078356138430072796651682),(421,115457101795695840444506143),(426,2393564522011669832017055712542742),(427,1053947327709200543),(443,80273342496835),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459208065542299652),(456,1459221259950268420),(465,1026932878649892996),(468,886400735609443500039458119753),(473,12027664488512367419398),(474,12027736546106405347334),(476,9408884439714182586569),(482,122060220784775),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(494,299617157098894243276970860611),(507,10738647187),(514,15053020595190753755202),(516,923326993851793540),(519,932334193106534532),(522,986377388634980484),(524,119860593524899),(531,128452353245149422426816524),(538,125357748953229),(539,1843267),(544,77078097884006443725979810),(547,8376949637233741160043772073599049),(548,2576175540341175249067532026814493),(549,103669742959008987713650758),(618,12617996333166656798742),(621,1144045712428351662),(625,122608969900183),(628,122060220711062),(631,1013428127551529110),(639,126941712488478997090025498),(646,1062977070778040521),(647,110512261259412),(667,13490184327),(668,15348200036564627947600),(675,14093884494344469831742),(702,9371954918370892693659),(715,14094344261),(722,1819510331262394434),(724,136904097587335),(732,2454458795566616722231602266636319),(748,70729097215955624801861791),(749,9187586565073144701154),(767,113647918982471148360106051),(822,6678482544391864885315),(826,1080994217999302828),(827,1135039063399170220),(828,1135037413527748780),(837,15053047628335000698926),(838,13503584177088541343790),(839,13503584176538181550126),(849,1080995317645164718),(850,16712007895),(856,2535603289261842429467073706270749),(859,13023946316472826789976),(860,113643491687329515422023753),(862,87970863521925),(863,124826276897696022006521938),(879,12617996333166656643094),(884,1085491219684516000),(886,10537320596),(923,12987232960764153921624),(951,1139548160517439645),(957,1720444884026638398),(958,1616862092597116990),(961,77078097816453000413569202),(966,140203706269886),(967,626468390156264043585507541154),(969,126033025614159698469126149),(970,14647012050793696116740),(971,12617900199),(972,14942159955973048942596),(973,15089733908562725355524),(974,7748447747163028619411),(975,14352044302795457003554),(976,14499618255385133416482),(977,15385147574505182036028),(978,3547445),(979,314473343563590139808772784150),(981,3350797),(982,14352044320389790793794),(984,3252501),(985,3350805),(987,3350811),(988,7785431311700773118084),(989,2892061),(990,8892371100950437871782),(991,3547421),(992,3383583),(993,812120101089506725772176728081),(995,3514655),(996,3547423),(998,10737934397),(999,14499618272979467206722),(1000,14794766178158820032578),(1001,14610298719827390726178),(1002,14942340130748496445506),(1003,14905446625006743552034),(1004,15089914065743839068194),(1005,126035018231867610875183154),(1006,3252537),(1009,3416373),(1010,487341176321185540725606491530273262977062),(1012,9372081014208897974367),(1013,3383607),(1017,314474553079782138636379930655),(1018,3252549),(1019,14020088509750529450013),(1020,129202415255684),(1021,3252551),(1022,80273342496803),(1023,80273342496875),(1026,3449161),(1027,3481929),(1028,129661131472797063147208712),(1029,756685010740740136),(1030,1026900988382969956),(1031,14610298737421724516418),(1032,900800198816596040),(1033,1134987379439861884),(1034,1143994578694602878),(1035,1080944183911415920),(1036,963850593599782998),(1037,103669669145009445507989540),(1039,3449175),(1041,3514711),(1043,2474681780119004701627357191184404),(1044,1035908187637710950),(1046,1008886589873487968),(1051,3514721),(1052,810728206269186100),(1054,657604719426961424),(1056,3416421),(1057,3449189),(1058,3481957),(1061,1085491220154278048),(1063,3449191),(1064,1139534412930941090),(1067,14462814868921438027822),(1068,14610325770565971460142),(1069,38388006967746293204910118),(1075,3481969),(1076,38388006967746293205008422),(1078,124826092412252981700476978),(1079,1139543211641626824),(1080,36574286151890077655572502),(1081,1031448572636463213),(1084,309521584107501461302619562044),(1085,1482915),(1089,1135039063399170189),(1090,8412530547011919970441),(1092,1080950779504418839),(1093,1117012568181407864),(1098,1031423832416747653),(1099,14020088513050473963580),(1108,963857191609106565),(1109,905331838540906661),(1112,8855193826645483528232),(1123,9408893443614701092999),(1124,1062977070912282788),(1127,9335178533160573698252),(1139,136905708413157),(1142,711649014467035166),(1158,1139542662422732948),(1160,574473093641759578005508784260),(1168,571997214337965579348380541060),(1173,1031423831812767891),(1185,2089328377956747197197808744792086),(1189,14093884498192559169598),(1190,103366958029716727928528918),(1191,106692315812007136153272408),(1198,8892344063958369771656),(1211,8486403092793753395252),(1213,9408924974859943280809),(1215,540425225560827177691266369660657860788228),(1217,8855473082259450224692),(1219,815249400431542405),(1221,8855464075059792781364),(1222,1026930674324349033),(1224,1080990362527146085),(1226,108203214782563847118823462),(1228,138553766912117),(1230,950367834143244420),(1273,990891432280555627),(1283,103366958043230825345597513),(1284,1080973869852729385),(1285,14093884498194169839678),(1286,1720444885033271327),(1287,1148546560659128482),(1288,1720444882952806462),(1289,76773726359066966777659550),(1290,77077581330140232613699719),(1291,12148162717),(1292,1148536116574019782),(1293,3383639),(1294,1720444885033295903),(1295,3416445),(1296,3121505),(1297,2535603292888878138225496202870864),(1298,2535603292888878138225496202870816),(1299,17114800343),(1300,115457101795695841719935038),(1301,140203706269907),(1302,125907571474579),(1303,8117382633035131830404),(1304,110511657296005),(1305,16846127252),(1306,138003609215111),(1307,140204713017564),(1308,1148539965200285846),(1309,17114833053),(1310,70427197824966591354544276),(1311,3383679),(1312,3137917),(1313,314474553190408551085338230815),(1314,132503299268768),(1315,9335065932173229392032),(1316,115462211010693),(1317,115462211281029),(1318,3121521),(1319,2576175539736601708340871393149008),(1320,1130533264211607716),(1321,13023910283277224443984),(1322,123705729663112),(1323,10671538312),(1324,108203214782563847118823494),(1325,3137913),(1326,140204712886460),(1327,14765670581),(1328,136897654292552),(1329,13540387581146570522690),(1330,10805313566),(1331,82472499675166),(1332,1148505326489878670),(1333,140204712886453),(1334,2892119),(1335,3137889),(1336,14130642861308324216864),(1337,16712007911),(1338,16711999689),(1339,1139510222399996052),(1340,6641503475754548494366),(1341,111225640025578959729721392),(1342,64987179143083960426365063),(1343,2941271),(1344,16711753897),(1345,8707894651363880632489),(1346,106692057435979169445593158),(1347,74357424376962982666748038),(1348,1040449725517078678),(1349,1108009217821393055),(1350,14093884494345342271571),(1351,136905708085417),(1352,120960373596361),(1353,75264118741668453634171014),(1354,140204713017532),(1355,6863004042621361627236),(1356,70729023410963282522292359),(1357,125356406153333),(1358,16712081609),(1359,9999646748),(1360,8633913993345218453666),(1361,132503768998048),(1362,1085491220020011168),(1363,1139548159443697773),(1364,136905774579798),(1365,2576168112700238546999185020272672),(1366,139650057355305),(1367,314473646385435442613838397520),(1368,136349442048052),(1369,1139543212245614780),(1370,12147933320),(1371,139647976980532),(1372,12617949362),(1373,131951395471412),(1374,2150158270771006118241827568320546),(1375,9408979020804787773602),(1376,2040023),(1377,109959216545864),(1378,103366240927891),(1379,12617949331),(1380,132503903371433),(1381,7933005284632488460420),(1382,139104999932085),(1383,17114202271),(1384,14765711508),(1385,125908846977172),(1386,9408893423270581600418),(1387,77078356106875737340190885),(1388,1139548159443640477),(1389,7896021713497137275014),(1390,76473192157747075364536482),(1391,314474552489441286233616810015),(1392,1540314094749024323),(1393,1044947826982305928),(1394,1053947328648847525),(1395,1116972980930379896),(1396,98966851813428),(1397,117658549485654),(1398,1085495064887853192),(1399,10000212035),(1400,127554691555464),(1401,3449209),(1402,135802303979668),(1403,125908846977205),(1404,1013428126947205270),(1405,3383655),(1406,16710811715),(1407,14093884494344268505150),(1408,2089209),(1409,314473344153958015459305963568),(1410,2576175540341064627155385100779568),(1411,8560329678483520290951),(1412,1040442026653720711),(1413,8634089650774794084512),(1414,1044934630963486856),(1415,132503903215776),(1416,7748727257969557929808502066757654),(1417,87971601645703),(1418,4746658316116929172625806335336584),(1419,12147990664),(1420,83021986971678),(1421,703187724824897537175839735820),(1422,8892402627794479456421),(1423,8892402610751847866504),(1424,103367622126017478889357334),(1425,1085478022457639048),(1426,16979984541),(1427,609139345669368572183893950536),(1428,38388007003775639376035900),(1429,114852565098911131708653597),(1430,106389051217826614903808017),(1431,110511657238673),(1432,14020520860264573075516),(1433,125908175454341),(1434,110513066606725),(1435,117658348609669),(1436,92919471251589),(1437,5152286701149998147341654684778638),(1438,125356405981225),(1439,1044961022799585444),(1440,2271904730338006202848682145497134),(1441,115759001083088888255889430),(1442,115759001083088888255889478),(1443,10671497351),(1444,2109610786955935926285395525107720),(1445,2109610787560398836092710112460808),(1446,1148557009711120606),(1447,14020592917858611003484),(1448,623994323983129723818510745796),(1449,76171182140357687318487176),(1450,9335106447525834768546),(1451,13023964333070359429180),(1452,2535603292888472287334577115463712),(1453,107598936367221066481573924),(1454,103367843486943064869191750),(1455,8633891476446593253538),(1456,9335097462319832735940),(1457,136904701681775),(1458,15827743316089871466576),(1459,38388006895682650980876319),(1460,2535603292888472296343975930331168),(1461,1148555905367113890),(1462,3514697),(1463,1085498367650693229),(1464,1053939080700879005),(1465,106389641527148872540094481),(1466,623994626362167588914137006252),(1467,67102393593621030745907350),(1468,8855464086055177527368),(1469,3547447),(1470,1967621539120760380468360454078472),(1471,9408965512753543889007),(1472,70730683680981960566825122),(1473,812122821504678280811744927752),(1474,66497856896837421320347788),(1475,2109610786955935926285395390889992),(1476,812122821762973238486863757380),(1477,7708197100478817945883887129886780),(1478,1053946228801650850),(1479,3023201),(1480,9408830389920510238877),(1481,2924873),(1482,66497856797758229383905413),(1483,900799097895395409),(1484,66497856775238581375606917),(1485,9335097462319832473764),(1486,67102393472023290916814995),(1487,140199545135264),(1488,855787295105867921),(1489,1148557009711120574),(1490,14093623317),(1491,95668787273862),(1492,108203325436006141721624614),(1493,1044961022799282309),(1494,38388006981251043833643039),(1495,13208332683068834390054),(1496,66497856775239681491239059),(1497,240188780625143531241661005846),(1498,125908846542981),(1499,19608344260406572436277187413438677014),(1500,9408947493956987871391),(1501,87970863448087),(1502,4868332964281059952614886513688712),(1503,114852565098911132782731356),(1504,114852565098911132782338093),(1505,106389051217826615441072201),(1506,12654903335411828588624),(1507,110512261300372),(1508,76473782543656368075407570),(1509,314474553079800153585719427120),(1510,14430011540),(1511,16644923433),(1512,1085498367650930864),(1513,66498336566246875738685576),(1514,3137895),(1515,14093884491596093440062),(1516,8376927353406708660923870835425302),(1517,8633932009941945811089),(1518,118209647952019),(1519,1139547610291863733),(1520,9408893423269641978001),(1521,139100369068205),(1522,10738647173),(1523,67103020796438582157107354),(1524,14093884496544566927454),(1525,17613853160286055090968586459025743899),(1526,3137893),(1527,14130714927699528908848),(1528,2576175540341064627155384631164976),(1529,115458654150789),(1530,16712081639),(1531,8855513620156406562960),(1532,13171538282360964087868),(1533,9076811512392852299974),(1534,136901277958196),(1535,1108009218089869510),(1536,135254360244374),(1537,107599010140684363347304516),(1538,815243901531111464),(1539,103915996954748),(1540,136905708314825),(1541,1053941829479948433),(1542,2040039),(1543,16577200261),(1544,2576140873485644109582156943425570),(1545,14765711556),(1546,896315842521899142),(1547,1108007568822427783),(1548,136905708331209),(1549,8412616116501197168692),(1550,1035941177416278153),(1551,11208491143),(1552,1148557009912316094),(1553,1720444885033213983),(1554,70729171056982811749900433),(1555,12987503176741796053024),(1556,120956212289669),(1557,135255702618238),(1558,108505372441484010185310244),(1559,8302039248048467902494),(1560,132503903264928),(1561,16711999717),(1562,14094344285),(1563,125908847050953),(1564,1121525515468800072),(1565,12148162724),(1566,104465350058144),(1567,9335165015761937146024),(1568,1013430876196380832),(1569,1139534414541824160),(1570,77077654936946151460700308),(1571,564567155771003225575670390932),(1572,8892384589205774532767),(1573,32704912909837459155355109876975853687194704822345),(1574,14765162643),(1575,3481959),(1576,9408893419421351280785),(1577,138001327235220),(1578,59489889687644719326815724927050891286),(1579,12655011434998635757656),(1580,126035128867289459990429732),(1581,38388007003775639510253630),(1582,2454463750953809586020820575731734),(1583,75564874335441879278280861),(1584,103366240837765),(1585,15100723348),(1586,10738630791),(1587,1139548160853319868),(1588,8855401035659521876039),(1589,1080994217999302821),(1590,14094467253),(1591,124807187701924),(1592,119860593524803),(1593,12148015240),(1594,8855148792848501743646),(1595,812122821762932697843544236040),(1596,124806717800596),(1597,14430011573),(1598,9408965512751396298927),(1599,1080994217999442085),(1600,8634089633180795814047),(1601,139103322128532),(1602,9408911461862038323366),(1603,1139539361270186146),(1604,1135011022027219100),(1605,9076870068535266418886),(1606,846786653983331405525146026057),(1607,2576175541550174941234547688718396),(1608,16644472873),(1609,9335165022361691324597),(1610,1148557009710989502),(1611,9335079442970970595496),(1612,1053944579265675409),(1613,108203546837467972772864041),(1614,111225344864159682825683021),(1615,1130538760830238870),(1616,13208364209916567396393),(1617,123707676033183),(1618,520009947818923642036836729175129367117886),(1619,1117018059497611305),(1620,1080994217999442092),(1621,77078171589914098054824056),(1622,4219238909303071902720534913286276),(1623,887303695062114436),(1624,1612345848116043817),(1625,14093884494345342296095),(1626,140201759989950),(1627,7674777890300112208007),(1628,1148536116574019785),(1629,9408979024650863870072),(1630,139102315454665),(1631,1148521270884958367),(1632,2292184663456931934276724996833312),(1633,886403455877045606638934597702),(1634,13135108664975164244003),(1635,9076766473646993891463),(1636,13245334269154263154750),(1638,14020097521898996146236),(1639,107598678099293235598630948),(1640,127008492937417),(1641,13134604256868827963428),(1642,1148521270884950161),(1643,3088741),(1644,9408924972660920287408),(1645,107598678076773038438522948),(1646,74357719601440902302326985),(1647,812120101421584151194838286344),(1648,108312969494662),(1649,76473450488747290592059524),(1650,8634103167071704154212),(1651,1108012516356202646),(1652,139102986576077),(1653,14093884494345342009403),(1654,9298167939327006572692),(1655,579421832775745762476176982148),(1656,631423777865780785903043862685),(1657,981902380337037398),(1658,3995892212767469942516154976436232),(1659,9408947493957323702462),(1660,7748537834000191078547),(1661,314470019275912685751533813801),(1662,77078097884013042943230114),(1663,9335169515515287289976),(1664,2393564522011669845528404686012438),(1665,8892371093253386739848),(1666,1026936177184374916),(1667,1139543212245352635),(1668,626473226634512921529914081442),(1669,2576175539736011349473519827648544),(1670,70730204155725630730969234),(1671,1085495618669846595),(1672,2941239),(1673,8560081979954259329184),(1674,128149715970889940585807904),(1675,8855446076609772716231),(1676,12617949347),(1677,138000857333908),(1678,596757829508571833215095210146),(1679,77077655117112678356000930),(1680,13208337187768711561257),(1681,8855419053362740494448),(1682,13614134027244725207072),(1683,2292179711696774801765023678332960),(1684,118210990350469),(1685,8412665656650008526985),(1686,594281344819589377503037358216),(1687,15436906723),(1688,1044949476249747589),(1689,15101313232),(1690,38825129559574344707721234465485113576522139844649),(1691,968389929234120836),(1692,2576168112700718175857000131002400),(1693,14093884498194169970782),(1694,140204713058509),(1695,17114800360),(1696,107599010100150317097787465),(1697,1067478469435760772),(1698,99139259408901681300668424),(1699,12101964889459450839107),(1700,1080930438069657667),(1701,9408947483511157833926),(1702,20771641892934877130853226317491961888),(1703,1076486768202145926),(1704,981886983952621719),(1705,77077913385021816937136288),(1706,13171520269062503202904),(1707,14765670533),(1708,3088737),(1709,13909281932424078098464),(1710,15101313244),(1711,38388006895649661806395414),(1712,118208238518407),(1713,125908175888532),(1714,1121501323059380382),(1715,136905708331177),(1716,10738532485),(1717,1013431975842226336),(1718,115759148765143262890180658),(1719,8154397739816322244744),(1720,887312492832915590),(1721,1139548160853319900),(1722,76775091584784699926102177),(1723,135254830145734),(1724,1049447026616762533),(1725,170160791926406762045179126039182974386198),(1726,13154820275),(1727,99516540854405),(1728,15680241429891131244592),(1729,9187559540726332719272),(1730,15100706952),(1731,1108007568553951367),(1732,13208990285590042271785),(1734,9408924973760431661218),(1735,1148550411030347951),(1736,106389641527148872540086289),(1737,12080586819),(1738,2393564521407059343750799619760150),(1739,292183169117072673797705031709),(1740,120959769223301),(1742,1031427680908943508),(1743,1148555360108077278),(1746,609138438975003871658112262309),(1751,11275280451),(1752,10671538324),(1753,14094540948),(1754,1040449725517054102),(1755,1067452079008948356),(1756,140203907162271),(1758,110512261218452),(1759,123709957603485),(1760,6936791016166011224131),(1761,14160674883),(1762,1148550410023714975),(1763,140204712960173),(1766,1108003719927685270),(1767,2924853),(1768,1540279456911351830),(1769,1121518367436062870),(1773,107603696131604588264226883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265a288c42b19d1 0x13c457e456d9bb6 0xf3c23a8afd9a8e 0x201c2f5843712fa) (w 0x250465889849997 0x332c4ba863b0c46 0x772665c5eb189e 0xcdc61f41dd8e1e)) (q (w 0x7744ad873b19d3 0x32c406d884d1082 0x25044c289810e46 0x17ac31d86230c5e) (w 0x36c3538d8281b7 0x2db457e41dd842a 0x185c4c280ff10a6 0x25d423a85eb03ba))) (q (q (w 0x3fe21b897d01b6 0x2bec2b6874d1895 0x200c40087271082 0x13c45ae8d471336) (w 0x26143918ac112f2 0x3fc4a086250c62 0x208406d897508ea 0xdf41bd85eb1996)) (q (w 0x1cfc21b897d06fe 0x3fe25a8a8881b7 0x1a920eec72b1831 0x29c43bd44b58c76) (w 0x36c54e898e8adb 0x266c2a58a0694e3 0x208c5608b0112f2 0x25044c28d8910a6)))) (q (q (q (w 0xdf439f86370c3a 0x36c4c7843712fa 0x31206dca7112ea 0x1b32045c4910116) (w 0x1144363449188fe 0xe5c1fc4a718d9e 0x2bf61db847f0c56 0x2b8260cc69b0d8d)) (q (w 0x8dc09385eb18ae 0x18c12682ab040a 0xbb46e082cd03ca 0x3f419b82e70cda) (w 0xbf417d894112b6 0x264c38c8989121e 0x45c6e04ae181b6 0x1dc07e8337024e))) (q (q (w 0xbf417d803f12b6 0xfea625c0db1326 0x45c2748065089e 0x45c088837698af) (w 0x25d462589789963 0x25f457084f709e6 0x2b8606d8993086e 0x1e72599c0fb1665)) (q (w 0x1b41bb4c4b8962 0x2ad44ad4ccb80c6 0x41406d899305f6 0x351c6258cca9a8f) (w 0xbf44a080b7020a 0x264c17d895b01fa 0x15342c74c4b81b6 0x20bc6c1c19d1a8f))))) (q (q (q (q (w 0x43c4668a1b11d6 0x1e7450b84f31ba2 0x2f7425882cf12f2 0x264c21b897d016e) (w 0x206a05bc0fd01b6 0x8dc2798dd10bd6 0x2604155820512f2 0x7ac5c68cb106ee)) (q (w 0xba417381d903d2 0xdfc1bc8989121e 0x36c4c9843712fa 0xb8411c479d9996) (w 0x283c0d582ab06d6 0x17ac5868b15049a 0x21d43a187351336 0x374440e8a1b0fb6))) (q (q (w 0x262448784c509e6 0x10dc4be837f06fa 0x36c4c987050e32 0x139a40dc2cd058a) (w 0x150420885010796 0x81c38088cd9b66 0x34a41b48231171a 0x4ac58b8ce11ae2)) (q (w 0x25e463d81171962 0x243c3ce86f51036 0x265c38284371312 0x2dc66580fd15c2) (w 0x145417d895b1896 0x36c4c982fd1282 0x312c05b8ccb024e 0xbec4a0895b01fa)))) (q (q (q (w 0x145406d899305fa 0x1e7665a86ca816f 0x7ac11c892b1995 0x10042288c709037) (w 0x1bcc37e84af0bbe 0x130c52f8bd30726 0x17bc4ba898500ee 0x36c4c9890f0c0e)) (q (w 0x23ae07e85eb016e 0xb3411a8a9906ed 0xba41328ccb1756 0x367440d892b18f2) (w 0x3f4475898103d6 0x9962f58989121e 0x18244ba8af71301 0x264c13289410c26))) (q (q (w 0x264a132c0b701b6 0x206a475c0db1b5e 0x11dc45788eb057e 0x21fc6878b6d07b6) (w 0x13dc1ee8735131e 0xdec07e8af712ea 0x1c1405b871906f2 0x36c4c9843712fa)) (q (w 0xba43808a5e87bb 0x16cc0ec80fd016e 0xde41bf88771082 0x1c6439a83dd1302) (w 0x99406d89930e0a 0x370c52f4265932e 0x10dc4be826509e6 0x364c05b80db1326)))))) (q (q (q (q (q (w 0x264a132c0db1326 0x35221bcc0db15de 0x37044c087350bfe 0x21d41bc8d9d0cda) (w 0xcdc4cd8b5d1436 0xbec4a0895b14d6 0x1c641be837b05fa 0x25f42798265016e)) (q (w 0x99606d8993086e 0x36e06d82fb1325 0x256c1bcc0fd15a1 0x9944bc80b701b6) (w 0x36e1cb8c12816f 0x49a132c4b309d5 0x10de03783dd81f6 0x170a2ffc0eb1255))) (q (q (w 0x100a336c5c71b6e 0x3b4516481b8926 0x23ae3a68d72915f 0x12ea487c52f0975) (w 0x14c451b49418a62 0xac01a812692f3 0x25f62058580806b 0x26060f580eb05d1)) (q (w 0x1e1a4c2c0770251 0x4fc18b498f8aca 0x13ac1e38d36932f 0xb924cdc73109d2) (w 0x2a82516c1eb059a 0xab411b4a998556 0x1cb42ef4aa1840e 0x178c39883c895c3)))) (q (q (q (w 0x1cc46734aef8bc2 0xd241a78abc96bb 0x9ac01b81f497a7 0x8d20fac5c50b86) (w 0x2d5417182390516 0x195c6aa85ae85c7 0x17dc1d44c138e0e 0x52618781488753)) (q (w 0x312e23e84890021 0x31c62fd860d13c5 0x1da413983090499 0x2c6914cb18eda) (w 0x12cc6a54ccb93da 0x5240c84ce78e5e 0x343e07684be8293 0xc945954d238de6))) (q (q (w 0x67c2c94b2b8e86 0x14bc5484d3788ee 0xa7422f86a29523 0x1b449587fc8d47) (w 0x29fc26a4d4980c6 0x248c6a5c3ab175e 0x72c31d86251226 0x362656089169aab)) (q (w 0x72c39083ab0ba9 0x7144814d8b839e 0x16cc25385969b27 0x7240e688410fb6) (w 0x165c2d94d9b839e 0x368633e85d28b2f 0x165e0e781c90b2d 0x1ff24c3c103130d))))) (q (q (q (q (w 0x135a6d1c0eb01f2 0x199c49b4a8d951a 0x19543698743198a 0x36a607e8a769b4f) (w 0x248c0f586671191 0x17ac30385fb123e 0x244c31a892e9193 0x72c2e98d8b0cfa)) (q (w 0x1da26d5c5eb039e 0x1c041744dad8a62 0x21460e388509b5f 0x36de29a86750ed5) (w 0x2a643c78311145a 0xdbc5518be30556 0x214419b81c306ea 0x35c2188c929038e))) (q (q (w 0xb8a3c7cb551b46 0x244c63c8c6f00ee 0x71c33388c90b8a 0x1e3a171c1eb1252) (w 0x8d42e382070412 0x1ff2428c5a70f1f 0x24ba5aac011002a 0x240a464c60d1192)) (q (w 0x352a464c8c90c26 0x1ca449d89230a96 0xbda637c1cb0e4e 0x21546108b7b068a) (w 0x150c2a58baf1276 0x1ce43128d551246 0x30860e681cb18de 0x248a637c6310e7d)))) (q (q (q (w 0x1c4439187390c4a 0xf8c02a8ab48e73 0x11d4082885316da 0x13c46108baf0756) (w 0x244c48f8923125e 0x18ec31886250c6e 0xc4448d81cb0bd6 0x1cfc39c8ac1122e)) (q (w 0x248c6c589128e73 0xdba55ac61d0c6a 0x2f8c1ab4c218356 0x71c0d5837506de) (w 0x24ea6aac3371252 0x238c1a88dbb9602 0x30fc39d4dc19aaa 0x30344914dc38c5e))) (q (q (w 0x313c6e189131b16 0x42c6e082f70fde 0x1c9419b8d5511c6 0x17ac39c81cd0396) (w 0x358a39ccd890e7e 0x1cb45d147ef895a 0x247a6e1c6911b83 0xb8e2f585ef05c6)) (q (w 0xdb463382bd1a39 0x347649481c7066e 0x34a42958cb916a9 0x244c1bc84ad030a) (w 0x24a427984f7122e 0x34725aac3111236 0x1d3449481c7067e 0x4443fe4d1d9276))))))) (q (q (q (q (q (q (w 0x2d74694cd29022e 0x13cc27b89171226 0x93416682e696bb 0x2c245508b0d1b46) (w 0xaf449481c700ee 0x5b439a4b0d8c42 0x2c3448988c91a6e 0x238c45383450aa2)) (q (w 0xaf46aa81bf06da 0xbf448183371546 0x24cc5ae8d1d0e32 0x5b6188891b0e72) (w 0x1de43a08da70ed5 0x3554471855106a2 0x246c68e8719066e 0x210439c89330622))) (q (q (w 0x347643a8a3f10ee 0x369e39c89331192 0x244c17e8b0d1205 0x24cc0b683371b4e) (w 0xb8c491416d8e72 0x24cc17e890302da 0x3f46de416d8e72 0xbf448184f71226)) (q (w 0x369e07e8d9c85c7 0xbf44818707123e 0x245c69489129b93 0x1cd427984f705c6) (w 0x5b468e8dc91b97 0x24cc188891b0e32 0x21420b6c3370e72 0x248c48f807703d6)))) (q (q (q (w 0x17d430089131206 0x71c2f588c90c1e 0x24bc39c89331252 0x7ac3c7485182da) (w 0x186449481c700ee 0x19f4659478f8b4e 0x2d545ae893b1246 0x2dec43a88a10e6a)) (q (w 0x5b449787190fd6 0x372442883111236 0x24cc6aa88e3066e 0xd4417b48c98e72) (w 0x2d54171893b020a 0xc4448d81cd0396 0x24cc6aa88e30e32 0x3312171c8c90e72))) (q (q (w 0x1aac49189130f1e 0x32cc652867d08ea 0xbf448183510aa2 0x21dc4208d5511c6) (w 0x21fc41b8875147e 0x5b449782e30e6a 0x1c6442883111236 0x1ce449983371b92)) (q (w 0x371c54c8ad482db 0x2a5432a8cc5145a 0x21dc420816d1276 0x21446e482e30e6a) (w 0x1c6417e8903066e 0x24a40e387391266 0xb9c0f28b5e82db 0xb8e49481c705da))))) (q (q (q (q (w 0x2dca188c5a719b9 0xbf448147398342 0x1afe35f882e8f1f 0x24ca428c7291acd) (w 0x1df42e948c985fa 0x2b563928d888efb 0x248a5aac6310d49 0x1ca439f893b1b56)) (q (w 0x2d7e57d873b0e4e 0x333c2f58a731245 0x195c5af883f0b62 0x2d7e0e781c90e16) (w 0x2dce39f86311b25 0x24dc5b98b5f123d 0x2b0448b8ad502da 0x2dce0e1837296bf))) (q (q (w 0x24bc39f86371b25 0x36ac6dd4b5f96be 0x195c2d8883f15f6 0x248c497891f0e16) (w 0x72431186350c5e 0x2b540b68937039e 0x188e2f58ac1122e 0x366c652c7431b75)) (q (w 0x247c6c5870b109a 0x24dc30e86291246 0x2b0448b8ad502da 0x187631189130bd6) (w 0xeac4298b6d1705 0x31b256ac4f11b16 0xf941c480fd1a56 0x195c2d8884716da)))) (q (q (q (w 0x248c30b891f0e16 0x73c0e4805515aa 0x13c42f5816d126e 0x11d410a8ac1122e) (w 0x2d7c48d861d125e 0x31ca5c1c6231226 0x1ad415388a7037e 0x195c2d8884110c6)) (q (w 0x17ac0e781c90e16 0x24bc23a816d126e 0x244c5af891b0c3a 0x24ea5c1cb830c46) (w 0x1acc0df867d18a2 0x16410d8861114e 0x248c6c58ad515f6 0x11d45c1891f0c2e))) (q (q (w 0x24a40e3861d125e 0x2d7c48d8ac1122e 0x86e31189130bd6 0x195c3858c2d1b15) (w 0x1894497891f1246 0x86c48186370c62 0x7242f586231226 0x245c0b68937039e)) (q (w 0x72c6d0421b9582 0x86c39f4617839e 0x1d0c2a587748437 0x44403687fc8c3b) (w 0x188e0e181250256 0x2e341b482070461 0x1b40f4812b05da 0x24a40e381110ffa)))))) (q (q (q (q (q (w 0x247a56ac3c71b46 0xb3c5a589810c0e 0x1b445387fd08ee 0x150c0cc81bf00aa) (w 0x246c2758125024e 0x86c4998da30c46 0x188c48d8b5d15aa 0xe94398821b1266)) (q (w 0xf1c6d183bd1226 0x232610d88c89303 0x86c49989810f1d 0x247c19a8d9c9303) (w 0x36cc2cb85010a82 0x24cc38280fd06f2 0x240c0b689370436 0x161443b88411192))) (q (q (w 0x165e398898109ce 0x150c2b28a0d1275 0x24dc54584e711c6 0x165c48d4a8b82da) (w 0x28fc4c087311516 0x45c311459790ea 0x13dc276891b01fa 0x1c1438c85970e6a)) (q (w 0x5b449b821b1266 0x1cc44c088c91206 0x2a2e6d18d488b2f 0x1ef40f582390412) (w 0x181c497891f057a 0x240c2cb85eb0c1a 0x260410d89331192 0x244c6948a888b2f)))) (q (q (q (w 0x9322cbc4ad0b2e 0x19ac464cb8d145a 0x7ac11985c5040e 0x247c48182bd0b4e) (w 0x18343038613125e 0x24cc49481c70bd6 0x81c46449818436 0x71c15e866b0466)) (q (w 0x169c0f585c51252 0x335c66248c98c36 0x2d2e07e8bc695ab 0x13cc48d8b5d8386) (w 0x2e325afc21b1266 0x71c03b8b0d1542 0x33e2586c6211252 0x10cc5a94b838962))) (q (q (w 0x17142e38d4916a7 0x17145a985c6985b 0x186c0f58c2c96a7 0xbf4481816d0b4e) (w 0x3312616c21b1266 0x3f4616891f0cae 0x24bc39a88771082 0x5b449b87050e32)) (q (w 0x24cc2cb891709ea 0xb8a616c9810436 0x240c49481c7171a 0xb8e10d893305fa) (w 0x2bbe2f1844d15dd 0x195417186950d8d 0x5b449b8705198a 0x232431082bd1302))))) (q (q (q (q (w 0x24cc17e8903185a 0x21dc42080fd0436 0x1c6427a89810e6a 0x245c0b689370e0a) (w 0xb8e10d89330b2e 0x1762464c69116e9 0x2c3448945d98356 0x24cc17e890305c6)) (q (w 0x2b5439a49818436 0x1c6448f86010cae 0xb8c4898b5f0e0a 0x165c48b82fd1206) (w 0x5b449b8981125e 0x2d4a2cbc21b1266 0x26042cb85a703d6 0xb8c489862700ee))) (q (q (w 0x24cc0b682fd1206 0xcac51642e38436 0x1c041d08c6c8b2f 0x368c49582e90ffa) (w 0x2a2a495c1eb040a 0x24ac118498180c6 0x165c54c81eb1302 0x369a495c929038e)) (q (w 0x24a40e3892b171a 0x71e10d89330f1e 0x29145c68a0f1861 0x1c646e5478f9aa6) (w 0x17bc0b689370e0a 0xb8c49181c7123e 0x244a494c21b1266 0xbf44818b5f09ea)))) (q (q (q (w 0x71c48f85ef0e6a 0x1c1438c82e31246 0x5b449b821b1266 0x4ac08b8da29257) (w 0x24a448d81c30252 0x188a4c0c92b122e 0x245c4c080631b46 0x240c494891b1256)) (q (w 0x188e10d893305fa 0x1d0c3a28a630d19 0x1984493890b0476 0x21dc4208cc50cae) (w 0x11140b689370e0a 0x21d457d85d50ba6 0x17bc38c81cf0c46 0xb8c49181c7123e))) (q (q (w 0x72e0e5821b1266 0x72c3ed84a718d9 0x21dc42085b30712 0x71c48f85ef0c46) (w 0x1c6438282e31246 0x5b449b821b1266 0x5b60e781c9039a 0x3dc16f83251189)) (q (w 0x1c340e481cd01be 0x240a0e3c16d120e 0x5b44838bc705f2 0x241c19288c5036e) (w 0x244c3f181c702da 0x287c59884bc8397 0x5b4483870d038e 0x72e0e5821b8fc6)))))))) (q (q (q (q (q (q (q (w 0x1c343ed84a70435 0x7340e7816d120e 0xaf431082368437 0x5b417d89068477) (w 0x1cc23b88a685c7 0xbe4471890316ce 0x246c3fe84f1021e 0x10428a85330056)) (q (w 0x1bb425e812b1276 0xb8c49984bf1602 0x86c19288c5036e 0x129c0e587e3038e) (w 0x5b4483870d0fb6 0x12420e3c1cd039e 0xb8c49941cb8d2e 0x71e0e38ca50437))) (q (q (w 0x124669f85eb1569 0x1ca449d86171245 0x213439d86178e4e 0x188e1718933038e) (w 0x2fd44918dab0e7d 0x188c49784911276 0xb8c49981c7109a 0x71e171893301b2)) (q (w 0x19d2171c31905bd 0x1302248c43b04ea 0x37c17146238df2 0xe2432a84bf0ed6) (w 0x1e9442085b30b62 0x185c3878855109a 0x247c49786ef0de6 0x240c31886370e76)))) (q (q (q (w 0x73c0e481cd05f2 0x1cfc2f5816d120e 0x321a0e3c1c7126e 0x113c2d041c98d32) (w 0x71c17d8932839b 0x19d20b6c16d120e 0x1c940b641c784d2 0x1b4095416d9b12)) (q (w 0x3fe08880fe839f 0x167a171c535148d 0x33b224cc1c10932 0x5b410d461781f6) (w 0x86e1bf85a482db 0x374a2d2c43b1105 0x17bc5d4468d895a 0x1f8e1608cd48ddb))) (q (q (w 0x2a822edc7290bb5 0x14ac43747fd8c42 0x21be38f8cb290ab 0x330a441c5f91935) (w 0x4c5c148a78bda 0x238e0068a92918b 0x2482481c70d1655 0x3f45174907800a)) (q (w 0x21e636b88789217 0x2f62489c2ab1a25 0x180460949178e42 0x247e3858b8a9237) (w 0x5ba490c5f319f5 0x155c223416f89ee 0x248e38e8a8c888f 0x128a493c7051a99))))) (q (q (q (q (w 0x179a251c4a5080e 0x3282252c5e30de2 0x1c6c45345e38be6 0x3c625880f08bcf) (w 0x241a30ec71d0c39 0x1c3422448a780ce 0x111e23284468893 0x3432232c71b0ef9)) (q (w 0x314c56c477d802a 0x40629f81010682 0xe3a1a0c49102f5 0x30ea1c7c80f0fea) (w 0x1bcc37a8c6d147a 0xe8a248c0fd0e76 0x36cc483c0370b7e 0xe12494c0fd18da))) (q (q (w 0x1c04014888500c6 0x1c844f2488583a2 0xeac2e8492b8e2e 0x3392499c5a3125f) (w 0x24a40b2493793aa 0x7dc40a80631646 0x24ec01488a89277 0xdc63d48a98356)) (q (w 0x44440a493b85da 0xd841b64981822e 0x904131c263145b 0x28be03181f7047e) (w 0x28be5178ac51029 0x6ac49d8981024e 0x8fc131493b85da 0xbb40d58a2e84c7)))) (q (q (q (w 0x22a412c89fe945f 0x7dc54c8b150bd6 0x86438384f304c6 0x1cec59b804d1406) (w 0x1bd438082cd15b6 0x6644ee893d13f2 0x153417681bf1182 0x70c4e8893b1382)) (q (w 0xb3c09381ab1202 0x3184517425985ce 0x35642ca425984b2 0xeac26c42638e6a) (w 0x19642d748a98e42 0x24ee37386d70716 0x1af2517cc150979 0x3ac09246bd81f2))) (q (q (w 0x283c6c74a3d8222 0x10a523c333171a 0x81c4664a6381fa 0x105c59b8231171a) (w 0x49c67681ab06d2 0x14004812b1aae 0xcd419b86f500da 0x292c07e81e905da)) (q (w 0x98a466c9870e02 0x1504260498788ee 0x2a2e20484150702 0x2a362a8854d1381) (w 0x2a34478854b1201 0x275c30389aa951b 0x1484493498d931a 0x3f44428a8a9527)))))) (q (q (q (q (q (w 0x68445f488583a2 0x23d408583549543 0x1cd436b8707136a 0x2ad62c7883315e6) (w 0x2b1638c87251379 0x42c2ad83511621 0x156c1a88c5a95ab 0x12bc350857e95b3)) (q (w 0x2c3638187890f16 0x225a595c2050461 0x17fc0784b3196b6 0x31945e3882d16a7) (w 0x1c145d64b5b81fa 0x195c5fc85b696bf 0x291c68f89cb1322 0x14044d98b5f13a2))) (q (q (w 0x33b44e68bdd0e0a 0xe24540850f139e 0x14540ec8319066e 0xb9c25f89c301e2) (w 0x12c42ff890b1876 0x272407e800d059e 0x6ac47981b7123a 0x26a287c8cd16b6)) (q (w 0x132c20e82a505de 0x1ab435787350eca 0x21dc44785d1132a 0x21143e48afb10c6) (w 0x333c424883f1082 0x27144e186570b46 0x1a7c0ec81eb1396 0x1c142f5867b0d32)))) (q (q (q (w 0x273c11b829f0462 0xcdc5c6836506d2 0x24744e389c90632 0x10760b687250332) (w 0xebc23982a51579 0x174435686af0fee 0x21144268863111e 0x195c27c85b518b2)) (q (w 0x19ec4e78ced0b46 0x2b5c13b89c51396 0x14545848b23053e 0x9342f58a0f0712) (w 0x12fc52f89291532 0x2c540ec81e50e0e 0xbb44e18701059a 0x2dc20e8d9d05ce))) (q (q (w 0x235448e89c71392 0x23cc0df88b7036e 0x11c0828b5b0356 0x45c4d98725009a) (w 0x20b407e8063024e 0x10760b688cd0a1e 0x19f42d98bed0ef5 0x2c8c4e289cb0b46)) (q (w 0x2a642f583891612 0x76438384bf1252 0x270c38082cd162a 0x27246ce82e705da) (w 0x26cc2ad804d123a 0x10744e88351022e 0x49c5ad81ab11e6 0x143c41680fd00c6))))) (q (q (q (q (w 0x2c8c4e54473919a 0x270c27a81551342 0x8c42f581eb15b2 0xcdc1b489cf046e) (w 0x66420e89d108e6 0x6ac47981b711aa 0x45c4d9804d16b6 0x20b407e8063024e)) (q (w 0x24a220ec8cd0a1e 0x8c439d8a810de6 0x24a2239c369046e 0x1bd43808b15151e) (w 0x273423982e705da 0x49c08b804d083a 0x6ac287882d00c6 0x233407e89c916b6))) (q (q (w 0x28040aa8258883b 0x27ec1b6876b141e 0x23f44de8b230cea 0x237c08b804d1532) (w 0x27c44ec81990356 0x2a3c5e38b17024e 0x12fc1d1838100ee 0xb3c16681e51b66)) (q (w 0xbb437a86fb0e02 0x3f46ce82e71a32 0x195c5fc8cce89f3 0x18e431389fb13ca) (w 0x13c45b3450f8e16 0x11dc58689bd1406 0x1bcc37c86fd095a 0x14842878929135a)))) (q (q (q (w 0x276450088df049a 0x11cc45f88fd13e2 0x4ac0df81ab06ca 0xc6407e8225045a) (w 0xcd419583370666 0x13e417081d903a2 0x11ce0f588cd083a 0x233411b81651109)) (q (w 0x143e0f58335066e 0x16d61b482290255 0x8dc287807701e1 0x143e07e85b503d6) (w 0x10442dbc3cd1a59 0xa5c1038ced16ea 0x93425880f10222 0x13439f89f115ce))) (q (q (w 0x88c0958127037e 0x7ac23985b50a1e 0xcdc19980fd03a2 0x233427c83350656) (w 0x2a64595824c88e7 0x33b4545841700c6 0x22160ea8701059e 0xcac19a847305d2)) (q (w 0x3f427c8333066e 0xcd44424473919a 0xba419983370656 0x13e646680fd05da) (w 0x16da442c3851515 0x93414b820716ea 0x44467684170822 0xcac44284b101e2))))))) (q (q (q (q (q (q (w 0x7ac0e888cd066e 0x2c5c112822103ca 0x49c026812b037e 0x88607e84f90446) (w 0xb9c6b88c7b15b5 0x49c0d5804d0442 0x13e407e82230256 0x11ec32b8a4e8443)) (q (w 0x26ec4df89b7116a 0x96455a84f3136a 0x6641b68a0f151a 0x1ccc56281ab037e) (w 0x316429c42599332 0x26ec45a847b0cae 0x153463a8c588a73 0x13cc39a8ab510ee))) (q (q (w 0x14e63998ac50a72 0x2c5458485eb04b1 0x107467684171532 0x297c28a82cd03ca) (w 0x36cc0f583a31646 0x31940d581b70442 0xe040318127022e 0xb9c1678701097e)) (q (w 0x3f427c81d1119a 0x2c8c33a876b08e6 0x12fc1c083a300c6 0x1bec38082cf1b66) (w 0x74446680fd05ce 0x88427c81e503d6 0x14e433d829e84b3 0x26d44dc89bf049a)))) (q (q (q (w 0x11ec47d45399332 0x2ad4131854d114a 0x14e42798733158a 0x1e2c54645399332) (w 0x16de37c86f30a86 0x26fa45bc4f318b9 0x16dc45b88d30a42 0x14e428a8a5f094e)) (q (w 0x291e3998ac51332 0x267c29084f7124d 0x16dc45b88d3137e 0x291c5918929094e) (w 0x107408b8047158a 0x7940ec81d10e66 0x16d419a832b0632 0x7ac23983371332))) (q (q (w 0x6ac0df81990bd6 0x49c082812b06ca 0x88412c850f045a 0x14e22dbc0fd09f2) (w 0x33b459184110156 0x145425880f10222 0xd942db890b110a 0x49c0cc81bf0356)) (q (w 0x143c2f5822d0256 0xcdc19583350b6a 0x7ac0f2822104b2 0x11cc27c81d103b2) (w 0x88607e88cd083a 0x96645281a11185 0x9640ce819f1145 0x13cc27b899e84b3))))) (q (q (q (q (w 0x11ec23b89aa883b 0x2c00a883c88e7 0x167227cc8bb0022 0xa0c35941cd839a) (w 0xd7c5f3427984f2 0x13402884e88a1f 0x10402284e88a73 0x22165f7877a8b6f)) (q (w 0x16c4211865b1579 0x2ffa211c16d0b66 0x1dd2451c731077a 0x2af245dc7490aa6) (w 0x155e0b685530aae 0x230e24784850015 0x25a466c6fd0981 0x5b45f5409782da))) (q (q (w 0x1fe0b6807e9217 0xa493c16d1821 0x5b43cd400382da 0x1e560b687948f37) (w 0x1f5a3ccc16d0f31 0x5b404d47d782da 0x1f660b687d88137 0x1e7a3e9c16d0fa5)) (q (w 0x5b43d0479f82da 0x8f60b6823c8f43 0x2af2494c16d12fd 0x5b45e9497f82da) (w 0x2666280857e82db 0x291e312863113a5 0x2b9a545c0731171 0x20aa074c0e901e6)))) (q (q (q (w 0x14042c047d18fa2 0xc4630c83109057 0x7e255ec0fb0705 0x119256bc23f072e) (w 0x2c362d1867d0bda 0x20b258ac4750d65 0x272400a800b0022 0x2cae3cd8404962f)) (q (w 0x2d6e23183a707b5 0xfea0e4c1c91745 0x70c2d04b5f8856 0x2e060e98b809707) (w 0x16dc53e4b8b894a 0x13a25d4c1170a72 0x2f25e9c99b0796 0x2f660348c99010e))) (q (q (w 0x1cc410483c70bc9 0x15242a2880e97cf 0x2fb638e854697d7 0x130a5f7c2750125) (w 0x25425fcc39901f6 0x1824608c9ed057a 0x124c3624c138c02 0x1daa362c64d0c9e)) (q (w 0x304260ac64d0ca6 0x1432616c6130c1a 0x1436328864d0c32 0xf22618c2fb13e1) (w 0x18542f04c51808a 0x31865e7895098bb 0x31941738d711af9 0x8ac6d24c7581fa)))))) (q (q (q (q (q (w 0x177a64dc6510c9e 0x35e4650c5e100a2 0xb3c25f8ce11936 0xbb417386f50e02) (w 0x326e328864f0486 0x3286328864f1941 0xed640787fb0769 0x27e4615835b0afd)) (q (w 0x31d2615c4170826 0x25aa1b1c36306ce 0x32ce1b18ca585f6 0x330e09480cd0255) (w 0x8bc662c2f912a1 0x1fe40898d6499ab 0x91c66a81291986 0xd8c4b583670496))) (q (q (w 0x32ce65989f10e7e 0x32cc1b3806d1ad1 0xd8e1b1896b198a 0xd9e2fa85fd1821) (w 0x2c12514c7431451 0xcdc3b54b058cfa 0x1c1438489f512d6 0x1fe2384c64d0ca6)) (q (w 0x30466618129022e 0x25fa659c72b1811 0x2d944354cc58cbe 0x21ae58a847509e2) (w 0x304258ac7270f11 0x179a608c12b01f6 0x124439f4cd5874a 0x27d46038c148923)))) (q (q (q (w 0x12446304c15848e 0x335e5258a6298c3 0x1bc66ec0fb1b09 0x33e617c896a99cb) (w 0x30c2630c95118c2 0x194c3278363162a 0x3f42da8c3a99f7 0x1bd411081c306de)) (q (w 0x193c1b18c610f12 0x16d667d896b0ca6 0x329267dc0f70245 0x152c4354d0d982a) (w 0x14c45408b171352 0x145420b8413081a 0x26e4329864d0ed2 0x27e433e82a11582))) (q (q (w 0x27c415e89ed0b6a 0x36463089f51a1a 0x1f6206ccd0d13e2 0xea42028257060a) (w 0x13ec6a085b1112e 0x9fc4208a1f15f6 0x195c4318861149e 0x168c385885b160a)) (q (w 0x11e449b8bf10d66 0x1cfc4d485eb0c62 0x105c209840d1502 0x19f438d89890c8a) (w 0xeac1ed42578e86 0xea65ae822084ff 0x27e412b89f1194a 0x13e415e89ed0b6a))))) (q (q (q (q (w 0x103420b84130576 0x13ee06c82a118c2 0x1ae427b8d331391 0x29ec2a1886515e6) (w 0x26a424f847917e2 0x27c41b3870509f6 0xaec27c82a104ae 0x1c6c20684170826)) (q (w 0xaf44f680d90cfa 0x3662da89f918c2 0x1e2212bc04d174d 0x187c16143678e5a) (w 0x1d0c3ad44f98c4e 0x16d60ec85c489f7 0x19163838c130e69 0x216e06c8c0d13c1))) (q (q (w 0x26a2384c7090e69 0x27543848c2d0a1a 0x1c5c06c89e10c8a 0x4ac01583a290cb) (w 0x148446d80f70986 0x195c3a18a230a2a 0x103420b89370e16 0x30344f8486b8826)) (q (w 0x3644f088651313 0x33cc398873a90cb 0x27842068413082e 0x1c644f84a7b81b2) (w 0x26a25aec86514f6 0x1c244ea8c2d0622 0x33cc398864f0c8a 0x27842068413082e)))) (q (q (q (w 0x219453d89f101b2 0x176c618431196ba 0x193c32880d913c2 0x176e25587da882f) (w 0x1722322c2ff13e1 0x216c32247098742 0x41c26b464592a2 0x19143128c3090cb)) (q (w 0x105e06c89e1082e 0x2b54322c36713f1 0x1fe25aec64f0ca6 0x4925f8c0eb01f2) (w 0xfa609c0eb021e 0x304c1c14c61838a 0x28f41c14c13966a 0x6ac496811517ca))) (q (q (w 0x343460983c89a1b 0x304e0d58413125a 0xfbc0958cc31579 0x343620983c9125a) (w 0x304e609841712d5 0x1dc03a86c50585 0x343467283831986 0xf24123892d0486)) (q (w 0x27c2686c1c30826 0x34344e484f314ea 0xf244dc80d913c2 0x1c945ae4d0d8826) (w 0xc4443a8a1b147e 0x27841b189b91a1a 0x304e60988f901b2 0xc646038b290c89))))))))) (q (q (q (q (q (q (q (q (w 0x3f41bc8c9b0a2a 0x29ec4b589f1185a 0x91c3278653082e 0xef44d484c506c6) (w 0x191606c89e11826 0x2e9c16186c315dd 0x272403680690b3e 0x138c08884f70706)) (q (w 0x1cec095812513e2 0x24b4327824306d2 0x26a43988651048e 0x3644f08c13077a) (w 0xd8c1b744e38c8a 0x1cec27b89f08d87 0x1b0a53dc1c31392 0x26a43228a7b09c6))) (q (q (w 0x27846098731077a 0x3b41c144e381b2 0x29ec2718c11004e 0xef44d48731125a) (w 0x191406c89e11826 0x2d740d588f889c7 0x286c51f87250246 0xc444b5887501fa)) (q (w 0x13c0228363082e 0x278427183c71372 0x13d44c4436381b2 0x26e44d483630c8b) (w 0x278427183c70782 0x6fc094436381b2 0x32842f484f9009a 0x1944123864f0486)))) (q (q (q (w 0x1941b180d913c2 0xb0c24a80be89c7 0x3dc02388a7012a 0x361410e812901fa) (w 0x27c427989c90386 0x1403284e30e52 0x143420682470486 0x3644f086451352)) (q (w 0x2e9c27c84a4843b 0x1fe4661807700ea 0x13cc4e481c319ca 0x193c121872913e2) (w 0x19144d48363048e 0x90e10e80d913c2 0x17a42ef8227174d 0x91c327821d0486))) (q (q (w 0xd8c06c89e10ca2 0x13b41138256843b 0x1cc425685e90bbe 0x91c327821d1372) (w 0xd8c06c89e10ca2 0x254442d8bce843b 0x193c2f485df044e 0xd8c06c89e10ca2)) (q (w 0x1c1461a875e844f 0x27c418c8c070e86 0x1cb439482e713f2 0x287c11386f30dea) (w 0xc444b5887701fa 0x2784123821d082e 0x3b409340d981b2 0x2a5c2e2421d8222))))) (q (q (q (q (w 0x1934125824713aa 0x12b44a042278ca2 0x14c42568d568487 0x194c397898e848f) (w 0xb40bb424b8c9e 0x17b4582402d82f2 0xb0e1d587e482f3 0xc461d8810d18a9)) (q (w 0x26e21b1c5211a4d 0x45427443b19582 0x12560288cc6882f 0xb0e50d8afb0585) (w 0x1d72271c68112fd 0x2d9442944f98e86 0x13c41d585e708ea 0x2a0431b89a913da))) (q (q (w 0x236a286c54b0e7e 0x21ac2908645836e 0x16ac278854b1446 0x26a423a86570e16) (w 0x30ac58a46518e86 0x1b0e327865313f2 0x223c57d88431a69 0x1f962d18887111a)) (q (w 0x1fcc18c8ca311f1 0x24ba42dc0d910d2 0x207c4278a070dce 0x1c6c2a5861d1136) (w 0x254460a8cf890d3 0x236e39f863710d7 0x152c4a58bd5175d 0x1cec39589b903fa)))) (q (q (q (w 0xdcc1a28b0113f2 0x30e460689e1037e 0x272431489d512a2 0x193432786cb093a) (w 0x18dc630841301b2 0x236c39f8635081a 0x14344fc440d93da 0x2b0428a87271372)) (q (w 0x193432987690e76 0x18c44ea8c0d13c2 0x19441d844138e7e 0x104c4fa8b0113f2) (w 0x18ec31889d5081a 0x2b0436143b18e7e 0x27d2209c9f90e4e 0x272432686531b5a))) (q (q (w 0xbbc514450d8762 0x24cc627885b113a 0x27542f58ac11372 0x1cfc31d89a90c62) (w 0x19f438d83b11392 0x2c044fc8c0d13c2 0x21ac1d8c50d081a 0x148432283748a1b)) (q (w 0x1f9444b875b0632 0x18d606c870b0cae 0x2b044d488691371 0x1d0c31a89d50c5e) (w 0x17ac209871b0cfa 0x103460689e10e7e 0xec463089c912a2 0x152c2c543b18a1a)))))) (q (q (q (q (q (w 0x104e23a84f1081b 0x14362d78b9307b5 0x25fa31ac0f70249 0x2fa2322c65b0cb2) (w 0x266a326c71b168a 0x193e0d6811517ca 0x226c373884f125d 0x19f438d8be90c9a)) (q (w 0x17409446518756 0x196602583ca8ca7 0x1dd2113c22712a1 0x1f4a361c54f0d0e) (w 0x1d0c5f447e58d0a 0x80c3d087ca90b7 0x1e8607e8c628407 0x494094806317e1))) (q (q (w 0x1fe40368d848f97 0x23e43d0810f0226 0x1cd443a8a3f1846 0x3f45e389a909ea) (w 0x27c438281c30e26 0x1fe23d0cc150762 0x28f408b8bf1039e 0x70c3d089b90f96)) (q (w 0xec44f88ca518c2 0x2f1c5a947a19392 0x3194092811918c2 0x3640e18acf01fa) (w 0x13143d089f91392 0x3661d889f1194a 0x27e406c824b1371 0x89a06cc9c90f42)))) (q (q (q (w 0xec44f886130c0e 0x1b144e4424b8bd6 0x89a303c0d90bd6 0x181c4f686010c1e) (w 0xec44f8824b1352 0x30c206cc0d90bd6 0x36606c896b0762 0x19f45f486e10ba5)) (q (w 0x92e28a8176844f 0x2542300c3b1179d 0x16144b586010442 0x4343ca40d981b2) (w 0xc4610083108c03 0xec44f882fb01b1 0xec60ec823081b3 0x162a303c25d0d69))) (q (q (w 0x6dc31a46c588ea 0x1f2e0fd85e48f43 0xdc23fcc7470eb9 0x94c35a43718542) (w 0x33c419c844090d7 0x85e10b89948883 0x236e30f849307f1 0x3d607a8335188d)) (q (w 0x3d247cc33706e9 0x111435640f5836e 0x70c47c492d887e 0xd2e3a5834a92a3) (w 0x185434885a715c1 0xeac3ea821a92d7 0x27cc4b4421b874e 0x65c22f87909313))))) (q (q (q (q (w 0x263e08384d888bf 0x1cb42d3869118b9 0x26e637b85c29353 0x29da4e4c6150b85) (w 0x275649e89d10386 0x3640e18c4506dd 0x27564ea897293c3 0x283a4e4c5a71391)) (q (w 0x36412649ed81b2 0x27c606c8b0a849b 0x2dc21abc0d906ad 0x3645ba49f381b2) (w 0x27e606c8b5093eb 0xcb2507c0d91719 0x364624432d81b2 0x29ee06c8ae4947b))) (q (q (w 0x321a54bc0d91901 0x3645ed4ae581b2 0x2e06c800a95df 0x2b72582c0d917c1) (w 0x36464c4add81b2 0x4606c80109617 0x231a00ac0d90029 0x36468448c781b2)) (q (w 0x2d1606c8cfc962b 0x302a147c0d9051d 0x36415c4b5181b2 0x1e3e06c878e8573) (w 0x363219fc0d9067d 0x3646774b5d81b2 0x2dc606c8c2496cb 0x2a625bac0d91961)))) (q (q (q (w 0x3646254a9981b2 0x230e06c88c2971b 0x1df22ecc0d90bb1 0x364464477d81b2) (w 0x2e2e06c8b8a9193 0x2e025c9c0d917b1 0x3640e44b8181b2 0x6dc0e188d481b3)) (q (w 0x2e9e00588388393 0x20a2194c79f0651 0x2f3e00580150022 0x2f664748db912d9) (w 0x206a5edc65512f5 0x2e9a40dc0770c72 0x27b25f0c0150022 0x2fc61b783750566))) (q (q (w 0x19ae0f3866b0b89 0x4140924c078c5a 0x304603182129817 0x304e0f58913141d) (w 0x2a62213c081084d 0x6ac5678bf1065e 0x2b2260ac90911d2 0x544054c25867e)) (q (w 0x2a641b94c2b8016 0xcec19789ed185b 0x34646124c3197e2 0x79c11c4c25866e) (w 0x1d446db4c358bb2 0x2f8c54c8add0b2e 0xcdc47c8aa30556 0x2f8e1af8d8e91f3))))))) (q (q (q (q (q (q (w 0x44c0538149032d 0x52603b895c814f 0x5da4aec5a30b65 0x28405e4c3981a6) (w 0xab415a824c988b 0x2e8c22d857e856b 0x4400b4ba3992a 0x16c2623c00b002a)) (q (w 0x18e42504c4983b2 0x30aa625c3ff07f6 0x33441c4c2b8022 0xcdc6298acc98ab) (w 0xdd4159835698a7 0x2a6454b4c219842 0x3176610833b065e 0x8c2640cd1911f1))) (q (q (w 0x2a64643c20500c6 0x8dc31681f89933 0x15ac5f04c9b8462 0x6b462e4ca18ac2) (w 0x18b433389b898bb 0x11842c949b99ae6 0x329653f88a89947 0x179a5c7cb8f0d65)) (q (w 0x67447e4a7f94fe 0xa1412e83289963 0x2dfe2a18b7e998f 0x259a677c65712c9) (w 0x1dd65f4877516c6 0x225a5b1c1e71735 0x44c5734a4d949a 0x123c4454cf1821e)))) (q (q (q (w 0xab411c4cf9890a 0x81411b4cfd8c72 0x1a6c3654d09855a 0x344e0318ae69a1b) (w 0x3476333862d0b89 0xdaa47cc1c311f1 0x44c52a4d1f8376 0x18dc39f4a5580c6)) (q (w 0x34a603188149a4f 0x34ae03680631025 0x10b42d08d750b35 0x233c3b484070816) (w 0x34fe3928d969a6b 0x352623a86570a19 0x33aa6a6c2510d5d 0xb2e3a582cb1ada))) (q (q (w 0x152423383af1765 0x1a040ff85d299d7 0x331632e8cc49aa7 0x108a6aac10f1071) (w 0xcf44654d598dc2 0x359e35087909acb 0x222a01acb370069 0x2f826b4c55f0ad2)) (q (w 0x205a29ac5290a6a 0x11341e64d6d821e 0x12926bac3ff0806 0xeac2f34d798cf6) (w 0x7b41cd85ca9b13 0xeb459545cb8c66 0x171e37885c69b17 0x3636089810f1029))))) (q (q (q (q (w 0x2652624c8431891 0xa2c10949959992 0x6260c481769993 0x281a6c9c6310e79) (w 0x112a5e2c475178a 0xeac503844b8dc2 0x281e33e854b0ca2 0x124c0a489f11035)) (q (w 0xd761ae8b768293 0x168240dc29906e5 0xcb45f849f1891a 0x18dc31289e296ef) (w 0x6dc19683749b2f 0x2dde0db8b769b37 0x2ddc1ac82ab06e5 0x7440e9823296ef))) (q (q (w 0x2dde0db8b769b43 0x28526bcc3a51af1 0xf242f44a158c66 0x369608588fc9b47) (w 0xcec19783571859 0x2b72616c1ab1842 0x369e592833d0556 0x134a6d5c8610d59)) (q (w 0x19f41d5864d0896 0x3474498444b8e3a 0x2d0c437464d83a2 0x2d0e2a587250216) (w 0xf2268ec28d15b9 0x371c4f6404b8096 0x1e2422d8c949b5b 0x18bc39f445b8e9a)))) (q (q (q (w 0x24be390892e9b6f 0x2a546dcc66f13d9 0x1a144bf4dbb9b86 0x1a143418d589b87) (w 0xd2e1a5877b0ef2 0x35664ec860313f5 0xe543be847f0d9d 0x17142e1874f0572)) (q (w 0xbfe17f803e8efb 0x1df26e4ca091289 0x199c6338d070dee 0x370634f8dc08efb) (w 0x297464a85011745 0x2bc26e5c72d1b5a 0x24fa6e8c91500ee 0xf226e9c9650c12))) (q (q (w 0x1b345c5844d02ca 0xaf46d08ae50d2a 0x3756197833b1702 0x89a6ebcc3f051d) (w 0x23d2113cafb147e 0x1fa6ecc8ef0efa 0x370203fc1610102 0x206572833b13da)) (q (w 0x20423bec62b0ef9 0x370600a800b0022 0x376e4eb85f513a5 0x2d82683cd070571) (w 0x19bc1264395872a 0xa5c14586c696c3 0x1bc40fa8c668517 0x7d631486670dde)))))) (q (q (q (q (q (w 0x32326eec42d119d 0x37743b44c8d8e42 0x138e33f84e29bbb 0x3a2079c0f31731) (w 0x368a074c1770226 0x29605480a5053a 0x2fba054c031195d 0x15ec287429d8876)) (q (w 0x143e38e88ba8877 0x34ea45dc6031275 0x1c1427d493b8e26 0x19360eb864c89f7) (w 0x1ae2499c7211265 0x1c6c0bc46b98e0a 0x28a638d8a2882f3 0x2f025adc4f116b5))) (q (q (w 0x1c6c3614b998e1a 0x2f063838bbe8d87 0x354a5dfc70b177d 0x15446c84bef8e46) (w 0x2b5638e8ad4995f 0x2e4a161c7210585 0x1c941884b938012 0x159e2b3864e8623)) (q (w 0x86a1dac37b0769 0x34053421b86fe 0xdfe0d58c20814f 0x1912327c6471989) (w 0x1c6c11346458c8e 0x138e32484e2844f 0x2eda052c2950149 0x1c5c45b42958e42)))) (q (q (q (w 0x11061ad84408c8f 0x281a328c5f70ca1 0x13c45e248b78e42 0x112e2fb844a940f) (w 0x26a165c3490595 0x1c6455a409b8336 0x108e6698422956b 0x1db41398a9d0ce9)) (q (w 0x1cfc2dd8d570746 0x1da437984bb0866 0x9ce39d86ef0a62 0x3202499c5f11265) (w 0x6fc5c94bb7866e 0x86e325821a9727 0x22da053c411014d 0x1c7c165464b89e2))) (q (q (w 0x1dc43a88b608597 0x2fd44b648b78eda 0x14a469a4b6192ce 0x71c1ba4bc58e9e) (w 0x19420041c78ed6 0x32066b7812a9843 0x922662c55f1719 0xd7c6b343318662)) (q (w 0x545d3435f8af6 0x2e9e2b4855f118e 0x22c650488b11b91 0x259a504c3c10705) (w 0x32126a9c9650bde 0x74c0eb893d0d22 0x1ff46288b8a990b 0x376a122c2450d2a))))) (q (q (q (q (w 0x17d44b347fd9322 0x44c6aa499192da 0x355603b89aa98a3 0x359e4d585f51349) (w 0x30aa6b7c74f119d 0x164a6d1c52b0a76 0x9cc4b14b8f971e 0x376e0408a5c9b93)) (q (w 0x2cfa6efc0330985 0x30a59fc5a70c32 0x37860518197089e 0x34761b78d1d06e9) (w 0x93267fc52b19fd 0x7b45d5428d851a 0x1d2427f4de38b4e 0x1f5a3a4c5530952))) (q (q (w 0x203a6f2c31b0642 0x135c49484a91176 0x37a621483a29bcf 0xf225d8c0ef1761) (w 0x17942f084570022 0x1d3c2608b81073a 0x169c37786f90ea2 0x12bc2c145e18c36)) (q (w 0x4400a83809703 0x37ae1d0839d0832 0xf941f1838b1b15 0x24a4222885887cb) (w 0x216638e84d51246 0x2842651c82f1945 0x216449184d7050a 0x1c7458848598e3a)))) (q (q (q (w 0x286c51f88589623 0x101c205857e90b3 0x14ac29d8be09b17 0x37be25484d69bdb) (w 0x12ac43245538aa6 0x344e0368d1290cb 0x244a04fc09f0179 0x1da44a0861b0b82)) (q (w 0x37c63a784af178a 0x34740e68ae50b06 0x37c444545839aba 0x34740e6851115ca) (w 0xbec49a81c30b42 0x37c6648803f0a62 0x37c46f9c2fb1399 0x2ba462e85829be3))) (q (q (w 0x37c448489630a62 0x160e2628c91007e 0x10641c283811281 0x37c6008800b002a) (w 0x16840e68855091a 0x70c552c531154a 0x1a2a6fbc5831beb 0x37dc6f9468b8fb2)) (q (w 0x258c5748aa49be7 0x25022c1c5831be6 0x30342c14df38746 0x37de29f81768b07) (w 0x255403b86270471 0xdd41498ae49bf3 0x32d42014dfb86e6 0x37f66d683970c66)))))))) (q (q (q (q (q (q (q (w 0x2c54525823f03ed 0xb9c19886fb0e02 0x88419b877d05da 0x1bcc37a8cd68663) (w 0x2c560fb82ea8efb 0x128266bc52b119d 0xe5c6fe84030a22 0x14ac25784ba9bfb)) (q (w 0x380607688169bff 0xdb26ddc0811b75 0x1e326dcca951b72 0x368c2b98a5d157e) (w 0xd6c6e28d3d1856 0x1d9c3ce857e957f 0x33f23cec78d0a56 0x12f46a181f90242))) (q (q (w 0x23ac51b84bb1aae 0x36434c86f30f3a 0x36e41b2833b15ca 0xf2206cc2bd1862) (w 0x32142f4861f08aa 0x48600781d303ae 0x367a0ebc0771645 0x1dcc6dd86910242)) (q (w 0x65a090c72d0e9a 0x2846f0818f0afa 0x19bc6128b148143 0x7540048909152a) (w 0xbf406c893e8afb 0x1e7619b890901b3 0x366262858501b1 0x2e8c06c8c25187d)))) (q (q (q (w 0x14ac3a68c6713da 0x1e7454a866f14ba 0x301206cc4c50b0a 0x24242be8c2505fa) (w 0x1e7463380d9001e 0x3663a684c50b0a 0x25622bec5850441 0x25cc2be879d85fa)) (q (w 0x9342b98be291d7 0xcec197890917c2 0x2c561ad8dc5066e 0x106461282fd157d) (w 0x2c5452e852b17c2 0x2afe1ad8d3d1b8a 0x16ae19b85ab1925 0x165c58ac2fd12a5))) (q (q (w 0x16ac4eb8dc7049a 0x15ec22d878d0d42 0x29ac295853b1996 0xd6c55f896d1262) (w 0x219409983e48b2f 0x1f2450d88050302 0x20ec41788330032 0x19bc2c6860b03ee)) (q (w 0x10f423b805913b2 0x42c45f8c670ed6 0x145467f89ad06a2 0xcc417681bf0df6) (w 0x3f453b82e718a6 0x24d44f789930b0a 0x40446f819d0a9a 0x40647e8955066e))))) (q (q (q (q (w 0xcc611f824106c1 0xfa2d5c1ab1b51 0xbe4482460b85f2 0x26e43a78dea8d43) (w 0x2f7c67449059ae6 0x1daa4dcc3370e76 0x29de17686fb18d6 0x343255fc4f51341)) (q (w 0x2e8e1978ae50572 0x2eba5f1c55f1b3d 0xbec4b14c0583fa 0x22de57288b6984b) (w 0x2d8c15a8c190499 0x18b433386f70ea2 0x14c46ab8df2856b 0xad615a89049833))) (q (q (w 0x2502482c2fd1291 0x10640058015070a 0x35742af88c71bd6 0x25264bc86710a62) (w 0x444bcc3810975 0x3ec07685110832 0x24342d08bc50df2 0x243629881c31a6a)) (q (w 0x27e20a805d013d 0x37725e2c1c30399 0x1d342988b831292 0x2cae2548b2a9293) (w 0xb92615cc711acd 0xcdc56681eb0df6 0x2b362988bc485cb 0x243261fc47d0b35)))) (q (q (q (w 0x1372486c531178a 0x30623bfc77f0dc6 0x14c46ee85110df2 0x314e20c83849833) (w 0x2b92635c3371bad 0x70c0a44c718562 0x3662cb80d88293 0xfa2cbc4f3157d)) (q (w 0x147c2ca4abf85fa 0x1a9c06c4c8588da 0x304138802481b3 0x33a656a88fa804b) (w 0xdee1bd837d09a5 0x112a1bec3371ac9 0x2ae2225c6510dc6 0x7f411346519afa))) (q (q (w 0x343668c890899fb 0x2ae268cc0fd0981 0x99a53bc0fd14ee 0x6dc1a0876f0df2) (w 0x34d619e853f01ee 0x1dba292c7d10a49 0x34d446b47d18682 0x1f4629f87d09a6b)) (q (w 0x19fe33f83af14b1 0x134c26b803d0769 0x296607b88d8807b 0x20426b2c0f70985) (w 0x1a5445b4d6780d2 0x163c23085150d9a 0x36447546958b26 0x23840ce890091d7)))))) (q (q (q (q (q (w 0x20f415d82309afb 0x24c448a847b00ee 0x2400781d103a6 0x3ec41c4da38026) (w 0xdcc14c8ae49b53 0x1cc0df80c306ea 0x3ec7004db98576 0x371e1d38de69b8b)) (q (w 0x30d411b820715c9 0x193461889fe9baf 0x82406981189bc3 0x18b433381449bcf) (w 0x1dc31984029be7 0x23ac4b64e01872e 0x21d451f8ad50442 0x42c26b86d70e6a))) (q (q (w 0x2afc27985850e2e 0x242461648eb85f6 0x2a6a701c22111d2 0x23ac7014e058442) (w 0x5bc43a8a1b1c0f 0x1c5c17d8e050e6a 0x382655f84f30b0a 0x286c17d86a71c0d)) (q (w 0x2afc702873510ea 0x381e38b84f30b0a 0x162c29285151311 0x11d445d84a9074e) (w 0x2b5469a84d709aa 0x1d5c0ce810b11d6 0x210417d8e09016e 0x21d451f8a1b10ee)))) (q (q (q (w 0x381439a887f106e 0x1c5c2798585157e 0x161417d8e031c0e 0x328c0a248bb957e) (w 0x18b433388eb1436 0x262655f84f30d4e 0x11d436b82f30b25 0x5be279871702de)) (q (w 0x26240b7822112d9 0x22ec55f85850216 0x1614701416f85f6 0x5be0b782fb157e) (w 0x3434465853f1b4d 0x67454f837d1b3a 0x1cc15d8dd685e7 0xbcc701437d8c36))) (q (q (w 0x5bc55f82fb0b0a 0x36e4456416f9176 0x11842c282211b46 0x2afc47586a708f6) (w 0x20e2179c2fb02de 0x6ac52b8cc30226 0x257c474807717f2 0x163c28a82f30442)) (q (w 0x21fc50d88370b26 0x2afc279858510ea 0x257a179c2fb02de 0x2a142c948bb8442) (w 0x38041ff8461074a 0x22ec1cb80770c66 0xbcc39a86d71c0a 0x13cc2c2871705f6))))) (q (q (q (q (w 0x23a2179c16f157e 0x2a7c41c819d0226 0x4a466180fd01f6 0xbec45d8077178e) (w 0xbcc475c1990b0a 0x18020b7cabf02de 0x30544b942f3820e 0x2afc2c282fb0442)) (q (w 0x5be0b7854d0a96 0x1806324893313bd 0x2ebc3e7828310ad 0xe42141c6011266) (w 0xe461f183db0036 0x1ea400184ab131d 0xf6c1f1801b00b6 0xe05b83ab0622))) (q (q (w 0xff200dc6fd0729 0x1cd202dc633072e 0xbec06c43118e0e 0x37840df8dfc81b3) (w 0x3643fe8c2b1aaa 0x17d42e685850ee6 0x5bc2fd85eb1ba2 0xbec4b94395957e)) (q (w 0x354c2308df287fb 0xd4408582fb0f4e 0x18060b785cd157e 0x2b9403b828b1645) (w 0x23d46ec88ef0cce 0x17ac55f8c2d0c02 0x37440b785fb0bde 0x2afc0b785fb0bd6)))) (q (q (q (w 0x25b2145c39507fa 0xa2c2fa839585f6 0x32d4250428b82de 0x30ac7008dad0a22) (w 0x17be61881bf0ffa 0x372c2fac2fb1315 0x131461685ef0102 0x3640b78abf0b0a)) (q (w 0x17bc3068dd08bdf 0x5bc2f58abf072a 0xbec4b340d981b2 0x2b5417d8e028bdf) (w 0xff455f84f30b0a 0x1a544178a1b147e 0x36846168a8d0bde 0x17ac27984c5057a))) (q (q (w 0xe54300cabf02de 0x22ea1cac28b01b2 0x28241ff469585f6 0x378c03b88af072e) (w 0x16142fa86950e0f 0x5bc3068abf0bd6 0xe543068dd10bde 0x18040b785eb157e)) (q (w 0x26c206cc28b01b2 0x10a42e1428b8c1a 0x7443834395885a 0x15f455f45f5967e) (w 0x28fc58840d981b2 0x37ec0eb46019436 0xbec6a94707857a 0x17ec34a47a782de))))))) (q (q (q (q (w 0x1a560b78abf0b0a 0x1a54353864d0e0d 0x2afc0cc87a70bde 0x36455f85850442) (w 0x5bc17d8c1a8d2b 0x1c1c1e788ea8e0f 0xdd2383c0d9157e 0x1c1c2fa82bd1baa)) (q (w 0x15f40cc85eb098a 0x1a5455f816f01b2 0x4400d8cbc8afb 0x37fc1ff844d079a) (w 0x6e1cb80771c02 0x131434ac7fd1856 0x15f40b785eb157e 0x3644758abe8e0f))) (q (q (w 0x5bc2be898d079e 0xa2e14589fe8f4f 0x24c445e837d11f5 0x22cc1be88ee8f53) (w 0x6843d4860d122a 0x183446e437d833a 0x379c11b47a991a2 0xaec5788123186a)) (q (w 0x1dbc338809100e6 0xcf42f0817b02ee 0xdf43d4853f01ee 0x169c6f18b630bea) (w 0x2afc26287070f4e 0x3640cc816f0bd6 0x17ac34a40918afa 0x441c385c281b3)))) (q (q (w 0x114400a8deb0016 0x51436388550a22 0xe120a2c667057a 0x17ec4d8416f8016) (w 0x17ec4af437d93d2 0x30144af457d92ce 0x178649f896712ca 0x2502338c0911209)) (w 0xf6c6468389094e 0x16842ce84610a86 0xf6e1d585310386 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3992298951315670795190354411666126621722869776),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,76473118415829319271653545),(17,124521868339641412000743429),(18,515044718533180521813973803150),(22,8117414157133615939717),(23,125355601207437),(26,117660965912709),(30,3813588059840263222847001787407899843604611144),(31,1376296),(33,8412530547011919970436),(37,963883583378350223),(45,8449545644995675234440),(48,8560226109437932347527),(63,3166850113202627106908418604445470220431294481),(64,1148557008704086178),(69,72845344589573134576918664),(72,139096341880919),(75,389300641935207681905832873525591345864708),(77,389300641935232441916208542080267184160785),(79,4442283510990026350577335271522436),(80,345764107516461582118808967110381446242440),(82,609136323133382041685091147919),(83,8191286701821508419719),(84,108313439338637),(86,131401304367238),(91,67),(101,126033542186047456325828627),(108,76473413563726249266716777),(109,125908847091913),(112,160632552899383761503378287184471839129619),(116,5030582332148317028609694951989368),(120,125357748822163),(121,8117414157133615865989),(122,1026941673467609245),(127,127008023060627),(128,2821381867768774303514486108450553961713958999),(144,1148557009375518934),(151,2040019),(158,66499000599473590939918484),(162,9335137996365947797673),(164,132506252288169),(170,314474553079768619037713752093),(177,837758051981418645),(178,1044931881915957383),(179,77078245480486929828659406),(181,7748811437892340124226825084403774),(182,314468809833471633322033012780),(183,65894242622850079749456006),(188,38388006967746293205024816),(194,139102650998985),(196,544751350430150354575589302420),(211,76473782489603824818888836),(226,1843241),(227,76473782543651418662207648),(228,10805313564),(229,9408924972659309617328),(230,123709823770784),(231,92919471177861),(235,132504641413286),(238,136904701567177),(239,14056855885013754445856),(250,76473745681695617137934504),(251,1026915284316102788),(252,1026919682631049348),(257,262474118076930293647676858374),(262,105014636109975),(263,126455515512999),(264,126455112851590),(265,126455515504774),(267,7261394825205866787613916289900581),(268,139654620700759),(269,30226798351064124178899015),(270,14429610120),(271,1013430327111630998),(272,15033868457),(275,124826276857169123925016614),(285,1085494515132055688),(286,1806001728584532012),(289,139103322169540),(290,4888635188481643205678709427503273),(291,139103322169477),(292,1026924081684324520),(293,6936696433977169444957),(294,102266259734690),(299,95668787273879),(300,711654512695975969),(304,130870204740245898366582796),(305,2454463750953809599533818548191264),(306,1108007568822427798),(307,16980263069),(310,108313439240333),(313,16980582625),(316,13577312602188096593959),(318,14093884494344268161071),(319,812120101642945084477869203524),(321,3992146471252161624255490651304732565120294978),(323,103367696007569365969592342),(324,126941269622481847775969294),(325,9372026963314640625769),(326,860289795288826018),(327,9408979023553700995234),(330,2231322579063310946033274303594518),(334,130302598054029),(346,76473819441643716538081442),(348,132503634845858),(353,1022569908321500267456127115302),(357,4685995472758717956155),(361,102266662445202),(369,1139534414541717664),(370,1139536614571548841),(377,1787976885251268612),(383,11275280437),(390,15385147574504980783164),(392,13872496543862660833368),(393,16980304029),(394,77078245493997728710770894),(404,32038784983802034472189980),(406,103915527094429),(408,139650795937950),(415,9408979020801566482594),(416,594282856124500891624589729940),(421,2341919588871502902098812046483449289775921500833964130335),(426,2393564522011669832017055712542742),(427,105014904504479),(430,77077212197062438848536726),(431,9408965512752537133215),(433,20771479613851007288923743741341335581),(435,1148555359906750654),(440,104466222415921),(443,80273342496835),(444,14765711541),(445,12618104422856315822147),(446,9371981927318366920809),(447,103365435736223),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,262470492037476336092465086468),(456,6653432566578965880628686281580614),(458,1044961022799651021),(465,1026932878649892996),(468,13490364585),(472,792726454290939941),(473,12027664488512367419398),(474,262474119257666047147497807878),(476,9408884439714182586569),(482,122060220784775),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(493,6937396249587502088339750365356105),(494,10067443845),(498,245448422574926069058715598029328151317532899547348996),(507,10738647187),(510,139650057355385),(514,15053020595190753755202),(516,923326993851793540),(518,106390158035981836896362576),(519,932334193106534532),(521,106390158108042179981795401),(522,986377388634980484),(523,122060220711071),(524,119860593524899),(526,963880279541031001),(529,3969690555134157295794631275832246199942234148),(531,1052281677784264068520481103889),(538,125357748953229),(539,13490110597),(541,9408771818932743168154),(544,77078097884006441846825117),(547,124826276857160326758129737),(548,314474553264218049226603929629),(549,38387564200847579227545673),(557,1148557009710866622),(559,5172633493307947841262007134445718),(562,314470019275912684102266372134),(569,1080973868241920017),(584,16711590056),(586,1108003719927357575),(588,132506252460177),(593,1080987069898621072),(594,1071984270166769830),(602,136903627710633),(618,12617996333166656798742),(621,1144045712428351662),(625,279808000370424893023302664236),(628,122060220711062),(631,1013428127551529110),(636,14020097521899197530172),(637,14020097521899533074524),(639,126941712488478997090025498),(646,19275996696640531701773554442528407620),(647,1720444884026613847),(648,16980254925),(658,307041169708493860410606764060),(666,9335065932723052249140),(667,13490184327),(668,122060220457095),(675,14093884494344469831742),(681,103367843581520306378563606),(683,2576128491667288936085707345477676),(691,1040455223410442399),(694,314470019017617729175188652064),(702,8486403092796035375156),(705,9372085527155850346583),(715,1008916275814670423),(722,138554573168781),(724,136904097587335),(725,139100368945311),(730,1062977070778040357),(731,122060220211335),(732,2454458795566616722231602266636319),(739,1112516666678870180),(741,1062975419631083653),(748,846773498512949407),(749,1032478869355459468289835941907),(752,886434589775576234509669687348),(753,1612349146651205673),(755,13208440776058035019846),(759,126455917781094),(762,1044962122512539817),(767,125906229469331),(768,124826276771591933837950998),(771,111225344837124888237309997),(773,1376309),(779,9298167939327006572677),(782,14093884498193632993367),(785,138003474841748),(794,10738704534),(802,279807395833728110513388732462),(803,299616552193190518949981863958),(805,314470925970277394523921989705),(806,1139536611148849264),(807,309519165997544756919495245870),(808,13154877621),(809,87970997739655),(812,1035941177416278159),(821,8892375604550803234985),(822,70126147164355531113824388),(824,1139533862302326871),(826,1080994217999302828),(827,1135039063399170220),(828,1135037413527748780),(831,886400735609443500039659511887),(837,277332120402588641210264829996),(838,136904097587350),(839,13503584176538181550126),(848,11275624501),(849,131957436235919),(850,16712007895),(856,2535603289261842429467073706270749),(859,13023946316472826789976),(860,113643639274794003492175945),(862,99516540919941),(863,106692389603476584385929298),(865,14093884496543895789647),(866,106389641527148872808988745),(879,12617996333166656643094),(884,1085491219684516000),(886,13208413748962578186278),(900,1062975421308764293),(923,12987232960764153921624),(924,106389641527148872540069905),(932,15495837029652341907482),(951,1139548160517439645),(954,63475687685751986537701672966152765492),(957,1720444884026638398),(958,1112514465776443560),(959,63477573697286619151314080887885774870),(961,77078097816453000413569202),(966,140203706269886),(967,1148550408278655136),(969,126033025614159698469126149),(970,1787965337157812228),(971,12617900199),(972,1823994134176776196),(973,1842008532686258180),(974,139649252049017),(975,1751958533056086060),(976,1286294),(977,15385147574505182036028),(978,3547445),(981,3350797),(982,14352044320389790793794),(984,3252501),(985,3350805),(987,3350811),(988,7785431311700773118084),(989,2892061),(990,8892371100950437871782),(991,3547421),(992,3383583),(993,812120101089506725772176728081),(995,3514655),(996,3547423),(997,9076843046387410583591),(998,10737934397),(1000,626473226597592412882832957588),(1001,1783483730447679532),(1002,14942340130748496445506),(1003,1819512527466643500),(1004,1842030525603495980),(1005,126035018231867610875183154),(1006,3252537),(1009,1148550408748392593),(1010,119688342123810798424244268),(1012,9372081014208897974367),(1013,3383607),(1015,125908511432852),(1017,314474553079782138636379930655),(1018,3252549),(1019,14020088509750529450013),(1020,14020088509751603200059),(1021,3252551),(1023,80273342496875),(1026,3449161),(1027,3481929),(1028,129661131472797063147208712),(1029,756685010740740136),(1030,1026900988382969956),(1031,14610298737421724516418),(1032,900800198816596040),(1033,1134987379439861884),(1034,1143994578694602878),(1035,1080944183911415920),(1036,963850593599782998),(1037,96768768606351),(1039,3449175),(1041,3514711),(1043,2474681780119004701627357191184404),(1044,1035908187637710950),(1045,9371954918371362455710),(1046,1008886589873487968),(1051,3514721),(1052,810728206269186100),(1054,657604719426961424),(1056,3416421),(1057,3449189),(1058,3481957),(1061,1085491220154278048),(1063,3449191),(1064,16711999657),(1066,139104395944136),(1068,562167573919705870970982284226597272862724),(1069,14093884498193834369118),(1074,12618104422856315822099),(1075,3481969),(1076,314474552969101674194794111049),(1077,111225344855152482161500205),(1078,124826092412252981700476978),(1079,1720444884026662943),(1080,36574286151890077655572502),(1081,1031448572636463213),(1084,37783396443447944108728380),(1085,1482915),(1089,13208440776058035019817),(1090,314470926191642825358326612016),(1092,1080950779504418839),(1093,1117012568181407864),(1098,1031423832416747653),(1099,14020088513050473963580),(1105,1040455223679312073),(1107,8523422693281852891271),(1108,103366958002694580072947734),(1109,905331838540906661),(1111,15369576595),(1112,1080973873006977129),(1115,1139543211641258146),(1121,1013429776952729733),(1122,110513066672275),(1123,1148541615004549255),(1124,631425591254555267487008948396),(1126,124809335308436),(1127,9335178533160573698252),(1133,8892371098750475092164),(1137,9187514494832574906515),(1139,136905708413157),(1142,711649014467035166),(1148,1139534412930949282),(1153,14020097521897922011165),(1155,1049450876786745509),(1157,2150128559605231334346751075393563),(1158,9372085532106874953942),(1159,123709152665796),(1160,574473093641759578005508784260),(1161,1044931332160127136),(1163,1022571721747150195846537592854),(1165,309521584181328974942577557572),(1167,940942028867007175288410374204),(1168,38387453520386985663381545),(1169,945889557857576023181557948438),(1171,314470321470415540720478142508),(1172,65969876167093161339265914265216925700),(1173,136354877857879),(1174,13577312604388730724423),(1175,108202919607636519910301769),(1177,13208364209366677250121),(1179,1026940575633997924),(1181,14093884498194371297374),(1184,139103322128580),(1185,2089328377956747197197808744792086),(1188,1148557009308360910),(1189,14093884498192559169598),(1190,103366958029716727928528918),(1191,106692315812007136153272408),(1192,139103321890992),(1198,107598678058758090038738980),(1205,1148550411634647238),(1211,8486403092793753395252),(1212,8117513237424191357060),(1213,9408924974859943280809),(1214,9371954918370355814558),(1215,262470492037476332793191841836),(1216,1144032512986611838),(1217,8855473082259450224692),(1218,110512261300374),(1219,20106967047813608239381041546313072657),(1221,8855464075059792781364),(1224,8855473082259047522356),(1226,2576168112700718207387145928687654),(1227,75564874335441879278280851),(1228,8265145769249180598430),(1229,8523395679379461947524),(1230,950367834143244420),(1236,1148550411634647206),(1244,139104932503720),(1252,1085497268072390852),(1258,9372085481522493915188),(1264,9408852890874270728340),(1270,140200551743650),(1272,1085491220020043936),(1273,96767896182941),(1274,76171219038349435975631020),(1276,76171182117838041390874820),(1283,279805582297442758076450619465),(1285,14093884498194169839678),(1286,1720444885033271327),(1287,103915996954786),(1288,1720444882952806462),(1289,76773726359066966777659550),(1290,9408879935013365555335),(1291,12148162717),(1292,1148536116574019782),(1293,3383639),(1294,1720444885033295903),(1295,3416445),(1296,3121505),(1297,2535603292888878138225496202870864),(1298,2535603292888878138225496202870816),(1299,17114800343),(1300,14093884498193834369086),(1301,140203706269907),(1302,9371792768440791842974),(1303,8117513257767505510534),(1304,110511657296005),(1305,16846127252),(1306,138003609215111),(1307,140204713017564),(1308,1148539965200285846),(1309,17114833053),(1310,1085470875162247327),(1311,3383679),(1312,3137917),(1313,314474553190408551085338230815),(1314,132503299268768),(1315,1121524411662123108),(1316,115462211010693),(1317,115462211281029),(1318,13614260143428863828028),(1319,2576175539736601708340871393149008),(1320,1130533264211607716),(1321,13023910283277224443984),(1322,123706400825479),(1323,10671538312),(1324,126453837250588),(1325,3137913),(1326,140204712886460),(1327,14765670581),(1328,136897654292552),(1329,1026920232789540996),(1330,10805313566),(1331,82472499675166),(1332,1148505326489878670),(1333,140204712886453),(1334,2892119),(1335,3137889),(1336,1085497268139319472),(1337,16712007911),(1338,16711999689),(1339,9335133490565619351733),(1340,6641503475754548494366),(1341,105015844151461),(1342,64987179143083960426365063),(1343,12655038453846748471366),(1344,16711753897),(1345,8707894651363880632489),(1347,74357424376962982666748038),(1348,1040449725517078678),(1349,1035920832222511120),(1350,1144031963700273247),(1351,136905708085417),(1352,123709152665801),(1353,2535600813381616266737337705431069),(1354,140204713017532),(1355,1013406684725657759),(1356,102266461036706),(1357,125356406153333),(1358,16712081609),(1359,9999646748),(1360,9150233644883486449693),(1361,132503768998048),(1362,139104395993248),(1363,1139548159443697773),(1364,136905774579798),(1365,2576168112700238546999185020272672),(1366,139650057355305),(1367,314473646385435442613838397520),(1368,136349442048052),(1369,1139543212245614780),(1370,37887338706750910092812403509086060576),(1371,139647976980532),(1372,12617949362),(1373,131951395471412),(1374,896305396288995462),(1375,1376377),(1376,2040023),(1377,109959216545864),(1378,16644751479),(1379,12617949331),(1380,132503903371433),(1381,7933005284632488460420),(1382,16980385999),(1383,17114202271),(1384,14765711508),(1385,125908846977172),(1386,14094852773211552800799),(1387,7416478425725623640196),(1388,38388007003775639107592223),(1389,7896021713497137275014),(1390,9335043396581027332258),(1391,314474552489441286233616810015),(1392,9408911461862038323398),(1393,1044947826982305928),(1394,139100905914530),(1395,1116972980930379896),(1396,98966851813428),(1397,117658549485654),(1398,1085495064887853192),(1399,855783445875654801),(1401,3449209),(1402,135802303979668),(1403,125908846977205),(1404,1013428126947205270),(1405,3383655),(1406,1085493418707771593),(1407,14093884494344268505150),(1408,2089209),(1409,314473344153958015459305963568),(1410,1148521269945434257),(1411,8560329678483520290951),(1412,1040442026653720711),(1413,102266460979345),(1414,38387564200851427920691238),(1415,132503903215776),(1416,945889557857503962288917823510),(1417,87971601645703),(1418,131952670613616),(1419,1008926177124515936),(1420,83021986971678),(1421,703187724824897537175839735820),(1422,8892402627794479456421),(1423,8892402610751847866504),(1424,103367622126017478889357334),(1425,1085478022457639048),(1426,16979984541),(1427,609139345669368572183893950536),(1428,38388007003775639376035900),(1429,2150150844642001512495151921020932),(1430,106389051217826614903808017),(1431,110511657238673),(1432,63145550647122476797166260155119534116),(1433,15369650309),(1434,110513066606725),(1435,117658348609669),(1436,92919471251589),(1437,5152286701149998147341654684778638),(1438,125356405981225),(1440,2271904730338006202848682145497134),(1441,38387453493358240603979807),(1442,9408947495606255190178),(1443,10671497351),(1444,2109610786955935926285395525107720),(1445,110513066680480),(1446,1148557009711120606),(1447,14020592917858611003484),(1448,99516675252369),(1449,109963310866579),(1450,136904567349417),(1451,13023964333070359429180),(1452,2535603292888472287334577115463712),(1453,99135754568063921825587268),(1454,1148550411634221218),(1455,8154384229017440518280),(1456,1121495270778781748),(1458,65894390187793823386845316),(1459,38388006895682650980876319),(1460,2535603292888472296343975930331168),(1461,1148555905367113890),(1462,3514697),(1463,1085498367650693229),(1464,7010609527005029589137),(1465,15101051056),(1466,9335178522162974015650),(1467,140199075266717),(1468,8855464086055177527368),(1469,3547447),(1470,1967621539120760380468360454078472),(1471,9408965512751395758175),(1472,9371950409823261671582),(1473,15101296848),(1474,66497856896837421320347788),(1475,2109610786955935926285395390889992),(1476,812122821762973238486863757380),(1477,71939646596761015184359593),(1478,1013429776953188487),(1479,2292184663456931943283924251574304),(1480,9408830389920510238877),(1481,837764648178663557),(1482,66497856797758229383905413),(1483,900799097895395409),(1484,14020088513050473570349),(1485,9335097462319832473764),(1486,67102393472023290916814995),(1487,140199545135264),(1488,855787295105867921),(1489,76473450484232698465853602),(1490,14093623317),(1491,9408852910117267865652),(1492,999917328266281095),(1493,1044961022799282309),(1494,38388006981251043833643039),(1495,13208332683068834390054),(1496,8117414157133750182035),(1497,240188780625143531241661005846),(1498,125908846542981),(1499,1139534412930949280),(1500,9408947493956987871391),(1501,87970863448087),(1502,4868332964281059952614886513688712),(1503,14020088513050473963612),(1504,114852565098913881561800796),(1505,106389051217826615441072201),(1506,15101296847),(1507,110512261300372),(1508,76473782543656368075407570),(1509,314474553079800153585719427120),(1510,14430011540),(1511,1035947774888738918),(1512,1085498367650930864),(1513,549710364806472495737670254724),(1514,3137895),(1515,14093884491596093440062),(1516,9408650218441047179294),(1517,9408924972107473166445),(1518,118209647952019),(1519,1139547610291863733),(1520,981897982156111924),(1521,9408965510005369086171),(1522,10738647173),(1523,8560329705974398263431),(1524,14093884496544566927454),(1525,119687567288493311217205314),(1526,14093884482799195054142),(1527,13208377720715449483311),(1528,1148521270415212704),(1529,115458654150789),(1530,16712081639),(1531,8855513620156406562960),(1532,14765596805),(1533,9076811512392852299974),(1534,136901277958196),(1535,1108009218089869510),(1536,135254360244374),(1537,107599010140684363347304516),(1538,13208332683068834390057),(1539,1085493419445690537),(1540,136905708314825),(1541,10738630679),(1542,2040039),(1543,16577200261),(1544,1035923583149596809),(1545,70126146997714097825661088),(1547,1108007568822427783),(1548,9335133490567028809928),(1549,8412616116501197168692),(1550,1035941177416278153),(1551,11208491143),(1552,1044949476249747591),(1553,1720444885033213983),(1554,123157382897760),(1555,12987503176741796053024),(1556,120956212289669),(1558,139099563638943),(1559,8302039248048467902494),(1561,16711999717),(1563,125908847050953),(1564,66497856775238581576958099),(1565,12148162724),(1566,104465350058144),(1567,1013431976714690761),(1568,1013430876196380832),(1569,1139534414541824160),(1570,53199193144132843315757192),(1571,981897982155915292),(1572,127245530462460982172885090),(1573,4543769844176793034921651578470536),(1574,14765162643),(1575,3481959),(1576,810735354235617332),(1577,65894242622850078675615876),(1578,6641507992001781465140),(1579,7933032307332180639879),(1580,126035128867289459990429732),(1581,38388007003775639510253630),(1582,1139534412125585567),(1583,75564874335441879278280861),(1584,1843368),(1585,15100723348),(1586,10738630791),(1587,1139548160853319868),(1588,8855401035659521876039),(1589,77078356138426773590573218),(1590,14094467253),(1591,16711983273),(1592,1139543209560907938),(1593,12148015240),(1594,12617949344),(1595,812122821762932697843544236040),(1596,124806717800596),(1597,14430011573),(1598,9408965512751396298927),(1599,1080994217999442085),(1600,8154397739816322334856),(1601,139103322128532),(1602,106389051190796770332639261),(1603,792729753027379335),(1604,1135011022027219100),(1605,9076870068535266418886),(1606,103366958029716727928602697),(1607,2576175541550174941234547688718396),(1608,16644472873),(1609,9335165022361691324597),(1610,1148557009710989502),(1611,9335079442970970595496),(1612,6862977018274482765959),(1613,596741507091464576815783280772),(1614,111225344864159682825683021),(1615,1130538760830238870),(1616,8302039248048468779060),(1618,108504892736056754065448982),(1619,1117018059497611305),(1620,1080994217999442092),(1621,77078171589914098054824056),(1622,4219238909303071902720534913286276),(1623,106390158108042179712901137),(1624,9150296695278269636637),(1625,136904567349449),(1626,140201759989950),(1627,7674777890300112208007),(1628,1148536116574019785),(1629,9408979024650863870072),(1630,139102315454665),(1631,1148521270884958367),(1632,2292184663456931934276724996833312),(1633,10738622600),(1634,9408852910117603582087),(1635,274855635860932423614562992156),(1636,126455716831366),(1637,1080983771162443888),(1638,14020097521898996146236),(1639,107598678099293235598630948),(1640,127008492937417),(1641,13134604256868827963428),(1642,13208765042928458195045),(1643,9335178533160573690060),(1644,9408924972660920287408),(1645,107598678076773038438522948),(1646,15100608645),(1647,812120101421584151194838286344),(1648,108312969494662),(1649,76473450488747290592059524),(1650,15101141125),(1651,140202431144134),(1652,945889562026756374765582876759),(1653,279805582297415733729370046486),(1654,9298167939327006572692),(1655,8412526014271543156788),(1656,1116980128896811128),(1657,981902380337037398),(1658,3995892212767469942516154976436232),(1659,9408947493957323702462),(1660,9150598490336890331256),(1661,87971467542664),(1662,124826276857169123925016617),(1663,1139547059999326328),(1664,2393564522011669845528404686012438),(1665,8892371093253386739848),(1666,1026936177184374916),(1667,9335137994713928704162),(1668,8892375574860163776647),(1669,2576175539736011349473519827648544),(1671,14094467219),(1672,2941239),(1673,1116985626119446648),(1674,128149715970889940585807904),(1675,8855446076609772716231),(1676,120960373522613),(1677,138000857333908),(1678,1139531664621584544),(1679,855787295105851537),(1680,13208337187768711561257),(1681,16577495187),(1682,13614134027244725207072),(1683,16712081577),(1684,9371707178055021658238),(1685,1135000024628928636),(1686,594281344819589377503037358216),(1687,15436906723),(1688,1044949476249747589),(1689,15101313232),(1691,106389051217824415410806801),(1692,2576168112700718175857000131002400),(1693,14093884498194169970782),(1694,140204713058509),(1695,29319845722928921511714845),(1696,107599010100150317097787465),(1697,1067478469435760772),(1698,99139259408901681300668424),(1699,106389051208817217095598111),(1700,170160459558577920281647469926857583411268),(1701,255046176938117856474140295190),(1702,111225344864161882049978405),(1703,1076486768202145926),(1704,981886983952621719),(1705,8486529193585601749044),(1707,14765670533),(1708,9150666049822886010953),(1709,13909281932424078098464),(1710,15101313244),(1711,38388006895649661806395414),(1712,118208238518407),(1713,125908175888532),(1714,14765555869),(1715,7379355234753204764744),(1716,9408956494009484279928),(1717,1013431975842226336),(1718,8855153310743458250864),(1719,9335133490566693347532),(1720,887312492832915590),(1721,1139548160853319900),(1722,70126184003803232857030790),(1723,135254830145734),(1724,1044962118283944007),(1725,170160791926406762045179126039182974386198),(1726,9371657643955940237345),(1727,99516540854405),(1728,15680241429891131244592),(1729,106389051208817217095589917),(1730,15100706952),(1731,1108007568553951367),(1732,108203546837467422882717769),(1733,1008928926440464542),(1734,1144001726661034110),(1735,1148550411030347951),(1736,106389641527148872540086289),(1737,136905708314793),(1738,2393564521407059343750799619760150),(1739,1121524411662205030),(1740,120959769223301),(1741,96768701513885),(1743,1148555360108077278),(1746,1116979577060253719),(1748,810729856341950516),(1749,15200626083974951534672),(1750,1148557008569884834),(1751,116010624778388),(1752,10671538324),(1753,14094540948),(1754,1040449725517054102),(1755,16711983305),(1757,1148557009375518882),(1758,110512261218452),(1759,123709957603485),(1760,981897982156275784),(1761,21103786620225480697445307646606786604),(1762,131951395651696),(1763,266422067352974076714173375407685570950630149441372164),(1764,1139547607002775604),(1766,1108003719927685270),(1767,2924853),(1768,127554691555400),(1769,8412526037911579992116),(1773,1148557008704340130),(1774,9335178533160573698257),(1775,120959433744517),(1777,1044962122512277637),(1778,14905446626656480772125),(1780,1026935627428962436),(1781,125908712800453),(1782,1139532215585505332),(1783,103367511432040588549742614),(1784,1139534415414280396),(1786,16980517089),(1787,9334899265998446346388),(1788,74961924117189355776180264),(1791,16980336836),(1792,125908041670825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e42338cc610ce1 0x1141fc4695895e 0x88461247078806 0x37d43d3c6710122) (w 0x2f144a4890c8f53 0x1ea43d384c50a62 0x24f46c489148f53 0x132c5eb47cf9262)) (q (w 0x3b469447fd8bce 0x2bec51f87fc90af 0x14c415a8d728ffb 0x252215ac6a70c9a) (w 0x18cc00d464d959a 0x245c17a85d69177 0x24c462e8ce88baf 0x175e57d85d691d7))) (q (q (w 0x241648a8c5d11dd 0xeac475867d0bad 0x131445d890509ea 0x19c43d482b50e2e) (w 0x175e51f8a1b06a2 0x24121edc3db1355 0x1ddc2ad86e1125e 0x2db41ed867d17ae)) (q (w 0x21fc50d8afb147e 0xf6e38b873510ea 0x17ec15a801b1341 0x275206cc5eb01b2) (w 0xad4048864d156e 0xbc465285d491d7 0x1cd436a86d705de 0x23ac38b85d710ea)))) (q (q (q (w 0x24406c82fb0f4e 0xeac33887a9098a 0x24c447c896c85df 0x1ddc5ea892e8bab) (w 0xbbc1ed86d30daa 0x175433e88bb0e2e 0xbec3d388eb056a 0x1ea4262809101b2)) (q (w 0x245447c40d98ce2 0x13d406c42ef92be 0x22ec3d382fb05de 0x36626286710f52) (w 0x271433888f90bdd 0x36606c89250122 0x1352177c2bb1741 0x19ec44243db9b8e))) (q (q (w 0x175e0f987088bab 0x364048864d0b05 0x1e9c3d48671056a 0x24429882e48123) (w 0x2463d487a70ce2 0x3664e684f11359 0xad601f873f1921 0x352c64682f11421)) (q (w 0x313c2a58823113a 0x25cc0fe84f110a6 0x2d844b1895f0bc2 0xfc59e860b1602) (w 0xad4320863f0d4e 0xb962a5844a856b 0xad22c1c79f0fbd 0x40450142b598c2))))) (q (q (q (q (w 0x24449a85ab18d6 0x1c844e680d90203 0xad44dc8091056a 0x29dc29d8c968b57) (w 0xad42d585e1866e 0x27944dc82b48b57 0xad663085ab0122 0x16ae0488c9112a9)) (q (w 0x16ac09082190201 0x3242080c2b5098a 0x36408089550bc2 0xd2a080c091139a) (w 0x2a7c095412195fe 0x4940348d6c8697 0x6a45a38dc50256 0x319401588108b57))) (q (q (w 0x303408045e18256 0x1e4a080cc61056a 0xe34071807d00ae 0xd243bc405783c6) (w 0x40c44a407d8e96 0xad63498c8a8207 0x2da22f7cd310701 0x10940414641864a)) (q (w 0x24cc0f084e2884b 0x20844208c4f199e 0x1b8c3a284d9103a 0x195c385875d0ff2) (w 0x20fc6a083ab0e42 0x7fc4ca464d910e 0x317a338c71f069e 0xae2384c6ef0dea)))) (q (q (q (w 0x291451e8a970656 0x1d8e5b787628e97 0x127a149c2931879 0x1dde205841110aa) (w 0x1ddc2498c371bb9 0x166c25785290e9e 0x6c6294859d0362 0x320c289830b02c5)) (q (w 0x1db4294874f095e 0x6c4294859d0e9e 0x19bc19d877082c7 0xc2e2b18c3e8363) (w 0x236a294c5631ad5 0x332c5e7838116ca 0x166e00880150016 0x251c4de86091369))) (q (q (w 0x139c37e85e88c13 0x441e5466f8e62 0xe041214771889a 0x230c00880150832) (w 0x144424f4243891e 0x7342ae8243154a 0x70c2988b830b3a 0x58e2ae81628487)) (q (w 0x14a40b18c431be1 0x327a121c1c30486 0x1b4c3b245298dde 0x14b434a47618ec2) (w 0x9fe2fb827e8d2b 0x1dde34e83c315c1 0x16c2057c45d015d 0x226c420884f042e)))))) (q (q (q (q (q (w 0x216c33e8bcb1132 0x85e32b870b0b46 0x130c25f85030a81 0x22b403a895e8f27) (w 0x2294087883c8f3f 0x359a3d3c07500de 0x1e9c47788b3021e 0x1e9e095812518ca)) (q (w 0x265a3d4c33b06ad 0x26a23a8c751065e 0x243a3efc96b00a2 0x1c046d947f99bd6) (w 0x1bd438084e6914b 0x230e2378c9c9177 0x193a2eac5d50bd1 0x1fdc3af88db8e8a))) (q (q (w 0x1d1c46d48eb8a42 0x23e627882e491b7 0x19362f885a30c99 0x2f82482cd4112fd) (w 0x17ba486c5750ade 0x1cc407f83f9092a 0x2444b040ff877a 0x19b6314866c8bdf)) (q (w 0xece1d987fb0fa5 0x2eca3fdc2f91015 0x243e1d5847509e2 0x24224a4cdeb0745) (w 0xbd443849899876 0x1d0c3a2828285eb 0x36cc1d1498d8b9a 0x15dc1f783ca931f)))) (q (q (q (w 0x1cf4346812909da 0x265625681ab0e56 0x26544cbc2fb15cd 0x2400988191632) (w 0x265647285cd001e 0x214a4d0c325002d 0x24c43e784791012 0x17ac3188637101a)) (q (w 0x3c00488110756 0x1cc41e873f0026 0x2614580812900aa 0x4c17d860b126a) (w 0x23940d5800f0012 0x1b8c28a8bbe9013 0x150c45489390b3a 0xa5450f882304e6))) (q (q (w 0xeac4268853123a 0x168c3e782e50cfa 0x18ec40689311022 0x1cfc2f586310c6e) (w 0x182c49a8b01127a 0x3c004801305f6 0x23940d58809020a 0x18ec6e84295932a)) (q (w 0x29fc26a47cf879e 0x156c1d5880d1262 0x246431886370216 0x1f3c4088ac10e7e) (w 0x4c580893d0c16 0x265c14a800f0012 0xa5600780130012 0x3102404c44d0795))))) (q (q (q (q (w 0x18ec3fd483d8a5e 0x239600780090026 0x1f6c44e84c710b5 0x1d0c6c4884d189e) (w 0x2b0440c44c78b46 0x18c440684c7130b 0xb1c39189310d42 0x24e447288110e1a)) (q (w 0x3c004873f04e6 0x18dc30546a18026 0x2612350c73f0d42 0x3c004801309e2) (w 0x24543e7860a9023 0x24f4350891d1022 0xa5417d89351602 0x17ce2f98216852b))) (q (q (w 0x21e2350c87b1211 0xa544c447cf8632 0x31820eac1d103aa 0xbec41c42959a4e) (w 0x23962b2859e9023 0xaa248ac1d51051 0x4c48a42a98b06 0x20e22c1c00f0012)) (q (w 0x2a04630491d85fe 0x1cec39489149263 0x245600780090026 0x318249cc5330985) (w 0x2934357493d98de 0x195c2f6867d0e86 0x26263188c60930b 0x15744cac5270b39)))) (q (q (q (w 0x2b9c43d88109353 0x3c0098009122a 0x14bc29384188013 0x245608a8af890f7) (w 0xdd24dcc65d0eb5 0x31ea4eac36f14f6 0x2b9c40880090702 0x14cc25d49df9582)) (q (w 0x241c289789413 0xffc31d899692f3 0x37041c1838100ee 0x102420782f91016) (w 0x31b2405c009082a 0x291600483850702 0x27e2405c80b1072 0xb5c3ae4a4d8c62))) (q (q (w 0x210450f87db199e 0x1c343a18d89109a 0xb5e2d187210cae 0xb5c3edcb011029) (w 0x103c4ef8cf31052 0x291441c880b082a 0x10243ab8a4d101a 0x1a9c1c380090702)) (q (w 0x1454503484d90a2 0xc546c98543119e 0x2c5c32588150e9a 0x20a42fb86a704e6) (w 0x103c4ef8cf310a2 0x202c00484150812 0x2c5a18ac84d1026 0x2054172864b9282))))))) (q (q (q (q (q (q (w 0x214441483150e4e 0xe141c0884d1026 0x102420789df19e6 0xc564058009082a) (w 0x293441482d71019 0x250442888151026 0xc542788b171602 0xe141c083870d4e)) (q (w 0x102420789df19e6 0x20e44058009082a 0x28244d042d7948a 0x2bec58b84cf0c9a) (w 0x131c6c488690896 0xe141c083770cfa 0x102420789df19e6 0x291441c8009082a))) (q (q (w 0x180c36b86dd0dd6 0x293440687db1016 0xb5c40986a7070e 0xb5e00484090702) (w 0xb5e16b88511051 0x20a427882e50fb5 0x103c4ef8cf310a2 0x202c00484150812)) (q (w 0xe0420a82d70c96 0x241c28409081e 0xb5e52288390ff6 0x311a18ac67d125d) (w 0x131e28a851b1aca 0x31b429989a11071 0x15142c544cf8976 0x1d7c2678b1708ea)))) (q (q (q (w 0xe141c08745098e 0x20dc43b8a1f0e0a 0x24440986b910fe 0x277c67984f50e2e) (w 0x2420a8409081e 0x131e40582d715ce 0x9dc12681ef1239 0xc1c381864f0eaa)) (q (w 0x21b430d872d058a 0xeac266821b1052 0x27e42e487f50722 0x197440a854917d6) (w 0x104c2c589370caa 0x1a9c5e0875f0eb6 0xe041bb87ff070e 0x21d43068705070a))) (q (q (w 0x20dc5b68877143e 0x24440986b910fe 0x277c67984f50e2e 0x2420a8409081e) (w 0x11d426382d715ce 0x3dc260421b9016 0x86c28a8521188e 0x24440983850702)) (q (w 0x102420789df19e6 0xb5c5738009082a 0x14cc4d0875e8437 0x31b441c89790a2a) (w 0xe141c0821b162e 0x1ae443b8a1f0e0a 0x13d438b80911026 0x102420789df19e6))))) (q (q (q (q (w 0xb5c5738009082a 0x36142a0421b9016 0xbfc06f822d0982 0x27e42e481d905be) (w 0x1d8432a8657126e 0xe1c3538017064a 0x1e9438283850702 0x1ae443b8a1f1102)) (q (w 0x13d438b80911026 0x102420789df19e6 0xb5c5738009082a 0x5e10d86e51016) (w 0xeac17f861b1051 0x2fac4fc87f50722 0x1d8432b865d126e 0xddc3ff83870d4e))) (q (q (w 0x21dc50f860d0702 0x20dc23a858b16da 0x24440986b910fe 0xb5c57384f50e2e) (w 0x102420789df19e6 0xc1e4058009082a 0x1d6435a82a1197d 0x153447683070632)) (q (w 0x11d42ca858b0332 0x219c43f88370c1a 0x13d438b86b910fa 0x86c3a188151016) (w 0xb5c57380911026 0x102420789df19e6 0x2c5a10dc009082a 0x5c07b821b1272)))) (q (q (q (w 0x1054204840f0702 0x31b441c40178012 0x241c28381002e 0x145468c8810802f) (w 0xe1416b8ae7002e 0x361a00bc0090702 0x15746c3421b8ac6 0x1b6c37184d885af)) (q (w 0xdde30889fa860f 0xe1a1c2c0fb097d 0x13ac6c381111666 0x2062263c6fd0de2) (w 0xa22266c06300da 0x12fa144c5d3109e 0xbb4267cdb3120e 0x36cc1d483a28c07))) (q (q (w 0x184639e86f318da 0x18ec097898f18d9 0x12440f581e90c22 0x25fa308c973156e) (w 0xc7c193851b0a46 0x17e02f8b068a47 0x280a15ac3c30569 0xdc6ef46118c22)) (q (w 0x31422980bc8c97 0x2ab44ac464d8376 0x9ac0fc46db85aa 0x8ac39d8375181e) (w 0x1b7639f81c30c62 0x363409488570249 0x3ec014812a8eab 0x1b723acc1ad0eaa)))))) (q (q (q (q (q (w 0x153448746dd85aa 0x12b40cc89c10fb7 0x1fee4d884cf0256 0x8fc120826b1425) (w 0x1fec07d811b03f2 0x27a431d86310456 0x1cfc082890110a2 0x280a08dc9d113fe)) (q (w 0x9ac51647fb8e7e 0x8ac0fc823f0482 0x49c07d87fb0c62 0x1b6c36e82d50236) (w 0x1b6c5018d271406 0x42c27889428237 0x2aa4546819f08ee 0x1cf435288c11362))) (q (q (w 0x46c116807300ee 0x274442889e91202 0x46e50186db0dba 0x13c41d5851516f9) (w 0x2aa423b84bd0712 0x12c40768d230332 0x1d5439e88c11362 0x8b40398077102a)) (q (w 0x27a402a80630052 0xdc6c6422d90a2 0x295a3aac127097e 0x1d543fdc0fb1b1a) (w 0x2744116873d0de6 0x29b42ca47558dba 0x192c27885151152 0x6640828d8d1382)))) (q (q (q (w 0x4ac09384a7095a 0x26c423a87fb099e 0x1d5431b863b13fe 0x2744116885113d2) (w 0x1b6c501811b0dba 0x15242318bb28237 0x133e3728896845b 0x2ada08dc11b0c21)) (q (w 0x46c3f7861185f6 0x51631681448c77 0x318a308c6110235 0x12b425f80371302) (w 0x35143de464b8c22 0x20cc1be828b100a 0x13dc1118595170e 0x3452145c0551362))) (q (q (w 0x1f0c2db88070a86 0xa2c4ac80790c26 0x26c4460847709ee 0x4940cc81bf024e) (w 0x260425e85150712 0x184425684bf006e 0x192c4e8811b0c76 0x140422a8dea8517)) (q (w 0x1cc4256899b09da 0x1cc41e18bfa86fb 0x18ee55f811a8c23 0xdc2568dbd1a09) (w 0x18ec55b80371302 0xa2e08d82fb0516 0x25ca31dc52f13e1 0x46c14582fb18f6))))) (q (q (q (q (w 0x52e283814a8517 0x192e193865f0ec1 0x197e3828521130d 0x73a1fec22107f9) (w 0x3c408c40338066 0xea40f5812518ca 0x1d6417d8973156e 0xa2c08d83fd0386)) (q (w 0x14840ce858e83d7 0x46c0f58abe8517 0x7ae0d0865e8237 0x1e9444784cf05bd) (w 0x1c346678849108a 0x1a9c53043fd8cae 0x13c456089c0899f 0xe641c244cf899e))) (q (q (w 0x18e403b8aec8cbf 0x280c27b89b10f3a 0x24e2267c11b099e 0x9cc50246dd81ee) (w 0x31823aacb0113a2 0x34ac630475980c6 0x70c094812501da 0x22743bf479d84e6)) (q (w 0x19f44298c4f1046 0x276c4fe83ab1b12 0x2a046378d27135e 0x23fc3f4835118c2) (w 0x1e744f381050226 0x2b0439d89bf0e52 0x16143aa871f1602 0x9cc07d80ed1026)))) (q (q (q (w 0x12f4015899c8eab 0x14cc36e8c650256 0x262468241b98372 0x1d5425f8d8507ea) (w 0x70c39d8c0f0de6 0x18b436743f58e7e 0x12b454846dd8cd2 0x3b403288388eab)) (q (w 0x10442a0477f804e 0x53c3af479d880e 0x163c254874509fe 0x13fe2908beb101e) (w 0x1ef61d6810d1641 0x20a3e1c3190fc5 0x1f0c0ae876504be 0x25cc3db87ab026e))) (q (q (w 0x152c2c3840511d2 0x1e543de85450a9a 0x22043df81eb115a 0x14843fb88751436) (w 0x118c27f847512da 0x21dc50f887f106e 0x25c438b873515e6 0x25a427884c50bde)) (q (w 0x4dc0af408392b6 0x101400f801d0f6e 0x761c68b5b0b66 0x15244c68d9f12cd) (w 0x1a9c4ad858b0a86 0x7e3a0852109e2 0x25a44ad801d0105 0x584064815c803b)))))))) (q (q (q (q (q (q (q (w 0x20c2c388648107 0x62788001084a 0x1eac0008d830039 0x25b400f8463080a) (w 0x1d1433086630cae 0x1fdc3af87650dc2 0x286c57d8b6d106e 0x21fc3df8841143e)) (q (w 0x1cd4440887710ea 0x306c59481eb12e6 0x1c2c4b4895b0e2e 0x148427883cf12ca) (w 0x762a58d0a8003 0x2a00fc6a512c1 0x257a041cb65076e 0x10ac5f040c999a2))) (q (q (w 0x259a09bc501089e 0x2a7c25e415d9866 0x2f820afc5150a42 0x1f340bc41618a4e) (w 0x29045144179930a 0xdcc18c83450eba 0x195c0bc82a106ea 0x2f820bcc7430e16)) (q (w 0x3182212c48f090a 0xa544b6448f80da 0x28345208bbe852b 0x1cac6bb44ff8e86) (w 0x198658089728b0f 0x2f823cacbf70f11 0x56418647ab8a5e 0x1d0c50681551132)))) (q (q (q (w 0x5e43948966861b 0x25942c28ae90e76 0x6e2394c661127a 0x1ca414a41b981ee) (w 0x44441c429587ea 0x6fc4564729822e 0x24fc23d895f178e 0x19f410b8aaf10d2)) (q (w 0x2c044b9854b0e86 0x1c8414a89630cae 0x30344b385ed12c2 0x5b40ed84228f6f) (w 0x22745f4850f0da6 0xd3c1a4843d1186 0x37b441f8861189e 0x33f42d18883161a))) (q (q (w 0x7f42a58965119e 0x18bc4b68983197a 0x1bbc37989610bd6 0x1cec560873f153a) (w 0x2c044b9896912b6 0x25c41398963127e 0x2a044af8a7512ce 0x349c4b641db92be)) (q (w 0x25cc428896705ca 0x9ce0ed84f11602 0x239c4b682e502b9 0x76c2788b0112e6) (w 0x25b4172896682bb 0x4040ae8c3303ea 0xf3c580897304e6 0x2ff44b881db09e2))))) (q (q (q (q (w 0x14d44f88be082bb 0x2f820b1c1630dd2 0x37220edc483091a 0x76a0aec97102ba) (w 0x7d62ce85a10aba 0x149c0fa86e90f55 0xacc0fc427383ea 0xffc11b8235072e)) (q (w 0x330c41c804f009a 0x1dc5748ce50252 0x143e2c284f512be 0x11ac32d84790765) (w 0x1acc35788ad0606 0x242415082bb1532 0x152c5fe446b92d2 0x11e64b7829512c6))) (q (q (w 0x259200fc2e5003d 0x287c51f8bbf0eea 0x259a29ac831105e 0x2aba00fc01f14e6) (w 0x18c44b389650cae 0x11e400f85eb0c4a 0x25b423a815d0e86 0x25bc14a89631a4e)) (q (w 0x7c2788bfc803f 0x19844b7829512c6 0x2274505401f92de 0x30146a58c4f05e2) (w 0x7f439f862912ca 0x57449f8bf512ce 0xa544b184f10a96 0x25cc56089610e3a)))) (q (q (q (w 0x30344b344799602 0x13c423c896d05ca 0x2c044b98ac112c2 0x25bc00f829512c6) (w 0x194076880a803f 0x295c14acbe5024a 0x85a172c95f0356 0x15440ee89670e36)) (q (w 0x18140ae82e511d2 0x32cc4b28a9d12da 0x14545fc41dd92be 0x1ca4474855109fe) (w 0x2a3c49f4217822a 0x1cac4b2821703ba 0x2a744b6815d1966 0x14d42c841dd92be))) (q (q (w 0x232c456852108f6 0x1d0c0cc81b7037e 0xa5409442e582ba 0x1d0c29a429592be) (w 0x28c4628447982ba 0x67c0d088e91196 0x23a229ac47b0b22 0x2a7c07d819d18a2)) (q (w 0x13c0238cac8c0b 0x3ec2c8880b08c2 0x330c095860501ee 0x11e429a88ad0f3e) (w 0x152c38e82e5052a 0x2a744b681dd12c2 0x1edc4b2429592be 0x14542908a9f15a6)))))) (q (q (q (q (q (w 0x2a744b681dd052a 0x336a0eec15d12be 0x7744b142958bda 0x25bc00f895f1262) (w 0x162a00fc96f0cc2 0x236c3af41dd96ae 0xc6419682770eca 0x6dc5cf8d9a85cb)) (q (w 0xd241a7832888f3 0x14d60ce88ca8653 0x18961588ae51a0d 0x48a314c4f703d5) (w 0x1fe45f04661953e 0x13ac28587028da7 0x1c0a068c0cd01a2 0x12fc282837d01aa))) (q (q (w 0x1cc425680d1097a 0x1cc415a40d18b4e 0x37ac33489c8856b 0x20e406882b517c2) (w 0x24fc4b68be71bc6 0x15f4309860d0b4e 0x3462f5890912be 0x33441de813707f1)) (q (w 0x19c62a84e8856b 0xfe41ff813700e2 0x172c360823880cf 0x2f84457841503da) (w 0x2bf4484848b07da 0x1fbc06d8067077e 0x17f449f8e01072e 0x36c15a89671322)))) (q (q (q (w 0x19e2f580d1072e 0x1ca2038c0771a05 0x1c409b80d197f2 0x354c6e98cd11512) (w 0x12b40338c1b1316 0xf1c39484ec80cf 0x28e2038c7311072 0x305c1e542b5921a)) (q (w 0x2ba4092437d99ce 0x142e31488ac89d7 0x19a64af860d12d9 0x1c0d68c510249) (w 0xfb440441ad81da 0x34003899b09d2 0x50409c8540800f 0x17441c8c510322))) (q (q (w 0x4dc05a80690172 0x1ca400340b58856 0x1c1430985b912c2 0x20e4474801f09ee) (w 0x1a402e80b5127e 0x1454230890900e6 0x25c44b1895f026e 0x2d629f88ca800f)) (q (w 0x197a05cc41711d1 0x4dc2748729095a 0x1ca21f6c44d0bde 0x13dc2748963048e) (w 0x1cc464544178bde 0x1b062f5857d1836 0x1184131819d0169 0x1b044af84170a2a))))) (q (q (q (q (w 0x1144298896307da 0x13a438c811511d2 0x2d62f78137089a 0x2a6c1d084ad0709) (w 0x4dc2748729016a 0x2d66f6844d0bde 0xe164b587df0791 0xf2624d857d1836)) (q (w 0x2f840ed847d0cd1 0x6521f6c42b0a4e 0x23a409c81a506a6 0x25cc1048b671072) (w 0x114c4b584a51716 0x2f842a08451089a 0x10ac09b851508c2 0x258c27980b512e2))) (q (q (w 0x19ac033896107da 0x378c2d3860d12da 0x15f44af8613127e 0x23a220bc5eb1836) (w 0xc641a2835105de 0x287c51f875f0ef2 0x152c2c58831105e 0xf2424e89730e86)) (q (w 0x184c49f84170822 0x10ac28a846112be 0x2d44b887170e0a 0x25841f6896309e6) (w 0x169c4fc42ef80ce 0xf262f5898b072e 0x12fc62580ed1579 0x12bc208890900ee)))) (q (q (q (w 0x1cb45b38972882f 0x354087870311d2 0x105c25c8ce11b7a 0x12bc15e80770472) (w 0x258c27985150a0a 0x177458f81f881ab 0xfcc15e8b230472 0x17d445380d50732)) (q (w 0xfb417783c9092e 0x25c42f5806712c2 0x105c230842b016a 0x125c2f585f5114e) (w 0x2d4177842b0792 0x324449f40d587da 0x35639980d50bbb 0x105c0eb80511895))) (q (q (w 0x24fc1cb841100ee 0x354c4c884970bfa 0xfb421580d512ce 0xf244c840d585de) (w 0xbbc06a8be108fe 0x314206ac0b50856 0x1e440cb86f91492 0x152c4b9872d06b6)) (q (w 0x21fc41b80f70b16 0x16e439a819911d2 0x258c2a084f304c6 0x2f84228845308fa) (w 0x1c14215851508c2 0x1c5c06a80b512e2 0xbbe09b8cd112c2 0x18143568d6319dd))))))) (q (q (q (q (q (q (w 0xd6c3c881930cf6 0x162c2a589730e5a 0x21fc43e883710ce 0x16e439a819911d2) (w 0x141c4b184f304c6 0xbbc25785270a0a 0x118466889610e2e 0x35438281370a2a)) (q (w 0x2592177c0b512e2 0xbbc4b643c98b96 0x12b4308816085df 0x586215816087db) (w 0x1d1c15182a51209 0x2f0435a86e10e8a 0x21dc50f88410cae 0x103a152c87d10ce))) (q (q (w 0x308c47481ad1bc6 0x824398897312c2 0x186c25285df15c2 0x28fc15289650b4e) (w 0x24244b4895b10ea 0x1134228843d08c2 0x1cd20d6c485115a 0x58463081ad0e32)) (q (w 0x25b406a87050a2a 0xbbc4af80b512e2 0x1c5c6bb896082c3 0x31440c841ad8e22) (w 0x105e0da808502d2 0x2ee420b8b0b0179 0x104c47489730e5a 0x145423089090b72)))) (q (q (q (w 0x114c228896312be 0x1e7425181b5000e 0x6b439a887f106e 0xbbc0b08d170936) (w 0x25b406a81370856 0x1e05a89710e0a 0x25840d6c7311aed 0x4dc0b08d17000e)) (q (w 0x258a003c2ef0856 0x13d427b896107da 0x10ac177895f000e 0x58629381da800f) (w 0x367c4b942ef800e 0x99408a88e916ce 0xfb639885150a0a 0xfb45f0844d1aed))) (q (q (w 0x1c215813708c2 0x2d44b882ef12c6 0x14146cf43ed8e62 0x105c2208540882f) (w 0x162c2a589730e5a 0x1cd4474887f106e 0xfb44b087170b72 0x4dc28a84611212)) (q (w 0x1c06a87050856 0x2d44b882ef12c6 0x13dc0648960800f 0xbbc4b1800709e6) (w 0x85c4b24007826e 0x13a44b689730fde 0x20c23f8cb901ee 0x4dc4848be10a82))))) (q (q (q (q (w 0x12b42c289710856 0x1ca41f584e88193 0x1fbc26380fb13f2 0x85e2158137072e) (w 0x1ca407d81bf0255 0x195c5278973056a 0x128403a821712ca 0x10ac28a846112da)) (q (w 0x35405a89710e0a 0x1044256800712ce 0xbbe2a88ade842f 0x12fc07680fb0829) (w 0x12b448483bf07ce 0x1ca2064c0b50192 0x12b406484e90cbe 0x13cc27b896112be))) (q (q (w 0x303c39440c9826e 0x13d44b08d7709d2 0x2f84226847d12be 0x166421581370a4e) (w 0x2a0a064c0c912c6 0x195c4b28c610736 0x25cc3788a4f0caa 0x87c67384e70e52)) (q (w 0xfb64b689670e0a 0x195432b83c918c1 0x1ca40b38973149e 0x25b44b3870509ca) (w 0x7f40eb893e8793 0x195c376896d03f6 0x13ec32a85c312ca 0x21dc43a8a1f15f6)))) (q (q (q (w 0x9944b986f10e6a 0x105638a8705056a 0x22b44b1819f04c5 0x1c1423084970926) (w 0x4544748217082f 0xf9c1f58503082a 0x10ac1d289090106 0x259c38a80c9026e)) (q (w 0x25c428a80d5000e 0x23a420b83c9016a 0x14142818415022a 0x113404183e707d6) (w 0x14542308909074a 0x2d44b8842b026e 0x1c4b3871501aa 0x140c1f642178192))) (q (q (w 0x10ac230847d17c2 0x13a408a88e9082e 0x1c540648137042e 0x25c406a800712ce) (w 0x2f821e4c515016a 0x25cc4568ce70902 0x258c1318b67033e 0x13a408a88e90792)) (q (w 0x4dc28a8461042e 0x2d44b887050856 0x1c4b3871501aa 0x2740c842178192) (w 0x4542748809009e 0x4dc465819d11d2 0x14b40cc8217000e 0x10ac2438be10a0e)))))) (q (q (q (q (q (w 0x1c4b3871504c6 0x2d44b8870501aa 0x646064851508c2 0x12740cf844d0171) (w 0x16141318191115a 0x10ac09b851508c2 0x35405a89710e0a 0x32400389670e2a)) (q (w 0x16641394191842e 0x28620c8c19112c6 0xd141b842739456 0x260c51483190d66) (w 0x114413989731652 0x16642938be10ee2 0x10ac09b851508c2 0x219c43a8a3f01aa))) (q (q (w 0x6444b686b910fa 0x1c5410b895f0192 0x2d44b8800712ce 0x28a412e832886e3) (w 0x28644b98b29149e 0x345c3ce814d095a 0x11844b483710936 0x354382842b0a2a)) (q (w 0x25b435c8875147e 0x85c4af80c90322 0x25c400389670e2a 0x28c42514191816a) (w 0x6644848c5116e2 0x65c0ca813b11d2 0x66447482e506b6 0x98c2dc843d08a6)))) (q (q (q (w 0x14cc296896317c2 0x1454230890912b6 0x6444b0842b026e 0x1cd443b8a1f0d4e) (w 0x25c438280c901aa 0x1c4b38715016a 0x22a43e78bf0842f 0x23a402c810b127e)) (q (w 0x257c4bb835b07c6 0x109423e8cb5115a 0x24242cc852717c2 0x2584215851508c2) (w 0x2db443a8a1b0322 0x32406a873510fe 0x1c5405a89710e0a 0x292202cc00712ce))) (q (q (w 0xd6c0c98c510c0a 0x140c24d819911d2 0x1e7413185b90a0e 0x85c02c89630a82) (w 0x10ac09b851508c2 0x1c4b387150e0a 0x3540c889610192 0x16605a89710d4e)) (q (w 0xd6c3c686bb06e5 0x98c2dc819911d2 0x1644b6816112c6 0x1c1409b851508c2) (w 0x259c38a80b512e2 0x6444b080c9000e 0xa8c2ab405981aa 0x22b45f4865d0d66))))) (q (q (q (q (w 0x10944b689830fee 0x14cc29381611196 0x13ec12e840d12c6 0x287c51f883710ce) (w 0x21dc43a887f10fa 0x25cc3a18b290e6a 0x3240c8896100b2 0x35400389670e2a)) (q (w 0x256c05a89710e0a 0x1e28a846112d2 0x11341394059803e 0x138c2e840b588a2) (w 0x150c2a880b88193 0x35631384008173 0x24fa09bc47b1659 0x24840fd82a1046e))) (q (q (w 0x25b44c18b0d1606 0x7e20b0c96708c2 0x342411c84db163a 0x584648893f057a) (w 0x2f842b888e906a2 0xe4c1f983f11072 0x12ec4b9896f01da 0x113c397872b097a)) (q (w 0x2a2427484ed0a86 0x36c5fc80d112ca 0x8c2068c4ad00b2 0x16cc2f381d908d6) (w 0x804420884f10ce 0x226c44e81fb03fe 0x260c5eb8b0d1132 0x10041c4863912da)))) (q (q (q (w 0x131403b80d107f6 0x259c2d18a9b00ce 0x6fc062416192ca 0x145412784bb0152) (w 0x164c2c7892708c2 0x67415f8073190a 0x34dc465896d115a 0x2f5c437807d0a8e)) (q (w 0x25c451f88370626 0x1cd462d887510fe 0x13840b0895f09ee 0x1c4c03384ad12b6) (w 0x2a654d835112ce 0x2a220c8c6390bb9 0x15dc5f042018e52 0x260c4b942178ae2))) (q (q (w 0x17bc02c80da84bb 0x9ce3ab815d12de 0xb963978dad08b5 0x1fbc1cb877f07f5) (w 0x5744b785ef076e 0x36a139c2730eae 0x5744b785ef1bda 0x1ee206dc2730eae)) (q (w 0x12b42f7427380de 0xca63ab815d12de 0x5744b782430bdd 0x85c27443718eae) (w 0x3540b043c9822a 0xd4417e893f00ee 0x2e406883c911d2 0x20c1b8896301b6))))))))) (q (q (q (q (q (q (q (q (w 0x2f8465c89731212 0x5744b783290bde 0x1d3c66b40d58eae 0x35635380db01aa) (w 0x352194c5350b1d 0x5744b785ef030a 0x3b441c40d58eae 0xdc65fc8ad1030b)) (q (w 0x2d321f3c40712f9 0xdc42f743eb8e5e 0xdc63ab815d12de 0x17bc1df83b71bda) (w 0xfb63ab815d12de 0xfc66488161127d 0x3441b881911841 0x3544b685ef1bda))) (q (q (w 0x1d5c0ae896f07da 0x1ca40c88d3086e3 0xdc423f83ed09d2 0x25bc2f780d512da) (w 0xfc20c8c75702ba 0x36c1a8854307da 0x15dc474857512e6 0x25bc2f783710322)) (q (w 0x2c9a06dc75702ba 0x36c398861f01fe 0xf3c2f784c51212 0x11fc3ab815d12de) (w 0x35606a896d06e2 0x36e34b857507d5 0x25bc2f784ad01a9 0x24ea06ac75702ba)))) (q (q (q (w 0x287c51f875b198e 0x2ca443b8875060a 0x1c4c3a1873518b6 0x5765748c1e81ff) (w 0x22b42a8847b1605 0xaec474834512da 0xdbc4b982a1057a 0xcb45bb8d9b06fe)) (q (w 0x2520c8c01f1212 0x150c6ad409584e2 0xc160338ba90e6a 0x16c39780a912e5) (w 0x16e06884950a86 0x1254633872f04b9 0x2a6c2e984ad0a52 0x2bec57987350daa))) (q (q (w 0x1440fd882f1066 0x3542be8967009a 0x34dc2a185388153 0x354572895f0152) (w 0x18a2054c01f1212 0xc1412ec95f0afa 0x2a44b887050a42 0x81460f81bf115a)) (q (w 0x7c38c80490412 0x2642024c15d033a 0xbdc39a83451592 0x2da45bd8af30632) (w 0x1bac371883b1066 0x1c142908d950b1e 0x17bc2a6810b12e2 0x7ec0ce804912c2))))) (q (q (q (q (w 0x57400f87190412 0x1340318a568093 0x14e4256805a8153 0x13cc27b896112be) (w 0x7c05488e90092 0x574028820900c6 0x232c0db81908093 0x8244b3815d0092)) (q (w 0x18c1a54049840a 0x8da02dc8cb036e 0x186c5f340a99222 0x17d44af415d8b4e) (w 0x25b44c8860d0323 0x17ac11b80a9057a 0x1240318005003e 0x25c40f58190860b))) (q (q (w 0x25842f7871709e6 0x2a415d815d115a 0x18c002801f046e 0x25c20aec05b0092) (w 0x25842f7871703d6 0x12b4038419189ee 0x31620f5c005001a 0x148415d88770762)) (q (w 0x25c445683110cae 0x25842f781910e2e 0x25944af84f703d6 0x25b40ae861b0c4e) (w 0x124031801f0476 0xdd20aec30500b6 0x25c44b080010632 0xa000c01f0bde)))) (q (q (q (w 0x4316896d08ea 0x64445682bb046e 0x16c0248063042a 0x2db443a8afb1436) (w 0xc14382873510fe 0x25c40ae89670e2a 0x7c4b084f30bde 0x18146a388e88003)) (q (w 0x257c5e3812918a2 0x1cd443f88370002 0x13cc4b887050a42 0x18c00289610bde) (w 0x259c38a830500b6 0xed2000c01f02ba 0x1d142ac897f17de 0x135c26c865d0dc2))) (q (q (w 0x192c43c87610ebe 0x286c43b8a1f0fee 0x1c5c39a887515f6 0x33142ce415d8e0a) (w 0x57428a81eb8b42 0x2b644b98bf10632 0xec484896912b6 0x4142f7897112c2)) (q (w 0x258c0948c5111d2 0xc1402d8d610002 0x2c8c4b68005003e 0x576031804912be) (w 0x7ac4b9855b0619 0x156c27f423b8a2a 0x7ac0038c80861b 0x259411d830d12e6)))))) (q (q (q (q (q (w 0x25b40ae850f0c66 0x25c4024895f1646 0x23a402789610bde 0x44b1812918a2) (w 0x18c00f805b1ac2 0x1642ce4007800a 0x1b4c4b2415d8b3e 0x135c37184a7112e)) (q (w 0x21dc43a8a1f1436 0x15a431d896d0d72 0x5742a1855f118e 0x2b644b98bf10632) (w 0x3144474800709ea 0x25c44b18129020a 0x25842f780010e2e 0x7c48483051ac2))) (q (q (w 0x25b2000c063000a 0x1484591826308f6 0x6444b8895f0e0a 0x131438b84f30bde) (w 0x37ac0d34007803e 0x15d42b78ded0976 0x25c451c874d095a 0x13b403883bf04ba)) (q (w 0x45c39784ad0e32 0x16c002800d003e 0x40df88ad15d2 0x183450a895e8323) (w 0x2a415e896d1322 0x258400385eb046e 0x18c002801f0322 0x2ba40cc805b0092)))) (q (q (q (w 0x64600081bf115a 0x289469c86a912d9 0x1c142908743057a 0x17bc2f58971046e) (w 0x1c4c26284f3000e 0xd445814007803e 0x69e00f82370542 0x257c1df863302c1)) (q (w 0x69c1a8856d09ee 0x259c00f847b0cfa 0x3400284ad00e2 0x23a42a8800712c2) (w 0x22b40c889730356 0x40cc8ae9037e 0x1c6031804900b6 0x13dc69b8a9b0d6d))) (q (q (w 0x326c118895f03ce 0x1c44b682bd1646 0x1544003896100ce 0x7c0c889730e26) (w 0x16c0248063000a 0x6fc4568ae90332 0x600081ab11d2 0x36d2003c72f1689)) (q (w 0xd441f84049878e 0x25cc4b7821711d2 0x1cac2a183970726 0x13b427483fb0e5e) (w 0x194100811701a2 0x257c2568005077e 0x1c603b85dc80b7 0x161441c80ed09d5))))) (q (q (q (q (w 0x58607d8bf281a3 0x1ca2068c4ad01a2 0x30a2068c0d1091e 0x1d64068419181f6) (w 0x4740158bcc81a3 0x14f4194411d8e52 0x25cc51c82b50a86 0x21fc51f8837143a)) (q (w 0x12b4382873510ea 0x69e28a871900ce 0x20cc51f8af302d5 0x15441a8858f105e) (w 0x232c15a819d12e6 0x69c4b883130a76 0x145438c8067095a 0x69e0768db082d7))) (q (q (w 0x5842bb85b71072 0x47447484ad1bda 0xe24687883883d7 0x16dc1d283e102c2) (w 0x15425682170792 0x62c15c80c08403 0x1aac06e896d027e 0x3b449d858b114a)) (q (w 0x1a45e988390a86 0x18a445681ab00ba 0x101c29e84391196 0x2db441b84fb0402) (w 0x21d443f8a1f147e 0xf3c27b873510ee 0x145403384ad1212 0x47453c88e900b2)))) (q (q (q (w 0x7ac4b88705098a 0x1c6038895e80b3 0x30638c873300b2 0x3040b584f700e1) (w 0x2b44038c733023a 0x1bc060c83901da 0x12ea02dc95f00b6 0x67c038813f99ea)) (q (w 0x16dc456854308ee 0x19c02a84ad00ba 0x302038c05b09ee 0x1c6256807102c2) (w 0x1c603880d112c5 0x2e423b81a1027d 0x20e45a38045115a 0x6445688a9f01da))) (q (q (w 0x258c02d84f700b2 0x23a453c871301a2 0x12b4262806700e2 0xfa44a4405980aa) (w 0x2b445e68db30a02 0x3734022883901da 0x1cac346816109da 0x474256805912de)) (q (w 0x16e0db812a80b3 0x1c602c872901f6 0x4ac0df850b15d1 0x1c6407d80711196) (w 0x164394801f00ce 0x6fc16080c480e3 0x36c2a889728173 0x11d441b896d0b1e))))))) (q (q (q (q (q (q (w 0x2a6c39a826310fe 0x37b41d084f7033a 0x355c25f89630a2a 0x25c418982471196) (w 0x1ca407d84ad00e2 0x1c64033811511d2 0xe645e64067803e 0x1ca407d806712be)) (q (w 0x3ec000883880cf 0x324410e8127127e 0x7c399806700b2 0x7e399801e80b3) (w 0x16a434680cd0705 0x1c1427c40678b0e 0x2c2c1968b8480e3 0x1d4c0b340c1855e))) (q (q (w 0x2dd414d8b4c819b 0x2b42068c74d0f16 0x4762568d5700ce 0x190209fc5270f55) (w 0x59e3a185210e1a 0x247a0b5c30f0519 0x295a0c5c841143e 0xfbc60e41eb822a)) (q (w 0xa0a100cdcd09da 0x5c40b42178b9a 0x7cc1cf85c88477 0x9766f585c2848f) (w 0x22c44aa83771359 0x3b407d840e8507 0x3b407d8ae6851b 0xe4c2458402855f)))) (q (q (q (w 0x25b448d8970856b 0xb3c00b430592ca 0xc3617681f305ce 0x34ea188c3cb09d9) (w 0x222a189c94b050a 0x652194c5270a5e 0x186c6f1434b8276 0x3662cb80d886e3)) (q (w 0x3ca1bbc2411725 0x1c9443241b5836a 0xe7e31985f48727 0x1d421d8c1c311c9) (w 0x1c7c03e435386a6 0xb5e25982d680fb 0x19fa05ac5750169 0x17dc18a43b58e42))) (q (q (w 0xf1e324868a862b 0x166a00dc39f0035 0xe9c11643c98832 0x3060dd80c0845b) (w 0x9121e5c37b1251 0x66c03f4245847e 0xdee1bd83da80ff 0x482001c7210005)) (q (w 0x1d4c5f1412199a6 0xf86005823a87b7 0x15b21f4c5211485 0x16c21f5c55106a2) (w 0x5544e9425184a2 0xfbe3a18bbe87db 0xa143558443078d 0x316c49d858b124e))))) (q (q (q (q (w 0x44408b882c850b 0xfce07c82ec87e3 0x26e2077c0ef1899 0x1d463944158842) (w 0x10662b08994882f 0x10862578527186d 0x361403b8b531a55 0xbf44ab44258442)) (q (w 0x12445004441884a 0x297a212c4250882 0x1092220c4af0a4e 0xa46d7442581fa) (w 0x1f4a221c0fd02c2 0x152c26b43cb8796 0x4aa235c6d70da2 0x18e4630448781ee))) (q (q (w 0x2ca40a780fe891f 0x2bcc28b87490b1e 0x152c279887f106e 0x53e02c896081ff) (w 0x2dfc359449589e6 0x219c43f88370b16 0x1c5439a449790fa 0xc12251c9671322)) (q (w 0x359456986e70712 0x145c4658a9f007a 0x1c5c4b485150a42 0x119c237849512e2) (w 0xc164b6847512be 0x1d6c37187450079 0x11d42378467060a 0x1c1438b89690d6a)))) (q (q (q (w 0x21dc50f897112da 0x21f443388751436 0x2e9c0ae403d892a 0x2ba40ae43058c76) (w 0x7c64844b392c6 0x13660df8b2e898f 0x337a030c3c100c1 0x1b8c3d144db874e)) (q (w 0x131e263893e89cb 0xa7a275c70b1a91 0x296c25144ed8d3e 0x25bc38284950c3a) (w 0x1d6a27bc983003e 0x107e28e858b083e 0x10de6de84370309 0x170c2e481ed0c85))) (q (q (w 0x22b42a88d3689f3 0x12540d581bf11d2 0x1a3a281c01f12de 0x1fd442e83910756) (w 0x15242a28beb0faa 0xce0198c508a0b 0x1dc0d58a570472 0x131c51f8a1d11d2)) (q (w 0x142e4b180d512e2 0xbda019c1ab0065 0x226c5bd881f0dbe 0x23a450e83511142) (w 0x8e40fd81050066 0x2c2403b81d7086e 0x25c424a8719057a 0x152c00f896f01aa)))))) (q (q (q (q (q (w 0x18e44b1805912c2 0xe6456b4033898e 0x75c11c8d750426 0x1dc31c82bd0002) (w 0x16426380330a1f 0x262c32b803c8067 0x142c1cf82a112ca 0x17344b6854b10ea)) (q (w 0x25c401984f70c4e 0x258c00f896f01aa 0xf6263805912c2 0x1cd4285c39f1315) (w 0x258401984f7007a 0x131c24a871900b2 0x3544b8870512c6 0x1c2019c01f12de))) (q (q (w 0x107c327816d10d6 0x287c223883710ce 0x21f407f8349069e 0x316c43b887510fe) (w 0x25b433484750d72 0x125438c895b12d2 0x1d0c382854b12be 0xb0a01ec01f12de)) (q (w 0x1484330407185ea 0x1542c9840d0332 0x13540828b6d09b6 0x1a9c0388b41074e) (w 0x287c20f80ff007a 0x1d0c43f883710ee 0x316c1a78a3f0c3a 0xcc4af896912b6)))) (q (q (q (w 0x1c6439a88751436 0x152c2f789710e0a 0x258c24a805912c2 0x2d04231801f12de) (w 0x20dc20f861d00e2 0x3fc1a78a1f147e 0x316c43b887510fe 0x1c644ad89690e6a)) (q (w 0x1c142a5895f092a 0x25c401e86a70e86 0x258400f896f0bde 0x1c64b1803300b2) (w 0x35640f82f109a9 0x2d043648517169d 0x223444d861d0cf6 0x1c142a5834f01aa))) (q (q (w 0x140a161c6a70e86 0x4140768123106e 0x17c03984d51072 0x252c44d889f103e) (w 0x118c1eb88ad0586 0x25a4230847708da 0xaf42a5849512b6 0xdc42fd85eb007a)) (q (w 0x25842f789711836 0x131c4af896300b2 0x7c4b780710afa 0x3b4626405f8066) (w 0x420688390a2a 0x12544a5889f106e 0x131c2be83710a96 0x17bc4b880711836))))) (q (q (q (q (w 0x1644b0801f12de 0xb0e02f89630066 0x1ebc3cd80e70045 0x1014290825b04be) (w 0x1d7c3ae816d0f5a 0x28fc50f8837083e 0x256c4b48899113e 0x7c4b78705092a)) (q (w 0x199451140238e86 0x18745a083c70a3a 0x12544ad89690046 0x7c4b787050a96) (w 0x8e1a783490e86 0x145c25486bf0b15 0xc6441c80c70046 0x125448485d90002))) (q (q (w 0xaf435387430a96 0x169c60383710bf6 0xf460d84c70afa 0x7c4b785ef12e2) (w 0xd44474805f12c6 0x25841d683a70586 0x1c41ec83d300b2 0xcb2011c03312be)) (q (w 0x10f415e85d9048a 0x145c2908b411196 0x226c206841f0c3a 0x8c06a888d1066) (w 0xb0c1a8834f11d2 0x17ec2d38c0700be 0x1c42f58c1b0afa 0x1c143a1803d0d4e)))) (q (q (q (w 0x25842f7854b12e2 0x2424019895f00b2 0x258c24a895b12d2 0x8e263801f12de) (w 0x131c251850b0cd1 0x21d438287190e6a 0x7c4b78963092a 0x11e414588ca8067)) (q (w 0xcc35382bd17b2 0x131c24a8909105e 0x17bc4b8802312e6 0x152400f896f098a) (w 0x2f6c4b3403392c6 0x10fc1d786e31446 0x232c26a84d70a42 0xaf45ec84790216))) (q (q (w 0x125438c89090d4e 0x25c4382802312e6 0x7c4b784c50bde 0xcc50d89630a92) (w 0xe7c334403d898e 0x2bcc4b287350946 0x1c642c58833129e 0x17bc4b88705098e)) (q (w 0x7c4b78495098a 0x258c4b684670a92 0x48c02a84da80bf 0x135443f810516da) (w 0x257c33483a70d72 0x232c54f81b7178e 0xf44b6805f0a42 0x25c426384950e32)))))))) (q (q (q (q (q (w 0x7c4b784c50bde 0xcc50d89630a92 0x131c4848b768067 0x1484465802312e6) (w 0x13142f7897112c6 0x289201ec01f12de 0x21c4371896717b6 0x42c2a68d95033a)) (q (w 0xaf45bb8bd91196 0x131c24a87191212 0x25c4382802312e6 0x7c4b784c50bde) (w 0x17e353803d12c6 0x8c4b98bd9098d 0x25ec28740718d4e 0x6743718a250caa))) (q (q (w 0xaf45bb88cb1b2a 0x131c24a87191212 0x25c4382802312e6 0x7c4b784c50bde) (w 0x42c02f895f007a 0x17e4b180710a9a 0x48c038c0ed1b51 0x162c26883e300aa)) (q (w 0x12544af866908ea 0x2db44b6801f12de 0x6ac21b8105106e 0x258c082810b11d2) (w 0x131c000805f007a 0x421b40c790fe 0x3ec5e340d5898e 0x131c0d580d518a2)))) (q (q (q (w 0x31445ce883881ab 0x1a0420a850481cf 0x25dc48b827f060e 0x232c073837112ce) (w 0x25a415281a112ca 0x131c000803312b6 0x98c0cc80c7079e 0x21dc50f860d0e0a)) (q (w 0x150c5b688751436 0x162c2a688e906b6 0x1c6435c887f106e 0xf426285ef12e2) (w 0x125402f896d08ea 0x25cc4b1801f12de 0x9ec17b40e78046 0x1d0446d849704f2))) (q (q (w 0x1cb43af87610dca 0xc1bf89670632 0x1534474835b01ce 0x2db441b88670b16) (w 0x2dec50f8a1b15f6 0x21d443f887d018e 0x1ae4306888110ee 0x1c644ad890908ea)) (q (w 0x1c140118973092a 0x25bc26285ef12e2 0xf40198963003e 0x131c10a805f12da) (w 0x153406a88e88007 0x8e001895f12c6 0xce00180d512bd 0x7c4b7850b098d))))) (q (q (w 0x31e001895f00be 0x1b8c4b28a1f1781 0x1cd4323839f10ee 0xcc474810b018e) (w 0x131c24a87190046 0x13142f789710e0a 0xf44b1801f12de 0xc4af805f12da)) (w 0x47 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,98967389003828),(1,1008905278416560180),(3,9408924967162288111778),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,9335097462319027396777),(14,2576175539736011340464121482543136),(15,16711581748),(17,1040454671305203764),(18,515044718533180521813973803150),(22,8117414157133615939717),(23,125355601207437),(26,117660965912709),(30,1008905278819328052),(31,1376296),(33,8412530547011919970436),(36,1040449725516660871),(37,963883583378350223),(43,126034243265919892595023877),(44,14429880372),(45,10537304200),(47,1085490667578908724),(48,8560329696077853892743),(51,9187478466033005797508),(56,98966046818356),(62,210015244501051),(63,386578382959305066761281567924922548912145),(64,1148557008704086178),(65,8043748802220925706402),(69,72845344589573134576918664),(72,16979533911),(74,918838238302544004),(75,389300641935207681905832873525591345864708),(77,389300641935232441916208542080267184160785),(79,4442283510990026350577335271522436),(80,345764107516461582118808967110381446242440),(82,609136323133382041685091147919),(83,8191286701821508419719),(84,70126110063686956488917124),(86,131401304367238),(87,1004398385019617423),(90,140202162659535),(91,67),(92,1085481869137510536),(96,66497450955877259135819916),(100,3991994022591623291395634858234270115495886892),(101,126033542186047456325828627),(102,77078097879507244292989134),(104,9408979023552426246306),(106,110512999489588),(108,1117015866312695895),(109,1148557009375387855),(112,160632552899383761503378287184471839129619),(116,5030582332148317028609694951989368),(119,14765236371),(120,125357748822163),(121,8117414157133615865989),(122,1026941673467609245),(127,513166913346809105450977067959686571679796),(128,1139536063473451095),(129,125906229543045),(141,17047003262),(142,1121518367771648162),(144,34897321296803696484846055595743661010020081106975),(151,2040019),(155,106389641527148872808505361),(158,66499000599473590939918484),(159,1013431426019131444),(162,1139543212245450921),(164,132506252288169),(165,995397782834733202),(167,12080300084),(170,314474553079768619037713752093),(174,1013431974029951028),(175,945824647734861876),(176,14093983877),(177,76473450434696949043298356),(178,1044931881915957383),(179,314474552489441284032781615133),(181,860284847150874779),(182,314468809833471633322033012780),(183,65894242622850079749456006),(188,5903530129466793451621),(194,810729855536627764),(196,544751350430150354575589302420),(197,126035128867289459990233148),(200,14765072517),(211,10671538323),(214,127008492937414),(216,139104395952301),(218,990895282651799685),(220,15100821661),(226,1843241),(227,76473782543651418662207648),(228,10805313564),(229,9408924972659309617328),(230,123709823770784),(231,92919471177861),(234,1335399),(235,132504641413286),(237,8892344073304956895284),(238,2535603292888472296343975930495036),(239,14056855885013754445856),(245,14429708424),(250,72846082657524704676675636),(251,1026915284316102788),(252,1026919682631049348),(256,74357535124984168784773257),(257,262474118076930293647676858374),(262,105014636109975),(263,126455515512999),(264,126455112851590),(265,126455515504774),(267,487305287043602413890328299680920874065986),(268,139654620700759),(269,9076811512392852299911),(270,14429610120),(271,1013430327111630998),(272,15033868457),(275,124826276857169123925016614),(278,29319698144468333557448726),(285,131951194325124),(286,1806001728584532012),(289,16980386007),(290,596757225156450586630701834409),(291,8707894651364148945029),(292,1026924081684324520),(293,6936696433977169444957),(294,102266259734690),(296,881448370804924729788666880045),(299,95668787273879),(300,711654512695975969),(302,8707908163813708087502),(304,130870204740245898366582796),(305,2454463750953809599533818548191264),(306,1108007568822427798),(307,16980263069),(310,108313439240333),(313,950370033166598281),(316,13577312602188096593959),(318,14093884494344268161071),(321,1117024662406365289),(322,19184980752107337382484484967273525982216063371765305554976812),(323,103367696007569365969592342),(324,19608344260406572436133050232445648910),(326,113810326331526),(327,9408979023553700995234),(329,11745419424),(330,107598678099293235598630980),(334,130302598054029),(340,32038674262801896899411984),(343,136349442162808),(346,1085495067304075400),(348,132503634845858),(357,4685995472758717956155),(361,102266662445202),(363,1108009218089869447),(369,1139534414541717664),(370,9408979014206107541666),(375,38388006895682650443612191),(377,1787976885251268612),(383,11275280437),(386,9408924968809206644788),(389,1013430876867518665),(390,8449455562004655816817),(392,609136020496080757307890385030),(393,115457101809206639326847023),(394,108203546837467422681391177),(404,1117016417478754424),(406,103915527094429),(408,139650795937950),(415,9408979020801566482594),(416,594282856124500891624589729940),(421,67102393593621030745907342),(425,1139513522008613011),(426,2393564522011669832017055712542742),(427,105014904504479),(430,77077212197062438848536726),(431,9408965512752537133215),(433,20771479613851007288923743741341335581),(435,1148555359906750654),(443,95117487751301),(444,14765711541),(445,3969998171224803875597914686913573309043097604),(446,631423777459952433327421112520),(448,887298196832829572),(449,896305396087570564),(450,77077913371533560258347208),(451,124804368744580),(455,262470492037476336092465086468),(456,6653432566578965880628686281580614),(457,1540282755513507859),(458,1044961022799651021),(465,1026932878649892996),(468,13490364585),(472,140202833797328),(473,2150148367250544283765036835766278),(474,108203030288100962368938063),(476,9408884439714182586569),(482,122060220784775),(484,557138912068617926376648736870),(485,3813588059840100948713984854722287600952066052),(486,1035945575865442438),(493,1148550411634614491),(494,10067443845),(496,8855419053362740609158),(498,245448422574926069058715598029328151317532899547348996),(499,1144037465621373086),(500,2576175539736011317931827882352669),(501,38387453493358240133808159),(502,38219929582680517006614235593694240797),(503,14020097521898996146268),(504,1008924524165496928),(505,103366241058949),(506,16711950460),(507,10738647187),(510,309519165776233357734404456468),(514,15053020595190753755202),(516,923326993851793540),(518,106390158035981836896362576),(519,932334193106534532),(521,106390158108042179981795401),(523,110513066606737),(524,123709756276895),(526,963880279541031001),(527,7708187196958725059795520710180941),(528,125909182669001),(529,3969690555134157295794631275832246199942234148),(530,16912916604),(531,1052281677784264068520481103889),(538,125357748953229),(539,7416401858482966413364),(541,9408771818932743168154),(544,15101288629),(545,12147826821),(547,124826276857160326758129737),(548,314474553264218049226603929629),(549,38387564200847579227545673),(557,1148557009710866622),(559,5172633493307947841262007134445718),(562,314470019275912684102266372134),(565,103367843577020005286076438),(569,1080973868241920017),(572,140199545028765),(579,10738704520),(583,132506789355721),(584,16711590056),(586,810714459890458676),(588,132506252460177),(593,931003453578095832842183049268),(594,1071984270166769830),(601,122057871065140),(602,136903627710633),(611,12080971828),(614,963863238788849750),(615,1144046804959764569),(618,12617996333166656798742),(620,13490110609),(625,279808000370424893023302664236),(626,15385147571205036466236),(628,122060220711062),(629,20771479603946580317182993916293070916),(630,77077544251975361669415054),(631,1013428127551529110),(636,5030631864259581138656470505128069),(637,14020097521899533074524),(639,38388006967745193223880735),(646,19275996696640531701773554442528407620),(648,16980254925),(657,309517049787010571166800003101),(658,307041169708493860410606764060),(660,138003139313814),(667,13490184327),(668,122060220457095),(681,103367843581520306378563606),(691,1040455223410442399),(694,314470019017617729175188652064),(702,8486403092796035375156),(705,1884323),(722,138554573168781),(725,131952066830448),(730,1062977070778040357),(731,122060220211335),(739,1112516666678870180),(746,2743306117881008802609010552901108872564424752),(747,1062975421308903557),(749,1032478869355459468289835941907),(752,7379584926581276164168),(753,1612349146651205673),(755,13208440776058035019846),(759,1139528365549494324),(761,314474553264290111771061764137),(767,125906229469331),(768,124826276771591933837950998),(769,8597128604234179584148),(771,111225344837124888237309997),(772,9150611998933997396054),(773,1376309),(776,1040455223410835663),(779,9298167939327006572677),(782,14093884498193632993367),(785,138003474841748),(786,1139543212245262498),(794,10738704534),(797,132506252320928),(802,279807395833728110513388732462),(805,14020088508101261893661),(806,7637744766371566289032),(807,309519165997544756919495245870),(808,13154877621),(809,87970997739655),(812,1035941177416278159),(815,14094508165),(820,8855337974270226407476),(822,616566985794377865346520776836),(823,8781690632659889864870),(824,38387896273771601955954735),(826,1080994217999302828),(827,1135039063399170220),(828,1135037413527748780),(839,13503584176538181550126),(842,140202430685341),(848,1335348),(849,131957436235919),(850,16712007895),(856,2535603289261842429467073706270749),(862,99516540919941),(865,14093884496543895789647),(866,106389641527148872808988745),(877,139649252048949),(878,8892362082205639770281),(879,12617996333166656643094),(884,1085491219684516000),(899,1044949476249731207),(900,9113547359708362563741),(923,12987232960764153921624),(924,106389641527148872540069905),(933,8892344052960837501087),(938,123709488210121),(944,1711436585126035516),(945,63143218449827566906698596972170543164),(951,1139548160517439645),(955,9408884439714182652111),(957,1720444884026638398),(958,1112514465776443560),(961,77078097816453000413569202),(966,140203706269886),(967,1148550408278655136),(969,9298167931629485654164),(970,631424986976148907162521043088),(971,12617900199),(972,1823994134176776196),(974,1135030266232430748),(976,1286294),(978,3547445),(979,720657309071818768),(980,1139515721770090655),(984,3252501),(985,3350805),(989,2892061),(991,3547421),(992,3383583),(995,3514655),(996,3547423),(997,9076843046387410583591),(1000,626473226597592412882832957588),(1002,14942340130748496445506),(1003,1819512527466643500),(1004,1842030525603495980),(1005,279805582297411222430007156758),(1006,3252537),(1010,119688342123810798424244268),(1013,3383607),(1017,314474553079782138636379930655),(1018,3252549),(1019,14020088509750529450013),(1020,8449622215535994978509),(1021,1144001726526849150),(1022,1022576860013924958494261960766),(1026,3449161),(1027,3481929),(1030,1026900988382969956),(1031,14610298737421724516418),(1034,1143994578694602878),(1036,963850593599782998),(1037,96768768606351),(1039,3449175),(1041,3514711),(1043,2474681780119004701627357191184404),(1044,1035908187637710950),(1045,9371954918371362455710),(1051,3514721),(1054,123708817088672),(1056,3416421),(1057,3449189),(1058,3481957),(1061,1085491220154278048),(1063,3449191),(1066,139104395944136),(1068,562167573919705870970982284226597272862724),(1069,14093884498193834369118),(1075,3481969),(1078,124826092412252981700476978),(1079,1720444884026662943),(1081,1031448572636463213),(1085,123709890871459),(1090,314470926191642825358326612016),(1092,1080950779504418839),(1093,1117012568181407864),(1098,1031423832416747653),(1099,14020088513050473963580),(1105,1040455223679312073),(1108,103366958002694580072947734),(1109,905331838540906661),(1111,15369576595),(1115,1139543211641258146),(1117,122060220711091),(1121,111225344864159682825822285),(1122,110513066672275),(1124,631425591254555267487008948396),(1126,124809335308436),(1127,9335178533160573698252),(1137,9187514494832574906515),(1141,517249969260299925194123394567616422330397),(1148,4685981958111478079561),(1153,14020097521897922011165),(1157,2150128559605231334346751075393563),(1159,279805582297442755326731616278),(1161,1044931332160127136),(1162,123709488152735),(1163,1022571721747150195846537592854),(1169,945889557857576023181557948438),(1171,314470321470415540720478142508),(1173,136354877857879),(1174,13577312604388730724423),(1177,13208364209366677250121),(1182,16711983329),(1189,14093884498192559169598),(1190,103366958029716727928528918),(1192,139103321890992),(1198,107598678058758090038738980),(1205,1148550411634647238),(1215,262470492037476332793191841836),(1227,1116972980930379829),(1228,8265145769249180598430),(1229,8523395679379461947524),(1236,123709756727456),(1258,103366576611488),(1264,9408852890874270728340),(1270,140200551743650),(1273,96767896182941),(1274,76171219038349435975631020),(1283,279805582297442758076450619465),(1285,14093884498194169839678),(1286,1720444885033271327),(1287,103915996954786),(1288,1720444882952806462),(1291,12148162717),(1292,1148536116574019782),(1293,3383639),(1294,1720444885033295903),(1295,3416445),(1296,3121505),(1297,2535603292888878138225496202870864),(1299,17114800343),(1300,14093884498193834369086),(1301,140203706269907),(1303,8117513257767505510534),(1304,110511657296005),(1305,16846127252),(1306,138003609215111),(1307,140204713017564),(1308,1148539965200285846),(1309,17114833053),(1310,1085470875162247327),(1311,3383679),(1312,3137917),(1313,314474553190408551085338230815),(1315,1121524411662123108),(1316,115462211010693),(1317,115462211281029),(1320,1130533264211607716),(1321,13023910283277224443984),(1322,123706400825479),(1323,10671538312),(1324,126453837250588),(1326,140204712886460),(1327,14765670581),(1329,1026920232789540996),(1330,10805313566),(1331,82472499675166),(1332,1148505326489878670),(1333,140204712886453),(1335,3137889),(1336,1085497268139319472),(1338,16711999689),(1341,105015844151461),(1342,64987179143083960426365063),(1344,16711753897),(1345,8707894651363880632489),(1347,74357424376962982666748038),(1349,1035920832222511120),(1350,1144031963700273247),(1351,136905708085417),(1352,123709152665801),(1353,2535600813381616266737337705431069),(1354,140204713017532),(1355,1013406684725657759),(1356,102266461036706),(1358,16712081609),(1360,9150233644883486449693),(1361,132503768998048),(1362,139104395993248),(1363,1139548159443697773),(1364,136905774579798),(1365,2576168112700238546999185020272672),(1368,136349442048052),(1369,1139543212245614780),(1370,37887338706750910092812403509086060576),(1372,12617949362),(1373,131951395471412),(1375,1376377),(1376,2040023),(1377,109959216545864),(1378,16644751479),(1379,12617949331),(1380,132503903371433),(1381,7933005284632488460420),(1382,16980385999),(1383,17114202271),(1385,125908846977172),(1386,14094852773211552800799),(1388,38388007003775639107592223),(1389,7896021713497137275014),(1390,9335043396581027332258),(1393,1044947826982305928),(1394,139100905914530),(1395,1116972980930379896),(1396,98966851813428),(1397,117658549485654),(1399,855783445875654801),(1402,135802303979668),(1403,125908846977205),(1405,3383655),(1408,2089209),(1410,1148521269945434257),(1413,102266460979345),(1414,38387564200851427920691238),(1415,132503903215776),(1416,945889557857503962288917823510),(1417,87971601645703),(1418,131952670613616),(1420,83021986971678),(1421,703187724824897537175839735820),(1422,8892402627794479456421),(1426,16979984541),(1428,38388007003775639376035900),(1429,2150150844642001512495151921020932),(1432,63145550647122476797166260155119534116),(1434,110513066606725),(1435,117658348609669),(1436,92919471251589),(1437,5152286701149998147341654684778638),(1440,2271904730338006202848682145497134),(1441,38387453493358240603979807),(1443,10671497351),(1444,2109610786955935926285395525107720),(1445,110513066680480),(1446,1148557009711120606),(1448,99516675252369),(1449,109963310866579),(1450,136904567349417),(1452,2535603292888472287334577115463712),(1454,1148550411634221218),(1455,8154384229017440518280),(1459,38388006895682650980876319),(1461,1148555905367113890),(1465,15101051056),(1468,8855464086055177527368),(1469,3547447),(1472,9371950409823261671582),(1476,812122821762973238486863757380),(1478,1013429776953188487),(1479,2292184663456931943283924251574304),(1482,66497856797758229383905413),(1483,900799097895395409),(1484,14020088513050473570349),(1485,9335097462319832473764),(1489,76473450484232698465853602),(1490,14093623317),(1493,1044961022799282309),(1494,38388006981251043833643039),(1495,13208332683068834390054),(1496,8117414157133750182035),(1497,240188780625143531241661005846),(1498,125908846542981),(1499,1139534412930949280),(1501,87970863448087),(1502,4868332964281059952614886513688712),(1503,14020088513050473963612),(1505,106389051217826615441072201),(1506,15101296847),(1507,110512261300372),(1508,76473782543656368075407570),(1510,14430011540),(1511,1035947774888738918),(1512,1085498367650930864),(1515,14093884491596093440062),(1518,118209647952019),(1519,1139547610291863733),(1520,981897982156111924),(1522,10738647173),(1524,14093884496544566927454),(1525,119687567288493311217205314),(1526,14093884482799195054142),(1527,13208377720715449483311),(1532,14765596805),(1535,1108009218089869510),(1536,135254360244374),(1537,107599010140684363347304516),(1540,136905708314825),(1541,10738630679),(1542,2040039),(1543,16577200261),(1544,1035923583149596809),(1545,70126146997714097825661088),(1548,9335133490567028809928),(1551,11208491143),(1553,1720444885033213983),(1555,12987503176741796053024),(1558,139099563638943),(1559,8302039248048467902494),(1563,125908847050953),(1564,66497856775238581576958099),(1565,12148162724),(1569,1139534414541824160),(1570,53199193144132843315757192),(1572,127245530462460982172885090),(1575,3481959),(1576,810735354235617332),(1577,65894242622850078675615876),(1579,7933032307332180639879),(1580,126035128867289459990429732),(1581,38388007003775639510253630),(1583,75564874335441879278280861),(1584,1843368),(1586,10738630791),(1587,1139548160853319868),(1588,8855401035659521876039),(1590,14094467253),(1591,16711983273),(1592,1139543209560907938),(1594,12617949344),(1595,812122821762932697843544236040),(1596,124806717800596),(1597,14430011573),(1598,9408965512751396298927),(1599,1080994217999442085),(1600,8154397739816322334856),(1601,139103322128532),(1603,792729753027379335),(1604,1135011022027219100),(1607,2576175541550174941234547688718396),(1609,9335165022361691324597),(1610,1148557009710989502),(1611,9335079442970970595496),(1612,6862977018274482765959),(1613,596741507091464576815783280772),(1616,8302039248048468779060),(1619,1117018059497611305),(1620,1080994217999442092),(1621,77078171589914098054824056),(1623,106390158108042179712901137),(1624,9150296695278269636637),(1625,136904567349449),(1626,140201759989950),(1627,7674777890300112208007),(1629,9408979024650863870072),(1632,2292184663456931934276724996833312),(1633,10738622600),(1636,126455716831366),(1638,14020097521898996146236),(1642,13208765042928458195045),(1644,9408924972660920287408),(1646,15100608645),(1648,108312969494662),(1649,76473450488747290592059524),(1650,15101141125),(1651,140202431144134),(1653,279805582297415733729370046486),(1654,9298167939327006572692),(1656,1116980128896811128),(1659,9408947493957323702462),(1660,9150598490336890331256),(1661,87971467542664),(1663,1139547059999326328),(1664,2393564522011669845528404686012438),(1666,1026936177184374916),(1672,2941239),(1673,1116985626119446648),(1677,138000857333908),(1678,1139531664621584544),(1679,855787295105851537),(1680,13208337187768711561257),(1681,16577495187),(1682,13614134027244725207072),(1683,16712081577),(1686,594281344819589377503037358216),(1687,15436906723),(1689,15101313232),(1691,106389051217824415410806801),(1693,14093884498194169970782),(1694,140204713058509),(1695,29319845722928921511714845),(1696,107599010100150317097787465),(1697,1067478469435760772),(1702,111225344864161882049978405),(1703,1076486768202145926),(1704,981886983952621719),(1707,14765670533),(1708,9150666049822886010953),(1710,15101313244),(1711,38388006895649661806395414),(1713,125908175888532),(1716,9408956494009484279928),(1719,9335133490566693347532),(1720,887312492832915590),(1721,1139548160853319900),(1722,70126184003803232857030790),(1724,1044962118283944007),(1725,170160791926406762045179126039182974386198),(1726,9371657643955940237345),(1727,99516540854405),(1728,15680241429891131244592),(1730,15100706952),(1733,1008928926440464542),(1734,1144001726661034110),(1735,1148550411030347951),(1736,106389641527148872540086289),(1737,136905708314793),(1739,1121524411662205030),(1740,120959769223301),(1743,1148555360108077278),(1746,1116979577060253719),(1749,15200626083974951534672),(1750,1148557008569884834),(1751,116010624778388),(1752,10671538324),(1753,14094540948),(1755,16711983305),(1757,1148557009375518882),(1759,123709957603485),(1760,981897982156275784),(1761,21103786620225480697445307646606786604),(1762,131951395651696),(1766,1108003719927685270),(1767,2924853),(1773,1148557008704340130),(1774,9335178533160573698257),(1778,14905446626656480772125),(1780,1026935627428962436),(1781,125908712800453),(1783,103367511432040588549742614),(1786,16980517089),(1787,9334899265998446346388),(1788,74961924117189355776180264),(1791,16980336836),(1792,125908041670825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4642a687371985 0x10dc41b80d511d2 0x1dc01184a310fe 0x17c000800312be) (w 0x17bc4b88705007a 0x25bc4b18495098a 0xe0a784c7003e 0x58c2f74023860a)) (q (w 0xce001801f12de 0x25842f78ad912e1 0x7c4b7855d185e 0x9142be403d8006) (w 0x328401e83610bd6 0x258424681db09ea 0x14540fa85a1039a 0x1de444c8a1f0ebe))) (q (q (w 0xd14184895f0632 0xaf4587814906ea 0x150c382874318c2 0xcc0ae897312e2) (w 0x25bc38c8ae90046 0x8e0018585003e 0x2ba46728185178d 0xc63080010b0a)) (q (w 0x318400080708067 0x31446d840018006 0x16145748c61039e 0x2b64474403d8006) (w 0x19a4000803d09ea 0x17bc4b8803312be 0x8c00f896f12c2 0x10a4261401f80b2)))) (q (q (q (w 0x2f84000813f0b42 0x25cc259855f0ad2 0xc2c28ae9003e 0xe20880cc8003) (w 0x1ab435982550551 0x8e22c8658803f 0x10bc24d844f014d 0x27402e80c3017a)) (q (w 0x189412482b88067 0xcdc4a88bb7007b 0xcdc01e40598386 0x107455a403d857a) (w 0x319c0fb86091496 0xcc437d8701137a 0x3f455c849105da 0xdd40d58a8d0332))) (q (q (w 0xdb419f80591366 0x17648c8337007a 0x17202fcab3192d 0x88419b805f0a2a) (w 0x88202cc91900b2 0x17e551805d8386 0xccc15e8c1313e9 0x361407884cc80e3)) (q (w 0x1c431680fd0442 0xdcc149829b03ae 0x246402f8a0f00ba 0x212a02cc2bd00b2) (w 0x2e8c3b5405d8ad2 0x1c63c7800080bf 0x205ec55f1ab9 0xcdc00040c7941e))))) (q (q (q (q (w 0xb5c10d8010819b 0x1cb43a9878a81ab 0x210450d837a81cf 0xcb40608c4481e3) (w 0x4f6296813c8183 0x8ea09fc5751955 0x45c024414981da 0x57608f8d7e829f)) (q (w 0x58e4ff8a9d1361 0x61647d8a9d11dd 0x20edc2f91289 0x18dc0ed81f58922) (w 0x182a0edc9ab0e7e 0xd4422442159502 0x85610a81da8437 0x8ea122c0651625))) (q (q (w 0x97e1228249821e 0xb3c5e38db70085 0x2aec632404381d6 0x2cd454e80430476) (w 0x2f7c64940438002 0x10a13dc73b066e 0xc02021c1db042a 0x1f7436c82f703fa)) (q (w 0x4cc193880f0ebe 0x1c7c05b8d5f0136 0x11c41a885510e86 0x2dec29082ef08d2) (w 0x226450f88a10f92 0xecc690427f943a 0x168c34487f70d62 0x17ac4eb85e30e16)))) (q (q (q (w 0x12d43528cb312a6 0x9fc44481091376 0x226c2348a1f109e 0x148450e82ef1132) (w 0x272c45e818511ba 0x70c0df81ab036e 0x27f43a180430332 0x453a89e304f6)) (q (w 0x2a744f58733042a 0x10e580816303b6 0x2aaa084c743191d 0x58e2a583550dc6) (w 0x27ea0c2c1bd1b7d 0x9920edc04305f6 0xfe210ac72f0ade 0xea458a42658776))) (q (q (w 0x44d5804313f6 0x35c45e641db83b6 0x29ac63f82ec84f7 0x33b213fc337152a) (w 0xb242ed428b842a 0x13ec20f82848527 0x3fc50f8a3f106e 0xc7c43b887510fe)) (q (w 0x13cc5948735064e 0x14843a187050e26 0x9e013840e81ff 0x273a142c2b106d9) (w 0x157c073429b87ea 0x36640778016854b 0x59e0d08166802f 0x1c2c4208a1f1661)))))) (q (q (q (q (q (w 0xf4426e42c38cae 0xb5e58e89f48593 0x218217ac5451bdd 0x1d82078c86301e2) (w 0x9240924301864a 0x4341d684d48493 0x145c3a281dc860b 0xc7e08b823a860f)) (q (w 0xc9e2988c190b41 0x219bc31f1335 0x4444cd427b84f6 0x6745554337866e) (w 0xcfe38f855106a2 0x922173c2e70001 0x9260d48b470d7a 0x5ba07ec0fd0001))) (q (q (w 0x5be244847d171a 0xf821b8c00b18a5 0x15b21bfc0150022 0x3124446439f8d06) (w 0x225c29183ee875f 0x11cc45e43b38e86 0xdc60088370878f 0xf462a285191a01)) (q (w 0xf4e295853b06fd 0x355c28980cf0701 0x12241bf40cf8976 0xf66341816c87af) (w 0xeca010c021071d 0x19f42f683b50ce2 0x31bc4d1438f8e86 0x269c4ba838f0767)))) (q (q (q (w 0x226c4278899143e 0x2c044d8874317d2 0x150c60689a51356 0x146c496802087c3) (w 0xfbc2f382950b62 0x2de42f685a30e16 0x26ac4d389751346 0x158c6e0841b1b26)) (q (w 0xf844cf872b0aba 0x210450f884f10ce 0x2fa444c889b113a 0x26ac4d888d10e86) (w 0x150c5808c0d134a 0xa565208ccc8043 0x861fa8a810041 0x840de81790765))) (q (q (w 0x2a044d88c0d134a 0x349c02183f51602 0x6cc0aa88ee8043 0x23444d181790332) (w 0xfd40c28ac318de 0x843998d271356 0x2c044d88c0d134a 0x5560e181788043)) (q (w 0x1642010ca810041 0x1bcc39e4185833e 0x6f61cb862f097e 0x21d9c3991ae9) (w 0x37a425d4335866a 0xfbe03c8cc287c3 0x220ac40b1add 0x17b4601441f98ea))))) (q (q (q (q (w 0x10562958414885f 0x2d3221bc67d07d5 0x1cbc2ba8a1908ae 0x119c2a4858a887f) (w 0x118e3a98cec88af 0x4546d844678df2 0x117e2bd845e88d3 0xdba13cc2790405)) (q (w 0x315a239c37318e2 0x35342d84489876e 0x15bc1be448d8cb6 0xb3c000437d8822) (w 0x2d605a83b0859f 0xb4a0f2c1e50001 0x285c00042d385aa 0xba617480008923))) (q (q (w 0x2195c32b0001 0xbac00043338666 0xbb6176800085d7 0x2075c0eb0001) (w 0x7a400040f981f2 0xd0e16a834283d3 0x2170c2e10001 0x7bc00042cd859a)) (q (w 0x7ce0f9800083df 0x20fcc2d503f1 0x31b4000449594be 0x126e63d8000892f) (w 0x2251c8950001 0x31e400044b395de 0x131e16a8c88896b 0x2268cadb0001)))) (q (q (q (w 0x292c00044db918a 0xa3e147800089eb 0x227bcb510001 0x2bdc00044fb966a) (w 0x14166b880008a07 0x2285cbdd0001 0xde4000450f9876 0x148e2ff800086f3)) (q (w 0x229acaf50001 0x8840004545945e 0x151e35e80008443 0x22a4cb530001) (w 0xea4000455794c6 0x15865a580008753 0x22b8c9e10001 0xb5464d40f581ea))) (q (q (w 0x15f655c80008aef 0x22c3c77d0001 0x175c00045978ca2 0x166e3a580008b33) (w 0x22d4c2d50cd9 0x2b1c00045b98c06 0x91e12380008b97 0x2054c2d50151)) (q (w 0x40c00042d5861a 0xc3622080008207 0x220bc4170001 0x346c0004425884a) (w 0x17366d780008883 0x21f9c3f30001 0x16400044438886 0x5760ae800080b3))))))) (q (q (q (q (q (q (w 0x201ec03d0001 0x924000427f84fe 0xb8c0e6837e8003 0x860108c608493) (w 0x51a171c47d07ad 0xda414f43d78a0e 0x8343c8429f86b2 0xee434e86270cde)) (q (w 0x139c37e86f909d2 0x222a106c3bd0e62 0x240a1dcc5010856 0x13ea23ec52103be) (w 0x3ec5da45d18386 0xf24353837e8ba7 0x2ffc17d85448793 0x4744f284ad01aa))) (q (q (w 0x356451855d124a 0x33c1df811709d1 0x249406a86ef097a 0xf2425688a30aba) (w 0x33e2568a910616 0xefc277821f0021 0x75425d8381022e 0x33c2568bf901da)) (q (w 0x33e25684bd0eaa 0x149c00a811109dd 0x9a06ac0cf0a5e 0x9e25c83fb0b6e) (w 0x9c25f8399063d 0xb8c04184ef0ac6 0x149c256800906fe 0x20e06a80cf0a5e)))) (q (q (q (w 0x12fc1cc81171051 0x3540678925004e 0x184427780830926 0x47625683b70ac6) (w 0x12b40138a49081d 0x4741e281d5076e 0x124c06a80cf0ac6 0x123c1fc40278106)) (q (w 0x21ec00583830702 0x20c24980270022 0x33c293852f01aa 0x20e12a8250804f) (w 0xccc14e82470125 0xe425a81b7037e 0x13ec037839b05da 0x6fc038409383e6))) (q (q (w 0x1d4c2b78786819f 0x7042a340d58e5e 0x70637a82e8823b 0x7562a883511619) (w 0x87e11c8c110465 0x15941d8842b1ab9 0x8842668d84848f 0x251a128c0fd0a46)) (q (w 0x2c044de825105fa 0xa762dc873c84ab 0xbf407e8535137a 0x3f417387011ac6) (w 0x1252174c251128e 0x31844d9430b8a2a 0x251c3098b29083a 0x26f218fc99f1382))))) (q (q (q (q (w 0xc2c18f839983ea 0x26fc18c825504a2 0x2bac632430b819a 0x20641cc831f0a42) (w 0xc2c38084b10206 0xc6412a825101fa 0x3344df833511a6 0x2d7c3c9410385d2)) (q (w 0x9cc0938d85009e 0x22bc0498d631032 0x33408183970a06 0x246407e82e9066a) (w 0x11cc3d48a3c8207 0x18c42e3873c84a3 0x26ec0aa83f484ab 0x30344db8c611a4e))) (q (q (w 0x1cea174c9bd136a 0x24f44de82e91552 0x2ce468242e9937a 0x1cec4de430b81ee) (w 0x6746138768863f 0x2c9435688d30caa 0x227c1508867106e 0x11d45eb8885113a)) (q (w 0x30344db85f70cfa 0x2a34540899f0dde 0xd4417489b30e4e 0x2aa448c8c2d11e2) (w 0x26ea1ccc9bd063e 0x26f41ccc3991a4e 0xede69389bc8737 0x26fc0bc8c6f1369)))) (q (q (q (w 0x26dc1db89bb0736 0x26f418f8aa9181a 0xede59b8be48737 0xbbc02c847b1375) (w 0x1661a885210892 0x2a3402c8399137d 0x6ac46988b511e2 0xe6c0cc81b7037e)) (q (w 0xc7c3888aa90e4e 0x16617489b3137a 0x182a174c9bd03ea 0x1e5202cc2e900b2) (w 0x19da174c4410382 0x6cc2cd431f8ece 0xe6607b8d628367 0x7c42e482750071))) (q (q (w 0x9d6700860a83e3 0x7cc2cc831f05d5 0xe0c56981f104ea 0x1c0420383bb051a) (w 0x100c31583fb0dfa 0xe5c457800904e6 0x13c07e812683e3 0x186425681f1079a)) (q (w 0x9cc1cb83fb0806 0x25520f8c8af0012 0x182c0f8427585f2 0x18bc13a41f19c02) (w 0xc7e215854085d7 0xffc216844d06e1 0x1bf41cb86331506 0x22bc0048273095e)))))) (q (q (q (q (q (w 0x3494359439b83e2 0x684153867d0a96 0x27ec4f288bf11be 0xf2602c8955139a) (w 0x280a1e6c39b0c15 0x145429f83c9169a 0xfe6248831e87eb 0xfe21fac46107ea)) (q (w 0x18641fa81030122 0x113422783ff0bd6 0xdc423f84510902 0x140c07e842b037a) (w 0x7c40b7839b079a 0x1c0425784ad04e6 0x22bc1cb80090de6 0x2e3465b837e82df))) (q (q (w 0x30dc1cb84210a5e 0x197c457823b00ca 0x140418f41bd82de 0x122427483fb07a6) (w 0x7c60328117077e 0x128409480bb046d 0x1e74215804f00a2 0x18cc00d8e0107fe)) (q (w 0x19424b82ff0037 0x22bc11d81bd03e2 0x5bc1cc8c370cbe 0x19400d40bb872e) (w 0x22bc11d81bd03e2 0x5bc1cc8c370cbe 0x1364250401b872e 0x8ec0de844d009e)))) (q (q (q (w 0x30dc215865f115e 0xbac1ff41f182de 0x2ec032849703e2 0x5bc32f88af0476) (w 0x100a0f8c01b072e 0x2ec00d81f105d6 0x125c457823b00ca 0x6e0b7865f072e)) (q (w 0xe1c1ff80770b51 0x22bc004838315ce 0x5bc32f8397092e 0x9d205dc01b0c56) (w 0xffc0288db703ae 0x18ac24b80bb00ca 0x6e00d839702de 0xe5c0b782fb092d))) (q (q (w 0x11fc132401b8036 0x122c38340bb8022 0x12bc1b840bb8176 0x1bc467b416f8962) (w 0x286c51f892283e3 0x9ce6b4859e84cb 0x56a13ac6d71af5 0x152c49142eb8f76)) (q (w 0x99217fca3f1436 0x1f5a18fc54b0cfa 0xdfa1b8c79900fa 0x6c5e28aa5082a) (w 0xe0e0e18c430a62 0x26f21c3c33106d9 0x2f3a1cbc9ad129a 0x9221ccc88b181a))))) (q (q (q (q (w 0x37d40e1876d0e9e 0x3b404f42498a62 0xdfc0b78b0b1906 0x174c288849f012a) (w 0xcf457283270b42 0x70c2988249065e 0xe0c5668df50012 0x319c671876a812b)) (q (w 0x9260f482ec813f 0xc9e1e7809501b1 0x4da019c1a90065 0x1db20d4c47b14a6) (w 0x1cfa1c1c76b1952 0x6842ca439b9b2e 0x344c63043cd88f6 0x70c094812501da))) (q (q (w 0xc5437384dd020a 0x216c44d881f109e 0x112c1d583271402 0x26f450189e50432) (w 0xfd606682e6862b 0x1641fcc221157d 0x4ac0ae8b188807 0x100a0aec0fd024a)) (q (w 0x15842a444038b0a 0x5f426881190aae 0x5740928c650886 0x26cc57580fd1b0a) (w 0x3002081c1030806 0x9c1c083f1077e 0x6c2c384db09ea 0x12b424d86a10752)))) (q (q (q (w 0xea617e89cc82bb 0xdc6c281c10e76 0x12b407e8d0502c2 0x576081815d0936) (w 0xcd419583d70a15 0xde435085050702 0xe0607e84690936 0x140429a80cd0a81)) (q (w 0x70c02285b71802 0x45c63281270f42 0xde424d843101fa 0xde6110803e808b) (w 0x5841d08d8502ba 0x126c25680450702 0x9fa0aec10301fa 0x8e401f427f851e))) (q (q (w 0x1c07380028473 0x11043c440038e5e 0xa3e37f82e681cf 0xf1a1dfc3890935) (w 0xcfc4ff43c7972e 0xfd21ebc8dd11f6 0xfca075c0eb059e 0x11413d42cf83e6)) (q (w 0x1094066827b81fa 0x5742c283f887e3 0x2f94031823a87e7 0xdbc1668a7a8807) (w 0x9ec081440786ea 0x11dc00d89ac881f 0x6fc47e88bf05de 0xe0220ac1990356)))))))) (q (q (q (q (q (q (q (w 0x151c45f4045808a 0x23f40ce82ef08ee 0xe0607c852108d2 0x3e41c080931359) (w 0x237c2908415008a 0x103c0668335084a 0x280c0ae810313b2 0x287447e438187e6)) (q (w 0x1d7c4438a3f08d2 0xc6419a88df0a42 0x1c2c13d874301f2 0x103e1f9815d0206) (w 0xfc220acd1105ed 0x2b9a1f8c103081e 0x112207c111022e 0x40c501838107e2))) (q (q (w 0xe060818ac107e6 0x1bec45d8d4f0f21 0x1439780930946 0xefc217409381f2) (w 0x195c3b0888d1086 0x109418c809313b2 0x27ec4f289ed019a 0x289c1998935000e)) (q (w 0x28e437c878a800f 0x27b43978007081e 0x237c29089350666 0x3342128a27066a) (w 0x1bc2e68310800f 0x3e400281270052 0x110403887948127 0x1b40148069023e)))) (q (q (q (w 0x1c607c833313da 0x20d42fc82a71b01 0x8c423d8137007e 0x19ec34c829713f6) (w 0x47e29084410f12 0x34bc3818781053d 0x7a40f982e10422 0xda445f80ab023e)) (q (w 0x137c038812b037e 0x11400280f90126 0x1c2a185790aea 0x1094063872f13ca) (w 0x27b419a88df019a 0x1e51389350666 0x27b42c2846706cd 0x1a7c06683350666))) (q (q (w 0x289c49a80c7000e 0x1be41b3404581f2 0x11420784090092 0x15bc09f81470a16) (w 0x27b419583350af2 0x31c003869f0666 0x1a7c3c68a27126a 0xccc4f680c7000e)) (q (w 0xe040ae8a27126a 0x194a003c3f30206 0x1c13d4045837e 0x82c2f440078206) (w 0x1c61558c868093 0xd52049c4b3117d 0x36400e86d71816 0x148418c854b0b0a))))) (q (q (q (q (w 0x2b9a055c8df0342 0x2ac26d824509f6 0x6ac2c28ab10442 0x3345008335000e) (w 0x24c50180070432 0x6ac49a833306ae 0x2ae0d5841e8127 0xdb207cc6fb05cd)) (q (w 0x40e4f6824d18fa 0xa9c212865706c5 0x9fc4ec8ca708f6 0x6fc0f788df117e) (w 0x27540818199036e 0x2ac47e854d059a 0x88401f89cd000e 0x15c429a80f91602))) (q (q (w 0x105a08fc2ed03a2 0x163c45f80d9037e 0x148462c8831026e 0x2734003854d033a) (w 0x195c110803f194e 0x52c07a414793b2 0x47c2be40f582e6 0x7f420a85e2823f)) (q (w 0x52e33d869113ca 0x1b2c22789990929 0x276401f814b0f0e 0x7bc13781e5068a) (w 0xae4085810306da 0x2ac47e89fb158a 0x3e429a8007098a 0x47c17681d10ae2)))) (q (q (q (w 0x15f41668701058a 0x15c411041039602 0x40a08fc2ed03a2 0x40e08f803f05fa) (w 0x93208fc091000d 0xb5433d83a50092 0x27941f58bb303de 0xc9c47c84750202)) (q (w 0x7441478535079e 0xf22024c10b0a96 0x11ec15382570baa 0x8fc45f83bb024e) (w 0x6fc28a8cff00ca 0x12f467088ab194e 0x26b42cb801b083e 0x152c0ce83510092))) (q (q (w 0xfc4e688fd11be 0x14d426282210e76 0xb3438080eb051e 0x40c08d811f07ea) (w 0x126212800705da 0x47c024873b13f5 0xf5a024c535084a 0x23743a184f10a42)) (q (w 0x1964ff89cb03b6 0x15f438085350539 0x40650688fc81d7 0x4046068c2311ed) (w 0x148407588de8203 0x40444f88370826 0x1c2a583cf11f2 0x67460483ec8203)))))) (q (q (q (q (q (w 0x30344d288f711b2 0x23d40fe87f2823f 0xfc60485f30bf2 0x47c075871d151e) (w 0x47e003854b0a6a 0x237c4d6801b028d 0x764080811f11fa 0x364c01f410185da)) (q (w 0xbdc1c781fd1386 0x226c5bd8a1f109e 0x271416288a11132 0x42c2ad8a0d06a2) (w 0x23544798c0d05ce 0x1c7408089cd138e 0x46c29a8007016e 0x40c176800700ca))) (q (q (w 0x8ea024c3f90092 0x6dc124806598ca 0xbc07a41018b96 0x192017c1b705da) (w 0xb34080802f059e 0x1240db82e70b96 0x49426882e68093 0x70c00384c518ca)) (q (w 0x8ea024c0ab0092 0xa6632812b0052 0x196176840705cd 0x23f446f8521067d) (w 0x40617e80f58e86 0x46c110803f0752 0x40c03281ab036e 0x47e176800701b2)))) (q (q (q (w 0x273447e810b02c5 0xdb428a83450122 0x47c212811b0eda 0x74407c82cd0572) (w 0x6ac0cc804905da 0x364081821900ca 0x196075857d000e 0x402048c3a906f1)) (q (w 0x15f400d82cd005e 0x244110803f0b96 0x1240328a9d0156 0xbe08182ed0236) (w 0x237c45f84710135 0x1f240af824f05de 0x22ac0cc81b7037e 0x165c20f88a10e02))) (q (q (w 0xd4408582210afa 0x133c4f788fd1846 0x131405b84f3151a 0xbc0488a9d000e) (w 0x19454e80ab05da 0x27a017c1030092 0xd843cb81d709ea 0xfd41b68701059a)) (q (w 0x2ac0178425007a 0xbb40e880f900ca 0x15f2017c0490206 0xbc0e189d5059a) (w 0x136c08c402f85da 0x6ca01ec007098a 0x8ea01ec03d0d42 0x1744092803d09b6))))) (q (q (q (q (w 0xf60e18bc718ca 0x36cc6f584850049 0xc3428781f7097e 0x2c2c2598299023a) (w 0x134400980d7018e 0xcd400384c50232 0x3194017832b0666 0xdca009c1c3024a)) (q (w 0x424c82c1031a 0x60e181250026 0x36142218c6500f1 0x601e80010386) (w 0x2a5c009c5490231 0xccc26281d10452 0x2448980c6804b 0x1c26280128093))) (q (q (w 0x4c35083568027 0x94024822f06e6 0x1c632812b024a 0xf400081c30666) (w 0x6c24e4001805e 0x27d45e886cd196a 0x31c4f680cf0d32 0x401780cd0666)) (q (w 0xbc19580090572 0x15fc28484948027 0x39a012ccb51332 0x1b2c33c85bd0382) (w 0x1a646c78d8b004a 0x1c26280c713da 0x401780cd0666 0xcac15c8acf0026)))) (q (q (q (w 0xfe2009c6a1005e 0x8b434740258002 0x26b442f8cc1072e 0x6c3ec828301b2) (w 0x195c04d89d9068e 0x286c3b0864b0cba 0x20c441787c9143e 0x11ec15381371076)) (q (w 0x27ec290854d0216 0x27bc46f88fd117e 0x7d401f8025139a 0xdcc0cc81bf0442) (w 0x1c26280b7159e 0x33421283350632 0xccc4f687730002 0x1a8406382770026))) (q (q (w 0x9d469f403d805e 0x42c0a3801b01b2 0x23f44fd82590a42 0xcd418c89cd11be) (w 0x131456280cd084a 0x40fa82fd000e 0xda417481d9007e 0xcac54c8b0b0026)) (q (w 0xf4148878d0a86 0xccc35089ed018e 0x115c4754049805e 0x492032c5210ec2) (w 0x195c4ec81f319e2 0x4dc4188a1f0ec2 0x237c45f89fb0a42 0xc640fa82fd139a))))))) (q (q (q (q (q (q (w 0x40668425066a 0x4c1b482e9007e 0x150c1958a991616 0x31c01e82910f1a) (w 0xbc19986a113da 0x183c13140138092 0x23f201ec70509e6 0xf4501809305de)) (q (w 0x1314562847b0342 0x3342128521000e 0xf417e88be807b 0xf417e88de807b) (w 0xcd411081f5007e 0x7d41d4803e807b 0x401e80498442 0x36201ec02f0026))) (q (q (w 0x4ac03a807303ea 0x1e662d80f480eb 0x23846be8a931405 0x7d420b828300f2) (w 0x33421283350632 0x2a340df84b3068a 0x1314353800909ee 0x12403a8221000e)) (q (w 0xbc003803d037e 0x273201ec0130002 0x7d414180ff0126 0x27ac46e854b079e) (w 0xac44ff89cb03b6 0x31c1ab83731532 0x1c05b81ab0d42 0x10941958333066a)))) (q (q (q (w 0x4c000802f019a 0x6c4ec403d807a 0xfa406c870b0093 0x237c501835101ea) (w 0x1c01288fd139a 0x33421283350632 0xf40098001005e 0x1c11081f4800f)) (q (w 0x18c01f40018002 0x607e8000800f 0x2364470817911ad 0x962a8847c8027) (w 0xddc06284530161 0x1a40df823f056e 0x7ac4718402805f 0xf660681ab022a))) (q (q (w 0x23dc479815511f5 0xf447a4069981a 0x8040f5403d96aa 0x1d63958c0d022a) (w 0x2a0403cc60b0001 0x24e693860a8123 0x2444d788f913fa 0x279c14d8b01140a)) (q (w 0x2b0402c8c0d0002 0x2f243b4409f8e66 0xd601a83a28157 0x1d9c33a82b3070d) (w 0x2b940fc8c988163 0x2c43b5833b065e 0xd425f80fb051a 0x31bc05583d30a76))))) (q (q (q (q (w 0x160c0008d27185a 0x1bcc3778ac1181a 0x1e404f873b0e4e 0xf1c0c240358122) (w 0x145403988ef1166 0x178425e812b021e 0x23440db87a101ee 0x1bc437989030b86)) (q (w 0x364c3188a1f106e 0x18744d18899113e 0x1a9c00088f90a96 0x195c32a8a810cfa) (w 0x6dc1854091806a 0x226450f890311ae 0xf4256855110b6 0x4048805916aa))) (q (q (w 0x195c54086a70e66 0xf842d04091806a 0xc9447a8bad0a2a 0x3dc406801314aa) (w 0x303c3798d0501da 0x30344e181c30e76 0x16458080010e1a 0x1ccc01a86571582)) (q (w 0x1d7c5d282de8027 0x31bc009409f8e1a 0x12f2009ca810122 0x7241ba4091825e) (w 0x1ab435784750542 0x24407b88d10bee 0x1d6c18c83250a2a 0x1c3444388610eba)))) (q (q (q (w 0x23d2048c001006a 0x44c034873f0c62 0x164031861d14ce 0x3b407d80670476) (w 0xd460685830e66 0x12c46378d0480cf 0x29940e78c650476 0x12b466a84e680d3)) (q (w 0x152c02c872b007a 0x1a9c399806700d2 0x28fc42d854315f6 0x19f454080130122) (w 0x28a41a880350e86 0x2a040098091147e 0x1e433e80350e86 0x136407d825e8027))) (q (q (w 0x6ac1e788b90f4e 0x4da01ecc0d11ee 0x844e240678a42 0x20dc506803d00ce) (w 0x33344438891147e 0xd43538001064a 0x4c00d89d3079e 0x145427f403d981a)) (q (w 0x97c63288f7002e 0x6dc3d08a3101ee 0x1a9c01a803d11b2 0x3034009801b13a6) (w 0xf65608058802f 0x1a92033c7330ab6 0x16403ac4ad00ea 0x844e2854b0123)))))) (q (q (q (q (q (w 0xf3c00b806711ee 0x5e0098733181a 0x2874209809111ed 0x221c4488a3f106e) (w 0x1ccc00089030a42 0x303400b89a5006a 0x21cc51140218026 0x1cf431f85150dfa)) (q (w 0x73c0c8802b02c2 0xa42a584f1181e 0x45408780591052 0x1d0c000870d0e66) (w 0x269423a80350d4e 0x319409587a1002e 0x8446c81b701ee 0x162014cc0d0026))) (q (q (w 0x32bc11d84f10222 0x20dc3058a8b1672 0xa447b8a1d113e 0x1e8407b812b18ca) (w 0x1ccc01088d9036e 0x269400086a7006a 0x860098c0d002e 0x3334682832514b1)) (q (w 0x287c6308a470c62 0xa66068c231132 0x303c0348a550291 0xe62015c1c30e76) (w 0xfbc11d40678ff2 0x14cc2cf80a7090a 0x18fc03381cd0ad6 0xa447b84190056)))) (q (q (q (w 0x1cec02c86f3181e 0x271456081c30e7e 0x1a9c00980170042 0xd43998c0d0002) (w 0x41cd860a8027 0x349c03c40178026 0x23741e3847c8043 0x40cc81b7037e)) (q (w 0x1c6c10d80008053 0x8447d8551002e 0xbba015c0350026 0xf1c077819f0a2a) (w 0x2ce4039823b117a 0x3dc0958c650c16 0x1544014802b11ba 0xf3c000802111f6))) (q (q (w 0xa601a80130086 0x44c11d81cf0c15 0x43d080f7021e 0x2372015c0290356) (w 0x16ac01588bd02ce 0x13c42a580350002 0x1ccc014807500b2 0x404980130086)) (q (w 0x1bcc49e8d048053 0x70c6078043079e 0x8401489cb0e76 0x7144e5402b8026) (w 0x19e00980210052 0x1f841c68b2b10d9 0x168c16f895d01c2 0x249c28d882680d3))))) (q (q (q (q (w 0x2a6445e83030336 0x7640f082310576 0x3504499868700d2 0x1c3405b8845189e) (w 0x31a44f5871b0e86 0xb1c2f58043079e 0x160c0dc88dd064a 0x37c0008035181a)) (q (w 0x18c0e18c1f0076 0x295447d855b1112 0x2b0402c802b1b8a 0x18c44eb85a30e66) (w 0x272c39f8067007e 0x5c00980210052 0x25c15d88bc802f 0x7640f181e10462))) (q (q (w 0x5c3e287e705be 0x22244eb855b06a2 0x2954318806311f6 0x371460f8067007e) (w 0x2374192802b01be 0x1cfc02c82c70372 0x27ac4e58ac10386 0x2dc00980290042)) (q (w 0x1c3460685830e66 0x1b6a009c001006a 0x4c00089ff1a4e 0xacc10f40179602) (w 0xe742e28677047e 0x18c46c982550de2 0xd43ab8c0d00f2 0x1a9c58080130236)))) (q (q (q (w 0xc044704021802e 0x12fc25d80f70a2a 0xd432b888f0002 0x2c04009802113ba) (w 0x1682014c6f3002e 0x303c6828de90972 0x13aa015c6f30386 0xe2401589d109e2)) (q (w 0x17b42d180350052 0xf3c00b802113ba 0x303400989e90756 0x14843b040219602) (w 0x8439d4029864a 0xae54089b08043 0x1e458080130042 0x25fc3a288268043))) (q (q (w 0x2a6446083030336 0xc9403182310576 0x3ec28a88e1102a 0x12fc25d80df01ee) (w 0xe240fd81e11a46 0xed46a08bef0b62 0x168c32b842f175e 0x1cec63786f313ba)) (q (w 0xd43868583016e 0x21144fb811b0002 0x17dc03c8021189e 0x303400989e9002e) (w 0x4c58089011602 0x1e458080130056 0x2c043fd812a802f 0x69a010c1ab0026))))))))) (q (q (q (q (q (q (q (q (w 0x18c03688151b1a 0x2c0403c80170042 0x4e399803d0026 0x18e429584b90175) (w 0x7e40384017916e 0x2010c001047e 0x1e0c564402b85f6 0x8c4120826b05a6)) (q (w 0x2a431e82bd0aee 0x469782f9007e 0xaf436e40358026 0x4cc37080c88077) (w 0x56c32587f70ebe 0x20bc3df8a1f15f6 0x4dc2fb883b1062 0xec305403d8a42))) (q (q (w 0x12ec1dc803d13f6 0x4fc20d80351bd6 0xc9423e8a03042a 0x87400080b70e1a) (w 0x237c09380df0332 0x1c8c0f588fd0f42 0x26b423b814f13ca 0x22fc09481c3139a)) (q (w 0x150c08b80450026 0x1442708455074a 0x8c42df8164806b 0x17dc01f88850542) (w 0x21544fd82f90cfa 0x15bc1d18a0306a2 0x7ac47e80010816 0x70c4e689ad08ee)))) (q (q (q (w 0x11400988bf0252 0x28da01dc543022e 0xec2c080110866 0xd45008cff0976) (w 0x70c0f5845500a2 0x53c4f281170252 0xec6ff40358026 0x7ac029845d0b02)) (q (w 0x1cbc501847d1402 0x11dc3d088df1802 0x22fc0e189cd135a 0x6640008543008a) (w 0xee00981170252 0x8143568ae5154d 0x17dc113803f10c2 0x21544fd82f90cfa))) (q (q (w 0x3c00085811056 0x4c5018543135a 0x89c6d5403d83f6 0x199c4fd867d0bee) (w 0x12ec1d187690caa 0x6a2021ca03135a 0x280c4fd867d0bee 0x1fc16c85b080a7)) (q (w 0x20c434487bf1082 0xd442c884651076 0x27642f885a30e1e 0x1e5c1078053028a) (w 0x27bc05b86550ece 0x11f450088fd13ca 0x44d684771406 0x14e28a81fb0026))))) (q (q (q (q (w 0x27ec5eb8a6f026d 0x10c28a805300be 0x7ec01e843d089e 0xd4423e8a010076) (w 0x14a439783e71406 0x42a180351802 0x49c06f8199001e 0x53c4f287a111be)) (q (w 0x26b423b81eb11fa 0x22fc09481c3139a 0xd608b80450026 0x7f401dc235007d) (w 0x350c02185bb0b82 0x33fc25d87690866 0xd442a884491402 0x28d429c83c51406))) (q (q (w 0x1c8c23b80351472 0x23f445f89cd135a 0x4c00088df13ca 0x1143d0814f03d6) (w 0xbec08b81290386 0x7ec0ea40358002 0x5c05789fb14fa 0x276409380450042)) (q (w 0xd442248a010036 0x70c4e681eb11fa 0x43d088df0252 0x280c38884e90a86) (w 0x8745658c010e5e 0x182c0098117001e 0x53c01a802b13ca 0x1b32007c0130002)))) (q (q (q (w 0x1a441c28b5d089a 0x367a00bc61512d6 0x862ba87770dee 0x1c8c5628c0d136d) (w 0x17dc30689e4806b 0x2f420c8330807b 0x265a021c5270386 0xfa022c0010026)) (q (w 0x1c9401a40538c72 0x16624982e2806b 0xee202fc2d106a5 0x17b41da4063889e) (w 0x1a6397837c80cf 0xa12038c5750419 0x13c4116407586b2 0x24638e831280f3))) (q (q (w 0xba049c009066d 0x30346fc402f800a 0x2a63248b40814f 0x58a001c9ed0005) (w 0x6bc06040af8e3a 0x2de159803e8163 0xfa05dc2ab007d 0xaf401f40c18576)) (q (w 0x31e316803e818b 0xfa064c61b007d 0x189c01f40cd8c42 0x35e15f803e819f) (w 0xfa070c2ad007d 0x1cc01f40e78456 0x1de03b803e80e7 0xfa036c06d007d)))))) (q (q (q (q (q (w 0x81c01f406b80d6 0x3be104803e81d7 0xfa07cc1e7007d 0x88c01f40fd83da) (w 0x406112803e81ff 0xfa081c233007d 0x8dc01f41178462 0x1dc02983fe807f)) (q (w 0x160c06681028237 0x2b9a08ec1d103a6 0xae080802b0e7e 0x472080c1ff0511) (w 0x141d9411d818a 0x3242da809e823f 0x1d744ec86550b4e 0x27e3868743199a))) (q (q (w 0xf72097c06d19b9 0x1c007413380da 0x5160768044801f 0x16e07b807700b5) (w 0x51e1e080ef0949 0x3242d380fd1755 0x52e1d08bcc8293 0x65a0aac00714cd)) (q (w 0x12b400740238046 0x12b4543400f800a 0x8e4664803a82b7 0x57e066803e82bb) (w 0xba01dc1d90075 0x314592402f810e 0x1d62638074810f 0xdd41b681ab0661)))) (q (q (q (w 0x5402241638676 0xba005c00b0022 0x127c152800306b6 0xec4123809306fe) (w 0xe2b28009016a 0x2a008c1c306e9 0x5612380b500d2 0xd0c021805d0015)) (q (w 0x445b9863b0612 0x40e1811d08f2 0x120c005402f818a 0x3340628cd917a2) (w 0x2a021c69107b6 0x17637489a90c76 0x167c2ce852700b1 0x15a42af800a80b3))) (q (q (w 0x171202cc83d00b2 0x11205ac67301f2 0x8e207cc00700da 0x181a08ec26904de) (w 0x44c056416584a6 0x28e051800a82cf 0xdfa0b9c0c11a3d 0x1dc673807115c6)) (q (w 0x2a038c3bd019e 0x8634880d50042 0xe02180710005 0x33407080eb007d) (w 0x3345e880208087 0x3642010c0c50d22 0x3dc5dd40718a9a 0x3860dd8bbc81ab))))) (q (q (q (q (w 0x10602380411779 0x1120bcc1f9022d 0x3ec02241858cbe 0x1cc10e812b031b) (w 0xad20c8c19904b2 0x30a0cdc05300ee 0x35c0d1808b0146 0x6ac128408b80e6)) (q (w 0xcf41b540a38012 0x68e0db836a81af 0x15b46e1854f073d 0x11dc04588be834f) (w 0xe54005408b88c2 0x1b3c36386f70d36 0x34469e813e8353 0x26b2068c0090e5e))) (q (q (w 0x279401e85ed0092 0x3b40a780448093 0x199c0d44045895a 0x35cc063874f1ae6) (w 0x4fe00488b7018a 0x282a0a7c2810405 0x28fc5cc8d3b07b2 0x1d0c418882f143e)) (q (w 0x1ac05841a98e3e 0x240d280f3010a 0x355c007814480d7 0x1454042c4ad097a) (w 0x44407c40b185f2 0x199c5388cfe81e7 0x31e062813f018e 0x2e29e852d0015)))) (q (q (q (w 0x34606d8cff01a1 0x93206dc00913d9 0x241ab41118012 0x51600489f2827f) (w 0xcb20d7c00916d5 0x2457241b38012 0x7060048b048377 0x159a0e4c00915b9)) (q (w 0x246dd41cf8012 0x206004808083a3 0x376a0e9c0091b59 0x2445b41d58012) (w 0x76e0048d1c83af 0xa320f2c00908f1 0x240b541e78012 0x7a600482e482d7))) (q (q (w 0x5a0dcc0090371 0x19f443740098012 0x1cc441789e5147e 0x103c2a88dcd0b22) (w 0x27ec0f4814b1406 0x7840904017895a 0x1f244208a3f012e 0x164441d8831105e)) (q (w 0x1c3c2a8871f06a2 0x48421f8a028243 0x41409581bf117e 0x341400c813300da) (w 0x64400b89d91ab2 0xf4c0f3846911fa 0x2c404284ad001e 0x11d446f899313de))))))) (q (q (q (q (q (q (w 0xbe44e689fb135a 0x11a407680f8802f 0x103a036c11514ae 0x12b40ad80690c2e) (w 0x11414540698e5e 0x12b40348149081e 0x3ec2318786808b 0x19ec2a18a39081e)) (q (w 0x219c41b86ad0b22 0x195c014888f1122 0x1cbc02289d91ab2 0x23f40c880251406) (w 0x2c4256800f00da 0x28044d6847511be 0xbe400b89fb139a 0x3c10e8184802f))) (q (q (w 0x5c012c077095a 0x454011401785f2 0x150c1a888fd122a 0x28fc514885b068a) (w 0x280c3a1875f110e 0x70c05889e5002a 0x561218a010e1a 0x28342a1812f0125)) (q (w 0x221c51f81cf11fa 0xc50187430ebe 0x280438683250162 0xc944fd80150486) (w 0x5c0e282431402 0xe00b802711be 0x1f1c4ae81e1012d 0xbdc3f687f11082)))) (q (q (q (w 0x45c0df81fb117e 0xe2401b812b020a 0x2f3400c81610266 0x79c38785f11a0a) (w 0x33fc4ec855106a2 0x28c04280c711fa 0x264c4f780c5001e 0xb1c4d6800311be)) (q (w 0x273417c84ad0e46 0xbe4036401593ca 0x221c51f8a1d11fa 0x237c00a8a011206) (w 0x3c0344015939a 0x54501800301a2 0x18c0d6400f85f2 0x33fc34983c30d9a))) (q (q (w 0xc06680c5010a 0x287403688fc802b 0x28044818887147e 0x237c0108a03002a) (w 0x3c17c89cd0006 0x5667f81b0801f 0xc00781c300b9 0xdba001c2f9004a)) (q (w 0x3cc095400f827e 0xc0db80f70c6a 0x2ec1b9400385f2 0x76c19d81bb027e) (w 0x69405b800e802f 0x2b04001400f828a 0x286c421837a8007 0xfa010c887111a))))) (q (q (q (q (w 0x6cc1b540238182 0x1bfc0524025834a 0x2ec0dd836e804f 0xde56781ab06b6) (w 0x3bc088805f0475 0x169c2528b9b01d6 0xdea022c0c90292 0x76402289d903c6)) (q (w 0x27ec00189bd13de 0x33c407f812280bb 0x3240a48045094a 0x3564211405f8356) (w 0x37c02f806393b2 0x2b5447e805d05be 0x19ec34286e70692 0x154c23584d71622))) (q (q (w 0x286c51f82650dbe 0x20c441787a51082 0x2ecc2c983a51076 0x86447c854b13ca) (w 0x161406c89931406 0x26f403c89fb08ea 0x9e2034c9ad0006 0xbdc6ac824f0262)) (q (w 0xd140e980db0302 0x33fc56286df08b6 0x2dec3e48a1b10ce 0x20bc41a81d50e5a) (w 0x164c4f283ad1076 0x23f42a687db1766 0x1a451d803711be 0x26f406c8a0113de)))) (q (q (q (w 0x26b423a85850006 0x23f2034c2f913f6 0x152c2a68a03006e 0xdc65888de80db) (w 0x3bc01540859476 0x11402f84a501da 0x5a022c1490192 0xbfc41784130a2a)) (q (w 0x279450080450cf6 0x27ec00189bd11f2 0x7840f183ca802f 0xb7c6e7842280bf) (w 0x1f434286e700be 0x28fc132855309ae 0x17e38782c71436 0x32c0a884fd0269))) (q (q (w 0x1f5c3da87990956 0x9f44424093847a 0x1f40498685069e 0xdec40e8823113e) (w 0xb7c20981e103c6 0x17c3f0882f107e 0x5c4ec8d590e1e 0x27ec23a89ef1326)) (q (w 0x864501806d0332 0xb1c0be8a01010a 0x26f41d683a7074a 0x4e446f405f8006) (w 0x2b445f818f0342 0x4fc07c800700e6 0x11467880b50246 0x66406481490b4e)))))) (q (q (q (q (q (w 0xa8406b88de8127 0x218c20986b502ae 0x108c4238841106e 0x1a1432286e7068a) (w 0x154c26b8b1100fa 0x264c50d8a3f04ca 0x188a052c19908ea 0xd040bd876f086a)) (q (w 0x14540ab88df067a 0x3564052882f0826 0xb6c16e809313b2 0xe941d3805f01be) (w 0x1b40cc858501b2 0x280c47c89e50432 0xc4de8a01010a 0x12a02fc9ad13f6))) (q (q (w 0x4fc00b8b3b08b2 0x5242d38cf1016a 0x6642c280d90192 0x21450188f913ca) (w 0x27ec00189bd1402 0x2cc1544017935a 0x16b435686b50d0a 0xcf43e8404b83c2)) (q (w 0x37c0ab862311be 0x2e241c4804b05be 0x27646ac870f07c6 0x104c03e8515002e) (w 0x201c433882f113e 0x208450d88230f4a 0xb1c02f84d5104a 0x11d42c280d913de)))) (q (q (q (w 0x1b40cc89fb135a 0x1a40428a03137a 0x10200bca010006 0x34c6a88ae70822) (w 0x3040b98123061e 0x14fc0bb8073036a 0x237c45f80f7067a 0x5c47e819d033e)) (q (w 0x1a40cc8a010b0a 0x3ec678401785f2 0x1060d58a570256 0x6044bf81310a49) (w 0x12340ff87c90952 0x11bc41f88611686 0xc7c33e8b0d1142 0x168c5eb843719d6))) (q (q (w 0x27bc4c989e50092 0x462025c351015e 0x6fc26c80611986 0x32bc2c988bf08c2) (w 0x12c0678601105e 0x26f4036801b13b2 0x1dc02088fd06a2 0xcf46fb405f9402)) (q (w 0x242c46f80f7036e 0x12340c08067025a 0x21843e4884f1186 0x228444d81ff107e) (w 0x2f5c33e8b0d0ffa 0x264c4f280490b46 0x1372030c35113de 0x28443bd81fb1af2))))) (q (q (q (q (w 0x1fac50d8a3f05ee 0x2ec1b481c880d3 0x1da40768a328127 0x7e413780ef0056) (w 0x2fe404980a7007e 0x237c45f81370a2a 0x1dc00d81b7037e 0xc4de8a0100da)) (q (w 0xec16f402b819e 0xedc57380df01de 0x20bc0158cc30256 0x27ec06780690fc2) (w 0x1b400d89d90e1e 0xd4401a82c7137a 0x5c03b804111fa 0x237a01dc0031402))) (q (q (w 0x2d0c0ce84a704ce 0x279433e8a010096 0x67c165801e8097 0x12c03084c90b12) (w 0x7fc42788670bce 0x19f4586889b113a 0x279402485a317ae 0x27ec4f783510076)) (q (w 0x1b400d89d90e1e 0x1dc02088fd137a 0x7e0018a01002e 0x20454a811d0705) (w 0x325201dc74d019e 0x233c1b286f31b16 0x12e3a68a5d0156 0xb6c041865b04c1)))) (q (q (q (w 0x1c3c0c0809702a6 0x16ca040c0e30f82 0x1bcc25f838905b6 0x37c040834508b6) (w 0x20c43df884100fe 0x145467f85911076 0x6fc45f847b0096 0x1c3c2c289ef1326)) (q (w 0x280451d88df11fa 0x2fbc00189bd00ce 0x27ec4ec85a315f6 0x377425b83fa80cf) (w 0xd640dd407f8156 0x14ec64081c7196a 0x2b9c027807f19fe 0x4a4661812b076e))) (q (q (w 0x28043a680410036 0x1454417813680ff 0x6fc0258067117e 0xec4f2804900fe) (w 0x280c51d808511be 0x6c4fd8585003e 0x1dc02089bd00da 0xbe40018a01002e)) (q (w 0x6fc40d80c2802f 0x75c45f846100e6 0x20bc28a8d370b26 0x1b40628601015e) (w 0x23f404388df033a 0x161406c89ad0146 0x7e05188fd06a2 0x58c0fc8b370265)))))))) (q (q (q (q (q (w 0x7c03b80530472 0x28c06289bd0ee6 0x85a00fc003018e 0x20845d98c4f08da) (w 0xe5c03c83ab07a2 0x26f44c989ad01b2 0x540fc403b8b0a 0x14c0e58239023e)) (q (w 0x2794495803b00ee 0x67400f8a0303a2 0x1b447e89d911be 0x31405180c7010e) (w 0x563538003137a 0x5e500801705f2 0x7e0d581b701e9 0x5244ec80211999))) (q (q (w 0x8638e89ef0032 0x14844818a210d89 0x7ec06480228077 0x32bc17b89d9117e) (w 0x4240d48b7b0cae 0x28341a8851d1142 0x48c67888fd16ce 0xc1c38e89ef1326)) (q (w 0x23e44f280210e1a 0x11d401d88df01ee 0x7c163854b135a 0x161400189bd01b2) (w 0x8e05d81b28043 0x34da007c145001e 0x1cc45f8a0d14de 0x161406c89ad0042)))) (q (q (q (w 0x23f400189bd0a96 0x152c01d88df001e 0x161400189bd01b2 0x652010c9fb135a) (w 0x10e4351888b0a0e 0x13e446681f10f3a 0x3f41d080390b4a 0x5741d780288097)) (q (w 0x276431e86570b46 0x161400280fb0096 0x1244f2870d0eae 0xf32002c8df13f6) (w 0x27445f81a105d6 0x37c076812d0476 0x33c40918193032e 0x27ec46f8521000a))) (q (q (w 0x161400189bd01b2 0x5a418b8110800b 0x1bfc466835f02e2 0x294427c888b0de2) (w 0xe42d2808d011e 0xe634a80fd0742 0x1ec445484ab01c9 0xb0c1fe8beb103a)) (q (w 0x57428681d90716 0x276431e86570b46 0x33c408980190072 0x140a680f70246) (w 0x1c343ab89ef1326 0x150c23a858501b2 0x27ec024854d11fa 0xc4de89e50756))))) (q (q (q (q (w 0x19446f4039935a 0x245c41a81390d02 0x20044038193143e 0x3e41f1810f1006) (w 0x364386899300aa 0x26f41d584750b0a 0x12401c89ad0006 0x23f42a189fb13ca)) (q (w 0xe600189bd0a9a 0x12605d80eb09d9 0x12401280b70221 0x961ad81870276) (w 0x26f42a6804111f9 0x1d045ac40498006 0x237c3c885210342 0x64c0cb8139015a))) (q (q (w 0x1c039810f117e 0x1e024870d01f2 0x161406c80390e5a 0x150c4fd89ad08ea) (w 0x153447e835b0356 0x845018003137a 0x1ac6784039802e 0x286c143875e8093)) (q (w 0x1b14418882f143e 0x23c21d888a8097 0x33c401681750366 0x372012c1ab004a) (w 0x4e40d98a69004e 0x48c07c84b11762 0xc0d58695004a 0xdba012c0f70e5a)))) (q (q (q (w 0x237c0db83730046 0x27ec562804b0a42 0x8e00189bd0e1a 0x8c06d80b703c9) (w 0x2b14025852111be 0xc4de870d13f6 0xc4de80d9135a 0xe40108a030b0a)) (q (w 0x11ec0ef4021802e 0x237c45f85210052 0x8e0cc81b7037e 0x1ec23080bf117d) (w 0x20dc58d8591026e 0xa444988910f7e 0x237c0238521033a 0x330c06f80f70232))) (q (q (w 0x1534011812b0252 0x1044ec88fd0cae 0x1dc00189bd0036 0x8600b89fb0042) (w 0x2442228bc30151 0x20dc1cb84d50aa6 0x224450d8a3f05fe 0x264c2908903110e)) (w 0x8642c280d9135a 0xc4de8a030a96 0x47 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(1,14429388853),(2,104913370770437738306645677873225248201633000620925750558010548264),(3,12806807959864702399080953531355774395992785525682472254611496),(4,9408924972111030304968),(5,14832746653),(7,10671595560),(8,15101034672),(9,249),(10,626472622171089654920948023318),(11,74957976149122574425956374),(13,1876169),(14,2576175539736011340464121482543136),(15,74959341239724623514050648),(16,614090799462380953943501242390),(17,42208019398966583652699114382007967766),(18,42374172975220695512412268717047980072),(21,479158783378285007951659628598311279566888),(23,1148556459619655720),(25,594278926082371301625245606023),(26,1753207),(27,140204712386600),(29,2576175538829316984760347916673053),(30,1117019159009239113),(31,1044931881714384936),(32,136350113267832),(33,1085494515534463016),(34,42041865998562828561524834817962606632),(36,614084756272399184558568701992),(41,132506789158952),(43,126034243265919892595023877),(44,140202833682592),(45,13490167848),(46,1199858330034228761589530857070859746774304610026299180978466638307350),(47,22655661831973365023016800918246886209456112402454),(48,1551071083998683550694237386460611028052585301854489141270),(49,2182459247749994471302216481985059229477686962988821889060),(52,68626101373391015024670834322307432470),(54,76473708216171143212228648),(56,106389641527145573938094097),(57,9731907624),(58,9408974517200865165365),(59,13490004008),(60,3579060206902842753046),(62,210015244501051),(63,5172628539734106795375692373524600),(66,77078356169892591716073505),(69,41210956469836789835163795953797373992),(72,14093884498192559169583),(74,2072801),(77,389300641935232441916208542080267184160785),(79,34714098538968011726871047799312283659025928044584),(80,345764107516461582118808967110381446242440),(81,16980517023),(84,277332120254960645426268094510),(90,9335097462319832473640),(91,11879686184),(92,1085481869137510536),(93,11879702568),(94,140202833838299),(96,11879456808),(98,16174686248),(100,128108608659496),(102,132506789404712),(103,128108608430120),(106,87971467427863),(108,1117015866312695895),(109,17114325164),(112,4868332964281059952613237246247048),(115,128104984256552),(116,5030582332148317028609694951989368),(119,127004801294376),(120,502276381980417758610878839767591945420804),(124,9799016488),(128,2393596711475411674332647733452814),(129,1044931881714614312),(136,12483674284),(139,792724804889280552),(141,1085478024404041768),(142,1067480666646577192),(143,8560325195776761331845),(151,15100583976),(155,106389641527148872808505361),(158,8080520668986331078804),(159,12819202207),(163,8781695141206379520040),(164,127008962027560),(167,262474118076921284249331556358),(170,675614167583227934),(175,8892371071810090893352),(178,13577312602188096708653),(179,1076447732250574991),(181,105015240130715),(182,314468809833471633322033012780),(183,14161658060),(185,855787293830684712),(188,564553856996624082707566469160),(196,544751350430150354575589302420),(197,126035128867289459990233148),(198,10000416902),(205,132504910110760),(209,104466222547101),(211,95043005503189821555879151950609895396460408242274336),(215,140204578291884),(217,12685000861),(220,1843357),(221,16980091054),(222,131956765106377),(224,140200350318737),(226,1843241),(229,9408924972659309617328),(230,123709823770784),(238,2535603292888472296343975930495036),(242,17114202269),(252,1026915284114505781),(265,126455515504774),(268,139654620700759),(269,314474553264218049225999769629),(284,1044931881580167208),(285,131951194325124),(293,6936696433977169444957),(302,8707908163813708087502),(310,108313439240333),(313,77078171598917448884289656),(329,1032478869355459468289835966483),(330,14130777986341253455932),(343,136349442162808),(356,6936876266711183307981994496401430),(363,76171219038349435975631013),(377,1787976885251268612),(378,103367511445551387431854102),(383,124826276843654475745517590),(386,12617996333166656823303),(387,309520072249205631669158674492),(394,5152346127108546462809597175119945),(404,1117016417478754424),(408,139650795937950),(417,9298010295745312423989),(421,67102393593621030745907342),(430,77077212197062438848536726),(440,63473212927221097213739597996503384068),(449,9335178533160573436076),(456,6653432566578965880628686281580614),(457,1540282755513507859),(459,6937198167393267421107041015103510),(475,117658482884741),(498,245448422574926069058715598029328151317532899547348996),(507,10738647187),(514,15053020595190753755202),(518,106390158035981836896362576),(521,106390158108042179981795401),(531,1052281677784264068520481103889),(547,124826276857160326758129737),(557,1148557009710866622),(559,631424986976000288374280937622),(565,103367843577020005286076438),(579,10738704520),(618,12617996333166656798742),(620,13490110609),(625,279808000370424893023302664236),(626,15385147571205036466236),(667,13490184327),(694,314470019017617729175188652064),(768,124826276771591933837950998),(785,138003474841748),(802,279807395833728110513388732462),(806,7637744766371566289032),(807,309519165997544756919495245870),(865,14093884496543895789647),(866,106389641527148872808988745),(900,9113547359708362563741),(924,106389641527148872540069905),(944,1711436585126035516),(945,63143218449827566906698596972170543164),(957,1720444884026638398),(972,1823994134176776196),(978,3547445),(985,3350805),(996,3547423),(997,9076843046387410583591),(1000,626473226597592412882832957588),(1002,14942340130748496445506),(1003,1819512527466643500),(1010,119688342123810798424244268),(1018,3252549),(1019,14020088509750529450013),(1026,3449161),(1027,3481929),(1031,14610298737421724516418),(1039,3449175),(1041,3514711),(1051,3514721),(1056,3416421),(1068,562167573919705870970982284226597272862724),(1075,3481969),(1093,1117012568181407864),(1099,14020088513050473963580),(1124,631425591254555267487008948396),(1148,4685981958111478079561),(1159,279805582297442755326731616278),(1189,14093884498192559169598),(1215,262470492037476332793191841836),(1283,279805582297442758076450619465),(1288,1720444882952806462),(1293,3383639),(1294,1720444885033295903),(1295,3416445),(1301,140203706269907),(1309,17114833053),(1311,3383679),(1313,314474553190408551085338230815),(1326,140204712886460),(1354,140204713017532),(1360,9150233644883486449693),(1378,16644751479),(1383,17114202271),(1386,14094852773211552800799),(1395,1116972980930379896),(1435,117658348609669),(1444,2109610786955935926285395525107720),(1452,2535603292888472287334577115463712),(1459,38388006895682650980876319),(1465,15101051056),(1469,3547447),(1472,9371950409823261671582),(1479,2292184663456931943283924251574304),(1482,66497856797758229383905413),(1494,38388006981251043833643039),(1496,8117414157133750182035),(1497,240188780625143531241661005846),(1503,14020088513050473963612),(1526,14093884482799195054142),(1551,11208491143),(1553,1720444885033213983),(1564,66497856775238581576958099),(1583,75564874335441879278280861),(1595,812122821762932697843544236040),(1623,106390158108042179712901137),(1626,140201759989950),(1629,9408979024650863870072),(1633,10738622600),(1656,1116980128896811128),(1660,9150598490336890331256),(1661,87971467542664),(1686,594281344819589377503037358216),(1689,15101313232),(1691,106389051217824415410806801),(1693,14093884498194169970782),(1704,981886983952621719),(1708,9150666049822886010953),(1710,15101313244),(1716,9408956494009484279928),(1730,15100706952),(1746,1116979577060253719),(1778,14905446626656480772125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2507515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3941c885cf0525 0x96c3d987f505be 0x5b4202880f0cc6 0x1d744a58d3b0d86) (w 0x1e9450f8807113e 0x209440e88211046 0x27bc4c983ab072e 0x161406c89ad0e1a)) (q (w 0x1d0c00189bd0a96 0x6cc5ca4027858e 0x279406680430472 0x12445f8477004e) (w 0x26b428a85170a3a 0xc4de82191406 0x3dc0918cf10032 0x314567802311be))) (q (q (w 0x2162013c1ab0d4e 0x1d7c4438a1b072e 0x48c6788019004e 0x3644d6870d1326) (w 0x26f42a581ab0b0a 0x3dc50187430006 0x314567802311be 0xce413640278d4e)) (q (w 0x12c45d884c102ea 0x14540ee40298272 0x1cc45f84770052 0x1c3407b802701f2) (w 0x6ac2c280d9135a 0x1d0c00189bd0a96 0x2b3c01188df1406 0x8e2013c6a7018a)))) (q (q (q (w 0x334348800905ae 0x9c406d4009818a 0x6fc0e080b906e6 0x16342308477117e) (w 0x27941cb8a1b105e 0x3644d680c50012 0x1d8a004c585137a 0x279437180cd0d22)) (q (w 0x287c50d839709ae 0x11dc2c68831105e 0x2403988bf158a 0x1d5c290819d0046) (w 0x26b406286a70e1a 0x23f42a6858501b2 0x2600189bd004e 0x8e411889f1439))) (q (q (w 0x6cc0778c3915cd 0x334021803f166e 0x314011839713ca 0x23f42a6858501b2) (w 0x26f40db80f70246 0x68c0b8864c8047 0x290c0cf8345117e 0x8c28a800b003a)) (q (w 0x16144de80d9018a 0x3140f2401d91fa 0xbfc04880a88047 0x20bc28e83ab147e) (w 0xc1c5ac80791766 0x153423b819f1a6e 0x1cc00e402d8e86 0x8c501802d117e))))) (q (q (q (q (w 0x9c47e800911be 0x26f44c989ad01b2 0x1a9c38685850006 0x153410d88de8013) (w 0xc4de82191406 0x740db8486803b 0x2403b804111fa 0x232408e86c6803b)) (q (w 0x144a013c0c50d22 0x50c093811b0972 0x84c006804d00a2 0x9ac363836d0f0a) (w 0x47c0fc8241023a 0x222c0b78753004e 0xfc001801b0336 0x3140e580770472))) (q (q (w 0x74011807500a6 0x8400480770082 0x2617c80170eae 0x1bc67883f715cd) (w 0x360d580410a6e 0x5e50080371b49 0xdbc1b980bb0375 0x169c06480b5027e)) (q (w 0x1cc050401d8356 0xf941ea85ae8043 0x1f426986e10c8a 0x2014508877917da) (w 0x15c50d8a3f088e 0x20bc41982f11082 0x8445f87391062 0x264c1b581bb04ee)))) (q (q (q (w 0x161406c810513de 0x8645018a0100da 0x41c4d68475002e 0x26f408588fd0356) (w 0x1f5a010c70f0006 0x1a143cc86b50cb6 0x20d45c7805710ce 0x1ce40d083031062)) (q (w 0x2ec05b88bf0222 0x27bc4c982a10182 0x161400189bd01b2 0x48a013c9ad08ea) (w 0xb60398033055e 0x15c51f868506e1 0x684418882f0ada 0x93c01688bf0e72))) (q (q (w 0x9c0108345027e 0x3644f7899311be 0x434083847500da 0x746ac89d90356) (w 0x23e44f2810b11fa 0x26f400b89fb1406 0xc2c281051402 0x3e40914021935a)) (q (w 0x14fc07b8bb10067 0x23f40d58021067a 0x280408289bd0216 0x28c6d240218006) (w 0x26f40048a010042 0x3c46f40218006 0x27ec501854b0076 0x2d22007c003137a)))))) (q (q (q (q (q (w 0x1402a80731542 0x11d40d588df0a42 0x161406c800f06b6 0x27941d589fb007a) (w 0xc4de8543135a 0x4e407c8cfa800b 0x6ac2a18193000a 0x26f406c800f06b6)) (q (w 0x164d685850006 0x162c50384e51061 0x1cc014403988ea 0x237c07b812301f2) (w 0xa60d585150a42 0x26b44f280050071 0xa4386858501b2 0x1600189bd13f6))) (q (q (w 0x11d40d58543000d 0x3c396835b13f6 0xc4de80d90042 0x64a003c9ad0b0a) (w 0x97411d85730282 0x179417980ef0032 0xe9c2d380c9101e 0x117c26989d9074a)) (q (w 0x1b8c32a86570cba 0x286c3af87610e82 0x162c418882f143e 0x143968007060e) (w 0x27ec23a800f06b6 0x3644d689ef1326 0xa40d5870d0b0a 0x2401a81050042)))) (q (q (q (w 0x252a002c003137a 0x1d7c4438a3f05e2 0x2b3c501854b0e86 0xc4de8005018a) (w 0x41401080290e1a 0xc4de8da50012 0x1046d240058012 0x1e03b8003137a)) (q (w 0x1617c8009000a 0x164c3ea8447105d 0x5646f2851f0a32 0x69a004c4750a96) (w 0x56428f8519069e 0x152c18d83210012 0x188c3e8400988ea 0x660bd81490062))) (q (q (w 0x3dc5d88cf10065 0xa6420880e08043 0x48c18781111aa2 0x1cc06081730112) (w 0x20bc6574031836e 0xc40858601117e 0x6401088fd06a2 0x6dc07b817b02ee)) (q (w 0x264c28a800911be 0x364002831913de 0x23e44f2854b0b0a 0x280c00189bd13f6) (w 0x1140314009935a 0x19ec37383a500ba 0xbd426b84d5069e 0x264c30082ff08d6))))) (q (q (q (q (w 0x27ec22388f913ca 0x23f42a5807d135a 0x161406c8a3f15aa 0xce50d8003137a) (w 0x15c3bd82f30fc9 0xb41b588bf068a 0x27bc4c988df004e 0x1f418283930632)) (q (w 0x5944ec81ab0a96 0xcc082801d1ab2 0x23f410c88311082 0x286c06c8a3f15aa) (w 0x161447c89e5105e 0x20d4433800508ea 0x26b44fd80090826 0x7600189bd1406))) (q (q (w 0x14fc07b80190041 0x2b5447e81ab003a 0x104c4178a1b147e 0x36400283190012) (w 0x27ec47c89e50b0a 0x26b45018003137a 0x3dc1258b668013 0x237c47e833102d6)) (q (w 0x7c007836f06ea 0x11d40048a01064a 0x364002831913f6 0xc4de89ad0b0a) (w 0x369400a40099406 0x3e00189bd0146 0x103428a81890051 0x237c07b813d0116)))) (q (q (q (w 0x252c44f8837064a 0x36400f836b068a 0x1418c80c50b0a 0x240078a010a96) (w 0xc4de8a03135a 0x2794039815e802b 0xbdc1cb88bf03f6 0x5447e810b1a6e)) (q (w 0x227c5bd881f106e 0xd144a588a11136 0x3c500801f06d6 0xc641638009018a) (w 0x161406c89ad000a 0x26f4501854b0432 0x60a004c2f90006 0x116c1a282f7029e))) (q (q (w 0x20ec3968b7b0f92 0x243c2c883ad13ca 0x21403688fd1766 0x28044f78037002e) (w 0x26b44fd82f908ea 0x297428a858501b2 0x237c190831b137a 0x32ec1638ac51476)) (q (w 0x280400180050632 0xbe400740158012 0xa200aca01002a 0x6dc18c851501d2) (w 0x5e002832511be 0xd743c881670695 0x279400580248033 0x286c06a8003072e))))))) (q (q (q (q (q (q (w 0x150c2bd86c5105e 0xb4407c80170032 0x44409d8c5f0e12 0x5cc05d80b7035e) (w 0x26b418c835b06d6 0x6dc004858501b2 0x1400a832511be 0x5fa005c003137a)) (q (w 0x20ec4bf87c90132 0x22fc0cf807100f2 0x5dc0bd812d0062 0x145428b851d01ee) (w 0x3644d689ef1326 0x15344fd81b70b0a 0x1f2c17b401791fa 0x27641a680c90b4e))) (q (q (w 0x1cb43ad8bbf0c9e 0x279437183a5074e 0xe5c17a84d709aa 0x20bc5bd8a1f1436) (w 0x5c362883b1062 0x264c56282c70216 0x161406c89ad0632 0xc8c18e870d0012)) (q (w 0x1400a832511be 0x27ec00588fd0a9a 0x2e17c8003137a 0x237c00582f90045) (w 0x140048015064a 0x237c38480188013 0x2dc19281af0222 0xdac50080c10176)))) (q (q (q (w 0xd6c0d58319006e 0x280c2a688fd05f2 0x150c00189bd0a96 0x34004400b800a) (w 0xac034882e801b 0xd4402f8061019e 0x23f400589fb058e 0x6c4ec870f001a)) (q (w 0x26f410c8a031402 0x5600480070006 0x51c69684510801 0x330c0678119009e) (w 0x17c00a80610252 0x2c2c288bf033e 0x1c3c4de800d11fa 0xc500801b13b2))) (q (q (w 0x280c004800700ee 0x1340bc400793f6 0x330c1b581190662 0x6fc06084d9076e) (w 0x1418c8077000e 0x24001801b001a 0x20dc09b400785f2 0xd1417b88bf0fe2)) (q (w 0x1fc1b681fb037e 0x237c4fd8077022e 0x9bc52e85151476 0x6c3a6838304d2) (w 0xbe45008ac5152a 0xc6400382c70216 0xc4de8009000a 0x1e00688fd0016))))) (q (q (q (q (w 0x16a005c077090d 0xc9446f800905f2 0x22003c005000e 0xc9446f81b70016) (w 0x280400780068013 0x24002400785f2 0x632002c2f9000e 0x554092800781da)) (q (w 0x4bc0e1817d19e2 0x2e0404f4009939a 0x1e9450f859d039a 0xc5445088990a2a) (w 0x280c2ad8c23175a 0x70c1638003137a 0x273404a8a010e1a 0x45a005c8fd000a))) (q (q (w 0x3b400380f9183e 0xf42718100800f 0x264151872d13ca 0x1b8432e864f0f0e) (w 0x1fdc3af87610e82 0x132c63b400d9326 0x7ec08185eb07be 0x22345bd880505ee)) (q (w 0x1541c4800d1126 0x9ac0038d85097e 0x36c12780b70022 0x32d451588bf068a) (w 0xca4230845119f2 0x357469985150a4e 0x2b142a185550ab2 0x42c38681c3058e)))) (q (q (q (w 0xc00589bd11fa 0x28041928009135a 0x3e00289cd012a 0x1bf42e480e704b9) (w 0x9ac06d40158976 0x70c5b98011000e 0x3c437182c8800f 0x62c02b8a1b112e)) (q (w 0x1ad44318861143e 0x544ec8d590cae 0x22fc26180070542 0x35a467c8429085a) (w 0x167405e81cd08c2 0xc4de89ef0b42 0x280419289fb0386 0x5600289cd012a))) (q (q (w 0x363af87450019 0x1f2404d865d084d 0xe240068893111e 0x93c05b8007097e) (w 0x28ac45f834501b6 0x11842288cf9196a 0x14bc21e856904e6 0x5428a85270652)) (q (w 0x264c4d6800b001e 0x1c340e18ac513de 0x254500832513f6 0x2447e810b139a) (w 0x1e00189bd000a 0x280a005c2951845 0x6f44ec800b00b2 0x26f400488fd000e)))))) (q (q (w 0xc944fd81c30006 0x144e680951402 0x6e44e6400391be 0xe0028003000f) (w 0xc241a180090661 0x314008809516e6 0xbc00289cd0006 0x144e68003012a)) (w 0x27340e28005000e 0x417d8013000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h27 h28 h64 h76 h91 h96 h106 h108 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z956 27),Z4165,(R u27 Z956 27),(R u27 Z956 27)⟩,(R Z1869 u108 108),Z2658⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,(R u21 Z1141 21),Z2044,Z2813⟩,⟨⟨(R u106 Z504 106),Z3980,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨Z747,Z4087,Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),Z2432,Z3251⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R u37 Z1910 37),Z2680⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1182,Z2061,Z2852⟩,⟨⟨(R u76 Z602 76),Z4002,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1517,Z2345,(R u57 Z3013 57)⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,(R u106 Z1758 106),(R (R Z2487 u108 108) u128 128),Z3330⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2697⟩,⟨⟨Z403,Z3917,Z403,Z403⟩,(R u96 Z1228 96),(R (R u106 Z2168 106) u122 122),Z2901⟩,⟨⟨Z657,Z4020,Z657,Z657⟩,Z1545,Z2379,Z3105⟩,⟨⟨(R u76 Z821 76),Z4132,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1801,Z2586,Z3460⟩⟩,⟨⟨⟨Z174,Z3826,Z174,Z174⟩,Z1102,Z2011,Z2770⟩,⟨⟨Z465,Z3960,Z465,Z465⟩,Z1319,Z2213,(R u57 Z2923 57)⟩,⟨⟨Z697,Z4040,Z697,Z697⟩,(R Z1605 u91 91),Z2412,(R Z3182 u64 64)⟩,⟨⟨Z901,Z4149,Z901,Z901⟩,Z1842,Z2642,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u101 Z1890 101),Z2662⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,Z1154,Z2048,Z2824⟩,⟨⟨(R u27 Z529 27),Z3984,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u85 Z1475 85),(R u101 Z2313 101),(R u57 Z2950 57)⟩,⟨⟨Z762,Z4092,Z762,Z762⟩,Z1712,Z2453,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u101 Z1932 101),Z2684⟩,⟨⟨Z346,Z3899,Z346,Z346⟩,(R Z1203 u32 32),(R u57 Z2076 57),Z2860⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4006,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R Z1521 u32 32),Z2358,(R u121 Z3027 121)⟩,⟨⟨(R u76 Z808 76),Z4109,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1771,Z2537,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u37 Z1974 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3943,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1245 57),Z2172,Z2908⟩,⟨⟨(R Z669 u69 69),Z4025,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1566 27),Z2387,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1813,(R Z2592 u122 122),Z3467⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3830,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1106 85),Z2020,Z2791⟩,⟨⟨(R u76 Z486 76),Z3964,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1338 u92 92) u122 122),(R Z2218 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z706,Z4044,Z706,Z706⟩,(R u96 Z1646 96),Z2416,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z923,Z4153,Z923,Z923⟩,Z1848,Z2646,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z986 u91 91),(R u101 Z1895 101),Z2666⟩,⟨⟨(R Z296 u69 69),Z3878,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),Z2053,Z2837⟩,⟨⟨(R u76 Z542 76),Z3992,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1488 85),(R u101 Z2322 101),Z2999⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,(R Z1737 u42 42),(R Z2459 u64 64),Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2688⟩,⟨⟨(R Z352 u69 69),Z3905,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1217 96),(R u121 (R u106 Z2100 106) 121),Z2882⟩,⟨⟨Z621,Z4010,Z621,Z621⟩,Z1533,(R u106 Z2367 106),(R u121 Z3039 121)⟩,⟨⟨Z812,Z4113,Z812,Z812⟩,Z1785,Z2563,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),Z2188,(R u57 Z2914 57)⟩,⟨⟨Z675,Z4029,Z675,Z675⟩,(R u27 Z1572 27),Z2392,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4140,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1820,Z2615,Z3519⟩⟩,⟨⟨⟨Z183,Z3839,Z183,Z183⟩,(R u85 Z1110 85),Z2026,Z2796⟩,⟨⟨(R u106 Z495 106),Z3971,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u28 (R u27 Z1347 27) 28),Z2228,(R u121 Z2936 121)⟩,⟨⟨Z717,Z4048,Z717,Z717⟩,(R (R u96 Z1656 96) u128 128),Z2421,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z928,Z4157,Z928,Z928⟩,Z1856,Z2650,Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3680,Z35,Z35⟩,(R u28 Z994 28),(R u101 (R Z1904 u69 69) 101),Z2676⟩,⟨⟨Z308,Z3882,Z308,Z308⟩,(R u85 Z1169 85),Z2057,Z2841⟩,⟨⟨(R Z564 u91 91),Z3998,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1500,Z2333,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,(R u106 Z1753 106),Z2476,Z3325⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,(R Z1041 u92 92),(R u101 Z1940 101),Z2692⟩,⟨⟨Z397,Z3911,Z397,Z397⟩,(R u96 Z1223 96),(R u106 Z2161 106),Z2892⟩,⟨⟨Z645,Z4014,Z645,Z645⟩,(R u96 Z1540 96),Z2371,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u76 Z816 76),Z4128,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1797,Z2577,Z3451⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,(R u21 Z1082 21),(R u101 Z1997 101),Z2765⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 Z1299 28),Z2194,(R u57 Z2918 57)⟩,⟨⟨Z687,Z4033,Z687,Z687⟩,(R u96 Z1588 96),Z2400,Z3167⟩,⟨⟨Z883,Z4145,Z883,Z883⟩,Z1828,Z2620,Z3525⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,(R u21 Z1130 21),Z2030,Z2804⟩,⟨⟨(R u76 Z499 76),Z3976,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u28 (R u27 Z1396 27) 28),Z2276,(R u121 Z2940 121)⟩,⟨⟨Z721,Z4083,Z721,Z721⟩,(R u37 (R u1 Z1666 1) 37),Z2427,(R Z3234 u64 64)⟩,⟨⟨Z934,Z4161,Z934,Z934⟩,(R Z1865 u108 108),Z2654,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z4166,Z959,Z959⟩,(R Z1870 u108 108),Z2659⟩,⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),Z2045,Z2814⟩,⟨⟨(R u106 Z505 106),Z3981,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1447,(R u101 Z2307 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,(R u101 (R u65 Z1698 65) 101),Z2434,Z3253⟩⟩,⟨⟨⟨Z61,Z3722,Z61,Z61⟩,Z1018,(R u37 Z1911 37),Z2681⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,Z1192,Z2062,Z2855⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4003,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1518,Z2349,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z805,Z4106,Z805,Z805⟩,Z1761,(R u57 Z2490 57),Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3778,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z2698⟩,⟨⟨Z404,Z3940,Z404,Z404⟩,Z1231,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2904⟩,⟨⟨(R Z665 u69 69),Z4021,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1551,Z2382,(R u57 Z3106 57)⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z4133,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,Z1808,(R Z2588 u122 122),Z3463⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3827,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1103 85),Z2016,Z2771⟩,⟨⟨Z476,Z3961,Z476,Z476⟩,Z1331,Z2214,(R u57 Z2924 57)⟩,⟨⟨Z698,Z4041,Z698,Z698⟩,(R u96 Z1634 96),Z2413,Z3183⟩,⟨⟨Z903,Z4150,Z903,Z903⟩,Z1843,Z2643,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1891 101),Z2663⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,(R u85 Z1156 85),Z2049,Z2829⟩,⟨⟨(R u27 Z531 27),Z3989,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1481 85),(R u101 Z2316 101),(R u57 Z2951 57)⟩,⟨⟨Z765,Z4093,Z765,Z765⟩,Z1724,(R Z2456 u64 64),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u101 Z1933 101),Z2685⟩,⟨⟨(R Z348 u69 69),Z3900,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1213 96),(R u57 Z2080 57),Z2862⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4007,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u96 Z1527 96),(R u106 Z2361 106),(R u121 Z3028 121)⟩,⟨⟨(R u96 (R u76 Z809 76) 96),Z4110,(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,Z1773,Z2541,Z3380⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),Z1983,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z429,Z3944,Z429,Z429⟩,(R u57 (R u27 Z1248 27) 57),Z2175,(R Z2909 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4026,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2388,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4137,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1814,(R Z2593 u122 122),Z3500⟩⟩,⟨⟨⟨Z179,Z3831,Z179,Z179⟩,(R u85 Z1107 85),Z2021,Z2792⟩,⟨⟨(R u76 Z488 76),Z3967,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1339 u122 122),(R Z2219 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z713,Z4045,Z713,Z713⟩,(R u96 (R Z1653 u92 92) 96),Z2417,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,Z1850,Z2647,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z988 u91 91),(R u101 Z1896 101),Z2667⟩,⟨⟨(R Z297 u69 69),Z3879,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),Z2054,Z2838⟩,⟨⟨(R u76 Z543 76),Z3993,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1490 85),Z2325,(R u57 Z3000 57)⟩,⟨⟨Z773,Z4097,Z773,Z773⟩,(R u106 Z1749 106),(R Z2460 u64 64),Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2689⟩,⟨⟨Z370,Z3906,Z370,Z370⟩,(R u96 Z1219 96),(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,(R u96 Z1537 96),(R u106 Z2368 106),Z3052⟩,⟨⟨(R u96 Z813 96),Z4124,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1787,Z2565,Z3420⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3951,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u91 91),Z2191,(R u57 Z2915 57)⟩,⟨⟨Z676,Z4030,Z676,Z676⟩,(R u96 Z1582 96),Z2394,(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4141,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1821,Z2616,Z3521⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3854,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),Z2027,Z2797⟩,⟨⟨(R u76 Z496 76),Z3972,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u28 (R u27 Z1349 27) 28),Z2229,(R u121 Z2937 121)⟩,⟨⟨Z718,Z4049,Z718,Z718⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2424,Z3211⟩,⟨⟨Z929,Z4158,Z929,Z929⟩,Z1857,Z2651,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1006 28),Z1905,Z2677⟩,⟨⟨Z309,Z3883,Z309,Z309⟩,(R u85 Z1170 85),Z2058,Z2842⟩,⟨⟨(R u76 Z592 76),Z3999,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1506,Z2339,(R u57 Z3010 57)⟩,⟨⟨Z779,Z4101,Z779,Z779⟩,Z1754,(R (R Z2482 u108 108) u128 128),Z3327⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,(R u21 Z1049 21),(R u101 Z1941 101),Z2693⟩,⟨⟨Z399,Z3913,Z399,Z399⟩,(R u96 Z1225 96),(R (R (R u106 Z2164 106) u108 108) u122 122),Z2895⟩,⟨⟨Z647,Z4015,Z647,Z647⟩,(R u96 Z1541 96),(R u106 Z2372 106),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u96 Z817 96),Z4129,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1798,Z2579,Z3452⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z2766⟩,⟨⟨(R u65 Z450 65),Z3956,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1302 28),Z2195,(R u57 Z2919 57)⟩,⟨⟨Z694,Z4036,Z694,Z694⟩,(R u96 Z1589 96),Z2401,(R Z3179 u64 64)⟩,⟨⟨Z896,Z4146,Z896,Z896⟩,Z1839,Z2630,Z3534⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,(R u21 Z1131 21),Z2031,Z2806⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3977,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u28 (R u27 Z1398 27) 28),(R u37 Z2278 37),(R u121 Z2941 121)⟩,⟨⟨Z723,Z4084,Z723,Z723⟩,(R u37 (R u1 Z1672 1) 37),Z2428,(R Z3235 u64 64)⟩,⟨⟨Z936,Z4162,Z936,Z936⟩,(R Z1866 u108 108),Z2655,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,Z4167,Z968,Z968⟩,(R u37 (R Z1888 u5 5) 37),Z2660⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,(R u21 Z1144 21),Z2046,Z2815⟩,⟨⟨Z512,Z3982,Z512,Z512⟩,(R u21 Z1449 21),(R u101 Z2310 101),(R u57 Z2947 57)⟩,⟨⟨Z753,Z4089,Z753,Z753⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3257⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R u37 Z1915 37),Z2682⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,Z1198,Z2063,Z2858⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4004,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,Z1519,(R Z2354 u42 42),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u96 Z806 96),Z4107,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1765,Z2511,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3780,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2700⟩,⟨⟨Z405,Z3941,Z405,Z405⟩,Z1235,Z2170,(R Z2906 u128 128)⟩,⟨⟨(R Z666 u69 69),Z4022,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1553,Z2383,(R u57 Z3111 57)⟩,⟨⟨(R u96 Z823 96),Z4134,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1809,(R Z2589 u122 122),Z3464⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3828,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1104 85),Z2017,Z2773⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3962,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R Z1336 u92 92) u122 122),Z2216,(R u57 Z2925 57)⟩,⟨⟨Z701,Z4042,Z701,Z701⟩,(R u96 Z1635 96),Z2414,(R Z3184 u64 64)⟩,⟨⟨Z920,Z4151,Z920,Z920⟩,Z1844,Z2644,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u91 91),(R u101 Z1892 101),Z2664⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,(R u85 Z1157 85),Z2051,Z2830⟩,⟨⟨(R u27 Z532 27),Z3990,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1482 85),(R u101 Z2317 101),(R u57 Z2953 57)⟩,⟨⟨Z769,Z4094,Z769,Z769⟩,Z1728,Z2457,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1031,(R u101 Z1934 101),Z2686⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1215,(R u121 (R u106 Z2093 106) 121),(R Z2880 u64 64)⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,(R u96 Z1529 96),(R u106 Z2362 106),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z810 76),Z4111,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1774,Z2560,Z3403⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3947,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),Z2181,(R Z2910 u128 128)⟩,⟨⟨Z671,Z4027,Z671,Z671⟩,(R u27 Z1570 27),Z2389,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4138,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1817,Z2594,Z3508⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3833,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1108 85),Z2022,Z2793⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3968,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R (R Z1340 u92 92) u122 122),(R Z2220 u108 108),(R u57 Z2929 57)⟩,⟨⟨Z715,Z4046,Z715,Z715⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2418,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z925,Z4155,Z925,Z925⟩,Z1851,Z2648,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u101 Z1898 101),Z2674⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z2055,Z2839⟩,⟨⟨(R u76 Z545 76),Z3994,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1493 85),Z2329,(R u57 Z3001 57)⟩,⟨⟨Z774,Z4098,Z774,Z774⟩,Z1750,(R Z2461 u64 64),Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u92 92),(R u101 Z1938 101),Z2690⟩,⟨⟨Z386,Z3908,Z386,Z386⟩,Z1221,(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨(R Z642 u5 5),Z4012,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1538 96),Z2369,(R Z3073 u64 64)⟩,⟨⟨(R u76 Z814 76),Z4125,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1788,Z2566,Z3446⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1995 101),Z2753⟩,⟨⟨(R u65 Z446 65),Z3952,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2192,(R u57 Z2916 57)⟩,⟨⟨Z681,Z4031,Z681,Z681⟩,(R u96 Z1583 96),Z2395,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4143,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1822,Z2618,Z3522⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3858,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),Z2028,Z2802⟩,⟨⟨(R u76 Z497 76),Z3973,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1358 27),Z2231,(R u121 Z2938 121)⟩,⟨⟨Z719,Z4079,Z719,Z719⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2425,(R Z3232 u64 64)⟩,⟨⟨Z930,Z4159,Z930,Z930⟩,Z1860,Z2652,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z1007 28),(R u37 Z1907 37),Z2678⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,(R u85 Z1171 85),Z2059,Z2849⟩,⟨⟨(R u76 Z593 76),Z4000,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1507,Z2343,(R u57 Z3011 57)⟩,⟨⟨Z781,Z4102,Z781,Z781⟩,(R u106 Z1755 106),(R (R Z2484 u108 108) u128 128),Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z2694⟩,⟨⟨Z400,Z3914,Z400,Z400⟩,(R u96 Z1226 96),(R (R (R u106 Z2166 106) u108 108) u122 122),Z2897⟩,⟨⟨Z648,Z4016,Z648,Z648⟩,(R u96 Z1542 96),(R u106 Z2373 106),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u96 Z819 96),Z4130,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1799,Z2580,Z3454⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3824,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z2767⟩,⟨⟨Z455,Z3957,Z455,Z455⟩,(R u28 Z1304 28),Z2196,(R u57 Z2921 57)⟩,⟨⟨Z695,Z4037,Z695,Z695⟩,Z1595,Z2409,(R Z3180 u64 64)⟩,⟨⟨Z898,Z4147,Z898,Z898⟩,Z1840,Z2633,Z3539⟩⟩,⟨⟨⟨Z258,Z3862,Z258,Z258⟩,(R u21 Z1133 21),Z2042,Z2811⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3978,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u28 (R u27 Z1403 27) 28),(R u37 Z2285 37),(R u121 Z2942 121)⟩,⟨⟨Z724,Z4085,Z724,Z724⟩,(R u37 (R u1 Z1677 1) 37),Z2429,(R Z3236 u64 64)⟩,⟨⟨(R u27 Z945 27),Z4163,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1867,Z2656,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 Z1889 101),Z2661⟩,⟨⟨Z285,Z3873,Z285,Z285⟩,(R u21 Z1145 21),Z2047,Z2823⟩,⟨⟨(R u27 Z528 27),Z3983,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1452 21),(R u101 Z2311 101),(R u57 Z2948 57)⟩,⟨⟨Z761,Z4090,Z761,Z761⟩,(R u101 (R u65 Z1704 65) 101),Z2444,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,Z1931,Z2683⟩,⟨⟨Z344,Z3898,Z344,Z344⟩,Z1201,Z2064,Z2859⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4005,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1520,(R u106 Z2356 106),(R u121 Z3026 121)⟩,⟨⟨Z807,Z4108,Z807,Z807⟩,Z1770,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3782,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,(R u57 (R u27 Z1239 27) 57),Z2171,(R Z2907 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4024,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u27 Z1565 27),Z2385,(R u57 Z3112 57)⟩,⟨⟨Z830,Z4135,Z830,Z830⟩,Z1811,(R Z2591 u122 122),Z3465⟩⟩,⟨⟨⟨Z177,Z3829,Z177,Z177⟩,(R u85 Z1105 85),Z2019,Z2790⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3963,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,(R (R Z1337 u92 92) u122 122),(R Z2217 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z703,Z4043,Z703,Z703⟩,(R u96 Z1640 96),Z2415,Z3204⟩,⟨⟨Z922,Z4152,Z922,Z922⟩,Z1845,Z2645,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z984 u91 91),(R u101 Z1894 101),Z2665⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,(R u85 Z1158 85),Z2052,Z2832⟩,⟨⟨(R u76 Z539 76),Z3991,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1487 85),(R u101 Z2320 101),(R u57 Z2955 57)⟩,⟨⟨Z771,Z4095,Z771,Z771⟩,(R Z1734 u42 42),(R Z2458 u64 64),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1034,(R u101 Z1935 101),Z2687⟩,⟨⟨(R Z350 u69 69),Z3904,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1216 96),(R u121 (R u106 Z2096 106) 121),(R Z2881 u64 64)⟩,⟨⟨Z619,Z4009,Z619,Z619⟩,(R u96 Z1530 96),(R u106 Z2366 106),(R u121 Z3037 121)⟩,⟨⟨(R u96 Z811 96),Z4112,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1782,Z2562,Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3948,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2183,(R Z2911 u128 128)⟩,⟨⟨Z674,Z4028,Z674,Z674⟩,(R u27 Z1571 27),Z2390,(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4139,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1818,Z2595,Z3517⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3835,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1109 85),Z2025,Z2794⟩,⟨⟨(R u106 Z492 106),Z3969,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u28 (R u27 Z1346 27) 28),(R Z2221 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z716,Z4047,Z716,Z716⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2420,(R Z3209 u122 122)⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,Z1854,Z2649,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3675,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u101 Z1901 101),Z2675⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,(R u85 Z1168 85),Z2056,Z2840⟩,⟨⟨(R u76 Z547 76),Z3997,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1496,Z2332,(R u57 Z3002 57)⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,(R u106 Z1752 106),Z2463,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u92 92),(R u101 Z1939 101),Z2691⟩,⟨⟨Z396,Z3909,Z396,Z396⟩,(R u96 Z1222 96),(R u106 Z2152 106),Z2889⟩,⟨⟨(R Z644 u5 5),Z4013,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1539 96),Z2370,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R u96 (R u76 Z815 76) 96),Z4126,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,Z1796,Z2567,Z3449⟩⟩,⟨⟨⟨Z154,Z3820,Z154,Z154⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z2764⟩,⟨⟨(R u65 Z447 65),Z3953,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1293,Z2193,(R u57 Z2917 57)⟩,⟨⟨Z684,Z4032,Z684,Z684⟩,(R u96 Z1587 96),Z2399,Z3158⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4144,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1824,Z2619,Z3524⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3859,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1129,Z2029,Z2803⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3974,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u27 Z1367 27),Z2240,(R u121 Z2939 121)⟩,⟨⟨Z720,Z4080,Z720,Z720⟩,Z1659,Z2426,(R Z3233 u64 64)⟩,⟨⟨Z932,Z4160,Z932,Z932⟩,Z1863,Z2653,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1012,(R u37 Z1908 37),Z2679⟩,⟨⟨Z332,Z3885,Z332,Z332⟩,Z1180,Z2060,Z2850⟩,⟨⟨(R u76 Z596 76),Z4001,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1510,Z2344,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z786,Z4104,Z786,Z786⟩,Z1757,(R (R Z2486 u108 108) u128 128),Z3329⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z2696⟩,⟨⟨Z401,Z3915,Z401,Z401⟩,Z1227,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2898⟩,⟨⟨Z656,Z4017,Z656,Z656⟩,Z1544,(R u106 Z2374 106),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z4131,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,Z1800,Z2583,Z3458⟩⟩,⟨⟨⟨Z173,Z3825,Z173,Z173⟩,(R u21 Z1086 21),(R u101 Z2000 101),Z2768⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,Z1313,Z2209,(R u57 Z2922 57)⟩,⟨⟨Z696,Z4038,Z696,Z696⟩,Z1599,Z2411,(R Z3181 u64 64)⟩,⟨⟨Z900,Z4148,Z900,Z900⟩,Z1841,Z2641,Z3545⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,(R u21 Z1140 21),Z2043,Z2812⟩,⟨⟨(R u106 Z503 106),Z3979,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u28 Z1409 28),Z2299,(R u121 Z2943 121)⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,(R u37 (R u1 Z1678 1) 37),Z2430,Z3237⟩,⟨⟨(R u27 Z954 27),Z4164,(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z1868 u108 108),Z2657,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
