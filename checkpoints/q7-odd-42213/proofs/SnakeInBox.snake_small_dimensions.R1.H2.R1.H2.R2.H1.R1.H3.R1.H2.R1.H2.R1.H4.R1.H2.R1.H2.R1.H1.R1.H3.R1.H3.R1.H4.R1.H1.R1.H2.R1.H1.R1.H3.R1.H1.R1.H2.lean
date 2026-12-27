import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2739443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 123157382692916) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485861384) (lf 108203214782563847118798886)) (node (node (lf 110510650499205) (lf 3408215) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906250925) (lf 15435915366) (lf 15906250925) (lf 15906250925)) (lf 53331750412361) (lf 1925347)) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (lf 99517749035156) (lf 53332287348809) (lf 132507057660081)) (node (node (lf 8117414157133615890572) (lf 10940039198) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325151) (lf 140202833862875) (lf 14020088513050138345532))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 15302418532) (lf 11342766215) (lf 11342766215)) (lf 12175328519692063703106) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 132505178595473) (lf 139104396091597)) (node (node (lf 47830836371463) (lf 109960827043856) (lf 47830836371463) (lf 47830836371463)) (lf 991273) (lf 16846135515) (lf 1007699)) (node (node (lf 1318945) (lf 11274616867) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 8265145767599913156766) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 125357748158536) (lf 128104447402121) (lf 128104447402121)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 927837191354310790) (lf 3195245) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703081) (lf 1728595) (lf 69826438291503)) (node (node (lf 50029859676187) (lf 10201096216) (lf 50029859676187) (lf 50029859676187)) (lf 8389107771) (lf 12839492374438441746460) (lf 8389566565)) (node (node (lf 6509830161) (lf 15435874339) (lf 6509830161) (lf 6509830161)) (lf 8412634141899923931268) (lf 141302345490593) (lf 141304359002337))) (node (node (node (lf 891803995215036551) (lf 3408201) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1532079) (lf 139652339056726) (lf 1532079) (lf 1532079)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (lf 1482931) (lf 14765555860) (lf 62129856946257)) (node (node (lf 15944730714125) (lf 92369446043676) (lf 15944730714125) (lf 15944730714125)) (lf 139100905971869) (lf 9298167940976811278492) (lf 2056315)) (node (node (lf 319523) (lf 13087604776) (lf 319523) (lf 319523)) (lf 127007486173319) (lf 107598678076773038304280612) (lf 3227907)))) (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 15772057652) (lf 125906229502117) (lf 125906229502117)) (lf 128107132035271) (lf 131407277777063)) (node (node (lf 92919001391241) (lf 3539287) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992653) (lf 138553901154406) (lf 12684992653) (lf 12684992653)) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (lf 12752142502) (lf 48934106505241) (lf 9445818464107210014896)) (node (node (lf 86441664369572614550798358) (lf 13087522846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358193) (lf 123710025162911) (lf 141304224653501))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 1597547) (lf 15503581351) (lf 15503581351)) (lf 1925325) (lf 66527500755017)) (node (node (lf 774704907479523460) (lf 3391845) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226767) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 1677910025) (lf 126453501706256) (lf 1677910025) (lf 1677910025)) (lf 4228358203) (lf 9224371956933029675162) (lf 679987)) (node (node (lf 2214846489) (lf 548899) (lf 2214846489) (lf 2214846489)) (lf 55530505183301) (lf 53332690051153) (lf 141304358887615))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 792726454291169416) (lf 131954818023496) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 114908697059465) (lf 3285391) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 1794259) (lf 132507192058063)) (node (node (lf 10404369013426366930962) (lf 123155503644696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8389107765) (lf 14832853149) (lf 8121147495)) (node (node (lf 88521357598865) (lf 1335403) (lf 88521357598865) (lf 88521357598865)) (lf 56630687899719) (lf 1153045214564942032) (lf 141304224751857))) (node (node (node (lf 40133852209157) (lf 3539273) (lf 40133852209157) (lf 40133852209157)) (node (lf 1053944579064430754) (lf 15772418144) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 7449731087) (lf 9150666052579048063176)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 48934106488855) (lf 62129722499121)) (node (node (lf 85837127663780156267462668) (lf 109961632350236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1135011022429847708) (lf 53332690001999) (lf 8523833435)) (node (node (lf 1368227) (lf 125355600674856) (lf 1368227) (lf 1368227)) (lf 8486466154191170060422) (lf 107598678076773038304034852) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128107132035209) (lf 1071984270166999206)) (node (node (lf 7379454313395251101828) (lf 3195229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719399) (lf 16643981419) (lf 3288719399) (lf 3288719399)) (lf 62127843385361) (lf 62129722466349)) (node (node (lf 10537312389) (lf 83572547584016) (lf 10537312389) (lf 10537312389)) (lf 12752142502) (lf 66526963769369) (lf 9445818463007429755056)) (node (node (lf 105014166282383) (lf 125354929586206) (lf 105014166282383) (lf 105014166282383)) (lf 499745) (lf 140202699612375) (lf 1153060609606910140))) (node (node (node (lf 78582687194285503361908741) (lf 3391789) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 26940786663461) (lf 16643981379) (lf 26940786663461) (lf 26940786663461)) (lf 1794243) (lf 62129454227529)) (node (node (lf 43432789811215) (lf 3539301) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688745) (lf 132505178546321) (lf 9298226494919463764140)) (node (node (lf 87971199090824) (lf 138548129792016) (lf 87971199090824) (lf 87971199090824)) (lf 12685107379) (lf 68725718605853) (lf 2056371)) (node (node (lf 2214830105) (lf 13422362659) (lf 2214830105) (lf 2214830105)) (lf 13758963909) (lf 12986944728738600517664) (lf 140203773386943))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (node (lf 1044931881915957384) (lf 123159664394326) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 3408241) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 14698569875) (lf 132507191861423)) (node (node (lf 120407194837147) (lf 15771828248) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 15101304989) (lf 7986798679)) (node (node (lf 123705863938201) (lf 16643981347) (lf 123705863938201) (lf 123705863938201)) (lf 56630687883271) (lf 1153045214564843680) (lf 1157564759124410608))) (node (node (node (lf 79791760533807327459983364) (lf 3260747) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 103367511432038939215151126) (lf 13577312604388730732592)) (node (node (lf 103914386186389) (lf 126454307012636) (lf 103914386186389) (lf 103914386186389)) (lf 8523341871) (lf 69825498701855) (lf 16980598971)) (node (node (lf 55528357437477) (lf 131952670539816) (lf 55528357437477) (lf 55528357437477)) (lf 48933166964805) (lf 1062977070778040516) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 14362894422) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1044945627757707400) (lf 1908841)) (node (node (lf 24740957888517) (lf 3375457) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468967) (lf 17046683755) (lf 7449468967) (lf 7449468967)) (lf 132505178595529) (lf 110016824881924623630434348)) (node (node (lf 47830433718291) (lf 92368640737296) (lf 47830433718291) (lf 47830433718291)) (lf 3557105689) (lf 8255152219) (lf 1007735)) (node (node (lf 999903581619609754) (lf 131951999451166) (lf 999903581619609754) (lf 999903581619609754)) (lf 581699) (lf 122609976598687) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 17046683715) (lf 92919941079177) (lf 92919941079177)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 96217938927759) (lf 3457383) (lf 96217938927759) (lf 96217938927759)) (lf 3288702993) (lf 8855378520966094717072) (lf 62129856897071)) (node (node (lf 87971199090824) (lf 10200834072) (lf 87971199090824) (lf 87971199090824)) (lf 16845889723) (lf 68725718491165) (lf 137454121795762)) (node (node (lf 6509830173) (lf 15033172003) (lf 6509830173) (lf 6509830173)) (lf 125907571875973) (lf 141302345490653) (lf 1153061708313116862))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 1417379) (lf 15772336214) (lf 1417379) (lf 1417379)) (lf 8707854109071898083468) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 3506545) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026328720) (lf 14765670596) (lf 8855513644349823500462)) (node (node (lf 981886983952629915) (lf 139648178307096) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021045) (lf 16980353229) (lf 17181909224)) (node (node (lf 1008894837821505688) (lf 17046683683) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 118210990497927) (lf 8634112179769926238370) (lf 1157563659344281824))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234829) (lf 131956697071716) (lf 7315234829) (lf 7315234829)) (lf 14966972559) (lf 876643)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 14899929298) (lf 141303419363561)) (node (node (lf 121508719763613) (lf 136349911810076) (lf 121508719763613) (lf 121508719763613)) (lf 17114325179) (lf 52232641437727) (lf 2072701)) (node (node (lf 88255274378863047984037892) (lf 12080144436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135164195684672269221896) (lf 1062977070777794724) (lf 3326221))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614661) (lf 108203214755541699262988326)) (node (node (lf 92919001325701) (lf 3424599) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992677) (lf 15772467302) (lf 12684992677) (lf 12684992677)) (lf 62127843434569) (lf 2056427)) (node (node (lf 86321931657349) (lf 3359103) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 66526963769431) (lf 141303419314385)) (node (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (lf 140200551768223) (lf 123710025195679) (lf 14020088509751603462204))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 15435874371) (lf 15503532199) (lf 15503532199)) (lf 1695949) (lf 66528037642343)) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 10256524826167014998022) (lf 117657408552976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 991257) (lf 14832853147) (lf 1007667)) (node (node (lf 18144022470673) (lf 11275624488) (lf 18144022470673) (lf 18144022470673)) (lf 1728707) (lf 9371954918371161129118) (lf 14093884494345342271550))) (node (node (node (lf 13221798021) (lf 3391803) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 32437539397651) (lf 13087473688) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860085) (lf 15101305051) (lf 8389566517)) (node (node (lf 88521357631641) (lf 15436374118) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 141302345474257) (lf 141304358969585))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 1925295) (lf 125359358771296) (lf 1925295) (lf 1925295)) (lf 6375989319) (lf 136905372803241)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 1761367) (lf 62129856946225)) (node (node (lf 51129237069845) (lf 98966515908636) (lf 51129237069845) (lf 51129237069845)) (lf 139100905906333) (lf 1826911) (lf 8523849851)) (node (node (lf 417827) (lf 109962437656616) (lf 417827) (lf 417827)) (lf 127008023044231) (lf 107598382910851810972958756) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565637) (lf 131953475846196) (lf 125905692565637) (lf 125905692565637)) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906349229) (lf 139653412798566) (lf 15906349229) (lf 15906349229)) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (lf 1556658) (lf 66526426882073) (lf 8892402629997261095088)) (node (node (lf 86441664369572614550798350) (lf 109961766567966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 516145) (lf 140202833862863) (lf 141304224522429))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 1925315) (lf 15503515783) (lf 15503515783)) (lf 1695939) (lf 66527500754985)) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 132505178579089) (lf 139104127393965)) (node (node (lf 84628054144109948558278664) (lf 15771762704) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4228341787) (lf 1810525) (lf 111830139851395718072385586)) (node (node (lf 2214846481) (lf 1597475) (lf 2214846481) (lf 2214846481)) (lf 55530236715013) (lf 53332690051105) (lf 141304358756543))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915957412) (lf 136352864600136) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 97317584773263) (lf 3309935) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849705) (lf 1728659) (lf 132507192058031)) (node (node (lf 10404369013426501148690) (lf 125354526933016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094009373) (lf 139103053766813) (lf 8121147479)) (node (node (lf 123705863954585) (lf 1925283) (lf 123705863954585) (lf 123705863954585)) (lf 47833655336967) (lf 1013431976714698912) (lf 141304224751841))) (node (node (node (lf 40134925950981) (lf 3162443) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 100949364644900102929432590) (lf 9150666052579048063144)) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 52232641470487) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736230924) (lf 117658213859356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 69825498701911) (lf 8523833403)) (node (node (lf 1466531) (lf 126455112319016) (lf 1466531) (lf 1466531)) (lf 8486466157489704943750) (lf 128108474425509) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 13422362691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1044949476249747652) (lf 1044962122311188646)) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 16644923512) (lf 7449485359) (lf 7449485359)) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 12147990677) (lf 85771570872336) (lf 12147990677) (lf 12147990677)) (lf 434217) (lf 66526426767385) (lf 1007733)) (node (node (lf 122608365609119) (lf 126454441230366) (lf 122608365609119) (lf 122608365609119)) (lf 1441185969645944864) (lf 122610245099679) (lf 1153060609606779068))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 16644595832) (lf 2751782949) (lf 2751782949)) (lf 1925339) (lf 62129454227497)) (node (node (lf 87420906365063) (lf 3359079) (lf 87420906365063) (lf 87420906365063)) (lf 3288719377) (lf 132506252353681) (lf 1957999)) (node (node (lf 10738671764) (lf 139647641436176) (lf 10738671764) (lf 10738671764)) (lf 12685107355) (lf 68725987057741) (lf 1859795)) (node (node (lf 53328528777241) (lf 13423108168) (lf 53328528777241) (lf 53328528777241)) (lf 125907840344261) (lf 12986944728738600452128) (lf 1153061709118554334))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 1044931881915941000) (lf 125358687682646) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 13758931085) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 3441009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 14832787605) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 139103322218701) (lf 2039929)) (node (node (lf 123705863938193) (lf 16644333688) (lf 123705863938193) (lf 123705863938193)) (lf 118211393167559) (lf 1153045214430625952) (lf 1157564759124410592))) (node (node (node (lf 84122371432583) (lf 3293515) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 126459138850916) (lf 3020201997) (lf 3020201997)) (lf 14966972615) (lf 1925227)) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (lf 4094074917) (lf 103367511405016791359471638) (lf 132507192107241)) (node (node (lf 103914386186381) (lf 10469859356) (lf 103914386186381) (lf 103914386186381)) (lf 8523341855) (lf 69825364451415) (lf 17114816731)) (node (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (lf 48933703852103) (lf 1062977070778040484) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 15033172035) (lf 11745435815) (lf 11745435815)) (lf 1044949476249747592) (lf 62129454243941)) (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600047) (lf 17047576702) (lf 7449600047) (lf 7449600047)) (lf 114912858284177) (lf 139104396091621)) (node (node (lf 47830836387863) (lf 98965710602256) (lf 47830836387863) (lf 47830836387863)) (lf 8120606761) (lf 104576584825608357357961242) (lf 974931)) (node (node (lf 8191210140627843104910) (lf 136350046027806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 680003) (lf 140202699579551) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 17047249022) (lf 128104447402149) (lf 128104447402149)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 113810124972175) (lf 3506535) (lf 113810124972175) (lf 113810124972175)) (lf 7583703085) (lf 8855446076609906966672) (lf 69826572574799)) (node (node (lf 1269787) (lf 10939990040) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 12839366271999406604316) (lf 8389599349)) (node (node (lf 2214797329) (lf 15033720928) (lf 2214797329) (lf 2214797329)) (lf 15369609413) (lf 123710025212065) (lf 1148555359906676926))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 1532077) (lf 131955757547606) (lf 1532077) (lf 1532077)) (lf 1695823) (lf 136904835899593)) (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14765670548) (lf 9372026984762365821102)) (node (node (lf 981886983818403986) (lf 86871887822876) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 14832738461) (lf 2097401)) (node (node (lf 1008894837821505680) (lf 17046986878) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127007083520135) (lf 1876069) (lf 3162371))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307602444) (lf 136354743648356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16040714383) (lf 1007723)) (node (node (lf 10268876947) (lf 3441021) (lf 10268876947) (lf 10268876947)) (lf 99517816152213) (lf 14430126278) (lf 141303419347177)) (node (node (lf 6936696433977169445004) (lf 138548935098396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866527) (lf 69825364418591) (lf 14020088513050675347548)) (node (node (lf 99517413531813) (lf 13087703092) (lf 99517413531813) (lf 99517413531813)) (lf 99135754491495030974873608) (lf 1892455) (lf 3457297))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 126455917625396) (lf 125905424130181) (lf 125905424130181)) (lf 128106595147973) (lf 108203214782563847118569510)) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185293) (lf 131956831289446) (lf 11611185293) (lf 11611185293)) (lf 62128917192783) (lf 1941613)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 53332287348761) (lf 141303419314353)) (node (node (lf 34636696870935) (lf 98966650126366) (lf 34636696870935) (lf 34636696870935)) (lf 1144019321196232862) (lf 123710025162959) (lf 141304224768221))) (node (node (node (lf 1409392645) (lf 3326247) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 15436636262) (lf 127004935774343) (lf 127004935774343)) (lf 1679555) (lf 62129454243913)) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745419407) (lf 139654620758136) (lf 11745419407) (lf 11745419407)) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 10256777027746147745798) (lf 123154966773776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8120508441) (lf 14967070931) (lf 811091)) (node (node (lf 2214846493) (lf 12080021539) (lf 2214846493) (lf 2214846493)) (lf 1859779) (lf 9371950412022486253726) (lf 141304358985951))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 13422649416) (lf 128104447385737) (lf 128104447385737)) (lf 6241755149) (lf 136904835916005)) (node (node (lf 26939175854089) (lf 3211631) (lf 26939175854089) (lf 26939175854089)) (lf 7583703057) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 50029725442067) (lf 109961363914776) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860061) (lf 139103322218715) (lf 7852564533)) (node (node (lf 88521357631633) (lf 876579) (lf 88521357631633) (lf 88521357631633)) (lf 47834058006599) (lf 123709890896033) (lf 141304358969569))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 40133852209159) (lf 40133852209159)) (node (lf 1532067) (lf 126458870415456) (lf 1532067) (lf 1532067)) (lf 5302181903) (lf 132506789159081)) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 52232775721043) (lf 62129856913457)) (node (node (lf 85837127663781805736280084) (lf 10469531676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 851282596235411612) (lf 53332690034775) (lf 8389615707)) (node (node (lf 811043) (lf 117659019165736) (lf 811043) (lf 811043)) (lf 7896134315035445444742) (lf 107598678058756990325784612) (lf 3293443)))) (node (node (node (node (lf 1106053) (lf 3326235) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 136351522422836) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147913) (lf 131407143297191)) (node (node (lf 110512261177481) (lf 3440987) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 16107044971) (lf 15906218125) (lf 15906218125)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 12147957909) (lf 3506559) (lf 12147957909) (lf 12147957909)) (lf 1458342) (lf 66526963769417) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550765582) (lf 117658348077086) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 516129) (lf 123710025097375) (lf 139104127525053))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 16107044931) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794255) (lf 57731273269289)) (node (node (lf 17043571204103) (lf 3457381) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 88520954912905) (lf 131951059927056) (lf 88520954912905) (lf 88520954912905)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 2056419)) (node (node (lf 53328528793617) (lf 1335363) (lf 53328528793617) (lf 53328528793617)) (lf 11953832472922519257092) (lf 53332689952801) (lf 140204578824383))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 8560081976655523119240) (lf 138551887888456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 114909770817673) (lf 3342703) (lf 114909770817673) (lf 114909770817673)) (lf 132503030849681) (lf 14698602707) (lf 140203907735759)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 8389107757) (lf 15101305037) (lf 8523800679)) (node (node (lf 123705863954577) (lf 16107044899) (lf 123705863954577) (lf 123705863954577)) (lf 56629748359175) (lf 1153045214564941984) (lf 141304224686305))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703013) (lf 136354475212896) (lf 3288703013) (lf 3288703013)) (lf 14027448519) (lf 8855486620552901755048)) (node (node (lf 945853788618653843) (lf 3506553) (lf 945853788618653843) (lf 945853788618653843)) (lf 1482805) (lf 103367511432038939215151174) (lf 13577312605488510992432)) (node (node (lf 88521223397525) (lf 123155772080156) (lf 88521223397525) (lf 88521223397525)) (lf 8523341883) (lf 53332690001951) (lf 17114833147)) (node (node (lf 1859747) (lf 11275165736) (lf 1859747) (lf 1859747)) (lf 1646665) (lf 130307766132901) (lf 3391749)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (lf 936859236700815496) (lf 1071984270166769830)) (node (node (lf 15944059559941) (lf 3293533) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228243495) (lf 16912449643) (lf 4228243495) (lf 4228243495)) (lf 101553901283135817486237712) (lf 68726792429613)) (node (node (lf 12147925125) (lf 86871082516496) (lf 12147925125) (lf 12147925125)) (lf 434201) (lf 1794139) (lf 958563)) (node (node (lf 855771900802187406) (lf 10604077086) (lf 855771900802187406) (lf 855771900802187406)) (lf 1597507) (lf 140202699612319) (lf 1139548160517701820))) (node (node (node (lf 11074084997) (lf 3244337) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 16912449603) (lf 2751782921) (lf 2751782921)) (lf 1053962173398220994) (lf 66527500738633)) (node (node (lf 96216999387271) (lf 3408231) (lf 96216999387271) (lf 96216999387271)) (lf 7583703087) (lf 8855446076609906966728) (lf 69826572574823)) (node (node (lf 10268868744) (lf 85772107743256) (lf 10268868744) (lf 10268868744)) (lf 16845873339) (lf 53332555702301) (lf 1859763)) (node (node (lf 2214830097) (lf 14362001443) (lf 2214830097) (lf 2214830097)) (lf 15369576645) (lf 12986944728738332016672) (lf 1153061709118554302))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318609442) (lf 126458199326806) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 7674638247921714299016) (lf 3457393) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 14161584277) (lf 140203773255855)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (lf 68723570745373) (lf 123709890863261) (lf 13872496543863466164312)) (node (node (lf 123705863905425) (lf 16912449571) (lf 123705863905425) (lf 123705863905425)) (lf 113812943986823) (lf 6913040483) (lf 1157564759124345056))) (node (node (node (lf 92918464454791) (lf 3342667) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315234853) (lf 15301697636) (lf 7315234853) (lf 7315234853)) (lf 16040714439) (lf 893035)) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3557072917) (lf 103367511432038939215052822) (lf 141303419363565)) (node (node (lf 88521223348365) (lf 15771861020) (lf 88521223348365) (lf 88521223348365)) (lf 69823216705567) (lf 52232909938719) (lf 17114816699)) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 48933703852101) (lf 1044961022799544484) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196615) (lf 15033983072) (lf 96218610196615) (lf 96218610196615)) (lf 1044949476249731208) (lf 66527500755045)) (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 47830433718279) (lf 9664225296) (lf 47830433718279) (lf 47830433718279)) (lf 8120606745) (lf 14967087323) (lf 974899)) (node (node (lf 999903581619609742) (lf 138549069316126) (lf 999903581619609742) (lf 999903581619609742)) (lf 811075) (lf 140202699514015) (lf 14093884496544902529086))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 117661166649416) (lf 97318121824393) (lf 97318121824393)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 113810124955783) (lf 3539303) (lf 113810124955783) (lf 113810124955783)) (lf 62125695672337) (lf 8855446076609906933904) (lf 69826572574767)) (node (node (lf 17044376608787) (lf 92369177608216) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 12839492374438441861148) (lf 8121131109)) (node (node (lf 53328528744465) (lf 15301640227) (lf 53328528744465) (lf 53328528744465)) (lf 13758931077) (lf 141302345490641) (lf 141304359002361))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 1925293) (lf 136353804124246) (lf 1925293) (lf 1925293)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 14094467220) (lf 9372022478413690945710)) (node (node (lf 1286173) (lf 10469269532) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 16980353181) (lf 2040040)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 127008023109831) (lf 59930162274341) (lf 3187075))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 8781650092566125265038) (lf 1941739)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173668) (lf 14899929286) (lf 141303419347153)) (node (node (lf 8117288054694580748428) (lf 139648446742556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819226783) (lf 69825364353055) (lf 14020088513050675347516)) (node (node (lf 95119098552453) (lf 109963242962996) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527523827993837576) (lf 61029942616103) (lf 3490067))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 12080472116) (lf 99517413499013) (lf 99517413499013)) (lf 110514274869385) (lf 128108608643239)) (node (node (lf 110512261111941) (lf 3490135) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218149) (lf 136354877866086) (lf 15906218149) (lf 15906218149)) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 10537345173) (lf 3408255) (lf 10537345173) (lf 10537345173)) (lf 12819259559) (lf 66526426882121) (lf 9445818464107210014928)) (node (node (lf 86441664234464075638292494) (lf 10603749406) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 516157) (lf 140202833862871) (lf 139105067180221))) (node (node (node (lf 2483134469) (lf 3522857) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 1925187) (lf 11745419399) (lf 11745419399)) (lf 1794253) (lf 62129454243881)) (node (node (lf 112711552835717) (lf 3375461) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 1253401) (lf 125353990062096) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 16846151899) (lf 811059)) (node (node (lf 53328528793629) (lf 12080930868) (lf 53328528793629) (lf 53328528793629)) (lf 1613893) (lf 1843297) (lf 141304358985919))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 128104984289417) (lf 15772221512) (lf 128104984289417) (lf 128104984289417)) (lf 7315496973) (lf 128108608659657)) (node (node (lf 82209907429036952849055752) (lf 3244399) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494582086001678942224) (lf 1761491) (lf 140203907735783)) (node (node (lf 32437673615379) (lf 117657945423896) (lf 32437673615379) (lf 32437673615379)) (lf 4094074909) (lf 16980353243) (lf 8523817079)) (node (node (lf 123705863954589) (lf 1925155) (lf 123705863954589) (lf 123705863954589)) (lf 56630151028807) (lf 141302345474209) (lf 141304358904033))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 40133315338245) (lf 40133315338245)) (node (lf 1925307) (lf 15033262176) (lf 1925307) (lf 1925307)) (lf 7449862223) (lf 136904835670185)) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 52232775721031) (lf 62129856716849)) (node (node (lf 85837127663781805736280076) (lf 13087506460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1135011022429913260) (lf 69825498701915) (lf 8389615675)) (node (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (lf 8486430125394151096454) (lf 107598678076771388835266596) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128106595131529) (lf 1071984270166999238)) (node (node (lf 110512261243017) (lf 3178845) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 16108052592) (lf 1433647) (lf 1433647)) (lf 53331750363153) (lf 68727060930605)) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (lf 1556646) (lf 53332287234073) (lf 9445818464106941382832)) (node (node (lf 105014166282395) (lf 123155906297886) (lf 105014166282395) (lf 105014166282395)) (lf 499761) (lf 140202833862815) (lf 1153060609606910172))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 16107724912) (lf 1384489) (lf 1384489)) (lf 1925327) (lf 66528037642341)) (node (node (lf 25840603766799) (lf 3506533) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 123709085524113) (lf 9298240007368015970476)) (node (node (lf 87971199090824) (lf 136349106503696) (lf 87971199090824) (lf 87971199090824)) (lf 12819341499) (lf 53332555816989) (lf 2056403)) (node (node (lf 6509830175) (lf 1597603) (lf 6509830175) (lf 6509830175)) (lf 11953940561512599404548) (lf 12986944728738600517712) (lf 140204578693311))) (node (node (node (lf 2617368583) (lf 3473729) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 139651399532616) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 114910844690577) (lf 3375473) (lf 114910844690577) (lf 114910844690577)) (lf 97318390276241) (lf 14430134419) (lf 140203907735727)) (node (node (lf 102815008792731) (lf 10201423896) (lf 102815008792731) (lf 102815008792731)) (lf 8389107741) (lf 16980386013) (lf 8523800663)) (node (node (lf 88521223381137) (lf 16107462768) (lf 88521223381137) (lf 88521223381137)) (lf 56630687948871) (lf 9445746397716005126304) (lf 141303956250849))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 3557187621) (lf 103366625961301253300994070) (lf 13577312605488242360368)) (node (node (lf 121506840682651) (lf 125354795368476) (lf 121506840682651) (lf 121506840682651)) (lf 4228243487) (lf 69825498701903) (lf 16980599003)) (node (node (lf 1351717) (lf 15771959336) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 128108474179749) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14362001475) (lf 56628003282983) (lf 56628003282983)) (lf 8560226109437932765320) (lf 1071983720075411622)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154436111) (lf 16913358972) (lf 3154436111) (lf 3154436111)) (lf 123709085573321) (lf 110016382146554406048989228)) (node (node (lf 6641530511650192507012) (lf 10939924496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 991285) (lf 6376104027) (lf 958547)) (node (node (lf 999887088878043278) (lf 15771877406) (lf 999887088878043278) (lf 999887088878043278)) (lf 565315) (lf 140202699579599) (lf 1153060608667254972))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 89464347790445215167578120) (lf 16913031292) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1679437) (lf 66527500738601)) (node (node (lf 113809185431687) (lf 3424615) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 8265082710607389065360) (lf 62129856897103)) (node (node (lf 10738671752) (lf 86871619387416) (lf 10738671752) (lf 10738671752)) (lf 12819325107) (lf 68725987057693) (lf 1728691)) (node (node (lf 53328528777233) (lf 14362632278) (lf 53328528777233) (lf 53328528777233)) (lf 13490495621) (lf 12986944727638820388896) (lf 1153061709118423230))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 1433773) (lf 14362173526) (lf 1433773) (lf 1433773)) (lf 15906480269) (lf 132506789388489)) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1080961229026328744) (lf 14832672917) (lf 9372026984762366017710)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 139103322218653) (lf 17181909224)) (node (node (lf 725166411895472272) (lf 16912769148) (lf 725166411895472272) (lf 725166411895472272)) (lf 127008023060679) (lf 15504023779) (lf 1157564758855909600))) (node (node (node (lf 110510650499207) (lf 3359055) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315365933) (lf 15772450916) (lf 7315365933) (lf 7315365933)) (lf 16040845519) (lf 909419)) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025196665124454420) (lf 122060220809414) (lf 132507192107217)) (node (node (lf 103914654638229) (lf 131951865233436) (lf 103914654638229) (lf 103914654638229)) (lf 12819325087) (lf 69825364418639) (lf 9372081034554964132026)) (node (node (lf 55528894275589) (lf 139649252048936) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527527676485877828) (lf 1062975421309026468) (lf 3211529)))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 15301640259) (lf 127005338443943) (lf 127005338443943)) (lf 745549) (lf 57731273498697)) (node (node (lf 95117487743109) (lf 3473761) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 123709085573265) (lf 132507057823917)) (node (node (lf 47830836371475) (lf 13087408144) (lf 47830836371475) (lf 47830836371475)) (lf 335897) (lf 14832853203) (lf 1007715)) (node (node (lf 999903581552459918) (lf 139648580960286) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 9371954918371161194702) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 123158724870216) (lf 128104984289447) (lf 128104984289447)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 927837191354318991) (lf 3178861) (lf 927837191354318991) (lf 927837191354318991)) (lf 3288670225) (lf 8855446076609772716176) (lf 69826438291535)) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 12839492372788972978204) (lf 8121131061)) (node (node (lf 6509830169) (lf 15302156388) (lf 6509830169) (lf 6509830169)) (lf 15369543813) (lf 123710025113761) (lf 141304359002353))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 1433763) (lf 138552827412566) (lf 1433763) (lf 1433763)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 120960373522580) (lf 1974385)) (node (node (lf 33537319477275) (lf 10940022812) (lf 33537319477275) (lf 33537319477275)) (lf 139100905971885) (lf 139103053652125) (lf 17181909224)) (node (node (lf 303139) (lf 11274838056) (lf 303139) (lf 303139)) (lf 118211393151111) (lf 107598678076773038304280644) (lf 3195139))) (node (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 1712209) (lf 1958123)) (node (node (lf 10537312403) (lf 3506557) (lf 10537312403) (lf 10537312403)) (lf 103366241173652) (lf 122060220809414) (lf 141303419347121)) (node (node (lf 8117414157133615939732) (lf 10603487262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114325167) (lf 123710025195735) (lf 14020088513050675216444)) (node (node (lf 125905692598437) (lf 117659824472116) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485877768) (lf 108203214782563847118798918) (lf 3178773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa61e4850109d9 0x2aae1e7856909d9 0xd1c3ca855d12f1 0x1fc00e4aad867a) (w 0xd741824aaf80e6 0xc2a558c10f040e 0x1d8c3cf4ab385c2 0x40c082820e956b)) (q (w 0x1c6c390879e956f 0x22a647c88a89573 0x1c6c2774abb91a2 0x165c27b44ef89ea) (w 0x2af6482887e89eb 0x23e447b4abf90be 0x1dec561c89b1583 0x1842563c5b1158b))) (q (q (w 0x1ad43ce4ac98e6a 0x2ac05b80d49597 0x1cbc3d940b7886a 0x1a6c02083c0959b) (w 0x1dbc3c784d909b6 0x39c0ab4acf8992 0x160c21a416d82da 0x1cbc26d4ad18b1a)) (q (w 0x1e3a56ac78f15a7 0x42400e4ad78eda 0x24144814ad981f2 0x1e7c56ec8f515b7) (w 0x1d8c3a7857b0efe 0x53407e817a95bf 0x16141e984fc82f7 0x4541db84dc95c3)))) (q (q (q (w 0x2342572c72f15c7 0x1bac3bd8ae79582 0xba4173815a95d3 0x2bb63de8ad695d7) (w 0x17fa577c1cb026d 0x23e44084af18baa 0x240c48288e29023 0x2bd608684da95e7)) (q (w 0x1e4a57bc8f91095 0x241444c4af98eda 0x16d457ec90315f7 0x1fd446e872a95ff) (w 0x2376327875c8feb 0x2c06263859b09f1 0x2c0e4ff89851422 0x2c1645c88d71109))) (q (q (w 0x1d7a583c381061d 0xe041854b098cce 0x252c32d89549617 0x197c2f84b0d928a) (w 0x21fe57d887e961f 0x88c3094afb89da 0x228645188a09623 0x2c4e1c985b510a2)) (q (w 0x13ea58acaf71071 0x162427c4b1787ae 0x13b4390879a9633 0x2c761d884d89637) (w 0x13f258fc76d0f21 0x24144244b2187b2 0x2c963e08af89647 0x23d2593c61d14c5))))) (q (q (q (q (w 0x20040914b29920a 0x2cae330875e9003 0x1382596c10d12c5 0x70c0cb4b2f8762) (w 0x2cce25685d29663 0x27f259ac10d13b9 0x24144674b37821a 0x1d7259dc8b31673)) (q (w 0x4345064b3d8cce 0x1f9e3f38804967f 0x204a402c10d0269 0xa1c13447f18fe2) (w 0x2d060868a0e9027 0x1bc25a1c10d1421 0x4345054b459576 0x2d2644c85b4968f))) (q (q (w 0x1084416889710e5 0x8841864b4b84aa 0x40417282fe969b 0x2d46080801c969f) (w 0x119623284691635 0xc1258dc3d90039 0x1fac4174b5383f6 0x131c26d482f84aa)) (q (w 0x2d5e02f824e96ab 0x1825acc221061d 0xd843c94b5b8442 0x2d7e3a78aa496bb) (w 0x4c25b0c77104d1 0x41c5964b638386 0x2d962ae84da965b 0x9a25b3c2e105fd)))) (q (q (q (w 0x23e441c4b6984fa 0x274c519801c9073 0x156c07f84e096d7 0x18bc4a54b6d8762) (w 0xba400e4b6f92a6 0x2dce1b082fe96e3 0x9a25bac21b061d 0x2c8c4814b7786f2)) (q (w 0x2c6e1d08b1a9647 0x2de60f381e9049d 0x4c25bdc8e911cd 0x24144594b7d83a2) (w 0x2e063b4879e96ff 0x14a25c1c7370619 0x19944e74b858ede 0x154c2e44b8796f2))) (q (q (w 0x20b641682549713 0x17425c5c54f1649 0x240a5c6c1cb0b1e 0x2ce63ce89039672) (w 0x2e3e329822504a1 0xb625c8c4750db9 0x2dc41864b9384fa 0x10d25b8c22307b6)) (q (w 0x174c239851d089e 0xdfc5c94b958ba2 0x2e4e1878251049e 0x2e5e35182d10e21) (w 0x26264c089890039 0x2e660f481eb0619 0x23ea5b9c2e116e5 0x4545a84b9b91d2)))))) (q (q (q (q (q (w 0x2e76305875c96a3 0x1dfa5cfc6870f05 0x148439c4ba18a6e 0x2e962ad8b2e9747) (w 0x1dfa5d3c8d10de1 0x131c27c4ba98a56 0x2eb656e877c9757 0x23da5d7c7850e71)) (q (w 0x40c09c4af795ee 0x2ece22886ae9763 0x2ed639c878509b5 0x24da5dbc3b50be9) (w 0xe9c1fb4bb9835e 0x220e47488829777 0x2efe2768bbd9212 0x2274431c8e910c5))) (q (q (w 0x16d45e1c3ff1783 0x2f1e3b687b2978b 0x17c42fa82870d5d 0xa0414382529793) (w 0xd7c1344bcb8d5e 0x22842da4bcd86b2 0x2b1656285ae979f 0x1dfa5e8c7310f75)) (q (w 0x1dfa3f7c7ef11ee 0x2f562db8bd39586 0x17825ebc8e110dd 0xb841804bd98e3e) (w 0x1d3c2b584ec97b7 0x5442a5852897bb 0x2f7e35385f08a97 0xbae17587710e71)))) (q (q (q (w 0xd6e1ad836304d1 0x1e7a5f0c1f30bc9 0x1fac3f44afd95fa 0xa0437f8bb28fd3) (w 0x80c2f982530bea 0xddc14182688dff 0xb84559830105fe 0x2ece17387388fd7)) (q (w 0x9a2443c8a3110d 0x1d8c3bf4be385ce 0x2f9e56185b697cb 0x16da57dcafb0b61) (w 0x2f4c2d84be9891a 0x1c3c140870697d7 0x2fbe43f85b097db 0x1ac63838bed0d61))) (q (q (w 0x1df25f8c77504d1 0x228c4334bf38d1e 0x201e3f9880690cf 0x2a5fac4930b69) (w 0x6623f0c7e30fc2 0x1a1c52447e3829e 0x2f8c1854bf79482 0xbf25fcc1e90452)) (q (w 0xb845044bfb85c2 0x209e3f9882697fb 0x20fa5ffc21f04d1 0x2f042db47f38fe6) (w 0x300624683f6907f 0x177a415c82b04a9 0x18e453c4c038e3e 0x21be43784208c73))))) (q (q (q (q (w 0xd5e1ae835704d1 0x23521aecaf70f05 0x2bde44f88d591ae 0x14a2602c5b70de2) (w 0x301e3b9859502a2 0xbfa604c8a910c1 0xa0c17f4c0b807e 0x219646b8864981b)) (q (w 0x1e7a607c6a90be5 0x1f6c0054c118e46 0x1a0c5f847db8fba 0x15ac5f78bdc8fbb) (w 0x2fc63b687b497df 0x304e18f831513b9 0x1eea60ac3bf0be9 0x23c44044c178702))) (q (q (w 0x13bc43f85b49013 0x27942b589f69833 0x132c17487389837 0x3fc0a680ec983b) (w 0x12d260fc4cb05d2 0x73c06880d90146 0x308e18989e49843 0x4ca612c08901b1)) (q (w 0x1a1c3bd4c278386 0x1a3c1a8877c9853 0x21fe43f85ae9857 0x4e21b3c33306cd) (w 0xb141c94c2d811e 0xe045e88b0a985f 0x30c6141836897a3 0x1bb2612c2d51849)))) (q (q (q (w 0x1382619c79b1206 0x1c7c29585df074e 0x30de26384dc986b 0x15ec61cc3730f3d) (w 0xa9615280c09877 0x180a59ccb390dd9 0x1c942ff4c3d8466 0xc32620c4f3187f)) (q (w 0x10c26e4c4385c2 0x302c5fd4c458602 0x362623c2e11817 0x1ad43cd4c498172) (w 0x4fc0a08b4a9897 0x313e48186ee989b 0x23a44844c518f36 0x31563e7875898a7))) (q (q (w 0xa7c1c2825b05ad 0x95c12d838498af 0x316e2eb861298b3 0x2840c04c5d8c8a) (w 0x31863e2875a98bf 0x1df4631cb9b1155 0x319e2c284f698cb 0x13ea634c4cf09f5)) (q (w 0x2ca44594c6b898e 0x175434386010efa 0x216647988589167 0x22ca594c65b0eb9) (w 0xdac55948b38e82 0x22dc47489090f3a 0xb8c10882fc98db 0x17c1864c6f84b6))))))) (q (q (q (q (q (q (w 0x31ce23a86da98e3 0x178263acc0907f9 0x22d445586030466 0x23dc47d88f911d2) (w 0x2d2a63bc6210baa 0x180a63cc6bf0d82 0xe845a84c7b8e4a 0x31fe55f83fc98fb)) (q (w 0x234a640c5d70c21 0x22dc37688d391d2 0x3216151822c9907 0x321e39b8b830616) (w 0x1802644c8cf0ddd 0x322e3438c839906 0x3212646c057026d 0x13ec186830b18e2))) (q (q (w 0x1d8c35a88b2990b 0x175435a8c8a991f 0x4e401a83009917 0x4340994c918212) (w 0x2aee55d86ec9927 0x8d43014c958bc2 0x326638f85fe992f 0x17544a986551295)) (q (w 0x186430286030d6a 0x327608683009937 0x327e2a984a30ba5 0x2a3a455c8e91155) (w 0x3252650ca470cc2 0x322c3a086870466 0x59264ac6b50baa 0x314c45b4ca38282)))) (q (q (q (w 0x31463b18c5098a7 0x27ec5048ad11309 0x22e646b88b895a3 0x1742642cb991909) (w 0x2ec2652c49d0b0a 0x1d3464a4ca7810a 0x2be0578c4c992b 0x185a654c6870ef9)) (q (w 0x2672655c6b30786 0x32b652f8aa70af6 0x32be27d860b0619 0x4ca456c8d71159) (w 0x1372658c1370066 0x14ac2704cb3806e 0x32de322875c996b 0x30c23afc64b0ebd))) (q (q (w 0x30c618082ff065e 0xbfa65cc10d05fd 0x8a41844cbb8e62 0x1dfc5cd88e6997b) (w 0x2e6e39d87630eaa 0x1d542778abd11c5 0x1d5265fc5070792 0x53c19d4cc195e6)) (q (w 0x330e1d384148677 0x2ad2662c54f0f2d 0x72663c7471982 0x13e427e80eb18e2) (w 0x296c1e48a489993 0x2da614f8b689997 0x1372666c0590c25 0x2b9c3784ccf821a))))) (q (q (q (q (w 0x2cfc0994cd18ef6 0x335639a82fc99a7 0x333a66bc7350601 0xb941804cd9898e) (w 0x1fa63f4800a99b7 0x5940b580971899 0x161c27e4cdd8346 0x3386115830c99bf)) (q (w 0x30ea671c75b1525 0xcbc1c24ce58e9e 0x1b3c363822c99cf 0xc02674c7b50612) (w 0x2acc19783690506 0x1de41708805025a 0xdcc56f4ceb83a2 0x2dde1bf8b7695bf))) (q (q (w 0xb841768b3f05fd 0x9841b44ceb99d6 0x33be106830099db 0x33ae67582ed19a5) (w 0x1ed4678c2a70611 0xc32679c76d06fe 0x33d61708ab30546 0x1ad41c98b230f45)) (q (w 0x33de67a82689647 0x2a4c67cc35f06b2 0x2aca67dcceb1546 0x1dc467b4cfd98b2) (w 0x33f4108869b0f22 0x10d267bc2e105fa 0x15142e285bb08fa 0x1b5c19c87930aa6)))) (q (q (q (w 0x31c4115805b070a 0xb84559830d19ea 0x2a4c117879919ee 0xde440945bb9466) (w 0x1db46798ab30f22 0x42456c85bb154a 0x72c67d82ff05fa 0x2a8c1708a331526)) (q (w 0x16ee1768cd319d6 0xc3236bc5d50c01 0x33d4673481380ae 0xc842dd4a339566) (w 0x2b6660683008b77 0x13e2469c8d311cd 0xb0459148e78b0e 0x15ec1b98b22981b))) (q (q (w 0x16ee3ad85ba99a7 0x854673c36b061d 0xbfa67bc7a319d7 0x1e641708cfb9466) (w 0x1bb267ec1330396 0x72c67d4cff8d6a 0x4da67dc2e10266 0x2b645bb4d018b82)) (q (w 0xb8467e8aa51566 0xc841768b3f1526 0xb0415f892c99fb 0x1f140868cfa857f) (w 0x214a2ddccfd0b76 0x33ee1c9885390aa 0xdcc1c94cfd921e 0x34161b583089a07)))))) (q (q (q (q (q (w 0x2aca683c4910de1 0x17543014d0996ee 0x13c2686c3c91a17 0x2ef62bd8c3b177a) (w 0xbfc67a87eb1465 0x1d4468647eb85c2 0xb846798bcc9a1b 0x4542638c449a1f)) (q (w 0x16c0684c4585c2 0x3ac39c4d1180ae 0x34563e7875a9a27 0xc844aa82c112a6) (w 0x1e8a68bc31f0b76 0xf2435a860518a6 0x1d6c4aa4d198e9e 0x346e18f85bb0642))) (q (q (w 0x253430c8c951619 0x25644a288dd0eba 0x254c3e589570f8a 0x22da68ec9550f9e) (w 0x314c64d48b791d2 0x8ac4a683c91596 0xc343f5836b16a2 0xb844a889431566)) (q (w 0xc3410a89590e9e 0x25643b1875d05c2 0x1f3c4ab89531a3a 0x255468d87c50f96) (w 0x345c18f85bb0642 0x364248891091d3 0x1d3402b805b18a2 0x32dc4a6822d0d6a)))) (q (q (q (w 0x158c2e085bd18de 0xc34664838518ae 0x311c17f8cf51566 0x186417089431466) (w 0x255c3e289590eba 0x1d6c3e789530f96 0x31c43058c868b7b 0x162418684fd09f2)) (q (w 0x1d6c3ae8d1d0b7a 0xb8468b88e9128e 0x16ec190831f12aa 0x1f2c1b445bb845e) (w 0xbf4180875b020a 0xc8418f89d31276 0x9640f581e704ca 0x153c26d42598b76))) (q (q (w 0x16f602b801c8b77 0x4dc658830f01f6 0x16400e48e98266 0x2d4639b82e909f6) (w 0x16f2628c73b198d 0x183a2dec1371962 0x1acc30b4c578bae 0x331e1e484ec9937)) (q (w 0xc8412c83131419 0x1a1c1ae83929993 0x345e3ad8cc886bb 0xdcc3b18cfd1875) (w 0xafc1a78d1b8e9e 0x26144b18a0f1422 0x1f143e587cf0626 0x72c0e881d51a2e))))) (q (q (q (q (w 0xafe66482590342 0x2ad240dc8551035 0x32545014bad975a 0x96446e865b140a) (w 0x3ec5574c958c32 0x261448d8aef0266 0x241c3788ce50922 0x4ca68ec9fb11a2)) (q (w 0x23dc3be834f165a 0x1d043438d1d11f2 0x6d467e48f78ec6 0xdac1a7891b1596) (w 0x23a459680fb155e 0x32dc5028133026e 0x32544fe88f71406 0x1d3c3b182c10c32))) (q (q (w 0x283c5088a0b0eba 0x1f1415f825913f6 0x332468b87cf0f96 0x3ec2de42bf8626) (w 0x4dc6588b51061a 0x1d6c5d585c10266 0x332412c89fb13fe 0x283215fc313057e)) (q (w 0x25522dec93f064a 0xc662de831b0632 0x24fa2dec3c309f5 0x96415f88e9863e) (w 0xc4c4d342bf8626 0x2d7a12cc259057e 0x1d8c61d42bf8e96 0x1edc36787dc91ef)))) (q (q (q (w 0xd3c4b44aaf8f72 0x2f5c42d4b51949a 0xb845854b5f8842 0x30ee2bd8ab497af) (w 0x325601d82850421 0x3252152c05b0549 0x1a0c3bb4c9583ce 0x1b7633f86dc8eef)) (q (w 0x1b621f5c3a107d5 0xe841f346d98cfe 0x17661d285d887cf 0xf021f2c3a107c9) (w 0x7a411643c1873e 0xfa61d083e8845b 0x1ab236dc67f0db5 0x19f435746ad8cfa))) (q (q (w 0x8460f382108d5f 0x84a107c1e7041d 0x19fc5c8421383ce 0x2da60f38b689723) (w 0x2caa639c67f18e5 0x19d434c4cc98f9e 0x1a5e33a86968d33 0x2ada10cc1e10431)) (q (w 0xe5c1d74ab783ce 0x1b1633b86c4875f 0x1b0a1d6c3970759 0x77c0fc46c38cee) (w 0x2e3e03e8b8e83f3 0x2aa2686c61f1a19 0x1d345654aa98ea2 0x2aae3a88aaa9a2f)))))))) (q (q (q (q (q (q (q (w 0x23da68ec7470f3d 0x1d1c5cd48f78e9e 0x30ee3a78c3a9737 0x2f2a5cac39f1729) (w 0x9946374bcb8cfa 0x322e30d8c8a98df 0x2b3a647c61b191d 0xe845b84acf8862)) (q (w 0x11962bb846496e3 0xd7265fc751197d 0x1d44669435d8e82 0x30363a68c0c99a7) (w 0x3462591c74d1645 0x19dc63c4d198c4a 0x22ce30d88b298f3 0x2a05bc017016d))) (q (q (w 0x1f7c00547e58fca 0xc63f680308017 0x952072c7fd01c9 0x20c413d42559052) (w 0x1f7e420832c84f7 0xcb23f6c8430659 0x21ac210432d908a 0x20a643684208ffb)) (q (w 0x1082418c8710841 0x21d4210484190e6 0x11ae43b846a8843 0x146a421c88b0a35) (w 0x237c395451b911a 0x205e48288168e57 0x11aa3efc9050fbd 0x2414421446b920a)))) (q (q (q (w 0xc647c80309087 0x1fb213dc8f904f5 0x23e439547ed91f2 0x1fee46b87fa8e57) (w 0x2052072c8a301c9 0x2154196481590aa 0x1ff647887fc865b 0x2302422c8f31121)) (q (w 0x23cc005485591e6 0x95647982548017 0x2082414c8f31051 0x238442d482191c2) (w 0x20c6464883090b7 0x2252435c89710f9 0x225c3f2486d912e 0x210644b88408fcb))) (q (q (w 0x2092406c8471019 0x211c3fc4825908e 0x211e515801c8ff3 0x72215c42b0039) (w 0xe7c00e43a38746 0x21c64d5801c873f 0x72439ca290039 0xe8400e4395872a)) (q (w 0xe961d2801c8743 0x72212c4250039 0x278400e44318862 0x21de510801c90eb) (w 0x7243eca150039 0x28ec00e488b946e 0x2246517801c911b 0x7244aca190039))))) (q (q (q (q (w 0x250c00e4897944a 0x230650e801c9147 0x72464c9fb0039 0x259c00e48d7923e) (w 0x6e00d8434803b 0x10d246fc9af0869 0x5c21a40118022 0x10d64e588de802f)) (q (w 0x1762423c9cb108d 0x77443845d983da 0x21ce4e4887290e3 0xe921cac9ad0729) (w 0x268c43a43a583da 0x21de4df887690eb 0x222a43ec9b310f9 0x276c446488b93ae))) (q (q (w 0x22464e78890911b 0x225a44ac9b71129 0x24ec45148979386 0x23064dd88c09147) (w 0x235a464c9a71191 0x257c00e48d7922e 0x237e5fc830e803b 0x323a470c74d1915)) (q (w 0x109c56748f18e9a 0x11963a7846491e7 0x1bfa47cc629197d 0x3405b46ff8cba) (w 0x5c00883a2816f 0x132c56686cd120b 0x245c2c58904922f 0x132c264867d0d42)))) (q (q (q (w 0x24162a784db15aa 0x138426583b70745 0x107248bc54f09b6 0x247e2568657076a) (w 0xc0456c80350421 0x5c00d8b6a9287 0x32a24b3ca930022 0x162c00b49ab8e82)) (q (w 0x33dc36b49af8b02 0x1e4a4f0c6b51393 0x285635689fb8516 0xb6250cc4510e5e) (w 0x9f41094a1d853e 0x194c5c7824f1443 0xda417f4a25844a 0x1dd6398877515b2))) (q (q (w 0xc2a514c20319b5 0xe9c26e4a2b96ee 0x3ec0858874945f 0xb143438d06946f) (w 0x12b4332841a9477 0x9bc2208b4a959f 0x2e3e2f085e50cea 0x2fe64fe83c91409)) (q (w 0x13bc26283cb0fc1 0x1ad45024c8b89e2 0x8041804c8f9416 0x280a65fc2e11953) (w 0x290266dca0b0c5e 0x2a1267bc62f0c76 0x258a68fc61d0c5e 0xe8a690c349069e)))))) (q (q (q (q (q (w 0x1e3a691cb830442 0x1cf453e4a15942a 0x12742e44d258e76 0xe7a694c58b1a4f) (w 0x34ae2708af50996 0x34b639e873f1405 0x34be26c84511429 0x34c62a78ad70eda)) (q (w 0x34ce4fe86351405 0x93c184837916d1 0x1b1c3268ac904a2 0x19345644d358446) (w 0x30d44d54d378d8e 0x23444548ac10f06 0x30d63a08a3b0d0e 0x2c40c480af0319))) (q (q (w 0x234c37840af831a 0x34e631d84910eaa 0x34ee52482c51241 0x1b1c69ec2230c21) (w 0x35063428aac9a7f 0x2fa26a1c3a709bd 0x35160df8be98a1e 0x31bc171803f05f9)) (q (w 0x178438f877a98df 0x351e3a088a91582 0x10026a4c48d0801 0x7bc2f24d4b907e) (w 0x1e4c1408b609a9b 0x1db43db4b618f2e 0xfc14382109a9f 0x1e4c39882fd05fe)))) (q (q (q (w 0x31bc17f4d518f2e 0x159c5c04c6f85c6 0x121424584209703 0x355639784fa9aa7) (w 0x1eca19dc2e30675 0x152a6abc6b30ac6 0x152e3b78593099a 0x18f631e863314f5)) (q (w 0x259a2b3c5670b61 0x1dc43c94d598b22 0x159e29785669ab7 0x1b5a6aec4530155) (w 0x10c1e04d5f8d6a 0x358e1ea84149ac3 0x1e4a6b2c11309b5 0xf4c27a4d6788aa))) (q (q (w 0x35ae2ac8b1c9ad3 0x259a6b6c11509b5 0x22326b7c5990b26 0x35c654d8011002e) (w 0x35ce2ea86b50bfd 0x26f21bac3750f3d 0x35d60ef81e50bc2 0x28d46bbc6870bbd)) (q (w 0x35e61cb839d143e 0xf026bdc7631355 0x60426f8453007a 0x166427e4d7d8226) (w 0x36063b3877e9aff 0x85c6414d83868a 0x85e38f87190d72 0x19d43fe88bf0d31))))) (q (q (q (q (w 0x21e26c2c26f117f 0x13da43cc4950ffa 0x1fa442e4d8787ae 0x21761cb802d075a) (w 0x353a6c4c7bf178d 0x19e42f04d8b8702 0x363e3df8d4e9b1b 0x180a6c0c3411b01)) (q (w 0xa4436b405380a6 0x22b44754d918526 0x118c23385fe9b27 0x14e028805288c7) (w 0x1c3a6cac4390759 0x17542ef4d978d8e 0x366e2218d849b33 0x367633d86770f35))) (q (q (w 0x367e1b6876b1a39 0x14a6d0c4430bbd 0x1d246854da38baa 0x369603783fe9a17) (w 0x35926c6c6751b19 0x300c3be4d65898e 0x369e021839e9807 0x4400d801710ed)) (q (w 0x1eec36387d89b53 0x131c58b4dab8f6e 0x36be43388ec9b5b 0x369a6d8c36b0f3d) (w 0x158c27e4da783ce 0x1e726dac3c31b67 0x113c2b04db78ed6 0x1b345e34db989ba)))) (q (q (q (w 0x36f645c88ea9b77 0xd7c6dfc6a3163d 0x2ec25080d69b83 0x37163df8af89b87) (w 0x1a5a6e3c01b0741 0x1c426e4c8411186 0x8a43084dcb8d0a 0x1efc6e046cb8d96)) (q (w 0x4400b88949b9b 0x10026e7ca590036 0x13ea5e0c5b51782 0x2ddc3db4dd187b2) (w 0x37063b687bf1b82 0x1e825e1cbc30b6d 0x1e523d0c7a30e32 0x314c3d047a38ee2))) (q (q (w 0x37566b784fc9ba7 0xff26ebc72f09b1 0x15644b34dd98756 0x318e63185de9bb7) (w 0x13f26c3c4c71b0d 0x12944b34ddd8786 0xcd46374ddf8932 0x137422783c09bc3)) (q (w 0x3c0808de389b6 0x15840e280d29bcb 0x379e21680bb0942 0x37a65fd8c470421) (w 0x37a26f5c76317d5 0x28ce5598a3318b2 0xf026f6c53717d5 0x1cb43084def8022))))))) (q (q (q (q (q (q (w 0x192c3e186c70f66 0x1ecc396860e9be3 0x192c6f886c7173a 0x6c6b84df18f86) (w 0x166c4c34d719536 0x1ef458f4df39472 0x18e631f86389beb 0x1bc26fbc28717f5)) (q (w 0x11b425a4df98d0e 0x37f629b85b09bf7 0x37fe0f581e705f9 0x13ea700c7610f69) (w 0x45400e4e0387c6 0xf646e34e058226 0x2bdc2d94dc787a6 0x2b8a704c6f11c0f))) (q (q (w 0x1d943bd4e0b898e 0x38160808e049c1b 0x1ce2707c6810bb1 0x31a427b83a50f4a) (w 0x384e08084dc9c23 0xe8270acb99190d 0x131c1ec84051c26 0xaac36c4e179c16)) (q (w 0x359e6b38df49c33 0x1e6a70dc4cf0745 0x1b343584e1d8ec6 0x387e05181808d63) (w 0x3886350855915ad 0xb3406bc0b901ad 0x38966878de89c47 0xbfa713c37d1979)))) (q (q (q (w 0x1e42714c11306ae 0x1db46878e251bee 0x1cdc18147918f7a 0x1f0c3ab4c95992a) (w 0x38966b289609bef 0x38ae2638e1709ed 0x1d041d486930bbd 0x38be22883c09c5b)) (q (w 0x17fa231c4630b69 0x118c718c46108ba 0x38ce46286c488c7 0xe641cb83f71425) (w 0x38de10d83089c6b 0x34fa71cc59109ed 0x2dec3aa4d3f8c9a 0x2fac44e87191c77))) (q (q (w 0x2e743084e3d8b62 0xd243be4e3f8c1e 0x1e9c19c87769c83 0x391645088ec9c87) (w 0x48a723c3b509b9 0x2cd417f41239006 0x392610a830e9007 0x28da725c10505fd)) (q (w 0x3936099813700f6 0x393e35a876315d1 0x1d3435a87631865 0x39463e5875a9867) (w 0x1a1c4d5838f0dd9 0x395623983ea9ca7 0x2ce634387631671 0x345c3e5876313e9))))) (q (q (q (q (w 0xe4c4248adb0eb6 0x31844f589f706e6 0xd3c66489f111ba 0x27c472882c513ea) (w 0x2cd456c4cc99992 0xb844d189ef1456 0x2cd43f54e5793ba 0x27744d189ef1cae)) (q (w 0x39663e6878e9caf 0x33244f983171cad 0x7544c189611232 0x39340d081cb03a2) (w 0xb8417688029993 0x200e4d189ef19f2 0x4ca726c6290ea9 0x15c43a4e5b966a))) (q (q (w 0x397e2a784e09cbb 0x28da730c69b0f1d 0x4cc09b84fb00b2 0xc5c4f94e63898e) (w 0x200c4ee8e511ccb 0x399e6188ab29007 0xc5c4ee8b3505c2 0x39a640181d1166b)) (q (w 0x39a4735c75b13e5 0x27ac65b89e89cd3 0x2b6c5608d171356 0xb141c988491096) (w 0x27dc4f8876306e6 0x27ca736c7c50f9e 0xd3c7348e6d166a 0x7544c189611232)))) (q (q (q (w 0x27d40d081cb03a2 0xc5c72d4b359006 0x15c51b4e5b966a 0x1acc59c4e69861a) (w 0x39b665b861713d2 0x27ac68b86b5189d 0xb144f2874f1cda 0x246427d836b0922)) (q (w 0x15c0398059061e 0x1cd439b82e910ea 0x18643b189f11cd2 0x1d6c3ae89f70f9e) (w 0x39a6099813718c2 0x39a2736c6871805 0x278c72d89f31962 0x2cd440189f51992))) (q (q (w 0x161402c83e69007 0x397259ac4f909f6 0x15c6664cc985d2 0x396e1d38cce999b) (w 0x397651b8813026d 0x2b6c4f58c9b0f41 0x16d45e288990792 0x27c264dc56b0a02)) (q (w 0x1d6c3e18b13058a 0xc5c1a3856d13e6 0x326c4fb8b071306 0x14041b581b7091e) (w 0x1644f1830f1232 0x18c03d805700e6 0x39744f281370e6a 0x28dc40189e71cc6)))))) (q (q (q (q (q (w 0x186464dc10712c2 0x27a42eb8ccc9cbb 0x398e314863513d6 0x326c731875d13e5) (w 0x397409b807b13c6 0x1d7264dc133146e 0x18c1fe8e5d8c32 0x27ac43183c9026a)) (q (w 0xf042d88cb7113a 0xe9c0d083ed0a02 0x137426d844f0a56 0x1374207875c9cc7) (w 0x279c73189e3026a 0x16ca731cc9b1006 0x15c09a4e699586 0x132c43a8e6f861a))) (q (q (w 0x2c1a731ce630e6e 0x260c58581351992 0x200c4f3856d1836 0x147400d4cc989c6) (w 0x13e402c83a108e6 0x1374227813509f6 0x398c4f28b55098e 0x2792731c9a313de)) (q (w 0x158c6648e719756 0x158c5d54cc99cc6 0x4d439b8cb29cc7 0x306c2b689831616) (w 0x200c4f38e6313ca 0xd247364e739992 0xdc09a4e6d8e8a 0x332473bc4dd1ceb)))) (q (q (q (w 0x1a1c63187829cf3 0x2582631c7450692 0x1a1c1a389f50aba 0x123c1628e091626) (w 0x278c48c89f10a02 0x21403f836b0c96 0x268c09a830b190e 0x13842958737001a)) (q (w 0x6843ae86191cea 0xf2457d4e7b93ce 0x278c4f585010ea2 0x39ec4f4865b196e) (w 0x279c73a84e10a56 0x332464d81a11006 0x39e43ae84c11ce6 0x27942638e769ce7))) (q (q (w 0x37ea664ccc91ce6 0x2ac14f80d50e06 0x31640ed8385084e 0xc3c3d581930b46) (w 0xf7c02f805d05ce 0x13ec27c8dd118e2 0x2d2c1e28c1887bf 0x111c13c836f030a)) (q (w 0x12342808e091626 0xa400f8bc0830b 0x27d43de8384803f 0x39b40c882a905ce) (w 0x27a4030830f061a 0xf244f58cb70456 0x20b20c8c3f70786 0x6143f282b50576))))) (q (q (q (q (w 0x7c09f8141027a 0x2aa20c2c501091a 0x8ac3f089eb098a 0xa6c195830f1056) (w 0x25c58986ef06d6 0x260c0e48919058a 0x2684246801f030a 0x2af402389ed13be)) (q (w 0x16c444f88d51132 0x2f9200fc1a10a02 0x27a44fb89f50e8a 0x27c432a87c30f92) (w 0x2b040b58165003e 0x16c4452889b102a 0x18641a381a10a02 0x1ef45cf89f4803f))) (q (q (w 0x2b6c04bc9e113ee 0x226c44c8ac116fe 0xad467d88b0830b 0x9c62685e506de) (w 0x10843f480990052 0x25a014c141027a 0x1fc45bf8adb11fe 0xa40b24097901e)) (q (w 0x7244c1809702d6 0x124c24584851232 0x1d142ea81850b66 0x27ac4f889e90ea2) (w 0x278c32786610cb6 0x18641ef89e5003e 0x277c4d083470eba 0x68440189e713da)))) (q (q (q (w 0x42c64d812d01de 0x41c4b08a37008e 0x1d140c240299992 0x27c44f487510b66) (w 0x198432d89eb08fe 0x31c44f1822b082a 0x279430c801f1706 0x131c26a83470eba)) (q (w 0x279c3ad80290e6e 0x4b407781a11006 0x41c4b08a371936 0x10b40ad401f9992) (w 0x8ac3dd819f0db2 0x1cc4173805b044e 0x1f0c5858381160e 0x306c2b689830eb6))) (q (q (w 0x279c2b18e6313ca 0x41c07d8a371006 0xf3c30240299992 0xdb44678b4b16fe) (w 0x124c59186ef06e2 0x25e35a874d058a 0x196c45b86d713d1 0x34643d089e31212)) (q (w 0x26635a874d0c32 0x9a448c826b012d 0xc2c4c182e70392 0x89c04c836b06e6) (w 0x277c4d089ef042a 0x18640d089a313da 0x1dac09f832c812f 0x72440f898304aa))))))))) (q (q (q (q (q (q (q (q (w 0xaec48789190432 0x1e8404c82c5056a 0xc341b582db1646 0x27b44d08097061e) (w 0x25e35a80470342 0x64204cc4c707bd 0x22744548ac110c6 0x13642da83a71136)) (q (w 0x278c5c18501091a 0x25c4f5864f0456 0x27c41a3809913ca 0x18643de87c913ee) (w 0x6844f3875d0eb6 0x14dc29789f512c2 0x279c00f852b0a6a 0x42c64d812d1006))) (q (q (w 0x33240838961146e 0xd4c71e401f8052 0x16d2014c73f0a6e 0xbda04bc7551c8a) (w 0x1fbc483412d81de 0x14dc1a98ab50ec6 0x7e00f8e64830b 0x1d520c8c72117d5)) (q (w 0x123404b42278c76 0x2af455440978c76 0xcb6325875c8657 0x13ea1b7c7c90eb5) (w 0x124c37843df9706 0x200e03d83a28fe3 0x13e4407c47307cd 0x28de26789ed89f6)))) (q (q (q (w 0x1cc5cfc1c9026d 0x1adc1e385fe9783 0x332635a87a09937 0x16da67dc3730ae2) (w 0x13f2732c6ef15ee 0x17bc1084e6d98e2 0x5e47334e738086 0x39de5eb89dc9ccf)) (q (w 0x4d273cc1a10265 0x7c72b4e7b806a 0x2f9e5f38782803f 0xc0472bcad90421) (w 0x1d5472285ae9cfb 0x2aa273fc74b0ada 0x2dfc10a8c7b98f6 0xdac471830f157a))) (q (q (w 0x1d2c39d8c510eaa 0x17ca740c3c90c52 0x16d2741c69f0412 0x1d52742c1af0ada) (w 0x19543ac4e8791c6 0x2ad2745c7c31d13 0x14dc7124e8d8e9e 0x37447084e258a56)) (q (w 0x35144f18e171c16 0x1d743e189f11c4a 0xb844d1875b098e 0xc8c4f9831513ba) (w 0x19843ea801f127a 0x1d743ad89e513c6 0x27cc2d385050a1e 0x1de400f893d0646))))) (q (q (q (q (w 0x258467a8e289c23 0x38442d88e178a6e 0x6fc4d189ef1136 0x24f418a89dd05c2) (w 0xaac6784e11803e 0x27bc4d18e1699e3 0x24f418a89dd05c2 0x33d44ee4e17803e)) (q (w 0x389600f893d062a 0x1a1c4f887c319d1 0x1d045f2878313ee 0x33bc13489e9066a) (w 0x311c08a8ad91862 0x25841a78779001a 0x27bc17089a31c52 0x4ac062891899d3))) (q (q (w 0x76408d818d1a22 0xabc4fb8b0b1306 0x206c56d83931d1a 0x229444c8853100e) (w 0xc342d385050b62 0x33a4080887506d6 0x3bc0b580931582 0x6fc3bc8ab31862)) (q (w 0x38947148961069e 0x27744f782e11346 0x24f419189f3062a 0x38444088e17003e) (w 0x31663589e48127 0x40443a8c710126 0x38a46748ab31862 0x268c4f78e171c4a)))) (q (q (q (w 0x27cc18a89dd05c2 0x1de400f893d0646 0x39aa049ce111582 0x33e417f412b8646) (w 0xb844d189ef100f 0x7c49e831513ba 0x21d24b0c09313ea 0x25844f2c1150202)) (q (w 0x7c49e831513ba 0x31761158c5c99d3 0x186c68b8c530c01 0x27ac2ea874d0d6a) (w 0x1d8418682150456 0x27dc3e4879513e2 0x37a43c88d51050e 0xb844d189ef13d2))) (q (q (w 0x3a2267ccab306d6 0x17b43ca4d118f92 0x82413483390eba 0x33d45e68bfb19f2) (w 0x24c4fa89a313de 0xc8c4f98ce91566 0x7c49e831513ba 0x17ac30385d899d3)) (q (w 0x1e145fd8739061a 0x134c3ae875b0f16 0x24c4fa896119d2 0xc544ee82e113de) (w 0x7c49e832313e6 0x176623f870c8127 0x2f122f5c3c909dd 0x16c2094cc190252)))))) (q (q (q (q (q (w 0x175c71f460795fa 0x9d445f47858c8a 0x1196232846a92c3 0x2b6c55e86bb078a) (w 0x2bf658285fe88d7 0x35da625c74d1895 0x1baa674c5d50e82 0x33e635a8c4b1206)) (q (w 0x13626a8c3a709b1 0xc5473b4d77898e 0x39c2708c01f127a 0x158c70889830ada) (w 0x4ac49e49838126 0xb84736412b803e 0x260c60d87eb13ca 0x268c4f7831513ba))) (q (q (w 0x24c2b1801f127a 0x260e1da84d88127 0x306e55e8b7f1881 0x31062e5847f0ddd) (w 0x33ba708c4c71ba1 0x2acc4ee4e17821e 0x389600f893d062a 0x385c43a80fd0fd5)) (q (w 0x1f1417089a313de 0x27cc18a89dd0256 0x279c00f893d0646 0x27946184e178126) (w 0xc544ee82e11c2e 0xc8c4f9812b0f96 0x24c4f3801f127a 0x8541864e179c4a)))) (q (q (q (w 0x1d341e486051cdb 0x2ca44f186250d6a 0x27ac68b8909116e 0x27741708c7118ba) (w 0x1f3c4f88e17062a 0xdac3e589f50ec6 0x4ac3e289f71c4a 0x7c49e832313e6)) (q (w 0x31c4062809313ce 0xc544ee82e11c2e 0x2382062c01f127a 0x8ac4f588f1071e) (w 0x27c43e289f7042a 0x4ac3e589f50f9e 0x7c49e832313e6 0x3144f4809313ce))) (q (q (w 0xc544ee82e1061a 0x1faa062c01f127a 0x4ac3e280c513ca 0xc5419189dd13e6) (w 0x7c49e809313ce 0x178200fc9a313de 0x1e0a049c5d50c36 0x14cc3468be91586)) (q (w 0x4ae6c98754818b 0x238650f862f1af2 0x268e26c804109b5 0xf9a4f1c0831761) (w 0xe524f2c6670ca2 0x1b3c3dc49e981ce 0x27a608589e893d7 0x17225d8c1ad17e9))))) (q (q (q (q (w 0xedc2704c5d895a 0x18ec6004d938222 0x179270bc3970732 0x1b1c3d94e258c6e) (w 0x36be6d783fc9ce3 0x39de00d80110729 0xe741cb81f31c49 0xa1c1074e258e7e)) (q (w 0x3a3e04781349d13 0x1e52748cd0b1445 0xe5c5f04e938aba 0x1b9c3d04be1873a) (w 0x13e423984fa9d2b 0x3a663308df69d2f 0x3a6e27d84730b45 0x4ba74ec55d16a9))) (q (q (w 0x3a860e48e9f8112 0x3a8e26d844f09b9 0x13d26dccdb909b5 0x165c27c4ea587ba) (w 0x3aa662985fe9d4f 0xe741cc86b51a2e 0x3ab612c89de9d57 0x35e650f87411af1)) (q (w 0x1d8c7558a23196e 0x3aa46254eaf946a 0x1d8c1ce83990d6a 0x3ac62a684e09d53) (w 0x2e9a759c4c709ed 0x284c45482c1091a 0x194432785df13be 0x1a1c1ce83970c32)))) (q (q (q (w 0x15ec7544ba78e82 0x1ecc70c87b69d6b 0x3ade18989f89c33 0x138439b878b05fd) (w 0x3aee0868eb9999e 0x2fd275ec4c71ad5 0x41c5b24ebf837a 0x1d52761c4c71d83)) (q (w 0x18ec762c86711da 0x1cbc3c94ec79c2e 0x3b2e1ed84189d93 0x3b36083835312c9) (w 0x1382767c5510b9d 0x133c0764ed1876a 0x261a769c0f905ca 0x132c26d4ed58396))) (q (q (w 0x289c00b8e769daf 0x3b662658e469cef 0x1d5276dc5d70be9 0x36be1cb83991b5e) (w 0x3b762bf85851ced 0x3b7e2c087730a51 0x3b8623784710f71 0x113426c872f0f1d)) (q (w 0xd345f94ee38892 0xb1424886ee97e7 0x3b9e0ea891d1dcb 0xe52774c4cd09f1) (w 0x112c7714eeb81f6 0x35e66bc8a349dc7 0x1bba5f0c74517c1 0x2afc71a4eed8582))))))) (q (q (q (q (q (q (w 0x14045548625157f 0x3bbe1cd8a13091a 0x4ca778c6510eb9 0x3baa779c965020a) (w 0x23c4a14eeb8216 0x3bde0838b549deb 0x3be625580a301b5 0x104a77dc4990e1d)) (q (w 0xf4c24c8657076a 0x3bfe36887089dfb 0x1052780c22f0cdd 0x3c0e27e807b08de) (w 0x3c1603c80830729 0x69c783c56d0b61 0x3c2e0868b549e13 0x4d2786c3b51aed))) (q (q (w 0x3c460428f0f8216 0xc3418782e716d1 0x277c111824f04a2 0x289c31486411446) (w 0x2e6c0d38df29e27 0x28d428683530052 0x14ac2a685591436 0x27e426c89650ac6)) (q (w 0x336426e810709f2 0x3e45144029898e 0x3c56174830c9be7 0x288c4ef82231e0a) (w 0x2cd278bc6290c82 0xba4267830d0446 0x3a242f84f199e0a 0x3c6e3998e898bea)))) (q (q (q (w 0x261a78ec4ad0839 0x70c78fca1b0ada 0x2f5c4c34f2183a2 0x3c8e2b5856d1472) (w 0x277c792c2031939 0xc5c4fc82e10642 0x3ca6111824e9e4f 0x4da76cc0fb1db1)) (q (w 0x1d745184f2b80f6 0x3bba797cf271e5b 0x1ef450d8a390ad6 0x39bc6434f319ca2) (w 0x26b426e8f338e6e 0x214c16083929e6b 0x28d445e81a106a6 0x1d447988603026e))) (q (q (w 0x285c10a805706d6 0x131c5c1830b1e6f 0x3ce61ce83990e6e 0xc2c1868c851e6d) (w 0x288c4ef839d0732 0x123441f8e34990b 0x6842e38a1b0a02 0xbda41fc52b1426)) (q (w 0x217c3f98b7f187a 0x247424883fb10d2 0x20fc09b806300e6 0xe741cb83990ea2) (w 0x4da41fc7431426 0x1642dc80998132 0x20fa434cc6b1756 0x285c7988a3506a6))))) (q (q (q (q (w 0x136464282db10d2 0xe544fc89651e72 0x3ec085810d020e 0x1d6c30c8f3501de) (w 0x196c5168a2313be 0x3cbc32a865d196e 0x14742398e76907f 0xa426c84fb09f2)) (q (w 0xa67978619098e 0x30f609b81d51239 0xa641f80291461 0x13746e8810b0729) (w 0xa450984c71db2 0x4d403d8c868053 0xc6c4fc810d199e 0x191c32f89df135a))) (q (q (w 0x321641f8a311e5e 0x4d426580831a45 0x2472798c9ad09ba 0x219c0ea8e350922) (w 0x1d5476388ed1436 0x3c144fc81370e7e 0x284c79880fb021a 0x1b461e8a1a9e0b)) (q (w 0x30f66d78ec700c6 0x27e4170810d100d 0x30f439d873f146a 0x289c4d68f0513be) (w 0x201e5098a310c32 0x26b40868f33199d 0x72478f84ec987b 0x4dc48e8abd03aa)))) (q (q (q (w 0x1d54031806d11c6 0x30f44fc873f1b5e 0x141c3a5839b0732 0x28b432c864313be) (w 0x1d2c7978619100e 0x28c46428a130a0e 0xa60148a17107e 0x201e08582e119dd)) (q (w 0x1e3a41fcf171e25 0x30f63b6869b0f7e 0x1d6a642c2150c05 0x14ac6314ec78f7a) (w 0x1cdc17084d913f2 0x1d443018215061a 0x2e9c4538a2316fe 0xe647638a351af2))) (q (q (w 0x186450f839d072e 0x3aec5f089f89e0b 0x2cf451a88a913be 0x35cc7778ea9116a) (w 0x18643ad8a1f0732 0x3c1451c856b0e9e 0x13b2777c0290eba 0x284c280848d157e)) (q (w 0x15ac7778a230c9e 0x18647828a390e9e 0xa41cd83990eba 0x8541118e90957f) (w 0x261c7128b0713be 0x28e4791856d13f2 0x2af45bf8bdd09da 0x1d5447288e31152)))))) (q (q (q (q (q (w 0x1d2c39e85030c5e 0xe6c1cc8abf1462 0x2f4255fc029143e 0x15b451c89870d8e) (w 0xc325e8c5630ad6 0xb44165826905ce 0x277c111808f04a2 0x186431a86371426)) (q (w 0x13b455e88e30eaa 0x26b41cc8a2317a2 0x1d2c516839b144e 0x261a5e8c5030e7a) (w 0x28e42b68215160e 0x2dfc5ee84ed1a16 0x1d2c1cd8399157a 0x1874743861d0a06))) (q (q (w 0x1d2c39e850317a2 0x38963e1875a97a3 0xdac39582db0615 0x28d43a08e8d0ec6) (w 0x221c486875b0f92 0x28e42b58bdd1102 0xe741cd83991c4a 0x19843ae4e918ea2)) (q (w 0x3a44777c5011426 0x3c163e487589d23 0x28c4748832d1445 0x287c55f8a2d17a2) (w 0x3bac26e4abf8052 0x284c5e8c4c71ba2 0x3a4655f8a170a1a 0x2f4655f8bd1142d)))) (q (q (q (w 0x3c4e55f8c37142d 0x156451a83491c79 0x684295851d1cee 0x3bac02c813709b2) (w 0x2f4450986351e26 0x13ec4fc856308e6 0x285c2638cd909f2 0xa450f873d157e)) (q (w 0x88c4ef4bd19d22 0x3a4630e86371446 0x342c6decdbd0ea9 0x3c5e0c981369e27) (w 0x31c402b8a3309fa 0xc1c336822d0f86 0x21a477543078546 0x137426c810b020e))) (q (q (w 0x21a63ad875d098e 0x2afc50b8bd11462 0x72c77989f89467 0x26ac4c38349069e) (w 0x22b456d88fd11ee 0x28b43b18d79114e 0x31843e786191472 0xa450f875b0eba)) (q (w 0x28cc50d8e51146a 0x28c2014c869142e 0x3baa014c029062e 0x153426c486980be) (w 0x2f462a784d8957f 0x3bce2a787c115ad 0xe5278fc2230619 0x132c64e82011cde))))) (q (q (q (q (w 0x27e4170810d199e 0x28cc50d8ead0052 0x28ce68487ea8053 0x26b4756c10d15b2) (w 0x4d2791c2e1144e 0x242797c0370082 0x4cc20381d51e32 0x3cbc1ca8c69026a)) (q (w 0xc5c4fc40918052 0x15c02c83de9e33 0x3c667918f189e63 0x1d72791c4270b45) (w 0xe52799cc69080a 0xa47978f331c22 0xbda799cf191462 0x3b1c16d8a350692))) (q (q (w 0x35cc10a8a39061a 0x229c3f98b7f0c06 0x1d145f081f31162 0x3bc086875113f2) (w 0x287c4ef81351446 0x2cf430c840f0c9e 0x3bbc516875d076a 0xe741cc8f33142e)) (q (w 0x286c78c8a310052 0x266798809883e7 0x1d743ad8eeb020e 0x3c6451880291e5e) (w 0x7cc5098501142e 0x147473b4be19436 0x11cc5f08b551d46 0x285c26384f909f6)))) (q (q (q (w 0x286c0f98a130a02 0x4dc02c8eea83e7 0x13ec76e85c11d46 0x28c43ad84c709f2) (w 0x34aa5f0c1f31e32 0x14ac11589f9165a 0x288c1868349069e 0x35cc16d877d0ef6)) (q (w 0x22b45bf87f511fa 0x35e43a08687114e 0xe6c4d68399143e 0x28b43ae8619073a) (w 0x285c3a7875b0f9e 0x318451c876317c2 0x3cbc0f98e51146a 0x3bbe0148f191462))) (q (q (w 0xc3c099805713d1 0xdac0e58aef0332 0x3ad47558563130e 0x3bbc65b8a231d52) (w 0x28e4516874f0ec6 0x1d7463087cf0c32 0x28d45f08a170eb6 0x3c6451881f31ca2)) (q (w 0x285c672898683e7 0x217c04881cb15b6 0x148c0b783fd1b72 0x4cc26d80ed00c6) (w 0x3bac17484cb026a 0x7cc1cb8399072a 0xa41da8a13077e 0x3abc1908a308123)))))))) (q (q (q (q (q (q (q (w 0x21843a7836b1152 0xff44ef8a17061e 0x18c03c8f3100ae 0x7cc1cb8399026a) (w 0xdac4548eae82df 0x36bc18788611462 0xe64031805707fa 0x3b5450d49e9872e)) (q (w 0x2af456d8bdd19ca 0x2f860f9839b0732 0x14dc3708ee71435 0x233c5f2877d1c6a) (w 0x4dc5f088f510be 0x1de40f9874f13d2 0x37b24f4c7631426 0x3b7409b8a1b0342))) (q (q (w 0x285c27c8f310ac6 0x34844b2874313d2 0x43408384d513f2 0x1de40f9809102de) (w 0xa41da8a130776 0x18ec79640918ec6 0x43475b416f8c32 0x3c8450b49e98266)) (q (w 0x158c29b8bab12ca 0x27a40d085b50b6e 0x123471a8865113e 0x318432e8a1b13be) (w 0x24451c81f30eba 0xa41da8a1302de 0x2447938a308123 0x284c70b8a1a8123)))) (q (q (q (w 0x131c58b886711ce 0x285c51c8a23115e 0x1d2c3a387491af2 0x287c0f988e10c5e) (w 0x2d5476689f882df 0x2e9c50d49e99e16 0x1d4451c8a2318c2 0x14ac4f48a170e9e)) (q (w 0x1d0438c89ab0ef6 0x3a8a4f4c75d0d0e 0xf041ca8eeb0996 0x180c511864f0456) (w 0xa41ce8399042a 0x15b42764ba78c32 0x285a5f0c39b0732 0x2f843d58daf89f2))) (q (q (w 0x31841c08a1b130e 0xb6c3fa87631472 0x2e9c5c1830f061a 0x2af45bf88fd13d2) (w 0x18646bc88a7115a 0x5bc518875d0eb6 0xa41ce839b1e5e 0x287c3a0877903e6)) (q (w 0x198c3ae40918122 0xc4c51889df02df 0x2460488a2d062e 0x2444fc82e11d59) (w 0x1d72048ca27135a 0x186441f49e98caa 0x2f861708f24907f 0xb8464e873d1a99))))) (q (q (q (q (w 0xc5c79389f9143e 0x1d526a6c39d072e 0x1cf44728a390e8e 0xb840868ad91a12) (w 0x35344fc8a1f1152 0x289c4d683171e4e 0x151c73b4d4d83e6 0x13ec26d8ea308e6)) (q (w 0x24451a84c709f2 0x88418989de9af3 0xa479782e9072a 0x36ba6f6c2e113f2) (w 0x124c58985630ad6 0x31645e0891d058a 0x6e46f6830f06d6 0x27e41ca8965068e))) (q (q (w 0x1cdc17082e91d82 0x286c0148f2f03e6 0x28b47638a391ca2 0x24760488a3506de) (w 0x180c5d38cb71445 0x2f743a788851172 0x7cc1ce839b0732 0x35e21cec2150eba)) (q (w 0x285c26384fb10d2 0x286c0148f2f073a 0x28d47638a391ca2 0xe766a68a310122) (w 0x24341c98e951d09 0x2af444388531132 0x26450b8bdd1112 0x6e41be89870ae2)))) (q (q (q (w 0x27e41ca8269068e 0xb9c174891d12ca 0xc34760836b05c2 0x28b41ce8b83061e) (w 0xdbc7978a1b1472 0x1d747288ec70eb6 0x26b41cc8d4d1462 0x7cc014839b144e)) (q (w 0x184a048c091146a 0x288c4ef873516e2 0x3a4430e8637061a 0x284c1da83b7143e) (w 0x26b43ae8a31107e 0xa604886190052 0x168a048c64b1e09 0x23c09b41f38f56))) (q (q (w 0xe6e77a81348733 0xc421cec58b1b75 0x80c5ed483f8702 0x206040841490d3) (w 0x1f1c211849d0d61 0xcee1bd833a8d63 0x13f427c83e31c35 0x80c17182fc923b)) (q (w 0x87c1658250930f 0x110c28b8420843f 0x180c14c8218935b 0x175c58849df8bfe) (w 0x1a1c09585de9427 0x44c180412b8e7a 0x189464d4a1f85c2 0x7040d789149447)))))) (q (q (q (q (q (w 0x2e9e0df8bb8945b 0x1e8e134835b0f45 0x4400b801b1145 0x128c00b4bb992a2) (w 0x18ec5424c9b892e 0x2ddc5f84d4d8c52 0x36be19782689af3 0x36ee3c9878f0516)) (q (w 0x9226f6c5030b61 0x38e270bc03f0066 0xd4c5d044cd899a 0x6b42da4ba18ec6) (w 0x42456c4e1b891e 0x284e3248a129c6b 0x1b6271cc54d1639 0x270273bc2ad08f6))) (q (q (w 0x2cf432889b11a32 0xd3c5f54d1983c2 0xc7c49c4e918a6e 0x383c19c8d129d2b) (w 0x884111826910e2 0xb844e381dd03f6 0x26840868e949a27 0xbf41868d131d2b)) (q (w 0x33d45e682ff188e 0x3aa617081dd138e 0xbf475482031d29 0x77467a8bcd05fe) (w 0x21c274ac2e1138e 0x3a545594ea9822a 0x3aae18f89a09d2b 0x30c2756c48d1785)))) (q (q (q (w 0x271c55983570202 0xb8474a81dd19ea 0x30c418682211d52 0x2acc74a82e106ae) (w 0x3aac4e38cf503ba 0x344e1018d129d53 0x5d606c817501a9 0xbf41868d131d55)) (q (w 0xb8475482ff188e 0x180a623cab319ea 0x7940f087510792 0x1d0434385e09a27) (w 0x344c4e08645137a 0x226c44c88a916fe 0x7940ef85011d0a 0x3852754c48d0c32))) (q (q (w 0x247407c8c711a46 0x2b6471a84fd09f2 0x7745598d090f56 0x311c49c82e1138e) (w 0x1d943fa4e158eb6 0x1c43fb88290986 0x8dc378848b0926 0x22a435b882711a2)) (q (w 0x35d464188b1114e 0x1d0434382c10ea2 0x193c4de89a11382 0x3aa44d88b29167a) (w 0x1d7430c8e15136a 0x7843ad87c3139a 0x77c004800503c6 0x27544e289a903ca))))) (q (q (q (q (w 0x311c5eb897f1d2a 0x1463089b8800b 0x1e741b5830a800b 0x1ad430088b91216) (w 0x2682004c1e503c2 0x1802038c65104b2 0x27043a686b518da 0x18643e789cd00e2)) (q (w 0x7940f0875d0eb6 0x275400289d90ec6 0x1d3400440719d2a 0x17942608e5a8013) (w 0x77c0f188a90e56 0xc1c559423783ca 0x26d41e1875b07be 0x8dc45a8d130c06))) (q (q (w 0x19844de89b10e82 0x244e686630caa 0xb840f281e10c32 0x27543b18c471272) (w 0x27644e0874d1d2a 0x1d6a004c75d000a 0x1d7432582378faa 0x140388009060f)) (q (w 0x14ac5cd40059d2a 0x43417f833d09be 0x1c608a8ca88013 0x24e23fac3211341) (w 0x42465f47f78646 0x25fe1708c9c904f 0x7744bf81fb1465 0x42443841dd938e)))) (q (q (q (w 0xc3411081dd01f2 0xa7c12541dd85c2 0x27440ee87f690e3 0xb8403841dd800a) (w 0x27440ee87f48fef 0x8a46404005800a 0x1fd6798813683bb 0x1ad44d886611399)) (q (w 0x7940f086011a26 0x153c3c749a98c32 0x271e39b8300938b 0x391a519c2030b76) (w 0x1b1c5f84c47898e 0x1a1419e879498db 0x32a622083f69903 0x1d726e9cdd30c01))) (q (q (w 0x15ac3cd4e158cba 0x14dc5964e5b8ec6 0x3aa624785b69d2b 0x3aae4de86871ae9) (w 0x41c17b835312b9 0x1d0c0ef81e301de 0x2732757c005134a 0x198c4de8d750d0e)) (q (w 0x26943a186190cba 0x26843ae8d75800a 0x26943a18eaa9d6b 0xc5c4d24eab800a) (w 0x1b3477d4eb7800a 0x3adc3ae89d09d9b 0xc4c4d24ed58c32 0x22a475a8edd800a))))))) (q (q (q (q (q (q (w 0x3b9e75b89d09d6b 0xc4c4d04eb59d6a 0x144d28b3d1dd7 0x3bd63288eea9ddf) (w 0x3bbc4d88d131382 0x22d400289a50eba 0x344e75b89d11d6a 0x3ad600283151349)) (q (w 0xc22689ced51a25 0xa343564eb785ce 0x228445d4ed588ae 0x140424689a90b6a) (w 0x34644d889c1071a 0xc4c4d086670ca2 0x15ac3ae8005134a 0x3b1c1b789d9139a))) (q (q (w 0x344c4ea8e511372 0x26e61648c489353 0x14fa624c46f0ba5 0x151c26c4d138876) (w 0x26a418b89d09a33 0x1d7a4d4c005134a 0x3bd44d2475f8f86 0x27043a589d1000a)) (q (w 0x26c2777c9a90ea2 0x22ac7558631167a 0xc4c4d589a111f6 0x1d7c4e68719137a) (w 0x27541a487511382 0x276477787590f7a 0x26a43a589d10e9e 0xc3a3afc005134a)))) (q (q (q (w 0x1e143d489b18446 0x1d643a889c10ebe 0x27643a589d11dde 0x269477589a90e9e) (w 0x5bc4d0475f800a 0x3bc51747859dba 0x1fcc45482f70bca 0xd1c30088bd116a)) (q (w 0x27643a286b50e9a 0x19443de89bd1382 0x78c0f0875b0cba 0x144d281e503be) (w 0x257430c8785139a 0x1d7c4da84c71d82 0x26947758eb51272 0x318c4de41df800a))) (q (q (w 0x136c32e83a70a56 0x3b7475789a109ba 0x131c00289a503ca 0x3ad449c875f136a) (w 0x27543c289cd0c32 0x35d477541e183be 0x26940f0883b115a 0x1d740ef89d5000a)) (q (w 0xe9c2f340059dce 0x1a84253871083bf 0x78e26385ba83c3 0x312a0f2c7610f6d) (w 0x20c787475f98a6 0xa601489408f0b 0x34a23d4c7bf18d9 0x187468549398f8e))))) (q (q (q (q (w 0x25762638ea69283 0x26b210fc64d043d 0x151c47949a18cea 0x269630d8d7291e7) (w 0x1dd24d4c6311475 0x4c51b47758eda 0x26d63b68d66935b 0x2e82358c42f0d61)) (q (w 0x1f1c48249bd8e86 0x27060068a24920b 0x34aa4e6c7c11a61 0xac410b49d1821a) (w 0xac669288e0842f 0x4aa470c7511835 0x1d04601412b8c5e 0x27662118de693ab))) (q (q (w 0x11aa04bc50d012d 0x1cec71e446b8aee 0x28be2838e80944b 0x12f625f84230979) (w 0x269225fc321003d 0x132c6f249a58e9a 0x26d63de89b49477 0x27025d0c74f1cb5)) (q (w 0x189c10b49c180fa 0x6163a18184842f 0x24ba235c48308d5 0x2daa601c9f3011a) (w 0x348a60dc9f300fa 0x31b663484fb1732 0x2d72685c74d1ba5 0x157408983611976)))) (q (q (q (w 0x32ee76a818096bb 0xeb6437885b0759 0x3c12692c7c1178d 0x11443cb4d298cc6) (w 0x34c625785d29a57 0x1424262811909e5 0x1d626b3c7510792 0x17bc1e04d738cc6)) (q (w 0x1a1c5f34d758086 0x1d445434dd3891a 0xf242ff4de58e96 0x350a71ec5d51bcf) (w 0x2af427683f70982 0x350e476886711c6 0x1ce26d4ca771b51 0xd7c3cb4e5b8eda))) (q (q (w 0x12c10c4e818d46 0x1e4110824e9d57 0x1d5472285b69d5f 0x1d441e484f29c8b) (w 0xea434485de9d6b 0x136a76ac7250e2e 0x70c0ad4edd98fa 0x32720adc19d033e)) (q (w 0x39120cfc10d1cae 0xf0426f4e57891e 0x15c42b68a609dcf 0x26342b5899e9dd7) (w 0x18d45244eeb9dd6 0x374a67bccf714f2 0x2f644d54dd38e82 0x124c2478a4897b3)))))) (q (q (q (q (q (w 0x312662485cc9ddf 0x1bba77ac7bd178d 0x312a148c2910532 0xd343bf4aff95fe) (w 0xaa41448dae9df7 0x664598817d02fe 0x4045148a3a8513 0x2cc602f84fc9453)) (q (w 0x1e826d7c05909f9 0x1a2c5a54c4f989e 0x142f285e10882 0x2061db80809e33) (w 0x3c863b485730f35 0x142b985771695 0x16d421d85b09e4b 0x31360028c4c9e4f))) (q (q (w 0x31e266ec00519b9 0x145c74c79800a 0x1f6e00287da971f 0x1fa2005c0050015) (w 0x143f047e9800a 0x1f9600287e48fc3 0x2ba416c0051059 0x1441740af800a)) (q (w 0x20ae002882a905f 0x322a12ac00504a9 0x145a54c8b800a 0x16002885c9697) (w 0x304242ec51d0b41 0x385453c471d8e3a 0x1741cf4c11953a 0x2e6407d80d509f6)))) (q (q (q (w 0xdbc4aa892f0112 0x29746888a529e5b 0x35742f38c111e5a 0x136c26c89a3074e) (w 0x296a608c71f0e26 0x30442638a5d06de 0x2a8c0b78a9e9823 0x14ac29f815d1822)) (q (w 0x9b424a86c31552 0x2314447826b0572 0x1ff46cd8b4b10f6 0x11fc37384611052) (w 0x19dc2d885b51e4e 0x21ee14982af0052 0x1a6c35180430425 0x19943858253083a))) (q (q (w 0x268c07d839e9823 0x151c26484db09b2 0x30441288ddf0442 0x2a740478b870cca) (w 0x1e41108250970f 0xf045b586591823 0x136c26c89a301f6 0x11cc2d184270a8e)) (q (w 0x297426384fb09f2 0x2a745c38a4b0a02 0x192450a4b878b4e 0x88c295843704a2) (w 0x2a1c2d98b4b0112 0x1b9c35d87d7125e 0x1b7c15d82c519f6 0x1e644aa8aa3170e))))) (q (q (q (q (w 0x1acc0d785a70306 0x1d845c08ab50cee 0xabc014879f0ed6 0x15c41b987a10526) (w 0x194432e8a72970f 0x177c6cdc75d1abb 0x1b8c2d98b4b087e 0x1b9467d86e70d76)) (q (w 0x2e0433b81af0576 0x1e7c3b5871f0e26 0x15c41b987a10526 0x3cce62c82129e5b) (w 0x121c4bb85350b65 0x296c63c8f359d86 0x1afc5c7850104da 0x2a7c5428a791492))) (q (q (w 0x194432e866712a6 0x3cb43ae86190cc6 0xe4c149887b170e 0x2af445688a11096) (w 0x20dc41d883d1072 0x2ad43d08ab9035e 0x1dac38f87131702 0xa41b985710f3e)) (q (w 0x14d476189769077 0x31e428085b314b6 0x254c5428a491dde 0x9544198029058e) (w 0x25c241ec2930cee 0x140429a8a551d86 0x253452185b31696 0x20f467d86e70d76)))) (w 0x1dac5c08677035e 0x1e8414980290f3e 0x41ec57106e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2804229396311583113222),(4,34896210689824454456684251940765106264),(5,1769950938648330244),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(15,1376296),(20,548888),(24,126033025614159698469126149),(41,108203214755541699262603271),(56,99517749076101),(64,936859236700397701),(72,139104932995303),(73,107598678099293235598630948),(75,299617157098894243277373513760),(76,636371608386787718161515995268),(87,3189150858733424164177580376726053472253952017),(91,38884340957047103400135936313234882695),(98,2535588436701306430498064354770969),(107,62870636662092569238446220),(114,129660319644891343849947155),(145,14757530380152145592326),(148,17281931571694787523557425122422030361),(149,309521584181328974942577557572),(150,93092785762510957579747364),(173,549711270910478344306996428942),(182,837758051981418645),(183,16712081577),(186,62870636581021727692275848),(189,56826191963905616159858828),(194,314474553264218049226603929629),(200,2535588431865492539137347690135584),(207,8412530547011920011396),(238,1071984270167023791),(239,107601666485343975293861924),(240,77380587593332632860598448),(241,139103322169492),(242,1153061707239112827),(249,77681749056007523851034782),(252,10773348923201055662084),(263,810742502202318980),(264,1026915284316102788),(265,1026919682631049348),(267,4538408008270983061545),(268,1324083581899038726),(271,1085494515534733448),(275,113643491687329515422023753),(278,1035923583082487942),(283,1144052860529279200),(298,1769972931565568044),(300,1843241),(317,126034501461787381667758092),(324,38884422116383384638206448489983058068),(328,13577312602188096593959),(338,113260906135695),(344,76170738896019683243917379),(351,139654620700759),(373,1139534964633067667),(387,1144052860529205472),(396,136351522684969),(405,124825391341390493196632137),(406,16712081639),(413,77078245219249011094184093),(427,8633927506343123763357),(429,9335106447525364908189),(430,309519165702405850142901403680),(435,1135011022027194523),(439,16980582641),(442,115457101795695840444506143),(458,80273342496835),(460,110512261300377),(461,8412620620654405951636),(462,9445881522748665897167),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,262470492037476336092465086468),(471,1459221259950268420),(480,1026932878649892996),(495,14430027942),(498,963883583378350214),(499,1035941177416278150),(500,1035945575462789254),(501,1035945575865442438),(528,15053020595190753755202),(530,923326993851793540),(533,932334193106534532),(536,986377388634980484),(538,119860593524899),(561,59490092511740755843565005894603890720),(562,562209947727087625842204203496954823041094),(565,124826276857160326758129737),(606,1080987069898621072),(607,1376377),(614,140202431144134),(631,12617996333166656798742),(634,1148536116574019782),(653,126941712488478997090025498),(677,1139531116677685405),(691,106390158035981287140098077),(733,139103322128532),(734,14430126151),(748,9445818464107209556049),(757,103366958029716727928528918),(771,2576168112700238546999185020272672),(796,1080989261941514281),(798,1117018059497611305),(843,13429734148748914294828),(844,13429788193594314162220),(854,1080994217999302828),(855,1135039063399170220),(856,77078319244940828349309135),(865,13503521126143398363182),(866,13503584177088541343790),(869,1085495069049110703),(875,108203214782563847118823462),(876,1080995317645164718),(877,1144046262788145326),(878,1144045712428351662),(895,5213203265182545509298726564601992),(910,1720444882952634419),(917,126035018231867610875183154),(943,13245334269153927553118),(954,1148555905836744852),(955,1144052860663316666),(962,11342651525),(968,631425893781167081870488567970),(976,1720444884026638398),(977,626468995135826796303411855517),(980,1148557009375518910),(1005,1751936540138848260),(1006,1148555905367113890),(1007,124826092160020613624643610),(1008,1787965337157812228),(1009,8191210155471317229725),(1010,1823994134176776196),(1011,3318039),(1012,1842008532686258180),(1013,1144042960360587412),(1014,126035017979635242799349786),(1015,15385147574505182036028),(1016,111225344855152483302244369),(1017,3547445),(1018,118208238657671),(1019,12148088965),(1020,3350797),(1021,3481873),(1022,14352044320389790793794),(1024,14462382474972792766470),(1025,63778253305456582278062212),(1026,12147957896),(1027,125906229338245),(1028,3186971),(1030,3350811),(1031,1035950523265114246),(1032,3416349),(1033,11946500231),(1034,3547421),(1035,3383583),(1037,3547423),(1040,3252519),(1042,3350823),(1043,99517144965253),(1044,14499618272979467206722),(1045,1783483730447679532),(1046,1819512527466643500),(1047,1842030525603495980),(1048,14794766178158820032578),(1052,3416373),(1053,520002801737783355326028967367119250645016),(1054,2341916607226835543030821510569926711374905301535658598424),(1055,140199679279263),(1056,14942340130748496445506),(1057,124826092304153396034289690),(1058,3219805),(1059,129202415255684),(1065,3547457),(1066,3219821),(1068,3219781),(1069,3252549),(1070,8265145769249180598430),(1073,3449161),(1074,3481929),(1075,3514697),(1076,125906229469332),(1077,3318097),(1078,3318109),(1079,14610298737421724516418),(1080,8560149533948669903012),(1081,80273342496875),(1082,756685010740740136),(1083,1026900988382969956),(1084,2271892346101135253292025345753104),(1086,900800198816596040),(1087,12654903335411828588624),(1089,3449175),(1091,3514711),(1093,1134987379439861884),(1094,1143994578694602878),(1096,1080944183911415920),(1098,963850593599782998),(1099,1035908187637710950),(1104,3514721),(1105,684627416702812184),(1108,3416421),(1109,3449189),(1110,3481957),(1113,2535603293493525574025291447631910),(1115,3449191),(1116,3481959),(1119,307042983687519092713074475052),(1120,1008886589873487968),(1124,810728206269186100),(1129,3088753),(1130,3481969),(1131,657604719426961424),(1134,16711999689),(1135,128658364154028),(1136,1022571721747150195846537592854),(1139,140202833797330),(1140,98966247473193),(1144,38388006967746293205008422),(1145,1153060609002791112),(1147,1720444885033213983),(1148,36574286151890077655572502),(1153,3137905),(1154,9408979020803848028308),(1163,9335065921724982919302),(1166,1040453574143000708),(1167,1085493419378811016),(1180,1148550411231920335),(1184,13208413748962578186278),(1185,8412530547011919970441),(1198,17114521807),(1200,307042983687519092713074475045),(1203,1117012568181407864),(1215,12148048025),(1217,125908847050953),(1219,1031427681311695017),(1220,711649014467035166),(1232,15053034108739421585474),(1233,14765670533),(1234,13208440776058035019846),(1236,13577366650332836864017),(1237,14020088513050473963580),(1238,126458267238547),(1239,9408893443614701092999),(1240,15503704233),(1242,1148557009912176828),(1244,62870599741582824055120008),(1246,14020097521897922011165),(1248,8523422693281852891271),(1250,1153060609606910177),(1251,116010624778388),(1252,7748766872050815134043690043744350),(1254,9408979020254294057170),(1256,8117382633035467374724),(1258,940942028867007175288410374204),(1260,5111763974927156791759565879345288),(1263,7261830582517546880698291272876038),(1264,7748766872050815147554488925855838),(1265,761196308493181061),(1266,9187528000683587739782),(1268,16712081637),(1269,9445881516150320775343),(1270,1035946125889699974),(1277,9445872513899875238061),(1289,127008962560169),(1290,77380587633869427754893516),(1292,633901773527709959895014596805),(1294,1080968925809049744),(1295,12148048029),(1296,1026919682966593668),(1297,108203214796074095909396553),(1298,2535600813381616266739538607964192),(1300,109963310866579),(1301,1148546559786713250),(1302,86871083065377),(1303,314474553374925536918040666185),(1305,9335083949318907175060),(1307,1035946125218177158),(1309,125357748822163),(1364,103366958043230825345597513),(1365,103366958043227526810714191),(1366,76473782579684608089497653),(1367,77380661380303427791585442),(1368,99517413433477),(1369,1556661),(1370,14093884498194169839678),(1371,6346436656813730635925),(1372,1720444882952806462),(1373,13171484235866900856880),(1374,3383639),(1375,123709152665796),(1376,3416445),(1377,3121505),(1378,2535603292888878138225496202870864),(1379,2535603292888878138225496202870816),(1380,1071984270166614182),(1381,115457101795695841719935038),(1382,1153061708313116883),(1383,8892344063958369771656),(1384,8302039248048467902494),(1385,16846127252),(1386,1153060608667254932),(1387,1153061709319864540),(1388,99517749108884),(1389,3383679),(1390,3137917),(1391,38388006981251043833643039),(1392,123709488226505),(1393,115462211281029),(1394,138002199650437),(1395,3121521),(1396,2535603292889062664220725840937040),(1397,119858781192347),(1398,1148557009912430812),(1399,123705729687688),(1400,108203214782563847118823494),(1401,3137913),(1402,120960373399705),(1403,3023201),(1404,1153061709319733436),(1405,2393564522011669832017055712854048),(1406,103669742959008987713650758),(1407,2576168111189302646921681460396064),(1408,17114521759),(1409,810717207931027486),(1410,2941271),(1411,17114120351),(1412,140754200109225),(1413,17114218655),(1414,8596867351469420511256),(1415,8707894651363880632489),(1416,1044962122311188649),(1417,240188780625111996147993804832),(1418,2629941),(1419,127008023134409),(1420,123709488251039),(1421,7933005284632488460420),(1422,120960373596361),(1423,1153061709319864508),(1424,122060220735623),(1425,314470925933343354736590848032),(1426,1148557008301686972),(1427,8412724170455587283040),(1428,16711983305),(1429,140754200436937),(1430,84122639171612),(1431,120960038019220),(1432,122060220457095),(1433,9445818456959310438560),(1434,8486515702034146590857),(1435,900804048113434676),(1436,2576175540341064627155385100779568),(1437,3023207),(1438,16711753897),(1439,1116976830227611700),(1440,1134991228737126452),(1441,1143998427991883828),(1442,13171484234767120597040),(1443,1080948033208582196),(1444,15200554017583478210592),(1445,262470492037476332793191841836),(1446,11946762375),(1447,12617949331),(1448,1135017067729715261),(1449,846776247359185044),(1450,14765711508),(1451,8560185559446818193543),(1452,12752068743),(1453,891805644482478215),(1454,140754468380829),(1455,11990861078954968186946),(1456,633901773306272447823716139170),(1457,716158662683558024),(1458,139102315061396),(1459,12617949332),(1460,1053947328648847525),(1461,1116972980930379896),(1462,112713432014995),(1463,8855464059666629992472),(1464,8523301094991664005252),(1465,139100368904340),(1466,12752117929),(1467,1148546560659128482),(1468,127554691555464),(1469,3449209),(1470,1013396238090010760),(1471,3383655),(1472,14093884494344469831742),(1473,1728678),(1474,9335052421375286984858),(1475,34897276860020267605303698089564434612356766752792),(1476,9445872500154973159629),(1477,140204712927420),(1478,9445881507353287975065),(1479,3969690553638714945877731433676775144420655140),(1480,1144045712428294318),(1481,77077876482516023896047752),(1482,77379886544987041975279776),(1483,77380587593332631719485609),(1484,163),(1485,38388007003775639376035900),(1486,136904701436071),(1487,87421443252360),(1488,14093884498193632993367),(1489,1017935026519163058),(1490,112713432014996),(1491,86871619936289),(1492,14020520860264573075516),(1493,1818839),(1494,2576175541550174941234547688718396),(1495,9482765988852080984242),(1496,106389641527148872540086289),(1497,137454121795771),(1498,9482765988851342524564),(1499,1044961022799585444),(1500,981897982155882520),(1501,99139185693987379016704070),(1502,314473646569812802011127865366),(1503,115759001083088888255889478),(1504,87421443252359),(1505,2109610786955935926285395525107720),(1506,2109610787560398836092710112460808),(1507,1153061709319880926),(1508,623994323983129723818510745796),(1509,76171182140357687318487176),(1510,9335106447525834768546),(1511,15827743316089602965536),(1512,139103322128580),(1513,13023964333070359429180),(1514,2535603292888472287334577115463712),(1515,17114243231),(1516,63145550647122476797166260155119534116),(1517,12148048020),(1518,103367843486943064869191750),(1519,9335097462319832735940),(1520,125906229469337),(1521,1053940730773733538),(1522,14020097521899197399100),(1523,2535588435190149223542019976560672),(1524,106389641527147772021833753),(1525,2535603292888472296343975930331168),(1526,9445818464106941382829),(1527,314466089824209518745889587232),(1528,1153061709319880894),(1529,14020088513050675388461),(1530,106389641527148872540094481),(1531,8855464086055177527368),(1532,8486403092793753395252),(1533,12617949348),(1534,15772049460),(1535,70730683680981960566825122),(1536,812122821762973238486863757380),(1537,9150490359409638965264),(1538,2292179711696774792755625400336416),(1539,9408830389920510238877),(1540,2924873),(1541,103366241173637),(1542,314470925933343354736590790688),(1543,9335097462319832473764),(1544,1044931881915850887),(1545,12080971801),(1546,1044961022799282309),(1547,1148555359906676895),(1548,240188780625143531241661005846),(1549,74960817064825511073480744),(1550,16779067539),(1551,10671595667),(1552,39881383643390443131807643919503704200),(1553,117659019165749),(1554,72845455238512379174199438),(1555,87421711753364),(1556,114852565098911132782731356),(1557,114852565098911132782338093),(1558,905316444572688532),(1559,11806425148020893155345),(1560,9298019300196190748820),(1561,314474553079800153585719427120),(1562,366468034729768109081692176401),(1563,14430011540),(1564,14093884496544902397983),(1565,14093884498192089202719),(1566,1148557009375502556),(1567,108203214782563847118676038),(1568,7464483874264993413778714647134256),(1569,1482918),(1570,14429888645),(1571,125908511432852),(1572,1153045214430617760),(1573,14093884496544566927454),(1574,2150128559605231334346751075393563),(1575,314470926191642825358326612016),(1576,38388007003775639510253630),(1577,3137895),(1578,136905372795105),(1579,1071984270167023814),(1580,139650795937950),(1581,1044962122512515238),(1582,9445818456959444811977),(1583,66497856833787026402869393),(1584,17114800353),(1585,309519165813126866775161995317),(1586,13171538285660035973180),(1587,1013428127752904902),(1588,14430027923),(1589,1761478),(1590,118210788925572),(1591,1026924081684324520),(1592,13356122247),(1593,1144046262788087982),(1594,107900466719729889510457352),(1595,943345977527269471525785878569),(1596,314470321470415540720478142508),(1597,487341176321185540725606491530273262977062),(1598,896315842521899142),(1599,103669226351078687398985736),(1600,1139548159443050557),(1601,2393604140929220610521119093817382),(1602,108205022599511867673821254),(1603,1035943924047560838),(1604,15200626083974682902576),(1605,65969876167093161339265914265216925700),(1606,91819959591047),(1607,8855473082259450224692),(1608,815249399827603589),(1609,12148015257),(1610,68916557090809215412502669),(1611,886400735277397600362400391177),(1612,108203399286036679835312198),(1613,8634089656273023344775),(1614,99517749035161),(1615,9445872500153832251552),(1616,1121525515468800072),(1617,703177750965524787600768081940),(1618,9445818456958974943392),(1619,905311496569036933),(1620,812121612837113087063264665670),(1621,1040455769877504071),(1622,9372081014208897974367),(1623,1049465721200459954),(1624,10738671749),(1625,115458654150789),(1626,13154549853),(1627,16711999717),(1628,103366241173657),(1629,594282856124500891624589729940),(1630,127006345150639),(1631,99517144924293),(1632,14130750960895399886936),(1633,936859236700323909),(1634,1153060608667295932),(1635,846786653983331405525146026057),(1636,14093884491596093440062),(1637,8855401035659521876039),(1638,1044962122310688903),(1639,115461875736729),(1640,2535603292889062655211326757535792),(1641,314470925933311828438882189343),(1642,124807187701924),(1643,124806717800596),(1644,118210654806169),(1645,8855464075059792781364),(1646,3166850113202627131669033295454382120826470417),(1647,140202833797318),(1648,15503605895),(1649,17181794424),(1650,1720444884831887391),(1651,1359935),(1652,107599010140684363347304516),(1653,516135),(1654,1135011021691650204),(1655,1031423832416747653),(1656,16040476847),(1657,1153061709319389359),(1658,1482927),(1659,1080989268317249641),(1660,314473646385435442613838397520),(1661,14093884491596093464607),(1662,1724912746170286112),(1663,111225861386506744800010288),(1664,1157548814258872456),(1665,11806488197315359408159),(1666,11946737727),(1667,111225344855152481691631633),(1668,1148546559988039842),(1669,314470019275912684102266372134),(1670,13208332683068834390054),(1671,77380661434353220322762914),(1672,139104932995301),(1673,12839492372788973019164),(1674,16712081633),(1675,14093884496544566927422),(1676,139102919475396),(1677,38388006850629059836379167),(1678,14093884496545103724606),(1679,1080990362527146085),(1680,98966516506685),(1681,950352440980553860),(1682,1148557009174143198),(1683,9445818456959444811983),(1684,139104932995241),(1685,9445872497405053149372),(1686,125356406153333),(1687,633901773896658357116427010258),(1688,9445746396615218036881),(1689,8412616116501197168692),(1690,9408924973760431595656),(1691,9408924972107674493094),(1692,2454463750954141690464541191045137),(1693,1080973871395962929),(1694,1071984270166999209),(1695,1148550411634622633),(1696,76473782579620835676889141),(1697,513182366088748094714532029421150827782214),(1698,12987016787981905764377),(1699,126035128867289459990429732),(1700,812122821762973238486863740936),(1701,2109610786955935926285395390889992),(1702,1080990362527146057),(1703,1153061709319749822),(1704,14765670469),(1705,123314603042287727034376258),(1706,16846086342),(1707,1153061709117513823),(1708,77078171589914098054824056),(1709,1153060607593251003),(1710,1121524411662123108),(1711,886403455877045606638934597670),(1712,1026932878649893029),(1713,7674777890300112208007),(1714,120960708944029),(1715,12618036865012607426579),(1716,1148536116574019785),(1717,139102315454665),(1718,120960373399685),(1719,9150589481488032718968),(1720,1144034165945630846),(1721,140754200436905),(1722,1049450876786745509),(1723,14765711556),(1724,77380661434355422365843618),(1725,14020097521898996146236),(1726,564567156582745544208336289949),(1727,118211393142943),(1728,1711436585662906427),(1729,14020088509750529450013),(1730,307042983687519092713074475057),(1731,127008492937417),(1732,1148557009375576286),(1733,1153061709319749791),(1734,13134604256868827963428),(1735,1148557009375445182),(1736,108203214755541699464142895),(1737,120959769223301),(1738,1459210814321369092),(1739,77380661380308928101482672),(1740,107598678076773038438522948),(1741,136900539891812),(1742,1720444884563615838),(1743,1720444884764835899),(1744,881448370657337264750505599044),(1745,108203214755541699463929863),(1746,812120101089506725772310945817),(1747,108312969494662),(1748,1026940575633997924),(1749,631425591586668718407550746814),(1750,15503909065),(1751,122060220211335),(1752,14094172729670101811294),(1753,14430027871),(1754,14429184071),(1755,14093884494345342009403),(1756,9298167939327006572692),(1757,633901773896631326170330546338),(1758,13245307245357341409368),(1759,9445881522748665594029),(1760,77078356138430074877026466),(1761,72845418376549429549342860),(1762,1148557009375428796),(1763,579421832775745762476176982148),(1764,2271899778577775274351287710793772),(1765,9445818460806795624557),(1766,1148557009375109293),(1767,981902380337037398),(1768,118211594494087),(1769,2535581005434293326934769056317472),(1770,9150553446643297149048),(1771,16846127300),(1772,812120101569158100485777981445),(1773,9335169515515287289976),(1774,14899929159),(1775,9150670547930928717944),(1776,1130528863346401448),(1777,1026936177184374916),(1778,136354877857879),(1779,886400735498763035597200875593),(1780,1026924081281597608),(1781,2576175539736011349473519827648544),(1782,106389936675054052161806368),(1783,70730573144651400432124101),(1784,1148554810352263390),(1785,1031423831812808851),(1786,1148557009912430780),(1787,140204444623080),(1788,111225787599528250737033264),(1789,8855446076609772716231),(1790,106390084249006641569333277),(1791,12617949347),(1792,1153061708312854651),(1793,127008023134343),(1794,99515802632220),(1795,13614134027244725207072),(1796,2292179711696774801765023678332960),(1797,118210990350469),(1798,14020088509751603462235),(1799,15436906723),(1800,14430052487),(1801,115461875736723),(1802,16711983273),(1803,792726454291046533),(1804,77380661420845722727334094),(1805,106389051217824415410806801),(1806,14093884498194169970782),(1807,66498484090639526938181777),(1808,1153061709319905485),(1809,72845455265533977341075596),(1810,17114800369),(1811,127005539819679),(1812,8633891475896837357725),(1813,8597182655676917653666),(1814,107599010100150317097787465),(1815,1067478469435760772),(1816,108203214755541699263078479),(1817,14462814868921438027822),(1818,815249400700018821),(1819,104465551450281),(1820,123709152665801),(1821,15532703510497325809752),(1822,886400735498763035597402202185),(1823,1121527164670107874),(1824,14020088513050675347509),(1825,1157563659545428159),(1826,2454463750953809599533818548191264),(1827,125908175888532),(1828,1556519),(1829,846776247694631065),(1830,113643491687329514750935113),(1831,2576175539736601708340871393149008),(1832,16980582625),(1833,940945655644529074519124279397),(1834,1035950524204638342),(1835,20106967047813608239381041546313072657),(1836,9335178533710866424028),(1837,1148557008368713906),(1838,2039913),(1839,139103322013844),(1840,9445872513900143747292),(1841,1761375),(1842,2292184663456931934276724996833312),(1843,76170480947882064950337684),(1844,14056855885013754445856),(1845,140748763627560),(1846,1458215),(1847,97866803740807),(1848,9445881521099398504670),(1849,1049447026616762533),(1850,108312164204677),(1851,131957436235919),(1852,10268868641),(1853,90719978160261),(1854,8412530547011919970436),(1855,2454458795566616722231602266636319),(1856,9445872508950931742893),(1857,8892375604550803300525),(1858,12986944725439730024479),(1859,15200662117170553880664),(1860,70126147164355531113824388),(1861,140204444623077),(1862,14093884498192559169598),(1863,110512261243028),(1864,309521886338924840862032855069),(1865,1139548160517439645),(1866,5645374791625588056116),(1867,14430126287),(1868,140204444623049),(1869,76775054691296552574140574),(1870,139102650605716),(1871,761196308224704657),(1872,761195758468890769),(1873,14094540948),(1874,1148544913002610895),(1875,140202162667727),(1876,106389051208817216156074001),(1877,1324083581899038729),(1878,2292169806060655839924442538180616),(1879,1044928033289609351),(1880,123708817047700),(1881,14899929286),(1882,103366958002694580072947734),(1883,12752216230),(1884,9482765972356721746068),(1885,1157564205609951385),(1886,139102650998985),(1887,106389641527148872540037137),(1888,139102315061401),(1889,139102650605721),(1890,12138502600934768312408),(1891,17114833145),(1892,1153060607593439420),(1893,8560329692229227577479),(1894,77380661380308926490812592),(1895,9445746397715199426717),(1896,125908846977172),(1897,968373436022988947),(1898,107598567378292547061915721),(1899,14765162643),(1900,125907571515539),(1901,1044962122512498852),(1902,8117513257767505510534),(1903,9408852908469007302810),(1904,1153061706366836926),(1905,140754468610253),(1906,13577312605488242302993),(1907,68916889231294380517785732),(1908,14899962071),(1909,1144031963700273247),(1910,13577312605488242360361),(1911,1080973868241920017),(1912,16711999657),(1913,140204713017569),(1914,1148557009912447198),(1915,120960708747417),(1916,72845344589573134576918664),(1917,14020088513050675216429),(1918,1085493418707771593),(1919,77380144848956864486310063),(1920,9150634525732254580777),(1921,64987400661665223802036359),(1922,139104932995304),(1923,106389051208817217095598111),(1924,106389051208817217095589917),(1925,120960708944025),(1926,125908847091913),(1927,10268770437),(1928,13490135173),(1929,2454463750953809626560364114657318),(1930,1360019),(1931,1004407730935636104),(1932,32519705027659348935003224510071125509804759826468),(1933,70126147096801536703266948),(1934,8892375602350102446216),(1935,15503605929),(1936,14093884494345342246999),(1937,9371954918370355814558),(1938,2576128491667288936085707345477676),(1939,12986944728738331992096),(1940,1044962118485704840),(1941,110511657263239),(1942,4259926953500926989395022736391752279772241951),(1943,13221699717),(1944,14429528199),(1945,76775202121113060097900676),(1946,479159614328358719859750753260680881184800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739443,get4 s2739443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ee54f8cfb1511 0x290c5a583a90bbd 0x33ec35d86e31aba 0x1c7c3898b810cee) (w 0x1e84149879f0ed6 0x194430c857106e6 0x5ac4bb46e38cce 0x177c7618443088e)) (q (w 0x31e428083a914b6 0x254c5428a791492 0x226c40a88a90dc6 0x199c43d883d114a) (w 0x186433186510cba 0x2e0455a87a1035e 0x1e7c3b5871f0e26 0x1d7401483730ae2))) (q (q (w 0x253404489289e6f 0x1aec35f8a849e73 0xfdc26385bc9e77 0x3bbc55483a914b6) (w 0xb1c5248a8514f2 0x22a455e88630dc6 0x3c9c44d8899113a 0x19743338f3b1696)) (q (w 0x1d7430c86630ca2 0x9b412a88331e6e 0x1e8433b8ab90526 0xbdc014876b1702) (w 0xc54189801f1076 0x1c7417681af062e 0xdcc2b8879f0e26 0x296c79a8b4a9ddf)))) (q (q (q (w 0x29e43608aa903ea 0x19dc4a98a49150a 0x22844248abd0052 0x1bc279acf3b10a2) (w 0x7d42468b4b0d12 0x2c8c35e8d5d1486 0x199c43d8f3b1e6a 0x186433186510cba)) (q (w 0x2ad43d086771572 0xbdc014876b1702 0xc54189801f1076 0x1c4c38e82ed062e) (w 0x213c46a85710f3e 0x6bc1b98eef0726 0x110c5a54d5d8eba 0x12340fa85b30de2))) (q (q (w 0x194c3248a4b14f6 0x2c8c35e86bb150e 0x213c46a86190cee 0x3bbe1c988511142) (w 0x121c2ef84430b65 0x1b040fa8b4b0752 0x2a1c5258a7b0d7e 0x2a7432686650cb2)) (q (w 0x214445488a11dde 0x186433b83931096 0x15c45c38e1a9ddf 0x5ac76189789e6b) (w 0x2aa4221844714ba 0x20544548abd0bbe 0x3cd4452889b1132 0x292c53d8c790752))))) (q (q (q (q (w 0x19343328659150e 0x2ae40d78a9d058e 0xa438f87131702 0x186455a8aa312aa) (w 0xa4c33b82551066 0x15c43cf876b0f42 0x88c1244f3786e6 0x33ec4978a870112)) (q (w 0xabc1368f37058a 0x1c7c5c087a11dde 0xbdc0f780290ed6 0xbb4189801f1076) (w 0xc5c6ae831512aa 0x15c438e879f0e26 0x2972777c373035e 0x226455e8aa9146e))) (q (q (w 0x24bc5258a871e6a 0x224047822316d6 0xabc129824b0106 0x3abc2b883731572) (w 0x9cc5a54a3792aa 0x123c2d980c7088a 0x31e031808f1496 0x9ce07b810316d5)) (q (w 0x111609a813703b6 0x60c35f86c1018e 0xa433b85710b4e 0x30c0f789551d5e) (w 0x31e564830c8187 0xb541294f358446 0x30c54e892f0112 0x228479a8a870d6a)))) (q (q (q (w 0xe4c42788510ff6 0x35744aa8eef146e 0x7c41d82f703de 0xbb418b83150626) (w 0x1e84359871d035e 0x1e7c3b587131702 0x2972061c3730ae2 0x16cc280852b16aa)) (q (w 0x24bc525848f1c36 0x224a38ec089011e 0x30a3fdcd131062 0x1343f4483b85ea) (w 0x58c07881890316 0x1340c540f181e6 0x3c468948938312 0x118421087fd111e))) (q (q (w 0x28de2d885b51e4e 0x228442488170cee 0x1c7409a4d5d90a2 0x3bbe07788511142) (w 0x224111864904a1 0x3c644978a8714f6 0xb143728cfb0d76 0x1c7c3898b810cee)) (q (w 0xa4c157879f0ed6 0x1b962b883730f42 0x1343618aa90249 0x1f9c0c4818b08d2) (w 0x20bc416813b119a 0xba426582b901da 0x24bc525881b01ba 0x22404788a516d6)))))) (q (q (q (q (q (w 0x6bc38e808300f2 0x4d414989550cee 0x255477783930dca 0x6bc44188ab062e) (w 0x3bc3b587a11572 0x20ec18a80290186 0x1361b985710f3e 0xe4c18b8b87146d)) (q (w 0x1344268819113a 0x6bc17683150052 0x2e0455a87a10cee 0x13606183730ae2) (w 0x168a06ec313003d 0x136c23981258a3a 0x372361c4c709f2 0x1f94416404d809a))) (q (q (w 0x1c7632e8a788dcb 0x1f9e3f288230431 0x1f9a40cc0df00a6 0x6240c680e1009e) (w 0x2eaa027c5fd1032 0x6222fec4c71d36 0x1ffa3f3c0df01c2 0x206607a81491012)) (q (w 0x1084234c4690315 0x19dc29a816301e2 0x179c331871c81e3 0x122c21e84390eba) (w 0x19742f28a788e3b 0x23363ae86190cc6 0x1b9c370827b1059 0x365213dc6770d7a)))) (q (q (q (w 0x215c13d88cd07ea 0x118438e87fd1082 0x206407881610b66 0xa433b80011126) (w 0x228442585710fce 0x1c74437400190a2 0x3c43f085b308c2 0x5863f3867701e6)) (q (w 0x94016827b1199 0x1c7421088410fd2 0x11a2012c67708c2 0x223c40487fd0292) (w 0x366a13dc6770a7e 0x110c46685e719f6 0x942d9827b087e 0x15c40d787e70f42))) (q (q (w 0x2284000816106e6 0x2ad43d0884b10a2 0x1343b5871f1702 0x20ec06e83150052) (w 0x6bc061879f0e26 0x29e2000c3730ae2 0x1864331865d0bc2 0x9613782bb0eba)) (q (w 0x180a0b0c6e30eb9 0x29243f283cd009e 0x1944333802d150a 0x1d7446686190cc6) (w 0xa4c012882d02c2 0x1e8433b80010726 0xa4026876b0e3e 0x20ec06e8313062a))))) (q (q (q (q (w 0x1f9c5bf879f0e26 0x15c40d780c3102e 0x151c2fe400186e6 0x1404012ca5b16aa) (w 0x198c3338a9f1492 0x21ea016c5a70eba 0x1d743288667107a 0x15c455a86df0576)) (q (w 0x22841c9802d06e6 0x1e6445888af10a6 0x15c455a81af0306 0x3cb4016429386e6) (w 0x442488990726 0xa418980dd0526 0x6bc0c18799062a 0x3bc1b98571156a))) (q (q (w 0x2d2a000c04d0186 0x582016c8790572 0xaec2da889b1152 0x1e8401481af0dce) (w 0x2a120b0c57106e6 0x198c32886671996 0xa4e2718bdd0eba 0x16c479380f104f5)) (q (w 0x2af440d88990fce 0x9454f40f19112 0x3c4149875d0cc6 0x3746ae839302c2) (w 0x60c3cc83150052 0x1e8455c81af0b4e 0x1e7c3b58b81156a 0x30c07783730ae2)))) (q (q (q (w 0xe82000c001009a 0xf8c17480258216 0x2e641ef830d0d86 0x297454389550446) (w 0x27944d18098809b 0x13ec061c4730a8e 0x3b0c2638bab0bfa 0x19443ea894d14aa)) (q (w 0x3c63ad875d0cc6 0x1e6418a80dd009a 0x1d343a785a70306 0x1842000c0010e8e) (w 0x5862eb82230c92 0x9ee10a80890491 0x17544d283f10bc9 0x22dc48388a90e8a))) (q (q (w 0x2646d342939212 0x268c26c810701f6 0x294c263875b16aa 0x123414985b30a56) (w 0x186448688a10b4e 0x3462149c1ef0a02 0x17943ea85fd074e 0x1d142ea84c70eb6)) (q (w 0x7bc1498a7914b6 0x241c45485a70f32 0x30a149c5010c32 0x2eac2fe84fb1d86) (w 0x296c263875b0faa 0x26421840c38cc6 0x3b0c4d185fd135a 0x11a63ad8b99098e))))))) (q (q (q (q (q (q (w 0x294c491827b0dad 0x1d6c23487d484f7 0x1ad42d9852b04f6 0xa4c061848d058a) (w 0x1e6428080f10e9a 0x228448488b70b4e 0x198c30c82af121a 0x3c6333865d0ca2)) (q (w 0x13646c281ef03bd 0x85426084c30492 0xabc0618d0d1552 0x2a1432e8a790baa) (w 0x1d6c3ea87790ca2 0x2243a286630b4e 0x1204246892d14f2 0x16d47938e1b0a56))) (q (q (w 0x60c3cc80f10b62 0x220c48388a90ae2 0x24344508909116e 0x198c18a80290726) (w 0x243c42980dd0cba 0x30e0d783730002 0x1fb417b81470009 0x954344876b05ba)) (q (w 0x7bc40f85e10bca 0x85402a82490432 0xaec35a80890dae 0x1d142ea89a5056a) (w 0x29045248d3b0e9a 0x1fcc0618a451486 0x242445b89071152 0x18641898393055e)))) (q (q (q (w 0x199c32e86510cc6 0x4487885301ba 0x251a002c1af06e6 0x26941e183c918d6) (w 0x25344a5894512a6 0x194432e8667000a 0xc5448488b70cc6 0xbda002c00101ba)) (q (w 0x143ae40c385ba 0x29342478930800b 0x17ec02c880e81e3 0x13427d84f9026a) (w 0x292c2808a5d098e 0x26f44bc81071d1e 0x77e4aa85a70f32 0x13ec27c85fb101d))) (q (q (w 0x140452e84c7009a 0x2daa026c5a71496 0x94c09a803f01f6 0x30443cc804d011e) (w 0x2aa13dc2af12aa 0xfc0ba8453050a 0x111409a841d01aa 0x3064aa85a70182)) (q (w 0x5d64aa808f0835 0x1ca438b812d0269 0xf0c1e98a5d17ba 0x7bc10d80c102ea) (w 0x3044047825304a2 0x11ec06a40c192aa 0x1a6c3d1870b0156 0x372c3be40ab8846))))) (q (q (q (q (w 0x2a8c3e987430ec6 0x2ac109412d8f32 0x17941f786028157 0x22a43a2861f0baa) (w 0x5d648488b7120e 0x1a6c05586dd0e15 0x5d453d81ff040a 0x86c543874d025a)) (q (w 0x2de40f782150446 0x2a74044825304a2 0x292c70d848d125e 0x16d4295847f0182) (w 0x1e64176827b0b62 0x1fcc2b885a70306 0x242444189071582 0xe4c157890d1142))) (q (q (w 0x144aa8a9301ba 0x243c4298315062e 0x2ae0d783730002 0x1964525848d1539) (w 0x30c12a40c18cbe 0xb1c2ff8833009e 0x179413783ab07de 0x17540ba8d910bc2)) (q (w 0x2a743268a870e9a 0x206c2b8848d091e 0x241c454890f0fe6 0x18645488909116e) (w 0x13e0608a7b0e8a 0x2a1c54e86e90125 0x13c52586530cca 0x29ec3a289071152)))) (q (q (q (w 0x8546af404f8182 0x2a1c1248a9d0e9a 0x1864329808f0cca 0x1d9c0a387ec8187) (w 0x177c42a82550d32 0xfbc41988350fc2 0x364430182c7079a 0x9243a685d5042a)) (q (w 0x24bc3268089150e 0x12342478487153a 0x9b40fb80c31496 0x1d1402781ef05de) (w 0x241c45480c114f6 0x2a441578909116e 0x17bc109404f8c32 0xc3c1248c5909b2))) (q (q (w 0x3403c82211a46 0x25540268013002a 0x2b5470b8212809b 0x178434287970506) (w 0x30c2ea81ef0476 0x29ec54387d70e8a 0x13432f86530cca 0x16cc0ef852b1546)) (q (w 0x2ac30c804f0b6a 0x374014800512aa 0xabc18b83150626 0x2b0445b88a10726) (w 0x242448688531152 0xbb4000890f120e 0x169c1b981830f32 0x1c2a000c1af0ae2)))))) (q (q (q (q (q (w 0x342a002c28704fa 0x1362ea86b50c36 0x13e0fc87e51039 0x862055c089026d) (w 0x313a060c82b1042 0x123437740c3891a 0x51e2b587a0825b 0x6c00880171181)) (q (w 0x1fa4210417594d2 0x12041e283f683bf 0x9be0dc8dfc83f3 0x38ea13dc50317b9) (w 0x13e213ec89d0e2e 0x113c6954293899e 0xf16398878e858f 0x184218cc319003d))) (q (q (w 0x2ffa222c7350ca6 0x31d42ef444f83d2 0x14fe39b830a88d3 0x14ee3fe888f0a75) (w 0x1aec3cd845f0dd5 0x23ac46a88e315b6 0x17f600588008bcf 0x1a6612b826106c9)) (q (w 0x1b0e11283e30c25 0x1b8e2b4856510dd 0x2f8a373c74f1701 0xc3c18586e98436) (w 0xc3c3748a2a8e3b 0x1e8e5bb87ba8dd3 0x1f9e1db810b09c1 0xf92400c11509bd)))) (q (q (q (w 0x19fc69e480980b2 0x190c308480f8d02 0x8ac6388616902f 0x254240cc6810cfe) (w 0x41c4ba481d826e 0x20ce3b18aca9057 0x2ce241ac2e10e71 0x19743ac483b8d6a)) (q (w 0x21566ee8604907b 0x271243cc68f1695 0x269243dc6830cfa 0x2acc50448898786) (w 0x224e1e483f6911f 0x25d2466c7630ef5 0x1bb2498ca971d26 0x131439549c58d0e))) (q (q (w 0x2b2e1df85f6946f 0x2ce607c8109108d 0x16e009805b02b5 0x4d25c3c259003d) (w 0x19fc71f4be381f6 0xe044cb4bff8d02 0x1a0c2b1856d0f76 0x39c1d04c758cfe)) (q (w 0x3dc1d040418082 0x39e0e781310206 0x2ffc685c4bf1525 0x3466170819e97ff) (w 0xb5c5ff864b1a15 0x28225ffc26304ba 0x25fc4a84d2b862e 0x90c18b83231412))))) (q (q (q (q (w 0x2ffc3288a931a77 0x24c2407cbff101e 0x19f43418349068e 0x131c5e84931867a) (w 0x34f626389a297ff 0x2e0c27c4d5d8a9e 0x36160478aee9abf 0x364618b8c431411)) (q (w 0x9c613882770bc1 0x36446cac75d1525 0x20ee30d883a9b37 0xbf4180810506d1) (w 0x31ea6e5c26704ba 0x3dc4234c7b8792 0x37763438a96908f 0x29da6fecd9119c5))) (q (q (w 0x377632e87bd1bba 0x199c6c8cd911525 0x366c6fe870505ae 0x138271dc26304ba) (w 0x24c41d38a090226 0x22a44ba83930bbe 0x2344295853710a6 0x30142ea874111b6)) (q (w 0x377453b8a970de2 0x12346c8865d0f7a 0x2a0c1578e3b148e 0xb5c5478619101e) (w 0x9746cd8dfd0e0a 0xd3c4ba493184c6 0x4dc42981cf0726 0x143c378895111b6)))) (q (q (q (w 0x37745238a97091a 0x186415786670f7a 0xb5c12382d9151e 0x3644131825d0e0a) (w 0xb666cd8dfd1262 0x20760d081bf1039 0x91c40e8ce705b1 0x1c1412e826305ae)) (q (w 0x372a16ccd9b1bfa 0xc8c504895105c2 0x2a4c16b8243062e 0x9743e287050f82) (w 0xb645348d9b04c6 0x366c69d8b868487 0x90c67182d914d2 0xb5c382875a8487))) (q (q (w 0xb666cd826304ba 0x1a1c54b87cb10f5 0x233c09686ed14d2 0x18641578de716fe) (w 0x17543338a470e9a 0x2a3c35a865d14ee 0x2a6c6cd82d90cc6 0x21ee4078a830486)) (q (w 0x26941e18b8309fd 0x30c467856316fe 0x2a5c7288a69025a 0x21ec52c8ce71076) (w 0x29dc5238a8f0d6a 0xb6432e86670cc6 0x1d346cd8619055e 0x203c54182431536)))))))) (q (q (q (q (q (q (q (w 0x366c69d84be8487 0x34aa121c2431526 0x254425f823d100a 0x2eaa11ec2430646) (w 0x17c63542d98b0e 0x17c27d480f845a 0x2af45bf8c7a90f7 0x31ee02f83e69263)) (q (w 0x3652671c6b91695 0x8fe121823f047a 0x97416b87050eb9 0x8fc11e8a9304c6) (w 0x8f611e8a930eb6 0x379a11fc7630ef9 0x2bfc44c871f16fe 0x1d3424686250b6a))) (q (q (w 0x3ad2121c56b0d6a 0x1f9441142d7957a 0x31e257fc9df0e0b 0x1cdc26d4d3b8a5a) (w 0x3bdc4ba4d9185fe 0x379a6cac52b0a6e 0x220c45b8aa90e4a 0x1d342b58ba11212)) (q (w 0x37f62b585ae9b37 0x345a71dc48d0a02 0x242c4d586ed0712 0x2dfc45c8ac1119e) (w 0x1d8c35a8687116a 0x140463a81288713 0x291c1e4848d037e 0x2264390832a8253)))) (q (q (q (w 0xcae28085af158a 0x324c4ba81c51255 0x2f9c602834f058a 0x4e4044892a9d37) (w 0x43474d81a10382 0x24ac044881c9d37 0x3a6c504481d8382 0x2f9c2b68349132e)) (q (w 0xcae280848d0656 0x30262ef8c0907ed 0x14ac29b882b09c1 0x207460483a70656) (w 0xf24280812912a2 0x12342ea89ef0c32 0x29dc3a08a47151e 0xcae3b28b4a8253))) (q (q (w 0x13642958ac51b02 0xe9c35b86b90576 0x38b42ef86eb0de2 0x227c4548ac111aa) (w 0x2eac2b185b51136 0x18645138673098e 0x123454185d50eba 0x291c28781bf0e82)) (q (w 0x137408385609057 0x177c1d38e9b89b2 0x158c2da889b1152 0x10cc21484c71756) (w 0x2a0c2ea875d0c32 0x123454b874114d2 0x3212777ca4714d2 0x7bc12483f10e32))))) (q (q (q (q (w 0x2dfc04485df0ef6 0x24ac4548ac11a8e 0x16cc162889b1132 0x12342ea823d1c12) (w 0x2eac2b18d950e82 0x20ac4a8881d1dde 0x29a454b812914b2 0x18643e28ec71bba)) (q (w 0x197453b86511506 0x198c5478667148e 0x4a63ae89ef0eb6 0x7044a880ab1255) (w 0x90a11ec1a1037e 0x2b6c4e442438a02 0x16d444c881d96fe 0x29dc30c8e630e9a))) (q (q (w 0x296424686b50cba 0x1f2c534823d0486 0x2a3c3ad81291536 0x2a0c3338a470cc6) (w 0x20ae3ae89ef0ca2 0x13ec4f2800d0131 0x143c4a884c71d86 0x8f41218a591056)) (q (w 0x2a0c21787cb14d2 0x2a3c3338a470ca2 0x1d744f7875b0cc6 0x1baa04cc1291536) (w 0x22a446a85df07de 0x339c41989071216 0xe244d286d7042a 0x26454b87410d0e)))) (q (q (q (w 0x4a454d874d0d6a 0x29dc5238a8f0baa 0x197433386631506 0x1d7430c89ef0ca2) (w 0x4a65c38a688133 0xcf41a48de91411 0x195404c822f04ba 0x1d6c3e48a970eba)) (q (w 0x3cbc1e0423d951e 0x14dc4ba810709c2 0x254433084290a56 0x29a43e48a97063e) (w 0x2a3c32a875b0f9e 0x4ca1f7c75d0132 0x6e44ba8429820e 0x25441f78beb0342))) (q (q (w 0x15ac280823d063e 0x1f3c5348ca10132 0x1d043e18a9b0ec6 0x29dc3ad87c9152e) (w 0x8f63ae8a8f0caa 0xf9a1f7c31f0131 0x13e427e873718e2 0xc3a415c42f0ac6)) (q (w 0xf9c02c81370326 0x203c5d585a309f6 0x29641f78951098e 0x1d6c3e187cf047a) (w 0x98c547864b0cc2 0x8bc3ae8433085e 0x7c46a3423d8132 0x1d9410b889b1696)))))) (q (q (q (q (q (w 0x16c424584850ece 0x289c3398e09158e 0x4d210bc6870e82 0x41c2708673881e) (w 0x203e295853712ea 0x704495808b026d 0x203c10b49c98342 0x25444e48c750c32)) (q (w 0xb043de8a9707de 0x196c53b823d0132 0x1d6c3278a8314b2 0x2b6c4f0480f8eba) (w 0x1d442d8889916fe 0x16c11649e18ad6 0x334c1b58997061e 0x14ac3ca833d181a))) (q (q (w 0xfbc4a889c913c2 0x2a6c3ea859f0ad6 0x1a0c52c875b101e 0x10cc217826704c6) (w 0x1b7c11786190cfa 0x8f42d380990582 0x196c53b864f1506 0x38ac504405b8eba)) (q (w 0x1eec1b5835d0692 0x27246ca82170ac6 0x1ef454b831f12a2 0x18644e5867f0d06) (w 0x193c54180990582 0x1d6c3ae865b14ee 0x207210bc23d00b6 0xc4c447442f8e9a)))) (q (q (q (w 0x1e5419e8c0d06d6 0x10bc44c85b10a56 0x1f5453b867d0d06 0x27242d386df0eb6) (w 0x2a6c35a831f12a2 0x196c3278a83042e 0x1d7430c8099047a 0x2c8464384f8842f)) (q (w 0x272c02d82170ac6 0x1d743278099045e 0x85e11780dc80b7 0xdac3f3852b06b9) (w 0x37a45598d19067a 0x8bc12e82171412 0x29dc04c823d0582 0x25444e4875d0cb6))) (q (q (w 0x2bd2217c05b0a0a 0x67c18287370f16 0x43475d83b71ce6 0x10ce06e8a08833f) (w 0x10bc54b875b033e 0x8bc12e850512a2 0x16c3ae865b0132 0x372c55b839a80b7)) (q (w 0x28246f482e106d2 0x8bc133825d042e 0x25443ae865b0132 0x158c598419f87de) (w 0x1ce41868c0d190e 0x2acc170833d06d6 0x272c341825d1bd2 0x8f404c822f0d02))))) (q (q (q (q (w 0x3b1c54d84331506 0xfbc4a889c9033e 0x193c32d805b14b2 0x16e04c822f0eba) (w 0x206459c89430269 0x67e1898a0905c2 0x176c33683ef12a2 0x8bc11e86df0eba)) (q (w 0x1ce2133c05b0132 0x2964263821717fa 0xcf458942178a02 0x3bd458f836b0ac6) (w 0x19f433f87bd17e2 0x291c24680990582 0x25d21b4c23d00b6 0xcf41a782ff156e))) (q (q (w 0x2acc6e5836b1626 0x9741898a0905c2 0x123404c82c1045e 0x254411e805b148e) (w 0x9761b48a9707de 0xf240838bbb09c1 0x365429b8a5912ea 0x218c45085b70a56)) (q (w 0x1d7430c884d10a2 0x25d41708e4a885f 0xc4c19e834f1412 0x1eec1b5842f0726) (w 0xda454b825d0ac6 0x264160867f0d06 0x8f402d8a47091a 0x191454183ef12a2)))) (q (q (q (w 0x85c3ae826714ee 0x291c04c86810d06 0x3234116425d80b6 0x8bc1318b0706d3) (w 0x6840d789970132 0x99c53b864504ba 0x9761f789510eba 0x4b446c882b179d)) (q (w 0x2a0c12186b514b2 0x264160875d0c32 0x8f402d8a47091a 0x67a11ec25d1536) (w 0x8bc3ae823d0c8a 0x67e1f789510132 0x8f634586891695 0x1a043418217033d))) (q (q (w 0x16e02d8a470132 0x2f040998cb1108d 0x24ac0d083ef12a2 0x25d40d789970382) (w 0x312a02dc05b0372 0x24720cfc74d177e 0x379a10bc1cb1962 0x67c4848725116e)) (q (w 0xf2435a874d1896 0x8bc02d812884bb 0x15ac517405b8132 0x15bc35f879a8133) (w 0xea46d085b68253 0xc8c5494263890e 0x36da133c95100b6 0xd1429d43ef86da))))))) (q (q (q (q (q (q (w 0x12bc2e543459696 0x10ce26287e0885f 0x145e3b285170ef5 0x16c42da852d1aa5) (w 0x46408e87e88adf 0xcae3b3832a8233 0x167e3b383430ef9 0xf9a327c7631895)) (q (w 0xb743f6467d9e3e 0x1fb61d483f68cff 0x1a343bd843b0dd5 0x23ac46a88e51582) (w 0xdc41b6882c901f 0x207664c8d169033 0x84c124482b8d6a 0x223e38f8600908f))) (q (q (w 0x342a495c6b51896 0x132c691494380b6 0x272c34188270e72 0x250c17082670d02) (w 0x16e02d8a931a56 0x3d63ed87ff01e9 0x99e14a829b0c01 0x1bba14ac48d0b5d)) (q (w 0x1ee2233c46708be 0x1df2340c3810f8e 0x1d9c3be46838d2a 0x209e3758a8c8fff) (w 0x28424a1c2c50de1 0x1a0a4a8c9851616 0x8c436b4683869a 0x25d65eb898e8463)))) (q (q (q (w 0xb8418681e91a11 0x3e4460499780b6 0xc3471a8ad90456 0x2dca4e4c2e1132e) (w 0xd043ff4105820a 0x27865eb89989397 0x27964958ceb1991 0xc2a4f7c22b0c25)) (q (w 0x2452504c7611b62 0xdd2513c1cb03aa 0x2cc03043758ed6 0x1dac194879e945f) (w 0x190c3638c568653 0x29660e88b32948f 0x280c5078c3d1415 0x155c52c4a699422))) (q (q (w 0x175c363881694b3 0x4f408f80e4902f 0x28043e68a0a81cb 0x29de39685f0827b) (w 0x83a541c6430be1 0x1d843d94a8f8d52 0x2a0e2eb8a829527 0x2da134c05b04d1)) (q (w 0x16c5ca40b780b6 0x237e02d88de952f 0xd6a37fc05b0dfd 0x16c1ab435b80b6) (w 0x2a6e02d8bc886af 0x2dda55bc05b16d1 0x16c5e64ac780b6 0x1fae02d87ea9643))))) (q (q (q (q (w 0x3422598c05b1a1d 0x16c5154b3980b6 0x2da602d8d349457 0x2d82008c05b0021) (w 0x16c00b4b6180b6 0x6e02d801a802f 0x37024d7c05b135d 0x16c6f74b7780b6)) (q (w 0x2f2602d8e28972b 0x371a3c8c05b0f21 0x16c6dd4bcd80b6 0x303602d8d7897fb) (w 0xa2263ac05b1935 0x16c38e428980b6 0x1e8e02d87a28e3b 0x1ba2227c05b089d))) (q (q (w 0x37c2fe405b80b6 0x25d453840df8052 0x4446446e99402 0x256c5eb897c92eb) (w 0x326e16086f0990b 0x225a650ccf10f45 0x3426008801b002e 0x342e04786651e39)) (q (w 0x343e00d801712e9 0x19640ff869f0be5 0x7ac0f383009a57 0x35e61c0805a9a6b) (w 0xe0458587310f6d 0x27ae1c189ea9b2b 0xe0c1344da19642 0x36ee02989de9b6f)))) (q (q (q (w 0x3b6a6e0c3490f05 0x23c5674dc78c92 0x372e3678b20959f 0x377632c869b0bf1) (w 0x32826f4c5d50bc9 0x7244894ca18eda 0x73c48a4def8386 0x37126f7cdef12b6)) (q (w 0xc226d0c7bf1b42 0x19941284e298442 0x1a1c2f44e2b85aa 0x392e1018dc68bd3) (w 0x3aee4dd81fb1671 0x2d4a71bcac71c6d 0x2d4e1bf8ac706ae 0x2fe276dc2231ced))) (q (q (w 0x9a2777c3c31426 0x9a277ac2cb05a2 0x6040bf80a1029e 0x3b6c3dd414f86b6) (w 0xe043df8b07033a 0x3b6e3b68d8b0386 0x39dc36c842d02b5 0x3cb61018bfa82b7)) (q (w 0xdde1be837704d1 0x2a2a79ac5d513bd 0x11dc2d04f379426 0x16a79dcd4f17e2) (w 0x1acc578405b958e 0x6c00b801c9e7b 0x21a45314f3f8022 0x5341444f419402)))))) (q (q (q (q (q (w 0x3f408788a28513 0x37cc46b4f43926a 0x1e40448083124e 0x3d1617488c891af) (w 0x2ce475d835f05f9 0x1c3a75dc9bb05c2 0x12ea7a3c4ad0cca 0x3d2620c84150cca)) (q (w 0x1c227a5c2e91e3d 0x1c2632686c705a2 0x2c427a6c2e11e3d 0x194c7a7cf1f0e6a) (w 0x86c1be830e9ea3 0x2c841bb8b749ea7 0x24ec4ab8b6715b2 0x2dcc4b84f5585c2))) (q (q (w 0x24da5b9cf4d1512 0x641444f559eaa 0x3d5e1bb830e8513 0x5827acc71f1a2d) (w 0x173a7adca1318e6 0x9a22e7c7cd093a 0x1bb23f1c3770fc6 0x31fc2764f5d8d7a)) (q (w 0x19347a74c7f8792 0x196434d8a769e9f 0x2dc47a84a779cc2 0x3d7e143826896e3) (w 0x3d8610c882110dd 0x29d27b1c43b07ed 0x3d960f782031b1a 0x4ca382c0230e09)))) (q (q (q (w 0x7440994f678396 0x3dae1bf8bfc9ed3 0x31ca57bcaf70ddd 0x3c7c222830f0556) (w 0x35ca222c2231ea2 0x2c846184d738f9e 0x1ef457c4f5185fe 0x2026404825095f3)) (q (w 0x303a7b6c6871405 0x2b9c4d54f6f83fe 0x38ae0468e2a9ee3 0xcee13487dd0675) (w 0x94a754c1c11d51 0x9427b9c6650596 0x174a10ec2cb043a 0x1e45b54f758966))) (q (q (w 0x3de62ca89669eef 0x32627bdc7cd1cc1 0x19642f94c998d6a 0x303c1344f7d8d36) (w 0x3dfe162835c981f 0x23c567866516ad 0x261c66a8c0e96af 0x93c129829d1642)) (q (w 0x261e03c8aee853b 0x236a607c0791119 0x2de414e4cd590a6 0xb14669429d8406) (w 0x2c165828e3c9f03 0x12347c1c6871811 0x11446b986ae9f0b 0xc142fa85f30516))))) (q (q (q (q (w 0x335e101865d19ae 0xc1417181fb04d1 0x5cc0cd4f8785fe 0x34616480b901a2) (w 0x246a0b9c68d10f1 0x1e41d2419b858a 0x196414e8f7d0106 0x349243cc2031be6)) (q (w 0xecc2fc4d258da6 0x162c4b34df38d3a 0x16747bc4f898b02 0x29ac6308aa09ef3) (w 0x15142a98d0e9f17 0x11d477a88089f1b 0x3c7c7a782e71592 0xad47ae48098446))) (q (q (w 0x107423683ea9e9f 0xf244d24f5d8832 0x3e4603c88769f1f 0x1eea7c9c6d307c9) (w 0x17e27cac19d1cee 0x3e5e32f82050772 0x1c727ccc3cb03bd 0x70424a471d86ee)) (q (w 0x2c165828aa8892b 0x278a7cdcc710741 0x21fc55449e38386 0x1c7c57e487f891a) (w 0x9741e48aa915fb 0x16da7cec6b50ad6 0xfaa7cfc1bd0926 0x2a5c6854ecd9d9a)))) (q (q (q (w 0x174a54bc4ad159e 0x5440be4fa1894e 0x3e9641086e29f47 0x3e9e0f381e90495) (w 0x9227d4cc531991 0x2247ab81ff059e 0x3d6c155830e9f57 0xff27d6c22302c2)) (q (w 0x124c37740218042 0xb3c16482689f5f 0x15142a989669f63 0x3ece3298f288aa7) (w 0x33227dac2c50fe1 0xb145914fb786e6 0x2fd60e08bf49647 0x2bde24982c515ee))) (q (q (w 0xf240cf8afd09d9 0x1e4a0cfc74f0d6a 0x3df44e74afd86b6 0x221c2764f7d83ce) (w 0x2dfc56d89e49f73 0x11dc6a749e58e9e 0xc3a7ddc76d0f6a 0x1d446f34fbd854e)) (q (w 0x3efe141820e9bcf 0x17d27e0c51d12cd 0x2a72547c5f1151e 0x2daa7e1ca7b0c62) (w 0x8342fa4fc580f6 0xc6c00f43b98772 0x94404788089f8f 0x2de27d3cfa70446))))))))) (q (q (q (q (q (q (q (q (w 0x27725bcc9b3011e 0x24aa7e4ca030c6e 0x29ea7e5cb7f15b6 0x5c43e4fcd8bf2) (w 0x29ca7e7c01b0022 0xc227e8ca790c46 0x3f4e77a8331065e 0x2f7a384c6a30e11)) (q (w 0x1a8c13443b38766 0x1dc4365879717bf 0x3f127eac7930e5a 0x1b3c6064fc5810a) (w 0x1eda7ebc35b06c6 0x303456386cd1f82 0x2c7c3c986a30d42 0x3f063df876d13a6))) (q (q (w 0x25b2379c6f31819 0x1a8c3794fd98362 0x36c656d8db08de7 0x2fc21bdc37b1b6d) (w 0x2aec0494db78db2 0x125c2c685c89577 0x3f761bb88de9fb7 0x157e353855f0f1d)) (q (w 0x28527efc1cf026d 0x3eec6db4fe1889a 0x331e3a88cc69b6f 0x1e3a7f1c32f06c9) (w 0x73c0974fe19fc2 0x11ac35d8c889fcb 0xe345e74c898906 0x123409680c311b2)))) (q (q (q (w 0xe3635b8ce2825b 0x184a5e7c3811f29 0x195c6f94ce387c2 0x3e563e0839c9be7) (w 0x3b52790c74f1e41 0x1f340f04ed58c62 0x3f9e3a38e1c83c3 0x2962466c73b1199)) (q (w 0x7542174a598f9a 0x3df60f68f7c885f 0x33fa71ec7511c79 0x1cec1134cff8c46) (w 0x20ee3a6883a844f 0x20ca1c4c61b0711 0x14040fc48338e9a 0x17f601485fc83f3))) (q (q (w 0x4a2615c7431855 0x131407241298e9a 0x3fa639e8c2881cb 0xcea2f4c7410bd1) (w 0x1d0c720433b86ae 0x37063a18dc09c83 0x3e1a614c7411851 0x1efc7eb4dff9bfe)) (q (w 0x1bce37d86f29f0f 0x85a498c7511261 0x95c65042178b12 0x5ce33a81729943) (w 0x3f2a11ec6750479 0x19dc1c64fcb8e9a 0x3f5e69a87ea871b 0x2822495c74d1255))))) (q (q (q (q (w 0x189412e4a098e62 0x3d4669a8f5084bb 0x21fa7cec7511f39 0x18940cf487f8a02) (w 0x20263268808833f 0x2ba55dc61b1575 0x363478c40af8346 0x44c2ae8d908347)) (q (w 0x187c71e4d8d86c2 0xa2607b82889b23 0x3e7212fc25f1941 0x19847824ca18a02) (w 0x3c1659d86d69c7b 0x160e2c185450b91 0x1e4c3cb877117bd 0x1b44387479786b6))) (q (q (w 0x2445054bdf8932 0x15ec7db4f19940a 0x3fae39883109f3b 0x106a3cbc9eb0f2d) (w 0x372c60649eb80f6 0x37343df89d31f82 0x36862c78da09b97 0xbf458f8c6f1ebd)) (q (w 0x2daa17eccf31662 0x5440cc4b1f808e 0xbf617082fc82a3 0x33ce0dc81bf1269) (w 0x38fa637c35918dd 0x19162eb86450da6 0x25d25dec11b1779 0x162c2c089af0036)))) (q (q (q (w 0x3bd410d825092eb 0x37365b383591642 0x25326ffcb211bfd 0xc2a49ec93d0c56) (w 0xf6c1d04f5f8e6a 0x1ea43848ac69f83 0x7b469f47098f7e 0x187450247098e12)) (q (w 0x2c9c5324fed9406 0x2a5e0e58a96964f 0x1acc188836b0f41 0xf0c30986150e6a) (w 0x15ac55e8adb17ba 0x3fbe191893e97bb 0x25327f8cb711011 0x9a27f9c94b0c3a))) (q (q (w 0x270a6adcb211ab6 0x290a7fac9bf0c3a 0x29ca7fbc6350c3a 0x3fde7fb8a410c52) (w 0x18427fcc01b1311 0x7a40f689db0d8e 0x26fc31a8b789ff7 0x441d24ffd8c32)) (q (w 0x3f427ffc0170036 0xaac7ad4d1f9a3e 0x3f4618b8fee9eb7 0x3fbe50586231409) (w 0x356c10d88710611 0x17e40f687890f1a 0xd7c17082030bea 0x23c52447899e5a)))))) (q (q (q (q (q (w 0x188c521487192a6 0x23a400f50019492 0x132c5b248e981ba 0x3944500500381fe) (w 0x401e01f84e0a00b 0x27ee3b689fb15ad 0x29c2804c22904d1 0x602805c7cd0f7e)) (q (w 0x672806c09d0222 0x191c5db419d8176 0x2bac0ca500f8bae 0x268c08b84da95d7) (w 0x40463b784c9183a 0x9a26edc5471bb5 0x3bc45065013853e 0x1baa80ac8e9062a))) (q (q (w 0x156479f50178912 0x81460a4f3f8a8e 0x3f4480a50198bae 0x1acc5648310a02b) (w 0x1c8455c879b06d6 0x2f7656d856b17ba 0x2c461d283a11621 0xf127adcf5b02c1)) (q (w 0x406e39887371a5e 0x20b619f834b1059 0x3c842108689202d 0x130c76a886ea02f) (w 0x15ac23584f11916 0x11241e044f1957a 0x35ac3978e589dab 0x1d4517501d8d42)))) (q (q (q (w 0x3f447788954945f 0x232280ac8e9202a 0x157457e501f81fe 0x138450c8ad495fb) (w 0xe7a50cc55d16ca 0xeec21a80170036 0xe8c26f4b65877e 0x5c0088b950036)) (q (w 0x88c5ee4b95886a 0x40863268bdd8e9e 0x10041ff83a91f31 0xff621c83fc8803) (w 0x18e452486331481 0x18e646e89fc8873 0x28662ae8ed11431 0x168621184270b41))) (q (q (w 0x3e662a385591a1d 0x34a811c33306c9 0xf61e0803d006e 0x3d2812c23d0dd9) (w 0x48464540f58052 0x7140a750278fc2 0x32ae65584ec838b 0x246616082c51231)) (q (w 0xf8430b847b00c1 0x2ae465587a087c3 0x3ec08588c088f7 0x2bbc62c83649957) (w 0xe7c71780790f2a 0x268c7608bd11eb6 0x2e0c187873105ce 0x153c5cc84451e3e))))) (q (q (q (q (w 0x2872814cf4b0446 0x40a45c3502b98b2 0x29b2816d0152053 0x40b6816902f862e) (w 0x405481690291401 0x34e05980d2a053 0x3e9a7bbc0831eed 0x19341118fd51fa6)) (q (w 0x2f427d3c7cd0a9e 0x6c21a83a3073e 0x23cc25380170022 0x153c59985d31892) (w 0x274c7d34fd38f9a 0x40542718b87062e 0x2e1a7ead02f2052 0x3f544d38a011f4e))) (q (q (w 0x3f5680a84e32052 0x372814c3c117a1 0x3944500902d9de2 0x132426c4fd59faa) (w 0xe9c6cc50318a8e 0x27ec02d50338d0a 0x372e6e58a0ca06b 0x1ce205bc059016d)) (q (w 0x7ac0f684350992 0xd94198873883db 0x132461e89fb1c1e 0x1db43d48f3b0a8e) (w 0x1a8c13f870c8663 0x1e4c57e83308d47 0x3cec5f885470d9e 0x11bc35143318eda)))) (q (q (q (w 0x29dc3b78b648d47 0x3a041bb4a779cc2 0x285422884e09cc3 0x28fa56bc76d15ae) (w 0x2b1c1984f3b8a0e 0x30343518bc68663 0x160473846a38d9a 0x40e618e8948a06f)) (q (w 0x3aec81dc3171401 0x5d281eca711d77 0x9a281fc5470ab2 0x1dc47b78ef51dfe) (w 0x1cb632c869b0e5a 0x3bfe4a68d911289 0x410628585071289 0x23cc56a86a11729))) (q (q (w 0x169425385c8a087 0x72c47990351ae2 0x353a81ac54f1fa6 0x27ec5638bb90b02) (w 0x353e2a789591c42 0x84c7d38eaf07d5 0x199456787e7172e 0x138c6a79035095a)) (q (w 0x4047734d4f8a9e 0x132476f8157001e 0x43419188a29dcf 0x445ca80170036) (w 0x2d747108da11dce 0x153c7408d5b04c2 0x153c086904284c3 0x3b9e1918958972b))))))) (q (q (q (q (q (q (w 0x3b9a130c261172a 0x1b3c6b884c915ea 0x9843328f4703c2 0x153c7408d5b0596) (w 0x3ec5ab83a084c3 0x169410984c909b6 0x2d5e0e58acf0fce 0x28425caccf10e19)) (q (w 0x35c62a78939062e 0x397c39b80710781 0x1c62a78af5021a 0xaa423e80b707d1) (w 0x36843dc85cf03ae 0x127421684230b16 0x3b9c7408d5b0da2 0xb2c368870f0c9a))) (q (q (w 0x3a0424e84e31ab6 0x2dc1ce89da816f 0x153c6b88b5d00e2 0xd6c0eb40b78846) (w 0x2b3c16582d516c2 0x11dc23989db1e8e 0x2ccc62e89391fb6 0x40a205bc54f016e)) (q (w 0x29da1cec54f1346 0x1c946f343e98e5a 0x43456b447d998e 0xe8c5e845cf8a9e) (w 0x2bd476090228e1f 0x153c59284c91dbe 0x29de1cf84d88e5b 0x3b845668af51fc5)))) (q (q (q (w 0x31242e481d108e2 0x130c0ef4b618b16 0x77e75a8d671446 0xc2a6a6cd4d2001) (w 0x406c56b81071fc6 0x153c4fd8b250b9e 0x368624b85c89ae3 0x286664f81771431)) (q (w 0xe8a64fc72f0739 0x1a646db4eb5886a 0x2c944fd81771fc6 0x162c6924ee78a9e) (w 0x3a067408d5a9a4b 0x253279dc5031e75 0x25f27a3c9710366 0x3cfc4be859d1b16))) (q (q (w 0x269c1984f3f8aba 0x3c1e0d78f068663 0x3e9e08682e10735 0x1d2c2d8827d15f5) (w 0x434270427d8a06 0x24d40db8910a003 0x408e7908840a037 0x67a814c10d0fd5)) (q (w 0x1e4a0cfc25d0e42 0x47c813425d9bae 0x32540c04dd79916 0xeac6a44c959afa) (w 0x32ec749406b80d6 0xf3c5784cbb8aba 0x132c4464d498d6e 0x36401e807309be))))) (q (q (q (q (w 0x388c05c80a3013a 0x1574083814f059a 0x25f44ed899f1266 0x2e64f08a0a807b) (w 0x53e08381cf1975 0x13ba166c10709c1 0x331c1e487251b76 0x15942978dec93c3)) (q (w 0x388e55c8cc69afb 0xbfc021878b2001 0xb840868c9d1a32 0x16c42978d529d27) (w 0x42c46450018b6a 0x207c4228d12a04f 0x2af455489e10986 0x7a441f484596fe))) (q (q (w 0x3cfc4fd8d7903d6 0x2084094886e83d7 0x2aa44f087210986 0x2b6c6ce8b7f157a) (w 0x344e81089928253 0x344c75090211251 0x7ae3df81ea9a27 0x28443df89fb0661)) (q (w 0x35e60868dcc8663 0x25a46e6c1071d41 0x37fa79fc3991242 0x273e4e78a0b168e) (w 0x49c4388b470269 0x244c750895a90e3 0x26e405d86dca06b 0x1c2c0e48089184a)))) (q (q (q (w 0x26e64048a048177 0x72612c8091515 0x3eac08580fb0442 0x257c4ad8913206a) (w 0x23c32f841c9f57 0x40845025043876a 0x169c27183310252 0x33946125021845e)) (q (w 0xeac2f2871f132e 0x20946eb89e114e6 0x138c7b2842110de 0xfb40938029045e) (w 0x331c539499783de 0x265c6ebc7170e7a 0x304458849978e96 0x1d527b2c64d1e96))) (q (q (w 0x265c45488e51bae 0x327456c82cb1eca 0x1fdc1708d351bfe 0x2dfc56d9021021a) (w 0xa425f874b157a 0x12047938317024e 0x140c2d8852b0b6a 0x339436249978306)) (q (w 0x221c45c890d1bce 0x23145398aa9110a 0x235c1478829043e 0x43469a8dff14ea) (w 0x1c5438b8d2d0e7a 0x265c47187550e26 0x49c01484bf0e96 0x123c240848d1e4e)))))) (q (q (q (q (q (w 0xcc210fc5030b6a 0x2b6c4228ce516e6 0x8bc2d384e30ef2 0x25ba198c1830a56) (w 0x1d54696873d1b1a 0x1464596833111c6 0x12fc3a5821f0a5e 0x140c2d885b5062e)) (q (w 0x9447a68668843f 0x273c04482c90436 0x12fc3a98a0b125a 0x20944f08a048663) (w 0x281c4d384211012 0x49c014822f09c6 0x14665bf8abd07da 0x264c210882513c1))) (q (q (w 0x86c7b28f57132a 0x37fc3fb82570596 0x8bc28c810d1a6a 0x2dfc55e81270052) (w 0xf43848f388a33 0x2cb46f78d13025e 0x1464261852f198e 0xf61f68127157a)) (q (w 0x4344938ea11321 0x238c3aa8d2d0e7a 0x123c198821f007a 0x3c9c23f848d0902) (w 0x140c3a585b50b62 0xf618b83ed097e 0x1cf46638f4d14e5 0x2dec3aa87171a5a)))) (q (q (q (w 0xf444c889d157a 0xf625f85030e96 0x36344c28ea11235 0xc5c5969035043f) (w 0xf40d781b90382 0x2b6c711403d897e 0x2efc68e4331957a 0x238c3aa87130e2e)) (q (w 0x14ac53483730662 0x3df477789b904fa 0x138c3bc86df10f2 0x176c1f685030e96) (w 0x2d1c4344519862e 0xc5c77747099416 0x2af42768be1108b 0x123438b85b51132))) (q (q (w 0x146446bc709012e 0x12fc281874b062e 0xcc228cc03d07da 0x2ea4cac93119d6) (w 0x123c48d80bb85aa 0x265444c85b508fe 0x9f42958c3d14d2 0x261442289b91012)) (q (w 0x196434d88791efa 0x140c27187790dbe 0x235c18b85db07da 0x140c3a58519062e) (w 0x146601e83ed097e 0x87c7d54845835e 0x6e40e08317165a 0x12fc01e8519108a))))) (q (q (q (q (w 0x35ac3f38d22807b 0x11b413e8d0f0a56 0x106414e8b790786 0xed476c865f2062) (w 0x434747421fa086 0x1cf46968a410a33 0xdd45c78392908b 0x262c1b585d508c6)) (q (w 0x35f40f78a43149e 0x3c7c59c8f57061e 0x86c4b4833d193a 0x2d9c1708257051e) (w 0x27f459b8dff1b1a 0x49c0148a411366 0x214c56d8b7f062e 0x228447288a911de))) (q (q (w 0xf4422875511da 0x21e63a58503097e 0x2d6c24980cb1235 0x9d41e18249117e) (w 0x17942ef89df03de 0x88421083a7104a 0x175423184d9008e 0x281469188c91afa)) (q (w 0x2dc409b80fb165a 0x281c4d38a03026a 0xc5c0938029045e 0x23b445088e51152) (w 0x23c3a585030eaa 0x21e404788050fce 0x23b445085b51e4e 0x1de45bf88450eaa)))) (q (q (q (w 0xf425f85030e96 0x211642287548197 0x140c3a580cb11c6 0x2112065c03d097e) (w 0x14ac6f6889d16f6 0x12fc281874b0196 0x2cdc43440cb807a 0x23c10f484593fa)) (q (w 0x12fc18b80cb108a 0x6841cc40cb807a 0x70479f898a843f 0x87c0d081af0372) (w 0xf625f803d0196 0x32e33b8d911501 0x87e33a8677104d 0x26144c0810d1bfd))) (q (q (w 0x20a414c8e32904f 0x21160658d911a1a 0xffc1fb8023075d 0x98c7d28eaa90f3) (w 0x34342ea86b907fe 0x235e24683c91b22 0x235c49481c9179d 0x158c09380290196)) (q (w 0x26144c08b768197 0x97a4cbc7bf1b16 0x97e4c2882705c2 0x23541118ee50195) (w 0x1acc4548b7f10ce 0x238c47688eb061e 0x1d541c08c1711ca 0x140c3a58d2d1406)))))))) (q (q (q (q (q (q (w 0x15b405c8563045e 0x97c4cb876d17ae 0xf42b1856d062e 0x2f5c69640b9897e) (w 0x2e444e8b7b0eaa 0x140c3a5831704be 0xf42b68563097e 0x21142ea82628173)) (q (w 0x138c36f8809184a 0x276c1f681270052 0x95c3988bfc8197 0x88c7ee8f1f061e) (w 0x235c7228a8b0a56 0x32c55087d7091a 0x22a45bf88671142 0x1d5447288e311da))) (q (q (w 0x2a6453f89db0e7a 0x1d4c27180b91dd6 0x8bc28185a70e96 0x15ac0938029097e) (w 0x2e601e85650ad2 0x10fc43c885b0dc5 0xc5c12f40cb87ee 0xf42b68563097e)) (q (w 0x98e18b899684bf 0x88c60e82e702b5 0xc3c7af830b16ea 0x97c1318381182e) (w 0x15b42b184bf0eda 0x32c722425f807a 0x140c3aa88ed10ce 0x2ec49940cb8e96)))) (q (q (q (w 0xf24065847f091e 0x196434d8809184a 0x176c1f681270052 0x3bac2b589db1532) (w 0xf2479b40bb89c6 0x123455042638786 0x49c01480bb0196 0x15ac1318a990bb6)) (q (w 0x28445a188688177 0x2e412f80bb0e7e 0x2e601e856b097e 0x264c1e487ed1089) (w 0x1db436f87bf1ce2 0x23b443388e316fe 0x7141c180d08177 0x24a42ae81071976))) (q (q (w 0x49c4e189711e72 0xab461040cb8eda 0xd6c3d182c90daa 0x256c0a7808906c6) (w 0x26444c080bb145a 0xfb409380290b4e 0x2f3a05dc1b90eda 0x26c2068c5630bf6)) (q (w 0x7ac06880cb0702 0x15a42b585630176 0x16b40d0856d0aca 0x2ee0e081b90eda) (w 0x41c0d08e9f1459 0x3b6c0dc81c11f56 0x6e40e080bb1f56 0xf42b68563097e))))) (q (q (q (q (w 0x140c39f87550172 0x373449940bb8e96 0x3bac0dc81c112fa 0x15ac25f84e30176) (w 0x284205dc0b9007a 0x40d46c689851db6 0x2ec0dc81c1165a 0x15ac2b184bf0172)) (q (w 0xeca05cc03d0ada 0xc5c5a140bb8e66 0x97c527808f026a 0x12fc01e856b0172) (w 0x2e63df8796807b 0x396a065c65f0539 0x12fc7078c1d1a46 0x34601e876d1276))) (q (q (w 0xb841af8e371641 0x88c5638308829f 0x3cb45fd80d103f6 0x12fc3fb893b029e) (w 0x9f2068c03d05c2 0x1d2c1e481290a6a 0x40445141298a06 0x2dd41108dff038b)) (q (w 0x7ae3fb893b061e 0xb463c834b0725 0x214c45085b51e4e 0x1b043aa88ef11da) (w 0x2ae43d087131556 0x7ac1b58d1d0dce 0x2af456d8d9f0252 0xa411785030e96)))) (q (q (q (w 0x12fc6c68935129e 0xc5c49f80d112b2 0x31fc4a2402d807a 0xa741d383b500c6) (w 0x252c10186591bba 0x238c3aa87170e7a 0x24fc281874b005a 0xf44a984bf062e)) (q (w 0x4a67a6894c805b 0xc5c49f84bf005a 0x2794743402d807a 0x32c4a5873d04bf) (w 0x251457b8911011a 0x140c3a5819f0d6a 0x9f639e875484c7 0x256401682630251))) (q (q (w 0x12fc18b893f01a2 0xf47e8402d807a 0x3d545ac81c481a3 0x24dc1c080d10fee) (w 0xb42b5856d12b2 0xb601e84bf0ef2 0x6e449a8d8d01a1 0xb6191803d005a)) (q (w 0x2d6201ec65f176d 0x3f0420c40d186ee 0x40640478ed9076a 0x71618e8fee8253) (w 0x98e80781e70251 0xa764a6862312a5 0xfac00b80bb1ad5 0x410c818841908da)))))) (q (q (q (q (q (w 0xa7405dc3b5011e 0xa7630c8d1f1a9a 0xd2e265810109b5 0xd6e80c8f7d1fe1) (w 0x304475782d10425 0xb418b8fec86c7 0x186425f808f1af2 0xe0e0168ff51fee)) (q (w 0x3fca29ac0110745 0xe0e01683830646 0x1b56502862913f9 0x3f42373c02d062e) (w 0x186427186e70176 0x1b9e25f8383005a 0x2c8477a821b0495 0x1b9c1018f2d06b2))) (q (q (w 0x186425f83831efa 0x34ca1acc6df005a 0x3d5c0ed4383862e 0x7f4616855d0dcf) (w 0x2c447d9810b0fce 0xe0c4e0808f1c56 0x169c80a8f4b1ffa 0xd64111802d0c32)) (q (w 0xc8c49d4383897e 0xd647a683828e7f 0x1b7c1ac835b097e 0xb430c84bf09c6) (w 0xed43c481c486b3 0x138c68f8d4d053a 0xd640168619097e 0x146418b8cda838b)))) (q (q (q (w 0xd640168cf7097e 0xd6c1918b6e86b7 0x3d6a1adc359005a 0x80c80a4383958e) (w 0x2d6228cd00f04c6 0x14641f280150706 0x284c2eb84751ede 0xd640e2835b02c2)) (q (w 0x138c25f802d0c32 0x27ac1ea85a4805b 0x72c48b89050992 0x2ccc256810d15ea) (w 0x7163e6854f18ba 0x33942bd8721198d 0x40721accadb157a 0x160c5dc435b8a9e))) (q (q (w 0x146608384da8707 0x173c7f08ee70ba5 0x153c3b687c115ae 0x173e2648c068b07) (w 0x1e2620e80590825 0x211a3cbcb4312b1 0x36f477f47ed943a 0x209e39e874b2082)) (q (w 0x1bac14886891ec1 0x40fc10089d0908b 0x23c5ef821d1ee6 0x37fc1658a3f0cca) (w 0x3d5a10ec9bb021a 0xd64686898f042a 0x4346ff8257043a 0x238c5bf83171402))))) (q (q (q (q (w 0xb44dd874b0eaa 0xd8c65548478e7a 0x23c33287e7026a 0x107426b813486c7) (w 0x40ea42dd03f0932 0x40f44238507043a 0x263a10ec02d14c6 0x28fc5ba835906fa)) (q (w 0x28040868fa71bfe 0x1d2c3aa88e3062e 0x402c531873d1376 0xd8a10ec02d043a) (w 0x1994047885b100a 0x876016821d1e76 0x40ea1b1c02d1d75 0x29c47c78a3f1f4e))) (q (q (w 0x252410e8a6b06c6 0x1d544718b7f097e 0xb45938a630e7a 0x201481d421d8e96) (w 0x252410e8f3b011e 0x262a10ec4bf005a 0xd8e4cc899f1f1e 0x211e3e680b71a9d)) (q (w 0xd6c2568fdb0705 0x1f3405b82608707 0x4544514261908e 0x1db471081ec908f) (w 0x1f3405b826113b6 0x317472a8ace816f 0x262c7248d0c83db 0x1d544718b7f03da)))) (q (q (q (w 0xdcc4c88b590e7a 0x216e3a584e306d6 0x1a84567807113f9 0x1d842768e590786) (w 0xd646728ab9062e 0x2af42a7874b0af6 0xe7246bc8e315b6 0x129c00d80111a46)) (q (w 0xcc42b185c9093a 0x1f342a788f31316 0x24167e981cb1302 0x7145cb83d516ad) (w 0x12b462e8acf03da 0x235c4c089050cca 0x153c25f84e311c6 0x3f4c0e587990f9a))) (q (w 0x1fdc73789d091af 0x26fc086890585c2 0x235c3aa873d1a5a 0x153c25f874b10b6) (w 0x216e7e981cb0f9a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010483016966175),(2,8892402627796626940069),(4,34896210689824454456684251940765106264),(5,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1376296),(16,812120101089475198925517660165),(18,7342533808598675505286),(20,548888),(22,139096341880919),(24,126033025614159698469126149),(30,1031448572972048548),(32,7342691439533838475398),(38,38387564200851427920691238),(39,247607956756593339174915981316),(41,108203214755541699262603271),(45,140199276650658),(53,6652910155882424384177620761518085),(56,626466576952074130418507784345),(64,936859236700397701),(72,139104932995303),(73,107598678099293235598630948),(75,299617157098894243277373513760),(76,38388007003775089955758153),(85,92919471218833),(87,389300641935232441916208542080267184160785),(91,5132046385739881684595802588766232),(92,631425893485965129096285642909),(93,626467786062473783473385840793),(96,32038674249289998237229062),(97,2576145827361938038853907807453232),(98,2535588436701306430498064354770969),(99,130857454854310),(101,9335083936124767641736),(104,774712055513211015),(105,62870046294216368882516103),(107,62870636662092569238446220),(110,1376309),(111,1106912743459423043588),(114,129660504112334830194294803),(115,60150036978056947204948102),(120,9298059812248247607377),(122,1033125766064871882756),(130,139100368904345),(140,15089828501747556081668),(145,14757530380152145592326),(146,9371954918371362455710),(148,70126220964845372874965145),(149,309521584181328974942577557572),(150,2576145827361938038853908814176304),(158,9482765963555997745204),(163,14093884489946423287870),(167,9408978992213592973474),(168,8191340761509778415773),(173,39881687938962269401209586782764736658),(176,130857387729065),(182,837758051981418645),(183,16712081577),(185,309519165997544756919495245870),(186,1008926177124515936),(189,56826191963905616159858828),(194,314474553264218049226603929629),(200,2535588431865492539137347690135584),(205,810727105347616817),(206,8191286718314249969809),(207,38387564200847579227545673),(209,3969690555134157295794631275832246199942234148),(226,5132046386948807706913650708332697),(238,1071984270167023791),(239,17979715912355764201961123476976003599418238700724046560018436),(240,9335137996365679403184),(241,139103322169492),(242,1153061707239112827),(245,9334908284743378468888),(246,42540184495352216251653519825926561926),(249,77681749056007523851034782),(252,99135754568063921825587268),(263,810742502202318980),(264,1026915284316102788),(265,1026919682631049348),(267,8523409190178344132761),(268,1324083581899038726),(270,626467181525754430731955396632),(271,1657456611449176144),(275,113643639274794003492175945),(278,1035923583082487942),(280,7261394825205866787613916289900581),(283,1144052860529279200),(286,279807395833728110513388732462),(287,14020097521899197530172),(289,38387564200849228427763744),(298,1769972931565568044),(300,1843241),(302,1153060607593316540),(303,21103948896836493624020395472378855511),(304,42041723991981110760370947144819597336),(305,8560329707622726181017),(307,108203214755541699262930991),(308,102266259734690),(311,12987070831177568550941),(312,107598678058756990325727277),(313,9150292209824074612856),(317,103367843595034403728408646),(318,13872496543862660833368),(324,67103500276667713489936531),(328,13577312602188096593959),(329,14899929235),(330,106389641527148872808988745),(334,626470203914045433992943837208),(338,113260906135695),(344,76170738896019683243917379),(351,139654620700759),(355,1153060606586691772),(358,120959433679001),(363,124825391300854247923982358),(364,17114603735),(373,1139534964633067667),(382,77380661434349921250902178),(387,1144052860529205472),(396,136351522816152),(404,14093884494344268259387),(405,309522188201359284755134529580),(406,16712081639),(408,1022576859644949537476464681022),(413,77075699505508196780597405),(418,170158797678754987868579696304014959689772),(421,14765432979),(427,851279847053607069),(428,124826276812124330484375583),(429,1139543211977056457),(430,309519165702405850142901403680),(433,7261731584190183571085371770593310),(435,1135011022027194523),(436,8486285992611741434009),(439,16980582641),(442,14093884494344268242975),(443,105014904504479),(445,1148522919883980959),(449,5192923329040788688466601972006936),(452,13245334270803194994789),(454,279808000370424893023302664236),(458,80273342496835),(460,110512261300377),(461,8412620620654405951636),(462,9335079445721226248392),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,262470492037476336092465086468),(471,1459221259950268420),(473,9335097462319832735945),(476,8560320698774204096645),(480,1026932878649892996),(482,1153060608667254963),(495,14430027942),(496,8523413689380193239175),(498,963883583378350214),(499,1035941177416278150),(500,633901773933556344464889684130),(501,1035945575865442438),(503,1720444884563640379),(510,812120101089511231571163136008),(512,245448422574926069058715598029328151317532899547348996),(528,15053020595190753755202),(530,923326993851793540),(532,10738704537),(533,932334193106534532),(535,8302034753246343667857),(536,986377388634980484),(537,14647106653327127003140),(538,119860593524899),(540,1080989268317118505),(546,1144046262251233449),(551,1040433780048076967),(561,59490092511740755843565005894603890720),(562,562209947727087625842204203496954823041094),(563,13577312602189103489072),(564,19275996696640531701773550594036367368),(565,124826276857160326758129737),(573,520008285837809994842003416201910221987902),(574,7261949422343466637973225424478281),(586,831929559901757939104627621921),(606,1080987069898621072),(607,1376377),(614,140202431144134),(631,12617996333166656798742),(632,309075810051131972222985290389786518251924665804177412),(634,1148536116574019782),(651,14020088509751603486811),(652,120960373203097),(653,126941712488478997090025498),(666,65894242622850079749456006),(669,262472305979671133941301526556),(671,1728702),(677,1139531116677685405),(681,9335169517714511872120),(687,9445872513899338244253),(691,106390158035981287140098077),(695,67797767502730360792979215978949263392),(705,77078356133924276629414041),(719,14020088509751603191861),(720,1008928926440464542),(733,139103322128532),(734,14430126151),(743,1148538865956675741),(748,9445818464107209556049),(755,933445177517486532621052477519),(756,107599010140684363212816420),(757,103366958029716727928528918),(766,1106912743459221716996),(771,2576168112700238546999185020272672),(796,1121523312888447028),(798,1117018059497611305),(802,1148554809681158351),(807,14093884498193834369118),(825,1049449227317616788),(830,7600959387707163091078),(831,126035017979635242799374362),(832,9408924975959052632223),(833,14020088513050675290157),(843,13429734148748914294828),(844,103915929854108),(849,77380661434357069821485218),(854,1080994217999302828),(855,1135039063399170220),(856,77078319244940828349309135),(865,8560329705974398263431),(866,13503584177088541343790),(869,1085495069049110703),(874,8486403092796035375156),(875,108203214782563847118823462),(876,1080995317645164718),(877,1144046262788145326),(878,1144045712428351662),(881,119687567288493311217205314),(882,262463237744553761983627837444),(883,67706192326067199260459152),(884,1008875592206417950),(889,9408979020804653916322),(895,636377351706831180215142916232),(898,10883889788148015767558),(900,8855468572614253740084),(903,76472860008253061803851908),(910,94569342714015),(917,126035018231867610875183154),(918,9408979012007352434841),(927,10939990137),(943,13245334269153927553118),(954,1148555905836744852),(955,1144052860663316666),(962,11342651525),(964,1044949476249731207),(968,77078356174455570609537186),(971,1143996227424518168),(976,1720444884026638398),(977,9408965508355497230498),(980,1148557009375518910),(1005,1751936540138848260),(1006,1148555905367113890),(1007,124826092160020613624643610),(1008,1787965337157812228),(1009,67101803230257777208451229),(1010,1823994134176776196),(1011,120959769190533),(1012,1842008532686258180),(1013,139650124759188),(1014,39881464735884611783309956068272046212),(1015,15385147574505182036028),(1016,111225344855152483302244369),(1017,3547445),(1018,118208238657671),(1019,12148088965),(1020,3350797),(1021,2515281262251981717995589676318748),(1022,14352044320389790793794),(1023,14020088509751603200059),(1024,990907379897245829),(1025,63778253305456582278062212),(1026,12147957896),(1027,125906229338245),(1028,8892371092703093792930),(1030,3350811),(1031,933444573054567718107344601165),(1032,3416349),(1033,11946500231),(1034,3547421),(1035,1148550411634647206),(1036,1819524075560099884),(1037,3547423),(1038,63477898215840277688793395428265082942),(1040,3252519),(1042,3350823),(1043,4665449430799244102492714189905944),(1044,14499618272979467206722),(1045,7748766872050815147554488925601854),(1046,1819512527667970077),(1047,1842030525603495980),(1048,14794766178158820032578),(1049,14093884498193834369086),(1050,137454121795765),(1052,3416373),(1053,38388006967746293205024816),(1054,140754200338601),(1055,140199679279263),(1056,14942340130748496445506),(1057,124826092304153396034289690),(1058,33615797800456339924670011851249859402089483264006),(1059,6678405983749633261592),(1065,3547457),(1066,886432171443952325678225743910),(1068,3219781),(1069,2821372338035765437408274758492065640609415255),(1070,8265145769249180598430),(1073,3449161),(1074,3481929),(1075,3514697),(1076,125906229469332),(1077,3318097),(1078,3318109),(1079,14610298737421724516418),(1080,8855198347837766697012),(1081,80273342496875),(1082,756685010740740136),(1083,1026900988382969956),(1084,6653432566578965880628686281580614),(1085,118211594215559),(1086,900800198816596040),(1087,279805582297442758076450619465),(1089,3449175),(1091,3514711),(1092,13208765042928458195045),(1093,1134987379439861884),(1094,1143994578694602878),(1095,108203399286036679835312166),(1096,1080944183911415920),(1097,812120101642945084477869203524),(1098,963850593599782998),(1099,1035908187637710950),(1104,3514721),(1105,684627416702812184),(1108,3416421),(1109,3449189),(1110,3481957),(1113,2535603293493525574025291447631910),(1115,3449191),(1116,3481959),(1119,307042983687519092713074475052),(1120,1008886589873487968),(1124,810728206269186100),(1126,14020097521899533074524),(1129,3088753),(1130,3481969),(1134,16711999689),(1135,15503704236),(1136,1022571721747150195846537592854),(1139,140202833797330),(1140,12080971928),(1144,38388006967746293205008422),(1145,1153060609002791112),(1147,1720444885033213983),(1148,36574286151890077655572502),(1153,3137905),(1154,8117382636884362207380),(1163,9335065921724982919302),(1164,92368641335345),(1166,1040453574143000708),(1167,1085493419378811016),(1173,945894393560867997995703713830),(1176,1022569908321500267456127115302),(1180,1148550411231920335),(1182,8486258962214796730392),(1184,13208413748962578186278),(1185,13577312604388730732561),(1192,810745797917704222),(1198,17114521807),(1200,307042983687519092713074475045),(1203,1117012568181407864),(1210,9408852910117267865652),(1215,12148048025),(1217,125908847050953),(1219,1013402835562471559),(1220,711649014467035166),(1226,8376949634513990147840428676407369),(1232,15053034108739421585474),(1233,14765670533),(1234,13208440776058035019846),(1236,13577366650332836864017),(1237,14020088513050473963580),(1238,126458267238547),(1239,1148541615004549255),(1242,1148557009912176828),(1246,14020097521897922011165),(1248,8523422693281852891271),(1250,111225787599531549473415216),(1251,116010624778388),(1252,9408879932263244177504),(1253,1711436585663037499),(1254,9408979020254294057170),(1258,940942028867007175288410374204),(1260,5111763974927156791759565879345288),(1265,761195758737367173),(1266,124826276857169123925016663),(1268,16712081637),(1269,8560226109437932413063),(1270,1035946125889699974),(1271,1044962122311188615),(1277,1153061709319733421),(1284,1720513054888607838),(1289,127008962560169),(1290,77380587633869427754893516),(1292,633901773527655904053827182749),(1295,12148048029),(1296,1026919682966593668),(1297,108203214796074095909396553),(1298,2535600813381616266739538607964192),(1299,1013398437112299536),(1300,109963310866579),(1301,140199679328418),(1303,7305671852796144656519),(1305,9335083949318907175060),(1307,1032478869355459468289835941907),(1309,125357748822163),(1315,1148550411634647238),(1324,9335137992515777699993),(1339,8117513237424191357060),(1345,1085497268072390852),(1351,626467786025566774630070681732),(1353,1153061708313116795),(1355,77380144799400223604727961),(1357,76171182117838041390874820),(1364,103366958043230825345597513),(1365,103366958043227526810714191),(1366,76473782579684608089497653),(1367,77380661380303427791585442),(1368,99517413433477),(1369,1556661),(1370,14093884498194169839678),(1371,105015844151461),(1372,1720444882952806462),(1373,287236245327382478658266857508),(1374,3383639),(1375,123709152665796),(1376,3416445),(1377,3121505),(1378,2535603292888878138225496202870864),(1379,140200551743650),(1380,1071984270166614182),(1381,1062975421308764293),(1382,1153061708313116883),(1383,8892344063958369771673),(1384,8302039248048467902494),(1385,16846127252),(1386,1153060608667254932),(1388,99517749108884),(1389,3383679),(1390,3137917),(1391,38388006981251043833643039),(1392,123709488226505),(1393,115462211281029),(1394,138002199650437),(1395,3121521),(1396,2535603292889062664220725840937040),(1397,65893467737977604552229006),(1398,1148557009912430812),(1399,123705729687688),(1400,108203214782563847118823494),(1401,3137913),(1402,120960373399705),(1403,34156213156237184156237841),(1404,1148557009912299708),(1405,2393564522011669832017055712854048),(1406,9445872513895646904477),(1407,487303957653347351237809703411875531767812),(1408,17114521759),(1409,810717207931027486),(1410,19608344260406572546971165953113079881),(1411,17114120351),(1412,140754200109225),(1413,17114218655),(1414,8596867351469420511256),(1415,8707894651363880632489),(1416,70126220694607953212260484),(1417,240188780625111996147993804832),(1418,2629941),(1419,127008023134409),(1420,123709488251039),(1421,7933005284632488460420),(1422,120960373596361),(1423,1116972980796063751),(1424,1139514621721690274),(1425,314470925933343354736590716945),(1426,1148557008301686972),(1427,8486529217774857560160),(1428,16711983305),(1429,140754200436937),(1430,84122639171612),(1431,120960038019220),(1432,9445881522745175875746),(1433,9445818456959310438560),(1434,8486515702034146590857),(1435,900804048113434676),(1436,140199880655010),(1437,3023207),(1438,16711753897),(1439,1116976830227611700),(1440,1134991228737126452),(1441,1143998427991883828),(1442,13171484234767120597040),(1444,15200554017583478210592),(1445,262470492037476332793191841836),(1446,11946762375),(1447,12617949331),(1448,1135017067729715261),(1449,77076068471913219095765140),(1450,14765711508),(1451,1557195827958684084233594252476466121305796438705493516441),(1452,12752068743),(1454,140754468380829),(1455,11990861078954968186946),(1456,633902377437140872257697317017),(1457,716158662683558024),(1458,125908712800453),(1459,12617949332),(1460,1148550411634155656),(1461,1116972980930379896),(1462,112713432014995),(1466,12752117929),(1469,3449209),(1470,1013396238090010760),(1471,3383655),(1472,14093884494344469831742),(1473,1728678),(1474,9335052421375286984858),(1475,1843368),(1476,9445872500154973159629),(1477,140204712927420),(1478,9445881507353287975065),(1480,1144045712428294318),(1481,77077876482516023896047752),(1482,77380144848943668400619695),(1483,77380587593332631719485609),(1484,163),(1485,38388007003775639376035900),(1486,136904701436071),(1487,87421443252360),(1488,14093884498193632993367),(1489,1017935026519163058),(1490,112713432014996),(1491,86871619936289),(1492,14020520860264573075516),(1493,1818839),(1494,2576175541550174941234547688718396),(1495,9482765988852080984242),(1496,106389641527148872540086289),(1497,137454121795771),(1498,9482765988851342524564),(1499,1044961022799585444),(1500,981897982155882520),(1501,99139185693987379016704070),(1502,314473646569812802011127865369),(1504,87421443252359),(1505,2109610786955935926285395525107720),(1506,2109610787560398836092710112460808),(1507,1153061709319880926),(1508,815249400767201437),(1509,76171182140357687318487176),(1510,65894390187793823386845316),(1511,77078245453459833968918687),(1512,139103322128580),(1513,13023964333070359429180),(1514,2535603292888472287334577115463712),(1515,17114243231),(1516,63145550647122476797166260155119534116),(1517,12148048020),(1518,1022608598670418695775146672215),(1521,10268860552),(1522,14020097521899197399100),(1523,2535588435190149223542019976560672),(1524,106389641527147772021833753),(1525,2535603292888472296343975930331168),(1526,9445818464106941382829),(1527,314466089824209518745889587232),(1528,1153061709319880894),(1529,14020088513050675388461),(1530,12987016787982040104977),(1531,8855464086055177527368),(1532,8486403092793753395252),(1533,12617949348),(1534,77380587633858430155210914),(1535,139103322169540),(1536,812122821762973238486863757380),(1537,9150490359409638965264),(1538,2292179711696774792755625400336416),(1540,19275996696640531701773554442528407620),(1541,103366241173637),(1542,9445881522748464136354),(1543,76773025234156882953797758),(1544,1044931881915850887),(1545,12080971801),(1546,1044961022799282309),(1547,1148555359906676895),(1548,240188780625143531241661005846),(1549,74960817064825511073480744),(1550,16779067539),(1551,10671595667),(1553,117659019165749),(1555,87421711753364),(1556,14020088513050473963612),(1557,14020088513050473570349),(1559,11806425148020893155345),(1560,9298019300196190748820),(1561,314474553079800153585719427120),(1562,366468034729768109081692176401),(1563,14430011540),(1564,14093884496544902397983),(1565,14093884498192089202719),(1566,1148557009375502556),(1567,108203214782563847118676038),(1568,7464483874264993413778714647134256),(1569,1482918),(1570,14429888645),(1571,125908511432852),(1572,1153045214430617760),(1573,14093884496544566927454),(1574,2150128559605231334346751075393563),(1575,314470926191642825358326612016),(1576,38388007003775639510253630),(1577,3137895),(1578,136905372795105),(1579,1071984270167023814),(1580,139650795937950),(1581,1044962122512515238),(1582,9445818456959444811977),(1583,66497856833787026402869393),(1584,17114800353),(1585,309519165813126866775161995317),(1586,13171538285660035973180),(1587,1013428127752904902),(1588,14430027923),(1589,1761478),(1590,118210788925572),(1591,1139536062601142440),(1592,13356122247),(1593,1144046262788087982),(1594,1013429776953188487),(1595,943345977527269471525785878569),(1596,314470321470415540720478142508),(1597,1035941177416278183),(1598,896315842521899142),(1600,1139548159443050557),(1601,2393604140929220610521119093817382),(1602,815237302916988956),(1603,1035943924047560838),(1604,314470925970209835031416348720),(1605,65969876167093161339265914265216925700),(1606,91819959591047),(1607,8855473082259450224692),(1608,815249399827603589),(1609,12148015257),(1610,4624934143703094195728004704084116),(1611,886400735277397600362400391177),(1612,886403456061535570322036416582),(1613,13577312604388730732585),(1614,99517749035161),(1615,9335183030162929844424),(1616,314470925970277394523921989705),(1617,703177750965524787600768081940),(1618,9445818456958974943392),(1619,905311496569036933),(1620,812121612837113087063264665670),(1621,1008890439170834528),(1622,9372081014208897974367),(1623,1049465721200459954),(1624,10738671749),(1625,115458654150789),(1626,13154549853),(1627,16711999717),(1628,103366241173657),(1630,127006345150639),(1631,99517144924293),(1632,14130750960895399886936),(1633,936859236700323909),(1634,1153060608667295932),(1635,103366958029716727928602697),(1636,14093884491596093440062),(1637,8855401035659521876039),(1638,1044962122310688903),(1639,115461875736729),(1640,2535603292889062655211326757535792),(1641,314470925933311828438882189343),(1642,3023169),(1643,76171514145718367237251220),(1644,118210654806169),(1645,8855464075059792781364),(1646,3166850113202627131669033295454382120826470417),(1647,140202833797318),(1648,15503605895),(1649,8560329705973861367943),(1650,1720444884831887391),(1651,1359935),(1652,107599010140684363347304516),(1653,516135),(1654,1135011021691650204),(1655,1031423832416747653),(1656,16040476847),(1657,85772108308513),(1658,1482927),(1660,314473646385435442613838397520),(1661,14093884491596093464607),(1662,1724912746170286112),(1663,111225861422538290866479152),(1664,1157548814258872456),(1665,11806488197315359408159),(1666,11946737727),(1667,111225344855152481691631633),(1668,1035947774888738918),(1669,8892344063958235553945),(1670,13208332683068834390054),(1671,981897982156111924),(1672,139104932995301),(1674,16712081633),(1675,14093884496544566927422),(1676,1026920232118329476),(1677,38388006850629059836379167),(1679,1080990369707925609),(1680,98966516506685),(1681,950352440980553860),(1682,1148557008704381135),(1683,9445818456959444811983),(1684,139104932995241),(1685,1085493419445690537),(1686,125356406153333),(1687,633901773896658357116427010258),(1688,9445746396615218036881),(1689,8412616116501197168692),(1690,12148039828),(1691,9408924972107674493094),(1692,2454463750954141690464541191045137),(1693,21104030009139818081447655068085469228),(1694,14765711493),(1695,1148550411634622633),(1696,76473782579620835676889141),(1697,513182366088748094714532029421150827782214),(1698,12987016787981905764377),(1699,126035128867289459990429732),(1700,886400735609443500039659511887),(1701,2109610786955935926285395390889992),(1704,14765670469),(1705,123314603042287727034376258),(1706,16846086342),(1707,1153061709117513823),(1708,77078171589914098054824056),(1709,77380587498728999716487330),(1710,139103322169477),(1711,14899929254),(1712,1026932878649893029),(1713,7674777890300112208007),(1714,120960708944029),(1715,12618036865012607426579),(1716,1148536116574019785),(1717,139102315454665),(1718,120960373399685),(1719,9150589481488032718968),(1720,77380661434356521475252377),(1721,136905372737705),(1722,1049450876786745509),(1723,14765711556),(1725,14020097521898996146236),(1727,118211393142943),(1728,1711436585662906427),(1729,14020088509750529450013),(1730,1013420428419653785),(1731,127008492937417),(1732,1148557009375576286),(1734,16980025501),(1735,1148557009375445182),(1736,13208364209366677250121),(1737,120959769223301),(1738,140754602934431),(1739,77380661380308928101482672),(1740,107598678076773038438522948),(1741,314474552969101674194794111049),(1742,1720444884563615838),(1743,1720444884764835899),(1744,9445746397716005118153),(1745,108203214755541699463929863),(1746,812120101089506725772310945817),(1747,108312969494662),(1748,1026940575633997924),(1749,631425591586668718407550746814),(1750,15503909065),(1751,122060220211335),(1752,15237870862240094011486),(1753,14430027871),(1754,14429184071),(1755,77380661434356521609183406),(1756,9298167939327006572692),(1757,7261830582517546880698291272876055),(1759,9445881522748665594029),(1760,1711436585126035509),(1761,72845418376549429549342860),(1762,1148557009375428796),(1763,1040457421158686884),(1764,2271899778577775274351287710793772),(1765,9408979024653212123188),(1767,981902380337037398),(1768,118211594494087),(1769,2535581005434293326934769056317472),(1770,9150553446643297149048),(1772,812120101569158100485777981445),(1773,1139547059999326328),(1775,9150670547930928717944),(1776,1130528863346401448),(1777,1026936177184374916),(1778,136354877857879),(1779,108202919607636519910301769),(1780,107598678058758090038738980),(1781,2576175539736011349473519827648544),(1782,106389936675054052161806368),(1783,725163654659670032),(1784,1148554810352263390),(1785,1085493418036633764),(1786,1148557009912430780),(1787,140204444623080),(1788,111225787599528250737033264),(1789,8855446076609772716231),(1790,106390158035981836896362576),(1792,1153061708312854651),(1793,127008023134343),(1794,99515802632220),(1795,13614134027244725207072),(1796,2292179711696774801765023678332960),(1797,118210990350469),(1798,14020088509751603462235),(1799,15436906723),(1800,14430052487),(1801,115461875736723),(1802,16711983273),(1803,792726454291046533),(1804,77380661420845722727334094),(1805,106389051217824415410806801),(1806,14093884498194169970782),(1807,66498484090639526938181777),(1808,1153061709319905485),(1810,17114800369),(1811,127005539819679),(1812,104465551401095),(1813,1085478022457639057),(1814,107599010100150317097787465),(1815,1067478469435760772),(1816,108203214755541699263078479),(1818,815249400700018821),(1820,123709152665801),(1821,106390158108042179981795401),(1822,139104932995273),(1823,1121527164670107874),(1824,1711436586065690677),(1825,1157563659545428159),(1826,2454463750953809599533818548191264),(1827,125908175888532),(1829,1040457421158785193),(1830,113643491687329514750935113),(1831,2576175539736601708340871393149008),(1832,16980582625),(1833,940945655644529074519124279397),(1835,20106967047813608239381041546313072657),(1836,9335178533710866424028),(1837,1148557008368713906),(1838,2039913),(1839,139103322013844),(1840,633901773564526866505185640607),(1841,1761375),(1842,2292184663456931934276724996833312),(1843,76170480947882064950337684),(1844,14056855885013754445856),(1845,140748763627560),(1846,1458215),(1847,97866803740807),(1848,9445881521099398504670),(1849,1049447026616762533),(1850,108312164204677),(1851,131957436235919),(1852,10268868641),(1853,90719978160261),(1854,8412530547011919970436),(1855,2454458795566616722231602266636319),(1856,77380587593326032837787810),(1857,8892375604550803300525),(1858,12986944725439730024479),(1860,70126147164355531113824388),(1861,140204444623077),(1862,14093884498192559169598),(1863,110512261243028),(1864,309521886338924840862032855069),(1865,9482765989948907913369),(1866,5645374791625588056116),(1867,14430126287),(1868,140204444623049),(1869,76170591758966841065111705),(1870,139102650605716),(1871,761196308224704657),(1872,761195758468890769),(1873,14094540948),(1874,1148544913002610895),(1875,140202162667727),(1876,12986944727638820331537),(1877,1324083581899038729),(1878,2292169806060655839924442538180616),(1879,1044928033289609351),(1880,123708817047700),(1881,14899929286),(1882,65894242622850078675615876),(1883,12752216230),(1884,9482765972356721746068),(1886,139102650998985),(1887,106389641527148872540037137),(1888,139102315061401),(1889,139102650605721),(1890,12138502600934768312408),(1891,17114833145),(1892,1153060607593439420),(1893,8560329692229227577479),(1894,42540468476323464228437028212485521542),(1895,9445746397715199426717),(1896,125908846977172),(1897,968373436022988947),(1898,1026935627428962436),(1899,14765162643),(1900,125907571515539),(1902,8117513257767505510534),(1903,9408852908469007302810),(1904,1153061706366836926),(1905,140754468610253),(1906,13577312605488242302993),(1908,14899962071),(1909,1144031963700273247),(1910,13577312605488242360361),(1912,16711999657),(1913,140204713017569),(1915,120960708747417),(1916,72845344589573134576918664),(1917,14020088513050675216429),(1918,1085493418707771593),(1920,9150634525732254580777),(1921,64987400661665223802036359),(1922,111527760786504077349265446),(1923,12986944727638820446239),(1924,106389051208817217095589917),(1925,120960708944025),(1926,125908847091913),(1927,10268770437),(1928,13490135173),(1929,2454463750953809626560364114657318),(1930,1360019),(1931,1004407730935636104),(1932,9335173996567811899444),(1933,70126147096801536703266948),(1934,8892375602350102446216),(1935,15503605929),(1936,1720444884026613847),(1937,9371954918370355814558),(1938,2576128491667288936085707345477676),(1939,12986944728738331992096),(1940,1044962118485704840),(1941,110511657263239),(1942,125906699329705),(1943,13221699717),(1944,14429528199),(1945,76775202121113060097900676),(1946,7261830582517546880699940540317702),(1949,1008916275814670423),(1950,108207678930658481849278534),(1952,8264902534729476866100),(1953,6678405983748827086872),(1954,810746348211044404),(1955,8486204919017993150497),(1956,4543769844176793034921651578470536),(1957,15503532179),(1958,15503630505),(1959,13577375657532561621039),(1960,7047471485557815869588),(1961,11745435807),(1962,54710129021687399526416408),(1964,14093884491596093481022),(1965,9372026980363983642793),(1966,70126184003803232857030790),(1967,1859774),(1969,812120101274010197505650245700),(1971,123705729687700),(1972,123705595469972),(1973,77380661434362018496241826),(1974,8412526014271543156788),(1975,9335097462319832473769),(1976,13614260143428863828028),(1978,9445818456959310102673),(1979,9150346253019401756792),(1980,9408956492908697215096),(1981,9335178533710396661980),(1982,1139536611148849264),(1983,309519165702405850142901272593),(1984,314470925933311828437808439313),(1985,170160459558577920281647429390062890565700),(1986,170160459558577920281647469926857583411268),(1987,9408979020801432109213),(1988,9408956494009484279928),(1989,1121528257067221088),(1990,9335065932723052249140),(1991,108203546837467422882717769),(1992,68915007406661793318207588),(1993,77077839584549018143350918),(1994,1148557009375469775),(1995,1062975419631083653),(1996,1139532215585505332),(1997,896314193254432900),(1998,14093884491596093382687),(1999,106389641527147773028409361),(2000,9445818456959310471328),(2001,66499000473372251483439244),(2004,13245334264205454065726),(2006,1144046262251462825),(2007,111225344864159682556985361),(2008,837766848812695697),(2010,13577312604388730871825),(2011,14093884491596093440031),(2012,129661648008657123765010502),(2013,1153061709319626942),(2014,16040575151),(2015,851279296895164548),(2017,9150666049822886010953),(2018,9150490368207477612664),(2019,11275280437),(2020,8412526037911579992116),(2021,124826276857169123925016614),(2022,74962108724252676436459620),(2023,981897982156275784),(2024,12080840825),(2025,139104395993248),(2026,9372085527155850346583),(2027,17047134356),(2028,1008892084880678937),(2031,86321931624584),(2032,77380587633869427754893521),(2033,860291444757594268),(2034,707149264069992584),(2035,14093884498194371297374),(2036,114852565098913881561800796),(2037,16845881510),(2038,8486529193585601749044),(2039,8855473082259047522356),(2041,8486529178192438960152),(2043,1035953272043544681),(2044,65894058146376852752597022),(2045,1085495069048594558),(2047,124809201172684),(2048,67797767473017683897890856354648948765),(2049,16979828883),(2050,1139547607002775604),(2051,120959433744517),(2052,1040433780048060578),(2054,8117414157133615865989),(2056,76472897009858938643120280),(2057,860289795288826018),(2058,15503622296),(2059,37272551695187691657453164375678201947836954255426),(2060,1044962122512277637),(2061,5756068777312087449624),(2063,6641535013599545688116),(2065,8215321714056394086118746592215106),(2066,500914421684384458613345004665379018375214),(2067,6641516999201841528884),(2068,139650124759193),(2069,9372026958370261155984),(2070,16711999541),(2071,136354475016245),(2072,16980336836),(2073,107603142589665840122880101),(2075,77380661420846272550281435),(2076,1008889887535661109),(2079,1139533865859792992),(2080,900803496478711895),(2081,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739443 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c4fe8b371209 0x2d5a46bc54f1366 0x2e5c1ea8015038a 0x12b462e8acf03da) (w 0x3f4c3e6854f0cca 0x216c28388d7002b 0x7163cc84bf09c6 0x39641e190330825)) (q (w 0x1d842768665095a 0xd646728ab9128a 0x2af42a783730af6 0x39840f5485b95b6) (w 0x153c1c148d79276 0xc5c49f43838f9a 0x22a442d893711ae 0x1d2c3aa88e511c6))) (q (q (w 0x216e39e87cd0a9e 0x3a040eb821b1c55 0x2ccc1c18fd11b1a 0x252c49d885b2082) (w 0x12fc3e680b7038a 0x1faa05bc21d0a9e 0x7164ed8a110f2e 0x7120ebc0fb181d)) (q (w 0x8742c181c5862e 0x28644134383816e 0x36dc0a786b30d32 0x27ec6068ac7142a) (w 0x25643b687c1164a 0x12fc1c1894b1276 0xe0e05b821d0a9e 0x68c060826d19fd)))) (q (q (q (w 0xc5c4384583847a 0x209e56d8f9d06b2 0x1e443e8f8f1121 0x3d9c658813701f6) (w 0xd8e3cc83630396 0x4d408683171309 0x209c1b1808f1b0a 0x1d2c3aa88e316fe)) (q (w 0x2cdc7b343638e7a 0x3ec48b48279316 0x1f9c6c289891302 0xdcc18b8b59104e) (w 0x153c1b1850706d6 0x27f45c18af490b7 0x31640ea87ec91af 0x2014047830f0732))) (q (q (w 0x85446b808f0fce 0x15ec18b8871009a 0x141c3cc854f0306 0x361440289848fdb) (w 0x1fb418b8827011e 0xd8e1b1850710b6 0x4d408683171405 0x3e423f6ca41011e)) (q (w 0x3d9c658813701f6 0x67c2bd89910396 0xd8c53c87ed0a0e 0x68c0fa893e86c7) (w 0xdb41b881eb0182 0x253c014822f06d6 0xe4c6408cfe8347 0x6840e68911058a))))) (q (q (q (q (w 0x33243b085630b96 0x211423f81a31a2e 0x3e7479083d1126e 0x23544d28d490dae) (w 0x214c4548b7f15b6 0x23bc47288e311d6 0xa4117874b0eaa 0x175439e894f0a9e)) (q (w 0x4fc2c141a38d6a 0x6340c482970282 0x13a46c68935034a 0x26946a48fd107a2) (w 0x206c45488b711aa 0x243c48389091216 0xdcc2bd8f9d009a 0x253c014822f0e96))) (q (q (w 0x6262ea873d12a6 0x3d540808b4d1145 0x6247e882e10fee 0xd8c4a589530346) (w 0x12fc3bc80b70706 0x26bc0f640b7843a 0x1f341ad8c5d002a 0x2dc68f8ff71fe6)) (q (w 0x12fc271821d0a9e 0x2de0348dd8802b 0x47608e83d109dd 0x6261e48d6715fd) (w 0x3dea00ac3230029 0x1b7c7be854f07d2 0x68e32f80ba831b 0x2d843968b651cbd)))) (q (q (q (w 0x1aa42a78b250f82 0x10d438741eb9de6 0x3ec085801716ca 0x1f040f58b610e5a) (w 0x1aa4353854f164a 0x1d2c12f41eb9de6 0x6363e6818c83db 0xaec414869119fd)) (q (w 0x14410c80c1103e 0xf2423588e10c0a 0x1ad47908b7f0e96 0x8761b8836d15b6) (w 0x63451f80bb1291 0x97e30c829d0c52 0x3d0214bcf591bcd 0x176c4a48a01021a))) (q (q (w 0xb425f8015062e 0xd6e6298de6853b 0xd8e3cb8a331421 0x2cdc10189c715e9) (w 0x234c10e438393fa 0x379c38a86790eaa 0x1ad4283874b16fe 0x289c1c58c40843b)) (q (w 0x1ad410e88cf1dca 0x141c0cf857b0ac6 0x2dfc56d8296843b 0xd6c68b42978d6a) (w 0x238c3aa87130e2a 0x1c2435a821d052e 0x7ac1b183830a0e 0xa4117874b0346)))))) (q (q (q (q (q (w 0x138c016825f062e 0x5414e818d0a9e 0x1ccc01e41a3897e 0x34449b421d9306) (w 0x228c4ac819f0af6 0x3cb4080835f029e 0x41044a288690fee 0x254c49f8203043a)) (q (w 0x153c0c681a31276 0x5425f8317053a 0x1f046b840158646 0xef4737842481a3) (w 0x1c451d8e5f0e6e 0xc5c502810d15ea 0x153c4e184bf07da 0x540168a65129a))) (q (q (w 0xc5c4028a0480e3 0x12fc0388a43011e 0x3272038c015129a 0x28141018af50e6e) (w 0x12fc4a68071062e 0xb400a8a650a9e 0x3d3450040158646 0x5401684bf062e)) (q (w 0x984479843480e3 0x3443e08d251c42 0x1c409380150f32 0x3447fd8260829f) (w 0x49c03880150f32 0xb40a78fd481a3 0x53e25f8015202a 0x2d5c3c9826506c9)))) (q (q (q (w 0x11cc2d28b970ede 0x2a5c52c84ad159e 0x153c3e68fd318ba 0x53c32980d1088a) (w 0x542719015097e 0x8ac18840d180e2 0x3447a68014829f 0x7ac7ea40d1897e)) (q (w 0x34400a802d202a 0x68e1068aca805b 0x338a016c02d00e1 0x13241d18b65044a) (w 0x175c2dd8e5f0996 0x43469a86492032 0x2b24150824c83d7 0xe7c2278269199a))) (q (q (w 0xb210ec2e505c6 0x89606884bf10d2 0x8742f987870e71 0x19247b782031c96) (w 0x89426a8f2d0bae 0xb43248e4b2032 0x1cfc00a80d1097e 0x1c425f802d03d6)) (q (w 0x292a00ac01501a2 0x2832016ca6d0a02 0x1c600a80dd0eba 0x1c4337836f0cd9) (w 0x3462b5819e80e3 0x7ae55e8b7f0311 0x16d403280691132 0xf243a88501178a))))) (q (q (q (q (w 0xbb400a8dca843b 0x11fc11a83fe844b 0x2274383893110c6 0x1e342d886d11132) (w 0x321c400852b1bb6 0x302c64e8da704d2 0x3c0068e3518de 0x2a942b58d1905c2)) (q (w 0x25544bc81b9044a 0x29b44e9866f005a 0x39ac3168b5d0792 0x8961b7801500e2) (w 0x54126c31f13e5 0xc7c00f4225844a 0x8961b7822484bf 0x6e412182fd1549))) (q (q (w 0x544bc8a9d13a6 0x1d6400a8a6d16ba 0x89603882250cda 0x10c3c58c8709bd) (w 0x346464e82ff001a 0xb8400a89d3021a 0x99618f895484c3 0x1f24130c9f304c2)) (q (w 0xa7600a822500e2 0x54112826100e1 0x1c614e866d0eba 0x89600a836f150d) (w 0x894130c66d0eb1 0x8960388015150e 0x1f2414ec66d0eb9 0x1c454382250543)))) (q (q (q (w 0xdbc5254071802a 0x545258261002a 0x1c452582a100e2 0x1faa038cb87002a) (w 0x28344aa810d05fa 0x27cc4e980dd063e 0xf2c2fe4225802a 0x210c5f78141028a)) (q (w 0x15ac26187690a5e 0x9864e99028828b 0x10c150c78b09c1 0x346459f8c9d1816) (w 0x283418f895505c2 0x544f9822501ba 0x2460388091044b 0xc7c4ac893b0f21))) (q (q (w 0x70448942e3803e 0x1d6c11242fd8372 0x1404282894486b7 0x25247498a0086c7) (w 0xe0e4f3831f01ba 0x1cdc6678ea31ac1 0xf2e086830505fe 0x138439b8e731939)) (q (w 0xf2c1af878b15ea 0xe0c1ad43d1821a 0xdac55990148707 0x8f464d43e980e2) (w 0x227c56d88d51702 0x16d435e833f1132 0x12340968c891626 0x1d3c2b585010582))))))) (q (q (q (q (q (q (w 0x25144a9894b126a 0xc7c17184390052 0x363467983e9003e 0xe4a171c071202a) (w 0x514420882d1032 0x326c278868b0d12 0x22a443188d500d6 0x226444e889f10a6)) (q (w 0x6e42da88a51136 0x12342b5874f0052 0x1ae28082c11912 0x1cdc7378f2f1191) (w 0x1574760900309c2 0x1af40358b2d12c6 0x15ac1608501025a 0x3c645018a0713fa))) (q (q (w 0x1d7421c83d11422 0x1c42fd801f01ba 0x1ae17181270f7a 0x1d72038cdef0271) (w 0x1ac1c1412d87a2 0x1ae112809106b6 0x2e1c03540919ca2 0x2540338030828b)) (q (w 0xc60fb83ab01e6 0xa9c30684750db1 0x1ee43978feb09fe 0x123410f40958f6e) (w 0x45467740f3951a 0x89639d8754843f 0x17b414386f30d59 0x2cc45fd8df5136a)))) (q (q (q (w 0x390450342a78eb2 0xdac2b187a085c7 0x3aca19fc30f1abe 0x1b2462b435b88da) (w 0xf461a98bea8707 0xfa653787cf153d 0x1a5a21cc4470135 0x1c9427644418882)) (q (w 0x16d2223ce3108be 0x16641f3444f8382 0x374a274c4f909f6 0x7d41c644f18a6e) (w 0x22a445c80931b22 0x1d942798881110a 0x1d043be87ff0e42 0x38b41e487510d0e))) (q (q (w 0x20f22c1c8f5114e 0x23cc25c45a58dfe 0x3f8225cc427085a 0x1dbc25c84ad1306) (w 0x7342e484c90a8a 0x5b20e6c5450b9a 0x13242dd85290666 0x1dbc3c985450ede)) (q (w 0x7360e685450b9a 0x12e60dd81a91229 0x13da2a2c57f0399 0x16146d045ed87a6) (w 0x18164548d988bfb 0x40222f6c5850bd9 0x19e62eb861703d2 0x1a46236801707cd))))) (q (q (q (q (w 0x1e0a34bcd550f1d 0x168a368c7810e26 0x149627e84fb0a4a 0x224a2e7c5490b9d) (w 0xd0479246f38c4a 0x161c0ed4341869a 0x64c1d083850206 0x3a3c1ef8dd11abe)) (q (w 0xa7c1748b830732 0xc341738fb1061e 0x41c0ed41039732 0x357c0c983850b0e) (w 0x3ec41238137026a 0xb9c5cc830f053e 0x2adc7578247861a 0x1bfe187830d05ce))) (q (q (w 0xe8412380831e51 0xba45cc847307ce 0xc34173830f156e 0x1b6a081c6ff0206) (w 0xb9c1c242478f62 0x1b6e187830d053e 0x22a445b82310bc1 0x1ad461989071212)) (q (w 0x1a1c3a085d50c9e 0x137428f85608463 0x22c4fe46ff89c2 0x17c40b47099236) (w 0x2d9455f470f948e 0x1cfe39b8ea28e5b 0xcf41a78b2d05fd 0xd1c000478185da)))) (q (q (q (w 0x237c15580c68f0f 0x23cbc2570452 0x1d940b947eb8692 0x24c444c47ed8ece) (w 0x3423ffce850ada 0xe3437548018a02 0x187c2ea8582900b 0x23846ab84ee8b07)) (q (w 0x38b45a54817957a 0x130c2b98cc6904f 0x22ec43380b6905b 0x175428481191b76) (w 0x210e41283c90c3e 0x93c75780831621 0x1b9a422cf4b0446 0x4d40ff80cf020e))) (q (q (w 0x17c7578c111e56 0x4a482184191eba 0x4a6047865f076a 0x1b9e2cb85911a1d) (w 0x3a2242dc01513fd 0x1d941c648698caa 0x12342808c1890e3 0x2d941e048858792)) (q (w 0x10fe21f8f629127 0x234e270852b0da1 0x234a46bc4c713d9 0xfda2eec3a70bba) (w 0xf9a1e3ce31078e 0xd4c00e440d881a 0xf9e23683e691a7 0x1cac48584e50c9d)))))) (q (q (q (q (q (w 0x1d8c7c788b51172 0x188411844e58baa 0x18866608fe68463 0x138246fc52d1c19) (w 0x5dc2e949058aa2 0x3dc43764177858e 0x1a1c30d86b50ec6 0x245632e8b869227)) (q (w 0x359248bc3251145 0xc74451493b8aa2 0x15342a18434932f 0x26c62c48baa886b) (w 0x13ea4d9c6511621 0x26d65cc83a30742 0x2daa4dcca231695 0x2a6c6d449bf864a))) (q (q (w 0x270e36f86190c5e 0x13624e7c65b1535 0xe8c53b49d18aa2 0x23425d49db9732) (w 0x265a046c4130832 0x2dac00a8561020e 0xe7c36f808d0cce 0x3f3c4da8dcf0742)) (q (w 0x2e64212842b0862 0x265e4ed831310ea 0x199c4efc31716d5 0x154408b808f0832) (w 0xe841cf84dd132e 0x21d41768fcf0746 0x109421589db0626 0x2a6a4cbcb990862)))) (q (q (q (w 0x170c26c49db8cbe 0x1b7c5848413011a 0x199c1d183a1073e 0x109421584311f9e) (w 0x381426f408d9732 0x2fea4f0c52b0a6e 0x351c36881ef067a 0x36a250ccac10d0e)) (q (w 0x1d544728a1913b6 0x1364451852b0a16 0x270c445873b199e 0x2345b5874b002a) (w 0xe8c1cf83a50dbe 0x10c47e789b51b9e 0x23245cc84250856 0x333c48b408d932e))) (q (q (w 0x232443a83a3073e 0x270e5cc808d132e 0x1ddc3ad87a70615 0x1b7c1cf89cf1bc2) (w 0x23241708739011a 0x10ac2188fcf132e 0xe945cc83a3084a 0x10ac21889c312ce)) (q (w 0x2363bc8b99084a 0x13641708baf0eb5 0x234445801512ce 0x373c1d1839f074a) (w 0x10942158431136a 0x2364cb88c91732 0x225c6d48e4b10e9 0x10c431286310c7e))))) (q (q (q (q (w 0x2e64212842b073e 0x2e644d94777811a 0x2af45bf81de8f4f 0x197454d41df8ea2) (w 0x28642d28da8932f 0x2fa45e1889b00c6 0x222c4f081bf091a 0xe94068888d1cb6)) (q (w 0x14243d388970792 0xe8c3bb8ccf1146 0x26d46e7808d073e 0x2e6421884250856) (w 0x85447845a585c2 0x19741a7830910ee 0x1d74721888d1c0a 0x1d6c4458c6109ba))) (q (q (w 0x1ce42d281751ca2 0xe943d3889705c2 0x109421583a3073e 0x21d22d2cb990862) (w 0x333c45185a5063e 0x1dde5cc839f0746 0x1df24e1c5d51f05 0x2b04395809305e2)) (q (w 0x1d8c7c788b51152 0x17543a886870e86 0xb5e16b858285e3 0x34342b18fb91175) (w 0x1cc410a86d90f76 0xe045858b071ea6 0x1d441e4811b1312 0x318474d411b912e)))) (q (q (q (w 0x225c16b811b1772 0x373c1d183950f4e 0x234218842b136a 0x10943bc899710ee) (w 0x1b7c1d28b99073e 0x46e3bb88c90692 0x223417887a7112d 0x1de44cb88770236)) (q (w 0x373c1cf83a50dbe 0x10c4212842b136a 0x1ddc464808d1732 0x2854295887e8237) (w 0x1ef470c883d0ac6 0x5d4650888d0eda 0x225c31286df1ca2 0x10ac4da8dcf1de2))) (q (q (w 0x2345cc8431084a 0x5d208dc11b1116 0xbc443b42d797a2 0x22344458997112e) (w 0x5d46308bd11de2 0xe9436f811b0a02 0x26d46e783a3073e 0x2e6421884250856)) (q (w 0x46e3bb88c9011a 0x13ac2c189d111a5 0x366c0cf8b7f02ea 0xe5435a84e51f1e) (w 0x26d46e783a3073e 0x2e6421884250856 0x1c6c39487771192 0xbc604686310e2e)))))))) (q (q (q (q (q (q (q (w 0x218c200806503bd 0x23ec35b84eb1146 0x2ba4562810711ea 0x137429585610ef6) (w 0xe7c1ca887309b2 0x130c26287210746 0x123460483ab0752 0x26d46e783c902ea)) (q (w 0x2e6421884250856 0x18c438b888b0d0e 0x2234630808d0e4a 0xe944cb887705e2) (w 0xe7c08d888b0dbe 0x5d42808b99084a 0x373c178888d18c2 0x234218842b136a))) (q (q (w 0x265c43b888b0236 0xe945cc839f084a 0x26cc44b411b8dbe 0x223208dcb990236) (w 0x225c28080d11d8e 0x26d46e7811b1de2 0x2e6421884250856 0x10c408d82d7011a)) (q (w 0xe8c212842b073e 0xc4c43a408d9732 0x2363bb88c9011a 0x228c046832316d5) (w 0x183c11186708237 0x145c27641df8c2e 0x2344ef42d78986 0x23466788c8811b)))) (q (q (q (w 0x2e6408d83a3073e 0x1c6439084f2811b 0xbc611082488237 0x13721cac5111f3d) (w 0x42444a44018216 0x2b0436844e581f2 0x3a8c6ba84dc89d7 0x1d522c1c3050a2f)) (q (w 0x91409a46378c6e 0x298400a8aa50eba 0xf2c3ad878b1e16 0x4b21e5c203167a) (w 0x1d7475c85ef0ce6 0x1f52096c3cb0eb6 0x160c33083cb8b8e 0x32e439b875d15ea))) (q (q (w 0x160e3ad812d1926 0x4b473e8e671921 0x4ca17cc58305f2 0xf2e3ae86550796) (w 0xbe22f7ce730eb9 0xbe63ad812d0796 0xa0c17c85ef09c1 0x75449942f98b06)) (q (w 0x23443ad87d51352 0x4e434385e11152 0x199c1228aa1149e 0x17543ae86190cc6) (w 0x3bc453f8a8b0e82 0x4b455382f90406 0x4b650881ef1686 0x2dfc43380b70311))))) (q (q (q (q (w 0x175445388af157a 0x62628483c90ea2 0x1d041d382a1154d 0x2682150c5e10bc6) (w 0x331c5558d451086 0x219455e889f09e6 0x12341d386f310be 0x39443c58a7109c2)) (q (w 0x6241508687154e 0x29843a883c90a12 0x1cdc26084c705fe 0x378c3ad85d51472) (w 0x293c514888d008e 0x186433186671542 0x3bc45458a7f045e 0x8ec18641898eba))) (q (q (w 0x7bc0c482fb0eba 0x7aa0c4c2030402 0x7ae03480650ea2 0x4b44ac81891421) (w 0xc7c4fb4189954a 0x14cc2db42a192b2 0xbee1ee838285f3 0x2a9409681890541)) (q (w 0x6260219006825b 0x3ba2150c69d0be1 0x75c09943838b26 0x1de411b41d7826e) (w 0x13ce2b688848797 0x4d4187810b1e65 0xbb43ae865d0476 0x1d722c1c0dd154a)))) (q (q (q (w 0x3742c18245848a 0x2c541c94583954a 0xc3c16d836b05ee 0x24cc1628347061a) (w 0x75c4be8bc10342 0x3ec0858107111a 0x29fc3a2813501de 0x198c32e823b1542)) (q (w 0x160c12281ef0eba 0x26aa0ebc0dd154a 0xfc26e423b8e46 0x2562122c4c70086) (w 0x4b40eb8583862a 0x14742398b64825b 0x75e263891d09f6 0x178e2ad85490021))) (q (q (w 0x121eec3dd18cd 0x3e82002c2571722 0x132c70945ef8a9a 0xd5434786d08ce3) (w 0x19ce191812c86ab 0x1b6639d85371cad 0x602144c1c30511 0x4b20bec17d06ce)) (q (w 0x1b62096c673038a 0x15fc77441c5836e 0x23f411d82f686cf 0x24c45888ad0fe6) (w 0x100211dc6870e86 0x41c4be4401876e 0x1b662a484da8ce7 0xe8238dc1071209)))))) (q (q (q (q (q (w 0x29ba391c03f01d2 0x2a9a395cec718c2 0x1dde3958a711ca2 0x29f23d3cef1170d) (w 0x242445b8f8f122a 0xfa43d38a891992 0xdcc526875b0eba 0xfa672887770af6)) (q (w 0x1dde59e831313e9 0x20f65d58f311a01 0x222c09b8079170d 0x210e728810b01f6) (w 0x72c3bb83e91339 0x1d6c41e8a5f1086 0x3ec4458b410b4e 0x235a3bbce510216))) (q (q (w 0x2cf41f48a5f107a 0x3d9c4ce8b871de2 0x39442d3875b0eee 0x1dde3e38d9687d3) (w 0x280c6998bf915e1 0x28143a583bb0762 0x210e03d88c8907b 0xc66019831901f6)) (q (w 0x21ce211842d0ac1 0x1d9428d815f0efd 0x1b8c43785b10986 0x1404137415f8a6e) (w 0x146e271885b141e 0x59c3c182790135 0x20343fc814b069e 0x15942b685ad0842)))) (q (q (q (w 0x23bc40a81c50a36 0x228424085371b06 0x1d544728ac111da 0x138c42d8a0f0e96) (w 0x26e4fc8a070a02 0x9c406814b02d1 0x7e42f284210056 0x6e42db40278756)) (q (w 0x26a015c5370a02 0x9e50389f9004e 0x26e0b580e102cd 0x38c0b481a701bd) (w 0x26c2d681b31916 0x140400180070872 0xc78480268007 0x12040af84210ff2))) (q (q (w 0x1d9434986950056 0x360c3bf87830e3e 0x2b0455e88671142 0x23b45bd88151152) (w 0x1d5447788e511c6 0x27e43a58d33038a 0xfb45018741140e 0x37aa001c5370a02)) (q (w 0xf4c00840278ad6 0x361c4fe402b979a 0x11bc2258d0e8137 0x32dc50240df8a3a) (w 0x18c43128a0301c3 0x2cb426d40e393fa 0x57e29585370297 0x343a0b3c3bb1d61))))) (q (q (q (q (w 0x2b7441941698a86 0x71627588d082d7 0x7e6254849f1a1d 0x36a13cc9150eb9) (w 0x2e1a01cc1390072 0x36e08581390106 0x246c69081c51351 0x1a1c06d81d503a2)) (q (w 0x14ac1f482791406 0x345450540db93fa 0x2e1a06dc0db038b 0x1f9c3ae80db0cce) (w 0x10e675989fe81b7 0xe244d28f8f0786 0x9e450180db13fa 0x1d743288a0507d2))) (q (q (w 0x9644ee8c611422 0x246c0ea80388953 0x30cc23f8491055e 0x1d8c254856319f2) (w 0x20c5028c611422 0x1a1c12c89dd0ca2 0x1d7430c82791406 0x71406d89fd07d2)) (q (w 0x36e6308a108073 0x1032254c54d1a1d 0x133c63482e9195e 0x1d6a206cf311192) (w 0xe420681370b82 0x2cb47b4440d8b0a 0x339c74644eb82ba 0x232456d8c8d0a37)))) (q (q (q (w 0x4cc4d580fb11ea 0x10342e08d2113fe 0xe4275875d0eb6 0x9e450187630ac6) (w 0x7547ba440d81b6 0xfa420681c48b5b 0x10361c489a4838b 0x13f448e83c3140a)) (q (w 0x34847c04693934e 0x7540e889851236 0x1e0e09b8aef0342 0x244c275c4eb1a41) (w 0x2fe4045808f1232 0x186c3a78c8f15e2 0x1a4c4ff8a050712 0x1f1450887cb141e))) (q (q (w 0x7143ad87cf1416 0x1e0c13c8a030072 0x283c34989ff140a 0x7143e78a0b0f96) (w 0x284413c8a030072 0x26aa3c1c75b0f8a 0x30ec4838ac109d6 0x1a4c4ff876306e6)) (q (w 0x1f1450887cb141e 0x7143ad87cf1416 0x71613c8a030072 0xb0448d88d51a0d) (w 0x26ac4ee807311fa 0x3ec1a78ef11192 0x1d8c3438039165a 0x1f1450887cb141e))))))) (q (q (q (q (q (q (w 0x9e450186310f06 0x4cc3ad87cf1416 0x7144c281cb15de 0x2ed201cc7830c72) (w 0x1ec46484cb05d2 0x17ec7078135010a 0x27720e2c75b0bb6 0x71450744eb967a)) (q (w 0x27f4280819e838b 0x3b1c508856b038a 0x71650780391402 0x281477888dd00d5) (w 0x176c5078039038a 0x7162ac84d880d7 0x132349cec7141d 0x1cdc10a830b06d6))) (q (q (w 0x13f427d83df0ac6 0x164c01584fa8f07 0x1fe62638ebd1756 0x242c40c84852045) (w 0x22e4344868b0dde 0x13436b8c83119e 0x1ad42b5874d1f96 0x2d41c246898baa)) (q (w 0x232419b81c900c2 0x3ec187830d026e 0xf0c040806b0e12 0x332448488b7134a) (w 0x313c23f84931236 0x281c344821519ce 0x1d7432d8a0313f2 0x281435a86270ad6)))) (q (q (q (w 0x394450089fd11ba 0x28444ee82c1141e 0x2222035c8e90d26 0x33ec4848783116e) (w 0x280c4d387f9130a 0x282c03589ff1652 0x23745008a051c7a 0x1a4c5088a0f1ca2)) (q (w 0x1ae4fe8b3d13fa 0x344450580d101c1 0x1ac28086931422 0x3445024081941e) (w 0x2446948ef11416 0xfb43498a110102 0x206507806b0a02 0x2692048c2c10185))) (q (q (w 0x332448488b70b7a 0x1d7432e8a031cc6 0x282c3498a11098e 0x283c04089ff1a52) (w 0x26145ac84e8816b 0x131c05a836b06e6 0x1ac1f686931422 0x2d62fd808113fe)) (q (w 0x2812061c4a11a1d 0x277205ac0b51de2 0x45a068c0b5063e 0x323c04840e1801a) (w 0x109c1e08d111416 0xfb44c285a306e6 0x1a4c5088a0f0b4e 0x2d44ee8a050c5a))))) (q (q (q (q (w 0xdbc14e409180d6 0xf8c048859316ca 0x13644d180fb1192 0x13ec74b8f9916aa) (w 0xfb42638e631756 0x34449f80b500d6 0x1ae04089ff141e 0x20624e84a71a1d)) (q (w 0x1ae507806b2009 0x17342e9857f0101 0x24465284a88123 0x343a048c0910a86) (w 0x2d62638e390bda 0x343a068d0431405 0x24a19bc54f0bfa 0x1cf43458cff04da))) (q (q (w 0x12761f18c6a84db 0xf0c1eb89a51409 0x17f65e985ae89d3 0x2ad2344c8dd1409) (w 0x574596469399fa 0x20363968d0e8ff3 0x13e4293c5270e71 0x75c26e40e981d2)) (q (w 0x175c26380e909b6 0x2d9434e8a8283af 0x23240eb82fb1a1e 0x277450586c32032) (w 0x1b54320863b0bae 0xbee30c89a713fa 0x361c1eb80df0825 0x104c06f84fc8d87)))) (q (q (q (w 0x3e5c380825290ef 0x343c1498431040a 0x3bf44d384a50816 0xed4786887707b2) (w 0x21c14988c8840b 0x21dc1ec8205083a 0xc32043c3b51e1a 0x10746f982390e46)) (q (w 0x21c28e80df1a1e 0x3bf44ee887707b2 0x1b0c5028fef0c56 0xbec1da8c471e1a) (w 0x3fb2043c619134e 0x131c0438d33162e 0x3e00781d6810f 0x24fc6e3832513b9))) (q (q (w 0xefc26e810b007e 0x269c007849d1192 0x380c464400f898e 0x3ec192893e83af) (w 0x192401f89dd03ae 0x136422a85f10bee 0x3c6878b651d46 0x131c74b85d7098e)) (q (w 0xfe37384f8801f 0x235c43d81031821 0x3c2638bab18da 0x3e1df84bf076a) (w 0x2614286837318a1 0x158c2bf85931402 0x1a403287e08207 0x1b542568fee840b)))))) (q (q (q (q (q (w 0x27f431d8a0a8473 0x5540a6856085f7 0x19147b64155832e 0x37c450584b51936) (w 0x2b6c46a88f71422 0x2f0c44c889f17f2 0x14ac23f81af1e0e 0x2834035844b01be)) (q (w 0x102e50089fd0a02 0x33403981551191 0x112c06f80c900fe 0x38fc3998e9a8193) (w 0x2f0c1d38bf90c96 0x283403587791a96 0x70450089fd0a02 0x12f425b842d08e2))) (q (q (w 0x112c295847f1236 0x102c4c240cd9402 0x33404480c913ba 0x2834035877900c6) (w 0x37c1ad885a8193 0x23c5b440cd9f32 0x55666d8fed1f92 0x34cc523870f07c9)) (q (w 0x127625a840b8daa 0x343c040849705f5 0x582322c44b0a86 0x27742258d0f08e2) (w 0x34cc36a89fd0c82 0x16bc5ee88988d87 0x10b424e8a110ad6 0x1b5432089dd0d86)))) (q (q (q (w 0x112c295847f13fa 0x191450085030c32 0x2a6a24ec08713fe 0x186466d83b50bae) (w 0x17c437b81608d87 0x92380c3b50bae 0x23c26e8f4901f6 0x96264842d134e)) (q (w 0x226469f8bdd1421 0x258c48d81b70b6e 0x2804281852b0a92 0x135c076839e8e1f) (w 0x148c26489a7076e 0x1c044e0870f0e6a 0x191424e86c30962 0x33430c808713fe))) (q (q (w 0x3f42387c47f0896 0x1c044e0870f004a 0x112c36184b10c32 0x12fc32280cd093a) (w 0x27740948fd0804b 0x945028fed0c56 0x12740438645134e 0x12643618fee804b)) (q (w 0x112c24e80251a1e 0x7047224025819a 0x126c500891b0a06 0x14ac23f8d0f092e) (w 0x334507873b0896 0x361c4ff874b004a 0x6e4722449d81be 0x152450089630a06))))) (q (q (q (q (w 0x27fc3a5849d0a86 0x37c295847f1b0e 0x33450780250e76 0x19166fd8eb2893b) (w 0xf7626383dd02d1 0x209a361c44b02d1 0x1d943b382b7057a 0x1a1c7f486f10e3e)) (q (w 0x23544728ac11152 0x58450142bd91d6 0x11fc50389f9057a 0x127c48d847108b6) (w 0x284466f89fe857b 0xaf43aa87470e96 0x14ac361846d170e 0x283c50580250e76))) (q (q (w 0xaf624e89fd019a 0x3b8222dc74b0871 0x261450887d90702 0x14ac23f8e7f1c76) (w 0x228450089fd0ea6 0x12d422d875511da 0x112c24e82bd1bf6 0x1cec505802501be)) (q (w 0x37ec21c80cd141e 0x127422580df057a 0x27fc1ee8a00857b 0x27f415e85070a1a) (w 0x20215ec44b093a 0x116e15e83dd8a86 0x258a24ec0df1755 0x246a24fc5490372)))) (q (q (q (w 0x127c68784a10382 0x12744ff874b1c8a 0x1cec225852b08fe 0x116c50082bd004a) (w 0x27fa15ec0cd141e 0xaf4281850d0136 0x26e06f845b1402 0x269c15ec02b09f9)) (q (w 0x10c222dc44b01be 0x100c26e80fb0216 0x116c26389a707b2 0x27fc4fe840389fa) (w 0x1444281850d127e 0x141c21c445b81be 0x343c236849713fa 0x280422580df0a86))) (q (q (w 0x37c201443988b6 0x126c2a48d0e8807 0xe540d9891b12c6 0x112c295847f1c8a) (w 0x23b44508403127e 0x10e40128a0b0eaa 0x1d240668a0f0e76 0x5a21cac09b140a)) (q (w 0x112c1ca8a01092e 0x28040de8e4482d3 0x5a425884ad1236 0x14ac23f8403127e) (w 0x940668a0f0e76 0x10e404d8a050e92 0xf9c059819682d3 0x258c0d3898509fa))))))))) (q (q (q (q (q (q (q (q (w 0x6840b4809b01be 0x128468785230a92 0x28143a48e450896 0x283c39d80250136) (w 0x10e4295847f019a 0x65c1ad84b6832f 0x5a422580df0b4e 0x170c2e28090832f)) (q (w 0x13d2048c1971402 0x323c7724197959a 0x11c448d81971422 0x150c68781f90d22) (w 0x9422580df0b86 0x282c11388eb11aa 0x5a44fe84390122 0x283c04d8a050e92))) (q (q (w 0x112c06f8645019a 0x2f3a048c1690122 0x15840d089850a42 0x14ac2d38e451cfe) (w 0x1b7c50287490e76 0x3b846874169941e 0x1dfc2388a92832f 0x15442a18d211a1e)) (q (w 0x112c06f852b0b86 0x943aa88e51582 0x334507873b0872 0x6f604d8a050e92) (w 0x26142a48381032d 0x28043ec8e7f02d2 0x14ac23f86df037a 0x1cec3a9844b01be)))) (q (q (q (w 0x10e404d80cd141e 0x5a6012809113fe 0x246c4b185cf0185 0x39fc0e081b9130a) (w 0x112c295847f1c8a 0x26c50287490e76 0x9404889ff0872 0x33450781691416)) (q (w 0x5a450583dd1402 0x1bbc15b8f248187 0x360c48d8c4b0d1a 0x258c0fc8a0b191e) (w 0x28042a8854307ba 0x235446682771bfa 0x23ac5608adb1142 0x1d5447288e311da))) (q (q (w 0x30c50887631736 0x1d2421c809113fe 0x1cec012809b140a 0x281c4fc80cd141e) (w 0x2832012c52b08fe 0x1d6a048c0250eb6 0x945068a010b86 0xebc34684408137)) (q (w 0x230c42b8efb0ef6 0x1f6c38a871f0baa 0x19403481eb0fca 0x226c5608bc307ee) (w 0x2af46b3889d10c6 0x6fc28285b71132 0x280c3438c9a80d3 0x1864381865b1416))))) (q (q (q (q (w 0x94506806b08fe 0x2cf447440c38122 0x3360128a0d024e 0x18645028bf900d1) (w 0xc7c4ee875d1de2 0x11fc4fc80cd13fa 0x2834035809b0a56 0x3f9425e40cd804a)) (q (w 0x186443981070192 0x26c2d3875d0e06 0x94506806b0ef2 0x32604880cd127e) (w 0x1d7406484110269 0x1ac3bc8873020e 0x33449f809b0b4e 0x3f7a064c025141a))) (q (q (w 0x2354061408b8116 0x2cf436889dd11fa 0x1a1c0458d210eba 0x12d425d8b291406) (w 0x169c225852b1416 0x94506806b0136 0x5a6381875c8187 0x33449f80c90186)) (q (w 0x30e0488025141a 0x2440b4844b0c89 0x283406f80c313fe 0x24604d85a7004a) (w 0x24427b84090eb9 0x27fc1ad8d0f0a3e 0x112c0128a0d0186 0xc8c506402581be)))) (q (q (q (w 0x26e16689628123 0x1a1c6cc82c51689 0x12bc501891b0e82 0x3544012847f1306) (w 0x2aa061c623004a 0x2ae5c38fd103aa 0x2832064c50707ed 0x2b6c40e40cd9fa2)) (q (w 0x12fa06fc6b516fe 0x12344fe8fd12086 0x1c645018e4508fe 0x1cec368877f0d0e) (w 0x5a60dc8537069e 0x1d543a58bab13fd 0x158c0b488fb16f6 0x14dc1a7873b144a))) (q (q (w 0x42c4da41698372 0x23c6e88be31d1e 0x27f449f84c7097e 0x140c286851113fe) (w 0x25820b4c169032f 0xe9c2ef85e50dc2 0x3c9c230852b09b2 0x258c0d385b50b62)) (q (w 0x27e476184c7010e 0x283c42d8d2d1406 0x164c2cc8d0e837b 0x280409e854483d7) (w 0x1de40358a0d10b6 0x2834043885a83f3 0x3c3215bc77900d6 0x1ac506885b004a)))))) (q (q (q (q (q (w 0x3c3442d42cd8ef2 0x151c3bc806b141a 0xed4015841286b7 0x216c4d3835b1d7a) (w 0xb343bc806b141a 0xed418c841486b7 0xf4c1ad865f188e 0x1de40358a0d10b6)) (q (w 0x3af437342cd859a 0x216c7cc8f0c8633 0xb343bc806b141a 0x2834731885a859b) (w 0x28021adc77900d6 0x20bc37781cb1aa6 0xe2c3b489850732 0x3edc7e884bf06e2))) (q (q (w 0x9b43d0879b1b3e 0x22e445488cf1216 0x13a450288b516fe 0x216c50389f907ae) (w 0x1d1c1668a03056e 0xd6c3bc806b141a 0x11143c18a0484db 0x1b7c1668a03097e)) (q (w 0x1ac506885b0f32 0x9b6136835b8ef2 0x9b464783d706b5 0x1ac50686df10b6) (w 0x3af401f426d8ef2 0x1ac506885b098e 0x9b41adca110ef2 0xe56042880284db)))) (q (q (q (w 0x1ac5068ebd10b5 0x3ec46443998ef2 0x3c8a1d7c7e716aa 0x3af401543dd8846) (w 0x283442d89a70a96 0x17221f3c77900d6 0x280409e84ad1f1a 0x2e12201c26d1416)) (q (w 0xebc49f44098082 0x1ac506885b0a22 0x102401543af8ef2 0x269c2638ebd09b2) (w 0x1ac506885b07b2 0x283442d8b550ef2 0x3e64204c77900d6 0x283442d83d30ac6))) (q (q (w 0xeba208c77900d6 0x216c1ec83d31f32 0xebe3bc806b141a 0x10262d8852b0811) (w 0xebc3aa88ed1142 0x34b415b8403036e 0x28143a483d3059a 0x1ac506885b07ae)) (q (w 0x3af40f544398ef2 0xf9c4b184110872 0x1de40358a0d10b6 0x6f480843e79236) (w 0x383c3bc806b141a 0x14545018a050baa 0x2b40a48186837b 0x180c10c8dbb000e))))) (q (q (q (q (w 0x20840de815d0642 0x1b04418886f1016 0x2bc423183751e4e 0x22a45bf8adb1142) (w 0x239447188ed1036 0x1d5428a851d11de 0x169c1d781ad0b46 0x34b415b8a0713f2)) (q (w 0x17543a483d30786 0xb3450183d7140a 0x158c1f389851236 0x1de40358a0d10b6) (w 0xe6401540078f32 0x9b44d3800703f2 0x1de40358a0d10b6 0x15c4204400786b6))) (q (q (w 0x2bc43598d891422 0x238c4768b7f1142 0x34b450182b70eaa 0xf0c1368a0b059a) (w 0xebc1eb8a050e92 0xf4c0038403035a 0x1de40358a0d10b6 0x1e48d83e7130a)) (q (w 0x3c4a056c4bf1419 0x5263a48e2b042a 0x28040fc81e10055 0x199416a8149075e) (w 0x34b450182b7134e 0xf5c50283c3059a 0x216c1368a0b000e 0x1e3bc806b141a)))) (q (q (q (w 0x1c3bc806b0159 0x7e41cc8336800f 0x216c500826d027a 0x5263bc806b141a) (w 0xaac4d38f9917f9 0x1efc3b68d891b1e 0xc64508826d1416 0x1ac506885b1422)) (q (w 0x164c27e41878ef2 0x216c0c18524835b 0x5243cc85a7000e 0x1de40358a0d030e) (w 0x6b475e8d0e8293 0x1c42d8149130a 0x1e3bc806b141a 0x1ac5068e9710b5))) (q (q (w 0x3622003c0070ef2 0x1a0a4c6cd0b2e 0x1ac506885b098e 0xdc441740078ef2) (w 0x1ce03980d2830f 0x69c0db89851236 0x9d445f85670342 0x17546cc83c70bca)) (q (w 0x10dc2248453140a 0xe9c1e081d71192 0x13644d180fb165a 0x22842638f9909b6) (w 0x23b44548b7f10ce 0x14343aa88e511c6 0x1c4fe863513f2 0x1b7c696885b1406))))))) (q (q (q (q (q (q (w 0x1de40358a0d0e8e 0x1a5c78f8c7a81a7 0x1a841e28b87061a 0x4f47c685451a1e) (w 0x216c00380d31402 0x1b7c3bc806b141a 0x4f63df8e2081a7 0x3ba20d6c0d31422)) (q (w 0x216c0d68d0f0dce 0x28443bc806b141a 0x942e640d381a6 0x10cc43740258ba2) (w 0x6b62b586bf1552 0x32ca0dece1113f9 0x101c44941e18216 0x2d5461b8ea30a3a))) (q (q (w 0x3a5c02c88c901f6 0x131c5d581e109f6 0x9b630288d083f3 0x1d0430f89a90d0e) (w 0x14ac1958c2884eb 0x22a42ee84e104e2 0x6f215bc3a71582 0x3ec4da81a7012e)) (q (w 0x1e64581810b165a 0x158c4738a0109c6 0xfc75184c709f2 0x952166c749098e) (w 0x1dfc3bd82771b02 0x231441487650a5a 0x95650389f90d8a 0x14342958b2f13f9)))) (q (q (q (w 0x95423084630b66 0x2b0421b81310342 0x22844718b7f11ca 0x6f212ac74911da) (w 0x9de46485b10a1a 0x2cb407d81a70a6e 0x34c50782550216 0x250414c82cd1416)) (q (w 0x7e43a485d515e2 0x1e64581803f010e 0x239c5008e9709c6 0x13ec1e184f90ac6) (w 0x22844718b7f098e 0x282a12ac5db11da 0x14dc2468a0f01a6 0x258c0d385b10b6a))) (q (q (w 0x143470d891b01ce 0x28141eb83e313fa 0x7e44d385db04aa 0x13ec27187991606) (w 0x158c4738a011d2e 0x23b445084c709f2 0x14ac0d3827681cf 0x13640858b2d01f6)) (q (w 0x39c5018b6509ba 0x1e6458188ed1142 0x239c5008e9709c6 0x131c27c85910ac6) (w 0x281408581d681cf 0x1d543a48be3026a 0x95604381f9098e 0x9de5f190270269))))) (q (q (q (q (w 0x39c12a850d037a 0x131c4738a0103f2 0x283c5b281c481cf 0x1644073873b1a5a) (w 0x131c27c803f1d2e 0x226456d8c3881cf 0x3c32c84be838b 0x16d42468a0b001f)) (q (w 0x27f42868747038a 0x7ac4c281a7000e 0x284438985630776 0x2d942bf8a0101ce) (w 0x34b42638f9909b2 0x1cec5078ec312c6 0x69e2638e971756 0x13620e2c10716f9))) (q (q (w 0x131c7cc80d3001e 0x1f9c5f188c8801f 0x7e408189fd037a 0x60c2d1851d010e) (w 0x2cb439f40d39422 0xdac450831104de 0x14343aa8c5111da 0x69c04381bd00be)) (q (w 0x26140f5856309f6 0x283c3a385a701a6 0x131c74b8a11001e 0x2d8a069cbab01ce) (w 0x9da081c963165a 0xe12069c1f901a6 0x2d6438682e70556 0x1df41d0868518e2)))) (q (q (q (w 0x4dc560810b0b82 0x241c1578be3026a 0x69455a8693097e 0x2044b18d2106e6) (w 0x2c642bf81c5130a 0x283c3b180d31402 0x13ec74b8563001e 0x7e426389a71756)) (q (w 0x69c0738a110e8e 0x7540cd8692801f 0x6945d581370ac6 0x7e40e289631a42) (w 0xdcc0078a0b0e8e 0x4d2069c0e71422 0x28040b4819b965a 0x282c04381f901a6))) (q (q (w 0x72c01240d3801e 0x40c0b48a010b12 0x7e43e880d3130a 0x282c07380870ea6) (w 0x2eea069c779001e 0x23b41e184d910ce 0x39143aa8db30a56 0x6e4286848d012e)) (q (w 0x28443a38087098e 0x3c50581a701ce 0x3b0c4b1800713fa 0x246a04bc0d3141e) (w 0x69e4678ee50156 0x2b6c06f8db51f6d 0x28146478373034e 0x3ec4d881d7130a)))))) (q (q (q (q (q (w 0x25c5008d5d0b76 0x34c507800713fa 0x28443a3800f1416 0x3e04384c701ce) (w 0x3c5068e251421 0x3bb470a89dc810f 0x4fc343838d1406 0x59436883550282)) (q (w 0x227c40a8ac111aa 0x12342d988a51136 0x6f40438a0b0c4a 0x75c1d0834f140a) (w 0x3bc0858b2d01f6 0xfc0d784371d46 0x269c4fc8a111606 0x2eac2b184fb09c6))) (q (q (w 0xe450084c702be 0xfe0078a0d00d6 0xfc3cc80390795 0x21e0078a0d00d6) (w 0x2cb4081812509b5 0x23d46d8830e812f 0x280c3a6874117ca 0x198432a8a0518f6)) (q (w 0x1ac3b1875d065a 0x1e640438097069e 0x158c500815f007e 0x2eac01c84fb1d2e) (w 0x7e40078a0d00d6 0x1e9c3ea400f898e 0x1ac3cc87790eb6 0xe2430d8af0807f)))) (q (q (q (w 0x385450140878e9a 0x13dc5c383c3010e 0x1d6c3ea8a0b098e 0x323c3cc806b0ef2) (w 0x33a2043c03f140a 0x38c50183a71152 0x2d440684d9120e 0x15fc2c285b90c9e)) (q (w 0xfc50280870ac6 0x1e642638a0b0faa 0xfe3ad806b0ef2 0x3c01f816f11d1) (w 0x21e088901e807f 0xfc506800f1fa1 0xca41a68b4a807f 0x1d8c3cf8e1d0536))) (q (q (w 0x2d600980e0812f 0x10626c80410a51 0x283a069c5491f45 0x33ac49540e1844a) (w 0x1cec11f40e39992 0x4963b98e1881cf 0x1d6c0a0c7ab061d 0x2d54043887b02bf)) (q (w 0x14dc4b184c70a56 0xfc50885871402 0x69e007893f0122 0x24fc0d3806b0121) (w 0xaac5e341a7801e 0x6f63b687b717fa 0x69c5d541d78f7e 0x7ae2a184a8834f))))) (q (q (q (q (w 0x3f444748b3d1419 0x318450041f9801e 0x27f4289850f141a 0x2844007893f03f2) (w 0x1d0c1e841f9807e 0x2752112c7630a6e 0x1bb211fc8a91582 0x3b9212ac61b04da)) (q (w 0x314c4d2426d8c62 0x1174223426f9f6e 0xcbc13f901284ef 0xd1214dc24904ff) (w 0x1d2c46680e705ae 0x2af44728ac10e76 0x6e474842cd91c6 0x130c6d181ac85af))) (q (q (w 0x179466384ef0756 0x22a444188b71c5a 0x15ac3a689071212 0x366c1e485d50e82) (w 0xeac01043198c3e 0x38b402884c3035a 0x34346638d9109de 0x15ac1e483190c3e)) (q (w 0x218c44189071152 0x862ea8909116e 0x36ea0d6c74111bd 0x2af427784ed0e4a) (w 0x1544698431996fe 0x107c29e41d383a6 0xf6c4f743298a82 0xcbe2688ba28657)))) (q (q (q (w 0x8a40ee82ab0621 0x1ce419a8b4e83bb 0xcde17085d70996 0xa2c1a2c1010605) (w 0x8a413482090be6 0xcdc00c82e10bae 0xa2c18143379886 0x5a145c2090be6)) (q (w 0x1ce42648b650542 0x18341f283110672 0x1b2c741826905c2 0xa863648b990bae) (w 0xce62fa8c15073d 0x19042838009122d 0x1bd43ac888b16d6 0x1b1c0968da70d36))) (q (q (w 0x2254509887510fa 0x8ac19c820d0746 0xb8419b82a10c26 0x369c2f88b990bae) (w 0xa84309822b0672 0x265cc83370bae 0x8ac1d0820d0671 0xcdc2eb86110c1e)) (q (w 0x23444842a19732 0xd6e19c820d069b 0x82414584d50be9 0x31cc3d68ac70e72) (w 0x8ac30981dd0622 0xcdc17085d706b6 0x104a0eec2a11732 0xed41d085f10dee)))))))) (q (q (q (q (q (w 0x774004832b0772 0xcdc2eb8b990542 0x1bd43ac89be8013 0x33642f8860f1146) (w 0x8346d388750742 0xcdc19c835b0406 0x7765cc85d70012 0x240ee83e313dd)) (q (w 0x182c62140098bae 0x33c433c41dd8012 0x2d3c56c833504d2 0x4040ee8b9905c2) (w 0x1e520eec5d7183a 0x12fc4aa42098ab2 0x87c670834c8517 0x774004864305c2))) (q (q (w 0x7760d4895a8013 0xb8456c8a2b1fad 0x3f4087834c8543 0xcd65638eb68657) (w 0x10aa19bcb650be1 0x2ada19cc0fb0216 0xc3c128835b85ce 0x194c422808f1e3e)) (q (w 0xe16080884686eb 0xdd21cccbd72051 0xa7c3ee43758446 0x31a21d7c7771ce2) (w 0x6f21e2cb4d0cfa 0x10f465443d18f82 0x2394560843f119a 0x1d1c3aa88ed10ce)))) (q (q (q (w 0x15344b343e58e76 0x153c81f43e78a86 0xb679d802c8807 0x1c8a123c2ab048d) (w 0x44c04342ab83ce 0xe160868384810f 0x36fa131c65f04c5 0x1d0c2cf44098f7e)) (q (w 0x107e3df86a28823 0xa9a219c7511a91 0x18bc13e42a78f7a 0x10e639e863684fb) (w 0xa5a05dc2630175 0x1d4413b42638c4a 0x37e3a680de84ef 0x2c1214bcd350541))) (q (q (w 0x1d3c5de42a18ea2 0x10ee21d87fa887f 0x1ffa220c1131929 0x18c480b44458a02) (w 0x25e6ce8096888f 0x40da171c67505c5 0x2aba224c7c70ee6 0x2e645634453958e)) (q (w 0x1176008834c88b7 0x2e32231c25719d9 0x1d8c614449d8f8e 0x2b6c1f780c0893f) (w 0x23d415a82bb00aa 0x22cc489840d00ab 0x335c5a88a411af6 0x1d3435a810d1ed2))))) (q (q (q (q (w 0x29141178ef11486 0x29343b187cf1492 0x27f46308a4f0f96 0x331215ac75b170e) (w 0x3fc76b44a18f9a 0x281418e894c8953 0x5452a893b1d86 0x2a1a257c7cb150e)) (q (w 0x12d652a80151ca2 0x16146848ee302ed 0x155c5ff8bab16aa 0x5de25a87cb0a8a) (w 0x12de25a82c717fd 0x12dc1b083171409 0x25321b0c177150e 0x342462481d10646))) (q (q (w 0x12d42ab854506c2 0x5de2578177150e 0xd86230845f1fcd 0x2dd422fcd2b04d1) (w 0xb9c22f44af9ebe 0xb9c257445f8e6a 0x70c0a844af8616 0xef402244b58b2a)) (q (w 0x4642bb8446896f 0x233c48580b7033e 0x22ec5bf88b910ce 0x255c5538f8f0d6a) (w 0x28d454a83e90e56 0x29341e48a7d0b4e 0x12f61f489568233 0x2a2454f81190a12)))) (q (q (w 0x194432e8663149a 0x27d43ae86190cce 0x61c3ce411994be 0x242c08d844707de) (w 0x364445d88b9110e 0x1d74135865d14fa 0x67c65685770e3a 0xf2431288e1119e)) (w 0x1d444eb8a35152a 0x1cac55386b514be 0x8dcef11512 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572010483016966175),(1,37886649023120343084883426583972839453),(2,628946386297930153534623686821),(3,139101711269940),(4,15504023733),(5,1769950938648330244),(7,118209580834868),(8,119860593524869),(10,16979533911),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1376296),(16,521333690152874486443726084411374659248194),(18,9445746397713320378420),(19,2576175539736011340464121482543136),(20,548888),(21,8043748802220925706402),(22,1117015866312695895),(24,126034243265919892595023877),(28,1121520014354227252),(30,1031448572972048548),(31,118209580621876),(32,5071152112789361013403091452731526),(38,38387564200851427920691238),(39,247607956756593339174915981316),(41,108203214755541699262603271),(42,63307059457464287693702627509697576999),(45,140199276650658),(52,1393938149488581124016393548439294813835427865),(53,136901278269492),(56,5645370294068777811984),(57,62870046294220767264604295),(64,8892344073304956895284),(67,86321663098932),(69,110511455936657),(70,80273342496881),(72,136351521865753),(73,107598678099293235598630948),(74,9445881515600565166270),(75,63473212974270073294717581424648011837),(76,38388007003775089955758153),(77,8117450196925481910300),(85,123707138908281),(86,136351522816052),(87,389300641935232441916208542080267184160785),(90,810733705035423879),(91,812120101569158100485778120709),(92,631425893485965129096285642909),(93,76473118411317472434397337),(96,32038674249289998237229062),(97,37388797204987217361324075533915185204),(98,2535588436701306430498064354770969),(99,130857454854310),(100,812125239614567427350892953668),(101,9335083936124767641736),(102,136351522684980),(104,62871559021819200252182580),(105,8080394567646874599564),(107,62870636662092569238446220),(109,1121520014354006068),(110,1376309),(111,124826276857169123924820030),(112,931007078510614555330664398900),(113,115465624213973144286584926),(114,129660504112334830194294803),(115,14020097521899533074492),(116,8338914727846705537171),(120,9298059812248247607377),(121,13577884560991651110985),(122,1033125766064871882756),(129,6641544022997957247004),(130,139100368904345),(140,76171514127697917587554327),(141,41875732717105577767728450824183554070),(142,103366958029716727928135687),(145,14757530380152145592326),(146,77380661375804228358594766),(148,69219268278163374649655449),(149,309521584181328974942577557572),(150,17047003262),(158,140204713058509),(160,141304358756518),(162,1139536063473451095),(163,14093884489946423287870),(164,1148557009375387855),(165,990907377010507804),(167,127006345150599),(168,8191340761509778415773),(170,631418336223663823746438602804),(173,39881687938962269401209586782764736658),(175,140204444475558),(176,130857387729065),(179,125909182554260),(180,445696197539220885902113275933),(181,14056991010046415265854),(182,837758051981418645),(183,16712081577),(185,309519165997544756919495245870),(186,1008926177124515936),(187,1139537164662710374),(189,56826191963905616159858828),(190,623988277361513036796581281932),(194,314474553264218049226603929629),(196,14765301893),(198,1139543212245655721),(200,2535588431865492539137347690135584),(203,810714459890458676),(205,84121766756380),(206,8191286718314249969809),(207,38387564200847579227545673),(209,1062975421308903557),(211,118209580343348),(214,14020088505353087230043),(222,9445881522747390787746),(226,123705595469960),(230,1153060607929073883),(233,1153045213155139729),(235,9408979020803647176866),(238,711654505246326809),(239,614090803816416130059610947782),(240,115458989695109),(241,139103322169492),(242,1153061707239112827),(245,1013431426019131444),(246,2576165636216287407283723330846807),(249,77681749056007523851034782),(252,118209580310580),(258,14647043593583743614985),(260,1139548160517578940),(263,810742502202318980),(264,1026915284316102788),(265,1026919682631049348),(267,8523409190178344132761),(268,1324083581899038726),(270,1159778962943774404862602389654696777102917657),(271,125906229543045),(274,314474552489441284032781615133),(275,113643639274794003492175945),(278,1035923583082487942),(280,314474553264290111771061764137),(283,1144052860529279200),(284,69521536604025633131798580),(285,309519165776233357734404456468),(286,279807395833728110513388732462),(287,126035128867289459990233148),(289,38387564200849228427763744),(290,14429757573),(291,1080995317175402687),(294,136350717116441),(298,287236245327382478658267021360),(300,1843241),(302,1153060607593316540),(303,1376281),(304,1144050656941908088),(305,124826276857168573095288894),(306,136349643374633),(307,108203214755541699262930991),(308,102266259734690),(310,13577312605488040976401),(311,38387564200851427920756767),(312,107598678058756990325727277),(313,9150292209824074612856),(314,37783101291044111924101137),(315,886468435123296014099766976591),(316,16711983329),(317,103367843595034403728408646),(318,13872496543863264813144),(319,105016045478050),(324,8191345248066774179987),(325,136350717378584),(328,13577312602188096593959),(329,14899929235),(330,106389641527148872808988745),(331,1482900),(333,57733181517058012800630920),(334,9187559539077065277608),(336,2231322579063421640011813977997385),(338,113260906135695),(339,1148557009911980194),(341,896314743211597958),(344,76170738896019683243917379),(346,9187491968584946090036),(347,2556313320331648140935690697146124364625212853950379048997),(350,8191336271656999526562),(351,139654620700759),(355,1153060606586691772),(358,2311098319727557086787527472630371505018589507676839198764),(363,37783433390982036238041117),(364,17114603735),(369,1711466822836895851),(373,1139534964633067667),(376,792726454156722311),(380,106390084249003342497947680),(381,8855337974270226407476),(382,85771571437601),(387,1144052860529205472),(396,68627358603005040672876071147077681192),(404,1567320846489067548),(405,1080963426908545158),(406,16712081639),(407,1017935026518900883),(408,1022576859644949537476464681022),(410,1148520720860758178),(411,8707908163813708087502),(412,932334193576419462),(413,77075699505508196780597405),(415,1720493266296627310),(416,2576175536713622981926657091674158),(418,846776247694688403),(421,14765432979),(422,131951194325124),(426,14020088508101261893661),(427,851279847053607069),(428,124826276812124330484375583),(429,105015374389413),(430,309519165702405850142901403680),(432,14093884498194371059791),(433,900803494868099159),(435,15101288663),(436,8486285992611741434009),(439,16980582641),(442,1040442026183901337),(443,105014904504479),(445,1148522919883980959),(449,14698602655),(450,99515802632216),(452,13245334270803194994789),(454,279808000370424893023302664236),(458,7785431311701242953865),(460,99516675252377),(461,8412620620654405951636),(462,9335079445721226248392),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,262470492037476336092465086468),(471,348491517758041819261993512970501280333986),(473,9335097462319832735945),(476,8560320698774204096645),(480,1026932878649892996),(482,7933027803181455057043),(483,59489605733910268203474826212166672452),(485,1144051210657726589),(488,9408979012007554154658),(494,1144037465621373086),(495,14430027942),(496,8523413689380193239175),(498,314474553374930035568724746310),(499,1117016417478754424),(500,136904298406012),(501,1035945575865442438),(503,1720444884563640379),(510,812120101089511231571163136008),(512,115462211051653),(513,139103053660256),(516,1148557009375166637),(517,5172611200715243820158969279488052),(518,4686036006804967432262),(520,1711436585125765173),(527,9408979020802640289954),(528,15053020595190753755202),(530,923326993851793540),(532,10738704537),(533,932334193106534532),(535,8302034753246343667857),(536,986377388634980484),(537,108203030288100962368938063),(538,123709890871459),(540,13872496543862459400233),(541,307041169708493862060008423452),(543,38387896174683062895108121),(544,564567156213756615689453699229),(546,257522661590274381332865138719),(548,1148550411634614491),(551,12986944728738332016657),(553,9445881516150320627874),(557,17114325164),(558,8855419053362740609158),(559,8892362066260640735394),(561,138551150108828),(562,562209947727087625842204203496954823041094),(563,13577312602189103489072),(564,19275996696640531701773550594036367368),(565,124826276857160326758129737),(573,520008285837809994842003416201910221987902),(574,7261949422343466637973225424478281),(586,831929559901757939104627621921),(590,9408924968811085684889),(591,14020097521898996146268),(592,1139543212715417788),(596,14765236371),(599,1085493417029738658),(602,9408825870374541697177),(603,7563903741933061734533),(604,86871082541081),(606,1135044010395533336),(607,1376377),(614,140202431144134),(626,7896021699202881994838),(629,1121506820213866536),(632,2535581005434293308912123336982557),(633,279805582297411222430007156758),(634,1148536116574019782),(651,1049454175321366676),(652,120960373203097),(653,14094060139679618678871),(659,1017936126030790834),(666,65894242622850079749456006),(669,262472305979671133941301526556),(671,1728702),(674,1153060607929049303),(681,9335169517714511872120),(687,9445872513899338244253),(691,106390158035981287140098077),(695,67797767502730360792979215978949263392),(705,139648178307125),(720,1008928926440464542),(722,75262310753553959351255153),(726,9445818456959310045329),(733,139103322128532),(734,14430126151),(743,140202430685341),(748,9445818464107209556049),(750,114853413662641073013882917),(753,121509860581509),(755,933445177517486532621052477519),(756,107599010140684363212816420),(757,103366958029716727928528918),(758,1013428127752904905),(759,1153054010859167904),(766,2535603292888472296343975930495036),(771,2576168112700238546999185020272672),(784,2576175541247943486331990578020440),(796,1121523312888447028),(798,1117018059497611305),(807,14093884498193834369118),(824,13154820243),(825,1143998427991883804),(831,126035017979635242799374362),(832,9408924975959052632223),(833,14020088513050675290157),(836,1121506820214276148),(841,314474553264204520835401515040),(844,103915929854108),(854,1080994217999302828),(855,1135039063399170220),(856,77078319244940828349309135),(866,13503584177088541343790),(872,1711436585126035516),(874,8486403092796035375156),(875,108203214782563847118823462),(876,120410617389204),(877,139649856356510),(878,1144045712428351662),(881,119687567288493311217205314),(882,262463237744553761983627837444),(884,1008875592206417950),(889,812122821726039217393512292420),(895,9298167931629485654164),(898,10883889788148015767558),(900,6641516992599805034512),(909,123708212748441),(910,94569342714015),(917,140204443664480),(918,8449622215535994978509),(927,13758783636),(943,13245334269153927553118),(954,1148555905836744852),(960,815249399357612093),(962,11342651525),(963,572010482547023901),(964,1044949476249731207),(968,77078356174455570609537186),(971,15571148975),(977,9408965508355497230498),(979,16711999713),(980,1148557009375518910),(1007,124826092160020613624643610),(1008,1787965337157812228),(1009,67101803230257777208451229),(1011,120959769190533),(1012,1842008532686258180),(1013,572025878662783007),(1014,37783470270965980770877486),(1015,15385147574505182036028),(1016,111225344855152483302244369),(1017,3547445),(1018,118208238657671),(1019,12148088965),(1020,86321931657268),(1022,14352044320389790793794),(1024,4685981958111478079561),(1026,500914421643819640010504582637496452988972),(1027,125906229338245),(1028,8892371092703093792930),(1030,69219305189670870863740980),(1031,933444573054567718107344601165),(1032,3416349),(1033,11946500231),(1034,3547421),(1035,68626588210679798502944110982831063062),(1036,1819524075560099884),(1037,3547423),(1040,3252519),(1042,3350823),(1044,14499618272979467206722),(1045,7748766872050815147554488925601854),(1046,103367843513966311968006217),(1047,1842030525603495980),(1048,14794766178158820032578),(1049,14093884498193834369086),(1050,137454121795765),(1052,3416373),(1053,38388006967746293205024816),(1054,7261672152490086369828817087422516),(1055,140199679279263),(1056,14942340130748496445506),(1057,60755163952632667999076404),(1058,8560329674634894262425),(1065,3547457),(1066,886432171443952325678225743910),(1068,3219781),(1069,1139528365549494324),(1070,8265145769249180598430),(1073,3449161),(1074,3481929),(1075,3514697),(1076,616566985794377865346520776836),(1077,3318097),(1078,3318109),(1079,14610298737421724516418),(1080,2535605767862373051751216791896108),(1081,1135030266232430748),(1084,6653432566578965880628686281580614),(1085,118211594215559),(1086,900800198816596040),(1087,279805582297442758076450619465),(1089,3449175),(1090,279805582297442755326731616278),(1091,3514711),(1093,1134987379439861884),(1095,108203399286036679835312166),(1098,963850593599782998),(1104,3514721),(1105,684627416702812184),(1108,3416421),(1109,3449189),(1110,3481957),(1115,3449191),(1120,1008886589873487968),(1124,810728206269186100),(1126,14020097521899533074524),(1130,3481969),(1131,126458267238534),(1134,16711999689),(1140,12080971928),(1144,38388006967746293205008422),(1145,1153060609002791112),(1147,1720444885033213983),(1148,36574286151890077655572502),(1153,3137905),(1161,38388006967746293205008432),(1167,1085493419378811016),(1176,1022569908321500267456127115302),(1180,1148550411231920335),(1182,8486258962214796730392),(1185,13577312604388730732561),(1192,810745797917704222),(1198,17114521807),(1203,1117012568181407864),(1210,9408852910117267865652),(1215,12148048025),(1217,125908847050953),(1219,1013402835562471559),(1220,711649014467035166),(1226,8376949634513990147840428676407369),(1233,14765670533),(1234,13208440776058035019846),(1236,13577366650332836864017),(1237,14020088513050473963580),(1238,126458267238547),(1239,1148541615004549255),(1240,15101255839),(1242,118207298977924),(1244,32702415033070910310111986987623380248706257633324),(1246,14020097521897922011165),(1249,170160459558577920886221019661819735228484),(1250,111225787599531549473415216),(1251,116010624778388),(1252,9408879932263244177504),(1253,1711436585663037499),(1254,9408979020254294057170),(1260,5111763974927156791759565879345288),(1265,761195758737367173),(1266,124826276857169123925016663),(1268,16712081637),(1269,8560226109437932413063),(1270,1035946125889699974),(1277,1153061709319733421),(1284,1720513054888607838),(1295,12148048029),(1296,1026919682966593668),(1297,108203214796074095909396553),(1300,109963310866579),(1301,140199679328418),(1303,7305671852796144656519),(1307,1032478869355459468289835941907),(1351,626467786025566774630070681732),(1364,103366958043230825345597513),(1365,103366958043227526810714191),(1366,76473782579684608089497653),(1368,99517413433477),(1369,1556661),(1370,14093884498194169839678),(1373,287236245327382478658266857508),(1374,3383639),(1376,3416445),(1377,3121505),(1379,140200551743650),(1383,8892344063958369771673),(1384,8302039248048467902494),(1385,16846127252),(1386,1153060608667254932),(1388,99517749108884),(1389,3383679),(1390,3137917),(1391,38388006981251043833643039),(1392,123709488226505),(1393,115462211281029),(1394,138002199650437),(1395,3121521),(1397,65893467737977604552229006),(1398,1148557009912430812),(1399,123705729687688),(1400,108203214782563847118823494),(1401,3137913),(1403,34156213156237184156237841),(1404,1148557009912299708),(1405,2393564522011669832017055712854048),(1406,9445872513895646904477),(1408,17114521759),(1411,17114120351),(1413,17114218655),(1414,8596867351469420511256),(1415,8707894651363880632489),(1417,240188780625111996147993804832),(1421,7933005284632488460420),(1422,120960373596361),(1423,1116972980796063751),(1424,1139514621721690274),(1425,314470925933343354736590716945),(1427,8486529217774857560160),(1428,16711983305),(1429,140754200436937),(1430,84122639171612),(1434,8486515702034146590857),(1436,140199880655010),(1437,3023207),(1438,16711753897),(1439,1116976830227611700),(1442,13171484234767120597040),(1444,15200554017583478210592),(1445,262470492037476332793191841836),(1446,11946762375),(1447,12617949331),(1449,77076068471913219095765140),(1450,14765711508),(1452,12752068743),(1454,140754468380829),(1455,11990861078954968186946),(1458,125908712800453),(1459,12617949332),(1461,1116972980930379896),(1462,112713432014995),(1471,3383655),(1473,1728678),(1474,9335052421375286984858),(1475,1843368),(1476,9445872500154973159629),(1477,140204712927420),(1481,77077876482516023896047752),(1482,77380144848943668400619695),(1484,163),(1486,136904701436071),(1487,87421443252360),(1488,14093884498193632993367),(1490,112713432014996),(1491,86871619936289),(1492,14020520860264573075516),(1493,1818839),(1494,2576175541550174941234547688718396),(1496,106389641527148872540086289),(1497,137454121795771),(1499,1044961022799585444),(1500,981897982155882520),(1504,87421443252359),(1505,2109610786955935926285395525107720),(1506,2109610787560398836092710112460808),(1507,1153061709319880926),(1508,815249400767201437),(1509,76171182140357687318487176),(1512,139103322128580),(1514,2535603292888472287334577115463712),(1515,17114243231),(1516,63145550647122476797166260155119534116),(1517,12148048020),(1521,10268860552),(1522,14020097521899197399100),(1523,2535588435190149223542019976560672),(1524,106389641527147772021833753),(1526,9445818464106941382829),(1528,1153061709319880894),(1529,14020088513050675388461),(1530,12987016787982040104977),(1531,8855464086055177527368),(1532,8486403092793753395252),(1533,12617949348),(1535,139103322169540),(1536,812122821762973238486863757380),(1537,9150490359409638965264),(1538,2292179711696774792755625400336416),(1541,103366241173637),(1542,9445881522748464136354),(1544,1044931881915850887),(1545,12080971801),(1547,1148555359906676895),(1548,240188780625143531241661005846),(1549,74960817064825511073480744),(1550,16779067539),(1551,10671595667),(1553,117659019165749),(1555,87421711753364),(1557,14020088513050473570349),(1559,11806425148020893155345),(1560,9298019300196190748820),(1562,366468034729768109081692176401),(1563,14430011540),(1566,1148557009375502556),(1567,108203214782563847118676038),(1569,1482918),(1570,14429888645),(1571,125908511432852),(1573,14093884496544566927454),(1574,2150128559605231334346751075393563),(1576,38388007003775639510253630),(1577,3137895),(1578,136905372795105),(1580,139650795937950),(1581,1044962122512515238),(1582,9445818456959444811977),(1583,66497856833787026402869393),(1584,17114800353),(1585,309519165813126866775161995317),(1586,13171538285660035973180),(1588,14430027923),(1589,1761478),(1592,13356122247),(1594,1013429776953188487),(1595,943345977527269471525785878569),(1596,314470321470415540720478142508),(1597,1035941177416278183),(1598,896315842521899142),(1602,815237302916988956),(1607,8855473082259450224692),(1611,886400735277397600362400391177),(1612,886403456061535570322036416582),(1613,13577312604388730732585),(1614,99517749035161),(1615,9335183030162929844424),(1617,703177750965524787600768081940),(1618,9445818456958974943392),(1619,905311496569036933),(1621,1008890439170834528),(1623,1049465721200459954),(1624,10738671749),(1626,13154549853),(1627,16711999717),(1628,103366241173657),(1630,127006345150639),(1631,99517144924293),(1633,936859236700323909),(1635,103366958029716727928602697),(1636,14093884491596093440062),(1637,8855401035659521876039),(1639,115461875736729),(1640,2535603292889062655211326757535792),(1641,314470925933311828438882189343),(1642,3023169),(1644,118210654806169),(1646,3166850113202627131669033295454382120826470417),(1648,15503605895),(1650,1720444884831887391),(1651,1359935),(1657,85772108308513),(1658,1482927),(1665,11806488197315359408159),(1666,11946737727),(1668,1035947774888738918),(1669,8892344063958235553945),(1670,13208332683068834390054),(1671,981897982156111924),(1675,14093884496544566927422),(1676,1026920232118329476),(1677,38388006850629059836379167),(1680,98966516506685),(1681,950352440980553860),(1683,9445818456959444811983),(1684,139104932995241),(1686,125356406153333),(1687,633901773896658357116427010258),(1689,8412616116501197168692),(1691,9408924972107674493094),(1692,2454463750954141690464541191045137),(1693,21104030009139818081447655068085469228),(1694,14765711493),(1696,76473782579620835676889141),(1697,513182366088748094714532029421150827782214),(1699,126035128867289459990429732),(1704,14765670469),(1705,123314603042287727034376258),(1708,77078171589914098054824056),(1709,77380587498728999716487330),(1710,139103322169477),(1711,14899929254),(1713,7674777890300112208007),(1714,120960708944029),(1715,12618036865012607426579),(1716,1148536116574019785),(1717,139102315454665),(1718,120960373399685),(1719,9150589481488032718968),(1721,136905372737705),(1723,14765711556),(1725,14020097521898996146236),(1727,118211393142943),(1728,1711436585662906427),(1729,14020088509750529450013),(1730,1013420428419653785),(1736,13208364209366677250121),(1737,120959769223301),(1738,140754602934431),(1740,107598678076773038438522948),(1746,812120101089506725772310945817),(1747,108312969494662),(1749,631425591586668718407550746814),(1750,15503909065),(1751,122060220211335),(1755,77380661434356521609183406),(1756,9298167939327006572692),(1760,1711436585126035509),(1761,72845418376549429549342860),(1762,1148557009375428796),(1764,2271899778577775274351287710793772),(1768,118211594494087),(1769,2535581005434293326934769056317472),(1770,9150553446643297149048),(1773,1139547059999326328),(1775,9150670547930928717944),(1777,1026936177184374916),(1778,136354877857879),(1779,108202919607636519910301769),(1780,107598678058758090038738980),(1782,106389936675054052161806368),(1783,725163654659670032),(1787,140204444623080),(1788,111225787599528250737033264),(1792,1153061708312854651),(1793,127008023134343),(1795,13614134027244725207072),(1796,2292179711696774801765023678332960),(1797,118210990350469),(1799,15436906723),(1802,16711983273),(1803,792726454291046533),(1805,106389051217824415410806801),(1806,14093884498194169970782),(1807,66498484090639526938181777),(1810,17114800369),(1811,127005539819679),(1812,104465551401095),(1814,107599010100150317097787465),(1815,1067478469435760772),(1818,815249400700018821),(1820,123709152665801),(1822,139104932995273),(1824,1711436586065690677),(1826,2454463750953809599533818548191264),(1827,125908175888532),(1830,113643491687329514750935113),(1831,2576175539736601708340871393149008),(1832,16980582625),(1833,940945655644529074519124279397),(1836,9335178533710866424028),(1838,2039913),(1842,2292184663456931934276724996833312),(1844,14056855885013754445856),(1846,1458215),(1847,97866803740807),(1850,108312164204677),(1851,131957436235919),(1852,10268868641),(1853,90719978160261),(1854,8412530547011919970436),(1858,12986944725439730024479),(1861,140204444623077),(1863,110512261243028),(1866,5645374791625588056116),(1867,14430126287),(1868,140204444623049),(1869,76170591758966841065111705),(1870,139102650605716),(1871,761196308224704657),(1872,761195758468890769),(1873,14094540948),(1874,1148544913002610895),(1875,140202162667727),(1876,12986944727638820331537),(1877,1324083581899038729),(1878,2292169806060655839924442538180616),(1879,1044928033289609351),(1882,65894242622850078675615876),(1886,139102650998985),(1887,106389641527148872540037137),(1888,139102315061401),(1889,139102650605721),(1890,12138502600934768312408),(1891,17114833145),(1892,1153060607593439420),(1893,8560329692229227577479),(1894,42540468476323464228437028212485521542),(1895,9445746397715199426717),(1896,125908846977172),(1897,968373436022988947),(1898,1026935627428962436),(1900,125907571515539),(1902,8117513257767505510534),(1903,9408852908469007302810),(1906,13577312605488242302993),(1908,14899962071),(1909,1144031963700273247),(1912,16711999657),(1913,140204713017569),(1915,120960708747417),(1916,72845344589573134576918664),(1917,14020088513050675216429),(1920,9150634525732254580777),(1921,64987400661665223802036359),(1922,111527760786504077349265446),(1923,12986944727638820446239),(1925,120960708944025),(1926,125908847091913),(1927,10268770437),(1928,13490135173),(1930,1360019),(1931,1004407730935636104),(1933,70126147096801536703266948),(1934,8892375602350102446216),(1935,15503605929),(1938,2576128491667288936085707345477676),(1941,110511657263239),(1942,125906699329705),(1943,13221699717),(1944,14429528199),(1946,7261830582517546880699940540317702),(1949,1008916275814670423),(1950,108207678930658481849278534),(1953,6678405983748827086872),(1954,810746348211044404),(1955,8486204919017993150497),(1957,15503532179),(1958,15503630505),(1959,13577375657532561621039),(1960,7047471485557815869588),(1965,9372026980363983642793),(1966,70126184003803232857030790),(1967,1859774),(1971,123705729687700),(1972,123705595469972),(1973,77380661434362018496241826),(1979,9150346253019401756792),(1980,9408956492908697215096),(1983,309519165702405850142901272593),(1986,170160459558577920281647469926857583411268),(1987,9408979020801432109213),(1988,9408956494009484279928),(1989,1121528257067221088),(1993,77077839584549018143350918),(1994,1148557009375469775),(1997,896314193254432900),(1998,14093884491596093382687),(2004,13245334264205454065726),(2006,1144046262251462825),(2007,111225344864159682556985361),(2008,837766848812695697),(2010,13577312604388730871825),(2013,1153061709319626942),(2014,16040575151),(2015,851279296895164548),(2017,9150666049822886010953),(2018,9150490368207477612664),(2019,11275280437),(2021,124826276857169123925016614),(2022,74962108724252676436459620),(2024,12080840825),(2025,139104395993248),(2026,9372085527155850346583),(2027,17047134356),(2028,1008892084880678937),(2033,860291444757594268),(2034,707149264069992584),(2038,8486529193585601749044),(2039,8855473082259047522356),(2044,65894058146376852752597022),(2047,124809201172684),(2048,67797767473017683897890856354648948765),(2049,16979828883),(2054,8117414157133615865989),(2061,5756068777312087449624),(2066,500914421684384458613345004665379018375214),(2067,6641516999201841528884),(2069,9372026958370261155984),(2070,16711999541),(2071,136354475016245),(2072,16980336836),(2076,1008889887535661109),(2081,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739443 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c0c3cb3d1499 0x27d42d38d73153e 0x14240c341198232 0x297c08c84bd13ea) (w 0x158c2de826e8233 0x131c4d8899d1756 0x35cc54f8c61154e 0x197453e8ef11512)) (q (w 0x4664fa81190eba 0x46208dc1d51d3d 0x150c4c1411984b2 0xba418541878992) (w 0x2a244008a4c888f 0x13460868296897b 0x4340f08035138d 0x3cac19c813883c3))) (q (q (w 0x27f474c8a0c89ab 0x10846a982f889d3 0xbe62b785690aca 0x552277c03f1421) (w 0x269c3aa8fd10252 0x1d2c0038a0f0e76 0x14dc0cd415593fe 0x27740478007141e)) (q (w 0x2c2c7888f44800f 0x3c1c4c2838116b2 0x1c0aa88ed1142 0x140c27185a713ba) (w 0x1276256849c82ab 0x3c4ff832102a9 0x27f424e8a0109d2 0x27f404784be893b)))) (q (q (q (w 0x19945c344e989d2 0x1a5413880e68a1b 0x27fa138cac11152 0x1d243aa4511801e) (w 0x350a28aca051fde 0x23b445085af1d2a 0x232c04c86c48a3f 0x9dc24684871082)) (q (w 0x130c6f382990a3e 0x281c55489310e4a 0x2dfc55e83c913f2 0x1d442838e4d11c6) (w 0x3a2c50642778e76 0xfb430f86d51406 0x339c62844878bf6 0x138c42d8a0f0a0e))) (q (q (w 0x1d241e48603042a 0xffa28fc6290e4a 0x231c414820507fa 0x3aaa102c6c5118a) (w 0x8c032800b103e 0x11841e383ff1b4a 0x27e4503851f040a 0xa6426284c30a0e)) (q (w 0x1d241e486030bfe 0x3b12032c6290e4a 0x216c507873b0e92 0x20c4091420589c6) (w 0x18a41f286bf19ca 0x130c39085070792 0x163c0124123898a 0x25d401243c78396))))) (q (q (q (q (w 0x16a1fec7c70bde 0x1c34383866f05a2 0x20342ff86850d66 0x1c8426087250efa) (w 0x269c2fd83c9198e 0xfb439d874b0f8e 0x118601c8a0d0a0e 0x147e383864d170d)) (q (w 0x1a943be8ac71c01 0x2814363851f0d0a 0x2b0455e8b7f08c2 0x141c07088e511c6) (w 0x16fc2b187c7134e 0x1d2c2c585811a1e 0x744690873b13fe 0x28342c3885b141e))) (q (q (w 0x2e1a230ca010072 0x147e4fe83b11a16 0x147c1f6840b08c1 0x161c2c0858b1a1e) (w 0x102e5008039141a 0x1ee40408bed075d 0x1f1c4d386c70892 0x1126274891e875f)) (q (w 0x281436a8fed090e 0xe45068619075e 0x34843b0877e875f 0x74429587b31582) (w 0xff449c86cd11ca 0x283c39d87c701c2 0x3865008039141a 0x1d94346838d1bcd)))) (q (q (q (w 0x11863bf86d10e3e 0x280c3698161097d 0x1b442308687140a 0x2b045bf83551b06) (w 0x141c3aa88e511c6 0x5863a5873b13f2 0x1a1c5019043170d 0xd564fe8a010da2)) (q (w 0x27f425f808f09a9 0x269c29581eb02c2 0x1f1c505800f13fe 0x280401c8a0d004a) (w 0xb1449c8a0a8073 0x38e476f83931a1e 0x96c5ac815706d6 0x3ec02d8d231192))) (q (q (w 0x261409a891b034a 0x3614047842f0fce 0x240442984bf1fa2 0x31720abc15d134e) (w 0x10145c941618f8e 0x2fc110806109b2 0x3ec12b8d231192 0x1f9c047813500b6)) (q (w 0x269c7e88d85085e 0xe9c1c68254880b 0x26ac34384d90ece 0x280c6918a0504d6) (w 0xdd402d85390a62 0xd5482182c501f6 0x23c24b891b026a 0x3f44202842f0fce)))))) (q (q (q (q (q (w 0x27e44d38157097e 0x1cec4fe86df0b4e 0x9562ea868882af 0x1cdc2808e8512a1) (w 0x228459684db13fe 0x23642958537034e 0x27f424686f119a2 0x1d6c3ea879904aa)) (q (w 0x1de431986df0e3e 0x280403586870e82 0x8bc47482c1170e 0x8ac81384dc84ab) (w 0x2c2c58384470e6e 0xe9c74289850702 0x22844ff85df0a02 0x234446c800f1152))) (q (q (w 0x1d04319848d0de2 0x23a41608a010d0e 0x2e1c3ad87d504aa 0x1b7c0358779045e) (w 0x330c6cc44058c72 0x23ec63b88ab0786 0x258c69085370da2 0x11fc48d87090116)) (q (w 0x1d0431986f10fe2 0x2e1c500806b0d0e 0x27fc3a883ed0582 0x281411788e9001e) (w 0x139c704408b880a 0x20bc1c8848b05f2 0xbe66c086d11696 0xbe429585370135)))) (q (q (q (w 0xe9c36b86030d72 0x6b421981f10466 0x2dfc45080931b32 0x233c46c88a91582) (w 0x27fc3a8808b11a2 0x18cc4fc8a07001e 0x280403586870e82 0x8bc47482c1170e)) (q (w 0xa742028a0504aa 0x8bc36f85db080a 0x26e1908a0c8117 0x3c49f408b8116) (w 0x12245a28e2c83e3 0x22c50142338d0e 0x138212aca0b0cb6 0x1034501429d877a))) (q (q (w 0x3bc432e8a0517f2 0x2e1c0358b3d0eba 0x35cc50540db81b6 0x13ba06dcb8701b6) (w 0x36c4ff875b0f8a 0x26144f1896281b7 0x6fc0d781b9127e 0x7c217cc0db1402)) (q (w 0x30120f8c9fd0a1e 0x12343438dd3071e 0x1d740b786191416 0x38545018b3d13fa) (w 0x69c03580db1402 0x2cf40f841a785f2 0x69e06d8a01034e 0x31a414984730789))))) (q (q (q (q (w 0x13e20f8cb4d1192 0xd343ea887b0282 0x1cdc174816f0eb6 0x36c035877903e2) (w 0x23a20a0cb3d034e 0x30da0a0c141001e 0x198412a41a78066 0x95618f84ea83e3)) (q (w 0x1cdc04383811c51 0x13642708963130a 0x87429585370ada 0x282c2ea848d00d2) (w 0x2fe43ea8a030c32 0x38543ae816f140a 0x9544fe8ef10eb6 0x27e41d3831f13ba))) (q (q (w 0x5044ff806b0ef2 0x1a606d8a01037e 0x2fe430c87411385 0x3bc43ae8a03140a) (w 0x27fc282806b1c2a 0x12341f680690282 0x49c47480db1402 0x2cf44fe40699416)) (q (w 0x5bc18f89dd00d2 0x7c43ae40699826 0x1c20f8c4eb010f 0x8416b8ce5165a) (w 0x1f0c50887630ad6 0x280c50287410eb6 0x1b43ae86550c96 0x24fc03589f9140e)))) (q (q (q (w 0x27f4280806300d2 0x28040a089ff03e2 0x5bc4ee407181b6 0xd3c278407180e2) (w 0x280c0cd82558372 0x1ac4ee875d0cba 0x14040318069127e 0x1c4505814113fe)) (q (w 0x7c44fe80db1402 0x258c5968fe48337 0x2f5438a8c968527 0x1ae435b87ed16fe) (w 0x16dc7328c051132 0xa4c0dc834f0a6e 0x32dc5028bf90ea2 0x1404031806b13f2))) (q (q (w 0x2804246814113fe 0x246c31f82c101b6 0x280c0f889fd00da 0x1c4505819b0116) (w 0x27f2038c069127e 0x21e4fe84eb010e 0x33940cdcc271309 0x1d8c1838a050042)) (q (w 0x1de44fc8a070f32 0x21c280896300d6 0x36c500814113fe 0x86034893f165a) (w 0x34342198291056d 0x22a45bf88d90bc2 0x218442f88670752 0x2fe42ea83ff08d2))))))) (q (q (q (q (q (q (w 0x1a1c4ee8ef1140a 0x1f0c505808b091a 0x28443ae875b0c32 0x27e45038b2d0042) (w 0xfb40388069127e 0x5044ff80870a02 0x1ac3a080db1402 0x3a140cd40219406)) (q (w 0x18941ff8865113e 0x14044b18071091a 0x2fe450280db1402 0x5044ff8021196e) (w 0x24fc596808707da 0x27a4505406980d2 0x2f0a010c02100d2 0x14dc0dc80711cba))) (q (q (w 0x27fc280806b0042 0x1a606d8a010282 0x9a038c7210fdd 0x1f0c5018a110e82) (w 0x27fc3ae875b0caa 0x14dc1a781b90282 0x36c500806b0042 0x28040a089ff0a02)) (q (w 0x2fe4034419b81b6 0x123412a8a03196e 0xfb4280819b1416 0x27fc06d8a0100d6) (w 0x8604380210282 0x1a62b284c315f5 0x242035c7411f09 0xf9416640878042)))) (q (q (q (w 0x40344648a2f0786 0x3d3c48d81c7183e 0x26a4295833d1a42 0x281c24f89ab0d0e) (w 0x11ac31d8a0113f2 0x2fcc47588d511c6 0x1d1c11388e51582 0x1d8c0108a0d0e76)) (q (w 0x36e007885a8123 0x146a04dc0210135 0x238c56d85110ad6 0x24fc3a3873b0eaa) (w 0x26c4ee8223010e 0x8450681971422 0x50406d8a0e8283 0x21c49f8021141a))) (q (q (w 0x20c70b813481b7 0xf7c36d83e31192 0x88c7a589a7042e 0x36c500809b13ba) (w 0x26120a0c087127e 0x3144501857b0122 0xdac2838a0b1eb6 0xdd418789fd1012)) (q (w 0x88c043893f134e 0x27fc06d809b13ba 0x28340a0885b141e 0x34ca048ca110042) (w 0x3c7c3cb82fb08be 0x2774048861906ea 0x269c043893f0136 0x2112048c021141a))))) (q (q (q (q (w 0x2cb204dc64903fe 0xe9c4d584df069e 0x14ac2f085e90e3e 0x23946a388a91582) (w 0x141c50787550d0e 0x28344ff885b0e96 0x1ec427f40db8042 0x232406d83e303be)) (q (w 0x282c04881ef03fa 0x280c1ba82fb13fa 0x28344d3809b1a5a 0x3ec412440db8042) (w 0x23544d4891b0112 0x141c507875511d6 0x3c4ff885b0e96 0x26c5018d2d01b6))) (q (q (w 0x28341ba89fd05f6 0xc3c4d3805b0042 0xb9c17487351706 0x2441868d371416) (w 0x845068fd10446 0x16c01080ac80b7 0x27fc1a7800280b7 0x84506885b141e)) (q (w 0x2463b687d88007 0x283401281cb1fa1 0x20f426c40258042 0x312c0f58909116e) (w 0x942b1858d15a2 0x283c3b189ff140a 0x216c3e88c8f1416 0x1e640108a0d007e)))) (q (q (q (w 0x2bcc28a40258306 0x283439d81971742 0x34204dcc8f0042 0x23544fe8e530186) (w 0x242c28384bf1582 0x15ec49f8c51120e 0x261419183731f3a 0x323c04d8a01004a)) (q (w 0x27fc5028a0b1fde 0xfc42d8a0f0ec6 0x84a012c021141a 0x3ec4648eaf000a) (w 0x3c443328acf2086 0x8450684bf1d1e 0x27f4002c4ad00b6 0x1e642858507127e))) (q (q (w 0x84506803f13fe 0x1b540028fd08137 0x28143a4809b0eaa 0x283c39d879900b6) (w 0x84506803f10b6 0x26e25784be800b 0x1c9403280530245 0x27e450388f9198e)) (q (w 0x2834283873b0e92 0x1b475540538042 0x21e41ff891b1a1a 0x72c2e5847f0966) (w 0x215c2958087127e 0x21043fe8be51046 0x14c2b185730682 0x1b545fc850707ca)))))) (q (q (q (q (q (w 0x1cec4fc8a0713fa 0x283c47b89850dbe 0x27fc0108a0d10b6 0x281435f86c1007e) (w 0x329c421405380b6 0x1964b181c30206 0x24c413d80510245 0x393447c88e3157a)) (q (w 0x1944fe86d517f2 0x1d2447b8985183e 0xc8c49f805b140a 0xb5c4b18a0713f2) (w 0x1d8c39d89ff0ad6 0xfc42d8a0f032e 0x1b52028c021141a 0x1d243aa84bf1d1e))) (q (q (w 0x216c507873b140a 0x1b60108a0d032e 0x238c56d80511c39 0x24fc16b8b2d00da) (w 0x1d240cb83230ad6 0x1cec4ff805b140a 0xfc42d8a0f0ec6 0x3f42028c021141a)) (q (w 0x28044b185510296 0x2b60108a0d00a2 0x2af441e8e3900a5 0x1364476886716fe) (w 0x14ac4ff88e315b6 0x1cec056834f17ca 0x280400288e51582 0x283c02d802500a2)))) (q (q (q (w 0x84506803f10b6 0x27f45fc80c880a7 0x172c23f84ad0472 0x13641d3805315a2) (w 0x14ac043893f0396 0x2614056834f17ca 0x2b0456d886711ee 0x1447288e311da)) (q (w 0x16c01280511402 0x216c507873b13fe 0x160108a0d007e 0x192003c321000d) (w 0x5a2012c963183e 0x845068a0b1fde 0x127404d8002807f 0x283c02d89a7007e))) (q (q (w 0x84506800f10b6 0x3a8425f40038702 0x27f40cb8ea91236 0x22840128021141a) (w 0xc596806d11da 0x3c0028a11130a 0x9da01fc05b127e 0x283c29589ff0b52)) (q (w 0x84506800f10b6 0xe9c2d483f680a3 0xfc29584df04ee 0x1b545fc88ed10ce) (w 0x2cb4012806d13fa 0x16c50289850006 0x27fc0cb80051422 0x2834007885b141e))))) (q (q (q (q (w 0x3a12001c93f0042 0x23b44508f0700a2 0x65c3a486291c9a 0x283442d8a0f0e76) (w 0x9600789ff0042 0x23b445080071e0d 0x1cec0cb87490eaa 0x84506885b141e)) (q (w 0x552003c00f13fe 0x944fe80070c56 0x24fc00789ff0006 0x16c5028021141a) (w 0x280419180051422 0xf42001c021141a 0x175409540078a9e 0x410c20a8a03074e))) (q (q (w 0x2b3c0478a0b0186 0x28143a483c317f2 0x1b42012c021141a 0x258c69083ad0a72) (w 0xe9c049871b005e 0x280c2ea812b0d0e 0x261482185790aea 0x281c1f68d850186)) (q (w 0x3f44502874913f2 0x282c5d589ff097e 0x14544728ac11152 0x1c507873b00b6) (w 0x1450880030ac6 0xbe0108a0d134e 0xfe01080ab1419 0x1c6c26c8d211751)))) (q (q (q (w 0x119c35c83a70fda 0xb1477283f70de2 0x235401789fd0922 0x23b44758ac110ce) (w 0x282c7f7851511ca 0x9439d8a0513f2 0x3f4425f8bab13fe 0x1c5078021141a)) (q (w 0x269c0028a110ac6 0xc01f891b00b6 0xe9c0b684e0805f 0x11fc04083f71dbe) (w 0x5842e4886713fa 0x1d540f5825b11da 0x3841fe8453078e 0x9401787c7075e))) (q (q (w 0x3f4425f8bab13fe 0x169c02d8a050e92 0x158c0038a0f0e76 0x269c0028a110006) (w 0x12fa017c021141a 0x5840f586b10cca 0x27f40108a0d0892 0x280c79e87b880a3)) (q (w 0x12fc1c9904306d6 0x214c5bf891b058a 0x23d40d085c703aa 0x34841aa80391202) (w 0x1d24295855112c6 0x27f42d38021141a 0x258c690815680a7 0x30c02985cb03a2)))))))) (q (q (q (q (q (q (q (w 0x27f40288a0b1fde 0x142c28384e7127e 0x283c01781f913fe 0x28344d38563000e) (w 0x284402d8a050042 0x26ba003c003000a 0x348446481571c72 0x3a3c0e28b2d01f6)) (q (w 0x280c04589dd011e 0x1450887e71306 0x3c42d8a0f0006 0x845068a0b13fa) (w 0x280c35989c4805f 0x12fc1b590430f72 0x214c46a82c50726 0x75448088fd1236))) (q (q (w 0xe41aa81a10b8e 0x15442c589631a42 0x30c017852b03d6 0x16c5028a0b1fde) (w 0xc2d380051422 0x2834007885b141e 0x142017c9fd0042 0x141c01783fd0816)) (q (w 0x283400789ff10b6 0x169c0028a110042 0x7e44ff40398006 0x283401c893f0a16) (w 0x8406640398042 0x169c20583fc80a7 0x2c03383fe80cb 0xc642e4881f08fe)))) (q (q (q (w 0x238c090811f03d6 0x393447c80e1040a 0xf1c02883af130a 0x1d244fc87c700ca) (w 0x169c0028a11140a 0x94190873b000e 0x283c01c89ff097e 0x2834029800f10b6)) (q (w 0xfc48d805b0042 0x216443c40058006 0x219c343868d103e 0x238c4768d390632) (w 0x145401782c50922 0x246c0028a0b1fde 0xc8425f803f004a 0x27fc42d8a0f0e76))) (q (q (w 0x1c01c8053001e 0x16c50287490006 0x348a001c021141a 0x132c4d389dd0f0a) (w 0x8450683210006 0xe0108a0d1fa2 0x14cc2d7843d0ef5 0x1e2168124800b)) (q (w 0x2e22007c6c70d01 0x288460840218f9a 0x165c6ac40259d5e 0xe6701834c805f) (w 0xd3201fcc991895 0x131c2dd8d5d01f6 0x14e2a6829c80a3 0x16e73e80f90699))))) (q (q (q (q (w 0xd32003c591000d 0x2eb2032c11101fe 0x1644774406d8ec6 0x21e1ea84128103) (w 0x28da045cab30005 0x15c20a409b85be 0x1d2452a40ab80be 0xd9c01540ad8e96)) (q (w 0x6241d140c398d2 0x255a064c4db0696 0x5452840cd89a2 0x36e00a8a5281a3) (w 0xa070c5331a75 0x16540a840ff862a 0x48e08c8a6e8207 0x2522092c315128d))) (q (q (w 0x3384046412b862a 0x506170810901f2 0xc1a0a5cb391fad 0x52a0a8c8dd028a) (w 0x338402d81091c6a 0x16e1708b9912a6 0x5120a5c37f1979 0xc7c02d414591ba)) (q (w 0x374001405b93e2 0x16e65b8ef100b6 0x55601c82e9195d 0xe4046822b1705) (w 0xc3c28e81f28073 0x3a5c0aa8b9d1346 0x1d6c3ae8bab09f6 0x133c0aa408d898e)))) (q (q (q (w 0x156400840398072 0xe426389a31d2e 0x166c3ea40398eba 0xe0c01c875b1756) (w 0xe602d87a7011a 0x41c046c1cf0265 0xc1c3c580c882af 0x33844bf8cb90eb6)) (q (w 0xb8418f89470282 0xc00f8b9902a2 0x58618f894a82a3 0x251449a850104a9) (w 0x1eea0b0c161063e 0xc24439885d0c12 0x1d747a887750312 0x25fc0868d190732))) (q (q (w 0x52c46e8bc902c2 0x7c5cc879105c2 0x58418f80cc82c3 0x5865cc8791003e) (w 0x326c29b8d4711a1 0x7bc1ab848d12d6 0x23745ed82ff147a 0x18cc34389470282)) (q (w 0x5845298a5f063e 0x7c0a887910296 0xe4816800305c2 0x1e9c7788b99196e) (w 0x2b045ec403980b6 0x16e34387411152 0x27240a0c31f1291 0x1de4183415193ce)))))) (q (q (q (q (q (w 0x514537415182a2 0x5520a2ca5102a2 0x514263875d188a 0xc18989e6828b) (w 0x1e9c65b8ef1028a 0x60201cc32d0072 0xc7c4ac414586ae 0x556172834482a3)) (q (w 0x58629687650bf9 0x1b620b4c55b1771 0x177402d416d8992 0x65e5608687047e) (w 0xa039c1c900e5 0x434001419b85fe 0x6f20e2c313021b 0x15c30a41c78f7a))) (q (q (w 0x125c63a853480af 0x4475a41df8946 0x4540c489c683d7 0x5c22e41f19ada) (w 0x44c00141f38036 0x7ae00b81ea83f3 0x8162a3855903e5 0x193c113cadd1af5)) (q (w 0x9de59e89448473 0x1fdc1708b4d10f9 0x244a07fc0ff1452 0x103472088f100aa) (w 0x2fdc3b186b50692 0x38541f48a491482 0x3fc4a282b51ae6 0x29145218a4f0e9a)))) (q (q (q (w 0x2cf4630822f0072 0x3fe1628d0280ab 0x9ee2ea861b18c5 0xaec34581f51575) (w 0xa761db8f5c8527 0x136a15ac55d1b25 0x1063b785470082 0x243c45e874d1055)) (q (w 0x1a1c3468878856f 0xb365b28d768577 0x165c27a8475178d 0xbe60838ba485bf) (w 0x67217dcc0b0005 0xf4c6bf419d8b3a 0xc1e1e98f0285ff 0x26a123c477048d))) (q (q (w 0x4fc3ef409b8ece 0x862538020865b 0xa034c52d00d1 0x64457d42e585ca) (w 0x44e08981448323 0x14a0a2c6a10941 0x81c00140538216 0x7ee0fd8002840f)) (q (w 0xa180c3010005 0xc0c00143419562 0xc1618280028607 0x45a0bdc17b0005) (w 0x43c001411785da 0x3f607e8002821f 0xa07cc0f90005 0x42400141018202))))) (q (q (q (q (w 0x45608a80028213 0xa100c2010005 0xbb41b242e185c2 0x80e1018002868b) (w 0xa106c20d0005 0xbb4107434b95ca 0x84e1768212841f 0xa1aac35f0005)) (q (w 0xd5c001435f97f6 0xd965ed800286af 0xa1bacbd70005 0x33640014391999e) (w 0xef656c8002875f 0xa1e2cc310005 0x2ce400143c79642 0xf4e67a800287a3))) (q (q (w 0xa1f4ccbf0005 0x2b8c00143f796ce 0x10165e4800287fb 0xa205cd650005) (w 0x3274001442f9da6 0xe6e1cd8002887b 0xa223c2ed1e35 0x3c2c00144499c16)) (q (w 0x117650f800288a7 0xa22fcedd0005 0x31f4001446196ba 0x11a6403800288cf) (w 0xa235c2ed0d31 0x310c0014105820a 0x11d67eb800288e7 0xa23bcf430005)))) (q (q (q (w 0xcec00144879e9a 0x122679680028677 0xa24bcb530005 0xbb4547449d990a) (w 0xee61dc8002893f 0x3f8a250cd5b0005 0xbb47ea44a385da 0x32e0658002895f)) (q (w 0xa220c4410005 0x98400141a38346 0x12fe3c0800284c3 0x21a2153c2a70005) (w 0xbb40be44d585da 0x137e2d2800282fb 0x3efa273c8350005 0x19c400144e985da))) (q (q (w 0x13be5a7800289d7 0xb8a004c0090005 0xa5c00142e385da 0xe661cc8002852f) (w 0xa1c2c3850005 0xbb405a432b8656 0x87e10f8002816b 0xa268c4d10005)) (q (w 0x78400144f1938e 0x13d64bf800283c3 0xa066c0cd0005 0x55400144e589ca) (w 0x326064800282ab 0xa012c2ed0049 0x44c00141f183e2 0x15242ad81f28007))))))) (q (q (q (q (q (q (w 0x1eec04887b88227 0x5c0088ff88123 0x14463a3862085db 0xcea28ac055170d) (w 0x56228dc35718be 0xb1434941598a46 0xf9c166451f86e6 0xeba166c4270846)) (q (w 0x16bc287895516ca 0x29b429b8185091a 0x22842138423059a 0x2b046bd8a7b121a) (w 0x223a166cab5120e 0x15ac7e543af8e32 0x1474225896687cf 0x14dc73489bc884f))) (q (q (w 0x148e2638d688a43 0x1ccc08584e90bed 0x1e52274c4d909c2 0x1cc45778c590946) (w 0x88c78f8f77061e 0x5742978a6d1e96 0x2c7c3f445258a56 0x50c17b81f71e96)) (q (w 0x212c3ef883902c6 0x1dac16e83931092 0x2104210823d1032 0xd1c3a28a311522) (w 0x1a14292868b0886 0x50e55286871546 0x58e38b872105ad 0x6406184c71639)))) (q (q (q (w 0xb7618a8954847b 0x131c6e88d3d1369 0x64061423d847a 0x7ca00cc23d0a9a) (w 0x15342a184c70bda 0x143420940c3847a 0x10d400883a1073e 0x30c2568ae1002e)) (q (w 0x8f42a1854d0032 0x3a5c1b38b648033 0x174a061c4c717fe 0x17e211ecca50aa6) (w 0xfda1b3c65f0406 0x30d449143f7821a 0xdac0b58e40886b 0x854186830f05c2))) (q (q (w 0x1ad43b183890dae 0x29820b5c6870e9a 0x394452f816b18c2 0xe452a80550c3e) (w 0x20ca02acd7314b6 0x1545c3416b844e 0x297413c8a5314ba 0x89e0e4813880ab)) (q (w 0x2e7a13cc4cb1bc5 0x2cf451e43898112 0x5bc52e444394ba 0x313417a816482df) (w 0xe244b5898d0372 0x248c35c86b702ae 0x17844d486eb03ea 0x23f440a88ab11aa))))) (q (q (q (q (w 0x1b441d4890111f6 0x175450b8a5718c6 0x1a1c1a487450c3e 0x294c0b78a5b091a) (w 0x15452884431c2a 0x59652e803914aa 0x25ac0ab81070869 0x5bc52d81650a6e)) (q (w 0x187c02a8a510692 0x29542218e1514a6 0x25aa0b2ca5d0072 0x2e0c1c98ec1068e) (w 0xf3410a80c104ce 0x2b6c4d286d707de 0x236c467885316fe 0x295c16281c11dca))) (q (q (w 0x187c2ea822f14a2 0x1ad4149874d0886 0x296c01c8a5514c2 0x3b1c70a8a530e8a) (w 0x29740b28a5f1a52 0x1e1c4c6416f80aa 0x248c0ab838912d6 0x298402a8a5102de)) (q (w 0x29740b28a5f1d8e 0xb845a684e480ab 0x13446118055052e 0x5963c686ae80ab) (w 0x1120b7c1071c8d 0x82e10585f7051a 0xc0a146d04301b9 0xa3410681a302ca)))) (q (q (q (w 0xce41d08ed10416 0x1ccc39b842307aa 0xe5420e8657082a 0x5961da8ed91732) (w 0xc320d1c10d0269 0x191c0b283eb0156 0x1cdc1da841d082a 0x3b645cc8395098e)) (q (w 0x59622585608157 0x7fc6ef844d0d5d 0xed401e8b3d161e 0x37405584c90e66) (w 0x8362368010807b 0x7aa01ecfc70079 0x2c3c20c844d08da 0x132439983b50cbe))) (q (q (w 0x2ac76c8b99072a 0x111c1d9820c851b 0x822106c7330832 0x7ac102844d09d2) (w 0x1e52104c4c90e5e 0x39bc1d1433989d2 0x381c37743898e6e 0x2a921d9c6b50ad6)) (q (w 0x82c1d983cd8f46 0x25e40db82c30712 0x29b454e8a87125e 0x131c7e3805513e6) (w 0x1574269852b0e66 0x3412105c72f0672 0x1ad41f38147042a 0x233c1e68adb0e6e)))))) (q (q (q (q (q (w 0x2a1c49782c30de2 0x1544f98a6d153a 0x82c34286a91f8e 0x824238849b08de) (w 0x186432d86570c8e 0x1cbc1da803d041a 0x77c23f8395098e 0x3b642648b990156)) (q (w 0x7ca01ec4d1051a 0x61c2a68c751ac6 0xd3403d8983076a 0x2ae01e84011db2) (w 0x3b2a0a3c49b1ac5 0x14740b241df8c8e 0xc1c27e8415040a 0x942104c07b07b2))) (q (q (w 0x17c25d8137019e 0x410c20c88730896 0x82403d865f0176 0x100476c834d0156) (w 0xed401e816f1306 0xf406e83908177 0xe8205dc0bb076a 0x33e20e841300f6)) (q (w 0xe9420c808f09a9 0x3b645cc83a116d6 0xf420083b50722 0x1d72104c0bb0cae) (w 0x4a406e420b8cae 0x82403d841907b2 0x195c06784ad0722 0xed476c803d0802)))) (q (q (q (w 0x4a206ec0bb1732 0x3b6420080cf095a 0x10641ec803d1732 0xed403d80bb0cae) (w 0xf41c880dd1f8e 0x23c24f40dd876a 0x10c41d284190ac2 0x112c25680dd0742)) (q (w 0x100405d8657019e 0xf41c8816f1306 0xf61da8b991db2 0x15847ff869b066d) (w 0xf410582dc8177 0xf416e40cf862e 0x5c24c808681bb 0x21c1dc842a810f))) (q (q (w 0x391c0b6873303d6 0x195c5cc81f9174a 0x4a61da80cf09d6 0x104c26c84ad0175) (w 0xe84212842b0746 0x33c27586571732 0x1e2205dc129076a 0xff2043c087094a)) (q (w 0x2ea0b7c3b90e66 0x33c0b783b5010e 0xc9400f40878cae 0x140c39d8e448177) (w 0x25244ab893d2036 0x1cd47cd4209928e 0x13ac5cc865702de 0x822105c3b5019e))))) (q (q (q (q (w 0x1062056c0bb015a 0x10c439a820b1026 0x13ac5cc816f010e 0x8261da8657019e) (w 0x82e1ec8daf0831 0x77a106c26513e5 0x83405683db00ae 0x1bdc37e8b2b0416)) (q (w 0x8245db85f10406 0x14743c4847f0962 0x40c421884d90a56 0x5bc04381870992) (w 0x2e6406784eb0252 0x15e32b803d076a 0x21e26584c903d5 0x1ed2056c0bb0515))) (q (q (w 0x1dc0a340bb958e 0x255432f824c80ef 0xc7c60d40cf807a 0x13aa094c03d12aa) (w 0xd4094c129062a 0x25541da80cf176e 0xcc0944147807a 0xed40a387331c8e)) (q (w 0xd32094c03d12aa 0x15c62384490202 0x17c5c184d8828f 0x119c270405f876a) (w 0x17e1da8b9900be 0xd9c065844d1795 0x105c1268057076a 0xf44aa83b5019e)))) (q (q (q (w 0x99202fc05f0252 0x11545e540cf807a 0x27cc32f83670196 0x15c1da805f019e) (w 0x13b202fc0dd0252 0xf3c55e8b7f187e 0x3daa065c5690d6e 0x113a067c76d0f56)) (q (w 0x156c70f40dd891e 0x5be284819e8253 0x61e04e810f0301 0xeba0cfc4830dd5) (w 0x99c4dc41df8522 0x2f605e806083d7 0x82652585eb14b9 0x82e4b380391a11))) (q (q (w 0x259a106c57f12cd 0x9362a7813d1272 0x327a133c1cb1fa5 0x153c12e8793058e) (w 0xa2e2bd826e84bb 0x3bcc3538f890379 0x38ba0dec54f0f82 0x2b54270869b1cea)) (q (w 0x14244aa854f0f9a 0x972146c3ed005a 0x2d640c68c590946 0x42c07d8b6b170e) (w 0x74412684d1051a 0x99c3e68fd311e6 0xfb4016850912aa 0x1aec0a18cdc831b))))))))) (q (q (q (q (q (q (q (q (w 0x10dc3788aa50d7a 0x3f0c4e6826d0cd2 0xfb453d8025073a 0x12440778a911462) (w 0x23544258811058a 0xd1c54e8c2f109e 0xdac268810712f2 0x42c07d8b6b16b2)) (q (w 0x50e1318a86804b 0x940de8fad154a 0x7544978c2f1092 0x261c09b899b0342) (w 0x2d647bb8d2306d6 0x3ec5b5818d153a 0x41c4bc83470216 0xb4284895509a2))) (q (q (w 0xb45c389d307da 0x46c497402587da 0x46e16082c5003e 0x132c5c38f770269) (w 0x14244aa80250b76 0xe6a012c3ed005a 0x1e4a0c6c10d05c2 0x6f63b68db708d6)) (q (w 0xa5a126c75f1349 0xc5c1708b4d070a 0xc22056c753015a 0x2b7447b425d8536) (w 0xdc479242639af6 0x20cc327880f07de 0x2fcc4718adb0d6a 0x99e3b188e51582)))) (q (q (q (w 0xd8435f857708c9 0x345a146cadb157a 0x1ad45bf8adb075e 0x9de13b801e8537) (w 0x2b7a161cb291289 0x3e4c30942c78a56 0x6dc2db43078c22 0x34a400f41b78926)) (q (w 0x15412f8946866f 0x15409243398ea6 0x26dc15381258ea6 0xd9e1b5808a86c3) (w 0x3bac1b8ce6d0099 0x294c0fd808b06ee 0x26dc24482e106be 0xd9c01c8a5514b6))) (q (q (w 0xd843e58a5114c2 0xce63ad836f0672 0xce41b0c3d3078d 0x250a092c125136e) (w 0x2c40c543398922 0x94c00f40b18afa 0x185c15680be8317 0x7a030c06107c2)) (q (w 0x385400f40bf8406 0x1e603c801e8407 0x26b2129c2e119c1 0x34bc3c742ad8072) (w 0x15ac5d5805486cf 0x1cb410543898ac6 0xe560838f688417 0xe761a985370da1))))) (q (q (q (q (w 0x5a127c24f003d 0xd7a1d0c5590a8e 0xe9619e834903f6 0x131c75e80410055) (w 0x7ac419404187b2 0x2dfc56d84111856 0x14b446888cf1582 0x175472786eb0a66)) (q (w 0x12343b187430d0e 0x7ae31286b50e9a 0xebe312863b150d 0xcc1e3821b04b9) (w 0x80417083e905f6 0x9763fc82968067 0x2e9a1d9c799093a 0x6e40d783b306ea))) (q (q (w 0xecc5c389488767 0x11dc24b808a8767 0x7ec17843b5926a 0x1d41848ac7059e) (w 0x24441d983b50442 0xdd449b81a50356 0x10f2178cb9905c2 0x2e641e882e103f6)) (q (w 0x3e414b43b385e2 0xf4c1b48472876b 0xbc60d082f10766 0x6c40d4837512b5) (w 0x1554001436985e2 0x6842c0858b05da 0x260456380a106fe 0xa176c4b90352)))) (q (q (q (w 0x2b1c1bf80a10aa2 0xd0407e89888007 0xc341e884970442 0x2e1c0458b0b1732) (w 0xbc40d482e106d2 0x3f41ba898e81fb 0x3f617881a9037e 0xbc60d881a5126d)) (q (w 0x77617881dd1269 0x2e9c4c781a91291 0x6e40d7895a85e3 0x33cc7ec89488683) (w 0xece1ba81dc86d3 0x5341a682070605 0x6643f183570656 0x20fc2c781e9001e))) (q (q (w 0xb841c0814f1c4e 0x61c0a98988801f 0x5fc0c080a104d2 0x8a419583570aa2) (w 0xc420a6c9810456 0x12e4170814d0006 0x6a40d0800f1302 0x32f41ab400381fa)) (q (w 0x74c767844105da 0xc3e384b30aa2 0xb840d484b91302 0x3f400784870012) (w 0x2b44aa40038342 0xecc07e80390006 0x6740b4851a8007 0x252423b81c11222)))))) (q (q (q (q (q (w 0xbc40d0810302ba 0x23040878128801f 0x674050817502f6 0x3c0dd81bf124a) (w 0x40c0f4833b06ae 0xe040a78e27107e 0xb841d9800305e2 0x2622001c0fd0342)) (q (w 0x42407c801d034a 0xdd4670825d052e 0xe17080fd0006 0x2b2007c10d1cf1) (w 0x286007801d8646 0x3e648881bf1249 0x3f60dd81c11291 0x40e00181f908e9))) (q (q (w 0x2552084c221170d 0xc32087c9790362 0x40c17083690212 0xe1423a4109801e) (w 0x8b2094c1090006 0x536170830d07a6 0xe944b788f112ed 0x46470a8d73042a)) (q (w 0x3944239814d0e3a 0x6c44af897d12e2 0x28408780390252 0x40c0ee83690212) (w 0x26b2001c00f0006 0x2d3401984df167a 0x266c01c831f003e 0x26744c082e10646)))) (q (q (q (w 0x28659e825e801f 0x267c4c782431316 0xe41538e511326 0x3c4c680151336) (w 0x3e4c0899d0006 0x9a2081cd2904bd 0x12240fd8e0f05d6 0xf4c24383c706be)) (q (w 0x2d340198989099e 0x266c00a898d04be 0x260400789990206 0x7ca007c2e1133a) (w 0xe7a019c5910b2e 0x2cf400f41039732 0x541b789668213 0x10ac1a689b5112a))) (q (q (w 0x222c5cc84250862 0x466332801e821f 0x92094c46f084d 0x3f407c40258a0e) (w 0x3f630d843281f3 0x8c20a6c67b05c5 0x1d04341414f8e9a 0x3260f380c882a7)) (q (w 0x36aa0b4c73b0a21 0x187c150417b8072 0x60601c826082ff 0x3a20c3c349097d) (w 0x1cf413840e981d6 0x66633a8dc881d7 0xeb20d4c6310465 0x1d1414941b1872e))))) (q (q (q (q (w 0x32e3a880ca8377 0x63207fc1ab01fd 0x18c4035418d807a 0xfe3a6803e80d7) (w 0xa320e9c1ab0a3d 0x188c0f641dd879e 0x7a63a8831883cf 0x7a0f6cb991455)) (q (w 0xb3c00f42078cc6 0x8c6168801e8453 0x7a0fec1fd003d 0x197400f41fb83f6) (w 0x90e333801e8467 0x7a12fc659003d 0x193400f42618c92 0xa3616a801e84e3))) (q (q (w 0x7a149c2cb003d 0x22400f42a18592 0x23e047801e8113 0x7a041c083003d) (w 0x1f400f407580ea 0x806100801e80fb 0x7a120c241003d 0x88c00f421b8436)) (q (w 0x7fe0ff801e8447 0x7a110c221003d 0x92400f424b8496 0x7e128801e8493) (w 0x842116c22f0459 0x8bc1074211845e 0x946117866c841f 0x99a117c22f0cd5)))) (q (q (q (w 0x81c3ac42678e9a 0xb2e103875c8593 0x1372167c34d16d6 0xc5c0868b990746) (w 0x81c62a42d18206 0x1de4081834d1d36 0x10c421283a3021e 0x43e1688b6b1732)) (q (w 0x2e641d181030721 0xc3a081c10f0626 0xc54451410f8446 0xc7c45142d18206) (w 0xc8c167c2cf0206 0x84216ac1031146 0xf240f442e3877a 0xbae78a82d483d3))) (q (q (w 0x23c00f42ed8106 0xc66047824e8607 0xc3c60e822105a9 0xa4c134432b9ebe) (w 0x22ec01f433b8462 0xaf4525403f921a 0xaf6216842313a6 0x9cc1ec822107bd)) (q (w 0x7a139c08f026a 0x8ec30c8a870446 0x1d0c39382ef0bc2 0x3414e42ef8d0e) (w 0x23c08c841a801b 0x1e412082ea853b 0x161410642418106 0xbae3428338841b))))))) (q (q (q (q (q (q (w 0x35a0cfc6b7033d 0xec10740d78542 0x1a742fb8459050a 0x544ab403b894e) (w 0xdac39a847a841f 0x2af4111830f061a 0x3dc16a42a195b6 0xd5e0998cb10fea)) (q (w 0xc3c29f887b13d9 0xe160418f0e86d3 0x4da1c8c221061d 0x13340ba43978112) (w 0x112427588c0873f 0xba4293802a8747 0x13e44608c6b1c1e 0x26ec1db83b11b5a))) (q (q (w 0x364a015c4c71ba2 0x5b40ba43a58bc6 0xc740fc8ba5075b 0x144c5288a3f0a46) (w 0x23c09b431d8a16 0x252418b818c8767 0x257452843b7863a 0x3a8c4a48107075a)) (q (w 0x25245288107098e 0xc7618e83b71e76 0x13e427d8c7b02bd 0x57e2638ea70072) (w 0xe921d6c31d14da 0x2c6a1d2c4c71ad2 0x20427d817516da 0x26ec2638d69074a)))) (q (q (q (w 0x42453643a5875a 0x142451f831f063a 0xe961d28a511292 0xc4c08443ad831a) (w 0xc7453683ad076f 0x73c0448138875b 0x94413a89250773 0x298c0838e2514d6)) (q (w 0x28fc01c8a650e56 0xc7453683a5075a 0x26a4046892484eb 0x61c535819711a2) (w 0x23630c8107040e 0x2341e6ce2504a1 0x9d41d384dd0e6e 0xe4395810714c6))) (q (q (w 0x29b41d283ad147e 0xc4c12e408d863a 0x29b41d2808d0466 0xc74536875d063a) (w 0x132c73782ce811b 0x8b4184425d8e6e 0xfdc73783c508c6 0x1d6c3de827585c2)) (q (w 0x9d218ec10d0072 0xc845364275821a 0x234189831d074b 0x68e18b81a2863b) (w 0xeb653683170dd1 0x22411343e98f32 0x65c46889a9124a 0x32ac1108b06844f))))) (q (q (q (q (w 0x28fc535834f044e 0x90c103872b14c6 0x25b41f4875d0466 0x89e4c7831d011a) (w 0x2c9c314803d147d 0x29aa1f5c5fb07d3 0x80c6fb8a630c36 0x89c30c83eb14da)) (q (w 0x3cec5284227863a 0xe41d643eb807a 0x89e3cc822714ca 0x4321d6c08f0345) (w 0x8a456343ef862e 0x8840f7830f0492 0x32ac08681db0476 0x90409a813701de))) (q (q (w 0x2240ed44019376 0x1002208c1350266 0x29ac01c8a650306 0x1cac4b6834f040e) (w 0x29b43ae823314c6 0x105e25580d48827 0x104c0c183ef0821 0x60e046831d044e)) (q (w 0xec426c81650829 0x131c26681751d7a 0x383c19741758a46 0x100c1728db907ae) (w 0x117c58d8467028e 0x26ec1fe817507b2 0x40e20bac523098e 0x101c1cf42278306)))) (q (q (q (w 0x139a172c5230762 0x8cc7078bab0f4a 0xe4263875b0eba 0x144c5368141062a) (w 0xc760c18949147e 0x89c536432f8212 0xb941d14227865e 0x234113817500fa)) (q (w 0x60c4a4831f063a 0x4240c18140811b 0x142c2848a6d147e 0x60c4a4808d14a2) (w 0xae01583a2811b 0xcfc2b1821510a9 0x1ad45bf8adb01c6 0x506655813881c7))) (q (q (w 0x5d61108cab0269 0xc3400f82e70675 0x89e1018a628307 0x23453886b51b22) (w 0xb965bf803914ca 0x1d1408684c70a2d 0xabc12481ef1bd2 0xfc41f982150dde)) (q (w 0xfb43a68af10dae 0x1d740468a710d6a 0xe4532820314c6 0x50218ec1a314da) (w 0x29aa0a0cbc10392 0x298c0b5832f8596 0x29940468a710406 0x29b418983490072)))))) (q (q (q (q (q (w 0x244c197416b8346 0x29c41a4816b0716 0x298c01c8a65011a 0x68c53683130406) (w 0x854782826c82d7 0x4dc0e4830f124a 0x1d341b58373131e 0x1ad430c820314c6)) (q (w 0x234538833714d6 0x90c51f803914ca 0xc4c0b58a6f0eba 0x9b2197c1a314da) (w 0x6844928c2f19aa 0x80c53181370392 0x29c419b8a6b0d6a 0x28fc01c8a65011a))) (q (q (w 0x5ac537875d0486 0xcbc0d18a6d0626 0x8541ef8a5084db 0x37c14d82e50786) (w 0xe4532808d14e2 0x1d741218a3f0c32 0xc74629833e81bf 0x23453886b50c32)) (q (w 0x90c51f803914ca 0x37c46788a70eba 0x29bc19b8a6b065e 0x68c536831302d6) (w 0xa2e1e4828a8537 0xa2c52881750535 0x80c531826d131e 0xe4532808d14e2)))) (q (q (q (w 0x29ac3ae8243147e 0xc4c0b58a6f066e 0x1bba136c1a314da 0xbcc1c78de907ea) (w 0x37c45388cf04da 0x90c35a8a3f065e 0xcdc3ae8a6b0c32 0x298c0b5874514de)) (q (w 0x23453883130406 0x68c536803914ca 0xf4c1e383f681bf 0x2344dd875b0faa) (w 0x68c53680df0dbe 0x13d412e851682d7 0x11a4136c75d021a 0x6241638a508537))) (q (q (w 0x9b40c3898f048a 0x29c44dd839909ea 0x2361708a6d011a 0x19545378a630e82) (w 0x29ac3ae836f0cc2 0x68c53680df02d6 0x5ae7cd8c6a81bf 0x62608a824506c9)) (q (w 0xf0c2b18fa91349 0x5aa122cc6b1756 0x29441708189055a 0x28fc289850914da) (w 0x252405089491376 0x51c01540a181be 0x29b2015c4c71ba2 0x37c4a480a10646))))) (q (q (q (q (w 0x28606f8949062a 0x3a748018111059d 0xde01b81a681bf 0x2304655812b09d5) (w 0x101c61b80a1006e 0x3cc446082ad18d6 0xaa01bc0a1006e 0xae01b8a6d062e)) (q (w 0x235c190822305d9 0x28fc28989490142 0x3cc401b8a6d0056 0xa8c116402b8142) (w 0xde1748f150616 0x29b401e83130535 0x25240158a6307d6 0x97426e4147863e))) (q (q (w 0x1ec042840f1956 0x1d6c3ae87c904a2 0x28400a8a6d0072 0xc7c4a4802b14a2) (w 0x23020d3c1470bb6 0xe403d8085006e 0x1ec189808c80f7 0xc7c4a480a10ea6)) (q (w 0x51c0d38a6f0e82 0xb8417184f4811b 0xb418d8085021a 0x2944050808d14da) (w 0x176c18f89490056 0x32ac13c4085828e 0x1e404780831182 0x28fa046c0850142)))) (q (q (q (w 0x142c2848a6d0212 0x2140158a511292 0x234101802c828f 0x29440428147011e) (w 0x1d72015c0a10056 0xe0420040858482 0x298c01c8a650e56 0x1d741038a6b0406)) (q (w 0x5046178924811b 0xa2c15b898f10a6 0xd1c1b5808d14e2 0x684110896d061e) (w 0x4dc655810d020e 0x299430f83c9026a 0x80c53180850072 0x2163ae820714d6))) (q (q (w 0x28fa046c413131d 0xd6c00f4085810a 0x9a2050c30f061a 0x2b1c173830f0436) (w 0x88416741419456 0x51e5858b0705d2 0x4d2042c1090109 0x21403d8085038a)) (q (w 0x69e189808480f7 0xe42ed83cd0eb9 0xa6a0e2c07b010a 0x1d4c0e28a63034e) (w 0x43423a407b80f6 0x214189807b034f 0x28fa042c3a500f7 0x2fc27a41c5875a)))))))) (q (q (q (q (q (q (w 0x9765318317045b 0xc9c1ff833b0bb1 0x3cd43598c790096 0x1d8c6868d9102a6) (w 0x1a1412e804b8792 0x2b044dd834f01ce 0x23b44338b7f11ca 0x108441287990fa6)) (q (w 0xf940ee8abd105a 0x29ac04281c50792 0x238c5338a1b04ce 0xac39d874b0eaa) (w 0x1ec53680d114de 0x12c0cc40e789c6 0x14ec4668efb0d0a 0xf94210882501ce))) (q (q (w 0x26ec0e283c9105a 0x2af44728ac10ec6 0x23b443381dd16fe 0x29ac3cc87d311c6) (w 0x1d2c3aa8a1b04ce 0x29bc39d8a670056 0x138c03d8a6d01a2 0x5d400f404b810a)) (q (w 0x29b41f4804a810b 0xd92025c5fb00f6 0x88c23940e7817e 0xc5c0258a6502a7) (w 0xbb20bac07b14da 0xc6c004419980f2 0x26015843914c6 0x26ec47b8399131d)))) (q (q (q (w 0x5d400488e315b6 0x344537804b14ca 0x1ec536874b09c6 0x1ec53681750636) (w 0x12e03d902e8013 0x39c531417585c2 0x29946558d0d0096 0x5d418682230442)) (q (w 0x1d2c3aa88e316fe 0x138c0688a6f0e76 0x5d6015807b14da 0x9c43638223018d) (w 0x29b418b8472818f 0x8540ba41c580f6 0x4640424175838a 0x2160ba8a3f011e))) (q (q (w 0x23c0c581ff0281 0x29945938629147e 0x5d630c89bb0446 0x18640ba8199003d) (w 0x29c403d8a6d010a 0x26ec0a040858012 0x214118800914e2 0x2603d8a6d0642)) (q (w 0xc84531804b0459 0x16a025c07b14da 0xb8427a818703de 0x18bc3aa88e5062e) (w 0x1cec0048a6b0096 0x29b4068874b14de 0x26271802b00f6 0x1f82025c1fb07a1))))) (q (q (q (q (w 0x21bc1e480b71ace 0xb3c29c8a3f008e 0x117408a896d0212 0x1d9460e804b06ca) (w 0x26ac3688a710ec2 0x22b407e88fd1af6 0x17844308881116a 0x299c4dd8a1b00b6)) (q (w 0x1d0400489490056 0x186c2ed8e0f0baa 0x1a1c536803914ca 0xb3c110830c8097) (w 0x7bc1b28101022a 0x29c2025c2e10096 0x20ec0fd808b158e 0xcf41c3838f06be))) (q (q (w 0xc5418f89bb0096 0xc8c536803914ca 0xb2a025c0091292 0x25241918a6d063e) (w 0xddc04540858012 0xb5205bc9bb03f6 0x12c11340d18202 0x29b418f808514d6)) (q (w 0x12e00489490646 0x26ec05b836106bd 0x29ac0b7857b131e 0x29c40848a3f066e) (w 0x29940258a6f054e 0xc7c1918a6d0072 0x244a489bb062a 0x216050824e8097)))) (q (q (q (w 0x32aa050c22100fa 0x131c5aa84fb07b2 0x178203dc07b14a2 0x2de3a1869503ea) (w 0x1d0c1a8869518ca 0x5d60fd824a82df 0x4400b801b05a9 0x5e2c28d268023)) (q (w 0x1c1c3868f010675 0x1a7c11887108037 0x2fc2fc419984be 0xec0cc40bf84be) (w 0x116408687330152 0x2d940b3869d09b2 0x74425380530b5a 0x1a7405f403b8bde))) (q (q (w 0x7fc2f940a996ca 0x20c16840bf8d52 0x90409b416780f2 0x7160fd835e8333) (w 0x77611080750491 0x11ca079c0f31489 0xd540e241fb8442 0x89e0048a50838b)) (q (w 0x2562cd83810129 0x42116c0210021 0xb147d7424b8d42 0x9760e883b2849f) (w 0x72425a819d0021 0x89e1138948833b 0x357a133c56d1761 0x16404242798b0e)))))) (q (q (q (q (w 0x175c1308c5b060e 0xcec0ba40598446 0x88c1848379158e 0x1e8a0bac27105c2) (w 0x95e12b837f1f7a 0x1f1c7ca81cd0459 0x2f8c58d41cd8b0e 0xcc02084f6845b)) (q (w 0x9865cc84c71d7a 0x2c6c1a6807d0829 0x1364275811302ca 0xec45cc84c70892) (w 0x3cc40d1416583e6 0x13ea0d1c01d11ae 0x131c0478f11045a 0x1c18b816483e7))) (q (q (w 0x68c29182610fb2 0x84c12440078ea6 0x68e19280ac82cb 0xda2081c10b0205) (w 0x434751422d821e 0x54c003428b898e 0x1e5d583170b0e 0x383c27387af0115)) (q (w 0x131c00380a902ea 0x2eac2cb85910022 0xc6c003cb99062e 0x2a414581a28153) (w 0x2eac2cb85910022 0x328c0d84007800e 0x60c78a81668153 0x84a0a9c2710446)))) (q (q (q (w 0x2e640a9417584be 0x68e398879482a7 0x2e640eb813d005d 0x9c676182dc8363) (w 0xc544a9428b866e 0x3002153cec30547 0x13ec44e83c310c6 0x2564246850f0b6a)) (q (w 0x158c2288aed149e 0xcc2c142b7874e 0x131c5d58d77056e 0x6fc7638958856f) (w 0xb4408482b685a3 0x252c6738244856f 0x2534263887b0776 0x80c1e042d18072))) (q (q (w 0x3b0c18a82d185a2 0x37c15382b70212 0x131c7618d771346 0x397429582710516) (w 0x3c5c116427184e2 0x3ec0b384f90517 0xa9e3c3899b098e 0x2a9426384db05ba)) (w 0x15bc9790362 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,572010483016966175),(1,426017),(2,7708187196958725059795520710180941),(3,17114521721),(4,123155570753623),(5,1769950938648330244),(6,8560325195776761331845),(7,711636914335367193),(8,14631420108),(10,16979533911),(11,9445818456959310553295),(12,15101255881),(13,348490354683560364252417915683244256739490),(14,1245305),(15,1044931881714384936),(16,1139543211977195725),(18,1139547051139981385),(19,2576175539736011340464121482543136),(20,548888),(21,15033172057),(22,1117015866312695895),(23,9408956492909435781240),(24,126034243265919892595023877),(25,1148549861341847756),(27,126453703295017),(28,2040039),(29,5192893614853068380505465872294041),(30,15369576601),(31,129359748680723983330164806),(32,9335052418625299865762),(37,15033172055),(38,38387564200851427920691238),(39,247607956756593339174915981316),(40,9335133488917089820806),(41,123708816695429),(42,117658012811350),(43,16175112393),(44,9408879935014238224424),(45,126035128889807458127020068),(47,136354811420792),(48,571996609764312251149975617671),(50,131951932645510),(52,309520676712101926535529283616),(53,2535581005434330242940914612355140),(54,314474553264303625318252920892),(56,15385147571205036466236),(57,7674561691126296838279),(58,79723788034088),(59,932355636938809479),(60,84121834545192),(61,9187487475983656886368),(62,110510113611816),(64,17114554583),(65,84121834528808),(66,127554490007592),(67,14161658060),(68,84122371432488),(69,1556532),(70,631417125711316132387118383144),(71,110511187370024),(72,77078171666487937311948990),(73,107598678099293235598630948),(74,1153061708447277215),(75,63473212974270073294717581424648011837),(76,38388007003775089955758153),(77,8458074325400159676511986035105811),(80,127556838809640),(84,25942836127355921462647578757433330368788488683524),(85,1080989819751440537),(86,10201538584),(87,389300641935232441916208542080267184160785),(88,708140088780875086135868735505),(90,702645114753835061),(91,107599010100150317097590829),(92,631425893485965129096285642909),(93,9445881521099196694690),(94,7637843850512110256263),(95,9335097462319832473640),(96,32038674249289998237229062),(97,139103590686935),(98,2535588436701306430498064354770969),(99,140203907670056),(100,990882637664010292),(101,1022572628441514911766288195663),(102,138546787024920),(103,9408979010907908071586),(104,81922609938484),(105,8080394567646874599564),(107,62870599701049876713406504),(109,1139536064412590180),(110,12986944728738331959313),(111,1139528913761910904),(112,2576175538225075449395465035399212),(113,124829523547184188841853031),(114,129660504112334830194294803),(115,125904013918248),(116,1017933926738600083),(117,1032480380771010924905849700397),(120,9298059812248247607377),(121,13577884612119143186529),(122,1033125766064871882756),(124,123155504037921),(126,13208377720165559361615),(127,11806488226453222842385),(128,10000425012),(129,84122639941766),(130,139098758258740),(132,16711753768),(134,10268876852),(135,15503704104),(137,131956228079773),(138,10000310324),(139,5756068780064155664437),(140,132506789158952),(141,74961702540072293032140849),(142,103366958029716727928135687),(145,138555176222816),(146,139104932773974),(148,1117015317967151224),(149,123155503644725),(150,17047003262),(158,140204713058509),(160,140199276593192),(161,8377249254085546075036548048953406),(162,1139543211977056444),(163,1148505325013237800),(164,1148557009375387855),(165,140203236147375),(166,208915598762037),(167,38388006967746293205286953),(168,139648178307113),(169,1085494514057388072),(170,103365100068916),(171,10537345169),(172,995397782834741403),(173,39881687938962269401209586782764736658),(175,140204444410056),(176,309520072249205631669158674492),(177,4612122919274195607581),(178,564553856996624082707566469160),(179,689131016530862120),(180,38388007003778938716274776),(181,968371787292360836),(182,14698127508),(183,37783433336941040000999469),(185,309519165997544756919495245870),(186,72846377589229610902921256),(187,1139537164662710374),(189,77078319285472674971369662),(190,623988277066311086771828523061),(191,272377942209317940915126026313),(192,1144041309213753396),(193,8892375569911891689512),(194,314474553264218049226603929629),(195,97866803552317),(196,14429495348),(197,1044931881580167208),(198,13490135092),(200,170160791926406762045179126039183645704224),(203,126035977494082992298827836),(204,128103843307560),(205,103366039601204),(206,77076548127786034296725649),(207,111225344855152483705151561),(209,1139540462862303411),(211,17046904884),(212,37783101282035263670394928),(214,14020088505353087230043),(216,77078356169959120425377912),(219,106389641527147773028442129),(221,4169459613248996679725),(222,5192928284428276736200244093747253),(226,139099831173160),(227,9408979025201693687970),(230,1148557009375469783),(233,314474553264290106820507459601),(235,9408979020803647176866),(238,792723704102576168),(239,7464813136390581461053062255345711),(240,84121834528820),(241,139103322169492),(242,1153061707239112827),(243,314473344264683520846579040343),(244,8377363106487111451338147499679784),(245,21104030014092485154350856366438498357),(246,17114218668),(248,14765039668),(249,968384431676137512),(252,10537312308),(253,9060122664),(254,95118829854760),(255,125905692565544),(256,90718635196456),(257,16711983144),(258,139104328851662),(259,136905372803112),(260,6937198167393267421107041015103510),(261,69219305189670870863249510),(262,9150598493086072537208),(263,684615321202122776),(264,1026915284114505769),(265,1026915284114505781),(267,8523409190178344132761),(268,1324083581899038726),(269,11745419304),(270,1159778962943774404862602389654696777102917657),(271,125906027847732),(272,11208286248),(273,15503515688),(274,314474552489441284032781615133),(275,123159664394264),(276,97318390079528),(278,118210923315240),(279,9150666052579048063017),(280,132503030833192),(281,136904835899432),(283,1144052860529279200),(284,38388006967746293205286972),(285,309519165776233357734404456468),(286,5192923331156999191128259740041336),(287,126035128867289459990233148),(288,128103373414440),(289,136904835670056),(290,7932671970977103257662),(291,131957436178623),(292,792724804889280552),(293,1139543212782469326),(294,38387896287281850947977286),(295,13577312605488242499601),(296,8855486620552901754921),(297,15503253556),(298,37783101282034714652778525),(299,1148555358832550050),(300,1843241),(302,1013420427614298152),(303,132506789388328),(304,1148557009308278985),(305,38388006967745192753856543),(306,136349643374633),(307,106389641527145573938094097),(308,102266259734690),(310,9187379352754329681972),(311,38387564200851427920756767),(312,626462645434024829849736486952),(313,74961333821368550971867176),(314,9298194926836084277289),(315,1121479874931130392),(316,140202833797286),(317,37783101291044113199169589),(318,13872496543863264813144),(319,105016045478050),(324,8191345248066774179987),(325,67405547444274618514341928),(326,132503030603816),(328,13577312602188096593959),(329,132503030849576),(330,106389641527148872808988745),(331,1212468),(333,9187509982983455965236),(334,8892267502764704342056),(336,1022608292601811323062724517928),(337,131951596798005),(338,113260906135695),(339,337595835044818450789280105665572628660253),(341,896314743211597958),(342,136903627702419),(344,76170738896019683243917379),(346,139101711081605),(347,344406966280464530501475464775382333825064),(349,54504919637412299927881261193687015494),(350,9150584977888606355528),(351,139654620700759),(353,1121522211497771032),(355,66797837569716715063312415),(356,140754200436776),(357,16712081448),(358,22655672987790482179345797309634582964763252719645),(359,80273342496888),(360,338956964512611144273580284235334287687704),(362,9798992004),(363,37783433390982036238041117),(364,17114603735),(366,136349643374645),(367,9445881522746920943823),(368,1466420),(373,13577871053491303686161),(375,32521176962598593451168900026826404856824666062868),(376,123155906756641),(380,112713432015001),(381,103366039478324),(382,85771571437601),(383,118211393167519),(384,97867541938228),(385,8560194570494497988648),(386,103365100077108),(396,8560194564996805632040),(404,1567320846489067548),(405,137451705237544),(406,1022575346974888866813080494109),(408,1022576859644949537476464681022),(410,1148520720860758178),(411,139104932995112),(412,13577312604388730675217),(416,86871888371745),(418,851282595698409525),(421,138002199257140),(427,118208238690457),(428,124826276812124330484375583),(430,309519165702405850142901403680),(433,900803494868099159),(434,11007066164),(435,77380587633869427754893522),(436,126458267238590),(439,16980582641),(440,53801884954809110020997182),(442,17114062900),(443,105014904504479),(445,1148522919883980959),(449,14698602655),(450,10268745768),(452,689120570029908063),(454,279808000370424893023302664236),(456,12751790120),(458,15100780697),(459,87971199066152),(460,89071113412660),(461,8412620619003460747316),(462,14020088505352818434077),(464,139103053660295),(471,1117019159009239113),(474,10268860468),(475,16711753781),(476,707149264069992488),(478,97868145918004),(480,1026932878649892996),(482,9298019298545446846516),(483,1139514621251829812),(485,1144051210657726589),(489,1433652),(494,1144037465621373086),(495,14430027942),(496,8523413689380193239175),(499,1022576860013929463193937829926),(507,12617719860),(514,801736402056486964),(516,1148557009375166637),(517,120960708747316),(518,4686036006804967432262),(520,8264852999535179497512),(523,72845344589564887233036424),(527,9408979020802640289954),(532,10738704537),(535,968358592548855860),(541,307041169708493862060008423452),(543,38387896174683062895108121),(546,257522661590274381332865138719),(548,118210989957172),(553,120960708714548),(557,17114325164),(558,11007139892),(560,140754468184116),(565,103915594154037),(574,7261949422343466637973225424478281),(586,831929559901757939104627621921),(592,77380587498725151291490356),(593,860291444220592181),(596,14765236371),(599,9372085527150213128245),(603,7563903741933061734533),(606,623991300413729154540505931863),(616,1253428),(631,12617670708),(632,116009483796532),(633,279805582297411222430007156758),(634,11007107124),(650,16711950408),(652,120960373203097),(656,314474552489441279634735104029),(657,140202162643145),(674,1153060607929049303),(687,9445872513899338244253),(691,106390158035981287140098077),(705,139648178307125),(720,1008928926440464542),(733,139103322128532),(743,140202430685341),(755,933445177517486532621052477519),(771,2576168112700238546999185020272672),(798,1117018059497611305),(825,1143998427991883804),(831,126035017979635242799374362),(841,314474553264204520835401515040),(854,1080994217999302828),(878,1144045712428351662),(881,119687567288493311217205314),(882,262463237744553761983627837444),(889,812122821726039217393512292420),(895,9298167931629485654164),(898,10883889788148015767558),(927,13758783636),(963,572010482547023901),(980,1148557009375518910),(1008,1787965337157812228),(1011,120959769190533),(1013,572025878662783007),(1017,3547445),(1024,4685981958111478079561),(1026,500914421643819640010504582637496452988972),(1034,3547421),(1035,68626588210679798502944110982831063062),(1036,1819524075560099884),(1037,3547423),(1040,3252519),(1042,3350823),(1046,103367843513966311968006217),(1049,14093884498193834369086),(1052,3416373),(1065,3547457),(1073,3449161),(1077,3318097),(1078,3318109),(1079,14610298737421724516418),(1080,2535605767862373051751216791896108),(1085,118211594215559),(1087,279805582297442758076450619465),(1089,3449175),(1090,279805582297442755326731616278),(1091,3514711),(1104,3514721),(1108,3416421),(1109,3449189),(1130,3481969),(1131,126458267238534),(1147,1720444885033213983),(1153,3137905),(1176,1022569908321500267456127115302),(1203,1117012568181407864),(1226,8376949634513990147840428676407369),(1233,14765670533),(1236,13577366650332836864017),(1237,14020088513050473963580),(1240,15101255839),(1246,14020097521897922011165),(1253,1711436585663037499),(1254,9408979020254294057170),(1260,5111763974927156791759565879345288),(1266,124826276857169123925016663),(1268,16712081637),(1269,8560226109437932413063),(1277,1153061709319733421),(1284,1720513054888607838),(1297,108203214796074095909396553),(1364,103366958043230825345597513),(1365,103366958043227526810714191),(1366,76473782579684608089497653),(1374,3383639),(1376,3416445),(1377,3121505),(1385,16846127252),(1389,3383679),(1391,38388006981251043833643039),(1395,3121521),(1397,65893467737977604552229006),(1398,1148557009912430812),(1399,123705729687688),(1400,108203214782563847118823494),(1403,34156213156237184156237841),(1404,1148557009912299708),(1405,2393564522011669832017055712854048),(1406,9445872513895646904477),(1408,17114521759),(1411,17114120351),(1413,17114218655),(1414,8596867351469420511256),(1417,240188780625111996147993804832),(1421,7933005284632488460420),(1425,314470925933343354736590716945),(1434,8486515702034146590857),(1437,3023207),(1439,1116976830227611700),(1444,15200554017583478210592),(1445,262470492037476332793191841836),(1450,14765711508),(1455,11990861078954968186946),(1458,125908712800453),(1461,1116972980930379896),(1471,3383655),(1473,1728678),(1474,9335052421375286984858),(1477,140204712927420),(1482,77380144848943668400619695),(1484,163),(1493,1818839),(1497,137454121795771),(1504,87421443252359),(1506,2109610787560398836092710112460808),(1512,139103322128580),(1514,2535603292888472287334577115463712),(1522,14020097521899197399100),(1523,2535588435190149223542019976560672),(1524,106389641527147772021833753),(1528,1153061709319880894),(1530,12987016787982040104977),(1531,8855464086055177527368),(1537,9150490359409638965264),(1542,9445881522748464136354),(1547,1148555359906676895),(1548,240188780625143531241661005846),(1551,10671595667),(1555,87421711753364),(1559,11806425148020893155345),(1566,1148557009375502556),(1576,38388007003775639510253630),(1580,139650795937950),(1584,17114800353),(1589,1761478),(1592,13356122247),(1596,314470321470415540720478142508),(1597,1035941177416278183),(1619,905311496569036933),(1626,13154549853),(1636,14093884491596093440062),(1637,8855401035659521876039),(1641,314470925933311828438882189343),(1648,15503605895),(1666,11946737727),(1670,13208332683068834390054),(1677,38388006850629059836379167),(1696,76473782579620835676889141),(1704,14765670469),(1710,139103322169477),(1717,139102315454665),(1719,9150589481488032718968),(1723,14765711556),(1725,14020097521898996146236),(1736,13208364209366677250121),(1738,140754602934431),(1747,108312969494662),(1750,15503909065),(1760,1711436585126035509),(1761,72845418376549429549342860),(1762,1148557009375428796),(1769,2535581005434293326934769056317472),(1770,9150553446643297149048),(1773,1139547059999326328),(1775,9150670547930928717944),(1778,136354877857879),(1779,108202919607636519910301769),(1780,107598678058758090038738980),(1782,106389936675054052161806368),(1783,725163654659670032),(1788,111225787599528250737033264),(1793,127008023134343),(1799,15436906723),(1805,106389051217824415410806801),(1810,17114800369),(1814,107599010100150317097787465),(1815,1067478469435760772),(1822,139104932995273),(1832,16980582625),(1836,9335178533710866424028),(1838,2039913),(1847,97866803740807),(1851,131957436235919),(1853,90719978160261),(1858,12986944725439730024479),(1867,14430126287),(1870,139102650605716),(1874,1148544913002610895),(1877,1324083581899038729),(1878,2292169806060655839924442538180616),(1886,139102650998985),(1887,106389641527148872540037137),(1888,139102315061401),(1889,139102650605721),(1891,17114833145),(1892,1153060607593439420),(1894,42540468476323464228437028212485521542),(1898,1026935627428962436),(1906,13577312605488242302993),(1909,1144031963700273247),(1913,140204713017569),(1915,120960708747417),(1916,72845344589573134576918664),(1926,125908847091913),(1928,13490135173),(1930,1360019),(1934,8892375602350102446216),(1943,13221699717),(1944,14429528199),(1955,8486204919017993150497),(1967,1859774),(1971,123705729687700),(1980,9408956492908697215096),(1983,309519165702405850142901272593),(1987,9408979020801432109213),(1989,1121528257067221088),(1998,14093884491596093382687),(2010,13577312604388730871825),(2013,1153061709319626942),(2017,9150666049822886010953),(2018,9150490368207477612664),(2022,74962108724252676436459620),(2048,67797767473017683897890856354648948765),(2049,16979828883),(2066,500914421684384458613345004665379018375214),(2069,9372026958370261155984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739443 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3af46b780411ba9 0x2a943c3899b056e 0x1065cc89790362 0xd9c15bc7ab06d1) (w 0x3a5c1678b651c06 0x1db407d808109f2 0x136426d89a304c2 0x2a9416e8261898e)) (q (w 0x3af414540418082 0x3ec0b38bab1ade 0x136c16e87871336 0x10626389790082) (w 0x131c07d8e03059d 0x9c429580408517 0x71c2c8824a8083 0x92e5cc814915da))) (q (q (w 0xcc0de86ab0945 0x2bb40e38af90f7a 0x92e1258b990072 0x3a60088e0f01d1) (w 0x235c74b8ebd1e1a 0xb3e26380b5022e 0xf7409b819306d1 0x3ec08481670782)) (q (w 0x268c12582cf0406 0x131c5d58d7716aa 0x14ac13880410072 0x31c463540418b4e) (w 0x14644aa424b91ae 0xc54263897904e3 0x14ac0208aa30a6e 0x9c62638270859f)))) (q (q (q (w 0x1d5c1d880330fa9 0xadc3ea42438486 0x2eac6bb82430eb6 0x90e01c85a70a56) (w 0x90a15bc2330eb1 0xb3c16582cf0082 0x9a4173830a8083 0x102121cb9906ee)) (q (w 0x41c4a640418626 0x41c4b742cf92e2 0x19cc4ac42e39296 0xbb64688fb485cb) (w 0x71c3de855f0065 0x1ef41b38b990eda 0x1d72019c4c70eda 0xbce01c825184a2))) (q (q (w 0xb220bbc17714c9 0x298a164c7c90626 0x206412243079ca2 0x299c53586b50376) (w 0x80c728830714e2 0xc4c01c81770066 0x1de4194886d0592 0xce0ae80410a56)) (q (w 0xb2a0bbc3151295 0xc544a641bb8626 0x5dc15182390593 0xb920bbc5630692) (w 0x161c5b28177062a 0x2d5409585850afe 0x57401c8bab1aee 0xcc77b81bb0246))))) (q (q (q (q (w 0xda019c0410a56 0x3a2009c0390026 0x235c74b8f0d0762 0x2d544d180b5022e) (w 0xde01c84c71aee 0xc3c05f821b0485 0x14ac01b40b59ebe 0xdac1b440bf8066)) (q (w 0x298c01c8a65048a 0x1d741038a6b0406 0x29c4580808c81d3 0x1ee03d831301d2) (w 0x3ec2e08167026d 0x2365d58b550eb6 0xcc05f807b0626 0x29ea019c0410a56))) (q (q (w 0x30c2b183c304de 0x26c427c8c6b1336 0x2a7416c8aa5098e 0x2fe01982dc80f7) (w 0x8f42e684a70419 0xe5405f40c38f9a 0x3a6019804114da 0x4208bcc590945)) (q (w 0x1f340108545002e 0x1dc436e801a802f 0x357401d8e590516 0x16143e6801903c6) (w 0x1a8406185bf0afe 0x11ac5cc8017041a 0x1e6400b820d028a 0x380c03d8a86802f)))) (q (q (q (w 0xe5a00dc4c700a2 0x5c00d402183aa 0x2fc074852b002f 0x6e020803314da) (w 0x1a4c12f82af02c9 0x31ec62c874d0306 0x54c1168a87166a 0x64263879904b2)) (q (w 0x2e64635899b06e6 0x266c02981a50077 0x158c2c28589041a 0x2fc1a3804114da) (w 0x3a44bc801b1546 0xe4a028cbab0066 0x3f0c0cb811b1096 0x2a1c105828b14f6))) (q (q (w 0x6941b982cd0e9a 0x1624106899b00a6 0xd1c2b185850afe 0x2a7400c8a4b098e) (w 0x6c55180511756 0x29b405f80e912f2 0x2a9200dc0410066 0x29b400d805185b2)) (q (w 0x252a00dc0410066 0x3944091403383d6 0x6b440240418b4e 0x156c2a4801080a7) (w 0x2fe6e1896680f7 0x30e0a48ddb0361 0xf1a074cb9904d1 0x2e6420241499732)))))) (q (q (q (q (q (w 0x5de5cc8c0c82cb 0xdda0d8cb99042d 0x2e647c341e39732 0x82e5cc84a083d7) (w 0x107a106cb9915f9 0x2e641bd42179732 0x75e5cc81d6845b 0x9fa11ccb990731)) (q (w 0x2e6405d423d9732 0x33e5cc80ce8177 0x2c6a0e3cb99038d 0x2e6405c42459732) (w 0x5ae5cc816a8173 0x5020c1cb990305 0x2e6419a41419732 0x95e5cc825684d3))) (q (q (w 0x8120f9cb9903e5 0x59a137c36705be 0x38c467427f81f6 0xe242d9428b8dde) (w 0x6c3a680e31132 0x2a1c24681b905ba 0x3a5c1d040e3875e 0xb7426388d704c2)) (q (w 0x29b452580e3154a 0x7fc0ee4261953a 0x2140ed86690452 0x235c03c8221026e) (w 0x9843ec8141012a 0x25e416e80e3154a 0xc4c5368a9d1496 0xf8c1c282d480f3)))) (q (q (q (w 0x13fc1238616812b 0xc345c18735012a 0xb741118f15061e 0xaf203cc31300f2) (w 0x7cc03c40958b2e 0xa2a03cc31305ba 0x2a1c02886b50e9a 0x24bc24882c5075e)) (q (w 0x2a7452582dd0042 0xaac124405180f2 0x59c81583e3026a 0x3c54187830d07be) (w 0x88c0d8802104f2 0x96403c82dd00a2 0x14603c801900f2 0x7342a780171549))) (q (q (w 0xa9a00bc2dd00a2 0xe8455284db0626 0x131c4bc80510186 0x724575407985ba) (w 0xe0c1b5892f0622 0x14844cd8185091e 0x6e452587870e9a 0x31ac02e887b12f2)) (q (w 0x3a5c03c8aa30ac6 0xb7446b8bab098e 0x29420b4079950e 0x4dc0a081db0462) (w 0x2c040178313014b 0x3cc402e8079154a 0x14446b8bab18d6 0x5c02eca6d05ba))))) (q (q (q (q (w 0x158c01d8aa4802f 0x26c416c83851d2e 0x2a8c16e84c71756 0x8449781b5002e) (w 0x1744bc834700a2 0x54c16e401785ba 0x5e1898051002e 0x1b7435282310e15)) (q (w 0x23c0c1821b0486 0x259c18982ff0232 0x266c17f83831bbe 0x5c0288aa50002) (w 0xee4bc834705ba 0x20415280a512cd 0x23c5808183012a 0x5c1f680510232))) (q (q (w 0xc4c536803b05ba 0x5c00c80171b5a 0x4cc07b8166802f 0xbc5d54019826e) (w 0xb74083824b0e7e 0x309c4cd402f802e 0x3b0c0838aa30fd6 0xee552801705ba)) (q (w 0xb72017ca6d005e 0xbc189801704e6 0xbc0e88356805f 0x29b2017c01705ba) (w 0x44c138403b8076 0xb7409384c71d4a 0x54c01d802f002e 0xbe189802f05ba)))) (q (q (q (w 0xb740178395002d 0x1362017c203002f 0x37c2ae811105a2 0x131c00b89531d3a) (w 0xdc74b82048077 0x256400b84c70076 0xadc0194037862a 0x256401b87d512ae)) (q (w 0xa44a7894d12a6 0x169c00b8039062a 0x1db4263826e8067 0xcc00b87bd056e) (w 0x235471680528067 0xd0c1a888a91582 0x2fa46e9889b113e 0x1a1c2ea848d0a1e))) (q (q (w 0x24440ee88d6806f 0x37e44d481ef055e 0x23f445588d50126 0x252c3438dc111f6) (w 0xcc4ab8743005e 0x25344a98625091a 0x5c01c801b062a 0x80c520402f8626)) (q (w 0xee18a89448067 0x3944095402f805e 0x20ca028c02f002e 0x26c456d893706e6) (w 0x25641a48be511ea 0xe418a894d1292 0x14e15181230e86 0x14c18a8c611291))))))) (q (q (q (q (q (q (w 0x5c00d802f00a2 0x45c35681a28037 0x31c41028c5907ba 0x4dc6358e970326) (w 0x3b041b488d71756 0x59c1018039098e 0x8dc00b801b055a 0xbe00b815f002e)) (q (w 0x1d6c04685b91755 0xc4c00d8017005e 0x6ec18980170212 0x1e1c4b84017802e) (w 0x221c555401b9326 0xf3c126803f0e42 0x12145a4402f8ad6 0x3de405c403f8196))) (q (q (w 0x7ac6e24051827a 0x17660f82d480a7 0x18203cc3d50179 0x33841ed822b0e6a) (w 0x1f9c09a80fb16d6 0x26f4561829480c3 0x1adc5af40818a6e 0x23637886ef0576)) (q (w 0x4ba04ac1070261 0x1c444d40a582ce 0x1c624685af10fe 0x2e61e4862d1789) (w 0x16d444c83130541 0x2f6246856b0372 0x24bc6f780890129 0xa8444c8bf51d0a)))) (q (q (q (w 0x12342d3802d0ad6 0x292c52e8801150e 0x2a1c05e831312f2 0xafc16e8a9d1002) (w 0x29740168a4b154a 0x40a04ac5a7002e 0x4bc05980bd81f6 0x11fc0e4808901b2)) (q (w 0x3742da82af125e 0xcc442488990726 0xb45258aa50ad6 0x2d453d40b38b4e) (w 0x2dfc4988d0d0c32 0x4ba05ac30f042a 0x72404480c3817a 0x2d444c80dd125e))) (q (q (w 0x2cc1b5830f0442 0x266c5518153150e 0x6e41a38787044a 0xb45258aa50ad6) (w 0x2542d3801714ba 0x307c05240b385ba 0x32e08380b58386 0x37406fc3b9125d)) (q (w 0x32c4cd83591132 0x292c552856b020e 0x169c00b8a5d005a 0x2ce059897905ba) (w 0xb740598153150d 0x1ea04ac313012a 0x3be405f40b393b2 0x41c069817d05a6))))) (q (q (q (q (w 0x2ce2d380b305ba 0x4c205fc1070269 0x70c60f81071f8a 0x38e37d89ea81a7) (w 0xe846b58b8512cd 0x64c0c781851546 0x1e41878b8306d6 0x4dc07d8b6b0442)) (q (w 0xafc0478385026a 0x5c52e80950ad6 0xb7455287871336 0x377c07140798626) (w 0x2dac3eb8aad07aa 0x3b240b68ad3010e 0x15747609003056a 0x1fac0008aa3067a))) (q (q (w 0x34c17c81071336 0x2a9404a807912f2 0x62a000c5a705ba 0x305c0ad82310df2) (w 0xb9c39881411b2a 0x88c1c0830b05d2 0x12da03ccb070436 0x1e47bc80a70216)) (q (w 0x51c0a0808303fa 0x416e831300f3 0xebc02c8fc28107 0x24204aca9d1496) (w 0x3b9461786b306d6 0x29e0878a868123 0x1db43dd86b308fa 0x34e52585a7005a)))) (q (q (q (w 0x1f643a181e505ad 0x2af42b680d31546 0x3a1404a889916fe 0x266c54e802d091a) (w 0x5c52e8a4b0106 0x19a2069c5a70002 0x62c0228223077e 0x42c0fe809f0492)) (q (w 0x1c12022c2290112 0x7a45e284c50242 0xf2455482090de6 0x15b42d3802d1462) (w 0x2af4525848d14ba 0xf846ed81a2813f 0xba4143828316d6 0x11418682490e6a))) (q (q (w 0x224069845b0452 0x214c1a38091125e 0x88c44f88d5114a 0x16453d82551546) (w 0x218c04a809f150e 0x12347428899113a 0xb74041899b0372 0x29740168a4b0002)) (q (w 0x11654e85a7002e 0x404a809f014d 0x3a1444c889d10c6 0x169c0168a4b091a) (w 0x20c4cd81b9153a 0x922053c01714ba 0x11e404480d5050a 0x376c09482af125e)))))) (q (q (q (q (q (w 0x116c0678b13185e 0x2a8c02280a706d6 0x88c02c8a7b04aa 0x218c04a809f150e) (w 0x229444c889d10a6 0x454e848d1d0a 0x6e42d3802d1496 0x20c4cd856d068e)) (q (w 0x11616e801714ba 0x6e429b816315f5 0x1ecc3668dda814f 0x34e3df876d03ae) (w 0x3563df89fb0281 0x85c366840902ed 0x2a8c3df80d51bb6 0x2a1c6f283c9014e))) (q (q (w 0x292c0008045018e 0x266c2b685a7005a 0x11600b8a5d0106 0x27ec7078bb301d1) (w 0x376c04386cf187a 0x1db43d48fbb17e2 0x112041c13d0f7e 0x35047da40458626)) (q (w 0x1db454e85a70122 0x33c18740878002 0x88c1dc892f010e 0x218c46a809f150e) (w 0x226444e889f10a6 0x266c0d78e85114a 0xb42ae81070196 0x1144bc85a714ba)))) (q (q (q (w 0x2545258a9d091a 0x21e00b800105ba 0x26a449781070771 0x27c543805914f6) (w 0x227444f886311aa 0x266c0d78e851132 0x2540438aa300f2 0x2974016800105ba)) (q (w 0x1144bc85a7002e 0xc4c5258a9d091a 0x1462ae805080f3 0xb7403f809d0165) (w 0x1440e0892f0342 0x25e403c81af1336 0x14a028c001008a 0x85422240538aba))) (q (q (w 0x1fe0c582490c32 0x3d430f83ab1bd1 0x7bc0ff82f714f6 0x3f32043c2dd024e) (w 0xfe45e283a70c3e 0x21c03f80630482 0x1ca4390877d0d0a 0x218c0a084ed0462)) (q (w 0x1fcc4548ac1157a 0x226444e811f0242 0x386c60c88a51136 0x1d0c2d3802d091e) (w 0x37940298aa30692 0x1e40638a870792 0x266c2b68a4b0002 0xb7402289790196))))) (q (q (q (q (w 0x41c06f801714ba 0xc4c16e804512f2 0x1cc028805c80a7 0xe040ce84ab0146) (w 0x25e40d7899b0002 0x7044978079008a 0x30a022c2dd00a6 0x3c440a340519782)) (q (w 0xa1c14181a280a7 0x8a411081dd061a 0x23c09a8141017a 0x2f426b807680bb) (w 0x23c02e8ddb026a 0x17405f81da80bb 0x176047813700a6 0xbdc031c1ef03b9))) (q (q (w 0x3bc05e822905de 0xd243a284110282 0x23c09b805303b6 0x23ec45589010fe6) (w 0x2a8c3438979073a 0xb742d3800100ba 0x2a74022805f14f6 0x11416e808f017e)) (q (w 0x28405e40018626 0x40478119026a 0x376a000c2dd008a 0x116c0678409042e) (w 0x2022c0d30106 0x9fc09b40018626 0x50a029c1cb1ece 0x455284af06e6)))) (q (q (q (w 0x3bca02ec01714ba 0x235402e809505d6 0x292c54e8849109e 0x29b4029899b002e) (w 0x9a202ec2dd0002 0x6f44fd83450446 0xdac55287c11716 0x153c02e8c2f01fe)) (q (w 0x25e40d28347153a 0x29b416e80531336 0x19c027405d8002 0x218c07282f707f6) (w 0x212c42688511072 0xdac2fb8c2f074e 0xc3c14082db0e6a 0x11c1108249061a))) (q (q (w 0x3bc05e826b03fe 0x6941a381350282 0x2a1c1e485db0922 0x1d0c5258a3100b2) (w 0x2a8c68d8aa5012a 0x75449782c5068e 0x69452e8a9d026e 0x453680531336)) (q (w 0xe42027c01705ba 0x65c61780bd06d6 0x26a446d88d110a6 0x2a9404a804f14f6) (w 0xb1402e8aa31a36 0x297409b81d5125e 0xd1c00b8a4b153a 0x14c4cd8979034a)))))))) (q (q (q (q (q (q (q (w 0x13e0008a6d05ba 0x50412d815909b5 0x2a8c68d8059954a 0xba408d85bb01da) (w 0x13c0b380fb0996 0x29744bc8347034a 0x14c4cd8a9d002e 0x13e16e800114da)) (q (w 0x29b402781d10031 0x18200cc2dd0002 0x334c5518a870a9e 0xb140d0899b04c6) (w 0x13e09b81d5125e 0x1f0439b89fb03d9 0x176055854f139a 0x212c2958d51047d))) (q (q (w 0x18641b583931efe 0x8840508b83061e 0x4dc0d08135017a 0x2a8c34382c5011e) (w 0x24bc0278aa500ba 0x4dc53d81d5068e 0x5c52e80ab00a6 0x9744bc808f153a)) (q (w 0xb740008a6d0032 0x97c0a283c08033 0xc3c00f8bd1022e 0x4d405e82211706) (w 0x4dc0e88053070a 0xcc44248393055e 0x12bc1b9857b150e 0x29740228025154a)))) (q (q (q (w 0x14c4cd8019002e 0x7444bc83470342 0xb740008a6d026e 0x5d400f40259496) (w 0x316468d82af0492 0x6400b8a5d154a 0x1d9c19640459336 0x379c30182990182)) (q (w 0x175417b883716fe 0x97c1248a7b03de 0x9ac11882db0c32 0x1140a0830d010a) (w 0x8841e4830f06d6 0x2f45438de5008e 0xe1409a815301de 0x6400b8a5d1522))) (q (q (w 0xd1c0d080531336 0x29b409b81d112f2 0x1163a182dd0002 0x14e415c881b015d) (w 0x15ec56f8d1b121e 0x2a8a027c37311ee 0x965258025008a 0x206c058867f1695)) (q (w 0x14c429c82b30572 0x1d8c68d890f120e 0x6ac1b988f715be 0x164022c3490e86) (w 0x2a8c09d81d112f2 0x24bc2dd80ed0266 0x22407d84cb05d2 0x14c4cd802502ce))))) (q (q (q (q (w 0x5c52e8a911462 0x9616e800114da 0xc641878c590425 0x2bbc02b80bd0442) (w 0x23c78e8f2f026a 0x4640008a6d05ba 0x3b3202bc019004a 0x1f1c0a080a10462)) (q (w 0x46400b815300ae 0x9400c84ad053a 0x9640008a6d05ba 0x2f52000c00114da) (w 0x663a183530a6e 0x25c44be880112d1 0x2004490402592ee 0x24b44948933124a))) (q (q (w 0x20044a240579246 0x20451e405992a6 0x17652d8a6112d6 0xe418a80591299) (w 0x1c452740598b06 0x14dc1128a8b1542 0x5c02e802506a6 0x17e3a180010072)) (q (w 0x25ac51e848d0031 0x1862b5876314b6 0x400b80590249 0x400b81250096) (w 0x297c030805c80b3 0x12f454f405d94c2 0x401c856b00be 0x80a02fc01700ba)))) (q (q (q (w 0xdc7568a7f00de 0x2a9c1e486250a6e 0x2a2c51c8aa1149e 0x174012805f12b2) (w 0xde0008039002e 0xd8c51e850f128d 0xde00b803700bf 0xdc030c04b14a1)) (q (w 0x19e0d0801700b2 0xc4c1b583850655 0x214c56d8c2f1412 0x724452889900ae) (w 0x2004246801b0b6a 0xd1c3a7856b0342 0x1540048039004a 0x6e0008067002e))) (q (q (w 0x37430c89951131 0x26640e480570eba 0x1e1c2b5801b150a 0x19c02a8009004a) (w 0x6e0008039002e 0x72402b8e5d15ed 0x290c524898b0d6a 0x942b587870036)) (q (w 0x15400080390012 0x6da00dc01700ce 0x68c428852b1142 0x78c11e8c2f0502) (w 0xc34187824906d6 0x90409a80bd0442 0x6840ed80570626 0x4b43ae83471542)))))) (q (q (q (q (q (w 0xe402a8009004a 0x403380170036 0xc4c40f81e880df 0x218c37980230016) (w 0x47c0908899113a 0x267c44285b5178a 0x189403781c91dd6 0x2a8452783c9091a)) (q (w 0xa40d0801b1516 0x401c8009024e 0x6e00b806700aa 0x93c10a83e7119d) (w 0xdac3ae8619061e 0x262c0e480571646 0x1ad41a387870ad6 0x14045218a49149e))) (q (q (w 0x2401281a10036 0xe400b806700aa 0x6e00082370002 0x25ac4a381b300b9) (w 0x16401b405d80be 0x25144008958806f 0xdc0d98f4712a6 0xe400b805d004a)) (q (w 0x5c03080590002 0x1d741898198804b 0x6e00d80250002 0x9600d8ec70001) (w 0x77a01bc08900a1 0x23545118173071a 0x1d943b3868f16fe 0x226444f87190e3e)))) (q (q (q (w 0x16dc00c8be7018a 0x6cc3a183530a6e 0x297c246805f0c4a 0x15450b8a55128e) (w 0x401c801714b6 0x16601c82c880a3 0x2dfc46a82910c01 0x227c2b48173071a)) (q (w 0x1d9c347868d1132 0x2f9c2db80710e3e 0x6629b801900d2 0xa44ab874306a6) (w 0x1d441e48625062a 0x6e4246850100b2 0x9402880010546 0x1d74189823280b3))) (q (q (w 0xe4544825514e6 0xe140a3405d8a02 0xbdc114806280cf 0x76c07780bd05b6) (w 0x664208830d0fe6 0x3a1410a88a50282 0x1d14033899d088a 0x1234280823314fa)) (q (w 0xc4c000875d0c4a 0x14400d805d068e 0x18e0008059004a 0xd1c03187430031) (w 0x123409380290a02 0x17431283c90ea2 0x4012805100b2 0x95c0ad40198372))))) (q (q (q (q (w 0x1cc417382e90f76 0x266402ecb0b0702 0x1d4405385630ada 0x645428a9f1996) (w 0x5c028850100b2 0x94000801b0072 0x15b402e895a8033 0x3aaa028c0390ac6)) (q (w 0x23414888210582 0x24c443188d510de 0x16d444c889d113e 0x1404034803f178a) (w 0x18941e48751091a 0x4cc5e080bc807f 0xfc0d082fd0682 0xd2402880710a66))) (q (q (w 0x14043a18315126a 0x25c44bd896512e6 0x5c00c896b12ee 0x9400d80010072) (w 0xde0e480368033 0x158c2b6805d1315 0x122c054403f8072 0x24c2d982f503ee)) (q (w 0x2dfc45588a101fa 0x23d447d88ff102a 0x2fdc13d839d1202 0x19c101898b1482) (w 0x1d0c01c8a43148a 0x6e4524853706a6 0x400b8a3d007e 0x29344b483130076)))) (q (q (q (w 0x66012801b0032 0x6600c801700c1 0x6600c83b70001 0x25644cf80371265) (w 0x9608480008037 0xde00080410031 0x251a01dc0410001 0x98c545403f80aa)) (q (w 0x29cc0298c611326 0xe44a680390406 0x5c01f83470002 0x74c01089268083) (w 0x252c02989910af6 0x2bc2028c751081a 0x2dc4d589cb10e2 0x233c4548ac116fe))) (q (q (w 0xb1419c81a911a2 0x175434380211266 0x3184028895914fe 0x1d443a180290406) (w 0x104028c6250792 0x5c01f83470002 0xec12c80010a2a 0x1b92020c3150032)) (q (w 0x48409f80310566 0x5bc4838693023e 0xdcc0d2804f008a 0x24b43b1857b11ee) (w 0x14c0108f8b1332 0x1d4454683470b4e 0x29e42ea861f0e86 0x96401c8a850406))))))) (q (q (q (q (q (q (w 0x10452489530076 0x5c18a8029007e 0x92010c0190002 0x8600c802104b2) (w 0x31844b7840d12f9 0xf2401c89710406 0xe44b8801712d6 0x4244b440318002)) (q (w 0x6401b80010062 0x66189802112ee 0x4d2010c12514bd 0xb3c801803182ce) (w 0xe45448315129a 0x70c052403782ba 0x2564172899f0512 0x1062ae815d038e))) (q (q (w 0x200427988850ac6 0x1bac35980ba808b 0x205c4fd8685119e 0x6c3b687bd15da) (w 0x140402281af0382 0xf243128801091a 0x240c7ce40458aba 0x18644c58057049e)) (q (w 0x1d740e181cf0d6a 0x59c7638139149e 0xe44a29003020e 0x400c8021006e) (w 0x13e00b8315044e 0x65407c81710265 0x113422b8e7701ae 0x1674116801117e2)))) (q (q (q (w 0x2be40d080390b9e 0x8342ae89fb15da 0xbc2008c76d0f7a 0x102008c0110852) (w 0x2a029c5630ada 0x207c37984c50046 0x2af40f488631552 0x16d40248899113a)) (q (w 0x123431283c9178a 0x4400d400b8a02 0x6840d781c10082 0x200402280530016) (w 0x42402740118052 0x6401080370022 0x5c18a82270002 0x293400584f28023))) (q (q (w 0x26740d7856d0212 0x444ab8107016a 0xdc18a8029044e 0x5c00080210032) (w 0x41c01840118626 0xc544a990030626 0xec00c8011153e 0x2e00588848023)) (q (w 0x6e0a68ae701e5 0x189407e8b3b033d 0xb3c05a89928043 0x8e0ae8039129a) (w 0x34341ff86b91d55 0x23ec5bf88631b22 0xf242d58dc111ea 0x262a01bc687091a))))) (q (q (q (q (w 0x267a01dc9450196 0x5744ac82e5016a 0xb8c05a89908083 0x24da022c15d1296) (w 0x13840838111028e 0x208401b8dd30a56 0x1ac1d383a90dc6 0x10410180450baa)) (q (w 0x6c1e483490052 0x4011803b0c4a 0xfc113856d0ad6 0x4400c8315002e) (w 0x642b6803b0a02 0x5c18a803f044e 0xa40d7800a806f 0x18640cb8a728017))) (q (q (w 0x3a1444d875d0406 0x57401c82cf0046 0x80c02240238692 0x220404d838c8083) (w 0x2aa40bf81f50fc2 0x194260823b008e 0x21bc27084d901de 0x1ac01083a70756)) (q (w 0x6c02085d50d0e 0xf24312852b0a66 0x8c3a8800b00e2 0xa43a1848d02c2) (w 0x226c133400b8692 0x186c0ab81971242 0x251401d81070066 0xe41a4800b1486)))) (q (q (q (w 0x4401f80190002 0xdc00b8315044e 0x65c17689208017 0xcc30d868702ae) (w 0x14040838a430692 0x401c800b06c6 0x89c008803f0032 0x40848017062a)) (q (w 0x12a4018400b8626 0x6bc2b681910a56 0x1d443a180b51332 0x254c08380110692) (w 0xe45428ccb0032 0x2c52485010002 0x5c18a8227007e 0x2e00083b70626))) (q (q (w 0xe544a680511289 0x5c1a48315007e 0x4400c80010072 0x96400540118016) (w 0x2c12c80250022 0x441ca82a28023 0xaa005c0190016 0xb2c00540118a0a)) (q (w 0x12542d740018002 0xc5c18980008017 0x29440038a708003 0x36444168c78800f) (w 0x6600084d0802f 0x6e000803d0535 0x34200ec0190039 0xb840fd80e7043e)))))) (q (q (q (q (q (w 0x6405640218002 0x8c19280208047 0x4e009816a8047 0x2c343ae40258312) (w 0xae01c894d1002 0x644aa831f0041 0xb8401240238046 0x40d340258002)) (q (w 0xfc00982028063 0x8c170821f0ea6 0x41ba40338002 0x41708012806f) (w 0xee4f480228027 0x15b422282350171 0x12344ac8037126e 0x18b401d89530056))) (q (q (w 0x89c161894d0a02 0x176c001831f0066 0x9643a9801b0072 0x84170821f0026) (w 0x13ea009c0010046 0x4180401b848a 0x8e000819a8043 0x7e2015c0010609)) (q (w 0x408040338002 0xf600081148077 0xd2a01fc00105c1 0x459f40418002) (w 0x11e0008364808b 0xf12024c0010779 0x40a4404f8002 0x14e00083d280a3)))) (q (q (q (w 0x22a02bc00102c9 0x417d40598002 0x186000840a80bb 0xe6a031c001085d) (w 0x422440658002 0x1a6000845280cf 0x1182035c00108b9 0x4082406f8002)) (q (w 0x1ce000820a80e3 0x13ba03bc0010301 0x414b40798002 0x206000823880ff) (w 0x782041c00109e1 0x427a40858002 0x22600080cc810f 0x322045c00102a9))) (q (q (w 0x4086408d8002 0x24600081f0811f 0x94a007c001001d 0x410040938002) (w 0xe0008002812b 0x9b204dc0010319 0x41fb409d8002 0x28600083b4813f)) (q (w 0x9d2051c0010389 0x40fd40a58002 0x240038a6c8003 0x84404540079292) (w 0x18c0ac825b0666 0xb52004c01300d2 0xb5202ec07900ba 0x82031c03b007a))))) (q (q (q (q (w 0x172034c03d012a 0xc3c10d822100a2 0x17601f80a303c6 0x1a416a803b00fd) (w 0x992000c03f0002 0x43cc8031003a 0xf404a802a8063 0x162015c07905aa)) (q (w 0xee3b1860706d6 0x1e6411b82cb0061 0xc40128000807b 0x15418f8946804b) (w 0xc43a98001004a 0xc600a8088804b 0x114038805d0821 0x94044803112aa))) (q (q (w 0xa4c08c83028063 0x26402b8a410436 0x37b202ac013007e 0x38400b886b0016) (w 0x2dfc45080051032 0x1afc56080eb157a 0x238c476836d0cee 0x1d54628816911ca)) (q (w 0x15ac3a7861d0baa 0x2e39d85030ec6 0x29e44b780551295 0x15ac16b80290016) (w 0x4c3b185030e76 0xe1405082d48017 0x5e0098a730126 0x14e01f805300ad)))) (q (q (q (w 0xfc111804f0611 0x1de4047805312e2 0x140c39d856b05ae 0x2e00580ad0ec6) (w 0x2c02ac01912a9 0xaa005c0250062 0xae10d822100a2 0x2a8c02ec03f061a)) (q (w 0x2a038c00b0646 0x1f404640798646 0xfc0108119003e 0x1f629582930436) (w 0x13847178ed51729 0xcf4013852b00fa 0xcc02b80230526 0x4c01f802500d2))) (q (q (w 0x1d040df82d712f2 0x1f4c03c8a7b153a 0x4403887790ec6 0x942b587990016) (w 0xcdc044400b8026 0xe14084809c80d3 0x1d4c034895300e3 0x1da421f800e80d3)) (q (w 0x15c21d837d0986 0x7a007c03f02ba 0x13c031822100ea 0xa3444c85b1001e) (w 0xdac07884810662 0x293430f830b043a 0x6fc01f81090baa 0x29f454a8a351512))))))))) (q (q (q (q (q (q (w 0x4c10380390ad6 0x3e0128011066e 0x1a4007805d153d 0xf4005400f8016) (w 0x842005c00f0ef2 0xfc04380491cf6 0x22400a8955008a 0xc7c00980250016)) (q (w 0x5e4048400f8016 0x26c4aa401f994e 0x94016c02d0a06 0x9c0218cb4807b) (w 0x21c02481870422 0x1d04022803f0006 0xf41908a7b12aa 0x3c0058013004a))) (q (q (w 0x842007c00b063e 0x1cdc04180278092 0xf600987e709b6 0x10e0478e3d12a5) (w 0x27c01ec78b0079 0x10c71e89530eb6 0xe41b782508087 0x2c04480430026)) (q (w 0x1e2c0484043801e 0x11c02480230422 0x116009875b007e 0x10e005831f0085) (w 0x1e643ae8661046d 0x11e0218779001e 0x20404682c71315 0xfc0438e6f030e)))) (q (q (q (w 0x17c520808f0e82 0x13e00984e30a02 0x23c04e80850269 0x244108405f8ea6) (w 0x1ac01d80490a56 0xfc16b89350066 0x17c4a580030e82 0x15ac3a78047009e)) (q (w 0x1d8c007800b004a 0x2c18f80130086 0x3e10789548017 0x29f201dc3231545) (w 0x10e0098a7b01b6 0x86448488830239 0x4092023c04d1992 0xa3c023836d0716))) (q (q (w 0x16c4412852b00e6 0x226446790010ace 0x186c35a89e5005e 0xbe05180030ad6) (w 0xaa45258c0301b1 0x11fc039829f091a 0x16d40ec892f0a56 0x22640f18ebf0b62)) (q (w 0xbc54382a10612 0x28c5188a9112f2 0xec00a806f0056 0x1d3c01881270022) (w 0x2c36f87d70ad6 0xc021803f0f32 0x292a015c02509c6 0x17ec400822f001a))))) (q (q (q (q (w 0x3600986df09c6 0x34017c077150d 0x540248211006a 0x3c044808f010e) (w 0xc7c009803f0f32 0x36012800b0056 0x5c281873b03cd 0x4c2b58a7b1296)) (q (w 0x6b40028096801f 0x2b0456d88a11af6 0x239447188ed0bce 0x1d3c002c27d0c5e) (w 0x1d0401487630ad6 0xb402a80158d0e 0x340058025001e 0x4c1918a7a801f))) (q (q (w 0x1d3c1588004802f 0x1d043b187790ad6 0x1b2002c0130d0e 0x86c011833d1a0a) (w 0xfc4bc80570066 0x1d04343800505ae 0x1d3c0078011002e 0x1d8c00580250ad6)) (q (w 0xc8453d4005801a 0xbc4aa400f8026 0x140c00a40118f32 0x15ac007814f0022) (w 0x2c0128005063e 0xe1404e4005801a 0x1d4c0388276801b 0x2004006894c801f)))) (q (q (q (w 0x1d4c01c800f07da 0x1d6c047803c801b 0x4c4a582f3013e 0x460478044801f) (w 0xfc02c836b06e1 0xe42b58011129a 0x22436f800d001e 0x1e6402e8236801b)) (q (w 0x3e00580050dbe 0x94007831f0019 0x1e641e580050016 0x12c002800b0dbe) (w 0x9640004005804a 0x9c0104005800a 0x1ec030400b8026 0x4b4043400d8a46))) (q (q (w 0x6a007c00512b2 0x340338b010012 0x2a004c001098e 0x3604f80a5003e) (w 0x4002808702a1 0x2552008c005025a 0x4400e80191c4a 0x5618f80008023)) (q (w 0x1240f640118022 0xfc4a98017811e 0x4418f80051542 0xbcc52540118002) (w 0x29ca00cc0010026 0x18f431986270072 0x19200dc0130002 0xfc7638955011e)))))) (q (q (q (w 0x23c00640218026 0xd72006c001007e 0x24d41b58537069e 0x252c4a4805300b2) (w 0xb040108089001a 0xe00980010006 0x14437f85a102f5 0x369c00f804108b6)) (q (w 0x2400580490296 0xdc050809f0126 0xe44aa808f010e 0x3c00e80190006) (w 0x400886df007e 0x418f800104b2 0x7400b89548007 0x2240078ec7007e))) (q (q (w 0x16c4684009802a 0x21c6fc81ef030e 0xfc00e895514f6 0xb0400d8007091a) (w 0x4c00880090006 0x1b7c1798001000a 0x4008800307da 0x964000831f0026)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  intro h28 h32 h64 h75 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,Z4041,Z923,Z923⟩,Z1844,Z2616⟩,⟨⟨Z180,Z3718,Z180,Z180⟩,⟨(R u85 Z1106 85),Z4148,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z2016,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z495 106),Z3879,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1338 u92 92) u122 122),Z2228,Z2901⟩,⟨⟨Z723,Z3962,Z723,Z723⟩,(R u91 Z1598 91),Z2411,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z4088,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 (R Z1888 u5 5) 37),Z2651⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u85 Z1159 85),Z4164,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2047,Z2793⟩,⟨⟨Z530,Z3906,Z530,Z530⟩,(R u32 (R u28 Z1412 28) 32),(R u101 Z2310 101),(R u57 Z2924 57)⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),Z2430,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z4106,Z1025,Z1025⟩,(R u37 Z1911 37),Z2667⟩,⟨⟨(R Z352 u69 69),Z3811,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1200 32),Z2064,Z2824⟩,⟨⟨Z622,Z3926,Z622,Z622⟩,(R u32 Z1504 32),(R Z2355 u42 42),(R u57 Z2951 57)⟩,⟨⟨(R u32 Z797 32),Z4003,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1761,Z2471,Z3293⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3653,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1066 85),Z4132,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1961 37),Z2690⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2862⟩,⟨⟨Z676,Z3943,Z676,Z676⟩,Z1545,Z2379,Z3105⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4021,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1810,Z2563,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z4045,Z927,Z927⟩,Z1850,Z2627⟩,⟨⟨Z184,Z3724,Z184,Z184⟩,⟨(R u85 Z1110 85),Z4152,(R u85 Z1110 85),(R u85 Z1110 85)⟩,Z2023,Z2765⟩,⟨⟨Z499,Z3883,Z499,Z499⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2232,Z2907⟩,⟨⟨Z747,Z3968,Z747,Z747⟩,(R u32 Z1608 32),Z2415,Z3199⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4093,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1892 101),Z2655⟩,⟨⟨(R Z294 u69 69),Z3776,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1169 85),Z2052,Z2797⟩,⟨⟨(R u28 Z573 28),Z3911,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u21 Z1449 21),Z2325,(R u57 Z2928 57)⟩,⟨⟨(R u32 Z783 32),Z3989,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1724,Z2437,Z3246⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u92 92),Z4110,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1932 101),Z2677⟩,⟨⟨Z386,Z3823,Z386,Z386⟩,Z1214,(R u121 (R u106 Z2096 106) 121),Z2838⟩,⟨⟨(R Z643 u5 5),Z3931,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1513 32),(R u106 Z2362 106),(R u57 Z3001 57)⟩,⟨⟨Z808,Z4007,Z808,Z808⟩,Z1773,(R Z2482 u108 108),Z3301⟩⟩,⟨⟨⟨Z156,Z3660,Z156,Z156⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4136,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1974 37),Z2694⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2179,Z2875⟩,⟨⟨Z696,Z3949,Z696,Z696⟩,(R Z1550 u96 96),Z2387,(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4026,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1815,Z2567,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z4049,Z932,Z932⟩,Z1863,(R Z2642 u123 123)⟩,⟨⟨Z190,Z3743,Z190,Z190⟩,⟨(R u21 Z1130 21),Z4156,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2030,Z2769⟩,⟨⟨(R u106 Z503 106),Z3895,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2242,Z2911⟩,⟨⟨Z758,Z3973,Z758,Z758⟩,(R u32 (R u28 Z1618 28) 32),Z2420,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z61,Z3528,Z61,Z61⟩,⟨Z990,Z4097,Z990,Z990⟩,(R u101 Z1898 101),Z2659⟩,⟨⟨Z309,Z3783,Z309,Z309⟩,Z1189,Z2056,Z2804⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z3916,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,(R u85 Z1478 85),Z2339,(R u121 Z2941 121)⟩,⟨⟨(R u32 Z789 32),Z3993,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u106 Z1749 106),(R Z2458 u64 64),Z3257⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1040 u92 92),Z4124,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1937 101),Z2682⟩,⟨⟨Z400,Z3827,Z400,Z400⟩,Z1221,(R u121 Z2109 121),Z2842⟩,⟨⟨Z648,Z3935,Z648,Z648⟩,Z1518,(R u106 Z2368 106),(R u57 Z3013 57)⟩,⟨⟨Z816,Z4011,Z816,Z816⟩,Z1785,(R Z2486 u108 108),(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z163,Z3666,Z163,Z163⟩,⟨(R u21 Z1081 21),Z4140,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1987 101),Z2699⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,Z1293,Z2193,(R Z2885 u64 64)⟩,⟨⟨Z703,Z3954,Z703,Z703⟩,(R u32 Z1562 32),Z2392,(R u121 Z3138 121)⟩,⟨⟨Z896,Z4030,Z896,Z896⟩,Z1820,(R Z2588 u122 122),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u27 27),Z4084,(R Z957 u27 27),(R Z957 u27 27)⟩,(R Z1868 u108 108),Z2647⟩,⟨⟨Z264,Z3758,Z264,Z264⟩,⟨(R u21 Z1142 21),Z4160,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2043,Z2777⟩,⟨⟨Z516,Z3900,Z516,Z516⟩,(R u28 Z1408 28),(R u37 Z2284 37),(R u57 Z2919 57)⟩,⟨⟨(R Z773 u75 75),Z3977,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2426,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z4101,Z1018,Z1018⟩,(R u37 Z1906 37),Z2663⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,(R u32 Z1196 32),Z2060,Z2813⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3920,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1488 85),Z2349,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u32 Z793 32),Z3999,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1754,Z2464,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1061 85),Z4128,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1957,Z2686⟩,⟨⟨Z404,Z3831,Z404,Z404⟩,(R Z1232 u96 96),(R (R (R u106 Z2164 106) u108 108) u122 122),Z2855⟩,⟨⟨(R Z668 u69 69),Z3939,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1533,(R u106 Z2372 106),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z826 u96 96),Z4015,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1800,Z2537,(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,⟨(R u21 Z1086 21),Z4144,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1999 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,Z1319,(R (R (R Z2219 u75 75) u108 108) u123 123),Z2890⟩,⟨⟨Z713,Z3958,Z713,Z713⟩,(R u91 Z1592 91),Z2400,Z3158⟩,⟨⟨Z906,Z4036,Z906,Z906⟩,Z1840,(R Z2593 u122 122),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4042,Z924,Z924⟩,Z1845,Z2618⟩,⟨⟨Z181,Z3719,Z181,Z181⟩,⟨(R u85 Z1107 85),Z4149,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z2017,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,(R Z1339 u122 122),Z2229,Z2902⟩,⟨⟨Z724,Z3963,Z724,Z724⟩,Z1599,Z2412,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),Z4089,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1889 101),Z2652⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u85 Z1166 85),Z4165,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2048,Z2794⟩,⟨⟨(R Z533 u27 27),Z3908,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u32 (R u28 Z1413 28) 32),(R u101 Z2311 101),(R u57 Z2925 57)⟩,⟨⟨Z779,Z3982,Z779,Z779⟩,(R u101 (R u65 Z1703 65) 101),Z2432,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z4107,Z1028,Z1028⟩,(R u37 Z1913 37),Z2674⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,Z1201,(R u57 Z2076 57),Z2829⟩,⟨⟨Z624,Z3927,Z624,Z624⟩,Z1507,(R u106 Z2356 106),(R u57 Z2953 57)⟩,⟨⟨Z804,Z4004,Z804,Z804⟩,Z1765,Z2475,Z3295⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨(R u85 Z1068 85),Z4133,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1969 37),Z2691⟩,⟨⟨(R u1 Z417 1),Z3858,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),Z2170,Z2863⟩,⟨⟨Z678,Z3944,Z678,Z678⟩,Z1546,Z2382,(R u57 Z3106 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4022,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1811,Z2564,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4046,Z928,Z928⟩,Z1851,Z2630⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨(R u85 Z1111 85),Z4153,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z2025,Z2766⟩,⟨⟨(R u106 Z500 106),Z3884,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2233,Z2908⟩,⟨⟨Z748,Z3969,Z748,Z748⟩,(R u32 (R u28 Z1611 28) 32),Z2416,Z3200⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4094,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1894 101),Z2656⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),Z2053,Z2799⟩,⟨⟨Z587,Z3913,Z587,Z587⟩,(R u21 Z1461 21),Z2329,(R u57 Z2929 57)⟩,⟨⟨(R u32 Z785 32),Z3990,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1728,Z2439,Z3247⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u92 92),Z4111,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1933 101),Z2678⟩,⟨⟨Z387,Z3824,Z387,Z387⟩,Z1215,(R u121 (R u106 Z2100 106) 121),Z2839⟩,⟨⟨(R Z644 u5 5),Z3932,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1514 32),Z2365,(R u57 Z3002 57)⟩,⟨⟨Z810,Z4008,Z810,Z810⟩,Z1774,(R Z2483 u108 108),Z3302⟩⟩,⟨⟨⟨Z157,Z3661,Z157,Z157⟩,⟨Z1076,Z4137,Z1076,Z1076⟩,Z1983,Z2695⟩,⟨⟨(R u65 Z441 65),Z3862,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1280 121),Z2183,(R Z2880 u64 64)⟩,⟨⟨Z697,Z3951,Z697,Z697⟩,Z1553,Z2388,(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4027,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1817,Z2571,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4079,Z934,Z934⟩,(R Z1865 u108 108),(R Z2644 u123 123)⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,⟨(R u21 Z1133 21),Z4157,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2031,Z2770⟩,⟨⟨(R u106 Z504 106),Z3896,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u32 (R u28 Z1405 28) 32),Z2243,(R u57 Z2915 57)⟩,⟨⟨Z760,Z3974,Z760,Z760⟩,(R (R u32 Z1630 32) u64 64),Z2421,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z991 28),Z4098,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1901 101),Z2660⟩,⟨⟨Z331,Z3784,Z331,Z331⟩,(R u32 Z1190 32),Z2057,Z2806⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z3917,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,(R u85 Z1481 85),Z2343,(R u121 Z2942 121)⟩,⟨⟨Z790,Z3994,Z790,Z790⟩,Z1750,(R Z2459 u64 64),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1041 u92 92),Z4125,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1938 101),Z2683⟩,⟨⟨Z401,Z3828,Z401,Z401⟩,Z1224,(R u106 Z2150 106),Z2849⟩,⟨⟨Z650,Z3936,Z650,Z650⟩,Z1519,Z2369,Z3052⟩,⟨⟨Z818,Z4012,Z818,Z818⟩,Z1796,(R Z2487 u108 108),(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z172,Z3668,Z172,Z172⟩,⟨(R u21 Z1082 21),Z4141,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1995 101),Z2700⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,(R u28 Z1299 28),Z2194,Z2886⟩,⟨⟨Z705,Z3955,Z705,Z705⟩,(R u32 Z1563 32),Z2394,(R u121 Z3143 121)⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1823,(R Z2589 u122 122),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z4085,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1869 u108 108),Z2648⟩,⟨⟨(R Z270 u5 5),Z3759,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1144 21),Z4161,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2044,Z2790⟩,⟨⟨Z519,Z3901,Z519,Z519⟩,(R u28 Z1409 28),Z2299,(R u57 Z2921 57)⟩,⟨⟨Z774,Z3978,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2427,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,(R u37 Z1907 37),Z2664⟩,⟨⟨Z335,Z3791,Z335,Z335⟩,(R u32 Z1197 32),Z2061,Z2814⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1496,(R Z2351 u42 42),(R u57 Z2947 57)⟩,⟨⟨(R u32 Z794 32),Z4000,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u106 Z1755 106),Z2465,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1062 85),Z4129,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1958,Z2687⟩,⟨⟨Z405,Z3832,Z405,Z405⟩,Z1235,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2856⟩,⟨⟨(R Z669 u69 69),Z3940,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1536,(R u106 Z2373 106),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z827 u96 96),Z4016,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1801,Z2541,Z3317⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,⟨Z1102,Z4145,Z1102,Z1102⟩,(R u101 Z2000 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z489 106),Z3876,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1322,(R (R (R Z2220 u75 75) u108 108) u123 123),Z2896⟩,⟨⟨Z718,Z3959,Z718,Z718⟩,Z1595,Z2401,(R Z3179 u64 64)⟩,⟨⟨Z920,Z4037,Z920,Z920⟩,Z1841,Z2594,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z4043,Z925,Z925⟩,Z1847,Z2619⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨(R u85 Z1108 85),Z4150,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2019,Z2753⟩,⟨⟨Z497,Z3881,Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),Z2230,Z2903⟩,⟨⟨Z736,Z3964,Z736,Z736⟩,(R Z1603 u96 96),Z2413,Z3187⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,Z4090,Z972,Z972⟩,(R u101 Z1890 101),Z2653⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨(R u85 Z1167 85),Z4166,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2049,Z2795⟩,⟨⟨(R Z536 u27 27),Z3909,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u28 Z1414 28),(R u101 Z2313 101),(R u57 Z2926 57)⟩,⟨⟨(R u32 Z780 32),Z3983,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2434,Z3240⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨Z1031,Z4108,Z1031,Z1031⟩,(R u37 Z1914 37),Z2675⟩,⟨⟨Z359,Z3820,Z359,Z359⟩,(R u32 Z1202 32),(R u57 Z2080 57),Z2830⟩,⟨⟨Z625,Z3928,Z625,Z625⟩,Z1510,Z2358,(R u57 Z2955 57)⟩,⟨⟨Z805,Z4005,Z805,Z805⟩,Z1770,Z2476,Z3296⟩⟩,⟨⟨⟨Z150,Z3656,Z150,Z150⟩,⟨(R u85 Z1069 85),Z4134,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1971 37),Z2692⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,(R u121 Z1271 121),Z2171,Z2866⟩,⟨⟨Z694,Z3947,Z694,Z694⟩,(R Z1547 u96 96),Z2383,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4024,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1813,Z2565,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z4047,Z929,Z929⟩,Z1854,Z2639⟩,⟨⟨Z186,Z3737,Z186,Z186⟩,⟨(R u85 Z1112 85),Z4154,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2028,Z2767⟩,⟨⟨(R u106 Z501 106),Z3885,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2240,Z2909⟩,⟨⟨Z749,Z3971,Z749,Z749⟩,(R u32 (R u28 Z1612 28) 32),Z2417,Z3204⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z4095,Z985,Z985⟩,(R u101 Z1895 101),Z2657⟩,⟨⟨Z305,Z3780,Z305,Z305⟩,(R u85 Z1171 85),Z2054,Z2802⟩,⟨⟨Z602,Z3914,Z602,Z602⟩,Z1470,Z2332,(R u121 Z2939 121)⟩,⟨⟨Z786,Z3991,Z786,Z786⟩,(R Z1734 u42 42),Z2444,Z3252⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1038,Z4112,Z1038,Z1038⟩,(R u101 Z1934 101),Z2680⟩,⟨⟨Z397,Z3825,Z397,Z397⟩,Z1218,(R u121 Z2102 121),Z2840⟩,⟨⟨Z645,Z3933,Z645,Z645⟩,(R u32 Z1515 32),(R u106 Z2366 106),(R u57 Z3010 57)⟩,⟨⟨Z812,Z4009,Z812,Z812⟩,Z1775,(R Z2484 u108 108),Z3304⟩⟩,⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨(R u21 Z1077 21),Z4138,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1985 101),Z2696⟩,⟨⟨(R Z455 u75 75),Z3863,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1288,Z2191,(R Z2881 u64 64)⟩,⟨⟨Z698,Z3952,Z698,Z698⟩,(R u32 Z1557 32),Z2389,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4028,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1818,Z2580,Z3330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4080,Z936,Z936⟩,(R Z1866 u108 108),(R Z2645 u123 123)⟩,⟨⟨Z258,Z3747,Z258,Z258⟩,⟨(R u21 Z1140 21),Z4158,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2034,Z2771⟩,⟨⟨(R u106 Z505 106),Z3897,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u32 (R u28 Z1406 28) 32),Z2276,(R u57 Z2916 57)⟩,⟨⟨(R Z771 u75 75),Z3975,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1659,Z2424,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z997 28),Z4099,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u101 (R Z1904 u69 69) 101),Z2661⟩,⟨⟨Z332,Z3786,Z332,Z332⟩,(R u32 Z1191 32),Z2058,Z2811⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z3918,(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,(R u85 Z1482 85),Z2344,(R u121 Z2943 121)⟩,⟨⟨(R u32 Z791 32),Z3997,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u106 Z1752 106),(R Z2460 u64 64),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4126,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1939 101),Z2684⟩,⟨⟨Z402,Z3829,Z402,Z402⟩,Z1227,(R u106 Z2152 106),Z2852⟩,⟨⟨Z657,Z3937,Z657,Z657⟩,Z1520,Z2370,(R Z3073 u64 64)⟩,⟨⟨Z821,Z4013,Z821,Z821⟩,Z1798,(R u57 Z2490 57),(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z173,Z3670,Z173,Z173⟩,⟨(R u21 Z1083 21),Z4142,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1996 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z481 u42 42),Z3873,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u28 Z1302 28),Z2195,Z2887⟩,⟨⟨Z708,Z3956,Z708,Z708⟩,Z1569,Z2395,(R u121 Z3144 121)⟩,⟨⟨Z901,Z4032,Z901,Z901⟩,Z1829,(R Z2591 u122 122),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z968,Z4086,Z968,Z968⟩,(R Z1870 u108 108),Z2649⟩,⟨⟨Z284,Z3760,Z284,Z284⟩,⟨(R u85 Z1156 85),Z4162,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2045,Z2791⟩,⟨⟨Z521,Z3904,Z521,Z521⟩,(R u28 Z1410 28),(R u101 Z2304 101),(R u57 Z2922 57)⟩,⟨⟨(R Z775 u75 75),Z3979,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u37 (R u1 Z1678 1) 37),Z2428,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z4104,Z1021,Z1021⟩,(R u37 Z1908 37),Z2665⟩,⟨⟨Z344,Z3792,Z344,Z344⟩,Z1198,Z2062,Z2815⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1500,(R Z2352 u42 42),(R u57 Z2948 57)⟩,⟨⟨Z795,Z4001,Z795,Z795⟩,(R u106 Z1756 106),Z2469,Z3291⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1064 85),Z4130,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1959 37),Z2688⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z2858⟩,⟨⟨Z671,Z3941,Z671,Z671⟩,Z1543,(R u106 Z2374 106),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z830,Z4017,Z830,Z830⟩,Z1808,Z2560,Z3318⟩⟩,⟨⟨⟨Z177,Z3694,Z177,Z177⟩,⟨(R u85 Z1103 85),Z4146,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z2009,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z491,Z3877,Z491,Z491⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2221 u75 75) u108 108) u123 123),Z2899⟩,⟨⟨Z719,Z3960,Z719,Z719⟩,(R u91 Z1596 91),Z2402,(R Z3180 u64 64)⟩,⟨⟨Z921,Z4038,Z921,Z921⟩,Z1842,Z2601,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z4044,Z926,Z926⟩,Z1848,Z2624⟩,⟨⟨Z183,Z3722,Z183,Z183⟩,⟨(R u85 Z1109 85),Z4151,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z2022,Z2764⟩,⟨⟨(R u106 Z498 106),Z3882,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u91 Z1378 91),Z2231,Z2906⟩,⟨⟨Z746,Z3967,Z746,Z746⟩,(R u32 (R u28 Z1607 28) 32),Z2414,Z3193⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3515,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4092,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1891 101),Z2654⟩,⟨⟨Z292,Z3775,Z292,Z292⟩,⟨(R u85 Z1168 85),Z4167,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2051,Z2796⟩,⟨⟨Z565,Z3910,Z565,Z565⟩,Z1447,(R u101 Z2316 101),(R u57 Z2927 57)⟩,⟨⟨Z781,Z3984,Z781,Z781⟩,Z1712,Z2435,Z3241⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z1034,Z4109,Z1034,Z1034⟩,(R u37 Z1915 37),Z2676⟩,⟨⟨Z379,Z3821,Z379,Z379⟩,Z1205,(R u121 (R u106 Z2093 106) 121),Z2837⟩,⟨⟨Z630,Z3930,Z630,Z630⟩,(R u32 Z1512 32),(R u106 Z2361 106),(R u57 Z3000 57)⟩,⟨⟨Z807,Z4006,Z807,Z807⟩,Z1771,Z2477,Z3298⟩⟩,⟨⟨⟨Z154,Z3658,Z154,Z154⟩,⟨(R u85 Z1073 85),Z4135,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1972 37),Z2693⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2175,Z2869⟩,⟨⟨Z695,Z3948,Z695,Z695⟩,(R Z1548 u96 96),Z2385,(R u57 Z3112 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4025,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1814,Z2566,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4048,Z930,Z930⟩,Z1860,(R Z2641 u123 123)⟩,⟨⟨Z187,Z3742,Z187,Z187⟩,⟨Z1129,Z4155,Z1129,Z1129⟩,Z2029,Z2768⟩,⟨⟨Z502,Z3886,Z502,Z502⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2241,Z2910⟩,⟨⟨Z753,Z3972,Z753,Z753⟩,(R u32 (R u28 Z1617 28) 32),Z2418,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z4096,Z989,Z989⟩,(R u101 Z1896 101),Z2658⟩,⟨⟨Z308,Z3782,Z308,Z308⟩,Z1182,Z2055,Z2803⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z3915,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u85 Z1475 85),Z2333,(R u121 Z2940 121)⟩,⟨⟨(R u32 Z787 32),Z3992,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1737 u42 42),(R Z2456 u64 64),Z3253⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4113,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1936 101),Z2681⟩,⟨⟨Z399,Z3826,Z399,Z399⟩,Z1220,(R u121 Z2106 121),Z2841⟩,⟨⟨Z647,Z3934,Z647,Z647⟩,(R u32 Z1516 32),(R u106 Z2367 106),(R u57 Z3011 57)⟩,⟨⟨Z814,Z4010,Z814,Z814⟩,Z1782,Z2485,Z3307⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,⟨(R u21 Z1080 21),Z4139,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1986 101),Z2697⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,(R u28 Z1290 28),Z2192,(R Z2884 u64 64)⟩,⟨⟨Z701,Z3953,Z701,Z701⟩,(R u32 Z1561 32),Z2390,(R u121 Z3137 121)⟩,⟨⟨Z883,Z4029,Z883,Z883⟩,Z1819,Z2583,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z4083,Z943,Z943⟩,Z1867,(R Z2646 u123 123)⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R u21 Z1141 21),Z4159,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z2042,Z2776⟩,⟨⟨Z506,Z3899,Z506,Z506⟩,(R u32 (R u28 Z1407 28) 32),(R u37 Z2278 37),(R u57 Z2917 57)⟩,⟨⟨(R Z772 u75 75),Z3976,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u37 (R u1 Z1666 1) 37),Z2425,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1012,Z4100,Z1012,Z1012⟩,Z1905,Z2662⟩,⟨⟨Z333,Z3787,Z333,Z333⟩,Z1192,Z2059,Z2812⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z3919,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R u85 Z1484 85),Z2345,(R u121 Z2944 121)⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R u106 Z1753 106),(R Z2461 u64 64),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1060 85),Z4127,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1941 101),Z2685⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,(R Z1230 u96 96),(R u106 Z2161 106),Z2854⟩,⟨⟨(R Z665 u69 69),Z3938,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1532,Z2371,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z824 u96 96),Z4014,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1799,(R u121 Z2516 121),(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z174,Z3680,Z174,Z174⟩,⟨(R u21 Z1085 21),Z4143,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1998 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z486,Z3874,Z486,Z486⟩,Z1313,(R (R Z2217 u108 108) u123 123),Z2888⟩,⟨⟨Z709,Z3957,Z709,Z709⟩,(R u91 Z1591 91),Z2399,Z3155⟩,⟨⟨Z903,Z4033,Z903,Z903⟩,Z1839,(R Z2592 u122 122),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z4087,Z969,Z969⟩,(R u37 Z1875 37),Z2650⟩,⟨⟨Z285,Z3761,Z285,Z285⟩,⟨(R u85 Z1157 85),Z4163,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2046,Z2792⟩,⟨⟨Z525,Z3905,Z525,Z525⟩,(R u32 (R u28 Z1411 28) 32),(R u101 Z2307 101),(R u57 Z2923 57)⟩,⟨⟨(R Z776 u75 75),Z3980,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u101 (R u65 Z1692 65) 101),Z2429,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,Z4105,Z1022,Z1022⟩,(R u37 Z1910 37),Z2666⟩,⟨⟨(R Z350 u69 69),Z3810,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1199 32),Z2063,Z2823⟩,⟨⟨Z621,Z3923,Z621,Z621⟩,(R u32 Z1503 32),(R Z2354 u42 42),(R u57 Z2950 57)⟩,⟨⟨(R u32 Z796 32),Z4002,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u106 Z1758 106),Z2470,Z3292⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1065 85),Z4131,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1960 37),Z2689⟩,⟨⟨(R u1 Z408 1),Z3835,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),Z2859⟩,⟨⟨Z674,Z3942,Z674,Z674⟩,Z1544,Z2375,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4020,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1809,Z2562,Z3319⟩⟩,⟨⟨⟨Z178,Z3716,Z178,Z178⟩,⟨(R u85 Z1104 85),Z4147,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z2011,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u106 Z492 106),Z3878,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2222 u75 75) u123 123),Z2900⟩,⟨⟨Z720,Z3961,Z720,Z720⟩,(R u91 Z1597 91),Z2409,(R Z3181 u64 64)⟩,⟨⟨Z922,Z4040,Z922,Z922⟩,Z1843,Z2615,Z3412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
