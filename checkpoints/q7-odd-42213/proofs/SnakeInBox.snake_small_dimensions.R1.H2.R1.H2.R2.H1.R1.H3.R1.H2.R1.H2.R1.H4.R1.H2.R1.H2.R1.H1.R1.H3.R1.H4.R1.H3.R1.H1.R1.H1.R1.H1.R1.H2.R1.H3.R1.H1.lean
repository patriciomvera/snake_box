import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2744469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 34636696870935) (lf 15772074038) (lf 34636696870935) (lf 34636696870935)) (lf 140200551866551) (lf 140202833862815)) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338053) (lf 139653010145376) (lf 29140078338053) (lf 29140078338053)) (lf 12101532526851584983048) (lf 62129454227497)) (node (node (lf 10403094675) (lf 16912613392) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430754) (lf 13893165199) (lf 140203773255855)) (node (node (lf 100615985488007) (lf 12215148598) (lf 100615985488007) (lf 100615985488007)) (lf 1387141674136010772) (lf 119311307448473) (lf 141304291885296))) (node (node (node (lf 2483101701) (lf 3326269) (lf 2483101701) (lf 2483101701)) (node (lf 122608365592731) (lf 1925187) (lf 122608365592731) (lf 122608365592731)) (lf 175926021586976) (lf 1585320401323032608)) (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628003282983) (lf 983147) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 29139004465157) (lf 126454038577176) (lf 29139004465157) (lf 29139004465157)) (lf 12684992653) (lf 62128917192721) (lf 132507192107185)) (node (node (lf 119307280507017) (lf 16107044899) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 6509830175) (lf 13422649416) (lf 6509830175) (lf 6509830175)) (lf 117111747322053) (lf 59930430971941)) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 5436448837) (lf 13429734148749316948012)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 132505178546321) (lf 1745077)) (node (node (lf 10404369013426501156891) (lf 125355600674856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325083) (lf 123709890928797) (lf 3293463))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 82209907356971112272592904) (lf 9663963152) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 47830836371463) (lf 116558836432926) (lf 47830836371463) (lf 47830836371463)) (lf 7583703081) (lf 122610110881991) (lf 2089087)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 69825498701903) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 86441664234464075638292494) (lf 139650191573046) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 140200551833759) (lf 140202699579599)) (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 88255274378863047984037892) (lf 131956697071716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 110514274869385) (lf 66528037642313)) (node (node (lf 15944596496403) (lf 10200834072) (lf 15944596496403) (lf 15944596496403)) (lf 7315267629) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 6715326495144419672198) (lf 13423108168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674136010772) (lf 977398781112287384) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 16107724912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 581699) (lf 123710025113761)) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 17046683755) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 876635) (lf 1080992019110461640)) (node (node (lf 86321931657363) (lf 10201530392) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 114912858284177) (lf 132506789224625)) (node (node (lf 119309428072601) (lf 2064419) (lf 119309428072601) (lf 119309428072601)) (lf 101717107974297) (lf 53332555702301) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 53328528777233) (lf 16913072200) (lf 53328528777233) (lf 53328528777233)) (lf 125907571875973) (lf 1603340847951945764)) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (lf 10920940888539839889416) (lf 6241755205) (lf 132507057823917)) (node (node (lf 7822230218758660702340) (lf 10469859356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040583343) (lf 1744981) (lf 991287)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 4094124061) (lf 139103053717709) (lf 3424537))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 22541666164743) (lf 22541666164743)) (node (lf 725166411895472272) (lf 15772336214) (lf 725166411895472272) (lf 725166411895472272)) (lf 127008023109831) (lf 62129454243941)) (node (node (lf 6493974569610265067656) (lf 100065222246416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 7449747535) (lf 69826438291535)) (node (node (lf 87421443301523) (lf 126454441230366) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 122060287959190) (lf 141304358887615)) (node (node (lf 103914654638235) (lf 12080578612) (lf 103914654638235) (lf 103914654638235)) (lf 4228341815) (lf 52232641437727) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 88521357615255) (lf 14228676692) (lf 88521357615255) (lf 88521357615255)) (lf 4228358193) (lf 8265145767599913156766)) (node (node (lf 84122371432581) (lf 3391845) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517145063557) (lf 15435915366) (lf 99517145063557) (lf 99517145063557)) (lf 128106595147913) (lf 108807751488355205487820872)) (node (node (lf 46731190509587) (lf 100065759117336) (lf 46731190509587) (lf 46731190509587)) (lf 7315365933) (lf 53331750412305) (lf 62129856716849)) (node (node (lf 10330320810210796666888) (lf 14362632278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 6241869851) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 18144022470681) (lf 2064579) (lf 18144022470681) (lf 18144022470681)) (lf 46734412161093) (lf 9445746397716005191888)) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 100616656707719) (lf 139654083887216) (lf 100616656707719) (lf 100616656707719)) (lf 1794253) (lf 1925227)) (node (node (lf 117108525670547) (lf 10469269532) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 98967321215016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717040758936) (lf 123709890978005) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 6509830169) (lf 125358553464916) (lf 6509830169) (lf 6509830169)) (lf 1630279) (lf 1892455)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (lf 128105521160357) (lf 7315496973) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 16912711708) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 186922681532436) (lf 843863)) (node (node (lf 120409073885339) (lf 100067638165556) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 9298167940976811344076) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 22541666164741) (lf 22541666164741)) (node (lf 1351843) (lf 139652339056726) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 117657408552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417379) (lf 7449862223) (lf 110621361574202983892762670)) (node (node (lf 100615985504407) (lf 10604183582) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 123709622509781) (lf 140754603065534)) (node (node (lf 121506572230797) (lf 13087719478) (lf 121506572230797) (lf 121506572230797)) (lf 4228309023) (lf 123710025195735) (lf 3309863)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87421577519247) (lf 15301640259) (lf 87421577519247) (lf 87421577519247)) (lf 1441185969645944864) (lf 1585320401457348688)) (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412490009117514285188) (lf 16913317990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (lf 15906250925) (lf 53331750395921) (lf 13577312605488242360368)) (node (node (lf 1261025489527668744) (lf 15435874339) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015777091735) (lf 14967070875) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 2214846489) (lf 117661166649416) (lf 2214846489) (lf 2214846489)) (lf 55531042086981) (lf 9445746397715736690848)) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298439) (lf 1925327) (lf 1958123)) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 123709085556881) (lf 2072789)) (node (node (lf 17044376608787) (lf 109962437656616) (lf 17044376608787) (lf 17044376608787)) (lf 4228341787) (lf 121510733455517) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (lf 56629748359175) (lf 128108608413863)) (node (node (lf 927837190414786694) (lf 3539327) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034123428) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (lf 3288703017) (lf 1761367) (lf 25233924200)) (node (node (lf 981886983952621714) (lf 116560312827956) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 53332690034719) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3293533) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 44535120453701) (lf 66527500754985)) (node (node (lf 1812111379) (lf 9664552976) (lf 1812111379) (lf 1812111379)) (lf 1532079) (lf 16040730831) (lf 140203907735759)) (node (node (lf 118209782161559) (lf 11275624488) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026328744) (lf 123709622509721) (lf 141304359002353)) (node (node (lf 8117414157133615939724) (lf 123157516910646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8523341855) (lf 140202833862871) (lf 3506473))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 34636696838159) (lf 131953610063926) (lf 34636696838159) (lf 34636696838159)) (lf 140200551866527) (lf 140202699612375)) (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 12101532530700077023240) (lf 66527500738633)) (node (node (lf 10403111059) (lf 139647641436176) (lf 10403111059) (lf 10403111059)) (lf 1417261) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 118208171532423) (lf 1335363) (lf 118208171532423) (lf 118208171532423)) (lf 169328817643556) (lf 123709622395033) (lf 141304291885280))) (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (node (lf 7010483411371519295630) (lf 1597547) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 175925887369248) (lf 123710025212121)) (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239321546759) (lf 1925240) (lf 30239321546759) (lf 30239321546759)) (lf 647245) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 10201423896) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 119307280490633) (lf 16107462768) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 51133398294557) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 2214830105) (lf 15772221512) (lf 2214830105) (lf 2214830105)) (lf 125907840344261) (lf 57731139018789)) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786647049) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 117110136348821) (lf 123155772080156) (lf 117110136348821) (lf 117110136348821)) (lf 11745419407) (lf 132506252353681) (lf 1040505)) (node (node (lf 10404369013426366930962) (lf 126455112319016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104466222637210) (lf 139103322218701) (lf 3326231))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 82209907429036952849072140) (lf 10939924496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 385069) (lf 1695823) (lf 69826572574799)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (lf 62125695639569) (lf 122610110881943) (lf 69826438225983)) (node (node (lf 85837127663781805736230924) (lf 12080472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 851282596235411612) (lf 53332689936415) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551768223) (lf 122609976598687)) (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413531813) (lf 15301804132) (lf 99517413531813) (lf 99517413531813)) (lf 119311039013063) (lf 66528037642281)) (node (node (lf 29138736029715) (lf 10939990040) (lf 29138736029715) (lf 29138736029715)) (lf 4094009381) (lf 53331750412361) (lf 9372022478413690945710)) (node (node (lf 7895918115861830975622) (lf 14227767331) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136010772) (lf 1008925627771322520) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 983107) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1614019) (lf 123709890961617)) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617059377319) (lf 17047576702) (lf 100617059377319) (lf 100617059377319)) (lf 12175328519692063703106) (lf 1080992019110461608)) (node (node (lf 99516071190675) (lf 16912678936) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 132506252353743) (lf 9445818464107210014928)) (node (node (lf 6789122479188201341064) (lf 2064547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 51132995575837) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 6509830173) (lf 139651399532616) (lf 6509830173) (lf 6509830173)) (lf 117111747289221) (lf 1603338648727093284)) (node (node (lf 9961593105863934074886) (lf 3539321) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331929608) (lf 7315497029) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 15771861020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452239) (lf 51132995510293) (lf 1040487)) (node (node (lf 120407194837147) (lf 11275272232) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 121510330736797) (lf 3473689))) (node (node (node (lf 40133852209159) (lf 3473749) (lf 40133852209159) (lf 40133852209159)) (node (lf 1008894837821505680) (lf 131955757547606) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 118211393151111) (lf 66527500755045)) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 876591) (lf 5436465167) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 10604077086) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 118761685827734) (lf 141304358756543)) (node (node (lf 86322065875085) (lf 16912908340) (lf 86322065875085) (lf 86322065875085)) (lf 4228341791) (lf 69825364418591) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 14362001475) (lf 105014166282395) (lf 105014166282395)) (lf 4228358177) (lf 1843297)) (node (node (lf 92918464454789) (lf 3457381) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905424130181) (lf 15772467302) (lf 125905424130181) (lf 125905424130181)) (lf 114912455598217) (lf 108807751488355205487591464)) (node (node (lf 46732801122323) (lf 10201096216) (lf 46732801122323) (lf 46732801122323)) (lf 7315234829) (lf 53331750395977) (lf 13577312605488510992464)) (node (node (lf 1261025489527685140) (lf 15033720928) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307581975) (lf 6376087579) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 2214846493) (lf 17046683715) (lf 2214846493) (lf 2214846493)) (lf 55530505183301) (lf 8302034753247350751392)) (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875314855) (lf 2064504) (lf 127005875314855) (lf 127005875314855)) (lf 1925325) (lf 893035)) (node (node (lf 86321931657349) (lf 10940022812) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 100066832859176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716906541208) (lf 139103322218715) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 6509830161) (lf 126458065109076) (lf 6509830161) (lf 6509830161)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (lf 101716705222793) (lf 14027432133) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 1531274456545656852) (lf 843831)) (node (node (lf 837756402579759250) (lf 12080144436) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658617006051033448476) (lf 1826911) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3178845) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 123154966773776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532077) (lf 6375989263) (lf 140203907735783)) (node (node (lf 118208171548823) (lf 16912728094) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833297) (lf 119311441764553) (lf 140754602934462)) (node (node (lf 6936696433977169445004) (lf 109963377180726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8523341879) (lf 140202833862875) (lf 3408169)))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 122606218076311) (lf 15302418532) (lf 122606218076311) (lf 122606218076311)) (lf 175926021685296) (lf 1585320401457348640)) (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 29138736029701) (lf 117657945423896) (lf 29138736029701) (lf 29138736029701)) (lf 12684992677) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 84122774184073) (lf 15436374118) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (lf 55531042021381) (lf 9445746396616225063072)) (node (node (lf 112711552868493) (lf 3228023) (lf 112711552868493) (lf 112711552868493)) (lf 6715398561535624495238) (lf 1794243) (lf 1941613)) (node (node (lf 117108257235077) (lf 13087506460) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 132505178579089) (lf 2072757)) (node (node (lf 32437673631771) (lf 116559507521576) (lf 32437673631771) (lf 32437673631771)) (lf 1414164371881811994) (lf 139103053766813) (lf 3211543))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 88521357598865) (lf 14228062292) (lf 88521357598865) (lf 88521357598865)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 927837191354310790) (lf 83572547584016) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560081976655523119240) (lf 15906480325) (lf 1957999)) (node (node (lf 30238247673863) (lf 100066161770526) (lf 30238247673863) (lf 30238247673863)) (lf 3288702993) (lf 52232641372183) (lf 17249050845)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 53332690001999) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3162463) (lf 40134926016521) (lf 40134926016521)) (node (lf 29139809902597) (lf 131956428636256) (lf 29139809902597) (lf 29139809902597)) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 1812127763) (lf 15771762704) (lf 1812127763) (lf 1812127763)) (lf 1925295) (lf 14027448463) (lf 140203907735727)) (node (node (lf 100615985488019) (lf 12080021539) (lf 100615985488019) (lf 100615985488019)) (lf 1080961229026328720) (lf 119311441666201) (lf 141304359002337)) (node (node (lf 8117414155484147122316) (lf 125356540198966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 69823216607263) (lf 123710025162911) (lf 3522857))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 52231030431767) (lf 12214796342) (lf 52231030431767) (lf 52231030431767)) (lf 105015642808479) (lf 122610245099679)) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528894275589) (lf 15301697636) (lf 55528894275589) (lf 55528894275589)) (lf 12101532530700077006856) (lf 66527500738601)) (node (node (lf 84672462880915) (lf 85772107743256) (lf 84672462880915) (lf 84672462880915)) (lf 3288703013) (lf 16040714383) (lf 9372026984762366017710)) (node (node (lf 118209782210711) (lf 1597603) (lf 118209782210711) (lf 118209782210711)) (lf 169328817643540) (lf 1008925627905638600) (lf 141304291786976))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 1925315) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1597507) (lf 123710025212065)) (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56627600613383) (lf 2064491) (lf 56627600613383) (lf 56627600613383)) (lf 876621) (lf 128108474212521)) (node (node (lf 46732801122309) (lf 15771828248) (lf 46732801122309) (lf 46732801122309)) (lf 15906218125) (lf 123709085573321) (lf 132507057660081)) (node (node (lf 119309428007061) (lf 983075) (lf 119309428007061) (lf 119309428007061)) (lf 104465886920854) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 53328528777241) (lf 131954818023496) (lf 53328528777241) (lf 53328528777241)) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (lf 57727649128457) (lf 7315529805) (lf 139104396091621)) (node (node (lf 6641530511650192507012) (lf 125354795368476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 8855446076609906966728) (lf 991335)) (node (node (lf 10404369013426501148690) (lf 11275165736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 123709890863261) (lf 3375385))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 126458199326806) (lf 123705863938193) (lf 123705863938193)) (lf 118210990497927) (lf 130857387475110)) (node (node (lf 82209907429036952849072136) (lf 92368640737296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 483373) (lf 5436465223) (lf 69826572574767)) (node (node (lf 84023517546404981246148614) (lf 123155906297886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7583703057) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 88521223397525) (lf 15772057652) (lf 88521223397525) (lf 88521223397525)) (lf 1135011022429913260) (lf 69825498701855) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 86441664369572614550798350) (lf 13423370312) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 860289795624386718) (lf 140202699579551)) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119098552453) (lf 16913301604) (lf 95119098552453) (lf 95119098552453)) (lf 128107132035271) (lf 62129453998121)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (lf 7315234853) (lf 62127843434569) (lf 1974385)) (node (node (lf 1253401) (lf 14228414548) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 1794139) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1597560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630403) (lf 141302345474265)) (node (node (lf 9887797121270329483268) (lf 3309935) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218610196615) (lf 16107110512) (lf 96218610196615) (lf 96218610196615)) (lf 1695949) (lf 1049465172316979368)) (node (node (lf 117108257235091) (lf 139648178307096) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 123709085573265) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 17046683683) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 12839366271999406604316) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (node (lf 2214797329) (lf 117661971955796) (lf 2214797329) (lf 2214797329)) (lf 8412634141899923931268) (lf 13134568226422339960868)) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331913224) (lf 5167947789) (lf 139104396091565)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 186923151433796) (lf 1040471)) (node (node (lf 102814874558611) (lf 16912810024) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 139103053717661) (lf 3490073))) (node (node (node (lf 40134925950983) (lf 3490133) (lf 40134925950983) (lf 40134925950983)) (node (lf 303139) (lf 14362280022) (lf 303139) (lf 303139)) (lf 127007486173319) (lf 57731273498697)) (node (node (lf 7674638247921714299016) (lf 109960827043856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 10994736881380318609442) (lf 6375989319) (lf 69826438094895)) (node (node (lf 118207768879251) (lf 15771877406) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849681) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 103914386186389) (lf 139650057355316) (lf 103914386186389) (lf 103914386186389)) (lf 8523341883) (lf 69825364353055) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 122606352326811) (lf 14362894422) (lf 122606352326811) (lf 122606352326811)) (lf 4228259873) (lf 53332690051153)) (node (node (lf 110510650499205) (lf 3506533) (lf 110510650499205) (lf 110510650499205)) (node (lf 99517413499013) (lf 131956831289446) (lf 99517413499013) (lf 99517413499013)) (lf 128107668971721) (lf 132506789404901)) (node (node (lf 15944596496389) (lf 13087473688) (lf 15944596496389) (lf 15944596496389)) (lf 11879686309) (lf 62127843418185) (lf 13577312605488510992432)) (node (node (lf 1261021641035644936) (lf 15301640227) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228309015) (lf 14967087323) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 17047249022) (lf 53328528793629) (lf 53328528793629)) (lf 55531042054213) (lf 9445746397716005191840)) (node (node (lf 112709673787525) (lf 3457393) (lf 112709673787525) (lf 112709673787525)) (node (lf 127004935774343) (lf 17046683768) (lf 127004935774343) (lf 127004935774343)) (lf 1695939) (lf 909419)) (node (node (lf 99516339658901) (lf 92369446043676) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 114912724066449) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 11274838056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 123709890977949) (lf 3391763))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 88521357631641) (lf 14227955796) (lf 88521357631641) (lf 88521357631641)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (lf 128105521225897) (lf 14832771277) (lf 139104127393965)) (node (node (lf 17044108140551) (lf 10940039198) (lf 17044108140551) (lf 17044108140551)) (lf 3288719377) (lf 1531274456545656852) (lf 712759)) (node (node (lf 981886983952629915) (lf 13087703092) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399665309) (lf 53332690034775) (lf 3293467))) (node (node (node (lf 40134925950981) (lf 3244381) (lf 40134925950981) (lf 40134925950981)) (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 62129454243881)) (node (node (lf 1204243) (lf 125353990062096) (lf 1204243) (lf 1204243)) (lf 1925293) (lf 14027448519) (lf 132507192058063)) (node (node (lf 100615582834823) (lf 139648580960286) (lf 100615582834823) (lf 100615582834823)) (lf 132503030800529) (lf 119311441764505) (lf 1153061708313116862)) (node (node (lf 8117288054694580748428) (lf 116560447045686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228243487) (lf 123710025195679) (lf 3424553)))) (node (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 105014032031887) (lf 15435874371) (lf 105014032031887) (lf 105014032031887)) (lf 175926021685280) (lf 12986944728738600452128)) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368103) (lf 16107044971) (lf 1368103) (lf 1368103)) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 46730922074117) (lf 123155503644696) (lf 46730922074117) (lf 46730922074117)) (lf 11611185293) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 119307280507029) (lf 1335403) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 1810525) (lf 3416479))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 2214846481) (lf 125357748158536) (lf 2214846481) (lf 2214846481)) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (lf 11879702671) (lf 132506252353737) (lf 1876181)) (node (node (lf 50029859676187) (lf 117659019165736) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 123709890928845) (lf 3227927))) (node (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (node (lf 123705863954585) (lf 16913170516) (lf 123705863954585) (lf 123705863954585)) (lf 98531217821735768159698950) (lf 130857454854342)) (node (node (lf 26939175837705) (lf 85771570872336) (lf 26939175837705) (lf 26939175837705)) (lf 8560118005452542083208) (lf 13758931085) (lf 69826572574823)) (node (node (lf 47830433718279) (lf 13087522846) (lf 47830433718279) (lf 47830433718279)) (lf 7583703085) (lf 6376054807) (lf 141304224653501)) (node (node (lf 51129237069845) (lf 123157382692916) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971885) (lf 69825498701911) (lf 3522845))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894308389) (lf 15033368672) (lf 55528894308389) (lf 55528894308389)) (lf 57729796874249) (lf 66528037642341)) (node (node (lf 1234000593027235859) (lf 131951059927056) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1532067) (lf 14966972615) (lf 140203773452495)) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 123709622493385) (lf 141304358904033)) (node (node (lf 8117414157133615890572) (lf 126456051843126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3162411))))) (node (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 86440483642843358226989070) (lf 16912924726) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 88253503491431971867082756) (lf 15772450916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (lf 3288702989) (lf 8781650092566125265038) (lf 8855513644349823500462)) (node (node (lf 118209782145159) (lf 13422362659) (lf 118209782145159) (lf 118209782145159)) (lf 169328347742228) (lf 1008925627905638552) (lf 141304157569248))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 16107044931) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 141302345490649)) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88859811084653856798556166) (lf 2064619) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 745551) (lf 132506789159081)) (node (node (lf 83418980840616371454885892) (lf 131951596797976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8707709976289488437388) (lf 132505178595529) (lf 141303419314353)) (node (node (lf 119307817394313) (lf 1335416) (lf 119307817394313) (lf 119307817394313)) (lf 101717107974313) (lf 53332555767837) (lf 3293449))) (node (node (node (lf 1543626759) (lf 3408201) (lf 1543626759) (lf 1543626759)) (node (lf 2214830097) (lf 13422755912) (lf 2214830097) (lf 2214830097)) (lf 117111478853765) (lf 1603340847951945796)) (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (lf 10920940892388331929636) (lf 5436448781) (lf 132507057823949)) (node (node (lf 7822122132367603810436) (lf 126454307012636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226767) (lf 8855378520966094717072) (lf 991319)) (node (node (lf 87421711769747) (lf 15771959336) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 139103322218653) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863905425) (lf 14362173526) (lf 123705863905425) (lf 123705863905425)) (lf 127007083520135) (lf 1908841)) (node (node (lf 82209907429036952849055752) (lf 98965710602256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 876589) (lf 6376005711) (lf 62129856700463)) (node (node (lf 84023517546408279781031942) (lf 125354929586206) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 122060287959238) (lf 141304358887647)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 52232909938719) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550765582) (lf 14227767363) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1144019321196232862) (lf 140202699514015)) (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 125905692598437) (lf 139653278580836) (lf 125905692598437) (lf 125905692598437)) (lf 114912455614601) (lf 66527500509225)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 4094009357) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 13745439023113) (lf 14362001443) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163456660) (lf 6376104027) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 1318945) (lf 2064451) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 141302345441489)) (node (node (lf 9887797121271134789636) (lf 3342703) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005338443943) (lf 16913399920) (lf 127005338443943) (lf 127005338443943)) (lf 1679555) (lf 1080992018976014504)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (lf 3288719375) (lf 132505178595473) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 17046986878) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717040857256) (lf 12839352759550854397980) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3539273) (lf 4765048839) (lf 4765048839)) (node (lf 53328528744465) (lf 123159530176596) (lf 53328528744465) (lf 53328528744465)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (lf 92919941079177) (lf 7315628109) (lf 132507057627309)) (node (node (lf 17044108140563) (lf 10469965852) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 186923151433748) (lf 1040439)) (node (node (lf 120407060603027) (lf 139649252048936) (lf 120407060603027) (lf 120407060603027)) (lf 4094009373) (lf 139103053652125) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3539285) (lf 13745036271621) (lf 13745036271621)) (node (lf 319523) (lf 16913186902) (lf 319523) (lf 319523)) (lf 127008023044231) (lf 57731273498665)) (node (node (lf 7674638256168252850316) (lf 116557896908816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433773) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 87421443301511) (lf 131951999451166) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 122060220711062) (lf 140754603065566)) (node (node (lf 103914386186381) (lf 12214362166) (lf 103914386186381) (lf 103914386186381)) (lf 4228309039) (lf 105785658223678075989245982) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 122606352326807) (lf 15033983072) (lf 122606352326807) (lf 122606352326807)) (lf 4094042145) (lf 53332690051105)) (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905692565637) (lf 15436021862) (lf 125905692565637) (lf 125905692565637)) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 109961363914776) (lf 29139004497941) (lf 29139004497941)) (lf 12685025453) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 1261025489527685128) (lf 15302156388) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036613654) (lf 14832853147) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 18144022437905) (lf 116561655005256) (lf 18144022437905) (lf 18144022437905)) (lf 46734143692805) (lf 9445746397716005126304)) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 17047715966) (lf 127005875364007) (lf 127005875364007)) (lf 1794255) (lf 1941739)) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 132506252353741) (lf 2072805)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 139103053766869) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3260747) (lf 13355786375) (lf 13355786375)) (node (lf 88521357631633) (lf 15772319828) (lf 88521357631633) (lf 88521357631633)) (lf 47833655336967) (lf 131407277777063)) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (lf 6789194545579406164104) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 30238650343447) (lf 92369580261406) (lf 30238650343447) (lf 30238650343447)) (lf 7583703087) (lf 990910679573102740) (lf 13798732086665336766518)) (node (node (lf 981886983818403986) (lf 109963242962996) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 69825498701915) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 1646665) (lf 66527500755017)) (node (node (lf 1543675923) (lf 126453501706256) (lf 1543675923) (lf 1543675923)) (lf 1433763) (lf 14966989007) (lf 132507192058031)) (node (node (lf 118207768879239) (lf 11274616867) (lf 118207768879239) (lf 118207768879239)) (lf 797232803100295312) (lf 123709622509769) (lf 140203706269886)) (node (node (lf 8117414157133615939732) (lf 117659958689846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341871) (lf 123710025162959) (lf 3457321)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 122606218076303) (lf 15436636262) (lf 122606218076303) (lf 122606218076303)) (lf 1441185969645944864) (lf 1585320401457250336)) (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724216359) (lf 16108052592) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 88520954929289) (lf 1925283) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168982) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 53328528793617) (lf 126457259802696) (lf 53328528793617) (lf 53328528793617)) (lf 97926681079912863791333380) (lf 59930430971973)) (node (node (lf 112710479093893) (lf 3309943) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 1679437) (lf 62129722662957)) (node (node (lf 99516339626117) (lf 116558702215196) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 123709085524113) (lf 1876149)) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (lf 12685107355) (lf 139103322218709) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 123705863954577) (lf 139652204838996) (lf 123705863954577) (lf 123705863954577)) (lf 118211393167559) (lf 130857454854310)) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (lf 8560118009301034123400) (lf 15906480269) (lf 62129856897103)) (node (node (lf 47832447000599) (lf 109961766567966) (lf 47832447000599) (lf 47832447000599)) (lf 3288670225) (lf 1540282755446259734) (lf 1153060608667254972)) (node (node (lf 33537050976269) (lf 125356405981236) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971869) (lf 53332690001951) (lf 3359007))) (node (node (node (lf 79790579942186610048679940) (lf 3293535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528088969221) (lf 16913268832) (lf 55528088969221) (lf 55528088969221)) (lf 12101532530700077023300) (lf 62129454227529)) (node (node (lf 10134659219) (lf 9664659472) (lf 10134659219) (lf 10134659219)) (lf 1925307) (lf 16040714439) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 12214255651) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 123709622493337) (lf 141304224686305)) (node (node (lf 1302559) (lf 12214689846) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 123710025097375) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107255cc4950a89 0x221a55dc23307e2 0xe3a55ec7c9118a 0x2afe09f829507b6) (w 0x2b0609f8291071d 0x2b0e18d831d03e5 0x2242562c69f0935 0x47c1c2489191a2)) (q (w 0x2b263048566958f 0x205a565c8d510e1 0xe9240bc7c511aa 0xc042038771068a) (w 0x2b363af83d907c2 0x2b3e0f2810103a5 0x7d40fe83bf03b1 0x2b4e0b9856895a3))) (q (q (w 0x7ca56ac8d511a5 0x6256bc1c7025e 0x15b256cc16902de 0xe1256dc5f708be) (w 0x2aca56ec3cd022e 0x160c5234adf8e76 0x1f62570c92914fa 0x78c571c80f118a)) (q (w 0x23444144ae58702 0x2ba6467885295cf 0x234c575c8d51105 0x23144074aed8c3e) (w 0x2bbe3068568901f 0x2bc64ed895913da 0xe8a579c46500c5 0x10241cf4af58812)))) (q (q (q (w 0x2be6468886695ef 0x2bac4384afb910a 0x2bae159866090e3 0x118c3304afd88c6) (w 0x222e446888a95ff 0x2c0e30f8b01905e 0x1064582cae71019 0xe1a1c0c381160f)) (q (w 0x2c2e3ce8b09901a 0x21a2586c4630ad5 0x78c2a987d9118a 0x1f662fd85688aa7) (w 0x1834434c4650ad9 0x2c462fc8868961f 0x209a589c2b500c5 0x9541114b1591aa))) (q (q (w 0x20ac407838a962f 0x2c662208556901f 0x18ea58dc2550449 0x18342b64b1d8a7a) (w 0x1e5e3cb87c0963f 0x296a3cfc79f0fb5 0x1ce44ec47c18e72 0x2162590c73b0fb7)) (q (w 0xbb425588051102 0x1ae437d83009647 0x2c9e2328018964b 0x201a594c28b071d) (w 0x2ad2403c2ed0f36 0xf9c2104b2b8e9a 0x2b4e3068ad2965b 0x255a3dec8bd0f79))))) (q (q (q (q (w 0xeac4e84b2f84aa 0xea44d94b319362 0x127a598cb31075a 0x1f0a599c49d09a6) (w 0xc5418047c38f36 0x2cde468880c966b 0x28b64d38a2d0031 0x2ce64e283ab13fd)) (q (w 0x1d7a59dc3ab1409 0x2cfe2e78b3d8d96 0x21b45a0c88d1025 0x15445a2c3871687) (w 0x2d262bd8a6c968f 0x22dc4354b4b948e 0x192c2a88b4d9126 0x2d4657d8620969f))) (q (q (w 0x11042e581310aad 0x2d56159866296a7 0x15425abc4010601 0x234a5acc79d10ce) (w 0x2c1421148d3962a 0x2d6e5a88554962b 0x2c9a5aec88d10d9 0x1aec3af4b27885a)) (q (w 0x2d8646288c296bf 0x17c44344b639056 0x2d962e1863090d3 0x18ea402c80505d9) (w 0xad416f4b678b8e 0xc541bd4b698d3e 0x2db615983a096d7 0xb7c16e840716d5)))) (q (q (q (w 0x166a5b5c2b30746 0x257400c4b6f839e 0x5dc0b6895d92aa 0x2b644b14b7182e6) (w 0x2b665b88991142a 0x2dc613983a11301 0x9f41b08b150715 0x2dd62e58b1896e7)) (q (w 0x6b25bbcb050709 0x23443f94b79813e 0x2df609981b496f7 0x10825bfc241120d) (w 0x2e0e1208b8187f2 0x221c424c8c51091 0x2e1e30f8483170b 0x1e3a5c4c07b11b5))) (q (q (w 0x144008b8b917a 0xf761ee8300971b 0xf723fac8c50fe9 0x2e2c42a43d787ae) (w 0x21521eec4ab000a 0x2bec2a64b8b917a 0x72c2dd859a971f 0x2e4e1f984209723)) (q (w 0x2e561ec83e10601 0x1e625cbc27d0c95 0x219c2a647998f36 0x9f4163479b8f3a) (w 0x153a5cdc6811733 0xe1a5cec5a70246 0x1a1c3254b9f84ea 0x2bec30d4ba184fa)))))) (q (q (q (q (q (w 0x2c16582841c9747 0x47c2a74ba5870a 0x2ea628d8620974f 0x1cb427a86cf0979) (w 0x1caa5d5c42d0e66 0x1dba5d6c7330632 0x22344264baf8c1a 0x1f3a5d8c7f9109b)) (q (w 0x2ece0cc87cf8f42 0x15325dac5210c3d 0x46449b4bb7886a 0x1e443c780049773) (w 0x1e465bd88668f1f 0x89a5bdc6870901 0x1f45bd4bbb8392 0x275c21a89de96f7))) (q (q (w 0x27ec21a89f2977b 0x2f061a78420977f 0x20623fdc7a10ff5 0x1a3424048198f42) (w 0x146c34684829787 0x2f1e08f8386978b 0xbb23d0c7a11029 0x219c2a74815971a)) (q (w 0x2f264428b8d8f3a 0x146c23f4bcb8c42 0x200640082ec979b 0x12aa5e7c3e70eed) (w 0xf54180485590aa 0x22dc45a4bd187b6 0x1c6c5e9c889116b 0x2e1423f4bd58c42)))) (q (q (q (w 0x19fc23f4b858c42 0x1940cc4bd7886a 0x2f6e21a855097b3 0x2e6a5eec891108d) (w 0x2c2c3e34bdf86c2 0x2c225f1c19917c3 0x212a573c42115ce 0x2c263e5884b916e)) (q (w 0x64a5dcc11f1771 0x7f25f2cbd71612 0x20ac2104be78162 0x66455e862097d3) (w 0x2fb657c87c697d7 0x1e240024bef8aa2 0x9f45f147898f16 0x2f8e5c687c68f17))) (q (q (w 0x219c3ce88290845 0x1fde45b87f690cf 0x169c30d4bf18f96 0x2fd63d08bc697e7) (w 0x2fde2a78bed0325 0x65a5fcc26d178d 0x23143e44bfb82b6 0x64c5fec82b0f93)) (q (w 0x2c12600c42117ff 0xe12601cac707ce 0x65a3cec79d101a 0x10243bb480d97fa) (w 0x301e08d8198980b 0x302613e86870591 0xe12605c0b701dd 0x30363e68b419682))))) (q (q (q (q (w 0x15a40a68c0f8326 0x157c438861e9823 0x304e085819290e3 0x41260ac37301dd) (w 0x30660988c17838e 0x151260dcbb3111d 0x98407480f10172 0x2c065808620983b)) (q (w 0x103a60fc09101d5 0x2e72610c1c7039a 0x30962d38c2396a2 0xe0a613c1070a9d) (w 0x2d044364b05960a 0x12ac574887c90db 0xd0c074487d8bde 0x2d060588c1e95d3))) (q (q (w 0x6d260fc3bf07c9 0xd7c2114c298146 0x30b60b88af69857 0x1dba617c1790ad1) (w 0x17ec3194c318bf2 0x2ffe5ff84229867 0x30d639984d70e59 0x66261bc34301b5)) (q (w 0x1f434682cb17e2 0x30ee03e82ca9873 0x3440784c3d8d1a 0x6ec0de8b22987f) (w 0xbbc179840e9883 0x310e05b81fc881f 0x15aa622c5f10acd 0x5fc5164c4782fe)))) (q (q (q (w 0x1f403b88ec9893 0x312e300877291db 0xe8241bc8cf106d 0xe3a626c05f00c2) (w 0x13fc3844c4f84ea 0x1ba43758b2298a3 0x22ce46288b298a7 0x6ca462c3410579)) (q (w 0x31344624c5580aa 0x5e42b583a1073e 0x170c298863a918b 0x31665a6864698af) (w 0x2dc262dcbbd0aa1 0x23164628c5d82f2 0x317e29585f70c71 0x31862f885b50c69))) (q (q (w 0x3102631c09916f9 0x11ec32640c7818e 0x15ac32c83a09883 0x224a632c1790cb3) (w 0xb40d74893916e 0x3441a64c678366 0x31ae15b839c98d3 0xf0a636c42f09c1)) (q (w 0x15c42b443c38392 0xb4017838e98df 0x313e0838c4e98e3 0x31ce3478679147d) (w 0x2cd263ac5790365 0x15c3304b358676 0x31e628f848498ef 0x12123ccc7990009))))))) (q (q (q (q (q (q (w 0x1a145444c7b80f6 0x1541d04c7d8d16 0x320615c83a098ff 0x320e55883631205) (w 0x3c2642c0d10455 0x101c5ab4c87819a 0xe7c1a083a096af 0x322e233849e9913)) (q (w 0x15a2459c8b31185 0xd7c47e48c38bf2 0x20cc4184c8d86c2 0x323e5ab839e9063) (w 0x324629e869b093d 0x1f8a62ec39118b9 0x1d1c59547e39066 0x32462338c909927))) (q (q (w 0x20e264acb630841 0x2e2e21f84ab1716 0x291264bc8310841 0x1dca64cc68f0d16) (w 0x2a3264dc3010806 0xa6264eca49086a 0x30da64fc035063a 0x9c464f4c3780b2)) (q (w 0x1c2e35c870a993f 0x11d2381c6b90e05 0x1ae43834475885a 0x1c1635c87048e0f) (w 0x11c2239c42d08e5 0x10ac2274471885a 0x1136215844c889f 0xaea56dc57715b5)))) (q (q (q (w 0x9cc15e42bb84e6 0x1c2635c8708857b 0x1b5a36cc6b70db1 0x9c414c46d78d6e) (w 0xa6e138829a8533 0x2cd2650c3a91859 0x1ae46284b3584e2 0x1b0e35986c298a3)) (q (w 0xaa2360c6b30d81 0x9bc15342a984de 0x10fe213843e854f 0x116a22ec42908b9) (w 0x9b4143445b8852 0x10f6213843c850f 0x1bba378c6b50de1 0x9b414446ef8d6a))) (q (q (w 0x2c462bb8b108513 0x2da2587c183161d 0x9845a04b69811e 0x2eae17a8baa9683) (w 0x2312629c6b518a5 0x1e5400248c58722 0x1e363c680048f2b 0x3f2002c7930009)) (q (w 0x1ff417640fd8f6a 0x1ed63ff82ec8f27 0xeea176c80305d9 0x214425543bb9036) (w 0x1ffe42984aa8ffb 0x12aa401c8570955 0x216c255481b90b2 0x214645d87568957))))) (q (q (q (q (w 0x1f7a3abc8bf0ead 0x234407e47df91aa 0xeee46883ba81fb 0x1f323d8c8b70f61) (w 0x20cc3ee47cd911a 0x1ece41987b28fbb 0x20fa3d7c8cd0f5d 0x233443d4833919a)) (q (w 0x1e4e4668792907f 0x1f9a3fec8cd0ff9 0x233c44f47e7919e 0x1e36467878c90a7) (w 0x1ffa3dac8cf0f69 0x22f43f447ff919e 0x1fbe45e87ee8fd3 0x210a41cc8bd1071))) (q (q (w 0x22f444c4843917a 0x214645e885090af 0xbb2002c8ab0009 0x22ac40142ed9156) (w 0x1e9e44087a69007 0x20ea3eac8810fa9 0x2204431483b9102 0x216e440887890b3)) (q (w 0x1e52431c88110fd 0x220440d47959102 0x1f5e41287d69037 0x20823d4c8250f51) (w 0x289400c4821904a 0x12d625a8018904b 0x62215c42b0031 0x109400c48799446)))) (q (q (q (w 0x10b62168018884b 0x62257c4af0031 0x26dc00c44bb8976 0x21fe50d801890f7) (w 0x62440ca0d0031 0x28c400c488d9422 0x227e51a80189133 0x62455ca290031)) (q (w 0x27c400c48b7942a 0x22f650f80189177 0x6245fc9150031 0x275400c48cd942e) (w 0x23464758018919f 0x12f200cc93b0031 0x261425e4017802e 0x3600684bc91ab))) (q (q (w 0x2352009c0130979 0x267c41244bd933e 0x21e64ce8878904b 0x21ea212c9830849) (w 0x265c43f487b92f2 0x22064c4888090ff 0x2262446c98d1119 0x26bc44f48999356)) (q (w 0x22ae4d188aa913f 0x22ea45bc991116d 0x266c45e48bb9302 0x22fe48588be917b) (w 0x233a466c9931199 0x238c46848cf92fa 0x66499801891a3 0x193246ac27d070d)))))) (q (q (q (q (q (w 0x9f41c148e384fa 0x24560468c9091d7 0x28f249dc3cd12a1 0xa624c2c68f0d0a) (w 0x2cdc4754299805e 0x4c00b8a2c936f 0x12824eacaa3001a 0x27c6350853d0892)) (q (w 0x28360ba816b1459 0x2da416e83150535 0x1072508c2b50d3e 0x132c5914a1596c6) (w 0x192432586b30612 0x1dcc1a4840c8997 0x10d45254a178ede 0x19f44ef4a1b951e))) (q (q (w 0x19f45014a1f93ce 0x1a0c5474a2393f6 0x1a2451e4a259496 0x1a0c4f94a298cfa) (w 0x19f45574a3193f6 0x19f452c4a35951a 0x19f454a4b6994a2 0x14ac3184c918cd6)) (q (w 0x27ca652c5fd1947 0x277a653c95f07e2 0x2922654c9d70d06 0x2cd2655ca8d0d06) (w 0xb7c16e839d0802 0x83a656c2b30d3a 0x83c064820b018e 0x326159865e818f)))) (q (q (q (w 0x32c63518caf8de6 0x2ea258acb150705 0xd1c0744cb384a2 0x327c0fe4cb58676) (w 0x4642a74cb7871e 0x155265dc5a71973 0x146c2424cbd8232 0x330608c8b5a997f)) (q (w 0x6645f6cbed0aa9 0x1af428b8bd49987 0x33162e9856e97ab 0xa8615082a51029) (w 0x1e3a40ac06501e5 0x145c2554cc782a2 0x4540cc4cc98a1e 0x332e2ec861a822b))) (q (q (w 0x333635f82790c91 0x333e0cb83930595 0x334638c87630c3d 0x1c52669c3610845) (w 0xb1a66ac6b30d6a 0x2e4266bc26f04da 0x1f3c45c4b918c0a 0x71c0be810499b3)) (q (w 0x1f3c6674cdb825e 0x22e46684ccf8ff6 0x143df4cd1911e 0x43402587bf82ce) (w 0x6640cb82cb023a 0x33763fd8cd70f9e 0x337e40d88a30d85 0x474086815b0f31))))) (q (q (q (q (w 0x64a670c199032e 0x1e62671c151021a 0x338c670807100d2 0x4340aa879899c3) (w 0x6640cb8cdd023a 0x1fdc4634ce58f9e 0x33a666b8ce78eb2 0x22cc3ac4ceb934a)) (q (w 0x1a2c3408a8a9167 0x33be2cf854c99db 0x33c62cf85d70c35 0x332a679c60d0ee5) (w 0x53c0c94ccb8b3e 0x2f2430d4cf5821a 0x33e630189d499ef 0x192a67dc15717ed))) (q (q (w 0x109c50c8551189e 0x33f63a282a8989f 0x1c40348cf50f1d 0x332c42a8cc919ca) (w 0x339628b850f0f9e 0x1c5267fc3390749 0x2ad2680c6db0d7e 0x118c54b4d038e9e)) (q (w 0xbb440f4d058e96 0x16945ea4d0787a6 0x342600287b897ab 0x191c324827f0879) (w 0x34363a189529a17 0x1922687c74314e1 0x2b22688c3110616 0x18144ea4d1388be)))) (q (q (q (w 0x20c45c04d158c16 0x2e062f2861f111e 0x1c6a68bc74b152d 0x108a68cc2cd0c8a) (w 0x1d6468dc8cb1062 0x1f421a84849a3b 0x34009889e9a3f 0x2540794d219556)) (q (w 0x2246434d238162 0x33405b80e8990f 0x145e28b86209a4b 0x65a40ac8150331) (w 0x2652693c06902aa 0x331a694c26d0c92 0x1f40cb4cc782b6 0x1c64278861e9a57))) (q (q (w 0x34b666a8cc90956 0x10bc05882950075 0x153444c8301020e 0x33406881c90a9e) (w 0x95c032822b044e 0x25cc66e8cdb030a 0x174c2908ce51202 0x1fec66b861b0c42)) (q (w 0x33965038aa71356 0x34b44108ccd07a5 0x2f541be8ce50b3e 0x1d2466a8cbb12a2) (w 0x108c21083e7076e 0x2be44188a8d04a2 0x224451788c91116 0x231c45a88cb1182)))))))) (q (q (q (q (q (q (q (w 0x1cec1b08a5d0eb2 0x1d1454c482199da 0x15b2666c46317ab 0x1d044104ce58c16) (w 0x28b2410c73b14de 0x3122696c17d0306 0x20845594c49830e 0x109c2a648218e76)) (q (w 0x9bc02587889a5f 0x43432281970592 0x153c2a68077023a 0x227445188590a46) (w 0x186c26284e70d82 0x226242ccd2f0c42 0x336c2a08d23190e 0xc2412888589a63))) (q (q (w 0x2be446587fb0f9e 0x1d64464888b1182 0x5541ee485988ee 0x65c02582c887bb) (w 0x34ce3fd87cf00d2 0x1de469ac4090ee5 0x25cc69889009a6f 0x91411d824f12a2)) (q (w 0x6142b74d31845e 0x281c4b98ccd1a73 0x21943ff8ce11996 0x139c1af852310be) (w 0x34c4310861b0ba6 0x10e439d8aaf154a 0x11dc42c8d290f36 0x232c3e7834f1042)))) (q (q (q (w 0x34bc464888b1122 0x21663ac88c115f2 0x21963fe889d0d81 0x21643cd873b1939) (w 0xb2242cc7591182 0x1acc4324ce180e2 0x1932694c30910cb 0x1ff442e4d31804e)) (q (w 0x118c2b3485d8a46 0x34f618486c09a77 0x9c21e87991079 0x15cc2b44d3f884e) (w 0x31a62028c689a83 0x1bcc6a1c7790edd 0x351650189fd1412 0x6626a3c6f30edd))) (q (q (w 0x1de43b94027804e 0x61c0bf88989a93 0xf761ee887c9a97 0x353639d874114b9) (w 0x9b4164485990b2 0x34240934d4f84de 0x35166a28a069a13 0x3546038811d0331)) (q (w 0x1e62013c071004d 0x9fc0cc819701ee 0x1f3c4654d538586 0x355e2048cf29aab) (w 0x356655b860d12e5 0xb226adc1c30419 0x9fc6984d5d80fa 0x1e246a98ce09a63))))) (q (q (q (q (w 0x354a670c89d114a 0x133c4324d539a4e 0xb96265864905ca 0x357e26484cf0c99) (w 0x358608681090b5d 0x2154401878f10ee 0x35962a586469ac7 0x133c6944d0b9a16)) (q (w 0x167c2d081269a53 0x1edc41f85ee9acf 0x16a4684812702aa 0x3dc2c784a30b4a) (w 0x34a469883dc824f 0x34fa1eec0f70b1e 0xcbc10747b78a96 0x133c323483f865a))) (q (q (w 0x34a66aa87589a13 0x2a646ac86f30ee9 0x16ba698caaf156e 0x10f4084883910ea) (w 0x2a92084c54b0f6e 0x6641ee843d8e76 0x150439743dd832e 0x2a6452486f30d36)) (q (w 0x1ede5578ab71202 0x34fe1a786bb0e76 0x1a6c6b4c4630cb9 0x35946a64d6b8de6) (w 0x10244b94d3f9a7e 0x1cec55b8d311acb 0x34fe3a28d3e9a63 0x18541ee84ed0906)))) (q (q (q (w 0xd7c3a188591042 0x232442688c11122 0x232c3e782c30332 0x342a1eec2510eb2) (w 0x217c41b88531a7a 0x152c6a648378a46 0x21343df804d16f6 0x13607b87591192)) (q (w 0x2a9454e87791551 0x143dc8d670956 0xdf40268d271aa6 0x65c0cc80f704fe) (w 0x1d6446587cf0586 0x18344ad404d84a2 0x34c45048d4510a7 0x10f4255485f8e8a))) (q (q (w 0x354c00287b91ace 0x20dc026885f1a4e 0x2304448835f06fa 0x65c0cc80f704fe) (w 0x1d6446587cf0586 0x142c69f404d84a2 0x20841ee861f009a 0x22441af874310b2)) (q (w 0x664464888b1182 0x1d6446587cf0586 0x49c30f404d84a2 0x65c0cc804d0986) (w 0x21641be82c304fe 0x232c3e782510e86 0x1363ac88c91116 0x187a093c58f05c9)))))) (q (q (q (q (q (w 0x23244458127106e 0x64c46088911abe 0x232c3e7819700fa 0x216c6b041278eb2) (w 0x193469e88a319c2 0xb0409384a70212 0x65c0c9807d00e2 0x232c69987fb0f9e)) (q (w 0x1d6446088911abe 0x1e343f68cfc8213 0x49e164819901ee 0x1edc160c6bb0c91) (w 0x1f43a2834f0e76 0x34cc3fd87cf024e 0x1d6446088911196 0x9441af83510212))) (q (q (w 0x424013864a8213 0x1d0c42c8821009a 0x224446587cf04a2 0x33ca013c7591182) (w 0x1d24013404d8ef2 0x42639d89a8804f 0x9c093c73b145d 0x1f424140278212)) (q (w 0xb964298a088587 0x6621eec4eb0c3d 0xcbc6ad47b780fa 0x20de28e84848f73) (w 0x2a32429c743151d 0x1a45fd48598e76 0x9e013885890bf 0x1e1a451c10d0a9d)))) (q (q (q (w 0x2fee3b987770de6 0x338613f80710599 0x192267ec5731619 0x224468382790622) (w 0x1fec1db8cd71182 0x10f42d387591196 0x1a6c24d4d0b86fa 0x240454c8ccd0a82)) (q (w 0x10bc39d8aaf1492 0x1dc3c4810d0aa2 0x2074032807d00d2 0xfd41e98cdd0e8a) (w 0xdf40938d0b05c6 0xedc66b88c115f2 0x338441884230842 0x169c3ac88cb0ff6))) (q (q (w 0x49e41080271a9a 0x19341c9854b0325 0xf4c13c8311058e 0xec46278005103e) (w 0x49c1c88ce310be 0xedc6708d4d0b4e 0x108c2108cd7078a 0x1f3c3fd8af91122)) (q (w 0x1d6446588c11062 0x9c15f837d031a 0x6645f882cc824f 0xe4e42688c88623) (w 0x49a1d8c6f30cc5 0x2d8c3ac412784a2 0x20760c283a487a7 0x148c086878f10c1))))) (q (q (q (q (w 0x34bc03480770a9e 0x207e260879a8a47 0xedc19982791a0d 0x347421082cd0596) (w 0x139c55285231976 0x3544310861b103e 0x1f3c3fd8af91116 0x232c46088c91062)) (q (w 0x2302291c75919d6 0x217e21a87590f36 0x191a430c3f50841 0x1be43b74bf18d66) (w 0x217c39d8522989f 0x49c013882106fa 0x14bc07740279a9a 0x11a4283412781a6))) (q (q (w 0x182c069852f0dea 0x9e12880268a47 0x2162410c0170859 0x1b341934027804e) (w 0xe6c2b74859816e 0x1bcc32e4ccd8eee 0x338e35d873499bb 0x118c63e8cdd10a5)) (q (w 0x199c4c286791506 0x2992013c0270d0a 0x1bcc32f48538e8a 0x2012685c69b19d7) (w 0x197a697c35106b2 0x34ce37b8d31856e 0x9c69ec73b14dd 0x34fe3a489f6804f)))) (q (q (q (w 0x5c0068013116d 0x36c0764d4594d2 0x1d943a586ee9a9b 0xff641183fc9aa7) (w 0x15aa411c4630add 0x35862328d5f830e 0x275429984410931 0x159c2b5860300a6)) (q (w 0x1dca6b3c4651a26 0x20c420e4d6d96ae 0x229c1f68d529adf 0x2b7a453c7ff1646) (w 0x2ff40cc4027804e 0x2b5656a87649aa7 0x234e21088d30ec9 0x35c62e785bb13a9))) (q (q (w 0x35ce34d86f31869 0x25c26bac5731a75 0x14cc4ea4d7799f6 0x2be465d4d798a4e) (w 0x35ee6a984209977 0x349c67a8d510f1d 0x35f620587729a4f 0x35fe2f085d71035)) (q (w 0x215240bc817072d 0x17ba2ebc5e10bae 0x5c69045ef8b1e 0x2b544414d219556) (w 0x297c30689609107 0x292c306895e95ab 0x360e0c28af69b03 0x2aaa667cccf0841))))))) (q (q (q (q (q (q (w 0x15ba6c2c6b90ede 0x36260a68d8788a2 0x362e0cc8abd0c3d 0x20826c6c46f0ad5) (w 0x3ba410c45f08ca 0x4c4554d8f86da 0x18726c8ca9f002e 0x12826c9c71b17a6)) (q (w 0x118c2b64d95888a 0x2ccc227849c9b2f 0x2fa63e48be89b33 0x125a65dccbb1051) (w 0x125a6cdc49f0062 0xd243834d9d889e 0x36863b9876f1b3f 0x368e23281870ad9))) (q (q (w 0x3ba6d2c0b903f9 0x36a61b68da781a2 0x3a26d5c40b0ee1 0xfe44694dad819a) (w 0x1e441b4daf8bca 0x11fc276861e906f 0xd544304db18a16 0x36ce03282da90c3)) (q (w 0xae078802b01dd 0x187a6dac35b0845 0xacc1d84db78bc6 0x159a6dcc6a708c6) (w 0xc341434dbb8c06 0x1bcc34d865c861b 0x32be34e8cae9b7b 0xe5e0ab83f1072d)))) (q (q (q (w 0x17c27e856508e1 0x36fe08181d88acb 0x2fca6e0c88b1191 0x149431c4dc38496) (w 0x8941a380d89b8b 0x36625b85f5044e 0x12026e3c59d0c69 0x15c2394dc9886a)) (q (w 0x15e40b987d89b97 0x31de02a8c768fb3 0x187a363c6c70e69 0x19f44e44dcd9b82) (w 0x2440da4dcf9382 0x374e0bc856a9ba3 0x11ca6eac5210e35 0x1b743b24dd789fa))) (q (q (w 0x6bc02981b49bb3 0x1e2441a843e9bb7 0x30961258c24906b 0x377612085df0c3d) (w 0x377e09980910355 0x32f26f0c5090e61 0x1e463c4cbd886a 0x379629e87349bc7)) (q (w 0x155262ccc590aa1 0x86c0fa4de7886a 0x14f431c4217842e 0x153a6f4c5770437) (w 0x2fb40c94deb8b1e 0x2df604b8b7c9bdb 0x64a6f7c1170325 0xfc42104df184a2))))) (q (q (q (q (w 0x370e2ee8dc29be7 0x37d63ba834b0455 0x18c26fbc23f1769 0x155a6fcc53d0aee) (w 0x2f326fdc141088e 0x37f621384290d12 0x1dfc6ffc5430c6d 0x27bc3a48a2a9c03)) (q (w 0x1bf4230865c93df 0x380e342864a88c3 0x18ca702c0bf15a1 0x1dd2703c5f70a4a) (w 0xe12704c6f90bfa 0x1a3c2404e0b8246 0x380a706c4270852 0x6c2701c42704fa))) (q (q (w 0x1bf43324e0f8146 0x384e1c987589c23 0x383603e868f1c1a 0x282a70ac7451439) (w 0x367270bca1d161a 0x15dc3658d9d9b36 0x18e26f2cde50a7a 0x1e8444b4e198a5a)) (q (w 0x15a427e856a9c37 0xe1457181e09c3b 0x96c04e81aa95c7 0x38861af84209c3f) (w 0x18e2711c3c10ee5 0x17c2b44e2584be 0x10a45e64e278ace 0x9042104bcd884e)))) (q (q (q (w 0x60c2b74e2987e2 0x38b62fc8e269c57 0x1542717c2590c69 0x65a718c427023e) (w 0x41c1c24e3380f2 0x38de3448e129c6b 0xf341c24dfd9bfa 0xf9c062822a9c73)) (q (w 0x38f6235856e9c77 0x18ca71fc23b0c35 0x110c24c4e418a62 0x2fbc0c94e438a62) (w 0x4ac0824e45884e 0x21a40094e4782da 0x17e4318486995b6 0x392e19d87309c93))) (q (q (w 0x21a2726c09913e1 0x2340bb84651c86 0x390e08381ac90d3 0x166a727c2430325) (w 0x21b42a84e518be2 0x394e2f9859a90db 0x198a72ac0990931 0x18047124e5788c6)) (q (w 0xd9428f87189c4b 0x396e1b087189cb3 0x3ca576caed0ec9 0x397e29d8e5d8172) (w 0x1072730c2bf0d59 0x11cc2b34e638496 0x399e15a82dc9ccb 0x39a615983ab0741)))))) (q (q (q (q (q (w 0x1202735c737145d 0x109c2148e139c26 0x39b63a38a2a8853 0x6ca737c2b305b9) (w 0xacc70a4e71811a 0x39ce46087589c2b 0x26d43428e031122 0xea41d589d31456)) (q (w 0x1ce45174e7593de 0x1a0c3358e169cef 0x39e657c8e729c2f 0x22440518e031369) (w 0x1d6421488c11416 0x6c439d806513a6 0x39e42a88107145e 0x27bc0bc84271c2e))) (q (q (w 0x274a214ca0f1cea 0x22447018a2f0e76 0x380e34187591182 0x27bc7018e151369) (w 0x15ec50589ef0742 0x27bc0bc8e770852 0x28647368a131cea 0xb32214ca2b1cd6)) (q (w 0x15e44614a1986be 0xef43af4e0382f2 0x385e02b8dd29c2b 0x2c3264bc3e7192d) (w 0x28c0d94e6b8af6 0x6aa73ac5831cdb 0x17f46274e7784c6 0x39e63f782a8989f)))) (q (q (q (w 0xe920e7c1cf0209 0x38344894e7b8812 0x19f43ac4e0d8852 0x118c34f86609cfb) (w 0x1a7c04d82dc9cff 0x3400b888c9d03 0xf0a741ca570026 0x3345894e858806)) (q (w 0x2e40fa4b1388de 0x1cb2744c5c51d0f 0x1d7c5ca86f706d6 0x2e7411a8ba29d17) (w 0x90446f4e8d8b4e 0x9445bf4e8f84a6 0x44c092879896ff 0x3a4e34487589d23))) (q (q (w 0x340098017117d 0x16cc7284e95924a 0x149429880129ca3 0x19dc3448a949d2f) (w 0x3a6e5ab87709d33 0x364274ec3bd0601 0x37ba6c8ca9f001a 0x8fc30f4def8462)) (q (w 0x27c2c24e9f8a3a 0xb6a750c1ab035e 0x3a8e049828d06de 0x3a960bc85790ad9) (w 0x1c1a753c69915d5 0xf92754c34b0a0a 0x25fa1f2c2ef05f2 0xd8466b4eab82f2))))) (q (q (q (q (w 0x3ab6228855e99af 0x35ee03b835f1af5 0x3572632cc651189 0x2692137c26d04de) (w 0x1d144cc4d5d8e86 0x9be673826e9d5f 0x3a92674c36119d1 0x10d43254eb18bf2)) (q (w 0x1d0c4d64eb384da 0x3ade3ac89a49d6b 0x107275cc2b31d5d 0x34a40c94ebb8466) (w 0x150c13380f09d7b 0x3b062318eae9d7f 0x335a761c0770331 0x1d244d24cd78d16))) (q (q (w 0x3b1e3a4897e9d8b 0x2c4a764c6f30ee1 0x22c0d54b13810e 0x19f44ca4ecb82ea) (w 0x1cdc4ca4ecd9342 0x2c72768c6851d9f 0xf145af4b1d8b06 0x137c19286d89da7)) (q (w 0x30a62c18c2889bf 0x6bc0d580a30b09 0x145e2d285169dab 0x33225a6cb4d176d) (w 0x30fa76bc0830f52 0x13dc31d4c3f86d2 0x24c61e689309db3 0x187a76dc4c30b5d)))) (q (q (q (w 0x269276ec5d30a12 0x2d0c2a74edf8e8e 0x3b8e3438eb29dc3 0x2662762cec512fd) (w 0x1a0c3358987161a 0x3acc76089869dcb 0x263c3ac88c11122 0x15ac77289a51dbe)) (q (w 0x3b7c4c78ec502f2 0x262c4d28737132a 0x1a0c7594ec18e72 0x1d247554eb3934a) (w 0x3b160b68b0c9d57 0x269476f8eab131d 0x3b9676f898f161a 0x26b2773ce931349))) (q (q (w 0x158432e4ee99aba 0x3b7c4c786f30ede 0x1d0c4d687451332 0x23047734eeb934a) (w 0x3acc7674ee79122 0x3bac759c9a11dce 0x15ec4c385751316 0x3b0676f898f1d82)) (q (w 0x2fe4767c7391315 0x3b32773c10912f6 0x3b444bb8737195e 0x3b9c59b88c10eb2) (w 0x1d144bf89ad1332 0x3b0448487490e86 0x1b343af4ec1934a 0x1b2c29b87349d9b))))))))) (q (q (q (q (q (q (q (q (w 0x3b9e65889949da3 0x3ade59b88c11d6d 0x4244bd826d070e 0xe1c59b8e729dd7) (w 0x3b043338eea9ce7 0x39a467489769dd7 0x3b044d08667134a 0x263c75589a51d8e)) (q (w 0x3b3a674c9a51dbe 0x3bac6748909023e 0x2694757810912f6 0x99c2a1863899d3) (w 0x22447718ece9d57 0x26544c387591182 0x1a7434a869b12ee 0x199c4d287451332))) (q (q (w 0x26564d48ce91d82 0x2682137c68f04dd 0x25fc4d689991dce 0x1d0c3a286890d06) (w 0x33a64d287590e92 0x265477487791351 0x1ce43c389949d5f 0x232c3d08bf91316)) (q (w 0x2694137897719d2 0x15c4757810912f6 0x232c3d08bf91316 0x263c137897719d2) (w 0x4244bd89a51dbe 0x3acc3bc8eb49d5f 0x15d44c58995134a 0x3b7c4c78eaf1212)))) (q (q (q (w 0x335c4bb4eaf9352 0x26a43bc8afd1342 0x23044cc87590cce 0x26b44bf87450fee) (w 0x35743a48811166e 0x15cc484898b17f2 0x263c75789870af6 0x4244bd89a51dbe)) (q (w 0x2bf44c34cd7932a 0x23043ac8ce90cce 0x2fe43a28b371332 0x25ec4d28edf131e) (w 0x1ce44d44ce98212 0x26a6674898b9316 0x15a43b58eb90745 0x26a448481790756))) (q (q (w 0x26544d28edf131e 0x3b1c6ae89ad19ae 0x35ac4d04995934a 0x263c347868b130e) (w 0x26b44ca89771dbe 0x26943a289990e86 0x3b924d4ceb71343 0x26943a2899919ae)) (q (w 0x24245fc898a9333 0x4244bd89a91332 0x6b413089309317 0x1ec48488e102f2) (w 0x1944c5898704de 0x1d6446587fb1a9e 0x26a41c18387020e 0x9b43a4897f1342))))) (q (q (q (q (w 0x25dc66b8edf131e 0x4244bd89a5132a 0x9b621489128213 0x1de4764426f9c62) (w 0x23862bd8ec48853 0x3292484c5831229 0x15dc70349138efa 0x24c62c18e4c922b)) (q (w 0x3a224bbc1831625 0xeac765497b84ca 0x261e34c8afc92ff 0x21a2430c23d10c1) (w 0x1c50848698af6 0x263e3438d1e9317 0x359a4cac6b319bd 0x9046d749998ae6))) (q (q (w 0x2696722826c9343 0x37924d4c24d1af5 0x1a7474549ad8efe 0x262e047898a9423) (w 0x366240fc4c3103d 0x2a0a01cc49d0072 0x23fa589c6790d0a 0x12aa5fcc9cb0142)) (q (w 0x245a652c59f0b4a 0x7f2476c8ed1712 0x2e263af84df89be 0x335e37e85fd0edd) (w 0xb2266fc285070d 0x20d2674c2a500d2 0x1dec3b748358212 0x353e3be8dfe9a3f)))) (q (q (q (w 0x18ea26dc4db0ebd 0x3a446524d5d8a7e 0x359e0848bb70aa2 0x1d1c6bdc751152d) (w 0x14f42be86309b33 0x17e42bc8eaa9b5f 0x2adc65089729bcb 0x37fe4f5892b140e)) (q (w 0xeac0bc8c5d191d 0x22c15882dc9c0f 0x3c003814a9c63 0x8b412a81d68297) (w 0x4e46e841d78456 0x39163a48a089ba3 0x1a0c5224e4d8e86 0x198a514ca291512))) (q (q (w 0x1d1c69f4e898dfe 0x3a2e37f87769a7f 0x34fc502875514d9 0x237c124892e9d57) (w 0x8d411f88dc8493 0x3b6431a42498492 0x3ace2fc856e9d5f 0x3ad629b85c50c6d)) (q (w 0x3ade29285fd0c6d 0x1c4c38c83091329 0x36d61268db49d73 0x7dc1a383211d39) (w 0xc861138b1b03ea 0x3a7602e80610ad9 0x3b0602980570ad9 0x3112762c17d0ad1)))))) (q (q (q (q (q (w 0x97c1124ec788c6 0x14e4296800c9d97 0x3b663bd8d349d9f 0x3b7e30f84c30c35) (w 0xa82629c10918a5 0x42426542a18212 0x1e2608487888997 0x1e32002c1090009)) (q (w 0x4243cc478d8212 0x1e3e084878e8f33 0x20123cac1090f29 0x42406348058212) (w 0x201e0848806818f 0x1e4a400c1091001 0x4243da47938212 0xbb608482ec8f6b))) (q (q (w 0x229a3dfc1090f7d 0x42459148a78212 0x34be0848d2e9647 0x349a683c1091a0d) (w 0x4246b14d278212 0x331e0848cc69ac7 0x1842084c1091d21 0x15d453646118b2a)) (q (w 0xac416f4e919252 0x4cc5164ee38116 0x1fc41534ee58252 0x200c43b42a78f2a) (w 0x83402387989dcf 0x4840ee810f0416 0x82c023820c821f 0x44c08481c3008f)))) (q (q (q (w 0x1f5c439810f1db6 0x3b7c27484ab0ffa 0x1f7c35a861b0c3e 0x43e417888b104e) (w 0x2012090c6971ad1 0x3e410541dd8f2a 0xd6c59147fd81ee 0x1ce4559435b90ba)) (q (w 0x1d0c76dca5b10e7 0x3bae08f8ba49dd3 0x3bb64e5827d1609 0x29b40bc8b491619) (w 0xacc59d83a09ddf 0x3bac4948a051dda 0xacc34c865e9ddb 0x43c17488a69de3))) (q (q (w 0x187c76f84e90a36 0x9dc417888b1996 0x272c20e8ba5160a 0x291c7768a8b1de2) (w 0x281449481791dde 0x3bac1368a6d152e 0x1ad436d82411dd2 0x1d342f283f90eca)) (q (w 0x43e3a787430e96 0x229e531827d1379 0x2c16524851d1201 0xfe40878d6f11b1) (w 0xc54397410f8482 0x1e243d14d6f863e 0x1ee2776c0831dd3 0x1e543c788050fa2))))) (q (q (q (q (w 0x1f4628d87188f73 0x3bbe2ea859f19ed 0x2834516808b0365 0x4c4664b7d96fa) (w 0x3bce53c8017001a 0x3bd636585330e55 0x3a5277bc7990955 0x11fa77cc5cf0b76)) (q (w 0x15a277dc50b08a6 0x1b1439a4efd82fe 0x7ec10a81fc9dff 0x85626c84da83f7) (w 0x136e16f802f05b1 0x3c063a187451535 0x3c0e08f8117127d 0xc8e192832303f9))) (q (q (w 0x2bca782c3a91911 0x3a760bb8e9d1d82 0xf8a14bc2970c9d 0x2de21f1c2ef05f2) (w 0x175442a4b798af6 0xcc43774ec18bb6 0x3c1e5ab87768ddf 0x3bda705c3cd1c15)) (q (w 0x16042ab4ef78862 0x1262784c4470276 0x3c2e2238557005a 0x1992786c2b30cc9) (w 0x1d7c5534f0f853a 0x197a788c6b70b3a 0x18432e4f138d2a 0x249278ac6b90cbe)))) (q (q (q (w 0x210c22d4f17826a 0x11bc715445b90aa 0x3c660bc83a09c57 0x3c6e0b581751049) (w 0x2a9a78ec237032d 0x1d1c5344f1f8e72 0x1ae4791cd691e43 0x3c9e09981aa9e4b)) (q (w 0x315278dcf1b073d 0x1a7c1bc4c5580ba 0x3ca617d82f50d36 0x3cae0b6812d0361) (w 0x2aaa796c1790365 0x1cac3be8f2f8e86 0x2a8c35b86b90a86 0xbec17a837706f2))) (q (q (w 0x3cce7978aa29e63 0x20c4210824112d9 0x1ddc46583e70812 0x11c434785610eb2) (w 0xd3c25c86b91486 0x3c5415d8f331e46 0x2a8c4e386b90cbe 0x3cd67988a7905f6)) (q (w 0x2a8a79bc6b90cb9 0x1d1c5514f398e86 0x4cc094842c9e77 0x2a9a79ec261035a) (w 0x92c21083e70852 0x24940bc8f3d1296 0x1fec165806500fa 0x1a3c3ac88cb1062))))))) (q (q (q (q (q (q (w 0x3cec53484631486 0x197c78a829d0576 0x29e479b8f351e66 0x267c35c8aa31e62) (w 0xde41bb89c7069e 0x1d6278ac2fb05ea 0xf9c1258f31992a 0x1ae46f2877114f2)) (q (w 0x1c9c3338377069e 0xbd41bc8f151546 0x3cd65518f2f05f6 0x279413e8ce70599) (w 0x19463283a91e6f 0x5e479a894b1e7a 0xddc4e3834f133e 0x2a8c34a8a870cce))) (q (q (w 0x3c5417d82f506f2 0x9c79b499f88de 0x3cba632ca87069e 0x1d0c6c24f378bf2) (w 0x1f46328a791e6e 0x199c4e3899f124a 0x1a547948a430e4e 0xbd41bc8f151546)) (q (w 0x2dea4cfc55905f6 0x15c44928a57086a 0x1f46324b7b8af2 0x252c1ef8aa698cb) (w 0x359c0888f1113ca 0x12ac3cc85510a9a 0x1b403a85130a16 0x10d4240847f19de)))) (q (q (q (w 0x3194492857514ae 0x2be44268b7b14f2 0x267c3ac88c11192 0x271c51086b108a2) (w 0x3ca452187270cce 0x3c545518695150e 0x156417d82f506f2 0xf14788879a80eb)) (q (w 0xf9c52b841b086a 0x27941d4839f0e82 0x20c43fd82c704fa 0x249446588c102f2) (w 0x2a1c1a78c650eb2 0x30dc5a041118ab2 0x3cd42fd88251296 0x12e42bc8ea5188e))) (q (q (w 0x29e415c872906ee 0x1d4332829d0222 0x3ca45218aa30d72 0xbd41bc87270d2a) (w 0x271c78a866705f6 0x1f467382ca8223 0xa74088892506ef 0xd3c35c80750cca)) (q (w 0x3ca45218667138e 0x2a8c7908f151546 0x4463a48a0080eb 0x2a8a03acaa300ea) (w 0x2a8a394c6670eb2 0x1024088499f8e92 0x1ae40644b418eee 0x2dee78b894a8193))))) (q (q (q (q (w 0xfe4632c2390841 0x1ca41f38c9499cf 0x249455582390eee 0x6140bc8f3912da) (w 0x2804064834f0d72 0xb545b68075133e 0x1d44cf8a010192 0x29a2394caa31e42)) (q (w 0x196264ac46f1e76 0x267c50080c905aa 0x159464a84710ac2 0x158639480750972) (w 0x280232cc6b91e19 0x1d432c8729933e 0x29a43aa8a008cb3 0x158479484630192))) (q (q (w 0x2a4a03ac0750cb2 0x1d603a85618e8a 0x2aac32cc60d0eed 0x1ae42fc8776933f) (w 0x30c635c8c309403 0x201a03ac0751545 0x329464ac3c70796 0x3c5613e8b149e1b)) (q (w 0x2e5a78bce271cc9 0x3ba40404f29886a 0x3ba612884208103 0x2dea79ac7451545) (w 0x4a44124b7b8496 0x3cfe2048c4a9e6f 0xb327a0c1730ad9 0x372c0d64f4380fa)))) (q (q (q (w 0x201c4574dcb8ad6 0x3d160308472915f 0x2dea7a3c6e11645 0xdfc2114b7b84a2) (w 0x3d2e1998b229e93 0x11fa7a6c11f0f39 0x2c8a5eec64717ba 0x108a7a7c6bf0d7a)) (q (w 0x306c5d44d539aa6 0x33464188cd09837 0x29a202dc05b08e5 0x5342e985dd0ada) (w 0x1dc12781970c3e 0x12542a089c711f6 0x142439686a7091a 0x1d435b86b90e62))) (q (q (w 0x192c1868646891b 0x12563ca8d2e861b 0x9e613c83590599 0x23ea60cc17b1831) (w 0x9441268a790a86 0x3d4e79a8a929ea3 0x2a7c55387791e5d 0x77c6834f2f9546)) (q (w 0xedc18583f706fe 0x10840cc82cd01ce 0x1f3c3fd87b30846 0x1ac43ac88cb1062) (w 0x3c820efc35f1546 0x77c5558c319862 0x14f42a188fb11da 0x1cb433389c71546)))))) (q (q (q (q (q (w 0x3cbc3988f510a12 0x2a7c03a86b70d72 0x123452141df924a 0x2a1c52b898f1b0a) (w 0x187c2e987370e72 0x23243e7884d1116 0x77c53c87591196 0x1cc433385091ea2)) (q (w 0x1ae44e38f2f0e5a 0x249454f80750d6e 0x18820efcaa71546 0x10ce28984331a12) (w 0x1cc035878d1015 0x1a742b0448d86ce 0x2a7c0ef8f2f0e5a 0x2a8c03a86b70d72))) (q (q (w 0x263e2bb8c3283bf 0x1212619c8a30f7d 0x14fc3194d0980fa 0x3d464038cc89e5f) (w 0xa8e40082a30f1d 0x106a7aac3610e35 0x1dec6184f5786c2 0x30c679c8aab1546)) (q (w 0xf9c79d8a0114d1 0x280679c8aab14f2 0x8e44b686011681 0x20c435c8a010842) (w 0x77c34587591196 0x3ce45558a791546 0x271c1b08925138e 0x1ae45e74a0183be)))) (q (q (q (w 0x2d062e98f391556 0xf2c5cd859f1e95 0x1ce454389e514ae 0x143c1db87370e76) (w 0x186c30f84231dbe 0x20c451086b104a2 0x232444588cb0ff6 0x271c34589250eb2)) (q (w 0x2e6e0ef8aa31402 0x1c3435c87870ee1 0x28043098f391556 0x2e6e5cd83e703be) (w 0x3d2e0a9815d0f31 0x232c4188b9b1dd1 0x271c34589250eb2 0x2d040ef8aa31402))) (q (q (w 0x1d6446588311dd2 0x28044e3868b124a 0x271c1b081df1546 0x3245494a0183be) (w 0x1b0a5a0c6670ce2 0x2d045514b9b898a 0xe7a5a0ca0103be 0x30c453c4f59874e)) (q (w 0x1a7c7924a79954e 0x3c961ae841a9863 0x199c3388d691525 0x187a7adcaa30d72) (w 0xc243894f5d9992 0x30c47a943098e32 0x94430f851b1486 0x28043ac88c91116))))) (q (q (q (q (w 0x24945518a7903be 0x3c82500c7291682 0x2d063448a431eb6 0x1e8478883c5158d) (w 0x249455187591196 0x77c38687610f0a 0x279408f854f0c26 0x1d644608af90e76)) (q (w 0x1882618c9251546 0xd5c5914f218b4a 0x10842f183cb078e 0x37ac1f3896d083a) (w 0x2aac08f87770812 0x1ae439d8c3113ca 0x28042e98a210d62 0x230457c88cb1062))) (q (q (w 0x232444582510a2e 0x77c55189250eb2 0x21f2492caa30222 0x24945534a0189e2) (w 0x1ce452b492594f2 0x2a8c5a08aa7124a 0x14fc2c441df83be 0x1c6a492c6370c6a)) (q (w 0xfb44024b418986 0x3d6e6bf8c3187ee 0x193a7afc0310aad 0x30ba244c4910912) (w 0x147447d44918af2 0x33c44324f618c3e 0x3d96353872c9ec7 0x3c9a7b3c29d17bd)))) (q (q (q (w 0x143c6524f27812e 0x2884358861b0c3e 0x336c4124f6994f2 0x252c47d80550122) (w 0x94c5bd81ab12da 0x77c11782410496 0x28543ac4b7b94f2 0x3dae39d8aa6942b)) (q (w 0xe841f38b7b1429 0x5e455183a9073e 0x2dee79d8a6903be 0x9044b68f39133d) (w 0x29a435c83610846 0x232c41883e71e76 0x267e5518a790eb2 0xeac1d182b30ac1))) (q (q (w 0x77c0bc899f138e 0xf9c5518f3b14d2 0x3ce609d81b0933f 0x1e0a4cfc99f153d) (w 0x1adc35c872d0e6e 0x1ade53c861300ea 0x3ccc3b88779154d 0x1e0e4cf83e70d72)) (q (w 0x1adc4cfc60d17f5 0x29e430986950e6e 0xe0c13e8a871ea6 0x25b43d08f3b14d2) (w 0xd8454f8a150482 0x1d6446588310836 0x2dec4f2878314f2 0x2a4a799c9c71546)))))))) (q (q (q (q (q (q (q (w 0x2a1c35b8f350d2a 0x3ccc204838304fa 0x25b420d8361153e 0x232c12088310f42) (w 0x279453c8759142a 0x271c3c18aa316f6 0x23ec71a8e1e8d6f 0x90412987a112da)) (q (w 0x29e43ac8a151196 0x2a8c79d8a6902f2 0x1adc70fc1df0756 0x4445bd89e50f06) (w 0x15ec70746b79546 0x94c5bc88fa8f07 0x2dee53c81df045e 0x2e82707cf6b13c9))) (q (q (w 0x39ac2b04e35886a 0x2a8c79d8a6903be 0x3cd64488e349e67 0x2a1c55187591182) (w 0x3c7c52b8aa70e6e 0x290a543c9c71c1e 0x1ca2543ca871e66 0x29a40ef8a8702f2)) (q (w 0x2e7c16b47299e76 0x22c03a83ab0562 0x20940888b9f83be 0x77c08381330252) (w 0x232c3d083cd1296 0x2c8a799caa30eb2 0x3db64308f538a22 0x9842cf896d11f6)))) (q (q (q (w 0x186c30f8edf04aa 0x15ec0518b7b035a 0x29e40ef8a210d62 0x77c1d58f1a8d63) (w 0x1dac788861a96f7 0x11cc4b68ccd0482 0x2db41d081c71842 0xbec35c8825020a)) (q (w 0x77c1d58a790972 0x1a8c54f44b996f6 0xb5c1178f690536 0x2e7c1588ee30212) (w 0x12e401e808b12fe 0xdf403a8a2105ea 0x3d8203ac1df0756 0x29e40ef822f04c2))) (q (q (w 0x1d404b81aa8537 0x290c14d81df0756 0x29a479986b10222 0xf1c1e583c51e76) (w 0x1e8441883cd1296 0x1d64464888b1196 0x383c35b8f1f14ae 0x44203ac7291546)) (q (w 0x77c551807502f2 0x39b203acf3b14d2 0x10d43cd429b8af6 0x77c0998f368973) (w 0x1ade1298e208d63 0x1d42e986b90eed 0x295c2ba85688e53 0x41c5cf86b08f37))))) (q (q (q (q (w 0x14742ce86208d63 0x30c47d81fd04a6 0xbd40d58097013a 0x30e53c81df0966) (w 0x10843bc8365153d 0x361439483e7154e 0x25b447d85e51556 0x77c117825504c2)) (q (w 0xbd653c80750ba6 0xf1470f83e71e35 0xbd40d580c3012e 0xeac35887831486) (w 0x2a1c79d8a6903be 0x222c46587a11062 0x30e55187591192 0x10342f287291555))) (q (q (w 0x29e417f82fb12da 0x30c08842f580ea 0x30e5518f6b13ca 0x1d6446587a11c15) (w 0x30c4a58f6b13ca 0x29a40ef879b1546 0x1d603a85d31e76 0x1d40b9817905e9)) (q (w 0x1d60ef8f3b14d2 0x1a3c5498f231485 0x199c35c89c70cf2 0x1582061caa300ea) (w 0x2a8c03a86670192 0x4943c740758186 0x2a8c03a81108187 0x13c4273871880eb)))) (q (q (q (w 0x4463008ed88193 0xaf20efc77b0ee5 0x102411580590686 0x24ba17ac2591cf6) (w 0xbee49c89531cf6 0x16b217ac60105e9 0x16b217fc80310ee 0x1ea404144b3894e)) (q (w 0x10243be87748ac3 0xb3419582a88d63 0x1dc16642c98592 0x1ae67a58ca48657) (w 0x2a72394c73713f5 0xd9438d479b8e26 0x277408889ec8f53 0x20964e8895913d6))) (q (q (w 0x23ee13e83cd0715 0xe2a254c4a90b59 0x24aa4a5c3cb0506 0x292a4b6c90f0e76) (w 0x25fe4f9895f0222 0x323a4e3cca112c9 0x1d41d483a104e6 0x1a6c29e849693cb)) (q (w 0x290e34d84969443 0x1cd252bc3db196d 0x27e2362c6c50d42 0xea41d049c7938e) (w 0x29e61b08cd494d3 0x281a543ce791001 0xb22549c92b0752 0x13bc38942c98fda)))))) (q (q (q (q (q (w 0xf2c1c54a9f89ca 0x3340314aa384ee 0x2aae34a8cdc954f 0x2002252c4a50951) (w 0x12ca254c3eb07ea 0x132441a44b38946 0xaf25bdc54f0aa2 0x171c4a4405980b2)) (q (w 0x14143bb4b9f94ee 0x160c10d4ccd8456 0x41661081048437 0x163c17f84cf1681) (w 0x9cc1ce4b418192 0x9dc1e8838a9843 0x33763798f1287a3 0x361622b806d0901))) (q (q (w 0x383e4f5873f1519 0x347a4e3c9c71239 0x1cdc4ef4e1f8dfe 0xc0603a83009cdb) (w 0x2e52566c0751599 0x1d45e84b9580ea 0x2cd603a8b3497a3 0xf5a5abc07516ad)) (q (w 0x1d464d43d780ea 0x323e03a8c8e9937 0x32656c0751959 0x1d4009400d80ea) (w 0x5e03a80168027 0x35b2410c0751041 0x1d44344d6d80ea 0x3a6e03a8e9a90d3)))) (q (q (q (w 0x3a5a508c0751421 0x1d47674e9780ea 0xc8603a83209d9f 0x3c1a703c0751c0d) (w 0x271c540407580ea 0x3446749c793ba 0x3b8e1f788049db3 0x3c1e00680171175)) (q (w 0xadc1b686f718d1 0x3c4600b889898d3 0x3400b80131179 0x3c6e34f84969e27) (w 0x3c7e27684e708fd 0x3b6600b80131db1 0x3c8e006801710f5 0x2e22799c40b0601))) (q (q (w 0x1d7c39b8d1f0e3e 0x2db43834f378c6e 0x1d7c27c871f033a 0x24420cec6370c6a) (w 0x3d864e88f3b823e 0x3da6483811f12b1 0x3c427b5c0b10075 0x2012788c00d0026)) (q (w 0x27727b7c3c70796 0x23727b8c91d023e 0x3aa41154f73849a 0x37d62058df49eeb) (w 0x3dde493811f13cd 0x2ee44828123121d 0x3de62058e8a9773 0x3dee12a825b11b9))))) (q (q (q (q (w 0x3dec497826111bd 0x3df65ca875e9ef7 0x1542597cb2f1269 0x1cfc52b4f7f8876) (w 0x2d5c5e88b2894af 0x8f446d4b29880e 0x3e0e1588a689f03 0x3e1605185830361)) (q (w 0x3cda7c3c36901d1 0x6747c4c77b172a 0x1dcc2038d1f172a 0x2c8a0cec3ab0ef6) (w 0x4cc4664f8b87d6 0x7241804f8d8252 0x7f40fb80b71f1f 0xfd45914f91972a))) (q (q (w 0x10141ff83009f27 0x3e5e27f876e9f2b 0x3df27ccc6cd1599 0x23a27bec71f0df6) (w 0x1de47cc4f9b8a42 0x1dac0688b169f33 0x9540fb8321172a 0xab406a8062962f)) (q (w 0x5c0098018855b 0x1a7c23a4f9d801a 0x18a424c84a100be 0x71c1904f9f8bfa) (w 0x4bc09f88be9f43 0x1df46a34fa3920a 0x3e9e1a78b2c9f4b 0x3ea61e582830705)))) (q (q (q (w 0x3e227d5c6db1cb1 0x2b327c4c5c71bea 0xc8e3bd85c70646 0x3e263bd86011f11) (w 0x1a7437983710e59 0x3c8e0098f229f5b 0x254a783c0131e0d 0x3440754faf8b4e)) (q (w 0x3ece37087189f63 0x2baa7dac4370901 0x3ee645e8fb78d3e 0x3eee045816f0355) (w 0x3bda0b4c1691f41 0x4743cc4437886e 0x3ee44404ef7821a 0x3ee600a81689f43))) (q (q (w 0x1dfc7dec52b0c6d 0x3e545dd83009f7f 0xa2618582889f83 0x11fa7e1c387070a) (w 0x98c0ce4fc58986 0xc8c6474fc78b8e 0x5c412e81ae8647 0x6040bd8a2c9f93)) (q (w 0x3146628865e9f97 0x3f364a781191251 0x1c627e7cadf13d1 0xc5c5ab4fd197a6) (w 0x35ea7e9c39d05ae 0xacc6bd4fd596da 0x3f665b68d989faf 0xbfa7edc74713d1))))))) (q (q (q (q (q (q (w 0x169c5e44fdd8992 0x2ac2a94bc99b86 0x2b7a055c5ab0872 0x5d40a344398e8e) (w 0x3f6a0a3c0ff000e 0x16d44ea44398872 0x14b429c89d48aa7 0x2b7e74283008b57)) (q (w 0x18ea6e1c12f182d 0x2752742c77f0a86 0x90c5fb4fdb8bfe 0x24a47efc94f1f9a) (w 0x2edc28e8b509fc3 0x3f8e30389d496a3 0x3eec0d580971459 0x34960438d249f77))) (q (q (w 0x3f864a785a71fc1 0x399a7f2c5591d55 0x2f441c74e678d3e 0x1e3c7604fe7826a) (w 0x3fae41888b89fd3 0x399a57dcafb176d 0xdbc692408f811e 0x16d42e280169a4b)) (q (w 0x3fb67f584209ccf 0x2e527f7c0230aa1 0x171c7174ff18692 0x326e6be8c9a9c5f) (w 0x347a5a6c59d1699 0x17142a94d7d8dfa 0x3f8e3078fe28aa7 0x3fce2d985c31db1)))) (q (q (q (w 0x28127fac17116d9 0x1d1c5594ff78eaa 0x65603581949ff3 0x3eea7fdcf4b0955) (w 0x11c20b4c9a702d2 0x3ff602f8fbb8dfa 0x3ffe1158ea90eed 0x2752800c1c71459)) (q (w 0x32b46cc50038a62 0x401e3a68a80a00b 0x10b2804c75114e9 0x48c5e4500b989a) (w 0x40365a18e0a9793 0x2d5c1ce500f973a 0x404e737828d2023 0x39ba80ac275178d))) (q (q (w 0x1b8c59150178d32 0x93c2908620a033 0x169c1228ba2a037 0x100c5dd501d973a) (w 0x407e3c784a89777 0x354a810c3ab15ed 0x23fc126807906ca 0x408e20283a49aa7)) (q (w 0x40960c98f4d0f8d 0x1cd2813c5370c75 0x17cc4ea50298a66 0x40b611c8192a057) (w 0x382a817c43510d9 0x1dec6495031966e 0x40ce3a38ff914fa 0x1de457a82b30d51))))) (q (q (q (q (w 0x1d1c0b8874d156a 0x115c6b350358c7a 0x2be44248efb17ae 0x146c6ee8885110e) (w 0x1d3455a8779155a 0x3fe421c903512e2 0x1d1c52384351456 0x3a241bd5035a066)) (q (w 0x39bc438828d08a2 0x136c11782610bbe 0x28345be8971012e 0xacc0a6816b02e2) (w 0x30944a78d9916da 0x2ad43bc8aad0a36 0x184c2c290350e9a 0x10e42ac85492066))) (q (q (w 0x1d1c52389291ff2 0x2db21bdc5591d56 0x2a5c7788ea71ffa 0x15643a68ab50ea2) (w 0xdec5458eab0e8e 0x1c621bdc5590e8e 0xa42a84c258a42 0x2cdc57c838716f6)) (q (w 0x1a7c159901296f7 0x28c4d38a0d1b32 0x2ad42ac8eab1de3 0x3f663a68fd90e8e) (w 0x3ff612983650841 0x3f662ac8fd91d55 0x153c00185a51715 0x2dee57c8b7b0aa2)))) (q (q (q (w 0x1d1c4948fd906f5 0xdbc1b4830086f7 0x94c5818ffc9717 0x3bbc7ae4fd98a42) (w 0x3d761e58413100e 0xdec809c3ab1d55 0xdee3a385591252 0x120428a80731ff5)) (q (w 0x1544435884b08fe 0x70221bc153086e 0x1e6407e8385078e 0x2be43eb85510876) (w 0x76c3e38ca5166e 0x28ac7f0819317ee 0x3f6128811f031a 0x337c0e0c5171fd1))) (q (q (w 0x21bc57c87a1110a 0x153c21d86b89fc3 0x157407e4fe98aa2 0xdec2ea85db0872) (w 0x15763a390330bbe 0x2c8c7fdc3570e35 0xe145e383c70c8a 0x22d42a8811f1296)) (q (w 0x169430a8b3715f2 0x64c5fb87c70f96 0x47c515855d02ba 0x9442ea85db0872) (w 0x2ad43bc8aad06f6 0x1d1c7fc90330bba 0x1b6c6028eaa8abb 0x169430a88b51d72)))))) (q (q (q (q (q (w 0x15640c98bf70f96 0x10e42e9811f1456 0xdec12885d50bb6 0x1de455685df12e2) (w 0x3fe481985dd156a 0x21ba81ac55d0e8e 0x1e3c2a7802117ea 0x145c75c8ec10c2a)) (q (w 0x1f1c44288b10332 0x176c21c811f16f6 0x10dc60286db0baa 0x54c0ae855b140a) (w 0x2ab42ae903502be 0x9444b88ab50ef2 0x177c2ee85db0baa 0x28ac7fc85d32066))) (q (q (w 0x10e41bd811f0e8e 0x337c35c861a82bf 0x21bc57c87a1110a 0x10de128811f1fd2) (w 0x3fe455687791925 0x3c6c523455b8e8e 0x10bc21a84510a12 0x223c2a8855f0c3e)) (q (w 0x1f143e78af91596 0x161c0c98d990f8e 0x15240c685590c26 0x19147fd88048abb) (w 0x2f1c2a88795078e 0x22d44a58cdf070a 0x221444487a115f2 0x10dc287861f111e)))) (q (q (q (w 0x5740a98251023e 0x9442ad855d086f 0x10e408f87471456 0x57e1bd903302be) (w 0x1f147538acb1d59 0x1d540c98a051b32 0x2a2a1bdc11f04a2 0x3fe40af855b8e6e)) (q (w 0x5c40b4415f8e8e 0x67455a85eb12e2 0x171c2e989a70756 0x48c4a78eab04c6) (w 0x3fe421c8559020e 0x5a63a38a7d1252 0x17ac04b8cad1569 0x3fd45b68971141a))) (q (q (w 0x161e1d58751152e 0x8cc4a785c70339 0x1d3455a8c2d12e2 0x1d1c4d38ff9045e) (w 0x74a0cec3ab0ba6 0x1c1c7298b6d0206 0x18c4292853113aa 0x10d42ce8a4715c2)) (q (w 0xeac61685510a9e 0x1dcc20084071a3e 0x269c4948a7d1f8e 0xe6c73a86a88bab) (w 0xeac17082d70566 0x1d7c31581b28bd7 0xc7418f8a0d01e6 0x2742f5828d0636))))) (q (q (q (q (w 0xd3c1b288ff04ce 0x17544378831083e 0x2d5c7e3894f079a 0x1d3455a877307ce) (w 0xeac2c38aad033a 0x57c4d38ff90872 0x29f42e9863d1252 0x153a0b4c1690e8e)) (q (w 0x6765ae8ae11b8e 0x5a62ac81691d55 0xc6e2d985c313a9 0x18e42d984f913a9) (w 0x291c5708c570c6a 0x34d4755441f94fa 0x177c2ee8971156a 0x57c2ac85d302d2))) (q (q (w 0x3f1c75541698e8e 0x3fe44d385591926 0x29f421c8123129e 0x198a2c3c7471252) (w 0x28342b284db0e42 0x269c5b6869d1422 0x5ac7028a0c8bbb 0x171c4d383ab0646)) (q (w 0x17cc4ea8eab04c6 0x161c64986010bfa 0x15640838123129e 0x29f44948ff90872) (w 0x40bc20f45878e8e 0x253c21c83cd1a3e 0x324c7fc815f1f8e 0x269c4948a7d0b0e)))) (q (q (q (w 0x1bcc6cc441f8e8e 0x31c3f08af90baa 0x107c13388ff0156 0x2d5c1e682330606) (w 0x347c3b9894f07ce 0x269c51584391f8e 0x3fe4088897102be 0x24a40b485871926)) (q (w 0x315a055c74714fa 0x31e53e8a4715c2 0x2db47e980971419 0x316413a86bb0ebe) (w 0x10d47eb8d99169e 0x107e1d58747134e 0x9d46cc869f1cdd 0x52c23a45d5969e))) (q (q (w 0x128424c8f850d3e 0x98c2ea842f1f3e 0x2b8406380a30a62 0x27542e1841f148e) (w 0xeac05585fd0be6 0x10e41be85590a92 0x161c649815f1ff2 0x3aac3a3892914fa)) (q (w 0x2cec19140ab8ab2 0x3e244b88163140a 0xc8e131814d134e 0x41c091894f1926) (w 0x29f44948ff90872 0x3f5220fc0ab0e8e 0x24a4055814d0756 0x195c35444758e8e)))))))))) (q (q (q (q (q (w 0xc6417082d71a3e 0x68c180831f0d9a 0x2eec0d2875f0b06 0x171c1918b951c5e) (w 0x5343008df5134e 0x10d40ce41a584ba 0xf34705886d1026 0x97430081a5129e)) (q (w 0x11d4502816312e2 0x57c7fc84391926 0x1d1c53e863d1252 0x3bc2055c41f0156) (w 0x2df42c2819d8756 0x184c2ac854902d6 0x36645b681a58756 0x375212ec3ab0e8e))) (q (q (w 0x2be46b3432386ca 0x115c2298885086a 0x674438861f148e 0x67c6568aad0a42) (w 0x39a411783ab1456 0x97413088ff1b32 0x97664987470872 0x2e742d3824b1745)) (q (w 0x10e43a3825d129e 0x1d1c49485591d56 0x3b8a12ec0ab02d2 0x1bfc6d5441f87d2) (w 0x5348098ed488a7 0x15242ac8613020e 0x1be47b28a4688af 0x16742dd89d516a2)))) (q (q (q (w 0x3e643668371167e 0x2ab223ac3e1134e 0x48c4a784751fb2 0x1e3c64783030952) (w 0x58c0b08a051676 0x98412a88ff12e2 0x4944a78457045e 0x3fe421c81130246)) (q (w 0x57c3a389a71456 0x36620b0cc93029a 0x28b45be85851316 0x3a344a78f270252) (w 0x2cec76a902112e2 0xdf42ac8549140a 0x184c31e87470872 0x115e649814d0eaa))) (q (q (w 0x323c3668fad1b31 0x1d1c4d38a051676 0x5340af8ff90eaa 0x1aec56644759926) (w 0x22d42a7871b0b3a 0x187c442888915f2 0x98447f83650a42 0x40844b88e8d129e)) (q (w 0x161e1178aad134e 0x403c4b88255129d 0x115c2c38a0502c6 0x1d1c649816108ea) (w 0x5340af8ff90872 0x24a40b480ab04ba 0x44464940ab8e8e 0x58e1e281fc82c3))))) (q (q (q (w 0x1d1c7fc80ab0ab5 0x29f40b08ff88157 0x17a47ee41618e8e 0x11447db41698bce) (w 0x291c0b4855f1b32 0x2be45658551086a 0x64c5fb87c70f8a 0x5844b881590472)) (q (w 0x2ac08f8a2b03b6 0x37ba0b4c7470872 0x5844b88159181a 0x1d1c0b4894f079a) (w 0x58621c80ab023e 0x15720b4cf950749 0x10dc556425d84a2 0x9740a68acd0d96))) (q (w 0x34d42e98fe30b9e 0x28ac7fc874d156a 0x2ac08f815f134e 0x1d1c50281610872) (w 0x34d42e9901c84bb 0x9744a78bc9156a 0x28140b0843902be 0xafc0ab0e8e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,8412530502476195242009),(21,7674638256168252850309),(28,574473094970082794893888102536),(35,86441664369572614550798343),(38,9408979020803177169055),(44,1035923583082487951),(45,1035941177416278159),(58,9408911456361258516642),(64,178283313818643190094904737796),(71,8523301086745326813319),(85,6235476935654773530648),(97,119989023840511190087385094),(99,633901772236091038182087917592),(100,13577312602189103489072),(108,557139212270719285252192338054),(126,1338189008418882929771668297600182904592449542),(130,76773836985477766535348371),(132,15089819494550180372486),(135,572010483016966175),(136,1148557008301383839),(138,10330320812410021150725),(144,1071983720276877513),(147,72845418376549429549342860),(163,7822243731756700311687),(165,954862087519248519),(175,418471791990966387944446402614),(176,453137135405506072215162642517),(177,8117288054694178029629),(180,6752283041383941660822),(202,10330505457795518857223),(206,631410175310249098752077791319),(210,347118423777884223968922201172231846551637),(224,3925084980185476510212366126357855331181182980),(231,986374640124461203),(235,4503234731298638596562915014361230),(238,262463237744553761983627837444),(239,1148557008301703358),(253,67405731857672160349945996),(266,1153060606586691772),(267,67405731727066671241920652),(269,77380144799411770624311449),(292,711654512695975969),(310,548888),(311,186922681524277),(316,10920940921525658525704),(323,10773132750418941878276),(324,10773348932546904498180),(331,8707908163811694452869),(332,1026915284316102793),(333,64987179224159200287596694),(336,2150190453584585897409895756611588),(337,17613609726801645310645872814238875652),(339,252559716987521837668862312452),(340,10847144912193109417990),(342,59848285192545700758487175),(349,819750800968704134),(350,1035923583082487942),(352,1603411766451937316),(353,99135754491495030974652441),(356,7951437456570546440298380358909958),(370,8228216230858358964254),(374,1806001728584532012),(378,631418941572030865646854316182),(381,50176177573767325092659228),(383,262472305979671133941301526556),(384,102266259734690),(388,13577312605488242360365),(390,881501563393400291938766487556),(392,257506036793989633953746812936),(397,1139534415615606904),(400,36890539414285154468593473806165786772),(401,13577312604388730871825),(405,89464347790445215033270289),(429,152464114477142015958780081212700852887598),(443,36573843294899027950485529),(445,38052579403701163342169790677046730774),(448,18740564052032768300023828),(457,3088713),(459,1396146123605008409),(472,9408924972660920205478),(477,1878035133500973082),(481,855787295844065437),(488,11363433064927097757716),(489,21542936680),(491,1139514621721690274),(494,12986944728737727643663),(497,103915929854108),(498,138551150149807),(510,120897230824728158263427102),(519,139650795937950),(527,1819512527802261548),(530,80273342496835),(532,1148557009375518910),(533,887298196832829572),(534,896305396087570564),(537,881519697280694527320983674912),(539,1260136400722567394167932307941522148098777111),(540,712756),(542,1482859),(543,11953940561512800755716),(550,1026932878649892996),(551,1026937276964839556),(553,1153061707842969759),(557,2150187984958800258232302042628102),(558,12027736550504854511622),(560,1148545463832142025),(568,963883583378350214),(569,1035941177416278150),(580,8707894637619850805385),(582,152458630924802334858062705820768063848457),(584,1013431976378949785),(586,262463237744567271133242507268),(594,1567311500640231452),(596,1783483730783207455),(597,15053020595190753755202),(599,923326993851793540),(601,1567305453124837404),(602,932334193106534532),(604,1878056576125411401),(605,986377388634980484),(606,119860593524899),(613,59152755433118627762520994345885483044),(621,8560118009301034123397),(623,594282856124500891624589729940),(651,12987016787981436035104),(657,8892371093253319286929),(681,1013431426018943096),(685,16979525732),(686,230050820507254733788741745557955584114708),(688,123615321566895229081010180),(690,122608969900183),(725,1013429776952729720),(747,119688342092277903713206338),(750,191585055290430656583855517704466562979788902011969656),(759,105785658223679725256687646),(776,8265145769249180598430),(812,1148548761293144223),(856,77077913403056559163367583),(859,1441205211233591313),(864,1639371844329504812),(865,1639370194458083372),(866,77380587593330982452273328),(867,77380144830940816776732848),(875,1135039063399366828),(876,1080994217999302828),(887,13503521126143398363185),(888,13503584176538181550126),(897,1144046262788341966),(898,1144046262788341934),(899,1080995317645164718),(900,1144046262788145326),(901,1144045712428351662),(916,139100435546166),(939,14905536731087909863478),(961,64987179224159199817810068),(964,1751936540138848260),(965,30527332484806378459922440),(966,1769950938648330244),(967,1787965337157812228),(968,2793769),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(972,1842008532686258180),(973,111230030337156604477898832),(974,229252201357332),(975,3514653),(976,3547445),(979,3318025),(980,13577312604388730732561),(983,3186959),(984,3481873),(985,3547409),(986,1769972931565568044),(987,10330505466592283009044),(988,1753254225954763819422961832527388271059811970501207703556),(990,3252503),(991,212945636025492529259076435972),(992,16979525716),(993,3350807),(996,3449113),(998,3514649),(999,3547417),(1000,111225344864159682557190192),(1002,3318043),(1003,3350811),(1004,123709487833241),(1005,139100301197364),(1006,3547421),(1007,3383583),(1009,3547423),(1011,3219749),(1012,3252517),(1015,3252519),(1018,3449129),(1019,3481897),(1021,3547433),(1022,86441664369572614550757395),(1023,14499618272979467206722),(1024,1783483730447679532),(1025,14794766178158820032578),(1026,1819512527466643500),(1027,1842030525603495980),(1030,1445673074249875464),(1031,1445688469291827220),(1034,5679589725277450111145773069705236),(1035,1265545583842869270),(1036,3547447),(1037,14942340130748496445506),(1038,968378385771577503),(1039,229253879308365),(1040,65894390187793823386845316),(1041,1040453574143320214),(1042,6641395372868669702174),(1048,3547457),(1049,3187015),(1050,247610980104290664207699984388),(1051,99135754568056224505602065),(1052,3252549),(1053,3318085),(1055,86441664311034065799340054),(1057,3252551),(1060,3449161),(1061,3481929),(1062,3514697),(1064,14647282314055976140854),(1065,126458199482454),(1066,14610298737421724516418),(1067,3252585),(1068,626470504595802700874704461969),(1069,3318109),(1070,2271892346101135253292025345753104),(1071,4464580495730469937225),(1072,175925014814737),(1073,3318111),(1074,33853944744784538091667500),(1075,187470759460896),(1076,8449622213886123122823),(1081,1745016),(1084,80273342496875),(1085,756685010740740136),(1086,2555846082063747991168796903096350),(1087,1026900988382969956),(1088,900800198816596040),(1089,1589840494832894014),(1093,3514721),(1094,954843394345042004),(1096,3416421),(1097,3481957),(1100,138548264091780),(1103,1143994578694602878),(1105,1531274456545304595),(1107,8412679160296561352741),(1109,1080944183911415920),(1111,1652879341253935148),(1113,24764162152),(1114,3481969),(1115,963850593599782998),(1117,819735405523927094),(1118,1035908187637710950),(1119,684627416702812184),(1121,1148541614534877334),(1122,69521204589656107308613785),(1126,1008886589873487968),(1127,810728206269186100),(1128,657604719426961424),(1129,4685968442362444513312),(1130,1387164214124421140),(1136,1040449724912705683),(1137,107598382910851808959569961),(1141,1387164214594281513),(1142,900803498021822473),(1149,11363649242107258052628),(1156,8892371098750474723463),(1161,9408924968811891458255),(1162,8302025743298712903840),(1170,5192853998656006569545431562518673),(1176,8892362091551219982469),(1181,138548934582325),(1189,1387164214124453908),(1198,711649014467035166),(1206,10200973336),(1211,8523364128893101547655),(1213,8301958157414907936913),(1215,76472860026247664137322526),(1218,1026930674324283433),(1219,8523427204579471057065),(1221,69823878703367138647023751),(1223,68010194889103605864071327),(1226,32946918338680239438708780),(1228,77077913299467169254400120),(1231,77078319199900433156391071),(1232,572017632325533727),(1234,382842804113686548),(1236,279245718563225617),(1238,42041724001885539835292774635983650992),(1243,1878056573977665577),(1251,67704494910301063121977368),(1258,119860593524856),(1266,9408663735841026416790),(1271,1491011),(1272,72846230253995843654844549),(1280,2555858464788871334371309776289822),(1286,824242854582845560),(1288,5192923329041194566386265514852509),(1290,544992733677715488),(1291,9445881505702544326814),(1292,10920940888539705516040),(1293,9371972920119111884869),(1295,8855464075059792781364),(1296,72846304040972138493558980),(1297,8855464076159304409142),(1298,9371972920119112179817),(1300,1080989268317249641),(1302,80273342496888),(1304,8412616117600708796470),(1306,1135039062794510441),(1313,72846304000435343800713412),(1323,544749234551770163685759361172),(1332,824258248752439446),(1340,1657386792460812329),(1347,262474118076966323544475885574),(1353,1135008823070081048),(1359,13577312604388730724423),(1361,1387137825308483604),(1363,59847953106111429574983815),(1365,1148550411634647238),(1372,72544146368541726703468748),(1373,1441184869798633501),(1374,2892057),(1375,828761848849604741),(1376,6936804533563372576901),(1377,6383316631413488566420),(1378,69823140833611887920095368),(1379,1387155418501259289),(1380,1148536666665377990),(1381,3383639),(1382,5192928284428129117191315299475606),(1383,837758051981418645),(1384,544759509646406076895413289100),(1385,1148536666664984729),(1386,8228216247351033626654),(1387,56826191963905616159858828),(1388,689133764974657566),(1389,1013428127551529110),(1390,169328347684889),(1391,77075957759925228714320029),(1392,977347096280104984),(1393,27807507699133690547486740),(1394,227799103071321209012989624332),(1395,2287634982310930284564),(1396,53199193175658590463164552),(1397,1044962120432017577),(1398,38387453493361538668937248),(1399,1148536666664984726),(1400,65288635762665729982627870),(1401,64987179143083960426365063),(1402,9408668240539762811030),(1403,1148519072331456662),(1404,3416405),(1405,1589826199973699657),(1406,8560329699926144901289),(1407,1044962121573015718),(1408,1445708812874547232),(1409,1445708813008764960),(1410,1135017066924613713),(1411,1391646373744869408),(1412,2695449),(1413,229251731456020),(1414,1040450275608436886),(1415,9408812373322373521543),(1416,9408852905719019782279),(1417,1035953266741813289),(1418,270245117921886240),(1419,2865992888066742328871473610975229720875139217),(1420,8117540287063462060180),(1421,67101249760377172994998414),(1422,77380144799410671112683673),(1423,9408812373322172194966),(1424,16979230772),(1425,262470492037476332793191841836),(1426,9408924976506190790818),(1427,7933005284632488460420),(1428,5172487397643522999219932435292308),(1429,17046634583),(1430,175934678630432),(1431,6198831172421740118044),(1432,833250047327371304),(1433,8560262140434176327816),(1434,105015844151461),(1435,3416373),(1436,833250050884157480),(1437,833258850064728118),(1438,9445872508950931939516),(1439,9445872508949925167261),(1440,61146779980866066734346384698002243612),(1441,2793781),(1442,187470289600532),(1443,382843355278901268),(1444,977391630326628438),(1445,977365239832690760),(1446,1607906569784827977),(1449,7969952819276588228755),(1450,8781695141206178586793),(1451,1148522920622260386),(1452,229253879201812),(1453,29319845709414273399390228),(1454,3514709),(1455,1153060607593250925),(1456,3449209),(1457,3088705),(1458,77380587521269540660576461),(1459,77380587521266241588428957),(1460,8855464092651978825812),(1461,42374010718423070333435860550501400712),(1462,1040432681274646678),(1463,999920078253432979),(1464,101166009729078),(1465,34155880916661280966967316),(1466,7969952819276588228756),(1467,176475643224084),(1468,64987179116064012466552977),(1471,86871619936289),(1472,4685909887869767647263),(1473,1441221706256875551),(1474,257520848017045989606124191776),(1475,257520848090832965900962103304),(1476,5192923328738667914020240177209492),(1477,837766848812695697),(1478,229254349103124),(1479,194069977014340),(1480,1139531116677685405),(1481,1441221703438303264),(1482,1139514621251829917),(1483,13134550210372348321833),(1484,89464348029142593159110694),(1485,1639370194458124332),(1486,1531277205324603421),(1487,1139532208941039644),(1488,13134536684180303421481),(1490,279256165802835988),(1491,1531274456545533977),(1492,12987016787981905764384),(1493,633898146676441616215547707565),(1494,9445818464106941382829),(1495,1153061708313059487),(1496,2695465),(1497,1950076232515354632),(1498,12987016787982039646225),(1499,1531279404817883209),(1500,810733705034899477),(1501,77077212197062438848536726),(1502,8412616116498780954676),(1503,8412616117598292582454),(1504,175933739221024),(1505,99136086501361510953328648),(1506,99136086609449551411879944),(1507,1387155418031357977),(1509,3579082728199984250900),(1510,12101573076292473528387),(1511,140203706269759),(1512,851279847053607069),(1513,3023201),(1514,16913318009),(1515,99136086627470547662479430),(1516,1261083214357930004),(1517,1531279404348022804),(1518,32644834507269867032854596),(1519,10920981453922841731110),(1520,154484940767252),(1521,154487558414356),(1522,18777394174305893411925937044559413268),(1523,66497856775238581375606917),(1524,154485544845344),(1525,29319845686869884097691656),(1526,1265562078530797588),(1527,154487088513044),(1528,1603340298196131908),(1529,12986944728738130296861),(1530,1950105371452669977),(1531,3394583733124747935764),(1532,905298849701363728),(1533,9408974511706595901630),(1534,2629913),(1535,2213825479221123923988),(1536,2287612455515962130452),(1537,7047039075114281074713),(1538,1148548761762848927),(1539,10330415389651463372805),(1540,89464237222577360865640456),(1541,62870636653085369849487502),(1543,2213847997219260776468),(1544,549710667369338228842600538132),(1545,10330415389651463487507),(1546,72845455256526777146785932),(1547,716158662482231443),(1548,959367336615452819),(1549,279803768724151286813908172808),(1550,39881383643390443131807643919503704200),(1551,1135011022027194523),(1552,104465954168995),(1553,29319845709414272392757277),(1554,111225344864159682556985361),(1555,186926976696405),(1556,68009493773195773224362132),(1557,1441184868859117585),(1558,1148519072331456665),(1559,999917878961954969),(1560,1819524075560099884),(1561,462799306878925532512718438117670727499780),(1562,9445818464106941358256),(1563,113260906135695),(1564,279796513545776008663348224020),(1565,89464347903039054343880729),(1566,89464679944432381115809817),(1567,62870599741582824055120008),(1568,881445952805698026144964837385),(1569,66497856833787026402869393),(1570,1013430327178879174),(1571,972895730301067411),(1572,968374535333118072),(1573,1153061707440439455),(1574,109413756493959),(1575,1153061708514468047),(1576,76775645027646453677670566),(1577,314470321470415540720478142508),(1578,7969822193993922060423),(1579,77380587521266241387438240),(1581,102767107283359978630840340),(1582,968375087236669593),(1583,77380144799408473029337248),(1584,77379554476576516559077533),(1585,65289410679057909577621637),(1586,1441185968840499225),(1587,7969822190145161576581),(1588,8892371075658985758865),(1589,1040435979876753583),(1590,8707854109071897624645),(1591,1013431976379195542),(1592,846777897163235461),(1593,1035937873579024425),(1594,68010010282024888819695752),(1595,127558852092039),(1596,99136086640974748669059080),(1597,99135754491495030840434705),(1598,1080989263015518249),(1599,828762946817564807),(1600,1040432681274491015),(1601,9372026932528314458153),(1602,67102393539577835217404049),(1603,62871559003799854343397511),(1604,101167352111254),(1605,70126220906302428157116551),(1606,131951059410985),(1607,9408668240540165488790),(1608,1080990362527146085),(1609,2080855),(1610,1842030525804879918),(1611,238057085599776),(1612,1080973869852729385),(1613,9445881505701604638879),(1614,1135032463845400645),(1615,125355601207437),(1616,1148518522441425049),(1617,77380144799411771899838671),(1618,123314344747336099095494722),(1619,900819991636017215),(1620,8412616116501197168692),(1621,1135032463845695593),(1622,77077913371508819166044296),(1623,1148550411634270377),(1624,9408924972111030050985),(1625,12987016787981905764377),(1626,7047444454062500708488),(1627,4624934140076169162931527503552660),(1628,1531274456545337369),(1629,1445708812404367385),(1630,102762421323924269040902169),(1631,99136086640987943144554504),(1632,240188176051521727687804821529),(1633,27808430103891370167140360),(1634,118210788769887),(1635,14647012062339038109700),(1636,123314603042287727034376258),(1637,12986944727088862855199),(1638,77077212287150924137488534),(1639,8783075671440416604968886089228296),(1640,6510967953698156456450646360850464),(1641,1441214007192395808),(1642,1657386792460812336),(1643,1153061707843379407),(1644,3023129),(1645,968373436358566035),(1646,1148550411634647206),(1647,1387164214124249093),(1648,89464348029139843910148101),(1649,9445818460806795624557),(1650,7969961827575153287318),(1651,1441221702968401945),(1652,89464348038143194538647559),(1653,1148550411701772454),(1654,125351909728297),(1655,1531277205727518788),(1656,12987079838376621940768),(1657,1153061706769350815),(1658,10330559504839942021139),(1659,3579091739247865233428),(1660,9408843898520101027960),(1661,27808430045344575414018068),(1662,1040449725718405270),(1663,855784546394038422),(1664,111229993457177056514539565),(1665,17046634551),(1666,968384434158952568),(1667,32038784983802034472189980),(1668,99135754491495030840434713),(1669,1148550411634417830),(1670,139648446701596),(1671,139652339015766),(1672,1603338648727035949),(1673,1148536666665377993),(1674,1004420928095117432),(1675,15436079224),(1676,61150491679154695724429164440912732168),(1677,207261968760864),(1678,544992733543399456),(1679,1148557009174143198),(1680,1144034165945630846),(1681,62871559003799854209179781),(1682,52292277418492987725455495),(1683,983009019136208714960300400665),(1684,18858582120),(1685,10330505466592283009046),(1686,968361341193584760),(1687,1819512527466668073),(1688,1071984270166646959),(1689,1085495069048758447),(1690,1153061707239055519),(1691,9408979020803646873759),(1692,999917328065290399),(1693,1040453574210543817),(1694,14362779734),(1695,14362787961),(1696,999917329072070806),(1697,1148557009375576286),(1698,981902380337037398),(1699,1153061708514517214),(1700,1148557009375445182),(1701,1135025315879510148),(1702,4219251282054889266484086431613062),(1703,77077913344508114605703313),(1704,10330559509787811454981),(1705,43525757233651234675826708),(1706,3088665),(1707,1153061706769293471),(1708,1135029716073299998),(1709,389329884951174371177438968872876080513038),(1710,77379554481080115246923921),(1711,972895730301067399),(1712,972895730502393991),(1713,17614157431096058850378155918396276740),(1714,1148556456263868446),(1715,462801633332184016474497205829285567700998),(1716,1071984270166909129),(1717,1148550411634532553),(1718,9445881505702342918306),(1719,8892402627796626940069),(1720,1139532215585316984),(1721,77380661380308376600780976),(1722,1040453574143418569),(1723,391225323583352351512965881876),(1724,1085487370991116408),(1725,15436021847),(1726,9408979015306290381007),(1727,122408425186410819356295234),(1728,8228216240753963761694),(1729,1148536114828992671),(1730,99135754523020228232028167),(1731,122060220317767),(1732,122060219670551),(1733,29319919473846178935898120),(1734,1040450275608019079),(1735,72845455265533976401526924),(1736,1080983771162443888),(1737,2292179711696774801765023678332960),(1738,70125667467949770584162437),(1739,8523395679932774949014),(1740,1884247),(1741,8560262142083443769477),(1742,574473094970082798742581878982),(1743,1080995317645164735),(1744,9445881515601102094542),(1745,8191327264457543311495),(1746,66498484090639526938181777),(1747,62870636662092569238446220),(1748,72845455265533977341075596),(1750,53198639737299335484866695),(1751,77380144799411771899814089),(1752,871608923411475773052359835680),(1753,8560081976655523119113),(1754,1441184869127495697),(1755,12986944721041146249247),(1756,77077913371525862804349097),(1757,1148538315999994054),(1758,1148550411634417862),(1759,981886983952621719),(1760,3088737),(1761,815238954265788563),(1762,77379554490087314904653984),(1764,99135754586077220420763656),(1765,4665489063924219245439207366377620),(1766,1697910392141512736),(1767,8855464068462723014696),(1768,65288783476248604302254213),(1769,972895730301067417),(1771,1035950523265114246),(1772,14093884491596093440062),(1773,7969822190145161560199),(1774,1585320400987488287),(1775,55616491367525793297211525),(1776,9445818464107209556049),(1777,99136086640974748669124625),(1778,77380661380305078736593041),(1779,12544240884268099248148),(1780,77380144799411771564171424),(1781,1531276106215890964),(1782,27808430103891370167156756),(1783,10330415389101976133654),(1784,1261061223655587860),(1785,1441182120549810207),(1787,12987016787982039638033),(1788,77380144799411771899830473),(1789,8117540287063193264261),(1790,544997683828957251),(1791,9297726496392966553624),(1792,76473450434700800018350225),(1793,1148541614467506329),(1794,4462669916623847844076646281920645),(1795,9408807852128614031513),(1796,9445881516150522241214),(1797,169330495365149),(1798,66525352976425),(1799,16912252980),(1800,1148544912465641638),(1801,4464580480335830614024),(1802,9445872506202152755387),(1803,7969961814377993674887),(1804,77379554490087314904318097),(1805,2924853),(1806,118761685901462),(1807,9408979015306290380975),(1808,1441185968370745361),(1809,1153061707239088283),(1810,77380661308242536426627217),(1811,122060287959175),(1812,1441205210763886623),(1813,1040453574142976135),(1814,1148541614534877319),(1815,77380587521269540660175005),(1816,70124486763719268796407943),(1817,10330505461644010897425),(1818,13134536690777708732457),(1819,180877783867465),(1820,169328347684884),(1821,8191075032088661450767),(1822,999917328668999815),(1823,12986944728738600050713),(1824,68010268698602297154412704),(1825,7969714099905612546069),(1826,139650191573113),(1827,968373436022988947),(1828,77380661308244735987212496),(1829,77380144857966262831538351),(1830,17047142521),(1831,1261023840260243476),(1832,1139534415481462938),(1834,65289669010057028514816133),(1835,8781695141207319584934),(1836,13577312605488242302993),(1837,13577312605488242360361),(1838,62871706577752443885592712),(1839,72845344589573134576918664),(1840,1049465172316979241),(1841,1441205211233746973),(1842,69521425955105635424600198),(1843,1013431426018943123),(1844,1040432130579177622),(1845,1040449724912705686),(1846,139100301328436),(1848,65289410679057909309161607),(1849,544992733073539092),(1851,68008866462291280396451976),(1852,14647174191377277050886),(1853,1148518521434792086),(1854,206716307120229),(1855,1040449724912836774),(1856,69822882502617717389164677),(1857,981901280825409620),(1858,76473450434699700238286993),(1859,66498483964537087903039633),(1860,9408884439712303276198),(1861,1148544913472209071),(1862,3579091735397427044381),(1863,86871083065377),(1864,977398225181523992),(1865,206716307120201),(1866,981897982155882520),(1867,1013429776953188487),(1868,1080990362527146057),(1869,9445881514498435940514),(1870,67103352950436192794558599),(1871,12986944728737324982289),(1872,4543789653634645879776375574003857),(1873,8560068465856640852101),(1874,8302034750497363517593),(1875,1040457421293019305),(1876,131957436235919),(1877,1753270),(1879,9445746396616225054880),(1880,9408852905718818726041),(1881,1148541614467629206),(1882,77380144799411770892746909),(1883,77380661308244735383117984),(1884,61146779990769587196180854342714753090),(1885,1441185969645805597),(1886,4464580457792821968916),(1887,72846082459332233862955144),(1889,10330361346455935025169),(1890,999917878961758355),(1891,8523409192380991725769),(1892,1153061708514517182),(1893,68010268423848631332905102),(1894,9445872508950931800237),(1895,1013429776952729733),(1896,77380587593332632860598448),(1897,1153060607592603709),(1898,4543789653634645920312620712378516),(1899,1260136399559269751729759626670037723579990020),(1900,981897982156111924),(1901,983124),(1902,1585389678407458848),(1903,1585320401457225760),(1904,169880721203220),(1906,707149264137011320),(1907,12876304794493026664514),(1908,1441205211233648665),(1909,3136225748696426610713),(1910,178283314408939000453610389508),(1911,3579078225700204052500),(1912,5172512156444308652773438057807959),(1913,1008926177124515936),(1914,77380587593335931865243849),(1915,15089819494548301324294),(1916,9335047910074916995096),(1917,99135754568063921825587268),(1918,999917878961954963),(1919,77380587593332633129058480),(1920,17047535737),(1921,954848886466486293),(1922,824258249356419222),(1923,981897982156128310),(1924,990909029500002437),(1925,66498890031625530464845957),(1926,2150175606465360032561456914800686),(1927,130857387474983),(1928,138553096519884),(1929,1035947774888738918),(1930,3726512548007251353632),(1931,8486502191785355886792),(1932,968375087236694169),(1933,69823436013043914066395305),(1934,10330316306611169271816),(1935,12101532538946816909380),(1936,12986944723789992796192),(1937,981897982156013608),(1938,1441214007326769197),(1940,107598235323379624643567657),(1941,65289927318509556509859976),(1942,65289927187904618030112904),(1943,68010268698602296885641361),(1944,544992733677617184),(1945,9408699767386824523935),(1946,15385039467770274029609),(1947,42540468506031909255980938477977182356),(1948,65289853400911829846261893),(1949,6715299436706505596949),(1950,4381493223491685054086858595696774),(1951,1153061707440382111),(1952,8191327264457341788313),(1953,89464347903039054343864345),(1954,1035941177416278183),(1955,18777597050402363529304283675741339692),(1956,11806154924345126027285),(1957,15089828501747556081668),(1958,1878047777884643353),(1959,2292182188181463838263381710028846),(1960,2292174757820739162940200808988716),(1961,17614238560735380151424580822902341649),(1962,13577312604388730732585),(1963,1441214007326769193),(1964,855784546662424726),(1965,314468810091802611547632033836),(1966,263407994123709837732882790018842788530753029989056532),(1967,8117540287059636330629),(1968,6715425574331791884309),(1969,479138676391014217953052519052876662013984),(1971,10921224654903010828329),(1972,6641539518845151330325),(1973,59243416400319521383055493),(1974,435579043897361968613270922093486078681105),(1975,1819512527668027438),(1976,8264952076524132671509),(1977,702640708921819161),(1978,594283460661206683532781674646),(1979,8855247886883912065045),(1980,1148544913472086175),(1981,725163654659670032),(1982,5192928284428313670220789434302621),(1983,1531279404347588613),(1984,684626310412361752),(1985,6752323575429251383431),(1987,52896740328292604724740232),(1989,2150158270771006118244576347389983),(1990,8264848494286016135264),(1991,6420241645857945133211),(1992,5131994375935408803559223275454609),(1993,2150158270771006118244577152696351),(1994,860288145685758111),(1995,1153061707239252167),(1996,5172640919436952383953338451075222),(1997,6715263423305535332406),(1998,981897982155915292),(2000,490279570148915054280358805576),(2001,6678405983748827086872),(2002,1148550411634614494),(2003,175934679687200),(2004,169331569106989),(2005,13577880060690558427153),(2007,9371648620262064889941),(2008,62870599701049876713406600),(2009,111225344837137533896097839),(2010,99135754514013029111234565),(2012,549711874266461908909560070291),(2013,77077839584549018143350918),(2014,77380144799411771899764896),(2015,76473450434700800018735264),(2016,4503148070659668846165739286274198),(2017,93098061459254595310223364),(2018,99135754550044025355288644),(2020,68010047175525681025196180),(2021,824246153117728888),(2022,702645112807268373),(2023,983092),(2024,13023910283276955811888),(2025,5172482445883365803653988177166472),(2028,508960090515554321),(2029,8302039255746660786296),(2031,47153715315651484041027606),(2032,255176816902267637514053134710075427689200889362530310),(2033,1148540514217484408),(2034,1491031),(2035,55617266207344130883035289),(2036,462801633332184017079218392570527962292244),(2037,3023169),(2038,202864056467488),(2039,1531270603892400133),(2040,9335128966624020021405),(2041,9335065932723052249140),(2043,12214796375),(2044,2064471),(2046,1441214009675595793),(2047,631421964071222995437049077910),(2048,5866771765802279403640),(2049,8302016732800856170616),(2050,77077913159839085984022615),(2051,139653009899607),(2052,126458870366295),(2053,7342632904284024488068),(2054,187472437223453),(2056,9408668240540165521570),(2058,1387199400644091929),(2059,69823915520293541906776200),(2060,21103786620225480697436294949256937516),(2061,12987016787981905371153),(2063,262463237929012188374643032068),(2065,824254950217605270),(2066,25691887514808089223282708),(2067,77380144799410672119685280),(2068,77380144848956864352297136),(2069,9408852910117402280056),(2070,1261024939771871252),(2071,3726625148993857298452),(2072,229253879078941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744469,get4 s2744469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c40ac85df0ab9 0x47c0b0825102be 0x1d1c50284390156 0x2ae3a38ff90ab6) (w 0x57e0ac85df06f5 0x116a055c7550155 0x223c2af861f0a1e 0x1d443e287cf1596)) (q (w 0x145417f41618326 0xdee0ac902c84bb 0x187a22bc12312a5 0x2d1a22dc71317a6) (w 0x153a23ac27d086a 0x31e22afc27d168a 0x147463d458780f6 0x1dc428187728bab))) (q (q (w 0x179e1278ec28a07 0x15421e1c3c30601 0x1b345ab45e98c86 0x35418045eb8852) (w 0x18ae15c8a2c81ab 0x2ab232bc6e51645 0x373a35cca8b0cfe 0x1a144d8472198fa)) (q (w 0x1a2c4d847e193be 0x2cdc46a486d93ce 0x2226628866090e3 0xf0e1d282b70785) (w 0x2202362c53d0d89 0x2b2e00b800d0026 0x2d1654486711505 0x3aaa5a7c6cd1d35)))) (q (q (q (w 0x1a6c5234b519d36 0x1b3418b872c96f7 0x269c2ac86f316a2 0x72c06089d496a3) (w 0x1d7a5bec1f703fa 0xd042ca82bb169e 0x3bd432f846713aa 0x10a45a884610cba)) (q (w 0x269c3bc8d470de6 0x119e0e8859a88c3 0x2dec52384611925 0x47c1288cf688c3) (w 0xf8437d8e9a969f 0x19bc3244b51972a 0x2e8e1f3838096f7 0x1f1a38ec71d1d35))) (q (q (w 0x2f2608f837b10e2 0x250a230c4611b31 0x1b3438e4bd38486 0x30362018f328e3b) (w 0x142435d845117b9 0x31467ca822a97bb 0x2d7477d8d851acd 0x316621a8687109a)) (q (w 0x2a8462c88951741 0x324a44ac4351456 0x2e863bf89a716a2 0x1bd47df84fd0cb9) (w 0x34cc18081d113aa 0x2cfc3af81f70d9a 0x171c3bf89a71742 0x22545d08a7c98b3))))) (q (q (q (q (w 0x2e8623a8123129e 0x2e843af871d1925 0x1dfc08389a718b2 0x225453e82630b8e) (w 0x47c4948123129e 0x36642ac8eab08ea 0x11844f489cb0ab6 0x1c7629480ea88c3)) (q (w 0xf8474d86ff1729 0x2e863838770912b 0x6ca62ccf95073d 0x9341884c7982e2) (w 0x1e442a84c7b80ee 0x40623c8c43b19c2 0x20a420d4ce18dca 0x35440e04d67936e))) (q (q (w 0x5740a987cf110a 0x153c5fb886f15f2 0x361635d87168383 0x114e5c484531729) (w 0x1d7a5d0c5031741 0x1b565ca83010daa 0x2f126d5c2b72045 0xd5c7b74bc580da)) (q (w 0x2ec65d88cbe9b8f 0x70612881c1169d 0x272c5a7c73719d9 0x219a6e7c461155a) (w 0x219e5ce83cd0496 0x3bbc515843702c1 0x3f20b0caa104a2 0x5842ed8ca51e96)))) (q (q (q (w 0x3bbc18885a500d2 0x2a8412881c10f22 0x27a413e83611456 0x1bf460240fd9396) (w 0x16ec2e789d51fc6 0x71c05e84b482c3 0x3b940fb81fd16fa 0x269c1d283c30572)) (q (w 0x3ec20e0c25502e2 0x23fc04f85350172 0x2dcc7bc82531fc6 0x9544d383c5172a) (w 0x10240b081c0886f 0x3f449484371d56 0x253c52385591516 0x1184556836110ce))) (q (q (w 0x7fc6e789e91396 0xfd47ae40fd8e6e 0x1fdc445882d0842 0xf1c12085df0ff2) (w 0xfd473c84a88383 0x2b9c3c8c3f1086f 0x7045ef82cd0086 0xd8413e8b730796)) (q (w 0x3f44b8855b0482 0x2ab45158aa10ca2 0x373c4f489cb08c2 0x70636f8f4681fb) (w 0x10240b88f751809 0x14d405c84e08ff3 0x219e36884430b9e 0x3fda07ec0fd1b31)))))) (q (q (q (q (q (w 0x40aa573ca7d0222 0x98c31a80c71d6e 0x171c5e4892915c2 0x25c453e877b148e) (w 0x12625e4cab515ce 0x275429884a10caa 0x1dcc28187710be6 0x8cc5d145038ef6)) (q (w 0x194570842f0a06 0x2d74166837b0aa2 0x204440987f70f9a 0x2f244a783cd0716) (w 0x291c1b0827d0d02 0x2ad4573897114fa 0x118455689cb0ab6 0x36644f48ab501fa))) (q (q (w 0x39ec05e862a81fb 0x7dc0fe81c70786 0xf0e2048161134e 0x5c41e183c51629) (w 0x10c21b450384aa 0x10845ef82cd0796 0xd8441887fb0846 0x192a21bc68104fa)) (q (w 0x223c44b861b0a96 0x140c4b885df086e 0x24a408383611542 0x1944091894f023e) (w 0x2814556868104fa 0x3f8c29a80ea886f 0x2c5c7bc80d103de 0x5841e18453172a)))) (q (q (q (w 0x23fc4b8809f02e2 0x10dc11782530482 0x269c31e8755140a 0x47c4948107156a) (w 0x11842ad8123129e 0x108a0b0c9e91396 0x3662229c2531606 0x58607e8a4702c2)) (q (w 0x18d475780c72055 0x2b843bd82630b8e 0x24a44a7816114fa 0x2ad407e811f0246) (w 0x90c5b940c793d2 0x5860998be681fb 0x156a063c74d018d 0x27a44e5850388ea))) (q (q (w 0x16640ec462b818e 0x225e5bb841a8b33 0x225a570c06d0595 0x9541e14b0387e6) (w 0x90421b43c382e2 0x171c1318b88886f 0x25c421b8a7d0ef6 0x24a4083863d0786)) (q (w 0xe44091894f023e 0x1ddc2b283a48787 0x2d5c37f82b71d12 0x2a2c1e183e1172a) (w 0x253c4e589a70d5e 0x3fdc23b87370246 0x27a4063862b156a 0x3b1a063cd7b08c2))))) (q (q (q (q (w 0x180c2b743c38aee 0x11862ba8c2e886f 0x38c258bc3a716d9 0x1dec6274ba38756) (w 0x2e5e3378b969793 0x3b425f3c77d1bc9 0x15ec74e4c4f8efe 0x37562ba8f2a9b9f)) (q (w 0x1b1253cc68b14f1 0x109c41a46c58efe 0x2061368080884f 0x161a41acbd115bd) (w 0x1de45a845878d1a 0x2ca61d38b2895bf 0x3e625a8c7791ef9 0x1acc7a74de585e2))) (q (q (w 0x70635a81c09beb 0xc82362c6c51359 0x171c79b432184aa 0x2d0666a8b40935b) (w 0x3ee2692c2571a49 0x1dec4d64e318252 0x2cdc3218bc6935b 0x190e3e38af90aa2)) (q (w 0x394e12680790331 0x54c0ae8fe11fd1 0xd5c38b41538bb6 0x169430a88b51646) (w 0x54c0c98bf70f96 0x174c2ed8c050db6 0xf1c1e582511dde 0x177c2ae8a8a82bb)))) (q (q (q (w 0x566128815f02b2 0x54e12881532049 0x28146bd8caf1655 0x18fc2a8415f8eaa) (w 0x54c57c815d0bb7 0x5340c9855d0f8e 0x2ad454b82b31cf6 0x57c556874d0cd2)) (q (w 0x281412880ab1456 0x1cdc5458aa10eaa 0x54c0ac897082a7 0x3f6a0a9c92914fa) (w 0x2b9c64941598bea 0x25c4321837a82bb 0x184c39b8a8b02ba 0x18ac05589e902a6))) (q (q (w 0x40120a9caa11252 0x54c59d8a050146 0xec20aecc930c56 0x2db41598d470aca) (w 0x574523866d152e 0x2a8405586670ef2 0x54c59d8a051926 0x3bc45b6415d8c56)) (q (w 0x19a433f8a97148e 0x281459d815d155a 0x2a8431580ab02a6 0x54e3aa855b1926) (w 0x3f020aec67f0ab5 0x320afcf95190a 0x1bc21bdc5310a4a 0x1cec0a943b1915e))))))) (q (q (q (q (q (q (w 0x15760e5822682a7 0x177e12582511209 0xb32315c0650935 0x2c047fe463f9762) (w 0x22be12985210c87 0x1c72573c0910359 0x1cec063471d81a6 0x18da063cc930ec2)) (q (w 0x14b431b4b0184b2 0x32161de840c9763 0x251a737c6e511a5 0x2cea73ac9210232) (w 0x47c49480c70eaa 0x23fa59dc1530eab 0x1d544f44e79915e 0x1d4c54b475582a6))) (q (q (w 0x28c6568ff69d13 0x31c0a9811f1252 0x1d544f48a471656 0x2dac54b4b2b9b32) (w 0x2a2c76a866904c2 0x15242ac8737033a 0x2a840558667020e 0x24a40518123129e)) (q (w 0x2ab40638153023e 0x2cac64989e91fee 0x67639d8a470eaa 0x1d561ae8357100d) (w 0x2db4656819f0349 0x2a5c08f892914fa 0x324c39b8a8b0cda 0x54c091894f1676)))) (q (q (q (w 0x67455080c70156 0x1cec4f4419f9fee 0x574556419f833e 0x2ac0ce819f02bb) (w 0x18da0cecaa1018e 0x28342ee84db0e4a 0x269c5088b6d0566 0x67e3bf85c704c6)) (q (w 0x67c54b866d0ab5 0x98c6148a470cce 0x2cec55080ab1fee 0x31c0ce8123129e) (w 0x54c08f8929020e 0x2cec6148a4702ba 0x47c4a7892904c6 0x54c08389e90246))) (q (q (w 0x67455080c70156 0x26144dc40ab8e76 0x255c3428966818f 0x31c34189c082a7) (w 0x1a2c54e40c7930a 0x1d1c055419d938a 0x67e08f8df08157 0x6964ef866b13c1)) (q (w 0x136e4cb866b1335 0x1776341866b147d 0x177451e86771505 0x1c9600b895c8bbb) (w 0x28361398ceb135d 0x4042508cc911689 0x19c451f4b2b8566 0x39bc4024b3b948a))))) (q (q (q (q (w 0x371c1e383cb1862 0x2dae69a8966968b 0xaa2614c8711051 0x2f7c1668c918086) (w 0x1ed43f68c909927 0x1fb61e383cb0666 0x1f02648c3511645 0x3f4430f4d998156)) (q (w 0x3a7655e81929cdf 0x1a3c694cd290331 0xf1c6974ead80fa 0x3b0613983a09d6f) (w 0x2a02763c7471b31 0x1082768c77f0ef2 0x30c46e3c41d1b8e 0x35762be8d5c9dab))) (q (q (w 0x3aa771cec118b1 0x8660e582191d9e 0x17fc777c0d30455 0x16cc2e18e829de3) (w 0x1f344178ee89df7 0xbb41fe4f278326 0xcee19d830087fb 0x30c2795c3f91749)) (q (w 0x10b45754f3386ba 0x2c412c821895d7 0x3cde7b783848433 0xf261e483cf1009) (w 0x3cce20e8f330845 0x3dba7a3c0230c95 0x3b5676a8f3305c6 0x28b2799cb570749)))) (q (q (q (w 0xc142114f4b8262 0x3802182c3cb0716 0x9947004f4f84be 0x3d766188ee89c03) (w 0x3732164c78d0591 0xb326e6ce930a36 0x9347194f499e92 0x3d962178bf09c67)) (q (w 0x2cfa7bac74714f9 0x1fec7a44f7d95be 0x37046594f499062 0x172476c4f859d26) (w 0x9dc40045b78b6e 0x3e2612b8f908b93 0x23927c8c7471251 0x2db27ccc36106ca))) (q (q (w 0x3aa7cfc3ab02d6 0x13e40094fad819a 0x9f43244fb189a6 0x3ee60b88af49f6f) (w 0x291a26dc73709b5 0xe2a7dfc8ff00f2 0x17cc6a3438b9c36 0x3f1e3a489109c37)) (q (w 0x18c259dce991675 0x3fc0a24e998a4a 0x35f62fe8d7c828b 0x18825d6cbad16ad) (w 0x10822d4c5130b52 0x1ec50c4fd186a2 0x3f461fb8fd09433 0x34721b6c36d0601)))))) (q (q (q (q (q (w 0x107a7eac3610d16 0x3f5e211841d06ba 0x95c6918c8710f5 0x348e77385ae990f) (w 0x452773c0850355 0x1c4603411580e2 0x29e653c8a9c9fb7 0xf3e1e783590845)) (q (w 0x3f7629a85291e45 0x1d927f0c7431495 0x1ad43cd43fb87f6 0x37043ac479b8d66) (w 0x3f8e12589529b83 0x3d1a7f4c3cd1429 0x34727a3cc07050a 0x1a244f94ff59ede))) (q (q (w 0x6041d24ff79406 0x3aee1e68eba8303 0x149e29385330019 0x3cba7f4c2431fd1) (w 0xd8c1954f2f84ca 0x197c03084708657 0x90c75643638cba 0x60615c81809ff7)) (q (w 0x401615983a70739 0x273a807c7431501 0x2022808c9c30e96 0x2ad2404c3670f26) (w 0x36ac5ca50138e96 0x31a66348f88a033 0x146c1b08d19197d 0x346645a884b0fee)))) (q (q (q (w 0x4076125825311b9 0x408612583cd1e29 0xb5a811c74f1409 0xa447f3836915d2) (w 0x274130800b0162 0x36e45334ae9875a 0x2aa45488a9d1482 0x1a1433e89c513fe)) (q (w 0x1d243a387450e86 0x39ae0bc8e6a9b73 0x40962fc85770acd 0x19f452089871509) (w 0x67654e819d0d12 0x278a815c7371549 0x32bc4e2502d887a 0x2a14324902d04fa))) (q (q (w 0x2a4455486b32056 0x40b63ac88c11122 0x2845428f651589 0x290447c8463130e) (w 0x2714284851b0a42 0x40b454e8a790f36 0x23044638891116a 0x261e5488a670eb2)) (q (w 0x4844e2868f1481 0x6760ce86f31962 0x67454286831b71 0x17e47d28a90833b) (w 0x99431b4cb19552 0xf9c75d8949173e 0x4443bd877312d6 0x19240148287154a))))) (q (q (q (q (w 0x23e48158a8517e2 0x1e6c66a850906ca 0x22d46588a9d14f2 0x230446388311122) (w 0x29dc2fc87591196 0x299c17386b3130e 0x1d5c0ce8aa913fe 0x2aa453389ff0fd6)) (q (w 0x1ce452a40299522 0x1f3c0c9811f154a 0xb9e11c87591196 0xacc14883a705ad) (w 0x29e466a89c5069e 0x65c6588065153a 0x232c46387cf116a 0xe3a324ca910eb2))) (q (q (w 0xacc14883a71fa6 0x1bcc0908a408eaf 0x271453c807d004e 0x65c08380650eae) (w 0x231c3e788b50326 0x192453b87591196 0x21e411c82e713c6 0x5fc0c3896b1246)) (q (w 0x26740a6818502f2 0x299c5548a91033a 0x3edc54242e793fe 0x1d6446088912056) (w 0xacc1d246498d66 0x153a3abc9ff138a 0x47c4608af9094a 0x31bc52a87591fd2)))) (q (q (q (w 0x1e6a252ca770bf2 0x32bc3cdca9d0a36 0x12943ac88c7116a 0x27145b68b391246) (w 0x12964ff875707ce 0x1a7c2b7876d0cc5 0x1d5c2528a4108c6 0x278c32489c50566)) (q (w 0x27fc0ce82e7087a 0x216c5488aa914ce 0x35d2014caa10052 0x3d141d1419d8bf2) (w 0x10f604c8f3885cf 0xa655087450051 0x15a2252c5710acd 0x1d0c01446498ba6))) (q (q (w 0x117c2b340299542 0xfe43b247578aee 0x248e08f819291f3 0x1f4214fc29f0545) (w 0xd8481042a38d1a 0x25ae0bc83a49293 0x36824c3c2530c3d 0x7a40e94a778ef6)) (q (w 0xefe1088103077e 0xc9418f8acf0075 0x121c247842d05e6 0x1cdc2b38e270db2) (w 0x40c10883bf0ebe 0x3944243c569064b 0x39441088568891f 0x18d43e080ab14da)))))))) (q (q (q (q (q (q (q (w 0x312c5384a798b66 0x84410985690e86 0x18d453c87470b36 0x225453242118b66) (w 0x39444c88d3f14e2 0x84e3a2874303d2 0xd9433e88b30e35 0xbc42438a6314d6)) (q (w 0x1cdc35d86d90b36 0x12c413482130ebe 0x2ac10885090c6a 0x16cc318853f0a7a) (w 0xc9417e81d28427 0x12c472885690206 0x98c318853d0422 0x2992192c5b30c6a))) (q (q (w 0x27dc3a289bd1cd2 0x48c1e6874916e6 0x1cdc39d8a6313b6 0xbcc36c44878156) (w 0x40c1df81d30ebe 0x16cc2588737090e 0x29ac1318941045e 0xc942cd853d0156)) (q (w 0x18c410886350426 0x1d1447b42138b66 0x23c41e186310a7e 0x16cc318853f0426) (w 0x389c23942138156 0x15a40bc8e4c890f 0x99c2a38f171a8e 0x16cc25b86310c6a)))) (q (q (q (w 0x214a459c2130962 0x22cc3a18a711a8e 0x12c425b82670a8e 0x2ac2d986350c62) (w 0x9cc18048b38426 0x624239865f1a66 0x1c7c2b485671c4e 0x7a43af86cd0e46)) (q (w 0x18d425b8e5103a2 0x16cc5b782110c62 0x343c5a8876e8313 0x9a40c480ab1322) (w 0x22cc10982110c6a 0x7a62d986310a86 0x1c7e7f483050951 0x1e3c38f873b13b5))) (q (q (w 0x66467a807300d6 0x232c41887cf0f42 0x25043448e930232 0x284c5338a6b1472) (w 0x1c7e05589631236 0x1d7c17987370db1 0x15a408183bf03a6 0x151c132871f1ca2)) (q (w 0x12dc10988b303d2 0x18d411786310962 0x9a20f4c2110b66 0xbcc39b86d90a86) (w 0x40c1df81d30ebe 0x18c431a84b10ad2 0x84672882110b66 0x84413281890a8d))))) (q (q (q (q (w 0x18c431a84b1096e 0x2ac53681898b66 0x123c536421183d2 0x12c4108853d134e) (w 0x2ac2d986310c6a 0xc94536421183d2 0x84e10881e90156 0x15a40bc90231569)) (q (w 0x151c5368f171a8e 0x7a410882670426 0x18d425884b70156 0x1f020f4c5b30c62) (w 0x151c6a38a5f0e86 0x6241338f170e72 0x18d431884b1096e 0x29320c4c1e90b66))) (q (q (w 0x7a439c82118e8e 0x6260f487c10312 0x18d41df85690421 0x16cc39c87c10b36) (w 0x325c3b9421383d2 0x1d0c38d8a5f1172 0x84c3af86bb06ca 0x296439b87c116d2)) (q (w 0x14f429f873911de 0x8bc28481e90312 0x6262d986350c62 0x21340cb8d890905) (w 0x7a646588c90f9e 0x237a109c74314bd 0x29b2192c24d0472 0x1d1c4c843bf9b32)))) (q (q (q (w 0x1b662fb8e98891f 0x1d5a38fc4350c8d 0x17ec31b47238bee 0x15dc2fb8dc48eaf) (w 0x29e603b8f1c9167 0x3c4c21588211441 0x4c00b800d1b22 0x2ac7414a858aee)) (q (w 0x4c2394a919a8a 0x17dc70c4acf89ea 0x2d462f881889673 0x4740cc80230aa9) (w 0x221457c888f0f9e 0x1bf4234865c973f 0x61c0bf842a97e3 0x65c00f81929897))) (q (q (w 0x32c666a8a9c992f 0x33720efc5f903bd 0x217266acaab00c2 0x159a699c35506ae) (w 0x1d2445d4d99885a 0x27dc05589f49b73 0x201c45286c29b8b 0x22961e6810e8d87)) (q (w 0x2baa615c24d1855 0xacc16e8ba3012e 0x1982575cf9f0756 0x2e8e4c8846304e6) (w 0x386630486031db1 0x1992734c74713b5 0x1d3c45d4e8384e6 0x3c7639c888c9d33)))))) (q (q (q (q (q (w 0x317279cc9ab0156 0x1d0c4d74c5d8756 0x1dec2bc8b669ecb 0x8bc28489931266) (w 0x108438c87d11c16 0xb6c1d6834f119e 0x9cc138809d05ba 0x1e844188747116e)) (q (w 0x22d472c88d11196 0x2c00a8689118e 0x15e431c4b678022 0x8bc4c985f90ef6) (w 0x396c21082a30a12 0x22d45b3887b06c2 0x22dc46588c71062 0x4400a800b0e8e))) (q (q (w 0x10c43614b678d12 0x1c4c23f8bd706ba 0xfbc1f4851b0fa2 0x25ac0ef88bb1326) (w 0x2d9c42688b507ce 0x263474988c9118e 0x1bcc4d187390d12 0x197c22886db1eca)) (q (w 0x26ac3a388b70cc2 0x2c440899d04e6 0x36e2218c0150022 0x25e25b3c3e712d6) (w 0x396c241834f1b66 0x9cc138851b0fa2 0x231c45a88c9109a 0x10c6218899a84e3)))) (q (q (q (w 0x2852264c4c91f89 0x1ce44d54db38482 0x54005888d1f3f 0x9cc5b34fb78022) (w 0x54008800b091e 0x227c73d8db896cf 0x255400a801104e6 0x123c2ac800b15b2)) (q (w 0x17e468f4fc58e86 0x2cfc30184bca043 0xf1445587791a8e 0x264c1208db31b9a) (w 0x4400580152042 0x199c4d58e8308d2 0x264c6e08bf2a057 0x6411989ab2042))) (q (q (w 0x4400580152056 0x1cdc357502b8cce 0x1ddc3bc840d1c0e 0xbf417b82f10ede) (w 0x227c81585d31356 0x2d9c7e281ff0e86 0x22044cd848f1f6e 0x10c400a80110016)) (q (w 0xbf634c899685e3 0x264c4ae82411b99 0x542e985f90c1a 0x36e2206c0110016) (w 0x146c72d897918ba 0x199c008800b002a 0x18d426a84bc96cf 0x15e41338b510c72))))) (q (q (q (q (w 0x2d9c4c94c5d8ef6 0x3964468840d18ba 0x268c74988c7116a 0x26ac7b286f30dfa) (w 0x199c00a800b1102 0x10c417880110db6 0x15b2178c48f1336 0x22ec4b581790eda)) (q (w 0x1d1c45b82730e92 0x3d94008800b002a 0x1d1c45b857b08c6 0x266c008800b002a) (w 0x118c741440d85e2 0x266c178840d091e 0x11846eb856a85e3 0x11fa206c57502f2))) (q (q (w 0x1d14178443188aa 0x2d9e2e28e4092d7 0x30a62ec3f11749 0x25ac4d340c38226) (w 0x159a485c90b12d7 0x13d42394dd78ba6 0x39067f687d09c0f 0x26ba741c7371355)) (q (w 0x174c36d87630eee 0xfac43e476387ce 0x3ede4ce89831646 0x1c1c1388bd705f9) (w 0x26347db84e309da 0x1c344d787390eee 0x37342c785d305ee 0xf9c464884d04a2)))) (q (q (q (w 0xd5c1ae8e5b12f2 0x22d438984cf0fa2 0x146c3448759118e 0x9c63a3890b1f0a) (w 0xbde4ce89831eb5 0x133c17b82711355 0x1d8c3e8871306ba 0x3e141288dcd0a36)) (q (w 0x242c3ac88c7116a 0x540058a2d0d12 0x1cec4be42718022 0x260c40d8f6f05ef) (w 0x2f5c4c642fd933a 0x13b4741873910fe 0x146c008800b002a 0xbf42d28f1c8ec7))) (q (q (w 0x3ba41ab89ab0ec6 0x23242c78831109a 0x1d646e68f851196 0x2c00a8689142a) (w 0x269c48582510022 0x47c23a427184e2 0xbde08f82f685fb 0x233c465827d17e9)) (q (w 0x21ec33380270eb2 0x2e8c34b887f0d3e 0x26243a2899b0e8e 0x44005801504e2) (w 0x28b439c898d1216 0x26ac00880150016 0x1d8e3a288bc84e3 0x31ba45ecb3719bd))))))) (q (q (q (q (q (q (w 0x2c79c49838bf2 0x39ea4cec011002a 0x9342114bf5830a 0x9347614e8386ca) (w 0x3ce639d89aa9d87 0x266c4c48e7f12f1 0x9cc33886890d16 0x4400a800b145a)) (q (w 0x10841b288d09cff 0x26b41f3822f04ca 0xf344d5893303be 0x20c43d08385078a) (w 0x47c3ac81491196 0x28b44c6890b031a 0x17e473f8f39119e 0x54005899d116e))) (q (q (w 0x3e7c13889930022 0x2c0088a2d1eca 0x6140af4271802a 0x26763a18a2c9267) (w 0x15e42b581791d31 0x6146dc4e7f9d2a 0x3a66138842d1d66 0x3a6479cc743113d)) (q (w 0x15e445f823912ba 0x9c42168567145a 0x257411c8e7e9d33 0x3a642fc85fb113e) (w 0x12bc25a842d0976 0x267444f4e7f84e2 0x10b42b7860d133b 0x3a544ae8ad904e2)))) (q (q (q (w 0x39fc77982510482 0x9c425784b50976 0x40643af4e7f8ab2 0x3d96306856e9d33) (w 0x226256cc95d15b2 0x22627cfc3e703be 0x3e7c20e83c5135a 0x65c03c88d104ca)) (q (w 0x232c7ce88310f9e 0x3af474981070232 0x22342bc8689117e 0x36640a68881145a) (w 0x17e47599025094a 0x12bc25a842d0976 0x375a4d6ce7f04e2 0x275423b8dcd0b16))) (q (q (w 0x152473f842d031a 0x12bc25a89ad1de6 0x36e26ebc2710976 0x37342e9856f02f2) (w 0x3e7e138842d145a 0x39fc7cf8dd7117d 0x12bc25a89ad1de6 0x12626ebc2710976)) (q (w 0x233a76ec5671dba 0x1f3c4918f9f8e76 0x3e7a7dbc7591196 0x143c2cf8b23078e) (w 0x15bc2e9861f0c36 0x15ec45f8fb7029a 0x232444585171dba 0x2b2c0508a2d0eb2))))) (q (q (q (q (w 0x10ac21288791bae 0x3ff4468841d085a 0xd8443d835706ba 0x26b47798e7f0842) (w 0x9c425d84af096a 0x3e846dc442b9e3a 0x9c421686890ce2 0xd8443d842b13aa)) (q (w 0x12bc25a8e7f0842 0x22ea215c2710976 0x19c43a4887b1f42 0x28b474987590d16) (w 0x20ac5b08271085a 0x3734440442b8856 0x15ac2e985731baf 0x3c76138842d0ade))) (q (q (w 0x15ac2e9857b1bad 0x9c421681790ade 0x10ae21588989baf 0x3af27cfc73b1131) (w 0x21fc446867d023e 0x53451687370e72 0x3e7c46788991cfe 0x187c6658f509f6f)) (q (w 0x20c43d0888b060a 0x21ea7a8c8cb1192 0x1d643a2868b1f42 0x3c74446811f1ea2) (w 0x39fc21288791b9a 0x12bc25a89ad1de6 0x174c7cf88cf0976 0xfc445d83f507d6)))) (q (q (q (w 0x3edc2b7860d12ba 0x27542158271085a 0x9c425d84af096a 0x22ec1f88ad89e3b) (w 0x15642168a2d1bae 0x12d44d68ef31cfe 0x10ac13884bb095e 0x10ac78e88be8857)) (q (w 0x1e52215ca2d1e72 0x1c224d6c10d023a 0x2b66330865d068a 0x222c0cb80651db9) (w 0x232c464814d0f9e 0x1ce45484dd78ad6 0x12bc25a842b1132 0x1aba73fc2710976))) (q (q (w 0x1976332865d0566 0x303a357c5f11c4d 0x1dec0c44c0f823e 0x4ac09c88b69c4f) (w 0x3c760ba8f829dbb 0x3d460b58175116d 0x39fa73bc1351ced 0x5c6c8cd91001a)) (q (w 0x3eb274bc5311d2e 0x8f421140898112 0x14e46904f8386be 0x13ec0744d218a5a) (w 0x18142b44f9f81e6 0x3e8639c8ab68c0b 0x65a7dbcd8d1e01 0x7a27e2c06b0096)))))) (q (q (q (q (q (w 0x16e40064fed80fa 0x17c42b450198b96 0x40b62318f00a057 0x40ce07f810303e5) (w 0x3d0a81ac59703b1 0x9547184f438d1e 0x7d460f81fc9c63 0x976286825c983f)) (q (w 0x109a510c4631441 0x228c034807d099a 0x4540cc81e30aaa 0x4643e6879f16ba) (w 0x388611e8e20884f 0x40a281bc4a90841 0x5b42b550398d9e 0x208422f800ca077))) (q (q (w 0x40f639b8a1e9043 0x165427b84d51db1 0x14e42968ed889ef 0x12c42e28e048b2b) (w 0x40fe09981ac9c0b 0x3ca1a5c34b01b5 0x5b446750418066 0x14ec6d4504382ee)) (q (w 0x60c0be8d98a08b 0x1b422e417d8ad2 0x146c3468bd7197e 0x14ac29b8ed8a08f) (w 0x61c0bf88cea093 0x9fc08e8310a097 0x18ec2f8859484ff 0x171476c43118c6a)))) (q (q (q (w 0x99418885b51672 0x16560c28c6e8623 0x1882637c5110c31 0x1d144f04e9d9d3a) (w 0x413e3a489d0a09b 0x3864828c74313d9 0x35d478d844120a7 0x14cc8294f1b88c6)) (q (w 0x6943f08d751e36 0x69639e8ca9143e 0x6942b9873d1951 0x121e2438dba834b) (w 0x81a1a5c5050695 0x1ac3c7450587d6 0x1a244f347e180e6 0x15e47344a1f93ae))) (q (q (w 0x124c39e844c9e37 0x1882226c55709a6 0x1d6c3b744939b82 0x134e82884f909ee) (w 0x221457c8bb71cd9 0x122c4eb824b0c42 0x27440bc85690ade 0x13dc2ce85090e92)) (q (w 0x3b642dd89371cd2 0x27742db89d909aa 0x2f2a27bc4d31fe6 0x13dc4878bb9048a) (w 0x16ec4ec89dd126e 0x134c76c85b71fe6 0x27ac26a859d0a12 0x13de2bd8c2e89a7))))) (q (q (q (q (w 0x11c65558cd508e1 0x277a3adc185209d 0x13d45644bb78e7a 0x38401281989797) (w 0x134c4f4402580de 0x134e3a289e881c3 0x27aa6e0d05113d1 0x3ac48284b219642)) (q (w 0x278473589d09cdb 0x153a829c7450e92 0x41564608af91772 0x414282bce191a8d) (w 0x27a4734903d1ad6 0x41663a189e8a07b 0x278247cc5e511f1 0x40f64f48745207a))) (q (q (w 0x415649b85a720a9 0x198282dc8210ad9 0x1c242318697068a 0x23424c43458e06) (w 0x27a457e8e688e07 0x413c1b089b10d3e 0x14fc712470993d2 0x39a257ec5770ef6)) (q (w 0x341a3adc9e90eb6 0xfac1fa87771a02 0x22d4210842307ce 0x232c46381191062) (w 0x35d44ec87591d7a 0x1cdc4ef903d13c6 0x41644f689e91cd2 0xfc44e84d018472)))) (q (q (q (w 0x11144188c4b0842 0x277473e8dd71196 0x34042fc8e190ac6 0x1c243ad89590472) (w 0x1cdc4ef897d121e 0x118c0a6905913da 0xc422b1c9e91cd2 0x277449b88e70ef6)) (q (w 0x39a41208233047a 0x5e4827431193d2 0x27a473485630e13 0x256457e88e68ac7) (w 0x94411c824d13ba 0x41323adc9e91cd2 0x41522b1c9e90ac6 0x2bf64f18d0703b6))) (q (q (w 0x2bf41fa8f6512b1 0x6342318cfd13b2 0x77c4ee8d11076e 0x20c4211842107ce) (w 0x1d6446588c11122 0x277c82c89ed0ac6 0x27a4734903d0e6e 0x413257ec9e9209a)) (q (w 0x3864625c56f08c6 0x27a4734905913da 0x1d9c6b44d018ac6 0x1a7c562856f042a) (w 0x17e453b421588c6 0x85426989e094ef 0x158c7348d010a6a 0x2844f4905913da))))))))) (q (q (q (q (q (q (q (q (w 0xd9447383611362 0x3e2a10ac3c515fa 0x186c4ac850f0b3e 0x274c2e9860d0c3e) (w 0x2774625851713c6 0x85450a83e703be 0x222c57e835d06ae 0x39a481e87591192)) (q (w 0x158c39c89d913d2 0x243a10ad05913da 0x27a4734821520a6 0xc445698958842b) (w 0x8543ad890f0af6 0x27a4734905913da 0x111405f84e0842b 0xc466a3904c817f))) (q (q (w 0x27b4269c77913d2 0x41322b1c21513ce 0x279c3bc8ef50de6 0x41323adc9e9042a) (w 0x158c70c875b0d36 0x279c4f48e6913da 0x8564f48743042a 0x158e37c86091a85)) (q (w 0x18c23adc0851f59 0x3fcc2fc8e272092 0x1de44f48e691e36 0x30bc37d8c84958b) (w 0x2bf65698d431a92 0x2e3e2d38b8f17e5 0x25f40bc8acd126e 0x39a456989590482)))) (q (q (q (w 0xfc46d94bf393d2 0x2fcc642c9d11897 0x2b4c4ac8afd0ba6 0x1d7c4ec83c5177a) (w 0x1de473486cb0e72 0x41644f68ac513ba 0x277c10a89d70d06 0x38642434afd93d2)) (q (w 0x85457e8ed920ae 0x27b43bc89e91cd2 0x9045c74afda0b2 0x39a42e9860d12b2) (w 0x2b7c6424b8f93d2 0x1d7c1e28b8f126e 0x183470c89590d96 0x15d44ec8bbd09a6))) (q (q (w 0x1de4734897d15fa 0x41644f68ac513ba 0x277c10a89d70d06 0x2bec30d44d393d2) (w 0x25642e78937046a 0x275c2e9860d1c32 0x16744f68e69042a 0x16dc4ec831113d2)) (q (w 0x1de456289dd09a6 0x27a44ef905913da 0x1214022845c8623 0x95c49944d388fe) (w 0x2b160bf83a09267 0x27464e8874913d1 0x15d4821819b1ebd 0x27b438488c28337))))) (q (q (q (q (w 0x124a384c5750e86 0x27a428e823f0d1e 0x16744d888e713ae 0x25c048809912b2) (w 0x66e82181730336 0x275c57dc21513d5 0x11a42db89ea95fb 0x15d4827840d188e)) (q (w 0x384a2dbcafd08ee 0x155c217856b08a2 0x15d4467812d0b6e 0x16de57e81a500ca) (w 0x15d45c7c0570ad5 0x11442e98b8697e7 0x147411f856b0ad2 0x2fcc2db809111ce))) (q (q (w 0x694032857515fa 0x8fc38489dc847f 0x8fc3a18af0847f 0x8fe4f485750ab2) (w 0x66c4ee870913d1 0x5e44e8419b847e 0x27ac18889e6847f 0x24dc11a861f0a36)) (q (w 0x275c74f88e71e7a 0x1d144f0846308de 0x2bc40cd897d0c7a 0x38742b585590ec2) (w 0x15a42e988c313ba 0x2324445823f0aea 0x6943ac419b976e 0x66e4f490510336)))) (q (q (q (w 0x8920d2c5e51c7d 0x33469282ad1f1e 0x2c8a11ac2570306 0x1ce44f5423f89d6) (w 0xc466c48480855b 0x36da2dbc2650c65 0x2c9403a47098a16 0xd1e1a380da93a3)) (q (w 0x2bc64428af91739 0x3962592c3c10675 0x4cc7024b878cfe 0x2f6a5dbc2630012) (w 0xc5c19d4bf395f2 0xef616b833b877a 0x222642c5f90acd 0x1a3c3ac4d018a6a))) (q (q (w 0x114478782ca9a0f 0x1a3468484810e22 0x1b6c787471180fa 0x34261b08e5b0596) (w 0x1382688cf911235 0x407a05ac44b016a 0xd646c4c14f02aa 0x20c43e78423032e)) (q (w 0x8e46838a151196 0x5543c74db38d1e 0xfac3c94dd7829e 0x17046ae4e0587ea) (w 0x1d1c5374d5d84ca 0x34c41a483a49c27 0x1d345364d31856e 0x38663a389708e9b)))))) (q (q (q (q (q (w 0x269a712c743156d 0x39fc4554e3f8e86 0x39f613889a29157 0x24b273fc7431561) (w 0x1d0c4e74ed98e86 0x343e3a38d0e9deb 0x258a787c7471235 0x8cc6694f5f8e8e)) (q (w 0x3e4611c892e9f1f 0x22aa7f9c1751901 0x203280fc12f027e 0x246a406cce70472) (w 0xb2a81ec9190156 0x2592165c8ed191a 0x924821c8f3047a 0x41267098ab28493))) (q (q (w 0x3c6c4f450518e6e 0x414e73489e89e37 0x1cdc455846f2091 0x296c0558a6ca0ab) (w 0xae42368e10a0af 0x10f62c0843c88db 0x28322c0c16f1dcd 0x384613889a30d36)) (q (w 0x1d8470887451335 0x1cdc5ed89969337 0x136a17bc2f71312 0x23043ac8667141a) (w 0x1ce44c682f715f2 0x9c613889a30ec2 0x26aa17bc2651a9d 0x136e485899b04e2)))) (q (q (q (w 0x25d24c4c74912b5 0x26b45ed498d8e86 0x27823f5c06b0fd6 0x396c22886531a12) (w 0xd8461d807d0906 0x1c4432989e0932f 0x1cdc4f546538db6 0x21346e489df0e23)) (q (w 0x1f434487591192 0x1c6c23c86529337 0x1c3c4cb46538e2a 0x211477b85508e1f) (w 0x265c3a2845c932f 0x1c3c38c850d08f2 0x30ec4cd804f0ca6 0x1fec57c884d116a))) (q (q (w 0x232c46088c9118e 0x1d1c4e983610eb2 0x275223cc90f0d12 0x8a2329c5b10b7a) (w 0xbc44d3470f8392 0x265e2df8efa85e3 0x16524cdc1791ea1 0x17cc71345958bf6)) (q (w 0x58613081609347 0x3802506c25f1de1 0x15dc36c4d098b8e 0x28862bb8a208db3) (w 0x372236ac5cf0da9 0x183c6664d4f8d06 0x1ace35986c2999b 0x57a361cfb71a1d))))) (q (q (q (q (w 0x12f4542415f84ae 0x2a161af8c7a897b 0x372a175c2eb1a65 0x1c413f4c7b9c3a) (w 0xbae175835a84ff 0x36ca1adc6871a31 0x47c5ac4d1980fa 0x34ce0988b1896b3)) (q (w 0x3cc075833d01b5 0x292433b8a98867b 0x2a643358a8c8cef 0x27343458aae8cd7) (w 0x19c63388a989b67 0x3726495811f13d5 0x386a338c671155d 0x17d45804dcb8efa))) (q (q (w 0x136c5ab4b018b6a 0x18ae217862a89b7 0x38065248689155d 0x38460e581c71b21) (w 0x386e524868f1399 0x389e2168dd31175 0x6640cb815b1ded 0x3bc62898f209dcf)) (q (w 0xbcc17c870700e9 0x3c8634b8afe9df7 0x18d2680c0b91a01 0x363a7a8c5f90ef6) (w 0x14e47894d8f8a86 0x41763a18a9a9f6f 0x3c027dbc52d1f6d 0x2a5c256905f94ee)))) (q (q (q (w 0x4172830c0ab14ca 0x2a5c8308d090bf2 0x1c12830c0ab14ca 0x11ac11585070692) (w 0x71c76547058306 0x418e3bd8f009d97 0x418478985f70c6e 0x2a5c13285c71f6e)) (q (w 0x417a7dbc0ab14ca 0x3edc25b85f11a12 0x3ede0558a65152e 0x417e29685f70c65) (w 0x3ede7db873914a5 0x41865328747077d 0x1e41b2814d1019 0x41842fc8f00901b))) (q (q (w 0x29dc82e5065952e 0x12b483286310a6e 0x419654b90610b8e 0x248454d880d1529) (w 0x2f2c29589690ada 0x38bc51f8acf04c6 0x17dc36c8eaf0c62 0x171c5a890651e26)) (q (w 0x418c8308fb711ee 0x2d643e346d9952e 0x2a0c7298435101b 0x1cec4f08737023e) (w 0x294c2bc8921147e 0x1b6483085770ae2 0x177236ccfb711ee 0x16740b145dd8e6e))))))) (q (q (q (q (q (q (w 0x27863a48a0682c7 0x2e925e5c11f17b5 0x2e4a757c3cd0466 0x153a5c9c24d06ca) (w 0x14dc7884e439c86 0x3ede04c903e9e23 0x367281fc3e7073d 0x37ea830c49709b2)) (q (w 0x16d42cd50638b82 0x5e44f050658396 0x15ec6cb506794de 0x2d8e5b186b69b2f) (w 0x3c7409c812b1131 0x41ae3038772a0d3 0x3fe45378d6b1c49 0x19e454c8e1b1b66))) (q (q (w 0x1d245494db3939a 0x2a34655885e9527 0x11dc3a08a5d0e7e 0x1d645b189009c37) (w 0x32dc4e68db304c2 0x4d45e88b290e7e 0x26ac2ce85a712a2 0x5e41cf83e71912)) (q (w 0x1d0452e8ff914de 0x186c2e98c2e9357 0x9043ac88c91116 0x41a43c14b638af6) (w 0x1e0e7fc8a6f02f2 0x29243c18db316c5 0xe446ff89ab1c36 0x29bc3b0837d031a)))) (q (q (q (w 0x96c2c047839ff2 0x38943c189e08b03 0x1e0e53f818d1526 0x26ae0bb857b1ce1) (w 0x2a4e2bc816d1185 0x38944618ff920cd 0x1e0c7fc8a6f0af2 0x34f44ed47839566)) (q (w 0x1df46d74b6385fa 0x210c3a29046985f 0x2f5c67784ef10aa 0x243c0cd89d9086a) (w 0x3d5472d807d0d7a 0x2be442688b506b6 0x1d6446088c9118e 0x1a044e989e30a36))) (q (q (w 0x39a42ac821513ae 0x39a21adc9e913d6 0x316a421c9e91cda 0x353c03281ad020e) (w 0x2be4426884308a2 0x99c3ac88c11192 0x18f423c8f1b02f2 0x39a410a89d70d02)) (q (w 0xd6c4ee89e913d6 0x7a23edc9eb0fb6 0x93474989dd0bf2 0x1ec28f868106b6) (w 0x41644f687db11ce 0x275c734819b121e 0x66e4f489eb042a 0x276421a8e370b0d))))) (q (q (q (q (w 0x27a43ed88e70336 0x413c4f5821513ae 0x349c81b419b93d2 0x8de11b8d26842b) (w 0x153a1adc44b0aad 0xdcc1b6444b935a 0x119404f8f3c86db 0x17423edc56d0b0f)) (q (w 0x2e12421c4ad096e 0x3a0222ac50b08aa 0x1a3c16149ed851a 0x2e1605b8c148587) (w 0x305623485f71d49 0x2bae34c828f15d5 0x12240528031052d 0xb6480b836f0632))) (q (q (w 0x17c595828f15d6 0xc61598ea70d32 0x2967498d551c65 0x27a41b8829793ce) (w 0xb6434e82968913 0x24c48788e70912 0x53415989e9012e 0x39a214bc9d716da)) (q (w 0x239c244890f02f2 0x53415982d706de 0x39a216cc9e916da 0xa5c244c8cf02fe) (w 0x2db44eb82d900a6 0x14c244429793d2 0x61c21542d993d2 0x32b44f39053158a)))) (q (q (q (w 0xacc14b828d05b2 0x25f45958dc116da 0x27b424442979b82 0xc414b898b1656) (w 0x37044f4897d16da 0x26b459040318566 0x278c1ae8357100a 0x77c4f5429793a6)) (q (w 0xed414b87d113ba 0x25f436d86ff0602 0x1ac75e88c7116a 0x1f3c4ac8239032e) (w 0xa5e4f48e931196 0xa5c03a856516a9 0x2d5c40e83a5029a 0x243c1598dc112fa))) (q (q (w 0xc415f83911662 0xff214bcafb13ae 0xcdc1db82038406 0x2e1c74180e50842) (w 0x29403c8365049a 0xc0c75188e70a3e 0x37043b089e3052e 0x232c3d988310566)) (q (w 0x243c74988c7116a 0x27a415f83911662 0xa5e57d89d70062 0xcdc1db830f0405) (w 0x3a0c07380e50842 0x1e41b2824d170e 0x1ecc418851f014a 0x3a4c46388b51196)))))) (q (q (q (q (q (w 0xb6620486588407 0x1bc435f850d0e35 0x108445484a907ea 0xb644ac82391bae) (w 0x19444e989e30db6 0x232c4188dc10ec2 0x243c74988c7116a 0x27a415f83911662)) (q (w 0xb6657d89d70062 0xc3e0ef82391659 0x1f444ee89eb104a 0x20c46e0876105b2) (w 0x3a4c46388b51196 0xafc1c88b31121e 0x2bec4eb803113d2 0x25f41938f3285b3))) (q (q (w 0xc416882d50566 0x24dc05882c11b82 0x285414383c50792 0x1e243ca84a90fca) (w 0x8e40aa814f1bae 0x3a4c460889113a6 0x2bec4eb820311ce 0x1d8415f8b31121e)) (q (w 0x278c4f483911b82 0xd5c1ae814d052e 0xc44ef801b05b2 0x53473d895913ce) (w 0xc3214bc2b31b82 0x27645de82c18fd6 0x256411c8197055a 0x1f3c15989d31cf6)))) (q (q (q (w 0x23044488af91196 0x243c57d89d71d26 0xe446e082bf1662 0x277c4f3801b13d2) (w 0x3102168c2970062 0x1afc211871b0616 0x3c7c06542d586ba 0x3e43fe8357040e)) (q (w 0x1ebc70287890842 0x36c42ec8d628197 0x277428d84931b9a 0x193435e89eb03be) (w 0x278c06587e5050e 0x222c42687e313a6 0xb540358ebd1192 0x22d411c87cf032e))) (q (q (w 0x20c44608891118e 0x277c4f48e931196 0x32c5de8b208197 0xb441cc818512b2) (w 0x279c101801b052e 0x243c57d89d713be 0x1d8401882bf1662 0x278c4f483911b82)) (q (w 0x2114272845c8197 0x63c77b8481090a 0xb040cb40f982aa 0x19442ac884d01f2) (w 0x22445de8bdb023a 0x232c3e788c115f2 0x232415689d913a6 0x2bec4eb89df1d26))))) (q (q (q (q (w 0x243c11c89e913ce 0xafc1c880311662 0xc473d89588063 0xacc6e080cb2096) (w 0xc63888dc1195e 0x27a450f8cdd1951 0x32c0188e688197 0x37044f482b315f6)) (q (w 0x32e21489ea8063 0x1cf44ef819b13ce 0x35ac6e040f99362 0x27a423c8afc831f) (w 0x279c6e080f913b2 0x1dda07cc0311362 0x25620cdc56f0cb6 0x174c306861f0482))) (q (q (w 0x22d472d86db0eee 0x341c46488c71116 0x370457e868f0a36 0xc44d8905313ce) (w 0x3c6c461420393d2 0x3e40bc820313ba 0x370406590531b82 0x1d7c07087308197)) (q (w 0x1bcc4f587790d9a 0xd3c1b083c513ce 0x232c4188421083a 0x63c4ed40e18482) (w 0x1d643a389d710da 0x25644d880e11a0e 0x32c1f384db0812 0x3864f48dc10062)))) (q (q (q (w 0x1d644eb818f10d9 0x1d1c4ed89b11a0e 0x3e9207cc03113d2 0x1d1c4ed818f8bf2) (w 0x3844ee8dc113d2 0x8e4248890e8407 0x25643a389db0bf2 0x370406589e90812)) (q (w 0x279a070c0e113ba 0x20c421083610406 0xf9c4d880f91196 0xc607080310196) (w 0x6640cb81551ded 0x33d425588550fc2 0x3862bd87da8197 0x332c77887090195))) (q (q (w 0x3e60998ae68197 0xc64f480312099 0x80e0c2860d1a81 0x3ff2065c23b0195) (w 0x56c0ca420787e2 0xa1e2e085b6832b 0x413a14bc4b71b41 0x16a018c9e90062)) (q (w 0xcec398405b8a02 0x3ef2156c6cb0ebe 0x10a453242c18bfa 0xb5633e8a6285a3) (w 0x351431486250559 0x372c3798d7d1a8e 0xe12156c9910852 0xb6609183cd160e)))))))) (q (q (q (q (q (q (q (w 0xc362d985c31a89 0xed62f985fd1a89 0x36a21e4c5a714b9 0x34412b822903de) (w 0x122637986b088f3 0xeba272c77f16c9 0x14060d681af013a 0x13822ecc275064d)) (q (w 0x33e2270c53b0d96 0x2546cc46258c12 0x15dc62384991b46 0x22aa32cc4630a7e) (w 0x16f41ad46b19b1a 0x1bc60bb8d8c8d7f 0x22aa388c603052d 0x33da3d7c1410262))) (q (q (w 0x17d483247db8bca 0x180c5b78b268fcb 0x118c38188aa8fd7 0x22aa381c57b11c2) (w 0x1ff67db81ad011a 0x2c62412c6030ad1 0x1d1454a486d8b7a 0x22ac47088c49153)) (q (w 0x15ec4d5829b18ce 0x1aac250429b82f2 0x1afc785802d08c6 0x111c2bb85310b7a) (w 0x61c0bf88aa8d7f 0x233e2fc8d6c918b 0x239e34d84631b35 0x2502429c74710a5)))) (q (q (q (w 0x40ac410490f8e8e 0x24de2bb817f188e 0x21b24acc69b1745 0x1d1c532457d8afa) (w 0x25f63c1892a90db 0x20ba4c5c74714c1 0x2b1a213ccd3084e 0x181c2ae49b1878e)) (q (w 0x181e6bf8ed48abb 0x274e7b08bbf0aa1 0x1d7a4ebc5390c75 0x3d2442749d98b8e) (w 0x1ee03d82530baa 0x6622eac73b0061 0x17ec717473b97de 0x24fc055894093b7))) (q (q (w 0x277e2038c6a93bb 0x2732358c8c50d61 0x279e4de89e39d8e 0x10845ef87ed0599) (w 0x9f441487f319a6 0x21c43f6c3610d02 0x27ae1208b8093d3 0x359a013c0270061)) (q (w 0x366a4f6c3c707da 0x40d40f94a1f8a12 0xf3408b80fc95cf 0x47c4078c2a81fb) (w 0x28e417e891a901f 0x16d40064aeb94c6 0x8e47954afb8b8a 0x2c1e5e881fc95fb))))) (q (q (q (q (w 0x2c665248ec71471 0x1bd637a84690cc5 0xd6e006901906b5 0x127a229c36508a5) (w 0x2c8624e86631f62 0x33820bec60d02f9 0x5dc4554b2b8796 0x294470589449663)) (q (w 0x5c2158a9096ab 0x170c2df800d0026 0x16fe59885688857 0x15a23a0c7410061) (w 0x33922dfc5bf02da 0x96c3ad4b3182e6 0x2d9663b8c8a8eb7 0x26ea5b6c5cf15a1))) (q (q (w 0x366a5c0c9b9086a 0x174590437b86f6 0x4c6c84b2180a6 0x171473385b5170f) (w 0x2e1e00b8b869747 0x2e1a4ebc26513ad 0x9944eb8c611672 0x16de29c85b69673)) (q (w 0x38440fa80b10a8d 0x1b8c5764547800e 0x1bf4304876e977b 0x31064188ee897df) (w 0x186a62dc1511be1 0x173c5c348839106 0x1bb45764c6b8b76 0xf1c5d24c778a16)))) (q (q (q (w 0x179c55e901a9913 0x47c3e38e52957b 0xa9e7e282a69917 0x32a62b38f971e2d) (w 0x2e92656c2431ee5 0x17144eb4ce187e6 0x33de1b6802a99cb 0x1ab219fc33f0055)) (q (w 0x11a45d587310d92 0x4dc5ba46ad89ea 0x172c2b98d329757 0x34ce1a580e899f3) (w 0x21543cc8dd71825 0x2312609c5e30956 0x23166a085731bf6 0x2cc2307c60f1ddd))) (q (q (w 0x1a6c72b4b3188be 0xdee1e1837a9a7b 0x302c07480571c0d 0x270a02bc05b016e) (w 0x14842b049c38e8a 0x1d244e545619992 0x35160a180309a83 0x317c79185c3204d)) (q (w 0x139629b84e49aab 0x363637d8e4b0ee1 0xc264dc60d1935 0x7941154135826a) (w 0x180c24341e5845a 0x50c5834487896e 0x7b419d82228287 0x2c1e204906a83db)))))) (q (q (q (q (q (w 0x364612181170609 0x36be05c8da91729 0x3af26d9c74514a5 0xf6c0184dc184a2) (w 0xa5614a803087b7 0xc2145c28b0061 0x4f40184abf957e 0xe3e1c78030827b)) (q (w 0xc256bcad70061 0xdf40a44ac19582 0x4fe09f80308293 0xc2097c12f0061) (w 0x4e4018412b8256 0x1cfe39f80308273 0xc21c6c38d0061 0xa4401843ad875a))) (q (q (w 0xe9e1d380308523 0xc21d4c3a90061 0xdf41d943d587aa 0xebe1be83ae8767) (w 0xc21efc3df0061 0x31c40184bd197a2 0x3286650803098e3 0xc21ebc3d70061)) (q (w 0x32dc0184cdb99b6 0x37fe7238030996f 0xc21f2c37d07c9 0xdf40a54dd19ba2) (w 0x381678280308297 0xc21f1c37d07c5 0x27940184e079eb2 0x29a6534803093cb)))) (q (q (q (w 0x3da2708c37d1ee1 0xdf45dc4e1b86fa 0x38be7d180309773 0xc258bcb170061) (w 0xdf47bb4835906a 0x370e6e180309c6f 0xc252bca570061 0x3f9c0184b299652)) (q (w 0x392e80280309c8f 0x512574cae90061 0x39dc018414586fa 0x307e1be8c1e9caf) (w 0x3722734cf1d0061 0x407c0184dc986fa 0x1e0e3c180309cdb 0xc24bec97d0061))) (q (q (w 0xdf44e94e719dba 0xdf61be850093a7 0x6aa018c1430061 0x121a0a1c3ab1336) (w 0x8c475645018af2 0x7642cc82969cef 0x3a8e0a887949d03 0x1c96009800d0e49)) (q (w 0x77c53b839915b5 0x15dc2318c849d4b 0x14962928e969d4f 0x310e5e88c431069) (w 0x392a74bc09501d5 0x1744554edd9652 0x381c1ce8ac10206 0x2b0673e8b29074e))))) (q (q (q (q (w 0xa5a777c7531409 0x18e46f485250786 0x400c31d42978bf2 0x22cc2bb855318c2) (w 0x1ede3db8a469167 0x1c0e2318e550e05 0x1082630c60d1e81 0x15aa072c0e51c76)) (q (w 0x3d2a6f4c49900a6 0x15cc6894e3b9bf6 0x3bde37e87769cab 0x12ba617c5f9185d) (w 0x3532782cdfb0262 0x31142924d4d85de 0x24a278bc5771e16 0x3c0455a897115fa))) (q (q (w 0x33e4083812d1276 0x17e423187390afa 0x1d0477e8c47126e 0x24de2ca8577002a) (w 0x2d45c58d4d0dad 0x9a477d802d0066 0x18cc73e88ab0d7e 0x67461788c509ee)) (q (w 0x35842ca873d0bf2 0x14c449b87230aee 0x3c2a05ac57d0e72 0x2d43a1889f205a) (w 0x15dc6b089370a62 0x1e0205ac7391566 0x9a407687271df6 0x67631886330942)))) (q (q (q (w 0x18d235fd013152d 0x14fc77d82690f02 0xbe406d819d0a7a 0x166c016803303a6) (w 0x1ce400685570be2 0x2c8318f09088e 0x1c8c2bb8d610b2a 0x22fa016c0b5126e)) (q (w 0x2672019c90b1c4e 0x358401688ab185e 0x2e1a016c9370aee 0xf0c0cec4bd0e1a) (w 0x1c8c05a802d0ca2 0x27f43a48a96805b 0x27f205ac02d0786 0x672016c02d0e92))) (q (q (w 0x2a5a05ac723016a 0x14c455402d805a 0x118c78b80ff0932 0x15f40168a2119fa) (w 0x15dc05a85310882 0x1ce43a28ab2805b 0x1d140ce402d805a 0x16c42de87230ca6)) (q (w 0x170c410402d805a 0x96475a40b58b66 0x4e41d6838e833b 0x12f6301876e83a7) (w 0x25cc5378595140d 0x3fe2298ca5d14fe 0x1cfc013457d8156 0x16f6487894e8b63))))))) (q (q (q (q (q (w 0x15ba329cae703f9 0x18ea313c56b0c4e 0x324236bcc5f0636 0x22142108db11996) (w 0x1c9e1208829108e 0x2342bd81770359 0x4cc09484ae917f 0x25044ec8a6e918b)) (q (w 0x390249bc3c5079a 0x192a4ecc36504a6 0xcec3964a219126 0xd4c7d94c2f8ee2) (w 0x32463a2894686a7 0x29d26a6c7451241 0x1d8c5164efb8e8a 0x3c2e3a289fc9e13))) (q (q (w 0x382278bc74713ed 0x1143cc4e098efa 0x261e28e89868f33 0x20da78dc5cb1b49) (w 0x27321c9c7590726 0x5342b748378e72 0x3cce28d8aec9e3b 0x3cca7a0c5250c61)) (q (w 0x2b1c1ef4f3384a2 0x47c7294f4b878a 0x3d6639b89cc9eab 0x7f27b0c7431395) (w 0x6aa7b4c0b1027e 0x11ca7b8c08502ee 0x2e32239cc450d5e 0x1dfc6fc46af8246)))) (q (q (q (w 0x3dde0b980e09ee7 0x338266cccd91cb1 0x5fc2b74f97879a 0x3e961f38d489f47) (w 0x23027d8c0c30a9d 0x35044d94fb3971a 0x2a4c8084d4182f2 0x35047db887b11c2)) (q (w 0x273a6a0c2630af6 0x35040bb8b111ec2 0x17540bc83ae9623 0x318e2bd8c631f6e) (w 0x273463186f110f5 0x272c4e188e10af6 0x21ee6c68b948de3 0x318e29986cb167e))) (q (q (w 0xc8c1f585e31be9 0x22d47fe88611bee 0x231c2cf88311116 0x1d6424988cb1192) (w 0x26d44e487210a42 0x20dc4dd8f591382 0x270e6b589c29a83 0x272c3a189cf1a82)) (q (w 0x8bc1308b2f11ca 0x2c444df81db0de2 0x1d0c4e189ce8de3 0x272a588c9cb1387) (w 0x20845644b2f9a82 0x34ec35590609593 0x25e42e285b51042 0x15dc5888f59106e))))) (q (q (q (q (w 0x1dec4e64d418bf2 0x17e42bb8d410c62 0x14944d189cc9a83 0x350658885771a82) (w 0x32419b83b71be9 0x3ba468e871b0e32 0x231c45a88cb1062 0x1d64464888b0c3e)) (q (w 0x248c2ea433784a2 0x3e647ee8825029a 0x232c4e687cf066e 0x1c8424987590b3e) (w 0x27247ac89c1136a 0x35044df82511622 0x1bc448688371376 0xfc2824d8d8a12))) (q (q (w 0x3af40cb8b231ac6 0x255c0a685e3192e 0x166c5c88437036e 0x3e641ae861f1fba) (w 0x1f3c3f1888b06ae 0x232c46489cd066e 0x122c2ce859f0b4a 0x1c846c684930eb2)) (q (w 0x27044da89c51396 0x94458889c91eb2 0x20dc4dd8d41137e 0xfe28486f1121a) (w 0x255c7ee8b2f11c9 0x2c4401f860d0c06 0x24346a089bf04a2 0x1e847a5403f8de2)))) (q (q (w 0x321c07a8eec8917 0xd3c7cc836512ae 0x158430f83371826 0x34a42a780410b3e) (w 0x271408f89231e8e 0x11dc7ac89c1136a 0x224457c88cb0f9e 0x232444585171182)) (q (w 0x94441b89bb0eb2 0x272c7ac87210baa 0x27246a089bf007e 0x2734378890d1622) (w 0x1fc9cb1dea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,693328631907169929454030012421),(19,8412152194057900466201),(20,7181353014),(21,7674638256168252850309),(22,123709488275657),(24,544757999005658408721193205812),(25,65289927016740892275294232),(28,574473094970082794893888102536),(31,968384432078823464),(35,86441664369572614550798343),(38,9408979020803177169055),(43,569512871704852527901645709457),(44,1035923583082487951),(45,126457260597391),(58,9408911456361258516642),(61,2109610781212800291742022782590993),(64,21761550277852453192908804),(68,62871558931741709610090631),(71,8523301086745326813319),(82,4464621012729456672785),(85,16979255381),(90,76472860120872193237770402),(95,71334740861516989435453573),(97,14647097636781151133702),(99,1026930677478531177),(100,13577312602189103489072),(101,7140101458947501073167453675315225),(106,6862963503626974257287),(108,557139212270719285252192338054),(112,549710364621833915466157047953),(114,435606627913749041256376095974953524011016),(124,65287897924442826694860933),(126,4169419053360532922393),(130,76773836985477766535348371),(132,15089819494550180372486),(135,572010483016966175),(136,1148557008301383839),(138,10330361346456203501573),(144,1071983720276877513),(147,72845418376549429549342860),(149,84122639949876),(151,86321663205428),(154,86321931657268),(156,84122639835188),(158,117108257234996),(159,86321663090740),(161,453137137397975134398743347286),(162,5756068781163868618805),(163,7822243731756700311687),(164,7822104116319625445429),(165,954848892909838389),(169,8412471989218493407262),(172,1013432525396369528),(174,1139542655173992521),(175,549700692145365843257385468049),(176,8117414155484079988869),(177,5903665250101810143293),(180,6752283041383941660822),(190,9408812373319756275844),(192,1040435979809448071),(196,9445872500154973249752),(199,1148550411634614487),(202,10330505474288394600455),(205,77077544396111991228653718),(206,77380144799411770892738717),(207,10330613577174004998166),(210,12987079838376688607257),(224,279808000370424893023302664236),(231,986374640124461203),(233,6936736970222039244852),(235,4503234731298638596562915014361230),(238,262463237744553761983627837444),(239,1148557008301646014),(242,67102393467518591308046478),(244,7647018130937722546051923184918536),(246,3833813694831472103398075897389198),(253,67405731857672160349945996),(257,9408807868623234719903),(259,11806425167262011088913),(264,117661972242516),(265,139652204798036),(266,435607954788799593031473819598297850175513),(267,67405731727066671241920652),(268,557121078272726585324201902213),(269,77380144799411770624311449),(282,36890438091371539232572340068531896455),(283,983009019136208714960233242641),(287,2150158271677700482952799449350159),(292,1008893188419747873),(302,2292174757518618429041629762961436),(310,548888),(311,186922681524277),(312,9408978998259698573337),(316,10920940921525658525704),(319,257522056684467054420552785925),(323,68010268680586249578455185),(324,10773348932546904498180),(325,95119098552372),(328,92919806599220),(330,95118829854772),(331,77380661308242536896733344),(332,1026915284316102793),(333,72543482182154138043023513),(335,2150098843603716459575852614696964),(336,2150190453584585897409895756611588),(337,111225344864155832655675433),(339,381133200089176659812239535760146604113924),(340,10847144912193109417990),(342,5192928284428313634194741529944150),(349,819750800968704134),(350,1035923583082487942),(352,77380661380305079072579744),(353,99136381680793537099407385),(356,402911604467305548626650698080924291088388),(357,732933046185504256289761730598),(360,77078356138419077612617814),(362,8412679134459850465366),(364,3136225744847800369181),(370,8228216230858358964254),(371,569514685130579030131716055190),(373,18611342099260499994968271632409772081),(374,1806001728584532012),(376,10939998310),(378,631418941572030865646854316182),(379,77077913344508114605678737),(381,50176177573767325092659228),(382,3726625148993387438105),(383,262472305979671133941301526556),(384,102266259734690),(386,11807303344999421444116),(388,13577312605488242360365),(390,9335065932723589333078),(391,792358703498709737959239966745),(392,812155769086766438446113415176),(397,1139534415615606904),(400,4503239674595318867594980774559892),(401,13577312604388730871825),(402,86871082541081),(405,89464680084040120937947153),(413,105016045478050),(414,515045321926098099812703469702),(415,72240992355726661814173829),(418,76775645059170552631640265),(419,927846537203146886),(421,131402243891334),(425,111225344837137533896089641),(429,65894427121817113412665477),(433,8781695141207252517064),(438,1085469776657268881),(443,36573843294899027950485529),(445,574474001996506921287833665669),(446,534845108999723981187220381749),(448,18740564052032768300023828),(453,1607818055877165076),(454,12416360500),(455,846777896022474804),(457,36573843402999164714557457),(459,1396146123605008409),(467,101717107875892),(468,101717107744820),(470,101716168220724),(471,101717040758837),(472,311994441502579288907440308268),(473,101716101103669),(474,9408852910117939150934),(477,1878035133500973082),(478,472950223541155074972583215240),(479,16980295800),(481,1040455223679312073),(484,1135023660840230941),(487,1441176622521909277),(488,11363433064927097757716),(489,21542936680),(490,103916399468596),(491,1139514621251829812),(493,103915459944500),(494,12986944728737727643663),(495,139100905775156),(497,103915594154037),(498,138551150108725),(509,14093884489946221633567),(510,311992928758686608703401328670),(518,69521167687169556727668870),(519,139650795937950),(527,1819512527802261548),(530,80273342496835),(531,2292159901028925901828540640501785),(532,1148557009375518910),(533,9335065932723857768561),(534,896305396087570564),(536,99135754595081671299113028),(537,881519697280694527320983674912),(539,1148538315932745878),(540,712756),(542,7859218300090709098629),(543,11953940561512800755716),(549,122416283436329225825755142),(550,66498890031626076663390340),(551,1026937276964839556),(553,4169401061504629309457),(554,257522661590296898781246423072),(555,9371648620261259255829),(557,279807698323500492044639010848),(558,12027736550504854511622),(560,999917329071923353),(563,999920078253678749),(566,1148544912465518727),(568,77077913371533560258347208),(569,69521536649081426923864264),(570,3726625148993387438100),(572,4888610422728648514998616997470353),(579,9408875425917187055816),(580,77077913371531361771774111),(581,15976019882452582047769),(582,152458630924802334858062705820768063848457),(583,14362632313),(584,1013431976378949785),(585,4464580493531446640672),(586,262463237744567271133242507268),(594,1013431976379195590),(596,1783483730783207455),(597,15053020595190753755202),(599,923326993851793540),(601,1567305453124837404),(602,932334193106534532),(604,1878056576125411401),(605,986377388634980484),(606,1153061708313092311),(612,12101532537847171063878),(613,59152755433118627762520994345885483044),(617,6653437518339196800118881595760708),(621,1148522920622260345),(623,594282856124500891624589729940),(624,76473450412173454421926028),(626,9335137992517187469517),(635,999917328266616985),(640,77077507516136843392909465),(641,76468985692049089650565140),(651,12987016787981436035104),(657,8892371093253319286929),(658,1080987620258488521),(659,1085487370991116421),(664,9297591405998479163422),(675,326707630253518710233325391745822972084357),(681,1013431426018943096),(685,16979525732),(686,77077101530108795473338518),(687,3726656680787848798228),(689,1148557009375387855),(690,122608969900183),(702,712789),(704,6789117975588439728263),(707,4381532849361518494536726897410193),(714,1013428127954034847),(716,1004404982089474194),(724,12986944719391476154397),(725,1013429776952729720),(728,436896446344929305),(731,68010268698602297154052241),(734,14362574876),(735,8855437073259546484868),(740,119687567112829833253822501),(746,2072628),(747,119688342092277903713206338),(748,8707709976289488240677),(749,12544276920213017632788),(750,1139537162984693865),(751,85772108308513),(755,10330613552982870097937),(756,12544258903614410760212),(757,77078356138431724748464290),(759,105785658223679725256687646),(770,986407080079646870),(771,53171695977222787670108087562583580704),(775,77076658808251026444042385),(776,8265145769249180598430),(786,1148540514956050552),(787,1157548813722370198),(789,8560226109437931724809),(799,2292169806059954773563903186337800),(801,34155733486838724182671377),(804,118761685434463),(809,465521675725584822268471689356),(811,21103786620225480697445307646606786604),(812,4685793758564530282950423479599249),(814,72544330867513707900485815),(821,1135033565236371561),(824,1135039062928728169),(827,1135033563357323369),(854,348489191548167299690793469059296006611112),(855,1878051627853062173),(856,72544072545535533589348484),(857,4021840609816753848364),(859,1441205211233591313),(860,1080989262948409417),(863,17047535736),(864,1639371844329504812),(865,1144033062675341433),(866,5132046386948807711423298992128176),(867,77380144830940816776732848),(874,77380587431177754084917405),(875,5192923329040788670459903332319352),(876,1139537164662710374),(887,13503521126143398363185),(890,8892375605649576943782),(897,594281042293027104911529640089),(898,345766766297050945559740203866483701432455),(899,1080995317645164718),(900,12986944720490987782175),(901,1144045712428351662),(903,67102393593621030745907342),(904,9445881515601102069975),(910,62569327476838052316414088),(911,13134568226422340100169),(912,1080989266169765993),(913,123709488226505),(914,981897982155931678),(915,311297840346501785592419165890013024226571562290323487),(916,139100435546166),(925,3136252754899148898312),(927,1876020),(928,1744948),(934,14362337400),(938,1842034377115516977),(939,77379554481079565960872095),(941,7674561691126296838279),(945,1035908187637710969),(961,16912687156),(964,1751936540138848260),(965,30527332484806378459922440),(966,1769950938648330244),(967,1787965337157812228),(968,32040297639329678275895302),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(972,15089756444153048276996),(973,13577884560991651110985),(974,229252201357332),(975,3514653),(976,3547445),(979,3318025),(980,13577312604388730732561),(983,1080981019094589574),(984,3481873),(985,3547409),(986,1769972931565568044),(987,84632186611108023470596116),(988,1753254225954763819422961832527388271059811970501207703556),(990,3252503),(991,212945636025492529259076435972),(992,16979525716),(993,3350807),(996,3449113),(998,3514649),(999,3547417),(1000,111225344864159682557190192),(1002,3318043),(1003,3350811),(1004,123709487833241),(1005,38386973855492673059938324),(1006,3547421),(1007,3383583),(1008,14647043593583743614985),(1009,3547423),(1010,123709756268701),(1011,3219749),(1012,3252517),(1013,5172559208745083154613084496306308),(1014,8437762201608271202776146350776352),(1015,3252519),(1018,3449129),(1019,3481897),(1020,631421964071222991588758380697),(1021,3547433),(1022,4868313155727798286914064020045970),(1023,14499618272979467206722),(1024,1783483730447679532),(1025,14794766178158820032578),(1026,1819512527466643500),(1027,1842030525603495980),(1028,277330607474187983474303238160),(1030,1265558229099126809),(1031,25691887514813037763829777),(1034,5679589725277450111145773069705236),(1035,1265545583842869270),(1036,3547447),(1037,14942340130748496445506),(1038,968378385771577503),(1039,229253879308365),(1040,8043748802220925706402),(1041,1040453574143320214),(1042,1148538315999994006),(1048,3547457),(1049,3187015),(1050,77075441242078467832651828),(1051,14295564328),(1052,3252549),(1053,3318085),(1055,86441664311034065799340054),(1057,1135030266232471759),(1060,3449161),(1061,3481929),(1062,3514697),(1064,14647282314055976140854),(1065,15436791929),(1066,14610298737421724516418),(1067,3252585),(1068,626470504595802700874704461969),(1069,3318109),(1070,2271892346101135253292025345753104),(1071,4464580495730469937225),(1072,175925014814737),(1073,3318111),(1074,33853944744784538091667500),(1075,9335083938325132976273),(1076,8449622213886123122823),(1078,126458199482470),(1080,1878056573507805204),(1081,1745016),(1084,80273342496875),(1085,5192928284428313656703392140247197),(1086,2555846082063747991168796903096350),(1087,1026900988382969956),(1088,900800198816596040),(1089,38387453493361539474243616),(1092,9372026980913873535142),(1093,3514721),(1094,954843394345042004),(1096,3416421),(1097,3481957),(1098,633902378470208070085325897885),(1099,279256165802967060),(1100,138548264091780),(1103,1143994578694602878),(1105,1531274456545304595),(1106,572010482547023901),(1107,8412679160296561352741),(1108,131956831363184),(1109,131951194325124),(1111,508960090381336593),(1113,77379554458553868021375096),(1114,3481969),(1115,963850593599782998),(1117,819735405523927094),(1118,1878056573507633157),(1119,7933005263191407755399),(1121,1148541614534877334),(1122,7563894739682481840262),(1126,1008886589873487968),(1127,77380661308241984993198242),(1128,657604719426961424),(1129,4685968442362444513312),(1130,1387164214124421140),(1136,1040449724912705683),(1137,107598382910851808959569961),(1139,72846304000439192561197189),(1141,1387164214594281513),(1142,900803498021822473),(1148,1720444884026662943),(1149,11363649242107258052628),(1156,8892371098750474723463),(1157,1335320),(1159,117658214146076),(1161,9408924968811891458255),(1162,8302025743298712903840),(1169,10330559516384881221654),(1170,5192853998656006569545431562518673),(1176,8892362091551219982469),(1177,549710363957796167558068674705),(1179,77379960331966627763953717),(1181,138548934582325),(1188,4169419077550594138141),(1189,1387164214124453908),(1196,1085494517279514710),(1198,711649014467035166),(1205,1335449),(1206,10200973336),(1211,8523364128893101547655),(1213,8301958157414907936913),(1214,16911859736),(1215,76472860026247664137322526),(1217,1148541614467752086),(1218,1026930674324283433),(1219,1585320401457192977),(1220,100066162319390),(1221,123159664599136),(1222,139648580919326),(1223,68010194889103605864071327),(1226,32946918338680239438708780),(1227,1139534415615606868),(1228,77077913299467169254400120),(1229,824242854582845526),(1230,139647775719556),(1231,77078319199900433156391071),(1232,572017632325533727),(1233,1148557008301678808),(1234,382842804113686548),(1236,279245718563225617),(1237,7933005276386017091719),(1238,14942245541958624911366),(1240,1387155418434150425),(1243,1878056573977665577),(1249,8892299027960082407464),(1251,67704494910301063121977368),(1256,77077913330977522031362210),(1257,841868142865293988978953207861),(1258,119860593524856),(1259,77379554481080115515334801),(1260,34156213156237182746738705),(1261,77380587521266242058182813),(1262,1139528367697264668),(1263,1148544910922014895),(1264,16912924793),(1265,11275001896),(1266,9408663730891948998708),(1267,14362673192),(1268,2292174759332302144223770981957652),(1269,572010484359102495),(1270,4685927890723740713001),(1271,1491011),(1272,72846230253995843654844549),(1280,2555858464788871334371309776289822),(1286,8301967182756440096913),(1288,1080990369707925609),(1290,544992733677715488),(1291,9445881505702544326814),(1292,10920940906132227260433),(1293,9371972920119111884869),(1295,8560262138234951213137),(1296,1914087023015657508),(1297,8855464076159304409142),(1298,9371972920119112179817),(1300,1080989268317249641),(1302,80273342496888),(1304,8412616117600708796470),(1306,1135039062794510441),(1313,72846304000435343800713412),(1323,544749234256599736110021771316),(1332,824250001542791220),(1339,77078356133924276428005582),(1340,10330361345906179227665),(1346,3837107434709196111889),(1347,262474118076966323544475885574),(1352,9335034403677772824780),(1353,1148541614467260563),(1359,13577312604388730724423),(1361,1387137825308483604),(1363,59847953106111429574983815),(1365,1148550411634647238),(1372,72544146368541726703468748),(1373,1441184869798633501),(1374,34155733486817281222803473),(1375,828757449729155124),(1376,5172608716976298732051708656123956),(1377,6383316631413488566420),(1378,968375087236694163),(1379,1387155418501259289),(1380,631415314462674765064131125410),(1381,981897982156275784),(1382,5192928284428129117191315299475606),(1383,8486484173537817460935),(1384,544759509646406076895413289100),(1385,1148536666664984729),(1386,8228216247351033626654),(1387,56825417196149820548546612),(1388,9372026980913873797318),(1389,1013428127551529110),(1390,169328347684889),(1391,77078356138405333248000157),(1392,89464347903039054343880711),(1393,27807507699133690547486740),(1394,227799103071321209012989624332),(1395,4482878044082744748514611005898892),(1396,6235706646177697013812),(1397,564565342824865011926733070377),(1398,38387453493361538668937248),(1399,1148536666664984726),(1400,1589824000480419869),(1401,64987179143083960426365063),(1402,9408668240539762811030),(1403,1148519072331456662),(1404,3416405),(1405,1013431426018943109),(1406,4685743239839007055892),(1407,1044962121573015718),(1408,9445746396065931976861),(1409,4685743240939995267092),(1410,1135017066924613713),(1411,1153061707037728927),(1412,2695449),(1413,229251731456020),(1414,1040450275608436886),(1415,9408812373322373521543),(1417,1035953266741813289),(1418,270245117921886240),(1419,1040432130579152948),(1420,14362935368),(1421,67101249760377172994998414),(1422,77380144799410671112683673),(1423,9408812373322172194966),(1424,574474001738252496559116836999),(1425,262470492037476332793191841836),(1426,860284847150874779),(1427,7933005284632488460420),(1428,631407152995700067127346233396),(1429,21103786620225480697436294949458362421),(1430,175934678630432),(1432,7969961827575354613913),(1433,8560262140434176327816),(1434,105015844151461),(1435,3416373),(1436,633897843965317322347839201425),(1437,1080990367828877417),(1438,9445872508950931939516),(1439,9445872508949925167261),(1440,7464206540028306724690322772066332),(1441,2793781),(1442,1000293939306801620494789812256),(1443,382843355278901268),(1444,977391630326628438),(1445,977365239832690760),(1446,1607906569784827977),(1447,139095805075497),(1448,9445872500154771898583),(1449,7969952819276588228755),(1450,11364221286678826614837),(1451,1148522920622260386),(1452,1878047778421514265),(1453,29319845709414273399390228),(1454,3514709),(1455,1153060607593250925),(1456,3449209),(1457,64681257979041852273532953),(1458,8560329700476370624647),(1459,68010268680581851062206621),(1460,8855464092651978825812),(1461,77380661321756632165416990),(1462,5131989433544352968066905574359180),(1463,999920078253432979),(1464,101166009729078),(1465,34155880916661280966967316),(1466,7969952819276588228756),(1467,176475643224084),(1468,64987179116064012466552977),(1469,13134568225872583925796),(1470,4462640200925449885942090529144952),(1471,86871619936289),(1472,7822320299544079278120),(1473,1441221706256875551),(1474,72845455256526777952116878),(1475,131956026753228),(1476,5192923328738667914020240177209492),(1477,837766848812695697),(1478,229254349103124),(1479,972895727079465095),(1480,1139531116677685405),(1481,11806488226452887248913),(1482,1139514621251829917),(1483,13134545706772720951337),(1484,89464348029142593159110694),(1485,1639370194458124332),(1486,1531277205324603421),(1487,13023815693936053395461),(1488,9445881515601101832366),(1489,1080987620459790493),(1490,279256165802835988),(1491,1531274456545533977),(1492,12987016787981905764384),(1493,7969952819276588228761),(1494,5192928280801425499380663983726754),(1495,1153061708313059487),(1496,77379554490089513927573649),(1497,1950076232515354632),(1498,12987016787982039646225),(1499,8301958157964865118341),(1500,702645110458195989),(1501,77077212197062438848536726),(1502,314470925711982435748956061728),(1503,8412616117598292582454),(1504,175933739221024),(1505,99136086501361510953328648),(1506,99136086609449551411879943),(1507,1387155418031357977),(1508,1148557009375469775),(1509,12544240880419003080729),(1510,12101573076292473528387),(1511,140203706269759),(1512,851275997957562420),(1513,1008892084880678937),(1514,16913318009),(1515,99136086627470547662479430),(1516,1261083214357930004),(1517,1531279404348022804),(1518,71636566447463096423882820),(1519,10920981453922841731110),(1520,154484940767252),(1521,154487558414356),(1522,18777394174305893411925937044559413268),(1523,9408924968811555397777),(1524,154485544845344),(1525,29319845686869884097691656),(1526,1265562078530797588),(1527,1153061707843297487),(1528,1148545463832207567),(1529,1878056575655550996),(1530,1148536114761744543),(1531,3394583733124747935764),(1532,905298849701363728),(1533,9408974511706595901630),(1534,2629913),(1535,2213825479221123923988),(1536,2287612455515962130452),(1537,7047039075114281074713),(1538,1148548761762848927),(1539,10330415389651463372805),(1540,89464237222577360865640456),(1541,62870636653085369849487502),(1542,1148522919883980959),(1543,3136216737647471829014),(1544,549710667369338228842600538132),(1546,8523409190181364228249),(1547,716158662482231443),(1548,959367336615452819),(1549,279803768724151286813908172808),(1550,39881383643390443131807643919503704200),(1551,623988277066311086771828523061),(1552,104465954168995),(1553,29319845709414272392757277),(1554,111225344864159682556985361),(1555,186926976696405),(1556,1445711009280237588),(1557,1441184868859060241),(1558,1148519072331456665),(1559,633902378027517763355500060834),(1560,1819524075560099884),(1561,462799306878925532512718438117670727499780),(1562,9445818464106941358256),(1563,113260906135695),(1564,279796513545776008663348224020),(1565,89464347903039054343880729),(1566,89464679944432381115809817),(1567,62870599741582824055120008),(1568,1950111969126514713),(1569,42373604926609097886983108837594243124),(1570,1013430327178879174),(1571,972895730301067411),(1572,968374535333118072),(1573,4464580493529298952223),(1574,109413756493959),(1575,9335137996365679403184),(1576,549700692145365843807275499662),(1577,314470321470415540720478142508),(1578,7969822193993922060423),(1579,77380587521266241387438240),(1580,6789226072425796722838),(1581,10330613560679451492371),(1582,2213857015963857444884),(1583,77380144799408473029337248),(1584,9408812373322172194969),(1585,633902378470253114878900584605),(1586,1441185968840499225),(1587,7969822190145161576581),(1588,42041723999407240355317562715971682449),(1589,1139542661952815261),(1590,8707854109071897624645),(1591,12986944728738600443921),(1592,846777894210412596),(1593,1035937873579024425),(1594,68010010282024888819695752),(1595,314466089897955954946157699104),(1596,65288783485255803959713928),(1597,569517707998534876020811677844),(1598,1080989263015518249),(1599,828762946817564807),(1600,1040432681274491015),(1601,9372026932528314458153),(1602,1148541614534877382),(1604,279255616047022100),(1605,15348073915430404825105),(1606,131951059410985),(1607,9408668240540165488790),(1608,126454307168284),(1609,3300910480223486312211331095030585101226680356),(1610,1842030525804879918),(1612,1080973869852729385),(1613,9445881501853313941663),(1614,1135032463845400645),(1615,125355601207437),(1616,1148518520964980788),(1617,77380144799411771899838671),(1618,123314344747336099095494722),(1619,900819991636017215),(1620,77380661330763833635692744),(1621,1135032463845695593),(1622,85771570913305),(1623,1148550411634270377),(1624,1657456611449176112),(1625,12987016787981905764377),(1626,7047444454062500708488),(1627,4624934140076169104380334099824692),(1628,1531274456545337369),(1629,1445708812404367385),(1630,102762421323924269040902169),(1631,99136086640987943144554504),(1632,240188176051521727687804821529),(1633,27808430103891370167140360),(1634,118210788769887),(1635,14647012062339038109700),(1636,123314603042287727034376258),(1637,12986944727088862855199),(1638,9408771827179080376470),(1639,8783075671440416604968886089228296),(1640,6510967953698156456450646360850464),(1641,1441214007192395808),(1642,1148550411634647175),(1643,1153061707843379407),(1644,10367579136662780321809),(1645,968361341596360756),(1646,1148550411634647206),(1647,1387164214124249093),(1648,4685743240939995136020),(1649,9445818460806795624557),(1650,9445746394416463192209),(1651,1441221702968401945),(1652,89464348038143194538647559),(1653,1148550411701772454),(1654,125351909728297),(1655,1531277205727518788),(1656,12987079838376621940768),(1657,1153061706769350815),(1658,10330559504839942021139),(1659,596749969941091719748711989381),(1660,7933059331129169125523),(1661,27808430045344575414018068),(1662,1040449725718405270),(1663,855784546394038422),(1664,61964864567030738534408327),(1665,17046634551),(1666,968384434158952568),(1667,206716306792489),(1668,9335137992517186986129),(1669,1148550411634417830),(1670,139648446701596),(1671,17047404665),(1672,14362542104),(1673,1148536666665377993),(1674,1004420928095117432),(1675,15436079224),(1676,2454434027395512070339127830323204),(1677,207261968760864),(1678,544992733543399456),(1679,1148557009174143198),(1680,9371959419221404950654),(1681,262471399174598936929398964252),(1682,6383334645262242160775),(1683,983009019136208714960300400665),(1684,4464580457792821952520),(1685,10330505466592283009046),(1686,968361341193584760),(1687,1819512527466668073),(1688,1044962119425319062),(1689,591788537418144567137638875270),(1690,1153061707239055519),(1691,9408979020803646873759),(1692,999917328065290399),(1693,1040453574210543817),(1694,8892402627247341117606),(1695,14362787961),(1697,1148557009375576286),(1698,117108525670452),(1699,1153061708514517214),(1700,1148557009375445182),(1701,1135025315879510148),(1702,126454038732824),(1703,99136381775375726545518600),(1704,10330559509787811454981),(1705,43525757233651234675826708),(1706,42540427911502140862199011841653604392),(1707,1153061706769293471),(1708,1135029716073299998),(1709,389329884951174371177438968872876080513038),(1710,9445746392766927315089),(1711,972895730301067399),(1712,972895730502393991),(1714,1148556456263868446),(1715,3726521559055132393513),(1716,1071984270166909129),(1717,1148550411634532553),(1718,9445881505702342918306),(1719,8892402627796626940069),(1720,1139532215585316984),(1721,77380661380308376600780976),(1722,1040453574143418569),(1723,391225323583352351512965881876),(1724,1085487370991116408),(1725,15436021847),(1726,1148557008704381135),(1727,122408425186410819356295234),(1728,8228216240753963761694),(1729,1148536114828992671),(1730,13577871053491706396720),(1731,122060220317767),(1732,262463237929012188375112933380),(1733,29319919473846178935898120),(1735,72846082454832482526281868),(1736,11807303344999421419545),(1737,2292179711696774801765023678332960),(1738,70125667467949770584162437),(1739,8523395679382079217814),(1740,67103352950414751847989380),(1741,8560262142083443769477),(1742,574473094970082798742581878982),(1743,1080995317645164735),(1744,9445881515601102094542),(1745,8191327264457543311495),(1746,66498484090639526938181777),(1747,62870636662092569238446220),(1748,72845455265533977341075596),(1749,1040432130981879958),(1750,53198639737299335484866695),(1751,42041723942457465297727444645611544721),(1752,871608923411475773052359835680),(1753,126458065264724),(1754,1441184869127495697),(1755,12986944721041146249247),(1756,819735405523927161),(1757,1148538315999994054),(1758,1148550411634417862),(1759,981886983952621719),(1760,4464580493526949871636),(1761,716158662482223156),(1762,1139528367697477686),(1763,122113314206249756928679968),(1764,1134990674685763605),(1765,1148550411634614491),(1766,4464621025928227135520),(1767,8191322753158112985223),(1768,65288783381669163299807284),(1769,972895730301067417),(1770,7933059319581075726472),(1771,14647012049144898576388),(1772,14093884491596093440062),(1773,7969822190145161560199),(1774,1585320400987488287),(1775,55616491367525793297211525),(1776,9445818464107209556049),(1777,99136086640974748669124625),(1778,631425893485956101556803969174),(1779,12544240884268099248148),(1780,65289927296000907242143879),(1781,1531276106215890964),(1782,27808430103891370167156756),(1783,10330415389101976133654),(1784,1261061223655587860),(1785,1441182120549810207),(1788,77380144799411771899830473),(1789,8117540287063193264261),(1790,544997683828957251),(1791,968358592548855860),(1792,1135039060915462249),(1793,1148541614467506329),(1794,824254949345116212),(1795,855784545856962612),(1796,1148550411231813822),(1797,169330495365149),(1798,66525352976425),(1799,16912252980),(1800,8264825944947502260245),(1801,16913186937),(1802,9445872506202152755387),(1803,7969961814377993674887),(1804,10603913246),(1805,5829855721168379822101),(1806,118761685901462),(1807,9408979015306290380975),(1808,1441185968370737169),(1809,1153061707239088283),(1810,17047715961),(1811,534855082711522775972787028022),(1812,1441205210763886623),(1813,1040453574142976135),(1814,1148541614534877319),(1815,5608481308422950846488),(1816,8191345248066774179987),(1817,1261048029516054545),(1818,13134536690777708732457),(1819,8855121764102300934165),(1820,169328347684884),(1821,544758907139044796178082349176),(1822,999917328668999815),(1823,1335423),(1824,279807698175895001061283725344),(1825,841864514611965013709382451285),(1826,139650191573113),(1827,55617007907890002828402740),(1828,77380661308244735987212496),(1829,1040435979809529908),(1830,17047142521),(1831,1261023840260243476),(1832,1139534415481462938),(1833,1261048029516038161),(1834,1148536116775346377),(1835,68008866462291280396353588),(1836,13577312605488242302993),(1837,13577312605488242360361),(1838,62871706577752443885592712),(1839,72845344589573134576918664),(1840,1049465172316979241),(1841,1441205211233746973),(1842,69521425955105635424600198),(1843,1013431426018943123),(1844,824251650810110004),(1845,1040449724912951449),(1846,1080950232232017972),(1847,279807698175895012607363776544),(1848,7895895596213285339188),(1849,544992733073539092),(1850,8486204919017993052181),(1851,36572699452641923228180500),(1852,5313202787312552607806),(1853,1148518521434792086),(1854,1966243),(1855,139654083846256),(1856,633902377990588218918304964754),(1857,1441214007192264721),(1858,76473450434699700238286993),(1859,66498483964537087903039633),(1860,15436021815),(1861,1148544913472209071),(1862,3579091735397427044381),(1863,86871083065377),(1864,977398225181523992),(1865,206716307120201),(1866,981897982155882520),(1867,62871558931734012827369605),(1868,42540427899124553931712959405897261206),(1869,9445881514498435940514),(1870,29319845686869884097708052),(1871,12986944728737324982289),(1872,4543789653634645879776375574003857),(1873,122406174453910658544091140),(1874,5172640919135090053105432059650231),(1875,1148544913673740489),(1876,131957436235919),(1877,1753270),(1878,4464440851152645595156),(1879,279252316035719188),(1880,9408852905718818726041),(1881,1148541614467629206),(1882,77380144799411770892746909),(1883,14905446626656480796713),(1884,61146779990769587196180854342714753090),(1885,1441185969176043549),(1886,4464580457792821968916),(1887,72846082459332233862955144),(1888,101167352012950),(1889,1261030437329993745),(1890,999917878961758355),(1891,2072663),(1892,1153061708514517182),(1893,557140118928181498678174949518),(1894,9445872508950931800237),(1895,1013429776952729733),(1896,1157564208629399648),(1897,1153060607592603709),(1898,122113314269304002955354144),(1899,1260136399559269751729759626670037723579990020),(1900,139648178266136),(1901,983124),(1902,631419242253896213419093295156),(1903,1585320401457225760),(1904,169880721203220),(1905,828762948294140054),(1906,707149264137011320),(1907,1012719580079057849254460727304),(1908,1441205211233648665),(1909,3136225748696426610713),(1910,178283314408939000453610389508),(1911,12214796391),(1912,12986944723789791436832),(1913,1008926177124515936),(1914,139649252007976),(1915,1148544913472348350),(1916,9335047910074916995096),(1917,126458870571104),(1918,999917878961954963),(1919,77380587593332633129058480),(1920,17047535737),(1921,954848886466486293),(1922,4462664967283202742408972254486662),(1923,981897982156128310),(1924,126453636186244),(1925,126456051998774),(1926,2150175606465360032561456914800686),(1927,117657945710616),(1928,9298244504369499873486),(1929,1035947774888738918),(1930,3726512548007251353632),(1931,117659958976566),(1932,968375087236694169),(1933,64382863906313925882445969),(1934,122060220710935),(1935,12101532538946816909380),(1936,1040457422434017446),(1937,981897982156013608),(1938,1441214007326769197),(1939,29318738738110273448755220),(1940,107598235323379624643567657),(1941,4685743239839074213908),(1942,65289927187904618030112904),(1943,68010268698602296885616785),(1944,544992733677617184),(1945,314470926191611300160465256473),(1946,15385039467770274029609),(1947,14906356378520221237268),(1948,1143994578694602873),(1949,6715299436706505596949),(1950,4381493223491685054086858595696774),(1951,1153061707440382111),(1952,633897843965326331746319007945),(1953,89464975092337560468619289),(1954,1035941177416278183),(1956,1072087508048020365558646218760),(1958,1878047777884643353),(1959,76473450434700800018342033),(1960,77078356066364783855329440),(1961,17614238560735380151424580822902341649),(1962,10330559527381406785553),(1963,1441214007326769193),(1964,15369306152),(1965,314468810091802611547632033836),(1966,1000352270494106862064731783193),(1967,117658348363806),(1969,479138676391014217953052519052876662013984),(1970,1148536115768320150),(1971,10921224654903010828329),(1972,66497856775238581174181940),(1973,59243416400319521383055493),(1974,435579043897361968613270922093486078681105),(1975,1819512527668027438),(1976,64986551926765506207555719),(1977,76473450434700800018800841),(1978,15033172055),(1979,549710364621833916565937135761),(1980,1148544913472086175),(1981,725163654659670032),(1982,633902378470253114877692625053),(1983,1531279404347588613),(1984,684626310412361752),(1985,1441184868859109393),(1986,4464621025928092917785),(1987,52896740328292604724740232),(1988,626464157218677831915835392145),(1989,2150158270771006118244576347389983),(1990,8264848494286016135264),(1991,11806425146920106450973),(1992,711654505246326809),(1993,2150158270771006118244577152696351),(1994,860288145685758111),(1995,4685720721840937345044),(1997,6715263423305535332406),(1998,981897982155915292),(1999,7637744768020833730696),(2000,17047396478),(2001,999917328065290387),(2002,1148557009375445055),(2003,175934679687200),(2004,169331569106989),(2005,13577880060690558427153),(2006,62870046294216368882516103),(2007,9371648620262064889941),(2008,119998431797099967476572166),(2009,207264116547604),(2010,99135754514013029111234565),(2011,65289410570969868984828037),(2012,9408668240539762811033),(2013,77077839584549018143350918),(2015,900799098364567561),(2016,4503148070659668846165739286274198),(2017,93098061459254595310223364),(2019,100065759666200),(2020,68010047175525681025196180),(2021,824246153117728888),(2022,702645112807268373),(2023,983092),(2024,1441221702901375008),(2025,5172482445883365803653988177166472),(2026,544997681345667104),(2027,122113314206249756794478624),(2028,508960090515554321),(2029,10330415394599735599109),(2031,47153715315651484041027606),(2032,139651399491656),(2033,1144000075715584033),(2034,1491031),(2036,4464580474287375491097),(2037,3023169),(2038,7647018130937722546051923788955673),(2039,1531270603892400133),(2040,9335128966624020021405),(2041,1040432681274515591),(2042,1000292125659808751778978447392),(2043,8855337975369738035254),(2045,4464440851152444268564),(2046,1441214009675595793),(2047,631421964071222995437049077910),(2048,5866771765802279403640),(2051,139653009899607),(2052,126458870366295),(2053,7342632904284024488068),(2054,187472437223453),(2055,139653010104416),(2057,17046634599),(2058,1387199400644091929),(2060,995412629462950021),(2061,12987016787981905371153),(2062,85771571437601),(2064,1148557009174143191),(2065,12214853752),(2066,1148541614467653830),(2068,77380144848956864352297136),(2069,1013430327178879126),(2071,3726625148993857298452),(2072,229253879078941),(2073,6936696433976968110220),(2074,995397782834733202),(2076,77380144830927622167199917),(2077,972895730300821651),(2078,1139528367697231896),(2079,101167351906367),(2080,62870636594532526574338181),(2081,1008893187614048289),(2082,72845344585069535083765900),(2084,2064598),(2088,1876182),(2090,8855477612801944600708),(2091,139102583947384),(2093,549711271869839665271319838870),(2094,139653412757606),(2095,68010194893611054184792209),(2096,574473095154568256077478568134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcde7ac87211395 0x1fa12ec51b04b9 0x21543d28f1f130e 0x141608980c30f1a) (w 0x19fc6778bf3023e 0x1d7a2b0c6bd15f2 0x1dec81081df1fe2 0x1142b046bd8b8e)) (q (w 0x158633f851b08fe 0x1584378c12519bd 0x175435e89bf197e 0x25e44e286bb139a) (w 0x232c3d08b81136a 0x2324445884d1182 0x19fc41b89bb0eb2 0x3d644e0803f1372))) (q (q (w 0x1412390c743139e 0x32fc2d2847f008a 0x191a282c51b19de 0x1d6446088910e42) (w 0x26e433f88371702 0x272c7ac89c1007e 0x326c62589568cff 0xf1456f83e11366)) (q (w 0xfc4e580c712f2 0x19fc4e487791eb2 0x285c36684da8e43 0x2e440e8875f0ee6) (w 0x3c8c2dd86030b36 0x1de42b18721167e 0x27344e5867f1392 0x3552390c9cb1dea)))) (q (q (q (w 0x2434131857916a2 0x3d6406389ca91cb 0x24362ea89cc818f 0x27343bf8b5911c9) (w 0x272c3ac88c1121a 0x270441b8b811376 0x26fc33f89c91eb2 0x279c01f80c70e42)) (q (w 0x278c4e189bc807f 0x40c4486467f9396 0x230401f89350e43 0x272c41b89bb0eb2) (w 0x2f6a063c67f018e 0x268c7a0467f8232 0x23962bb85f90ef6 0x272c3ac87211181))) (q (q (w 0xfc49a80c7066e 0x10aa01fc8371376 0x1a3c57040c78b66 0x10ae2e18b3c866f) (w 0x2752390c5ff1761 0xe4475548378be2 0x10c0278d4e921b 0x255e0b88fe4926b)) (q (w 0x10d43368a2110d5 0x21c51649799bce 0xd84074803f0126 0x255c53649a3869e) (w 0xef41ce495782e6 0x26ce2bb8f2e877b 0x26d634d85411add 0x1e6238fc66d0e3d))))) (q (q (q (q (w 0x7e242847f003e 0x24a23ccc7371255 0xf244a849b99db2 0x197c7dd86608793) (w 0x26f63a489f49377 0x2b1a3a6c5790e99 0x147c3d449bf9dc2 0x50e04e81428f53)) (q (w 0x13e036804f0901 0x1d624e0c0d11f0d 0x343a4e1ca390d06 0x29b4429877f055a) (w 0x367427e830c855b 0x1ce410d8b1d18ae 0x14f42c1869b055a 0x29b439b88530efe))) (q (q (w 0x1cdc53188c11386 0x343c536421b94da 0xe8404b899a855b 0x229c1d582ab077a) (w 0x1d7c1c18b9504ea 0xc362e38991126e 0x2cfc36683b51ad9 0x40c44a08adf061a)) (q (w 0x86c59b877f1322 0x1ce4526890d13ee 0x86e2ea82ad0e6e 0x1262156c5e118dd) (w 0xb8401f430d8a4e 0xed665a830085c3 0x38121decdd111fd 0x5dc516449982f2)))) (q (q (q (w 0x12e4545452782da 0x229e7778a968b07 0x28024c8c5d50f05 0x22bc7ec859f0b4a) (w 0x18946a149c593b2 0x6d401788aa9393 0x1d244fc49cb9bb6 0x22e045803e939b)) (q (w 0xfa364c6c90e61 0x3e9c61a42dd85ba 0x11d401f47718ee2 0x5e41d48c8e939f) (w 0x336c7b88a2c93b3 0x278e0b98ddf026a 0x108c1f68359100d 0x279e7e88c95083a))) (q (q (w 0x8ac11380cd2001 0x288639b8a629403 0x9444b18f3f14c1 0x1a2454b4ae18472) (w 0xaac5e84b118ce6 0xaae1d38c21073a 0x2c764908ca112d1 0x3284597c74512e1)) (q (w 0x360c7874b3d963a 0x33415e4b819252 0x1834499822b05de 0xe947878bb18812) (w 0x2fce49484091216 0xe9c5f981851e1d 0x236c2ef89291702 0x9041298b3d16fe)))))) (q (q (q (q (q (w 0x1d144944b3d845e 0x2dc81986529703 0x2482329c2f307b6 0x5e463a4b819702) (w 0x250c21c894117e7 0x2fcc4b14c138752 0x304c11989650872 0x8bc177828b1c8e)) (q (w 0x258a21cc09d0752 0x8cc58e8bf38ea2 0x2cf4650843913b2 0x16f258ecb811216) (w 0x30dc75f4ae995d2 0x22ac46684b506ea 0x5ac58e8ae9013a 0x2d5c4ec8c8f073a))) (q (q (w 0x328459e890b0872 0x10e65c08e690752 0x5e41cd82ab0b79 0x25c0e981ab1fa6) (w 0xea411781390522 0x234411e895c83a7 0x381c59485bc8557 0x2ba42bc824895d3)) (q (w 0x381c09581af1652 0x8bc0e982ab02d6 0x74e73483a91942 0x74c123823311bd) (w 0x2e04650890b0872 0x92670c896283a7 0x29a415e80611d62 0x922155cca11c0a)))) (q (q (q (w 0x8cc4b282ab02f2 0x74c5c08ca1167a 0xef61de8a2c8557 0x5e4532874514d9) (w 0x5e442944399702 0x10e65c084391af6 0x4d44a18eb10b79 0xaf402a80610356)) (q (w 0xaac21c8e0514d2 0x2cf45c083a903a6 0x34402c4061845e 0x1804204822b1c0e) (w 0xe44656892f05f6 0x90c11c8761045e 0x2cbc4b4405980c2 0x1d1c57041d385ea))) (q (q (w 0x162155c76b0bf2 0x74e030823903a6 0xac455f812f12b9 0x3b041d08c8f1652) (w 0x74c1d38e0715ee 0x166030823900b2 0x2ec40e9c98b14f9 0x25942048e7b1c0e)) (q (w 0x1644a1899311e6 0x8e4128824d045e 0x298202cc0610486 0xbd64b281852012) (w 0x23fa17dcb631471 0x412221cc8f10e8e 0xbd4574c1850222 0x184128823900b2))))) (q (q (q (q (w 0x2cbe5f98968963b 0x1ddc317834b067d 0x2f441ea8e81090e 0x26cc17b81f515a2) (w 0x2c409f85f91ed2 0x17e43808074867f 0xde401543d592aa 0x7cc3bb8ac10696)) (q (w 0x3b3c70483d517a2 0x2d5c19f85b515f6 0x257409f80b10ca6 0x2cbc2fc817f030e) (w 0xbd458e832512aa 0x184128823900b2 0x1d444a042f5845e 0xbd44a3892f030a))) (q (q (w 0x18411c824300b2 0x344412185bc80b3 0x2ba411c824880c3 0x18b471142f59a22) (w 0x32dc0f983010c46 0x2f4455f89cb006a 0x4d44ef88ab1c8e 0x39f417a83a91fe6)) (q (w 0xd602c873f045e 0x7cc6df82f31d35 0x277c7238bd1193e 0x19441d482f1026a) (w 0x17c33242f58e7e 0x1df417a818b00ba 0x8bc01a86f31b96 0x18d201acae900b2)))) (q (q (q (w 0x11b43b687691746 0x402c047865d0b12 0x4fc73681350516 0x39f45948b570e82) (w 0xd41d38e4b195e 0xd602c873f045e 0x2d5c5e88ac3071d 0x1dda02ec399080e)) (q (w 0x7dc73386fd0bfa 0xc947c08906811f 0x17cc2fe801712f6 0x23c5e886ff0eee) (w 0x3fc0b5810300ba 0x1641178035002a 0x8cc483403595d2 0x3e44482405d8486))) (q (q (w 0x8cc2de405d80ba 0xd65748249006a 0x23e7b48ef715f5 0x23e0478e8b17a1) (w 0xd40bc823912d9 0x194c5ab808e81ff 0x25544ae8325027e 0x61c02e80ff120e)) (q (w 0xd40bc85f902fe 0xd602c822f15d2 0x2dfc4b282391239 0x3fe0bc8185011f) (w 0xd407f825103a5 0x40e01a80ff1a22 0x7cc5fd84012069 0x32dc4218c9f0c22))))))) (q (q (q (q (q (q (w 0x3b745e887411c8e 0x5ac2ea813513be 0x40c65083a905e2 0x16439f8651045e) (w 0x62081c03501fe 0x24ba0c5c8cd0496 0x250a17ac24b0482 0xcfe17a89c70466)) (q (w 0x1d841c8818d1942 0x24721eac103006a 0xf54236c5df17a6 0x25f201ac0350206) (w 0x17423681110486 0x3a9c1bb893c8207 0x253463e836100c2 0x12240818905129e))) (q (q (w 0x39ec14e846d0c02 0x2c5c01f873f00ba 0x2bea02ec059006a 0x22ac05e81fd199a) (w 0x3f045e88e6d038e 0x18041398489044e 0x10240c08dab1cf6 0x258c753895e80c3)) (q (w 0x17044b0874710be 0x257205ec9710b3a 0x2dc1808f69039a 0x2f4405e81f703fa) (w 0x255415c82b71cda 0x1cfc4b8815312ce 0x258c32c895e817b 0x243a3885f089e)))) (q (q (q (w 0x17142e0903512c2 0x25540f981fd0b3a 0x1cfc4b8815312ce 0xaac5e880b7071a) (w 0xe94200840716ae 0xc9458b80bd0742 0xd4030897112aa 0x2602c8239045e)) (q (w 0xdcc75986ad0e49 0x17e44678d6b1d6a 0x1df46e586f312aa 0xc944b880091ebe) (w 0xd40308b170472 0x1744b6822f00b2 0x1d1c4cf891a8013 0x236c3078c431df2))) (q (q (w 0x24a448e8e2f04a6 0x186047822f03b6 0x1d1c5fd860d05f5 0x13647b58a4f012a) (w 0x3da414a8f1b0b9e 0x3bcc56b88cd027e 0x29f4539860f016e 0x184126825111e6)) (q (w 0x1574139883517a2 0x10240c08dab1cf6 0x8bc02e8009011e 0xd458b803f0e7e) (w 0x8f44e3400980b2 0x13546058e8f11e6 0x210c2cb8c370ba2 0x391c52b8b351586))))) (q (q (q (q (w 0xcfc2ea81350e82 0x2c5c3b0822f0722 0xbc47028ca1031a 0xbcc1d4839f14d2) (w 0x194401a800913ca 0x335c733405d80b2 0x2b0c2da862d03b2 0x4d47238a57035e)) (q (w 0x38141d48ca1162e 0x19444f282f305e2 0x16f4119824880c3 0x32840d780bd8af2) (w 0x2402e80610752 0x40e1178059006a 0x4ac00c823312b9 0x18408181538272))) (q (q (w 0x32841d48ff300ba 0x8bc02c80350012 0x91c04888de8013 0x237201ac92f12ba) (w 0x8cc11e80190122 0x376c0da816b006a 0xe8201ac22f035e 0x4f40a9814718aa)) (q (w 0xea411780bd006a 0xd40b88c7e806b 0x415c55940598752 0x6ac09e885300bb) (w 0x8bc64087d900b2 0x16601a81710752 0x15e451687471ce1 0x6ac0d981390256)))) (q (q (q (w 0x2752030c1710752 0xcc25d8e710e8e 0x4ac0d184af096a 0x63448583910272) (w 0x1742bc8d0e817b 0x2f47e485790afe 0x8bc01a805900c2 0x343a01ac3a90012)) (q (w 0x3f242bc80598012 0x17601a81350752 0x31fc5168abf18b1 0x5c472b8c1700ba) (w 0x4d40c6890b0752 0xb3c14c405d806a 0xe8439f8e47081e 0x242c1d48e05073e))) (q (q (w 0xd40048061831a 0x8f41de40bd80ba 0x266a081c22f12e2 0x8f47af413d8e8e) (w 0x40c09e80910872 0x5e40ba816b0342 0x17602e83a9017a 0x1740d5817900b1)) (q (w 0xea401a8135045e 0x2f43a68ab4817b 0xd409a805d036a 0xd61d48009045e) (w 0xd40048241200d 0x5e4536817112e2 0x2334120895c80bb 0x40e7479042817b)))))) (q (q (q (q (q (w 0x1740048241201d 0x5c402e8f5f006a 0x91c4a1405d82f2 0x3814723901d11e6) (w 0x4e40d58091005e 0x63448583a9045e 0x29f2017c05d006a 0x4f60048a810e86)) (q (w 0x32046484147806a 0x62c4a781350752 0x17401a81350256 0x253a095c24b005e) (w 0x51c12580091a1a 0x23fc4f18ea082a7 0x41479c416b92e2 0x6ac0428e05073e))) (q (q (w 0x305c46841058752 0x5ac082810318fe 0x4ac0d581530e82 0x24117814704a6) (w 0xbc02e80350752 0x4d403081aa805f 0x7fc11982411286 0xea401a805d005e)) (q (w 0x3b62017c009045e 0x8e401780358012 0x174004898c80bb 0x31c410c81f280bb) (w 0x1547d640618162 0x2afc8058d3880ab 0x336c760839f1f2a 0x17402c81850bf6)))) (q (q (q (w 0x1762ea897c80b3 0x2402e8251201d 0x944494405980b2 0x416017805914fa) (w 0x14e429f8ba30a8d 0x2c40158d8f0a5a 0xce47e580d1027e 0x182015c405073a)) (q (w 0x269c5e88fcb027e 0x8e4494402b8056 0x414015806192e2 0xae0178059045e) (w 0x41602c802f1251 0xac082824d11fd 0x370c516402b80b2 0xe7c4d38f95157e))) (q (q (w 0x4ac6408d168257 0x41411c8971156a 0xae00480590056 0x1664a782431251) (w 0xac082c2431a19 0x24082412b8012 0x240958ed8820b 0xbc0158059005e)) (q (w 0xbc08280588057 0xd60178059006a 0x41601780091371 0x15a2095ce3f135d) (w 0x7d20a3c5fb0aee 0x36409f8933016e 0x6142da81cb0976 0x3da206cc5fb19b6))))) (q (q (q (q (w 0x49c06680a715f6 0xdcc1ed8b8501e6 0x17ec49980b70a86 0x23fa053c185028e) (w 0x29c09fc9030e86 0xbc004822f0256 0x93401a802b074e 0xf6c7b440a7820a)) (q (w 0x28b20a3ca0102be 0x36a45e88f6900aa 0x154c0a381590172 0x1562a183a5141a) (w 0x49c10e855303f1 0x2f4405b8373170a 0x49e2a184051f2a 0x49c7b48fcb00a9))) (q (q (w 0x363c05c815880ab 0x150c5e8847901a2 0x3f2c3878cf6828f 0x154c0ac8a0d01a6) (w 0x7da0a9c5430b8a 0x54c02a81c7025e 0x15647f8127028e 0x49e11483990449)) (q (w 0x10147ca80c10061 0x8bc6878054825f 0x41412680350012 0x156004812b014e) (w 0x85c10f8cff01dd 0x2e44bd812f0062 0x39f431b8b01170e 0x8bc2e087211a8a)))) (q (q (q (w 0x242ea8781006a 0x334093403180aa 0x2e1c45581cb0bea 0x1c8401885390a8e) (w 0x17046a28c191aba 0x1543c08035045e 0xc600485d50056 0x249409380cd01b1)) (q (w 0x1622053c1cb0bea 0x2e1c4eb85390eae 0x29e73e8ba3014e 0x34e42348f011565) (w 0x17fc29686390b12 0xd4017822f014e 0x175402a80090f02 0x12d2018c0310056))) (q (q (w 0x7c40758089012a 0x34c3908127038e 0x12ba044c53f0bfe 0x7d40e3821f1d2e) (w 0x18dc05c8d011cda 0x2c040448ba3170e 0xd411780310a7e 0xac02a87811cfa)) (q (w 0x2409f80090baa 0x94409e8105049a 0x8e44c6402b820a 0xbc0158061020a) (w 0x17544b940098012 0xbe3a289688057 0x10aa018ce0d1415 0x33246db40358efe)))))))) (q (q (q (q (q (q (q (w 0x9041e58c951646 0x2be439b89d280ab 0x17543ac88c10113 0x634502868908ee) (w 0x3cda053c9f5140e 0x2a7c652881b0212 0x169465f847f008a 0x1c6c38983310b3e)) (q (w 0x273c39440d98a36 0x377c45d8f71020e 0x98439c89f5075e 0x260407089f31c62) (w 0x11ac553410582e6 0x2140eb8f070682 0x22ec17c80d10172 0x4d47b48f8903fa))) (q (q (w 0x2604718810507be 0x4160b98b9104c2 0x2e5446280851969 0x98411081f903ea) (w 0x1e143af41278172 0x334074898103da 0x9847d684d70a76 0xf7a095c0850172)) (q (w 0x4ac0fd8f71075e 0x3a411181c91716 0x5cc1308085019a 0x49c05c85fb0c1a) (w 0x26045c8860b1e0e 0xf7c4e083ae824f 0x9846ef81610122 0x71c45d409182e6)))) (q (q (q (w 0x23147c481f50122 0x2e41308981024e 0x2465c8860b1e0e 0x34940e481eb0769) (w 0x2440828b1b0456 0x9844c081371b8a 0x49e066808502de 0x270461f80b9159d)) (q (w 0x373c0828977046a 0x2141308b910122 0x26040938f89019a 0x49c78b8a04824f) (w 0x4ae39c8dc4824f 0x4cc05889c11f11 0x38c408288bb013a 0x2604093812b0122))) (q (q (w 0x12c45b6409184c2 0x173c2dd8f06820b 0x22ac3bc8f38824f 0x227c2f58acc8257) (w 0x266c3a287431e26 0x22ac09587491176 0x1d1c25784bb096a 0x48c7ce864b169a)) (q (w 0x15ec44089cf086a 0x12ec25a8747116e 0x21fc13e8685095e 0x1d24713412b807e) (w 0x1d1c45b812b025f 0x22342ba812e8257 0x4ae3a388b70256 0x3c22097c77d1c91))))) (q (q (q (q (w 0x4d62ac88ab12b2 0x226409a82711e71 0x269a09ac9a71216 0x187a09ac135091e) (w 0x1ce444c413d88f6 0x51e7d98758827f 0x22ac5168d6b0ec5 0x12bc25d813f1522)) (q (w 0x54e44c8135096a 0x26720acc6a7007d 0x12bc25a8acb02a6 0x36620a9c1350976) (w 0x12ec09f8a910c1a 0x4d425a84af1132 0x222c065895d1e72 0x1d6446588c90f9e))) (q (q (w 0x162c446842510f2 0x54c23b813f031a 0x1cdc43f416b8c26 0x54c0b5816f8d06) (w 0x1cdc44c416b9132 0x3a54095889882eb 0x12d425784bb02d6 0x3d92095c175026a)) (q (w 0x50c6dc418182e6 0x7c28e88d104c2 0x12ac2a881070226 0x257405e87091de2) (w 0x222c67780190302 0x232457c9031109a 0x1d0c44f87591182 0x5d443f84350256)))) (q (q (q (w 0x2a44216842510f2 0x5bc09f888d0afa 0x3a54309889902a6 0x12d425784bb02d6) (w 0x351c3b14019826a 0x12bc25d8a910bf2 0x1dfc09f8135096a 0x226400c88cd1156)) (q (w 0x7e21a8b588033 0x12ec4ea80191e71 0x6609a84b5095e 0x4d205ec53d0a49) (w 0x15ec5984015802a 0x3e613080f88257 0x340209ac2611bbd 0x1df4160413f84ae))) (q (q (w 0x5ae0bd8c168287 0x16da0a0c14106b5 0x182469d416f8b8a 0x5ee2bb829682eb) (w 0x233a0c5c3e110b1 0x1ad41d841a18efa 0x6d62bd87028347 0x37ca0e5c67506a5)) (q (w 0xb436241cd8472 0x7ae341885e83af 0x114a0f6c57b0b0d 0x1de461741f18a42) (w 0x35e06b870483e7 0x18fa0fac2511e4d 0x4747f741fb8d1a 0x1ee1af807a823b)))))) (q (q (q (q (q (w 0x85e1c88b71191d 0xfa10cc36f007d 0xa3401f421f86e2 0x896145803e8443) (w 0xfa114c6a3007d 0x1a9401f42358d32 0x9c634e803e8493 0xfa139c69f007d)) (q (w 0xb4c01f428b86ea 0xa561b5803e851b 0xfa14bc369007d 0x28401f409d813a) (w 0x28e051803e8143 0xfa04bc097007d 0x21c01f40938126 0xa46148803e810f))) (q (q (w 0xfa14cc3ab007d 0xabc01f42ab874e 0xad615a803e855f 0xfa159c2b3007d) (w 0xa4c01f428f851e 0x26e04d803e8527 0xfa158c2b1007d 0xb5c01f42c1875a)) (q (w 0xb4e16f803e859f 0xaea01fc2db007d 0xafc15e42bb857e 0xb5e15f8378857b) (w 0xeca16dc2bf0d55 0xafc1d742df857e 0x226400c85d4857f 0xbc60a787e08033)))) (q (q (q (w 0x1d8a17dc2b30cc1 0xc9621688ab1b7a 0x125215dc3410575 0x9c4675433980da) (w 0x94468e433f8566 0x2abc68d8e928683 0x337471243539566 0x621adccab0cee)) (q (w 0xda614c8097158a 0x2f521adc35b1c01 0xdae1ad90491e42 0xb7614c80a305b9) (w 0x412469e86f31c49 0xd6c1b58a350cd6 0xdae57f904886b7 0x15ba1b7c2991e31))) (q (q (w 0x1f9c7e143719a96 0x2be408e8fb486e7 0xdd6464884d1182 0x2cc10c809301e5) (w 0xb14159835a8167 0x23040cc84230eb2 0x204c59b87cd1052 0x90c3a28e391532)) (q (w 0x66a121c117079a 0x3b9a162ce7b0812 0x33021bbc3ef17d2 0x16940f184c7099a) (w 0xc1c2114379878a 0x2b1c1eb8329100a 0x20c44d38aa1037e 0x78c00e87950f42))))) (q (q (q (q (w 0xf143ee81e101f6 0x664020894f0b4e 0x6342458fcd0326 0xee420e41bf8f9e) (w 0x143e98831038a 0x78407d81e3003a 0x253c2d383c50fba 0x3f340c981990082)) (q (w 0x6fc3e7818d0916 0x2b406e8418800b 0x1062056c01d078a 0x8041bc80ad060e) (w 0x3ec3c487ab000a 0x169c0f181e1003a 0x3f340cc81930082 0x1f3c3ee848b129e))) (q (q (w 0x161e2818d1062 0x7141dc8cbb0839 0x139c26388030fa6 0x169c30d86210b26) (w 0xc1c02081dc815b 0x108c0cc83b9065a 0x2e7c41887cf083a 0x169c08c80ad111e)) (q (w 0x2b65158aa101f6 0x76010801d15c9 0x188430f85e11949 0x5cc5a5856c81bb) (w 0x87c14a8300837f 0x1f4420b8384838b 0x20cc22e8db109de 0x1214022807f0f46)))) (q (q (q (w 0xd840fd40458a36 0x12e40b189b680ff 0x1b419a8a8682c7 0x1fc5ef82a30382) (w 0x22c43f9827d06c2 0x3e4a036c3cb078e 0x1a1c21a87270e12 0x31a44b88241110a)) (q (w 0x2e6203fcaa1134e 0x7763438c090672 0x167c036807f1559 0x253c08384350b3a) (w 0x9f450c88ff0246 0xa7c5028ab30d0e 0x1fcc0ee82a1152e 0x2a8408983c70796))) (q (q (w 0x1fa0fdc475024a 0x215455684e31ae2 0x253c083843500da 0x9f450c88ff0246) (w 0xa7c5028ab30d0e 0x1fcc0ee82a1152e 0x2a8408983c70796 0x238a036c475024a)) (q (w 0x21ac28d88930d82 0x1b4253854d09a6 0x211c343843503f6 0xf2c3f981dd0542) (w 0x4945508113078e 0x42442280c31142 0x144c269406d88ea 0x424422806d0946))))))) (q (q (q (q (q (q (w 0xa844238687086a 0xf1c1e587f303ba 0x11d40928aa10226 0x2a841e381dd009e) (w 0x4940898687086a 0x13e42387f308ea 0xe0c40888931c69 0x634136804f04fa)) (q (w 0x2d2c82d404f9e6a 0x12b42ac89a7148e 0x18347ff406d896e 0x38203fc25502e6) (w 0x374a070c8670c4a 0x5e40d88ee508ca 0x42614c80a30af6 0x6bc0d682bf0145))) (q (q (w 0x415c5a48ad283bb 0x7ee55985490afa 0x20da100cb771fad 0x53c3dc43078bee) (w 0x1bc4678892302aa 0x222c5c1873914b6 0x20c43e787e30f42 0x28ac55088d911ae)) (q (w 0xf2c1e38ab307f2 0x8fa196c8a5021e 0x332c600861f107e 0x1de47be423f841e) (w 0x8fc2878f928673 0x332c3e287df0c3e 0x8ec0c987cf111e 0xde60c68fde847f)))) (q (q (q (w 0x369a1c6c74714d5 0x1440774399852e 0x4a400c405181e6 0xac40c383a2874f) (w 0x15ac70e82e68757 0xeb61e58f2485cf 0x6cc0d78e17074d 0x366c00c41af82f2)) (q (w 0x1a5c1a284f916ca 0xe1a0d9c4630242 0x40646fd43878216 0x36ec2dc87ea874f) (w 0xaf21d7ce55074e 0x2384562839f080e 0x264051808d0032 0x3bea04cc1790362))) (q (q (w 0xacc1b743b19cd6 0xb9e0bc82e68767 0xfa1dac4d50ebd 0x14ec07643b9869e) (w 0xf5614582e0877b 0x374a1ebc28b0205 0x23840d943db964e 0xf7e27e8f448367)) (q (w 0x101e13e838b1c69 0x4e609c8291071d 0xda2029c053171d 0x35400c438f8566) (w 0x89c11581c70392 0x89e3428b9881ab 0x1982207c2b30741 0x21c6d64425846a))))) (q (q (q (q (w 0x10b615883a08857 0xed21eac09307a9 0x3bcc365872b03e6 0x264c6a386f30c06) (w 0x175453f43b597de 0x180c6a38efa8873 0x11d451d444f9316 0xed434a869b14e6)) (q (w 0x293c091874514ea 0x2732229c98b0e72 0x3bcc22989430672 0x158c4c98439089e) (w 0xed2227ca7f1316 0x119c50b43b584e2 0x114e30185bb1722 0x262c22783b51df5))) (q (q (w 0x4400a43b594fe 0x9d4167400b8016 0x56013897c8023 0x3bf222ec73d0cd5) (w 0xda400c8c4707be 0x69e0458097034e 0x621b4c1592051 0x4e0068013002e)) (q (w 0x28fa00bc5c30b66 0x17dc65143df8e8a 0x1cb45ee873288cb 0xabc37b82950cc6) (w 0x15e42b3429584e2 0x3852233c5f708d2 0x18c40068a1709ae 0x16fc3ec849116a2)))) (q (q (q (w 0x2fbc00b81df0af2 0x24c699400d8bf2 0x5245c4446b800e 0x2d4812446d96de) (w 0x35b223cc00b11ca 0x244c788447b9d9a 0x11fe2bc8501025e 0x3992242c6af12a1)) (q (w 0x62244c5f91c5a 0x4092245c93110d2 0x37e42e285b51042 0x2a22247c00b0bf2) (w 0x1b24730449585fa 0x128e29586f90e66 0x129e29b86cf0e61 0x371a257c60d0ff1))) (q (q (w 0x373440d85d3179e 0x9047788ccb0e12 0x22c04b8018896b 0xc6418f82e08977) (w 0x3e7c61b80e88633 0x86417082d3063a 0x3eac25a431d813a 0x134c32284ca898f)) (q (w 0x1c6475c83f507d6 0x1b6c6e388410e26 0x178c25a881b0ffe 0x222c45a858f0b4a) (w 0x37344188891109a 0x230446488c70926 0x1d6428d82411196 0x2a5451f896914a6)))))) (q (q (q (q (q (w 0x2cec257874514ea 0x1564014818d04da 0x174c6c344b59e16 0x23dc26389688997) (w 0x169c4a3826104aa 0x124c418888b116a 0x146c46588c9118e 0x2a5451f8a530eb2)) (q (w 0x12d4117874514ea 0x9b459d85590052 0x1e1c2ea8853031a 0x280c0538910896b) (w 0x10247ff40a793e6 0x2f2c54144c78c1a 0x1d1451f8a531242 0x13663ca8dc6899b))) (q (q (w 0x32c4b444e79b12 0x287451f8a531242 0x23243e7888b0e8a 0x13be59d87591196) (w 0x2474708808f1d79 0x5340c284ef149e 0x114426445259676 0x14ae2778efa8993)) (q (w 0x14aa292c525098e 0x3af2295c58b15de 0x13bc527891d1c22 0x8bc295814d030a) (w 0x2cec2ac80290a4a 0x290225ac4b5014e 0x12d442945258f36 0xac40c383a0896b)))) (q (q (q (w 0x12d42ea41878556 0xf9c6e344b58f0e 0x332c2e9881b0ee6 0x9043848dcd1de2) (w 0x2e1c27185ee8a57 0x371c36a849310c6 0x25bc497851b1b9a 0x1d6446588311cfa)) (q (w 0xd5c66580548a7f 0xf1c522895f0a2e 0x14fc29588a88a8f 0x1d8450a84210a8e) (w 0x1c442ac818d04da 0xbbc5d083e705e6 0x382c464888b1062 0x2cec3ac88cb0f42))) (q (q (w 0x2dc7cf8b868a57 0x40c36a809d0432 0xbbc73e822f05ea 0x2dc7cf453f85e6) (w 0x23bc5c3809d04c2 0x296449f8ffd0daa 0x108429583cd069e 0x232c418853f142a)) (q (w 0x2e841f384090eb2 0x5e464782ef05e6 0x2cec73e8f0b0532 0x156401484b50e22) (w 0x371a295c8531df6 0x25cc1f387091036 0x124c2e9858f0ee6 0x232c418851b1b9a))))) (q (q (q (q (w 0x1d64464888b1de2 0xba249ca49155e 0x9b459d84930482 0xa646168a5d031a) (w 0xa429584b51e16 0x124e4298efb0ab2 0x25c09c831705c1 0x1aa40ea8dff0032)) (q (w 0xbcc112873f1c8e 0x32844ec8499030e 0x1c4478582c11cfa 0x4e64298493096a) (w 0xa477d8d5709dd 0x4e405384b50ab2 0x1d54255413990a6 0x8962a5850483ab))) (q (q (w 0x96c36d8e5911e5 0x5cc53d8fff0eee 0x96e7ba8a610c1a 0x3ae058809301d5) (w 0x331209cc7490271 0x16741b7861b1e8a 0xf9c50a83c50ebe 0x5e464786cd073e)) (q (w 0x2324445896b0532 0x3c2c2b187790eb2 0xb0609c8bd510a6 0x23a44ad81270121) (w 0x16ec39240919272 0x323c17a83391bca 0x24414c81791aae 0x92c129896b0ac6)))) (q (q (q (w 0x31e2093c7790482 0x23c44b18299013a 0x8bc09385851e2e 0xdc2093c24104a6) (w 0x24046ac8057026a 0x323c10f876112a2 0x214c4b5829902f2 0x92c12081271e16)) (q (w 0x1d1c160822f04a6 0x177433b41398272 0x49e05581268583 0x4a09cc2c10271) (w 0x4e21b8cccd0aba 0xce449e41398e92 0x1332249c00b13e6 0x230457c84998e6e))) (q (q (w 0x4e62ea81390eb2 0x3fe04780ff15dd 0x360a09cc13917a9 0xb0409c44b58556) (w 0x29fc3bc83b48273 0x4e609c8efa876b 0x13362fc8491140d 0x15e4266877b1951)) (q (w 0x1d1443687490bf2 0xa6479644ef8272 0x2260448a068a0b 0x40842e384f90c6d) (w 0x13e62fc877b14ee 0x14ae495824312a1 0x2be43a284991531 0x2cec27787591182))))))))) (q (q (q (q (q (q (q (q (w 0x2a6436c89468933 0x14fe2ea8a9889df 0x126624c85478e8a 0x2e1a2a6c7491e15) (w 0x14407880b9019e 0x14e42968b86819f 0xa5c18040cf819e 0x14e627280128a5b)) (q (w 0x2245e485790a02 0x1d6446085f9140e 0x1af475d89048a03 0x44436683e7120e) (w 0x2c0d0892b03be 0xf9c75d89688aa7 0x1b640ef8111128e 0x232c41887451532))) (q (q (w 0x2f2400b455d8eb2 0x15743a485008aff 0x214c16081390932 0x1b3400b875e8273) (w 0x3942160c77d0ac6 0x1bec00983010782 0x40842b180350582 0x171400942c183be)) (q (w 0x12662ea8a068783 0x4a09cc1390a8d 0x4e46d9450181a6 0x232c3e780ca8273) (w 0x32a2aec8c91116 0x318c00945858a4a 0x161e3bc856308a6 0x264094813307b5)))) (q (q (q (w 0x382c648857b0532 0x232c3d0800b0272 0xc921edcf0b0eb2 0x110c22488212076) (w 0xa3e2bd828f0c9e 0x40e46b78769073d 0x87c41082e10a66 0xc641478a110072)) (q (w 0x10b404c8c8f104a 0x199c785829902f2 0x15ec051800b07b6 0x1b6c18440998272) (w 0x20944628b86851f 0x4ac587817303ba 0x1e52170c57b0016 0x262184cf6f0de2))) (q (q (w 0x209400940998e92 0xc662bd812b02e6 0x108a192c50f1b6d 0xfd41f5805503aa) (w 0x145c192881b1b8e 0x2be413788cb1062 0x23244458ccb1182 0x3bb4430880487b7)) (q (w 0xc140aa811d0f2a 0x26c44918cf51a52 0x20c41ed89271c6e 0x9bc46587a10f9e) (w 0xbc3ac88c115f2 0x1c62216c029011e 0x3ffc1ab82571f36 0x248c182814d07fa))))) (q (q (q (q (w 0x244479d82511362 0x110e1f381ff0ec2 0x131a2c4c3651849 0x236c2c9c18504ae) (w 0x10404145979222 0x371c69487a7023a 0x165c128811f1246 0x20c42ac80291ffa)) (q (w 0x230457c88cb0f9e 0x95c47b45978eb2 0x1b6c0c28589098e 0xf9c3a2877713fa) (w 0x1d6446388b50b2e 0xac457945978c1a 0x1544217803b02a6 0x71c0f3838704ea))) (q (q (w 0x1040f2822d0f7e 0x131c7548065023a 0x10240c28c051a52 0x280c71b82511246) (w 0x156423b8597124e 0x9bc46587a10f9e 0x7fc3ac88c115f2 0x355c503403b8c1a)) (q (w 0x10b401d8c9082a7 0x1e842ac84771c16 0x26409c87591196 0x1b346b6403b9df6) (w 0x3be4009875f0c06 0xce456f87790ac6 0x20020f2c9111256 0x5546eb8eed10c2)))) (q (q (q (w 0x7444e841e799ea 0x4c6f286030b36 0x153c19c85630b3a 0x4740f3895b12e6) (w 0x248c6948305029a 0x2c0f2811f1362 0x1f3c41885590052 0x2be413788cb0f42)) (q (w 0x79a0e8c7591182 0xc144d8842d823a 0x24146e0892f1a52 0xa404781d11772) (w 0x9bc3e788310ab2 0x2be446587a11c16 0x161a0e8c7591182 0x2f5430687791a6a))) (q (q (w 0x34dc29545978016 0x74430685971272 0x232c3d084771c16 0x4e401d8efb0eb2) (w 0x1cdc338403b8132 0x16ec23d41d19422 0xce456f80130c06 0x10b223dc7790ac6)) (q (w 0x47c18289b104de 0x2a6423d8946885b 0x1d142cdce0b0b2f 0x2e742cb45b38016) (w 0x2c4098b5d0e8a 0x3bec78581d10b66 0x153a01dc7490076 0x23942e3859d1772)))))) (q (q (q (q (q (w 0x1d644608af917aa 0x16ce05e898e83a3 0x15fc503848f0a55 0x16de2fc877d1bf2) (w 0x15fc705848f12a1 0x1e840e8877d1bf2 0x7462fc87591196 0x4e43918a770ce1)) (q (w 0x123c3a485b6891f 0x4e401d809903a2 0x9041ed403b9b66 0x4e651090488133) (w 0xec42941d18afa 0x1754557403b8a8e 0x151e2bd8ad2891f 0x4a2dcc7491405))) (q (q (w 0x2c2e285b51592 0x17e43be8df90aee 0x16f665c89508b77 0x7aa2e0c37f0a9d) (w 0x1bc465f856101b2 0x1e84426888b116a 0x232c46088c9118e 0x27e44fd8bbf1d26)) (q (w 0x27bc4f989ff1406 0xc9c26b854481b3 0x135e05b80f31f3e 0x3fdc06c8737140d) (w 0x1984237834a81b3 0x3621a5cc370cbe 0xecc3cc40d98e92 0x2f5c08380448b87)))) (q (q (q (w 0x1bc421a851b0356 0x3ff44b3895f1ef6 0x222c42688310132 0x382c46388b51192) (w 0x1932022c8cb0f42 0x3cc4432834f0022 0x90467787091de2 0x2914544896f086a)) (q (w 0x12ec1f38303008a 0x2bd456283a3191e 0x156401481790532 0x224457c826d0722) (w 0x1d64464888b1182 0x61458f40119452 0x2645eb890708a2 0x162c493891f0a36))) (q (q (w 0x23244268011122e 0x2c2e18a290eb2 0xa401d82b30ca2 0x2472008c3910ab2) (w 0xec159801106de 0x9d41dc401181b2 0x59c04183870fa2 0x19401480990b12)) (q (w 0x47446388b50082 0x232c3d088c115f2 0x11439b8aae808b 0x4741b987a50f76) (w 0x232c46087a115f2 0xe443ac8d291d7a 0x1b6c31e811f0ab2 0xec15982350cbe))))) (q (q (q (q (w 0x29fc39b8e0104a2 0x86426b40458e6e 0x2d544b3815f04ae 0x394c5ed85d311ea) (w 0x2be43e7800b1b9a 0x53469480651182 0xe141e282511d7a 0x28a43ac88cb0f42)) (q (w 0x2fd44af4373823e 0x1efc1c3827506e6 0xa401d82b30132 0x47413783910ab2) (w 0x232c3d088c115f2 0x34a475e80410eb2 0x114514811f04a2 0x29145e58a8884eb))) (q (q (w 0x1d644608af904ea 0x29ca13ac0451452 0x2be413a8a3b17b6 0x11451487591182) (w 0x4606c8011023e 0x17c1d082990f31 0xacc11a86611376 0xa647dc8962808b)) (q (w 0x299c535891b0132 0x11451487470eb2 0x298a022c2b303a6 0x213439b8f1f086a) (w 0x167c2d288c910fa 0x3a4c2ae8dcd0d12 0x284c5338a6b1f0a 0x9442be90491632)))) (q (q (q (w 0x44022898b0ec2 0x32008c03b01b2 0x116266800d8ef6 0x447e387490076) (w 0x3663a48ff680bf 0x74e20186d50025 0x1d24460818d0111 0x2a22044c0d90eb2)) (q (w 0x22402f40d9803e 0x1ac273405f9d56 0x33d46948ebd060a 0x20c4344811f0472) (w 0x3a4c46587a10f9e 0x25cc0c282c48113 0x28bc044c08904eb 0x2abc749868906ea))) (q (q (w 0xacc11a866108a2 0xec39b85c31492 0x1d1c02f83910052 0x1c4a1b9c0110bf2) (w 0x1aec2c681eb04ba 0x241436a86bd0026 0x387c81884010db6 0x1dec0ef90211afa)) (q (w 0xa4022891f1256 0x22d42fc87470722 0x230457c826f118e 0x124448b89270eb2) (w 0x11b2022ca290bf2 0x2dc10c801308d6 0x23d444a86d504ca 0x10045ab801f128a))))))) (q (q (q (q (q (q (w 0x4446be8e1f018e 0x2c3bd81df2042 0x2220f5c5f90922 0x7ac1378a8d0de2) (w 0x2be43a383910052 0x394c3d08add1182 0x1f3c0058045023e 0xdcc51487591196)) (q (w 0x4402f803b0bf2 0x28a43ac88c101b2 0x4402f8373008a 0x3af2044c00b0076) (w 0x8e406ccd2903ce 0x1bc44a58a4912fe 0x47c4d88089147a 0x1e8457c826f008a))) (q (q (w 0x232c46088310f9e 0x1d841b98a290eb2 0x1d1c1c880290016 0x116008805f0076) (w 0x26ec007800720a9 0xec15982350cc2 0x137c099899a8113 0x1d7c14c82630742)) (q (w 0x31c5ac88951236 0x40c43bd890f1afa 0x22453184352092 0x28e45358e931182) (w 0x1d1c02f82b3008a 0x4601d800b0022 0x2e1a022c73713c1 0x36ec0ba805f9666)))) (q (q (q (w 0x118c13980a30af6 0x3af20f3cfc70113 0x26412882e51e3a 0x118c4ff8a0313f2) (w 0x7ae3a48759023e 0x79c0f587491445 0x9cc17d8761008a 0x11601d801108c6)) (q (w 0x136c1ce41e79a7e 0xa6416e82d3062a 0x7ae15982730146 0x79c0f580451e1d) (w 0x4142169c03b0022 0x5341d242dd808a 0x9444b18ebd0812 0x29845338a6b0132))) (q (q (w 0xec15987470eb2 0xb545354315823e 0xb4c16e83150afa 0x3aaa022c04503ce) (w 0xec0088ea703d6 0x3a9c82841e7808a 0x3644b141eb8076 0x299c509811115c2)) (q (w 0x1d6446587cf1062 0x1bc4755877b0e8e 0x1e8482489b11296 0x298c33e87591196) (w 0x79c48d811f03d6 0x447538a6b08ee 0x4602287470076 0x1cdc66e82b313c1))))) (q (q (q (q (w 0x36601d8011008b 0x12f441887710025 0x49c2b187791196 0x28c44fc8a070eb2) (w 0x49e01d82710de6 0x4c61a83d70ee1 0x158c3bc84bd175e 0xecc3a4812683cf)) (q (w 0xf4c0f341278076 0x245c48f892b0d06 0xec13886f3024e 0x79e159865e824f) (w 0x36600880d9024d 0xb92022c0450075 0x1de43b787590aba 0x281c51889f313f2))) (q (q (w 0x1564014876113de 0x1d2413886f303ce 0xec00880d9008a 0x11601d80111ad6) (w 0xa2c399852f06c5 0x2324445898711e2 0x1cdc2e98a631386 0x298451c87790ede)) (q (w 0x9c4379857d2092 0x36602280110076 0xec75582b31a15 0x116022801101b2) (w 0x34fa06cc5370025 0x44022818f067e 0x1164c880118076 0x2d5c7c28abf0791)))) (q (q (q (w 0xe744be8a7f1492 0xacc56285d50d62 0x114053858b0556 0x44247803b0016) (w 0x49e00885d4808b 0x49c50382b306d5 0x11601d804504e6 0xe4c14883d51201)) (q (w 0xd6c64e8d4b1492 0xacc39f840f1a7a 0x25f453f8a070556 0x1142ea82710de6) (w 0x3ca022c0110076 0x49e12b80b70432 0x4122022c7490089 0x7ae00881e78baa))) (q (q (w 0x4439f4045808a 0x39b43298b568523 0x61c25a83a1073a 0x2a9a0c3c2ab0566) (w 0x11bc15a80870306 0x9940c389e08307 0x19fc6f189511202 0x23044648af9109a)) (q (w 0x32744be8a8d1d26 0xa445148aaf1492 0x4402285d51d4e 0x460f5800b0076) (w 0x4419f818f1d55 0x2972008c0450076 0xea022c0110e6e 0x19141c341878766)))))) (q (q (q (q (q (w 0x21d424187130fc2 0x16bc78f84ed09e2 0x37342c784331a46 0x24641288f8515ba) (w 0x29445078a55030e 0x230444888cb0f42 0x22d4464888b109a 0x146c5b48759118e)) (q (w 0x445278a59146e 0x1160088045137a 0x61e231827305f5 0x444de803b008a) (w 0xc02022c0110422 0xcfc02241eb89ae 0x11600889bd0076 0x440228e030421))) (q (q (w 0x145428684aa8523 0xd5c389858d100e 0x1b5421086bb170e 0xf1c41888b50d7a) (w 0xc0c46588c7127e 0x2da47498fe9142a 0xf9c2008b570db6 0x1cdc51b82391c3e)) (q (w 0x25842fc81df2042 0x31c0888a4d11ca 0x2c3bd87471afa 0x1145078a550076) (w 0x44148891914b2 0x444de801114ba 0x31c0c78210818f 0xee008803b008a)))) (q (q (q (w 0x102c06882970699 0x2972022c6ff055e 0x46008803b0baa 0xee7988eb71429) (w 0xfac1fa8d2f1fe9 0x3bc4384881b0076 0x2641208a451996 0x1d64464888b0062)) (q (w 0xa461528336818f 0xa5e25480c30709 0x2ac01480c71df5 0x3ec2152c01118e6) (w 0x1b7c64a8801194a 0xa8c28d82910396 0x25a20e5c3c706c2 0xeb40e589fd180a))) (q (q (w 0xa43bb83e71eae 0x1fec41880310156 0x1b6c4608af91196 0x231c45a83610546) (w 0x2a8a0e5cc730eb2 0x1b7c4ca88550186 0x167c2d28e350522 0x174c306861912d2)) (q (w 0x146c151871b0396 0xc4055802906c2 0x224446587a10ff6 0x22d4464888b1182) (w 0x72e6398759118e 0x2534155c255095d 0x24f2157ca0312de 0x72c4f9895f0556))))) (q (q (q (q (w 0x232c3d08e0b055e 0x96a157cc730eb2 0x27e451d89650812 0x231c45a82a5055e) (w 0x96e0088c730eb2 0x247448b80990395 0x1d640558029124e 0x2bbc4af409998e6)) (q (w 0x291451d814d07b6 0x3fc08f8ead0326 0x96c2c58099014e 0x31cc3ac88cb0f9e) (w 0x26605580290022 0x90434583db0eb1 0xa400888a901ff 0x95417041cb8156))) (q (q (w 0xe212dc95b1272 0xaac4a3403985b6 0x72c12d874512d2 0x232c3d08e0b0132) (w 0x266008868b0eb2 0x3ba41fe86e10885 0xb9449c8aa31362 0x27f479d891112b6)) (q (w 0xd8405580290ec2 0x2ac6c1802e8157 0x22d4705809905be 0x231c41887cf0f42) (w 0x4434587591196 0x85204cc8a90396 0x3bea055c1ff011e 0x2aba04cc8530132)))) (q (q (q (w 0x54c4b941cb81fe 0xa40e581538f0e 0x26400888530ab2 0x2f1204cc7491df6) (w 0x174c74641cb88b2 0xa960c284c6842b 0x13ba155c1130a9d 0x1d6446587a11c16)) (q (w 0x443a28a950d16 0x1aec49b40998132 0x1b6c1f387151eae 0x1dec1b08d1f0ee6) (w 0xaf61a182bc855f 0x3ff404884690301 0xa8c36d877707ce 0xb944ad825b13e6))) (q (q (w 0x1d84705836101fe 0x232c3d088310132 0x1a2c3ac88c7116a 0x27e42ac80290022) (w 0xb1c19a81a28123 0x281a064c2a30192 0x66c1d240918122 0x76423784368337)) (q (w 0x7f40fc8f8d0252 0x66c2008b57016e 0x3e347c441a382f2 0x168c4ca425b98d6) (w 0x48c47d83d1171a 0x8ac066825b1286 0x1314286896511e6 0x396c38a82a31cb2)))))))) (q (q (q (q (q (w 0x1ddc36d86fd0dfe 0x334c7ab822f07ce 0x96e1b08af904de 0x1cdc083847512cd) (w 0x170406442d383fa 0x2dc169859d0c32 0x24bc7fe88df1ef6 0x1ddc602807507ce)) (q (w 0x1d8428d82a30db6 0x20c404c86510016 0x230457c88cb0ff6 0x231c45a88c91116) (w 0x441b0868b0eb2 0xf341e383cb078a 0x1d4162896480eb 0x3261a58c1c80eb))) (q (q (w 0x227472d8b9b0e29 0x9dc3bb87930db6 0xe0c1f383f507d6 0xb561b08f5711d6) (w 0x11a40838fa315cd 0x2dc2ce8c6b0a9e 0x108411781030346 0x66c1f3840116ae)) (q (w 0x3fc4a182d5078a 0x2be4418800b03fe 0xa446388b51182 0x1e8470583610ab2) (w 0x4434587591196 0x68e04c809102f2 0x96c47587371479 0x257a12dc1791b2e)))) (q (q (q (w 0x96c03a82d5858a 0x20c4460800b0346 0x231c45a88cb0f42 0x365c008868b0eb2) (w 0x1d604c809102f2 0x1d9c38a8b9516bd 0x7f20d1c6db0dfe 0xadc15c8b951f1a)) (q (w 0x250c05c8c6b074a 0x8bc119810307ce 0x1992081ccd31eae 0x96e7c6846f0572) (w 0x1aca16dc2611b49 0x28643d4886104fa 0x12fc12d82db11e6 0x96c1d88a3a84b7))) (q (q (w 0xf344a18c6b0346 0x40c1e283cb078e 0x20c404c800b01fe 0x231c45a88cb0ff6) (w 0x1564014868b0eb2 0x4c306809102f2 0xd8403a86090c06 0x231416d41038022)) (q (w 0xe9415b82b9172a 0x334c7ab8e8f07ce 0x3a3c05c82d284b7 0x382c4978dcd045e) (w 0x1d6446587a112ca 0x39ac6c042b78d16 0x31ac12d83c5056e 0x40c4b28e0b125e))))) (q (q (q (q (w 0x20c404c800b0ec2 0x1a2c3ac88cb0f42 0x174c04881790022 0x182430180130c1a) (w 0xb144b9407580ea 0x3562081c17901fe 0x1d453f810301fe 0xa400880990ec2)) (q (w 0x1d63a480910ab2 0x156401480ff0021 0xf9c77489068123 0x3732081c777180a) (w 0x174c306825b811e 0xa8c05386db0206 0x29e008836108ee 0x248c1f3814d0335))) (q (q (w 0x256c483808f1dd2 0x1d6446587cf1062 0x27cc0c282d48207 0x6140cf89108547) (w 0x208c151419f829a 0x1f3c081819f0547 0x259a081c7591196 0xff4090833317be)) (q (w 0x3ba44d883050346 0x23c70d892f0b9e 0x180c6c08013120e 0x29c08186090c1a) (w 0x20c404c800b0ec2 0xa446388b50ff6 0x1e8470583610ab2 0x1d434587591196)))) (q (q (q (w 0x24604881530022 0x2ae1b08aa30155 0xb7c0558d8312c9 0x232c3d087cf1062) (w 0x1d644608af904de 0x156401480110d16 0x244708891d13f2 0x31a03ac74900ea)) (q (w 0x2640088e6b1932 0x24603a8a7b153a 0x2a240b1810708e9 0xdc47e087370182) (w 0x1e84705894d04aa 0x29143ac88cb1182 0x10247bc8d971932 0x5e4048896f0c1a))) (q (q (w 0x2abc04c80110016 0x24603a85b900ea 0x1e5418284a90075 0x1c441887a10f1e) (w 0x34a4465814f02aa 0x1c611d87591d7a 0x289c038873718f9 0xb7c6c140c7953a)) (q (w 0x16e449380c712de 0x4455780911c6e 0x3e3a03ac07514f6 0x4c5db89511276) (w 0x15e460a8179104a 0x2d84749409183fe 0x244231882b1492 0x24600889e11d62))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8782909813167224328253075089522713),(4,12281348129),(5,163),(6,77078356133924826183819417),(8,140201960611880),(9,14631420108),(10,9298185887196740223017),(11,139103322218702),(12,9798992004),(14,227799103071303192964608630789),(15,15385039467770274029593),(18,693328631907169929454030012421),(19,8412152194057900466201),(20,7181353014),(21,10603626526),(22,123709488275657),(23,126454441386014),(24,109959283499049),(25,65289927016740892275294232),(26,1139543211977056444),(28,39881505392322263802029134645243740201),(29,1000292125659808756727116275744),(31,8560081975006121230376),(34,9408879905323732836392),(35,86441664369572614550798343),(38,9408979020803177169055),(39,3103505805497090067105893648343081),(40,7674638256168252833927),(41,118761685328007),(42,3925084980185476497829640486501333848859983903),(43,569512871704852527901645709457),(44,85772108496929),(45,126457260597391),(46,426008),(47,594281344598273487363777282184),(48,86871620124705),(54,67103316020892859875917896),(56,20106723629185686712428703183861391380),(58,631421963849830553447152918581),(61,257520847316015660612569964561),(63,631421964071191470239590359193),(64,21761550277852453192908804),(67,79723788034088),(68,77077876478037715384999976),(69,84121834545192),(71,123155906756641),(72,2843688055824533209345538223765599697987084319),(73,79723788017704),(75,84121834528808),(76,77077876473532461120921653),(77,110510113595432),(78,84122371432488),(80,110510650499112),(81,110511187370024),(82,4464621012729456672785),(83,275399525375757743402273231583404279693050633725067294),(85,239480565289223000052339639271124001514186224976470036),(86,163351654735652733354998494077049144270861),(89,7674624745369370665000),(90,76472860120872193237770402),(94,123709689569481),(95,71334740861516989435453573),(97,14647097636781151133702),(100,21925111760864703105396965052742980491800378220680),(101,7140101458947501073167453675315225),(103,4868335443787030466444542472159367),(106,4503165401215386987793049950797956),(107,42207857213995476752897974104795373703),(108,1085491219885859022),(110,8276094666464844360088008698380320),(112,347130055739928104904747810945074237415544),(114,435606627913749041256376095974953524011016),(117,62870046285209169761968168),(124,7969700589106730508421),(126,4169419053360532922393),(127,299615645572612779322854678559),(130,626459623230327427493937692812),(132,64987179219649003120427048),(135,572010483016966175),(136,1148557008301383839),(138,10330361346456203501573),(142,1531270604227944453),(144,1071983720276877513),(147,62870525909568882736169000),(149,968387732828315801),(151,77077913344507014826090704),(154,6789108968389319204997),(156,14362116182),(158,106389051217816168805171209),(159,7564070381167729320071),(160,8043753310768690602117),(161,9408924968811891384480),(162,5756068781163868618805),(163,544992735691186196),(164,7822104116319625445429),(165,954848892909838389),(172,132506789158952),(174,1139542655173992521),(175,549700692145365843257385468049),(176,8117414155484079988869),(180,6752283041383941660822),(181,824246153520513171),(183,8302034751047588880529),(186,9408879927867479810249),(189,9445881507353758081184),(190,9408812373319756275844),(192,1148536115768320153),(193,8523364123394603802664),(195,1040449724912951336),(196,9445872500154973249752),(197,76473450213997476484194449),(199,1148550411634614487),(202,10330505474288394600455),(205,77077544396111991228784790),(206,77380144799411770892738717),(208,77077913344504263832076450),(210,12987079838376688607257),(211,569517405213601089508321861672),(215,534855083523314630902953484420),(217,628946084029577262529404018841),(218,72544072541028086879649945),(223,549710364511139938023779254344),(224,279808000370424893023302664236),(226,1085469776657268776),(229,99136086636484343516962823),(230,1441182120549802009),(231,986374640124461203),(232,14362116181),(233,42540468506029793045370190432574890141),(234,279806488733480985624857493553),(235,626470506219336878835113705648),(238,534850852209055416765813784629),(239,1148557008301646014),(242,631422265749005342762934386712),(243,1753140),(244,7647018130937722546051923184918536),(245,21925022515682913370462834552267274997268980310152),(246,532374972757682964120619630737),(248,508960090515537937),(249,631425893486037195491114459298),(250,3578947599866506952724),(253,9408744788538415841365),(256,1000289707807971365236871790612),(257,9408807868623234719903),(259,11806425167262011088913),(264,117661972242516),(265,139652204798036),(266,8227684752771116163101),(267,1148519072331563158),(268,97318390079528),(269,9335137992516650082390),(271,132503030833192),(272,95118829854760),(274,17678402926233532644006181446561602998717124881268591154077700),(275,89464975218441099283865638),(276,132506789388328),(282,128108608659496),(283,983009019136208714960233242641),(287,10323037385190202501307625255202574572624629907476),(289,9297983238405433303065),(292,128108474212392),(301,554644895778080337098741366857),(302,279806488844215496011892146204),(310,548888),(311,186922681524277),(312,132506789404712),(313,128108608430120),(314,77078319199899333644705822),(316,10920940921525658525704),(319,257522056684467054420552785925),(323,68010268680586249578455185),(324,10773348932546904498180),(325,132503030603816),(326,101716704960552),(327,13577880060690558484525),(328,89464975227459293654884359),(329,125905155432488),(330,5192893615455686093423522372681768),(331,51177427983607004462959796748720267270),(332,101717107744808),(333,72543482182154138043023513),(335,2150098843603716459575852614696964),(336,2150190453584585897409895756611588),(337,5172586444332641608511975732985886),(338,77077876473534114549727391),(339,381133200089176659812239535760146604113924),(340,10847144912193109417990),(341,1531274456545533971),(342,12987079838376689000465),(343,4103772720333567831689843560216082991181897769),(344,100616522227752),(345,127005875298344),(346,127004801294376),(349,860287595594170409),(350,1035919733113798697),(351,101717039816745),(352,77078356138425126604996770),(353,99136381680793537099407385),(354,77077544396111990758826134),(356,402911604467305548626650698080924291088388),(357,732933046185504256289761730598),(359,6789194543930004275240),(360,77078356138419077612617814),(363,1080961229026328617),(364,3136225744847800369181),(365,66498484090637877402304657),(367,101715026550825),(370,8228216230858358964254),(371,569517707998534892515566739609),(373,18611342099260499994968271632409772081),(374,1806001728584532012),(376,119988581118641326698717193),(378,86871888371745),(379,77077913344508114605678737),(381,1044962120432017448),(382,3726625148993387438105),(383,262472305979671133941301526556),(384,102266259734690),(386,11807303344999421444116),(387,1013432526134935672),(388,51177428023226828228420103076090888198),(390,596752993362621062023832731781),(391,792358703498709737959239966745),(392,812155769086766438446113415176),(396,9408807863675432198297),(397,1139534415615606904),(398,574459795199412832810801700904),(400,4503239674595318867594980774559892),(401,13577312604388730871825),(402,12987016787981033013279),(405,89464680084040120937947153),(406,63639366461358649561941857478117679129),(412,77078356138414129341022365),(413,105016045478050),(414,515045321926098099812703469702),(415,1148550411634270248),(416,4464580493529298894873),(418,76775645059170552631640265),(419,927846537203146886),(425,9298239917196384272416),(436,77380144848942020676681768),(438,1085469776657268881),(439,968374536339922984),(440,77076548127786584186790038),(443,8295715997649517099729270845153288),(444,5755924633535903899670),(445,574474001996506921287833665669),(446,534845108999723981187220381749),(448,18740564052032768300023828),(451,1387137824704372755),(453,1607818055877165076),(454,131955757621360),(455,69823399006939383589814312),(459,1396146123605008409),(460,62870599701049876713406504),(467,7969952819826344042629),(468,101717107744820),(469,7932955736791659372584),(470,1441214007326711853),(471,631415616694129672019758039197),(473,1040449723704746024),(474,1148550411164000352),(477,1878035133500973082),(478,72845344589564887233036424),(479,16980295800),(480,1013431426824650909),(481,1040455223679312073),(487,1441176622521909277),(489,21542936680),(494,12986944728737727643663),(495,126457259958344),(497,103915594154037),(498,138551150108725),(509,14093884489946221633567),(510,311992928758686608703401328670),(515,30528513220557678989090836),(518,69521167687169556727668870),(527,1819512527802261548),(530,1040457421292879912),(531,2292159901028925901828540640501785),(532,1148557009375518910),(533,53198639737299335484858408),(534,254447438494006092497924071497315575320059724110684169),(536,99135754595081671299113028),(539,1148538315932745878),(540,15033172020),(542,7859218300090709098629),(543,11953940561512800755716),(549,122416283436329225825755142),(550,66498890031626076663390340),(551,77380661380304522672078889),(553,77380661434344975730393245),(554,257522661590296898781246423072),(555,9371648620261259255829),(557,279807698323500492044639010848),(558,1135033564229738601),(560,999917329071923353),(562,77380144799410672119767247),(563,1040455223410811033),(568,77077913371533560258347208),(569,69521536649081426923864264),(570,3726625148993387438100),(572,9408979020254092648649),(573,77078356138419626899161245),(575,5172638443557242937251289273794713),(578,15385719550347945091125),(579,9408875425917187055816),(580,77077507516135194125517000),(581,72846230253995293899169938),(582,152458630924802334858062705820768063848457),(583,16107044916),(584,1013431976378949785),(585,631425893485888556901463408668),(586,594280131761154084429535453209),(588,12214255668),(593,42540468476322859581028254412111716393),(594,1013431976379195590),(595,77380144857960215316136109),(596,1783483730783207455),(601,1567305453124837404),(604,1878056576125411401),(605,84122438541352),(606,1153061708313092311),(612,12101960385860158988361),(613,118207567093831),(617,6653437518339196800118881595760708),(620,53171412006145085447069421624235180036),(621,1148522920622260345),(623,594282856124500891624589729940),(624,76473450412173454421926028),(626,9335137992517187469517),(627,29231292883012466124800984876376368570495880183812),(635,999917328266616985),(636,631425893449107672498221351069),(640,981896879624298639),(641,76468985692049089650565140),(642,65289927183388373549121576),(651,12987016787981436035104),(657,8892371093253319286929),(658,13577884612119143186529),(659,968358042658701432),(661,9297983257653531320373),(662,6862986027122870591528),(664,9297591405998479163422),(668,76473450434700799884591310),(671,15435874356),(675,1148536115969646745),(678,15436529785),(681,6491002495434652714592431438733336),(685,16979525732),(686,933438829734447711351652737049),(687,3726656680787848798228),(688,20942569388420568237319833868713322500815064796829307356913668),(689,1148557009375387855),(690,122608969900183),(702,712789),(703,1148557009375469789),(704,6789117975588439728263),(705,15385611444165678899273),(706,4103816280630107465383511910662843619638239257),(707,631425893485933593454875787421),(708,13577312605488242499601),(713,631421964071191466391299661969),(714,1013428127954034847),(715,631422266302646370048794214428),(716,1004404982089474194),(717,51180450448924812385860011542998327349),(724,12986944719391476154397),(725,1013429776952729720),(728,436896446344929305),(729,68010194902618253036880031),(731,5172611204040121869980732746022965),(733,9408924968811555791005),(734,12544920962996674142233),(735,8855437073259546484868),(740,119687567112829833253822501),(746,2072628),(747,119688342092277903713206338),(748,8707709976289488240677),(749,12544276920213017632788),(755,10330613552982870097937),(756,12544258903614410760212),(757,77078356138431724748464290),(770,986407080079646870),(771,53171695977222787670108087562583580704),(786,1148540514956050552),(787,1157548813722370198),(789,8560226109437931724809),(801,34155733486838724182671377),(804,118761685434463),(811,21103786620225480697445307646606786604),(856,72544072545535533589348484),(857,4021840609816753848364),(859,1441205211233591313),(860,1080989262948409417),(862,77078356115907128467931293),(863,17047535736),(864,1639371844329504812),(865,1144033062675341433),(867,77380144830940816776732848),(874,77380587431177754084917405),(875,5192923329040788670459903332319352),(887,13503521126143398363185),(888,1387164216272003077),(890,8892375605649576943782),(899,1080995317645164718),(900,12986944720490987782175),(901,1144045712428351662),(904,9445881515601102069975),(910,62569327476838052316414088),(911,13134568225872584286281),(913,123709488226505),(916,139100435546166),(925,3136252754899148898312),(927,1876020),(928,1744948),(941,7674561691126296838279),(961,16912687156),(965,30527332484806378459922440),(966,1769950938648330244),(967,1787965337157812228),(968,32040297639329678275895302),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(974,229252201357332),(975,3514653),(976,3547445),(979,3318025),(983,1080981019094589574),(984,3481873),(985,3547409),(986,1769972931565568044),(987,84632186611108023470596116),(990,3252503),(991,212945636025492529259076435972),(992,16979525716),(993,3350807),(996,3449113),(998,3514649),(999,3547417),(1000,111225344864159682557190192),(1002,3318043),(1003,3350811),(1004,123709487833241),(1005,38386973855492673059938324),(1006,3547421),(1007,3383583),(1008,14647043593583743614985),(1009,3547423),(1010,123709756268701),(1012,3252517),(1014,8437762201608271202776146350776352),(1015,3252519),(1018,3449129),(1019,3481897),(1021,3547433),(1022,4868313155727798286914064020045970),(1024,1783483730447679532),(1026,1819512527466643500),(1027,1842030525603495980),(1028,277330607474187983474303238160),(1030,1265558229099126809),(1031,25691887514813037763829777),(1034,5679589725277450111145773069705236),(1035,1265545583842869270),(1036,3547447),(1037,14942340130748496445506),(1038,968378385771577503),(1039,229253879308365),(1040,8043748802220925706402),(1041,1040453574143320214),(1042,1148538315999994006),(1048,3547457),(1052,3252549),(1053,3318085),(1060,3449161),(1061,3481929),(1062,3514697),(1064,14647282314055976140854),(1065,15436791929),(1066,14610298737421724516418),(1067,3252585),(1069,3318109),(1070,2271892346101135253292025345753104),(1072,175925014814737),(1074,33853944744784538091667500),(1075,9335083938325132976273),(1078,126458199482470),(1080,1878056573507805204),(1081,1745016),(1085,5192928284428313656703392140247197),(1086,2555846082063747991168796903096350),(1089,38387453493361539474243616),(1092,9372026980913873535142),(1093,3514721),(1096,3416421),(1097,3481957),(1099,279256165802967060),(1103,1143994578694602878),(1105,1531274456545304595),(1106,572010482547023901),(1107,15436529784),(1108,131956831363184),(1109,131951194325124),(1111,508960090381336593),(1113,77379554458553868021375096),(1114,3481969),(1118,1878056573507633157),(1119,7933005263191407755399),(1121,1148541614534877334),(1122,7563894739682481840262),(1129,4685968442362444513312),(1130,1387164214124421140),(1136,1040449724912705683),(1137,107598382910851808959569961),(1138,77078356133921527313391817),(1139,72846304000439192561197189),(1141,1387164214594281513),(1142,900803498021822473),(1148,1720444884026662943),(1149,11363649242107258052628),(1156,8892371098750474723463),(1158,1753143),(1161,9408924968811891458255),(1162,8302025743298712903840),(1169,10330559516384881221654),(1177,549710363957796167558068674705),(1178,99136381775375726545264647),(1188,4169419077550594138141),(1189,1387164214124453908),(1195,87421443301496),(1212,31133566511757490439618580),(1214,16911859736),(1215,76472860026247664137322526),(1217,1148541614467752086),(1218,1026930674324283433),(1220,100066162319390),(1226,32946918338680239438708780),(1227,1139534415615606868),(1228,77077913299467169254400120),(1232,572017632325533727),(1233,396184943713932991429321039921),(1234,382842804113686548),(1236,279245718563225617),(1237,7933005276386017091719),(1238,14942245541958624911366),(1240,1387155418434150425),(1241,68010268698601747129802897),(1242,72846562322402519974977681),(1243,1878056573977665577),(1247,3394583748519789797396),(1250,1405100772751658077037513448959719446109470737),(1252,77078356138432273430708344),(1258,119860593524856),(1261,77380587521266242058182813),(1262,1139528367697264668),(1264,16912924793),(1267,123624471543818437576171552),(1268,2292174759332302144223770981957652),(1269,572010484359102495),(1270,4685927890723740713001),(1271,1491011),(1272,72846230253995843654844549),(1288,1080990369707925609),(1293,9371972920119111884869),(1295,8560262138234951213137),(1296,139102583029846),(1298,9371972920119112179817),(1300,1080989268317249641),(1302,80273342496888),(1313,72846304000435343800713412),(1339,77078356133924276428005582),(1340,10330361345906179227665),(1346,3837107434709196111889),(1347,262474118076966323544475885574),(1353,1148541614467260563),(1361,1387137825308483604),(1365,1148550411634647238),(1372,72544146368541726703468748),(1373,1441184869798633501),(1374,34155733486817281222803473),(1378,968375087236694163),(1379,1387155418501259289),(1382,5192928284428129117191315299475606),(1386,8228216247351033626654),(1388,9372026980913873797318),(1389,1013428127551529110),(1392,77380661258684790395379737),(1393,27807507699133690547486740),(1397,564565342824865011926733070377),(1398,38387453493361538668937248),(1399,1148536666664984726),(1400,1589824000480419869),(1402,9408668240539762811030),(1403,1148519072331456662),(1404,3416405),(1406,4685743239839007055892),(1409,4685743240939995267092),(1410,1135017066924613713),(1411,1153061707037728927),(1412,2695449),(1413,229251731456020),(1414,1040450275608436886),(1415,9408812373322373521543),(1416,126451421356105),(1417,1035953266741813289),(1418,270245117921886240),(1421,67101249760377172994998414),(1424,574474001738252496559116836999),(1425,262470492037476332793191841836),(1426,860284847150874779),(1427,7933005284632488460420),(1429,21103786620225480697436294949458362421),(1430,175934678630432),(1433,8560262140434176327816),(1435,3416373),(1436,633897843965317322347839201425),(1437,1080990367828877417),(1439,9445872508949925167261),(1440,7464206540028306724690322772066332),(1441,2793781),(1442,1000293939306801620494789812256),(1443,382843355278901268),(1445,977365239832690760),(1447,139095805075497),(1448,9445872500154771898583),(1449,7969952819276588228755),(1451,1148522920622260386),(1453,29319845709414273399390228),(1454,3514709),(1459,68010268680581851062206621),(1461,77380661321756632165416990),(1465,34155880916661280966967316),(1466,7969952819276588228756),(1467,176475643224084),(1468,64987179116064012466552977),(1469,13134568225872583925796),(1470,4462640200925449885942090529144952),(1473,1441221706256875551),(1474,72845455256526777952116878),(1475,131956026753228),(1476,5192923328738667914020240177209492),(1478,229254349103124),(1480,1139531116677685405),(1481,11806488226452887248913),(1482,1139514621251829917),(1483,13134545706772720951337),(1484,89464348029142593159110694),(1487,13023815693936053395461),(1490,279256165802835988),(1491,1531274456545533977),(1492,12987016787981905764384),(1493,7969952819276588228761),(1494,5192928280801425499380663983726754),(1497,1950076232515354632),(1498,12987016787982039646225),(1499,8301958157964865118341),(1501,77077212197062438848536726),(1502,314470925711982435748956061728),(1504,175933739221024),(1505,99136086501361510953328648),(1507,1387155418031357977),(1508,1148557009375469775),(1509,12544240880419003080729),(1510,12101573076292473528387),(1514,16913318009),(1515,99136086627470547662479430),(1516,1261083214357930004),(1517,1531279404348022804),(1519,10920981453922841731110),(1520,154484940767252),(1521,154487558414356),(1522,18777394174305893411925937044559413268),(1523,9408924968811555397777),(1525,29319845686869884097691656),(1526,1265562078530797588),(1528,1148545463832207567),(1530,1148536114761744543),(1531,3394583733124747935764),(1532,905298849701363728),(1534,2629913),(1535,2213825479221123923988),(1536,2287612455515962130452),(1537,7047039075114281074713),(1538,1148548761762848927),(1539,10330415389651463372805),(1541,62870636653085369849487502),(1542,1148522919883980959),(1543,3136216737647471829014),(1544,549710667369338228842600538132),(1546,8523409190181364228249),(1548,959367336615452819),(1549,279803768724151286813908172808),(1550,39881383643390443131807643919503704200),(1551,623988277066311086771828523061),(1553,29319845709414272392757277),(1555,186926976696405),(1556,1445711009280237588),(1557,1441184868859060241),(1560,1819524075560099884),(1561,462799306878925532512718438117670727499780),(1562,9445818464106941358256),(1563,113260906135695),(1564,279796513545776008663348224020),(1565,89464347903039054343880729),(1566,89464679944432381115809817),(1568,1950111969126514713),(1570,1013430327178879174),(1571,972895730301067411),(1572,968374535333118072),(1574,109413756493959),(1575,9335137996365679403184),(1576,549700692145365843807275499662),(1577,314470321470415540720478142508),(1581,10330613560679451492371),(1582,2213857015963857444884),(1583,77380144799408473029337248),(1584,9408812373322172194969),(1586,1441185968840499225),(1587,7969822190145161576581),(1589,1139542661952815261),(1590,8707854109071897624645),(1593,1035937873579024425),(1595,314466089897955954946157699104),(1597,569517707998534876020811677844),(1598,1080989263015518249),(1601,9372026932528314458153),(1602,1148541614534877382),(1604,279255616047022100),(1605,15348073915430404825105),(1606,131951059410985),(1607,9408668240540165488790),(1609,3300910480223486312211331095030585101226680356),(1610,1842030525804879918),(1613,9445881501853313941663),(1618,123314344747336099095494722),(1619,900819991636017215),(1624,1657456611449176112),(1625,12987016787981905764377),(1630,102762421323924269040902169),(1631,99136086640987943144554504),(1633,27808430103891370167140360),(1635,14647012062339038109700),(1636,123314603042287727034376258),(1637,12986944727088862855199),(1638,9408771827179080376470),(1639,8783075671440416604968886089228296),(1640,6510967953698156456450646360850464),(1641,1441214007192395808),(1642,1148550411634647175),(1644,10367579136662780321809),(1646,1148550411634647206),(1647,1387164214124249093),(1648,4685743240939995136020),(1649,9445818460806795624557),(1650,9445746394416463192209),(1651,1441221702968401945),(1652,89464348038143194538647559),(1654,125351909728297),(1656,12987079838376621940768),(1657,1153061706769350815),(1658,10330559504839942021139),(1660,7933059331129169125523),(1661,27808430045344575414018068),(1662,1040449725718405270),(1665,17046634551),(1666,968384434158952568),(1667,206716306792489),(1668,9335137992517186986129),(1673,1148536666665377993),(1674,1004420928095117432),(1675,15436079224),(1676,2454434027395512070339127830323204),(1678,544992733543399456),(1679,1148557009174143198),(1680,9371959419221404950654),(1681,262471399174598936929398964252),(1683,983009019136208714960300400665),(1684,4464580457792821952520),(1685,10330505466592283009046),(1686,968361341193584760),(1687,1819512527466668073),(1688,1044962119425319062),(1694,8892402627247341117606),(1695,14362787961),(1699,1153061708514517214),(1700,1148557009375445182),(1702,126454038732824),(1704,10330559509787811454981),(1705,43525757233651234675826708),(1707,1153061706769293471),(1708,1135029716073299998),(1709,389329884951174371177438968872876080513038),(1711,972895730301067399),(1712,972895730502393991),(1714,1148556456263868446),(1715,3726521559055132393513),(1716,1071984270166909129),(1717,1148550411634532553),(1720,1139532215585316984),(1721,77380661380308376600780976),(1722,1040453574143418569),(1723,391225323583352351512965881876),(1724,1085487370991116408),(1726,1148557008704381135),(1727,122408425186410819356295234),(1728,8228216240753963761694),(1730,13577871053491706396720),(1732,262463237929012188375112933380),(1733,29319919473846178935898120),(1736,11807303344999421419545),(1737,2292179711696774801765023678332960),(1738,70125667467949770584162437),(1743,1080995317645164735),(1744,9445881515601102094542),(1745,8191327264457543311495),(1751,42041723942457465297727444645611544721),(1752,871608923411475773052359835680),(1753,126458065264724),(1754,1441184869127495697),(1757,1148538315999994054),(1758,1148550411634417862),(1763,122113314206249756928679968),(1764,1134990674685763605),(1765,1148550411634614491),(1766,4464621025928227135520),(1770,7933059319581075726472),(1771,14647012049144898576388),(1772,14093884491596093440062),(1774,1585320400987488287),(1776,9445818464107209556049),(1777,99136086640974748669124625),(1779,12544240884268099248148),(1780,65289927296000907242143879),(1781,1531276106215890964),(1782,27808430103891370167156756),(1783,10330415389101976133654),(1784,1261061223655587860),(1788,77380144799411771899830473),(1790,544997683828957251),(1793,1148541614467506329),(1797,169330495365149),(1799,16912252980),(1801,16913186937),(1806,118761685901462),(1807,9408979015306290380975),(1808,1441185968370737169),(1811,534855082711522775972787028022),(1812,1441205210763886623),(1813,1040453574142976135),(1816,8191345248066774179987),(1817,1261048029516054545),(1818,13134536690777708732457),(1821,544758907139044796178082349176),(1822,999917328668999815),(1824,279807698175895001061283725344),(1825,841864514611965013709382451285),(1826,139650191573113),(1830,17047142521),(1831,1261023840260243476),(1833,1261048029516038161),(1834,1148536116775346377),(1838,62871706577752443885592712),(1839,72845344589573134576918664),(1840,1049465172316979241),(1841,1441205211233746973),(1843,1013431426018943123),(1845,1040449724912951449),(1847,279807698175895012607363776544),(1849,544992733073539092),(1850,8486204919017993052181),(1851,36572699452641923228180500),(1852,5313202787312552607806),(1853,1148518521434792086),(1854,1966243),(1855,139654083846256),(1857,1441214007192264721),(1858,76473450434699700238286993),(1859,66498483964537087903039633),(1860,15436021815),(1862,3579091735397427044381),(1864,977398225181523992),(1865,206716307120201),(1868,42540427899124553931712959405897261206),(1869,9445881514498435940514),(1870,29319845686869884097708052),(1871,12986944728737324982289),(1873,122406174453910658544091140),(1874,5172640919135090053105432059650231),(1875,1148544913673740489),(1876,131957436235919),(1878,4464440851152645595156),(1879,279252316035719188),(1885,1441185969176043549),(1886,4464580457792821968916),(1889,1261030437329993745),(1890,999917878961758355),(1891,2072663),(1892,1153061708514517182),(1893,557140118928181498678174949518),(1896,1157564208629399648),(1897,1153060607592603709),(1898,122113314269304002955354144),(1899,1260136399559269751729759626670037723579990020),(1900,139648178266136),(1901,983124),(1903,1585320401457225760),(1905,828762948294140054),(1906,707149264137011320),(1908,1441205211233648665),(1909,3136225748696426610713),(1911,12214796391),(1912,12986944723789791436832),(1917,126458870571104),(1918,999917878961954963),(1919,77380587593332633129058480),(1920,17047535737),(1921,954848886466486293),(1922,4462664967283202742408972254486662),(1925,126456051998774),(1926,2150175606465360032561456914800686),(1930,3726512548007251353632),(1931,117659958976566),(1934,122060220710935),(1940,107598235323379624643567657),(1941,4685743239839074213908),(1943,68010268698602296885616785),(1944,544992733677617184),(1945,314470926191611300160465256473),(1950,4381493223491685054086858595696774),(1953,89464975092337560468619289),(1956,1072087508048020365558646218760),(1958,1878047777884643353),(1959,76473450434700800018342033),(1960,77078356066364783855329440),(1961,17614238560735380151424580822902341649),(1962,10330559527381406785553),(1963,1441214007326769193),(1965,314468810091802611547632033836),(1966,1000352270494106862064731783193),(1969,479138676391014217953052519052876662013984),(1971,10921224654903010828329),(1974,435579043897361968613270922093486078681105),(1975,1819512527668027438),(1977,76473450434700800018800841),(1979,549710364621833916565937135761),(1980,1148544913472086175),(1981,725163654659670032),(1983,1531279404347588613),(1985,1441184868859109393),(1988,626464157218677831915835392145),(1989,2150158270771006118244576347389983),(1994,860288145685758111),(1995,4685720721840937345044),(1999,7637744768020833730696),(2000,17047396478),(2001,999917328065290387),(2002,1148557009375445055),(2004,169331569106989),(2007,9371648620262064889941),(2008,119998431797099967476572166),(2011,65289410570969868984828037),(2015,900799098364567561),(2023,983092),(2024,1441221702901375008),(2026,544997681345667104),(2028,508960090515554321),(2029,10330415394599735599109),(2032,139651399491656),(2033,1144000075715584033),(2037,3023169),(2038,7647018130937722546051923788955673),(2045,4464440851152444268564),(2046,1441214009675595793),(2047,631421964071222995437049077910),(2053,7342632904284024488068),(2054,187472437223453),(2057,17046634599),(2058,1387199400644091929),(2061,12987016787981905371153),(2064,1148557009174143191),(2065,12214853752),(2069,1013430327178879126),(2071,3726625148993857298452),(2072,229253879078941),(2078,1139528367697231896),(2079,101167351906367),(2080,62870636594532526574338181),(2082,72845344585069535083765900),(2084,2064598),(2088,1876182),(2094,139653412757606),(2095,68010194893611054184792209),(2096,574473095154568256077478568134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744469 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x380c3a487d912b5 0x342bc85bf0122 0x24603a85f90132 0xd847ab8ed30e29) (w 0x232c4638831116a 0x5c36d83e70eb2 0x1dec6be902103be 0x4434580750132)) (q (w 0x35446c48420818f 0xd8411c83051d7a 0x232c3d087cf1062 0x2a94081c68b0eb2) (w 0x31c4958a2f1b92 0x281a048c0910022 0x17e404c80c704ea 0x2463a4809100ea))) (q (q (w 0x239439b84951489 0x35f40068017124e 0x4403a8091155e 0xa7473d40178132) (w 0x5c439b8a6317be 0x299c07f89630ff6 0x298434587591196 0x34fc00b80110e8e)) (q (w 0x1d600b9049002e 0xff41998bdf1441 0x1d244d88aa31dd2 0x299c3b0836101fe) (w 0x29843d087fb1062 0x47c34587591196 0x1d1c00b80751236 0x1d600b90490022)))) (q (q (q (w 0x1e544308f6f1f05 0xb3402181130102 0x1bc45ef8f2910e2 0x224439b8a6304fa) (w 0x230441887fb0f42 0x284c34587591196 0x258c1b0874714ce 0x1d1c0c68f170222)) (q (w 0x1d482487490022 0xabc8244043802e 0x258c41888b50c02 0x1d6408188cb118e) (w 0x1d4021891b023e 0x1a2c3a38a1314ce 0x5c1c680170022 0x5e4596839e802f))) (q (q (w 0x1752021c3a90012 0x5c3c18075802e 0x2460c28aee8103 0x29fc00b85590b61) (w 0x4404080751256 0xedc18582a080eb 0x3d0c6a88cf50842 0x292411c8353187a)) (q (w 0x1f3c418897d1532 0x1a2c3ac88cb0ff6 0x1564014809986c2 0x1d427c8bd4818f) (w 0x108449a879081ff 0xd8411c8c3b04f2 0x292439f807d151a 0x1564014868b12fa))))) (q (q (q (q (w 0x20c43fd884d0ca2 0x1a2c3ac88cb1192 0x5c07f85d50022 0xf0c0ba8b868207) (w 0x3fc081857716ce 0x26207fc0750bf2 0x20c40188361061e 0x26634587591196)) (q (w 0x3532081c1191ced 0x1d400b80110132 0x2662ac80290102 0xf3c2108d891d79) (w 0xd8411c8119022a 0x1f3c4188a2f12a2 0x4434587591196 0x20400b85d51a9a))) (q (q (w 0x45607f85590052 0x24ac4a881031491 0x175407f80810022 0x1d408a8ea7002e) (w 0x1534152802e81ff 0x5c24c410381fe 0x30ec14e8bf4822b 0x4541b08a490056)) (q (w 0x24ac3ac88cb0ff6 0x3fc04080110d16 0x40c75380170baa 0x3fea07fc74900ea) (w 0x24aa081c9510232 0xd8421083e703be 0x1d644658831045e 0x31c0b341158d16)))) (q (q (q (w 0x175466780310ab2 0x3dc025878d0f76 0x323447681970332 0x20c401882650596) (w 0x8bc08a8d510ff6 0x1a2c3ac88cb0f9e 0x1efc1b08290818f 0x3ab40cb8e75021a)) (q (w 0x35443fd803100fa 0x1a2c3ac88cb0f9e 0x4344bf8a48821b 0x1d8406387490132) (w 0x3fc08a822f0ab2 0x4400b80750102 0x108417187908133 0x19442ac82a902ce))) (q (q (w 0x1fc43dd8ccf0096 0x3dc02589ad0f1a 0x23b465881970332 0x20c413282cb191a) (w 0x1f3c1178d510ff6 0x31c0818a48818f 0x5c08a80990baa 0x22d4465803101fe)) (q (w 0x1a2c0408759118e 0x353204cc01100ea 0x1d404c80811d4e 0xcac18584a88103) (w 0xac6698421046e 0x17546468a2f1202 0x20c4117825904ca 0x1d6446587fb0f9e)))))) (q (q (q (q (q (w 0xae2ac80290d16 0x464727814d1185 0x10841f381df12a2 0x20c42bb822f06c2) (w 0x1a2c3ac88cb0f9e 0x3fc04c80810056 0x1d24008801700ea 0xac00b848e8057)) (q (w 0x36ec2228b868057 0x118c0ba81b50b7e 0x5c0f340758af6 0x66c7ff40178056) (w 0x9041f3896115aa 0x1d847ea8f57045e 0x1d644658831149e 0x4400b8a590d16))) (q (q (w 0x20600b8db28057 0x174c6e68e6b146d 0x293c1f384130336 0x5e4015801714b2) (w 0x258456a82c48057 0x2040158f310482 0xd84527876102f2 0x4400b8a590d16)) (q (w 0x3d24034878e8057 0x3ba403884a90216 0x1f3c1288fdb1062 0xd041e587591196) (w 0x29c0c282a280d3 0x204034896115aa 0x29543b0802b1232 0xd8452789f5141e)))) (q (q (q (w 0x231c45a88cb1062 0x5c52c868b0eb2 0x16c448c402b8022 0x232c418802b0086) (w 0x27d42ac868b0eb2 0x4452c8361149e 0x31944b0402b802e 0x77c088836107ce)) (q (w 0x20c4701891914ba 0xac34587591196 0x5c0088a5913ea 0x5c108402b8e92) (w 0x1c2440d40178056 0x329a015cccb1de2 0x10e49e8a4908f6 0xc2a888d5087d))) (q (q (w 0x12c76f81650186 0x20e43de826d040a 0x230457c88cb0f42 0x10fa025c8c91116) (w 0xaac2a888d50b4a 0x232c3d080030226 0x2a62038c8c115f2 0x174c040cd491ad6)) (q (w 0x1e5415080490412 0x232c3f183e70096 0x9b4464888b0056 0xaa2024c57d0052) (w 0xa440280490002 0x29d2000c7ef0afa 0x1542024ca7f0852 0x9ec1bf8edf087e))))) (q (q (q (q (w 0x20411382c70ba6 0x5c00580430002 0x232c3fd81ff07ce 0x1c40e188c115f2) (w 0x12a441c826d0056 0x1d64464888b1996 0x441208d1d079a 0xfac1fa88050faa)) (q (w 0x4122000c57d0052 0x10a4524404b85a2 0x44347801718e6 0x35ac2cb854c8133) (w 0x26404085d31d1a 0x1d14024804b0002 0x15f41f380170016 0x90468e400180ba))) (q (q (w 0x90458a4081876a 0x9dc04086790092 0x17400880170796 0x9ba000c3e70002) (w 0x1d6403488c115f2 0x1a60088017076a 0x11ec6a48215128d 0x12c6b58f0b1532)) (q (w 0x1a433c80990092 0x15f401480170016 0x9c21c40498022 0x1a6008857d0e7e) (w 0x61f380010092 0x33cc172847b125d 0x1263b087791a92 0xb140c084f700b5)))) (q (q (q (w 0x24ac0bc82550456 0x3564503897312a2 0x4a040c7610092 0x5c412a8ccd160e) (w 0x25044b187790672 0x2044fb90491236 0x92c68e40818016 0x355a053c3cd076a)) (q (w 0x2a6478589690ef2 0x19e404c804b1ad6 0x31e2be80170022 0x744024839f140d) (w 0xff40a68333044e 0x944182892305be 0x1e840c689b1023e 0x20441887cf0ff6))) (q (q (w 0xed43ac80a71196 0x5c0058761018e 0x442be802907ce 0x1a402e40018002) (w 0x35ac4fe40018002 0x35ac4c2404993e6 0x2a64026896880bb 0x251c3068f76809b)) (q (w 0x25a44908a3f11ee 0x63a4800080d3 0x17e43ba86f317a9 0x31e00b877d03be) (w 0x12a000c00107ce 0xf9c00b80010e8a 0x124449040018e8e 0x3b2207bc74513fa))))))) (q (q (q (q (q (q (w 0x19e4063886d0efa 0x20207fc0170022 0x1084774824b0482 0x20c4081c017076a) (w 0x1d1c00087591196 0x30344ad410d8e92 0x2dac4fd411589b6 0x1a437882a08233)) (q (w 0xaac08c8f291732 0x1b346a3875f0b3a 0x5c00587790e6e 0x1e843fd87470052) (w 0xf14460889115f2 0x20c420d83c704da 0x400887591196 0x54e6b28a0680d3))) (q (q (w 0x4540a980690ba9 0x3ba435b824b0482 0x232c41884210016 0x1a600080110eb2) (w 0x1834172847b05e9 0xed4120806902a6 0x1d6446588310842 0x400b800b0ec2)) (q (w 0x335415d4069821a 0x1de453f410d99ba 0x1d240344115889e 0x562ea801480d3) (w 0x258c4fb84090205 0x1d2453084210482 0x1d6446588310207 0x1a63a3800100d2)))) (q (q (q (w 0x9040058c9b1311 0x25f408180170ef2 0xf2c08a80091dd2 0x232c41884210836) (w 0x400b80110eb2 0x1a603483030e8e 0x8e44808be70aa5 0xb0450381531c42)) (q (w 0x40e210841b078a 0x1df45e481890a71 0xf4c08141638bf2 0x400b800b018e) (w 0x3cc2063c01100d2 0x406384990012 0x246c5708f308013 0x248248f170436))) (q (q (w 0x5c3be87470002 0x2a62004c74900d2 0x2433c8b130e6e 0x35ac04c40698022) (w 0x1a60048069002e 0x20a459b859b0a7d 0x29d44b482410842 0x19e400080170016)) (q (w 0x2922000c0110012 0x17404ccd6b0e6e 0x176008868f002e 0x12403484090002) (w 0x243478679002e 0x1d1c09c40018022 0x400880090d0a 0x12608689fa8003))))) (q (q (q (q (w 0x27c2000c7490001 0x122c00c8269012a 0x5ec2048da31dfa 0x27f42fc85bb0aee) (w 0x19e44368b1318e6 0x3fc00b877d0022 0x2eb2034c0010012 0x372c0248a39017a)) (q (w 0x2c03486f3031e 0x44342868f0cce 0x1d1c07f80170efa 0x122a000c0010012) (w 0x1d2400040099526 0xfac01588048003 0xff44d880808093 0x127a034c0290ec2))) (q (q (w 0x15040bc857b1e7a 0x10c0f286a1013e 0xa5c0248d27007a 0x240403481ff0952) (w 0x1054208873712a2 0xd441af80290016 0x232444587cf06b2 0x230457c8e0b04de)) (q (w 0x34a2021c8cb0f42 0xac040811f00fa 0x1d1c01480170076 0x382c13788c91116) (w 0x232c3d088c115f2 0x202034c0110eb2 0x2f5204ac24104a2 0xac01d40c78e6e)))) (q (q (q (w 0x9bc464888b0482 0xae3ac88c115f2 0x1024497847b02a5 0x178c1ee820c8077) (w 0x232444588cb0fc6 0x38d42c389f281ff 0x40e4fd8a071272 0x436546847b1289)) (q (w 0x206c652881f0c41 0x230466581c301fe 0x3fe3ea88c91116 0x3fc0408ce90099) (w 0x25403480710f2a 0x1bc41378e0b0ff6 0xf1c208827d15f2 0x23ac64a883d1ede))) (q (q (w 0x1d6446088cb0f42 0x40088351002e 0x3fa026c7470052 0xec038c02b00e2) (w 0x3dbc41e804d082e 0x23ac20883c7192a 0x382c1378103021a 0x1d1c01480170016)) (q (w 0x232c3d0800106a2 0x1d64460889115f2 0x4408a80150022 0xee0638747002e) (w 0x214a026ce0b0ba9 0x1de477f403b8076 0xd7c47b85411532 0x199c33c8b1318e6)))))) (q (q (q (q (q (w 0xd3c00b80110076 0x26b462d403b8002 0x2061c889ef0f2a 0x10a01dc7490075) (w 0x254034404387ce 0x382c021802b02a6 0x26439b8a070e7e 0xa401d8001002e)) (q (w 0x1d6446587a10e8e 0x23d2015d0510022 0x1cc4249853b1e52 0x12f400986cb1ae6) (w 0xd3c00887790ac6 0x10e00b86f30002 0x10440348d6b1491 0x10c54688eb082e))) (q (q (w 0xec1af88911c16 0x230446587a10056 0x400880170eb2 0x1a4038815280d3) (w 0xf1c7b78c951076 0x2a344758411082e 0xec705826f0086 0xd441af87470052)) (q (w 0x2be446587a10002 0x443ac88c11122 0x1d1c00880150056 0x26d451c40158056) (w 0x1344ee8f290316 0x79c4788a6316ae 0x5478b804b2092 0x23043d088910056)))) (q (q (q (w 0x2c1af87591196 0x1944000834f0022 0x1d1c00b803b0de6 0x1d2400b8011022a) (w 0x1a1402e8138802b 0xec2be802b8022 0x1ca45034015802a 0x11fc17b852a8077)) (q (w 0x10e2fc87371202 0x15fc24285b50781 0xd3c25180430b3a 0x4008835f0efa) (w 0x2c00a80170342 0x10c00485b68087 0x3aea004c015002e 0x4340ef811907ce))) (q (q (w 0x1df40058009151a 0x5c00a803b0bf2 0xee2ea8e0e8013 0x232c46088310011) (w 0x5c0c7803b0eb2 0x263a38139002a 0x25442dd8e351491 0x23ac1e283cd0582)) (q (w 0x230444888cb0f42 0x1c7c7308ce28077 0x16f2021c63d08ee 0x29242dd8df90b3a) (w 0x24044be85430086 0x224401d85d51532 0xd3c00588c115f2 0x441af80170efa))))) (q (q (q (q (w 0x542fc80090002 0x1df42fc8d470eb2 0x1752004c017002a 0x1e8469388011362) (w 0x2b843ac88cb0f9e 0x86c088903d12c6 0x2478b8a132092 0x1df4000835106b2)) (q (w 0x1d1c0148011002e 0x1cdc5414001802a 0x19e4342802b1532 0x1d243a380110002) (w 0x3782004cdb30003 0x25844778ddd06da 0x2d5c20486b70d9a 0x2c1f384010eda))) (q (q (w 0x11ec49f40158ef2 0x544b08a4d1d76 0x10a43b783e70812 0x1bcc00587790baa) (w 0x20c4464888b14ba 0x293c00487591196 0x27d40008011002e 0x1d7a00ac7490002)) (q (w 0x265c00984a70676 0x2f2421485eb1d36 0xae6e586f30efa 0x544fa800914ba) (w 0x1d24000800b002e 0x5c6b582108013 0x19e4529868f146e 0x600080110012)))) (q (q (q (w 0x2152004c28f0eed 0x5346eb856f0992 0x5603c848c8023 0xee04380931155) (w 0x10e00084611a99 0x12e2ba829905cd 0x136493825b122d 0x174c306876b0096)) (q (w 0x12e2a680010086 0x357a021c0430a99 0xa6400780072016 0x39f4000840d0aea) (w 0x10c2e9804d00bb 0x24742a6804b1aae 0x2021c54d00ba 0x12a46e3404b8e72))) (q (q (w 0x1c6c3f0879506ba 0x348c0c984cf0216 0xa419280110486 0x1f3c41885590722) (w 0x231c45a884d1196 0x2ea46e6858f1bfa 0x1cc03588c91116 0x1d64128851b03d2)) (q (w 0x42a4802f0023 0x22a4000874107be 0x153402587871aae 0xf7a017c0431676) (w 0x22a412885d31b9a 0x139a017c043005e 0x20c41828ebd029e 0x10e3ac88cb0f42)))))))) (q (q (q (q (q (q (q (w 0x371c1f380090951 0x10c08587e10f2a 0x20c40f4806b00e6 0x1d6446388b51196) (w 0xbe0178efa8013 0x395439c87871b41 0x375459340438002 0x5e4051843d0ad6)) (q (w 0x14aa026c5730532 0x186c2ce85571e0a 0x35843ac88c91116 0x17602684410ae6) (w 0x172034c73d1421 0x39f4034804d011e 0x1d045c380430ba6 0x80c72a87870e22))) (q (q (w 0x42a6802f0e72 0x347c4f0402f9df6 0x10e00084a509fe 0x1224021839101ed) (w 0x10e01780010ae2 0x14ac05282871201 0x5342b8805d831a 0xa1c4a640699492)) (q (w 0x25bc7198def11fa 0x15342ca8069148a 0x2cec3ac88cb0f9e 0x13d44c1814d0086) (w 0x122425284ff1a3e 0x1d0401780010ae2 0xb401740438002 0x2782021c0430002)))) (q (q (q (w 0x1cf451440698096 0x21e39c892a80e3 0x23e000806908c2 0x29246ab801112e5) (w 0x1524025878714fe 0x403480431aea 0x12c5574011811e 0x142400440118022)) (q (w 0x29244b9805d0472 0xe440148a2f155e 0x5342ca85710ab2 0x35d400087391306) (w 0x118400887391256 0x1c4000804300d2 0x1d0400080431aea 0x2d4c41040098002))) (q (q (w 0x15cc1d383af164e 0x2f52008c00b1caa 0x2419f80010e72 0x1ce4557400980d2) (w 0x1f47a48eac8087 0x375c1e3880080bb 0xf415e40719a32 0x2bd412b822b058a)) (q (w 0x1c44b981530f7e 0x42c582835106b2 0x3f6c7f6805d029a 0x14ac1288d2b1d5a) (w 0x15641c8802905be 0x1f3c347892b0062 0x245248d071196 0x1a439c800108c2))))) (q (q (q (q (w 0x35d45ea403d8002 0x29fc0008739007a 0x43a080010e72 0x14241438950807b) (w 0x65c16189010462 0x23243e7884d14f2 0x14c403e8d071196 0x156430985491256)) (q (w 0x260c0a685710012 0xe4439c84a508a2 0xf4000806908c2 0xf401687391492) (w 0x4dc16d40098002 0x17609d8018807b 0x2f52038c2b30745 0x9046e68aaf067e))) (q (q (w 0x29fc3b08d590ba6 0x242fc80690096 0x174c6e6804280d3 0x3562021c0010012) (w 0x1d8402182410e72 0x9a021c0090002 0x26dc54640278e7a 0x4c01e873d078a)) (q (w 0xf3c1a88f8a807b 0x232c41880a71d76 0xf44a885a10eb2 0x90430d87090b3a) (w 0x35645528e9f1202 0x17e42e987611256 0x4c0218739097e 0x400486090c06)))) (q (q (q (w 0x232444588c104da 0x1d04034868f0eb2 0x1944164403d8002 0x2a345ea815504fa) (w 0x1f43b08d590e92 0x34ac3fd84770062 0x42c46587cf1fb6 0xf43ac8ead0e7a)) (q (w 0x2439c80690d1e 0xf412880270002 0x9e03480010ab2 0xc6000873914fd) (w 0x9e00485f9004e 0x401ec7391491 0x39ac5ea4043804e 0x9c01e873913c2))) (q (q (w 0x118c521403d8002 0x401e8086811f 0x12840ac802e807b 0x34a40a6806519fa) (w 0x14242ab81071d7a 0x222c30d861f0b3a 0xf42e987591192 0x4c22085730bf2)) (q (w 0x400486090c06 0x11347828144805f 0x125c590809b09aa 0x15cc2318cfd093a) (w 0x199c22e800b0882 0x40218739005e 0x2430486030026 0x2f52017c03d031a)))))) (q (q (q (q (q (w 0x41c75e814d19fa 0x222c30d859d0aae 0xf42e987591192 0x10c22087390ae6) (w 0x2430486030026 0x1cf463e40878002 0x23c58940938002 0x21c04985330e7a)) (q (w 0xbc02185730882 0x182430180130002 0x8a4363402f8012 0x3c1429a8de88087) (w 0x11042e5801116ea 0x360449788df0ae6 0x1d84122824f0476 0x182430180130c1a))) (q (q (w 0xbc3a040118016 0x24000803d0022 0x242fc8031004e 0x83407d81c28013) (w 0x9e0628011841e 0x3c02017cfaf14bd 0xecc72640318012 0x3b640188009007b)) (q (w 0x4cc44f40878012 0x2473f408f8252 0x138c5c88b868127 0x167c4ba887d156e) (w 0x2ea46e685850a2e 0x15645588a3314be 0x222c46587cf0012 0x231c45a85251192)))) (q (q (q (w 0xa241c340958eb2 0x175c5e587e90fc2 0x1d0c04a4099823a 0x282c3034095810e) (w 0x29652280091496 0x2945da8ed70c3d 0x33c4694811d0082 0x291408f89230a2e)) (q (w 0x2451b8a0b1496 0x2be446587cf1062 0x1494464888b1182 0x2963ac88c7116a) (w 0x1d0c558802f1751 0x232444580a5012a 0x25600480870eb2 0x36c4052c7371435))) (q (q (w 0x297c2ae887d156e 0x25425f80090ab2 0x231c45a8525109a 0x222c5d4858f1bfa) (w 0x21c6e687591192 0x12fc6fe8dcd0c0e 0x14944658831012a 0x39fc3ac88c7116a)) (q (w 0x2560048fe10012 0x29e14c81790355 0x2ada062c50101e1 0x31e27180131722) (w 0x167c2a8887d0279 0x95c72f80c70a9e 0x240c2ae828b12ea 0x9bc00485591552))))) (q (q (q (q (w 0x3bc408f88c115f2 0x1e403288c91116 0x1d6408f8d290e86 0x95c72f80c4818f) (w 0x21c0638212818b 0x31204ac009012a 0x2547f040c78516 0xbc2a740958012)) (q (w 0x1d644608af90e86 0x25400480871e06 0x15a043c0090426 0xac40318f950432) (w 0x23c0c180cd0756 0x2740b98299014e 0x14bc00940578016 0x18e1458e5f018a))) (q (q (w 0x25d448180571c89 0x24b4117824104a6 0xa641cf40578012 0x21c3a18056811f) (w 0x7dc0e384ba80af 0x3360c28906812b 0x15a07bc0091fc1 0x3f8a02bc08704a2)) (q (w 0x21c02b87430012 0x289439b8ab680af 0x15e02b80090e86 0x2e445c3860b1265) (w 0x21e00586d10da6 0x2a3a07fc009156d 0x292c07f87371e52 0x1d6446088910012)))) (q (q (q (w 0x3a6202bc74300ae 0x411400940ff8016 0x24cc111860b03de 0x2e541f0840501a2) (w 0x2c5c88257030a 0x2e143058c508207 0x95c0c2852f01a6 0x279c652410d8016)) (q (w 0x231208ac5e10c2e 0x2e429d82db0eb6 0x314c1fd8b228233 0x40c08c80128273) (w 0x4660058b91021a 0x43408c85cf0025 0x5e449441199722 0x7642588ab88277))) (q (q (w 0x14140798f9f0252 0x27418e81fd03f2 0xd9447f8261016e 0x187a09ec2f3069e) (w 0x211c4428bd70996 0x158438d41458a36 0x212445a888b197e 0x20ac416882f0de2)) (q (w 0x5142108435166e 0x1cdc494813d1516 0x184c09d8c8f07c2 0x9040ff826d0a36) (w 0xa64494413d8016 0xf9c09e897082a7 0x54c09d839f0812 0x362c178823e8277))))))) (q (q (q (q (q (q (w 0xd5c0ea88010bc6 0x94428d85a50b3e 0x2a2c00f8144827b 0x4f20a2c2510e6e) (w 0x5140a681f506ba 0x47c1288c891456 0x32e44580ca828b 0x596415882f0f92)) (q (w 0x59421083ad0279 0x162c0488970827b 0x59418280488123 0x2cdc1fa8251023e) (w 0x26943e7888f0f8e 0x126128811f1246 0x20c43d083051b11 0x362c44780731456))) (q (q (w 0x51402482050c3e 0x63408f82510122 0x1524309851b0276 0x4f2024caad0b3a) (w 0x4ee08f82511912 0xa450280491569 0x3cca024cab30ab2 0x116a09ec5e10dc6)) (q (w 0xc0c32b41458dc6 0x4f40ea8ee31c82 0x61481f82511912 0xa408f8a2b12e2) (w 0x2ef20b8c5590722 0x5e406641898bc2 0x275471e8ee4819b 0x1cdc36a8b891a2a)))) (q (q (q (w 0x23c20283ff172a 0x25c43c28b9104aa 0x16740b880cd1252 0x1d842d2859f0c26) (w 0x2c23b83910092 0x3fc04388fe819b 0x1f2454b8a8b1ca6 0x20a441586dd003e)) (q (w 0x206c0ea8ed51c82 0xe44014813d1912 0x1d843c28a2b0ab2 0x614128811f0c26) (w 0x2a5c159881c810f 0x25c404383e70e96 0x167c2ce80cd02a6 0x11dc1c880490b4a))) (q (q (w 0x7544248bcc810f 0x187c0c483c7110e 0xfe408789eb0482 0x167c28d80870bca) (w 0x1242ac80290b4a 0x21e55684770722 0xbea048c0911495 0x61c7ff40cd88c6)) (q (w 0x10240c2860d04ae 0x3ff47f58588827b 0x1b6c09e88ff02e3 0x2ad44b8860d180a) (w 0x248a048c6130122 0x1f3c3d08af9085a 0x362c44788851062 0x61e128811f0c3e))))) (q (q (q (q (w 0x2be43e4811d0331 0x7d4414882b1bae 0x206c42a81d51b8e 0x62608f82511912) (w 0x6242f1850f030d 0xe4401485490122 0x2460c68a2b0ab2 0x1eb4383865110a1)) (q (w 0x941fe80af0652 0x138c4d8830501c6 0x20c43e787a10f66 0x39bc45c887d09e6) (w 0x1b6c1b285210b12 0x183409e877711fe 0xe4401481db12e2 0x291c55a8a2b0ab2))) (q (q (w 0x2441f38251023e 0x2cdc1408388815f 0x108c5ff88291bae 0x21540ea8b23192a) (w 0x94408f850f1992 0x75464a8bfe8317 0x61c2f18205194a 0xfac1fa81978316)) (q (w 0x47c1288091015e 0xe4401485a50b3e 0x24a40438a2b0ab2 0x2460438a470212) (w 0x2bb4469850f03a9 0x2be6448ba51656 0x1aec36e80ff152d 0x20b445a871b0e32)))) (q (q (q (w 0x178430a860703aa 0x1e144b88185015e 0x184c2ce8c891456 0xe4401485a50b3e) (w 0x47c04887610ab2 0x1aec0a240ff84a2 0x1476a875f1036 0x94430f888f1062)) (q (w 0x219c54540059456 0x24cc59b8d151296 0x23fc76a83031052 0x143c290881b1646) (w 0x28ac2ac83910052 0x75466841458016 0x51400285e10c0e 0x291c515878512e2))) (q (q (w 0x167407f83ed07ee 0xa42d2859f0c26 0x1d8404385590722 0x3fe128811f0122) (w 0x17941fc8a2b015d 0x167c08f825101fe 0x15641c880290b4a 0x42449440918122)) (q (w 0x21c0488a4701ff 0xc1420f4087955a 0x20c43e787a10102 0x223c03580730123) (w 0x94408f861f1b16 0x1f3c0408dc68337 0x1ac039819f9062 0x146c30f8d8b111e)))))) (q (q (q (q (q (w 0x7aa0d0c251023e 0xec4d1803701a2 0x10ac0e381c90032 0x2e41a781fd03f2) (w 0x138c27889d51c82 0x2e4412b81a110fa 0xf144e2897111fe 0x184c2ac8ba50276)) (q (w 0x1245508251023e 0x169404389ef08ee 0xde005859d0b3e 0x20209dc4111821) (w 0x6540cc8f6f00e6 0x22e441887cf0846 0x21f4278813b0fa2 0xfbc1f8819b0ba6))) (q (q (w 0x944550858b006e 0x184c2ac818d023e 0x27bc2d2859f0a92 0x11dc024851b010e) (w 0x3447728f88806f 0x2c1a789a30856 0x1fc10c8b248277 0x7e400c81830856)) (q (w 0x183471883c502c2 0x4ec44b819b8016 0x3520d0c60d1c62 0x2c05880b7181a) (w 0x2124445822481ab 0x20a4415882f15f2 0x68420d81a3824a 0x38c406a813b0336)))) (q (q (q (w 0x23fc7bd860d02e6 0x16742ac89c512e2 0x24a45508ab503b6 0x4ee01b808713de) (w 0x1f5460e87e3004d 0x138c2f1809d111e 0x75447f8055100a 0x184c1a7836506ae)) (q (w 0xf2c1208aa103b6 0xc945ed8994804f 0x2be445a888b0e36 0x38a4414882d105e) (w 0x32245d283cb004e 0x156120851b08ee 0x108420e83c7004d 0x4ec12080550346))) (q (q (w 0x24a455085a50b3e 0x21c4f784770092 0x38ac7724027806e 0x33345ca830116fa) (w 0x5cc03f8f791776 0xfc44b8860d04aa 0x2ad4494802707ce 0x11dc2ce8049006e)) (q (w 0x2ab404390230016 0x20c45e080f2804f 0x223c12b85350172 0x3f6430f8bf911fe) (w 0x3cc0e4852c806f 0x14d405c812703f2 0x5c45fc88ff04ae 0x143c4ea803709e2))))) (q (q (q (q (w 0x472024c00b09c6 0xddc4148cc715f2 0x7545918dc703ea 0x167c652881b10aa) (w 0xf2c08f8c890b4a 0x12202ac2511dd6 0x178c0c340499722 0x143c02489710277)) (q (w 0x167477583c500aa 0x1265238aa104a2 0x664491811d198d 0x22e445887cf15f2) (w 0xf2c20888010e32 0xfa41f78251023e 0x8c0108b4682e3 0x56c3e687950332))) (q (q (w 0x303c100881302a2 0x94408f8171158e 0x206c64a82008043 0x842878cc90047) (w 0x25c430687770db6 0x1241f383ef07e2 0x47c1288ab51542 0x28144f785a50b3e)) (q (w 0x24a40448e888043 0x28140108ab5148e 0x2ba010c027010e 0x16942cf80550bc2) (w 0x9e1f98251023e 0x2ab404390230041 0x20c43d083048043 0x19412b80628093)))) (q (q (q (w 0x5c62f08c76810f 0x25c404e8b9100c5 0x8bc129824111fe 0x2e5414a8e888337) (w 0x291c4ea8435167e 0x158c2c384531516 0x1d3c55a87370ef2 0x6860058021140a)) (q (w 0x394c0cc808711fd 0x201c28580dc810f 0x20bc44783051646 0x1f1c3e687cf166e) (w 0xfe44b88b91010e 0x47c5158aa107da 0x68e7a6882881bb 0x1e444783671881))) (q (q (w 0x142c4058d8b0c3e 0x3dbc59187b51afe 0x3746448eeb0796 0x47c5158aa10e1a) (w 0x212c04c848280f3 0x1f2c2288b3715f2 0x614043856d0f8e 0x174c2f2861512e2)) (q (w 0x47c5158aa10b4a 0x2cdc80a83268133 0x5a43e3821f0182 0x275408f8185010e) (w 0x2c13882b30dea 0x235c3e780ca81bb 0x1084377876511b2 0x3744b881650197))))))))) (q (q (q (q (q (q (q (w 0xacc37a89d50d96 0x2643a58a9704e2 0x3bac1948b950e1a 0x11ec55a807907ee) (w 0x28ac40d88ad0342 0x167c2d280211542 0x1d2c06540998016 0x2e444b885e502ca)) (q (w 0x1c3440d88ad0132 0x1e41fb8a2b1542 0x840d0847b156a 0x5c4005859f0b4a) (w 0x6342c5807907ee 0x11ec55a85490c26 0x16940108a470342 0x23a04cc00b0b3e))) (q (q (w 0x42065c17907ce 0x234c46c832f0fc6 0x4617186eb0272 0x1ba457640dd8bca) (w 0x345a09cc5e10a16 0x68423d8ab50766 0x29a0b8c00b0042 0xdbc1588ee5012a)) (q (w 0x9540478405172a 0x24a2047c00b02f2 0x24a204ac09902e2 0x23fa04cc2510336) (w 0xd3c062cbf9018a 0x1e7441484231b6a 0x167c6528b23192a 0x47c5158aa10b4a)))) (q (q (q (w 0x49c0b441719af2 0x14441598bf911fe 0x223c3a5861f152e 0x620cdc00b0bc2) (w 0x59c0e1c2b101ea 0x30c4020881d0f2e 0x1f3c02481991246 0x275436580bf0336)) (q (w 0x2e446bc817109c6 0xfe41fb8971030a 0x2a842ac83e707da 0x47c23d8ab50722) (w 0x167404c809501fe 0x74600581a10042 0x7566528c951749 0x1cbc28886db15d9))) (q (q (w 0x20c4210834f06ce 0x35e44ea819b0d96 0x26438681851722 0x2ad42f084e302b2) (w 0x26820cdc00b08f6 0x61c274851106ce 0x1ed4405819b12e2 0x7542f08ba50796)) (q (w 0x2ad45158aa10e1a 0x744644847708f6 0x26404a80ff023e 0x66e00581a10042) (w 0x35e41a783550189 0x2c9c36580be818b 0x1544217849b1042 0x194020816701ea))))) (q (q (q (q (w 0x20ac57c87c90332 0x31477481f51052 0x15640ff8b911af2 0x2c08f81590132) (w 0xacc36d8d3c81eb 0x441758a971342 0x3d44b885e5030e 0x167465287d70f86)) (q (w 0x1c342d2859f03b6 0x2ad41c88a2b1542 0x264644847708f6 0x3d600580ff023e) (w 0xcb44b88b910189 0x1bb43b288d30ab6 0x66c062c0f50bc2 0x26404a80ff03a2))) (q (q (w 0x840d0847b156a 0x1bdc54b40218016 0x2cfc3368b9503e6 0x114c54589d50d96) (w 0x199c39b87790ac6 0x845028d030016 0x4e4786810e812b 0x23c0658a9712e2)) (q (w 0x167c03c89290766 0x2645158aa10b4a 0x25423d8ab50b3a 0x1f5c65240798016) (w 0x25c409c85e50022 0x24a41d9808f152e 0x2a842d2859f03b6 0xba42ce80991456)))) (q (q (q (w 0x11ec55a807907ee 0x2c2a008c00b012a 0x1b343e380c10bb2 0x5a404389d5043e) (w 0xacc37a81851722 0x2eca043c00b023e 0x23e457688d908fa 0x17940b28ce70662)) (q (w 0x4408f808712e2 0xfdc04c8a2b1542 0x2e5404a847b156a 0xca42ad866d152e) (w 0x2c010866700f2 0x28142c38d028023 0x1e60058011148e 0x234c28883cb1011))) (q (q (w 0x17843748aed174a 0x23fa043cc8903aa 0x23e6bc8bf9018e 0x248c3df81c31039) (w 0x223c033806f0f9e 0x23c288861f1b16 0x17844ea86cb017e 0x2e446bc817109c6)) (q (w 0xf9c1f683f912e2 0x167404c8a2b0ab2 0x47c23d8ab50722 0x44523807901fe) (w 0x325444d40958016 0x2540438693174a 0x2643868a2b1542 0x47c23d8ab50042)))))) (q (q (q (q (q (w 0x44523807901fe 0xfdc06240878016 0x11ec07f8ab5010e 0x2640088a4700f2) (w 0x57452340118016 0x37c203cc0210022 0x198414e8f1d102e 0x143c09d89710c1a)) (q (w 0x118c494811f00aa 0x199c3a98a970112 0x2ab45158aa10042 0x21e03c84770022) (w 0xc4c1c385e90d65 0x38c38b80670f7e 0x1ec445a8199004a 0x20b459b8af90f92))) (q (q (w 0x13cc0fa88291056 0x1b6c01b83651ffa 0x4f460289d511fe 0x4ec4b8860d1722) (w 0x75464484e30a1e 0x21c50280ff023e 0x2a8401085a50ab2 0x11dc0088aad1456)) (q (w 0x8c652402580f2 0x1e52011c5a50b3e 0x5440ad8b5d1efe 0x2b1c60782011026) (w 0x337c6634037823e 0x47c3e787a11246 0x22e42ed8716810f 0x1044400808710de)))) (q (q (q (w 0x143c2ad80370796 0x1ddc08f86db0046 0x25c40fd860d1252 0x28ac55083f107d2) (w 0x65a011c3e7155a 0x47c2d2859f07d6 0x2a5c334855a806f 0x18340c28823155a)) (q (w 0x281407f803712e2 0x2a8401080250046 0x11dc0088aad1456 0x1b9c38b402380f2) (w 0x2f1c02a86410a1e 0x2cdc45a89291516 0x20a441680890e6e 0xfbc3a98421152e))) (q (q (w 0x1e45158aa10042 0x44556802306ae 0x19a40668a968047 0x281433380258ab6) (w 0x4455680210046 0x94502402380f2 0x199c0118ab50e9e 0x1e40088aad0042)) (q (w 0x2e44095805e8047 0x25c44ab81ed0af6 0x9045fc88ff1252 0x1e4011825304a2) (w 0x2c01086670022 0x82c0a787948023 0x3e22010cdc7008e 0x18340228e2b0f5e))))) (q (q (q (q (w 0x443e040238016 0x253c2d387c08023 0x31346af40118022 0x1d4c5028153081a) (w 0x296c7488929152e 0x42450240258ab2 0x2dd44ea40378ea6 0x266468983af1c76)) (q (w 0x2aca022c00b0ae6 0x3a8c10040118022 0x303c0ad811f181e 0x2c8c3eb80dc80ab) (w 0xf2c1e38139194a 0x16942cf810f07f2 0x9f41c58b9680bf 0x21e7a4888e80f3))) (q (q (w 0x25652382fd0ab5 0xfdc502814512e1 0x9c00283ed07f2 0x167455a8785015e) (w 0x2acc5158aa10c26 0x47c2d2859f04a2 0x21cc52d85a7129e 0x55c4f44005955a)) (q (w 0x2dcc1e583c7047e 0x1430689710ab6 0x9445158aa10ba6 0x296c04a811f0b4a) (w 0x2ab40088ab310e6 0x5345f08922800b 0x9442ad856f04fa 0x296c04a8463023e)))) (q (q (q (w 0x4454b8ab310e6 0x3dbc5ff4005800a 0x206c0c483f5040a 0x9e08f82510bc6) (w 0x2acc5568b4f0009 0x11ec2c340058022 0x18ac3c540998016 0x47c128827d168e)) (q (w 0x7e40e38018815f 0x1b2c05c813f017e 0x15045c8825713aa 0x23fc2a080ae817f) (w 0x47c2ad827d150a 0x30604a869b08c6 0x23fc2a080af0ab5 0x118c08f83f91352))) (q (q (w 0x2be04c8ab50d36 0xf2c6c583f71ea5 0x203c03b89a913da 0x9f408f825106be) (w 0x95c6d78012818b 0x2e446bc8523017e 0x215c42a40c78016 0x3146c586910a22)) (q (w 0x25c406388ff00ee 0x9445158aa1015e 0x2ad43868477023e 0x2a5c06080950132) (w 0x31c76188fe80ef 0x179441589710f92 0x26455a8077022a 0x167c5158aa1000a))))))) (q (q (q (q (q (q (w 0x169c4a7811f0b4a 0x21cc52d8a97012a 0x162ce80111566 0x3624737850f0311) (w 0xf2c1e3823f0382 0x47c1288b7304fe 0x2a842ad867506c2 0x23fa03bcaad1456)) (q (w 0x1d4c5428a050b26 0x19d4328811f04fa 0x2be4b8855b155a 0x253c2d2859f00ee) (w 0x1d2c55a8ab30b4e 0x44439800514b6 0x1dc01380ae80ef 0x2ab41b0874b156a))) (q (q (w 0x445598a2b1542 0x169c4a785a50b3e 0x9e002887314b6 0x253c03bc0992025) (w 0x296c00280950b4e 0x9c0088ab310e6 0x9e2ac804e800b 0x3b6c027c55b148e)) (q (w 0x2acc00880051252 0x3063068f78815f 0xc8a027c04f1565 0x98444888ff1162) (w 0x18f435d84df11c6 0x3f62062caad0d02 0xb6c1f888ff0ba6 0x1e147358625140a)))) (q (q (q (w 0xf14062875f0ace 0x2ab41b086131e2a 0x316120857b08c6 0x25c412a81730ff9) (w 0x44083854b018a 0x156c76d85a7129e 0x1449488e10af6 0x3162ce8ab3015e)) (q (w 0xd844148e290fd9 0x2a8443880c78482 0x2c32065caad0ab6 0x32c4b880cd82e6) (w 0x44057857b018a 0x2a5c00289291566 0x2ad47359022818b 0x44027809901bb))) (q (q (w 0x253c00289291566 0x2a5c0628edb0b4e 0x3161308b78809f 0xf2c1e381c11cdd) (w 0x7b447f852103e2 0x28ac2b4856b0ba6 0x382071c00b0af6 0x19d407140e18016)) (q (w 0x1d4c50281790482 0x253c2d2859f06c2 0x2ab40278edb0b4e 0x1449480af0022) (w 0x2ad4682856a81c7 0x38c4b881fb02e6 0x1449480af0af6 0x11ec77740af9db6))))) (q (q (q (q (w 0x2a84120805f156a 0x169c4a78ab31456 0x2c02780af1db6 0x71c7438d1480bf) (w 0x160409a80191c62 0x25c40b98119057e 0x1ec47f826100be 0x2acc008859d0cf6)) (q (w 0x169c4a780051252 0x152c08380af009e 0x1f546ad405f9db6 0x34bc42e84eb0fc6) (w 0x268457688d906be 0xf2c1e38c5311f2 0x90408785e507f2 0x7740b5801880f7))) (q (q (w 0x9540b988bf1f6e 0x26455a807b12e2 0x44c02f8a471696 0x2a840088559020e) (w 0x144948ab31456 0x169c4a785a50b3e 0x2bc386804f1db6 0x2acc2818010800b)) (q (w 0x291a002c0051db6 0x253c559800500ee 0x2bc0278edb0b4e 0xfd41f5818a800b) (w 0x339a008c50f0312 0x33647aa404f97fa 0x3b0c5fe8c2a80bf 0x1ee08f8afc80ef)))) (q (q (q (w 0x23fc1af81a30831 0xfe459f8ce5078a 0x11944b8806113aa 0x1dfc49489db16a2) (w 0x2bc2bb8094815f 0x7c64540af9252 0x10c1b48a8b148e 0x33941ec88ff038a)) (q (w 0x275459f86cb0a6e 0x2c3bf8b5108ca 0x397c0308bd88087 0x99414585fb060e) (w 0x47c7aa88ff1a12 0x10d440680e39252 0x15dc52387371516 0x2be49480af0086))) (q (q (w 0xfcc14e881d1409 0x9344d48c3907ce 0x2f42d58a4711fe 0x17ec12c8b910c66) (w 0x156a07ac3611252 0x339c4148b3711aa 0x24a408f80f512e2 0x3b6c0578aad06c2)) (q (w 0x3fe2ce800514fa 0x15dc04ac0951251 0x1453e8edb01fe 0x3940c28a0481ff) (w 0x1f343d8882f1726 0xd947aa80e58f96 0x291c47f8fbf049a 0x18cc28480bd0b56)))))) (q (q (q (q (q (w 0x4262fd82591722 0x23641a787cf1029 0x2e42e98dd911a6 0x11cc2d589d50c66) (w 0x17c47f826520be 0x47c32886dd0ce6 0x15946984115948e 0xacc11a888915b2)) (q (w 0x20c43f180208233 0x2f6c5a3886f050a 0x164408c8a8b086a 0x12fc5a2885b0b5a) (w 0x174c2fb8307174a 0x28ac550800514fa 0xfe45568761023e 0x863a78a05148e))) (q (q (w 0x40ac228814d17c9 0x18cc0098509188a 0x378a08cc26502de 0x462095cf551612) (w 0x4ac47f826520be 0x1cdc54586b9086a 0x291c08a8a970042 0x18407f811f03b6)) (q (w 0x2ab4084897107f2 0x29f44948edb015e 0x397208ac59d000a 0xd945fc88ff04ca) (w 0xc1c46980bd069e 0x1c5a08cc5d30be2 0x22d417f84c3099e 0x234c416858f0bda)))) (q (q (q (w 0x26cc47f836519ce 0x2a8453e859d0232 0x4d61fc81db1456 0x1b7454b82731ad1) (w 0x18408a81350db6 0x2ab4494810912e2 0x1453e8edb015e 0x6208ac0ff0b3a)) (q (w 0x3ae0758d2d1d96 0x35e13280d301ae 0x7240a480b30601 0x2e547c481f9038e) (w 0x35c00980b90732 0x2c1328b910b56 0x33c05880188167 0x2d02067c2651f3e))) (q (q (w 0x339c469882d116a 0xec06740d787f2 0x9642fd80ea819f 0xec093830081d7) (w 0x2e40fc81c70392 0x3440698b950026 0x9640c185ab01d6 0x392068c00b1722)) (q (w 0x9341b28f550a3e 0x96406888ff1f7e 0x3465238aad0bf6 0xd3c600814d0c4d) (w 0x27542348fa3019e 0x33e13285ab0c6e 0x41419e80070291 0x1e05c84ad0076))))) (q (q (q (q (w 0xe94146834701dd 0x3c0bf8ac5067a 0x33c25680b9000e 0xacc03089290b56) (w 0x375c0c9400784ca 0x213c42388bd0f9e 0x21dc42084b309a6 0xd5c17687b51002)) (q (w 0x3d32007c25d06ba 0x5540a78b370612 0x35c60088290dca 0x1ae421a800f19ce) (w 0x15642c687371516 0x19445238a2b1542 0x47c1fc8c8903b6 0x3440308971155a))) (q (q (w 0x3fc08a85771a2e 0x1453e8929015e 0x3d52007cedb0b3a 0x1c47f8365009e) (w 0x1d3c0108a05001e 0x3444b8806107f2 0x4542bb8a471a2e 0x16740578aad01fe)) (q (w 0x15240ed800514fa 0x2acc4948edb023e 0x1df40ce8012800f 0x74a007c2590286) (w 0x77c3bd8d7d1c3e 0x9643f285f909f2 0x3c55980218016 0x2ad42ce85f90fca)))) (q (q (q (w 0x3e0028a7d000e 0x1d4c502847b1565 0xee005818f152e 0x12cc284865109a5) (w 0x21d431b84f91082 0x1ac3f082650f1a 0x1cec67a88ff00e6 0x10d43e388470256)) (q (w 0x291c54586b9003e 0x156447287370ef6 0x24a408f81db1456 0x18401d8aad0bf2) (w 0x1c55a800f12e2 0x16740028a7d1db6 0x14dc18340079566 0x3e3bf86d70c6a))) (w 0xee2bc82631566 0x1a027c4912045 0x16740028a7d0076 0x77)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(2,968339897092644917),(3,7932807100407541899317),(4,17114521721),(5,163),(6,77078356133924826183819417),(7,626470505961059944355738157176),(8,153825244086824922074707079235743194013721),(9,14631420108),(10,18610672720312785016853357644136726537),(11,140203840405625),(12,9798992004),(14,227799103071303192964608630789),(15,15385039467770274029593),(16,77078356133921526977388701),(17,347130055963074230370526568023470703255592),(18,69521167628578774462038040),(19,4361096910708631735150440727617577),(20,7181353014),(21,631425893486005664243120357460),(22,123709488275657),(23,9371900838335818244189),(24,15436800121),(25,65289927016740892275294232),(26,1139543211977056444),(27,64987179102553211570806824),(28,39881505392322263802029134645243740201),(29,8892299003767605141557),(30,9371986439166143438888),(31,8560081975006121230376),(33,2821372337204835658501691874431106828177047577),(34,631422265933711505069895295096),(35,86441664369572614550798343),(36,1950087778729721876),(37,17114833017),(38,64987622022585859697745960),(39,8302034750494343159928),(40,7674638256168252833927),(41,118761685328007),(42,18777495586349679950226517213187350532),(43,532378297340395715772730220597),(44,85772108496929),(45,126457260597391),(46,959350843269857414),(47,279807698175840957865151111185),(48,86871620124705),(49,596752991296396552040602468392),(52,1148536110600233000),(54,67103316020892859875917896),(56,8523251547150365147176),(58,631421964108116497331585097881),(59,270238519308484625),(60,31133566403657354145243156),(61,4685855833679458459673),(63,631421964071191470239590359193),(64,1002816060207582233216747094020),(67,874017101762359521574786342920),(68,77077876478037715384999976),(69,84121834545192),(71,596752992809029566083107192848),(72,4828255631324067997756476463283233992992669700),(73,131955824730224),(74,76471937472867898883481641),(75,84121834528808),(76,9408979020803177259165),(77,110510113595432),(78,84122371432488),(80,110510650499112),(81,110511187370024),(82,9372085510109796147269),(83,64986515033277358788378664),(85,239480565289223000052339639271124001514186224976470036),(86,163351654735652733354998494077049144270861),(87,344405802881449665040073509160160871489589),(89,12756621791403424382033007208119448346993610064238086906617896),(90,76472860120872193237770402),(94,123709689569481),(95,344405802780025234902962684730427676172408),(96,1148544913002324127),(97,14647097636781151133702),(98,64987179102553213584441489),(99,8437762201608271202799785850773535),(100,21925111760864703105396965052742980491800378220680),(101,5132043877214267760898821809496084),(102,8523368657784315043993),(104,1551065097780413768293191586625680191031841768767293292569),(106,631416521322206814367288270989),(108,1085491219885859022),(110,9371986439169364926584),(112,42374274382315442493232827818394656888),(113,3122448733597168677083110629830136881614331944),(122,23112503773614113496623006935518649691373167779860),(123,118210922750024),(124,7969700589106730508421),(126,4169419053360532922393),(129,626470505591985433147398660241),(130,626459623230327427493937692812),(132,23112503773614113496623006934596280958640128958489),(134,72845713664078841734471825),(135,572010483016966175),(136,1148557008301383839),(140,2509137402433068120333685863977513669317951520),(142,1531270604227944453),(144,1071983720276877513),(147,62870525909568882736169000),(149,279805884086081215176118575121),(151,77077913344507014826090704),(160,8043753310768690602117),(163,544992735691186196),(165,954848892909838389),(169,833266544430874648),(172,132506789158952),(175,549700692145365843257385468049),(176,8117414155484079988869),(177,9408979020803848470743),(181,824246153520513171),(186,9408879927867479810249),(189,9445881507353758081184),(190,9408812373319756275844),(192,1148536115768320153),(202,10330505474288394600455),(207,4828265160725966722678205037456725824589840388),(210,12987079838376688607257),(211,569517405213601089508321861672),(215,534855083523314630902953484420),(217,628946084029577262529404018841),(218,72544072541028086879649945),(223,549710364511139938023779254344),(229,99136086636484343516962823),(230,1441182120549802009),(231,986374640124461203),(235,626470506219336878835113705648),(239,1148557008301646014),(246,532374972757682964120619630737),(259,11806425167262011088913),(267,1148519072331563158),(268,97318390079528),(271,132503030833192),(272,95118829854760),(282,128108608659496),(292,128108474212392),(310,548888),(312,132506789404712),(313,128108608430120),(325,132503030603816),(329,125905155432488),(332,101717107744808),(333,72543482182154138043023513),(335,2150098843603716459575852614696964),(336,2150190453584585897409895756611588),(339,381133200089176659812239535760146604113924),(342,12987079838376689000465),(345,127005875298344),(346,127004801294376),(351,101717039816745),(359,6789194543930004275240),(363,1080961229026328617),(364,3136225744847800369181),(365,66498484090637877402304657),(373,18611342099260499994968271632409772081),(381,1044962120432017448),(382,3726625148993387438105),(383,262472305979671133941301526556),(384,102266259734690),(386,11807303344999421444116),(387,1013432526134935672),(390,596752993362621062023832731781),(392,812155769086766438446113415176),(396,9408807863675432198297),(397,1139534415615606904),(400,4503239674595318867594980774559892),(413,105016045478050),(415,1148550411634270248),(418,76775645059170552631640265),(439,968374536339922984),(440,77076548127786584186790038),(444,5755924633535903899670),(445,574474001996506921287833665669),(446,534845108999723981187220381749),(448,18740564052032768300023828),(454,131955757621360),(455,69823399006939383589814312),(459,1396146123605008409),(460,62870599701049876713406504),(467,7969952819826344042629),(471,631415616694129672019758039197),(473,1040449723704746024),(477,1878035133500973082),(478,72845344589564887233036424),(479,16980295800),(481,1040455223679312073),(497,103915594154037),(498,138551150108725),(515,30528513220557678989090836),(527,1819512527802261548),(530,1040457421292879912),(531,2292159901028925901828540640501785),(532,1148557009375518910),(533,53198639737299335484858408),(534,254447438494006092497924071497315575320059724110684169),(536,99135754595081671299113028),(539,1148538315932745878),(549,122416283436329225825755142),(553,77380661434344975730393245),(554,257522661590296898781246423072),(555,9371648620261259255829),(562,77380144799410672119767247),(563,1040455223410811033),(568,77077913371533560258347208),(570,3726625148993387438100),(572,9408979020254092648649),(573,77078356138419626899161245),(579,9408875425917187055816),(584,1013431976378949785),(596,1783483730783207455),(604,1878056576125411401),(605,84122438541352),(620,53171412006145085447069421624235180036),(624,76473450412173454421926028),(626,9335137992517187469517),(635,999917328266616985),(636,631425893449107672498221351069),(642,65289927183388373549121576),(651,12987016787981436035104),(659,968358042658701432),(675,1148536115969646745),(685,16979525732),(687,3726656680787848798228),(689,1148557009375387855),(705,15385611444165678899273),(714,1013428127954034847),(716,1004404982089474194),(724,12986944719391476154397),(725,1013429776952729720),(729,68010194902618253036880031),(733,9408924968811555791005),(735,8855437073259546484868),(740,119687567112829833253822501),(746,2072628),(755,10330613552982870097937),(770,986407080079646870),(801,34155733486838724182671377),(804,118761685434463),(856,72544072545535533589348484),(857,4021840609816753848364),(859,1441205211233591313),(860,1080989262948409417),(862,77078356115907128467931293),(863,17047535736),(864,1639371844329504812),(865,1144033062675341433),(875,5192923329040788670459903332319352),(901,1144045712428351662),(910,62569327476838052316414088),(913,123709488226505),(928,1744948),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(975,3514653),(976,3547445),(979,3318025),(985,3547409),(987,84632186611108023470596116),(991,212945636025492529259076435972),(992,16979525716),(996,3449113),(998,3514649),(999,3547417),(1004,123709487833241),(1005,38386973855492673059938324),(1006,3547421),(1007,3383583),(1015,3252519),(1018,3449129),(1019,3481897),(1021,3547433),(1022,4868313155727798286914064020045970),(1024,1783483730447679532),(1036,3547447),(1040,8043748802220925706402),(1042,1148538315999994006),(1048,3547457),(1060,3449161),(1061,3481929),(1062,3514697),(1065,15436791929),(1072,175925014814737),(1074,33853944744784538091667500),(1075,9335083938325132976273),(1081,1745016),(1085,5192928284428313656703392140247197),(1086,2555846082063747991168796903096350),(1089,38387453493361539474243616),(1093,3514721),(1097,3481957),(1099,279256165802967060),(1105,1531274456545304595),(1106,572010482547023901),(1107,15436529784),(1111,508960090381336593),(1113,77379554458553868021375096),(1114,3481969),(1119,7933005263191407755399),(1121,1148541614534877334),(1129,4685968442362444513312),(1136,1040449724912705683),(1138,77078356133921527313391817),(1139,72846304000439192561197189),(1141,1387164214594281513),(1149,11363649242107258052628),(1156,8892371098750474723463),(1158,1753143),(1161,9408924968811891458255),(1162,8302025743298712903840),(1169,10330559516384881221654),(1188,4169419077550594138141),(1212,31133566511757490439618580),(1232,572017632325533727),(1237,7933005276386017091719),(1240,1387155418434150425),(1247,3394583748519789797396),(1252,77078356138432273430708344),(1258,119860593524856),(1270,4685927890723740713001),(1295,8560262138234951213137),(1298,9371972920119112179817),(1302,80273342496888),(1339,77078356133924276428005582),(1347,262474118076966323544475885574),(1365,1148550411634647238),(1373,1441184869798633501),(1374,34155733486817281222803473),(1382,5192928284428129117191315299475606),(1389,1013428127551529110),(1393,27807507699133690547486740),(1397,564565342824865011926733070377),(1400,1589824000480419869),(1403,1148519072331456662),(1404,3416405),(1406,4685743239839007055892),(1409,4685743240939995267092),(1414,1040450275608436886),(1415,9408812373322373521543),(1416,126451421356105),(1421,67101249760377172994998414),(1427,7933005284632488460420),(1433,8560262140434176327816),(1435,3416373),(1436,633897843965317322347839201425),(1439,9445872508949925167261),(1441,2793781),(1448,9445872500154771898583),(1451,1148522920622260386),(1453,29319845709414273399390228),(1459,68010268680581851062206621),(1467,176475643224084),(1468,64987179116064012466552977),(1469,13134568225872583925796),(1470,4462640200925449885942090529144952),(1473,1441221706256875551),(1478,229254349103124),(1480,1139531116677685405),(1482,1139514621251829917),(1484,89464348029142593159110694),(1487,13023815693936053395461),(1490,279256165802835988),(1491,1531274456545533977),(1493,7969952819276588228761),(1499,8301958157964865118341),(1501,77077212197062438848536726),(1505,99136086501361510953328648),(1519,10920981453922841731110),(1521,154487558414356),(1525,29319845686869884097691656),(1526,1265562078530797588),(1528,1148545463832207567),(1531,3394583733124747935764),(1532,905298849701363728),(1537,7047039075114281074713),(1539,10330415389651463372805),(1541,62870636653085369849487502),(1542,1148522919883980959),(1546,8523409190181364228249),(1548,959367336615452819),(1549,279803768724151286813908172808),(1551,623988277066311086771828523061),(1553,29319845709414272392757277),(1555,186926976696405),(1556,1445711009280237588),(1561,462799306878925532512718438117670727499780),(1562,9445818464106941358256),(1563,113260906135695),(1571,972895730301067411),(1572,968374535333118072),(1575,9335137996365679403184),(1582,2213857015963857444884),(1583,77380144799408473029337248),(1584,9408812373322172194969),(1587,7969822190145161576581),(1589,1139542661952815261),(1590,8707854109071897624645),(1597,569517707998534876020811677844),(1601,9372026932528314458153),(1602,1148541614534877382),(1609,3300910480223486312211331095030585101226680356),(1625,12987016787981905764377),(1630,102762421323924269040902169),(1633,27808430103891370167140360),(1635,14647012062339038109700),(1637,12986944727088862855199),(1638,9408771827179080376470),(1641,1441214007192395808),(1648,4685743240939995136020),(1650,9445746394416463192209),(1651,1441221702968401945),(1654,125351909728297),(1656,12987079838376621940768),(1660,7933059331129169125523),(1661,27808430045344575414018068),(1665,17046634551),(1666,968384434158952568),(1667,206716306792489),(1674,1004420928095117432),(1675,15436079224),(1678,544992733543399456),(1679,1148557009174143198),(1680,9371959419221404950654),(1686,968361341193584760),(1699,1153061708514517214),(1704,10330559509787811454981),(1705,43525757233651234675826708),(1707,1153061706769293471),(1712,972895730502393991),(1715,3726521559055132393513),(1717,1148550411634532553),(1720,1139532215585316984),(1723,391225323583352351512965881876),(1727,122408425186410819356295234),(1730,13577871053491706396720),(1736,11807303344999421419545),(1737,2292179711696774801765023678332960),(1738,70125667467949770584162437),(1743,1080995317645164735),(1745,8191327264457543311495),(1757,1148538315999994054),(1758,1148550411634417862),(1763,122113314206249756928679968),(1765,1148550411634614491),(1779,12544240884268099248148),(1781,1531276106215890964),(1782,27808430103891370167156756),(1793,1148541614467506329),(1797,169330495365149),(1801,16913186937),(1806,118761685901462),(1808,1441185968370737169),(1811,534855082711522775972787028022),(1812,1441205210763886623),(1817,1261048029516054545),(1825,841864514611965013709382451285),(1830,17047142521),(1831,1261023840260243476),(1834,1148536116775346377),(1841,1441205211233746973),(1843,1013431426018943123),(1845,1040449724912951449),(1849,544992733073539092),(1852,5313202787312552607806),(1857,1441214007192264721),(1858,76473450434699700238286993),(1860,15436021815),(1865,206716307120201),(1870,29319845686869884097708052),(1874,5172640919135090053105432059650231),(1875,1148544913673740489),(1876,131957436235919),(1879,279252316035719188),(1890,999917878961758355),(1891,2072663),(1896,1157564208629399648),(1898,122113314269304002955354144),(1900,139648178266136),(1901,983124),(1903,1585320401457225760),(1906,707149264137011320),(1909,3136225748696426610713),(1911,12214796391),(1918,999917878961954963),(1920,17047535737),(1941,4685743239839074213908),(1943,68010268698602296885616785),(1944,544992733677617184),(1958,1878047777884643353),(1959,76473450434700800018342033),(1960,77078356066364783855329440),(1962,10330559527381406785553),(1963,1441214007326769193),(1965,314468810091802611547632033836),(1966,1000352270494106862064731783193),(1969,479138676391014217953052519052876662013984),(1971,10921224654903010828329),(1974,435579043897361968613270922093486078681105),(1977,76473450434700800018800841),(1985,1441184868859109393),(1988,626464157218677831915835392145),(1995,4685720721840937345044),(1999,7637744768020833730696),(2000,17047396478),(2002,1148557009375445055),(2004,169331569106989),(2008,119998431797099967476572166),(2011,65289410570969868984828037),(2015,900799098364567561),(2023,983092),(2024,1441221702901375008),(2054,187472437223453),(2057,17046634599),(2061,12987016787981905371153),(2065,12214853752),(2069,1013430327178879126),(2071,3726625148993857298452),(2072,229253879078941),(2079,101167351906367),(2080,62870636594532526574338181),(2094,139653412757606),(2095,68010194893611054184792209),(2096,574473095154568256077478568134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2744469 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19452384511785 0x6b4062837d188e 0x41c2a58849020a 0x98c7ab88971056) (w 0x149c55a897107f2 0xc1c05c87d9176e 0x2ce43c0873914b6 0x29f42fc85790b3a)) (q (w 0x2ab41b08007000a 0xb5c02840cf8076 0x166477282f305f2 0xf140fc81fd0202) (w 0x1c3ec8263019e 0x17c42d5803b0b3a 0x1453e83070172 0x2742829022819f))) (q (q (w 0x2ad41318579019e 0x1c0028a7d0bf2 0xeec06185c8819f 0x30e59b88970706) (w 0xf1c5438bdf0ab5 0x1d3c02380c30796 0x1ce417f8a5b0b22 0x12fc0ed8a2b1542)) (q (w 0x1b8c3728829060e 0x1b7441587f50fbe 0x209c11e836511a6 0xfe406788ff1c42) (w 0x2ab400387d912e2 0x17e455a85d30076 0xee559800514fa 0x11e0c68153035d)))) (q (q (q (w 0x2ad45db803b2046 0x98c2bc85f9060e 0x1453e80070fb2 0x1453e8007009e) (w 0x2ad47a88ab28077 0x1c2bc82630076 0x1e2ce800514fa 0x54c0bc8c67008d)) (q (w 0x2bf44b8403b831a 0x17e42fd8ab5008f 0x253c4948117079a 0x2d442328012809f) (w 0x2acc061c77f09ca 0x1453e8007009e 0xf3403d40cf8b3a 0x2ad460181de81af))) (q (q (w 0x23fc7a7897101ae 0x2acc7a687c71eaa 0x15c42bb8a5b148e 0x24a402c83cd019e) (w 0x29f4003804f129e 0x296a067c59d000a 0x3e5c50240d79c16 0x24a408b80590b2a)) (q (w 0x354c52340e5929e 0x3ae31985b30b56 0x1f247aa8d05148d 0x97c47f8e831056) (w 0x6142b6902b01d6 0x39452d8ce1140a 0x24a408b8059079a 0x11c072c04f129e))))) (q (q (q (q (w 0x253c4948117079a 0x16740028a7d000e 0x25c2023c0cf155a 0xf3481740cf9e56) (w 0x291c559855b022e 0x11c2b8857714b6 0x29f4003894f1252 0x300c52d4047800a)) (q (w 0x3ae1e6873903be 0x1640238ab51566 0x253c0028a7d1252 0x9f42ad4047800e) (w 0x3be47f835f0702 0x1cc407fc34f05b1 0x3fc39a41018e16 0x406365810104e2))) (q (q (w 0x3ba08ac1792045 0xf8c3e081010246 0x18a44b8803507f2 0x17ec183822f04ce) (w 0x30c007877f0bee 0x1d842bc894f079a 0x25c41fc8eae806b 0x48c3e040c38bf6)) (q (w 0xf343ec80ce81df 0x23fc81585aa819f 0x33c11782470c66 0x167407780c3022a) (w 0x11c2bc8007129e 0x1e559800514fa 0x14dc0098dcb090d 0x33e09789130a7a)))) (q (q (q (w 0x321400684ff1b3d 0x33c2fc8d1f03be 0x1c55a8ab30af2 0x16740028a7d008e) (w 0x211c1888190800b 0x22d46c240078f8e 0x33e0e78820808f 0x23fc7df851d17d5)) (q (w 0x172c00940ef948e 0x15cc0228e55075e 0x117c18640458016 0xe9c04d8447096e) (w 0x1f1c00e8c068203 0x45c1e68b8d00aa 0x28ac55080051db6 0x76556892904a2))) (q (q (w 0x1cc3ca841f1b8d 0x1240cc819502a2 0x20c428d82511d3a 0x4be659888f0f9e) (w 0x23fc45783951c65 0x291c659888f0f9e 0x8c4534135955a 0xd5c15340238b9a)) (q (w 0x4e60e683970ea6 0x2ad41c880230269 0x42c09c89710e9e 0x20c440c87cf0236) (w 0x296c1288cb3111e 0x2ab4523812f023e 0x145508a2b14fa 0x56c04840239566)))))) (q (q (q (q (q (w 0x406c74e888f173e 0x47c12888af0a42 0x49c1cc83008123 0x188406a8bbb0a12) (w 0x183400d8b9f1a5a 0x67a00dc00b04ae 0x37ac5fb886f02b6 0x186c310850f10fa)) (q (w 0x42e08f82510a2e 0x371c491815b0101 0x42c44788310f9e 0x331c5fb408184a2) (w 0xfa41f783cb1002 0x7fc00d808100aa 0x47c1288a2b0ab2 0x2ab404888ff156a))) (q (q (w 0x2fe46bb80051542 0x296c08f874f0122 0x744a7802310e6 0x24a41288aa1000a) (w 0x296a00dca7d155a 0x221457c8873174e 0x2ab40028a471966 0x26fc52d401d94fa)) (q (w 0x141e6811710e6 0x186a02ac9290047 0x223c76a85171afe 0x2063e687cf105e) (w 0x20c57c88852035 0x1e5c0b380031146 0x30ca001c0410f4e 0x3b544148af9023a)))) (q (q (q (w 0x66449180410006 0x1f6c08f82510102 0x30ca001c11f04a2 0x2064428b9f15f2) (w 0x23fc284812702bd 0x194040901b0c42 0x2f8c49181990082 0x15640ff81850c1a)) (q (w 0x47c5028a2b000a 0x42041c00b156a 0x94428b86211996 0x248c21681988023) (w 0x20c43e787a115f2 0x25c4008888f110a 0x296c08f80030106 0x11dc02a894f10e6))) (q (q (w 0x1564556801b003a 0x9445158aa1000a 0x78a001ca7d1252 0x204c3cf81e1015a) (w 0x296c1bc8e0b02ae 0xf34128800510e6 0x6e494894f022e 0x398c30d85a91eb5)) (q (w 0x2cdc417888f1b22 0x9443e387cd0f9e 0x3ec571401d879a 0x66402080730f7e) (w 0x944452801d1c9e 0x3e9200ec117079a 0x186c7758ab50ba6 0x2a840028559003a))))) (q (q (q (q (w 0xf3457882511456 0x6c4398a5b1566 0xc53e8929129e 0x14ec43d401b948e) (w 0x114c4ea86cb167e 0x1d3c55a87790ac6 0x296c08f80ef1566 0x29f4128800510e6)) (q (w 0x5200ec00b0722 0x64c0cc8331029e 0x223c41887cf0842 0x17940d283cb1106) (w 0x56128810f07f2 0x2e4661842f09c1 0x18c6b889d500ca 0x6143028257021a))) (q (q (w 0x11ec55a801512e2 0x162c08f80ef1566 0x28ac002887314b6 0x291c3868a7d04a2) (w 0xc00d801d140a 0x33a00ac00b1252 0x642b5813119f2 0x1d3c5028d611892)) (q (w 0x1142b98ab50202 0x6e0058023129e 0x13046bf82eb1eb9 0x186c3108cf1055a) (w 0x223c18289b10aaa 0x1f3c59b8af9105e 0x47c12887c70f9a 0x1246bf8f5c803b)))) (q (q (q (w 0x21bc28c80df1062 0x204451861b0c42 0x664033806f0f7e 0x2e44047801d1246) (w 0x2a84002855903fe 0x11dc38682511456 0x763a78ab3023e 0x74020c7db12e1)) (q (w 0x47c5598099156a 0x944002801b14b6 0xc00a8023129e 0x306a001ca7d1252) (w 0x21a00aca4700fa 0x5403e8cb30d1a 0x561b08251148e 0x6e1e680fd084d))) (q (q (w 0x3c405b834905ad 0x14a4283871d0456 0x275468a882101a6 0x2a2a00ec00b04ae) (w 0x72011c8670abe 0x53403280231722 0x545f189230332 0x253c08f8abd11fe)) (q (w 0x1455682510036 0x21cc52d8ab30006 0x2aa00aca7d1252 0x223c41887cf0f42) (w 0x47c00a89710022 0x14556887314b6 0x29f44948a2b1542 0x2f8c3db40118006))))))) (q (q (q (q (q (q (w 0x2fa00ac251023e 0x40c086801b9ae2 0x338403b8a0511fe 0x2e3200ec099156a) (w 0x2812011c11f000a 0x23fc663801b021a 0x354449185e71002 0x2a8441487c71fa2)) (q (w 0xf1404c8ab51456 0x5400e83c70796 0x47c1288ab3000a 0x26455a80410046) (w 0x253c1288ab3002a 0x21cc52d811f00aa 0x29f449480050022 0x40ac4ea40038006))) (q (q (w 0xc02008c57715b6 0x2c56640158016 0x760058b948037 0x2082011c00b16ad) (w 0x2c19040418016 0x1260058f88808b 0x389a02ac00b1819 0x2c19d40638016)) (q (w 0x1be00581ec80cf 0x2d203bc00b02f9 0x2c593407d8016 0x20e00586bc8103) (w 0xaa043c00b08f5 0x2c026402b8016 0xe145a1844a8017 0x1365c688291daa)))) (q (q (q (w 0x1ac02680eb1569 0x296c5c687c70332 0x28ac55080050e72 0x1645568a470006) (w 0x253c1e68929022e 0x17c47f404d9566 0x2a5c58880b30dba 0x291c49485fb01a2)) (q (w 0x1524001804d0b8e 0x136202fcaad0ec2 0x20c40aa814f00e6 0x21bc1fc8ded1986) (w 0x17c2aa897100c2 0x1ce452d811f086a 0x24a45158aa1000a 0x1cdc5458aad148e))) (q (q (w 0x196c32a803e80bf 0x15bc27c8219063e 0x28140a682650046 0x33ec6f688ff00ca) (w 0x47c21a812b000e 0x296c00f897100c2 0x347c0ef80210106 0x17c55a85f90e72)) (q (w 0x1439b8a8b0d72 0x2ab452389290006 0x2aca003cab3009a 0x403465e40218e6e) (w 0x2a2c76d8929148e 0xfe002894f0042 0x47c21a8bed01c5 0x24a4002873914b6))))) (q (q (q (q (w 0x845458ab30006 0x1e5238007007e 0x2acc00380950f81 0x1d3c23c8ab4800f) (w 0x860018007140a 0x3940c28adb0635 0x15dc494807b12e2 0xc003802d14b6)) (q (w 0x84556894f079a 0x2841cd82ce807f 0x2b6c00c82190442 0x3bf40118ea504d2) (w 0x5ec53b81111b46 0x17e43bd81df1d4e 0x15dc010803f156a 0x75a010c003000e))) (q (q (w 0x1dfc5a88c4f0082 0x1f483040238aee 0xa2c13485fb1ee6 0x56436b87370046) (w 0xb4010877f0a7a 0x2acc00180070aee 0x20b428480468043 0xa4c21084a10c9e)) (q (w 0x641b2809b0892 0x3cbc6d18efd11fe 0x48454b86dd0232 0x9248118723068a) (w 0x4244b883f900c2 0x24a40168a5b155a 0x171c4728ab50aee 0x8e00380030042)))) (q (q (q (w 0xfe00382731a2d 0x19a438c8d05143d 0x118c1bd40418dba 0x20b445a8041152e) (w 0x23fc00c83650842 0x15dc7978da31dfa 0x118c15986628083 0x46436d86dd152e)) (q (w 0x2a2c811803f0082 0x25c403083f90046 0x171c4728ab50212 0xb452d85771252) (w 0x2ab40108003000e 0x171c02140239566 0xb452d85771252 0x8c0108003000e))) (q (q (w 0x40c441440219566 0x2ab41e6802119a6 0xb452d894f00b2 0x3dca011c003000e) (w 0x1c391831b009e 0x8e55980230006 0x3d44b88c2919cd 0x1cdc4728a8b156a)) (q (w 0x2ab41b08ab30b8e 0xb452d811f0aee 0x844948003000e 0x171c05740218046) (w 0x16ec55a802d14b6 0xc00380230042 0x308c3e040039566 0x291c28d824b000a)))))) (q (q (q (q (q (w 0x253c5598aad14fa 0x861d98a04800f 0x78475481b70459 0x1e7c0b9860d0eee) (w 0x2ad4409897107ce 0x1d3c7058c5d174a 0x144398a5b0246 0x8e1e6824b0006)) (q (w 0x3b2016c60900d9 0x275406d80bb0a6a 0x2bdc1358219005a 0x2ad410b882505de) (w 0x2c0d8814b0e96 0x11dc05182990536 0x28140bc8a970af6 0x253c53e80070046))) (q (q (w 0x21cc06b400b8006 0xd842118829166e 0xf341258aad0016 0x6fa005ca7d129e) (w 0x2ad445289711a2a 0x28c13980891666 0xc2bd84770ab2 0x2cdc06b402388c6)) (q (w 0xfe54588290e7a 0xf34125894919a6 0x29f4003800b0046 0x2ad2003caad129e) (w 0x2e54b874b1c06 0x1c7448a050006 0x16ac82085be8047 0x23fc061809d06fa)))) (q (q (q (w 0x40ac1178247069e 0x48c08a8ce11606 0xc2bc887314b6 0x2aca020ca05079a) (w 0xc0208ab5001a 0x1c00180230766 0x359c01f4023929e 0x1f644b883f11576)) (q (w 0xd841e68003140a 0x2ab44a780070046 0xc06184908047 0xfe4398a5b0246) (w 0x5e401f88c31569 0x1c2bc894f0046 0x11d454540078006 0x87c05d83bc8047))) (q (q (w 0xa64282821704d6 0x3d8c323403f82f2 0x115444988850a26 0xa0c4358af916b6) (w 0x25e46f384350cda 0x1c3451587371516 0x2ad452d8a97148e 0x296c091824b1566)) (q (w 0x219428584308083 0x78c32381bd09a2 0x1f74425889303c2 0x10d4336886f10d6) (w 0x25c439b8a8b1bce 0x1c3451587791aae 0x85c1818a7d148e 0xf3455981790532))))) (q (q (q (q (w 0x296c091824b152e 0x281453e88730082 0xc4a780071d12 0x10dc4ea4041800a) (w 0x3a4079805b09aa 0x104203855a8087 0x296c09183cd148e 0x106559894f10e6)) (q (w 0x2e744800b1409 0x30d2023c0030082 0x296c4e483e701fe 0x1de439c86f30852) (w 0x92c02080071a06 0x84559894f14fa 0x104003800304e2 0x1cdc09180228043))) (q (q (w 0x291c4a7873914b6 0x408a010cab30042 0xd2011c0030766 0x119c18d40418636) (w 0x1c0b18ab5006a 0x11c00180210af2 0x365451640219566 0x2c3c18c8ec50a66)) (q (w 0x28c0ac857b0c1a 0x30dc01f89d4806b 0x5e41b7802d104a 0x28c01a8753140a) (w 0x842bd8477000e 0xd635f8a970006 0xa843c983511731 0x1b040dd81b9113a)))) (q (q (q (w 0x2dec0f081e30626 0x10ec3fb88930f3e 0x23ec03c88111026 0x1cdc545827d0cde) (w 0xf343868aa11456 0x296c5598123097e 0x20944b889d510e6 0x28140bc8547005a)) (q (w 0x92c35f80350ea6 0x1c4a78005152e 0xc010857b08ee 0x15ec066403594fa) (w 0x253c4528ab4807f 0xd401f897114fa 0x118c6de80030042 0xd60108007006a))) (q (q (w 0x45456d8041000d 0x2acc01080350006 0x13dc5024041956a 0x2a5c02085f90ea6) (w 0x10601080350006 0x238448488e71459 0x15ec01a853d0082 0x1e00180070042)) (q (w 0x71c2b7805b1635 0x2be4613402182e6 0x15d452d8005110a 0xd6001809d0356) (w 0x3a4772821d0089 0x8647cf842b0086 0x12ec45788ff01aa 0x18341f380550042)))))))) (q (q (q (q (q (q (q (w 0x1412a807f02e6 0x8655680070006 0xd2020c51b0c85 0xd6001800704c2) (w 0x2ab4002903f0081 0xc0bc829914fa 0x5e414c803511fe 0x143108753140a)) (q (w 0x2ab428d8a970006 0x844b88241148e 0x9201aca7d0d7e 0x6c2012c003031a) (w 0xec57c81a7184e 0x281444281790532 0xd401287530c42 0x1401089710482))) (q (q (w 0x146c54b80070006 0x29f435f8a47155a 0x1fc2048eee8043 0x960018a97000e) (w 0x72c1e58fb10951 0x2be44248cd30842 0x223c44288871062 0x944b882410c42)) (q (w 0x1afc01083611db6 0x28ac0028aad0a36 0x291c53e8a971542 0x2acc0438eee8043) (w 0x8435f8a97000e 0x96040856a8043 0xd60018037000d 0xf2c3598f670749)))) (q (q (q (w 0x334c430876b07d6 0x20c43fd801b0d6e 0x18746c9888f0d76 0x148412083610ba6) (w 0x31403780388037 0x6c47f809f01c2 0x145598d7109ee 0x3b6c2a48675000e)) (q (w 0xd42a38971155a 0x15ec41289d5097e 0x1d4c5028179005a 0x11dc54b901314fa) (w 0x2aca00dc0030042 0x8400d86bf0132 0x171c007401b800e 0xc2bc82631566))) (q (q (w 0x2c00d400f800e 0x2d9c008400b8006 0x98c2bc81730bf6 0x6e2128a8a8023) (w 0x8655a80230015 0x6a011c46f0301 0x25c41208b5b086a 0x3b9423782b50046)) (q (w 0x29f4556851b020e 0x39e200dc57514b6 0x14003800304c2 0xfc40388a048047) (w 0x6a44b8802307ce 0x2c003800304aa 0x3a427d8c6a8047 0x35402481270432))))) (q (q (q (q (w 0x2df2016cbbb002a 0xd61b88ccd0b9e 0x22bc47f809d0059 0x7400a803507ce) (w 0x14060860d1776 0x29f400580070006 0x2fc40644015955a 0xd3c47f8583046a)) (q (w 0x28141f88e29115e 0x22144478831014e 0x544b882410c42 0x2c2ba8a5b0036) (w 0x840118003000e 0x291c53e8aad0a36 0x81c502401d800a 0x22c04e838f11fe))) (q (q (w 0x18844478831003a 0x6c00a89710482 0x146c0058007000a 0x2ab401180030042) (w 0x565598a4714fa 0x1dc09980970359 0x38a4502401b84aa 0x72011c299003b)) (q (w 0x8c0d8808b071e 0x22144188af9184e 0xc0028621111e 0x390a00ec2410016) (w 0x23fc57c809d04c2 0x743108365110a 0x6c4b882411db6 0xc0028021002a)))) (q (q (q (w 0x291c556851b000e 0x4142a2401594fa 0xd3c55980f31f3e 0x20c413080b11c52) (w 0x1884457888f11fe 0x2814772824107e2 0x5dc29389710976 0x540b9816d02f2)) (q (w 0xc0028aad0a36 0x5653e8a47000e 0x272459f80671869 0x2acc37984290ef2) (w 0x281413880071a06 0x2c00180150766 0x540138002802b 0x296c2ad8a7d148e))) (q (q (w 0x6b200acab30e72 0x34681401b8a4e 0x15e401d8a050016 0x1c001801504c6) (w 0x58400d401d9566 0xb341e288ff00ca 0x20a43f98f571c42 0x9f423a84b9020e)) (q (w 0x2ad44b883f90ab6 0x142e3800d0fb2 0x2c00382630af2 0x1a3400a8edb0006) (w 0x2ab400e8361148e 0x4a435840059566 0x540078004801b 0xc04480dc800b)))))) (q (q (q (q (q (w 0x324a007c00b000a 0x20ac40087f50fde 0x2e0c3a783cb0dca 0xfc4b8810f1342) (w 0x2a2c676827d13da 0x19445508ab50366 0x2c00280030af6 0x29f40078aad06c2)) (q (w 0xa7c3fa8bde802b 0x23ac7d4882b078e 0x281200dc3611c52 0x31c59b801b1cd6) (w 0x32c2ad81250226 0x2ab43288aa11456 0x31844b88a7d001e 0x36ec4ea8bab14b6))) (q (q (w 0x2c00a817508c6 0x14001857b000e 0x3415f40159566 0x137451681051356) (w 0x171c48a89d5176e 0x3c470857b0f02 0x1c13188b30022 0x541e180bd036a)) (q (w 0x1e00280030016 0x2f400385f900e9 0x2c00180150786 0x3740054007800a) (w 0x1c6b58003000a 0x62001c00b000a 0xbf454740059ac2 0xefa003ca4b14be)))) (q (q (q (w 0x172001cab30006 0x14406d400b825a 0xf9418b80b71816 0xa006c1fd183e) (w 0x1d0c001400f8e92 0xc02b8a5e8023 0x663a38002802b 0x6e00187431f41)) (q (w 0x297c08f80a50aa1 0x2be423b8743156e 0x6c0018e931182 0x7639c8a5e8037) (w 0xc004873914dd 0x1d1c001801b002e 0x24c00140178006 0x5c001838d002e))) (q (q (w 0x246c0048ed8802f 0x6400180170037 0x8600d8002802f 0x297c540805714e1) (w 0x2822011c0030002 0xc00789f700d2 0x27dc0048a08804f 0x9e0088026805b)) (q (w 0xd654d800914c9 0x1cdc52f801f151d 0xd419f8ab70e72 0x230400b80270022) (w 0x289200fc0030eb2 0x13f455540278e6e 0x1de45318d4708e2 0x29ba013c0270012))))) (q (q (q (q (w 0x11dc0138ab700d2 0x29ba013c0030d06 0xd201bcab70012 0x7c3a18003004e) (w 0xc3a38003002e 0x1a3c39c8022803f 0x4401b8477003e 0x1ce400340278006)) (q (w 0xc23b80090e6e 0x2bac01589f6800f 0x1c39b890d14e2 0x4401a8037004e) (w 0x7c00b84770006 0x244ba40078032 0x1d14003401792c6 0x1d1c001801b0006))) (q (q (w 0x2453140078006 0x24558401b951e 0xbec016401f94d6 0x440258a70804f) (w 0xc4001402b94de 0x1c07b80028073 0x3c0088026800f 0x1564003827308c6)) (q (w 0xda003c0390006 0x12c001400f8e86 0x9e763801114e2 0xc0038e13000e) (w 0xe639b801a800f 0x6c13e86851ce5 0x1ce452f811f0e6e 0x4400185590012)))) (q (q (q (w 0xc2ac800f000e 0x1c7098027000f 0x2452540078006 0x244a0400f9472) (w 0x1c010401b92a6 0x2472640078032 0xf400340198006 0x9e01580028043)) (q (w 0xc00480210069 0xc3a380270022 0xc42980218ca2 0x317c06c863a8057) (w 0xaa01aced116a2 0x8600180210062 0xe4460c81410065 0x22fc0b580628057))) (q (q (w 0x5e41c882551f6e 0x14c70e802a8063 0x1ce401b402b8c0a 0x3db201dc0030ab2) (w 0x634136861f1dbe 0x332c3248241000e 0x20c444583eb0796 0x232c4648f311a3a)) (q (w 0x314481875906be 0x8401d801514be 0xe44014800702f2 0x2a042ac80170482) (w 0x51a014c0030012 0xec52f802f0246 0x1564014803b8036 0xa600180091502))))))) (q (q (q (q (q (w 0x4a409980250029 0x1c00ac179026e 0xa400180091502 0x24361800a804b) (w 0x2e00381790006 0x2c52f802f028d 0xa40838025005f 0x9600180091502)) (q (w 0xc40d6802b0045 0x1c0bc818d04aa 0x640088559004a 0x15640048a810076) (w 0x52012c0110006 0xbc00380030012 0x445408025020e 0x5600c80030012))) (q (q (w 0x15d42bd87430045 0xc2ac8007002a 0x417c16d8012802b 0x8e00382630af2) (w 0x1ff4012c8e11e01 0x15e40bc80030012 0x39a014c00704c6 0x341c28f88cb0f66)) (q (w 0x240c11e8029001e 0x8c5588c830152 0xdc2e3803503fa 0x184c0048021078a) (w 0x5e40d680652056 0x5c00382630af2 0xca014c0030ab2 0x6340468fb7004a)))) (q (q (q (w 0x15e40d683910012 0x1c0bc800304c6 0x31b2012c0150032 0x8c00684810eba) (w 0x399c05c8ce508a2 0x30540198013188e 0x348407c8c7b010a 0x20c44268f831206)) (q (w 0x3c68388cb1192 0x63400b8029004a 0xc00485590042 0x6b4032902b0722) (w 0x98c2bc801902f2 0x1f640088007002a 0xb2006c007002a 0x2ddc7c140138e92))) (q (q (w 0x4401b40238042 0xe2012c0030ab2 0x14014c00f08ea 0x1c2bc85590042) (w 0x297c00c80250006 0x41c00180090022 0x4a40998015026e 0x72002c007001a)) (q (w 0x36001800908ae 0x1ce45bc802914bd 0xc00485590042 0x1c133800d02f2) (w 0x1674742801e803b 0x23044188b8d19a6 0x2c52f87591196 0x8c4818267003a))))) (q (q (q (w 0x8cc5048037001a 0x5c00d83cd0e92 0x242ac80210022 0x1c00a85790006) (w 0x4c0014005800a 0x142fd80110922 0x1600380150ab2 0xc33c905d0005)) (q (w 0xc0048b0d0042 0x3a004c00702f2 0x44007400b8e86 0xc00485590d1e) (w 0x2600c80050042 0x1c004857b0015 0x84002868f0ab2 0xc3a380270006))) (q (q (w 0x1752002c7410007 0xc7e740078006 0x2ada004c7430007 0xa003c009000e) (w 0x380050002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h62 h64 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2744469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z736,Z4060,Z736,Z736⟩,Z1592,Z2418⟩,⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z900,Z4140,Z900,Z900⟩,(R Z1842 u44 44),Z2660⟩,⟨⟨(R u65 Z437 65),(R Z3916 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2852⟩,⟨⟨Z555,Z3986,Z555,Z555⟩,(R (R Z1309 u25 25) u28 28),Z2264,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3604,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z766,Z4092,Z766,Z766⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z943,(R Z4156 u124 124),Z943,Z943⟩,Z1870,Z2685⟩,⟨⟨Z476,Z3933,Z476,Z476⟩,(R u85 Z1110 85),Z2031,Z2889⟩,⟨⟨Z600,Z4009,Z600,Z600⟩,(R (R Z1391 u89 89) u123 123),Z2333,Z3339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z787 32),Z4108,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1749,Z2554⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,Z995,(R u37 Z1906 37),(R Z2777 u62 62)⟩,⟨⟨Z503,Z3951,Z503,Z503⟩,(R u85 Z1166 85),Z2056,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z642 u5 5),Z4026,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1487 85),Z2368,Z3428⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z814,Z4124,Z814,Z814⟩,Z1797,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z375,Z3898,Z375,Z375⟩,Z1041,Z1957,Z2813⟩,⟨⟨Z530,Z3970,Z530,Z530⟩,(R u32 Z1200 32),Z2201,Z3211⟩,⟨⟨Z694,Z4043,Z694,Z694⟩,Z1546,Z2390,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z746,Z4064,Z746,Z746⟩,Z1598,Z2425⟩,⟨⟨Z174,Z3761,Z174,Z174⟩,⟨Z906,Z4144,Z906,Z906⟩,Z1848,Z2664⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R u21 Z1080 21),Z2011,Z2856⟩,⟨⟨Z559,Z3994,Z559,Z559⟩,(R (R Z1313 u25 25) u58 58),(R Z2273 u124 124),Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z774,Z4096,Z774,Z774⟩,(R u37 (R u1 Z1672 1) 37),Z2470⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z962,Z4160,Z962,Z962⟩,(R u37 Z1885 37),(R Z2694 u124 124)⟩,⟨⟨Z486,(R Z3937 u124 124),Z486,Z486⟩,Z1129,Z2044,Z2904⟩,⟨⟨Z610,(R Z4013 u62 62),Z610,Z610⟩,Z1423,Z2344,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z792,(R Z4112 u62 62),Z792,Z792⟩,Z1754,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,(R Z1013 u28 28),(R u37 Z1910 37),Z2792⟩,⟨⟨Z509,Z3955,Z509,Z509⟩,(R u85 Z1170 85),Z2117,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z647,Z4030,Z647,Z647⟩,(R u32 Z1503 32),Z2372,Z3434⟩⟩,⟨⟨⟨Z149,Z3710,Z149,Z149⟩,⟨(R Z824 u96 96),Z4128,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1808,Z2648⟩,⟨⟨Z400,Z3902,Z400,Z400⟩,(R u21 Z1050 21),(R u37 Z1961 37),Z2823⟩,⟨⟨Z539,Z3974,Z539,Z539⟩,Z1214,(R (R Z2219 u105 105) u123 123),Z3246⟩,⟨⟨Z700,(R Z4047 u124 124),Z700,Z700⟩,(R u32 Z1554 32),Z2400,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z751,Z4082,Z751,Z751⟩,(R u32 Z1608 32),Z2430⟩,⟨⟨Z178,Z3776,Z178,Z178⟩,⟨Z923,Z4148,Z923,Z923⟩,Z1854,Z2668⟩,⟨⟨Z466,Z3924,Z466,Z466⟩,(R u21 Z1085 21),Z2020,Z2869⟩,⟨⟨(R Z587 u44 44),Z3998,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1341,(R u37 Z2285 37),Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z778,(R Z4100 u62 62),Z778,Z778⟩,Z1723,Z2482⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨Z970,Z4164,Z970,Z970⟩,(R u101 Z1891 101),Z2700⟩,⟨⟨Z492,Z3941,Z492,Z492⟩,(R u21 Z1133 21),Z2048,Z2909⟩,⟨⟨Z615,Z4017,Z615,Z615⟩,(R (R Z1445 u96 96) u124 124),Z2356,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z796 32),Z4116,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1765,Z2594⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,Z1030,(R u37 Z1915 37),Z2796⟩,⟨⟨Z515,(R Z3959 u62 62),Z515,Z515⟩,(R u32 Z1187 32),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z654,Z4034,Z654,Z654⟩,Z1517,Z2376,Z3445⟩⟩,⟨⟨⟨Z155,Z3716,Z155,Z155⟩,⟨(R u85 (R u65 Z862 65) 85),Z4132,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,Z2652⟩,⟨⟨Z404,Z3908,Z404,Z404⟩,(R u85 Z1061 85),(R u37 Z1972 37),Z2832⟩,⟨⟨Z544,(R Z3978 u124 124),Z544,Z544⟩,Z1221,Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z706,Z4052,Z706,Z706⟩,(R u32 Z1559 32),Z2409,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z761,Z4087,Z761,Z761⟩,(R u32 (R Z1627 u28 28) 32),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z182,Z3795,Z182,Z182⟩,⟨Z932,(R Z4152 u62 62),Z932,Z932⟩,Z1866,Z2677⟩,⟨⟨Z472,Z3929,Z472,Z472⟩,(R u85 Z1106 85),Z2026,(R Z2884 u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4003,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1373,(R u101 Z2317 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z783 32),Z4104,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1729,Z2486⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,Z982,(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z499,Z3945,Z499,Z499⟩,(R u85 Z1156 85),Z2052,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z619,Z4022,Z619,Z619⟩,(R u21 Z1461 21),Z2362,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z807,Z4120,Z807,Z807⟩,Z1775,Z2630⟩,⟨⟨(R Z349 u69 69),Z3886,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1037,(R u101 Z1936 101),Z2802⟩,⟨⟨Z519,Z3964,Z519,Z519⟩,(R u32 Z1193 32),Z2170,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4039,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,Z2386,Z3454⟩⟩,⟨⟨⟨Z159,Z3747,Z159,Z159⟩,⟨Z896,Z4136,Z896,Z896⟩,Z1819,Z2656⟩,⟨⟨(R u1 Z411 1),Z3912,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z2840⟩,⟨⟨Z548,Z3982,Z548,Z548⟩,(R Z1230 u96 96),Z2256,Z3292⟩,⟨⟨Z721,Z4056,Z721,Z721⟩,(R u32 Z1563 32),Z2414,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z741,Z4061,Z741,Z741⟩,Z1595,Z2420⟩,⟨⟨Z164,Z3758,Z164,Z164⟩,⟨Z901,Z4141,Z901,Z901⟩,(R Z1843 u44 44),Z2661⟩,⟨⟨(R u65 Z443 65),Z3917,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1076,(R u101 Z1998 101),Z2853⟩,⟨⟨Z556,Z3991,Z556,Z556⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2267,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z771,Z4093,Z771,Z771⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2462⟩,⟨⟨Z187,Z3816,Z187,Z187⟩,⟨Z944,(R Z4157 u124 124),Z944,Z944⟩,(R u37 Z1873 37),Z2686⟩,⟨⟨Z478,Z3934,Z478,Z478⟩,(R u85 Z1111 85),Z2034,Z2897⟩,⟨⟨Z606,Z4010,Z606,Z606⟩,(R Z1392 u123 123),Z2336,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z789 32),Z4109,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1750,Z2557⟩,⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1001,(R u37 Z1907 37),(R Z2778 u62 62)⟩,⟨⟨Z504,Z3952,Z504,Z504⟩,(R u85 Z1167 85),Z2057,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R Z643 u5 5),Z4027,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1496 u89 89) u125 125),Z2369,Z3430⟩⟩,⟨⟨⟨Z139,Z3694,Z139,Z139⟩,⟨Z816,Z4125,Z816,Z816⟩,Z1799,(R Z2645 u123 123)⟩,⟨⟨Z377,Z3899,Z377,Z377⟩,(R u21 Z1044 21),Z1958,Z2814⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,Z1201,Z2203,Z3231⟩,⟨⟨Z697,Z4044,Z697,Z697⟩,(R Z1547 u96 96),Z2391,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z747,Z4079,Z747,Z747⟩,Z1599,Z2426⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z920,(R Z4145 u124 124),Z920,Z920⟩,Z1849,Z2665⟩,⟨⟨Z462,Z3921,Z462,Z462⟩,(R u21 Z1081 21),Z2016,Z2858⟩,⟨⟨Z560,Z3995,Z560,Z560⟩,(R (R Z1314 u28 28) u58 58),(R Z2275 u124 124),Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z775,(R Z4097 u124 124),Z775,Z775⟩,(R u101 (R u65 Z1692 65) 101),Z2472⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z967,Z4161,Z967,Z967⟩,(R u37 (R Z1888 u5 5) 37),(R Z2695 u124 124)⟩,⟨⟨Z488,(R Z3938 u62 62),Z488,Z488⟩,(R u21 Z1130 21),Z2045,Z2906⟩,⟨⟨Z612,(R Z4014 u62 62),Z612,Z612⟩,Z1428,Z2347,Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z793 32),Z4113,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1756,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z323 u5 5),Z3864,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1014 u28 28),(R u37 Z1911 37),Z2793⟩,⟨⟨Z510,Z3956,Z510,Z510⟩,(R u85 Z1171 85),Z2135,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z648,(R Z4031 u124 124),Z648,Z648⟩,(R u32 Z1511 32),Z2373,Z3436⟩⟩,⟨⟨⟨Z150,Z3712,Z150,Z150⟩,⟨(R Z827 u96 96),Z4129,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1809,Z2649⟩,⟨⟨Z401,Z3905,Z401,Z401⟩,(R u21 Z1052 21),(R u37 Z1962 37),Z2824⟩,⟨⟨Z541,Z3975,Z541,Z541⟩,Z1215,(R (R Z2220 u105 105) u123 123),Z3247⟩,⟨⟨Z702,(R Z4048 u62 62),Z702,Z702⟩,(R u32 Z1556 32),Z2401,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,Z4083,Z753,Z753⟩,(R u32 Z1609 32),Z2435⟩,⟨⟨Z179,Z3780,Z179,Z179⟩,⟨Z925,Z4149,Z925,Z925⟩,Z1857,Z2672⟩,⟨⟨Z469,Z3926,Z469,Z469⟩,(R u21 Z1086 21),Z2022,(R Z2880 u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4000,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1358,(R u37 Z2291 37),Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z780 32),Z4101,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1724,Z2483⟩,⟨⟨Z285,Z3828,Z285,Z285⟩,⟨Z971,(R (R Z4165 u62 62) u124 124),Z971,Z971⟩,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,(R u21 Z1140 21),Z2049,Z2910⟩,⟨⟨Z616,Z4018,Z616,Z616⟩,(R (R Z1446 u96 96) u124 124),Z2358,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z797 32),Z4117,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1770,Z2613⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,Z1032,(R u101 Z1932 101),Z2797⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,Z1189,(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z665 u69 69),Z4036,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1525 u62 62),Z2382,Z3446⟩⟩,⟨⟨⟨Z156,Z3742,Z156,Z156⟩,⟨(R u85 (R u65 Z868 65) 85),Z4133,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2653⟩,⟨⟨Z405,Z3909,Z405,Z405⟩,(R u85 Z1062 85),(R u37 Z1973 37),Z2837⟩,⟨⟨Z545,(R Z3979 u62 62),Z545,Z545⟩,Z1224,Z2251,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z718,Z4053,Z718,Z718⟩,(R u32 Z1560 32),Z2411,Z3509⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z763,Z4088,Z763,Z763⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z183,Z3800,Z183,Z183⟩,⟨Z934,Z4153,Z934,Z934⟩,Z1867,Z2679⟩,⟨⟨Z473,Z3930,Z473,Z473⟩,(R u85 Z1107 85),Z2028,(R Z2885 u64 64)⟩,⟨⟨Z593,Z4004,Z593,Z593⟩,Z1384,(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z784,Z4105,Z784,Z784⟩,Z1732,Z2487⟩,⟨⟨Z289,Z3853,Z289,Z289⟩,Z983,(R u101 Z1898 101),Z2753⟩,⟨⟨Z500,Z3948,Z500,Z500⟩,(R u85 Z1157 85),Z2053,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z621,Z4023,Z621,Z621⟩,(R (R Z1470 u25 25) u61 61),Z2365,Z3424⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z808,(R Z4121 u124 124),Z808,Z808⟩,Z1788,Z2639⟩,⟨⟨(R Z352 u69 69),Z3895,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1038,(R u101 Z1937 101),Z2806⟩,⟨⟨Z520,Z3965,Z520,Z520⟩,(R u32 Z1196 32),Z2188,(R u122 Z3196 122)⟩,⟨⟨Z671,Z4040,Z671,Z671⟩,Z1543,Z2387,Z3456⟩⟩,⟨⟨⟨Z160,Z3750,Z160,Z160⟩,⟨Z897,Z4137,Z897,Z897⟩,Z1831,Z2657⟩,⟨⟨(R u1 Z417 1),Z3913,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1068 85),(R u101 Z1988 101),Z2841⟩,⟨⟨Z550,Z3983,Z550,Z550⟩,(R Z1232 u96 96),Z2258,Z3293⟩,⟨⟨Z722,Z4057,Z722,Z722⟩,Z1573,Z2415,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z743,(R Z4062 u124 124),Z743,Z743⟩,Z1596,Z2421⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,⟨Z903,Z4142,Z903,Z903⟩,(R Z1844 u44 44),Z2662⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3918,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z2854⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2270 u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z772,Z4094,Z772,Z772⟩,Z1659,Z2465⟩,⟨⟨Z189,Z3817,Z189,Z189⟩,⟨Z946,(R Z4158 u62 62),Z946,Z946⟩,(R u37 Z1876 37),Z2689⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,(R u85 Z1112 85),Z2042,Z2901⟩,⟨⟨Z607,(R Z4011 u124 124),Z607,Z607⟩,(R (R Z1393 u89 89) u123 123),Z2340,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z790,Z4110,Z790,Z790⟩,Z1751,Z2560⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,Z1008,(R u37 Z1908 37),Z2790⟩,⟨⟨Z506,Z3953,Z506,Z506⟩,(R u85 Z1168 85),Z2058,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z644 u5 5),Z4028,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1500,Z2370,Z3432⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z818,Z4126,Z818,Z818⟩,Z1800,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z378,Z3900,Z378,Z378⟩,(R u21 Z1046 21),(R u37 Z1959 37),Z2815⟩,⟨⟨Z536,Z3972,Z536,Z536⟩,(R u32 Z1202 32),Z2214,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z698,Z4045,Z698,Z698⟩,(R Z1548 u96 96),Z2392,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z748,Z4080,Z748,Z748⟩,(R Z1600 u96 96),Z2427⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z921,(R Z4146 u62 62),Z921,Z921⟩,Z1850,Z2666⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,(R u21 Z1083 21),Z2017,Z2859⟩,⟨⟨Z565,Z3996,Z565,Z565⟩,(R u122 Z1330 122),Z2276,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z776,(R Z4098 u124 124),Z776,Z776⟩,(R u101 (R u65 Z1698 65) 101),Z2473⟩,⟨⟨(R Z270 u5 5),Z3824,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z968,(R Z4162 u124 124),Z968,Z968⟩,(R u101 Z1889 101),(R Z2697 u124 124)⟩,⟨⟨Z489,Z3939,Z489,Z489⟩,(R u21 Z1131 21),Z2046,Z2907⟩,⟨⟨Z613,Z4015,Z613,Z613⟩,Z1434,(R Z2353 u62 62),Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z794 32),Z4114,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1761,(R Z2567 u58 58)⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,(R Z1015 u28 28),(R u37 Z1912 37),Z2794⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,Z1180,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z650,(R Z4032 u62 62),Z650,Z650⟩,(R u32 Z1512 32),Z2374,Z3437⟩⟩,⟨⟨⟨Z151,Z3713,Z151,Z151⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4130 u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1810,Z2650⟩,⟨⟨Z402,Z3906,Z402,Z402⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),Z2826⟩,⟨⟨Z542,Z3976,Z542,Z542⟩,Z1218,(R Z2221 u123 123),Z3257⟩,⟨⟨Z703,Z4049,Z703,Z703⟩,(R u32 Z1557 32),Z2402,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z754,Z4084,Z754,Z754⟩,(R u32 Z1614 32),Z2437⟩,⟨⟨Z180,Z3782,Z180,Z180⟩,⟨Z926,Z4150,Z926,Z926⟩,Z1861,Z2674⟩,⟨⟨Z470,Z3927,Z470,Z470⟩,(R u85 Z1103 85),Z2023,(R Z2881 u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4001,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u59 Z1360 59),(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,Z4102,Z781,Z781⟩,Z1726,Z2484⟩,⟨⟨Z286,Z3829,Z286,Z286⟩,⟨Z972,(R Z4166 u124 124),Z972,Z972⟩,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z497,Z3943,Z497,Z497⟩,(R u21 Z1142 21),Z2050,Z2911⟩,⟨⟨Z617,Z4020,Z617,Z617⟩,Z1447,Z2359,Z3403⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z804,Z4118,Z804,Z804⟩,Z1771,Z2626⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,Z1033,(R u101 Z1933 101),Z2799⟩,⟨⟨Z517,Z3962,Z517,Z517⟩,(R u32 Z1190 32),(R (R Z2143 u44 44) u58 58),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z668 u69 69),Z4037,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1532,Z2383,Z3447⟩⟩,⟨⟨⟨Z157,Z3745,Z157,Z157⟩,⟨Z883,Z4134,Z883,Z883⟩,Z1817,Z2654⟩,⟨⟨Z406,Z3910,Z406,Z406⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z2838⟩,⟨⟨Z546,Z3980,Z546,Z546⟩,Z1227,Z2253,(R Z3262 u123 123)⟩,⟨⟨Z719,Z4054,Z719,Z719⟩,(R u32 Z1561 32),Z2412,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z764,Z4089,Z764,Z764⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2459 u64 64)⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨Z936,Z4154,Z936,Z936⟩,Z1868,Z2680⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,(R u85 Z1108 85),Z2029,Z2886⟩,⟨⟨Z595,Z4007,Z595,Z595⟩,(R (R Z1389 u89 89) u123 123),Z2329,Z3331⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u32 Z785 32),Z4106,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1734,Z2541⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,Z985,(R u101 (R Z1904 u69 69) 101),Z2765⟩,⟨⟨Z501,Z3949,Z501,Z501⟩,(R u85 Z1158 85),Z2054,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z622,Z4024,Z622,Z622⟩,(R u85 Z1475 85),Z2366,Z3425⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z810,(R Z4122 u62 62),Z810,Z810⟩,Z1791,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z365,Z3896,Z365,Z365⟩,Z1039,(R u101 Z1938 101),Z2811⟩,⟨⟨Z521,Z3968,Z521,Z521⟩,(R u32 Z1197 32),(R u59 Z2189 59),Z3199⟩,⟨⟨Z678,Z4041,Z678,Z678⟩,Z1544,Z2388,Z3458⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,⟨Z898,(R Z4138 u124 124),Z898,Z898⟩,Z1837,Z2658⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3914,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1069 85),(R u101 Z1995 101),Z2849⟩,⟨⟨Z551,Z3984,Z551,Z551⟩,Z1288,Z2260,Z3298⟩,⟨⟨Z723,Z4058,Z723,Z723⟩,Z1579,Z2416,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z745,(R Z4063 u62 62),Z745,Z745⟩,Z1597,Z2424⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z904,Z4143,Z904,Z904⟩,Z1845,Z2663⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R u21 Z1079 21),Z2009,Z2855⟩,⟨⟨Z558,Z3993,Z558,Z558⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2272 u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z773,Z4095,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),Z2467⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨Z959,(R Z4159 u62 62),Z959,Z959⟩,(R u37 Z1879 37),Z2692⟩,⟨⟨Z484,Z3936,Z484,Z484⟩,Z1128,Z2043,Z2903⟩,⟨⟨Z609,(R Z4012 u124 124),Z609,Z609⟩,Z1422,Z2342,Z3357⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z791 32),(R Z4111 u124 124),(R u32 Z791 32),(R u32 Z791 32)⟩,Z1753,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z308,Z3862,Z308,Z308⟩,(R Z1011 u28 28),(R u37 Z1909 37),Z2791⟩,⟨⟨Z507,Z3954,Z507,Z507⟩,(R u85 Z1169 85),Z2060,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z645,Z4029,Z645,Z645⟩,(R u32 Z1501 32),Z2371,Z3433⟩⟩,⟨⟨⟨Z146,Z3708,Z146,Z146⟩,⟨Z821,Z4127,Z821,Z821⟩,Z1801,Z2647⟩,⟨⟨Z379,Z3901,Z379,Z379⟩,(R u21 Z1048 21),(R u37 Z1960 37),Z2816⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,Z1205,(R (R Z2217 u105 105) u123 123),Z3245⟩,⟨⟨Z699,Z4046,Z699,Z699⟩,Z1553,Z2395,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z749,Z4081,Z749,Z749⟩,(R Z1603 u96 96),Z2428⟩,⟨⟨Z177,Z3764,Z177,Z177⟩,⟨Z922,Z4147,Z922,Z922⟩,Z1851,Z2667⟩,⟨⟨Z465,Z3923,Z465,Z465⟩,(R u21 Z1084 21),Z2019,Z2862⟩,⟨⟨Z567,Z3997,Z567,Z567⟩,(R Z1335 u89 89),(R u37 Z2278 37),Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z777,(R Z4099 u62 62),Z777,Z777⟩,Z1712,Z2478⟩,⟨⟨(R Z272 u5 5),Z3825,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z969,(R Z4163 u62 62),Z969,Z969⟩,(R u101 Z1890 101),(R Z2699 u124 124)⟩,⟨⟨Z491,Z3940,Z491,Z491⟩,(R u21 Z1132 21),Z2047,Z2908⟩,⟨⟨Z614,Z4016,Z614,Z614⟩,(R (R Z1442 u96 96) u124 124),(R Z2354 u62 62),Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z795,Z4115,Z795,Z795⟩,Z1763,(R Z2590 u113 113)⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,Z1018,(R u37 Z1913 37),Z2795⟩,⟨⟨Z513,(R Z3958 u124 124),Z513,Z513⟩,Z1182,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z651,Z4033,Z651,Z651⟩,(R u32 Z1514 32),Z2375,Z3439⟩⟩,⟨⟨⟨Z152,Z3715,Z152,Z152⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4131 u62 62),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1811,Z2651⟩,⟨⟨Z403,Z3907,Z403,Z403⟩,(R u85 Z1060 85),(R u37 Z1970 37),Z2829⟩,⟨⟨Z543,Z3977,Z543,Z543⟩,Z1220,(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,(R u32 Z1558 32),Z2408,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z757,Z4086,Z757,Z757⟩,(R u32 Z1620 32),Z2439⟩,⟨⟨Z181,Z3783,Z181,Z181⟩,⟨Z928,(R Z4151 u124 124),Z928,Z928⟩,Z1865,Z2676⟩,⟨⟨Z471,Z3928,Z471,Z471⟩,(R u85 Z1104 85),Z2025,(R Z2883 u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4002,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2311 101),Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z782,Z4103,Z782,Z782⟩,Z1727,Z2485⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z980,(R Z4167 u62 62),Z980,Z980⟩,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z498,Z3944,Z498,Z498⟩,(R u21 Z1144 21),Z2051,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,(R u21 Z1449 21),Z2361,Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z805,Z4119,Z805,Z805⟩,Z1774,Z2627⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,Z1036,(R u101 Z1934 101),Z2801⟩,⟨⟨Z518,Z3963,Z518,Z518⟩,(R u32 Z1191 32),(R Z2165 u105 105),(R u59 Z3024 59)⟩,⟨⟨(R Z669 u69 69),Z4038,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,Z2385,Z3449⟩⟩,⟨⟨⟨Z158,Z3746,Z158,Z158⟩,⟨Z894,Z4135,Z894,Z894⟩,Z1818,Z2655⟩,⟨⟨(R u1 Z408 1),Z3911,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1065 85),(R u101 Z1986 101),Z2839⟩,⟨⟨Z547,Z3981,Z547,Z547⟩,(R Z1229 u96 96),Z2254,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z720,Z4055,Z720,Z720⟩,(R u32 Z1562 32),Z2413,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z765,Z4090,Z765,Z765⟩,(R (R u32 Z1630 32) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z185,Z3811,Z185,Z185⟩,⟨Z941,Z4155,Z941,Z941⟩,Z1869,Z2683⟩,⟨⟨Z475,Z3932,Z475,Z475⟩,(R u85 Z1109 85),Z2030,Z2888⟩,⟨⟨Z596,Z4008,Z596,Z596⟩,(R (R Z1390 u89 89) u123 123),Z2330,Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z786,Z4107,Z786,Z786⟩,Z1735,Z2553⟩,⟨⟨Z291,Z3856,Z291,Z291⟩,Z989,Z1905,Z2766⟩,⟨⟨Z502,Z3950,Z502,Z502⟩,(R u85 Z1159 85),Z2055,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,(R u85 Z1481 85),Z2367,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z812,Z4123,Z812,Z812⟩,Z1796,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z372,Z3897,Z372,Z372⟩,Z1040,(R u101 Z1941 101),Z2812⟩,⟨⟨Z522,Z3969,Z522,Z522⟩,(R u32 Z1199 32),(R (R Z2192 u41 41) u44 44),(R Z3208 u125 125)⟩,⟨⟨Z688,Z4042,Z688,Z688⟩,Z1545,Z2389,Z3460⟩⟩,⟨⟨⟨Z162,Z3755,Z162,Z162⟩,⟨Z899,(R Z4139 u62 62),Z899,Z899⟩,(R Z1839 u44 44),Z2659⟩,⟨⟨(R u65 Z434 65),(R Z3915 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1073 85),(R u101 Z1996 101),Z2850⟩,⟨⟨Z554,Z3985,Z554,Z554⟩,Z1305,Z2262,Z3304⟩,⟨⟨Z724,Z4059,Z724,Z724⟩,Z1591,Z2417,Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
