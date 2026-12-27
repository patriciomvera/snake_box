import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2730253 : Store4 := (node (node (node (node (node (lf 286727) (lf 105015642742935) (lf 1843297) (lf 3391829)) (node (lf 82209907429036952849055752) (lf 680003) (lf 62129722662957) (lf 136349106503696)) (node (lf 2214846489) (lf 7449731087) (lf 137454121795762) (lf 15302156388)) (node (lf 1417379) (lf 48934106603545) (lf 141304358969585) (lf 123159530176596))) (node (node (lf 1122437) (lf 8120508441) (lf 107598678058756990325784612) (lf 3473761)) (node (lf 12147990661) (lf 1026932878448541828) (lf 69826572574767) (lf 876568)) (node (lf 303139) (lf 132505178579089) (lf 17181909208) (lf 13087604776)) (node (lf 11611185293) (lf 123159866687700) (lf 3514795) (lf 139653010145376))) (node (node (lf 13355901063) (lf 139100906021045) (lf 130857051930790) (lf 3441009)) (node (lf 118208171532423) (lf 12101532535097922191368) (lf 62129856716849) (lf 10469859356)) (node (lf 125906229502117) (lf 51132995625029) (lf 14020088513050675347516) (lf 123157382692916)) (node (lf 12819226767) (lf 68725718556749) (lf 3522847) (lf 12819226767))) (node (node (lf 1155085) (lf 140200551866551) (lf 136905372803301) (lf 3391869)) (node (lf 51131384602653) (lf 14027432133) (lf 958547) (lf 11274616867)) (node (lf 89464347790445215167578120) (lf 103367511432038939215151126) (lf 69826438225983) (lf 136351656640566)) (node (lf 1080961229026295952) (lf 69825498701911) (lf 3522881) (lf 1080961229026295952)))) (node (node (node (lf 1204357) (lf 104465886920854) (lf 12986944727638820388896) (lf 3539285)) (node (lf 7674638247921714299016) (lf 1728707) (lf 139104396091621) (lf 10603446296)) (node (lf 18143888220177) (lf 16040845519) (lf 8389566565) (lf 1925283)) (node (lf 1532067) (lf 8120901719) (lf 141304224686305) (lf 138552693194836))) (node (node (lf 1351813) (lf 12819325083) (lf 1062977070778040484) (lf 3342691)) (node (lf 116558702723204) (lf 5839052807) (lf 16175194287) (lf 16912449560)) (node (lf 1466531) (lf 5839167571) (lf 8523849851) (lf 125355600674856)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3326223) (lf 138553766936676))) (node (node (lf 1140924423) (lf 139100905971869) (lf 62129454227497) (lf 3359091)) (node (lf 1677910025) (lf 1695949) (lf 13577312605488242360368) (lf 10940039198)) (node (lf 8412490009117514285188) (lf 12544308436063486623812) (lf 14020088509751603462204) (lf 136351522422836)) (node (lf 7583703085) (lf 105181121531399715726917660) (lf 3506473) (lf 7583703085))) (node (node (lf 112710479126669) (lf 140200551833759) (lf 1117024664621449384) (lf 3539325)) (node (lf 1302559) (lf 15906480325) (lf 974899) (lf 12214255651)) (node (lf 128104984289445) (lf 122610110881991) (lf 14093884496544365527102) (lf 14362894422)) (node (lf 12550856883) (lf 69825498701855) (lf 3408201) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 450585) (lf 141302345375905) (lf 3490135)) (node (lf 1204243) (lf 6778626117) (lf 139104396091565) (lf 12080021528)) (node (lf 2214797329) (lf 7583965261) (lf 7852433461) (lf 16644333688)) (node (lf 7315267629) (lf 53332287332377) (lf 3219847) (lf 14362173526))) (node (node (lf 1006706695) (lf 4094124061) (lf 16040927399) (lf 3457381)) (node (lf 47830433718291) (lf 14430036103) (lf 17114718383) (lf 92369446043676)) (node (lf 88253503491431971867082756) (lf 5839151123) (lf 17114833147) (lf 136350717116456)) (node (lf 7449600047) (lf 53332555816989) (lf 3375385) (lf 16912449643))) (node (node (lf 2751537157) (lf 8523341883) (lf 7584161833) (lf 3408249)) (node (lf 50029859676187) (lf 1695939) (lf 141303419363505) (lf 116558836432926)) (node (lf 11745435815) (lf 14295916741) (lf 141304224653501) (lf 13087719478)) (node (lf 97318524493969) (lf 139103322218701) (lf 3391797) (lf 97318524493969))) (node (node (lf 87420906365063) (lf 516157) (lf 1007723) (lf 3441023)) (node (lf 86441664369572614550798350) (lf 8707854109071898083468) (lf 811091) (lf 1597603)) (node (lf 1044928033423917192) (lf 999917878962176150) (lf 140204578824383) (lf 1597547)) (node (lf 3557187621) (lf 69825364418591) (lf 3162443) (lf 3557187621)))) (node (node (node (lf 873787397950718084) (lf 991285) (lf 1876069) (lf 3318163)) (node (lf 14161240211) (lf 125908377247941) (lf 8855504637150434525356) (lf 14227767320)) (node (lf 88521357631633) (lf 62128917192721) (lf 8523800631) (lf 17046986878)) (node (lf 11879686309) (lf 8120901657) (lf 3350935) (lf 139652339056726))) (node (node (lf 13355786375) (lf 8389107757) (lf 130857454813382) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 5436399625) (lf 62129856946281) (lf 13087506460)) (node (lf 99517145063557) (lf 14430134419) (lf 16846119099) (lf 12080144436)) (node (lf 16040468655) (lf 68725987057749) (lf 3326235) (lf 139654083887216))) (node (node (lf 92918464454791) (lf 69823216705591) (lf 15638241449) (lf 3506553)) (node (lf 120407194837147) (lf 7315529805) (lf 9445818464107209818288) (lf 131951999451166)) (node (lf 12282355879) (lf 1761367) (lf 1153060609606779068) (lf 125356540198966)) (node (lf 132503030833297) (lf 1826911) (lf 3375425) (lf 132503030833297))) (node (node (lf 26939175854089) (lf 499745) (lf 2056427) (lf 92368640737296)) (node (lf 8191210140077751713934) (lf 7449747535) (lf 2056371) (lf 14362632278)) (node (lf 483375) (lf 1777753) (lf 1153061708313116862) (lf 16912449603)) (node (lf 1499191) (lf 140202833862815) (lf 3293515) (lf 1499191))))) (node (node (node (node (lf 286739) (lf 104465887019174) (lf 12986944728738600517712) (lf 3424597)) (node (lf 114910844559503) (lf 811075) (lf 68726792429645) (lf 138548129792016)) (node (lf 53328528793625) (lf 100949364644900102929432590) (lf 8389599349) (lf 876579)) (node (lf 1532077) (lf 6510288983) (lf 141304358969569) (lf 125358553464916))) (node (node (lf 11074084997) (lf 4228358203) (lf 107598678076773038304034852) (lf 3490145)) (node (lf 14295474309) (lf 1026937276495052932) (lf 13503521126143666798638) (lf 1925144)) (node (lf 811043) (lf 1080987069898670284) (lf 16712007896) (lf 116559507521576)) (node (lf 15906218149) (lf 6241869851) (lf 3547567) (lf 15301697636))) (node (node (lf 13356032135) (lf 139100906021021) (lf 1908841) (lf 3457393)) (node (lf 118209782210711) (lf 12101532535098593296392) (lf 62129722499121) (lf 136349911810076)) (node (lf 125905692565637) (lf 102762974726248130400632900) (lf 14020088513050675216444) (lf 125356405981236)) (node (lf 16040583343) (lf 51132995575837) (lf 3227941) (lf 16040583343))) (node (node (lf 9887797121271134789636) (lf 140200551866527) (lf 132506789388457) (lf 3416479)) (node (lf 10478164998020239958042) (lf 15906513101) (lf 1007735) (lf 11275624488)) (node (lf 97318121824421) (lf 103367511405016791359471638) (lf 14093884496544902529118) (lf 138550679928886)) (node (lf 12282405043) (lf 53332690001951) (lf 3547567) (lf 12282405043)))) (node (node (node (lf 1335429) (lf 855784546461073558) (lf 123709890961617) (lf 3359063)) (node (lf 7674638256168252850316) (lf 1859779) (lf 132507057823949) (lf 286744)) (node (lf 2214830105) (lf 1712209) (lf 8389566549) (lf 16107044899)) (node (lf 1053944579064430754) (lf 5973401625) (lf 141303956250849) (lf 139652204838996))) (node (node (lf 1613957) (lf 16845889723) (lf 1044961022799544484) (lf 3375461)) (node (lf 116560313335940) (lf 12027664488512300269574) (lf 140203907735759) (lf 17046683672)) (node (lf 1859747) (lf 6107603027) (lf 8389615707) (lf 11275165736)) (node (lf 4228259887) (lf 1810525) (lf 3440913) (lf 139653278580836))) (node (node (lf 1677795335) (lf 139100905906333) (lf 8121032805) (lf 3506547)) (node (lf 10330573015638421454856) (lf 1679555) (lf 13577312604388730732592) (lf 92369580261406)) (node (lf 1368103) (lf 12544308438262509879364) (lf 141304224768221) (lf 138550545711156)) (node (lf 7583703081) (lf 139103322218715) (lf 3309867) (lf 7583703081))) (node (node (lf 112711552835717) (lf 140200551768223) (lf 893035) (lf 3359103)) (node (lf 34636696870935) (lf 13758931085) (lf 1007715) (lf 12215148598)) (node (lf 792726454291169416) (lf 122610110881943) (lf 14093884494345342271550) (lf 15033983072)) (node (lf 12282388627) (lf 69825364451415) (lf 3424585) (lf 12282388627)))) (node (node (node (lf 1597575) (lf 991287) (lf 1859683) (lf 3539287)) (node (lf 1237139) (lf 6778691653) (lf 139104127590605) (lf 12214255640)) (node (lf 53328528744465) (lf 7584096337) (lf 8523817079) (lf 16912449571)) (node (lf 4094009381) (lf 8120901717) (lf 3227907) (lf 131955757547606))) (node (node (lf 4764803079) (lf 8389107771) (lf 15637995687) (lf 3506533)) (node (lf 47830836387863) (lf 963883583311200390) (lf 16040714415) (lf 98966515908636)) (node (lf 99517413531813) (lf 14430150867) (lf 16980599003) (lf 138549740404776)) (node (lf 7449468943) (lf 68725718605909) (lf 3408153) (lf 17047576702))) (node (node (lf 1677860873) (lf 8523341879) (lf 8121032745) (lf 3424633)) (node (lf 10404369013426366930962) (lf 1794243) (lf 141303419347121) (lf 117658348077086)) (node (lf 100616656707719) (lf 14832836821) (lf 139104127525053) (lf 116560447045686)) (node (lf 132503030849705) (lf 139103322218653) (lf 3506485) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 4228358177) (lf 1941739) (lf 3506559)) (node (lf 86441664369572614550765582) (lf 1695823) (lf 679987) (lf 14227767331)) (node (lf 1044931881915957384) (lf 972895731106496662) (lf 1153061709118554334) (lf 16107724912)) (node (lf 11363716799950764785700) (lf 123710025195679) (lf 3195211) (lf 11363716799950764785700)))) (node (node (node (lf 2483101701) (lf 335897) (lf 55531981545509) (lf 3375457)) (node (lf 12147990675) (lf 125907840311429) (lf 9298240007368015970476) (lf 14362001432)) (node (lf 123705863954577) (lf 132506252353743) (lf 2039929) (lf 98967321215016)) (node (lf 12685025453) (lf 136903762043093) (lf 3416479) (lf 125359358771296))) (node (node (lf 10134610055) (lf 8389107741) (lf 130857454813350) (lf 3342703)) (node (lf 100615985488019) (lf 5436383241) (lf 62129856946257) (lf 116558702215196)) (node (lf 125906229469349) (lf 14698569875) (lf 9372081034554964132026) (lf 13087703092)) (node (lf 12819226791) (lf 53332555767837) (lf 3391773) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 69823216705567) (lf 16712081641) (lf 3187075)) (node (lf 120407060603027) (lf 6241755205) (lf 9445818464106941382832) (lf 136350046027806)) (node (lf 12282290311) (lf 52232641372183) (lf 1139548160517701820) (lf 12214689846)) (node (lf 132503030800529) (lf 53332690034775) (lf 3408193) (lf 132503030800529))) (node (node (lf 44531361898505) (lf 1441185969645944864) (lf 1941613) (lf 98965710602256)) (node (lf 1318945) (lf 5436465167) (lf 1859795) (lf 15033172003)) (node (lf 483363) (lf 53332287348821) (lf 141304359002361) (lf 16913031292)) (node (lf 34638307680279) (lf 140202699612375) (lf 3342667) (lf 34638307680279))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465887019158) (lf 12986944728738600517664) (lf 3473749)) (node (lf 6493974569610265067656) (lf 1614019) (lf 68726792429613) (lf 139647641436176)) (node (lf 53328528793617) (lf 14966972615) (lf 8121131109) (lf 1925155)) (node (lf 1433763) (lf 66526963769431) (lf 141304224751857) (lf 131955623329876))) (node (node (lf 13221568645) (lf 12819341499) (lf 130307766132901) (lf 3514795)) (node (lf 14295670941) (lf 1630279) (lf 17114734831) (lf 16107044888)) (node (lf 1351843) (lf 1080987069898670224) (lf 140754200363224) (lf 117659019165736)) (node (lf 15906349229) (lf 14967087323) (lf 3383707) (lf 131956697071716))) (node (node (lf 7305658333200028598407) (lf 103915996946589) (lf 66528037642341) (lf 3482023)) (node (lf 118209782145159) (lf 12101532535098593280008) (lf 13577312605488510992464) (lf 139648446742556)) (node (lf 125906229436549) (lf 12544200349672429731908) (lf 14020088513050138345532) (lf 12080472116)) (node (lf 1450033) (lf 68725718556701) (lf 3375401) (lf 1450033))) (node (node (lf 86321394720901) (lf 105015642808479) (lf 136904835899561) (lf 3441021)) (node (lf 10478164998020239958028) (lf 14027432077) (lf 974947) (lf 12080021539)) (node (lf 92919941079177) (lf 103367511432038939215052822) (lf 14093884496544902529086) (lf 139650191573046)) (node (lf 12550840499) (lf 69825498701903) (lf 3227975) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 450613) (lf 141302345441489) (lf 3408215)) (node (lf 7674638256168252850312) (lf 1613893) (lf 132507057823917) (lf 1335320)) (node (lf 53328528777241) (lf 6510223439) (lf 8389566517) (lf 16107462768)) (node (lf 1417261) (lf 6510288981) (lf 1157564759124345056) (lf 123159664394326))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3391845)) (node (lf 116560313417860) (lf 14430101703) (lf 140203907735727) (lf 10469269532)) (node (lf 1351717) (lf 5704933395) (lf 8523833435) (lf 15771959336)) (node (lf 3288719375) (lf 53332555817045) (lf 3457297) (lf 16643981419))) (node (node (lf 1140924421) (lf 1135011022429847708) (lf 7047258153) (lf 3252619)) (node (lf 17044376608787) (lf 1794253) (lf 141303419363565) (lf 98966650126366)) (node (lf 100617059377319) (lf 12544308438262711230532) (lf 141304224768189) (lf 139650057355316)) (node (lf 7583703057) (lf 139103053766813) (lf 3326251) (lf 7583703057))) (node (node (lf 918828892453707908) (lf 1144019321196298414) (lf 909419) (lf 3383707)) (node (lf 52231030431771) (lf 15906611405) (lf 1007699) (lf 548899)) (node (lf 1044931881915957412) (lf 119311441649815) (lf 141304358887615) (lf 15301640259)) (node (lf 12550824083) (lf 52232909938719) (lf 3457353) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 434217) (lf 13060772240729089523746) (lf 3178845)) (node (lf 1269907) (lf 5704818693) (lf 139104127590573) (lf 548888)) (node (lf 6509830169) (lf 6510223377) (lf 8121147479) (lf 16912769148)) (node (lf 3020201997) (lf 5973385241) (lf 3252619) (lf 136353804124246))) (node (node (lf 10134560903) (lf 4094074909) (lf 15235342503) (lf 3342701)) (node (lf 47830433718279) (lf 4765294601) (lf 9372026984762365821102) (lf 100066027552796)) (node (lf 95119098552453) (lf 14698586323) (lf 16980598971) (lf 139649252048936)) (node (lf 11879702695) (lf 51133398294557) (lf 3522841) (lf 136355548954736))) (node (node (lf 2751602697) (lf 8523341871) (lf 16175145189) (lf 3449251)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 123155906297886)) (node (lf 12282306727) (lf 14564368581) (lf 1153060609606910172) (lf 117659958689846)) (node (lf 97318390276241) (lf 139103053717661) (lf 3359031) (lf 97318390276241))) (node (node (lf 927837190414786694) (lf 516129) (lf 1958123) (lf 3539327)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 111830139851395718072385586) (lf 14228414548)) (node (lf 1044931881915941000) (lf 999917878962077846) (lf 1153061709118554302) (lf 16643981379)) (node (lf 12685058213) (lf 140202833862871) (lf 3244363) (lf 12685058213)))) (node (node (node (lf 4630585349) (lf 991273) (lf 107598678076773038304280644) (lf 3408225)) (node (lf 14295474323) (lf 125908377182341) (lf 1957999) (lf 15033171992)) (node (lf 123156108132508) (lf 123709085573265) (lf 13872496543863466164312) (lf 100066832859176)) (node (lf 11879686285) (lf 136904298930391) (lf 3449251) (lf 136354475212896))) (node (node (lf 11208351879) (lf 68723570810909) (lf 127558517047462) (lf 3375473)) (node (lf 118209782145171) (lf 12101532535098593296452) (lf 62129856946225) (lf 117658213859356)) (node (lf 125905424130181) (lf 8043744303020015894674) (lf 2072701) (lf 116560312827956)) (node (lf 11745419407) (lf 68725987057741) (lf 3440925) (lf 139654620758136))) (node (node (lf 79174032212100) (lf 69823216672815) (lf 16175145129) (lf 3219847)) (node (lf 1286173) (lf 7315497029) (lf 974965) (lf 138549069316126)) (node (lf 6715398561535624495238) (lf 103367511432038939215151174) (lf 1153060608667254972) (lf 15772074038)) (node (lf 1080961229026328744) (lf 69825498701915) (lf 3440961) (lf 1080961229026328744))) (node (node (lf 44533509398543) (lf 565315) (lf 68727060930661) (lf 100065222246416)) (node (lf 2214846493) (lf 7449731143) (lf 1859763) (lf 15033720928)) (node (lf 10994736881380318609442) (lf 5973401685) (lf 141304359002353) (lf 17047249022)) (node (lf 93696104730988573316399126) (lf 140202699579599) (lf 3359055) (lf 93696104730988573316399126))))) (node (node (node (node (lf 1106053) (lf 100617260679318) (lf 12986944728738332016672) (lf 3490133)) (node (lf 7674566190327676371080) (lf 1630403) (lf 110016382146554406048989228) (lf 10469212184)) (node (lf 6509830175) (lf 16040714439) (lf 8121131093) (lf 1335403)) (node (lf 1532079) (lf 53332287348761) (lf 141304224751841) (lf 136353669906516))) (node (node (lf 11074117765) (lf 16845873339) (lf 1062977070778040516) (lf 3539297)) (node (lf 14295670917) (lf 5839118407) (lf 16175194319) (lf 16643981336)) (node (lf 1368227) (lf 1728595) (lf 2056315) (lf 123156577386536)) (node (lf 15906218125) (lf 14698569883) (lf 3178765) (lf 136354743648356))) (node (node (lf 1122313) (lf 139100905971885) (lf 7584161893) (lf 3506545)) (node (lf 963857191810515078) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 10603487262)) (node (lf 8412526040113757855906) (lf 12544308438262711230546) (lf 114852565098911132447113276) (lf 131953475846196)) (node (lf 7583703087) (lf 105180088500219139439820828) (lf 3408169) (lf 7583703087))) (node (node (lf 95118293082253) (lf 140200551833775) (lf 136905372803241) (lf 3506557)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 974931) (lf 12080930868)) (node (lf 97318121824393) (lf 119311441748167) (lf 14093884496544902398014) (lf 14228676692)) (node (lf 12148170899) (lf 53332689936415) (lf 3375433) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 450601) (lf 141302345441441) (lf 3424599)) (node (lf 7674638256168252833928) (lf 5704884293) (lf 139104396091597) (lf 11274616856)) (node (lf 6509830173) (lf 7583965263) (lf 7852564565) (lf 16643981347)) (node (lf 4094042157) (lf 66526963769429) (lf 3195139) (lf 125358687682646))) (node (node (lf 1105927) (lf 1548349) (lf 15638225063) (lf 3424613)) (node (lf 1237015) (lf 13893165191) (lf 132507191861423) (lf 10940022812)) (node (lf 55528894308389) (lf 6107619411) (lf 8523833403) (lf 131952670539816)) (node (lf 7449485359) (lf 68725987057755) (lf 3211543) (lf 16644923512))) (node (node (lf 1677795333) (lf 1564735) (lf 8121098345) (lf 3375481)) (node (lf 32437673631771) (lf 1925325) (lf 132507192107185) (lf 100066161770526)) (node (lf 96218610196615) (lf 14832804051) (lf 139105067180221) (lf 12214362166)) (node (lf 91882494582086001678942224) (lf 139103322218709) (lf 3326257) (lf 91882494582086001678942224))) (node (node (lf 9961593105863934074886) (lf 1144019321196232862) (lf 876643) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 1007667) (lf 1597475)) (node (lf 8560081976655523119240) (lf 999917878962176198) (lf 141304358756543) (lf 15302418532)) (node (lf 1482805) (lf 69825364418639) (lf 3490121) (lf 1482805)))) (node (node (node (lf 1597587) (lf 434201) (lf 1876195) (lf 3277149)) (node (lf 1728659) (lf 6778560517) (lf 139104127393965) (lf 1597464)) (node (lf 6509830161) (lf 7583965201) (lf 8523800663) (lf 17046683683)) (node (lf 7315365933) (lf 6510288921) (lf 3326211) (lf 138552827412566))) (node (node (lf 11208302727) (lf 8389107765) (lf 16040648871) (lf 3211631)) (node (lf 47832446984211) (lf 7047094343) (lf 1974385) (lf 10469531676)) (node (lf 125905692598437) (lf 14698602707) (lf 17114816699) (lf 100067638165556)) (node (lf 12819243183) (lf 53332555767885) (lf 3277083) (lf 138554572243056))) (node (node (lf 2751668233) (lf 8523341855) (lf 16712016101) (lf 3473785)) (node (lf 102815008792731) (lf 6241787981) (lf 8892402629997261095088) (lf 125354929586206)) (node (lf 11342766215) (lf 990910679573217476) (lf 1153060609606910140) (lf 123157516910646)) (node (lf 132503030833321) (lf 139103053652125) (lf 3350935) (lf 132503030833321))) (node (node (lf 927837191354310790) (lf 499761) (lf 1925347) (lf 9663873040)) (node (lf 8191210140627843072142) (lf 6376005711) (lf 2056419) (lf 14362001443)) (node (lf 385059) (lf 999917328870719638) (lf 1153061709118423230) (lf 16644595832)) (node (lf 103366241173668) (lf 123710025162911) (lf 3260747) (lf 103366241173668)))) (node (node (node (lf 2483134469) (lf 991257) (lf 107598678076773038304280612) (lf 3440993)) (node (lf 14295670931) (lf 954875284410613892) (lf 69826572574799) (lf 15301640216)) (node (lf 1335331) (lf 123709085556881) (lf 17181909224) (lf 11274838056)) (node (lf 15906250925) (lf 136904298930389) (lf 3482023) (lf 138553498501216))) (node (node (lf 11208417415) (lf 103916399665309) (lf 130857454583974) (lf 3408241)) (node (lf 100615985488007) (lf 12101460473105837752328) (lf 62129856913489) (lf 125354795368476)) (node (lf 99517413499013) (lf 1744981) (lf 14020088513050675347548) (lf 117659824472116)) (node (lf 16040452263) (lf 68725987057693) (lf 3522845) (lf 139654889193596))) (node (node (lf 92368171745412) (lf 105015911309471) (lf 16712016041) (lf 3375485)) (node (lf 51131384569883) (lf 7315496973) (lf 1007733) (lf 139648580960286)) (node (lf 1384489) (lf 103366625961301253300994070) (lf 2089087) (lf 131953610063926)) (node (lf 1080961229026328720) (lf 53332690001999) (lf 3506497) (lf 1080961229026328720))) (node (node (lf 26939175837705) (lf 581699) (lf 62129722662989) (lf 123154966773776)) (node (lf 53328528793629) (lf 5302181903) (lf 1728691) (lf 15301640227)) (node (lf 1433773) (lf 66526426882133) (lf 141304359002337) (lf 117661971955796)) (node (lf 105015642841255) (lf 9371954918371161129118) (lf 3375445) (lf 105015642841255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f063bf83850f01 0x1f041c7837f0f19 0x1e360f18204871f 0xd823e0c5290acd) (w 0x13b41a147c38652 0x167c33286050a7e 0x108c31786310b3a 0x1f1623e8293088e)) (q (w 0x1f1e27384ed0acd 0x18fc3e4c6630c59 0xd94273835e8f97 0xd96336860a86bf) (w 0x19823e6c66d0ba9 0x1f4630e87cf8cc6 0x1f5620287d38a7e 0x10ea3ebc483077a))) (q (q (w 0x19b433547d989fa 0x159c3eec65f0fb7 0x14a428b83f10a86 0x16ee33185ba8fbf) (w 0x1f86305866d0bfd 0x15622f9c65d0be5 0x19b430d465d8a62 0x101c3f2c66b0fc7)) (q (w 0x1fa63f083488fcf 0x19262d2864909e9 0x14923f5c57b0a49 0x9a410245258b06) (w 0x1fbe33186008fdb 0x1f8c30547f18c3a 0x10f23f9c35d0fc7 0x189431147f582aa)))) (q (q (q (w 0x9ec20385df0c47 0x1fde32a86028bbf 0xd743fcc4ed0ac5 0x1ff609d842a8ff7) (w 0x159a3ffc5310aad 0x55c022480184a6 0x19762bf865c9007 0x18f205cc5af0171)) (q (w 0x18642fc45af8cda 0x20160be82c70b96 0x62403c153040d 0xc043fd4809813e) (w 0x13841a642ff85fe 0x16642e64345868a 0x9242ac45cd82fa 0x202e28b87bc8ff7))) (q (q (w 0x1742406c1990315 0x1ddc00c45d18cc6 0x191430247778e22 0x20461a4880f8c62) (w 0x1fc420448138842 0x1a94222869e902b 0x20660aa843e902f 0x62a40dc14d0411)) (q (w 0x20541a6481d84c2 0x207e3128606902b 0x5c2410c57b0a3d 0x194a411c125024e) (w 0x14b42b348258caa 0x13fe27f8206904f 0x5f21e6c3cd05a9 0x16bc335417d8b96))))) (q (q (q (q (w 0x172e0ab81728b5f 0xea2414c19b0315 0xd8206dc33b01b6 0x1954332433b8f8e) (w 0x202605388089057 0x150a416c38d0e79 0x1f742a0482f89c6 0x1aac2c086a49063)) (q (w 0x20d61c686989067 0x11ec23e84290d3d 0x20e6174849a906f 0x10cc41dc3790a45) (w 0x20fe29c8500907b 0x18da420c1070d11 0x17ce25182c70be6 0x19c431bc6550c1d))) (q (q (w 0x211632a85ea9087 0x212616188478c3e 0x212e08b8055080e 0x1a7a426c64d0b25) (w 0x68c24d484f884e 0x5d2428c4270856 0x214e24d819f0346 0x62a42ac3550855)) (q (w 0x20243484857848e 0xa1c0aa8693041a 0x1a4242cc043024e 0xa1c404885b842a) (w 0x90442b485d8d1e 0x10c093885c8483 0x21342fa485790b2 0x101a426c2c7000a)))) (q (q (q (w 0x8ac29d48598c46 0x21760f58501040a 0x100a42fc20f0d25 0x83434847d38fa6) (w 0x218e3e8854290c3 0x1a4c432c20f0d1d 0x14a423e883290cf 0xd72419c5430a92)) (q (w 0x213a434c51707c2 0x213e146829308f6 0x21ae30086630bd1 0xd64436c3a10a45) (w 0x21be42b84330802 0x143c20487f10685 0x156c34f83ab0526 0x58c0cd819f0852))) (q (q (w 0x19dc0f081df022e 0x77e0da86a50626 0x1a4c0c581e510c1 0x1a8c093815503aa) (w 0x10d419b85330a02 0x78c42d41e1836a 0x784347815d10b7 0x10c09381b503be)) (q (w 0x215c34c883d0866 0xcdc29985010b0a 0x21c621a886f0d36 0x5d242dc85b10bd) (w 0x640c5813500b6 0x83434881e703ca 0x1a3c0aa81510d26 0x10c093828710b6)))))) (q (q (q (q (q (w 0x5d242dc6a30866 0x640c581350042 0x83434881e703ca 0x54434988738d46) (w 0x1a1a43ac12702aa 0xeac1dd83a901b2 0x1a242ce861f0812 0x212c16183e90bd6)) (q (w 0x45c43a868f00aa 0xa94438885b0cee 0x1a6441e84330086 0xc4c2bd86ab10ae) (w 0x14cc28085850d4a 0x1a8c15682d5066e 0x10d4437869b050e 0x21cc0f081de8753))) (q (q (w 0x1a3c0aa81510d26 0x14cc28083a908a2 0x49c14382d5066e 0x20f421a84330086) (w 0xab442b86990d46 0x1614352886f0d36 0xaf442784ca83bf 0x109a0f0c4510396)) (q (w 0xa34149869f0926 0x156c117827a8753 0x132c264847b0ac2 0x17ac2ce85dd0c82) (w 0x158622881cb057a 0x148a2eec4930851 0x1402427c43306ce 0x62c0f6885b8a6a)))) (q (q (q (w 0x10a414d81370032 0xd2214dc493084e 0x124e2f4859b0c02 0x1a7c2878447057a) (w 0xa1c0a8829b10e3 0x20f40218127054a 0x161435283130d46 0x10d442b86990752)) (q (w 0xa8c178429b8866 0x7dc0d080290282 0x8ac2a6854b0316 0xdb40f182050a02) (w 0xa1c10a85230d22 0x219434981590d46 0x167432084cb08f6 0x11440e582bd0bd6))) (q (q (w 0xea4427829b0d1e 0x10cc09382a503be 0x215c34c883d086a 0x1a94189886f0d36) (w 0x46407b41df8b0a 0x95c34986890186 0x1a4a14dc24f04a6 0x109c43842a3841a)) (q (w 0xc8c17082e30752 0x10cc20082a503be 0x215c34c883d086a 0xc4c437869b055a) (w 0x62a0efc5850d4a 0xf32121c2430496 0xac178424b87ae 0xb540c58019092e))))) (q (q (q (q (w 0x39c06c80d7012a 0x36a178c24b0486 0x19416a80190a66 0x19612582f100d2) (w 0x62c00c80290351 0x156c0738535012a 0xc8c17182e50106 0x1d403b824300ca)) (q (w 0x1a61258127037a 0x18b4347812f0841 0x6a4348859b03aa 0xaf401480a10bd2) (w 0x254223818b0032 0x156c073869f0a6a 0xb8c17283a9084e 0xa94192832305c2))) (q (q (w 0x90c143824b0d4a 0x1f942b340778d46 0x36e1f484070107 0xa6c0328689020e) (w 0x95c06d40658d46 0x94c05c81fc81b7 0x5542c786930b22 0x134024868f000a)) (q (w 0x17542d6808100aa 0x186c31085a50b3e 0x2e634a868b0296 0x3dc07a822904d9) (w 0x39e34981fd015e 0x62c16a806b0031 0x3d412f80d901aa 0x12035c0c301ee)))) (q (q (q (w 0x179a024c04d0092 0x94c15f80e70f9a 0x164c03586930092 0xf9416385f50b2a) (w 0x102420383b70682 0x1a2417880610172 0x19dc0e6811701b6 0x49c152807700ca)) (q (w 0x1a2c21a84330296 0xc4c35586950d42 0x13b427384e10d4a 0xcb419584f309e2) (w 0x1a8c34d82ad00d2 0x19614384010086 0x1940a8815910cd 0x1a62cc859680cb))) (q (q (w 0xb1c15f85fb0092 0x101c1db834107ca 0xcac2f3861b0812 0x26c00c4049865a) (w 0x1a4403bc0a100d7 0x196c2f840b9841a 0xb7c03182c70b4e 0x132c0b0801f032a)) (q (w 0x16ac32085c90102 0x17ac2f7859d0b42 0x1a3c22880550586 0x127c05c869302aa) (w 0x49c15282870aca 0x1a5435080430296 0x158200fc1cd01ba 0x81416a84f90752))))))) (q (q (q (q (q (q (w 0x3e422880d91096 0x564061868f00ea 0x93c129869302aa 0x1242d2866b003e) (w 0x36c34481190cee 0xa1c125806501f6 0x10d42198043054a 0x1a8434586a3107a)) (q (w 0x21bc34d82ad0d2a 0x1a94189857b0d56 0xcac27684e70b0a 0x7e42b869903be) (w 0xa3414987fd0d3d 0x83434888150093 0x78434781550d26 0x16742cf85eb0c86))) (q (q (w 0x43c204861f0c42 0x138400f86870776 0x1614352831303be 0x20f421a8433054a) (w 0x20e200fc8570d32 0x5d4215819f09a6 0x163202ac13b0852 0xd9c0f685010a6e)) (q (w 0x4f4291818b0032 0x1544304063826e 0x2052032c6930d46 0xb541908677022e) (w 0x4cc26b818b0a72 0x142c351812702c6 0x79c28086a90772 0x140411381f680eb)))) (q (q (q (w 0x5d40eb818b03ca 0x1674301834c8103 0x2e623d853f0cca 0x20409c801900ea) (w 0x1a44294852306ce 0x1a942c0820d0d56 0xa1c032869f088e 0x142c3518043024e)) (q (w 0x1a4c34c86a90772 0x166c300834480eb 0x11c15f85e901ab 0x1aa41dc82a500ea) (w 0x12443040758d32 0x1d6349869900ea 0xa4c34f80630855 0x49c2008287051a))) (q (q (w 0x1a7a031c6a30086 0x20dc23e816500ca 0x19841a184ed0a7e 0xaf42f4859b0c02) (w 0x142c15286a500c6 0x18e34c86a90772 0x187c2a182790811 0x17ac2cd859d0cc2)) (q (w 0x14a402482bd0bd2 0x160410686ab0d22 0xee428582a500c6 0x18e34986990d52) (w 0xd0c032c4f10839 0x39e2cd86010c5a 0x9ea031c07500c5 0x12405c40758476))))) (q (q (q (q (w 0x1aac34884d70a52 0x19dc2c0820d03b6 0xc2c18983150d4a 0x5540a8869300c6) (w 0x20f421a84370866 0xee4285869b055a 0x12642b86990d52 0x1a1a031c3b90689)) (q (w 0x8dc11d869100ee 0x14e40f4850080ef 0x123416a818b066e 0xa4c34f84270916) (w 0x18a05cc6a3051a 0x150c332859d0c06 0x1aac294850b00ee 0x57405c83b90b02))) (q (q (w 0x10cc0218127050e 0x1a6c156883d086a 0x21bc02488570d32 0x217a031c01f0d52) (w 0x124347806302b2 0x782031c86f003e 0x109a05cc5e90c7e 0x1a7c23d8343051a)) (q (w 0x150c419854909da 0x2e42cd86010cc2 0x18c352831300ee 0x10c09382a5050e) (w 0x142c41e84350866 0x215c34c86a90772 0x21bc00f80490d1e 0x1263128610803f)))) (q (q (q (w 0x1f02031c1e90315 0x19c4202854304e6 0x16942ce861b0cbe 0x145c1ae860b0c1e) (w 0xee428585290652 0x3de294853e8173 0xa1c15983690a45 0x7c18284330086)) (q (w 0x1a4c3c68690803f 0x4be219851e81f3 0xc4c203401f803e 0x6563e8840882cb) (w 0x1cda0d4c7f30809 0x11f43af41df8422 0xc4c20441e18eb2 0x7f6194834683db))) (q (q (w 0x62a113c8630809 0x18942f742298a6e 0x9b62d185b48497 0xd0a139c21703bd) (w 0x1fdc332429b8526 0x16542c9800485bf 0x2e61f080b885c7 0x135c01682e1053d)) (q (w 0xcdc41f42e58852 0x122c0c582d505e3 0x1d0a190c473091a 0x173431d43238526) (w 0xc2c23d84d6864b 0x187433284090a7e 0x1804301859b0b3a 0x1d6219bc3b90a16)))))) (q (q (q (q (q (w 0xc2c26b43418526 0x564031820486d3 0xa4c39443a9824e 0xc821a0c34102aa) (w 0x49c0ac83a903fe 0x1c720ffc473091a 0xdb40ff87370276 0xd0421385230856)) (q (w 0xa3410d82170422 0xab421a8433050e 0x10042af853d0b1a 0xcde19b83448643) (w 0xb921e6c3b909a6 0xf34213842902c6 0x6d419b42e5867e 0x49c14382e502ba))) (q (q (w 0x10d421b84330086 0x4541dc8529107a 0x10042af853d0b1a 0xb34167885c85cb) (w 0x10a40168019053e 0xb940ff83cd884e 0xa1c291836d06ce 0x10d42198043024e)) (q (w 0x14f42c6833f055a 0x7fe19084010abe 0x1e3423c822b0315 0x51e0a381e30a02) (w 0x51a156c3b9066d 0x78c0fb41478332 0x8dc18a867a85cb 0x180c2ce86650a86)))) (q (q (q (w 0xee42858815069a 0xf5e10d871a869b 0x7640cd82e50699 0x8ac28041d9822a) (w 0x62c1d481e9069b 0x1cb224bc159024e 0x51c0ec84970436 0x49c1b68367055a)) (q (w 0x20f421a84370866 0x51e0ac8155022a 0x84438d81550e6d 0x2020ecc2170436) (w 0x206093816302ce 0x58e2048847057d 0x1d740a88081066d 0xee410d82110e3a))) (q (q (w 0x148c1b38147022a 0x10d421b843303b2 0x14f42c68529107a 0x7fc19084010abe) (w 0x51e0a8818a8103 0x2060978081003d 0x148c1b683670799 0x11441614167850e)) (q (w 0x50417241ff8626 0x94174829e855b 0x4ec02a84290856 0x61c0b3815c857f) (w 0x79c16685010a76 0xb400c829f0672 0x49c14384270852 0x211c20441678086))))) (q (q (q (q (w 0xc4c02981628587 0x45410d872f0cf2 0x62c0de81b50112 0x14040b385370b02) (w 0x79c16782e105d6 0x6414f805f0672 0xa34016813b0282 0xa9414384270852)) (q (w 0x1cba0b1c043024e 0x45410d84090626 0x86c39a41678b02 0x166c30e8167037b) (w 0x1404293853f0cc2 0x51400c833903ce 0x11ec0218127050e 0xba4015829e82cf))) (q (q (w 0x11cc15f81670856 0x58e29e828702c6 0x86c0b3c2170e35 0x2040b181d8857f) (w 0x7c41e84350866 0x4bc1dc850b067e 0x766108834082c7 0x7fc0ec405780ae)) (q (w 0x187c2ce85eb00ae 0x142c18988150812 0x1d7a02bc1150772 0x86c108872f02aa) (w 0xd1a02bc05703b3 0xb3e29f81ff85be 0x15e41e82a500ad 0x84439a81550ec9)))) (q (q (q (w 0x15c2c083218436 0xcde22687a480af 0x15a1a0c5f5058d 0x58c097801f0102) (w 0x91411f818a80af 0x58e32286428103 0x1024265823f8c42 0x102442382bc879b)) (q (w 0x11361898293088e 0x111c15e44d38e52 0x15ec3d544d78526 0x16043db44f38f52) (w 0x16143dc45338af6 0x1d8a299c5330f7e 0x1ccc0aa85378422 0xeec40a45398436))) (q (q (w 0x17e011805e8a77 0x1ac40a083bb09a5 0x26c24b833f015a 0x85c108871b0e3a) (w 0x6410d872d022a 0x10c09382a5050e 0x4fc24b40ad886a 0x85c108871b0e3a)) (q (w 0x10d4056821b0e5a 0xd9c1b6801f107a 0x7c0ec84330a46 0x62a056c12f0b0a) (w 0x4fe09981e710b6 0x79c09f84790a01 0x49c143801904e6 0x5440aa84350086)))))))) (q (q (q (q (q (q (q (w 0x4fc09c8272827f 0x148c1b380ad02aa 0x147a056c01f0866 0x16140ec413f8b0a) (w 0x10cc00f81d98a3e 0x7dc2a685008ac3 0x1d641dd844c8a9b 0xac215458f8d6a)) (q (w 0x84415280a10b1e 0x15340f38019022a 0x15360218127050e 0x9ca2c7c6450bd9) (w 0x10d429183670a9a 0x2b42198155107a 0x10cc28f801f0ac2 0x158610d871c8a9b))) (q (q (w 0x10ac30e828d01a9 0x1ac41dd84d30812 0x35618981150436 0x56412182e502cd) (w 0x1cb4219843501aa 0xa9441e821b024e 0x59e108856081ab 0x1534056801f01aa)) (q (w 0x35624a8428815b 0x159a0ecc43303b1 0x2b40ec443589de 0x86c39940ad803e) (w 0x15c056853883b3 0xa40354057803e 0xd7a035c08105ca 0x11e411440ad815e)))) (q (q (q (w 0x49c0ac806a8453 0x11e610d872480d7 0x100419f843310d9 0x14c42ba405780ae) (w 0x128c1288324892b 0xc962b185670362 0x1c8a269c211003d 0x1d4c0aa84ef8436)) (q (w 0x15e00f805709a6 0x9cc00f8155057d 0xa1c02b8809003e 0x10aa00fc043024e) (w 0xe6c2914057853a 0x22e033808a857f 0x134e1af87e3080d 0x14e639283e10e69))) (q (q (w 0x89a2a6c2570acd 0x3fe286823d01fe 0x7b211ec47d0a7d 0x73413d45618c3a) (w 0xf8429488008b23 0xba421445958a2e 0xc8435545978856 0x152416f83428643)) (q (w 0x84434e45998526 0x160c00f81550eae 0x1a722cdc12f0642 0x166c2cec7270436) (w 0x4bc1908583003e 0xc861f8854c825f 0x31a2a6c2df0a85 0x14822cdc0150022))))) (q (q (q (q (w 0x6640fb459f873a 0x16860cf855709f2 0x20122d1c3c5068d 0x1322067c0cf01a2) (w 0xe7c29040d18b5e 0x116c2c5851e8b4b 0x9bc0c181dc8b4f 0x60c13741dd836e)) (q (w 0x105c21e45ab82fe 0x1c06345ad88ae 0x21ac16240098012 0x16d6415862e8b5f) (w 0x9322e4c4230a82 0x28417285d5844a 0xa417245e78052 0x17be05e87768bdb))) (q (q (w 0x182e3e187e1068d 0x18461e281ff0a85 0x7da316c50b0a52 0x60e0c181e50292) (w 0x190e0208043040d 0x10ea3e6c3070969 0x195432047d1882e 0x1f8631e84c88c83)) (q (w 0x1fce1a582df0a8d 0x1072317c6550c5d 0xdf41a447fd901e 0x1502407c3290646) (w 0xa94220483388fa 0x11f42e44837893a 0x10cc10345c98526 0x2bc103483986e6)))) (q (q (q (w 0x183c0b083610296 0x19c433686550b8a 0x191431845c58cd6 0x191622b85228c63) (w 0x80a2f5c6410bd5 0x20ac329464182b2 0x1e32329c51d0a86 0x20f600c882b8126)) (q (w 0x6ec100803f02b9 0x20fe244855682bb 0x10f2406c1b71019 0x8bc41848478072) (w 0x212e27e81f69063 0x81a034c0690009 0x145c190484f82b6 0x216e112826e90af))) (q (q (w 0x20723efc2570fbd 0x14a42a6481d84ce 0xa4c3f483608a9b 0x1fa6287832906fa) (w 0x15d442ec1bf0405 0x81a2bac53104ce 0x217e0f1878d0376 0x62a431c5ab0f19)) (q (w 0x213a432c53510be 0x217c42d486783c6 0x178c2f0485b8f1a 0x21ae33a827b0bc3) (w 0x1e32437c3170995 0x210c1b04871903a 0x14a41f883211087 0x14a42a148738a2e)))))) (q (q (q (q (q (w 0x31405e801890eb 0x78c2ba824090ef 0x21e6194862c8aeb 0xf601b803d0109) (w 0x72c43dc5a70d49 0x21f610d821d0d4e 0x2bc22b87e90d3d 0x157c28b83f110b6)) (q (w 0xfc101487f8d12 0x217c441c0c71103 0x78c040809b04ce 0x138c07587c2910b) (w 0x9ec2a180e301da 0x176c30686650b7a 0x180430186630caa 0x1a1c07e83c50b46))) (q (q (w 0x15d4354850b110a 0x21f4351887f0d56 0xca41bc851f06b2 0x1a4c290839f0d32) (w 0x8bc10e86a7041e 0x1a7a071c21b0d12 0x99432040eb88ae 0x78c351824101db)) (q (w 0x172628585c88b7b 0x3ae221852901d6 0x10c610184310af1 0x1a4c355826907f2) (w 0x21fe31686868c07 0x99412080810d52 0x21fa442c22f0d46 0x16f4354806b80d6)))) (q (q (q (w 0x221407c8203017e 0x7bc11780e30c06 0x1a6419486a30d2e 0x147c2908379073e) (w 0x1a9c107869303c6 0x20f2071c21b043a 0x16ac4318203007e 0x1a5c2af84570292)) (q (w 0x78c17285ed0a3e 0x109417684988b7b 0x1aac3ff865d0346 0xb9428f86a30b7a) (w 0x2bc4278076884b 0x78c34b887301d6 0x24c44140eb8652 0x16f60f18871103a))) (q (q (w 0xa4c408c8110845 0x16f40a0869f08fa 0x1aa428580eb0d56 0x110c1ac86a3084a) (w 0x1a6419483790a3e 0x4b43528521073e 0x169c0af868905ca 0x1a9c107869301c6)) (q (w 0x62075c21d0436 0x12212c0bb017e 0x584154859300a2 0xaf42fa864d0296) (w 0x12ec1f583ef058e 0x108c2b3856508fe 0x17a433786330a4e 0x198c31285010b8e))))) (q (q (q (q (w 0x18043038091012e 0x56c21783490032 0x50434f82930a1e 0x81c127825f0316) (w 0x145c212885f0f1a 0xb9409680eb0c06 0x169c35280e30bda 0xde41cf86990652)) (q (w 0x1a5c28f85210886 0x1a2c35186a10d2a 0x1a4c0f1821d0d4e 0x1643e821b041e) (w 0x1a62028c37d0f85 0x3f43438051014a 0x8bc42d827b015e 0x1a241f882570a2e))) (q (q (w 0xad41a440e38d56 0xdf4285835d0b8a 0x19ac33685ff0652 0x3ae33886550c1e) (w 0x29434380fd00e9 0xb9409680eb0d32 0x19542ec860f01c6 0xc8433586710cda)) (q (w 0x78c344825707e2 0x1d635585290a2e 0x3e410180bf00d5 0x7bc194837d110a) (w 0x1a4c0f186a30d2e 0x2fc404406b845e 0x56c40440e38d2e 0x38c0f18697040e)))) (q (q (q (w 0x1aac349806b0d32 0x1dc2e4869880d7 0x50434f815b1012 0x1e34103825f0316) (w 0xb94212812d10be 0x114403a806b0bda 0x1aac35486a50a52 0x142c185870b16)) (q (w 0x87435386a30d2e 0x86c107869303c6 0x3f413d400590fa 0x2842ed868700d7) (w 0x142c2a086610cc6 0x202434c407588fa 0x64322869f00ea 0x8bc42d80c5017a))) (q (q (w 0x1a2412b85290d2e 0x19140c140758d56 0x21dc42f878d04de 0xe7434b80750bda) (w 0x1a942c386a90b06 0xdd203ac59f0b16 0x30c1fb82070866 0x1a6c1ce852300ea)) (q (w 0x1a4c0f1887d000a 0x87410d820f0d4e 0x86c346400582be 0xca43054005800a) (w 0x38e24e844080eb 0x95c294886b0641 0x14a42e440eb8a2e 0x3f62f185c081f3))))))) (q (q (q (q (q (q (w 0x1a420a5c23b0c59 0x85400281618436 0xad628a880a800b 0x1ad2190c5290641) (w 0x1f02212c7630476 0x6840a4443387e2 0x49c0ae4027804e 0x9e092802682bb)) (q (w 0xcf20d0c2870565 0xa1414f42b38512 0xa8614282a0853f 0x126219ec4750969) (w 0x11cc24d449988e6 0x52609281488937 0x1f3225ac1251019 0x11ac24344bb88ea))) (q (q (w 0xaae13f82aa890f 0x128a098c1210261 0x11bc20a44a388da 0x164e2898566882b) (w 0x168a2dec5191001 0x145c19045a38a16 0x168612385a08643 0x214a219c5170865)) (q (w 0x6240c1447388e6 0x17061c088788307 0x1f5a07cc44701f1 0x14243e245c58a12) (w 0xbfe1f782fe8b8f 0x2e2226c38d0899 0xefc07f40b986f6 0xb3e28582ce81ff)))) (q (q (q (w 0xb1a03bc69700ed 0x17dc16345c98be2 0x17d62fc82c68be3 0xc0a163c5fb058d) (w 0x18a420a43038bfa 0x13d632584f4882b 0x16fa181c66d0605 0x196c2e445bf8bc6)) (q (w 0x170e32685c28b93 0x17c22f1c64d0bc9 0x18642fa45e58c72 0x16a62eb85a88be3) (w 0x173a2dcc5d70b71 0xb4400c45cf8bae 0xa26144801885a3 0x62142c2850031))) (q (q (w 0x1dc400c45d78dde 0xa1e14380188beb 0x62145c28b0031 0xb4c00c42cb8596) (w 0x17de390801885a7 0x622fcc76f0031 0x1dec00c45fb8ece 0x18063be80188bfb)) (q (w 0x62301c7730031 0x1d4400c46078ed2 0x183e34b80188c17 0x6230cc76b0031) (w 0x1ae400c46258e76 0x5e00b82d48033 0xb52314c6f105a9 0x4c16a400d801a))))) (q (q (q (q (w 0xb5638486288027 0x17d22ebc11f0bad 0x4ac14545f58e0e 0x105609184148517) (w 0x17e22fbc6e30bed 0x1bd42fd45f98e02 0x17f638a85fc8bf7 0x180a300c7190c01)) (q (w 0x1be430346038e1a 0x182e375860a8c0f 0x1862307c68d0c1d 0x1b9c31246198dfa) (w 0x6635780188c4b 0xbfa1d4c3a90411 0x41c06d42ff8a2e 0x156232805481b7))) (q (q (w 0x1dda03bc68d00ed 0x1ebc0068013002e 0x18b628488328c53 0x18e60e6847d10dd) (w 0x192e10982190e6d 0xd7c19882a905c5 0xa4c3d5464d86c2 0x196e22587588cab)) (q (w 0x198627f81530511 0x198e28185050f51 0x10ea335c44b0e85 0x1a5e252866d82aa) (w 0x16f2357c631083d 0xe5c0f646b98a5e 0x7da377c11503db 0x60c0f286f18052)))) (q (q (q (w 0xcb4195884c8307 0xcb618982c48657 0x1082161c2c30589 0xf641bb4707825a) (w 0x1c861cd85208e13 0x52239dc5310aed 0x13e40fb80290346 0x209a27cc55d0ab2)) (q (w 0x1f1c1a343dd87ba 0x187430d87ef0fb6 0x14d42ac4751880a 0x1da60cc81488ecf) (w 0xb12176c2ed0ab1 0xedc40245eb8bd6 0x159c201849f0a5e 0x18023b5c3dd0ad6))) (q (q (w 0x1dbe3d9800d0026 0x1dc603880670109 0x1bfa12dc25b0acd 0x4860908123083e) (w 0x3ba091c12d05c9 0x107237fc67501fa 0xa0c3b6877908fa 0x15043d8477384fa)) (q (w 0x18b23bcc46b08e2 0x3142f7477b8a52 0x1df6134873a8bdf 0x49c3d981590481) (w 0x1f3631886568f8b 0x158a078c0d301e1 0x3ca238c47108da 0x158a0d5c1ab035a)))))) (q (q (q (q (q (w 0x1f5e1f2840705f2 0x63e242818f0a81 0xb6092802d0509 0x1ffa400c52f0ac9) (w 0x62a404c2470922 0x178c1a0480b8306 0x56421d42ab8556 0x15f440445e38952)) (q (w 0x23c01e805e9013 0x21242044027804e 0x23e120880a80bf 0x15a62b584e30ad1) (w 0x1b6a2b5c5350ab5 0xa5c160480b8186 0x16d62da841c901b 0x522413c4cf0aad))) (q (q (w 0x155a0a4c2e50bda 0x20ce0c582410922 0x1e3442d85ab0291 0x15cc27b843a907b) (w 0x212622d8581094a 0x7c2b984f70871 0x160422d8849094a 0x21361dd87509093)) (q (w 0x1dbe3d980170edd 0x1fb23d9c5190ac9 0x15ec3ff48538186 0xcde228833690b7) (w 0x39a0d1c1a305c9 0x216c2ac847b0756 0xee420248638a62 0x4a409281f690d7)))) (q (q (q (w 0xddc27d843c90df 0x21e6158837290ef 0x143c1dc847d01cd 0x294053801881cf) (w 0x218e28788628033 0x62295c52b0a7d 0x1fc41a34019813e 0xb9412480a890fb)) (q (w 0xbb6176885a90ff 0xeac1dd87fb0d69 0x10143f285628ff7 0x220e294856290b7) (w 0x522429c1e310a5 0x68c2ab48858aea 0x15ec2988575110a 0x221617482a08347))) (q (q (w 0x1a5a443c14d0405 0x13b4329469788ba 0x4bc21d465389ce 0x101a097c55f0872) (w 0x1482089c113062a 0x9dc26348898b0e 0x1552263c47d0c5a 0x81a445c4890b12)) (q (w 0x199c417488d83c6 0x1fbc328881f0a3a 0x142c32985a3105f 0x17ac31c488f878a) (w 0x13c43f945eb862e 0x207c1a5463989d6 0x151c20e84ed0c66 0x14721a5c5090c72))))) (q (q (q (q (w 0xdc42345478726 0x38e0718568806f 0x18e620287e306c1 0x132a3f9c45b0a45) (w 0xdc439248478632 0x1c92448c3d907c6 0xce61f188910672 0x1022449c31301b5)) (q (w 0xdd244ac4c9047e 0xce439282890c86 0x1b8c1ec83e31122 0x224622587288673) (w 0x152244bc2a50871 0x14bc4024195832a 0x15a42b382fd0942 0x22661b287db06ba))) (q (q (w 0x226e24681410851 0xd22028c36500a1 0x147a44ec50f0526 0xc9c384489f88b6) (w 0x10e400f843a8e13 0xa6e287829a9143 0x10a2451c585113d 0xd941b048a5882e)) (q (w 0x1186230851e914f 0x22a622b8417084d 0x145c3e048ab88f6 0x21ae1c8886a915b) (w 0x1ac2457c3970d1d 0x1014458c3bf014a 0x18744358723115e 0x1a3c10b871b022a)))) (q (q (q (w 0x21760e1885c915f 0x1a3c10b88b10e35 0x24c05385f69163 0x22ce34782170e36) (w 0x1fe03f80850cf1 0x18413d80cb038a 0x189c07285e104da 0x4741c3824f080a)) (q (w 0x2fc01a87250406 0x22cc062803f0076 0x16ec08a8401015e 0x1ac411d88b1115e) (w 0x1c6c0b381e3014a 0x19e2042c68f042e 0x3cc01e80cb00f2 0x1fb4365811d0166))) (q (q (w 0x9ec45681c50e6a 0x178413680fd0fb6 0xe1c20286270c36 0x17dc12782070802) (w 0x39403080a7013e 0x8ec08a80850f1a 0x59c0f180a50d62 0x22c434782170e36)) (q (w 0xdca03cc8af0b76 0x1e4392839b0666 0x21404f85f70c86 0x1c6c0b381e3014e) (w 0x1a3c10f8731042e 0x85c433871a80f3 0x1c92042c68f02ce 0x59c04280c503fa))))))))) (q (q (q (q (q (q (q (q (w 0x142c1c888af0fde 0x1a3c03c87230772 0x16ee04d85f6810b 0x8bc11d85ed0d62) (w 0xd1c27685430fdb 0xee404288b18a16 0x1f3c03c87230722 0x1c6c0b388af0fde)) (q (w 0x1fa03cc68f042e 0x7040db827b023a 0x184023824f04ca 0x16fc06580e50c82) (w 0x18631385e104da 0x17da03fc0ed018d 0x182042c0a7013e 0xeec42f8405015e))) (q (q (w 0x17b4358822f0482 0x1004371872d0142 0x1ccc0b381e3022a 0x214391839100f2) (w 0x18634782170e36 0x1ca40a08417092d 0x18743f783450526 0x9041dd82e5080a)) (q (w 0x25c42f82070d62 0x1842fb80930136 0x1cb404287230722 0x59c0f181150dc6) (w 0x1ccc34782170e36 0x56c2d6406180f2 0x1e320e0c64301cb 0x213a24bc1e31102)))) (q (q (q (w 0x68c2d585ad817e 0x78c371872d0292 0x190c0fa80e5092e 0x1c6c19f887f03c6) (w 0x1e43998167042e 0x1c347821f0e62 0x19e2007c061001e 0x16fe18a80e5811a)) (q (w 0x392230c58508c1 0x1562072c30b0632 0xc66298857b0aea 0x36c30d84ed114d) (w 0x39206dc517080e 0x16fa072c4b703ba 0x1cbc230808f036e 0x16ac06d830b01ca))) (q (q (w 0x1c94365811d070e 0x31401d80bf006a 0x1004371872d015e 0x1cc40308497022a) (w 0x3c39180a5043e 0x1c6c0b380790e66 0x23e39a868f042e 0x1b8c3968319109e)) (q (w 0x18403c873303c6 0x85c38d821f0e62 0x81a030c68f02ce 0x152c0478501085e) (w 0xd3c29185210af6 0x3c391806106a6 0x59c0f180790e66 0x87c39882170e36))))) (q (q (q (q (w 0xa4c1a2400f8d1e 0x24c01f85f680c3 0x101203cc2050406 0x105c45040838106) (w 0x115c28f408f88ae 0x2c405a806881cb 0x7761a082c70c9a 0x127c15382ff0605)) (q (w 0x212217fc7db06ca 0x87c398800f07b2 0xbc19543038d1e 0x1fbc3e783471162) (w 0x205430e828f052a 0x1b841dc850b03da 0xc4c08a872b0e3e 0x15d415681a2851f))) (q (q (w 0x1b8c396828f0e66 0xf9c1bc83030e5e 0xf8c39287210e46 0x85c38d8521001e) (w 0x1a3c10f873102ce 0x15dc42e8228868b 0x10c21a7c81d0af2 0xd3c1a286cb04d2)) (q (w 0xf64371872d0a3e 0x85c38d81e3001e 0x1a3c0b3821f0e62 0xd3e1478722868b) (w 0x1ccc181872f010a 0xf7c1c383450af6 0x125c00788530e4a 0x59c10b871b04d2)))) (q (q (q (w 0x10be347821f0e62 0x1ccc181828f0e5d 0xe5c1f383450af6 0x59c007842f0d96) (w 0x87c39882170e36 0x214391428f8d1e 0x1a3c10b871b051e 0xde41cd834e851f)) (q (w 0xa3c00380c50672 0x1b2c1f183e70e4a 0xd142bd8733085e 0x78c00783030e5e) (w 0x87c39882170e36 0x1532147c68f02ce 0x1ccc1df85a30a16 0x28411782410d62))) (q (q (w 0xc9c04b85f70bda 0x1c8c00f839106ee 0x217c1038867010a 0x14e41f486cb0186) (w 0x1cc40f1828f0e6a 0x59c10b821f0e36 0xf6434786e30e5a 0x37c077400f801e)) (q (w 0xc0e3fe8348851f 0x163c16080c906c5 0xd242ff860506ca 0x124c16243398652) (w 0x1ca418b850f0526 0x110c2d384570e5e 0x1c9419483790a3e 0x14c2d287230b3e)))))) (q (q (q (q (q (w 0x1cc400787270a42 0xab218bc68f043e 0x14b444c42ad848a 0xb141ad83110ace) (w 0x163c0c685170582 0x18140c587350fb6 0x93c12f82690bfe 0x1e3442f86cb0692)) (q (w 0x1cb405780b30192 0x1b8c395871f0dc2 0x1c9419483790886 0x143c2d3872f0b3e) (w 0x147c22b87290526 0x1c8c10b871b0a42 0x59c00787270b4a 0x326347821f0e62))) (q (q (w 0x1ccc23d82410aad 0x149c2758529083a 0x5fc22186e30e5a 0xa4c1a486050c62) (w 0x147c22b87290a1e 0x1c94194852106f2 0x1c8c10b871b0b3e 0x1cc400787270b4a)) (q (w 0xb920c6c68f043e 0x11f409687330482 0x1b8c396841d0842 0x5fc2d3872f0886) (w 0xa4c1a486050c62 0x147c22b87290a1e 0x1c94194852106f2 0x1c8c10b871b0b3e)))) (q (q (q (w 0x59c00787270b4a 0xd16347821f0e62 0xb9427c840b004d 0x1b8c39682410b42) (w 0x19e400787270a42 0x59c28f8457062e 0x87c39882170e36 0x48a013c17f0d1e)) (q (w 0x11f43168423045e 0x1cd40c680270e66 0x19e4221811b04d2 0x18c42d3872f062e) (w 0xd2440f86670c0a 0x115c394850f0526 0xca429083790a3e 0x85c38d859f0e4a))) (q (q (w 0x3c39385a50e46 0x1a3c10f873102ce 0x18b413b84ca804f 0x32c39982b908fa) (w 0x1b2c41e81010346 0x1b8c3968207004e 0x9b406485a70e5e 0x199c30281630c12)) (q (w 0x13ac1948349103e 0x143c1a284e50672 0xde42cf87250886 0x147c22b87290526) (w 0x85c38d81e30a42 0x3c39385a50e46 0x1a3c10f873102ce 0x68c2b28734804f))))) (q (q (q (q (w 0x110424e84c70e66 0x9c20982a502ba 0xd1427284eb0672 0x207c3ed81630cce) (w 0x1cb41a485ff0c0a 0xca41bc84430dc6 0x169c397859f0e4a 0x115c39482930a1e)) (q (w 0x85c38d85210a3e 0x3c39385a50e46 0x1a3c10f873102ce 0xfc43f44027849e) (w 0x62c28b82650d96 0x52440e82250e6a 0x1c94371872d004e 0x1c9c2d287230b3e))) (q (q (w 0x147c22b8729001e 0x1cc410b871b02ce 0x9e064868f043e 0x90403cc5ed00f1) (w 0x80c0ac86e30e5a 0x85c38d81e3004e 0x1e2064c68f02ce 0x59c10b871b03c6)) (q (w 0xb7c1a540798d1e 0x20435883c50b46 0x1ccc23e8079045e 0x9c10181590192) (w 0x115c39787290526 0xde439183290b4e 0x14842d284430e4a 0x1b8c396851f0b3e)))) (q (q (q (w 0x1c6c0f1800f0e4e 0x59c10f8731042e 0x21438d40278d1e 0x182064c68f042e) (w 0x1c8c1e28123872a 0x18b433287f70192 0x1cd4294858b0e5e 0x9c2c387330b06)) (q (w 0x1cb404086b1045e 0x59c24b80790dc6 0x87c39882170e36 0x32600787270d1e) (w 0xe7439185c10e49 0x3243948645073e 0x1b8c39680810d62 0x161c39985830e6a))) (q (q (w 0x1c6c0078727004e 0x1a3c10f8731042e 0x80c0ac8079045e 0x59c10b871b03c6) (w 0x2842dd40798d1e 0x32634782170e36 0x1704392839d0c89 0x1ac411d80850e46)) (q (w 0x1cd410b871b0192 0x9c2c387330b06 0x1c9c347821f0e62 0x1c6c0f181c1001e) (w 0x87c3988167042e 0xfdc41e40c98d1e 0x190c1ce80c506ea 0x56c0b3415d83c6))))))) (q (q (q (q (q (q (w 0x20c40a4418d8d1e 0x2fc36585ab0642 0x574392818d040e 0x59c10b871b03c6) (w 0x1e42c187350a52 0x324394847d0a12 0x161c399858b0e5e 0x1a3c10f8731004e)) (q (w 0x59a03cc00f0e4e 0x1ccc10b871b0fda 0x87c39880270b0e 0x1e400787270d1e) (w 0x196032834882bb 0x1c8c1498395088e 0x19943fb862f010a 0x11f403c815d0a82))) (q (q (w 0x14a406487290a12 0x161c39a872f0e66 0x1cc401385830b16 0x1c9c10b821f0e36) (w 0x182007c68f001e 0xcbc31c4027871a 0x147203cc3af07b6 0x1db422287730f9a)) (q (w 0x57601583568193 0x148a0c6c2110e9d 0x63434a427788be 0xae624e808e831b) (w 0xf841dd810f0809 0x12942b9431786f6 0xdc418283728673 0xd161cd8370860b)))) (q (q (q (w 0x10121a5c57b0e75 0x160c28f434f820e 0xdbc020837086b7 0x10aa1b8c3330736) (w 0xfc1b94375853e 0xfde3e584c487cf 0x147a205c4670a3d 0x105c215442f88ca)) (q (w 0x11860d2849a8863 0x10ac2ee802b053d 0x15a2249c13b057e 0x112c28e44f98fce) (w 0x152e0aa82068a73 0x151a2a6c15502e1 0x15ec29045478a0e 0x15ce1e783568aaf))) (q (q (w 0xffa072c57b01c9 0x1c440143ff8ade 0x7940fb45798562 0x74c0b9459f8276) (w 0x97440245a182a2 0x14a43ea425984b2 0x1fd22d1c50b0772 0x14a442d45bb882e)) (q (w 0x85c15145bf8772 0x170608a88408547 0x3400980170c1d 0x207424a46418d46) (w 0x694112818a8cf3 0x5aa2aac5590aaa 0x101a014c0290042 0x16ea082c315020a))))) (q (q (q (q (w 0x8ec11345bb88b2 0x294356468f877e 0x9141df86ac8d63 0x4cc31182e5080a) (w 0x97c3e0818b0ce6 0x1e3442f86c7049e 0x1c1408f80af0166 0x4541f08517070e)) (q (w 0x1bca356c21b001e 0x101443583bf0d62 0x1b2e08a83e1070e 0x9c443a83bf0d61) (w 0xd843e086f309c2 0x1f3c1b287db0f86 0x1ab4365861d0c36 0x9c61f08517070e))) (q (q (w 0x5342eb82410bd9 0x1e3424b82030176 0x1f1c42b824f0d8e 0xd943ed836109da) (w 0x145c0f18705023e 0x17b404985d68d5b 0x125c101814d0482 0x78c382811f0f1a)) (q (w 0x1c2c25f81208d63 0x156c2c2813b08f6 0x47c120855503ee 0x1f413d41218e0a) (w 0x1f603780d301be 0x99436380f301de 0x16dc2d480fd0242 0xd842f282c70c26)))) (q (q (q (w 0xf7429384df05f2 0x42b385690f8e 0x1bb40bd81770006 0x93c28b81e30e06) (w 0xb5c31585d90d62 0x186c20283ab080e 0x1f2069c3e10d5a 0x179416385b70b52)) (q (w 0x101416b82fb0746 0x5dc0018001080e 0x638186ed02f6 0x4001c37904ed) (w 0x3f431180f301de 0x41c33a86730bc2 0x117c0b9400187d2 0x4069407d806a))) (q (q (w 0x117c28f85870df6 0xe1c44486fa8003 0x1a2c080800106f2 0x1f42eb80bd0dee) (w 0x1a2a069c0af0052 0x34c06fc6e10436 0x6dc13386c70e2e 0x93c42f82650376)) (q (w 0x40b4883a81a7 0x404137818300fa 0x80405781f7049e 0x1bdc05f86c70d16) (w 0x78c04985d7018a 0x1c1406982410bda 0x68a000c55f023e 0x9040fb881d0266)))))) (q (q (q (q (q (w 0x78c08f870501a6 0x81c0aa80de8243 0x78c09087170002 0x409d80de8003) (w 0x47c069824103ee 0x1b82000c1e30e0a 0x1a2c35880d38436 0x4cc06940018002)) (q (w 0x1c5c40e824503ee 0x1bdc1c0832910e6 0x2fc24b80c50d8e 0x29405086f30bae) (w 0x1c4c0f18705023e 0x37e04980af0002 0x1f601f816900f9 0x5ac11281b71051))) (q (q (w 0x86c007807d05ca 0xd4382811f0a46 0x5aa03ec497007e 0x207409982e50336) (w 0x9c438b821b001e 0x1bdc03e839f0df6 0xd4062803f0152 0x1c1408f8007092e)) (q (w 0x438980df0126 0x37e0cd802880fb 0x80a08fc2010bce 0x78c08f812182aa) (w 0x24c03e85d70bda 0x17a000c0d30002 0x42a5405f8626 0xd3a000c0d303c6)))) (q (q (q (w 0x4345407d90fa 0x34e06288068003 0x108208fc21f0d15 0x47c38741778526) (w 0x840b840018002 0x5643e8411f8272 0x6ee3fc836082f7 0x352122c45f0a3d)) (q (w 0x129424a42718282 0xd3e02c857885f7 0x9425fc2e9053d 0x15e6108868a8a4f) (w 0x16de29483e10ac5 0x600085790dd1 0x10220fec3b903f9 0xc1c0d04579862a))) (q (q (w 0x85c37245d78876 0x175c3fa40018002 0x6000868a8bb3 0x16ea097c4a5025d) (w 0x69c24c45e7854a 0x13b443441a785de 0x227a177c7d705ea 0x1040d0468b8b02)) (q (w 0x4be22d812e8d5b 0x10521b4c49d06d1 0xccc1a242838506 0xbee2be82fa868b) (w 0x16821a7c0c1069d 0x14240c7441588ba 0xbb629882ec831f 0x20ba089c3970225))))) (q (q (q (q (w 0x138432945a18a06 0x32633180c88ca7 0x17aa331c10d0a75 0xfbc17f45eb888e) (w 0x6ee28b81ba85ff 0x21321f7c4650925 0xf8406d410d821a 0x124e2bd886281b7)) (q (w 0xbb2358c21d001d 0x145c2db42ed8af6 0x198e1c886628b6f 0x43217fc30f05fd) (w 0xa0c324410d8722 0xaa405b81fb00d2 0x1f6c1ae8361115a 0x14640fc818d06ca))) (q (q (w 0x17fc1a340b78002 0x142c1498295016e 0x128a05bc32906fa 0x173431d828308fa) (w 0x88c12e819709ea 0x14fc2a182a703f6 0xd84456856308e2 0xd943ed866706ba)) (q (w 0x2dc1a185ff103e 0xca41be850b0a32 0x16bc1a140b78002 0x7ee233813e832f) (w 0x65212ec46502d9 0x14020cac31308fa 0x91c2ae42838a62 0x2c41b042958922)))) (q (q (q (w 0xa4423f841c8553 0x1e621c8c4f109c2 0x1b7a251c3e907c6 0x128e25186d307c2) (w 0x13d6227844b0f49 0x2012068c0d10ad1 0x108420f82dd0902 0xfac2b144218002)) (q (w 0x46c07a43eb8a5a 0x2cc1f881ba8237 0x2cc1f683608abb 0x16be2bf877c87db) (w 0xb5e20382d70809 0x33a192c0010649 0x43b540cf8002 0xcae000832a8c77))) (q (q (w 0xb8a034c00100d1 0x40be42e38002 0x173600085cc82fb 0x2012326c0010c99) (w 0x444c46c78002 0x77600081dc8d97 0x10d2000c00104b1 0x1194291425989d2)) (q (w 0x1a9c1cd869a886b 0x130417c85f289d3 0x1a54236840705ae 0xc35341af835e) (w 0x188c2ed827b035e 0x15a408385d30ba2 0x6be12b83e907ba 0xa8a17cc2910839)))))))) (q (q (q (q (q (q (q (w 0x5b410a800f02aa 0x117c0e28215001e 0x3c0d781f3025a 0x96410c8217042a) (w 0x95c1f4856709be 0x85422f800e835f 0xde418985de83e7 0x7ec35442598a46)) (q (w 0x1f040f982590d4a 0xfa410a800f042e 0x1a9c0d78257020e 0x3a0d7c219042e) (w 0x4fc3544259842a 0x146c274869888db 0x17463ec82068983 0xdb42e9c2170d35))) (q (q (w 0x10fc3ec82070a46 0x15a424e815508be 0x95c1f481af0a2e 0x6bc10b85190d26) (w 0x116421d45db84b2 0x1a9a370c41702aa 0x6bc28982170bb6 0x176e09f8762835f)) (q (w 0x3c2372c83b0809 0x183c0bc81ad0122 0x16e42e78059039e 0xc3418a82c70cee) (w 0xebc2a084c30322 0xfa4286852901fe 0x1a92048c6a10d2a 0xb5c048846d0626)))) (q (q (q (w 0x5b4011883b080e 0x85407e815502e6 0x96415181f30dca 0x178413d81c5042e) (w 0x19cc31182570cea 0x41c0d7866f0f9e 0x85c10c86a707d2 0x3c61ce88888123)) (q (w 0x1322068c31301a1 0xdec3a840ff8626 0x1a4163417987c2 0x5cc011816c8323) (w 0xe641ca87868047 0x6be2848598835b 0x10fc0a3c127028d 0x7ce1c087c2839f))) (q (q (w 0xb5e2e48615078d 0x13120a1c1430859 0x1f6c24f856305ee 0xbde32b81630c9e) (w 0xf1e0ab82b10879 0x18a236c51707b9 0x18e1048205029a 0x145c1f880b306c1)) (q (w 0xe601c81a08987 0x2de29483e1016d 0x2b610582a50159 0x19b22ccc005001d) (w 0x1a8a23ac47708ea 0x78c1014477843e 0x172611c86c68b73 0xdde06184ff06ed))))) (q (q (q (q (w 0x1cb2021c04307cd 0x84410d875d08ea 0xf8420143e78d46 0x1bba23ac3130706) (w 0x117c39644ff8c3a 0xf9e351821b07ce 0x173e240847f0d8d 0x14fc30ac2df0535)) (q (w 0x19b612888008caf 0x1a2351c1cb0995 0x5f2034c0b1016a 0x1eba058c25504a2) (w 0xa7a05ac3e708ee 0x78c2a5417d804a 0x28404d85f884a3 0xfe61fc85ae87cf))) (q (q (w 0xf2223bc57f0e75 0x15021e4c5e50c2e 0x8840074485890a 0x121611c84848aff) (w 0x10f22d7c0b510c9 0xbf426245e582b6 0x14bc12d42f585ea 0x14bc111856684b7)) (q (w 0xf041d983408447 0x4a4093820285fb 0x62e05a818a8a5f 0x1521d4c0b50751) (w 0x2d41214055816a 0x20605a80808487 0x12d230bc0b510a1 0x2d440e44b5816a)))) (q (q (q (w 0x90605a82408d8f 0x21c22bac0b50ae9 0x2d400646e5816a 0x4e05a8012801b) (w 0x20ca00bc0b5002d 0x2d40d146e9816a 0xc6605a83188347 0x19e22aac0b50aa9)) (q (w 0x2d40314679816a 0x73e05a81ce80c7 0x189205ac0b5028d 0x2fc1044147801a) (w 0x5c00981468ddb 0x4dc2468428828f 0x84c349448d88c6 0x84c3b246f3843e))) (q (q (w 0x1bee22c84308def 0x1c0e10f82190d21 0x902382c21f0d21 0x122421644ad895a) (w 0x11f4211442d88c6 0x1bee09d86fa8847 0x221a385c21f0c1d 0x75c0c5470f8d8e)) (q (w 0x35c0c5471383a6 0x1c5e09d82e481af 0x1c7e132825f0315 0x1aaa392c0af0a95) (w 0x4cc1724727843e 0x53c03980448e5b 0x26c050860e808b 0xd40b540738d0e)))))) (q (q (q (q (q (w 0x106e20d8648829f 0x117425281d709a9 0x152c27e87f489ab 0x1bb60a986ec8c93) (w 0x206a116c22d0315 0x1cee12382410e3e 0x18623a7c5350315 0x1a7a3a8c0bb017e)) (q (w 0xd8c15282930b76 0xd941bf85150652 0x1a4c0f187250d26 0xca41a4864f043e) (w 0x145428e86510fde 0x1ac4109850706fe 0x9040db816a86c7 0x10c609d84308e4b))) (q (q (w 0x1d762dd84bb0dc1 0xd8e10c83630e09 0x19223b5c1290a95 0x2ec3bb464988ba) (w 0x175c21e476d817e 0x10ea3b9c45f0baf 0x10f42d387af8976 0x161c12247c188be)) (q (w 0x1f3622f835a8f97 0xd6a3e8c6430879 0x9a409047d588ca 0x8fe11f84c88faf) (w 0xd64264c3a104ed 0x1fa636381208fcf 0x81a3f6c0b310e5 0x78c1f886db0eda)))) (q (q (q (w 0xb6c1e447f982a6 0xd242b483010746 0x1fbc33980f301de 0x21cc12b810101fa) (w 0x1b6c309860d0092 0x2bc3b6807503e6 0x200628b87750652 0x99438f80810e59)) (q (w 0x1fe440082068e5b 0x3741b181e30802 0xaec1a447f982a6 0x36c13687ef0196) (w 0x7cc36d86130c1a 0x145c19480af0eda 0x1e74128811507c2 0x28435387770ff2))) (q (q (w 0x21f215dc3630136 0xc5e19483170776 0x1842392c1f50e49 0x902308c5290476) (w 0x78c3b686f101da 0xca430887bb0e22 0x206c11647f986c6 0x4cc04a871f0b5e)) (q (w 0x1cec37882e50152 0x1c440f1833f0ff2 0xca436186110f76 0xc40c8409586c6) (w 0x15a400e80cd0602 0x32c07780f30692 0x9b407e87ef0ce6 0xed4309860d0092))))) (q (q (q (q (w 0x2cc03a81f30786 0x25436d83f104ae 0xaec36186a70216 0xd8c3ba83290a2e) (w 0xa4c02985ea803b 0x20409981f68063 0x54c10182670d8e 0x78c04d80a10eee)) (q (w 0xd8c00e87bd0e22 0x2a43eb8008812b 0x78c1ac833f0126 0x743de809504a2) (w 0xee40bc401d86c6 0x53c0634095822a 0x534101872d036e 0x1862066c1e30102))) (q (q (w 0x442af80950f82 0x1c540c2812b024e 0x334346852f049e 0x26c1ac824903ea) (w 0x1c7c09040958142 0x117c209843c829f 0x54c32182931026 0x21cc0a780c70dae)) (q (w 0x2bc0f1832906b2 0x1d3a0a7c133025a 0xa241018501029a 0x2fc38f828b0bfa) (w 0x128424f842082f3 0x96c2b484eb0a5a 0x1243e4867310ae 0xfc435287c30c1a)))) (q (q (q (w 0x1aa434f868903f6 0x1ba0c8c5170d2a 0xf242d480db00f6 0xc0413e82db058e) (w 0xd242b483a30366 0x19cc06580ef01e6 0x12413680fd0fde 0x1d40f986130c1a)) (q (w 0x145c19483f10202 0x148c2c383a080df 0x1b7403ac45f0a3e 0x125c127819100de) (w 0x53c0bc80c7005e 0x1c5c437812d0266 0x26c050809505ca 0x78c1ac833f015e))) (q (q (w 0xd32037c01d01ba 0x28413786610516 0x49c0a9872d0136 0x1bc3c6885f040e) (w 0x332037c1e30abe 0x8a203dc09b03ea 0xa241018501029a 0x2fc38f86010516)) (q (w 0x104c32a8812812b 0x1b1c3d5845f087a 0x31c24b81530c86 0x1c5c0968133012a) (w 0xca41ac807b05ca 0x1ee050809b03c6 0x1c642cd82690a5d 0x1b9203dc35900f6))))))) (q (q (q (q (w 0x180404ac2e50266 0x81c09381530102 0x26c050807b10be 0x7600e81e300de) (w 0x804037c0df0e3d 0x2a42f680090242 0x78c1ac833f0126 0x2c054407b803a)) (q (w 0xcfc03d80df802a 0x162c205401d803a 0x7600e825080f7 0x3be04980070151) (w 0x21cc36680bf0ee5 0xd8c3a4832906b2 0x5c2079c4fd015e 0x2ac09a802108be))) (q (q (w 0x3cc36682030e3e 0x24c05786e710e6 0xcfc19483630e92 0x2ac03a874a8157) (w 0x743a48359067e 0xd6c1d040ab86c6 0x2ac3a6845f0a46 0x743a48359067e)) (q (w 0x5ca055c15506c6 0x62c0eb80f38072 0x1fd40e184bb060e 0x13f4104845f0fb2) (w 0x157c0a7c20703d2 0x743a486e706b2 0x147a0bcc0ab06c6 0x1d3422f87d90ada)))) (q (q (q (w 0x1d24103820902f2 0x5540558363003a 0x2ae3f78560803b 0x1fa00ec37d0039) (w 0x78c1ac809301de 0x1c5c120824904a2 0x1fe3dd87a70e22 0x1c5c06682490e29)) (q (w 0x224c3d240cd8276 0x1f2c0fd86d70f36 0x3343d485f9017e 0x336050809b06b2) (w 0x54c040871707cd 0x33442f8207024e 0x1f2c3d440cd83c6 0x2a40aa811e82f3))) (q (q (w 0xcfc0bc84650126 0xeec087863882f3 0xca435f879b07c2 0x21b20c8c50f09ba) (w 0x5e40c881b388ca 0x143c03f8359015e 0x94419f83630a16 0x142c287807f019a)) (w 0xcfc1b184dd09be 0x19b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,16711491673),(2,1843241),(4,117658348609669),(6,119860593524869),(7,1376296),(9,119860593524871),(11,119860593524883),(12,117110136160284),(14,453137135774449962537271861300),(15,136902553690209),(17,1044931881915957381),(19,1531279405153484885),(20,96768366002309),(22,108312969494662),(24,37783101282029766648733713),(27,127558516547719),(28,117661570228361),(30,6494006103054195196039),(33,972895731106242695),(34,59848285192545700758487175),(36,3514711),(40,15237542081323005026326),(42,636377351706831180215142916232),(43,8560320698775009263749),(47,279805884528888652334325039112),(48,1531279404817907797),(49,7010587001310781128854),(50,7221379653189542463486212681932868),(52,15089828501747556081668),(53,11806195463339580317725),(55,472950223504261586825029869701),(57,99514795130904),(58,1139547609285427369),(59,73675668168728),(60,309520676712101926535528972310),(61,136905372737705),(62,287231409033736143941413781535),(63,5030562523597305996275957948514391),(64,851279847053607069),(65,2576168112700238546999185020272672),(66,959366237707616296),(69,62870636653085369849487502),(71,136905171443809),(72,572010483016966175),(74,77075957800462573632766102),(85,12581188418360295751712),(86,6937076842015235608097232731701335),(88,1819524075560099884),(90,102266125492391),(91,38388006895682650913808439),(92,4686035998007800537158),(100,76170738896019683243917379),(102,3712129142844278873933002239041621),(103,2150128559605231334346751075393563),(104,314470926191642827008533577776),(105,968374537145360519),(106,9335097462319832473764),(107,6420241645857945133211),(109,314466089676631058704939343894),(111,14228414620),(113,115460754593322397109829694),(114,140204713124069),(115,8458074323888559693652228924153924),(117,38388006850629059836379167),(118,100617260753055),(119,116558702764167),(120,139104932864215),(121,70125593671962976278880422),(123,14020097521899197530204),(124,38388006967745192619638820),(126,3547423),(127,13577312605488242499632),(130,12986944728738331615249),(134,314471832406347149468475039769),(137,1585320401456799761),(141,68010268423848631332905102),(143,1044934630695026821),(144,104465887019177),(145,1531279404817883161),(151,140204444623074),(152,10773132750418941878276),(159,139104932995304),(161,8707908163811694452869),(163,981897982156111924),(164,8412562074958963245224),(165,4686035993059863969821),(167,628948803485274905514251403414),(174,990910679573217413),(176,12080021545),(177,3481969),(178,12987016787982040104992),(179,12215189529),(187,107598678058756990325923876),(189,1071984270032429231),(190,116561924366473),(193,1026924081684324520),(197,102266259734690),(198,1491011),(199,14020088513049668231213),(202,2535588436701454094533093818335264),(203,2353017033360305989219557738840072),(208,117661570228358),(209,631425893781140035533712720034),(211,131957302001805),(212,2393564522011669832017055712854048),(213,86441664311034065799340054),(214,136353669652505),(215,309517654545131346151762182204),(217,9187509996181689893033),(221,945889557857576023181557948438),(222,139649252048921),(224,1121522213579014279),(231,8781695123063431332009),(236,138549740404761),(238,3813588059840100953666047759917634908407930884),(239,100067638149145),(240,8855464076159572877366),(246,12987016787981905428505),(253,139104932995241),(254,102763306875732796233146453),(255,14056941452306894463058),(273,14093884494344268259387),(275,2535603292888472296343975930331168),(276,1148555905367113890),(278,619027450555899340452879679642),(286,114852565098911132782731356),(287,13023910283276955811888),(288,1139514621721690274),(289,1139514621251829917),(290,17181909161),(293,3514697),(296,100617462030486),(300,1376309),(302,9187509969790390550692),(310,3547417),(312,9335097462319832539309),(313,12215287833),(315,16711876777),(321,1148557008368713906),(322,887298196832829572),(323,896305396087570564),(325,124804368744580),(327,5801001907481576369783034735730710),(330,9445872508950931742893),(333,12544240884268300673106),(335,116561924366468),(336,125358017388676),(337,1490997),(340,846786653651262990050518048787),(341,262470492332633250670230126598),(342,1031424932129906845),(345,981902380739747986),(346,139654620700759),(348,136904566497377),(351,136904768676053),(353,257520848017082022251299340296),(355,15053020595190753755202),(357,923326993851793540),(359,37783433354950490037330002),(360,932334193106534532),(361,986377388634980484),(362,119860593524899),(363,2150173130585465956269840052797468),(367,3121493),(369,1787965337157812228),(370,103366375415972),(374,1148557009912176828),(375,520009949623907065356184682592640187359264),(376,1017933926738911410),(378,13577312604388730724423),(379,933445177517486532621052477519),(380,107598678076773038304280653),(381,140204713058494),(382,119688268305299409180672066),(383,15237582624165078949967),(385,2353026940507877405001654930653252),(386,972895731106570390),(395,38387674854287125118623773),(396,77078356174451172697350306),(400,1720444885033213983),(401,1026919676791791668),(402,7748194942241508022846698342170668),(405,262468981064678267941168398340),(406,99136086640987944151187464),(411,131956697014313),(412,1153061709118578910),(413,7748727257969557929808502066757654),(414,1144046262788145326),(416,14610298737421724516418),(418,1121518367436087446),(421,1148557009912316094),(423,968366839288701063),(429,140204444549345),(431,12617996333166656798742),(433,66527433515093),(434,3383639),(436,8892393620595224207441),(440,1121518367436087431),(442,70126147164364328817426564),(443,8191322751510859006111),(455,1008923978503233625),(456,13134590744420476936269),(468,104465886970006),(483,1044959372793684103),(486,2292179711696774792755625400336416),(491,98967321215001),(494,14093884494344469831742),(501,14093884494345342246999),(502,846786653540582525608260788249),(503,76473745600622576568541353),(507,13171484235866900856912),(508,1148557008301383839),(511,77681749056007523851034782),(522,132502896582792),(525,8376937259345317296042598409322533),(529,881451091183207301929778053156),(530,1135007172124975158),(534,9335137994714465509540),(535,140754200338601),(536,1044961020786155689),(537,14093884498192089202719),(538,136904567357609),(550,34155881083315910609518624),(560,1135039063399170237),(566,14093884482799195054142),(568,1720444884563615838),(569,76171182140357687318487176),(570,12987079847173117673559),(571,1148557008301703358),(572,117659019165721),(578,14020088513050675290157),(579,13429734148748914294828),(582,1085493419445690537),(585,69291181921210593498186680938554630212),(586,1153061709319880894),(587,104465887043719),(588,1080994217999302828),(589,1135039063399170220),(593,1144031963700273247),(598,77078356138432821441503394),(602,105015844151461),(605,1144046262788087982),(607,130306356584580),(608,1121515609998917656),(609,103367843446410118131081241),(611,940945655644529074519124279397),(612,1121519466880598185),(617,240188780625143531241661005846),(618,9445881516151260160169),(619,99136086627472197265522758),(628,977398225181523992),(631,116559507521561),(633,9482747975546707083364),(634,131956697145449),(636,314470019017617729175188652064),(639,1873559573903409177),(658,1148554809748234456),(659,130306356584585),(661,14020088509751603462235),(663,12752183459),(665,1157562001888608368),(667,138550679928857),(668,13872496543863466139736),(669,287231408812343685460319797277),(675,1693419988264484949),(677,100617260703894),(678,1044935730206638216),(682,77380587633858430155210914),(683,140204713124056),(686,945889557857576019882955497497),(692,1720444884026638398),(693,1139540462862303419),(697,9335065929974743187652),(698,77380661434328480908484770),(700,12986944727638819995665),(703,11275280409),(711,3481929),(712,11806425148020893155345),(713,14093884496545103724606),(714,14093884498192760496183),(715,1044961022799618212),(716,1843368),(718,15033761888),(719,1031427681311695017),(720,103065538353158300222816316),(721,314474552895283167754157989920),(722,140754200305877),(723,16712081633),(725,139650795937950),(726,100617260621959),(730,115154464449364470646194244),(731,14093884498193632993367),(732,104465887043750),(733,125907370434729),(734,1720444884831944759),(735,2576175540340953888138649257287712),(736,10603995169),(737,3252517),(738,309521885785522518650746675232),(739,37783101282031965873807396),(740,2535563670948496279326199804018734),(741,1044931881915711623),(742,1842030525603495980),(743,2292182188181463838263381710028846),(744,1071984266945282198),(745,14362001461),(746,1135012122142802076),(747,1044959372726550662),(748,70126036429840745764274310),(749,9187564043773116645430),(750,9335097462319832735908),(751,240188780625111996147993804832),(752,3547457),(753,1085495068713214127),(754,1044959371652948103),(755,125906363686983),(758,103366375415941),(759,9150553435095270719608),(760,14942340130748496445506),(761,277332120402534598015944507438),(762,80273342496875),(763,756685010740740136),(764,1026900988382969956),(765,954843394345042004),(766,1134987379439861884),(768,1143994578694602878),(769,1080944183911415920),(771,963850593599782998),(773,819735405523927094),(775,80273342496792),(778,14056873898312483905618),(779,76171182117838041390874820),(780,1008886589873487968),(785,3514721),(786,810728206269186100),(788,1117012568181407864),(790,14020088513050473963580),(791,3449189),(792,3481957),(795,3449175),(796,2393564522011669832017055712542742),(797,2341916595716149644325083905222889360887269527234044870700),(800,119860593524760),(801,109413689344135),(802,16711983320),(804,1085476374129746070),(805,12215287929),(806,8052963399303364421297108204830724),(809,37783396443447944108728380),(810,1144039658134085701),(811,2535603292888878156238794932265042),(813,1026920778719633462),(814,1148557008301686972),(817,35062427820024499074736153),(821,1026919679208005684),(822,1720444884563640379),(828,77380661434355418943291554),(837,17114800369),(839,309521886338924840862032855069),(843,1148550411298726057),(849,13577312604388730732585),(854,117661570228375),(855,128452648465125391567962148),(856,1376377),(860,1720444882952609847),(867,1148522920622260386),(869,309054892208587513470924364779992073607717573655773228),(880,130857253134505),(884,633901773896662832675353378978),(886,855784545857036423),(887,1585329197751697433),(888,103366241173637),(889,1491065),(891,139650191573113),(893,125907236200617),(895,115758115495227372037423126),(897,1474681),(898,12080586804),(899,107600485893721058859302980),(900,968382781602914387),(901,80273342496889),(903,77075773310500540066898082),(905,1085469776657326242),(907,1031427681043259561),(911,860288145685758111),(912,140754200223957),(914,626455393059973521956687593608),(915,17046683769),(925,626454788375702785757317161110),(936,8264965591174996852832),(942,9372026979261384868009),(947,1153060607593251003),(948,1026918033095172228),(949,100616656674966),(950,9150409306713055330424),(951,1144034165945630846),(952,435807185773826451725500874887),(953,9187496479882229366918),(955,1116972980930379896),(956,1711506404651393084),(957,14020097521898996146236),(958,9445881522747390484639),(966,104465887043734),(983,76775645027643704898601126),(985,14093884496544365264951),(992,76775977042014882472730790),(994,76776124449311196661997694),(995,1720444882952806462),(996,3416421),(997,139104932864169),(998,140204444491945),(999,3416445),(1000,8560307164334278361223),(1001,2535603292888878138225496202870864),(1002,1148554809546907817),(1004,130857454428326),(1005,3383679),(1006,3137917),(1007,38388006981251043833643039),(1008,15200626083974682902576),(1009,2892119),(1010,3137889),(1011,1121519466746028119),(1012,9408663734191759106210),(1013,1148557009912398040),(1014,38388006855147505152417817),(1015,3416405),(1016,2892117),(1017,16712081624),(1018,1044959371652948137),(1019,3449173),(1021,5192923331759285186911614091829302),(1022,103065206253218178899132484),(1023,1153061709319864508),(1028,1148557009375109293),(1029,9150553435095270621214),(1030,99135754586078869486370821),(1031,102767107193252801845829684),(1032,2353026940507877359964009188065316),(1033,2353017036080758031746395856732196),(1034,287231408959931151598462992416),(1035,1080989263015518232),(1036,1071984267952054441),(1039,3514709),(1040,140204713124072),(1041,127554691555464),(1042,3449209),(1043,77380587633869978248642737),(1045,104465887043731),(1046,954862083559333940),(1050,116554742833176),(1051,124255954919495),(1052,70427898954381372840886422),(1054,76775202085084813036077206),(1055,9445872513900143747260),(1057,115759001083088888255889430),(1058,3449161),(1059,111225344855152483302244369),(1061,124807187701924),(1063,100617260548231),(1066,8560320698775278100644),(1068,15827743316089602965536),(1070,131403921899695),(1071,100617462079638),(1072,12080046104),(1076,103367843486943064869191750),(1077,106390084249006641368006681),(1078,1121523865598214356),(1079,12617949347),(1081,38388006855147505152417814),(1082,14020097521899197399100),(1083,8560289167529297100950),(1084,972895731106103431),(1085,136904298070040),(1089,14093884498194169970782),(1090,130307430326404),(1093,9335178533710396661980),(1094,100617462005910),(1095,37783396443445744883957789),(1096,1026913082138239016),(1098,2292184663456931934276724996833312),(1099,130857454813255),(1101,8892375604550803300525),(1102,1531279404549447762),(1103,17181909233),(1104,1121527164670066785),(1105,16980582641),(1106,129757943210148),(1108,136905037226180),(1109,136904567193709),(1110,14093884498192559169598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730253,get4 s2730253 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730253 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c04980ef018d 0x1c043d5831907f2 0x161c3df40ef8f52 0x5e623287d50a3e) (w 0x1eac07785750129 0x5e43d484f30e02 0x3be1d08520812b 0x2540d9809509e6)) (q (w 0xd6419f807f019a 0xdf4287850b06c6 0x25615c856280ff 0xd72066c13701a9) (w 0x25433886370bce 0x15ec3a0874d07c2 0x148c28f83790b0e 0x1d243a5874308ca))) (q (q (w 0x137c285850f00fe 0xd8c194801d09ba 0x1fe10886a6803b 0x8ec1e2861510e9) (w 0x1d841b1807e82f3 0x18a20c8c01d06c6 0x15e20d9c31d063e 0x12bc26c41f3822e)) (q (w 0x96e120855303a6 0xa6a13ec07f0ec1 0x1643b840ab8156 0x122423184288513) (w 0x35606a818a8573 0x35215dc2e7053d 0x6d4120859f1096 0x148a06ac17102ea)))) (q (q (q (w 0xee405b417188ce 0x2ae08780aa816f 0x2aa0bac4bf0851 0x1fc414d40ab8776) (w 0xa6c3f88474836b 0x11d43f1886885b7 0x4ec41180d485cf 0x5440e8816c81ab)) (q (w 0x1f040ab860a82a3 0x20442580a10136 0x5e433e86b502a2 0x1d8c3af86930062) (w 0x117c2d3855f0dd6 0x84435241518a1e 0xc0610886a882f3 0x6c24e88970581))) (q (q (w 0x104c00081310aca 0xf041d985c30326 0x8f417e862d083a 0x143c294847d0846) (w 0x5e417f83010526 0x1f6c2c786310cce 0xd242ff8605103e 0x6340af83290526)) (q (w 0x64422f8517003a 0x7419481510a1e 0x1a7a000c1910b4e 0x400dc7590422) (w 0x1f343b24001803a 0x54628783028263 0xd6c0c9c2110d55 0x74000813108be))))) (q (q (q (q (w 0xd6419f84c90322 0x78440840018322 0xa4c28783290ec6 0x18c421181788263) (w 0x143c19483490c0a 0x7409883010526 0x1ec00d8001025a 0x642000c191003a)) (q (w 0xd6400083a104ee 0xcfc03a4001867e 0x6000819106b2 0x91402a85270851) (w 0x4ec23284170862 0x10a401584be8037 0xcfc00d40758856 0x148c28f83a10b0e))) (q (q (w 0xd6419f800108ca 0x75414440018322 0x61be80008037 0x400e81df0d22) (w 0x763fe83428003 0x96a098c2730d21 0x116403a41798636 0x720f0c4170323)) (q (w 0x85c353401d8526 0xc1c38980f284b7 0x152c32481e90fb2 0xd8c12d40f382aa) (w 0x1c4c01142898002 0x54614981508583 0x42c582170d49 0x3e607c86aa85fb)))) (q (q (q (w 0x3e40f8841b0691 0x18b432f86650fee 0xca410b86ab0a52 0x160c17e82370a22) (w 0x195420e40f98002 0x11f431686650c5e 0x138c27285170f72 0x162c2c1851101f2)) (q (w 0x10fa07cc001046e 0x5540a741f1893a 0xc0610b86a885fb 0x3e614480f90002) (w 0x4181c2170d3d 0xc7e10b80008633 0x3e61be80f90631 0x105c18cc1550ee5))) (q (q (w 0xd6434480bf069b 0xca418f80af10e6 0xe8e10b869286b7 0xd6e000835b0545) (w 0xd362dd80410699 0xc7e1ad831f0d55 0x85c1ac868d05f9 0x1c7c031435b8002)) (q (w 0xece10b86aa80c7 0x21adc58306b5 0x3e418f835b0546 0x418082890b06) (w 0x7fc43a40f986fa 0xee411b85110652 0x8242b687d883ff 0x117c151c1550a96)))))) (q (q (q (q (q (w 0xd6e2f484d6863f 0x3e41dac2170d39 0x11f40d743c38002 0x7fc35585810d4a) (w 0x85c1dc82370652 0xf0c10b869f0002 0xa1a0d7c2890002 0x186c0b241ff8c86)) (q (w 0x40d783008787 0xd6419f83a0835f 0x11941e9c5230793 0xdf407c8289035e) (w 0x6be22c854c81f3 0x16521f3c28d1155 0xe21fcc8750fba 0x3e412240398636))) (q (q (w 0x1a2c3b240f98512 0x494093816c8637 0x7c615281f08817 0x7460ea81d10315) (w 0x106e1e583d10c51 0x93c2a584fd01c5 0xd740aa82a50412 0xd242ff83650fb6)) (q (w 0x1ef415a83290526 0x10860e6884681c7 0x9ae258826b0929 0xae2211c49109a9) (w 0xa3a218c88b09ee 0xcfc3f340e181c2 0x3e607c82890b0e 0xa3e07c82450511)))) (q (q (q (w 0x118e09282b90e19 0xb6a0dac1b50805 0x5443d142db8652 0x12be1d2862882a3) (w 0x100a25fc4b10875 0x1ebc21e44d58c3a 0x126624c855a89b3 0x12fa26ec03500b9)) (q (w 0x1dba25fc18b016a 0x15da271c4a5094e 0x19e436384ab095e 0x1ffc2ac8491091e) (w 0x123e2be85310e22 0x13dc29a85e30315 0x12ae2cc87408923 0x1cc2257c4551149))) (q (q (w 0x8564518749042a 0xc3c17f849f0fc1 0x1064287880e861f 0xcfc20080ee8833) (w 0x12ac3a6857b06b2 0x2c431d44e584b2 0x3fc35184a10902 0x17c43ed81630c3a)) (q (w 0xeb42ff86050fde 0x1d1416d8419076e 0x114418785170e72 0x2c618983e10396) (w 0x344323827510b1 0x1d0a07fc31301fe 0x3fc24e808f0162 0x1d1c0e5845107c2))))) (q (q (q (q (w 0x96438d84e50956 0xe9c15940b1842a 0x145c1f540998132 0x9d62238390842b) (w 0x118a07bc50301ed 0xa0419542db8256 0xe4619783ec8657 0x36a11ec5090479)) (q (w 0xdec18b40db820e 0xc61ca8030862f 0x204a1d3c46b0b9d 0x117407943eb8a1e) (w 0x5e62c4817881e7 0xc92173c38305cd 0xe2c0ee432588e2 0xfb628b86ca83bb))) (q (q (w 0x6a20cc5870b49 0x14240ca401b8232 0x81c05f826e832b 0x18040bf815b092e) (w 0x78c0c181a30292 0x924437809b0142 0x20840e086008307 0x28404d818308ae)) (q (w 0x86c355418383c6 0x9be43781a30383 0x118e3dc870d0345 0x182436f85e100d5) (w 0x80c1a480ed049e 0x1f1432a850f0482 0x78c3d587190d8a 0x37c0d1406b845e)))) (q (q (q (w 0x9bc23181cb00d6 0x1ae0c188a3067e 0xeec189849d1129 0x11440e5810f011e) (w 0x161c29986c50f42 0x1ac22b851f1042 0x68a035c1830a7a 0x1cd4371882108ae)) (q (w 0x1ae058832900d6 0x3ba06fc20f0ec9 0x15ec0028359067e 0x1ae035800f01be) (w 0x83c06fc21b0d25 0x98c37440ef801e 0x81c05f85aa8307 0x524039815b092e))) (q (q (w 0x143c18b86870492 0x1a740f1855f0d3e 0x83c2cc821b0d26 0xcfc1d0864484c7) (w 0x3c131859906b2 0x147a035c0b100d6 0x542058c3d30b0e 0x546147846b08de)) (q (w 0xa3a131c2170e89 0x11940a8426f888e 0x2c605883290886 0x1aa0a8c8a30e8d) (w 0x1d22035c37d0162 0x142058c06b04b6 0x227407185ff015e 0x1ab2028c2b50652))))))) (q (q (q (q (q (q (w 0x1b842dd80f3060e 0xa3e10d86a681c7 0x143c02842b580d6 0x1e9c09d81e080a3) (w 0x1ef41f0833f00a2 0xad439880b100d6 0x78603587610f3a 0x8c3b642b58b32)) (q (w 0x90439d814d03a6 0x1b6c3b686f10e22 0x110c02883f104a2 0x1ac3de87ad0512) (w 0x1d842cc80b103c6 0x106a028c06b03c2 0x4ec38b843102f2 0x1443d382b50e22))) (q (q (w 0x78403587610162 0x410d873080a3 0x2c40f787ad088e 0x1ac35380510f6a) (w 0x166409d819080a3 0x784058833f082e 0x1fc03580510f4e 0x17740be405180d6)) (q (w 0x4ec03fc6fb01aa 0x110c22387a7082e 0x123c256867881ab 0x5f6404857d0e22) (w 0x14c4135818305f5 0xa3c39841838afa 0x9f20f0c06b0323 0xa2406a87b502fa)))) (q (q (q (w 0xcfc058805103c2 0x1461be806b0f5a 0x1ae08781150d0d 0x1732058c20f001d) (w 0x1d8206ac1c9038e 0x114c448417d8422 0x7be358805083c3 0x15f417d84230d8d)) (q (w 0x9ac095869684d7 0x82c127856884d7 0x10f421f84fd093a 0x21a41b082a5015e) (w 0x9f61f083650fb6 0x864028866b06c5 0x38c325428980a2 0x7bc25b82db06b2))) (q (q (w 0x1802144c0510512 0x9ac393428f817e 0x1b3c3fd807c856b 0x60c28382130eae) (w 0xf64028837f0652 0xa24298857d0672 0x49c095843a80fb 0x110c37b84a500fa)) (q (w 0x1441b181ef056a 0x10fc321807280fb 0x19cc10f8569093a 0xf8418b83610092) (w 0x110c28385150652 0x2bc028837f06c6 0x554101824f04a2 0x1a72024c1ef03c6))))) (q (q (q (q (w 0x1f40248183843e 0x196a024c28900a2 0x12402883630426 0x2a4049885e8093) (w 0x1c5c12482410056 0x4ec16d842d0de6 0x7bc028833f0092 0x1a7a024c289096e)) (q (w 0xd8c10f807d8896 0x1d9c0c540a980a2 0x129421d42b58482 0xbee093812b0e32) (w 0x136a18bc44b0e01 0x12a420a81cf0072 0x61e15a818703a6 0x4c00b800d0515))) (q (q (w 0xf4427b883f02f2 0xb6c21882b90796 0x1242c480a90276 0x360f784b70512) (w 0x12fa024c4f70ab1 0x1b1c10184fd03d2 0x70c3ae417982aa 0x8642278746839f)) (q (w 0x36006805106c6 0x110c19f841700fd 0x3409d805106c6 0x3a006c1ef0152) (w 0x1fe12c805182c2 0x53a054c23f080d 0x53e0aa831f0ed6 0x117c18c80410fe9)))) (q (q (q (w 0x7be0db818a82c3 0xd943ed849d0375 0x101c152861b087e 0x2bc11fc3e109a6) (w 0x20840a7874d0626 0x1d240a8845f048a 0xd641c38115042e 0x85c3a0428982aa)) (q (w 0xa26139807f0512 0x131215cc1550bb1 0x85c3a443118622 0xa2603f82890f96) (w 0xc6620b813d00ad 0x2b2144c7030511 0x93c24e843f0fb2 0x9f427687c70ac6))) (q (q (w 0x2b63ed836507c2 0x9f614582870fe9 0x9f438f81350a99 0x1b8209ac0bf0176) (w 0x11fc18841cf839e 0xa8210ac215058e 0x13f410142e185c2 0xa9424e824f0882)) (q (w 0xd841af81bb0f8e 0x183a0ddc3650fb6 0x2fc05d867700b6 0x80c3448117026a) (w 0xc4c27e80db047e 0x1a740b086ab015e 0x20843528379029e 0x7ec29182450f96)))))) (q (q (q (q (q (w 0x55438186a708be 0x1fc14486930d1a 0x27431240db86b2 0xa2443080da8623) (w 0x4c00b828481b7 0x5e14e829905aa 0x2b628b81550159 0xfc40dd428988ba)) (q (w 0x117c0a7851e853b 0xb5628b833a829f 0x193a19cc83706b9 0xce42b4429d853a) (w 0xa842b943398f8e 0xcee02986808543 0xa821a4c3150cf9 0xad2150c3cf02ba))) (q (q (w 0x76c0b94361852a 0x9fc140835c86ff 0xa0643786e684ff 0x1bca1aec3130f71) (w 0x1c3c12043cb83f2 0x1fa21e8c1e3048e 0x1a341e882e50266 0xf2c34981e30d62)) (q (w 0x105604f860e87a7 0x137c27088430b25 0x193c057824f0a3a 0xa2412881550406) (w 0x1ac41c285150d4a 0x1aac1e5869303c6 0x106e10c869107a6 0x193c211c5050a39)))) (q (q (q (w 0x2bc0e781bb0d3e 0x12dc12881550406 0x78c1e986ab0836 0xe1428a82190d22) (w 0xf4e1e586930d62 0x1c0c05386ed0829 0xf8c355868904d2 0x1a4c35883d307c2)) (q (w 0xa3a1e5c21f0796 0x1f6c16a428f8176 0xb6c07142d586ca 0xf2c10c866a81c7) (w 0x1244268882685b7 0x16ac21f81730e4a 0x9f405f8041006a 0x78c101825104d6))) (q (q (w 0x4ac15c426b82aa 0x29c04f826b0022 0xae610f868c84d7 0x110c1ac826b05b5) (w 0x38c35886f30796 0x1bcc3588359096e 0x38c27a83ca81c7 0x10412880da81c7)) (q (w 0x1b842dd83070342 0xd6435886f301c6 0x9ae2cc86fc81c7 0x183a16dc4fb0ae5) (w 0x13c4064307814e 0xaa619882a88797 0x1664071c0e30305 0xa5422e81868307))))) (q (q (q (q (w 0xf4434941878b12 0x1a3435582130cba 0x60c06d80e3079e 0x2bc14e8688852b) (w 0x55412880bf0a3a 0x1a7c349860f0a0a 0x84c04f80a70712 0x60c06d8515052a)) (q (w 0xa760aa85b8852b 0x61a14ac21f0529 0x13d40f080db062e 0xa5407183cf06b2) (w 0x1f640dc816e81c7 0xa1405a818b006e 0x140201bc1e703ca 0x1bec01b84290a9e))) (q (q (w 0x105c22c80cd0276 0xdc38b86f2806f 0x116437d831906a2 0xae4071818301b6) (w 0x2d61c1879c806f 0x228c066c0370321 0x1aac34681a281c7 0x3c107821b0d26)) (q (w 0x21410d860e82df 0x56412085ed013e 0x78c24b852f0406 0x21612780ef01b6) (w 0x58c1ee83a70d45 0x8c430d86210fb6 0xc3c2ef84070942 0xe0c0e5831301fe)))) (q (q (q (w 0x1a7c343851707c2 0x5bc19b86950d4a 0x1ac042800f0436 0x38c2ce80db014a) (w 0x39a042c599019a 0x147a066c4470526 0x1caa071c45f063e 0x9dc2cc40e78436)) (q (w 0x2f406285f481df 0x152c22f8155023e 0x87c3d680e703c6 0x1a8413186a10f22) (w 0x162c3db40e78eb6 0xb7424340ff8f3e 0x60e1df819482df 0x129c1b686430341))) (q (q (w 0x61e21d843d040e 0x14020cac21f0d31 0x1cfa094c1290256 0x15220dcc73d001a) (w 0xa120e5c54509be 0x11da0f0c0c5017a 0x343a941e587ea 0x117c2cc41e78eaa)) (q (w 0x8d611a8090841f 0x1742131c4570855 0x5fc0ac83a90386 0xa5613b872282ff) (w 0x1a62048c2370121 0x24c06342dd842e 0x9140028722861f 0x86c34c43178b06)))))))) (q (q (q (q (q (q (q (w 0xd641d082950633 0xb7439e4295862e 0xe8413b84ee85bb 0xc5e34c83590802) (w 0xc7e18b80050f01 0x17b40aa806f0405 0x17ea037c1e30dea 0x1bc12880bf0176)) (q (w 0x127429484c680df 0x10fc3c4865f0c7a 0xe2c22f87cb0376 0x1a6405984470a2e) (w 0x190c0a986d107e2 0x1ec3c2806f018e 0x94404981e306b2 0x1e0414a878b0f06))) (q (q (w 0x1be18f8723062e 0x1c7a14ac45f0a99 0xb7218bc02303ae 0x94239406f80de) (w 0xc7e07182fc85bb 0x10f2198c4790d35 0x51a19bc1270256 0x12ba0a3c3fd07f6)) (q (w 0x442eb43a98912 0x10a21e8c12b024e 0xa021e9c12b024a 0x165a1fdc22f046e) (w 0x17da1fec12b024a 0x84430544158436 0x1b242bd877d0837 0x541f083e30e32)))) (q (q (q (w 0xf6434680110016 0x10b622f841487c7 0x4400580150876 0x10c6346812b024e) (w 0x4400580150859 0xd9c094442d8d1a 0x12ec094c5310fd6 0x181c218842d066e)) (q (w 0x2c00a84b707c6 0xae438881850022 0xcdc094871886cf 0x1274216856907a2) (w 0x101c30d87db0862 0x1a3408a831306ce 0x17e2094c2b90e22 0x71437a825d019a))) (q (q (w 0x934052821b001e 0x1b9c1fd828104f6 0x189c30e85e1042e 0x4400580150302) (w 0x4540c48127024a 0x1c5415c87110d1a 0x4400c41818252 0x93610b868c8313)) (q (w 0xefc12681890dcd 0x6040f683b90bf6 0x4a438a868d022a 0x4a600880150016) (w 0x2c00a852f0835 0x4a4127868d0022 0xee406684d48253 0xe5c34641818626))))) (q (q (q (q (w 0xebc29541298252 0x93627586ae8313 0x10ec21e85250975 0x6140958127096e) (w 0x83c09486fd073a 0x9aa0c2c1290dfa 0x4ac0c287730252 0x1dda094c011024e)) (q (w 0x1a34094812b843e 0x4a600580150022 0x6020c2c39d06dd 0x117c13e4181871a) (w 0x4ac20d84150252 0xb4c16882cb0c82 0x6fc19e412b8252 0x1812107c43d0872))) (q (q (w 0x9361a382cf049a 0xd6a12ec50b0cad 0x11a2135c313019a 0xa06220843902aa) (w 0x7215cc15302d5 0x7627684eb09be 0xcc15542cf8a7e 0xc4c26b832d05ea)) (q (w 0xaae14983b7075a 0xdfa169c21f0d35 0xa3c03142f588ce 0x9b4065428f8e32) (w 0x41608181050c4e 0x189c17a835d080d 0x32c300826d00b2 0xde40828685013e)))) (q (q (q (w 0x1d3418f80af02aa 0x40c1cd84a30e32 0x1e843b2828f0dbe 0x7c40544105873e) (w 0x1ee4223831309a6 0x5cc34281c503b6 0x40c082804700a6 0x55405786df0946)) (q (w 0x1c643b2831f051e 0x1e641cf87a106f2 0x172a029c45f0736 0x64c029405980b2) (w 0x4e409987ab04ee 0x1aac3a6878b0276 0x6f435540538f7a 0x122c213405380a6))) (q (q (w 0xf7c18684d28207 0x87c1d98052820b 0x105c13140538d56 0x7600e825c8327) (w 0x1c820dec1eb1071 0x1d2a0f8c74b0af6 0x7c439f826381b6 0xa3e217807e83e3)) (q (w 0x6e2072c0e50e95 0xc363a581f101e2 0x90c1d5849309fd 0xcb62bd85310aaa) (w 0x111c19686630d65 0x143c37387470626 0x1cf419186910e86 0x7c43a5882d01ca)))))) (q (q (q (q (q (w 0x7ec133830d0e82 0x146028874b0262 0x6fe0df820903bd 0x1fbc30e86ef02a1) (w 0x90c35983bb0246 0x155c348836b037e 0x1cf407287430dce 0xd2c0a382ed092a)) (q (w 0x1440f287410af6 0x1463a581f10372 0x1742072c1150d21 0x51e1b6817f0976) (w 0x93c36683e909f1 0x12742a581210186 0x51c3fa843f09fa 0x117c139874d02aa))) (q (q (w 0x1cfc34880e500a2 0x148c3a3831304c6 0x1a441cb88a308be 0x14634883d70e96) (w 0x1443a080f10e95 0x39420c81b881cb 0x14602887410e96 0xd0a072c2df0245)) (q (w 0xba416e415189ce 0x4f609e84290856 0x1f6c14681510129 0x187430d88a90fde) (w 0x1f4c201874308f6 0x14a41dc850b0302 0x1d0a0a8c31300a2 0x1f3c3ed823d012a)))) (q (q (q (w 0x14a423a861d0c36 0xb120bfc51700a2 0x1d0c14b804f088e 0xbfc422809503ba) (w 0x186c30f83650fb6 0xc4c29487450e72 0x5fc1d783bd0a2e 0x20b40a8409580a2)) (q (w 0x13c42da41518e7a 0x13c02582e282ff 0x6e6199836e8097 0x6e20dfc2530f65) (w 0x9dc38d41b98736 0x77e10f874883bb 0x7962ad84cd0ab1 0x81a0f8c05103bd))) (q (q (w 0x16320f5c1eb017a 0x157c29e872101de 0x5c403f41fb80a2 0x28c188417183f6) (w 0xd1404982868147 0x1d220dcc1b906e2 0x17220b8c1710e0a 0x159c44181b10446)) (q (w 0x35c07a41fb8a52 0x304038801b008a 0xe6c0ef40458232 0x82206bc69102e2) (w 0x78402185210ade 0xe6c0ae83570146 0xccc1d581310dce 0xfd43a083bf0d66))))) (q (q (q (q (w 0x1a440ef80d70e9a 0x6e2021c69103e2 0x28e199839b02ba 0x77a06bc04b0681) (w 0x1b9c1d580430146 0x70c19e40438d22 0xa4c23e80648147 0x1e1a032c7c90fde)) (q (w 0x145c17740f5843e 0xf8420387db06ca 0x8940cd81ee8233 0x47a0b8c16b0263) (w 0x1e1a08fc15508be 0xb920cac11f032a 0x66e37a81d1044a 0x66c0b6845f01e9))) (q (q (w 0x66e34c8155053a 0xb920dcc4dd02d5 0x1bd40cd81b90262 0x66e1288155053a) (w 0x66a0d6c1ad0d31 0x1bc3bf4195832a 0x24c2fd80c50337 0x65409d813904a2)) (q (w 0x1a3a07ac69901ea 0x14240c44195821e 0x6e6061854a8313 0x50421481a503ed) (w 0x5ec0e1820a834b 0x8ac415417b82b2 0x78c20b80970a02 0x5640d2818a812f)))) (q (q (q (w 0x25c00a81e3082e 0x78c0498206812f 0x51403a4097812e 0x83c0ad82d0834b) (w 0x105c0d281ff087a 0x18620e8c09703c6 0x181c2fe86010172 0x2c00880b98bf6)) (q (w 0x10f401f884e83c3 0x105c0d281ff0172 0xfe04b81e103c6 0x12440f282bb084d) (w 0x5ec19e82410912 0x10f421d8041055e 0x105c13881e302b6 0x4a41d4870c8173))) (q (q (w 0xa1421341e1824a 0x6940e880b90912 0x2e604b841703c2 0x8743bb403f807e) (w 0x56c0d285f703a3 0xfc152843d0b76 0xa1a01fc097082e 0x49c0ad81e1834a)) (q (w 0x25c20b843b0872 0x264120822c83cb 0xa0c29884b10d8e 0x78c20b82710172) (w 0x51414f409983ca 0xb3424d86170852 0x105c11485010566 0x129404c809703c6))))))) (q (q (q (q (q (q (w 0x50403a409983ca 0x56c3e840b9882e 0xfa0f7c1e3082e 0x109c266851f0b32) (w 0xa1c1688285041e 0x25c20b81ef04fa 0x69405c809903ca 0x1ab421e403f882e)) (q (w 0xfc0ac84b302f6 0xf440f281e3082e 0x5c0818012807f 0x82c1158501066a) (w 0x78c21b81a10082 0x105c2f1889b0316 0x4e253803f07a2 0x5e21580570509))) (q (q (w 0x15e266851f03a1 0x5c0a285bb0bee 0x25c009843d02b6 0x109c01f83d1082e) (w 0x10f40ad8017005a 0xf4404b84170026 0x51400b4013807e 0x10ec21c815b050e)) (q (w 0xfc1e88097082e 0x40e09586028133 0x10aa0d0c017028a 0x1b1c280814106a2) (w 0x5ec10584bb0ae2 0x6840ad843d0082 0xf4404b81e3082e 0x2640098099007e)))) (q (q (q (w 0x109c02b84388027 0x51401685f7050e 0x25c00b81a10276 0x5b42fb4017882e) (w 0x147c34687110442 0xf4c21d84cd099e 0x49409381290e1a 0x105c04b80170016)) (q (w 0xb615885e4802f 0x1862015c02b0509 0x1f3c07b83b90b32 0x17dc22985470ca2) (w 0x17f428f87770a26 0x180c2718489099a 0x11ec09585fb0596 0xac2158427028a))) (q (q (w 0x56405c818b05e2 0x10f42dd8439066e 0xb400b809703c6 0x782015c4170026) (w 0x105c0168017012e 0xdd2015c0130056 0xac005812507fa 0x105c009802d002e)) (q (w 0x5e094870c8027 0xae06c83f30235 0xfe00984590d61 0x213a02bc6b10d4d) (w 0x8743974097818a 0x266009845908aa 0x2e604d80a10205 0x116422b803f0321))))) (q (q (q (q (w 0x3434d40138026 0x18d40b7403f8d32 0x1e1c006879481b3 0x46e04f830681ef) (w 0x49645681b11105 0x2d2093c2fb002d 0xe3406640b58712 0x4a62228422819b)) (q (w 0x9aa0a0c50f02ed 0xa9c0824145871a 0x56613f864c820b 0x6ea0adc50f059d) (w 0x142c126416f8a2e 0x5ee223821482ef 0x1a7a0c8c47103f5 0x1bcc227844b0132))) (q (q (w 0x2661b1821f0e06 0x105c37d813b02e9 0x686006878282eb 0x62a0d2c5290479) (w 0x6c627e81e9091a 0x6ee194837d1139 0x14da0e8c44701f1 0x7863548733029e)) (q (w 0x1cca0f2c39f04ed 0x79439941e9848a 0x5840ba827283cb 0x111c3d48417027a) (w 0x7943c480f90886 0x3fc0f087330f62 0x1e5c0f4858b0802 0xe7413b40ff8d52)))) (q (q (q (w 0x3fe002873301fe 0x1eea0c3c155030d 0x1eea0f0c0ff0132 0x1aa20f2c6a9043e) (w 0xc4c0da41e98436 0x7c60f4873283df 0x110c29181e10791 0x79418087b10002)) (q (w 0xf8409241e183e2 0x57e0af807e824b 0x10e1dc80430e79 0x1d0a077c39f01dd) (w 0x1b9c18f834d088e 0x1cf4002871b0002 0x1a443a2827301de 0x1ec3a3400186b2))) (q (q (w 0x772000c5990002 0x1cfc1ce807b82be 0xfa404140018002 0x10c02840ef820e) (w 0x1872021c0010e82 0x3ba066c1ed019a 0xbac04340ef84ae 0x43c11d8182820f)) (q (w 0xde404a81648307 0x1d041f0811500f6 0x58418f40958002 0x84439b821b0e36) (w 0x3620b2c6910dce 0x95414d83430b9a 0x1274441856909ce 0x116c3f787db1142)))))) (q (q (q (q (q (w 0x187430d82330472 0x21ac2d182270e8e 0x1ec1bc874502a2 0x142c0008741022a) (w 0x36602885290e7a 0xd0c29f83e70e85 0xde43f787cf0536 0xe6c39e850b0086)) (q (w 0x18920a8c05100f6 0x18c0f581d70046 0x116c37380c302aa 0x9cc016806380fe) (w 0x454066874708b6 0xfa436680510e7a 0x1ec1cd804301b2 0x77600087410d22))) (q (q (w 0xb41f480630d99 0x364000874104e6 0x1a4403d839b0086 0x18e0ee874308ae) (w 0x1d0c031858d051d 0x429e874d03ba 0x16ea031c16500a2 0x9cc06cc0e306da)) (q (w 0x1d1c066874300fe 0x10c39e8063025e 0x1ec02881650736 0x43a08691022a) (w 0x10c066873c80c7 0x45403d80510736 0x1892097c0010e82 0x206400486430126)))) (q (q (q (w 0x914090856d04d2 0x1d34108873701c6 0x117c097873f012a 0x13f4348815f0e36) (w 0x25603184170e86 0xa5c0b682b70e0d 0x18dc0ac81db06be 0xc5433883410cf6)) (q (w 0x22b403c85c50c56 0x145c1f080ad047e 0x1d3412781050a52 0xc7c2c08121015e) (w 0x1d14373824502aa 0xde400087410e72 0x116c028850900f6 0x1a4408a807f0e7e))) (q (q (w 0x1d1c3a180010e82 0x542056c69104e6 0x21ac041861d09ce 0x43a0811506f2) (w 0x1ec1cd873d0086 0x1b341f480510a52 0x1fc09081b9049e 0x2b4345874d04e6)) (q (w 0x104c20b80950e8e 0x43a0806309fa 0xcbc0d440018d22 0x40ef404387b6) (w 0x940a140018d22 0x6bc0ea819f00ba 0x1040bc813702da 0x1460aa85bb08b2))))) (q (q (q (q (w 0xef420182d90a7d 0x1ee059835e80c7 0xa6a04ac3af0be5 0x27c14540ad8656) (w 0x486425885481c7 0x2097c0370341 0x1440e74137842e 0x1460aa82030a96)) (q (w 0x40a0a1c8790205 0x1aea0a8c0c5017a 0x1e3a0acc6bd0132 0xd5403a412f825e) (w 0x191420b845f0326 0x5961d1800080eb 0x5d203ac0750276 0x59c349417988ae))) (q (q (w 0x1fa03ac07502cf 0x6c40c341938026 0x178c21784d10816 0x53a0cfc41708ae) (w 0x3640a3414f82c2 0x55421a85bb029e 0x10d206cc457082e 0x64c03a4147833e)) (q (w 0x64e07f879e82c3 0x584370814701b1 0xdb40a7407580ea 0x80c06cc4fd0fea) (w 0x148c0aa82a30ada 0x8220a3c45f0a3e 0x148c0aa820301b2 0xed400040d988be)))) (q (q (q (w 0x111c1f480d0829f 0x1a7c35286ab0d12 0x40e2814f042e 0xddc0a8811f0046) (w 0x12741278155030a 0x152c27d80a30612 0x70c25d87f509fa 0x117c03a814701b2)) (q (w 0x406d85d281a3 0x66424c414f8b1a 0x16340a781f706a6 0x111c3c9414f8742) (w 0x1b5a0b0c1410376 0x5843c787ab0aba 0x1fbc3e483650fb6 0x1fb20b0c5b30b62))) (q (q (w 0x1e3c3d586d70652 0x1ee42ae86d8830b 0x17fc22383650fb6 0xa4c19481bb07d6) (w 0xf0419583ea833f 0x39c3c985c7088e 0x6140278293033e 0x1b4a027c1610196)) (q (w 0x6140278101033e 0x1a840e8869a809f 0xbc027869f0d4a 0x4b40cc828b0e3e) (w 0x47c07a81f70126 0x2bc20982f306f2 0x161c07f839f0a96 0x34400b8131029e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec3fa84f709fa 0x51c0e180a30592 0x147c29180d9093a 0x1a92017c45f00ea) (w 0x1de410b80f9088e 0x14340dd881f0cce 0x161c07f8001046e 0xe7c037845f0a3e)) (q (w 0x42e9845f0a46 0x53c01780010606 0x148c28f80170262 0x13f427b80a30592) (w 0x3640e184bb0fea 0x34422f8075028e 0xd4049827c805f 0x5c017802302e6))) (q (q (w 0x1fd427e854b02aa 0x51c06c81c30976 0x840ff402f88be 0x5c18780bb026a) (w 0x148c06c804106da 0x111c02f404188be 0x17443ec8040809f 0x117c0aa802f1032)) (q (w 0x10605286b4805f 0x1ad202fc0a50741 0xde41ac805f0306 0x1d5c3b180750eb2) (w 0x332037c02f0ebe 0x1d4c34983b9022a 0x1d6403787550736 0x1d8c3ab875f00ea)))) (q (q (q (w 0xb7c0ad406f805e 0x11f4223801c819b 0xbc0378164803b 0x346152870880df) (w 0x10e4071c0a701c5 0x19f424e81c500b2 0x39e21084c50996 0x12f40bd866d0b99)) (q (w 0x3d62408517038e 0x10e421f815701c5 0x39c07a80a9093a 0x79c223875b031a) (w 0x186c17f87db06b2 0xf84203862102c6 0x9d406b40a98626 0x1f24173804f0086))) (q (q (w 0xd9415482ff0c3a 0xf8418984070c36 0x1a41af40438a2e 0x10c14883b1058e) (w 0x2a415283cb057a 0x187c1b282ff108a 0x1ad41f084070c36 0x79c41080a50eca)) (q (w 0x63422f835901b6 0x1d43ac84470eb6 0x1a4c08a875f0626 0x2840954043805e) (w 0x11ec155404f8136 0xeac125863f0ab6 0x50440a86330f92 0x13dc209884b025a))))) (q (q (q (q (w 0x594124804f078e 0x143c14986630d6a 0x10c3aa839b0ea6 0x111c1898693022a) (w 0x63422f875700de 0x1d7c03a87590eb6 0x1d52021c379005e 0xe7c1ce875304de)) (q (w 0x1d43ac875b0086 0xbe13b802f0ebe 0xa941ec832706dd 0xee40a28181003a) (w 0x1a61dc801c8087 0x2037c02f0b31 0xbc0b340a9846a 0x48c1ca80cc81af))) (q (q (w 0x522066c47d078a 0x213c05f85ab0baa 0x40a071c1e3092e 0x2042f6809b0b5a) (w 0x39e0f1801701da 0xbc352821b0e5d 0x3d60a8814281db 0x2761ea809d02ba)) (q (w 0x3d60a881bd01e9 0x146c27483330139 0xbc007409d86b2 0x3fe1c681b481f3) (w 0x155c081c83d00fd 0x3a41c680430d52 0xe941ff40438d3e 0x3d400f815d0412)))) (q (q (q (w 0xafc1a28373060a 0x1a6200fc3330e42 0xbc03a801f0086 0x3a4076806f01ae) (w 0x3a40178102803f 0x1fa021c0d700ea 0xbc00b80430346 0x1a2021c0d700ea)) (q (w 0x1aa40c0814501a2 0xde4260869f0086 0xd640768075003e 0x1a4149817e803f) (w 0xcfc1dc883502b6 0x10e34f850908fa 0x10c34c811b02bd 0x1aaa021c69f0892))) (q (q (w 0x155c08d86870152 0xd6428d84e9013a 0x276017825880d3 0x3fc27384ed01dd) (w 0x1cc35583bb07d2 0x20d404e80010346 0x1aa418980690d32 0x7c062869f0086)) (q (w 0x35c017801700ea 0x14ea00fc0f901da 0x1a6441a850f0526 0x213c343806b0236) (w 0x1a2406180e70626 0x2021c1e30d3e 0x3b400f8043013a 0x3e410d807501ae)))))) (q (q (q (q (q (w 0x27c071812a803f 0x10e04280a7014a 0x10c034c21b0d35 0x6040f04043801e) (w 0x1aac34c803f07c2 0x10c034821b0d3e 0x5da021c001001e 0x7f2042c2e5025a)) (q (w 0x8bc0e586650fee 0xca4224847d010a 0x2161dc850b06f6 0x214054c21b0d3d) (w 0xe0c0c1408583c2 0x294054821b0d0e 0x5c0d180850632 0x68c00781e9001e))) (q (q (w 0x3c0218069002e 0x1d400f809d0002 0x5e07680d7005e 0x5c037802f0b39) (w 0x206404981fe802f 0x7e12881e309a2 0x5cc01a80930515 0x47c1288187003e)) (q (w 0x148c0f186fd02aa 0x42ce845b0a3e 0xbe00b8757076a 0xbe01785a7002d) (w 0x46420285c50129 0xf8428b85b7024a 0x188c32f87db0a52 0xee403040438cce)))) (q (q (q (w 0x10c3aa82bf0ea6 0x1d6c0c686650fee 0x12dc18d8115072e 0x1641a4881480c3) (w 0x55c158843f09a2 0x1094050809b0c16 0x1d4c1dc82930a86 0xe5c284853d057e)) (q (w 0x428f8529022a 0x1a4c030831b042e 0x1d43ac80df0e3a 0x16600b845b005e) (w 0xe841f081950081 0x413b80590eaa 0x5c18d8529042e 0x1d43ac85090802))) (q (q (w 0x1a4c1cb80df0e3a 0x5c22d85db005e 0x16644f80168083 0xbc200845b10d9) (w 0x8c1434061802e 0x22843fa802d09a2 0x164017801708b6 0x182011c04103d6)) (q (w 0x1fdc013402d867e 0x1dc2a180278cca 0x86c03f81e3012e 0x142c01783b90082) (w 0x61a030c529001e 0x47c29180970516 0x7ac00b845b03c6 0x8a034c04102aa))))) (q (q (q (q (w 0x1a34011c1b909fa 0x404882170d12 0x104017815500d2 0x184054872880df) (w 0xb603a802d00de 0x116c10d82bf0e45 0x1a62030c02d002e 0x5c22d8061057e)) (q (w 0x9f2030c331005a 0x7c0b98035013e 0x94403486f90336 0x116c03a8001023e) (w 0x1040aa801700b2 0x36418b827c803f 0xbf436980bb017e 0x1642c0845b0df2))) (q (q (w 0x1be0208155002e 0xafc37a80230da1 0x55400f809100de 0x104017801708b6) (w 0x7a200fc061005a 0x8e00b80590b0a 0x8c3998069026d 0x161400f87970d52)) (q (w 0x32a00fc01700b2 0x44c34182f5008e 0xbf42d8861b015e 0xf842c081550512) (w 0x1aa408a838307a2 0x10422d801f06b2 0xbc00b80590b0a 0x1642c286a903b2)))) (q (q (q (w 0xb043074023802e 0x1a2405d80bf04be 0x1040aa82fd01b2 0xd641e880590b02) (w 0x8c048801708b6 0x96410b802f003e 0xbc200805e805b 0x17e00b845b0a46)) (q (w 0x660f1884f0031 0x18dc154804b0195 0xc9433a867104da 0x2bc08280790682) (w 0x171402184850032 0x1adc35f86c10a12 0x14a428b83e10d0e 0x2bc3c6401980d6))) (q (q (w 0x20c270824f0c72 0x1ac00c83bf032a 0x148c1bc83a100be 0x8c294802d0002) (w 0x7c1ac83e10a2e 0x100422d84b700ea 0x6600b8041005e 0x86c00080690e69)) (q (w 0x1642c08019042e 0x1fcc00b401f802e 0x160400c81c08047 0x172016c01700b2) (w 0x76c01a871f0012 0xa5407980d903ae 0x1e2c029839b02da 0x554011845b024e))))))) (q (q (q (q (q (q (w 0x160400c802d0e6a 0xb6020801700b2 0xb419f801f0741 0x160400c80230d56) (w 0x5c017840100b2 0x661068000802f 0x400fc20d002d 0x1aac10880168047)) (q (w 0xfbc0128054805b 0x105c28f81750df6 0x4f40bc402588ae 0x1a1a017c45f082e) (w 0x1a7c0c18041814a 0x413b83550df6 0x10e34c8383003e 0x1a6a025c13b0241))) (q (q (w 0x1a7422f82bf0086 0x10e34c8277073e 0x104c26f82f907d9 0x22842de846d0f8e) (w 0x127425e87c90fb6 0x13e430e861b0392 0xf8412984070bbe 0x2942bd806b005a)) (q (w 0xc4c22380430d52 0x1a8400b81f9031a 0x91422f82bf0d36 0x9dc1cf869d06f2) (w 0x65402040438d32 0x1aa41f085290a12 0x1a942c0813f005a 0xafc34d82450086)))) (q (q (q (w 0xe7c34e837908be 0x1182021c69904ee 0xa6421484cd0aa2 0x23c37d813b0096) (w 0x117c021869f082e 0x9dc1cf869d048a 0x10e00b80190d32 0x1a64021823b0081)) (q (w 0x107a00fc01f0002 0x16f409683a709be 0x1f6c209884b08da 0x187430d88a10f92) (w 0x101c24e84a1093e 0x1a1c035823109f2 0xf8434f8313088e 0x12c35280a504a6))) (q (q (w 0x161406d802d0d3a 0x15ec1bc839f045e 0x9dc02186a90d36 0x7e40c682bf048a) (w 0x1a6400f845f002e 0x10643d869c803f 0x1a8434d826f0d3d 0x7c19f8023005e)) (q (w 0x8e02084b70a7a 0xcfc011803f0325 0x1fbc0564023803e 0x11fc24f804d0066) (w 0xf3444a82c30c3a 0x111c18981f3089a 0xbe0e681170526 0x7c19f84010991))))) (q (q (q (q (w 0x11ec1b440238046 0x9740df81db0812 0x21d4294867704f2 0x1874333802d03e6) (w 0x1fbc40f868b0fb6 0x7414d86a50bfe 0x9434f850f002e 0x1a7400f83b9067e)) (q (w 0x8c22f8277073a 0x3040ab88768067 0x2841ec860f0562 0x9e434380830136) (w 0xfe07786890476 0x94c01f802710e9 0x11f4352868b005a 0x9434f850f002e))) (q (q (w 0xe7434e83b9067e 0x139c011845f04ee 0xfe00f803309da 0x13b401f80270a7d) (w 0x9434f850f0066 0x1a7400f83b9067e 0x9e0118277073a 0xd3c027806b1029)) (q (w 0xa4c28780ef0d12 0x19dc00b85190626 0x1a94410802d005e 0x1a7c01386a91146) (w 0x1a74350833f004a 0x117c00f8277073a 0xac402240338046 0xfa4023804f0d12)))) (q (q (q (w 0x7bc0cb868707b2 0x19dc01984ed0156 0x143c350868d005e 0xc4c410802d0526) (w 0x111c13b839d0d3a 0x9c35488a30d4a 0x7c19f80250d3e 0x502016c02308be)) (q (w 0x156c096847b07ee 0x13dc209884b093a 0xac40ab83c7087e 0xeec3438249009e) (w 0xc4c223802d0756 0x9c35488a30d4a 0xe74012869d0d3e 0x7c19f845f04ee))) (q (q (w 0xc00b80190046 0x5c10880170162 0x21c0ce806c8007 0x127c27c4017811a) (w 0x111c28780648033 0x8e22380cc803f 0x2012c6f10001 0x1e340004027814a)) (q (w 0xbe0998000805b 0x2019c1f70001 0x26c000403f8142 0x10e04f80008083) (w 0x2022c0a70001 0x78c00040478272 0x1360fa80008097 0x2027c2470001)))))) (q (q (q (q (q (w 0x204000405385ca 0x166120800080ab 0x202ec85f0001 0x2234000405f855a) (w 0x196039800080c3 0x2034c2510001 0x1c5c000406b8e4a 0x1ce15a800080df)) (q (w 0x203ac29d0001 0x46c000407786c2 0x1fe05c800080f3 0x1e1a000c0130001) (w 0x340f040138006 0x2060ac86c2801b 0x5a041c0030f29 0x64200bc2c9063a))) (q (q (w 0x15fc02b406380c6 0x216000817c80af 0x32047c31309f1 0xe4c0d64091816e) (w 0xd410340938a36 0xbc0eb81530572 0x1a3403a86c700f2 0x152c02b40958096)) (q (w 0x1bcc10c804b0a36 0x20941c48538812f 0x1a2435583210ce2 0x1e435480bf012a) (w 0x146c02b86f3006e 0x145428280970432 0x1a7c04c8699012b 0x146c02b86f300de)))) (q (q (q (w 0x94307406f8432 0x1bc16980d3017a 0x864025851b00ae 0xa6a037c0970de6) (w 0x26e11786530b42 0x34c04d83c500c9 0x864379804b05a6 0x146c02b806f0726)) (q (w 0x5340e980288137 0x1f404d86a900b2 0xb4c06980bd0c1e 0x146c02b868d0132) (w 0x25c37982190096 0x183a014c69f00de 0x1a6a037c0d3017a 0x1a64022806f012a))) (q (q (w 0x146c02b869f0052 0x25c37982190096 0xa610c86f30002 0x146c02b868d00a1) (w 0x86401486f30096 0x534035820280a3 0x544012802100b2 0x1ae025868d00d2)) (q (w 0x1aa411d8093111d 0x205c1b182d300d6 0x146c02b806500a2 0x1a6401486f30432) (w 0x1ae000881680a3 0x142037c1710405 0x1a641b182d301a6 0x1ac025851b00ae))))) (q (q (q (q (w 0x14637982190052 0x1ae3bd87dd0641 0x1b1c017806f00a5 0x1a7c344806b0d56) (w 0x1a400080bf006a 0x1a6c0a9868d00ea 0x1aa411d804b01a6 0x34c343869b006e)) (q (w 0x1a940288079004e 0x15c10c804b0052 0x1a9c000c51b0de6 0x15e37f856680a3) (w 0x1ed2034c2d30f29 0x1a72035c7bd011e 0x1be2e086d50202 0x203ac0dd00c9))) (q (q (w 0x45433f4001843e 0x45c34e40798cee 0x12d401e407d8222 0x154033861900a6) (w 0x1c7c12f803f0082 0x1bf4016820700ba 0x1da4029408f8096 0x17c033801b007a)) (q (w 0x1c7c01f806500aa 0x1a34016820700ba 0x3ec025808f022a 0x1f403c806f01ba) (w 0x45401f8750807b 0x1bc01e80bf00ea 0xfc001876c807b 0x1b6c08086a680cf)))) (q (q (q (w 0x19e00080670006 0x408880030d01 0x1940a9859880df 0x12c0378065840e) (w 0x1be033803d01ba 0xf406e804b00c9 0x1043bb406580ce 0x1da40194075807e)) (q (w 0x15402f801b0116 0x6cc01682650e3e 0x1d400380710056 0x40400186db0e22) (w 0xf4033806f00ca 0x1e07d804b0002 0xc361810b0d4d 0x79a003c0070002))) (q (q (w 0xa0200dc755006e 0x119c007402b8006 0xf60ea800e805b 0x3a02ac1d7001d) (w 0x1174007402f805e 0x1960ed800e80bf 0x3a033c1d3001d 0x16c007406f82d2)) (q (w 0x11e023800e80b7 0x3a038c14d001d 0x54c007407582aa 0x1f60b6800e80f3) (w 0x3a045c16b001d 0xb428f400f82e6 0x23e0018776805b 0x23a049c23b07f1)))))))) (q (q (q (q (q (q (w 0x19c0c5408f8e16 0xdc34c405580aa 0x13f419c40958d52 0x2bc1048207049e) (w 0x1f6c1b2807502de 0x266001879c812f 0x3a04dc69d0732 0x262007c07500be)) (q (w 0x1f204cc69d043e 0xbc029407d805e 0x1e40628060813b 0x13e027809c813f) (w 0x23a04ec0d5058d 0x2e00a800b0022 0x4610081310115 0x984363805500f9))) (q (q (w 0x17c02580750406 0x661f28018802b 0x81a02ac0030f69 0x2c0c5407d80f2) (w 0x29600586c68143 0x1c7a02cc00b00b1 0x2c03940a78016 0x1de005807680e7)) (q (w 0x42054c00b0261 0x2c00a40118016 0x56001825a8017 0x1a0419d81090195) (w 0x2b61e780f68157 0xb204dc3870135 0x86400a402d8b16 0x6e00d8762802b)))) (q (q (q (w 0x1a9a04ac00d0129 0xc00a8001010a 0x10e00a8042810b 0x282058c6f30d4d) (w 0x84c3c340a18ad6 0xce00a8032816f 0x9a01fc015007d 0x540224027802a)) (q (w 0x12e00a804a808b 0x14a026c0150099 0x5402c4053802a 0x17600a805c80b3) (w 0x92020c0150081 0x540304025802a 0x1ce00a807280c3 0x1fa03bc01500ed))) (q (q (w 0x54023407f802a 0x1e00a8006808f 0x13a017c015005d 0x5404f404f802a) (w 0x2e00a800a813f 0x1eea00ac03f011d 0x8400840b98326 0x95c40582048177)) (q (w 0x2ec0a840bd849e 0x12c038805d0406 0x2fe0a586c28177 0x2c4060c6f302f9) (w 0x10c012808e8163 0x10c022808e818b 0x86c066c09f0197 0x2c400087870d4e))))) (q (q (q (q (w 0x1e402c80c481a3 0x13c053820900e2 0x34403440c58096 0x101c3f286b881a3) (w 0x56020801481a7 0x12c05e4041813e 0x30c03a8060817b 0x2f408683e90db6)) (q (w 0x1a9c10d80410d86 0x43d3879d0a1e 0x1a404280d10162 0x1e603c80ca8187) (w 0xc06140d1840e 0x21410987a68187 0x1b0c1df809281ab 0x35e01b86a68127))) (q (q (w 0x30c00686a9016e 0x84c013809281b3 0x24400940938186 0x142406180930426) (w 0x24e10880d501b2 0x23204ac0950d4d 0x1a0401d803500ca 0xc2c0218113018e)) (q (w 0x29c30d811d080e 0x1e41018097040e 0x454027804b004e 0x1ed43dd876101ee) (w 0xf8428b8359043e 0x30c028809b0126 0x29e10f805080cb 0x1e1c43580970c35)))) (q (q (q (w 0x4540ca86c3004e 0x29c3d387610a12 0x14404d80650a52 0x30c1f085170126) (w 0x1aa2032c003010a 0x29e061809381ae 0x86c032821d0d4d 0x1d82032c00300ca)) (q (w 0xa4404e401b8036 0x13ac1d384cb083a 0x58c2de83dd09be 0x186c31087c90fb6) (w 0x101c06984a10c3a 0xc4c223806b0032 0x1eb4361810f0706 0x1aa406a8037004e))) (q (q (w 0x12dc1f085170abe 0x94c0fc818d00ca 0x3405b82110186 0x4bc3d440198186) (w 0xf0a01bc0850f4e 0x145c053809b012e 0x6c003806507c2 0x1ae06183590032)) (q (w 0x30c035821b0125 0x87428b809680d7 0x1e1c1c281290c9e 0x6400d803700d6) (w 0xf8428b8359001a 0x1a7a00cc0650186 0x624031401b810a 0x1f3c3ed86230ef6)))))) (q (q (q (q (q (w 0x1944327865905ee 0x145c01bc129088a 0x142434a852907c2 0x6c05a86a708fa) (w 0x18e00c80650186 0x1ae042821f0f4d 0xf8428b80c9006d 0x11f428485290a7a)) (q (w 0x9c3614037810a 0x142401b81950127 0xf84031809b00d6 0x6429480650186) (w 0x1ae04880b680c7 0xd641bd838f0f0d 0x1d8400385a28123 0x12e42d140978f0e))) (q (q (w 0x1d6400383630b7e 0xf8428b87a70f06 0x25a04dc08500d6 0x24404d847d006e) (w 0xf8400c806300d6 0x6600180650186 0x26201bc0590141 0x12c06840198032)) (q (w 0x6e10f801a80c7 0x1e9400d85a70f4d 0x7aa00dc0850032 0x27c012808f00ea) (w 0x1043b040258096 0x1402880010422 0xa435340418032 0x11c010808a8053)))) (q (q (q (w 0x19c038805d0bde 0x8605c802500b2 0x8ec1e280e50a85 0x1b0c06687870a1e) (w 0x100400280210a52 0x14410f817d0032 0xb4034801b0082 0x1a92010c019000a)) (q (w 0x8402a8021043e 0x1063b680c48043 0x5202ac23b0125 0x19601f876d00fa) (w 0x1a612b83f105a9 0x1401680c10051 0xe421f406b8032 0x17c00784a909b6))) (q (q (w 0x2b403c807700ce 0x87c00283590b12 0x8400c806b0052 0xa9c06782d6801f) (w 0x15040d5807b0906 0x197c0c780fd0c6e 0x15c33a8671065e 0x1fb403487df01d6)) (q (w 0xfc405982570642 0x8428b80190802 0x6e00d85090a52 0x6c36d876d00c5) (w 0xe2c00787bb00aa 0xa410f87ad0eea 0x14010833f008a 0x3e03580070032))))) (q (q (q (w 0x2fc3f680650db5 0x1e1c00683290702 0x840078029043e 0x1ac0258019000a) (w 0x3e00c8005005a 0xc00780010f69 0x6e0018050801f 0x1742f780470175)) (q (w 0x3c4060802500b2 0x2e4002800f096e 0x20c10f80190802 0x1b0a010c01b043e) (w 0x22a012c23b00fe 0x16440e2868100b6 0x1dec33485e104f6 0x1842f78047004a))) (q (q (w 0x1e9c003809f00ea 0x3c25b80c1017a 0x21410f8019000a 0x87c01080830006) (w 0xc05840078036 0x22c02680488043 0x12dc32180350056 0x6dc42e8063001e)) (q (w 0x641e7804f00e6 0x8403c804b0406 0x1b0a012c0cb010a 0x1a42d880270156) (w 0x1b6c04a80b30716 0x1e1c01080450082 0x6420080b9001a 0x14c0070002))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,249),(2,1843241),(3,1040470),(4,117658348609669),(5,140203907276840),(6,8322211925),(7,1040496),(8,57733181580107307199561768),(9,14228062292),(10,1286278),(11,557135585493246925617446846596),(12,1835135),(13,24),(14,37783101282031965873807442),(15,15385147569556373045333),(16,182),(17,4612194980716322463769),(18,1153060607122989096),(19,1745053),(20,1116971880948924456),(21,8855509137451392745655),(23,11611185192),(24,4612194980716322430993),(25,12617924772),(27,1139540462862188716),(30,97318390079528),(31,1286277),(33,1745043),(34,1745029),(37,1499315),(39,139100503253032),(41,12617965732),(49,117110270509096),(55,128104984256552),(58,12282290216),(60,117110270648360),(61,103366625961301252495368217),(64,1117010369560412188),(66,229),(69,792724804889280552),(71,9798992004),(79,118209782013992),(81,1144046262788145343),(82,140200551833772),(84,12819341489),(88,2031798),(92,138546787582048),(101,1745030),(102,118211795673128),(112,708130115659372115451963482134),(126,3547423),(131,62871706672328035255042184),(210,14020097521898996146268),(211,131957302001805),(314,1603343596529541197),(336,76472970819351584565772492),(363,2150173130585465956269840052797468),(365,9335074942122001604804),(368,125358352932996),(391,117658348609670),(456,103367511418528140332621849),(537,14093884498192089202719),(609,103367843446410118131081241),(620,9372026980913537990822),(697,9335065929974743187652),(795,3449175),(801,109413689344135),(950,9150409306713055330424),(957,14020097521898996146236),(996,3416421),(999,3416445),(1070,131403921899695),(1090,130307430326404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730253 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x15cc15082e1020d 0x5c051802b09f6 0x3c25b80190abe 0xaa00bc0850042) (w 0xdc2b9885d09f6 0x12dc0d3806d05d6 0x641e7804b001e 0xae0428021004e)) (q (w 0x1bc44282db09b1 0x2a40db8053006e 0x5c208802b0112 0x641e7800f096e) (w 0x80c013804f008a 0xd4025864300f2 0x157c01080630076 0x69c01b4017810a))) (q (q (w 0x103c0468087036e 0xd401d8017081a 0x641e7800f096e 0x1e40258203009e) (w 0x32c042802100c6 0x100405c80250052 0x400687870032 0x3600c8005000e)) (q (w 0x384153827505ad 0x69403d84c30722 0x1f243e786370ef6 0x19d4337867101fa) (w 0x1a9c21983f10716 0x2bc3b6824f0db6 0x11403a80630406 0x145c00c8401067e)))) (q (q (q (w 0x1dd43d6804b000e 0x3c00680010f4e 0x1db200bc0850042 0x93c21986db007e) (w 0x20403a82070406 0x7400f83c50cde 0x5c3c3832906fa 0x84025800706b2)) (q (w 0x3c00680010f4e 0xc00c8005010a 0x5401186c2800b 0x1e9c066809f0026) (w 0x2c02787bb0f6a 0x80c3de80a50d4e 0x214002804b00ea 0x23c01a8010800f))) (q (q (w 0x3602580430066 0x22c01e80310d01 0x1ed43d3830f006a 0x1a9c02787bb0016) (w 0x1c004800d0026 0x1ef4052802f04d2 0x12c03a82070406 0x21400280010162)) (w 0xd821b0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h64 h74 h76 h100 h115 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730253 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1384,Z2435,Z3708⟩,⟨Z379,(R u37 (R u1 Z1677 1) 37),Z2766,Z3915⟩,⟨(R u32 Z783 32),(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4002⟩,⟨(R u85 Z1061 85),Z2227,Z3295,Z4115⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u28 Z1414 28),Z2565,Z3761⟩,⟨(R u74 Z502 74),(R Z1761 u100 100),Z2815,(R Z3934 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2053,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4021⟩,⟨(R u85 Z1108 85),(R (R Z2271 u76 76) u100 100),Z3337,Z4140⟩⟩,⟨⟨(R u65 Z129 65),Z1533,(R (R u115 Z2646 115) u123 123),Z3828⟩,⟨Z556,(R u36 Z1842 36),Z2869,Z3955⟩,⟨Z927,Z2122,(R Z3180 u64 64),Z4041⟩,⟨(R u85 Z1169 85),Z2346,Z3467,(R u85 Z1169 85)⟩⟩,⟨⟨Z247,Z1592,Z2684,Z3874⟩,⟨Z687,(R u101 Z1932 101),(R u57 Z2917 57),Z3981⟩,⟨Z1012,Z2193,Z3231,Z4062⟩,⟨(R Z1233 u96 96),Z2388,Z3619,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1392 u92 92) u123 123),(R Z2461 u64 64),Z3715⟩,⟨Z402,(R u101 (R u65 Z1703 65) 101),Z2790,(R Z3919 u76 76)⟩,⟨Z788,(R u101 Z1998 101),(R u57 Z2951 57),Z4008⟩,⟨(R u85 Z1069 85),(R u36 Z2231 36),Z3304,Z4122⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u85 Z1487 85),(R Z2589 u122 122),Z3774⟩,⟨(R (R u74 Z507 74) u76 76),(R u36 Z1774 36),(R u115 Z2839 115),(R Z3938 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2067 57),(R u57 Z3106 57),Z4026⟩,⟨Z1128,Z2325,Z3390,Z4146⟩⟩,⟨⟨(R u36 Z148 36),Z1545,Z2660,Z3833⟩,⟨(R u28 Z573 28),(R u101 Z1889 101),(R Z2884 u64 64),Z3962⟩,⟨Z932,(R Z2141 u10 10),(R Z3184 u64 64),Z4047⟩,⟨(R u32 Z1197 32),Z2353,Z3514,(R u32 Z1197 32)⟩⟩,⟨⟨Z288,Z1598,(R Z2699 u100 100),Z3879⟩,⟨Z724,(R u101 Z1937 101),(R u57 Z2922 57),Z3985⟩,⟨Z1028,Z2201,(R Z3235 u64 64),Z4084⟩,⟨(R u121 Z1274 121),Z2392,Z3653,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R u28 Z1400 28) 32),Z2481,Z3722⟩,⟨Z406,(R u36 Z1724 36),Z2794,(R Z3923 u76 76)⟩,⟨(R u32 Z794 32),(R u36 Z2023 36),(R u57 Z2956 57),Z4012⟩,⟨(R u21 Z1080 21),Z2236,Z3320,Z4127⟩⟩,⟨⟨(R u1 Z89 1),(R u32 Z1503 32),(R u115 Z2627 115),Z3780⟩,⟨Z516,(R u115 Z1811 115),(R u115 Z2850 115),Z3943⟩,⟨Z904,(R u57 Z2080 57),(R u121 Z3132 121),Z4031⟩,⟨(R u21 Z1144 21),Z2333,Z3432,Z4158⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1557 32),(R u36 Z2666 36),Z3859⟩,⟨Z622,(R u101 Z1894 101),Z2894,Z3970⟩,⟨(R u115 Z969 115),(R u74 Z2152 74),Z3199,Z4052⟩,⟨Z1214,Z2369,Z3564,Z1214⟩⟩,⟨⟨Z331,(R u32 (R u28 Z1607 28) 32),(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨Z748,Z1957,(R u57 Z2926 57),Z3992⟩,⟨(R Z1039 u92 92),(R Z2219 u123 123),Z3252,Z4093⟩,⟨(R u28 Z1290 28),Z2401,Z3661,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u28 Z1407 28) 32),Z2541,Z3756⟩,⟨(R u65 Z450 65),Z1755,Z2802,(R Z3929 u76 76)⟩,⟨Z805,Z2031,(R u57 Z3012 57),Z4016⟩,⟨(R u85 Z1103 85),(R u36 Z2243 36),Z3328,Z4132⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1515 32),(R (R u115 Z2641 115) u123 123),Z3823⟩,⟨Z534,(R u36 Z1825 36),Z2860,Z3948⟩,⟨Z923,(R u121 Z2106 121),(R u121 Z3150 121),Z4036⟩,⟨(R u85 Z1159 85),Z2341,Z3449,Z4164⟩⟩,⟨⟨Z173,Z1566,(R u115 Z2677 115),Z3863⟩,⟨Z648,(R u37 Z1908 37),Z2909,Z3977⟩,⟨(R u115 Z980 115),Z2170,(R Z3207 u122 122),Z4057⟩,⟨Z1224,Z2382,Z3614,Z1224⟩⟩,⟨⟨Z359,(R u32 (R u28 Z1618 28) 32),(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z776,(R u37 Z1961 37),(R u121 Z2941 121),Z3998⟩,⟨(R u21 Z1050 21),Z2223,(R Z3262 u123 123),Z4099⟩,⟨Z1341,Z2418,Z3668,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1389 u92 92) u123 123),(R Z2456 u64 64),Z3710⟩,⟨Z389,(R u37 (R u1 Z1678 1) 37),Z2770,Z3916⟩,⟨Z784,Z1983,(R u57 Z2947 57),Z4005⟩,⟨(R u85 Z1062 85),(R u36 Z2228 36),Z3296,Z4116⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1449 21),Z2567,Z3762⟩,⟨(R u74 Z503 74),(R Z1762 u100 100),(R Z2829 u51 51),(R Z3935 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2058 u100 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4023⟩,⟨(R u85 Z1109 85),(R u37 Z2285 37),Z3339,Z4142⟩⟩,⟨⟨(R u65 Z130 65),Z1536,Z2647,Z3829⟩,⟨Z557,(R u36 Z1843 36),Z2875,Z3958⟩,⟨Z928,Z2138,(R Z3181 u64 64),Z4042⟩,⟨(R u85 Z1170 85),Z2347,Z3491,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1595,Z2686,Z3875⟩,⟨(R Z694 u10 10),(R u101 Z1934 101),(R u57 Z2919 57),Z3982⟩,⟨Z1016,Z2194,(R Z3232 u64 64),Z4063⟩,⟨(R u121 Z1265 121),Z2389,Z3620,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1393 u123 123),Z2472,Z3716⟩,⟨Z403,(R u101 (R u65 Z1704 65) 101),Z2791,(R Z3920 u76 76)⟩,⟨(R u32 Z789 32),Z2011,(R u57 Z2952 57),Z4009⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2232 36),Z3307,Z4123⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u85 Z1488 85),(R Z2591 u122 122),Z3775⟩,⟨(R (R u74 Z509 74) u76 76),(R Z1791 u51 51),Z2840,(R Z3939 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2070 57),(R u57 Z3111 57),Z4028⟩,⟨(R u21 Z1131 21),Z2329,Z3394,Z4147⟩⟩,⟨⟨(R u36 Z150 36),Z1546,(R u36 Z2661 36),Z3840⟩,⟨(R Z587 u10 10),(R u101 Z1890 101),(R Z2885 u64 64),Z3963⟩,⟨Z936,(R Z2142 u10 10),Z3187,Z4048⟩,⟨(R u32 Z1200 32),Z2358,Z3524,(R u32 Z1200 32)⟩⟩,⟨⟨Z292,Z1599,(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨Z736,(R u101 Z1938 101),(R u57 Z2923 57),Z3986⟩,⟨(R Z1036 u92 92),Z2203,(R Z3236 u64 64),Z4086⟩,⟨(R u121 Z1277 121),Z2394,Z3654,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 (R u28 Z1401 28) 32),Z2488,Z3724⟩,⟨(R u74 (R u65 Z434 65) 74),(R u36 Z1726 36),Z2796,(R Z3924 u76 76)⟩,⟨Z795,(R u36 Z2028 36),(R u57 Z3000 57),Z4013⟩,⟨(R u21 Z1081 21),(R u36 Z2237 36),Z3321,Z4129⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),(R u115 Z2630 115),Z3782⟩,⟨Z519,(R Z1813 u100 100),(R u115 Z2851 115),Z3944⟩,⟨Z920,(R u121 Z2093 121),(R u121 Z3137 121),Z4032⟩,⟨(R u21 Z1145 21),Z2335,Z3433,Z4161⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1560 32),(R u36 Z2667 36),Z3860⟩,⟨(R Z643 u5 5),(R u101 Z1898 101),Z2900,Z3971⟩,⟨Z970,(R u74 Z2156 74),Z3204,Z4054⟩,⟨Z1215,Z2371,Z3569,Z1215⟩⟩,⟨⟨Z343,(R u32 Z1609 32),(R u101 (R u85 Z2736 85) 101),Z3885⟩,⟨Z749,Z1958,(R u57 Z2928 57),Z3995⟩,⟨(R Z1040 u92 92),(R Z2220 u123 123),(R Z3258 u123 123),Z4096⟩,⟨(R Z1313 u10 10),Z2412,Z3663,(R Z1313 u10 10)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u28 Z1411 28) 32),Z2551,Z3758⟩,⟨(R u74 Z491 74),Z1757,Z2803,(R Z3930 u76 76)⟩,⟨Z812,Z2045,Z3052,Z4017⟩,⟨(R u85 Z1104 85),Z2252,Z3331,Z4133⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1516 32),(R (R u115 Z2642 115) u123 123),Z3825⟩,⟨Z550,(R u36 Z1831 36),Z2862,Z3950⟩,⟨Z924,(R u121 Z2109 121),Z3155,Z4037⟩,⟨(R u85 Z1166 85),Z2342,Z3452,Z4165⟩⟩,⟨⟨Z179,Z1569,(R u115 Z2678 115),Z3866⟩,⟨Z651,(R u37 Z1910 37),Z2910,Z3978⟩,⟨(R u115 Z982 115),Z2188,(R Z3209 u122 122),Z4059⟩,⟨Z1227,Z2383,Z3615,Z1227⟩⟩,⟨⟨Z360,(R (R u32 Z1630 32) u64 64),Z2753,Z3901⟩,⟨Z777,(R u37 Z1962 37),(R u121 Z2942 121),Z3999⟩,⟨(R u21 Z1053 21),Z2224,Z3291,Z4100⟩,⟨Z1353,Z2420,Z3670,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1390 u92 92) u123 123),(R Z2458 u64 64),Z3712⟩,⟨Z400,(R u101 (R u65 Z1692 65) 101),Z2771,Z3917⟩,⟨Z786,(R u101 Z1995 101),(R u57 Z2948 57),Z4006⟩,⟨(R u85 Z1065 85),Z2229,Z3301,Z4120⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1475 85),Z2580,Z3763⟩,⟨(R u74 Z504 74),Z1765,(R u115 Z2837 115),(R Z3936 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2062 u100 100),(R (R Z3104 u92 92) u122 122),Z4024⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3341,Z4144⟩⟩,⟨⟨Z139,Z1543,Z2658,Z3830⟩,⟨Z558,(R u36 Z1844 36),(R Z2880 u64 64),Z3960⟩,⟨Z929,(R Z2139 u10 10),(R Z3182 u64 64),Z4044⟩,⟨Z1182,Z2348,Z3508,Z1182⟩⟩,⟨⟨Z284,Z1596,Z2688,Z3876⟩,⟨(R Z697 u10 10),(R u101 Z1935 101),(R u57 Z2920 57),Z3983⟩,⟨Z1018,Z2195,(R Z3233 u64 64),Z4064⟩,⟨(R u121 Z1268 121),Z2390,Z3645,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u28 Z1395 28) 32),Z2478,Z3718⟩,⟨Z404,Z1712,Z2792,(R Z3921 u76 76)⟩,⟨Z790,(R u36 Z2016 36),(R u57 Z2953 57),Z4010⟩,⟨Z1076,(R u36 Z2234 36),(R Z3314 u96 96),Z4124⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R Z2593 u122 122),Z3776⟩,⟨(R (R u74 Z511 74) u76 76),(R u115 Z1808 115),Z2841,Z3941⟩,⟨Z883,(R u57 Z2074 57),(R u57 Z3117 57),Z4029⟩,⟨(R u21 Z1132 21),Z2330,Z3395,Z4156⟩⟩,⟨⟨(R u36 Z154 36),(R Z1550 u96 96),(R u36 Z2663 36),Z3854⟩,⟨Z619,(R u101 Z1891 101),Z2887,Z3964⟩,⟨Z967,(R Z2143 u10 10),Z3188,Z4049⟩,⟨(R u32 Z1202 32),Z2365,Z3525,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1601 u96 96),(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨Z740,(R u101 Z1939 101),(R u57 Z2924 57),Z3989⟩,⟨(R Z1037 u92 92),Z2205,Z3246,Z4087⟩,⟨(R u121 Z1280 121),Z2395,Z3656,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u28 Z1405 28) 32),(R Z2511 u51 51),Z3742⟩,⟨(R u74 (R u65 Z437 65) 74),(R u36 Z1727 36),Z2797,(R Z3926 u76 76)⟩,⟨(R u32 Z796 32),(R u36 Z2029 36),(R u57 Z3002 57),Z4014⟩,⟨(R u21 Z1082 21),(R u36 Z2238 36),Z3322,Z4130⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1512 32),(R u115 Z2636 115),Z3817⟩,⟨Z521,(R u36 Z1822 36),Z2856,Z3945⟩,⟨Z921,(R u121 Z2096 121),(R u121 Z3138 121),Z4033⟩,⟨(R u85 Z1156 85),Z2336,Z3439,Z4162⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1562 32),(R u115 Z2674 115),Z3861⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),Z2907,Z3972⟩,⟨(R u115 Z971 115),(R u74 Z2158 74),(R Z3205 u122 122),Z4055⟩,⟨Z1220,Z2374,Z3572,Z1220⟩⟩,⟨⟨(R Z349 u69 69),(R u32 (R u28 Z1612 28) 32),(R u101 (R u85 Z2742 85) 101),Z3886⟩,⟨Z772,(R u37 Z1959 37),(R u57 Z2929 57),Z3996⟩,⟨(R Z1041 u92 92),(R Z2221 u123 123),(R Z3259 u123 123),Z4097⟩,⟨(R u74 Z1331 74),Z2414,Z3665,(R u74 Z1331 74)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u28 Z1412 28) 32),Z2562,Z3759⟩,⟨(R u74 Z492 74),Z1758,Z2806,(R Z3931 u76 76)⟩,⟨(R (R Z826 u76 76) u96 96),Z2046,(R Z3073 u64 64),Z4018⟩,⟨(R u85 Z1105 85),Z2255,Z3333,Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1519,(R (R u115 Z2644 115) u123 123),Z3826⟩,⟨Z554,(R u36 Z1839 36),Z2863,Z3951⟩,⟨Z925,Z2112,Z3158,Z4039⟩,⟨(R u85 Z1167 85),Z2343,Z3454,Z4166⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1571,(R u115 Z2680 115),Z3868⟩,⟨Z671,(R u37 Z1911 37),(R u57 Z2914 57),Z3979⟩,⟨Z983,Z2191,(R Z3210 u122 122),Z4060⟩,⟨(R Z1230 u96 96),Z2385,Z3616,(R Z1230 u96 96)⟩⟩,⟨⟨Z363,(R u37 (R u1 Z1666 1) 37),Z2764,Z3902⟩,⟨(R u32 Z780 32),(R u37 Z1970 37),(R u121 Z2943 121),Z4000⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2225 36),Z3292,Z4102⟩,⟨Z1367,Z2425,Z3680,Z1367⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1391 u92 92) u123 123),(R Z2460 u64 64),Z3713⟩,⟨Z401,(R u101 (R u65 Z1698 65) 101),Z2776,(R Z3918 u76 76)⟩,⟨(R u32 Z787 32),(R u101 Z1996 101),(R u57 Z2949 57),Z4007⟩,⟨(R u85 Z1066 85),Z2230,Z3302,Z4121⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1482 85),(R Z2588 u122 122),Z3764⟩,⟨(R u74 Z505 74),(R u36 Z1770 36),(R u115 Z2838 115),(R Z3937 u76 76)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2064,Z3105,Z4025⟩,⟨(R u85 Z1112 85),(R u101 Z2320 101),Z3372,Z4145⟩⟩,⟨⟨Z141,Z1544,(R u36 Z2659 36),Z3831⟩,⟨(R Z560 u76 76),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3961⟩,⟨Z931,(R Z2140 u10 10),Z3183,Z4046⟩,⟨(R u32 Z1191 32),Z2351,Z3509,(R u32 Z1191 32)⟩⟩,⟨⟨Z287,Z1597,Z2691,Z3878⟩,⟨Z721,(R u101 Z1936 101),(R u57 Z2921 57),Z3984⟩,⟨Z1021,Z2198,(R Z3234 u64 64),Z4082⟩,⟨(R u121 Z1271 121),Z2391,Z3652,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u28 Z1399 28) 32),Z2480,Z3719⟩,⟨Z405,(R u36 Z1723 36),Z2793,(R Z3922 u76 76)⟩,⟨(R u32 Z793 32),(R u36 Z2017 36),(R u57 Z2954 57),Z4011⟩,⟨(R u21 Z1078 21),Z2235,Z3319,Z4125⟩⟩,⟨⟨Z88,Z1500,(R u115 Z2624 115),Z3778⟩,⟨Z512,(R u115 Z1810 115),Z2842,Z3942⟩,⟨Z898,(R u57 Z2076 57),(R u57 Z3118 57),Z4030⟩,⟨(R u21 Z1133 21),Z2332,Z3424,Z4157⟩⟩,⟨⟨(R u36 Z156 36),Z1553,(R u36 Z2664 36),Z3858⟩,⟨Z621,(R u101 Z1892 101),Z2889,Z3965⟩,⟨Z968,(R u74 Z2150 74),Z3193,Z4051⟩,⟨Z1205,Z2367,Z3551,Z1205⟩⟩,⟨⟨(R Z323 u5 5),(R Z1603 u96 96),(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨Z747,(R u101 Z1941 101),(R u57 Z2925 57),Z3990⟩,⟨Z1038,(R Z2217 u123 123),Z3247,Z4088⟩,⟨Z1288,Z2399,Z3658,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u28 Z1406 28) 32),(R u121 (R u115 Z2516 115) 121),Z3746⟩,⟨(R u74 (R u65 Z441 65) 74),(R u36 Z1728 36),Z2799,(R Z3927 u76 76)⟩,⟨(R u32 Z797 32),(R u36 Z2030 36),(R u57 Z3011 57),Z4015⟩,⟨(R u21 Z1085 21),(R u36 Z2241 36),Z3327,Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1513 32),(R u115 Z2639 115),Z3820⟩,⟨Z528,(R u36 Z1824 36),Z2859,Z3947⟩,⟨Z922,(R u121 Z2102 121),(R u121 Z3144 121),Z4034⟩,⟨(R u85 Z1157 85),Z2340,Z3446,Z4163⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1563 32),(R u115 Z2675 115),Z3862⟩,⟨Z647,(R u37 Z1907 37),Z2908,Z3973⟩,⟨(R u115 Z972 115),(R Z2164 u122 122),(R Z3206 u122 122),Z4056⟩,⟨Z1221,Z2375,Z3613,Z1221⟩⟩,⟨⟨(R Z352 u69 69),(R u32 (R u28 Z1617 28) 32),(R u101 (R u85 Z2745 85) 101),(R Z3895 u76 76)⟩,⟨Z775,(R u37 Z1960 37),(R u121 Z2939 121),Z3997⟩,⟨(R u21 Z1049 21),(R Z2222 u123 123),(R Z3260 u123 123),Z4098⟩,⟨(R (R Z1336 u92 92) u122 122),Z2415,Z3666,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 (R u28 Z1413 28) 32),Z2563,Z3760⟩,⟨(R u74 Z495 74),(R Z1760 u100 100),Z2814,(R Z3932 u76 76)⟩,⟨Z830,Z2052,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4020⟩,⟨(R u85 Z1106 85),Z2261,Z3335,Z4139⟩⟩,⟨⟨(R u65 Z128 65),Z1532,(R (R u115 Z2645 115) u123 123),Z3827⟩,⟨Z555,(R u36 Z1840 36),Z2865,Z3953⟩,⟨Z926,Z2117,(R Z3179 u64 64),Z4040⟩,⟨(R u85 Z1168 85),Z2345,Z3458,Z4167⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1591,(R u115 Z2682 115),Z3873⟩,⟨Z681,(R u37 Z1915 37),(R u57 Z2915 57),Z3980⟩,⟨Z989,Z2192,Z3211,Z4061⟩,⟨(R Z1232 u96 96),Z2387,Z3618,(R Z1232 u96 96)⟩⟩,⟨⟨Z365,(R u37 (R u1 Z1672 1) 37),Z2765,Z3909⟩,⟨Z781,(R u37 Z1971 37),(R u121 Z2944 121),Z4001⟩,⟨(R u85 Z1060 85),Z2226,Z3293,Z4114⟩,⟨Z1378,Z2432,Z3707,Z1378⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
