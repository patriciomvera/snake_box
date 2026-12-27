import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 123710025097375) (lf 3539325) (lf 1161964990027153414)) (node (lf 7449468967) (lf 2056427) (lf 123157516910646) (lf 7449468967)) (node (lf 12819292335) (lf 16980549861) (lf 12819292335) (lf 12819292335)) (node (lf 132506252353743) (lf 3195179) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 10478164998020239958028) (lf 15504023779) (lf 14362001436) (lf 10478164998020239958028)) (node (lf 11879653521) (lf 1957999) (lf 14362001492) (lf 11879653521)) (node (lf 581699) (lf 16980599003) (lf 581699) (lf 581699)) (node (lf 14967038163) (lf 3178821) (lf 14967038163) (lf 14967038163))) (node (node (lf 56628540203047) (lf 131407143297191) (lf 426019) (lf 56628540203047)) (node (lf 1396149973103861810) (lf 1974385) (lf 139652339056726) (lf 1396149973103861810)) (node (lf 1900752) (lf 1720444884832075870) (lf 1900752) (lf 1900752)) (node (lf 14698569883) (lf 3391845) (lf 14698569883) (lf 14698569883))) (node (node (lf 1433773) (lf 7584161833) (lf 139649252048936) (lf 1433773)) (node (lf 33538661785629) (lf 1666398938913718322) (lf 138554572243056) (lf 33538661785629)) (node (lf 15906513101) (lf 17249050849) (lf 15906513101) (lf 15906513101)) (node (lf 69825498701903) (lf 3539315) (lf 69825498701903) (lf 69825498701903)))) (node (node (node (lf 42333143965709) (lf 140202699579551) (lf 3441023) (lf 42333143965709)) (node (lf 12819226791) (lf 62129722662957) (lf 15772074038) (lf 12819226791)) (node (lf 17114325167) (lf 16577781975) (lf 17114325167) (lf 17114325167)) (node (lf 16175079633) (lf 3211569) (lf 16175079633) (lf 16175079633))) (node (node (lf 319523) (lf 13134568226422340206628) (lf 16107044892) (lf 319523)) (node (lf 3691421747) (lf 69826572574799) (lf 876628) (lf 3691421747)) (node (lf 1630279) (lf 2072701) (lf 1630279) (lf 1630279)) (node (lf 6510272597) (lf 3293511) (lf 6510272597) (lf 6510272597))) (node (node (lf 126455515512999) (lf 9076843046387410583718) (lf 11274715176) (lf 126455515512999)) (node (lf 1107989974220161190) (lf 13577312605488242360368) (lf 131956428636256) (lf 1107989974220161190)) (node (lf 1695949) (lf 9445881521099734106334) (lf 1695949) (lf 1695949)) (node (lf 68725718605909) (lf 3359079) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1925307) (lf 16175145191) (lf 14362001460) (lf 1925307)) (node (lf 16980091067) (lf 2007251) (lf 16980091067) (lf 16980091067)) (node (lf 6375989319) (lf 3227907) (lf 6375989319) (lf 6375989319)) (node (lf 69825364451359) (lf 3424633) (lf 69825364451359) (lf 69825364451359)))) (node (node (node (lf 1761439) (lf 141302345474257) (lf 117657408552976) (lf 1761439)) (node (lf 62125695639569) (lf 110016824868412175078228012) (lf 688195) (lf 62125695639569)) (node (lf 17248542897) (lf 25233784888) (lf 17248542897) (lf 17248542897)) (node (lf 5704933395) (lf 3473717) (lf 5704933395) (lf 5704933395))) (node (node (lf 55528357437477) (lf 129757943210210) (lf 100066161770526) (lf 55528357437477)) (node (lf 33538930286643) (lf 132507192058063) (lf 17046683732) (lf 33538930286643)) (node (lf 15503909063) (lf 14020088513050138345532) (lf 15503909063) (lf 15503909063)) (node (lf 1794139) (lf 3342667) (lf 1794139) (lf 1794139))) (node (node (lf 89464347826477860678582308) (lf 62129454243941) (lf 117659019165736) (lf 89464347826477860678582308)) (node (lf 3825639465) (lf 8892402629997261095088) (lf 131956697071716) (lf 3825639465)) (node (lf 1925339) (lf 9445881518900173848766) (lf 1925339) (lf 1925339)) (node (lf 68725718491165) (lf 3342701) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7315365933) (lf 16175145129) (lf 876596) (lf 7315365933)) (node (lf 69823216705591) (lf 2023635) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040730831) (lf 3383707) (lf 16040730831) (lf 16040730831)) (node (lf 105784551419033653416149022) (lf 3539321) (lf 105784551419033653416149022) (lf 105784551419033653416149022)))) (node (node (node (lf 32437673631771) (lf 140752589668560) (lf 426012) (lf 32437673631771)) (node (lf 16174686383) (lf 139104127590573) (lf 1925187) (lf 16174686383)) (node (lf 140750240579760) (lf 8389615675) (lf 140750240579760) (lf 140750240579760)) (node (lf 5704933445) (lf 3408183) (lf 5704933445) (lf 5704933445))) (node (node (lf 1368103) (lf 1892455) (lf 123155906297886) (lf 1368103)) (node (lf 1387139475112869924) (lf 9372026984762366017742) (lf 14362173526) (lf 1387139475112869924)) (node (lf 15570960582) (lf 9445872513900345000124) (lf 15570960582) (lf 15570960582)) (node (lf 14832853203) (lf 3318163) (lf 14832853203) (lf 14832853203))) (node (node (lf 15570641062) (lf 62129454243881) (lf 11275165736) (lf 15570641062)) (node (lf 1548349) (lf 1007715) (lf 139653412798566) (lf 1548349)) (node (lf 7315529805) (lf 17249067249) (lf 7315529805) (lf 7315529805)) (node (lf 123160135155916) (lf 3457393) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 129754989985965) (lf 876643) (lf 17046683700) (lf 129754989985965)) (node (lf 69823216607263) (lf 1859795) (lf 69823216607263) (lf 69823216607263)) (node (lf 62128917192783) (lf 3408169) (lf 62128917192783) (lf 62128917192783)) (node (lf 123710025162959) (lf 3391869) (lf 123710025162959) (lf 123710025162959))))) (node (node (node (node (lf 4764803079) (lf 140202833862815) (lf 3359103) (lf 4764803079)) (node (lf 7449600047) (lf 1941613) (lf 125356540198966) (lf 7449600047)) (node (lf 12819292319) (lf 17114783975) (lf 12819292319) (lf 12819292319)) (node (lf 15101206733) (lf 3244331) (lf 15101206733) (lf 15101206733))) (node (node (lf 18144022470673) (lf 1876069) (lf 15033171996) (lf 18144022470673)) (node (lf 16174686377) (lf 69826572574823) (lf 15033172052) (lf 16174686377)) (node (lf 680003) (lf 16980598971) (lf 680003) (lf 680003)) (node (lf 14430134471) (lf 3227973) (lf 14430134471) (lf 14430134471))) (node (node (lf 127005875314855) (lf 9076870068535266394310) (lf 12214255651) (lf 127005875314855)) (node (lf 1396146674501828646) (lf 62129856946225) (lf 125359358771296) (lf 1396146674501828646)) (node (lf 647245) (lf 1720444884832075838) (lf 647245) (lf 647245)) (node (lf 9224371956933029675162) (lf 3424613) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1925293) (lf 132506789404901) (lf 12214255668) (lf 1925293)) (node (lf 68723570810925) (lf 2023669) (lf 139654083887216) (lf 68723570810925)) (node (lf 15906611405) (lf 17248952545) (lf 15906611405) (lf 15906611405)) (node (lf 53332689936415) (lf 3252619) (lf 53332689936415) (lf 53332689936415)))) (node (node (node (lf 113261375897743) (lf 1843297) (lf 3473791) (lf 113261375897743)) (node (lf 16040452263) (lf 68727060930637) (lf 131953610063926) (lf 16040452263)) (node (lf 17114325151) (lf 16577781943) (lf 17114325151) (lf 17114325151)) (node (lf 15101206673) (lf 3375413) (lf 15101206673) (lf 15101206673))) (node (node (lf 417827) (lf 13134550210374361710628) (lf 17046683676) (lf 417827)) (node (lf 3959857203) (lf 69826572574767) (lf 1925204) (lf 3959857203)) (node (lf 12027664488512300269574) (lf 1711436586065690716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 712789) (lf 3162443) (lf 712789) (lf 712789))) (node (node (lf 126456052433063) (lf 9076870068535266164902) (lf 100066832859176) (lf 126456052433063)) (node (lf 31339772813353) (lf 13577312604388730732592) (lf 138553498501216) (lf 31339772813353)) (node (lf 1925325) (lf 9445881521099734106302) (lf 1925325) (lf 1925325)) (node (lf 68725718605853) (lf 3424615) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 128655344124076) (lf 15638257833) (lf 15033172020) (lf 128655344124076)) (node (lf 16980091053) (lf 2007219) (lf 16980091053) (lf 16980091053)) (node (lf 7449731143) (lf 3293443) (lf 7449731143) (lf 7449731143)) (node (lf 69825364418639) (lf 3449251) (lf 69825364418639) (lf 69825364418639)))) (node (node (node (lf 1761463) (lf 1153045214564942032) (lf 15771762704) (lf 1761463)) (node (lf 11215841098488869093392) (lf 139104396091621) (lf 14362001475) (lf 11215841098488869093392)) (node (lf 12752224432) (lf 2056315) (lf 12752224432) (lf 12752224432)) (node (lf 5839151123) (lf 3506485) (lf 5839151123) (lf 5839151123))) (node (node (lf 55528894308389) (lf 134155989721314) (lf 10603749406) (lf 55528894308389)) (node (lf 31339638579237) (lf 132507191861423) (lf 123159664394326) (lf 31339638579237)) (node (lf 127008023109831) (lf 139104664395965) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376104027) (lf 3424597) (lf 6376104027) (lf 6376104027))) (node (node (lf 89464347826474012186542088) (lf 7047274597) (lf 123156577386536) (lf 89464347826474012186542088)) (node (lf 1531963) (lf 9445818464107209818288) (lf 15772467302) (lf 1531963)) (node (lf 128657491869900) (lf 9408965512754617893054) (lf 128657491869900) (lf 128657491869900)) (node (lf 139103322218715) (lf 3375473) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 12685025453) (lf 1925227) (lf 1925172) (lf 12685025453)) (node (lf 69823216705567) (lf 2056419) (lf 69823216705567) (lf 69823216705567)) (node (lf 14966972615) (lf 3522845) (lf 14966972615) (lf 14966972615)) (node (lf 123710025195735) (lf 3187075) (lf 123710025195735) (lf 123710025195735)))) (node (node (node (lf 50029859676187) (lf 140752589652176) (lf 12214255644) (lf 50029859676187)) (node (lf 11879686313) (lf 139104127393965) (lf 16107044931) (lf 11879686313)) (node (lf 17181425840) (lf 8523833403) (lf 17181425840) (lf 17181425840)) (node (lf 1531274456545771588) (lf 3473719) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 30239724216359) (lf 13208364209916567371846) (lf 126454441230366) (lf 30239724216359)) (node (lf 1387141674136125476) (lf 8855513644349823500462) (lf 15772336214) (lf 1387141674136125476)) (node (lf 1704134) (lf 9445872513899808129212) (lf 1704134) (lf 1704134)) (node (lf 16846135515) (lf 3490145) (lf 16846135515) (lf 16846135515))) (node (node (lf 127555161366694) (lf 7047274537) (lf 15771959336) (lf 127555161366694)) (node (lf 33539064504349) (lf 1007667) (lf 16108052592) (lf 33539064504349)) (node (lf 6241755205) (lf 17249067233) (lf 6241755205) (lf 6241755205)) (node (lf 138553297944780) (lf 3482023) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 3288719399) (lf 1941739) (lf 12214362166) (lf 3288719399)) (node (lf 12819325111) (lf 1859763) (lf 12819325111) (lf 12819325111)) (node (lf 62128917192721) (lf 3457321) (lf 62128917192721) (lf 62128917192721)) (node (lf 140202833862871) (lf 3416479) (lf 140202833862871) (lf 140202833862871))))) (node (node (node (node (lf 4765048839) (lf 140202699612375) (lf 3383707) (lf 4765048839)) (node (lf 11879702695) (lf 68727060930661) (lf 126456051843126) (lf 11879702695)) (node (lf 17114325175) (lf 17114783959) (lf 17114325175) (lf 17114325175)) (node (lf 14027432081) (lf 3309867) (lf 14027432081) (lf 14027432081))) (node (node (lf 53328528793629) (lf 55531981545509) (lf 15435874332) (lf 53328528793629)) (node (lf 8855234388183685070992) (lf 62129856897103) (lf 15301640276) (lf 8855234388183685070992)) (node (lf 811075) (lf 17114816731) (lf 811075) (lf 811075)) (node (lf 16577650887) (lf 3293509) (lf 16577650887) (lf 16577650887))) (node (node (lf 127005875364007) (lf 9076870068535266394278) (lf 688163) (lf 127005875364007)) (node (lf 1396149973103861798) (lf 13577312605488510992464) (lf 126458870415456) (lf 1396149973103861798)) (node (lf 745549) (lf 1720444884831944766) (lf 745549) (lf 745549)) (node (lf 1810525) (lf 3457381) (lf 1810525) (lf 1810525))) (node (node (lf 1532079) (lf 15638257893) (lf 548916) (lf 1532079)) (node (lf 68723570810909) (lf 2056437) (lf 139654889193596) (lf 68723570810909)) (node (lf 5436465223) (lf 3162371) (lf 5436465223) (lf 5436465223)) (node (lf 69825498701855) (lf 3375481) (lf 69825498701855) (lf 69825498701855)))) (node (node (node (lf 13959831694) (lf 6510321745) (lf 3539327) (lf 13959831694)) (node (lf 16040583343) (lf 68727060930605) (lf 138550679928886) (lf 16040583343)) (node (lf 9371806279240076607646) (lf 16577650871) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8855446076609906966672) (lf 3391797) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 811043) (lf 1099008067021611234) (lf 92369580261406) (lf 811043)) (node (lf 3557187603) (lf 69826438291503) (lf 16107044948) (lf 3557187603)) (node (lf 14430101703) (lf 1711436586065690684) (lf 14430101703) (lf 14430101703)) (node (lf 794711) (lf 3244363) (lf 794711) (lf 794711))) (node (node (lf 1384489) (lf 9076870067985174806694) (lf 11274838056) (lf 1384489)) (node (lf 3825655861) (lf 9445818464107210014928) (lf 139653010145376) (lf 3825655861)) (node (lf 1794255) (lf 9445881521099733975230) (lf 1794255) (lf 1794255)) (node (lf 53332555702301) (lf 3178861) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 4094042157) (lf 16175145189) (lf 15301640244) (lf 4094042157)) (node (lf 138551150198956) (lf 2056439) (lf 138551150198956) (lf 138551150198956)) (node (lf 14027448519) (lf 3350935) (lf 14027448519) (lf 14027448519)) (node (lf 69825364418591) (lf 3473785) (lf 69825364418591) (lf 69825364418591)))) (node (node (node (lf 14429905055) (lf 123709958095056) (lf 10603446300) (lf 14429905055)) (node (lf 11879702697) (lf 132507057823949) (lf 15033172035) (lf 11879702697)) (node (lf 140750240579760) (lf 8523849851) (lf 140750240579760) (lf 140750240579760)) (node (lf 6107586579) (lf 3522869) (lf 6107586579) (lf 6107586579))) (node (node (lf 55528894341157) (lf 134156258156770) (lf 10603888670) (lf 55528894341157)) (node (lf 11363464596172608782372) (lf 140203773452495) (lf 125358687682646) (lf 11363464596172608782372)) (node (lf 126458200178887) (lf 9445872513900345131228) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255168603) (lf 3490133) (lf 8255168603) (lf 8255168603))) (node (node (lf 89464347826477860678582280) (lf 57731273498665) (lf 125355600674856) (lf 89464347826477860678582280)) (node (lf 4228358203) (lf 9445818464106941382832) (lf 131956831289446) (lf 4228358203)) (node (lf 5436448837) (lf 17249067261) (lf 5436448837) (lf 5436448837)) (node (lf 139103322218701) (lf 3408241) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 15906250925) (lf 893035) (lf 16107044916) (lf 15906250925)) (node (lf 69823216672815) (lf 2056403) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040845519) (lf 3227941) (lf 16040845519) (lf 16040845519)) (node (lf 140202833862875) (lf 3219847) (lf 140202833862875) (lf 140202833862875)))) (node (node (node (lf 14631026843) (lf 6913040483) (lf 548892) (lf 14631026843)) (node (lf 11879686289) (lf 8855504637150434525356) (lf 16912449603) (lf 11879686289)) (node (lf 17181409456) (lf 8255135803) (lf 17181409456) (lf 17181409456)) (node (lf 1761367) (lf 3522871) (lf 1761367) (lf 1761367))) (node (node (lf 30239321546759) (lf 13208364209916567371814) (lf 15771877406) (lf 30239321546759)) (node (lf 1499191) (lf 9372026984762365821102) (lf 131955757547606) (lf 1499191)) (node (lf 1900742) (lf 9445872510601273245884) (lf 1900742) (lf 1900742)) (node (lf 14832853147) (lf 3514795) (lf 14832853147) (lf 14832853147))) (node (node (lf 15570698409) (lf 7584161893) (lf 131952670539816) (lf 15570698409)) (node (lf 68723570860085) (lf 811091) (lf 16913358972) (lf 68723570860085)) (node (lf 7315497029) (lf 141304224686305) (lf 7315497029) (lf 7315497029)) (node (lf 1826911) (lf 3359091) (lf 1826911) (lf 1826911))) (node (node (lf 4228259887) (lf 1958123) (lf 12214501430) (lf 4228259887)) (node (lf 12819325087) (lf 1728691) (lf 12819325087) (lf 12819325087)) (node (lf 15101206735) (lf 3522857) (lf 15101206735) (lf 15101206735)) (node (lf 123710025162911) (lf 3441021) (lf 123710025162911) (lf 123710025162911))))) (node (node (node (node (lf 24740957921293) (lf 140202699579599) (lf 3408255) (lf 24740957921293)) (node (lf 16040468655) (lf 62129722662989) (lf 12214689846) (lf 16040468655)) (node (lf 12819226783) (lf 17114783927) (lf 12819226783) (lf 12819226783)) (node (lf 132506252353741) (lf 3326251) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 303139) (lf 13134568226422340206660) (lf 1925148) (lf 303139)) (node (lf 1466419) (lf 62129856897071) (lf 15435874388) (lf 1466419)) (node (lf 1459212463857246274) (lf 17114816699) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1108007568553951430) (lf 3227975) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 100067236446375) (lf 8781695141208057757862) (lf 14362001443) (lf 100067236446375)) (node (lf 12819292327) (lf 13577312605488510992432) (lf 15772418144) (lf 12819292327)) (node (lf 12175328519692063703106) (lf 1720444884026638398) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 53332555816989) (lf 3539301) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1925295) (lf 128108608659625) (lf 688180) (lf 1925295)) (node (lf 68723570745373) (lf 2007267) (lf 68723570745373) (lf 68723570745373)) (node (lf 6376005711) (lf 3187075) (lf 6376005711) (lf 6376005711)) (node (lf 69825364451415) (lf 3408249) (lf 69825364451415) (lf 69825364451415)))) (node (node (node (lf 1499295) (lf 12986944728738600452128) (lf 9664364560) (lf 1499295)) (node (lf 1450033) (lf 110016824881924623630434348) (lf 139650191573046) (lf 1450033)) (node (lf 12819341489) (lf 860217) (lf 12819341489) (lf 12819341489)) (node (lf 6107603027) (lf 3424565) (lf 6107603027) (lf 6107603027))) (node (node (lf 29140078370853) (lf 1099008067021611234) (lf 10603626526) (lf 29140078370853)) (node (lf 12550856883) (lf 140203907735783) (lf 16912449620) (lf 12550856883)) (node (lf 15503843527) (lf 1711436586065559612) (lf 15503843527) (lf 15503843527)) (node (lf 794709) (lf 3293515) (lf 794709) (lf 794709))) (node (node (lf 26940786663461) (lf 1908841) (lf 11274977320) (lf 26940786663461)) (node (lf 3825655849) (lf 9445818464107210014896) (lf 15772450916) (lf 3825655849)) (node (lf 1925327) (lf 9445881521099197104318) (lf 1925327) (lf 1925327)) (node (lf 68725718556701) (lf 3309933) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 7315267629) (lf 15638241449) (lf 15435874356) (lf 7315267629)) (node (lf 1564735) (lf 2023651) (lf 1564735) (lf 1564735)) (node (lf 14966989007) (lf 3547567) (lf 14966989007) (lf 14966989007)) (node (lf 69825364353055) (lf 3506553) (lf 69825364353055) (lf 69825364353055)))) (node (node (node (lf 14362787998) (lf 140752589668572) (lf 11274616860) (lf 14362787998)) (node (lf 11879702673) (lf 139104127590605) (lf 15435874371) (lf 11879702673)) (node (lf 17181425852) (lf 8389615707) (lf 17181425852) (lf 17181425852)) (node (lf 14698602707) (lf 3359031) (lf 14698602707) (lf 14698602707))) (node (node (lf 10773348923201055662114) (lf 134156258181349) (lf 117658348077086) (lf 10773348923201055662114)) (node (lf 1387141674337476658) (lf 140203773452463) (lf 126458199326806) (lf 1387141674337476658)) (node (lf 15638077639) (lf 9445872513900345131196) (lf 15638077639) (lf 15638077639)) (node (lf 14967087323) (lf 3211615) (lf 14967087323) (lf 14967087323))) (node (node (lf 11812544678) (lf 7584161895) (lf 126455112319016) (lf 11812544678)) (node (lf 12685107379) (lf 9445818463007429755056) (lf 138553901154406) (lf 12685107379)) (node (lf 6241787981) (lf 141304358904033) (lf 6241787981) (lf 6241787981)) (node (lf 1135030266232520908) (lf 3441009) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 15906349229) (lf 909419) (lf 16912449588) (lf 15906349229)) (node (lf 69823216672799) (lf 2056371) (lf 69823216672799) (lf 69823216672799)) (node (lf 1712209) (lf 3375401) (lf 1712209) (lf 1712209)) (node (lf 123710025195679) (lf 3375485) (lf 123710025195679) (lf 123710025195679)))) (node (node (node (lf 10478164998020239958042) (lf 106993846205060452603936802) (lf 688156) (lf 10478164998020239958042)) (node (lf 16174686381) (lf 9298240007368015970476) (lf 17046683715) (lf 16174686381)) (node (lf 565315) (lf 17114833147) (lf 565315) (lf 565315)) (node (lf 6376054855) (lf 3547567) (lf 6376054855) (lf 6376054855))) (node (node (lf 56628540153895) (lf 13208337187768711561254) (lf 138549069316126) (lf 56628540153895)) (node (lf 11437260579666835947558) (lf 9372022478413690945710) (lf 138552827412566) (lf 11437260579666835947558)) (node (lf 15570960582) (lf 2089087) (lf 15570960582) (lf 15570960582)) (node (lf 14967070875) (lf 3228003) (lf 14967070875) (lf 14967070875))) (node (node (lf 10994736881380318609442) (lf 7047258153) (lf 138549740404776) (lf 10994736881380318609442)) (node (lf 68723570860061) (lf 811059) (lf 17047576702) (lf 68723570860061)) (node (lf 14832771277) (lf 17249050865) (lf 14832771277) (lf 14832771277)) (node (lf 69825498701915) (lf 3391859) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 7449485359) (lf 1925347) (lf 117659958689846) (lf 7449485359)) (node (lf 17114325179) (lf 9224480056518695862450) (lf 17114325179) (lf 17114325179)) (node (lf 16174948559) (lf 3162411) (lf 16174948559) (lf 16174948559)) (node (lf 140202833862863) (lf 3473789) (lf 140202833862863) (lf 140202833862863))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139e25081ad0945 0x139c0d781ab0965 0x13a618a834489cf 0x42403544eb81ee) (w 0xfec1e040ff81fe 0xcea1e0c3d50213 0x69a172c33d05ca 0x30a19dc305040e)) (q (w 0xe5a19ec23f05be 0xfec1fc44ed880a 0x8c4173823687f3 0x8de15183428463) (w 0xb9e17882f50691 0x100a178c0a90181 0x13c61fb84ef880a 0xb1419583f907a9))) (q (q (w 0x11dc149846c87ab 0x41c03544f388ea 0x87411d40fd81fa 0x100c20283e4820f) (w 0xc7c1aa833889eb 0xdc41ee82e089ef 0x13e61ad821687bb 0xb221c7c3eb071d)) (q (w 0x9bc11644fb84ae 0x13f606680b8845b 0xeea27fc1310491 0xfac1d943bb877a) (w 0x140618f83368767 0x1aa281c40507ed 0xe5c05f45058136 0x141e0c4821a872f)))) (q (q (q (w 0xf4a27ec0a909f9 0xee41d74509880a 0x142e02f8147070a 0xe1a286c10b0235) (w 0xf9a1b6c05f06da 0xe321c3c38d07f6 0xef41c9450f87f6 0xfac1f44393876a)) (q (w 0xef620283c8876b 0x100a1c2c38500bd 0xbac19a44038a12 0xe3e1c783fc880b) (w 0xcba284c3eb07f9 0xfec1bc438f871e 0xda21c6c051071a 0x1d402e436987c6))) (q (q (w 0xda41d64511853e 0x2fa1b4c1470002 0x2bc17f45138152 0x145618a832a85ff) (w 0x145e24182850915 0xff228cc32700d5 0xdc41cb43b38766 0x224042811486e3)) (q (w 0xdf61b7837c872f 0xe521cec36f0739 0xe0c02f436f86de 0xe561d681468707) (w 0x8ba1d6c3db07b1 0xd9400043d98532 0xf6c1bd436586ce 0xdee082834a86cf))))) (q (q (q (q (w 0xd2a28cc2810a31 0x2a4061451b863e 0x2dc16d832e8a3b 0x1486142832a8a3f) (w 0x148e14680e30659 0xb3a292c1fd0429 0xd02293c2d502c2 0x6c28545298546)) (q (w 0xfac20440198032 0xf0e28483c28037 0x14ae0cb81f3034d 0xc3408281fb0699) (w 0x14be101834c8a5b 0x9121e4c5030791 0x7b427545038442 0x7540c1821a8a63))) (q (q (w 0x66c1d983308a67 0x6e00d83ca8663 0x8621d9c1fd0431 0x12229ac18103f2) (w 0xcb229bc0c9010a 0xe4c0cd4539850a 0xe4e1ed83c48337 0x1aa1e2c0850235)) (q (w 0x47407d8101013e 0x14241f443db822e 0x142607d806a87d3 0x14ee18381050191) (w 0x12ea296c35b0a59 0x31c023453d8356 0xa8c25340898112 0x6ac25340c7895a)))) (q (q (q (w 0x11fc0d5847c8a7f 0x150e043811a8a83 0x7c01080070031 0x23416940078046) (w 0x45a00cc0990236 0x32200fc0d901de 0x14f21e2c101078a 0x97c26845458026)) (q (w 0x22c06444d184c2 0x152610e823c8a8f 0x8fa2a5c2a3058d 0x14641a5454d843a) (w 0x103c04884ac8a9f 0x154e04781128aa3 0xf2a2aac0fd0235 0x21c28c43cb87d6))) (q (q (w 0xfae0d58466810f 0x3a4035455781a2 0x4c234455981d6 0x3b22abc0d10aae) (w 0x118a030c06100ca 0x1962ab80d1019e 0xbb61a782ed06a1 0xafa1a7c1ed09d1)) (q (w 0x9f415c42bf84fa 0xaee13e82ba8573 0xa7215ec27d0579 0x9ec14f429d84f6) (w 0xa4613a8290853f 0x4aa147c275051d 0x47c093412b8242 0x87e13c821e824f)))))) (q (q (q (q (q (w 0xf6201bc027006d 0x9ec28842798602 0x61b5800086a3 0x17a1b5c37f00bd) (w 0xeac0a3405f8702 0xe061d7814686ff 0x87a0a3c3b1028d 0xf7c170421f877e)) (q (w 0xb861f082e08757 0xdca1d5c3fb0755 0xfcc1b54373873e 0xdfe1f9837e86d7) (w 0xdd202fc3f500bd 0xf8c1d1437587c6 0xe8e1f183a6873f 0xe9210fc3e3043d))) (q (q (w 0xee41d443a58772 0x61dc8000874f 0x87a1c0c3b90701 0x6240a0402d805a) (w 0x3021d4c26d043f 0x14c4066840d073a 0xb321d7c0a901ee 0xce214ac295030e)) (q (w 0xbc214ec29d00ee 0xee607b83b1819a 0x2a41888387016d 0x5742854387819a) (w 0x8a4115827500de 0x11d4151846e877f 0x11d412e846c87b3 0x129412e84ac87bf)))) (q (q (q (w 0xa7614e833487c3 0x21e1768073010d 0x45c04b809d0a11 0x40408d409d823a) (w 0x2742ac809707c7 0x2761d08126812f 0xda60c8818f06d1 0x8f21d0c31f0699)) (q (w 0xfce10e82a3007e 0xa421fac03f0a91 0xe821e7c381079e 0xd54104810b060a) (w 0xfee01f823e8413 0xcea19cc1630671 0xf40614509825a 0x1446151823a807b))) (q (q (w 0x3cc1a24531843a 0x155e1428226868b 0xd0a2adc3150a71 0xa3a03ec07d00fe) (w 0x157613a837f079a 0x157e1848131034d 0x1522147c06f051d 0x49a03fc07f00f6)) (q (w 0xabc16a456182aa 0x159610e82268ac7 0xcb22b3c1310485 0xc6c1a1406d80da) (w 0x15ae25d81528ad3 0x27c04c80ff0a9d 0x5ac11f454f86b2 0xfc10e825507ea))))) (q (q (q (q (w 0x9a415785268adb 0x149e1ac82af0a9e 0x15be1348131027d 0xe02191c323066d) (w 0xdda0efc1e103be 0x26403541e186e2 0x22c0234371813e 0xaea1c0c2490486)) (q (w 0xc541a04571811a 0x16002812a8ae7 0x8622bac205034d 0x806100857782fa) (w 0x15e6151831507a9 0x4d22bdc3ab080d 0x4c228457d82e6 0x334225844f0356))) (q (q (w 0x6ac228457f8892 0x160e0d5844e8b03 0xa4c19a458588a2 0x15641b883e28b0f) (w 0xcc22c4c3db01d2 0x153a16ec2d905ba 0x1172198c303055e 0x114a2a7c45504ba)) (q (w 0xd5428d458b835e 0x16261af85888b1b 0xb2a2c7c1af089d 0xa8c1a3459182f6) (w 0x2360468546868f 0xb122a3c21d0aad 0xa8c29484038806 0x164e0c482d68aaf)))) (q (q (q (w 0x8a200dc01b0685 0x8622cac21d04a2 0xc5424e45978312 0x85c1ad8361093e) (w 0x166e27683e48b33 0x125a2cec1af0921 0xf9418882570abe 0x119405480cd07ba)) (q (w 0x49409181ab0926 0x16641b1849b0922 0x7042ce8495042e 0x6f623d81bd037e) (w 0x90a0dfc1890425 0x70618182b5025e 0x125e0fc817d0429 0x159a00ec0110039))) (q (q (w 0x7ec10c455f8612 0x6ac00e84928b33 0x124200ec1bd0922 0xcda0dec4930356) (w 0xa64180831f01d6 0x48c0cd80b68533 0xf04162411f823e 0x774109419b844e)) (q (w 0x15c41a6422782ee 0x39405b43c18692 0x161e18085868ae3 0x15c22cfc361042d) (w 0x86a2d0c0a9019a 0xc8a2d1c18906c6 0x12640a943238526 0x169e1f283108b4b))))))) (q (q (q (q (q (q (w 0x1692119c2210465 0x70a2d4c1f303f2 0xbb22d5c1f5064a 0x47a2d6c16f02e2) (w 0x47e24e841d01ca 0x47a20ec1c503aa 0x334248811f838a 0xd8410c45af8152)) (q (w 0x16bc0e985a503f2 0x12440d58493083a 0x169220ec0cd0152 0x47c0af81d302fa) (w 0x334054841d0922 0xc542bd84ea823f 0x30220ec1250246 0xeac219839901ee))) (q (q (w 0x70c24f83130022 0x49409181970b56 0x47c06680a9003a 0x6ac249847b08ca) (w 0x125c2d2401d8922 0x11ec232811f003a 0x16a424881ab0926 0x7624881ab0926)) (q (w 0x107424e83610435 0x2a40ee81fd0866 0x6ac24981fb093e 0x47c248801d0306) (w 0x60c10a847b08ca 0x11ec232811f003a 0x742ce8494803b 0x47e06c8386803b)))) (q (q (q (w 0x48e0de80130039 0x48609281210a21 0x14120dec4ab02a5 0xc2c06441c3812a) (w 0x107618182428627 0x54a17fc30b05fd 0x65c2ba443389b6 0xf401b447b860a)) (q (w 0xe141c1800106ea 0xf60c482d0806f 0xc42022c0450a05 0x8842b342d18b36) (w 0x1256067831086eb 0x110a24bc2610621 0xd8c08d449d8186 0x11160d58444893f))) (q (q (w 0x112281c16f0435 0x4c24e40458616 0x1416098813c893b 0x111c01580290939) (w 0x61c10d4029888a 0x61e12b83108057 0x11162228013088d 0x13f41c584ed0051)) (q (w 0x111422180cd004e 0x49401640278882 0xb61aa82988053 0x1522092c2530a99) (w 0xc04191429984a6 0xfce12c83f28647 0xf3a220c2510a61 0xc0c29343cf84ea))))) (q (q (q (q (w 0x25e1b080968887 0x91e12382ef0495 0x110a125c25507e9 0xe7406143f58296) (w 0x142221c03f0152 0x95403f808303c2 0x2e203fc24b007e 0xcc05483790a1e)) (q (w 0xc5c0c882e08107 0xb0c1478001024e 0x8ac11483bf02ba 0x1440018443078e) (w 0xe941e6808300a6 0x2f400e838506d6 0xfc12a823f0ada 0xcc054807f043a))) (q (q (w 0x6013824b04ee 0x1fe18e819505c1 0xc64093836905c1 0x5741ca855d073e) (w 0x63c04e4083804e 0xc7403f82e106ca 0xb0c03780010106 0xf1c115822902ba)) (q (w 0x15b405e801d0886 0xc028824b04ee 0xfc12a823f00a6 0x54a029c027043a) (w 0x104c0a9407f899e 0x49e28182168107 0x20603d80810591 0xc420aec10b0a5d)))) (q (q (q (w 0x646275818f89ea 0x65618481310a55 0x9c0f381eb0a15 0x1e013800683c3) (w 0xdb20f3c0270709 0x9c1c141eb804e 0x17e013805e8457 0xda11fc0270a15)) (q (w 0x9941ba4027804e 0x9de2638152806f 0x1012147c0330171 0x59c16242c385ee) (w 0xf9427782a90682 0x147a170c3ed075a 0xc761fc850f039e 0xd9626d80a308b5))) (q (q (w 0xc2413580890499 0x6ac2b5855f0262 0x5440a7814b04fa 0x624166436984fe) (w 0xcda1b5c27b04fa 0xdb613d82810602 0x12aa1bac1af04ed 0xd3c21e436986d2)) (q (w 0xe0e184853c869f 0x3021c2c1ab0955 0xe1425d42d185a2 0xb421cfc013072b) (w 0x3bc02c824f019a 0x11cc05480670096 0xb461b4839f0912 0x109c1b6857109b9)))))) (q (q (q (q (q (w 0x93c0288033099e 0xe64287803f011e 0x32c060839b06ce 0x8c4267436d8152) (w 0xdb412d80510066 0xfc060839b06ce 0x2a4168845b0196 0x9ec047839f0912)) (q (w 0x134c087811101de 0x2e2088c47306d2 0x2a4065803f071a 0xda601f851285a3) (w 0xd9612b825b06c9 0xdd211bc315046d 0x53c0a5826d06d6 0x324244436b82a2))) (q (q (w 0xe3601c803f06db 0x12ac1b5836306e9 0xdae0a8814f0296 0x10f424480f7046d) (w 0xd6c008853709be 0x6bc0d584c70ad6 0x137418883e509de 0xb8c17583010956)) (q (w 0x4440a8814f0296 0x116c26d82590472 0x8d21bac4cf06d6 0x133c1ba827f04f6) (w 0x8d40688472846b 0x6bc255423588b6 0xe6e182853c86eb 0x8f21dfc27d0b1a)))) (q (q (q (w 0x2dc05382df071a 0x12241b783bd061a 0xe1c1f883e50ad6 0x137c15183110356) (w 0x53c0a58473077e 0x364032825902a2 0xe361cd834a814f 0x714197831509be)) (q (w 0x364255827d0502 0xe321cdc4dd022e 0xd021c6c27d0502 0xa8c18a82c9044e) (w 0xeb41cd838d09be 0xf941f683f909de 0x29c26e849707ce 0xdd42638065022e))) (q (q (w 0x44404784ab04b2 0x116c267836b09b6 0xa3411f40a7846a 0xd6c1ba8276844f) (w 0x33c01f8054846b 0x11cc01982d080ab 0x95404780130912 0x5442b580a708b6)) (q (w 0x2053c14b029e 0xda405a80f100e2 0xef4276850f0152 0xde4084822906ee) (w 0x612a821d0066 0x29a024c0490191 0x47c24440a7870a 0x16341718307066e))))) (q (q (q (q (w 0x4441b2827b06aa 0x12aa08fc28104fa 0x131c1ad8259871a 0xfb41d682cb02f6) (w 0x47c26e82850622 0x53c0508083011e 0x28c26d814b02a2 0x47e0888365014e)) (q (w 0x122418382350695 0x5440a7811f019a 0xa0413e81110296 0x9bc0a0411f88e6) (w 0x9641ad818d099e 0x28c0a5814f0142 0x47e08f8111014e 0x131c08b83330435))) (q (q (w 0xdb20c6c17702f6 0x15241888039019a 0xf4c1eb83bd076a 0x11cc03f818d09f6) (w 0x52c17182eb0602 0x122203fc151029e 0x11cc25583870a8a 0x23c03f833701b2)) (q (w 0x20c088827b0502 0x52c0a8814f0142 0x136c1b284dd0546 0x47c26f80a70146) (w 0x1224066847280ff 0x6361888111873e 0x5ec27d83d7076a 0xd9403f836104ee)))) (q (q (q (w 0x53c0508083011e 0x137c151814b02a2 0x29c05184db023e 0x442b5407f89ba) (w 0xa2c146843d03c2 0x152c07b80f101ea 0x13bc1d685290686 0x12240c683e507da)) (q (w 0x1264139808f073e 0xa8c0a58151029e 0x28c26d807f062a 0x95c08f84df014e) (w 0x1fe05380a309b6 0x20e13582690149 0x1632050c1930755 0x1942bf40a78606))) (q (q (w 0x134c0988394823f 0x62c09d414b80fe 0x6bc2638083029f 0x52c25583830486) (w 0x9f4031807f09a6 0xcaa03fc27f00ce 0xcb2041c3170392 0xa1c11f414b862a)) (q (w 0xc1c1bd41518512 0x2da0c5c27d0502 0x374196418d81b2 0xc5429441938632) (w 0x62e1ad818a8393 0xb120f0c18f09d1 0xfe4145832b02ae 0x55e1f683ad07ce)))))))) (q (q (q (q (q (q (q (w 0x40e0778103069d 0x11ca11ac0130975 0x440864243870e 0x12ec12180d90232) (w 0x12ac1cf84890356 0x1fc034806706c2 0x3b40894067867e 0x1fc03480630206)) (q (w 0x137418883e509de 0x1222031c23500ce 0x109a031c0630486 0x19c26e806301ca) (w 0x18e08884c708e6 0x19e06680ef05e1 0x19c1cc850f016d 0x2a408e811b01b2))) (q (q (w 0x62c1ad8489019a 0x137c263807f08e6 0xf426d406380c6 0x1fc13d827d04c2) (w 0xf6031824f098e 0x18c127807f00b9 0x8f201ec03d08b6 0x6bc01e406385b2)) (q (w 0x62409c403d8956 0x9b416b406784d2 0x5ac16240698526 0xc6c1a2407f82ca) (w 0xabc110841c8207 0x4141a6410d84c6 0xf407f4111860e 0x1ae01e806a81ff)))) (q (q (q (w 0xf6a07ec03d01f9 0xf42aa4113807a 0x59601e85588273 0xdc20a9c03d02a5) (w 0xf4198416b807a 0x8d601e85888317 0x70a04bc03d012d 0xd64264403d807a)) (q (w 0x9c410f41c386b6 0x45c07d803c8487 0xf41f14259823a 0x96612c80e902ca) (w 0x8ca114c21d0451 0x3ec035426784ce 0x47404d80fc84e7 0xf409c40fd822e))) (q (q (w 0xd8407e80eb01d2 0x476080827281fb 0x4ea09cc2ab058d 0xacc16942738306) (w 0x9f61ae858684f7 0x8f209cc07d0271 0x89a13fc2a70082 0x7540a942278516)) (q (w 0x5b409a428183a6 0x8c2143c13d0282 0x6c2a4428984de 0x164042804a8037) (w 0xf140b2404b80ba 0xe2c1de80528517 0x2a401980010172 0xb407f40018196))))) (q (q (q (q (w 0xe8205cc34d005b 0x5d618f834b02ea 0x122146c1d302a5 0x91a064c0c9072e) (w 0xac416a42478562 0x45c13c811c854f 0x4742a1804484f3 0x88413c80eb02ca)) (q (w 0x9e6268854e808b 0x16a158c0af0625 0xbcc117403d807a 0x29e15b80a680b7) (w 0x8be264825d0985 0xace23a82610891 0xb1e22b826109a9 0x1e0108009000d))) (q (q (w 0x59407580ff014d 0x860c480688013 0x91a034c32302d5 0x5fc15340a7825e) (w 0x8a612a822882ff 0x146a123c5330519 0x2d212ac1750576 0xc2401b402f805e)) (q (w 0x29e13480a6806f 0x8205ac35b02b9 0x95c2a5402186ba 0x15612d805482bb) (w 0x542113c275044d 0xcc029415184ea 0xa36065836880a7 0x14a153c0e50639)))) (q (q (q (w 0x14e1de83670196 0x54a0c6c50f0319 0x1402168c18302fa 0x21402342d58672) (w 0x21613480a702fe 0x1172053c1ff0aed 0x85a0bfc25704b6 0x11ba16cc1d303ee)) (q (w 0x10ca178c47504ae 0x2427b42f383ea 0x74c0ea81bc8627 0xc660c18140862f) (w 0x38606d80e103cd 0x144a055c0ab016d 0x15fa01dc0f50076 0x5ac13d431b8196))) (q (q (w 0x84a074c0e902ca 0x13c14c421382fa 0x16c2c3404f8452 0xa8c027405b8526) (w 0xef41f3810902ba 0x13e1f683ad07ca 0xf601e80fb0561 0xbca07dc1210935)) (q (w 0xfa4188412183fe 0xa4e17481a684f7 0x6a0f1c1e3041d 0x91200dc0f50082) (w 0x74c2cf4041808e 0x12f413e84b4841f 0xa660f9820e84fb 0xac623381ab08d1)))))) (q (q (q (q (q (w 0x9f2088c1f50221 0x11213ec26104be 0x54425b84b504ca 0xb2c15582a90546) (w 0x10dc0bb81030592 0x85c16c821b03ba 0x130424981d30362 0x12f404883210222)) (q (w 0xd8412c8451046a 0xeb414c80970822 0xc441f283ed09de 0x47c19081d304fa) (w 0xa641b0825908a2 0xb0c185828a808b 0xb2414180c705ca 0xeb410d81770596))) (q (q (w 0x9842a8831107da 0x113c11a84ad012e 0x6ac2588259023e 0xc8408881d3008a) (w 0x7e4109404586c2 0x25e0fc85768123 0x5f410c81730275 0x14cc0d5856b02a3)) (q (w 0x5cc0a881bc82e7 0xd8402285330026 0x114412f84b4808b 0x15ac0d581bc82a3) (w 0x69c17c824c82e7 0xb8c14941b18612 0x14cc04b8152837b 0xba109c3610532)))) (q (q (q (w 0x7dc107402f81c6 0x7ac1e8829081c7 0x936057816a846b 0x128a12cc0490236) (w 0x8140a9427d8356 0xe8c115428b840e 0x1bc028412b8256 0xfc41be80310452)) (q (w 0xd0a018c3e70212 0x165a028c315031e 0xd6c2cc418f86c6 0x3c607885688453) (w 0x1611e80050475 0x2a41c580530721 0x39c09c823e80a7 0x14e40e881cb01be))) (q (q (w 0xa1418a851505c2 0xf9427783e707f2 0x147206fc3ed075a 0xb6c29c40e7807e) (w 0xe4c1b783ff0176 0x4e61428595078e 0x12c2033c13100cd 0x60c1a841d1835e)) (q (w 0x158a11dc2890282 0x4b40a9423d86ae 0x5bc0af81528523 0xac0a9416f836e) (w 0xa4e0fc81f30057 0xaa016c02d02e9 0xae14c85350502 0x13a0bac293042d))))) (q (q (q (q (w 0x44234404f850a 0x1b40ae4293885e 0x7a40f78227047e 0x72414980f901e6) (w 0x55c1fc84ef075a 0x1441f383e507da 0x11c42328315092e 0x112412d811f07d6)) (q (w 0x1b623a83d908de 0x11a4036821308ed 0x26415f406d87d6 0x6242c98293859a) (w 0x14d40e2832b0506 0xc441f383f902ea 0x96c08f833f062a 0x11a403683630892))) (q (q (w 0xb5a14cc46f07d6 0xa040c080e900d2 0x11dc279830100b6 0x1b416083630532) (w 0x18415f405b8446 0xa0c16b82cf0302 0xc5419f80d9065a 0x11dc18883e707f2)) (q (w 0x7840ee859680db 0x96c1b1811901de 0x84c23b836300da 0x96c08f83eb08d2) (w 0x122036c46f0892 0x2be186811d015e 0x49415680030255 0x92c2b680550062)))) (q (q (q (w 0x34c0578463007e 0x23c04c809f02d6 0xf941be83bd00da 0x11a4238831107e2) (w 0x112412d811f07d6 0xe02d846d08de 0x11dc1f9804508c5 0xc441f2804f077a)) (q (w 0x16c236800308ea 0x11bc224811f04b6 0xc612885648007 0x4a4098844108dd) (w 0x1562d68218809f 0xb5a02dc24d0229 0x594034406d8526 0x13ac21740698132))) (q (q (w 0x2be0d78466813f 0x3a60be80d388d6 0x34a08ac2130561 0x11aa074c0e90502) (w 0x8ec1ef4125835e 0x93c07481890566 0x6540a9412b81a6 0xa24236416582fa)) (q (w 0x75c0dc81a682d7 0x11a418481650262 0x57c0b784670356 0x8b408f418181d2) (w 0xa0c142805108da 0xbbc2bc83d901ee 0x6f40d38479085e 0x11d4237847b0022))))))) (q (q (q (q (q (q (w 0xa0ebc01308c6 0x15e4141828502d6 0x11bc0d283c108f2 0x6e40eb813708ea) (w 0x165c0be81530376 0x84423381ab08d2 0x7140bb80af08d6 0x3a423b815f02de)) (q (w 0xcea001c1810256 0x5c40b680af85ce 0x93c28282b081d3 0x1a61af80688257) (w 0x5ae150803707b1 0x2e2016c3050059 0x49205cc355060a 0x4962338115822a))) (q (q (w 0x922016c3550059 0x4c411082650116 0x5b615c82bd0612 0x5be21780110561) (w 0x85a0c0c0130561 0xd6c0d2c2190006 0x7e40a941b983f6 0xc941e041bb83e6)) (q (w 0x39412b838683e7 0xc442cd80c48423 0x5fc16340c581ee 0x83e0fa820e82ff) (w 0x3a2088c3250221 0x32c01d40e9840e 0x8b613a82348077 0x2ba0b2c18302c9)))) (q (q (q (w 0x97406f40af840e 0x1e011800681bf 0x8e0c781b70a0d 0x62c11e423586c6) (w 0x12d40d584a48317 0x92618a8520847b 0xc24110826509fd 0x30400f80b68497)) (q (w 0xef419e401f8152 0x2de1f883e5073a 0xf2126c2690269 0x45423b403d8086) (w 0xdfc04e411588ce 0xe940418560813b 0x20e0aa81e7047e 0x442024c08d0091))) (q (q (w 0x146417f408d86b6 0x90c08f415580d6 0x11a40fd81a484eb 0x34c1ab84670356) (w 0xac41ae802a8503 0x19c036402b81a6 0x1b60f0824f00cf 0xc0b1842f01ee)) (q (w 0x5d429a81bb03fa 0x118c23381ab08d2 0xd8c0d281dd0302 0xa0423c802b08ee) (w 0xe069827501a6 0x11b412483c9009d 0x11d40a0813b04de 0x10640e7811f0006))))) (q (q (q (q (w 0x119c069821308ee 0x65c0eb402b8562 0x12c0dd8153026e 0x5dc0b2818302fa) (w 0x10640e7830f0056 0xac4109846708ee 0x604069811f0006 0x11e40dc82b08057)) (q (w 0xae069802b0097 0x7ca025c04b01a5 0xe4062404f829a 0x118c00881b1085e) (w 0xa84025802b0302 0xc0b583de818b 0x13bc04f41378096 0x3141f281dd03fa))) (q (q (w 0x60423181370622 0x454025802b01a6 0x3dc0b7409f8562 0xac09580c580a2) (w 0x118c04f81150096 0xbc4062409f8302 0x604231809f07b2 0x12c08a80030056)) (q (w 0x27c09882b0813f 0x4940628476813f 0xf64015818108c6 0xc04f82f10096) (w 0x114408f84968007 0x8603480208057 0x12e10780a702e5 0x98c02040698a66)))) (q (q (q (w 0x10618182af0442 0x27e0c482690315 0x29e0e981d50ad5 0x3160fa81ff0ad5) (w 0x34e25f81ab095d 0x45609085770865 0xa3a08fc205009d 0xe1a029c0a900a6)) (q (w 0x6ac256412181ca 0x4ae0d784ac824b 0x70c0c1811f0865 0x4de2648229060a) (w 0x168407281cf071d 0x10a418a84ad02cb 0x138409b816b89c6 0x13241098131025a))) (q (q (w 0x4de09284bc825b 0x5ac270412d825a 0x6ac25e821308f6 0x594214416b895a) (w 0x5be27084e3062a 0x70c11481830229 0x6ac25e821302de 0x12b4264812d02d6)) (q (w 0x28208ac0030256 0x9bc11d40a1815a 0xf6135803c815b 0x4542458013026d) (w 0x28c138805c822b 0x16e02d80c88257 0x242064c27b0295 0xafc0a4814d03b6)))))) (q (q (q (q (q (w 0x44e1b181128123 0x43c03b809105a5 0xd8c022811d0202 0x26412c40778312) (w 0xc341b18077093e 0xbb417b80488123 0xc3408281fb0a5a 0xc34048805a8093)) (q (w 0x4ac0c4856f0092 0x1dc089405b86c6 0x4ac1b1804900b6 0x322024c1890ade) (w 0x934139405b81ca 0x1260248149043e 0x1de10c81b70435 0xd8c11a81db0435))) (q (q (w 0x12c2048c0450312 0x32626080998356 0x12608a80490121 0x24621081ab083d) (w 0x8fa080c53f096d 0x12ca079c0f301f2 0x4cc057410f84fa 0x89416e40af856a)) (q (w 0xfdc1b783dd0176 0x73c072832f0802 0x44e1e182488177 0xc6c054836f051d) (w 0x4ae1428590823b 0x156a096c2a9044d 0x20a099c1c909e2 0x155c018819300fe)))) (q (q (q (w 0x7414284410036 0xf2c08482a3017a 0x148c20583ad0812 0x72420383f9062a) (w 0x4a409d401b84a2 0xc603a8230803b 0x151a027c305009d 0xe741d8407584a2)) (q (w 0x20e009844a80ff 0x11842c7822908a5 0x65408f41098b0a 0xd6c0af80e902a6) (w 0x114418281090582 0x11842c784530356 0x6ac22881fb042e 0x11842c7845306b6))) (q (q (w 0x8a42c24109889e 0x42422e818908c2 0x1b2084c58f08a6 0x7740a9845f02c6) (w 0x86403b821b048e 0x10b407b833f0afe 0x16141b181890766 0xb04024844b0212)) (q (w 0x1b61b185850a6a 0x5ae22781378b16 0xdc0b68171027d 0x9e40bf813f8262) (w 0x4240b5833f049e 0xaac03e82c882db 0x474010823c82df 0x67400181ad021e))))) (q (q (q (q (w 0xc4208ec1ab089e 0x139c01084a504be 0x113c067811d07e2 0xa08ec1ab033a) (w 0xd6c0744171819a 0x90413940e98452 0x35c1a5853b0576 0x1cc03080ed0a32)) (q (w 0x414183811b022e 0x50206bc35b0a66 0x35c23f8387049e 0x60c069809101ca) (w 0xc0ff80c50a66 0x8ec25a40c586b6 0x93c130825d08a2 0x444072847f070e))) (q (q (w 0x29c0ed809101a6 0x13e410c817d0306 0xc25e835b018a 0x3e40038410818b) (w 0x14a411b814f03de 0xf421b84b7026a 0x13bc1da802b001e 0x10041fb83fd06e6)) (q (w 0x3940b2832f08fe 0xc5424984b9039e 0x12fc1b0801e800f 0xfc4072839d06de) (w 0x7e0668311070e 0x114425a80fd0159 0x5c00f826104ba 0x15f200fc4bd017a)))) (q (q (q (w 0x76c09d8215025e 0x1c0a4814d02fa 0x7c23f804501a6 0xc06280c90122) (w 0x12da003c4a1097a 0x8f404280c90002 0x14cc01080a70096 0x90c03683630a0e)) (q (w 0x7e160804908fe 0x5440648041096d 0xe1c18a801904b6 0x76c072816502c6) (w 0x624048801f01a6 0x1b41b180230a0e 0xb04024847f0486 0x1e00184a1000e))) (q (q (w 0x660f781e901e5 0x7740bb8403068d 0x7e15182170436 0x7fc082835b00a9) (w 0xa8c0cf81068043 0x6ac21b40238266 0x654027402b886a 0x7ec10c859705a2)) (q (w 0x106098813a807b 0x13e0af816105c9 0x9ac0d8808906a5 0xbe417a81c1056a) (w 0x1560988309034e 0x122c246811300e9 0xa42036c48f0906 0x11f203ac1d303aa))))))))) (q (q (q (q (q (q (q (w 0x6e254801b001e 0x77400d836101a5 0xb4410d82150a4a 0x802042c5a3095a) (w 0x6c257808986c2 0x7dc2cf40a7895a 0x12bc0538317010a 0xc5a00dc4ad0036)) (q (w 0x6c0ee859f0112 0x740834085894a 0xf541fb8177077a 0x94411c80c70492) (w 0x762568285062a 0xef408381690139 0xb140cd83d302b6 0x7140d9821502ee))) (q (q (w 0x2142578285003a 0x874128801b03ba 0x12b424884a9094a 0xfea00dc239018e) (w 0xe741de80bf05be 0x47200ec3f107ca 0x99c22740858486 0x12b41f082610602)) (q (w 0x54a044c4a7010a 0xee421a80e30402 0xc18883f1073a 0x5c4299804b0962) (w 0x12e1b084a10112 0xa044c20b09cd 0xd2204ec3f10886 0x29e1828325040a)))) (q (q (q (w 0x2b605480cd0185 0x11f2028c25700a1 0x12bc25180bf808a 0x10fc00880d28187) (w 0x31e1098006818b 0x12cc21c80150901 0x30c06281ab018e 0x7200ac0f901ea)) (q (w 0x76c093401d807e 0x13e2061c149029a 0x3160fd822902be 0x117a063c00709cd) (w 0xed40c340d38426 0x35e2bf81c90812 0x114422782130b15 0x35c0d5845f01c7))) (q (q (w 0x4dc22e40d7889e 0x35e084844f01ae 0xe02069c31501a5 0x161418481310026) (w 0x4f2076c2650442 0x115a079c13104ca 0x18a06bc0d701da 0xef4151816f0102)) (q (w 0xfb41d683e509de 0x113c0e784168103 0x3d607a808281db 0x14940bb85530591) (w 0x15fc18883ed075a 0x3e6216845301de 0x3e40f481ef028d 0x3d40f381eb03be))))) (q (q (q (q (w 0xa8c0ab823701aa 0xf94277844d08b2 0xc54197807101b2 0xc441f383f90a2a) (w 0x5ac22e40718afe 0x35c076807101ab 0x18a038c0f308ae 0x7c2031c07d00f6)) (q (w 0x8b41db8145035e 0x3c4041407b80be 0x114a03ec3e509de 0x24c0bb817b0a4a) (w 0x1ec1c4815d058a 0xfb41d6807d00be 0x113c18882a3085a 0x17e22c819d0afe))) (q (q (w 0x59c162807d0459 0xfb41d6805f0286 0x17e151857f0622 0x6bc22985250859) (w 0x1bc27d807b82ee 0xc441f683ad0546 0xb12037c57f089e 0xfb41d6806f00f6)) (q (w 0xa8c2bf844f0622 0x6d400a834280df 0x5740ac83cf035e 0x17c040806302ce) (w 0xef422682a300de 0xfb41d683e509de 0x562bf844f0622 0x35202fc35d037d)))) (q (q (q (w 0x115c06b8223002a 0x112a00ac07101e6 0x34c022834301ee 0x114c02f845d0546) (w 0x1c422f801503ca 0x15fc18883e509de 0x3cc22b80d703ba 0x113c2c0810902da)) (q (w 0x54c0be813a802b 0x540ea81d300ea 0x160c228858f08a6 0xc4415383e6802b) (w 0x105c0b6805f8006 0x160c228844f0afe 0x9e400ac01508be 0x117c2c180e280c7))) (q (q (w 0x18c2bf831101be 0x1164226801508aa 0x105c0b5845d0212 0x18e0d58006802b) (w 0x1a6109836100d1 0x1a4037c2130191 0x12c12b801e80d3 0xac14180f706c2)) (q (w 0xb4419082d9066a 0xd84283821b022a 0x103200fc06300d2 0x454001834700fe) (w 0xac0ee80f7010a 0xc5c0be82010432 0xd84250804b003e 0xee200fc06300d2)))))) (q (q (q (q (q (w 0xac038c3f1073a 0x214129801b0622 0x1284025823d02e2 0x18c00f83010006) (w 0xcba00fc21300d2 0x12e0e2802b81ca 0x1a60a4814d03b1 0x11600f804508fd)) (q (w 0x10aa02ec05d0029 0x1d620a841b0322 0x103c2a8812b0949 0x16602c801480f7) (w 0x125203ec1210995 0xc7c16a407f87ce 0x20e13880148103 0x152042c305023d))) (q (q (w 0xc7c05c4055840e 0x14e06580528127 0x110a05cc2ab0259 0x99411940d38196) (w 0x26e04d801481ab 0x5204ac0950029 0x9bc00a40a38146 0x366135801481af)) (q (w 0x52021c0430029 0x134023401580ae 0x13602680a4808f 0x14ea02bc17903c5) (w 0xa8c02840a58086 0x2ae06e80aa80a3 0x1312038c0710621 0x93c12b822f027e)))) (q (q (q (w 0xee424040dd8582 0x3342d340df8026 0x4c06f848109da 0x38e19f84c901ba) (w 0x38e07182690a09 0x33c01f80b70621 0x4c262848104b6 0x2de23d81290262)) (q (w 0x130a00ec01d0621 0x98412f84c9021a 0x17e067805e81db 0x17c078c0130901) (w 0x102076c13101da 0x132c1aa8009009e 0x2dc02a827701da 0x13e251842309ce))) (q (q (w 0xc0403f818d0101 0x2a4067825b06aa 0x1fc02f84ca80ff 0xc02984c304b6) (w 0xe6428785a080bf 0x9dc01680ad0996 0xc02984c300be 0x3c4262803f016e)) (q (w 0x13c251842309ce 0x13e0478014807f 0x14e051808300b9 0x364282405f807e) (w 0x23e273803f00ff 0x132a056c1a30279 0xd5403e40b78422 0x4c0d084810782))))) (q (q (q (q (w 0x131412b83050006 0x1f621182f50992 0x120405b83550539 0x1f40a480690026) (w 0xbd417480ad01ae 0x131426480030846 0x3941c380f080d3 0xc21182570996)) (q (w 0x254045801480fb 0xc1407f82550b1a 0x23c262807d06aa 0xfc273805f0992) (w 0x3ac14d80788117 0x21413b808b0136 0x1a4284807d06aa 0x23c26284e7007e))) (q (q (w 0x4e201fc05f0992 0x10e202fc0b30162 0xc07180698022 0x1a203cc03f099a) (w 0x133400180cd00e2 0x3c401f84c901ba 0x22e06f843880fb 0x20c13680010985)) (q (w 0x120403e803f099a 0x1e426280030026 0x23e051805c8003 0x1f4047825b0039) (w 0xc0098481019a 0x4f40948079098a 0x3dc03440018002 0x133400984810002)))) (q (q (q (w 0x10c02c4001807e 0x4273401d81b2 0x55404d80148003 0x10c17582fb05fa) (w 0x3641224015814a 0x29402182b705f6 0x2fa00ac303002a 0x3140a9401f803e)) (q (w 0x26c0354043810a 0xbb408c8327056e 0x3a40214059869a 0x10fc07b828c8087) (w 0x1a627284d7091a 0x1dc10d816302a5 0x84420f406b812e 0x6bc01f4077895e))) (q (q (w 0x6ac0218006807f 0x8c203cc03f06b6 0xb40428153052e 0x11f406b807706aa) (w 0x139c08a8079094e 0x4c0d684a0805b 0xa1a03ec0790946 0xb4042c0d70026)) (q (w 0x2562d0841e805b 0xfc41b7801f095e 0x129c12b80cd0622 0xb404bc11500f2) (w 0xb4042847c805b 0x36c1c3402d80f2 0xe40274085847e 0x214152854909f6))))))) (q (q (q (q (q (q (w 0xeb40e681c7041a 0xdbc27e803507da 0x8741f283bd04fe 0x33412b831107e2) (w 0x304077858c806b 0x161d380050542 0x15c00280e1070d 0x82421a8025006a)) (q (w 0xfbc1dd819d060a 0xef4254827f0922 0xe74054821d07ca 0x45412b831107e2) (w 0xb425280cd094e 0x107c03b84e700f2 0x1e425184a7022a 0x1403e847c800b))) (q (q (w 0x9604b800580f2 0x10c09d80c30269 0x11f404682d106b6 0x1e4002801f004a) (w 0x87a002c0530006 0x8140ec40258106 0xc0404983130102 0x54a004c3550012)) (q (w 0x1fc002402d814e 0x16201cc4e7006b 0x42c05a850d010e 0x10e1ad83030406) (w 0x5a00ac0150009 0x1400a80350086 0x110c1f840158072 0xd61ad803c802f)))) (q (q (q (w 0x18c01f4039807e 0x4c23e40398072 0x39c253403d8072 0xc441f8839d0012) (w 0x5406784ad04c2 0x2601e80390006 0xc441f8836f09f9 0x24252403f819e)) (q (w 0x984001803f0066 0xe400a803d095a 0x54c0c2807a8013 0x1540de847b01aa) (w 0x39c25380410262 0x11a019c4af095a 0xde01b824b056e 0xdc03d81850081))) (q (q (w 0xcc14580d3094e 0xeb41ce84a3017a 0xfc4257800307da 0x12b413080090622) (w 0xf400a80cf0072 0x7c2574009806a 0x139a01ac0390067 0xd601a80098012)) (q (w 0x134006800f0015 0x46c08b807300c2 0x234082802105a2 0xd423e832906b6) (w 0x25401c80150012 0x12b424b83f106de 0xc00a803500ca 0x2a401740098072))))) (q (q (q (q (w 0x54032809c8017 0x36032825b0622 0x54273801308fa 0xfd401640218072) (w 0x8425382af015e 0x2401c835909ce 0x3600680148043 0x129c006804908f9)) (q (w 0x8401c80090582 0x260048021013e 0xa7a006c0d700b9 0x35c00682310062) (w 0x2a4065828e801b 0x35c18c800c802b 0x8602284be801b 0x1362016c009091d))) (q (q (w 0x24272402f8012 0xd600484cc8063 0x12ca01bc2a10529 0xcc25140218042) (w 0x2403784cc8073 0x6ac01940318062 0x10aa01ec10f0042 0x24258403f8012)) (q (w 0xa1412e805a8087 0x3ec00c8528808b 0xfe41de84ef0a46 0xc441f383e502ae) (w 0xb04151825700a2 0xf240114019862a 0x1232011c2850296 0x33403840478426)))) (q (q (q (w 0x13e0098484809b 0x1a028c0110115 0x594253405380fe 0x135c18a8425009e) (w 0x13e00380530426 0x1c027807f005d 0x94256402f8002 0x13e01780010356)) (q (w 0x150406680450121 0x13c2528039003a 0x10c01781ab033a 0x3200ec02f0356) (w 0x7400f8043804a 0x40401780010356 0x22400ec02f033a 0x11f200fc07f0472))) (q (q (w 0x1404c4045835e 0x10c00d4005803e 0x6ac01283af086a 0x6b400e80010a82) (w 0xe200dc0050652 0x6c01cc1ab035a 0x740d484a68037 0x8c252401d803e)) (q (w 0x24412b80e5001a 0x40d58049004a 0x6c194801d035a 0x160638039000a) (w 0x6e00280110829 0x7602681af0869 0x452011c0050022 0xe61278257011e)))))) (q (q (q (q (q (w 0xe4021c1af094d 0x742011c023003e 0x10fa011c0230012 0x6c21c82130242) (w 0x6e002804d0022 0x140ce8039005d 0x9408a401b8036 0xc401a803f0422)) (q (w 0x674011802f0036 0x8e022801b800a 0x145c02f81990175 0x64006848300da) (w 0x4408a81cf0862 0x7c242802508fa 0x11c18a8213090e 0x120420d8009091e))) (q (q (w 0x4c00d80050046 0x5c1884005800a 0xb2006c00501a2 0x74028401781a6) (w 0x34418883f1073a 0x114240401b800a 0x6bc266401b8036 0x6e004801b0962)) (q (w 0x774283804b00e9 0xf9c1fc818f06c6 0x1406880090622 0x13421d401d8036) (w 0x64242400d801a 0x45400684870862 0xe740348315003a 0x24068831107e2)))) (q (q (q (w 0x3600d8213000a 0xfc4006801709b1 0x1406880090622 0x6541688040801b) (w 0x1312006c01b001a 0x4c00640178086 0x3412d8016801b 0x341278505000a)) (q (w 0x7e403580668027 0x4c0c783630312 0x341278261022a 0x360088009000a) (w 0x4600280d10155 0x82009c00d09cd 0x82c01e4017801a 0x4a00cc00d0026))) (q (q (w 0x15ca00dc00d000e 0x9b40ee8173006e 0x32411a818f0402 0x761b1800d0012) (w 0x9c05080e70051 0x2a400280d10246 0xc541f384fd0456 0xdbc019800b0022)) (q (w 0xec00d81ab0952 0x150400480130192 0x3418883f1073a 0xdbc00a800501a2) (w 0x34418883f10a82 0x6a005c00d000a 0x1240054011835a 0x2e42b940138026))))) (q (q (q (w 0x13bc09181ed0206 0x72c02d801307ca 0x12c418a80e5065e 0xf9c1fc81ab0012) (w 0x14068801b0622 0x3c21a40138032 0x3400580910026 0x492005c01b0356)) (q (w 0x4400080170752 0x3e002800b04c2 0x2440e283f90055 0x10d400e8507080e) (w 0x4540d583af06c6 0x15040648315000e 0x3400780110002 0x24002800b04c2))) (w 0x14005825f047a 0x1240004007801a 0x1400582610022 0x3000e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h60 h64 h66 h76 h80 h92 h96 h100
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u100 (R u76 (R u66 Z182 66) 76) 100)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u75 := (R (R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92) u108 108)
  have u74 := (R (R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92) u108 108)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u78 := (R u76 (R u74 (R u66 Z496 66) 74) 76)
  have u90 := (R u76 (R u74 (R u66 Z499 66) 74) 76)
  have u106 := (R u76 (R u74 (R u66 Z500 66) 74) 76)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2417,Z3879,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u21 Z1142 21),(R u101 (R u85 Z2746 85) 101),Z4056,(R u21 Z1142 21)⟩,⟨(R u96 Z1584 96),(R u121 Z2977 121),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2045,Z3519,Z2045,Z2045⟩⟩,⟨⟨(R Z697 u10 10),(R u121 Z2516 121),(R Z3951 u78 78),(R Z697 u10 10)⟩,⟨(R u96 Z1225 96),Z2806,(R Z4114 u106 106),(R u96 Z1225 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3137 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u75 Z2209 75),Z3632,(R u75 Z2209 75),(R u75 Z2209 75)⟩⟩,⟨⟨Z954,Z2639,(R Z3983 u90 90),Z954⟩,⟨(R (R Z1364 u11 11) u59 59),Z2859,Z4132,(R (R Z1364 u11 11) u59 59)⟩,⟨(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108),(R (R Z3232 u59 59) u64 64),(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108)⟩,⟨(R u101 Z2320 101),Z3776,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u85 Z1060 85),(R u60 Z2665 60),Z4033,(R u85 Z1060 85)⟩,⟨Z1517,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4163,Z1517⟩,⟨(R u101 Z1934 101),(R u96 Z3306 96),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2390,Z3841,Z2390,Z2390⟩⟩⟩,⟨⟨⟨Z262,Z2427,Z3883,Z262⟩,⟨(R u85 Z1166 85),Z2766,Z4060,(R u85 Z1166 85)⟩,⟨(R u96 Z1588 96),(R u121 Z3039 121),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u100 Z2054 100),Z3546,(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z2563 u58 58),(R Z3957 u78 78),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1239 57),Z2814,(R Z4118 u106 106),(R u57 Z1239 57)⟩,⟨Z1765,Z3158,Z1765,Z1765⟩,⟨(R u44 Z2224 44),Z3649,(R u44 Z2224 44),(R u44 Z2224 44)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z2644,(R Z4017 u90 90),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1389 u92 92),(R Z2884 u64 64),Z4137,(R Z1389 u92 92)⟩,⟨(R u101 Z1889 101),Z3258,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2335,Z3784,Z2335,Z2335⟩⟩,⟨⟨(R u85 Z1073 85),(R u100 Z2679 100),(R Z4040 u90 90),(R u85 Z1073 85)⟩,⟨(R u96 Z1530 96),(R u121 Z2933 121),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u37 Z1969 37),Z3321,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2398,Z3860,Z2398,Z2398⟩⟩⟩,⟨⟨⟨(R u76 (R u75 Z545 75) 76),Z2475,Z3908,(R u76 (R u75 Z545 75) 76)⟩,⟨Z1201,Z2778,(R Z4081 u106 106),Z1201⟩,⟨(R u96 Z1641 96),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 Z2074 57),Z3568,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z896,(R (R Z2590 u82 82) u98 98),Z3965,Z896⟩,⟨Z1289,Z2838,(R Z4123 u106 106),Z1289⟩,⟨(R u100 Z1799 100),(R Z3183 u58 58),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2276,Z3670,Z2276,Z2276⟩⟩,⟨⟨Z1011,Z2648,Z4024,Z1011⟩,⟨(R u60 Z1409 60),Z2908,Z4144,(R u60 Z1409 60)⟩,⟨(R u101 Z1901 101),Z3262,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2349,Z3817,Z2349,Z2349⟩⟩,⟨⟨(R u21 Z1085 21),(R u100 Z2692 100),(R Z4044 u90 90),(R u21 Z1085 21)⟩,⟨Z1566,(R u121 Z2937 121),Z1566,Z1566⟩,⟨(R u101 Z1987 101),Z3341,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2404,Z3864,Z2404,Z2404⟩⟩⟩,⟨⟨⟨Z621,(R (R Z2486 u80 80) u108 108),(R (R Z3944 u78 78) u90 90),Z621⟩,⟨(R u96 Z1217 96),Z2797,Z4092,(R u96 Z1217 96)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R u57 Z3112 57),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u44 Z2119 44),Z3574,(R u44 Z2119 44),(R u44 Z2119 44)⟩⟩,⟨⟨Z936,Z2594,Z3972,Z936⟩,⟨(R (R Z1312 u10 10) u58 58),Z2853,Z4127,(R (R Z1312 u10 10) u58 58)⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z3207,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u101 Z2307 101),Z3756,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u92 92),Z2654,Z4028,(R (R (R Z1039 u68 68) u82 82) u92 92)⟩,⟨Z1500,(R u57 Z2923 57),Z4153,Z1500⟩,⟨(R u37 Z1908 37),(R u96 Z3299 96),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R (R Z2377 u78 78) u106 106),Z3829,(R (R Z2377 u78 78) u106 106),(R (R Z2377 u78 78) u106 106)⟩⟩,⟨⟨(R (R Z1128 u70 70) u82 82),(R u37 (R u21 Z2719 21) 37),(R Z4049 u90 90),(R (R Z1128 u70 70) u82 82)⟩,⟨Z1573,(R u121 Z2942 121),Z1573,Z1573⟩,⟨Z2019,Z3509,Z2019,Z2019⟩,⟨Z2413,Z3874,Z2413,Z2413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z2418,Z3880,(R u1 Z92 1)⟩,⟨(R u21 Z1144 21),Z2753,Z4057,(R u21 Z1144 21)⟩,⟨(R u96 Z1585 96),(R u121 Z3036 121),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u100 Z2048 100),Z3521,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨Z779,Z2541,(R Z3952 u78 78),Z779⟩,⟨(R u96 Z1226 96),Z2811,(R Z4115 u106 106),(R u96 Z1226 96)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 Z3138 121),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u75 Z2211 75),Z3635,(R u75 Z2211 75),(R u75 Z2211 75)⟩⟩,⟨⟨Z971,Z2641,Z3985,Z971⟩,⟨(R (R Z1365 u11 11) u59 59),Z2863,Z4133,(R (R Z1365 u11 11) u59 59)⟩,⟨(R u37 Z1873 37),(R (R Z3233 u59 59) u64 64),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2325,Z3778,Z2325,Z2325⟩⟩,⟨⟨(R u85 Z1064 85),Z2674,(R Z4034 u90 90),(R u85 Z1064 85)⟩,⟨Z1518,(R u121 Z2930 121),Z4164,Z1518⟩,⟨(R u101 Z1939 101),(R u96 Z3310 96),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2391,Z3854,Z2391,Z2391⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z2435,Z3884,(R (R Z352 u67 67) u69 69)⟩,⟨(R u85 Z1168 85),Z2767,Z4061,(R u85 Z1168 85)⟩,⟨(R u96 Z1589 96),(R u121 Z3040 121),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u100 Z2055 100),Z3563,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z2565 u58 58),(R Z3960 u78 78),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1242 57),Z2815,(R Z4119 u106 106),(R u57 Z1242 57)⟩,⟨(R Z1787 u36 36),(R (R Z3179 u58 58) u64 64),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u60 (R u44 Z2226 44) 60),Z3661,(R u60 (R u44 Z2226 44) 60),(R u60 (R u44 Z2226 44) 60)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z2645,Z4018,(R (R Z988 u67 67) u81 81)⟩,⟨Z1396,(R Z2885 u64 64),Z4139,Z1396⟩,⟨(R u101 Z1892 101),Z3259,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2339,Z3787,Z2339,Z2339⟩⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2683 100),(R Z4041 u90 90),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u96 Z1541 96),(R u121 Z2934 121),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u37 Z1970 37),Z3325,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2399,Z3861,Z2399,Z2399⟩⟩⟩,⟨⟨⟨(R u76 (R u75 Z548 75) 76),(R Z2482 u108 108),Z3913,(R u76 (R u75 Z548 75) 76)⟩,⟨(R Z1203 u32 32),Z2790,Z4083,(R Z1203 u32 32)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z3105,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u57 Z2080 57),Z3569,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z898,(R (R Z2591 u82 82) u98 98),Z3967,Z898⟩,⟨Z1290,Z2842,Z4124,Z1290⟩,⟨Z1808,Z3203,Z1808,Z1808⟩,⟨(R u37 Z2278 37),Z3710,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z1013,(R u60 Z2649 60),Z4025,Z1013⟩,⟨Z1447,Z2909,Z4149,Z1447⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3263,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2358,Z3826,Z2358,Z2358⟩⟩,⟨⟨(R u85 Z1104 85),Z2700,(R Z4045 u90 90),(R u85 Z1104 85)⟩,⟨Z1569,(R u121 Z2939 121),Z1569,Z1569⟩,⟨(R u101 Z1995 101),Z3458,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2409,Z3866,Z2409,Z2409⟩⟩⟩,⟨⟨⟨Z622,(R (R Z2487 u80 80) u108 108),(R Z3945 u78 78),Z622⟩,⟨(R u96 Z1219 96),Z2799,Z4095,(R u96 Z1219 96)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u57 Z3118 57),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,⟨(R (R Z2142 u10 10) u58 58),Z3577,(R (R Z2142 u10 10) u58 58),(R (R Z2142 u10 10) u58 58)⟩⟩,⟨⟨Z941,(R Z2615 u59 59),Z3974,Z941⟩,⟨(R (R Z1313 u10 10) u58 58),Z2855,Z4128,(R (R Z1313 u10 10) u58 58)⟩,⟨(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),Z3208,(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108)⟩,⟨(R u101 Z2310 101),Z3762,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R u60 Z2656 60),Z4029,(R (R Z1040 u68 68) u92 92)⟩,⟨Z1506,(R u57 Z2925 57),Z4155,Z1506⟩,⟨(R u37 Z1910 37),(R u96 Z3300 96),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R (R Z2380 u78 78) u106 106),Z3830,(R (R Z2380 u78 78) u106 106),(R (R Z2380 u78 78) u106 106)⟩⟩,⟨⟨(R u21 Z1130 21),(R u101 (R u85 Z2736 85) 101),Z4051,(R u21 Z1130 21)⟩,⟨(R u96 Z1580 96),(R u121 Z2943 121),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2031,Z3512,Z2031,Z2031⟩,⟨Z2414,Z3875,Z2414,Z2414⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2420,Z3881,(R u1 Z104 1)⟩,⟨(R u85 Z1156 85),Z2764,Z4058,(R u85 Z1156 85)⟩,⟨(R u96 Z1586 96),(R u121 Z3037 121),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u100 Z2050 100),Z3524,(R u100 Z2050 100),(R u100 Z2050 100)⟩⟩,⟨⟨Z781,Z2551,(R Z3954 u78 78),Z781⟩,⟨Z1231,Z2812,(R Z4116 u106 106),Z1231⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z3143 121),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u75 Z2216 75),Z3639,(R u75 Z2216 75),(R u75 Z2216 75)⟩⟩,⟨⟨Z980,Z2642,(R Z3995 u106 106),Z980⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z2880 u64 64),Z4134,(R (R Z1366 u11 11) u59 59)⟩,⟨(R u37 Z1875 37),(R (R Z3234 u59 59) u64 64),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2329,Z3780,Z2329,Z2329⟩⟩,⟨⟨(R u85 Z1066 85),(R u100 Z2676 100),(R Z4036 u90 90),(R u85 Z1066 85)⟩,⟨Z1519,(R u121 Z2931 121),Z4167,Z1519⟩,⟨(R u37 Z1959 37),Z3317,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2392,Z3858,Z2392,Z2392⟩⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u80 80),(R u44 Z2446 44),Z3886,(R (R (R Z401 u68 68) u70 70) u80 80)⟩,⟨(R u85 Z1170 85),Z2768,Z4063,(R u85 Z1170 85)⟩,⟨Z1605,(R u121 Z3041 121),Z1605,Z1605⟩,⟨Z2061,Z3564,Z2061,Z2061⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z2588 u98 98),Z3963,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1245 57),Z2824,(R Z4120 u106 106),(R u57 Z1245 57)⟩,⟨(R u100 Z1796 100),(R (R Z3180 u58 58) u64 64),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u60 (R u44 Z2229 44) 60),Z3665,(R u60 (R u44 Z2229 44) 60),(R u60 (R u44 Z2229 44) 60)⟩⟩,⟨⟨Z989,Z2646,Z4020,Z989⟩,⟨(R u60 Z1398 60),Z2906,Z4140,(R u60 Z1398 60)⟩,⟨(R u101 Z1895 101),Z3260,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2344,Z3810,Z2344,Z2344⟩⟩,⟨⟨(R u21 Z1078 21),(R u100 Z2685 100),(R Z4042 u90 90),(R u21 Z1078 21)⟩,⟨(R (R Z1551 u78 78) u90 90),(R u121 Z2935 121),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u101 Z1985 101),Z3328,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2401,Z3862,Z2401,Z2401⟩⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R Z2483 u80 80) u108 108),(R Z3940 u78 78),(R u75 Z557 75)⟩,⟨(R u96 Z1213 96),Z2791,Z4085,(R u96 Z1213 96)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R u57 Z3106 57),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R u57 Z2083 57),Z3570,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩,⟨⟨Z901,(R (R Z2592 u82 82) u98 98),(R Z3970 u106 106),Z901⟩,⟨(R Z1310 u58 58),Z2849,Z4125,(R Z1310 u58 58)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3205,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u37 Z2290 37),Z3713,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z1014,Z2651,Z4026,Z1014⟩,⟨(R u21 Z1449 21),Z2910,Z4150,(R u21 Z1449 21)⟩,⟨(R u37 Z1906 37),(R u96 Z3294 96),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2369,Z3827,Z2369,Z2369⟩⟩,⟨⟨(R u85 Z1106 85),(R u37 (R u21 Z2710 21) 37),(R Z4046 u90 90),(R u85 Z1106 85)⟩,⟨Z1571,(R u121 Z2940 121),Z1571,Z1571⟩,⟨(R u101 Z1998 101),Z3491,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2411,Z3868,Z2411,Z2411⟩⟩⟩,⟨⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R u57 Z2490 57),(R Z3947 u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨(R u96 Z1222 96),Z2802,Z4099,(R u96 Z1222 96)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u57 Z3124 57),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨Z2170,Z3579,Z2170,Z2170⟩⟩,⟨⟨Z944,(R Z2616 u59 59),Z3976,Z944⟩,⟨Z1341,Z2856,Z4129,Z1341⟩,⟨(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108),Z3210,(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108)⟩,⟨(R u101 Z2311 101),Z3763,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u92 92),(R u60 Z2658 60),Z4030,(R (R (R Z1041 u68 68) u82 82) u92 92)⟩,⟨Z1507,(R u57 Z2926 57),Z4159,Z1507⟩,⟨(R u37 Z1911 37),Z3304,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2382,Z3833,Z2382,Z2382⟩⟩,⟨⟨(R u21 Z1131 21),(R u101 (R u85 Z2742 85) 101),(R Z4054 u106 106),(R u21 Z1131 21)⟩,⟨(R u96 Z1582 96),(R u121 Z2944 121),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u100 Z2042 100),Z3515,(R u100 Z2042 100),(R u100 Z2042 100)⟩,⟨Z2415,Z3876,Z2415,Z2415⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z2425,Z3882,Z261⟩,⟨(R u85 Z1159 85),Z2765,Z4059,(R u85 Z1159 85)⟩,⟨(R u96 Z1587 96),(R u121 Z3038 121),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2051,Z3525,Z2051,Z2051⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z2562 u58 58),(R Z3956 u78 78),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1235,Z2813,(R Z4117 u106 106),Z1235⟩,⟨(R (R Z1734 u2 2) u36 36),(R u121 Z3144 121),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨(R Z2217 u108 108),Z3645,(R Z2217 u108 108),(R Z2217 u108 108)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z2643,Z3997,(R (R Z983 u67 67) u81 81)⟩,⟨(R u75 Z1384 75),(R Z2881 u64 64),Z4136,(R u75 Z1384 75)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2333,Z3783,Z2333,Z2333⟩⟩,⟨⟨(R u85 Z1068 85),Z2677,(R (R Z4039 u90 90) u106 106),(R u85 Z1068 85)⟩,⟨Z1520,(R u121 Z2932 121),Z1520,Z1520⟩,⟨(R u37 Z1960 37),Z3318,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2394,Z3859,Z2394,Z2394⟩⟩⟩,⟨⟨⟨(R u76 (R u75 Z544 75) 76),(R Z2459 u64 64),(R Z3907 u106 106),(R u76 (R u75 Z544 75) 76)⟩,⟨Z1182,Z2777,Z4064,Z1182⟩,⟨(R u96 Z1634 96),(R u60 (R u44 Z3072 44) 60),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 Z2070 57),Z3566,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z894,(R Z2589 u82 82),(R Z3964 u90 90),Z894⟩,⟨(R u121 Z1274 121),Z2837,(R Z4122 u106 106),(R u121 Z1274 121)⟩,⟨(R u100 Z1797 100),(R (R Z3181 u58 58) u64 64),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u60 (R u44 Z2235 44) 60),Z3668,(R u60 (R u44 Z2235 44) 60),(R u60 (R u44 Z2235 44) 60)⟩⟩,⟨⟨Z990,Z2647,(R Z4023 u106 106),Z990⟩,⟨(R u60 Z1403 60),Z2907,Z4143,(R u60 Z1403 60)⟩,⟨(R u101 Z1896 101),Z3261,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2348,Z3816,Z2348,Z2348⟩⟩,⟨⟨(R u21 Z1080 21),(R u100 Z2689 100),(R Z4043 u90 90),(R u21 Z1080 21)⟩,⟨Z1553,(R u121 Z2936 121),Z1553,Z1553⟩,⟨(R u101 Z1986 101),Z3339,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2402,Z3863,Z2402,Z2402⟩⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z2484 u80 80) u108 108),(R Z3943 u78 78),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1216 96),Z2796,Z4089,(R u96 Z1216 96)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u57 Z3111 57),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,⟨(R u121 Z2102 121),Z3572,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R Z906 u2 2),(R (R Z2593 u82 82) u98 98),Z3971,(R Z906 u2 2)⟩,⟨(R (R Z1311 u10 10) u58 58),Z2850,Z4126,(R (R Z1311 u10 10) u58 58)⟩,⟨(R u100 Z1850 100),Z3206,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u101 Z2304 101),Z3752,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u92 92),(R u60 Z2652 60),Z4027,(R (R (R Z1036 u68 68) u82 82) u92 92)⟩,⟨(R u85 Z1478 85),Z2911,Z4152,(R u85 Z1478 85)⟩,⟨(R u37 Z1907 37),Z3298,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2376 u106 106),Z3828,(R Z2376 u106 106),(R Z2376 u106 106)⟩⟩,⟨⟨(R u85 Z1111 85),(R u37 (R u21 Z2716 21) 37),(R Z4048 u90 90),(R u85 Z1111 85)⟩,⟨Z1572,(R u121 Z2941 121),Z1572,Z1572⟩,⟨Z2011,Z3508,Z2011,Z2011⟩,⟨Z2412,Z3873,Z2412,Z2412⟩⟩⟩,⟨⟨⟨(R Z694 u10 10),Z2511,(R (R Z3950 u78 78) u106 106),(R Z694 u10 10)⟩,⟨(R u96 Z1223 96),Z2803,Z4101,(R u96 Z1223 96)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3132 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u44 Z2175 44),Z3620,(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨Z945,(R Z2618 u59 59),Z3979,Z945⟩,⟨(R Z1363 u59 59),Z2858,Z4131,(R Z1363 u59 59)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),Z3211,(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨(R u101 Z2317 101),Z3769,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),(R u60 Z2662 60),Z4032,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1510,(R u57 Z2927 57),Z4161,Z1510⟩,⟨(R u101 Z1933 101),(R u96 Z3305 96),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2385,Z3835,Z2385,Z2385⟩⟩,⟨⟨(R u21 Z1133 21),(R u101 (R u85 Z2745 85) 101),Z4055,(R u21 Z1133 21)⟩,⟨(R u96 Z1583 96),(R u121 Z2945 121),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u100 Z2043 100),Z3517,(R u100 Z2043 100),(R u100 Z2043 100)⟩,⟨Z2416,Z3877,Z2416,Z2416⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
