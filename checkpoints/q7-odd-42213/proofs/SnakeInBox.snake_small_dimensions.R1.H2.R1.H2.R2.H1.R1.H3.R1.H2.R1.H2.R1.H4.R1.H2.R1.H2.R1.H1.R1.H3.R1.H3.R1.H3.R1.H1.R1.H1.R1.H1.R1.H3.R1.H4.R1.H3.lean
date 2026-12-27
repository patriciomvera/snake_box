import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2562921 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 53332689936415) (lf 105562780467216)) (node (lf 927837191354310790) (lf 103916332482716) (lf 15638257833) (lf 139648580960286)) (node (lf 972861642219094152) (lf 8486466157489704943750) (lf 208915598770268) (lf 123158187999296)) (node (lf 123708011454621) (lf 132505178595473) (lf 3227973) (lf 876644))) (node (node (lf 11074084997) (lf 106114751783057) (lf 140202699579551) (lf 10200973336)) (node (lf 29139004497941) (lf 140200686117023) (lf 68726792429613) (lf 15033720928)) (node (lf 8117414157133615890572) (lf 8560262142083443753096) (lf 17249067233) (lf 819267)) (node (lf 1368103) (lf 1531274456545656852) (lf 3359063) (lf 16107143280))) (node (node (lf 13356032135) (lf 33538930286613) (lf 9445746397716005191888) (lf 10469269532)) (node (lf 47830836387863) (lf 869299194305052832) (lf 9372022478413690945710) (lf 1376323)) (node (lf 18144022470681) (lf 7315496973) (lf 3514795) (lf 13422592072)) (node (lf 1044931881915941000) (lf 14564384969) (lf 3408231) (lf 1044931881915941000))) (node (node (lf 110511187370117) (lf 12819341499) (lf 131407277777063) (lf 10603487262)) (node (lf 14429642887) (lf 109964384813188) (lf 141303419117745) (lf 13422362676)) (node (lf 53330676293657) (lf 16040714383) (lf 3260715) (lf 123159664394326)) (node (lf 3288702989) (lf 68725987057741) (lf 3441021) (lf 3288702989)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 123710025195679) (lf 117657408552976)) (node (lf 7674638256168252850316) (lf 35738356146207) (lf 132506789159081) (lf 1335348)) (node (lf 10404369013426366930962) (lf 12101532530700077023240) (lf 1711436585126035516) (lf 15772155968)) (node (lf 123708011454609) (lf 132506252353741) (lf 3490121) (lf 17046683748))) (node (node (lf 11074183301) (lf 97318390276241) (lf 53332690051153) (lf 109961363914776)) (node (lf 46732801155093) (lf 12819226783) (lf 130307833036972) (lf 15436374118)) (node (lf 86441664369572614550798350) (lf 1794253) (lf 141304358772929) (lf 1925187)) (node (lf 127004935774343) (lf 122610110881991) (lf 3375457) (lf 127004935774343))) (node (node (lf 40133852209157) (lf 1387141674337476628) (lf 9445746396616225063072) (lf 10469531676)) (node (lf 87421443301511) (lf 1153027620096835744) (lf 62129722695729) (lf 14362673238)) (node (lf 53328528793625) (lf 15906480325) (lf 3375385) (lf 131954818023496)) (node (lf 1433773) (lf 123709622395033) (lf 3285391) (lf 1433773))) (node (node (lf 110512261177481) (lf 1548349) (lf 130857454854310) (lf 105563719991326)) (node (lf 31337759285257) (lf 56630687899719) (lf 9445818464107209818288) (lf 819252)) (node (lf 106113677910173) (lf 62128917192783) (lf 3424565) (lf 15772336214)) (node (lf 11879686309) (lf 105181121517887267174711324) (lf 3359103) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 140202833862863) (lf 131951059927056)) (node (lf 10403094675) (lf 12953575611) (lf 909419) (lf 1335363)) (node (lf 981886983952621714) (lf 119310502125705) (lf 141304358887615) (lf 13422362691)) (node (lf 1351843) (lf 132505178546321) (lf 3293515) (lf 15436054630))) (node (node (lf 1543626759) (lf 132503030833297) (lf 1585320401457348640) (lf 10201366552)) (node (lf 86321931657363) (lf 1581121) (lf 62129856897071) (lf 16107044899)) (node (lf 122608365609119) (lf 1925327) (lf 141303419248833) (lf 16107724912)) (node (lf 97318121824393) (lf 122060287959238) (lf 3490145) (lf 97318121824393))) (node (node (lf 110510650499207) (lf 12819161239) (lf 1603340847951945796) (lf 123155772080156)) (node (lf 118207768879239) (lf 1614019) (lf 13577312605488510795824) (lf 1376363)) (node (lf 18143888220177) (lf 5436465167) (lf 3490073) (lf 15033172052)) (node (lf 1433763) (lf 6376104027) (lf 3482023) (lf 1433763))) (node (node (lf 9887797121270329483268) (lf 35738221977629) (lf 62129454243941) (lf 117658348077086)) (node (lf 10330428896601853558792) (lf 127008023060679) (lf 1040471) (lf 16107044916)) (node (lf 123705863954585) (lf 53331750363153) (lf 3277119) (lf 15033204832)) (node (lf 12684992677) (lf 121510666272924) (lf 3539327) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 122610245099679) (lf 86871619387416)) (node (lf 29138736029715) (lf 12953575583) (lf 68727060930661) (lf 1335380)) (node (lf 85837127663781805736230924) (lf 7969930299079227113608) (lf 140754602934462) (lf 14362001475)) (node (lf 55528894341157) (lf 51132995510293) (lf 3424597) (lf 1015915))) (node (node (lf 13355786375) (lf 132504104607889) (lf 123710025179297) (lf 131951596797976)) (node (lf 85772108734596) (lf 11806208975238511067168) (lf 140203907735727) (lf 17046683683)) (node (lf 8191075032088930599054) (lf 1679437) (lf 3326211) (lf 17047249022)) (node (lf 1044931881915957412) (lf 122060220711062) (lf 3424613) (lf 1044931881915957412))) (node (node (lf 84122371432581) (lf 12752044182) (lf 13134568226422339960868) (lf 15771861020)) (node (lf 14429642899) (lf 55531042054213) (lf 132507192074417) (lf 17047027838)) (node (lf 53328528777233) (lf 14966972615) (lf 3490077) (lf 1925204)) (node (lf 1053944579064430754) (lf 68725718605909) (lf 3187075) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 68723570810909) (lf 16175145191) (lf 10604077086)) (node (lf 119307817394327) (lf 127008023044231) (lf 1908953) (lf 13087801408)) (node (lf 106113677893785) (lf 123709085573321) (lf 3440961) (lf 131956428636256)) (node (lf 8707709976289488437388) (lf 53332690034719) (lf 9663963152) (lf 8707709976289488437388))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 69825498701855) (lf 13087408144)) (node (lf 97316510998665) (lf 1564735) (lf 128108608430249) (lf 1376291)) (node (lf 972865490711134344) (lf 1646665) (lf 208915598770236) (lf 12885721152)) (node (lf 106113677861009) (lf 123709085556937) (lf 3408201) (lf 1925220))) (node (node (lf 13221568645) (lf 132504104607919) (lf 140202699514015) (lf 105563317338136)) (node (lf 46731190542357) (lf 12819325087) (lf 110016382146554406048989228) (lf 819235)) (node (lf 1302559) (lf 12175328519692063703106) (lf 17249067201) (lf 1597540)) (node (lf 11745435815) (lf 1531274456545656852) (lf 3408215) (lf 139654083887216))) (node (node (lf 7305658333200028598407) (lf 31339638464533) (lf 8302034753247350751392) (lf 11275567132)) (node (lf 87421443301523) (lf 1153027620231151792) (lf 1974385) (lf 1597608)) (node (lf 35736342749213) (lf 14027432133) (lf 3547567) (lf 126457259802696)) (node (lf 483373) (lf 119311441666201) (lf 3178861) (lf 483373))) (node (node (lf 110512261111941) (lf 12685107355) (lf 128108608413863) (lf 10940039198)) (node (lf 7895918115861830975622) (lf 112163408068740) (lf 9445818464107210014928) (lf 688180)) (node (lf 53330676293649) (lf 1712209) (lf 3309867) (lf 14362116182)) (node (lf 7315267629) (lf 68725987057693) (lf 3473789) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 123710025162959) (lf 123154966773776)) (node (lf 7674638256168252850312) (lf 69823350956079) (lf 15638012073) (lf 12885426211)) (node (lf 87421711769747) (lf 12101532530700077006856) (lf 2089087) (lf 131954281152576)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 3162443) (lf 15435915366))) (node (node (lf 13221666949) (lf 132503030833321) (lf 53332555735073) (lf 10201235480)) (node (lf 29139004465157) (lf 17114325167) (lf 1957999) (lf 1925155)) (node (lf 86441664369572614550765582) (lf 1925325) (lf 17248952545) (lf 1597547)) (node (lf 15503581351) (lf 122610110881943) (lf 3408225) (lf 15503581351))) (node (node (lf 40133852274697) (lf 1387139475112755220) (lf 59930430971941) (lf 109961632350236)) (node (lf 10671562903) (lf 1597507) (lf 62129722499121) (lf 15033761888)) (node (lf 35736342749201) (lf 5436465223) (lf 3408153) (lf 13422788680)) (node (lf 1417379) (lf 15101272217) (lf 3408241) (lf 1417379))) (node (node (lf 110512261243017) (lf 35738222026805) (lf 127558852591782) (lf 13087522846)) (node (lf 31338296188937) (lf 56629748359175) (lf 9445818464106941382832) (lf 15435874356)) (node (lf 123705863954589) (lf 53331750395977) (lf 3473717) (lf 131955757547606)) (node (lf 12685025453) (lf 123709890977949) (lf 3383707) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 1450033) (lf 123710025097375) (lf 9664692240)) (node (lf 10403111059) (lf 106115691405471) (lf 1941739) (lf 13422362659)) (node (lf 1286173) (lf 128106595147913) (lf 141304358756543) (lf 13423370312)) (node (lf 1368227) (lf 132506252353681) (lf 3342667) (lf 139653412798566))) (node (node (lf 9597689991) (lf 106114751733905) (lf 12986944728738600452128) (lf 126454038577176)) (node (lf 86321931657349) (lf 11806208975238779568176) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 122608365592731) (lf 1794243) (lf 1157564758318907584) (lf 1015875)) (node (lf 128104984289447) (lf 122060287959190) (lf 3514795) (lf 128104984289447))) (node (node (lf 92919001325703) (lf 1556646) (lf 1603340847951945764) (lf 10469802012)) (node (lf 14429659287) (lf 1630403) (lf 13577312605488242360368) (lf 1925288)) (node (lf 35736342732825) (lf 14027448519) (lf 3522841) (lf 819284)) (node (lf 1532079) (lf 1810525) (lf 3539313) (lf 1532079))) (node (node (lf 86321394720901) (lf 68723839311925) (lf 57731273498697) (lf 123155906297886)) (node (lf 10330428900450345598984) (lf 118210990497927) (lf 843863) (lf 1015860)) (node (lf 106113677910161) (lf 62127843385361) (lf 3350935) (lf 126458870415456)) (node (lf 15906218149) (lf 1826911) (lf 83572547584016) (lf 15906218149)))) (node (node (node (lf 2483134469) (lf 106114751783081) (lf 140202699612319) (lf 10200834072)) (node (lf 46730922074131) (lf 17114341567) (lf 68727060930637) (lf 14362001443)) (node (lf 8117288054694580748428) (lf 8560226109437932765320) (lf 1153061708313116862) (lf 14362894422)) (node (lf 55528894275589) (lf 186923151433796) (lf 3473749) (lf 1925244))) (node (node (lf 11208351879) (lf 8855301943827497320616) (lf 141302345490641) (lf 10201563160)) (node (lf 1237015) (lf 11806208974138999439392) (lf 140203773452463) (lf 17046986878)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 3350935) (lf 13422461000)) (node (lf 8560081976655523119240) (lf 123709622509769) (lf 3457381) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 12752044182) (lf 1892455) (lf 131951865233436)) (node (lf 10671546503) (lf 55531042086981) (lf 141303419363537) (lf 12885426228)) (node (lf 53330676293661) (lf 16040714439) (lf 3522845) (lf 16107044948)) (node (lf 1417261) (lf 53332555767885) (lf 3219847) (lf 1417261))) (node (node (lf 87420906365063) (lf 106115557187741) (lf 132506789404873) (lf 15771877406)) (node (lf 720660063086346376) (lf 8486466157489772093634) (lf 17248887001) (lf 109964048269376)) (node (lf 123705863938201) (lf 132505178595529) (lf 3506497) (lf 15033401440)) (node (lf 4228259887) (lf 69825498701911) (lf 10939924496) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 123710025195735) (lf 109960827043856)) (node (lf 6493974569610265067656) (lf 35738356244511) (lf 16175145161) (lf 1376419)) (node (lf 972865490711117960) (lf 12101532530700077023300) (lf 208915598639164) (lf 126456722931776)) (node (lf 123705863905425) (lf 132505178579145) (lf 3424585) (lf 16107044964))) (node (node (lf 10000375941) (lf 132503030849681) (lf 9371954918371161129118) (lf 10201096216)) (node (lf 29138736029701) (lf 17114325179) (lf 110016824881924623630434348) (lf 1335396)) (node (lf 52231030431767) (lf 1695949) (lf 141304358904033) (lf 15435874371)) (node (lf 11342766215) (lf 1761367) (lf 3178845) (lf 17046683772))) (node (node (lf 1122313) (lf 33538661720085) (lf 9445746397716005191840) (lf 10469408796)) (node (lf 10268893331) (lf 1153027620231151776) (lf 62129856946257) (lf 13423149128)) (node (lf 53328528793629) (lf 14832771277) (lf 3178765) (lf 13422649416)) (node (lf 483375) (lf 14564384921) (lf 3342701) (lf 483375))) (node (node (lf 92919001391241) (lf 12819325083) (lf 131407143297191) (lf 11275583518)) (node (lf 1253401) (lf 1630279) (lf 9445818464107210014896) (lf 14362001460)) (node (lf 88521357631641) (lf 53331750412361) (lf 3326251) (lf 126458199326806)) (node (lf 3020201997) (lf 68725718556749) (lf 3506557) (lf 3020201997)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 140202833862871) (lf 9664495632)) (node (lf 7674638256168252833928) (lf 69823350956063) (lf 1080992019110232232) (lf 12886237248)) (node (lf 102815008792731) (lf 128106595147973) (lf 1720444884026638398) (lf 12885917760)) (node (lf 1335331) (lf 132506252353737) (lf 3195211) (lf 15772467302))) (node (node (lf 13221798021) (lf 106114751766673) (lf 1585320401457348688) (lf 117657945423896)) (node (lf 46732801187861) (lf 17114325151) (lf 69826572574823) (lf 1335403)) (node (lf 88521357615255) (lf 1695939) (lf 17248952513) (lf 1925315)) (node (lf 15503515783) (lf 119311441649815) (lf 3440993) (lf 15503515783))) (node (node (lf 84122371432583) (lf 1387141674136010772) (lf 57731139018789) (lf 10469670940)) (node (lf 118208171548823) (lf 565315) (lf 13577312605488510992464) (lf 1376356)) (node (lf 53328528793617) (lf 6376005711) (lf 3424537) (lf 139651399532616)) (node (lf 1532077) (lf 14564270233) (lf 3441009) (lf 1532077))) (node (node (lf 7379454317793297612932) (lf 68723839311931) (lf 1071984270166769830) (lf 109961766567966)) (node (lf 10330320810210796666888) (lf 118211393167559) (lf 9445818463007429755056) (lf 876596)) (node (lf 88521357598865) (lf 62128917192781) (lf 3506485) (lf 14362312790)) (node (lf 11879686285) (lf 123709890863261) (lf 3408255) (lf 11879686285)))) (node (node (node (lf 873787397950718084) (lf 62126769446959) (lf 140202833862815) (lf 139647641436176)) (node (lf 84672462880915) (lf 140200686117051) (lf 1958123) (lf 13423108168)) (node (lf 51129237069845) (lf 119311039013001) (lf 140754603065566) (lf 688195)) (node (lf 1351717) (lf 8855446076609906966728) (lf 3178833) (lf 16107044971))) (node (node (lf 10134560903) (lf 132504104607913) (lf 1585320401457250336) (lf 10201423896)) (node (lf 85772108734610) (lf 11806208975238779568160) (lf 140203907735783) (lf 1015843)) (node (lf 122608365592727) (lf 1925339) (lf 3227907) (lf 1597564)) (node (lf 128104447402121) (lf 118761685827734) (lf 3539297) (lf 128104447402121))) (node (node (lf 110511187370119) (lf 1556630) (lf 1603338648727093284) (lf 126454307012636)) (node (lf 10671546515) (lf 1613893) (lf 13577312604388730732592) (lf 16107503728)) (node (lf 53328528777241) (lf 14966989007) (lf 3326235) (lf 15435874388)) (node (lf 1925295) (lf 53332555817045) (lf 3252619) (lf 1925295))) (node (node (lf 112709673787525) (lf 68723839311917) (lf 62129454243913) (lf 10604019742)) (node (lf 10330428900450345582600) (lf 127007083520135) (lf 2105577) (lf 17046683700)) (node (lf 123705863954577) (lf 62128917192721) (lf 3375425) (lf 15033262176)) (node (lf 12684992653) (lf 53332690034775) (lf 85771570872336) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 97318524493969) (lf 140202699579599) (lf 10939990040)) (node (lf 29139004465171) (lf 106115691307167) (lf 68727060930605) (lf 14362632278)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 140203706269886) (lf 15033172035)) (node (lf 95119098552453) (lf 186923151433748) (lf 3490133) (lf 17046683755))) (node (node (lf 11208417415) (lf 8855301943827497320592) (lf 141302345490593) (lf 139648178307096)) (node (lf 17044108140563) (lf 141300197744817) (lf 8855513644349823500462) (lf 1376308)) (node (lf 8191210140627843072142) (lf 7315529805) (lf 3416479) (lf 117661166649416)) (node (lf 1044928033423917192) (lf 15101272279) (lf 3506533) (lf 1044928033423917192))) (node (node (lf 110510650499205) (lf 35737953542169) (lf 13208364209916567142438) (lf 10469998620)) (node (lf 118208171532423) (lf 97926681115943859833552900) (lf 141303419363505) (lf 548916)) (node (lf 35736342700049) (lf 13893165199) (lf 3359007) (lf 1015892)) (node (lf 3288703013) (lf 68725987057749) (lf 3391869) (lf 3288703013))) (node (node (lf 96217938927759) (lf 106115557073053) (lf 132506789404841) (lf 131951999451166)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 17181769944) (lf 12885590080)) (node (lf 106113677893777) (lf 132506252353743) (lf 3522881) (lf 139653010145376)) (node (lf 3288719375) (lf 53332690001951) (lf 11275468816) (lf 3288719375))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 140202833862875) (lf 9664364560)) (node (lf 7674566190327676371080) (lf 69823350956091) (lf 16175145129) (lf 426019)) (node (lf 50029859676187) (lf 12101532526851584983048) (lf 1711436585126035516) (lf 12885778496)) (node (lf 123708011454617) (lf 114912724066449) (lf 3457353) (lf 1015908))) (node (node (lf 11074117765) (lf 106114751766697) (lf 1843297) (lf 13087473688)) (node (lf 46730922074117) (lf 140200551866527) (lf 132507057627309) (lf 15435874339)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 141304358904001) (lf 15436636262)) (node (lf 15503532199) (lf 1540282755446259734) (lf 3318163) (lf 15503532199))) (node (node (lf 40133852209159) (lf 1387141674337476644) (lf 9445746397715736690848) (lf 105563585773596)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 62129856913489) (lf 1376340)) (node (lf 35736342749209) (lf 15906513101) (lf 3326221) (lf 15772221512)) (node (lf 10994736881380318609442) (lf 15101272265) (lf 3211631) (lf 10994736881380318609442))) (node (node (lf 110511187435657) (lf 104466222637210) (lf 130857454854342) (lf 10603626526)) (node (lf 31338296188949) (lf 56630151028807) (lf 8892402629997261095088) (lf 15033172020)) (node (lf 88521357631633) (lf 62127843434569) (lf 3391797) (lf 14362173526)) (node (lf 7315234829) (lf 68725718556701) (lf 3539325) (lf 7315234829)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 123710025162911) (lf 126453501706256)) (node (lf 10134659219) (lf 11732696719070832476190) (lf 893035) (lf 1597475)) (node (lf 120407194837147) (lf 110514274869385) (lf 141304358887647) (lf 139650862661696)) (node (lf 303139) (lf 123709085524113) (lf 3244363) (lf 131956831289446))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 12986944728738600452128) (lf 123155503644696)) (node (lf 46732801122309) (lf 9371810785588751483038) (lf 62129856897103) (lf 1925283)) (node (lf 122606352326807) (lf 1794255) (lf 17248821441) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 122609976533143) (lf 3473761) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 11363464596172608667668) (lf 59930162274341) (lf 117658213859356)) (node (lf 10268893319) (lf 581699) (lf 13577312605488510992432) (lf 15436415078)) (node (lf 53330676293663) (lf 7449747535) (lf 3473689) (lf 14362001492)) (node (lf 1925293) (lf 1008925627905540248) (lf 3457393) (lf 1925293))) (node (node (lf 1155085) (lf 35738221977645) (lf 1908841) (lf 10603888670)) (node (lf 10330428900450345598996) (lf 127007486189767) (lf 1040487) (lf 1925172)) (node (lf 106113677910169) (lf 62128917192777) (lf 3522869) (lf 139652339056726)) (node (lf 15906250925) (lf 123160135155916) (lf 3506559) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 62126769446957) (lf 140202699612375) (lf 85772107743256)) (node (lf 1220629) (lf 12953575599) (lf 1941613) (lf 688163)) (node (lf 85837127663781805736280084) (lf 8560262142083443769540) (lf 140754603065534) (lf 1597524)) (node (lf 29140078338053) (lf 8855378520966094717072) (lf 3391829) (lf 16108052592))) (node (node (lf 11208302727) (lf 132503030800529) (lf 1585320401323032608) (lf 15771828248)) (node (lf 85771907383428) (lf 11806208975238779502624) (lf 132507192058063) (lf 1335420)) (node (lf 122608365592719) (lf 1053962173398220994) (lf 3252619) (lf 17046683715)) (node (lf 128104984289417) (lf 999917878962077846) (lf 3391845) (lf 128104984289417))) (node (node (lf 110512261111943) (lf 1360022) (lf 1603340847750348836) (lf 10469859356)) (node (lf 118208171532435) (lf 55530505183301) (lf 132507192107217) (lf 1376380)) (node (lf 35736342732817) (lf 16040730831) (lf 3440925) (lf 876628)) (node (lf 1925307) (lf 68725987057755) (lf 3449251) (lf 1925307))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 62129454227529) (lf 126454441230366)) (node (lf 84122774184073) (lf 127008023109831) (lf 2105561) (lf 12885450816)) (node (lf 88521223381137) (lf 101553901350691461298487312) (lf 3408193) (lf 15772418144)) (node (lf 15906349229) (lf 69825498701915) (lf 86871082516496) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 132503030849705) (lf 122609976598687) (lf 11275534360)) (node (lf 46732801122323) (lf 140200686117039) (lf 68726792429645) (lf 15033172003)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 17249067249) (lf 15033983072)) (node (lf 94569074278532) (lf 186922681532436) (lf 3539285) (lf 17047576702))) (node (node (lf 13355901063) (lf 33538930286629) (lf 141302345375905) (lf 86871887822876)) (node (lf 17044108140551) (lf 141300197744801) (lf 9372026984762365821102) (lf 12886278208)) (node (lf 1318945) (lf 7315497029) (lf 3449251) (lf 123158724870216)) (node (lf 1044931881915957384) (lf 123709622509721) (lf 3539301) (lf 1044931881915957384))) (node (node (lf 92919001325701) (lf 4228341787) (lf 131407277777095) (lf 139648446742556)) (node (lf 14429708439) (lf 112713432342661) (lf 141303419314353) (lf 1597492)) (node (lf 53328528744465) (lf 16040845519) (lf 3244331) (lf 17046683732)) (node (lf 4094042157) (lf 53332555767837) (lf 3416479) (lf 4094042157))) (node (node (lf 927837190414786694) (lf 105565801365676) (lf 15638257865) (lf 10604216350)) (node (lf 972865490711134356) (lf 8486430125394151096454) (lf 68726792364093) (lf 117660629778496)) (node (lf 123705863938193) (lf 123709085573265) (lf 3547567) (lf 15435874404)) (node (lf 11879702695) (lf 69825498701903) (lf 9664102416) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9e2a685d70b59 0x2a41ee80ef0862 0x14fc2f085008f53 0x11643d6c5b90f57) (w 0x1ebe24c82d908ee 0x1ec614a829f03b1 0x1ece02a80610029 0xe9a3dac5df0b6d)) (q (w 0x2a412447b787fa 0x1eee20e83b08f73 0x17723dec5eb0b41 0x1f062d587bf8bbe) (w 0x1f1621887c38a02 0x17a23e3c0cd0765 0x32400a47c98bd6 0x1efc2e547cb8186))) (q (q (w 0x1f3e26685010f9b 0x7623dbc0c10f6d 0x40a149c293053a 0xf3439d429d82de) (w 0xf2c39f47d18c56 0xf1c31747d3879a 0x15da3e9c7d30c52 0x148c38647d58bbe)) (q (w 0x16a23ecc7a50faf 0x10d42f487db8bd6 0x15a62eb85688bd3 0x1f7629e85ab0865) (w 0x15ec2a085b10869 0x108415085188fbf 0x1f8e25a85168fc3 0x69c3f2c2ad04b1)))) (q (q (q (w 0x1fa624584fc8fcf 0x165a3f5c2ad04a9 0x1fbe2d587ed8bbe 0x10da2d0c7db0b41) (w 0x1f6e2cb853d0b56 0xbc43f8c1a708d5 0x1fd62d985b08fe7 0x1f7c15b47f78af6)) (q (w 0x1fe63ea85668fbf 0x165a3fdc7eb0e1d 0xbc41da47dd8fba 0x1ffe2eb85988ffb) (w 0x13f20d4c1a90085 0x89c0ec4801890a 0x15062a085589007 0xc8c2b185a70b21))) (q (q (w 0x69412b4559838e 0x201e1798014900b 0x15960e3853b0ac9 0x952404c2f30769) (w 0x69412c480b8536 0x1f1e21087c6901b 0x203e18e8343063d 0x159a408c1e903b1)) (q (w 0x16cc2b648138bbe 0x1cf240bc59d102b 0x166a40cc3cd078a 0x96240dc5bb0ba2) (w 0xa940ec481d8346 0x14f42cb839e903f 0x208e3fc82ba9043 0x1672412c7db0745))))) (q (q (q (q (w 0x61c36d48278b66 0xb4c40348298dce 0x20ae11a81c0900f 0x20b60c881930379) (w 0x20be41684890d65 0x13022b1c563038d 0x69c12b483186b6 0x20d611a82c69067)) (q (w 0x198e331866b0029 0x95a335c3e30231 0x7cc27248378326 0x5241cc4890382) (w 0x6fa41dc0cf018a 0x20ea244c489046a 0x15a42f0483d8e72 0x141441fc2490ad3))) (q (q (w 0x210e2eb85e09083 0x14122b4c5690a09 0x69c364484587c6 0x21262e584d4908f) (w 0x1d4c29684990eb5 0x141428183dd0dfa 0x2cc05880149097 0x1d7a427c0ff109b)) (q (w 0x1772428c6fd0a46 0x214e15a87d58faa 0x41242ac0970201 0x20ec3d988578166) (w 0x2c43d9483b818a 0x20ee41d810301fe 0x91a42cc1a70d8d 0x216e13c83e30ad2)))) (q (q (q (w 0x186242ec4f10c79 0x69c30f485f829e 0x218e2eb858490c3 0x1f0c21648658b5a) (w 0x219e2ee85048f87 0x10dc434c7c10a09 0x14f42ee850290d7 0x14f42db845090db)) (q (w 0x21be18285830b6f 0x21c62cb85df0b05 0x1fbc1cd4873860a 0x14e629d853890eb) (w 0xc8c2a285d90b15 0x14f42cb839a8a77 0xf7c056839c90ef 0x21ee3e0843690f3))) (q (q (w 0x178429f85990735 0xb1243fc50510fb 0xb6437d48818522 0x1fbc21848838e06) (w 0x214e4298504910b 0x924443c7f90569 0x1664054839c9113 0x10da445c5e10a7e)) (q (w 0x21a4218488d86de 0x1edc2d08430911f 0xab433286c90292 0x145428b83f30752) (w 0xb941ee81a709fa 0x1ede430846508c6 0xea627e83a90a29 0x140a3dbc7b710b1)))))) (q (q (q (q (q (w 0x13c436c48918faa 0x16262d985889127 0xa4a2a9c5430aa5 0x5a416482c704fa) (w 0x225e16c839a912b 0x10da44cc0a30c89 0x1ffc2f0489b86c6 0x141244fc3a3113b)) (q (w 0xe72450c53f0bc2 0x1414451c5e5104e 0x2a41ee8273114b 0x14dc29a8000914f) (w 0x14de44585008a6b 0x69c36c488b87ba 0xb0a3dbc7b71153 0x138a455c20703fe))) (q (q (w 0x112c36a830506c6 0x178428084970932 0x166429e853f0b06 0x1b3416c83a30b2e) (w 0x17f40af8436915b 0x1394271823906c6 0x140413984970d7e 0x14fc2d585e10a0a)) (q (w 0x1b542cb85990a7a 0xf7416c87af0746 0x1b1445686cd0152 0x1edc27886c905e2) (w 0x119423182e50152 0x218442c81a707ba 0x13ac1a384a889c7 0x43409d47b789ca)))) (q (q (q (w 0x138c0d386bc821b 0x22b627886e489c7 0x22be3a084990e91 0x22c637082d90dd1) (w 0x1b32459c2731081 0x69c36288b585b2 0x22e601682e0916f 0x22ca45dc0a90d79)) (q (w 0x1af4459c0a904ba 0x21840d383dd117b 0x166445d83a2917f 0x14fe28085e10a7e) (w 0x1b6c24c852d0de1 0x14b435f48bb8dd2 0x230636684990daa 0xbc445b81a70a7e))) (q (q (w 0x150c2b7453f87ba 0x14de24c85368adf 0xdbc29e85830609 0x140437885dd08ee) (w 0x1b6c45d88b10a5a 0x21822eec3dd0dc2 0x14fe45f84e30a7e 0x1afa45bc865086d)) (q (w 0x1b6429188bb917a 0x14f42cb839c917b 0x10dc461c5ab117f 0x157e2af81c6918b) (w 0x1662463c36f1189 0x228c28047ab8f56 0x23260d386c49147 0x160a2c7c58f0645))))) (q (q (q (q (w 0xb6418285010f7e 0x192c23b836f0932 0x232e1ee86530cb6 0x173a3eac7d50a11) (w 0x13542d785cf8ba2 0x219418248cd886e 0xdbc16c8477086e 0xb6423b8304919f)) (q (w 0x1e9428f87a091a3 0x235616c839e91a7 0x174a46bc7b50b05 0x150e2be84d50a86) (w 0x92a036c02100d9 0x17442c348d98152 0x226246dc54f0b0f 0x1dc0fc48998152))) (q (q (w 0xdbc1ba860491bb 0x238602585fc91bf 0x238e07a87a7086d 0xe7c472c7ed0a95) (w 0x23a60d386d691cf 0xa6c28b453f8a7e 0xf7427888bc91d7 0x22f60d386c9034e)) (q (w 0x23b61ce88e501dd 0x2362477c8e50739 0x22f443048f1831e 0x138e47484e30a7e) (w 0x1afa29fc8a10b31 0x13c43644861834e 0x22f627886fe9143 0x15e42a6c5d70a99)))) (q (q (q (w 0x23d615c88f381de 0x92247bc8930d91 0x21aa29ec53d0ace 0xab428e456786de) (w 0x23ee05280f491f3 0x140a271c4e310b1 0x13c43b648fd84e6 0x154440a824891ff)) (q (w 0x236c079481581de 0x7600e80149203 0x240e36483fb0db1 0x24160ec82a70a39) (w 0x1bd2483c56d0491 0x13c43d2490989e2 0x243602c80869217 0x21e2487c4f10e99))) (q (q (w 0x24461ef87db8fb6 0x3fa489c3c509f9 0x210248ac84d02ca 0x1e2248bc279015a) (w 0x17c364491989e2 0x2b444f884a9237 0xf74441864704f2 0x24760a7888e9097)) (q (w 0x25c1ce491f84e6 0x1b22490c13101fe 0x175c2cc89210766 0xf7427885050bc2) (w 0x248636386d904e6 0x1fec42582f11179 0x13dc48a89210dfa 0x32c12a829905a6))))))) (q (q (q (q (q (q (w 0x248644382469097 0x47a2b4c5690499 0x9941308095003a 0x3fc0808179055e) (w 0xf741f1864d109a 0x514447401d87a6 0xafc427492384f2 0xe6a427c6fd0c9a)) (q (w 0x2542cb87b31106 0xabc2d582650bbe 0x40409f81790862 0x193a132c84d01fe) (w 0x14b446582f109e2 0x248c42782650c8e 0xb9412a801d123e 0x7620184f705a6))) (q (q (w 0x74132c0d31141 0x1264280401d8db2 0x212c00e86648f67 0x1040c981a70356) (w 0x247a00ec8e909c6 0x1794280484b87fa 0x1c0c2d9884f8932 0x232e1ee84310b62)) (q (w 0x74291884b10c1 0x21fa48fc8e907ba 0x1824033832105aa 0xdbc1ba88190e7a) (w 0x177c2d5843706c6 0x1bfc139814f10ce 0x138c231891f0ed6 0xf7400e85230a3e)))) (q (q (q (w 0x1cc486486791d2 0x7ac131827e921b 0x98e04481210236 0x20c48fc4f70209) (w 0x2496152851c8107 0x9fc08e810b0cc9 0x20c0458065124a 0x243400a826300ee)) (q (w 0x20e2918193109a 0x2412131c0650c85 0x22c04381ff03da 0x20c0f6c63f04c6) (w 0x98e0ad813f0326 0x17dc15680cb0279 0xd4c1ae83ef04c6 0xcc4192832f06b2))) (q (q (w 0x104169830305fa 0x98e0b1813f084e 0x24161e6806b0209 0x17f241dc3cd1075) (w 0x17d4302884d120a 0x138c02082d30326 0x21360b1815b027e 0x249616981931075)) (q (w 0x194a493c3cd0209 0x175c2f085090932 0x249c04b839d0b32 0xf742718067124a) (w 0x42c09c492791d2 0xd7448680150f96 0x192c3e5c35906a6 0x213449382fd0cda))))) (q (q (q (q (w 0x104169819304c6 0x138c00e886708ca 0x56c09f88e904e6 0x1f2e16987ca84c7) (w 0x1f2e3e5892505f9 0x98c32d867d0c22 0x64c09f815b02c6 0x147c271804105a6)) (q (w 0x196a131c867003a 0x21362718927124a 0xf74426853f10f1 0x126433a484d91d2) (w 0x16642eb85e10a12 0x5dc33e863f10f2 0xf74271884d02da 0xdbc488484d91d2))) (q (q (w 0x19f4336863f124f 0x1b52494c16d02ee 0x2324043836f00ca 0x175c2ab811900de) (w 0x21e405689110b32 0x20a2abc27307ba 0xd4c1ac804105a6 0x24a42ab81ed06ba)) (q (w 0xd641a9835d07de 0xbf41988325065e 0x1041698193109a 0x147c433842708ca) (w 0x23a413984e3003a 0x1794282408384c6 0x159a2abc5b303db 0x23a413988c907ba)))) (q (q (q (w 0xe6c16c87848b33 0x10dc2d585df0b2e 0x1664308874906e2 0x7b22cbc8e907ba) (w 0x59441d41ed84e6 0x16cc2ce88790cb6 0xb4c0c9867d03da 0x23e42fb41ed87ba)) (q (w 0x10c421b83f306ea 0x7b42ab83dd0b62 0x9cc13180830b2e 0x147c43383dd08ca) (w 0x20e27188e9003a 0x119428e82ad0cd1 0x9e4492864683db 0x98e47484e3109a))) (q (q (w 0x148c041886703d9 0x20ec32341ed803a 0x4fc131860102b2 0xfcc1ac88cb05fa) (w 0x219c041870b03da 0x138c02082d30326 0x74291851f11d2 0x144c12a408390b2)) (q (w 0x34c1d941ed875e 0x7b61e281ed04c7 0x98a2abc14f119d 0x7b40414597878a) (w 0x199a00ec4e3003a 0xf143e386e90aae 0x147c29186f10db6 0x223a041c3dd0dc2)))))) (q (q (q (q (q (w 0xfcc322827702b6 0x7b606683b3122a 0x100c0a788750861 0x64c45881ed0cce) (w 0x1bd41ee804105a6 0x177437441ed878a 0x1b8c172808303da 0x7447484e305e2)) (q (w 0x19143e585fe8107 0x53c0ad81630cce 0x1041698193027e 0x16cc42786e883db) (w 0x155e1ee84310b62 0xfcc278851d0de9 0x1b9437181ed0aae 0x155c1fe8667055a))) (q (q (w 0x1bd428f86f103da 0x1b8c474846509e2 0x7404186e509c6 0x1b6c291890883db) (w 0x20c00e86e503da 0x20e45e870e803b 0x22820f6c9090dc9 0xd6428a86d9078a)) (q (w 0x13f41e283cd05fa 0x118c02082d3034e 0x7600e84e308ca 0x2a4139883f0a05) (w 0x69c36544e38932 0xd6417e83c70aaf 0xb4c27e83a90a2a 0x7423284630082)))) (q (q (q (w 0x21f428443a99152 0x23cc15d446585b2 0x9dc0a982ba8b33 0x16761f3891682a7) (w 0x16c616c87ab0735 0x126428145dd8932 0x175c2dc84508bbf 0x59448247ab8bc2)) (q (w 0x22a429085568f97 0x9521d4c01d0752 0xf9c45245578196 0x213613c80ad1077) (w 0xd1e275834709c9 0x38a104c2090101 0xe72427c011001a 0x8b43d8485987ce))) (q (q (w 0x38a433c2c50592 0xc2a43ec0050006 0x210c2dc487190e2 0x229622c85031087) (w 0x762454c40b0761 0xb1c16281eb04f6 0x60414048c98302 0x233e20283b09197)) (q (w 0x1462474c0d90769 0x76247cc29b081a 0x1462484c27b04fa 0x154c0764915882a) (w 0x23be47780ec922f 0x2ec06087fb0cd1 0x2496051883a8ff7 0x95a46dc8db01d9))))) (q (q (q (q (w 0x1102494c03f0082 0xd6c25f492b87e2 0x24be46b8306925b 0x6ba2e6c5d70b99) (w 0xdc0814931840e 0x95449489309267 0x24c606983b504ae 0x40c080817b016d)) (q (w 0x6bc0058003006e 0x24d612b8255040e 0x24de05682790499 0xb1c16482971211) (w 0x76448488809273 0x220649c822f0446 0x16e249dc89d0a0d 0x210c22945b98bae))) (q (q (w 0x210e40d84508baf 0x20da49ec8b1073d 0x24c6498893f81a6 0x25061be840b088d) (w 0x250e1c483ed0891 0x251620283eb0889 0xa6c28b84d9058d 0x7fc06781ae89b3)) (q (w 0x251e12982550326 0x94a4a4c06110ad 0x118614d851708c2 0x229616c84991149) (w 0x252e0ec822d1271 0x95a4a6c56b126d 0x34c231c3b508c6 0x16ee2e885ba929f)))) (q (q (q (w 0x7e081801f01fd 0x14ac2e8c47909f9 0x16162e6858492a3 0xa4a2e6c1ff058d) (w 0x254e16282c9045a 0x7624aac0bb04a9 0xb241488297045e 0xa440ec4957858a)) (q (w 0x256e14d825292b3 0x204247cc52911f1 0x1f3426a48118402 0xdcc18547cd8a02) (w 0x629c800092bb 0x14e614b85cd04a5 0x6ba03ec07d0279 0x145c12984b9096a))) (q (q (w 0x1736155881e827b 0x94a40fc3e70a09 0x10341d9495f8416 0x15f62bf857c92c3) (w 0x9624b1c28d056d 0xdcc26a496583fe 0x25a62e6825492cf 0xa024b5c0ad10b1)) (q (w 0xb1a140c1c903a6 0xada4b2c29712ca 0x14524b6c4990faa 0xf1c400496f88be) (w 0x1e4413b865492e3 0x25d606587ea92e7 0x25de3a582d90f0d 0x130201dc03b0411)))))))) (q (q (q (q (q (q (q (w 0xb4c1804209892a 0x12f624a84bc8603 0xbfa17dc2d305f5 0xb4c17e42ff85a6) (w 0xb8e16882e285fb 0x6ba170c2d105c1 0x125425f41af8326 0x12a624984a8897f)) (q (w 0x20c20cfc191033d 0xb4445c44c1892a 0x20460c888109063 0x25c245cc4951259) (w 0x123c252492d8a56 0x128e24784a2894b 0x12ca16ec2cd05b9 0x1aec41e44b38922))) (q (q (w 0x24360bb890c907b 0x20e2404c3c11011 0x5cc4a948398456 0x229623b88a482e7) (w 0x252a491c3e31245 0x15840e3494b82fa 0x15862c58322838f 0xc8a2c5c58d0645)) (q (w 0x164c191458d8b22 0x15762f5855c8647 0x156a2a8c5b30aa1 0x17642b0455b8afe) (w 0x15fe2ed858a8ac3 0x71a2c0c5d50b01 0x169c2c641c78b92 0x15562b985548b17)))) (q (q (q (w 0x522a3c5730a8d 0xcb400a45738e5a 0xb461688014865b 0x522c6c68f0029) (w 0xb2c00a45918e56 0xb4e16980148597 0x52193c3270029 0x1b0c00a43338666)) (q (w 0x169e39180148b27 0x522d9c7130029 0x1be400a45c98e2e 0x176639a80148bab) (w 0x522edc7390029 0x1c6c00a45eb8e62 0x1b0e39380148d1f 0x52313c6270029))) (q (q (w 0x1b7c00a46f98e3e 0x5630180148dbf 0xcda009c013066d 0x3c19b40098012) (w 0xcde3578572801f 0x16422b9c18d0b19 0x1a44165458d8d5a 0x164634285928597)) (q (w 0x16ca2c9c6a50b4d 0x1a642e445a78d2a 0x172634685d48b67 0x176a2eac6b70bb1) (w 0x1acc2f545d98d76 0x17ae34e868e8bb7 0x189a301c6a90d85 0x1a8437c46278c3a))))) (q (q (q (q (w 0x1a4634486de8d1f 0x136200ac5fb0029 0x3142e444d98a4e 0x31416845fb819e) (w 0x7a40cf46ad819e 0x33c12a46af837a 0x12644b346c3827a 0x12b437546df8432)) (q (w 0xb643a646f98de2 0xb4c18e47138f12 0x1ab606280cf0d5a 0x1c5e13982770c89) (w 0x6f412982a51021 0x1c6e0d3847d037e 0x172c38fc7bf0bbd 0x33c06285908e47))) (q (q (w 0x33c06286908e4f 0x1cb60d384688e57 0x2562398c29f058d 0xb241628221045a) (w 0x1ce60b0888c8e6b 0xe8a4a9c7b508a5 0xdbc18549598146 0x239647283a292cf)) (q (w 0xf7c051897181ea 0x22de45b830a92f3 0x8b6116822103b1 0x25ee1b4836d0645) (w 0x174a1fcc3f90861 0x35c04a497d8aa6 0x25fe14c8254812b 0x108428c498181be)))) (q (q (q (w 0xa6414d86809307 0x261e1ea83f8930b 0x262604d80bd01dd 0x1eea461c8c30861) (w 0x1614185498b85da 0x3c00985c88b0b 0x1cc046498d8012 0x26461b68436931f)) (q (w 0x264e0c784530d45 0x11424cac0df0cd1 0xb3439087330932 0x26661ee8436932f) (w 0x266e24785030f31 0x26763ae85df0ea5 0x14624cfc2cd0735 0x170c25249a1855a))) (q (q (w 0x12960f1848f0ac2 0x14622cac5610b29 0x3642ea45c38536 0x123c28049a381c2) (w 0x77e0ef8508934b 0x14024d3c26d0a09 0xab44c149a9893e 0x26ae14d82c29307)) (q (w 0x7f60fd81fd0255 0xad24d6c2ad0cfd 0xc2a4d7c26d050a 0x78c0ef49b186e2) (w 0x78e384898c83bf 0xb4a4c6c48f08a1 0x3c2f549b38026 0x26d63b480130012)))))) (q (q (q (q (q (w 0x12ca432c8650615 0xa3a259c50d09de 0x3841da428f8ae2 0xa1c259457185e6) (w 0xa1e2bf85590b8e 0x12ce2a685790569 0x15fe29387b10a31 0x149c11787b10a2d)) (q (w 0x19fc20187a48b8f 0x26e6201888e936f 0x26ee28f84b50a29 0x26f61f1827710a5) (w 0x19ba4dfc8910569 0x10c24e0c75f0842 0x37c3f547f78fee 0x271624c84d49387))) (q (q (w 0x230a4e3c3dd0861 0xf8c21849c987ba 0x8bc11181d89397 0x27361ba87cc845f) (w 0x273e07a87a70869 0x21da432c8650859 0x8e416449d187ba 0xbb417989b293a7)) (q (w 0x4c00785da9367 0xb7c19049d58f2e 0xb8c18e42df870e 0x17416f49d7901e) (w 0xc7c011831680bb 0x2766171831685bf 0x12f24edc3dd1199 0x146428a89dd841e)))) (q (q (q (w 0x27863fa843093bf 0xede17980e1076d 0x8940ec82a70a2d 0x1eba112c4eb0462) (w 0x12c4d842a787ba 0xb5c24f84509363 0x127e3df89a885af 0xb3c16683050e21)) (q (w 0x278e20084349353 0x11a24f2c54b01dd 0xea628584670752 0x117c4f3c35b05fd) (w 0xd641d782fc88bf 0x14b427e49e9807e 0x190a4f6c48513d7 0x2c436386d707ce))) (q (q (w 0x3fc08180550b22 0x111a4f7c3cb003e 0x12b43e749f186f2 0x4e4106807e93e7) (w 0x4e6204807f8276 0x4ee1bc83830026 0x110a09cc32f0271 0x836009841307e2)) (q (w 0x1fc207841511ed 0x4ec09c820d064a 0x19c2c880910162 0x7c07f810300aa) (w 0x1fe1e486d30196 0x952048c4bd0a2d 0x13bc367413984ca 0x4e609c86d88277))))) (q (q (q (q (w 0x82c28b420d8a42 0xf427781af0db2 0x11fc367825304aa 0x8361e4820d09fa) (w 0x1484132c4ef0db1 0x19c393810287e3 0x52c32185fd1292 0x252439349f58286)) (q (w 0xd7418049f78206 0xc8418c808708fe 0x34c067802b004a 0x41408180670e4e) (w 0x961e4838f00ce 0xf9c18cc96d0d99 0x190c36386bd04e6 0xa0c49686d513ee))) (q (q (w 0x83436b866513ea 0xc621aec3c900fe 0x3fc4f780b10e2e 0x18402a87270b22) (w 0xa0c49686d506ba 0x83436b866513ea 0x17f410c83c900fe 0x9649686d5004a)) (q (w 0x99203fc3590601 0x13f423f86cf0536 0x9435f852f0792 0xbc44744025841a) (w 0x994367420d9262 0x12ac23784ce8633 0x1b64290851709fa 0x178c141828d0b9e)))) (q (q (q (w 0x12641f3850912da 0x1b5c13b86cd0d8e 0x1afc49686d50432 0x190c0c285fd030e) (w 0x4fc0b8866502f6 0x1b52012c0250792 0x166c23c85cf0dbe 0xf9c279839d0d9e)) (q (w 0x24c21aec0ad08de 0x27be069896d88c6 0x1b341ae89f58d92 0x1b141e584fd0d7a) (w 0x5ec32186d7004a 0x61c35f81850bfa 0x27de16c887e86bb 0x1b321aec35d0d8d))) (q (q (w 0xadc2bb87bf0bbe 0x1b6436a828d0432 0xd744fcc5210a56 0x190c2fe86bf04ee) (w 0x5ec0c281870cca 0xd7636b813f02e2 0x190c1f3889f0a11 0x164436a80b10932)) (q (w 0x24d401b82d912a2 0x25c12b86cd0d8e 0x1a1439380ff0206 0x227e35e82730796) (w 0x16161b985850dbd 0x254449ac4f30d9d 0x1b3416c85850daa 0x27e427e846f0d8e))))))) (q (q (q (q (q (q (w 0x11402c85fd0296 0x177c36a414b8796 0x209c4a885e50d9a 0xf9c279839d0d9e) (w 0x25c05986430d8e 0x1b24332814b020a 0x227c00f80d30196 0x1b141e586bd04e6)) (q (w 0x52e1ae86d7004a 0xb6444fc843073d 0x27ee41383a093f3 0x27e24fec4510b7a) (w 0xd741e58105012e 0x1b3436b86d50932 0x13f24ffc0250d8a 0x1b1a500c3cb0a5e))) (q (q (w 0x11bc50049ff93fe 0x52c35f89ff1407 0x171e25a85c693ff 0x171c1178295128d) (w 0x1b4c342814b0d7e 0x281622f8514928f 0x251c503c29b058d 0x1afc4ff853106ba)) (q (w 0x13cc36449478296 0x27fc4a8813a9413 0x251e1e589470db2 0x102c4ffc03905fd) (w 0x253a505c3b3076a 0x52c35f8a01077e 0x253e09d84f10d92 0x1afa506c0d304a9)))) (q (q (q (w 0x1162501c14b1406 0x27e42c182430f6a 0x219c2fe83730616 0xb6429486850da6) (w 0x2b43214a0f8932 0x12ec508c90913f2 0x14a434286d30a2e 0x284c14f8a109427)) (q (w 0x1b542468499141e 0x1b3436286850da6 0x9450086bd09b2 0x251c022835d0dae) (w 0x1b64501814b0d7e 0xd4c1d84025929e 0xd762b7824c8297 0x10ca012c0250d8d))) (q (q (w 0xdc08044d98f82 0x9cc2ef494784ae 0x280e3d58508929f 0x28461398a0f8932) (w 0xfcc1fe82630d91 0xf8c13c888e9427 0x285e2018922942b 0x10c42d587ed12d5)) (q (w 0x1fb443c4a1987ba 0x25d43324a1b8b56 0x2876364890307fa 0x17f405980590209) (w 0x19940a2814d0c86 0x287e09f87270196 0x1184067820b035d 0x23ac27e825504a6))))) (q (q (q (q (w 0x4e609c8a218a46 0xf7444782411185 0x252c0a685fc9447 0x1b4c50b86431446) (w 0xa4414b86c70d0a 0x1b5c14c86650806 0xa6c36c80250d96 0x2c42c8494b8272)) (q (w 0x3fc00f85fd009a 0x190c50f814d0206 0x100c3638a171446 0x1b2c36b82990cca) (w 0xafc14d86d9004a 0x1b5a09cc1391296 0x287e218894b87ba 0x1b5c1ee82730a09))) (q (q (w 0x53c50f85ab0f7e 0x1afc01286cb0d8e 0x34c1da4a1f8272 0x1b2c5098a1e9447) (w 0x1f1c1324a13804a 0x32c1da801d0d9e 0x224a50fc0cb04ae 0x287c36480cb0fca)) (q (w 0xf7c0ad88c2944b 0x25c2c880b10c86 0x7c08180ff006e 0x13f2513c0cb143a) (w 0x12144818a298a3e 0x16ac36286d50862 0x24443f6837106ea 0x190c2fe83df10f2)))) (q (q (q (w 0x289c09f816502da 0x284c3328a1f144a 0x9436581390d7e 0xdd426a41398d8e) (w 0x287e29d80709427 0x23322a3c54700e1 0xbfa512c21906ea 0x289e1da83b306b2)) (q (w 0x1340b680c90205 0x12b6256850c8193 0x4124f9c37513e5 0x1af2515c0ff006a) (w 0x21ec28441398272 0x28b61e6813890f7 0x1b5c363884d0d79 0x1fb445a839a945f))) (q (q (w 0xf7421685ab116b 0x1f940ff89089463 0x199449c82c50196 0x240c1fe85230536) (w 0xf1436486c71462 0x1b5c517864302f2 0x1b2c34286d306de 0x28b43628139004a)) (q (w 0x28be23c893483ff 0x14b4342829b0d85 0x1b0e1e286c91126 0x1b52518c27d0581) (w 0x7fe09c81ff0d86 0x11a2361c15b1221 0x10d2519c467003a 0x155a51ac14f07fa)))))) (q (q (q (q (q (w 0x16ec22a4a378552 0x1b2251dc59b1473 0x28f609c83c5126a 0x28fe059805901f5) (w 0x9436583c51439 0x147c1124a1d8272 0x28bc27886d9096a 0x53c2fe86d50cca)) (q (w 0x10c41b1837106de 0x287445a85ab085a 0x1b2436383dd147a 0x7fc35f86d7078a) (w 0x1b2c09c8a2d0d8a 0x9634286d3004a 0x1b1209cc20f12bd 0x97435e41ff8782))) (q (q (w 0x22d6012861f044b 0x256250ec35f0979 0xf40d7495985b2 0x28be12a8139145b) (w 0x95251ec8eb12b6 0xa6c1d5c5190756 0x256c2308a2e9483 0x1186291829b11d6)) (q (w 0x28be13d822d1129 0x133e2558213099d 0x1af4120839d0d8d 0x10c42d587ed111e) (w 0x219607488649487 0x13f2521ca430dad 0x252c3634a45879e 0xf74363494b9486)))) (q (q (q (w 0x291e23f813a9487 0x1b1a524c2f1062d 0x1f0a215c42b1146 0x39c460842b1486) (w 0x1b5c012861f1296 0x28bc0b9442b916a 0x554321842b02e7 0x524332815f0bfa)) (q (w 0x1a14012861f1296 0x10ae45a86bf0da6 0xb1428d82051211 0x22d644a81690542) (w 0x187c112c2250d7d 0x3a441248c1804a 0x12643e748b7916e 0x28be29185189297))) (q (q (w 0xa6436c84030cc9 0x37c12a4a438536 0x240c20186651497 0xfcc5218a2f0db2) (w 0x2572215c8c10856 0x27e436248c18096 0x11bc23f86d70932 0x254427e86d50d9a)) (q (w 0x13bc36486cf077a 0x2a414d86d909e2 0x10ac365852f0d8e 0x240e35e80250c3e) (w 0x179422c823f0a05 0x11662cd88270b76 0xe8c1f388c90c85 0x123416c81ab08b2))))) (q (q (q (q (w 0x2a434286d30d8a 0x240c129846f0d8e 0x1b3424c84fd0986 0x1af421586cb0a5e) (w 0x1b6452380250c3e 0x1b2c29784fd08c2 0x232c29c41ab8856 0x6bc0e481d31156)) (q (w 0xf40d586d508f2 0x14bc27e825504a6 0x6ae481842b0d96 0x94c01e813d1125) (w 0x1b24481868504aa 0x10ac365852f077a 0x11dc22c839e827b 0x2a436682d90932))) (q (q (w 0x1b2c36383c70d8a 0x9430f86bd0856 0x1b5c0d5813d0daa 0xf9c49d8858827b) (w 0x187c09e82248357 0xb641d14025804a 0x8962388452827b 0x77e13a81df0575)) (q (w 0x1112215c38d088d 0x5544bc44598a5e 0x14e647280ee88c3 0x215a42cc18708b1) (w 0x120417f485780be 0xf744cf48ab8916 0x232e05080ee9193 0x28e05183df0745)))) (q (q (q (w 0x239639784870d81 0x1cda481c9fb120d 0x27ee290897989e2 0x21624cfc3e7133d) (w 0x205c12448598796 0xe341dd8440902f 0x15162a280709487 0x2762523c0ad0491)) (q (w 0x13c438c49d985be 0xdfc2234a4d878a 0xecc1ac83b4949f 0x5b403280fa94a3) (w 0x29561e983a094a7 0x1cba52bc5e70a09 0x53c2184a59932e 0x29760a4843094b7))) (q (q (w 0x1b7252fc52109f9 0xeca530c721129e 0xed2531c3b1007e 0x126449d4a65807a) (w 0x1c8413988c907ba 0x299e39986dd0e2a 0x265a534c16b0889 0x1cbc2cd84770b76)) (q (w 0x1ccc39084b51192 0x235c4cb4a6b8752 0xb3c3908477060a 0x147c4bc48d7859a) (w 0x29b61b1842c92f3 0x3ba537c1470569 0xe7a473c2cd11ce 0x121c27e4a71902e))))))))) (q (q (q (q (q (q (q (q (w 0x91a53ac52b14e7 0x13cc3924a7784e6 0x17a62f4850c94f3 0xec253dc1950381) (w 0x1ac4984a7d85fe 0x282a498c0d30ffa 0x1b040698257034e 0x29fe0d381bc9417)) (q (w 0x33c02ac0550205 0x251e06789469503 0x232246bc36f11ad 0x2a0e39989971036) (w 0x1bdc09c85231171 0x1b045338a330fe2 0x11bc23884fd0e4a 0x235c38883cd1506))) (q (q (w 0x1c54533c4c30e42 0x11e44bc84fc9507 0x29ac39b49798e4a 0x25e41e68711149a) (w 0x13cc39284790e2a 0xc82526ca830e5e 0x122c03585ab14da 0xf7417f81af0fda)) (q (w 0xd64494801d1192 0xecc1da873307e6 0x283410383c501a6 0x95c38a8a4d0e32) (w 0x2936526871901a6 0x10f408189311415 0x1c741e583b309fa 0x25b2498c0d3149a)))) (q (q (q (w 0x102c49489311156 0x1c741e583b3076a 0xe7a498c0d3149a 0x265c472496d859a) (w 0x5ec32448e588de 0x25c0568a0b81fe 0x1c424b6c3cb12da 0x4144a48045060e)) (q (w 0x29ae16682cf02f6 0xb3405683e70741 0x19240598a6a8743 0x33c06282cb0742) (w 0x16f42c4882712da 0x1ccc1e5846f11ca 0x1c5436e8a4d0e3a 0xe844fd84fc8743))) (q (q (w 0x1c741e589310e32 0x34c41943a1949a 0x8c01581008c93 0xe601c8a228dbb) (w 0xb8c28983290849 0xbb408184fd0262 0x9541d9830f061a 0xc3606986dd11d2)) (q (w 0x1c7429083cb0881 0xe6c39b83d30852 0xb3c1d384f107e6 0xb3e1b18715059a) (w 0xe84187c6dd05c1 0x1c7446487328653 0x2ec19483cb084b 0x162441389a9059e))))) (q (q (q (q (w 0x1c6c36042cf8e2a 0x8c39784f30e4a 0xe8439482e111ae 0xca627887370e22) (w 0x1c94214c95114b1 0xca438e83cb09e6 0x10a2167c2cf0b7a 0x1fb438a84250796)) (q (w 0xb3c53c85a30f6a 0x34c1e2830e859f 0xb3e1d082cf0e32 0x1b7418688090595) (w 0xb2e1d083cd01a6 0xe7c4cf80971415 0x1cbc4cb85bd104e 0x34c165892d0e66))) (q (q (w 0xb3c1e68715059a 0xc362798718859b 0x25e438c4329859a 0xb3c1e68329059a) (w 0x178c53086f6859b 0x265c38e85bb1402 0x1ccc166872f14ce 0xb3c194872508fe)) (q (w 0x80445c42cd8e2a 0x6fc3f8846904a6 0x1c44290806b034e 0x299c23b871d0d82) (w 0x1c8427e87150986 0x1cba167c2cd08de 0xb3e39282cf12f2 0x1c6406987fd061d)))) (q (q (q (w 0xb3e1d08725059e 0x1c4429582cb0619 0xb3c23884730e5e 0xb3423784fd0e42) (w 0xb3e23987208597 0x20c40118a7f0d81 0x1c9423783a105c2 0xb2c1e68711059e)) (q (w 0x1ac0814023859a 0xb3620685148597 0x94a167c5270fc5 0x120c23542e1834e) (w 0x18c0de430d85e2 0x9cc15a430f8906 0xe86279877e8653 0x1ec0d444258ec6))) (q (q (w 0x2cc2d941a985f2 0x81425f44298162 0x168e10d88028b13 0xf7c43c81451109) (w 0x1c461ee87c48def 0x238cc16110bd 0x189a057c09f015e 0x18dc004800f0026)) (q (w 0xde41c1800e8e37 0x1e5c00489d486f3 0x5060a088ca8e43 0x6ea392c2791089) (w 0x6ee02d819d0452 0x1f1a394c18f14ed 0x13c434d47e3878a 0x17c3414803878a)))))) (q (q (q (q (q (w 0x15ce01a80c50ae6 0x20c60bc80ff020a 0x2116320885b0d0d 0x1a7c35a88031062) (w 0x63c291852f0d72 0x9cc44387289063 0x1a2c0a7828d0d0e 0x3fc0b2884490b7)) (q (w 0x200c42d8661031e 0xae414182549007 0x19434148458afa 0x289a42dc2190bf2) (w 0x217e035848100a6 0x25c41888030d69 0x9cc41187289007 0x25c07f813f0d0e))) (q (q (w 0x1a2c27b885b0d6a 0x147c35880971062 0x1a8a411c8030d72 0x1a4c34b83dd0f5e) (w 0x208c080818f079a 0x1ae428f86b10d6a 0x1a8a3d7c0971006 0x9dc42285e70bbe)) (q (w 0x216c09f817b0c82 0x1ac435a810101fe 0x1ebc34f83cb0a56 0x1ebe04b88310d16) (w 0xf8c28484cb0865 0x8642fc81770c82 0x147c34f86b107fa 0x13c415d86b90a42)))) (q (q (q (w 0x15bc3fa85770bce 0x1ca4139856d1026 0x4fc069869b0d6a 0x32c3308573020a) (w 0x15b22b9c8310d16 0x1ad439483dd13c2 0x1a7c34b814f07fa 0x15cc1e283cb0d36)) (q (w 0x32c33088310d16 0x15b604b87af0d0e 0x12042b9c4f30d4d 0x12ce25980ee8bf3) (w 0x1a0a330c4ef0d4d 0x1ae22b9c5730902 0x1eb44c946618cc2 0x20123d6c6a30932))) (q (q (w 0xb6422a47af81c2 0x95a402c18f1007 0x38a411c1a5019e 0x40a049c1a50126) (w 0x13c0d440e38072 0x20c624386828353 0x10da422c3dd0739 0xa6c41a485b86e2)) (q (w 0x11a41ad82fc906b 0x33c02980fa910b 0x173c25584cc910f 0x1a1c12e87289193) (w 0x235e0ce81c09197 0x13f2472c4b50751 0x15bc12345738ae6 0x25b61ed89909263))))) (q (q (q (q (w 0x1a8a4bcc2690585 0x225a4c8c693100a 0x84c4bc49939036 0x92c2b6861a92f3) (w 0x15b6343818f11e2 0xfa21aac3550891 0x69c34143e98676 0x13c435c829b04a6)) (q (w 0x23924cbc4f30d4e 0xf342b948e588f2 0x94c46585110c36 0x17e40d3856f0752) (w 0x229434185e70d26 0x1a8c35a82730bbe 0x1a2c343818f0d2e 0x1ae447286b1132e))) (q (q (w 0x15ce27986a709e2 0x97427e83c50c35 0x17e62b9869b0d0e 0x1a7c4cbc3bd09f9) (w 0x15bc2f3850507ba 0x15cc34d85f90e52 0x20c434382730d2e 0x69c17f48318d6a)) (q (w 0xed412b806b06b2 0x1ebc06981010766 0x934341861b012e 0x14142f3856f1196) (w 0x13dc295869f07ba 0x1a5c35a82731062 0x15cc34d8687031e 0x4fc1b188249063)))) (q (q (q (w 0x9a424b82c909da 0x15bc2dd824d08ae 0x2a409e859f0b36 0x186c34983dd05b2) (w 0xf0435a86a30d3e 0x13f434b83bd078a 0x1a1c0c78235090e 0x1a2c29685730d36)) (q (w 0x210222bc6831062 0x253c35a483187ba 0x1a1c22b86b10d46 0x2642465c56f0bce) (w 0x264634b846f0916 0x115c35884771009 0x69c33048058d2e 0x9541d982570a26))) (q (q (w 0x1a8c40286928cc3 0x15cc34d84fd0782 0x140424c86a2900b 0x14bc35a869f07ba) (w 0x115c3588991100a 0x179c2b585bb0d2e 0x1a0c465868b0ade 0x1a7c1ee87ac8ad7)) (q (w 0x115c358852f0d6a 0x1ad2402c69708de 0x40404b824d04e6 0x217e34180d310be) (w 0x2014345825d0c36 0x1a6c0c7856d09f6 0x15ac34386970ae6 0x1a1c12e88f08adb))))))) (q (q (q (q (q (q (w 0x217a402c56b0d2e 0x63c402861b078a 0x15ac34385730d36 0x122c452869290bf) (w 0x63c22b86b10d46 0x1ae2452c6970d6a 0xb142d184ef052a 0x5e445282690592)) (q (w 0x120435389370c82 0x1a1c0c786ab031a 0x1ad42b6856b0d2e 0x636341885f0d16) (w 0x1a8c349882711a9 0x1a0c4c8848b0b7a 0x1a5c0c6861b0152 0x1fcc353418d8d0e))) (q (q (w 0xf7434987ad08e2 0x63c297869f054e 0x115c35885730d36 0x1a8c34b8683031a) (w 0xa9c349456d8d6a 0x13f41de83c10d3e 0x63c35186b50ada 0x115c35885730d36)) (q (w 0x19820c7c18d0d2e 0x186c1e2868301a6 0x1a6c0c7868b100a 0x1ca435a42a78ae6) (w 0x63c34582a70bf2 0x636343856b031a 0x1ff20c7c05f0209 0xd5c10442a7818e)))) (q (q (q (w 0x95a22bc4e509da 0x8c312456b81a6 0xa9e1e182a68047 0x1b7a0d4c0dd0351) (w 0xf9424f456d88ee 0x15ce0058a26893f 0x8a2fcc15b1379 0x11dc2c2461b91ce)) (q (w 0x2d400280b88b0b 0xc7401589d6816b 0xdbc24c887a8173 0x22344a985aa8c4b) (w 0x31c2ec46418932 0xc05b466181a2 0x13cc32a400b8016 0x1e42343c64f0d07))) (q (q (w 0xff43b7468b89e6 0xfec34046938806 0x1e32349c6930ce2 0x1a6e3b4869789e6) (w 0x18fa2d0c5a1074d 0x17d22fbc5f702b2 0x17d62fb8145029a 0x17de1ba83710e91)) (q (w 0x256a1aac3550889 0xdfc004469f834e 0xcec21846a38716 0x634000433b886a) (w 0x14d60c685348003 0x15922b1c18d0ac5 0x6342af4565831a 0x71e0c681c68abf))))) (q (q (q (q (w 0x1562143c18d050d 0x6340574559831a 0x6361b184ec815f 0x67a353c28d14dd) (w 0x12043bf46ab805a 0x1ad651987908d63 0x1ae63a783c50c55 0x97435387f9048d)) (q (w 0x4a40188000848f 0x2ac08a809d024e 0x49c0188128813b 0xfa404f80af0212) (w 0x15842aa85a5013a 0x10d419d834f0646 0x15d42ae84910862 0x1daa018c57b0fea))) (q (q (w 0x1924012409d89e2 0x53c12389210c56 0x27e2778755051a 0xbc402283070e75) (w 0x218c23681bd05ca 0x113c22581a70902 0xad44df86c70af2 0x1d4c04f81950486)) (q (w 0xa3428684ab0eaa 0x53c201875d09de 0x18aa04fc4f10e9e 0x943a787550c92) (w 0x53c04f888904ba 0x27e27784f1051a 0x2222055c4811465 0x180a057c25d0152)))) (q (q (q (w 0x14c035805f0ae6 0x8643ef4109878a 0xbcc243878f0bee 0xed4169860f0d6a) (w 0x2cc05881771392 0x4240808103012e 0x18cc1e280d3127e 0x12ac05587650caa)) (q (w 0x1bdc27784f10a1a 0x53c201809f015e 0x11443c340ab851a 0x71414384c7098a) (w 0xe641a780310386 0x10c421a833b07ba 0x15ec3da87f5130e 0x9415a88890aee))) (q (q (w 0x8c28684910156 0x53c201809f015e 0x1ac0e04031851a 0x121c3ad409f8916) (w 0xb6425284508157 0x2ac057c98707ba 0xcec1b2836f0f0a 0x1ed42018431086a)) (q (w 0xadc2f787f50bda 0x121c237825d0046 0x17c42be82b5004a 0x2ae0a7828d0062) (w 0x2ac084c4ef0e85 0xad4012848b0902 0xa3401885f10afa 0xf7431540ab829e)))))) (q (q (q (q (q (w 0x97421881158c76 0xa342f8857d056a 0x53c01885ef0fea 0xd2427341278806) (w 0x68c01682e30982 0xc8418f8533034e 0x1ac04f84fd037e 0xdbc0844129879a)) (q (w 0xd9423980ae8387 0x1d743a587910f0e 0x1ed40df81a70386 0x17b412e84310046) (w 0x10d41b181290676 0x49c20185ef0fea 0x84c15a80250156 0xc42f8857d056e))) (q (q (w 0x142c213814f051a 0xdc430940af8562 0x4a405780650e96 0x17bc3fa843506c6) (w 0x9405581270806 0x15f415b8213056a 0x53c14680310be2 0x2be158850b084e)) (q (w 0x6fc04583610075 0x181c273806502ee 0x125c26583710eb6 0xf74281864d0e76) (w 0xd8c09480af1246 0x109c28582b1086a 0xadc10980250862 0x17b43df85ef0fea)))) (q (q (q (w 0x2ac09381230806 0xc42f8857d056a 0x139a018c14f051a 0x44408f408b8412) (w 0xa60028029004e 0x5dc055c0650205 0x4461fd88c2815f 0x47e1fa83d51185)) (q (w 0x1a3a093c0530205 0x1ddc0098009001e 0x70e00083228253 0xeca0e2c15b1395) (w 0x840dc424381b2 0x2843264021837e 0x24bc22842478152 0xbce2e6851c850f))) (q (q (w 0x296a183c271148d 0x1204369433b87ba 0xa6c278879e8733 0x12541cc8a3287d3) (w 0xef41f4876887eb 0x13f21fac3f50eee 0xe6615e83f50732 0x1cb21fac29b0f3d)) (q (w 0x23c082444b892a 0x12644fe408f8206 0x13cc3b4446d87ce 0xfd2262c3c5094b) (w 0xe661cc878d09de 0x15621fac2d50745 0x148c28b449d893a 0x94c5168254898f))))) (q (q (q (q (w 0xe6424a84c68aab 0x1696277879e8aeb 0x11fc27e45758aea 0xe6417086d28bdf) (w 0x4a21ccc5750f1a 0x3ea2baca011466 0xf449945f18166 0x1ad60698102807b)) (q (w 0x1b7e36984810895 0x13543cb46978d2e 0x1bde109836309c2 0xb32394c0690641) (w 0x4cc08e47ad892a 0x10c404b867b027e 0xfbc1ee88410676 0x109c19a832b0eb2))) (q (q (w 0x1e6c0e2865904e6 0xacc2bd87f507e6 0x1bbc13f828304e6 0x12540e785170a2a) (w 0xe64384821303ae 0x22cc377411d8f36 0x1d641ee83990e12 0x1aac19041338f36)) (q (w 0xd8c1b78747079a 0x9cc37741c5839e 0x10dc2da857d0576 0xf741cc87090426) (w 0x210404b891e8d57 0x1aac09f86ef04e6 0x18dc03281bd038a 0x8f43ac83dd0266)))) (q (q (q (w 0x73c08e851f0f2e 0x1e6c1cc870903aa 0xc842e786f6823b 0x7161de8a5e8267) (w 0x13cc3b4811d0eee 0x18da08ec6df0f1a 0x297c1e586ef04ba 0x97437746ab8e12)) (q (w 0x1bde1cc8709023a 0x1e3437b84c50c6d 0x4cc3a346f78dbe 0xb5416c85e300ca) (w 0xf7450885090c6e 0x11c424c825d04e6 0x8f437787830eb2 0x73c27e851f0f2e))) (q (q (w 0x1ddc36f878d03aa 0x1e6c1cc87090d56 0x1e342d2811d0dee 0x9bc2b2411d8dbe) (w 0x13bc3c6413384d6 0x1bde5318a7c8d57 0x1e6a3efc2750ab1 0x47436947f987ba)) (q (w 0x20160b082b8823b 0x3ec48680b1066d 0x5840ad86370cb2 0x4d409b82fb0086) (w 0x53c31b867b0fc6 0x1b7c384813f02c2 0x125428a8517036e 0x73c0ea8399047a)))))))) (q (q (q (q (q (q (q (w 0x109c1958487072a 0xcc408e86d30916 0x4d624c879a8087 0x10d42d785cf09aa) (w 0x1e5c1f9836f0086 0x121c3c187470a2a 0x84c24a86d30916 0x1e0a021c11d08de)) (q (w 0x122c11d4135826a 0x73c08e804309be 0x1d6209bc1d50732 0x4d43cd88cd07ba) (w 0x84c09b874706de 0x10c26f879708de 0x215c19b4135823a 0x196427d808f0192))) (q (q (w 0x53c0ad86370cf6 0x4d4384813f02c2 0x75411e823b036e 0x47402184df039e) (w 0x14843bb40438732 0x1eb425240c98086 0x10c3bb80c9023b 0x2452021c6df0f1a)) (q (w 0x10c2d240c9855a 0x6ba021c6df0f1a 0x299201bc0370362 0x10417f41358082) (w 0x144c09882ae8083 0xf1408182550766 0xdc1cc81d701a6 0x1a6c02181d50dbe)))) (q (q (q (w 0x131427e40378dbe 0x6cc36f878d006e 0x22cc3cd40378086 0xef43ac87770ff2) (w 0x6cc27e86970ed2 0x1c2401b86370086 0x1692021c6ef0732 0x1d6445387770a42)) (q (w 0xdc31b80430f36 0x1e341cc87090dde 0x1e3201bc6d30dbe 0xcc41958575098a) (w 0x10e27e8495066a 0x228a09bc3e9058d 0x1e5c3c184990ff2 0x1254249803709ca))) (q (q (w 0x10c31b80a90f36 0x1da2021c7590dde 0x1ddc1de8181026e 0xdc2ce86590086) (w 0x1d643cd86ef09fa 0xf3416c87468087 0x229c3fc86371422 0x1d1c05489f8826f)) (q (w 0x1ddc1e583c70c6e 0x112c3c68471026e 0x13f402187090da6 0x1e0c24c87590dde) (w 0x125401b84e50f2e 0x1aaa021c79b0926 0x1e7c36981378896 0x6ce24a88eb0363))))) (q (q (q (q (w 0x1ddc3a387f908c9 0x126431b83cb079a 0x1e0c3ac825d04e6 0x6cc384879b0dde) (w 0x125401b84e50f2e 0x10e02184fd0926 0x1e7c3bb8a330d55 0x10c24a85230a5e)) (q (w 0x67c0b280288367 0x1b4c3a3809f120a 0xcd43c1849908ca 0x73c0eb827f006e) (w 0x21040568659012e 0x1e6c0d9870904e6 0x147c3cb87590dde 0x109c195833507de))) (q (q (w 0x1e6c3ac804307ba 0x95428983b28053 0x8940ca809e836f 0x178416c85b90e8e) (w 0x126423885091422 0x1c243cd8273006e 0xa401287830366 0x1e5c3ac83dd0dde)) (q (w 0x1e343cd80430a3e 0x1e342d284951466 0x1e7a014c4951466 0xa43bb8521026e) (w 0x16aa014c6d30086 0x14840d8403793a2 0x1bbc3ac88a70eee 0x1e6c0d987090086)))) (q (q (q (w 0x10b2014c0290c6e 0x1dda01bc2d9006e 0x1fe42164043823a 0xcc44ef83f306de) (w 0xb6422885bd0fea 0x126424587470eb2 0x1e6c23784870f2e 0x10c01487830902)) (q (w 0x10e01484810f1a 0x97408ec0a90a79 0x1e3402185a4826f 0x1b4c27a80290902) (w 0x1fdc15d40298052 0x13602681028087 0xc2c22a804514f5 0x6ce04c81c28363))) (q (q (w 0xbfa0e1c59506ed 0x85c15941cf9066 0x75e0b0832883ab 0x13a211dc3db086d) (w 0x17c2f8427f8726 0xace1e182ca855f 0xbee33387eb0de9 0x17320d6c1ad08d5)) (q (w 0xca6014829b0d1a 0xcae14282890abd 0x1752198c19304a5 0xa43d84335819e) (w 0x76601481d8866f 0x2252149c0290525 0xa43db43778052 0xe660148908872b)))))) (q (q (q (q (q (w 0x20421f4c0291271 0xa42e643ef8052 0x115601489568897 0x22232c02912d1) (w 0xa439a40098052 0x125601488668927 0x3a116c0290459 0xa4009400f8052)) (q (w 0x1296014857e8027 0x171a117c029045d 0xa444044c58052 0x13a601489b289bf) (w 0x22d20b9c02902e5 0xa42d144fb8052 0xde601483788aeb 0xbca2bfc0290d45))) (q (q (w 0x61c32840298052 0x2434842f382f2 0x168e06d82588b2b 0x180a2d2c0130ba9) (w 0x16f60048013001e 0x1656009800f0b29 0xb141648227066d 0x2400985908b8f)) (q (w 0xcdc2ba82c68b9b 0xb1414885748be3 0x4b404946378592 0x11940ec826704a6) (w 0x4b613985088127 0x99e004800f0b49 0x1696135826f0ac5 0x1b9a32cc2770c85)))) (q (q (q (w 0x188233dc62f0152 0x1a5e44c8617015a 0x1a6e37480a90c61 0x95a351c0650209) (w 0x17c2355c193109e 0x14a42e3827b04fa 0x17c6067880c8a53 0x1b4e05880b30d1d)) (q (w 0x156236fc0c10281 0x60429446ef8512 0x61c0bd86468a53 0xaa415181d88e13) (w 0x1d1e439839e8e6b 0x24a3acc2271461 0xa6c161821b044e 0x1da61ad85148127))) (q (q (w 0xc2a3bbc19508a5 0x225c33a478386c6 0x261412a478d8cda 0x1e5e06080bb0ff6) (w 0x7622e6c00f0b99 0x12c4269479b8522 0x134e0d181d88963 0x1e6a2d1c1a50b45)) (q (w 0x125c143479b852e 0x26c0538000850f 0x1cd408681d88003 0x840cf81b88137) (w 0x1e7e1bd8208821b 0x18dc1f4821b0731 0x24ea3d8c1790f5b 0x25ac1f387b784f2))))) (q (q (q (q (w 0x1fde27986ea8fc7 0x1fe6240888508d5 0x180a3fdc1a70fed 0x13bc375480d89e6) (w 0x11aa427c4811023 0x120442fc7f91252 0x219e1d283030fee 0x219a439c3c70fd1)) (q (w 0x21cc370851904a2 0xf2c07f48678a42 0x20cc3fb488182f6 0x219e37a8867110b) (w 0x199c15687fb04a5 0x219c37383fd0dea 0x17523fdc4f107e6 0x1fc244ac0cf018a))) (q (q (w 0x22144f487f70902 0x1bd4433852110e6 0x1bac47286f090cf 0x16ac3df84f30f66) (w 0x1ba406586670676 0x1bd444286f307ba 0x1fc2442c8670dce 0xe9c375889985ca)) (q (w 0x30417d43a789e6 0x22c424583a70176 0x16a43f687bd0736 0x1bcc1ee89c70b56) (w 0x1b9c442862102c2 0xbee3fd84f110ce 0xe9e0c0852f0f59 0x1bd436d869f0fed)))) (q (q (q (w 0x161217dc2fb09e2 0x4423dec2d90096 0x13cc3c9411187ba 0x1fee27987048fef) (w 0x221a433c52110e5 0xf34165488582ca 0x216e0b1885a8597 0xea2443c52b09f9)) (q (w 0x175225dc4810976 0x1e42452c05f00a6 0xc8245ac4f30902 0x275c192835305c6) (w 0x174e2be85d29197 0x1fbc44b42b7856e 0x23c6279878e91cf 0x23b2484c4f30e85))) (q (q (w 0x148c3c948ed87ba 0x126c24e490d8e0a 0xfac1f68012893b 0x210e421839a922b) (w 0x210a357c6af037d 0xa8451748438932 0x247e00c839e8543 0x1eb2490c3cb14e9)) (q (w 0xf343f449238302 0x9f425c8394925f 0x133c23443958732 0x173c22981950372) (w 0x69c2f085e30b72 0x1e4c24c85df0902 0x148427884f30f46 0x133e17d82730a56))))))) (q (q (q (q (q (q (w 0xc7419083530601 0x1484267890a9267 0x28ac0628592899f 0xf2c0bd88571102) (w 0x25c056869b0ca6 0x148426789188d37 0x3040a38814899f 0x24de0d387f89233)) (q (w 0x1df249cc73504a9 0x13c4340493b89e2 0x24ec1ee8693123a 0x9cc28f80cb074a) (w 0x16e43bb495385f6 0x1dcc2f0848114fe 0x17c24c84f30bbe 0x9cc3b8868f0ef2))) (q (q (w 0x122c3a1495785f6 0xff448e49698902 0x12643bb8a7e923b 0x17842dc89f712d2) (w 0x17c33a87778a0a 0x247433e86630cee 0x3144ab83dd09e6 0xbec13980cb019e)) (q (w 0x1e4a48ec4cf12a6 0x254e27884f31066 0x13cc3b94957923a 0x296a4cfc8331323) (w 0x1f2c32a49a987fa 0x1f2e41987430cee 0xb643c687e70849 0x26a404b87cb0606)))) (q (q (q (w 0x1fd44b5839d0736 0x14142f085e50ffe 0xe944cf83dd09e6 0x23423c6c2fb04e6) (w 0x58c51247cb8b06 0x24743c689568fcf 0x177c3bc478d899e 0x1df42b7851f0bce)) (q (w 0x18bc12e84f10492 0x9cc267867b0ee2 0x17ca124c78d05f6 0x1ddc24c80690fce) (w 0x18cc314851f0c72 0x13c427989f70c7a 0x9241ee88a70c62 0x92617d82730f1a))) (q (q (w 0x232c1a986dd0641 0x112c12947778602 0xcd453f819d0897 0x69c41980c5114a) (w 0x13cc3d287910902 0xcd612486b709e2 0xb641b782e90e8d 0x84c50986128e8f)) (q (w 0x25dc53f81b900d2 0x23641cf8195089e 0x153c40987ed0b9e 0x20cc05d80ef0a96) (w 0x234c3c88481034e 0x9740b084f109e6 0x1e1c19a863b0152 0x133c17d82490ef6))))) (q (q (q (q (w 0xabe0b282ae8493 0x148419ac4f10e1d 0x148c49d444f8a5e 0x1c12227c44f0e02) (w 0x1e3638784cf89de 0x113a452c4ef0ee5 0x126444f444f8492 0x247613c8924913f)) (q (w 0x1d6614c87591271 0x10da421c2d91085 0x1d624abc15f06ea 0x175c3d9475982d2) (w 0x29fc0ca87030932 0x1c0a2ebc5fb00be 0x17ee05488a30932 0x1c2c41985d70c46))) (q (q (w 0x12043ec870f0a3e 0xaf615e82528baf 0x2a447781490d01 0x20f42ec863d01aa) (w 0x6fc0108045006a 0x254c0d380bb057a 0xf7424085d70a46 0x13c427987d9121a)) (q (w 0xd612482fb089e 0x212a124c5350655 0x97453842bd87ba 0x2a4387871304e6) (w 0xf2c42e82fb09e2 0x113e01a887314ea 0x3040a3813713c9 0x2a4139825d026f)))) (q (q (q (w 0x10ae1e3842a8baf 0x2394425c4f30c65 0x254e227892111df 0x10944cfc2d914e1) (w 0x97413980a9074a 0x1fec4d9c2fb1212 0x113c01a887311ca 0x30440a444f92a6)) (q (w 0xc1e409830692a7 0x1fb41cf887312ed 0x3040a380ef0a96 0x2a448580c90cfe) (w 0x113c386863b04ba 0x113e01a82fb1242 0x180a4dec48109f9 0x5ec42b8881018a))) (q (q (w 0x13f424089470caa 0x1eac2ef49cb8796 0x18e4314849905b2 0x25c056869b1396) (w 0x227a34dc27310e6 0x1ac43c787ab85b2 0x18c2358c48112d2 0xf2c3e986390f56)) (q (w 0x13cc34d86b109fa 0x1a6e01a842705f6 0xf2c27e84810ff5 0x113c01a869b0c46) (w 0xf2c45a84fc8d37 0x1a6e01a869b0c76 0x26cc3d5c1a710bd 0x113c1d284f30d62)))))) (q (q (q (q (w 0x21cc17d869b0152 0x12043d5485f806a 0x1c0c441889e8f57 0xd4439885f0e16) (w 0xbec34d80a9089e 0x1a6e20a8a68889f 0x21cc42fc7ab0d15 0xd4227889f874a)) (q (w 0x22d627887f6889f 0xf744e885ab1351 0x25d427987730cee 0xb6452287ab116a) (w 0xd424383a50606 0xe943d58908916b 0x13c4477863c92d3 0xd445a8969125e))) (q (q (w 0x24bc3d58424916b 0xd41d288b50c62 0x26ce1ee8842916b 0x19f24e5c7730f1e) (w 0x13cc4e549d587fa 0x19b44ba874c9397 0x1cfc31482bd09e2 0xbec1d287ab1396)) (q (w 0x69c31948b5916a 0x18f415684f304a6 0x1f4c15e84f10c32 0x22d418187e9125e) (w 0xe8215ec03505f6 0xaf4318892f0f56 0x1fea15ec035074a 0xaf4311892f0f56)))) (q (q (q (w 0xaf601a844f074a 0x97413980a9133d 0xa941f748b585f6 0x29fc0df893b133f) (w 0x69c3f882530622 0x122c3f484f30ee6 0x229c01a88b50e7e 0xbec453877105f6)) (q (w 0x6fc4cf870e916b 0x94c18884f114fe 0x69c3d584fd0fe2 0x22d427987050902) (w 0x113c01a83a5057a 0x22d613989f6857b 0x217e49783a510bd 0x267e15e80350c76))) (q (q (w 0x1e4424387470f41 0xe9418187ab148a 0xaf4227877b006a 0xbec4cf80a901ca) (w 0xfbc152890a889f 0x94c1888a7f037e 0x13cc3c881a70fe2 0x1d2c24580350fd2)) (w 0xaf43c382bd089e 0x54b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494548301324294),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(14,127006949040225),(15,972865490711134341),(16,1044931881915957381),(17,548888),(18,1376313),(20,1148548761762758818),(24,4685909879624235917343),(26,1157518019946799189),(27,309515538777382077359308013641),(28,972895727280791687),(29,113260906135695),(30,972869339471618183),(32,1035941177416278183),(33,240188780772618393643479597088),(38,7969714099905612619911),(42,7969898751338826875015),(46,8560262140434175893637),(54,7379454324941129851014),(62,67102393539577835217404049),(63,1035950524204638342),(65,139652339597376),(69,5152328797761643523430703074508974),(71,972865490711109768),(72,77380661375804227284615342),(73,5192928272639515811835457167433880),(74,968361341395042451),(77,549697972062271710891632468118),(78,131955757670512),(79,905320293467455641),(81,12544222866020157857817),(85,7969754636150751019153),(87,7969754634501483577489),(90,10470228117),(92,8560262138234951344264),(100,140754602959007),(113,7969961801733610061959),(132,126457260007496),(134,1044931882117308582),(136,38388006895679902000087060),(138,83569394032664),(142,15384967396431199903769),(143,3579078225700204052500),(147,7969754636150751019143),(148,1008926177124515936),(150,14020088505352482988085),(153,15089914069593136472110),(154,118761685573767),(155,1764780104971632271787431219634196),(156,1958063),(157,15436415103),(158,12544240884268099248148),(160,84626873647068122326442006),(165,999917878962168015),(169,96718677547953526690521113),(185,9445602249538486378641),(198,9445818463007429492817),(199,7969754636150751002757),(207,11544076420),(212,8523364128893101547655),(213,4612172453920414867476),(214,127558852591751),(215,1035923583082487942),(216,59157299017236131292065886923559346244),(217,17614096554156082120614521895129235460),(219,1157565306464034966),(221,8560068465856640852101),(225,2271892347914856037619194541916176),(226,140203303641303),(227,1806001728584532012),(231,7600959387706558955654),(234,96718234826099057001693229),(235,792319407653467451461200158745),(236,102266259734690),(239,940931148534558564588303261728),(241,981897982156210240),(246,17047404596),(254,86441664311034065799340054),(255,119311441395784),(260,1144045712428351662),(262,7969961824274605088915),(274,13134590746619634556964),(278,869296994543485073),(279,1085473625552068770),(285,12986944723789992796192),(289,122060287959187),(291,85765463941141),(292,2150098845719631791801134055735300),(305,122060287959193),(306,17047027815),(307,119860593524860),(319,77380144857966263972266129),(320,12685009052),(323,71632692189837809425088520),(327,14757962747159198941214),(329,869299742987010207),(334,7969862721992052097160),(336,140202632290463),(338,864784044167716949),(339,1040449724912705683),(343,6235715655576512020613),(345,7933005268139679883414),(347,13613989894462315560992),(357,905316444572688534),(358,1153061708313141463),(359,1148550411634352318),(360,887298196832829572),(361,896305396087570564),(363,13134644787616005333065),(366,11953940565911115702276),(367,8560262142083443769477),(368,15503704233),(369,13691822212),(377,869283249036984348),(381,92914571714612),(382,963883583378350214),(383,1035941177416278150),(384,1035945575865442438),(387,15384967399179978973213),(390,1040449724912836774),(391,8523301078498788278405),(396,17047535784),(401,15053020595190753755202),(403,923326993851793540),(404,140200551743552),(405,14610298723676822274079),(406,932334193106534532),(408,1556643),(409,986377388634980484),(410,139650862342208),(411,1148524020670759074),(413,106390084249006641368277023),(419,9445818464106941358256),(426,9445746396616225054880),(430,1950091627557322772),(443,9445602257235269116061),(444,1013429776953188487),(458,5192928280801203962800947634389149),(460,869298643609600157),(464,15435858007),(467,1013416030373167261),(468,140203706351847),(469,1153061706903773374),(475,999917878962102407),(500,9445602257235269124253),(504,141302345039975),(506,1531332181376016404),(508,12986944727639021322271),(530,15436791908),(532,707149264137011284),(533,9445818456959444656288),(549,140199276626082),(554,9445818439364976591008),(555,633902075796053850299794063534),(556,8302034753247350628512),(559,1076488417469587590),(560,29319587378422851043532808),(561,1049465721267609750),(562,140199276593302),(566,309519165813126859626725482516),(580,8892235973167320187016),(585,9445602263832338890897),(586,77380661164111952100982929),(590,2535581007852476998544656895000622),(591,1878069770868924493),(593,13429734148748914294828),(594,9408924967160811716770),(596,15906472108),(598,14093884491596093440062),(600,111225344837137533896097839),(601,160950945671164970507236982804),(605,140203236122793),(606,1080995317645164718),(607,1144046262788145326),(608,1144045712428294318),(610,9408924972108614082722),(611,140203706032318),(615,126456723136576),(617,837764100033667234),(620,14056855885013754445856),(623,9445818439363231744157),(625,309519165702374326594508857369),(628,65894390187793823386845316),(637,77380661294719090073788573),(660,9408852893622244491421),(666,1787965337157812228),(667,37783101282031965672218649),(668,227806659411186194648897077268),(669,9924825742699498405954),(670,1878034033720860692),(671,187475121897532),(672,3514653),(673,11843318661460032880688),(674,14315015698960621871108),(675,15089778950056423038980),(678,3449113),(680,3514649),(681,3547417),(682,126456589303976),(683,12751986841),(684,262470492037476332793191841836),(685,3547421),(686,3383583),(687,1783483730447679532),(688,14352044320389790793794),(689,1819512527466643500),(690,1842030525603495980),(691,37783101264017566357487648),(692,4612100382582011887636),(693,14429765785),(694,111225787599526599590420497),(695,3547445),(696,118761685852295),(697,8486475169636828758163),(698,869296994543542434),(702,3547457),(703,1013429776952729733),(704,3252549),(706,309519165702320285048851537928),(707,3481929),(708,1144046262788145329),(709,14942340130748496445506),(710,80273342496875),(711,14610298737421724516418),(712,92368775725188),(713,80273342496868),(714,119860593524788),(715,14899929241),(716,160950341060645181805954252820),(718,562996686424023069),(720,1589822351347335190),(721,104464947339399),(722,14905446628856040955950),(723,900800198816596040),(728,4612172462718655832137),(729,80273342496852),(731,1878060425221546052),(732,3449189),(733,3481957),(734,1035947774888738918),(737,140754602934465),(739,77380661164111952570761376),(740,864771401797632064),(742,119860593524904),(743,3481969),(744,140753663484120),(745,3023169),(746,80273342496892),(747,37782141979267693182967833),(748,1143994578694602878),(749,1080944183911415920),(750,4612194980716792684617),(751,1711436585461653564),(756,38387453493361538668937248),(757,963850593599782998),(759,140752992272585),(760,104464947290247),(762,711654512695975969),(763,1080973868241920017),(764,4612122903329531953181),(765,475406758186827521280589602841),(769,1035908187637710950),(781,3136248264494130839572),(786,309519165702428384634585186336),(787,684627416702812184),(795,9445602263832808669344),(800,2535581006341135288118527773671456),(804,127008022798489),(812,756690507694350397),(816,9371914347487110922366),(817,711649014467035166),(821,703187724824897537175839735820),(829,1008889885857849365),(833,126454306889756),(835,126458199769116),(837,15436054615),(839,1008886589873487968),(840,80273342496820),(841,1144031963700273247),(843,85772108210197),(845,77380661308244735986753693),(847,140203236270249),(849,7969754636150751002769),(851,96718751334932021088870425),(853,117658684211352),(854,574469467638996422422275620996),(855,1044928033423687812),(856,594281645021537588149706465300),(858,972895727750684808),(860,119302783664152),(865,3579051200252807127069),(873,8264848494286016135264),(878,972885831676248197),(879,84628017358723585962909721),(887,17614096554156082120668585983861948447),(891,8486502191785355886792),(892,1080990362929848372),(900,1013398437112578076),(904,4612172460519766794272),(905,1144024264971296837),(907,85770296107069),(908,711652310518341665),(909,981897982155882520),(911,1878069771674361916),(912,1080983771162443888),(913,1661896989560578108),(914,1711436584387518493),(915,92369245626500),(916,70125667467947571225632913),(917,84122774044724),(918,130857454854313),(920,9445881489758954578080),(922,105014904504479),(924,106389641527147772022104089),(931,2292169807874376651279807306866708),(940,7121204409860025983126),(948,1153061707239252167),(955,38552277366826182117528992112987668614),(961,12102005421855090442248),(966,139653413339200),(971,567501386099662871),(973,106115691282594),(975,76775681952659249403863214),(979,2892057),(980,2535541389236973126433771408793622),(981,127007955943593),(982,9445602253386978427037),(983,14429790343),(984,9445602253386978402457),(985,1711436585461653596),(986,3416421),(987,12581242467603137863709),(988,11363577188362517651481),(989,1148536666665377990),(990,309519165702374330993159118865),(991,3416445),(992,3121505),(993,4612172460519766851664),(994,4612172460519766851616),(995,1148536666664984729),(996,3383679),(997,125732454658992389506015302),(998,37783101313563760603562032),(999,37783101322573159686963280),(1000,119302649348120),(1001,119303454654488),(1002,1445724207111176252),(1003,141304357945408),(1004,141295700901952),(1005,29319845709414272392757277),(1006,12581116359116990316576),(1007,20771337592410081520240230993746149422),(1008,1153061706769375391),(1009,563009332753899549),(1010,140198873915542),(1011,34156139369260889183625233),(1012,140751985516713),(1013,17114062998),(1014,3416405),(1015,2892117),(1016,127558852591785),(1017,1044962121573015721),(1018,3514721),(1019,139653412798551),(1020,8523359642336575668358),(1021,126456722808896),(1022,1040450275608436886),(1023,3449173),(1024,140753663361225),(1025,13134550210373489336356),(1026,96717644530288698027540505),(1027,7933005284632488460420),(1028,118210990096519),(1029,17114341526),(1030,1035908187637710935),(1031,8560262140434176327816),(1032,15436079156),(1033,3416373),(1034,18135953568264067204956180),(1035,1535760462040702996),(1036,119307279974472),(1037,2924885),(1038,104465350074518),(1039,1711436583582269469),(1040,229253879201812),(1041,11342651527),(1042,29319845709414273399390228),(1043,3514709),(1044,725163659089150004),(1045,8892375584755768656008),(1046,127554691555464),(1047,905316444773875824),(1048,37782510914146418796437524),(1049,15503532182),(1050,9445881516148374446240),(1051,1335446),(1052,77380144857947019029061768),(1053,562996686692261908),(1054,1143998428126150782),(1055,1715904447135522836),(1056,4612100382582213353492),(1057,37783101295547712826679369),(1058,1531292599292960788),(1059,127007955673174),(1060,15348200035464847687728),(1061,126454038454296),(1062,68725181423645),(1063,128104447074356),(1064,141295700574272),(1065,37782326356634788933599264),(1066,972861642218995733),(1067,7969754636151019479173),(1068,1013431976714576025),(1069,12986944727637813633041),(1070,139648177987608),(1071,1153014423608066135),(1072,127006479278144),(1073,3449161),(1074,17281931571695996191091094772619878421),(1075,140202833682601),(1076,194072191664188),(1077,4612122918174146920480),(1078,229256563884092),(1079,32644834507269867032854596),(1080,12581147876616525348872),(1081,140752589496489),(1082,194069977014340),(1083,229254349103172),(1084,1531277205324603421),(1085,37782916796576829731733536),(1086,963857191877664901),(1087,563000536661000252),(1088,1013396238090027156),(1089,900825484295184448),(1090,6235715655576512004231),(1091,132506722246872),(1092,19647332235249631598215188),(1093,4612172460519162552345),(1094,12987016787981905764384),(1095,4612122919274463854624),(1096,176480005750844),(1097,17047027799),(1098,84122774044796),(1099,1531279404817883209),(1100,127558852354119),(1101,1585381974309830688),(1102,3121493),(1103,1153045211007385687),(1104,14362673279),(1105,563009333223923732),(1106,126458870620256),(1107,4612122914324849532953),(1108,1013428677844263110),(1109,1049451976231035014),(1110,14362337332),(1111,1080973870121197640),(1112,109956867596340),(1113,4612100396326712680473),(1114,37782658519637950900740149),(1115,17281931566742120413765248071967703065),(1116,1144046262788087982),(1117,7084306397767517511705),(1118,117660630114368),(1119,229254349103124),(1120,99136086640974748669124625),(1121,3579091739247865233428),(1122,3579082728199984250900),(1123,34155733486841473699938324),(1124,15680808885093716000848),(1125,8560262141533687447684),(1126,279807093712985204193264795680),(1127,1013430327178879174),(1128,99136086627470547662479430),(1129,141295700902000),(1130,1531279404348022804),(1131,8560081978854747472005),(1132,11363577186163292930073),(1133,12138101729434332725256),(1134,71333560125763489279221905),(1135,900799097895395409),(1136,756683907134595081),(1137,240188175866946180767973277704),(1138,17114734823),(1139,1589826199973699657),(1140,118761685827731),(1141,140754603065537),(1142,309514329408669435185888149524),(1143,1148550406331883544),(1144,131956831289431),(1145,11843061914494528831508),(1146,160950945523554989120541605908),(1147,17047404712),(1148,140202833797313),(1149,84626873647068671813681157),(1150,1711436585125814325),(1151,14362337404),(1152,12138209819673881657352),(1153,27808430103906765410574356),(1154,905316444572688532),(1155,1927573629621936148),(1156,126457259679816),(1157,17046667351),(1158,1157551556527964224),(1159,139651399213128),(1160,3579051200252001648669),(1161,140753059373209),(1162,1013431426018943123),(1163,15975024496765919461384),(1164,215421214094086425119954247700),(1165,963854442091814998),(1166,562996686222499865),(1167,1531270603892400133),(1168,132506252026009),(1169,9445746381769663594653),(1170,562996686692261913),(1171,34155733455309677896400925),(1172,1630343),(1173,633893310382804295846452625564),(1174,16175079625),(1175,140750978621593),(1176,1950091627758788644),(1177,574473699433001609407595872390),(1178,15436415063),(1179,1040449175089913990),(1180,94568872927382),(1181,139653009899607),(1182,1531333830173425684),(1183,14429741209),(1184,77380144799408473029337248),(1185,77380144799408472357863581),(1186,77379554476576516559077533),(1187,118757524668551),(1188,7969898751339095335045),(1189,37783101322570960462381136),(1190,15643401971191922327581),(1191,14020088508101866037301),(1192,132506655138008),(1193,215419702789224431900055248916),(1194,1556503),(1195,12987016787981905371153),(1196,102762421323924269040902169),(1197,17114341542),(1198,99136086640974748669059080),(1199,16040575151),(1200,1148541614534877334),(1201,96718751334932020552007711),(1202,1153027619224289430),(1203,99136086640987943144554504),(1204,109962504888392),(1205,1531292598487392285),(1206,12987016787981436035104),(1207,9445881511752878506183),(1208,227806659411186194648897060872),(1209,1035913683047817277),(1210,17114063001),(1211,109959484973125),(1212,1153027620230111281),(1213,123314603042287727034376258),(1214,3023129),(1215,12953313430),(1216,14429986975),(1217,140754602877087),(1218,106115690905630),(1219,12986944727088862855199),(1220,84627943571735746252578835),(1221,1148536666665377993),(1222,1603340298196131908),(1223,62870636594536924620849285),(1224,126458870366295),(1225,1607840598483181641),(1226,968379483134885918),(1227,140753059455191),(1228,12987070831176964505632),(1229,25502244924),(1230,208914793267260),(1232,140754602934431),(1233,118207634505852),(1234,208915598762076),(1235,1711436584052072507),(1236,12986944727638753157151),(1237,1153061705292939440),(1238,140200551350302),(1239,96718677547955176494858271),(1240,99135754568056224505602065),(1241,37783101295547713162223689),(1242,981902380337037398),(1243,1144001175092994143),(1244,38388006895682649101434911),(1245,140203907670238),(1246,140752992272553),(1247,37782916652445147639250976),(1248,1004420922860011550),(1249,17114521759),(1250,111225787599528250737033264),(1251,12987070831177568526368),(1252,4612122919273993863188),(1254,309519165960714329613964541969),(1255,240188780329855988082560630792),(1256,1878069770600489028),(1257,9445818439364976574609),(1258,8855148785700870807639),(1260,8560262142083645120710),(1261,2535581007550171788193751384850464),(1262,1080995317645164735),(1263,9445881515601102094542),(1265,12986944721041146249247),(1267,1076486768202145926),(1269,132506722173121),(1270,132505648308417),(1271,1049457474862907545),(1272,77379554490087314904653984),(1273,2576175538829722858174213748654097),(1274,1049457471708667990),(1275,4612140932572992053308),(1276,3984965149813551734804),(1279,1035941177416278153),(1280,127558449897625),(1281,37782916828106975731023932),(1282,77380661344274631443931270),(1283,1153061705292841120),(1284,14362673255),(1286,14429962393),(1287,37783101295547712826540092),(1288,309519165813126863475016474677),(1289,111225344855152483302244369),(1290,4612122919271846379549),(1291,4686035998005518393373),(1292,37782510954692559136620573),(1293,1589824000480419869),(1294,1080995317645303982),(1295,2150158270771006118234128973406212),(1296,9408812361227007492249),(1300,140203907678424),(1301,972865490711117959),(1303,140202632290494),(1305,130857454854241),(1306,12986944724889504325663),(1307,11745353881),(1308,1914087023015657508),(1309,1535784654316535844),(1310,9445881510101060665512),(1311,5903665252851260727429),(1312,1153061706903773377),(1313,77380144799411771899830473),(1314,9445777924012505628824),(1316,70126220906306276918108356),(1317,14429962399),(1319,77379554490087314904318097),(1320,118761685901462),(1321,6235715653377287422097),(1322,1531345375045648404),(1323,237502900961340),(1325,12986944728738600329247),(1326,12986944728738600050713),(1327,140203303641304),(1329,122060287959175),(1337,140753663361193),(1338,132506252411049),(1341,1044931881915711525),(1343,1044962118485704840),(1344,972888031169290375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562921,get4 s2562921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a424c80ad0355 0xe9c31b878f0caa 0x18cc35481871242 0xc0c3e941ab8ee6) (w 0x6ac24087ab09fa 0x171a0d5c3a509e6 0x2b423642bd8732 0xd40d582fa87df)) (q (w 0x3e441a41ab854a 0x13c427e87931016 0xe943d5878f090e 0x121c240878e81f3) (w 0x5e41cc82c8889f 0x63624b818c8b8f 0x5e415e41b18362 0xa9401a80f8857b))) (q (q (w 0x29140d589b30606 0xc0c4d984f3089e 0x6ac2138035074a 0xf743db887881f3) (w 0x192c34a82bc889f 0x239425d88af089e 0x24bc3a184f10e9a 0x13c434f863c889f)) (q (w 0xb1a227c44f0c66 0xa7e15e829f0436 0x170c47581a31439 0x13cc22742bd92b6) (w 0xd417d81ab01f2 0x6c43f140f9854a 0xe7c2cd85bb0b0e 0xe9c32a41ab85b2)))) (q (q (q (w 0x6e20d8c7ab0d52 0x6c2227c1910326 0xf3c11a80a90356 0xc0c1d2848709fa) (w 0x1ac20d5c4f301ca 0xa9407c81ab0152 0x6c20d5c2fb006a 0xe9427e83cf123a)) (q (w 0xc0c27981ab01ca 0xbec07c82a5006a 0x4e41be82088357 0x6fa0d8c4e509da) (w 0x12ee0d387f10622 0x21cc31bc8e51275 0xd44b488731322 0x1f8c32546b18356))) (q (q (w 0x1cfc4578695074e 0x1ac40d582a505f6 0x1ede34f82bc8357 0x6ac43984f10efa) (w 0x6ae15280350d62 0x9a40228a7b0499 0x1e5c09f809301da 0x12ec2798793106a)) (q (w 0x154c07282b1074a 0x2a41ce859f0ade 0xf3c049c235089e 0xe9424384f109fa) (w 0x109c07282a5006a 0xbec07c81ab07ba 0x1e8c24c88a28d63 0x1edc27883dd0152))))) (q (q (q (q (w 0xbec07c81ab0d62 0x109207cc2a5006a 0x3e427887890d3e 0x1e1a07cc2a5074a) (w 0x12043d087910e8e 0xc0c1e784fd090e 0xa7a0d5c77b074a 0xd444f429f82f2)) (q (w 0xe6432e442581f2 0x24c09c82c307be 0xa6c3db88eb046a 0x1fa442f863b0d6e) (w 0x6ac3a587a50916 0x18ec05484250ef6 0xa9407c84f110be 0x76201ac03505f6))) (q (q (w 0x284a049c229043a 0x9a409040f98432 0x6ae39a825a8243 0x10b210ec3cb088d) (w 0xf34362422991ce 0x145c1af851884b7 0x19d40b98652854b 0x12f20b9c6a50c1a)) (q (w 0x27e43c0435f8416 0x11341cf44258e8a 0x96e12d861e8d4b 0x1a54358c06b1059) (w 0x3c2d347478c3a 0xcc23cbc0130012 0x68c086485f8532 0x21be172886e90f3)))) (q (q (q (w 0x24244fc0cb0205 0x8542d24091854a 0x10ae295842a854b 0x1eda2d2c5271069) (w 0x9740eb47b78a46 0x120e24184ba83af 0x190224ec48f0939 0x149c1ca44bb88ee)) (q (w 0x19061e684fc872b 0xe7c409844d11b1 0xe7e077854b0fda 0x92a226c4710069) (w 0x12c07a424b8d4a 0xb5452a46a582ba 0x1cd403e809a906b 0x26e20889f080fb))) (q (q (w 0x1952208c4f10f25 0x8542b248d9815a 0x226c276491d842e 0x112e0d3844a9137) (w 0x3ba49dc17b0015 0xa9415c47a78f4e 0x20dc49c42a5856a 0x24dc01f87f092d3)) (q (w 0x7cc0cf49378902 0xa3a4cfc1b90042 0x8040ec41c7838e 0xa3e14688888403) (w 0x29fa4d9c2d30fe1 0x3544d98735033a 0x7c40ec40db81b6 0x217e42f86aa9397)))))) (q (q (q (q (q (w 0xaea4ebc38f0641 0x776137824f03ba 0x20ca4f0c2190bf9 0x1ec04349e5818a) (w 0x304050881480f7 0x24064808308902b 0x1b5436284750d9d 0x27c611b81be93d3)) (q (w 0x27e632a81550c65 0x17ce30b81590be5 0xc24182801905b9 0x185e277863285bb) (w 0x18f24fdc2830661 0xe1400449fd89de 0xb644e8437b86f6 0xb3e14d82ce9417))) (q (q (w 0x28763c588330da1 0xed24dfc273137d 0xf743ba4a23878a 0x1484451c8a3144b) (w 0x265c4514a27891e 0x1d5c3cc80a9144e 0x228e0698635091e 0x287445184810da1)) (q (w 0x1bb43c5879d0ece 0x155424382bc9147 0x148c47584fd0272 0x1e6445387070536) (w 0x1d142398780943b 0x116c3ab8a1d0782 0x28741e08424944f 0x116c24787570152)))) (q (q (q (w 0x12f2212c79d144e 0xaac1ad845f125a 0x146428a83b114c6 0xef4206852109fa) (w 0x1dd421286ec8557 0x116c3ce87670556 0xaaa212c6351146 0xf743ab4a1d88b6)) (q (w 0x19e40a787c4944f 0x289c24783f30842 0x34c40587070766 0xf1450e87750f32) (w 0x1d9c3ce88a3084a 0x1bb447e8706884b 0x2c401c858c8f8b 0x1c2407f801f0206))) (q (q (w 0x123c47e82790cae 0x1e2a2c6c3bf01a6 0x1b44240870989de 0x1ecc2c68a248f17) (w 0x14b43ca458d8bbe 0x1d5c47e87070b1a 0x17b43df87810dda 0xa0c248848f0a1a)) (q (w 0xeca2c6c799141a 0xf14069858d07e6 0x4d41ac88aa8b1b 0x13f44f783b3076a) (w 0x95c1e280d30b1a 0xb644c6413581a6 0x228e17887088b1b 0x2a4451813d0e89))))) (q (q (q (q (w 0x14042f087ff0dda 0x29d43ca4501891e 0x16e42c686d108ee 0x11660c084588b1b) (w 0x1d124c6c2730dd9 0x266c2f0858d1146 0x195c22c8707131a 0xef428083d307ce)) (q (w 0x1e041de83b10f32 0x109409a86350eae 0x1e2c27e44598ece 0x51c14689be8a03) (w 0x1efc47e86ec8b1b 0x1c1c146850d0bda 0x1404248848f0a5e 0xb641f744918f32))) (q (q (w 0x19e41de84908a03 0x109422c83f3081e 0x20cc38444598ece 0x1c443cc449181be) (w 0x19e40a484030eae 0x124624786d10922 0x3ba32bc0df0eb1 0x12443ba46798152)) (q (w 0x109409a863508b2 0x11fc23341358ece 0x116624c8710884b 0x10ca248c4f10e9d) (w 0x14ac3d044338802 0xd0403847098ef6 0xcfe19f84a280e3 0x2541a0c4f30e9d)))) (q (q (q (w 0x16cc4f2810b0eaa 0x25606582af110a 0x20cc085c4ef0ea9 0x107c17f44a38196) (w 0x1d7a20fc3b3076a 0x128e06584a30fd6 0x3142b983410ea9 0x1ac02985b313ca)) (q (w 0x121c514476780be 0x1e2e1f186248f03 0xaac1a048858e76 0x1d543a988850ea2) (w 0x10a43268717027e 0x4040818257034a 0x1d7440586fd0ece 0x221641987810eb6))) (q (q (w 0x1e2e39d815b0f15 0x8642b68283056d 0x2bc21486070be2 0x21b42d540af8202) (w 0x32c3378a35056f 0x10d22f8c36f0932 0xdbc3a98499056e 0x1f940d28428856f)) (q (w 0xff43af866f012a 0x1d442f882b707f6 0x1d4c07286b90796 0x5ec2f88750812b) (w 0x33c3a78429020a 0x2543b380af01a6 0x13cc3aa40958ea6 0xeb449482fc815f))))))) (q (q (q (q (q (q (w 0x11a42358257096e 0x181c025873a856f 0x10a617683b085fb 0x10a225bc2d908a1) (w 0x293a214c40b0776 0x641d145f18816 0x16d42a980a701ea 0xb4200cc5ab0fda)) (q (w 0x157a168c0e101b2 0xec23f2c1df134e 0x1204363486d85a6 0x23f613880309147) (w 0xea428882e10d8d 0xea63af88a309fa 0xea41e683c50f55 0x7412b43a98d8e))) (q (q (w 0x19243a748a39446 0xea61d484f10d8e 0x24a633784a30d8d 0x1bf44c6c2730061) (w 0xd0606983409337 0x2ba4dfc3a90eaa 0x24ec01e4a0d8752 0x95c10381af128e)) (q (w 0x251e1e5892104aa 0x27ac3af899b0cdd 0x1b1c24387810946 0x251c3a88a0d0d72) (w 0x1b8c07289bf0eba 0x1ddc05c44a38752 0xecc12b8885034a 0xea427e82550a26)))) (q (q (q (w 0x19320d2c7670202 0x1d4c39d80950f16 0xc43af81a50916 0x128c3ad86e304e6) (w 0x1d743b38103027e 0x696277875e812b 0x1d5404a86fd1016 0xea408540958752)) (q (w 0x1d7c43388848947 0x1b1c04a87510946 0x13cc35c40959252 0x25407283a90eaa) (w 0x2561d487550682 0x6041a0c3990589 0x1d543d586c68753 0x128e1d2830309e6))) (q (q (w 0x29d23b3c48114fd 0xd0c0454777877a 0x121c415408b864a 0x1e2e0c9846a8687) (w 0x1652415c69d05e2 0x1902433c41d082e 0x8d42274641890a 0x24a62408590910b)) (q (w 0x251e49f84f30d39 0x1872448c4991121 0x24bc2c84947928e 0x1fe424086b09337) (w 0x1aa42c88193001a 0x4430e893f128e 0x164230ec00d000e 0x1ac600680070022))))) (q (q (q (q (w 0xb7624c84cb05b9 0xbfa265c2e70609 0xd4c17f49478626 0x1906296864086a7) (w 0x11a24dfc4010859 0x75c3444a0d9252 0x1adc30e85b50afa 0x22341ee85b2943b)) (q (w 0x1c00886b7143a 0x27ec30e8161001a 0x28763fc859093f7 0x12b42558a0d0d51) (w 0x10d42d487c90a1a 0x64c49f86270292 0x1aec201828306de 0xa6433181cb0652))) (q (q (w 0x1c4fd868d0662 0x1642256c011001a 0x12b427786a9126e 0xcc419486bb106e) (w 0x3400380110396 0xda194c9fb0606 0x180a01bc36f07ba 0x1a411e44ad89de)) (q (w 0x164a11ec1bd089e 0x1c00886b70932 0x72c11e4663801a 0x72e0e881930322) (w 0xdd40af89db0d31 0x113c0348213002a 0x198c358848b037a 0x3400380110d6e)))) (q (q (q (w 0xca434a81930322 0x11bc0e540158c3a 0xca434a82b1002a 0x1c00885910986) (w 0x148c27e4191801a 0x11ac41688b90622 0x11c435486851466 0x11bc0c8868d0b26)) (q (w 0x130c1948695002a 0x64c00680070022 0x14bc439401583a2 0x11ac52f88b88323) (w 0x7440c984c308d2 0x24a400a86a1077a 0x72e00680070022 0x148445c89290f15))) (q (q (w 0x5435081d10986 0x74600680070022 0x72c35887e90ff1 0x746006819303a2) (w 0x64c0e883c71439 0x1c00880150d42 0x64c50681cb001a 0x72e00680070022)) (q (w 0x340038011095a 0xaac06486aa83a3 0x1a840e886bb0a42 0x72c30e80e5002a) (w 0x8640ae82ba802b 0x1f606f807c8397 0x10340e8c3bd0761 0xca600a82d3047b)))))) (q (q (q (q (q (w 0x113e31388a70b65 0x34c2274663878a 0xca409482d3076a 0x541998327065a) (w 0xca409486630d22 0x541998327065a 0x26ca194c5d50d22 0x1644256844f8902)) (q (w 0xca42ec84ad802a 0x119c10584be8653 0xdc2d3446788d6 0x16cc2c98025125e) (w 0x103409485230baa 0xcb419481e307e6 0x176400a83270666 0xf141d845a7895a))) (q (q (w 0x169e00a82d30b4e 0x16ac4b380eb086d 0xdbc1ee8a0b0b06 0x1754331c2d908ee) (w 0x169e2c985a70c4e 0x148c1e087e90049 0x17642d985a70f2e 0xcb419481e3095a)) (q (w 0x4a400a83270666 0xcb419481e311f2 0x176400a83270666 0x4fc3d445a7895a) (w 0x95416283f30176 0x9a4291829b0b86 0x17541ee80a91082 0x17642d985a70d22)))) (q (q (q (w 0xcb419481e3095a 0x169e00a83270666 0xfcc01b899b0f2d 0x175443685b30b26) (w 0x4a42d3871b078a 0x78c1698523047a 0xc9c199832d0652 0x4a625685d9002a)) (q (w 0x26d44068015089d 0xccc193832d0252 0x13bc2ec4129802a 0x4a6094859083c7) (w 0xc9e1b78a0b0f95 0x298a194c40b14c5 0x33c2f54333880a 0x148434d444f818a))) (q (q (w 0x1c8400481288b4f 0xe0c1bc80130d33 0x11141aa8449080e 0x1ea1aac3c70a42) (w 0x2a44a9405180a2 0x11fc17789d880f7 0xe0e1ee87a486f3 0x1a6e1b583e1086d)) (q (w 0x7240f481f308ad 0x1aa6110839888af 0x16fa20cc4190765 0x1aae24c82251262) (w 0xaea17bc2f71151 0x11020abc27702ae 0x16fa1bec37d0a56 0xd7624c822506ba))))) (q (q (q (q (w 0xec22dfc4ef0f21 0xef429082ab12de 0xfec44746b1881a 0x1c6e27786f48d77) (w 0x13a627482ed0011 0x119c192835706f1 0x248435e4379884a 0xe2c1bf8594884b)) (q (w 0x13c406986e488cf 0x1e2e52f86f48e43 0x22b2390c3cb0e42 0x13f400f843d0766) (w 0x3f2390c7210796 0x1c843c540fd8166 0x84404047218796 0x1e2e3ea81568423))) (q (q (w 0x1e5e390848b0d79 0x1b942068a050479 0xc29086e305f6 0x1c823cbc7970e42) (w 0x1af43cb86f5109e 0x1e5e17d86e28e43 0x1f2e37287a98d7a 0x251a3eac6f5081a)) (q (w 0xe434888e908c6 0x22ac4f740398e56 0xe4080800b076a 0x102c390872b0796) (w 0x9441986ea8073 0x1c5c0a1885309de 0xe450086db051a 0x1f54322840f0cce)))) (q (q (q (w 0x1f5201cc7210e56 0xe601c86e509e2 0x1b8a0a1c56d0dc1 0x1cac4408097073a) (w 0x1bc43d985e10ffe 0x1ba43908039084a 0x1a4402986bc8073 0x5ec44081030162)) (q (w 0x118e390872b0796 0x118c32283e70dc5 0x213c50040398072 0xe601c86f288c7) (w 0x173c27e846f09a9 0x1c5c1f385090bc6 0x191410c86f30932 0x6140bd83630bfe))) (q (q (w 0x216422284410db6 0x1bc401c86e90796 0x1fa40a144d58dc6 0x1e2c2f180250b9e) (w 0x191438b82190a12 0x20a40c2817b0bfe 0x1ba424c83cb084e 0x126410c87cc8287)) (q (w 0xd8c23786f10dd2 0x277423f83968e57 0x13f428a8a2f06ae 0x118c35e43978796) (w 0x1cac36d83970dea 0xd141e584fd0bfe 0x1bc41e98143043a 0x1ba21a2c4d50072)))))))) (q (q (q (q (q (q (q (w 0x1b8437183978bba 0x50c10e8345071e 0xe437884d507a6 0x31c34841438de6) (w 0x50e2128142843b 0x22b41d980d10439 0x1bd41e587210072 0x76201cc1430a42)) (q (w 0x204437a4143841e 0x37406b886c843b 0x5f44e940d78766 0x7441a9844681bb) (w 0x7461de840b0652 0x1114224840508cd 0x17c41f685948653 0xca60bf832907d6))) (q (q (w 0xf9c283889d12b1 0x17fc19486450e2e 0x14bc16643298f7a 0xd164de86bc859b) (w 0xbc44ef43538a42 0x148420683b105da 0x130c1bc44258776 0x1b84178847f078e)) (q (w 0xec453189e6888f 0xef4166840d06a6 0xb340c886bc859b 0x13ac0fb8142859b) (w 0x920a1c26109da 0x1e5c37243538322 0x1ba226ac3bd08c7 0xb34231450788ee)))) (q (q (q (w 0x135429789bd043a 0x9a443f44d5804a 0x16ac44d47218592 0xe6c2d887ed092e) (w 0x1c86390813f05b2 0x16ec2768497096d 0x55445b859b06c6 0x1b941e286210146)) (q (w 0x1b8c23982d905f6 0xf8c24384fd0dd2 0xf7439040a38de6 0x8d437486e305b2) (w 0x1b9c390c52d090e 0xee2395c6f309aa 0x18843728667019a 0xbec1f9840305ca))) (q (q (w 0x1b8c01b83270cc6 0x1772193c6f30dd2 0xc9c37843b987ba 0xc9e26a86e70e56) (w 0x198e37980370dd1 0x135437380370dc5 0x22da395c6f30dd2 0x3740a485ff06e2)) (q (w 0x19141bb83950cce 0x8d424386890146 0x1bcc26a86e707ba 0xf1431083031162) (w 0x11cc37182fb0dca 0x148c37488e50dd6 0x264c25b40a38f02 0x1e2e23984ed092e))))) (q (q (q (q (w 0x16ac18580eb085d 0x219409e47978b06 0x1e2c1b187970fda 0x22c437283c50c42) (w 0x1b8c23983dd05f6 0x8d43c088e50dd6 0xc0c39586f1090e 0x148c37484d50dce)) (q (w 0x2744379472b8de6 0x200a3cbc3031162 0x1f361a185bb032a 0x223409e86f10b36) (w 0xc2c02280eb01d2 0x11cc3cb85830b56 0x1b9c37983dd0dd2 0x3a618188b109aa))) (q (q (w 0xec428a8a6308bd 0x3a431083c509fa 0xfcc18182fb0dca 0x252a074c5230e56) (w 0x1bc428385150956 0x1ba407486eb11ca 0x1b8c37983dd07e6 0x148c26a86e70e56)) (q (w 0xdbc05186f081d3 0x1b9c19386f501d2 0xa042aa40a389aa 0x1b8c1f9803681d3) (w 0xde37985150dd2 0x17fa051c0a30d79 0x1b8c0c183dd13e6 0x1bac35e84710596)))) (q (q (q (w 0x1ba424c80d30ffa 0x190437883cd0de6 0x1142075c8ad0dc2 0xc9e24c828188e2) (w 0x1bac16a847f1491 0xd8c3ff84ef0746 0x1ecc07387c30bc2 0x1ba41e084590932)) (q (w 0x1bc2073c6f307ba 0xf0437180e713da 0x3ac31084f10dca 0x28c37083530dce) (w 0x3ae178881081cf 0xfec37283c10762 0xd4c37380e707e6 0x1af2073c0a30dc2))) (q (q (w 0x1b8429183c10fd2 0x28c07386f50f96 0xf0427986e48147 0x1bac34f86bc81cf) (w 0x10b21a9c6e509e6 0x1af2228c3dd10d2 0xd1c43344598436 0x12d44dd84c508f2)) (q (w 0x26aa1a3c5230d12 0x8d42438395872a 0x12d634485230d7a 0x13160bc87310b8d) (w 0xa5411689cd0bfd 0xb3437386e307ba 0x12641e284fd08de 0x12d437883530dd2)))))) (q (q (q (q (q (w 0x148c26282130de6 0x8141cc422d8d12 0x13141168517058a 0x816291868902f2) (w 0x1bcc26884990dd1 0x13162ba86bc845b 0x173c11684ab0a2d 0x17fc1ba89570b5e)) (q (w 0x1a241cc82c502fa 0x84c25a86f10a46 0x188437186f307ba 0xd4c16686e7040a) (w 0xa54262422d88b2 0x1fa2116c689045a 0x16ac44642958782 0xa5437084599416))) (q (q (w 0x1b8c33383dd0292 0x8b435e83770dd2 0x12d437882050c42 0x1a241a982cd0dce) (w 0xda102c5230de6 0xdbc283894b0956 0x1b8437486f307c6 0x1143e64037852a)) (q (w 0x18844ac84610b36 0x1e0437583c508e6 0x22c401b86f1068e 0x28c14a86e90dc2) (w 0xb3437383e30a46 0x1bcc37182050c8a 0x174201bc7cb0d7a 0x37c1d940a38a5a)))) (q (q (q (w 0x8b633186e2840b 0x22e42c481c90219 0x28cc1bc801d05de 0x11dc23886e10dd6) (w 0x1af401b846f0dd2 0x3ac1bc410d8986 0x1f3c372836f0dc2 0x12ac37183dd05f6)) (q (w 0x130c37a84811466 0x204437986e90932 0xdc37a86bd021a 0x4362968a7281d7) (w 0x3ae35e80eb0de2 0x1b92166c7210de5 0x1b8437183c105f6 0x22b2166c0eb059a))) (q (q (w 0x1af217dc6e10782 0xdc0f642cd859a 0x100c4c0866683db 0x1bc401b86f5045a) (w 0x1bd417d81ed059a 0x124a075c0eb006e 0xd12166c3e90d52 0x1b9c408852f077a)) (q (w 0xde01b86f501d6 0x7b2075c3c70bdd 0xd841084037806e 0x124023853483db) (w 0x1261e18262808f 0x2aa0f4c1e90895 0x33414e40ab830a 0x1f60b3807c8423))))) (q (q (q (q (w 0x82214ec05b131d 0xbee27384ed0a4e 0x9fa1a2c0d904ad 0x172a13fc2390a62) (w 0x11cc2b684990b6e 0xd4e2018a5c868f 0xd86202840b0b29 0x69c23e81bb0355)) (q (w 0x6ee1a885588357 0x201415d82890fbd 0x278a1a8c161135e 0x83c25f43b386ca) (w 0x102e3f6893c841f 0x802230c7ed11a9 0x27fa0f5c26103d6 0x80652883b50626))) (q (q (w 0x27c2028c38700a1 0x14c357431380ca 0xf341e287f90006 0x37c41943878902) (w 0x2f405f824888fb 0x2f405f85348493 0xbd617a81ac896b 0x176a25fc20f08d1)) (q (w 0xbe40d644c58252 0xbe600a86b2835b 0xcfa268c90f0e79 0x1674327433f8b8a) (w 0x13563a786e50eda 0x14240fd833d0ab1 0x77c4d382bb056a 0x3640e788e883bf)))) (q (q (q (w 0xbfc1da41cf8f5e 0x12c215ac7af1066 0x20ba19ec7e5042a 0x79c0384015802a) (w 0x79e44282f880e3 0x2072227c0d3089d 0x34c51144b1852e 0x145e29185c28a0f)) (q (w 0x52a29ac3c10ff9 0x121c189414b883a 0x50e0f581428627 0x21e2067c0cf01c5) (w 0xd2404540e38392 0x6ae00381aa8117 0x77a0e4c4c905b9 0x80c04041df934a))) (q (q (w 0xc7a040c08d010e 0x14fa043c06b0792 0x1bca0f5c3e704f2 0x1472101c63b0152) (w 0x1e6c17042dd897a 0x123e24787c48793 0x8ea1e8c3d10a09 0x12f4014423b86d6)) (q (w 0x142014c1cd03a6 0x117c4cb405180f2 0x145411e83bd14c6 0x1ac427e41cd881a) (w 0x23020e9c521077a 0x50211ec04b11b6 0x19fc12e83070a96 0x5fc0ba870d0cba))))))) (q (q (q (q (q (q (w 0x4fc11e86130312 0x1d404041418152 0x37c467857f04ce 0x1db40e882b505fe) (w 0x13d427c805b09e6 0x1e840a084810f22 0x122c3a58977090e 0xc379875d08de)) (q (w 0x1c34491865c80eb 0x184c11e815d02a2 0x13d423786b700ea 0x2a424387a112ee) (w 0x1d74245874b0de6 0x1e940e784ac80eb 0x13e40e981d10f5e 0x1e84240848b09ea))) (q (q (w 0x13cc03a876d090e 0x1e4424387a10282 0x122c3a589770902 0x1d6379875d08de) (w 0x122c27c8a510569 0x1db203ac0750176 0x1d7403a8081806a 0x11bc040407588de)) (q (w 0x24ec08040818eba 0x294410082ff0206 0x122c27c8081076a 0x20603a863b0902) (w 0x20403a80d30c75 0x206279876c80eb 0x1d6240879100ea 0xf2c0bd88571129)))) (q (q (q (w 0x1bcc05682030cba 0x1e920a0c6d70eba 0x2040e9815189de 0x21f406d82e082bb) (w 0x148429584be81b7 0xf1c3f481a705c2 0xf1c03a88cb03a3 0x39403a86b701b6)) (q (w 0x204c3f6824a847b 0x8f402280f10a96 0x1d743c3876d006a 0x1bcc0c8870d04ba) (w 0x3c421481d081e3 0x29d425f40f180ea 0x74c17b81a705c2 0x3c449b8075077a))) (q (q (w 0x24dc17781d081e3 0x18ec06980750fe2 0x5040ae879101e2 0x1ff415a40758dae) (w 0xef403a8a510dae 0x3c60e987a50b7e 0x11c43a5870910e5 0x50601a842708e6)) (q (w 0x1e42078c0f10101 0x1d4078815d9066 0x13bc0ae40758dae 0x3c605d81d30f4a) (w 0x1db441981410f21 0x1d7403a80bb01e2 0x1a8a03ac6d70f0e 0x18407e40f1830a))))) (q (q (q (q (w 0x3f629080c880c3 0xada0a0c06311ad 0x1e1a0aec1a70906 0x23fa0e8c7a108e2) (w 0x20cc11380211346 0x7443c881a70792 0x11bc35b87b70f4a 0x1d2c1e0808083a3)) (q (w 0x5743c8808188e6 0x7444f582350f0e 0x2043c341d188de 0x106c28c40818f02) (w 0x8f61e6889e83a7 0x1e1a125c0350dad 0x18ec497874b08ee 0x7460e886d684cf))) (q (q (w 0x1e44519851105c1 0x744299878708e2 0x11bc26180750ef6 0x74636b824b04ce) (w 0x13c43d288e50d15 0x160a0e8c1d10f42 0x1edc3d2424b88c2 0xe7a133c6d709e2)) (q (w 0x11c43c888330176 0x1c3401a825d02c2 0x1dec3d0878704ce 0x74405486d700ea) (w 0x204472879083a3 0x74436b80351216 0xf0c02a40818de6 0x31c4b0405581a2)))) (q (q (q (w 0x160c4ae41d1877e 0xf641f281c284cf 0xdd40a684368387 0x55e10c8156856b) (w 0x1312177c1611331 0x40c4a4808f007e 0xbde1ee86e2807f 0x191438b86971075)) (q (w 0xc1e01b86db0de6 0x1af43d487770dc9 0x1ba424c8328873f 0x188401b86db0dc6) (w 0x1ea437283bd0072 0xca6379839f0de2 0xef419487e90dc1 0xca635e87a90dca))) (q (q (w 0x46c2c180970815 0x35c172807311a2 0xd8c23388cf021e 0x1a2420781750886) (w 0x233a039c6e10dd2 0x22c41b1846710de 0x1ef42ff84770932 0xe431086e10dd2)) (q (w 0xef41cf86f10dc6 0x1b6c37987a90dca 0x25c09040d7806e 0x1ba43df840b0bbe) (w 0x1be4240872c821f 0x43c2f6850d0956 0x110c1f9836100f2 0x5fc333828d01ae)))))) (q (q (q (q (q (w 0xf4c1f3864500e6 0x1ef435e85ff072e 0xdc36d86e10dd2 0x1bc41de80390c42) (w 0x1bd437186f3073e 0x1ea437283290a42 0xc0c223821c8073 0x1ea4372839f0de2)) (q (w 0xe601c83290a42 0x199c32280cd055d 0x5840a7815b0c42 0xe437380370db6) (w 0x1b9c17b86f280e7 0x37c20f40798072 0x21d41a940d788fa 0x147c37a80d70cce))) (q (q (w 0x1e401c86e709fa 0x116437884871162 0xc01c86e70de6 0x1b8403c86e900e6) (w 0x4f438b853e80e7 0x17c08080970166 0x1b84039862101a6 0x1e437480370db6)) (q (w 0x13840e040738de6 0xc74433802d0a66 0xdc16f880f0762 0xb6031848b0072) (w 0x24c0df814109a5 0x17fc02e88670052 0x1bc424c84710fce 0xbb427786f50f02)))) (q (q (q (w 0x1fa43f986eb005a 0x1bcc344848b00c6 0xe437380370db6 0x1b8a014c0790dd2) (w 0x1c6a014c02900e6 0x36412182550a26 0x1fcc2b886eb0d22 0xb6014848b0fd2)) (q (w 0x23a41218359039d 0xb401487af0d22 0xb6473833a8053 0x1af423180290d79) (w 0xff42d089a88053 0xa41e287ca80bb 0x24e3d586bc80e7 0x225c1cd8565067d))) (q (q (w 0x28cc255850d0516 0x9d423c87ed0f92 0x1bc42d585a904da 0x8b44e38711111e) (w 0xe437381610dda 0x1bcc37180370db6 0x43e2d5823a81af 0x1e43f688970dd1)) (q (w 0x20cc036411b8dc6 0x1794282826903f2 0x225c2d88827092e 0x8c403b808d0dd2) (w 0x17fc0d6807d02ce 0x1bc41b1837108f2 0x46c2d5873905de 0x1b6c344830701be))))) (q (q (q (q (w 0xfcc37986e3006e 0x1e406b84030cce 0x1b9c37086210126 0x1ba2036c6f50072) (w 0x1b447286f108b2 0x1b8437980790dc6 0xe4373862102c2 0x1b8a036c0370db6)) (q (w 0x584379807908b2 0xdc36d80390dce 0x1b6039806c80ef 0x204203ec49f021d) (w 0x21d4177409380da 0x121c11b878a81af 0xd8c1b885ff0d7a 0x1bc4458851f01ae))) (q (q (w 0x1bd403c80770dc6 0x1b9c03986210126 0x1bcc01b86db0072 0x1b437586e10dd2) (w 0x1ce01480e700db 0x1bac35e80bb1065 0x674187407780e6 0x112c2d180d50d22)) (q (w 0x1a2415681a71066 0x1bd403986eb0d7a 0x1dc02e866709e2 0xf0437286e307ba) (w 0x1b9c379802900da 0x226401b86db0072 0x1af424580730dd6 0x2fc000402980da)))) (q (q (q (w 0x163c02380f501e6 0x8ec1d989890646 0x277a000c149130e 0xf7c3ae4037865e) (w 0xa6c22d8a3c8073 0xf743ed405d8a46 0x1e8c320874c80db 0x19f4320866c80e7)) (q (w 0x1e614d8a2080ef 0x13cc03988e50e85 0xf3440c874909e2 0x13f424386c48127) (w 0x2fe04987490a5a 0x1904291892f0da9 0x64436a40d5817e 0x1de2073c77901af))) (q (q (w 0xa432d87a1142e 0x61c0b7817900ee 0x2fc32080d500e6 0x6bc29a809c821f) (w 0xb2c12a8257052e 0x2a0432080d500e6 0x46e04980bf021e 0x252432d8a1701cd)) (q (w 0x32c0628077098a 0x1cc32087a10236 0x2fc0878a8101aa 0x1d72039c0290126) (w 0x24e3b680778102 0x3aa05fc0d70e91 0x1fa436a40d58a5e 0x1eb4392865a81af))))))))) (q (q (q (q (q (q (q (q (w 0x209c2f286d505f2 0x2a404083dd073a 0x35c1e0876b0eb6 0xd4a06bc7790c72) (w 0x230a075c7ed0b56 0x19f2087c3dd0152 0xfec201876b0cae 0x43c3ad411b85f2)) (q (w 0x1d6406f809c821f 0x46c08781490cfa 0x1e8429187a305f2 0x19f44c0876a813b) (w 0x9e41f18a170d76 0x1b5404e865b02aa 0x35c29187a30f42 0x1d2431c80bf0ef2))) (q (q (w 0x272a04ec02900e6 0xc542448343040e 0xb1c16482610286 0x14b411a81e70fd2) (w 0x57c30340bf890a 0x135206bc5e908a2 0x24c14180d707f6 0x43e091898481af)) (q (w 0x10ba08dc29b0d25 0x1d3c32783dd1436 0x48e03d89848243 0x48c33788150c99) (w 0x43c2fa811b0242 0x24c27284ab01ae 0xe443cd827d03ee 0xb24134814306c6)))) (q (q (q (w 0x2fc0128485058e 0x35e4f683c10a5a 0x2852087c0a91061 0x181c32683fb02be) (w 0x155208dc10f0e9e 0x46c36c822311ca 0xb14134827b0126 0x35c11782390522)) (q (w 0xf0429680bf004a 0x27b41e0885f13da 0x46e21082a081af 0x274014807301ad) (w 0x19b450b874c81af 0x137c4c085a50c96 0x29143a586950a5a 0x1b14213852d090e))) (q (q (w 0xa406b809d00e6 0xb3c14d80e881af 0x14b426f845501d3 0x18a405f861e8243) (w 0x35e04e807301ae 0x3a2091ca750d89 0x1d3426f84550b4a 0x482074c52d0d2a)) (q (w 0x48605f829b0662 0x3a4090892d0ef9 0x1b2a074c0d7013a 0x35c05f8121925a) (w 0x13c439e40bf813a 0x3a404e8123077a 0x27606b80bf0e7e 0x10e43bb85c309a1))))) (q (q (q (q (w 0x2fe296848709fa 0x19b44dc8a410e99 0x2fc39f8a451302 0x4fc13c873b07ce) (w 0x1d2c296848709fa 0x1d3420188c2817f 0xf7407183991356 0x8d434a873b0152)) (q (w 0x121c3a5873f0a5a 0x192c0c081690cda 0x1cc362813f017e 0x25fc33240bf813a) (w 0x2a447680bb0182 0x9436386cb0d92 0x27ac49683c10126 0x27405f8485027e))) (q (q (w 0x3a6277876481af 0x48e296829509e2 0x506276879f09c9 0xc5426b88390951) (w 0x120c0914143870a 0x48e29687e9046a 0xc02b819f0685 0x2fc09180d68007)) (q (w 0x11406080ec80af 0x115c1618343130a 0x82419284a903ee 0x5740a0814309d6) (w 0x21142cf855301c6 0x1dbc3af877d0152 0x24c3f482350322 0x3062968295090a)))) (q (q (q (w 0xe6412a812f0315 0x1a44d5829b0b86 0xd2418d40e38322 0x1294254800300fe) (w 0x82c071834303e6 0x8d40a1899f09d6 0x1fa414a848503ce 0x62a001c8e50a5a)) (q (w 0xb0c1bd839903a6 0x1fe1c88337033e 0xd0c03f81f11355 0x13b427283150972) (w 0x1fa402b80c10006 0x35c0c8823503ce 0x4fc03980bf090a 0x18b2001c52d013a))) (q (q (w 0x2174296829511de 0x187c29682950c5a 0xa403980030c52 0x1e8c3db86d48007) (w 0x4fc05487a10222 0xc31c809d0eb6 0x1d24073802900e6 0x13bc3c740578006)) (q (w 0xafc3d182e100ff 0x1dac36a82950f6e 0xc3a4809d00ae 0x276054884480af) (w 0xacc00f820d0989 0x2fe06983c300aa 0x30607080d90989 0x35e23d82f105bd)))))) (q (q (q (q (q (w 0x36416882d3062d 0x101452140d981c2 0x38e23d882a81c3 0x39e1ee83e30c99) (w 0x1ee2052c0a50365 0x254315411184d6 0x1e84453875a8247 0x229c30f412f8c72)) (q (w 0x50e50c865e8283 0x1d9a0c5c0750ef5 0xd6c188858903d2 0xbe43f884690906) (w 0x83a0cec1a70902 0x6741ad87e90a22 0x120412987f108d2 0x144427e419d834e))) (q (q (w 0xd6c49b820f075a 0x94c3f884691066 0x20120d9c1a70902 0x1cea0dfc25d11e6) (w 0x6740d941cf8946 0x9cc0b08624833b 0x74e1c584488367 0x79e012883f0bbd)) (q (w 0x235441385e50a05 0x6740f341e98d8a 0xb642c241f184e6 0x252402c86c50bfa) (w 0x22040828727008a 0x25c056864302f6 0x48c0ce861f03e2 0x1e444941f18052)))) (q (q (q (w 0x187c0f8819d0d7e 0x67435f4079833a 0x27d430f41f183e2 0x1e40f8852f09fa) (w 0x1e60ce86cd033a 0x67403c83cb0c3d 0x12641e381e880f3 0x7c6139881683d3)) (q (w 0x94054883f129d 0x7e636686c704e6 0x11dc1b984611091 0x124c10986c50bfa) (w 0x14bc0c083e901aa 0x7e417c82690d7e 0x2a40ce86cd0932 0x2384133420780f2))) (q (q (w 0x11bc2fe811d05b2 0x35427e82cd0d8a 0x1afc0f4852f0302 0x7e401282f9040e) (w 0x1e4054819d0d9a 0x356014819d0d8e 0x9e405081e70d99 0x35403c819d0c86)) (q (w 0x67436a80750052 0x3560ce86d480f3 0xde20f3c71f0b05 0x143c23f83c105e2) (w 0xbc451983b109fa 0x1b120f4c47f0782 0x1b1c36681e90772 0x7a606a819d0dae))))) (q (q (q (q (w 0x28ac06280590251 0xde202cc0ff020a 0x26a2062c47f1172 0x1afc332812d0f82) (w 0x4e4062852312ea 0x187c12d84fd1466 0xee4362847f1116 0x1b5c24c86c707ba)) (q (w 0x3540ce86cd0d92 0x1e4365802903d2 0x5b411e4079833a 0x6ac4d9406780ce) (w 0x19cc30581a901be 0x15dc2a586a70d4a 0x18bc33d825d023a 0xc3439f40c58d42))) (q (q (w 0xd143a88649018a 0x1df413981a708f2 0x1d82062c18b11ca 0x1b2c03c80c50c6e) (w 0x28c11a815c818b 0x11e436580c50e02 0x1d3a051c02900f2 0x24b415b40c5839e)) (q (w 0x239436c81a712a2 0x228206ac07908f2 0x254449683bd126e 0x356051807901aa) (w 0x23941de883311ed 0x1e405180d512a2 0x3560a3828e8147 0x36c0cf413984e6)))) (q (q (q (w 0xc4411580150ece 0x57415b883305e2 0x69c27e838708d6 0x20a00ac07908f2) (w 0x5447b4083914e 0x238206dc07911ca 0xb64321897101ba 0x4fc36680a9004a)) (q (w 0x43c2ce826908aa 0x130c001861f004a 0x50435f40dd87ba 0xadc0c986c701ba) (w 0x28c27e83c1078a 0x1e400a84790052 0x263433740db81b6 0x36c36b40dd8ebe))) (q (q (w 0x841694015802a 0x28cc3f881ad09ba 0x54051807908f2 0x21843d580db868a) (w 0x14b434683030d7e 0x28ca087c079002a 0x15c42e482df09b6 0x11e41e082f111d2)) (q (w 0x1e400a852d0146 0x14b408786fb117a 0x228a087c079002a 0x19c20a0c0a301a6) (w 0x95c0658693005a 0x504423402d87ba 0x1e400a851f005a 0x1cf40a080a3021e))))))) (q (q (q (q (q (q (w 0x1b22016c1410ec6 0x22ec30f41418f56 0xf7403c80150a5a 0x11f430c415d8146) (w 0x28c014898d114e 0xb40a0815d021e 0x19ba0a0c6c7005b 0xa44c680c508fa)) (q (w 0x504016810f0146 0x1b5c0d380da805b 0x13c401686b70eda 0x36e06c87fc805b) (w 0x18b42f589e50d91 0x187406d82f509e2 0x13dc0518a3309b6 0x1e423c802d002a))) (q (q (w 0x18b4065867081b7 0x744c684f104ae 0x36c06b82df0126 0xa427b802d021e) (w 0x11e40518a3309b6 0x124200ec01500f2 0x362041c0930106 0xe943fe80d701c6)) (q (w 0xa426d801d0106 0x11e401684f71466 0x5428f852d0146 0x229c3af401d80f2) (w 0x234c01480a3005b 0x147c00e870f0986 0x20e03c80150a5a 0x69c41980211079)))) (q (q (q (w 0x18f451984dd0db2 0x7405184790106 0x5603c80150a3e 0x20200ec7ef1089) (w 0x28043b04021908a 0x12643f140798c5a 0x55c2e9856c8107 0x1b1416c86c68147)) (q (w 0x36613b892481af 0x36e35f86590dad 0xfac071c00f0d31 0x38a087c3ed122a) (w 0x5fc0e940e38026 0x1c041de86fe8283 0x5762fb861082af 0x1d2a0b6c1ff0d91))) (q (q (w 0x22220cec0930782 0x229c3a7419f84d6 0x3cc04c8046834f 0x2a42a586a48353) (w 0x3ce02380f28357 0x97407e89190cd9 0x1bec39e82730152 0x21cc0ce87d30e76)) (q (w 0x130c02b877714ea 0x6762908029084e 0x7143a0844d0e79 0x1d2439d80150e86) (w 0x26c087419d833a 0x26e1e3852106aa 0x43e29088730339 0xaac39e80350e75))))) (q (q (q (q (w 0x43c245846f002a 0xec43b486f6806b 0x24aa0cec40d021f 0x277c28a832506ae) (w 0x540844037806e 0x71601a81ad8e9a 0x73e3a184ef0e99 0xa413c881f1339)) (q (w 0x7a612e81ca83a7 0x1ac034863d0c2a 0xa414082d50642 0x1fa413b84990876) (w 0x543c9870f0f12 0x7e61e381910916 0x1a431981e90c1d 0xfd419041e980d6))) (q (q (w 0x1d541f380ad03d2 0x25cc3f4843b0052 0x16e40fc84ef0e0a 0x179c2f0857d0ffe) (w 0xf1c0c8848b03a6 0x5401a8075038a 0x1e3c27787a283a7 0xd400a81d303f3)) (q (w 0x7fe277865e83a7 0x540e982078caa 0x540fc41d3806a 0xc02105c0350413) (w 0x16f4307831f00a2 0x104c20481cb03d2 0x179c33b857d081e 0x1dfc24c85df0b1a)))) (q (q (q (w 0x74c00a825d09de 0x10ec1e3848b0416 0xa403a8873087a 0x185416a872880a3) (w 0x15f42dc81cb0502 0x8362ef85e70bc2 0x1e24014849904ba 0x21cc21d80510f26)) (q (w 0x1d401a820b002a 0x21a028c3c70916 0x18ca043c06b007e 0x10f4043820b93fa) (w 0xf1c02888730876 0xd400a81c50916 0x9cc014405183a6 0x1bea028c07500a2))) (q (q (w 0x6443c64087874e 0xd400a8051010e 0x1e32028c1d305f2 0x24b40284087802a) (w 0x14601a8015039e 0x24120e7c0150c2d 0x122c0bd803f0172 0x24ca01fc06b078e)) (q (w 0x2c05b802b017e 0x122c00a8905011e 0x8644b1400b80d6 0x6140b8860f0cee) (w 0x179c2be800b027e 0xfc32a83e70a0a 0x13bc3aa802904e6 0xf1c00a8075039e)))))) (q (q (q (q (q (w 0x133a005c4c3038a 0x71401fc191002a 0x98c3b5400b8016 0x71449083c709e2) (w 0x29d431c40b780a2 0x7141e3800b016e 0x2de2388a108017 0xf9c16a87890052)) (q (w 0x5ec21f865f0642 0x543c983c70916 0x1e8c03581910e1e 0x1d7c03a892f1242) (w 0x1ab401589328173 0x1ac24580151046 0x2e448282cb017e 0x1d1c005863d1242))) (q (q (w 0x7141e3848b006a 0x18541c7820c8017 0x97438f85770396 0xa43d1849904e6) (w 0x1c3c53a878900ea 0x122c01a80150f26 0x2c0e283c70322 0x110c41a83208057)) (q (w 0x19dc3078175071e 0x72c0f884ef03d2 0x9cc2bb86a70152 0x5424583c700fe) (w 0x2e61e38a74806b 0x9cc054853d0069 0x71402880750172 0x71401f800b0056)))) (q (q (q (w 0x42a01ac0290056 0xac01a8051802a 0xfc12e8028806b 0x714005802b006a) (w 0xd6109809e8057 0x13f201fc0151149 0x24d204fc015091a 0x5409d40b9802a)) (q (w 0x19940a386be8277 0x17341f6814082e3 0x5061de85f1128a 0x59e0b380cb147d) (w 0x1b5a0bac9c3079d 0x4741d184b709fe 0x11cc01287ed0f6a 0x4ec36c41858152))) (q (q (w 0x4ec02e86d88323 0x77a02ec0150d9e 0x5436741d387a2 0x5060bf814083bf) (w 0x7a628f83c11001 0x19942d583f314b5 0xf143e389d1021e 0x22ec366861f01ae)) (q (w 0xf7402e86bf002a 0x64428f81e90d8e 0x262407941e98dae 0x1b640ba8665096a) (w 0x1efc2e7833d09de 0x16bc00c857d0aa6 0x1ce40b085b50b56 0x5b430f89e906de))))) (q (q (q (q (w 0x9436083c50782 0x1afc00a86cf0da2 0x1b541d2842700ba 0x22ea00cc6c707ba) (w 0x1b1c02e86d707ba 0x27840bb805882db 0x1afc0a780250086 0xfcc131404380ba)) (q (w 0x25c3e386650086 0x9cc2ce88410c86 0x17435f80250052 0x4ec36c83dd0daa) (w 0x1b5c0f480190d8e 0x1b3c504816d0c3e 0x11c47d4019802a 0x1661eb888e8087))) (q (q (w 0xf9c52b855b0231 0x3ee22780fa8277 0xd020b6c0150ea9 0x13bc3b7417592ca) (w 0x7c604b8a5283d3 0x95c01e81b5035d 0xaf40f4403d8206 0x14bc00a8765090e)) (q (w 0x1d8407280790d92 0xc0c015861e835f 0xf1c00a8036836b 0x1ec36340378a42) (w 0x5c406d86650d92 0xa401b8415081a 0xde181802b004a 0xac35f407b836a)))) (q (q (q (w 0x22440e541718606 0x9cc36a86cd0bfa 0x26c0bf81710052 0xc0c015802500f6) (w 0x1c92015c075036a 0x1c2a03dc3e309b2 0xfbc3b5409b80ae 0x109c0d786fe82e3)) (q (w 0x1824391856c82ff 0x14043a741af81e2 0x9cc0d780b30c9e 0x11d4014876d0ec6) (w 0x9400589210ed6 0xf2c00a876501ca 0x11d428041b582fe 0x1d3c3b1876d041b))) (q (q (w 0x1dac05980290c9e 0x1d94072800b1242 0x28c3b1420f802a 0x5ec304864f0eda) (w 0x1dac107810501e2 0xf2c072800b1242 0x246c36481b502fe 0x15b405586088147)) (q (w 0x6bc04b853d0b96 0xf2c227876d04e6 0x1dac072800b0146 0x2ae3b186c91242) (w 0x1dbc074c01501d1 0x2ae055802881e3 0x6bc10680b10c9d 0x208c139874f0bd6)))))))) (q (q (q (q (q (q (w 0x28c1e5876d0052 0x543b280e50016 0x2ac01289210ed6 0x5c432740a38ec6) (w 0x2c294892105b2 0x109c03c846f0d3a 0x1d3c364876d01ca 0x1bfc074876f0052)) (q (w 0x210a03cc7630146 0x22c17140a388ea 0x28dc49c86dd0456 0x1dbc4c686710196) (w 0xb5405b876b0f02 0x1d3c3b6893307ba 0x1ac3b180291046 0x1a7439e88190916))) (q (q (w 0x1e43b080150eca 0x7c4304408b8dfe 0x16ac3ff885b027a 0x19c443b85e10196) (w 0x26341ee82d90a0a 0x22c3c0876f0e9e 0x9cc03c87610ec6 0xf7405140ab8dfe)) (q (w 0x2ac3b5874f0197 0x22c3b180790ec2 0x1d92055c0150eca 0x2ac3b6417183d2) (w 0x5fe0ad89268157 0x1db40e081950ad1 0x5fc3b58487046e 0x5fe1ef8271015a)))) (q (q (q (w 0x59c04283810075 0x25c07d8027053a 0x9cc1ee81950ad2 0x8dc189876d0382) (w 0x5fc3278177090e 0x2ac07286b900ca 0x1e43b086ff0116 0xee0658762804f)) (q (w 0x39435c80150eca 0x22c013876b0156 0x9e3b680790ec2 0x1e43b083dd0ed9) (w 0x21607280ab0d72 0x2143b6827310d5 0x18241b886ff02c6 0x1e43b0808b004e))) (q (q (w 0x122c49940278052 0xfbc39e881905aa 0x543b28471041a 0x65451c894c80f3) (w 0xc1a182d908e6 0x543b280790ed6 0x202c0f44003804e 0x1e601380150eca)) (q (w 0x5e43d884f7031d 0x113c02f80030c9e 0x1d3c3b6876300f2 0x9c014869d1046) (w 0x2cc001864e804f 0x1db43b1844f01ee 0xa441180790e9e 0x5640364003804e))))) (q (q (q (q (w 0xe00186c8804f 0x14f203cc7ed0279 0x30412a408584f2 0x2ae02e86be8117) (w 0x133207bc0a90d49 0xccc17f40fb86ce 0x5419783bd119e 0x36606c808082cf)) (q (w 0x5fe1a6827303a5 0x164415381d10631 0x5ec1e180d300c2 0x1b2a030c17b00aa) (w 0x186030818f8032 0x9401480a90271 0x1afc030861f0d8e 0x4e636c86d700ba))) (q (q (w 0x1994207816b0855 0x4e600c86cb0272 0xfac2e684e90f75 0x1034292844107da) (w 0x1b2c1dd838d0272 0xaa09cc6850032 0x63c02e813900c2 0x11c40ef402b8322)) (q (w 0x502030c6d50d9a 0x1b5c1a385fd07e2 0x1b3c36680d70d8a 0x17435f802b002a) (w 0x152c2d580008273 0x4e609c818e82d7 0x14ac4a089430b99 0xac0b381390daa)))) (q (q (q (w 0x64600c86cb077a 0x1b1c01281850355 0xa436680d70d8a 0x17f40c8817b0c3e) (w 0x4e436a852b0282 0x77c01580190d96 0x4e627f83a28057 0x1b22015c02b0155)) (q (w 0x992015c02b0172 0x2e43648597081a 0x1b62055c0150d9e 0x1b3c01584ef006e) (w 0x2ac30f805d002a 0x2b40144037831e 0x36c1f38a0e8157 0x18401b80d70dae))) (q (q (w 0x190c36386cd0daa 0xa201bc05d0056 0x1b1c01280db1206 0x1b3406b805d0056) (w 0x941f386d6804b 0x2ac01586430d8e 0x9601586430d8e 0xdc01280190241)) (q (w 0x1b12012c21b0033 0x1a5c315402b838a 0x11cc51d4037848e 0x12da02ec13d05b2) (w 0xe432e406188e6 0x4bc385403981ce 0x19603280188157 0x6205cc1c10031)))))) (q (q (q (q (q (w 0x13bc3be40d780a6 0x237c0ae40db8ee6 0x7c02984c481cf 0x1360c1804c80a7) (w 0x48630782b50ced 0x620a0c9210031 0xa7c329410d821a 0x57629180e50c3a)) (q (w 0x620c2c0150d05 0x614072861d0f62 0x13c4279890c831f 0x213400a818f0562) (w 0x2c00c418f8052 0x31c100808e8017 0x9e4056835c8323 0x1cc26180be8357))) (q (q (w 0x4a205fc18f0006 0x34c0678573003e 0xf1400a80bf019f 0x2fe039818f0006) (w 0x202c3a6840300f5 0x192c33680d301ce 0x1cc26180290e7e 0xdd4277860e835f)) (q (w 0x13bc32a407b80f6 0x6d403d88a4836b 0x54014859707e6 0x61c0bc818300e6) (w 0x63c00180bf027e 0x6401a8a1280f7 0x6ac2f181950b9e 0x11c41ee82790a12)))) (q (q (q (w 0x18543be865f0932 0x202c03d87930f12 0x1cc00a802901a6 0x5e40b78183035e) (w 0xc05f813f030e 0x9c3294035831e 0x5406740278c1a 0xee43c44073878a)) (q (w 0x148c0ae809e80f7 0xdbc013811300f6 0xf1401484c30772 0xd4181818f0006) (w 0xf1408687a2804f 0x43203dc18f0006 0x2fe0c78003078a 0x196c2d580ad00f1))) (q (q (w 0x1e140a6829f085e 0xfcc05f867d013e 0x1ec291810f0236 0x5430e802906e2) (w 0x63c00183c501ca 0x9c1ee80350606 0x1e4086861080f3 0x63c00183c5004e)) (q (w 0x7c02684c4804f 0x60c1e280150ae6 0xd418180d3003f 0x4340c78003004e) (w 0x9e0c78003078a 0x13629785230ef9 0x215c2628661024d 0x61c10681910cbe))))) (q (q (q (w 0x1e4c3be87a30f12 0x27c27e80150052 0xc1e28027009a 0x1e601a8303031e) (w 0x19443b8820d0ef1 0x1e40ce829f0ee6 0x5430e8029013e 0xd418183c501ca)) (q (w 0x63c0018027009a 0x63c00183c5021a 0x8442b98052804f 0xf1400a816f019a) (w 0x54063857280a7 0x3440934079878a 0x81c46c846c80f7 0x13bc03d84c510ae))) (w 0xf1400a8029030e 0x1e405f80270a16 0xb640c780030606 0x1ee01a84770032))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58491711151697928791387780509860093977),(1,14362550358),(4,119860593524869),(5,15100084248),(7,119860593524871),(9,119860593524883),(10,231),(12,168),(14,1589839394448777236),(15,72543482177655484204630161),(16,1531277205459083284),(17,548888),(18,12953460911),(19,869278849178771541),(20,52),(21,15101132872),(22,76771438688038811498618905),(24,4685909879624235917343),(26,869278849111334984),(27,85772107948053),(28,10469777501),(29,529876119915433799570598568009),(30,70428415467699243582693526),(31,15033426016),(32,1035941177416278183),(33,65968618546274667738533336743011303429),(35,14647043593583743614985),(36,122060220735641),(38,141300197212256),(40,1040468),(41,72543482177655485278445721),(42,968384431541919879),(43,12952928328),(44,4612122919274396745760),(46,31133566511757490439618580),(48,13134568225872584286281),(50,10268844169),(51,110511590154385),(54,37782510914157413711216669),(56,1207024624592855044),(57,968383881786105969),(58,1843324),(59,1015895),(60,118210923012243),(61,68009198485654813012697173),(62,37782658542155949306093600),(63,131956831412336),(64,8322211925),(65,4612194980716322660381),(66,15385147538217069944852),(67,17047224384),(69,131955825295492),(71,972865490711109768),(72,9445881515601101832366),(73,1753212),(74,1253460),(77,131948912115776),(78,12544348973407935045657),(81,37783101291044113199308873),(82,2150158270771006118239077379776518),(85,8855301930079440609333),(87,15435751508),(90,10470228117),(91,309519165776233375327597371445),(92,127555161325704),(95,1085473623337050197),(96,131955824976004),(98,14362935380),(100,140754602959007),(101,37783101291044113534853193),(106,314456417236916847111884185620),(107,10268778631),(108,391859901187727385),(109,139653413601376),(110,76772619279659530185089077),(112,77380144799410672321093833),(113,131956026753228),(115,1080973871396167761),(116,14362337366),(117,12581251468755078471705),(120,17047404630),(121,8052809881137044401664887366008850),(123,693272114366997164340728242193),(124,111225344855152483302383633),(125,111225344864161882050256969),(126,17114603679),(132,126457260007496),(133,15436079188),(134,16175005889),(135,77380661330763833635692744),(136,93090424349585392206782489),(138,83569394032664),(142,15384967396431199903769),(143,3579078225700204052500),(144,871579306721355262474341589084),(145,688152),(148,80273342496881),(150,14020088505352482988085),(151,8855121764103106338869),(153,15089914069593136472110),(154,876630),(155,1764780104971632271787431219634196),(156,102763306844201000429395988),(157,37782068079683264107937804),(158,12544240884268099248148),(160,16175079577),(161,5152118314705556767108463350685728),(165,1148536666665394383),(168,17046667367),(169,96718677547953526690521113),(171,977386678698819648),(179,123709756727496),(181,8437744867727010797926683699830809),(182,835668),(184,139653413519446),(185,9445602215444967817232),(186,77378373754321719449067670),(191,517282369375194297971451101774061398040608),(194,10469695516),(197,1015904),(198,9445818460804647592017),(199,869278849111351381),(206,77380661330765482903134408),(207,19647332230746031970844692),(210,17046495316),(211,64682143472297535452127257),(212,65968618546274667738533336743011336213),(214,17047289928),(216,633902075796053850299794464944),(217,2535581005434293326926522182180889),(219,1157565306464034966),(221,2150158271677700482952799449350159),(223,1967554682499624905647561659039764),(225,20771459326487225480858085001590751248),(227,38085074311363110877102110),(228,54504919637412299927791182603600052273),(229,96718234826097957221376017),(230,1153061707440644296),(231,10201587736),(234,96718234826099057001693229),(235,96718677692073663508422681),(236,102266259734690),(238,792374714829082662683344633876),(241,1143994578694602855),(243,1481753004465758268),(245,1535796198114762781),(246,131402243891334),(252,139654084739184),(254,86441664311034065799340054),(255,139648446554140),(257,83571205906453),(258,122060287959199),(259,139653413044252),(260,17047617648),(261,139653413011480),(262,309519165776233371479642120221),(274,13134590746619634556964),(276,30528956037008634526957641),(285,12986944723789791436832),(289,122060287959187),(291,85765463941141),(292,2150098845719631791801134525636612),(293,1481739808446947348),(305,122060287959193),(319,8892402629996791210129),(323,71632692189837809425088520),(329,869299742987010207),(330,140751918407849),(338,8194885795656482901275589967519776),(358,9445602249538553487505),(363,13134644787616005333065),(366,77077876473537964384174254),(377,869283249036984348),(381,4888645092304779248445423617441966),(382,900799095948648457),(401,15053020595190753755202),(403,13134644792563942072388),(405,14610298723676822274079),(406,932334193106534532),(410,139650862342208),(424,29231426687488808817556849196952186265974580961305),(425,12987079838376688607257),(431,1080995317645164711),(443,9445602257235269116061),(446,8892344075504718643407),(449,1143983581094977621),(458,633902378027490718114477523101),(460,869298643609600157),(464,15435858007),(468,77379554359468629844836509),(469,1153061706903773374),(473,12986944720490987782175),(475,999917878962102407),(476,4612194980717128228937),(488,1711436584253612092),(500,9445602257235269124253),(503,309519165813126859626725679133),(508,12986944727639021322271),(520,139653412601943),(524,986407080079646870),(530,1148549861476065481),(537,106389051208812818512216095),(562,140199276593302),(583,208920095203435),(585,9445602263832338890897),(586,77380661164111952100982929),(590,309519165997544756919495245870),(600,106114617516182),(601,160950945671164970507236982804),(602,14647012049144898576388),(605,309519165702428384634584989728),(606,1080995317645164718),(608,1144045712428294318),(610,131951194325124),(611,140203706032318),(613,99135754595081671299113028),(625,309519165702374326594508857369),(637,77380661294719090073788573),(643,14430027929),(651,17114579137),(667,37783101282031965672218649),(668,227806659411186194648897077268),(669,9924825742699498405954),(670,1878034033720860692),(672,3514653),(673,11843318661460032880688),(674,14315015698960621871108),(675,15089778950056423038980),(678,3449113),(680,3514649),(681,3547417),(683,12751986841),(684,262470492037476332793191841836),(685,3547421),(686,3383583),(687,1783483730447679532),(688,14352044320389790793794),(689,1819512527466643500),(691,37783101264017566357487648),(692,4612100382582011887636),(693,14429765785),(694,111225787599526599590420497),(695,3547445),(696,118761685852295),(702,3547457),(704,3252549),(707,3481929),(709,14942340130748496445506),(711,14610298737421724516418),(713,80273342496868),(716,160950341060645181805954252820),(723,9408852908468805558429),(729,80273342496852),(732,3449189),(733,3481957),(735,15436079228),(737,140754602934465),(740,864771401797632064),(743,3481969),(746,80273342496892),(747,37782141979267693182967833),(748,1143994578694602878),(750,4612194980716792684617),(757,963850593599782998),(761,5756068777312087449624),(764,4612122903329531953181),(765,475406758186827521280589602841),(769,1035908187637710950),(779,126454038781976),(781,3136248264494130839572),(786,309519165702428384634585186336),(787,684627416702812184),(821,703187724824897537175839735820),(828,84627943571747291191779350),(829,1008889885857849365),(835,126458199769116),(839,1008886589873487968),(845,12987070831176427577376),(850,84627500890423567606513681),(853,309519165776233357734605922340),(858,972895727750684808),(860,119302783664152),(861,38388006895682650913603616),(865,3579051200252807127069),(873,8264848494286016135264),(879,84628017358723585962909721),(887,17614096554156082120668585983861948447),(905,1144024264971296837),(908,711652310518341665),(911,1878069771674361916),(914,1711436584387518493),(922,105014904504479),(961,12102005421855090442248),(966,139653413339200),(973,106115691282594),(979,13023653535211940134932),(985,1711436585461653596),(986,3416421),(991,3416445),(1000,119302649348120),(1003,141304357945408),(1004,141295700901952),(1006,12581116359116990316576),(1008,1153061706769375391),(1013,17114062998),(1014,3416405),(1018,3514721),(1019,139653412798551),(1021,126456722808896),(1023,3449173),(1027,7933005284632488460420),(1028,118210990096519),(1029,17114341526),(1030,1035908187637710935),(1031,8560262140434176327816),(1033,3416373),(1037,2924885),(1040,229253879201812),(1042,29319845709414273399390228),(1043,3514709),(1051,1335446),(1061,126454038454296),(1064,141295700574272),(1066,972861642218995733),(1069,12986944727637813633041),(1073,3449161),(1077,4612122918174146920480),(1080,12581147876616525348872),(1085,37782916796576829731733536),(1089,900825484295184448),(1091,132506722246872),(1094,12987016787981905764384),(1106,126458870620256),(1107,4612122914324849532953),(1111,1080973870121197640),(1113,4612100396326712680473),(1114,37782658519637950900740149),(1119,229254349103124),(1120,99136086640974748669124625),(1121,3579091739247865233428),(1122,3579082728199984250900),(1123,34155733486841473699938324),(1124,15680808885093716000848),(1126,279807093712985204193264795680),(1129,141295700902000),(1134,71333560125763489279221905),(1135,900799097895395409),(1137,240188175866946180767973277704),(1141,140754603065537),(1144,131956831289431),(1146,160950945523554989120541605908),(1150,4685909879623765975069),(1152,2109568691251538389290972765929480),(1155,1927573629621936148),(1156,126457259679816),(1158,1157551556527964224),(1160,3579051200252001648669),(1161,140753059373209),(1163,15975024496765919461384),(1166,15089945617330784911409),(1167,1531270603892400133),(1170,562996686692261913),(1174,16175079625),(1188,7969898751339095335045),(1194,1556503),(1197,17114341542),(1199,16040575151),(1204,11544027286),(1205,1531292598487392285),(1206,12987016787981436035104),(1208,227806659411186194648897060872),(1210,17114063001),(1211,109959484973125),(1212,1153027620230111281),(1213,123314603042287727034376258),(1214,3023129),(1216,14429986975),(1217,140754602877087),(1219,12986944727088862855199),(1220,84627943571735746252578835),(1221,1148536666665377993),(1222,4686035998006323879967),(1224,126458870366295),(1226,968379483134885918),(1227,140753059455191),(1232,140754602934431),(1236,12986944727638753157151),(1238,140200551350302),(1240,99135754568056224505602065),(1243,1144001175092994143),(1247,12986944727638283509791),(1248,1004420922860011550),(1249,17114521759),(1250,111225787599528250737033264),(1252,4612122919273993863188),(1255,240188780329855988082560630792),(1256,1878069770600489028),(1258,8855148785700870807639),(1259,70125999545369695016329352),(1263,9445881515601102094542),(1265,12986944721041146249247),(1269,132506722173121),(1275,4612140932572992053308),(1276,8486204919017993150497),(1280,127558449897625),(1281,37782916828106975731023932),(1283,1153061705292841120),(1285,15385147562959034818633),(1288,309519165813126863475016474677),(1290,4612122919271846379549),(1292,37782510954692559136620573),(1295,2150158270771006118234128973406212),(1300,140203907678424),(1303,140202632290494),(1312,1153061706903773377),(1314,9445777924012505628824),(1317,14429962399),(1320,118761685901462),(1323,237502900961340),(1327,140203303641304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2562921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dcc10682f300e5 0x5401483b900f6 0xd4181818f0006 0x100c073822880f7) (w 0x280204fc30307ba 0x27c3bc8187007a 0x19f406984b1003e 0x5400c805300f6)) (q (w 0xc0c0c78003078a 0x7e05f8027006a 0x13bc01ac0150efd 0x16fa00fc027003e) (w 0xf600f8027802a 0x43c09e83f30fb9 0xdd400c848b0e96 0x197401c8613015a))) (q (q (w 0xa409f81790306 0x1f6427e818b002a 0xf43d287870562 0x7c0408003078a) (w 0x7c040800300e6 0x1ce14a801880a7 0xac401e87d900a6 0xf600f80810006)) (q (w 0xf1401e810d0f41 0x25400f80810006 0xf62458018803f 0x1d82029c1bd0031) (w 0x51c0b086710192 0xf8c0aa886a80f7 0x19cc0a3862e813f 0x53c31f40bf8e32)))) (q (q (q (w 0x73c31e40c782b6 0x105c20e80e28193 0x38e28f81e2819f 0x6202cc3d100b1) (w 0x13cc2f54113890e 0x49e00a890c8237 0x20204ec09d0101 0x544ef4147924a)) (q (w 0x5760be82cc829b 0x70a0b7c9c90101 0x126c0e4417987ba 0x35612e80d48307) (w 0x247a0c3c161037d 0x89c00c40a7814e 0x6461158018831f 0x620d5c2330031))) (q (q (w 0x8dc00c41af846a 0x6f610f8018836b 0x62034c0690031 0x17c00c406b80d6) (w 0x16e02d801880bf 0x62027c04f0031 0x18c00c41a38346 0x660dc801880c7)) (q (w 0x11a0dcc3d707f1 0x38c27e41bf817a 0x131400a81130c06 0x38c1e2811a81c7) (w 0x472071c0150c06 0x2a416c80610272 0xbea08dc7b50fda 0x11424b832d0f06))))) (q (q (q (q (w 0x280c2c381930346 0x8fc2cd80190172 0xf7402e813d032a 0xef423982d90d1e) (w 0x17244f581af00ae 0x2a42ea812904ba 0x44c2c980e30c4e 0x6600a8603098a)) (q (w 0x114030818d0615 0x166c08ec0b90b76 0x17409e8583032a 0x14b423982d90236) (w 0xf742e481af00ae 0x2a42ea8129114e 0x131408980e30c4e 0x265a071c0150c06))) (q (q (w 0x38c34781298a56 0x131408985930032 0x68c1cc40198b66 0xa6441b82590582) (w 0x5440640e381be 0xa409cc0190bd6 0x70602b870c8327 0x54319801f0e09)) (q (w 0x6440de81d88387 0x7161b48432837b 0x7261f382d91405 0x23d421a81fd0375) (w 0x1bba095c12b130e 0x157421a812b06d2 0x154c2da89870a92 0x3ea095c14901de)))) (q (q (q (w 0xcc04440fb895e 0x9bc0ea4033811a 0x6ee0de84e6811b 0x6f628f811309f9) (w 0x73e08088090da5 0x23ac4ad898b06bd 0x5402b85230986 0xf427e41d18606)) (q (w 0x75614d808a83a7 0x15ac28383590081 0x2642020c01504c6 0x64405c41d9802a) (w 0x66422941918226 0x4c0c941998942 0x1c2004c009001e 0x464083801b0a76))) (q (q (w 0x17c09c400f822e 0x7cc05c401381ae 0x7643b0405f83de 0x35e48e832280e3) (w 0x26fa09cc9f70efd 0x340c941df86ca 0x278a003c011000e 0x52431d400d86d2)) (q (w 0x941d440118cfe 0x1c320f1c181058e 0x7a637d87031416 0x18c20f7c3890011) (w 0x7c631486390772 0x30e08280c30025 0x7ce37d83b90e05 0x261c11d83b30b15)))))) (q (q (q (q (q (w 0x23720fec2850ac6 0x16c262420184d2 0x149c503404f809e 0x191c0a2866880b7) (w 0x2cc2ec40c7818e 0x6ac071420f8162 0x6ae340870f0c2a 0x18ec108c3c50081)) (q (w 0x86e1ee825d0433 0x10044e781bf0255 0xf5410a80d70abe 0x4ae0b0836f07b6) (w 0x15ec2a687f50001 0x23409540018af2 0x7f2046c0010572 0x584054800103ba))) (q (q (w 0x16d42a588130512 0x2a433c861b0aa6 0x67c046400182c2 0x19fa046c0a902c2) (w 0x4ae3d289ad1496 0x5c23281db0491 0xa0c000808b0176 0x4ac10c8007011a)) (q (w 0x86c3d287330f42 0x61d2813507ba 0x1fb42a680a701e9 0x61c2bb8579096a) (w 0x162c2c780d7054a 0x5e0548161033e 0x12d440981970499 0x4cc15d85990aee)))) (q (q (q (w 0x25ec2c780d70ab2 0x22e0b080a906d2 0x2360b280cd0205 0x18ac35c866f00ca) (w 0x58c0b0814f0c0e 0x6a42594065874a 0x10c25a40a784ba 0xecc2c780a7017a)) (q (w 0x15e42bd854d0fea 0x9740b0827303ae 0x3ec2c081828087 0x85c06b832b05ce) (w 0x15f443185cf0576 0xa142da85ad0b5e 0x9cc12e8043086a 0xd42053c47506de))) (q (q (w 0xa1406b849d0a86 0x29c02184010512 0x48c23a836f04ba 0x1d5c0b683d707c2) (w 0x1d7a053c3dd0e2a 0x29c066c66f1386 0xf743ad80650e76 0xf740b684ef0072)) (q (w 0xebc031880e80cb 0xf427e81b70182 0xb72053c0cf0782 0x65402981a304a2) (w 0x262c06086ab00c6 0x29c27e81b70ea6 0x1d6c139801504ba 0x48c029c3c1007a))))) (q (q (q (q (w 0x5b413980310ebe 0x332018c06507ba 0x5b401884ef07ba 0x13bc000403187ba) (w 0x1d7400a87910e96 0x1bbc00b40018062 0x16d408881dd001a 0x15442a988130af6)) (q (w 0x80c12e80ef0a96 0x6dc02480bb0c76 0x1ccc053812b09fa 0xf0401e87a10f32) (w 0x1d741ed83d50f4a 0x19fc034808c801b 0x5840a786130c76 0x32032c3c102c6))) (q (q (w 0x1e44000806509de 0x600a80390062 0x19bc02182830755 0x1d5c08984fd1386) (w 0xf84006c51f0e2a 0xf743af873b07ae 0xc435c8a288063 0x408983a50ebe)) (q (w 0xc61ee805107ba 0x40898a290ebd 0x14401883c107ba 0x20840b5403187ba) (w 0x163a032c25d0152 0x3d4182804705ce 0x11e2a585831312 0x25dc4e180650cfd)))) (q (q (q (w 0x1e943a587990e66 0x244c31d40658eba 0x44c26188d300ca 0x234c27e4027804e) (w 0x9c1e081130986 0x129c26081ba804f 0xaa41518735070a 0x294420c82550012)) (q (w 0x44c00a80df076a 0x9a032c0070782 0xc400a879109de 0x147c4d040018002) (w 0xa24142808a804f 0x9a00bc369002e 0x3840b340278842 0x1d42018c1ef0a56))) (q (q (w 0x532045c1130252 0x148420684410296 0xef4277875f011b 0x306045816d0ea2) (w 0x1172066c00107a6 0x2ec1a782570342 0x3bc35281790696 0xb642a585c1008e)) (q (w 0xf0439f811b08e6 0x19cc05f84fd0ee2 0xfc3be851f004e 0xf941ec87790226) (w 0x1dcc38e87750316 0x18bc12e867b002a 0x11e10980b8807f 0x97401f84e30ee1))))))) (q (q (q (q (q (q (w 0x4066818b0c5e 0x10403581ce807f 0xfc020c0d3078a 0xe2c004403f8002) (w 0x2a406a400986fe 0x35627786330cee 0x35e1de8113110d 0x3541de840f0409)) (q (w 0x23206ac273002a 0x138c3c4408d877a 0x2343d1863d04ba 0x64a06ac0d701aa) (w 0x1ac4a48055011e 0x344059801880ab 0x1e40098103020a 0xef406a817b00aa))) (q (q (w 0xf4c066818b007e 0xf9c0c540198002 0xdf4018403f8ca2 0x1484206808d0882) (w 0xf9c1034031877a 0xfc018818b00ab 0x5400083d30182 0x6940b640018032)) (q (w 0x1c041ee870c8033 0x46c2a5403f8dfa 0x26544b4408d81ea 0xf743ad408f8cd2) (w 0x5a40ba40c18f42 0x336003829901be 0x3463c883dd0ea9 0x54452801509de)))) (q (q (q (w 0x35e1c1875e81ab 0xfcc4e08149139d 0xb9c17580a481c3 0x44c0d78394814b) (w 0x35c291803901f7 0x232428d4105800e 0x38607a80e10a9e 0x38405289551201)) (q (w 0x38638a83a5026a 0x9542da80bb122d 0x133207ac3f3086a 0x2ec25580ed12fa) (w 0x3b607a82550a36 0x90405281e70611 0x1cec17e80e101da 0xdd438a83a5026a))) (q (q (w 0x29623884990c0e 0x292070c3c103a1 0x1d4c1f083d70292 0x54068875d0cde) (w 0x2302052c0c101ae 0x184c23880ed8496 0xf744bb87870e96 0xa6c07080a50152)) (q (w 0x34401c815d019a 0x148c08280c1002a 0x45401f800701ae 0x3ea01cc0d50002) (w 0x3b43bc40a5800e 0x11cc0ae860b014a 0x1dc416c80150ee6 0x1944039873f000e))))) (q (q (q (q (w 0x62c3a880a907ce 0x1c04317877d009a 0xe600080d50072 0x62026c16901c5) (w 0x63c3cd405580aa 0x78c052c00707d2 0x14bc03a80550302 0xf4c01c8031002a)) (q (w 0x54000878d000e 0xe61e980390062 0xe400f8001007d 0x39427781c2807f) (w 0x7c1e980310e1e 0x60008039007e 0xc614d895f0121 0x13406f818f12d1))) (q (q (w 0x15842a281188073 0xffc2ad836b06e2 0x28542f3886b07ee 0x159a01fc2790e4a) (w 0x261c00b404d84e6 0x5e0b0896d086e 0x16d4218817f086d 0x15442a987bf0af6)) (q (w 0x49407940558a96 0x77c0dc80430b1e 0x58402a84310d36 0x2460838a1e8087) (w 0xdda060c0070525 0x1c1cc40cd800e 0x35e003849281ab 0x13ea06fc0070929)))) (q (q (q (w 0x1c3cd40e3800e 0x3ce003815c81db 0x78a07ac007100d 0x1c23240fb800e) (w 0x2240f6827e800f 0x3b40fa81f70066 0x62406b82c70532 0xfa019c5310726)) (q (w 0x4ec2b481e50036 0x2261b284ca807f 0x4a060c0c10589 0x35e08180ff0162) (w 0x3340b4818f0181 0x2a40b088c68183 0x3fe00a861701db 0x27e432a806d0f21))) (q (q (w 0x42400a836f09de 0x9e401f4103802a 0x15c32d87a102aa 0x18e4385872f0f2a) (w 0x5408580370206 0x2a446340378002 0x52401c8676807f 0x41600a8705007e)) (q (w 0x54085861709de 0xdc03f80150212 0x13201bc0150002 0x18ac39d875d02c2) (w 0x18a4459874a809b 0xdc097804d01fe 0xef400a88a50002 0x1360aa806c806f)))))) (q (q (q (q (q (w 0x4fc0a4815f0355 0x229c026865f007e 0x1d343af87a506de 0xdc31e877d0f46) (w 0xe8a01bc3bd0002 0x1f8437e406d90e2 0x1fe0a481610cde 0x1bf4428817d01bd)) (q (w 0x14f4326826904e6 0x238c2d582fd010a 0x37e1b7850b111a 0x38e37e885101c5) (w 0x58433789c10c9a 0x142c06f814902aa 0x189411f84ba81bf 0x260c33787530292))) (q (q (w 0x1d7406f825d10a2 0x231c06fc50b0eb6 0x44065867681ff 0x5429187e102e6) (w 0x41c4e18668820f 0x5240aa815f02c2 0x401b80df118e 0x14e405d880a820f)) (q (w 0x3c079865a8213 0x524084823f0217 0x18443f0867d0112 0x16ec4d8806105ae) (w 0x167c2cd855b0b0e 0xb64239813d00ba 0x2ac3d085230f0a 0x41c3c7872f0f2a)))) (q (q (q (w 0xdc00a800101be 0x12ec1228624820f 0x38a088c0a90ea6 0x5240b0866f1382) (w 0x2a43ad875d0222 0x142c0008107048e 0x7421b40e3806e 0x18ec0658630803b)) (q (w 0x38c31986390d72 0xba065c015074a 0x237c0378195009e 0x13409d856905aa) (w 0x2d4325827907de 0x1d24314873b0152 0x25e44664005800a 0x1407980e710f6))) (q (q (w 0x229c37d829b03aa 0x11c4314873b0e96 0x1f8433640058e92 0x1d0445780050292) (w 0x1645386fb0a46 0x18a439d87430e96 0xdc00a80010196 0xe8c40d8326805f)) (q (w 0x1dec3b8803785b2 0x1d443b987790cf6 0x54000802f0e7e 0x13bc3c4402f877a) (w 0x1e4c0828102809b 0x6415880150f1e 0xe40ff404f8002 0xee433a406f82aa))))) (q (q (q (q (w 0xfc0a4806f0022 0x1c9401c865a807f 0x209c1a985e50cfa 0x1e14505813d0b56) (w 0x13c01f87a30f42 0x82c00080190152 0x3b43aa4019802a 0xe600a87050f1e)) (q (w 0x1e943c481b30e1d 0x401c80ab09de 0x6600a820b0032 0x16ac3f6839d01bd) (w 0x44201cc36f085a 0xe4054875d00fe 0x4291810f07e6 0xe600c802f002a))) (q (q (w 0xfe23a84770efd 0x13e38681f30df9 0x3fc05481110eb9 0x401c804f02c2) (w 0x42c30840398032 0x2244d88061047e 0x156c2c385bb0212 0x5242cf859b0672)) (q (w 0x4f402e82d9019e 0x1d6c087867d0152 0x1e5439785230fc2 0x2ac00a878f08e6) (w 0x6400080390f0a 0x7c43154019805e 0x6b400cc0190c76 0x1d2c002873a8073)))) (q (q (q (w 0x1d0c31480010072 0x4f2002c019002a 0x1d5200cc7510cf6 0xda01cc77f0bba) (w 0x1be3af87890152 0x1fe0c080a501f5 0x5401c84ef00dd 0x54000820b0316)) (q (w 0xe600a81f9000a 0x1d443b8867b006d 0x14840ce40378ee6 0xde00a803700df) (w 0xe401b806f0ef1 0xbc00a80010316 0xac39f402f800a 0x2312002c005005e))) (q (q (w 0x1ad4080813f012e 0x4c1e280d3012a 0x155a015c36f00f2 0x19f435a82630262) (w 0x1e843d1870b131a 0x7c1e280010056 0x36c00280790026 0x25c00e402b802a)) (q (w 0x34c35a8101027e 0x209200ec7870ea6 0x4ac0a780d310aa 0x7404a83b905b2) (w 0x1e4009836f009e 0x761e2801f0a16 0x295c501855b001d 0x19f403e865b00ba)))))))) (q (q (q (q (q (q (q (w 0x1fac09f8177012e 0x184406986b50202 0x160c2d5808910b6 0x9cc16c847313a2) (w 0x1e843ad870b0f0a 0x5400e878f0f2a 0x4c0728023003e 0x1d42007c3c500f2)) (q (w 0x1de43b8818b0146 0x4015800f0ee6 0x2842007c005002a 0xfc3aa877f05b2) (w 0x1d7c38980b6803b 0x1e3400e84ef0f12 0x62c00f801503f2 0x4007806f084e))) (q (q (w 0x3e00283c5002a 0x7143358091022d 0x5dc04b866d0c96 0x1ad408087eb027e) (w 0x181439d82db01a6 0x66411280f90336 0x156c2dc85cf0fea 0x17842f185e50e7e)) (q (w 0x2dc096800b0bce 0x6b43a588af04e6 0x1d2437d874108e2 0x4c00787450e86) (w 0x7c1e280150002 0x14072802300f2 0x17943fa8352800b 0x1dfc4c087b30cee)))) (q (q (q (w 0x540e187930f22 0x18f429b8788801f 0x3c0a881a509de 0x4e2998072801f) (w 0x54009800f01b5 0x1e342978072801f 0x1e92007c015001e 0xac4009401d805a)) (q (w 0x4e0008005001e 0x185416a806913ad 0x109c459818a8057 0xbe181800a805b) (w 0xaa016c02d00a1 0x1e242bb80b70396 0x1e4c3af80a90a7a 0x9cc017825d005a))) (q (q (w 0x3c00984270316 0xf41e080150002 0x1ca007c209000a 0x1f5c039401390a2) (w 0x188c2fd80128057 0x4e070850b0056 0x2a405d87a7002d 0x1cc095875d036e)) (q (w 0x142c399818b02c2 0x9741d281350782 0x229c0298754802f 0x1d42015c017002a) (w 0x109400b802b1166 0x27140ca8046802f 0x16e42e7836308a6 0xb542f085e30642))))) (q (q (q (q (w 0x126405b8063025a 0x90c31884c508e2 0x18cc31d80a7076e 0xf0401e8015002e) (w 0x1400780010026 0x1c2c09787788027 0x3c21280e10026 0x2c299400f800a)) (q (w 0x1cc00f80e50606 0x4c05380488027 0x1e42002c005001e 0x634217400f802a) (w 0x1fb42dd85ab00c2 0x4f400889b70b36 0x1e1c3ae80a91302 0x44c0d7852d0c76))) (q (q (w 0x130c0e0800f0e1a 0x4f40758676801f 0x1dfc3aa80a91302 0x70c3a187930e0a) (w 0x161c08e4011802a 0x4f402e859b032a 0x18f43af80a905b2 0x14b4026847309de)) (q (w 0x44c26181af00ae 0x125c10086468027 0x1843928505036a 0x16ec2f28601011e) (w 0x209c0ca89b106a6 0x1742c185ab0b36 0x2a444181e9027a 0x1c3c38184730dfa)))) (q (q (q (w 0x4400986fb0c46 0x3e0008005001e 0x5408683bd01b5 0x1400780150f1a) (w 0x147c520810c801f 0xd8c022806c8023 0x125c0da84ed0172 0x16ec4d880610c02)) (q (w 0x1742cd81950b0e 0x1c0c4418473027a 0x188c38286fd0152 0x44c00a80110df6) (w 0x67438040138a3e 0x147c009801102ae 0x5400083a5001e 0x229c3c8400f800a))) (q (q (w 0x13bc00a80118eaa 0x1cec453874a8027 0x4e009801c802f 0x760c588b30115) (w 0x1400080c90026 0x2f40214013801e 0x9cc29e80ef0b56 0xae0b0825d00aa)) (q (w 0x1efc16b80590019 0x26402185ab0f6a 0x19bc23982730056 0x97438a87530eba) (w 0x9c00a801102c2 0x1a006c3a5026a 0x65402280bb0322 0x25dc02e89710a72)))))) (q (q (q (q (q (w 0x3405488a70f0e 0x97400a80170022 0x14007801302c2 0x147c0e6400d8002) (w 0x2fc022808c802f 0x6540da80270172 0x15bc07b824f0c16 0x22fc00c854b0b3e)) (q (w 0x1dc439f87730cf6 0x62c13980170ea2 0x3400a825d0226 0x14009800f0002) (w 0x18c445a863a801b 0x3c006862b0c52 0x15c043400d8002 0x3418180050986))) (q (q (w 0x80c4db88c2801f 0x372009c1610eba 0x740328013114e 0x140068001001e) (w 0xf0451480150416 0x36002800d090a 0x3e05880b301e9 0x19da009c01f010d)) (q (w 0x1e4c3c8898d00ca 0x3c32e4017802a 0x141c080867f11fa 0xf143d280d300ca) (w 0x13bc00b400f80d6 0x50a00bc0130422 0x40409f83f3041e 0x34c2b886b50092)))) (q (q (q (w 0x4c04a800f002e 0x3e10883c500d6 0x4e00f81410e01 0x178432887ff12d5) (w 0x5043a885050082 0x3c0c5801304e6 0x1400683c5037a 0x9406a40018002)) (q (w 0x22002c0cd0182 0x262228449080e 0x27a006c00100e1 0x18b43b6827906de) (w 0x3e000876b0006 0x9e41f186250efd 0x4e27980150f22 0x5400984f313f1))) (q (q (w 0x5e00a88f08027 0x252009c00f0026 0xdbc07281c30d86 0x23c4007801309e6) (w 0x193a007c015001e 0x1a1a009c001030a 0x3e00a8001001e 0x439e80151211)) (q (w 0x3c2006c00d001e 0x145c37f400f8002 0x69c31640198002 0x76000876d0006) (w 0x641f98a190e9d 0x1db40aa800f003a 0x3e00080030c5a 0x6631a801f0e0d))))) (q (q (q (q (w 0x76387801f0c79 0x31c31180670c01 0x9e03b800e804b 0xae3e8885109f9) (w 0x25ec00d81e50a8d 0x4ec2b4837506da 0x9e40568911023e 0xf4015401b87c6)) (q (w 0x74a015c01b0606 0x13cc0e1402d879a 0x1e7400d875e806f 0x9e41f186bb0e6e) (w 0xc601888ea8073 0xfe00a86fd10a2 0xe401f81eb0139 0xf8c35d83030136))) (q (q (w 0x1d5c0e3403984f2 0x45c0fd81e104be 0x15040a986df0cd6 0x241c2fc85770a96) (w 0xe4453825d010a 0xf8c13c80a10d76 0x64277802a8073 0x8c181809b0386)) (q (w 0x179424740198072 0x2b4010801b104e 0x6e15880230246 0x2b40b7897513a9) (w 0x18e4016875b0a66 0xe400c82b10036 0x3e013800f001a 0x108c11084bd098d)))) (q (q (q (w 0x28bc2f98619058e 0x9400f85230536 0x5140e184ef003a 0x4fc0aa815b02b2) (w 0x4c0068015001e 0x1d8a006c00100e2 0x543b2874f041a 0x1dac39e80010eda)) (q (w 0x20c1d0400f8002 0x1d400080c5002a 0x5400788f1001e 0xc316400f801a) (w 0x400dc0370033 0x7e00080e8803b 0x3200bc0170ed5 0x14bc0e9402380ea))) (q (q (w 0x51c0054025878e 0x401286ff0dfa 0x3400782790606 0x3643aa400b8046) (w 0x40b8802f09e6 0xf427e8521002a 0x2c006800f078e 0x4049400b8026)) (q (w 0x59406180d6801b 0x4e00a884a801f 0x1d943a7803b0e79 0x400680150ec2) (w 0x8c27980348047 0x1d541dc8742804f 0x8c01384f30ee6 0x1d82011c00d002a))))))) (q (q (q (q (q (w 0x443b94027834e 0x148c018401189e6 0x543b284ef0ede 0xae00086ff0002) (w 0x1407985ab0241 0x13c404e81270fda 0x5406887550e0a 0x764015800b09e6)) (q (w 0x9a002c01d0056 0x1400a80010022 0x3c33b401d801a 0x1fd401089a9012e) (w 0x4b42f085e50ffe 0xf7400a877f0932 0x13cc00a8633079a 0x6400281230016))) (q (q (w 0x8c00e800100e2 0x400b4005801a 0x1fa002c005001f 0x5438280178a5e) (w 0xac005800509e6 0x342718762803b 0xc316825d0e9e 0x312001c01d0002)) (q (w 0x3f420840218002 0x13cc00a85d70cee 0x3400e80050042 0x2430740238006) (w 0x17742e583d30ada 0x1e4c290877f0e3e 0x1d0c1e5817b09e2 0x13cc13980150c66)))) (q (q (q (w 0x7400180230042 0x26005800d000a 0xf1c0288a5f0ebd 0x169c33b4021807a) (w 0xf4c00a87930bae 0x8427884f31166 0xc004802f078e 0x3400e80050016)) (q (w 0x43a74003801e 0x12c0c6806c800b 0x11cc13c81c907ce 0x1d8c327860905b2) (w 0xc0c1e780170066 0x14b402b810d035e 0x1d9407284c30dfe 0x2a4000876d002a))) (q (q (w 0x260018113000a 0x6d4003805f09d9 0x3bc30480bb0726 0x2342a580450096) (w 0x1dbc3b1807b0236 0x2a400a8765003e 0x9c295825d0226 0x43b680050012)) (q (w 0x24b439e40058006 0xc0048027000a 0x13c4002c0010eda 0x2602b86fc800f) (w 0x39400083031489 0x130c00480030226 0x14b43fd40098006 0x1400180150012))))) (q (q (q (q (w 0x401280c48013 0x16a004c0090dfa 0x2e0d785c30872 0xba4239804b050d) (w 0x1e2438986150362 0x1c019800b0f26 0x4340d78303079e 0x130c00a800100ae)) (q (w 0x14001811301ca 0x1c1427980048017 0x2600a80090016 0x2428f852d0669) (w 0x2ba004c0050006 0x36002800b802a 0x2400280150021 0x97409b8676801f))) (q (q (w 0x13cc04082730152 0x3c00a87f701fa 0x24002800d000e 0x6400a8410800b) (w 0x642798001000a 0x6a003c001000a 0x62004c001000a 0x2e00280010016)) (q (w 0x400280130031 0xf7400a8138801b 0x2c040800904e6 0x13cc00080050032) (w 0x2600080050032 0x6400a81411095 0x4002800900e2 0xb448440098006)))) (w 0x640068009002a 0x1c28f8001000a 0x290006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  intro h20 h44 h58 h59 h64 h91 h92 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2562921 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),Z2391,Z3903⟩,⟨(R Z352 u69 69),(R (R Z1551 u90 90) u126 126),(R u124 Z2682 124),Z3980⟩,⟨(R Z615 u92 92),Z1817,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4070⟩,⟨Z819,Z2047,Z3635,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1216,Z2427,(R Z3923 u90 90)⟩,⟨Z471,Z1589,Z2771,Z4000⟩,⟨Z723,Z1870,(R u124 Z3296 124),(R Z4087 u114 114)⟩,⟨Z936,(R (R Z2142 u41 41) u58 58),Z3716,(R Z4163 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1300,Z2482,Z3941⟩,⟨Z519,(R Z1653 u92 92),Z2858,(R Z4020 u20 20)⟩,⟨Z778,(R u37 Z1915 37),Z3337,(R Z4106 u114 114)⟩,⟨(R Z1041 u92 92),(R u124 Z2257 124),Z3786,(R Z1041 u92 92)⟩⟩,⟨⟨Z182,(R u85 Z1475 85),Z2627,Z3961⟩,⟨(R u91 Z558 91),(R (R Z1762 u106 106) u114 114),Z2905,(R Z4038 u90 90)⟩,⟨Z796,(R u101 Z2000 101),Z3522,Z4124⟩,⟨(R u21 Z1079 21),Z2343,Z3876,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),Z2412,Z3908⟩,⟨Z403,Z1561,Z2692,(R Z3984 u90 90)⟩,⟨(R Z643 u5 5),(R Z1843 u44 44),(R (R Z3184 u58 58) u64 64),Z4074⟩,⟨Z823,Z2051,Z3658,(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z1220,Z2437,Z3928⟩,⟨Z475,(R u91 Z1596 91),(R (R Z2804 u114 114) u126 126),Z4004⟩,⟨Z748,(R u101 Z1891 101),Z3300,Z4092⟩,⟨Z972,Z2201,Z3758,Z972⟩⟩,⟨⟨Z156,(R (R Z1311 u25 25) u58 58),Z2487,Z3947⟩,⟨Z543,(R Z1658 u92 92),Z2872,(R Z4024 u20 20)⟩,⟨Z784,(R u101 Z1937 101),Z3432,Z4110⟩,⟨(R u85 Z1060 85),Z2267,Z3823,(R u85 Z1060 85)⟩⟩,⟨⟨Z186,Z1500,(R (R Z2642 u113 113) u123 123),Z3966⟩,⟨Z579,Z1773,Z2909,(R (R Z4042 u90 90) u114 114)⟩,⟨Z806,Z2019,Z3566,Z4128⟩,⟨(R u85 Z1103 85),Z2354,Z3880,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),Z2416,Z3914⟩,⟨(R u65 Z437 65),(R u91 Z1580 91),(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨(R Z670 u69 69),Z1853,Z3246,Z4079⟩,⟨(R u85 (R u65 Z862 65) 85),Z2056,Z3668,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z99 1),Z1224,(R (R Z2458 u44 44) u64 64),(R Z3932 u114 114)⟩,⟨Z486,Z1606,Z2813,Z4009⟩,⟨Z760,(R u101 Z1896 101),Z3310,Z4096⟩,⟨Z1021,(R (R Z2217 u105 105) u123 123),Z3762,Z1021⟩⟩,⟨⟨Z174,(R u91 Z1384 91),(R (R Z2562 u49 49) u58 58),Z3952⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),(R Z2883 u64 64),(R Z4028 u20 20)⟩,⟨Z788,(R u37 Z1962 37),Z3437,(R Z4115 u106 106)⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3830,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1512,Z2648,Z3971⟩,⟨(R Z589 u44 44),Z1799,(R u59 (R u57 Z3011 57) 59),(R Z4046 u90 90)⟩,⟨Z810,Z2029,Z3610,(R Z4133 u114 114)⟩,⟨(R u85 Z1107 85),(R (R Z2380 u106 106) u126 126),Z3886,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,Z2421,Z3919⟩,⟨Z462,(R u91 Z1585 91),Z2764,(R Z3996 u106 106)⟩,⟨Z697,Z1866,(R (R Z3260 u123 123) u125 125),Z4083⟩,⟨Z901,Z2135,Z3710,(R Z4158 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1228,Z2468,Z3936⟩,⟨(R (R Z511 u90 90) u106 106),(R Z1631 u64 64),Z2841,Z4015⟩,⟨Z772,Z1905,Z3327,Z4102⟩,⟨(R Z1037 u92 92),(R (R Z2222 u105 105) u123 123),Z3778,(R Z1037 u92 92)⟩⟩,⟨⟨Z178,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2567 u58 58),Z3956⟩,⟨(R u91 Z554 91),Z1726,Z2892,(R Z4033 u20 20)⟩,⟨Z792,(R u101 Z1995 101),Z3456,(R Z4119 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2335,Z3866,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,Z1519,(R u124 Z2678 124),Z3975⟩,⟨Z598,Z1811,(R u124 (R u122 Z3092 122) 124),Z4066⟩,⟨Z815,Z2042,Z3616,Z4137⟩,⟨Z1128,Z2386,Z3898,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),Z2392,Z3905⟩,⟨Z391,Z1553,Z2683,(R Z3981 u20 20)⟩,⟨(R Z616 u92 92),Z1818,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4071 u114 114)⟩,⟨Z820,Z2048,Z3653,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),Z1217,Z2428,Z3925⟩,⟨Z472,(R u91 Z1591 91),Z2776,(R Z4001 u114 114)⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R u124 Z3297 124),(R Z4088 u114 114)⟩,⟨(R u91 Z967 91),(R (R Z2143 u44 44) u58 58),Z3718,Z4164⟩⟩,⟨⟨Z139,Z1302,Z2483,(R Z3943 u20 20)⟩,⟨Z539,(R Z1654 u92 92),Z2859,(R Z4021 u20 20)⟩,⟨Z780,(R u101 Z1932 101),Z3339,Z4107⟩,⟨(R u21 Z1046 21),Z2258,Z3810,(R u21 Z1046 21)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2630,Z3962⟩,⟨Z560,(R (R Z1763 u106 106) u114 114),Z2906,(R (R Z4039 u90 90) u106 106)⟩,⟨Z797,Z2011,Z3524,(R Z4125 u114 114)⟩,⟨(R u21 Z1080 21),Z2345,Z3877,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2413,Z3909⟩,⟨Z404,Z1562,(R u124 Z2693 124),Z3987⟩,⟨Z645,(R Z1844 u44 44),Z3211,Z4075⟩,⟨Z825,Z2052,Z3661,Z4148⟩⟩,⟨⟨(R u65 Z70 65),Z1221,Z2450,(R Z3929 u106 106)⟩,⟨Z476,(R u91 Z1597 91),Z2806,Z4006⟩,⟨Z749,(R u101 Z1892 101),(R u124 Z3307 124),Z4093⟩,⟨(R u91 Z980 91),Z2203,Z3759,(R u91 Z980 91)⟩⟩,⟨⟨Z159,(R (R Z1312 u25 25) u58 58),Z2554,Z3949⟩,⟨(R u91 Z544 91),Z1659,Z2875,(R Z4025 u20 20)⟩,⟨Z785,(R u37 Z1959 37),Z3433,(R Z4112 u126 126)⟩,⟨(R u85 Z1061 85),(R u124 Z2268 124),Z3827,(R u85 Z1061 85)⟩⟩,⟨⟨Z187,Z1501,(R (R Z2644 u113 113) u123 123),Z3968⟩,⟨Z582,Z1775,Z2910,(R Z4043 u90 90)⟩,⟨Z807,Z2022,Z3568,Z4129⟩,⟨(R u85 Z1104 85),Z2359,Z3881,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2417,(R Z3916 u126 126)⟩,⟨(R u65 Z443 65),Z1582,(R u101 (R u85 Z2736 85) 101),Z3993⟩,⟨Z671,Z1854,Z3247,Z4080⟩,⟨(R u85 (R u65 Z868 65) 85),Z2057,Z3670,Z4153⟩⟩,⟨⟨(R u65 Z115 65),Z1225,(R Z2459 u64 64),Z3933⟩,⟨Z496,(R Z1628 u64 64),Z2829,Z4010⟩,⟨Z766,(R u101 Z1898 101),(R Z3314 u126 126),(R Z4099 u126 126)⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3763,Z1022⟩⟩,⟨⟨Z175,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R Z2563 u49 49) u58 58),(R Z3953 u114 114)⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1698 65) 101),(R Z2884 u64 64),(R Z4029 u20 20)⟩,⟨Z789,(R u101 Z1985 101),Z3439,(R (R Z4116 u106 106) u114 114)⟩,⟨(R u85 Z1066 85),Z2329,Z3832,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,Z1513,Z2650,Z3972⟩,⟨(R Z590 u44 44),Z1800,(R u59 (R u57 Z3013 57) 59),(R (R Z4048 u90 90) u126 126)⟩,⟨Z811,Z2030,Z3613,Z4134⟩,⟨(R u85 Z1109 85),Z2382,Z3895,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1213,Z2424,Z3920⟩,⟨Z463,(R u91 Z1586 91),Z2767,Z3997⟩,⟨Z719,Z1867,(R Z3262 u123 123),Z4084⟩,⟨Z903,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3712,(R Z4159 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),Z1230,Z2469,(R Z3938 u126 126)⟩,⟨Z512,(R Z1632 u64 64),Z2850,Z4016⟩,⟨Z773,(R u37 Z1907 37),Z3328,(R Z4103 u106 106)⟩,⟨Z1038,Z2254,Z3780,Z1038⟩⟩,⟨⟨Z179,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2594,Z3957⟩,⟨(R u91 Z555 91),Z1729,Z2893,(R Z4035 u90 90)⟩,⟨Z793,(R u101 Z1996 101),Z3458,(R Z4120 u106 106)⟩,⟨Z1076,Z2340,Z3868,Z1076⟩⟩,⟨⟨Z331,Z1529,Z2679,Z3976⟩,⟨(R Z612 u92 92),Z1812,(R u124 Z3095 124),Z4067⟩,⟨Z816,Z2043,Z3618,(R Z4139 u126 126)⟩,⟨(R u21 Z1131 21),Z2388,Z3899,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2409,Z3906⟩,⟨Z400,Z1556,(R u124 Z2690 124),(R Z3982 u20 20)⟩,⟨(R Z617 u92 92),(R Z1839 u44 44),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4072⟩,⟨Z821,Z2049,Z3654,(R Z4144 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),Z1218,Z2432,Z3926⟩,⟨Z473,(R u91 Z1592 91),Z2777,(R Z4002 u114 114)⟩,⟨Z743,(R u101 Z1889 101),Z3298,Z4089⟩,⟨(R u91 Z970 91),Z2170,Z3742,(R Z4167 u126 126)⟩⟩,⟨⟨Z141,Z1305,Z2484,(R Z3944 u90 90)⟩,⟨(R u91 Z541 91),(R Z1655 u92 92),Z2862,(R Z4022 u20 20)⟩,⟨Z781,(R u101 Z1933 101),Z3372,Z4108⟩,⟨(R u21 Z1050 21),(R u124 Z2259 124),Z3817,(R u21 Z1050 21)⟩⟩,⟨⟨Z184,(R u85 Z1487 85),Z2639,(R Z3963 u20 20)⟩,⟨Z565,Z1765,Z2907,(R Z4040 u90 90)⟩,⟨Z804,Z2016,Z3525,Z4126⟩,⟨(R u21 Z1082 21),Z2346,Z3878,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),Z2414,(R Z3910 u114 114)⟩,⟨Z405,Z1563,(R Z2696 u114 114),Z3988⟩,⟨Z647,Z1847,(R (R Z3235 u61 61) u64 64),(R Z4077 u126 126)⟩,⟨Z830,Z2054,Z3663,Z4149⟩⟩,⟨⟨(R u65 Z71 65),Z1222,(R (R Z2456 u44 44) u64 64),Z3930⟩,⟨Z478,(R u91 Z1598 91),Z2811,Z4007⟩,⟨Z751,(R u101 Z1894 101),(R u124 Z3308 124),Z4094⟩,⟨(R u91 Z982 91),Z2205,Z3760,(R u91 Z982 91)⟩⟩,⟨⟨Z172,(R (R Z1313 u25 25) u58 58),Z2557,(R Z3950 u106 106)⟩,⟨Z545,(R u37 (R u1 Z1666 1) 37),(R Z2880 u64 64),(R (R Z4026 u20 20) u114 114)⟩,⟨Z786,(R u37 Z1960 37),Z3434,Z4113⟩,⟨(R u85 Z1062 85),(R u124 Z2269 124),Z3828,(R u85 Z1062 85)⟩⟩,⟨⟨Z191,Z1504,(R Z2645 u123 123),Z3969⟩,⟨(R Z587 u44 44),Z1796,Z2911,(R Z4044 u90 90)⟩,⟨Z808,Z2025,Z3569,(R Z4131 u126 126)⟩,⟨(R u85 Z1105 85),Z2370,Z3882,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1191,Z2418,Z3917⟩,⟨(R (R Z455 u89 89) u105 105),Z1583,(R u101 (R u85 Z2742 85) 101),Z3994⟩,⟨Z678,Z1862,(R (R Z3258 u123 123) u125 125),(R Z4081 u106 106)⟩,⟨Z883,Z2058,Z3689,Z4154⟩⟩,⟨⟨(R u65 Z116 65),Z1226,(R (R Z2460 u44 44) u64 64),Z3934⟩,⟨(R (R Z508 u90 90) u106 106),(R Z1629 u64 64),Z2837,(R Z4013 u126 126)⟩,⟨Z769,(R u101 Z1901 101),Z3321,(R Z4100 u126 126)⟩,⟨Z1025,(R (R Z2220 u105 105) u123 123),Z3764,Z1025⟩⟩,⟨⟨Z176,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R Z2565 u49 49) u58 58),Z3954⟩,⟨(R u91 Z550 91),Z1712,(R Z2885 u64 64),(R Z4030 u20 20)⟩,⟨Z790,(R u101 Z1986 101),Z3449,(R Z4117 u106 106)⟩,⟨(R u85 Z1068 85),Z2330,Z3854,(R u85 Z1068 85)⟩⟩,⟨⟨Z286,Z1515,Z2653,(R Z3973 u114 114)⟩,⟨(R Z591 u44 44),Z1801,(R u124 (R u122 Z3089 122) 124),(R Z4049 u90 90)⟩,⟨Z812,Z2031,Z3614,Z4135⟩,⟨(R u85 Z1110 85),Z2383,Z3896,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1214,Z2425,Z3921⟩,⟨Z465,Z1587,Z2768,Z3998⟩,⟨Z720,Z1868,(R (R Z3263 u123 123) u125 125),Z4085⟩,⟨Z921,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3713,Z4160⟩⟩,⟨⟨(R u65 Z128 65),Z1232,Z2471,Z3939⟩,⟨Z513,Z1641,Z2855,(R (R Z4017 u20 20) u90 90)⟩,⟨Z775,(R u37 Z1908 37),Z3331,Z4104⟩,⟨(R Z1039 u92 92),(R u124 Z2255 124),Z3782,(R Z1039 u92 92)⟩⟩,⟨⟨Z180,Z1406,(R Z2617 u49 49),(R Z3959 u126 126)⟩,⟨Z556,Z1737,Z2894,(R Z4036 u90 90)⟩,⟨Z794,(R u101 Z1997 101),Z3460,(R (R Z4122 u106 106) u126 126)⟩,⟨(R u21 Z1077 21),Z2341,Z3874,(R u21 Z1077 21)⟩⟩,⟨⟨Z334,Z1540,Z2680,Z3977⟩,⟨Z613,Z1813,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R Z4068 u106 106)⟩,⟨Z817,Z2045,Z3619,Z4140⟩,⟨(R u21 Z1132 21),Z2389,(R Z3900 u20 20),(R u21 Z1132 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),Z2411,(R Z3907 u106 106)⟩,⟨Z401,Z1557,(R u124 Z2691 124),(R Z3983 u90 90)⟩,⟨Z622,(R Z1842 u44 44),(R (R Z3183 u58 58) u61 61),Z4073⟩,⟨Z822,Z2050,Z3656,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z67 65),Z1219,Z2435,Z3927⟩,⟨Z474,Z1595,Z2795,Z4003⟩,⟨Z747,(R u101 Z1890 101),Z3299,Z4090⟩,⟨(R u91 Z971 91),(R (R Z2192 u41 41) u44 44),Z3756,(R u91 Z971 91)⟩⟩,⟨⟨Z150,(R (R Z1310 u25 25) u58 58),Z2486,Z3946⟩,⟨Z542,(R Z1657 u92 92),Z2865,(R (R Z4023 u20 20) u106 106)⟩,⟨Z783,(R u101 Z1934 101),Z3380,Z4109⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u124 Z2266 124),Z3820,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z185,(R (R Z1496 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),(R Z3964 u90 90)⟩,⟨Z577,Z1771,Z2908,(R Z4041 u90 90)⟩,⟨Z805,Z2017,Z3564,Z4127⟩,⟨(R u21 Z1086 21),Z2348,Z3879,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),Z2415,Z3911⟩,⟨(R u65 Z434 65),(R Z1579 u27 27),(R u37 (R u21 Z2710 21) 37),Z3990⟩,⟨Z648,Z1848,Z3245,Z4078⟩,⟨(R u21 (R u1 Z836 1) 21),Z2055,Z3665,Z4150⟩⟩,⟨⟨Z87,Z1223,(R Z2457 u44 44),Z3931⟩,⟨Z479,Z1603,Z2812,Z4008⟩,⟨Z757,(R u101 Z1895 101),(R u124 Z3309 124),Z4095⟩,⟨Z985,Z2214,Z3761,Z985⟩⟩,⟨⟨Z173,(R Z1314 u58 58),Z2560,Z3951⟩,⟨(R u91 Z546 91),(R u37 (R u1 Z1672 1) 37),(R Z2881 u64 64),(R Z4027 u20 20)⟩,⟨Z787,(R u37 Z1961 37),Z3436,(R Z4114 u106 106)⟩,⟨(R u85 Z1064 85),(R Z2271 u106 106),Z3829,(R u85 Z1064 85)⟩⟩,⟨⟨Z247,Z1511,Z2647,(R Z3970 u106 106)⟩,⟨(R Z588 u44 44),Z1797,(R u59 (R u57 Z3010 57) 59),(R Z4045 u90 90)⟩,⟨Z809,Z2028,Z3570,Z4132⟩,⟨(R u85 Z1106 85),(R (R Z2376 u106 106) u126 126),Z3885,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,Z1197,Z2420,Z3918⟩,⟨Z459,(R u91 Z1584 91),Z2753,(R Z3995 u106 106)⟩,⟨Z694,Z1865,(R (R Z3259 u123 123) u125 125),(R Z4082 u106 106)⟩,⟨Z900,Z2060,Z3708,Z4155⟩⟩,⟨⟨(R u65 Z117 65),Z1227,(R (R Z2461 u44 44) u64 64),Z3935⟩,⟨(R (R Z510 u90 90) u106 106),(R Z1630 u64 64),Z2838,(R Z4014 u126 126)⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),Z3322,Z4101⟩,⟨Z1034,(R Z2221 u123 123),Z3776,Z1034⟩⟩,⟨⟨Z177,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R Z2566 u49 49) u58 58),Z3955⟩,⟨Z551,Z1724,Z2888,(R (R Z4032 u20 20) u126 126)⟩,⟨Z791,(R u101 Z1987 101),Z3454,(R Z4118 u106 106)⟩,⟨(R u85 Z1073 85),Z2332,Z3861,(R u85 Z1073 85)⟩⟩,⟨⟨Z287,Z1516,Z2659,Z3974⟩,⟨Z593,Z1808,(R u124 (R u122 Z3090 122) 124),Z4065⟩,⟨Z814,Z2035,Z3615,Z4136⟩,⟨(R u85 Z1111 85),Z2385,Z3897,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1215,Z2426,(R Z3922 u20 20)⟩,⟨Z469,Z1588,Z2770,Z3999⟩,⟨Z722,Z1869,(R u124 Z3295 124),Z4086⟩,⟨(R (R Z934 u90 90) u114 114),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3715,Z4161⟩⟩,⟨⟨(R u65 Z129 65),Z1299,Z2481,Z3940⟩,⟨Z517,Z1642,Z2856,(R Z4019 u20 20)⟩,⟨Z777,(R u37 Z1911 37),Z3333,Z4105⟩,⟨(R Z1040 u92 92),Z2256,Z3783,(R Z1040 u92 92)⟩⟩,⟨⟨Z181,(R u21 Z1461 21),Z2626,Z3960⟩,⟨(R u91 Z557 91),Z1751,Z2903,(R Z4037 u90 90)⟩,⟨Z795,(R u101 Z1998 101),Z3521,(R Z4123 u106 106)⟩,⟨(R u21 Z1078 21),Z2342,Z3875,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1548 u90 90) u126 126),(R u124 Z2681 124),(R Z3979 u126 126)⟩,⟨(R Z614 u92 92),Z1814,Z3178,Z4069⟩,⟨Z818,Z2046,Z3620,(R Z4141 u114 114)⟩,⟨(R u85 Z1156 85),Z2390,(R Z3901 u90 90),(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
