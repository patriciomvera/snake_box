import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2751470 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 121510330671253) (lf 1139548160517701820)) (node (lf 97317584773263) (lf 12550856883) (lf 139103053717661) (lf 3195179)) (node (lf 87421443301511) (lf 4094124061) (lf 131407277777063) (lf 3506545)) (node (lf 88521357598865) (lf 127008023044231) (lf 131407143362735) (lf 138549069316126))) (node (node (lf 11074183301) (lf 15906250925) (lf 15101255893) (lf 1148555359906676926)) (node (lf 14161207443) (lf 846777897163571348) (lf 69825364418591) (lf 3211583)) (node (lf 153933305790472) (lf 1135011022429847708) (lf 66528037642341) (lf 3441023)) (node (lf 99517145063557) (lf 15906513101) (lf 141303419347121) (lf 116560312827956))) (node (node (lf 13355901063) (lf 7449600047) (lf 14967087323) (lf 3227907)) (node (lf 86321931657363) (lf 100617327796375) (lf 1843297) (lf 3293515)) (node (lf 1286173) (lf 105015911309471) (lf 68727060930637) (lf 116558433779736)) (node (lf 56628540137479) (lf 14966972615) (lf 991285) (lf 138550679928886))) (node (node (lf 86321394720901) (lf 3288702993) (lf 68725987057741) (lf 3473689)) (node (lf 1237015) (lf 136901614182553) (lf 15436906723) (lf 3514795)) (node (lf 105014166282395) (lf 1613893) (lf 1957999) (lf 123155772080156)) (node (lf 1384489) (lf 1080987069898670224) (lf 17114816699) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 188022797295686) (lf 210015244632158)) (node (lf 6493974569610265067656) (lf 1482805) (lf 1826911) (lf 3326251)) (node (lf 100615985488019) (lf 4094009373) (lf 1071984270166999238) (lf 3424633)) (node (lf 725166411895472272) (lf 647245) (lf 1144045712428351662) (lf 1376296))) (node (node (lf 1006706695) (lf 12684992653) (lf 15101255833) (lf 141304358969585)) (node (lf 1220629) (lf 1499191) (lf 140202833862863) (lf 3408193)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 132506789404901) (lf 86871082516496)) (node (lf 125906229502117) (lf 13758931085) (lf 9445818464107209818288) (lf 126455917625396))) (node (node (lf 13745036271621) (lf 16040468655) (lf 16846151899) (lf 3326211)) (node (lf 117108525670547) (lf 828762948696850582) (lf 193520556802128) (lf 3391829)) (node (lf 121508719730829) (lf 140200551833775) (lf 132507057823949) (lf 126454038577176)) (node (lf 100617059377319) (lf 16040714383) (lf 827477) (lf 1835104))) (node (node (lf 112711552868493) (lf 7583703057) (lf 139103322218715) (lf 3490079)) (node (lf 17044108140551) (lf 4228358203) (lf 130307497435301) (lf 3457383)) (node (lf 105014166282383) (lf 125908377182341) (lf 69826572574799) (lf 136349911810076)) (node (lf 10920688686960707141640) (lf 14295916691) (lf 1711436585126035516) (lf 125358687682646)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 1540282755446259734) (lf 1720444884026638398)) (node (lf 7674638256168252850312) (lf 101716973740197) (lf 53332690001999) (lf 3506485)) (node (lf 118208171532423) (lf 103916399665309) (lf 1071983720075411622) (lf 3539321)) (node (lf 29140078370853) (lf 1794255) (lf 62129454063665) (lf 125355600674856))) (node (node (lf 4764917767) (lf 1433647) (lf 16711852185) (lf 141304224686305)) (node (lf 46731190509587) (lf 170427993604118) (lf 122610245099679) (lf 3522881)) (node (lf 120407194837147) (lf 4228243487) (lf 132506789404841) (lf 125353990062096)) (node (lf 1026915284316102788) (lf 5436465223) (lf 2056371) (lf 1490998))) (node (node (lf 84122371432583) (lf 12819226767) (lf 9224371956933029675162) (lf 3514795)) (node (lf 99516071190661) (lf 101717107974297) (lf 17248821469) (lf 3490135)) (node (lf 8117414157133615939724) (lf 1144019321196298414) (lf 132507057627309) (lf 139648178307096)) (node (lf 127004935774343) (lf 62128917192781) (lf 25233924200) (lf 2031736))) (node (node (lf 113809185431687) (lf 132503030849681) (lf 123709890928845) (lf 3309863)) (node (lf 47830433718279) (lf 12819325107) (lf 1062975421309026468) (lf 3342701)) (node (lf 7010483411371519295630) (lf 1630279) (lf 140203907735783) (lf 1294366)) (node (lf 10920940892388331913224) (lf 981902380739747986) (lf 139105067180221) (lf 138552827412566)))) (node (node (node (node (lf 13221568645) (lf 138555109113976) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 14967038151) (lf 1153061709118554334)) (node (lf 10134659219) (lf 103916265447573) (lf 69825498701855) (lf 3473719)) (node (lf 1253401) (lf 139100905971885) (lf 57731273498665) (lf 3416479)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 13577312605488242360368) (lf 138549740404776))) (node (node (lf 13355786375) (lf 7449485359) (lf 136354475983000) (lf 1157564758855909600)) (node (lf 29138736029701) (lf 105015777091751) (lf 140202699579551) (lf 3342663)) (node (lf 981871590655615122) (lf 69823216705567) (lf 136904835899561) (lf 92369177608216)) (node (lf 30239321546759) (lf 7449731143) (lf 137454121795762) (lf 125356540198966))) (node (node (lf 92919001325701) (lf 3288719401) (lf 53332555816989) (lf 3277077)) (node (lf 117108525670533) (lf 136901614297241) (lf 15101206689) (lf 3375457)) (node (lf 10551960982613777399830) (lf 21475344444) (lf 139104127393965) (lf 100066027552796)) (node (lf 127005875298439) (lf 12396716465226540220432) (lf 17114833147) (lf 123159530176596))) (node (node (lf 927837191354310790) (lf 1080961229026328720) (lf 123709890863261) (lf 3457321)) (node (lf 47832447049751) (lf 16845856923) (lf 61029808136231) (lf 3342703)) (node (lf 8191210140077751713934) (lf 1468229558850871302) (lf 140203907735727) (lf 125354929586206)) (node (lf 8560118009301034123428) (lf 117112149942421) (lf 139104127525053) (lf 131956428636256))))) (node (node (node (node (node (lf 141838207991812) (lf 131956697071716) (lf 141838207991812) (lf 141838207991812)) (lf 385069) (lf 990909030104334484) (lf 1153060608667254972)) (node (lf 114910844559503) (lf 12282388627) (lf 139103053652125) (lf 3244331)) (node (lf 100615985504407) (lf 8389107771) (lf 128108608413863) (lf 3539313)) (node (lf 123705863954577) (lf 117661570228358) (lf 140203773255855) (lf 139648580960286))) (node (node (lf 13221666949) (lf 12684992677) (lf 16711868629) (lf 141304359002361)) (node (lf 12013756563) (lf 828761849185206420) (lf 140202833862875) (lf 3277119)) (node (lf 153933305774088) (lf 1564735) (lf 62129454227497) (lf 3506559)) (node (lf 125906229469349) (lf 14027432077) (lf 9445818464107210014928) (lf 117659824472116))) (node (node (lf 13356032135) (lf 11879702695) (lf 14832853203) (lf 3252619)) (node (lf 99516071190675) (lf 105015642742935) (lf 53332690051153) (lf 3342667)) (node (lf 33537051025429) (lf 140200551866551) (lf 68727060930605) (lf 117657945423896)) (node (lf 10846928735012546469894) (lf 16040714439) (lf 1024101) (lf 139650191573046))) (node (node (lf 95117487743109) (lf 7583703085) (lf 53332555702301) (lf 3490073)) (node (lf 17044108140563) (lf 833265998702641304) (lf 1876069) (lf 3539297)) (node (lf 88521357582479) (lf 125908377247941) (lf 69826572574823) (lf 125354795368476)) (node (lf 26940786663433) (lf 1080987069898653840) (lf 16846119099) (lf 138552693194836)))) (node (node (node (node (lf 9798992004) (lf 131956831289446) (lf 9798992004) (lf 9798992004)) (lf 1532079) (lf 188022797295638) (lf 210015244632126)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 53332690034775) (lf 3178801)) (node (lf 118208171532435) (lf 8389107757) (lf 1071984270166999206) (lf 3449251)) (node (lf 1008894837821505688) (lf 181425459019852) (lf 1974385) (lf 116559507521576))) (node (node (lf 2617319431) (lf 15906349229) (lf 16711868569) (lf 141304358969569)) (node (lf 15944596496403) (lf 1396149973036613654) (lf 123710025097375) (lf 3440961)) (node (lf 32437673631771) (lf 4228309039) (lf 136904835916005) (lf 92368640737296)) (node (lf 125905692565637) (lf 15906611405) (lf 9445818464106941382832) (lf 131953475846196))) (node (node (lf 22541666164741) (lf 12819226791) (lf 14967070875) (lf 3350935)) (node (lf 117110136283283) (lf 855785096552431766) (lf 15101321437) (lf 3359063)) (node (lf 6936696433977169445004) (lf 140200551833759) (lf 132507057823917) (lf 131951596797976)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 827445) (lf 1867876))) (node (node (lf 918828891648401540) (lf 91882494582086001678942224) (lf 139103053766869) (lf 3522847)) (node (lf 30238650343447) (lf 12819341499) (lf 1062977070778040516) (lf 3539303)) (node (lf 105014032031895) (lf 125358554316997) (lf 69826572574767) (lf 138548935098396)) (node (lf 10920940892388331929636) (lf 14698602707) (lf 141304224768237) (lf 126458199326806)))) (node (node (node (node (lf 9463472261) (lf 136355548954736) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 14967038163) (lf 141304358887615)) (node (lf 7674638256168252833928) (lf 103915996995749) (lf 69825498701911) (lf 3522869)) (node (lf 118209782210711) (lf 139100906021045) (lf 1908841) (lf 3187075)) (node (lf 55528357437477) (lf 14631420108) (lf 13577312605488510992464) (lf 126455112319016))) (node (node (lf 4765048839) (lf 3288719399) (lf 16711950489) (lf 141303956250849)) (node (lf 15944596496389) (lf 1396149973036613654) (lf 140202699612319) (lf 3547567)) (node (lf 120407060603027) (lf 8523341871) (lf 136904835915945) (lf 131951059927056)) (node (lf 1026919682631049348) (lf 6376005711) (lf 1859795) (lf 116560447045686))) (node (node (lf 92919001325703) (lf 16040583343) (lf 1810525) (lf 3547567)) (node (lf 117108257235077) (lf 136901614297269) (lf 15101304993) (lf 3539287)) (node (lf 8117414155484147122316) (lf 1144019321196232862) (lf 139104127590605) (lf 86871887822876)) (node (lf 100617059360903) (lf 53331750395921) (lf 17249018041) (lf 2064508))) (node (node (lf 96217938927759) (lf 97318390276241) (lf 139103322218709) (lf 3326247)) (node (lf 47832447000599) (lf 12819325083) (lf 1062977070777794724) (lf 3244399)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 132507192058063) (lf 116558836432926)) (node (lf 101716168335525) (lf 1744981) (lf 141304224653533) (lf 139652339056726)))) (node (node (node (node (lf 10000375941) (lf 139654620758136) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 14430036119) (lf 1153061709118554302)) (node (lf 10403094675) (lf 101716973625493) (lf 69825364451415) (lf 3506487)) (node (lf 13745439023113) (lf 139100905971869) (lf 66528037642343) (lf 3359103)) (node (lf 99517413531813) (lf 7315628109) (lf 13577312604388730732592) (lf 139649252048936))) (node (node (lf 11208351879) (lf 4228243495) (lf 136354475966616) (lf 1157563659344281824)) (node (lf 46730922074117) (lf 105015777091735) (lf 140202699514015) (lf 3162443)) (node (lf 981886983952629915) (lf 69823216672815) (lf 136905372803241) (lf 98966247473176)) (node (lf 56628540153895) (lf 14027448519) (lf 1024121) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 3288719377) (lf 53332555767885) (lf 3375385)) (node (lf 117110136348821) (lf 101716973658265) (lf 17248821409) (lf 3440993)) (node (lf 10551960982613777367054) (lf 175926021685296) (lf 1080994217999302828) (lf 1277980)) (node (lf 819750800968704134) (lf 132506252353743) (lf 16980599003) (lf 125358553464916))) (node (node (lf 26939175854089) (lf 12282405043) (lf 139103322218653) (lf 3506473)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 1612349146718330950) (lf 3375473)) (node (lf 88521357631641) (lf 127008023109831) (lf 132507191861423) (lf 126454441230366)) (node (lf 8560081976655523119240) (lf 14832804037) (lf 1153060609606910172) (lf 136354475212896))))) (node (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 163831125229612) (lf 1761367) (lf 2089087)) (node (lf 97316510998665) (lf 12550824083) (lf 8265136760400524181660) (lf 3260715)) (node (lf 100615582834823) (lf 4094074925) (lf 127008828350631) (lf 3252619)) (node (lf 88521223381137) (lf 126457663250566) (lf 1080995317645164718) (lf 98967321215016))) (node (node (lf 13221798021) (lf 11611185293) (lf 14430150809) (lf 141304359002353)) (node (lf 14161240211) (lf 846776247694688404) (lf 123710025162959) (lf 3350935)) (node (lf 10805780631) (lf 4228341815) (lf 66527500738601) (lf 3539327)) (node (lf 125905424130181) (lf 14832738501) (lf 9445818464107210014896) (lf 123157382692916))) (node (node (lf 1122313) (lf 12819243183) (lf 16846135515) (lf 3260675)) (node (lf 117108257235091) (lf 855785096552530086) (lf 193520556818524) (lf 3178833)) (node (lf 51131384569877) (lf 140200551866527) (lf 13429788191944442740780) (lf 123155503644696)) (node (lf 10847144907794660253702) (lf 13893165199) (lf 1024085) (lf 1736788))) (node (node (lf 95118293082253) (lf 3288670225) (lf 68725987057693) (lf 3522841)) (node (lf 30238247673875) (lf 1116994424628641944) (lf 130307766132901) (lf 3359079)) (node (lf 105014166282391) (lf 117111747289221) (lf 62129856897103) (lf 126454307012636)) (node (lf 57727649128487) (lf 14430150867) (lf 1144052860663316666) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 12483674284) (lf 188022327394326) (lf 210015244501054)) (node (lf 7674638247921714299016) (lf 4094074901) (lf 69825498701915) (lf 3244337)) (node (lf 118209782145171) (lf 8389107741) (lf 1044962122311188646) (lf 3473785)) (node (lf 1008894837687255184) (lf 1695949) (lf 62129856946257) (lf 117659019165736))) (node (node (lf 4764803079) (lf 15906218125) (lf 16711950549) (lf 141304224751857)) (node (lf 29138736029715) (lf 170428463505446) (lf 140202833862815) (lf 3473729)) (node (lf 87421711769747) (lf 4228309023) (lf 128108608659625) (lf 1179664)) (node (lf 125906229436549) (lf 15906480269) (lf 2056419) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 11745419407) (lf 14698569883) (lf 3449251)) (node (lf 99516339658901) (lf 855784546461073558) (lf 17248821471) (lf 3424599)) (node (lf 8117288054694580748428) (lf 140200551768223) (lf 139104396091597) (lf 136349643374616)) (node (lf 100616656707719) (lf 1712209) (lf 696373) (lf 1884262))) (node (node (lf 918828892453707908) (lf 97318524493969) (lf 121510733455517) (lf 3227941)) (node (lf 47830836387863) (lf 12685107355) (lf 1062977070778040484) (lf 3178861)) (node (lf 122606218076311) (lf 116561924366468) (lf 13503521126143398363182) (lf 139648446742556)) (node (lf 10920940888539839889416) (lf 14430134419) (lf 141304224768189) (lf 131955757547606)))) (node (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 3288702989) (lf 14430134471) (lf 140204578824415)) (node (lf 1204243) (lf 99517816152213) (lf 53332690001951) (lf 3359031)) (node (lf 118209782145159) (lf 139100906021021) (lf 62129454243941) (lf 3219847)) (node (lf 29139809902597) (lf 1679437) (lf 13577312605488510992432) (lf 131952670539816))) (node (node (lf 10134560903) (lf 4228259887) (lf 123159665344664) (lf 1157564759124410608)) (node (lf 29139004497941) (lf 101717107957927) (lf 140202699579599) (lf 3227975)) (node (lf 102815008776339) (lf 8523341855) (lf 136905372803301) (lf 136349106503696)) (node (lf 1368103) (lf 7449747535) (lf 1859763) (lf 117659958689846))) (node (node (lf 84122371432581) (lf 16040452239) (lf 53332555817045) (lf 3383707)) (node (lf 117110136316053) (lf 101717107875993) (lf 123709890896033) (lf 3277149)) (node (lf 8117414157133615890572) (lf 4228358193) (lf 139104127590573) (lf 92369446043676)) (node (lf 127005875364007) (lf 62128917192721) (lf 16712016057) (lf 2080894))) (node (node (lf 113810124972175) (lf 132503030833321) (lf 123709890928797) (lf 3408169)) (node (lf 47830836371475) (lf 16845889723) (lf 1892455) (lf 3285391)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 132507192058031) (lf 117658348077086)) (node (lf 101716705222823) (lf 1531274456545656852) (lf 141304224653501) (lf 125359358771296)))) (node (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 122609976533143) (lf 1153061709118423230)) (node (lf 14161191059) (lf 103915996881045) (lf 52232909938719) (lf 3522871)) (node (lf 153933305790484) (lf 139100905906333) (lf 62129454243881) (lf 3383707)) (node (lf 95119098552453) (lf 14027432133) (lf 132507192107241) (lf 100067638165556))) (node (node (lf 13355835527) (lf 3154436111) (lf 1794139) (lf 3162371)) (node (lf 46732801155093) (lf 101717107859607) (lf 9371954918371161194702) (lf 3244363)) (node (lf 981886983818403986) (lf 69823216672799) (lf 1080992019110461608) (lf 100065759117336)) (node (lf 30239724199943) (lf 14966989007) (lf 991333) (lf 131953610063926))) (node (node (lf 684626317392527492) (lf 7583703087) (lf 68725987057749) (lf 3408153)) (node (lf 117110136283269) (lf 136901614280873) (lf 9445746397716005126304) (lf 3473761)) (node (lf 88521357615255) (lf 21475344432) (lf 1135039063399170220) (lf 116558702215196)) (node (lf 1035923583082487942) (lf 123709085573265) (lf 16980598971) (lf 126458065109076))) (node (node (lf 44533509398537) (lf 12550840499) (lf 139103053717709) (lf 3522857)) (node (lf 87421443301523) (lf 1548349) (lf 1612349146718330918) (lf 3457393)) (node (lf 88521357631633) (lf 118211393151111) (lf 140203773452495) (lf 131951999451166)) (node (lf 8560118005452542083208) (lf 14832803989) (lf 1153060609606910140) (lf 138553498501216))))) (node (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 52232641372183) (lf 69826438225983)) (node (lf 97317584773257) (lf 837769598330101906) (lf 9298167940976811278492) (lf 3309867)) (node (lf 118209782161559) (lf 4094074909) (lf 131407143297191) (lf 3375481)) (node (lf 123705863938193) (lf 126458200121478) (lf 1144046262788145326) (lf 100066832859176))) (node (node (lf 7231862348606289805445) (lf 15906218149) (lf 16711950551) (lf 141304359002337)) (node (lf 7748434236364146507923) (lf 846777897163456660) (lf 140202833862871) (lf 3375425)) (node (lf 10268893321) (lf 4228341791) (lf 66528037642281) (lf 85771570872336)) (node (lf 99517413499013) (lf 15906480325) (lf 8892402629997261095088) (lf 125356405981236))) (node (node (lf 22541666164743) (lf 11879702671) (lf 14832853147) (lf 3293443)) (node (lf 99516339626131) (lf 855785096552530070) (lf 193520556818512) (lf 3244369)) (node (lf 10478164998020038557708) (lf 105015642808479) (lf 139104396091621) (lf 125354526933016)) (node (lf 10847144912193109417990) (lf 16040845519) (lf 1024053) (lf 1753174))) (node (node (lf 112710479126669) (lf 7583703081) (lf 105181121517887267174711324) (lf 3391773)) (node (lf 47830433718291) (lf 1116994424494424216) (lf 128108474179749) (lf 3424615)) (node (lf 122606352326807) (lf 125907840311429) (lf 62129856897071) (lf 131951865233436)) (node (lf 57727112241161) (lf 14698586323) (lf 2072701) (lf 123159664394326)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1540282755446259734) (lf 1720444884026638398)) (node (lf 7674638256168252850316) (lf 1387141674136010772) (lf 53332690034719) (lf 3391797)) (node (lf 100615985488007) (lf 95509714816837451367415836) (lf 1071984270166769830) (lf 3506553)) (node (lf 1351717) (lf 1794253) (lf 62129856716849) (lf 123156577386536))) (node (node (lf 4764852231) (lf 8707709976289488437388) (lf 15101239449) (lf 141304224751841)) (node (lf 46730922074131) (lf 170428463505430) (lf 140202699612375) (lf 3506497)) (node (lf 102815008792731) (lf 8523341879) (lf 136905372803303) (lf 116557896908816)) (node (lf 810742502202318980) (lf 8707854109071898083468) (lf 2056403) (lf 139650057355316))) (node (node (lf 9740061023700435124228) (lf 16040452263) (lf 16846119067) (lf 3482023)) (node (lf 117108525703317) (lf 101717107974313) (lf 15101305041) (lf 3473751)) (node (lf 8117414157133615939732) (lf 860289795624386718) (lf 139104396091565) (lf 138548666662936)) (node (lf 127005875314855) (lf 62128917192783) (lf 2039929) (lf 1966192))) (node (node (lf 87420906365063) (lf 132503030849705) (lf 139103053766813) (lf 3227943)) (node (lf 30238247673863) (lf 16845873339) (lf 1044961022799544484) (lf 3309933)) (node (lf 105014031999119) (lf 125358017388676) (lf 13503584176538181550126) (lf 92369580261406)) (node (lf 10920940892388331929608) (lf 14698569875) (lf 139105067180253) (lf 136353804124246)))) (node (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 14430134423) (lf 140204578824383)) (node (lf 1812111379) (lf 103916265447589) (lf 69825498701903) (lf 3424567)) (node (lf 7895918115861830975622) (lf 103915996946589) (lf 66527500755045) (lf 3391869)) (node (lf 55528894308389) (lf 6241787981) (lf 13577312605488510795824) (lf 136350717116456))) (node (node (lf 11208302727) (lf 3288719375) (lf 136353804877976) (lf 1157564759124345056)) (node (lf 46731190542357) (lf 101717107957911) (lf 122609976598687) (lf 3293511)) (node (lf 837756402579759250) (lf 69823216705591) (lf 132506789388457) (lf 86871619387416)) (node (lf 56628003282983) (lf 6375989319) (lf 1728691) (lf 123157516910646))) (node (node (lf 92918464454789) (lf 1450033) (lf 68725987057755) (lf 3178761)) (node (lf 99516339626117) (lf 136901614297257) (lf 17248821457) (lf 3318163)) (node (lf 1302559) (lf 175926021685296) (lf 130307497500845) (lf 98966515908636)) (node (lf 127005338427527) (lf 12396644407632502292496) (lf 140754200363192) (lf 117661971955796))) (node (node (lf 927837190414786694) (lf 1080961229026328744) (lf 139103322218701) (lf 3424553)) (node (lf 47832446984211) (lf 12550824091) (lf 61029942616103) (lf 3309935)) (node (lf 8191210140627843072142) (lf 1468220762757849094) (lf 140203907735759) (lf 123155906297886)) (node (lf 6789194545579406164104) (lf 14832804051) (lf 141304224522429) (lf 126458870415456)))) (node (node (node (lf 13221601413) (lf 12685025453) (lf 999917328870719638) (lf 1153061708313116862)) (node (lf 10403111059) (lf 846777897163571364) (lf 69825364418639) (lf 3277117)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 66527500754985) (lf 3408255)) (node (lf 125905692598437) (lf 14832771277) (lf 141303419347177) (lf 1474612))) (node (node (lf 11208417415) (lf 7449468967) (lf 6376104027) (lf 3187075)) (node (lf 83418980840616371454885892) (lf 105015642841255) (lf 8265145767599913156766) (lf 3260747)) (node (lf 981886983952621714) (lf 96114251522628260181950494) (lf 1941613) (lf 1245208)) (node (lf 56628540203047) (lf 16040730831) (lf 991317) (lf 136351656640566))) (node (node (lf 756688309476966532) (lf 3288703017) (lf 53332555767837) (lf 3424537)) (node (lf 7822122132367603810436) (lf 136901614280857) (lf 15504023779) (lf 3490145)) (node (lf 88521357615247) (lf 21475328048) (lf 1135037413527748780) (lf 117658213859356)) (node (lf 1035927981531652230) (lf 1080987069898670284) (lf 17114816731) (lf 131955623329876))) (node (node (lf 88520417992841) (lf 12148170899) (lf 121510330736797) (lf 3162411)) (node (lf 100615582834835) (lf 4094124085) (lf 1612345848116068390) (lf 3482023)) (node (lf 123705863954589) (lf 127007486173319) (lf 140203773452463) (lf 136350046027806)) (node (lf 8560118009301034123400) (lf 14295802005) (lf 1153060609606779068) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b6a40fc32d06b1 0xb1a410c65f0e16 0x684153482384f6 0x1b2c207482581ae) (w 0x484413c65b0caa 0x20ae38e86ca9053 0x1b3c32786e909fd 0x20b638e86948c9f)) (q (w 0x20c6157882f8cb6 0x1c6438b4833823a 0x20de2da850a906b 0x182a41cc0f30239) (w 0x66c2ad483b8ac6 0xfe41d382a50346 0x1c4046483d8b6e 0x4fa038c39300da))) (q (q (w 0x20fe0a6815505da 0x102c420c82b0cb5 0x1832422c1211087 0x211e366864d0e42) (w 0x17ea424c0f9055d 0x344005484b8bb2 0x1c7438d484d8186 0x211e423840a909f)) (q (w 0x212a428c0f90942 0x10c43e248538c46 0x1cfc42bc7d110ab 0x216e21987c890b3) (w 0x217e39f885d8fa2 0x1aa2333c7190ccd 0x17642ff48618e32 0x219638e86d890c7)))) (q (q (q (w 0x21a626388678e36 0x1b3e37486ff0d9d 0xb1a435c34b0595 0x1c64364486d8696) (w 0x219643286ca8d93 0x1b7a437c1cf0a19 0x21ce35788718dc2 0x21843474875898e)) (q (w 0x1c8a43bc28f06ae 0x17642fe48798ca2 0x21f6197860c90f7 0x218a43fc71d0d4d) (w 0x177417d48818c4e 0x221641686a69107 0x832443c35d055a 0x5ec0b948898336))) (q (q (w 0x114c29f86009117 0x223e31187d4911b 0x22463e280d50f3d 0x17f2449c5470c05) (w 0x22141ae48958b62 0x226636c84c6912f 0xe2c34386d70d81 0x9fc150489b840a)) (q (w 0x2a44fc0cb113b 0x192c34448a18196 0x7341654689840a 0x229618d85fe9147) (w 0xd72453c5dd0419 0x1c6434748a98646 0x1f4421587c69157 0x22be0e7850e915b))))) (q (q (q (q (w 0xb2a458c31b0541 0xd0c10648b38392 0x1c6e43f871a8687 0x175a45ac6230bad) (w 0x1c2c38448b785ba 0x1b9245cc6ab0e13 0x16dc16446e58e3a 0x22ee22985fe8e3b)) (q (w 0x81245ec46f0725 0x11ec45246878d0e 0xfbc0998450917f 0xfbe38d883a8267) (w 0x22c20a3c465028d 0x3fc00548c184f6 0x23163e188c3820a 0xd62463c37b0f8d))) (q (q (w 0x170c3e548c9910a 0x23362e587ca9197 0x18da467c0dd1141 0x221a468c55f0b4e) (w 0x1fb4469c32f04ce 0x2356311862d0fe6 0xaaa46bc25706bd 0xb7c3d042ab910a)) (q (w 0xb4c39e48d98e82 0xb7c3ce48db8e76 0x221a46dc8db05b2 0xcbc1564887865e) (w 0x237e353835891bb 0x238619788c90559 0x19d238bc8610e2d 0x1aaa33ac68f0e32)))) (q (q (q (w 0x1572430c6770e16 0x112c25e48e3874e 0x5c60bb81710782 0x1a7420886530da5) (w 0x112e2f185b88823 0x102225ec2b505c5 0xab434d86510da2 0x1b32472c32f0926)) (q (w 0x23a639088e78e16 0x1022475c33506b9 0x1862476c6550d96 0x1c2c34b48ef8bb2) (w 0x1a5e30682ad0e42 0x13ac27782270ab9 0x884113820091e3 0xc6410648f38aba))) (q (q (w 0x23de385867691eb 0xa8447cc31311e9 0x23f644482a291f7 0x23fe32a86950561) (w 0x1022480c27b0545 0x17143a749038926 0x241e2e48746920b 0xd72484c30711c1)) (q (w 0x11bc228490b8d4e 0x9f4106490d8262 0x2446197835c921f 0x16e2489c55309d9) (w 0x245e14289158bba 0xd9c0cf800b041a 0x24662a984eb09da 0x83248dc17d02ed)))))) (q (q (q (q (q (w 0x22f248ec315063a 0x8c1d748bd8906 0xe4c106800b0ab2 0x544098812f0136) (w 0xebe45e891d02aa 0xe4c00585db0265 0x22f41d7806700c2 0x2c010822e8267)) (q (w 0x5442ee809b041a 0xe8c041860102aa 0x247409983df0742 0x22f4126807700f2) (w 0x5cc17983508107 0x192c324413382ee 0xbce13f80a682a3 0x13bc11085a111c5))) (q (q (w 0xb740d184ed0402 0xd04111820c8747 0x9ec41182a30542 0x168614085b8875f) (w 0x12f2324c6e10da1 0x31c44e44bd8522 0xb1c191860c8c97 0x148c0cb81ea913b)) (q (w 0x247e140820c91c7 0x16e2490c0d71181 0x156410649238bb6 0x17fc2ed85dd0726) (w 0x249645e891d0c06 0x249e262887306b1 0x16941dd85510725 0x8842d145518b56)))) (q (q (q (w 0x219426249298b56 0x24b620c861e9257 0x1e82497c4190c31 0x1a6c15847a18b8e) (w 0xd72498c6d10ca2 0x7d40ed493384ce 0x178410649358486 0x24e613381ee926f)) (q (w 0xdc449dc8e50f61 0x194c332493d836a 0x24fe21187c48ccb 0x131a4a0c0e10241) (w 0x2dc3ab494387aa 0x25161e684c88eaf 0x190632186410005 0x1ec43e7832f1265))) (q (q (w 0xfac22546438f12 0x24ce34486f88897 0xb1a4a3c0e10239 0x25260ea891f923e) (w 0x16e24a5c27b053d 0x8344a4828105ea 0x194c33e494d83aa 0x253e329869c8cfb)) (q (w 0x20944a8c27f0015 0x72c10649538542 0x1a4e329869292ab 0xdb24abc1a91295) (w 0xb4c4804959874e 0x1a0e341820492b7 0x83235ec6bd0715 0x254c188c3170622))))) (q (q (q (q (w 0x6844a8495385ba 0x23f24a8c2a70542 0x1bf247ec5b105de 0x257636e86fd8dfe) (w 0x20524afc4c90b36 0x205a4b0c6230c52 0x20764b0881d0c5a 0x1f543e985d9125d)) (q (w 0x76c2ee85a0925f 0x24a412181f5041a 0x4c422849298b56 0x245a098c5df0966) (w 0x67c005820d07da 0x223c3e94917834a 0x1a3c38c865c92c7 0x141c4b1892e8d1f))) (q (q (w 0xa5c11181ae8e33 0x941b683a50c06 0x7cc25e492f89d6 0x258e2a9892e897b) (w 0x99c0f588610c85 0x7543e587cf0a46 0xe4c10689630a9a 0x12f42dc85db0bba)) (q (w 0x1e240c781b5044e 0x1f2a25ec5d703e6 0x12f449786438b92 0x140c2eb841503e6) (w 0x1c641bd83f30a0a 0x99c47144bd8b8a 0x1e243e7879f0f96 0x24be2e6879e91c7)))) (q (q (q (w 0x234c3d8496385a6 0x232469c7890f9e 0x941ce83a900be 0x1c644b188d292cb) (w 0x12f431681f30b8a 0x2dc3ad41f3836a 0x166c329870292c7 0x253446949678d62)) (q (w 0x24ba4b4c1b5044e 0x25ae0da88d304f6 0xe744b281690125 0x148c39687cb09d6) (w 0x7a40f58045009a 0xd74355864d0cee 0x874112832306a6 0x6d40ea894d058e))) (q (q (w 0x234c3c48267031e 0x16e42ed85dd0726 0x18140da896912d6 0x8415041698c5a) (w 0x253600b805e83d3 0x7cc20d841502d1 0xdec2e28719097a 0x10c28185050e7e)) (q (w 0x7ce11182a082d3 0x12f431681690f9d 0x9fc48a820c82d3 0x17343d544bd8336) (w 0x17242e687a6922b 0x2c48b84bd12cb 0x12f60e585050086 0x12f40d081a512c9))))))) (q (q (q (q (q (q (w 0x1e720b4c41502d2 0x195434a85cd11ba 0x114422984c90db2 0xe4c2ee85b905ee) (w 0x153c2a683cd041a 0x10540fa85a50b56 0x245431685d70832 0x174c2ff41f5836a)) (q (w 0x12f62d884c908a6 0x1c640e781cb03e9 0x141c282837b0b8a 0x18b43e741f58a06) (w 0x7d628181f5116e 0x245614f85ed0b71 0x1ec244bc89711b9 0x25960da8917910e))) (q (q (w 0x254412b80150401 0x2c02188f512ca 0x10c48a827f04fa 0x5f4041813291eb) (w 0x20403f82008107 0x1a5446e87b080ff 0x1d5a040c65b0caa 0x2040914757817a)) (q (w 0xbc40ba40818eae 0x8342ee85b905ee 0x204022820104e6 0x130403b808300fe) (w 0x10c302858b036a 0xbdc178817880ef 0xa1a03fc5dd0b72 0x172439840838146)))) (q (q (q (w 0x9cc034822e8147 0x176c27683930146 0x20c2dc85eb0bda 0x1fc1a8820d02f2) (w 0x1a647a860500ee 0x20448e8065045d 0x1de1398201008a 0x8041978257112d)) (q (w 0xa1400580570f62 0x1dc10685dd0b72 0x221c2e6879c80ef 0xe8402b808d04ae) (w 0xa142ad800b075a 0x162c0e781b50412 0x1564228839280ff 0x16e403f820d0106))) (q (q (w 0x6d403b85f30bd6 0x1e40e785050a06 0x83203bc0430396 0x155422885b905ee) (w 0x13b41c985f30bd6 0x1dc051407f9232 0x23d4021806900fe 0x140c28281cf0396)) (q (w 0x1a4134891680d3 0x6d420c841b082a 0x1cb2034c1cf06f6 0x174c034407787aa) (w 0x171438c81f502d2 0x24243ad40698e7e 0x6d43d8879f124a 0x73c0e58069116e))))) (q (q (q (q (w 0x171438c837b0a06 0x1fe169894a80d3 0x208a040c58b11a5 0x1554276408385a6) (w 0x204041892e8147 0x171438c8069036a 0x6d408988d28103 0x28c48a88e283eb)) (q (w 0x175c1068677082a 0xae415f83410c9a 0x92c1ae81db0d56 0x20402181b50646) (w 0x162c0b4850503ea 0x140c2e2871904ce 0xaca040c0690f12 0x1fc3d841f581d6))) (q (q (w 0x1d6c497831b03ea 0x1a5436f84c508be 0x1a9c35786550ca2 0x1dc419a849906ba) (w 0x6d43c482670102 0x5a439f85c50e32 0x194c371408180d2 0x237417e869d097a)) (q (w 0xe4c2ed85b911c2 0x1ec412185a50a9a 0x24a41e681b503b6 0x180a0b4c62d0bae) (w 0x15341cf8551043e 0x176c2ee8393041a 0x5a40ea82b50b72 0x18b42eb84151252)))) (q (q (q (w 0x141c28180430f9e 0x1a4040837b0a0a 0x482034c5c50e32 0xa040c2b3105e) (w 0x1f4a0b4c63f0c7a 0x1032034c5c500d2 0x10d20fac0f31262 0x1a41f982878982)) (q (w 0xafe37f867880d3 0x21e430443518cc2 0x117c26244158da2 0x15464a981da897b) (w 0x197a2acc0ef0241 0x18f635585ed8e16 0x19461ae863f823a 0x1f0a329c0a90239))) (q (q (w 0xcb4159465f83ea 0x124c49589028cc3 0x19e6084800a8cef 0x10d234ac5d90c35) (w 0x24fc1c1469d87e6 0x1b460348043118e 0x1b4436fc93d0fa9 0x141c12581d50d2a)) (q (w 0x1c66115831e8da3 0x17fc2fd891d05da 0x24ca176c5b907ee 0x1834120856d0652) (w 0x16ac3e747578c12 0x10c20283830776 0x1d6a3cec5070a06 0xcd418387711236)))))) (q (q (q (q (q (w 0x1cb4133835d06be 0x21e61e283c10f12 0x131c1ea879f0706 0xaf416986a70db2) (w 0x175c02181db0572 0xdc424988ed0a06 0x1e74443c7d5080a 0x1b440ed82b90d2a)) (q (w 0x141c28185d70086 0xae434a88868f3b 0x175c02186d103b6 0x21da443c5070a06) (w 0x1d6c19a8197016a 0x1e7c3ea87710f96 0x17fc0bc82fd123a 0x151c2d783f705da))) (q (q (w 0xaf43e785a31252 0x76c15c8695056a 0x1a9c1af419784ae 0x17fc36582fd0caa) (w 0x24a42d783f71206 0xf040cb879b0f2a 0x10d41c183c50776 0x1a5420284c106e2)) (q (w 0x95c02181db0572 0xd7c43f86ca832f 0x14140cb42ed9206 0x1b440ed82d30e7e) (w 0x141c28185d70086 0x197a0cbc8870f3a 0xe0c1e088ef1276 0x65c0e7840506e2)))) (q (q (q (w 0x1cfc2838043036a 0xfde21187c6832f 0x1a40cb865f8f8a 0x19543658902832f) (w 0x1e7603487c48da3 0x108c43bc4930f8d 0xc8c1ea887890ff 0x1a9c36c835d098e)) (q (w 0x99c3cf83710da2 0xd7a368c1cf0f12 0x196c353811d051a 0x38420786cb0caa) (w 0x1e7c3c482670da2 0x10c1c181cf06e2 0x8342f585a0851b 0x1f1c14687ce8da3))) (q (q (w 0x1e7443f862d0846 0x131a146c73f032e 0x23943e348798b1e 0x108c43fc3710f62) (w 0xa363ce81b5051a 0x1f52443c1f50fe5 0xa360cb8623051a 0x72c16e88f912a1)) (q (w 0x234e2118382912f 0x238e0ed827b11f5 0x174c47181d51275 0xdc4469837b0f8e) (w 0x223c02188cf036a 0x7840cb879d051a 0x65c44b8788832f 0x10c3ce828d119e))))) (q (q (q (q (w 0x100c00c800a832f 0xa8c10085b704fe 0x233c4a8819b043e 0x6841f4800a851b) (w 0x243c46782a30b72 0xe442a88487051a 0x23f42118383071a 0x73c0e582dd12a2)) (q (w 0x10c46785050a06 0x1934390887c851b 0x124c20784878d9a 0x193636c84c48aa3) (w 0x65c260828d0f11 0x17942e9861e8f3b 0xf041c881970a0e 0x13ba447c0430706))) (q (q (w 0x1b7c3e348f586d2 0x82c283888f0c42 0xe0c1e081d50496 0x23d4468488f8086) (w 0x16c413f86210016 0xe3446784c10546 0x175c1c183c10776 0x2c0d688d091f7)) (q (w 0x16e431083e911a3 0xe0c1e083bb071a 0x223c47d82930bae 0x1304103824b0486) (w 0x140c2838505032e 0x1b2c20648fb8086 0xd7c13387ce8d97 0x1b2c32a86a711fb)))) (q (q (q (w 0x179431487c701e6 0xdc444785d711f6 0x1e740cb873f0a06 0xe0c1c882fd0416) (w 0x108c0ea87b10086 0x187c36f88c68cab 0xe0c1e085070ba6 0x188446846cb8086)) (q (w 0xa8415385b104fe 0x141c28186cb0bae 0x81c2608197119e 0x19540ea82430496) (w 0xe0c1e083bb071a 0x48232ac0430846 0x1b2e1af863d8c7a 0x95c3e382ed0fa9))) (q (q (w 0x2c0d6855f0b4e 0x18842dc863707d2 0xf0410682ef05d6 0xbf41c1838d0776) (w 0x175c15082230846 0x76c169827b12b6 0xdc4467828d0caa 0x141c28180430982)) (q (w 0x1032146c1970a0a 0xbbc19042ed81c2 0x170c3ed46558456 0x1a414687c48dbf) (w 0xa36302863680d3 0x53a3cec0b90245 0x7d43f8488f825a 0x103c43284c683eb)))))))) (q (q (q (q (q (q (q (w 0x23460768770918f 0x65e2e381970fa5 0x23ee1f482830b71 0x2426064812d014d) (w 0x1a603481970f3d 0x65e03482df0f3d 0x1ed2487c93b0fa9 0x10ac487878d11aa)) (q (w 0x225c47181d50c46 0x10c4268371036a 0x65c3cf87d300d2 0x23bc47287ae832f) (w 0xe0c3d687a30782 0x175c21588db05be 0x10c1b881b5032e 0x1a408c85070a06))) (q (q (w 0x1eb62158068832f 0x65a02ac0550115 0xfc4368484d8b9a 0x9400384ed0146) (w 0x16e21b5c36b06da 0x6bc140800707e2 0x13bc2f58555041a 0x172c3ed46d189d6)) (q (w 0x21343f1836b0da2 0x1eb41c1838d0722 0x73c0ea82890086 0x175c2818505032e) (w 0x10c403482d90a06 0x18b42d5436b80d2 0xdac0da887e8a0b 0xcf4428436b8f5a)))) (q (q (q (w 0x21362e687e48da3 0x188c0cb80690862 0x214447787d490a3 0x1eb41c183c106d6) (w 0x1f5a1b5c5070086 0x10c43f147ad8b9a 0x1a40cb836b0b9a 0x26e04d8172832f)) (q (w 0x16e20b9c3350c19 0x240a17bc2f905ee 0xbe6390870b0d9a 0xd7a1b5c5c50f65) (w 0x215403446cd84ca 0xe0a034c1970b8a 0x24b430f81978782 0x21fe21987fe90a3))) (q (q (w 0x175c16c82e103b5 0x10c43f88510496 0x76c125885090ff 0x171c3d248978086) (w 0x10b42e287a091ab 0x7d43e047a191aa 0x6d42ec87a10e9e 0xaac1ae41f586e2)) (q (w 0x7d40cb86188557 0x140c0348897116e 0x1f620cbc0430a0e 0x108c21387a50b9a) (w 0x225c45b819703eb 0x65e03485070a06 0x10c0cb82b910a1 0x65e28185d70a0e))))) (q (q (q (q (w 0x1f0c1b88427110d 0x65c0da87510ffe 0x140c283806910fe 0x1f0e16985d68f43) (w 0x1f0c3d7842d1099 0x21fc0cb87ff0f42 0x65e03485070a06 0x16523d0c3a709d9)) (q (w 0x18ac3e4484d8a7e 0x65e03481970faa 0xd7a31fc63f06bd 0x12840b94851861a) (w 0x21fe05b875882e7 0x242443c09901bd 0x158c304489780e6 0x14bc31985d691ab))) (q (q (w 0x81c104835291cb 0x14ac26f850c921f 0x1c0028116922b 0x24660328154922f) (w 0x1fa48dc57f0419 0x2a0f4c27b03d2 0x1343964925821a 0x9f40d8829e9253)) (q (w 0x10c164492b8412 0xf0c2c3492d8082 0x24ee26f850a9267 0x1b9c38587210c21) (w 0x1b9e37f86e88c23 0xb12374c5b10541 0xdc427f46ff83aa 0x1c2e09782fa89ff)))) (q (q (q (w 0x1f32474c8e90815 0x16fc3f1493d8a3e 0x151c2fe493f8b76 0x254e01c850c92a3) (w 0xa8a4b2c5b5053d 0x54400149698b6a 0x149c292880282a3 0x25b60ec82c892d7)) (q (w 0xd0a1a9c2eb06a5 0x82c19043438692 0x25c60d682a292df 0x186c4b9c24f0589) (w 0xb224bac5d90692 0x25de13d88230496 0x83238dc71b0c1d 0xd4a4bcc5dd12ee))) (q (q (w 0xa8a1a9c82312ee 0x158c2ca41f383e6 0x99c132873292f7 0x1ac635986b092fb) (w 0x208a1adc72506b6 0x23a40b9497f8686 0x87413b49818942 0x25dc1d783529307)) (q (w 0x23e24c2c27b0542 0x37a4c3c27b12ea 0xb124c4c009000a 0x137c284498b807e) (w 0x19ae359866a931b 0x24da359c8b906b9 0x263e30f861d0af2 0x26463e9830d0eb5)))))) (q (q (q (q (q (w 0x21b24c9c5270f9d 0x13c24cac27b0206 0x26662fd89978b5a 0x24dc10683450c39) (w 0x7411281b09337 0x19562f88654933b 0x7a24cac2d11329 0x3e433041e985a6)) (q (w 0xebe4bb83ae8cc3 0xa323c6470005 0x19fc10240038c8a 0x19fe34082048c8b) (w 0xe2a102c6850409 0x1afc1c546818d76 0x1aee360838a8d0b 0x198a1c5c6c30715))) (q (q (w 0x1b8433446638dc2 0x191638986448cd3 0x19fa340c7130d01 0x1c14336467f8e2a) (w 0x19be382866e8cdb 0xa35ac7050d69 0x1bd410240038dea 0x1a1637a8684840b)) (q (w 0x191a35bc6d70d6d 0x1b5c35d46478dae 0x19ce35286728d77 0xe8a352c9490595) (w 0x1403843a38a72 0x1afe29287ca80e3 0xaba360c32d1091 0x1b5e39286c3929e)))) (q (q (q (w 0x156c370c22b0bfd 0x9e612282788deb 0x17840f983210541 0xd0c16347058b62) (w 0x1c5645c83588e27 0x25262df85bd0fb5 0x23bc30e8253069d 0x684151434f8bb2)) (q (w 0x268629087ca933f 0x202e28b85211015 0x201a37ac6f50bf5 0x1ec24d1c5bb0b7a) (w 0x1e9a4d2c771065a 0x26a62de89a78b82 0xa7a4d5c4810c05 0x24ac13e89ad8042))) (q (q (w 0x26be4ce81549257 0x180c2ff8221114d 0x26ce2ec861c9363 0x26d629f85610b29) (w 0xa8401082270361 0x180c2ff85b1053e 0x9f449582a0936f 0x26e607286409257)) (q (w 0x158c4ddc1bb09f9 0x26fe246860c937b 0x27061e783d10715 0x166a4e1c0b30245) (w 0x1312446c4c9111a 0x9f438549c5891e 0x2726133835e938f 0x176c25883eb1219))))) (q (q (q (q (w 0xfb408580a6921b 0x31c096827f014f 0x1aec37785449397 0x273643384c48ddf) (w 0x273e22a848d137e 0x13124e8c0e5055d 0x71c0f549d3891a 0x275e257839293ab)) (q (w 0x17fa4ecc18f0549 0x81434f49db8bba 0xc32c430f861e 0x196622c89d28007) (w 0x17fa34fc3a900d9 0x2ac32349d38756 0x1c44358835e93bb 0x6e415849df8ba2))) (q (q (w 0x27861e884c88373 0x26e219cc3390c19 0x213c30649b981de 0x279636f87e293c7) (w 0x2012492c1151249 0x8e430749e78b86 0x9ec17249e9846a 0x1b124f5c2a7054a)) (q (w 0x23ba1ecc3d90d02 0xd2c4d946818c4a 0x27b631289b28d8b 0x2fa4f7c24f11f1) (w 0x8cc27e40038006 0x2ec09140bf8472 0x199438842398096 0x1a36320868c93e3)))) (q (q (q (w 0x1b5405780ab08cd 0x27ce35e86850c82 0x27d615285b10bfd 0x17424fbc3290c19) (w 0xf9420149f193e2 0x131c1da860893f3 0x9400549fb892e 0xc0c193835893fb)) (q (w 0x1566023855893ff 0x7c2500c5bd0f95 0xb32501c12306a2 0x36c2014a0583b2) (w 0x26bc4f54a0787ca 0x22e645c85d0935f 0xac2504c1130599 0x15dc4774a0b81d6))) (q (q (w 0xc642a7887a941b 0x28463128862941f 0x1a1a509c1b50599 0x142a50ac25904be) (w 0x283a50bc57503aa 0x278c3534a198c4a 0x1a8e351833e93c7 0x21861ae886103dd)) (q (w 0x189450783430c39 0x1ac41ac4a1b8bb2 0x287e2e487e0943b 0xd62510c3e5083d) (w 0x6d40f64a2393c6 0x28964fb889a83db 0x289e2f686ab06b1 0x1f42514c84f10f9))))))) (q (q (q (q (q (q (w 0x213c3074a2b9402 0x1c6e38d835c945b 0xd72517c66902b5 0x20b415749e393c6) (w 0x28ce2b086089463 0x1434284824f0419 0x17fc2a785ad0bba 0x17243e24a358c06)) (q (w 0x17742fe4a378846 0x27364e6860c9473 0x26cc47782531335 0x28dc5154a0f941e) (w 0x7a40d84a2b8f96 0x143a51bc2d31296 0x17144034a3b8aea 0x23e42a785fc947b))) (q (q (w 0x17243d94a3f841a 0x243c51b4a418846 0xaba1a9c08306a6 0x16b42854a43865e) (w 0x14bc31485710c32 0x18642d68508948b 0x14bc522857100d2 0x253c3754a458c52)) (q (w 0x125c24686ba948f 0x20be41782b29493 0x123624b848d0d79 0x1dc2525c84f0c15) (w 0x1f4a526c7d50972 0x21cc2624a4f8b86 0x2946311887a90e7 0xb221a8c3510241)))) (q (q (q (w 0x1aac0da85ed1282 0x26ca430c35d10c2 0xf4c26449418c46 0x294e23284c487a7) (w 0x14320f6c1ed0591 0x202252ac41f0b66 0x17243dc4a578b86 0x1a9a52dc7b314b3)) (q (w 0x17243f14a319462 0x142412781da94bb 0x28a44854a5f8a1a 0x6ec155490b865e) (w 0x29862e287729453 0x23724d6c9ad0541 0x6ec4de86eb129e 0x298e12985848dd7))) (q (q (w 0x2942532c9b311de 0x21c42624a6793a6 0x29ae2e287da94d3 0xd72536c55b14a1) (w 0x291c15943ef87de 0x1314433860894df 0x153423e884a90cf 0x29ce039808e94e3)) (q (w 0x29d62bc834d0c35 0x29de1698987146d 0xa8237fc3470dfd 0x1f1a53cc0db0622) (w 0x89c03f4a7b9456 0x17644c38a770bfa 0x1c6a53bc2d30c46 0xa9253ec499066a))))) (q (q (q (q (w 0x110c2dc4a7f8802 0x2a0e1df85869503 0x2a163c882cf0f71 0xaba05fc0bf06b9) (w 0xdda543c0eb065a 0xcb40ad43778066 0x6fc1564a8981d6 0x9841af4a8b8656)) (q (w 0x14240cb850a951b 0xe0a547c605032f 0x107602083c1083a 0x1c3a548c09f027d) (w 0x4c0364a9390e2 0x17ea54ac08f0122 0xdc4a94a978a8e 0x2196432840a92a7))) (q (q (w 0x14843ca4a99898a 0x141c0ee45218f22 0x183a54dc043049e 0x3e42054a9d8ac6) (w 0xa8c0f981b0953f 0x2a8e2aa86009543 0x2a962a581a909d9 0x142a553c52f0bad)) (q (w 0x13b2034c50900d2 0x20ac2054aa989be 0x2ab629a85d69557 0x137c2754aaf8c52) (w 0x94c4b94ab18a56 0x2ace087800a92e7 0x76448a4ab58212 0x9ec4c58082956f)))) (q (q (q (w 0x2ab63168aac9317 0x1a201fc03f03b9 0x175a55cc52b09be 0x1b3c27d4abb8a56) (w 0xe3424246cf881e 0x18744b98936957b 0x180a55fc3430c3e 0xc5c4ab4ac188e6)) (q (w 0x59c0b6814c92af 0x115c2458a9882db 0x2b16079840c9587 0x27f2563c4df0b71) (w 0x100c15382a104fe 0x2b2e196835c9593 0xfd605b845f07e9 0x12f2243c493090d))) (q (q (w 0x1b0c36944bd8926 0x2b362bc861e8d87 0x2b3e07c84951531 0x1862568c5d90c41) (w 0x13a42014ad38ae2 0x15dc25d861e95ab 0x2b66240860095af 0x2b6e383882b1589)) (q (w 0x22fa56ec5d914e9 0x210408e4adf8c5e 0xb7c1504841881a 0x1aa436483f495c3) (w 0x1b26518835887eb 0x2122518c26506b9 0x104619680f90822 0x156a571c32f0c15)))))) (q (q (q (q (q (w 0x19a434d4ae5874e 0x2a1c196815915cf 0x44420f4ae981d6 0x2bb62a384ec95d7) (w 0x1b4c577c94f1485 0x13b2578c90301e6 0x298c30e4af3852e 0xdf420f4a638c32)) (q (w 0x28e62a38a3886fb 0x157257ac2450b51 0x137c2774af7845a 0x128c2ef845095f3) (w 0xef41df861e95f7 0x2bfe0798a4295fb 0x1662580c22b0ab9 0x3841574b0384ce))) (q (q (w 0x17d401182a6960b 0x13bc276891306da 0x2c1e16e81a30846 0x224a434c8690c1d) (w 0x189456e4b098636 0x283e3128a0e95bb 0x1312585c57b0b49 0x2bf42d44b0d892a)) (q (w 0x2c460e781fc961f 0x2c4e13385630e35 0x224a58ac8a90599 0x18942fd4b178c62) (w 0x175a58cc5d90a8e 0x189c4254b1b8c5a 0x73c1644b1d88e6 0x28161918a04963f)))) (q (q (q (w 0xa8a590c52f1635 0x2832591c1a30186 0x19bc0e34a0d8952 0x2c9611281ae838f) (w 0xa82593c34b0599 0x68c4804b29859e 0xffc2774b2b859e 0x271e1a289c6965b)) (q (w 0x19e23c80670299 0xa7a23cc2490b0d 0x1692597c1a304fa 0x180c48e857504de) (w 0x72c13781fe9663 0x2cd601281ae9667 0x13b459bc4eb0446 0x151c44985fb0b5a))) (q (q (w 0x137c4374b398c5a 0xb4c06d82a29677 0x32c1794b3d84f6 0x26404d4b3f87d2) (w 0x2d061a186948137 0x20b45a1c0f3055d 0x2d1e175820c968b 0x2d262ff85fb0456)) (q (w 0x2cea5a5c55709e1 0x6e40cc4b3b8a5a 0x1a0c323866d01f6 0xec41bc41998d0e) (w 0x19b6249840a8373 0x1a9c5a6c84f02e5 0x289e513811c969f 0x7f24cfc0dd133d))))) (q (q (q (q (w 0x26025a8c1a1002a 0x75449d4b5381da 0x2d564f8811c9277 0x1822379c6b50de5) (w 0x1340914b578926 0x1a6437384fc96b3 0x24c6498840a8dcf 0xb925adc1a90145)) (q (w 0x15c434a4b5d83c2 0x2d861e684c696bf 0x14fc5b1c2fd0c01 0x13242cd89df08a6) (w 0x13f25b2c26907aa 0x122430f46118c22 0x18a42eb4b678ac2 0x18ae31585d696d3))) (q (q (w 0xe0a51dc1cb1475 0x2db62858b6b8786 0x2a3a176c37105d9 0x8b42ad4b6f8ae2) (w 0x116c4f04b71875a 0x2dce1fd8ab093c3 0x3cc5bac4870cd9 0x225e136889696ef)) (q (w 0xcd41ac4b7980b6 0x2df61cb846696f7 0x2a9a5bfc2810e15 0x14bc5b74b818c52) (w 0x2e0e012836c96df 0x262a57bc3ad15ed 0x18945af498b85a6 0x2cce2988b3296bf)))) (q (q (q (w 0x2c8a033c18700cd 0x14c451d4b2385b6 0x26f628e89bc9477 0x299a382c5d90e09) (w 0x14e45834a678bb2 0xd4e1698352960f 0xf82598c5311661 0x2c8a1f0c3e3071a)) (q (w 0x14644dd43e384fe 0x299e3118a669377 0x2002591c5351671 0xe2a292c51f0a4a) (w 0x277222ac45508b6 0x11ec58449dd8166 0x27d42d78ad49613 0x120456ac5ff0c06))) (q (q (w 0xdba59cc0db0636 0x100c0128b85874e 0x22944fa86030b5e 0x2e1e24080db0636) (w 0x1cfa5c4c93d0f11 0x2dc40aa4b8b9252 0x2e3e31388ee971b 0x4fa5c8c2d70bad)) (q (w 0x54c0aa800702fe 0x229209fc99d0362 0x180a5c9c5db08de 0xff41504b95874e) (w 0xe945c14b97936e 0x2e6e29d8b909733 0x9aa421c8430239 0xc64301468d8d1a))))))))) (q (q (q (q (q (q (q (q (w 0x11dc1c94b9d8a9e 0x2d244c74b9f88d2 0x128c47785790456 0x22042fd854d0726) (w 0x128e2ec8a0d173e 0x7f2506c0e70815 0x4f25d0c053039a 0x4f60bb817902f6)) (q (w 0x100a5d1c0f70561 0x12543f94ba586de 0x124c3c14ba78932 0x1f3a3c1cba70eea) (w 0x15fc28749a19342 0x246e48d8510974f 0x23ba5d4c3d50f9d 0x9ec5944bab8c46))) (q (q (w 0x9441148b469653 0x5d4445814d029e 0x5d624d8608829b 0x126e076849d0815) (w 0x1b1224ec6b906f1 0x16cc20146b98c4e 0x131c1cb84c49117 0x1d3421287ee968f)) (q (w 0x108c2188742975b 0x243c0d94bad975a 0x1f5c2158740975f 0x1f8c31687de9763) (w 0x2e6e3168b9a9767 0x2df4342c6850da9 0xf64130889a8dab 0x173c5d68bb084c3)))) (q (q (q (w 0x2ec641b82c896fb 0x137c0e7852d0a15 0x16262c485a6976b 0x184250eca1d0e49) (w 0x195a28ac5630a2a 0x183a027c04f02d2 0x3cc42141698926 0x2ede0a8838a8caf)) (q (w 0xd641af83251429 0x2e561d28b949773 0x2eee0ff801703f1 0x1d725dec5b10bf5) (w 0x5525dfc0bd016a 0x143a116c22d0456 0xb444bb4bc192aa 0x2f1607688429787))) (q (q (w 0x2f1e103820b063d 0x14325e4c2cf1295 0x1af25e5c1d10702 0x25c25e6c4910916) (w 0x1882068c0d105a2 0x221440f4bcf8686 0x267a40fc32d055e 0x374201499f859e)) (q (w 0x2f4e01c838297a3 0x13b25eac5290a15 0x1ad41bc4bd78a5a 0xe045754bd98d7a) (w 0x47e332811e95d7 0xb1a5edc5431135 0x23fa01fc2c5007e 0x54424e4bdd81e6))))) (q (q (q (q (w 0x13b459a84ea893b 0x2f7e07b840a966b 0x1742485c4931215 0x11d426e4be18d66) (w 0x2f96213838297c7 0x23725f3c32b1135 0x1c4446ec94f0376 0x2fae185889a97d3)) (q (w 0x10325f6c2571151 0x20ea5f7c37501f6 0x1c7420f4bf1909e 0x2fa42e8471d8226) (w 0x2fce2b3889a97d3 0x2d0a145c28b06bd 0x23a45ab4bf59192 0x1a5a474c49301e6))) (q (q (w 0x23a4249855109f2 0xd7a2a8c0f3065e 0x1b5c43e487390e6 0xd6e1ad883a8daf) (w 0x6ba41dc03d0709 0x191c50a40218042 0x64c12f81f096af 0xa0c08489088327)) (q (w 0x26e408e490987d2 0x2fde194860a9373 0x191a5fcc3b10811 0x2ff60918bfb8096) (w 0x27025ffc2670b35 0x300626284c708ae 0x300e07380f102a1 0x131a602c3990a89)))) (q (q (q (w 0x85c2c94c079382 0xac15842178b32 0xc8c1ac4c0981e6 0xccc19486869817) (w 0x303e42788d4981b 0x1322608c3b51135 0x11841e94c1388a6 0x8ec12084fc87a7)) (q (w 0x1c5638a85d0982b 0x7ba60bc01906d9 0x30661bc802d0066 0x1ae2509ca1303d5) (w 0x189c4d946b9895a 0x5441ba840c9837 0x128c4044c1d9806 0x1822251c7f5100e))) (q (q (w 0x102260fc4090772 0x1340f841b98372 0x2c263188b089843 0x2202611c25f0d05) (w 0x13e41594c258636 0x1dc435c87d4984f 0xb444bf46b98f62 0x1ec44ca877092ff)) (q (w 0x33416888c0932b 0x30a60ec850c9183 0x6460c88305051d 0x30ae29485711319) (w 0x30b619383310d05 0x2c920a1c14306ad 0x15c45ea4357803a 0x4140054b2589be)))))) (q (q (q (q (q (w 0x30be2d684ea97ab 0xaba618c52909d5 0x15540d740f781ee 0x30d60a283589867) (w 0x2752618c4df1861 0x43c16542198432 0x9ec16882a093ab 0xcac3434c378f6e)) (q (w 0xeb4116855a9873 0x17640aa8a110c02 0x29d44cd422d8636 0x2b361a68acc9877) (w 0xd341064c3d91f2 0x2be62968af8987f 0x310617f83050d0d 0x5ee0bd81810e4d))) (q (q (w 0x5ec3a981850e51 0x189461e8a1082f7 0x1ca60d18af88e4f 0x8323a9c1051145) (w 0x832451c26f04ea 0x5540a78065025e 0x2bec1c94af9923a 0x310e0d18bc8987b)) (q (w 0xd061a383410419 0x311625984bb0725 0x53239ec87f0e79 0x23e42ff414d825a) (w 0x311e2e4877890ff 0x2c7a624c283163d 0x8ec0e24c4b84f6 0x2752626cba301ee)))) (q (q (q (w 0x3f40a649d5839a 0x53647c894a81fb 0x2be05780bb02a1 0x2ee4ea86791165) (w 0x66c1a04c4f8682 0xd1c4594bc99792 0x2f2647c8bc89167 0x314659d89331769)) (q (w 0x314e31883db09b9 0x2a5c29b8547185d 0x14e029800a985f 0x143262ac2270419) (w 0x1d325b6c53316da 0x16623b4c769016e 0x2dc3a8495d92ba 0xaa44c288c50eda))) (q (q (w 0x2dc3a248c58152 0x188c4314c578ec2 0x192439188d490c7 0x316e5e981fe98b3) (w 0x24cc1e1820d04ea 0x14cc41b886f04a6 0xb2414085b50596 0x317e107889a98bb)) (q (w 0x28a630c5330bad 0x15d42854c63833e 0x83449b89c698cb 0x193e3278ac4938f) (w 0x16a2633c4ab18a5 0x23e42fc826f0af6 0x31ae3188a9698d3 0x31b62a3853709d9))))) (q (q (q (q (w 0x832637c5550419 0x23e459789650146 0x2cbe0fe82010486 0x2a3a638c5bf0fa1) (w 0x13b2639c5330afe 0x31de2778c7592b2 0x1f4a63cc6411799 0x1ac43814c7b8b8a)) (q (w 0x29b65338a6c8e07 0x14a597c1a3165d 0xf8c63ecb2f00b2 0x31c4321853918ff) (w 0x47c3694c8198f6 0x2b7c18d86e8823f 0x1ba605480b70eb6 0x2562641c323055d))) (q (q (w 0x256627784ed0046 0x31ea642c5c50f81 0x14e445b84350c5e 0x31c420283f30c86) (w 0x188c45b4c819902 0xa9c13e8888990f 0x322618888898542 0x231a645c5c50ff9)) (q (w 0x231e24883cf06e6 0x2f6a646c5c90fe9 0x32043cf4bdb8a82 0x1ae1ee806a9903) (w 0x102a647c25d06b9 0x160c31046c38d86 0x320416e8c709923 0x324e1b688f09903)))) (q (q (q (w 0x1e7a64ac0f31065 0x14dc63e4c819902 0x15f45c74c7d87c6 0x325e26f8c6c971f) (w 0x1b3a640c5cd1901 0x2db224fc49f06e6 0x184c41b46cf839e 0x32660e78b1f0596)) (q (w 0x326264dc92d0015 0xc945f34c9d8a66 0x327e1f88ac697cf 0xb32650c6411859) (w 0xb5c6304ca3868e 0x329624a8bc498c3 0x2eda653c66f1799 0xd72654c37506e6))) (q (q (w 0x9b41064cab84d2 0x21d46554cad84e6 0xc9461c4cab87aa 0x15fc1a686949873) (w 0x32c62aa887a995f 0x832659c4a11789 0xb342da828118ca 0x1b1440d4cb58682)) (q (w 0x12543bf84890926 0x9a44ae8942996f 0x247451a4cb987aa 0x3b408e4a359476) (w 0x32f648e85fe9977 0x1372519ca3300d1 0x4ca65fc3c10776 0x4ce2c083c70792))))))) (q (q (q (q (q (q (w 0x94c12a81711229 0x26ca660c587049e 0x330e2ec861b078e 0xa9c57084e51129) (w 0xe442208a62912b 0x17fc44a80cd090a 0x14ac2ec82df14ce 0x4ce0998cc0819b)) (q (w 0xb22242cb6b14bd 0x102a570c1dd0132 0x6d448a411f823e 0x11041c94cc186e2) (w 0x23e4658899a8883 0x8324cdc9b3069a 0x9540b8470b8e16 0x13ac61984ee82e3))) (q (q (w 0x32c62b085a49867 0x1e22290c96b0a41 0x15fc285496b9326 0x325e0d18c96998b) (w 0x1c2a663c04d1405 0x1432385c2cd03aa 0xad441b820d02e2 0x156c30041718502)) (q (w 0x1b9e37382b0856b 0x2002347c68f051d 0x3312664c8030a36 0x1c2a662c20d12aa) (w 0x153c106470b8682 0x177450b86031997 0x832666c5ff0b5a 0x90c2d24ccf868a)))) (q (q (q (w 0x832669cc6519a3 0x15e45a04b7f96fe 0x168a66ac91d063a 0x93c6684cd78af6) (w 0x336662286c499a3 0x18022cec59d1681 0x1672237c5db08de 0xd1461f459d8a9e)) (q (w 0x177450b820c987f 0x2e545c14cdb8b5a 0x25442d684eb09da 0x2e0e29a85470c5a) (w 0x2a72554c5291551 0x28ca46ec8dd0e4a 0x15fc5a04a338b5a 0x16162c2869499bb))) (q (q (w 0x24c045824704ed 0x337e1a086a4848f 0x337c1a085b502e1 0x31be2ee8c6e82e3) (w 0x18042aa834116fd 0x154c24185fa96ff 0x3c4023811e8907 0x4ce0998ab8823f)) (q (w 0x17fa603c689180d 0x482220ca670882 0x142424ce1808e 0x1a4e349819099c7) (w 0x180a672c3a10de9 0x31be48e85ff18de 0x17ea2c2ccc30b09 0x7546514ce599ca))))) (q (q (q (q (w 0x33a61b68c3299cf 0x4a2675c22309e1 0x9746204129830a 0x33be5a2865a99db) (w 0x24ea637c47b18dd 0x71c6164cf18afe 0x2fca0e3c32d0662 0x21d41af45658aca)) (q (w 0x29422683f090eb 0x29614085a105f6 0x267a226c01f0d3d 0x9ec068469f84f6) (w 0x1d4e16a875281a3 0x2e824cfc2cf1895 0x146c4bd4ba185aa 0x271e18889c697e7))) (q (q (w 0x31f2616c2d71939 0x189466a4c4b85b6 0x16762cf859c98fb 0x31322cfc5b11139) (w 0xecc5fc40018002 0x22762988a348767 0x2e12325c31b0c95 0x100c2748ac9000a)) (q (w 0xa842d886010b6e 0xc6c06d82a70902 0x2b2659c8b86946b 0x2dfa060c0c101f9) (w 0x2c843e740fd923a 0x2dfe45a87d49673 0x2e161f982df0869 0x17fc13e8a810725)))) (q (q (q (w 0x176447c820d14ce 0x2a3c2be857f0c46 0x14ac26f8b5b0faa 0x20b46414a818c86) (w 0x2e1e244865b1366 0xb1a540ca81125d 0x6a406f83410132 0xb4c4a581e90542)) (q (w 0x3844bb4bf984f6 0x2fe417e88f90c7e 0xd0c2aa8a5097f3 0x25d401f8a77130e) (w 0xfe13d82d30c46 0x2a06540892f0faa 0x188c32b8b870239 0x266c1a7465781e6))) (q (q (w 0x1cfc32b87b0970f 0x28fa32bca810faa 0x22943ad4345868a 0x29a2452c45308be) (w 0xd7c4cd86af0912 0xbf41338acf0ee2 0x190c55780cd0f9e 0x21743c487b1114a)) (q (w 0x195c16f8433116a 0x1f5431185d907e6 0x266a066c92f1502 0xec424e4657895a) (w 0x21c411c8903098e 0x1c84391866511ce 0x2a534c4930e4a 0x7a42ee85a1013a)))))) (q (q (q (q (q (w 0x245447189ef041a 0x2d6c4b98933156e 0x190c29584df1572 0xb4c590827b0c0a) (w 0x1cb403a809a9503 0x134c66380df0726 0x132c23d846908ee 0x7a415089b7031e)) (q (w 0x99c37f88f91296 0x10d428987cf0ee2 0xb4c590827b0f86 0x1ab41ae409b8232) (w 0xc8c0da81eb057e 0x63c55a88230592 0x1bfc47c894b03d2 0x1ddc3fa82670a46))) (q (q (w 0x9ec04d862f0ff2 0x1f2204dc2d31642 0x26c29587c30c5e 0x2a0420283f31966) (w 0x24bc0668a8110be 0x240c5a38ca88137 0x199447388710472 0x1c94390872314d2)) (q (w 0x11bc1f885b90b3e 0x10142708a37044e 0x20c19189cf0926 0x2406f88f91296) (w 0x18144c283f30232 0x9ec16481dd000a 0x1df2237c2d312ee 0x6a41a0877b1626)))) (q (q (q (w 0x23e44a5846f155a 0x39c4bb80830646 0x329408f884301c2 0x12f208fc49305a6) (w 0x1f3c3ad8c0f0db2 0x2ab43e6873f1182 0xb4c249811f0c86 0xc6c23d89b6823f)) (q (w 0x81c0048ae088df 0x7a41508a3701be 0x289a265c27b05a6 0x196c37284fd0c0e) (w 0x3840da811d1086 0x23e41a08977058a 0x11bc26582fd0632 0x1f243b885190c5e))) (q (q (w 0x1f3413d83f30f96 0x32cc08c82d3023e 0x2ad41a080828997 0x2fe4169892112ae) (w 0x4643fc877704ce 0x180a490c2d3155a 0xc6c23d894b09ca 0x1dc43e7826717f2)) (q (w 0x2ab4490862f0f86 0xfcc08c8cb30996 0x47c42f811f05a6 0x26e066892f0136) (w 0x47e2a38af312a1 0x132e3d8832f1929 0x1842490c5c90ec5 0x18462b1851d0926))))) (q (q (q (q (w 0x190a513c1bb10be 0x1cfc534c2df155a 0x24bc066809b0996 0x175c29586429503) (w 0x289c3e64ab785be 0x132c39f832f156e 0x26c3d88a810f9e 0x190a513c92f019a)) (q (w 0x38430284050266 0x32ac396818116ea 0x18bc3e48493065e 0x2ade3e786d10ee2) (w 0x2adc3e681bb0c21 0x1f3c513862f0f92 0xcbc265873f1502 0x1e24066809b0f62))) (q (q (w 0xd7452586a68137 0x1846202869c819b 0x332a04dcc810135 0x24742ff86030bba) (w 0x1774631820c8d3b 0x1ef2513c0fd0b5a 0xe942fd4a4b955a 0x2a062d882cc874b)) (q (w 0x127255bc5ad0c01 0x165224ec5690ac6 0x1bcc2b64ae18436 0x26e04d87d08de7) (w 0x21ea256c4ad0e4d 0x176466c89d393a6 0xc2400881989627 0x2a2c0f781eb064a)))) (q (q (q (w 0x253c33e835d06be 0x6ec26286e30d62 0x21ec4958c548333 0xb444ba8987053e) (w 0x6ec470497584f6 0x6ec53789bc91c3 0x29be2028434937b 0x23142e480d11011)) (q (w 0x12f43ad48c59182 0x2314205882b0db2 0x38446084050f06 0xb6405489850206) (w 0x2c0688c8c897b 0x261407f8105097a 0xb6404d80a9125e 0x23743e644bd8c22))) (q (q (w 0x32ac39681810266 0x38419787710f9e 0x1ec419788470da2 0x190c3c48493080a) (w 0x12f43e487d514d2 0x4ce3e88611125e 0x23e425eca671889 0x17643b88add1876)) (q (w 0x24aa3c1ca190c46 0x3e462348c58626 0x186c24483230d86 0x2b742bc86c3869e) (w 0x25d42ec8a59147e 0x237616f88c50c46 0x83443d8227054d 0x15fc361492b91f2)))))))) (q (q (q (q (q (q (q (w 0x14f452c892b195e 0x17644ba88c511ba 0xb7c05486230bae 0x23163118b868d87) (w 0x1d6c3e682670331 0x1d6c05888a50f9e 0x261c46284890f62 0x225429583130636)) (q (w 0x144c36184e3155e 0x2a430882df0bae 0x188c49785d90136 0x2c63e887890266) (w 0x66625d834d1921 0x1f0a308c0b11919 0xfe311803f0a56 0x2a3a361cb85155d))) (q (q (w 0x225626f852b0afa 0x23140f5827d13b1 0x24c434c8489057e 0x1fdc0dd851d0566) (w 0xe4c6618323112a 0x3cc18d8b930906 0x1764054874518ae 0x1fe413387b70c46)) (q (w 0xfc42e84050d86 0x1e3c04d892f0c22 0xfe09980b10ff6 0x2c616986e90e7d) (w 0x27d42ee8227027d 0x2b7c18d8b930c06 0x1cfa099c62f08f6 0x2dc490413f92c6)))) (q (q (q (w 0x2a42198133120e 0x2de497803f0136 0x16c415082d30f61 0x1cf2099cadf0636) (w 0x2c605481330162 0x4ce1c98581032d 0x12241dd817f09b9 0x1b4442385090ee2)) (q (w 0x4cc19783930b02 0x4ce079847b0c5e 0xcbc3e689bd0f9d 0x2e4c07981330faa) (w 0x4ce3178adf0b5a 0x12ac0aa806b09b9 0xe4c368873702fe 0x4cc3c4406b8ea2))) (q (q (w 0x154c2728c6f00d6 0x27d430181a9035a 0x11ec584831b1726 0x2a4058813f0c5e) (w 0x2dc497803f0136 0x4fa035c03f0866 0x1ac21985d915be 0xfe01f809b125e)) (q (w 0x562035c56b0e35 0x20b433486a70286 0x130442f409b8d36 0x2de122861e8163) (w 0x1a9a01fc03f0fa1 0x50e1ae8133968a 0x17b40cbcc090241 0xafe35386ab105a))))) (q (q (q (q (w 0xb140ff82811959 0xfe640803e88f7 0x12ae131825d0d11 0x1e4a26ec8f91111) (w 0x149629287910a2e 0x15ae3c7851f0fed 0x18463c785270ff1 0x1a663cd851f1021)) (q (w 0xfa361c39d06d9 0x16d4163403f8b7e 0x137c59b8aa88dd3 0xb34191860e8e7b) (w 0x143428785b50ac2 0x240c205837101c2 0x1e4e249882b109e 0x211e47c89db0419))) (q (q (w 0x145e3e585170f99 0x15d45998bd31781 0x202c664485d8416 0x22962d685fe9017) (w 0x3142462c2811989 0x146c3e648dd84a6 0x23343cf49218f9e 0x24ae21687c8919b)) (q (w 0x258e3e889318f8a 0x1a1a4bac5cb0fe9 0x210a035cc0d00d6 0xc1403549bd81ce) (w 0x209c08e42ff85fe 0x6e635b81b8904f 0x102a17fcced05fd 0x127447649d981e2)))) (q (q (q (w 0x124c1ae871b0d4e 0x17fc240875a893b 0x1c924edc2fd060e 0x191c3048c0d0d26) (w 0x99c24989bd0e36 0x301a349c04b008e 0x213c371819102ea 0x197432d86651156)) (q (w 0x1c6c09183290666 0x10d2349c4930d26 0x27d62a38b2316e6 0x244a349c2670d25) (w 0x1b141478c45031e 0x3b435487711156 0x188c4ed863f06be 0x1f1434987d50bb2))) (q (q (w 0x27d43e782670f62 0x10142608ab90ac2 0x258c29584df007e 0x1a4e3e888cd007e) (w 0x276e235847d0725 0x1cfc3cf86930f11 0x25764ae84c68d27 0x167a410c8210239)) (q (w 0x17043cf459f8926 0x27c64f8812293eb 0x1b862ec86e11095 0x1cea349c9f50d25) (w 0x7541064a3f8b82 0x16362c6860894b3 0x29a631886250ffd 0x30341ac8ced06b9)))))) (q (q (q (q (q (w 0x18406c81549517 0x154c1b184f080c3 0xb5c6168c5c81b3 0x318465b4155839e) (w 0x1b3c020886e95bf 0x89c0d946cf8a66 0x1942584c1f91776 0xb141918b0904ae)) (q (w 0x16b42da84df0c02 0xb5c0aa80e10d9e 0x2c260e784050a66 0x206a102c2050d45) (w 0x15845898409082a 0x2cec5da877f06e2 0x2b7c6308805178a 0x20242498a98882b))) (q (q (w 0x38422985f31562 0x188c0aa8b0907f6 0x231431c45f3880a 0x1dfc1a08cb5059a) (w 0x21040e780e101da 0x14b459d8c6306e2 0x10542f9880509be 0x17ce3498a6f0b96)) (q (w 0x2f4c66c847903f5 0x2ed463680d90786 0x1dfc26f852d1676 0x31842e58bc5100a) (w 0x63c0e7840515be 0x91410646a3851e 0x16d416282eb1083 0x5540fc86cf043e)))) (q (q (q (w 0x23160e7853305ae 0x172c40284df17ad 0x63c35185f5118a 0x10142f982fd051e) (w 0x10522f9c69314de 0x5f444b44158b96 0x2ef4115820d063e 0xc8c39a82cd0502)) (q (w 0xbf41af835900fa 0x38422983cd082a 0x1314263877f008a 0x318465d8123023a) (w 0x55220ac1cf15be 0x10543e88405128e 0x22ac33188710d52 0x258c34985f30d22))) (q (q (w 0x10563d8879f007e 0x1f442f9c62f18c1 0x1cd65a78b7a8d47 0x1a8c3df842d0f65) (w 0x1056349803f082a 0x23d2349c2631819 0x1052351c4df034a 0x674588441593ea)) (q (w 0x42400582bb0682 0x23745da4897821e 0xc041848686918b 0xd64349835e91bb) (w 0x251e415866c8d27 0x2a2c34982031881 0x80a537c6470407 0x28fa101c4930372))))) (q (q (q (q (w 0xfc20a8859082a 0x326064888e882b 0x2aaa447c8390829 0x8441af4a3f81e6) (w 0x2b12108c305051e 0x1a0c33781c50066 0x22ac0f084f50422 0x198c357882b0cba)) (q (w 0xac45a1832b064a 0x3cc447865b105a 0x124c51f4033882a 0xac61968bf4838b) (w 0x2502019c0330f3d 0xbf43ea8771097a 0x2ce43c4826706be 0x2d0c52186c10646))) (q (q (w 0x196c331882d0d5e 0xb8c3e880f3023a 0x27d401984150552 0x10561ca889a8067) (w 0x12f639d85c10e99 0x1a0c323866f0001 0x1cee2408cbc8cdf 0xe4a019c0330e7d)) (q (w 0xd8c286850b0786 0x17742ed840312aa 0x223e29684df0b5e 0x7c251fc4050871) (w 0x384555428b8516 0x2a2e1b183929487 0x1a7256fc5c10fa1 0x11c5374b0983aa)))) (q (q (q (w 0x28fa589c0ad0172 0x73c3c94a3f8982 0x2e40788a6e9667 0xc7465a4a6f815a) (w 0x2ce656f879e966f 0x19b25a7c0f119c1 0x2ccc3b04b7381e6 0x6444b47598eb2)) (q (w 0x2db42da888b058a 0x73c3bb8ab5021e 0x5cc5c8815505ae 0x14cc21684050f6e) (w 0x2cce415866d109e 0x55629981551721 0x101459980e10f62 0x245c5d74b338152))) (q (q (w 0x11416288971622 0x1b3c09085b509be 0x101416b81cf02aa 0x38459c85330c0a) (w 0x2ccc32d87b102aa 0x2cce59c8033080a 0x1d64326c4930c99 0x1d6622984810ec2)) (q (w 0xeec1b7800511a5 0x15342a385051116 0x2cca1b7c26f18ca 0xcc05a842d0eb2) (w 0x11ea282cb390a66 0x11439781ff17da 0x196c36c81211286 0x1e4c07084930d4e))))))) (q (q (q (q (q (q (w 0x73c0aa8bb30fb2 0x1ecc5c882d70be6 0xfc2f384050a0a 0x2ce223dcb390a66) (w 0x148c3e545059256 0x23dc0c945238f9e 0x191c60686ab0327 0x14ac24e87cb14de)) (q (w 0x3c405680b90a26 0x1f2a2f9c2670236 0x303435585230326 0x29bc323848101fa) (w 0x7543ad849d0ee2 0x99c2f987931466 0x213c05680b9016a 0x46c07880ed0926))) (q (q (w 0x3f64a387890f9e 0x4843e78b130f11 0x64e07e865b0d4e 0x339c66f85d502e1) (w 0x1ccc0be8af9040e 0x2ea453787670efa 0x3b426284c708a6 0x1a9c36c819301c2)) (q (w 0x1814054840501fa 0x1ec424984c1016a 0x141423d8b390066 0x75439d875a81fb) (w 0x2d442787931466 0x9c42d541718926 0x1d6c494869d0aea 0x48422983cd0f12)))) (q (q (q (w 0x124c05a84c5098e 0x33345848b368327 0x384076875b0ee2 0x1b64262819308a6) (w 0x14bc17181710cb6 0x124c07e8b210c5a 0xcc05a8b390a0a 0xfc3e240ed88f6)) (q (w 0x242a076c0ed01fb 0x5c624988e910f2 0x3b40798b750a09 0x22740e5836e81db) (w 0x1a742ba852f1662 0x64e171862d0902 0x1aa076c0ed01f9 0x1a4c13383090602))) (q (q (w 0x71436c817080d7 0xd641948a1482e3 0x3b43cf427186be 0x1764657873a81db) (w 0x11ee120884c86df 0x12043708cdd0e75 0x15f4545449d8bb2 0x1e1c604804e8a0b)) (q (w 0x1ac433e828a8bab 0x3b607687d48517 0x1d6a0c9c1931641 0x188c24e85f3816a) (w 0x1d6625d8baa893b 0xdbe311836f0be5 0xac63bb82b10f6d 0x12fe1c6838f097d))))) (q (q (q (q (w 0x188c55c857f0e75 0x64c37a45f38bb2 0xd3c15884bf0be6 0x12042ff82fd062a) (w 0x188c24e836f0eb6 0x101421680ed0bb2 0x2b7c01980b50152 0x3b63cf803381fa)) (q (w 0x12f20c9c17d15f1 0x173c42c42b181da 0x3b401f82b1062b 0xac625f834e81db) (w 0xd3e13382690e55 0xdbe16a80ff1891 0x17fc2fd82810e31 0x1dc224eca81059a))) (q (q (w 0x9e225ec7d502e6 0x1bc0454279921e 0x7c433a828e80df 0x19d60d882a48be7) (w 0x3cc38cc0b51085 0x151c294873c8f27 0x213609c82fa8e7b 0x1b0243cca7f09e1)) (q (w 0xe403846c1905a 0x1c61f385b88073 0xef42a7821f0b51 0x25e04b8ae88a9f) (w 0x25423acc5770eb1 0x1a3c091488b8b5a 0x30bc2ed8a8a8d1f 0x176c54b489d952e)))) (q (q (q (w 0x2ac42b983fb1516 0x1ce2469c5471572 0x11ac1c948e98862 0xff4002867491ef) (w 0x92c47c884703b6 0x24a6218873e8ceb 0x26c0ac812b1429 0x11c08e866913ba)) (q (w 0x282c040865b0d36 0x1e0c24a832d0d82 0x2b243c4875b0376 0x13ca04dc92901e6) (w 0x14d44a8829707f6 0x4ae2ec8b190a8e 0xe4c002846b1749 0x143c05483c10706))) (q (q (w 0x16cc32d8675023a 0x2d7c2b886c10b6a 0x1e0c522852f16de 0x286453884050f9a) (w 0x2aba0acc2a901e6 0x26c0ac412b8256 0x1ec204dc12b1252 0x26e095809b14ee)) (q (w 0x15841598a471375 0x6ec4a08bab0646 0x13c401084028257 0x2d042a788ee8043) (w 0x17043d741598aee 0x1fd21e0c4731632 0x12ec56643fb8b7a 0x15c62de88088a9f)))))) (q (q (q (q (q (w 0x128e2f385bd0945 0x11cc334cb190fa9 0x1e0e2e087a48ceb 0x318c4518b0b0419) (w 0x14dc2a385ad0bba 0x1c0658ba49287 0xe4c1f38afb026e 0x82c5648a71095a)) (q (w 0x15c42398b9d108e 0xf2c01c8386826f 0x187c629818904a2 0xe441c684a9095a) (w 0x2e74423857b07b6 0x15ec2d585310ae2 0xf6c202884704de 0x26a4564842f173a))) (q (q (w 0x250c44e403988e6 0x9460dd864e8313 0x16040eb837f0a21 0xe1e2de880286ff) (w 0x2bca256c2cf130d 0x2ab44498b230b5a 0x193e29a8547152e 0x22761968cef1975)) (q (w 0x250e3e7851d0f99 0x211a254c4a9171d 0xe341b649bb973a 0x153c6674a339866) (w 0x12cc3934a4595ae 0x29be46e8bb8948f 0xd7253fc4630991 0x29bc195825984b2)))) (q (q (q (w 0x2d640598c0294df 0x2b5c2a78344959b 0x276c52343458bb2 0x1dbc53883450726) (w 0xde21a2c79b0f0a 0x13e411f83b90de6 0x3ec30782ad1206 0x3ee249866d065e)) (q (w 0xf6444d83091519 0x3ea1bcc9fb047f 0xee6416882b109e 0x1c1c2e881e50d2d) (w 0x124c19789e30772 0x2d1c32c837883cb 0x1c3c3588871098e 0x124c42789f70e22))) (q (q (w 0x27744de8bfc86f3 0x96619982588a9f 0xa764cc829d0805 0x95c4388b610b51) (w 0x1a5e2e889df0e1e 0x1a5c2898cd31711 0x26ec14e8a8b0af6 0x16bc2d685470f0a)) (q (w 0x224c17e8a970bb6 0x1bce2e086690926 0x213c30485610d2d 0x147c34bc5d10e0e) (w 0xbf42a3873d0f52 0x170433484931126 0x124c34b46f38de6 0x26ec2b98cd28d2f))))) (q (q (q (q (w 0x2a2c34b85131712 0xbf433486f3053a 0x224c2d685af0bb6 0x1b62334c547152e) (w 0x56458687870d82 0x114c3cd834513b6 0x95c1918b0e82b3 0x1ea428f89df0e2a)) (q (w 0x1ebc1c9873d0aee 0x23e21a2c2fd0a8e 0x25142d446978af6 0x277c387825710e2) (w 0x143c34c46f38ba2 0x91412183bb15fa 0x144c2d285a311f2 0xd141c986970de6))) (q (q (w 0x11f423584530a8e 0x19a42e0815905fa 0x56443d87d482b3 0x32c430441598a8e) (w 0x213c38485d10a26 0x21cc36c86db04ae 0x114c17e8493098a 0xdc42848b88848b)) (q (w 0x1c242e885130cee 0x131443386db0ac2 0x9144a885ad0926 0x151c334845302b2) (w 0xb320acc7c91402 0x2cc4f94245956a 0x168e2c1861e868b 0x99c334c5c10f55)))) (q (q (q (w 0x23c0b38b268cef 0x2d04362807313de 0xc9c3c3876f04f6 0x1aec44d83ad1872) (w 0x176442584590dea 0x23e4131834f079e 0x95c3ca879b0eaa 0xf3418c8ac9046a)) (q (w 0x1a5e1338386864f 0x13142638b47064e 0xd7c1ac870f10e2 0x14842e887110d62) (w 0xc9e0ac82fd1352 0x1bd43c3839517cd 0x1dbc13185d90d8a 0x125434b87950f36))) (q (q (w 0xc9c24484910916 0x1c44358835f06b2 0xbf40ac85210ba2 0x226c1928786864f) (w 0x1dbc13183d10d8a 0x1a5e11a87950f36 0x205c1c985a311f1 0x122c34b82670cee)) (q (w 0x132419184890922 0x1ac41af8359098a 0x21c458682fd0e22 0x11f429085d10e1e) (w 0x564193845308d6 0x163c0ba86ba864f 0x27ec1c3835f0d26 0x1c4435884c7168e)))))))))) (q (q (q (q (w 0x213c249870f10e2 0x168e29085d10e0e 0xc9e0ac82fd064e 0x15c233bc5bd0f21) (w 0x114c2b8c5ff0bb2 0x17443878871098a 0x1a5e12085948d27 0x16f434cc6ef1136)) (q (w 0x1c3437e85e70612 0x124417482670ba2 0x187a379c3d10916 0x1bcc3b6887b136a) (w 0x15c422984810992 0xd7419186930912 0x1ac41c3826713be 0x1bf438788710e22))) (q (q (w 0x19dc29085d10e1a 0x1ac32c86ba8ae3 0x19c410c406b968e 0xc410181b9061e) (w 0x1ac101c9030816 0x21f41aa838711aa 0x96426389fb0c1a 0x19f435885e70b46)) (q (w 0x19dc38788710e22 0x15c424989f71056 0x14842e88707109e 0x1f3a10cc159064e) (w 0x27ec35d432782b2 0x213c4388b470cb2 0x97c60687070e1e 0x124c4ef87150ba2)))) (q (q (q (w 0x99c29389de86ab 0xc9c17e8789070f 0x17044cd87aa864f 0x2c34262877d0912) (w 0x114c2e8870f10e2 0x25ac40b85d90bfe 0x40c5e186688ae3 0x21f43de81730efa)) (q (w 0x124c2e88707109e 0x2b24173859e8b47 0xde4336876701c2 0x21f410687bd0b46) (w 0x180c2ff85550bba 0x173c12c84c508a6 0xc9c2b884930f2a 0x1c4435881590432))) (q (q (w 0x21c4383884f1056 0x5644b585d10e1e 0x9dc12480b685cf 0x2cc05585d4816f) (w 0x1ce407988390242 0x1e1c05b8a950302 0x1d426486c5079a 0x2c343aa876f0976)) (q (w 0x114c24089db0e56 0x17fc5b285550aa6 0x253c3cd85d910f6 0x1c3c43887110cca) (w 0x2ce2e8870d0dfa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,25389360799403214108672004),(16,39216871107069651019518920144064970920),(25,76473081297118850762317849),(28,348491185451032967698879485121384976162903),(31,16979255381),(39,1475820599486753849348),(41,761192459464155268),(42,62870046267194771252543621),(48,66498779238544706290983045),(51,8301958157414907936913),(52,9187550532977523703905),(53,7140200500498094806431348684038173),(55,62870046294216368882516103),(56,1126024166355148978),(59,79172421296209),(63,1121499673590669476),(64,2287643984011888607240),(65,1121500773102297238),(75,3468235600881009205267),(77,42540468506039163511843372008842469463),(81,9335097462319832473764),(82,619038331847659695132846284983),(83,7932901679850289528979),(87,1842018978516606982),(88,15100477464),(89,191585055279277560063470727541835075966029605139832872),(93,57430765657768961332469892),(95,13209309965838314881071),(96,67103500276667713489936531),(100,66498779238544706425299091),(102,69826370846768),(104,1031424932129742981),(108,9335083949870810767524),(118,1139537711398584407),(123,1396163717401862163),(125,945889564609160925249127768119),(126,16980279383),(143,5192923331761462132468469508546741),(148,55616380669045303128760456),(149,5172640921854877449831331848855574),(152,9408830389920510238877),(153,1445703313302937625),(155,42540427911503047814804624099656056953),(158,4503234731298638596562915014361230),(159,85772108210197),(161,391847256133074969),(163,85838345315539249942134796),(166,9334881264245931360420),(168,224851335888900),(170,9187518997881305768086),(172,633901773564544892997450276951),(180,14093884489946423287870),(182,67405731727066671241920652),(184,4685981954812271845401),(185,210015244443679),(186,1720444884026613847),(189,725163654659670032),(196,633901773933556344464890044585),(200,1387137825308483604),(201,76472675441731484377055377),(203,93702081588658444217532423),(204,1148555357825917087),(220,122416357268346466149736454),(226,15237582615368918556697),(227,3763419542005146181638),(242,38387859389286804426776617),(244,1121499673590669445),(246,6004048859930275429286196063535112),(249,828761849185280148),(250,136903627538528),(257,9442667522049892824137287096430631441626285922708754727743135911415980060),(258,38083487868852574695555102),(264,1441321209106374676),(267,13577312605488242360365),(268,5192923325111742849687567851069527),(278,631425893006340754539971584148),(284,1261054627659587589),(287,6490648398941154126036351463047197),(290,7010587004609114660996),(291,594274089346039146732810502280),(296,31435871731111196889522201),(300,175930383654953),(304,277325772619590373231051546670),(312,1819630179841441833),(316,9372026958370261155984),(323,117661972496481),(325,130870057134768111030018056),(326,1157563658807279743),(334,42540427899123949468938286470893379765),(341,279253416688271382),(344,5192928284427686368324044744736926),(346,626473226597592430477972045996),(351,11843201538727361036295),(371,5192923323902410999015494707322967),(374,188029844250711),(377,7748447747163028619411),(379,124258908332187),(380,1724948482781536326),(383,14905541230838709461045),(391,37478951172067865758367772),(392,103915996954781),(394,16710795288),(403,633901772937306041701284913239),(412,1720444882952609823),(416,105015642783903),(417,140200551833772),(418,2515249074903823188994761794166790),(423,92368641335345),(424,163279154626568),(425,628948804001783746175322800278),(426,314473343821889596685136764957),(427,98967322140813),(429,4685981958109129048112),(437,116560447381558),(439,1040432130579177619),(443,1468220762757849127),(446,8191322758109539254407),(447,1040455772629491847),(451,66528037273641),(453,224306412503116),(465,636377351706831180215142916232),(466,9445872513899808006341),(471,6789226077373397647508),(473,188022327484495),(476,15237582623615927115831),(480,626470506108656413291934892153),(489,1585335794821341201),(492,4132476041012858945552),(496,131956429430928),(497,1031423831812808851),(503,572019281995743280),(506,11843246591219194896409),(507,16711852118),(509,125359358943328),(520,423386198426705951),(522,7563570437072225681452),(526,14966907031),(544,633902378470293671466279485628),(549,1017933926738911410),(550,108313439338637),(554,1837521980522930254),(567,633901773084934034738583503005),(572,1144046262788145329),(573,111229919670200759126196271),(577,9445872513899338244253),(578,591805464999363113123472277638),(579,1544804497686716471),(582,1783495277937418316),(589,1540281106178498585),(590,5192923322692636696759908521181334),(591,38387453524891684332757014),(593,77380587593330427192877152),(596,1148557008704381135),(597,224857711657009),(598,77380661434328480908484777),(606,210023767851095),(607,1008928926440464542),(613,819724957008470036),(622,9334881263145949929620),(639,1612398074985766950),(642,77077839584557265688633541),(650,38387564200851427920691238),(651,126459139006569),(656,1080989266169765993),(657,131956697014313),(658,1035953269896061033),(679,1002816060096910768277431721990),(680,4685936918815998140441),(684,1261038134985170951),(690,34156250045217882449068076),(693,8486511172590022500448),(706,77380661434356521609183406),(708,5152328797761643523430703074508974),(710,14093884491596496093265),(718,9408979020804653916343),(720,1126024165750956215),(758,3449113),(761,257509664014224383754369138696),(776,8855446054064213532768),(789,1148554809748234424),(798,176473294159880),(799,270242367599198228),(800,218254266122244),(801,1867861),(802,213858904293420),(803,222652312633348),(804,3514711),(805,1139511872942481555),(806,1855552871975321687),(807,77380587629366377950445736),(808,279249566853939220),(809,153941627314198),(810,138004615635100),(811,77380661434350473959612575),(812,1585336894333083677),(815,16710811732),(816,1396163716931960863),(817,3514649),(818,3547417),(819,3416349),(821,3547423),(822,1540300898059345942),(823,551308944065778174971501659423508327874564),(825,3350823),(826,9335137994716412027006),(827,125355600846888),(828,824246153117745284),(830,3547433),(831,216057927548972),(832,1148557009375576286),(833,217707194990636),(834,191870819483724),(835,222105241501740),(836,224854020571180),(838,2271751207637107473949635981131780),(839,2213847999418284015624),(842,1153061709319880894),(843,111225344855152481020543023),(844,4103505915361082502196378040514717759861817388),(846,9445872508950931685533),(847,959367338091946117),(849,8560329707623531487365),(850,8523251547150365327510),(856,3547457),(857,25300549680),(858,3252551),(859,3318087),(860,1139534409239019550),(861,222657145061452),(862,217709342736460),(863,125352446599209),(864,227054990057503),(865,116562259910788),(866,9445881522747390484639),(868,34088887443478),(869,270242367599198216),(870,175925887311889),(871,75264155684703895750516887),(872,69824827285535),(874,307037240588872628475169177628),(875,572008833883758614),(879,125358553669716),(880,1153061709319733421),(882,3383655),(883,4058752127205888016406),(884,1022421581367271574),(885,4685981958661636284457),(887,37480722248671019093557292),(890,77380587633869427754893516),(894,3481969),(895,8523224525002509770911),(897,3023169),(898,9408969982265559056532),(900,3449209),(901,5071174386037333283627667467509910),(905,9408668240540568223894),(906,66527433310268),(907,3121473),(908,3468379728163981434902),(909,572017632124321840),(910,67103315980377507874783391),(915,77078356138423477673042079),(916,1040457421158785193),(922,69824827326495),(925,9445872513898264248477),(937,855784545856987271),(939,115457101750651048077934636),(940,9408979025202968649887),(948,9150287705672744869909),(961,123157382897760),(969,3468379729265103708185),(974,1261037034399662085),(976,8560320698774472663204),(982,117661971955765),(993,1153058409375260853),(1029,1080990369707925609),(1038,1157562001888608368),(1039,32989040074774),(1040,194065480204308),(1041,855785096552554646),(1042,6936804533563372576901),(1043,3468379737509561810964),(1044,3468379737509561810952),(1045,3383639),(1046,3383607),(1047,1265545583842869270),(1048,154485544902678),(1049,279253415144636436),(1050,3416445),(1051,1071984270166614182),(1052,1261055728110739476),(1053,126457663250575),(1054,594282855571058041966338416809),(1055,544759509646406076895413289100),(1056,105015844151468),(1057,423386195406536724),(1058,423386195406536712),(1059,9445872497403442348204),(1060,1396163717401862175),(1062,5071142200200959281524266887250066),(1063,3383679),(1064,175930249445405),(1065,1148557009912430812),(1066,16711360596),(1067,10268639316),(1068,8053751832),(1069,16711360608),(1070,4888635188481643205669913334481065),(1071,8053850136),(1072,3732416506927321982054805104959496),(1073,1148557009912299708),(1074,194070111248406),(1076,4685968444013859700798),(1077,9408668240539762811030),(1078,9408668240540568117398),(1079,8560329705973257527465),(1080,3514721),(1081,436900847075950640),(1082,436900846270644272),(1083,117656267792479),(1084,4787215711312250152694669966196900),(1085,1153061709319864508),(1087,9445872513898734067886),(1088,1148557008301686972),(1089,9334908288592877338778),(1090,2629943),(1091,7822122132367738052740),(1092,6936804533563708219540),(1093,9445872508951536099516),(1094,61151627840759840220177423281523654704),(1095,5132071145447509560596275303620756),(1096,84122639433780),(1098,1148554809681158351),(1099,574474000741979680196294533256),(1100,226505905651792),(1101,3320765255823988736044),(1102,391843406231576596),(1103,959370087072440467),(1104,959366236432547972),(1105,132503634845865),(1106,1153060608063275196),(1107,139105066664108),(1108,21476401200),(1109,3416373),(1110,10268639318),(1111,8781695141206178586793),(1112,9334881263146218266772),(1113,6789226074075533926550),(1114,1148557009912398008),(1115,1153058409375244457),(1116,21542936680),(1117,1153060609606516829),(1118,139103053660317),(1119,9445872513899069612189),(1120,1139511323186667673),(1121,100615582834820),(1122,76775645023141754001875113),(1123,4169428084752130891798),(1124,20871364668),(1125,1867901),(1126,1867956),(1127,117110136283270),(1128,86867257270295),(1129,633901773859769369270167445601),(1130,1720444884228038750),(1131,21476286524),(1132,9187433413538822389784),(1133,1121498015665127448),(1134,222105442828317),(1135,27649359932),(1136,572013781551865897),(1137,626453277144609765429198618758),(1138,1121528813870391480),(1139,3449175),(1140,1121513416478228504),(1141,175930383663135),(1142,227055460081734),(1143,1153061709319880926),(1144,76171182117838041390874820),(1145,623994324093810174514053849224),(1146,8560320698775009263749),(1147,1139532216055480524),(1148,139100905971886),(1149,1126024165952250003),(1150,175937967063081),(1151,227052842434582),(1152,828762948898160788),(1154,138548666343448),(1155,125354526810136),(1156,959367336615452819),(1157,572010484828921904),(1158,1139531116677685405),(1159,139650795937950),(1160,175930383720496),(1161,9335097462319832735908),(1162,1121523316177813670),(1163,963857191877664901),(1164,66497856833787026402869393),(1165,77077544414117043620905126),(1166,139100905914525),(1167,7010591510958058078358),(1168,131956831363177),(1169,1139534965237235890),(1170,118209782145156),(1171,436900847075967036),(1172,16711852056),(1173,16711852128),(1174,896317493198864519),(1175,1474645),(1176,16710893652),(1177,1144046262788087982),(1178,833265998501306502),(1179,140204578291884),(1180,10920981455571303841800),(1181,8781695141208258961583),(1182,126451958226985),(1183,16913170553),(1184,1148557009912316094),(1185,131956831232041),(1187,1860056471602651158),(1188,15302557817),(1189,846777897297813668),(1190,756695457309204614),(1191,3547447),(1192,9445872513900143747260),(1193,1044962122310688903),(1194,1040433780048076967),(1195,8449437548707872874653),(1196,8560320698774942154901),(1197,1121496924677243028),(1198,34156213156237184156172336),(1199,34156139369260889183748144),(1200,1157565308677881968),(1201,8053850196),(1202,1022420481855627428),(1203,11843318661460032880688),(1204,1022418282630906004),(1205,131952670613609),(1206,8523224525002509566087),(1207,1135011021691650204),(1208,8449437547608159715461),(1209,1076461478293684399),(1210,125359358738485),(1211,828762948898250902),(1212,76473819184913246393303190),(1213,111225861386506744800010288),(1214,131951059410985),(1215,9408663735841026416790),(1216,69824827088918),(1217,1080961229026295973),(1218,9371774752393350267028),(1219,77380661434328480975610037),(1220,954848893111279751),(1221,1121500773102297223),(1222,1071984270167023814),(1223,9445881516150320775340),(1224,16912711741),(1225,131949516365865),(1226,1148517421049888798),(1227,1130533264211607716),(1230,125355601207437),(1231,1040432131384615062),(1232,131956697145449),(1233,16913301625),(1234,12215107647),(1235,125356406153316),(1236,15302295673),(1237,9445872506201682968733),(1238,846777897163571333),(1239,41210692803472468118441934760533229716),(1240,9445872497403912134830),(1241,1153061709319749822),(1243,633901773084911518939671339176),(1244,14647975832659295371268),(1245,9445872508950931742894),(1246,423386195406520339),(1247,1720444883154198590),(1248,1837530776884428881),(1249,1261023840260128773),(1250,1585320401323122719),(1251,9408654724793481027741),(1252,175929444237353),(1253,968373436358566035),(1254,572010485298987070),(1255,572010485097603134),(1256,1396149973036507155),(1257,9445881522749269713084),(1258,7010591510957722427527),(1259,1148540514956067020),(1260,1540282755445891079),(1261,139103053717710),(1262,1823973793681547270),(1263,66527433293872),(1264,1585329197751640141),(1265,69825297104944),(1266,138553767657556),(1267,136354743689336),(1268,1720444882952527919),(1269,74960337607122626161082516),(1270,1148557009375445182),(1272,544992731194359816),(1274,1474681),(1275,210015244501051),(1276,990910129817288852),(1277,1720568580225638479),(1278,108312969494662),(1279,175930249535519),(1280,1867897),(1281,31433842382078812268691464),(1282,8523220018652223955007),(1283,8117535783463230546077),(1284,7932955736241568268447),(1285,1396146123605008409),(1286,1540282755445891091),(1287,9408979020803646857375),(1288,1148557009375428796),(1289,6004063715210746853849495322828836),(1290,222105241526313),(1291,8892375605650314944687),(1292,1148557009375109293),(1293,9408979020803646873781),(1294,25703202876),(1295,136353669906533),(1296,999917329072046230),(1297,69825297104956),(1298,945824576877196547209141010476),(1299,5132024103121221598290560886759581),(1300,3800308532600855928854),(1301,1867991),(1302,1860056472475123774),(1303,15827729787694709129230),(1304,175926021529617),(1305,5132024103121443089841977275252868),(1306,1139527816062607517),(1307,75264044833085625088704680),(1308,9445872508951535780027),(1309,1085494517078286505),(1310,138553766740053),(1311,136349643186263),(1312,1121514516929880118),(1313,227059285344343),(1314,9445881516149313994911),(1316,1824027674583752780),(1317,76473745600599484609200182),(1318,122609975935006),(1319,2064485),(1320,1148557009912430780),(1321,1585335794821480477),(1322,70126220933327874010955926),(1323,139653278580861),(1324,1040433780786299047),(1325,125358554136630),(1326,138552693194853),(1327,70126220951332925597876358),(1328,116558836768798),(1329,77380661420845722727334094),(1330,77380661434356521609445582),(1331,1148557009912176828),(1332,1157564208629399648),(1333,125358553669732),(1334,77078356174462170833584300),(1335,1819630175009447965),(1336,9445881522748665798861),(1337,62870636662092569238446220),(1338,9445881521099398045855),(1339,77078356174455570743861416),(1340,7859141737249454276765),(1341,1867862),(1342,572017632325533727),(1343,1585320400517701661),(1344,1130507972356915350),(1345,1144046262788169902),(1346,8412548563055132721192),(1347,170427993546777),(1348,10551960978765486694414),(1349,1031444175731146949),(1350,175925887344657),(1351,9408961004756541432034),(1352,981886983952621719),(1353,3088737),(1354,515044718053547161499015979150),(1355,9445872513900143747292),(1356,436900847076171798),(1357,131404995559591),(1358,14093884491596093440062),(1359,1540282755446136863),(1360,68915560935102388437680260),(1361,9335178527112722612397),(1362,8892375604550803300525),(1363,1153058409979633848),(1364,1085497268072390820),(1365,227055460081686),(1366,1139547611097505976),(1367,1148554810352246968),(1368,1121526065091354820),(1369,824246153117843588),(1370,100615985488004),(1371,1139540463332327612),(1372,1121527164602982497),(1373,1153058409308528824),(1374,8265136760400524206236),(1375,77380661294714143680905388),(1376,9445872506202488479932),(1377,563003285842878486),(1378,1540278906014588953),(1379,1126026915805282482),(1380,1153060607123431581),(1381,175925551824927),(1382,1012719580152732221264493731857),(1383,436899747228737567),(1384,1148557009174118590),(1385,9445881521099398504670),(1386,633901773121805020831254225044),(1387,9445881516149314142367),(1388,9335178530960543547549),(1389,1697904892972556313),(1390,1148557009375060127),(1392,111225344864159680141066285),(1393,210015244632119),(1394,1080994217999245484),(1395,2547999),(1397,8523395679382683246727),(1398,9335137996365948010660),(1399,238052790689814),(1400,4685909891719534927897),(1402,77380144857966262831538351),(1403,138554573168781),(1404,626464157218668824716580651153),(1407,1396185709312139289),(1408,1135039063399170237),(1409,13577312605488242360361),(1410,170434436251703),(1411,636377653938286083874718392489),(1414,1585320401323089951),(1416,70126220762173494038659208),(1418,11806740463773598007344),(1419,9335137994716412084412),(1420,1148557009375502556),(1421,1139547611097530552),(1422,1148557009039925461),(1423,8523224525002509721750),(1424,1139547611097522360),(1426,1148550411634647206),(1428,846777347407683732),(1429,1031424932129874068),(1430,8560320698775009263765),(1431,76473118411300978417803400),(1434,71335183677961894102401192),(1437,1040457421293019305),(1438,9187437916045448609949),(1439,959366236768223379),(1441,1396163717401862169),(1442,1860034479021023257),(1443,193520556818509),(1444,9445872513898734149806),(1445,8449626711987856973988),(1446,227057674674207),(1447,1261055727171215367),(1448,70124486754712069675851909),(1449,69824827088921),(1450,544992731194376212),(1451,2140043011473245519876),(1453,9335097462319832539309),(1454,1116994424628510761),(1455,1148557009375518910),(1457,1139548160517701693),(1458,7464798320405253631385951831597073),(1459,1153061705090981983),(1460,1148554810352271544),(1461,131406002446470),(1463,1148554810352263394),(1464,131957302001805),(1465,12618144956902162227225),(1466,572010484828921878),(1467,572010484828921881),(1468,62870599741582824055185553),(1469,175930383761439),(1470,136894969708568),(1471,1139547610493157502),(1472,1148554810352263352),(1473,9335174030110769184956),(1476,126455112474729),(1477,83572547723273),(1478,594282856124500891624589729940),(1480,1153058409375260841),(1482,1153060606586691772),(1483,5192923325111336908736755676889256),(1484,121510263562405),(1485,1139547611097129129),(1486,9445872508950931742893),(1487,139103322218702),(1488,8560113501852780404871),(1489,1396163716931960851),(1490,68916889244808478203216004),(1491,9408884439712303276198),(1492,131947905556497),(1493,1148557009912447198),(1494,117106042126360),(1496,71939646596753318401589398),(1498,1071983720276615337),(1499,3320765255821304053764),(1501,8560118009301034123397),(1503,954848886466486293),(1507,103915929854108),(1508,76471605571119701638324383),(1509,8560329705974398263431),(1510,1783478785128718412),(1511,9408965508355497320620),(1512,8117526774614708363397),(1513,117661570228361),(1514,824242854582960260),(1516,3763541157889266212870),(1517,37783101318059662709833774),(1518,1860034478551121945),(1519,1540282755446136851),(1520,66527433310256),(1521,77379554490085665703985309),(1522,1121520016099434630),(1524,4686017987458655248425),(1525,37782252628212985899728942),(1527,1540287703248461831),(1528,1860056472676524094),(1529,111225861422538290866479152),(1530,391847256468676633),(1531,210015244632123),(1533,14942047361034562379782),(1535,13577312604388730732585),(1536,15054128499942889365598),(1537,1842020078028251140),(1538,13429788191944442781740),(1540,11437373169105750794247),(1541,21476401212),(1542,222109872152620),(1543,1860056472676524126),(1544,33551012273072582468943916),(1545,193528878342224),(1546,1612345848116011055),(1547,116561924366473),(1548,807226369962101599172454383657),(1549,1148557008301703358),(1550,123625283092460842499850244),(1551,14094852773211955454031),(1552,89464347790445215033270289),(1553,1783457341564633129),(1554,9408979012007419617437),(1555,93695846661227923003334678),(1556,8560329705973257527431),(1557,1148550411634647238),(1558,77682892871240829436764310),(1560,1085497268072390852),(1561,626467786025566774630070681732),(1562,1441203012210237461),(1563,67706782689426603701436470),(1564,222105577119788),(1566,77077323026173159754268826),(1567,140200551743647),(1568,222105442885678),(1569,1031427681043259561),(1570,140202699489439),(1573,9335137994713458876569),(1575,55617339998828423864901764),(1580,1544804498760589406),(1581,574468863360720706075104714918),(1583,6382978816356022435886),(1585,9335097462319832473769),(1586,8892375605650314879142),(1587,76473450434699699634307231),(1588,5192923329040641060474117315535017),(1589,9335178533710396661980),(1592,2031701),(1593,9408961000907847622825),(1594,70126147164364328347664516),(1595,8560320698774942154884),(1596,29319956398883712532529156),(1597,2064469),(1598,9408979020801432281245),(1599,76473118411300978417803417),(1602,138550679609398),(1603,9408979025202364457129),(1604,6789217066326523355284),(1605,138553498271829),(1606,125359358738517),(1607,175929444253743),(1609,623994323909329235074583462020),(1610,391847256132886548),(1611,9335137995816191828137),(1612,636378257774015576790543966358),(1613,7342632904285098229892),(1615,619039843558363570424115511442),(1616,2324487928714646044676),(1617,6752310067929776644246),(1619,1328615222764298316),(1623,9445881522747994398879),(1628,4169459613798484394001),(1629,1261055726500126740),(1631,9445746396615621009568),(1632,1121523316176773159),(1633,1153061709319626942),(1634,77077581330138582339649705),(1640,9445818463007429484711),(1643,77380144848956864553672879),(1645,76473819441645366543835308),(1647,8523224525002106986646),(1649,591805464999363113123472277637),(1650,77380587633869427754893521),(1651,8523220018653901873302),(1652,5132024103121443089840328007811204),(1653,8707894651363545030829),(1656,9408884439714383716527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c2ca8b670989 0x176443d85ff0a7e 0xd7413383230faa 0x1bf413387110d62) (w 0x174438788710e1a 0xc9c10c81590166 0x2ce0ac896b05ce 0x16340358bf30405)) (q (w 0x278c263832f079e 0x99c2f3838704b2 0x21c4388867d0d62 0x20ac38686fd0e1e) (w 0x1744383884f13ee 0x2cc3c484930a4e 0x2de1fd80b385ce 0x80e3b08ac90f05))) (q (q (w 0x16542b088a90c35 0x1c4438686b10dfa 0x1e3c2e882670bb2 0x14fc0ac87f90c22) (w 0x2cc19387ff10f6 0x1c3437e8bf28433 0x2c1bf85d10fee 0x32c06e88470726)) (q (w 0x14fc2aa85530bb6 0x180c2ff88a515aa 0xb44081898485cf 0x99c5f0437981aa) (w 0x35461b437f865e 0x181c4ec854e8ae3 0x9641af859511ba 0x199441586fd06ba)))) (q (q (q (w 0x1c44383870d0d62 0xdfc2b887450ba2 0x1aca2a7c2670a7e 0x284a2c6c5d1065e) (w 0x1c441a08ab50cfa 0x1d145a985d10eee 0x6b42c687b70ae2 0x16c443c818f0352)) (q (w 0xb9c2a785fd0b5a 0xc9c30885c10f4a 0x5643fc82670432 0x80c05b80b30f1e) (w 0x98c61c40b38166 0x180205bc35f06b2 0xd7417e88dd08f6 0xf44446415993be))) (q (q (w 0x277c0ac82fd0d76 0x80e1e88a7e82b3 0x86624080db0459 0xf62116c68508cd) (w 0x27ec1c5866d159a 0x124c32c8b47098e 0x12045c68ad885cf 0x119e0258c02864f)) (q (w 0x1e7223dc04b1385 0x213c4fd454f8096 0x1c3c43887070ae3 0x167e1328c208b1b) (w 0x120406d831b135d 0x96432c8a248b47 0xc24358884f10e2 0x1c44383870f0b1a))))) (q (q (q (q (w 0xd5624985d106aa 0x189440486770d7e 0x16c62de84c10166 0x7943dc88c1134d) (w 0x162c33b85b10ec6 0x130405986251012 0x17b417345b18b7a 0x1a9c355882b109e)) (q (w 0x278c1948333047e 0x196426383d904ca 0x300c37c423f8926 0x11ec304840b0ada) (w 0x1994415884f04b2 0x8fc37186d90d62 0x8fe1aa851f0926 0x131c4fd83b105f1))) (q (q (w 0x213c60f42e78926 0x124c17386d91056 0x167c398423f847e 0x168c4f5817d031e) (w 0x17043d380db0636 0x173c2e887110cfa 0x8fc3b18b530ef2 0x189440485b10e8e)) (q (w 0x19dc2c584c10166 0x69c00542e78b7a 0xb34673820d03b2 0x5840ae812f025a) (w 0x27ac13d899d02a6 0x36c18d85a30f72 0xb9c29280ed03ca 0x1de411f87630902)))) (q (q (q (w 0x173c2d8874716a6 0x1894404858b0cee 0x4b62de84c10166 0x54e184825f06bd) (w 0x1c242e8851f0eae 0x1b6436d86b1109e 0xe242498b470dc6 0x9ec66d870a82bb)) (q (w 0x1ee43bc820f01c2 0x7940b987570816 0x144c292851f0636 0x1c242e085d10f4e) (w 0x1b6436d882b109e 0xe240ae8763168e 0x18944048493025a 0x19dc26080b30b16))) (q (q (w 0x11640ac412d8b7a 0x21c438886b108a6 0x174438686fd0e1e 0x1314245869882b3) (w 0xc0444683cf02b2 0xe1c1ae82fd0612 0x173c31c85d90bce 0x200c13384c10166)) (q (w 0x1c4435886770b7a 0x1c3437e870f10e2 0x56609685210ba2 0x5760678185064d) (w 0x1a843d383050cfd 0x3cc0be833f0432 0x8b424d840b0ef2 0x181401f85e7098a)))))) (q (q (q (q (q (w 0x1e9a0b0c2e90ec6 0x1de4620817d0432 0x58424584950d76 0x1654120815d0e8e) (w 0x223456c83cf0a7e 0x99c1c3835d05fa 0x1c1c41587110d62 0x1c3437e8b650e62)) (q (w 0x174438788711006 0x19dc0ac87630bb2 0x130405985cf0c72 0x5662de812d0a42) (w 0xf445ff839b0991 0x1c3443886fd02b2 0x148440185d10e1e 0x4b633b85bd025a))) (q (q (w 0x56624584590989 0xc0434486ef0d2d 0x27041e7835d0612 0x1c443588267070e) (w 0x2d1c263870d0dfa 0x5762e8870f10e2 0x1f3c1aa86250fa9 0x5642f38b4702ba)) (q (w 0x5762e8870f10e2 0x1aec3cf8a6f1329 0x18943e782030b82 0x124c24884950faa) (w 0x1304059878902ba 0x1c44358812d09c6 0x1744387887102b2 0x2cc31287ce82bb)))) (q (q (q (w 0x23044fa41618982 0x1f543ad83b90f62 0x5840ae85d10e0e 0x13e40ca81ea82c3) (w 0x1e7c62081b90c8e 0x55c07a89a51182 0x4f2018c2410062 0x3240978c4500ea)) (q (w 0x16541c980310ee2 0x102429f855301c2 0xc8c56c814f0816 0x6141ae82fd087a) (w 0x99c1c386d5019e 0xf3c3c4875b0e5a 0x13142638b4708a6 0x1ac4096803f0bce))) (q (q (w 0x1c1c41587110cfa 0x18e42ec8b6502ba 0x130405985cf0b16 0x1bf4387887102c2) (w 0x2a018c5d10e1a 0x1cc03081770202 0x3040c982fd069a 0x1dc41c38481019e)) (q (w 0x5ec3c4875b0e5a 0x2d940188489092a 0x5842c586390bb2 0x21c426080b30b9e) (w 0x174438686fd0e1e 0x173c51f403182ba 0x2612018c03100c3 0x1ec41b488c305a2))))) (q (q (q (q (w 0x79427588910f3e 0x2e243ea84df0b82 0x18942c5803f0a26 0x4b42a384c10166) (w 0xc44b580310f12 0x11644e0403180c2 0x5d2060c4c7098a 0x2de457c40c98ac6)) (q (w 0x26543cf40f5819e 0x26fc4f482608203 0x4b619c833511d6 0x3d639680f50eb5) (w 0x2dc46e832b191d 0x1f3c1e7812f8d76 0x4f65a384c702b2 0x1d6c16a805b0251))) (q (q (w 0x102c07087b10e5a 0x2c6407d87d480b7 0x114c09e80fb8b16 0x1c444a786b1098a) (w 0x21c4383884f1056 0x4a650085d10e1e 0x61407a8a9f0ee1 0x1d6c07d8ba90e5a)) (q (w 0x131c26283cd08a6 0x1c444a781290062 0x21c4383884f1056 0x3d650085d10e1e) (w 0x2c1838c0b0ea5 0x31606980c51122 0xfc0628b2b13e9 0x3d43d887110d62)))) (q (q (q (w 0x31601885d11402 0x2c643ea858d0259 0x213c38886b10b16 0x114c5a384c70e0e) (w 0x34e3878871098a 0x1d6c0678ba900b5 0x40c4598a2680b7 0x16c29b80d30ee2)) (q (w 0x1ec416a80c50eb6 0xc426384c508a6 0x1c3c43887071056 0x16e07a8a010ba2) (w 0x1902062cb2b0f61 0x237405b40cf8056 0x1742069c6bb016f 0x16f43dc40f59526))) (q (q (w 0x1dc4507879e81f7 0x8c410180d28253 0xb6c51a84dd0eb6 0xfc3e7879f1122) (w 0x4b6101812e81a7 0x1224018812901a5 0x16c24a848b0922 0x1c3c43887110d62)) (q (w 0x124c3ea85c10ba2 0x170408040d380b6 0x1f54069805b092a 0x54202dc05b0926) (w 0x182069c0b9015a 0x16f43a3405b80b6 0x4064ea88a080c3 0x66c005834113a9))))))) (q (q (q (q (q (q (w 0x4a6594894b0196 0xf7c1d0839d09d5 0x145c625873e827b 0x53e02d84f50062) (w 0x23ba0abc51700b5 0x276c6348577077a 0x18942ec8b1912a2 0x13d4018815702b3)) (q (w 0x53c2a887d482bb 0x53e3d889f502ba 0x22ea0aec5bd1001 0x1b641ac84c505fa) (w 0x312c0ae41618d4e 0x325c500417b8e92 0x53c4fa803102f6 0xc40ac815c82f7))) (q (q (w 0x5645ba881082b3 0x2d140b0415981e6 0x2d7c56983230912 0x20220aec5d90c4a) (w 0x5745bb85bd192e 0x1ee20acc03102b2 0x5643dd85bd192e 0x27d4018814f02f6)) (q (w 0x5664d0805a829f 0x2cba0aec92100b5 0x1cfc16d83e300a6 0x20f42dc40538a26) (w 0x1764662831304fa 0x14c5bb87d502c3 0x137c3518b5b09da 0x5640d1815d0e52)))) (q (q (q (w 0x1ec402d85130062 0x19e2029c9f5029e 0x313c4dd414f93aa 0x13720bdc2cf173a) (w 0xb3c0e481cd1142 0x7240fc41938d3e 0x310c18988f91146 0x55c4fa82cf0346)) (q (w 0x14c02d85130062 0x10e41b78bd482af 0x10144fa869f133e 0x14c0ab84c10b9e) (w 0x5760ae81578062 0x23120acc15702b1 0x267c07687530686 0xf0c63183830082))) (q (q (w 0x5645da8b3b09be 0x144c029815702ba 0xc6202803100b6 0x14e3db8be914d1) (w 0xc43fb80b30f1e 0x55e197871480b7 0x26dc17e84a301f6 0xc42e7842f05ca)) (q (w 0x149402d863108e6 0xc41fd405b9352 0x1e3c2b5805281f7 0x14e01887f70166) (w 0x2e2433a81570f61 0x14c3188ac105fa 0x1e0a029c05b0a8e 0x18941bc405b8062))))) (q (q (q (q (w 0x2d343bb84390166 0x173c20285d10e0e 0x16c01880b314d2 0x16e02980310ad6) (w 0x60c1af82650e59 0xbf4545877118ce 0x11cc63585db162e 0x2cc67580208167)) (q (w 0x16b42d781730f12 0x151c58b8c6b0782 0x1c1c358884f1352 0x16c23985d10e22) (w 0x90c2d440219712 0x26ec1a08a810af6 0x2cc5ce876f156a 0x5cc1b48a8b07b6))) (q (q (w 0x19d42d785db053a 0x28042a38b1718d6 0x1c4438386b1109e 0x14c5c480210ba2) (w 0x8602d863108e6 0xd7a029c0310f91 0x1f5202dc6ef0436 0x2b04440853f17e6)) (q (w 0x1ac437e835f05fa 0x99c2e887110e1a 0x844b587890f9e 0x16a059c05308e6) (w 0x2fcc58183990766 0x20ac42786fd02ea 0x1c44383870d0d62 0x1f542b182670ba2)))) (q (q (q (w 0x280427187890f9e 0x25ac2f380b30c4e 0x863e680530042 0xb3202dc3e70261) (w 0x10bc07d40b3821e 0x18c401c81368263 0x18609880608073 0x182a01cc0391351)) (q (w 0x3cc1978adb184e 0x1c1c4278711129e 0x4de1a38bc88263 0xe6010803901f5) (w 0xb3c34f80bb108d 0x1dc41a087b10ee2 0x1a7c0bd40bb8f62 0x16f43bc87b9134e))) (q (q (w 0x18c401c8b530262 0x842e880fb08e6 0x103a01cc51700c2 0x2da07dc0f106ea) (w 0x2fbc0acc11d13ba 0x8c43dc815d81e6 0x2b2442384ad0ec6 0x220411585c10f4e)) (q (w 0x20242398b1d0c4e 0xc42de87f51006 0x1c4433286b10042 0x202c2e887071056) (w 0x4a2018c0610072 0xb3c34f871505fa 0x4a63de87ab0efa 0x64c09b814f0595)))))) (q (q (q (q (q (w 0x17043d38a850d3e 0x4c42de87790f72 0x202c2e8803116a6 0x840f080610072) (w 0x11cc0c48c6a8063 0x10bc02940398c62 0x30943ad40618e7e 0x4de0ae879f0faa)) (q (w 0x199435886e7037e 0xe43e787071056 0x174438880f308e6 0x159c09b414f80a6) (w 0x1c4433286b1029e 0x1f3c2e887071056 0x4de02984730072 0x1ae2062c0c50f3d))) (q (q (w 0x4dc06280a91976 0x1744388866500a6 0xb3c0808b2a826f 0x1df43d583230d3e) (w 0x303a080c1290f7a 0x31432984fb080e 0x2d4c09881010ac6 0x199437285c1026e)) (q (w 0xe42e887110e0e 0x184010803100a6 0xc402980391242 0x65c0ac40218042) (w 0x8601087cc8063 0x339a030c32f1689 0x2ca080c76f156a 0x13a415240b383b2)))) (q (q (q (w 0xda427841298c02 0x151c6688c648263 0x4de31884df0a52 0x23f2098c1ad0261) (w 0x23e409b896b1172 0x1f5209bc78905fa 0x22044b587cf06fe 0x1e242398137162e)) (q (w 0xd040da8244829f 0x63c0d481ad03d6 0x384502415d84f6 0x37408e800b06ba) (w 0x5744f580a90196 0x1dc435886650cfa 0x17441338b530e22 0x22044b587cf0faa))) (q (q (w 0x1ec413d8137162e 0x10bc3c4873f029e 0x280401085cf13ea 0x7ea09bc05308e6) (w 0x8344a988370492 0x18446f414f92aa 0x53c005415d865e 0x237a0a7c27f04fa)) (q (w 0x4a4197806105fa 0x1a8c0a7888f018a 0x11cc144842f0e7e 0x68c27681610faa) (w 0x14b463180530072 0x137c09b89f50e52 0x18fa030c0211402 0x2ec0fc80f304ae))))) (q (q (q (q (w 0x2a417e85f50532 0x2ec62184ca8177 0x2a4065800b03a2 0x5843ea8b5300c2) (w 0x1ca4276842f0e7e 0x1a8c63189f50346 0x11cc09b852d0072 0x8450084df00a6)) (q (w 0x11c1ba88288043 0x23a43cb403981e2 0x26141fe89ba80a7 0x1abc097406192ee) (w 0x31624988448177 0x2d1c1ec83b5093d 0x1344328659098e 0xb4c03080e1018a))) (q (q (w 0x1f5424985510f62 0x1f2c28c858b0136 0x1cfc564875b0f12 0x1f2401087d10862) (w 0x1a9c32d815880c3 0xdd40a188ff0656 0x99c0dd80f304a2 0x14f43e787c30f62)) (q (w 0x10c43ad873f00c2 0x843e888cd1592 0x1e243e687cb0a32 0x1a9c36c806a80c3) (w 0x28d4607875b00d7 0x1ec44ae82d3079e 0x124c2b182671216 0x188c31687d50f9e)))) (q (q (q (w 0x1f2c3c4851900c2 0x843e887cd0f92 0x843e84061919a 0x186030842d018b) (w 0x4a612c88dd06b1 0x4a4323848717bd 0x2ddc3c341298926 0x11ec094405380a6)) (q (w 0x1a9c32d8121005a 0xcbc0e280f315e2 0x14c3ad873f0f62 0x3b43e18ac90042) (w 0x18b4030852f0862 0x1f52016c0c50f92 0x3b401687c90136 0x184062862d0862))) (q (q (w 0xac46578846805b 0x1b8437a85ff0626 0xc8c0a140538bb2 0x11ac23e83931986) (w 0x29dc13387b100a6 0x1e2439f87d50f9e 0x3b401680c5080a 0x10c4062405380c2)) (q (w 0x10c4076405380a6 0x25da04dc061018a 0xd7c35388f91486 0x124c13d8b9705fa) (w 0x242c3d8412984ce 0x1e2409bc7cf04ce 0x1e2409487ce829f 0xb4c0a74129829e)))))))) (q (q (q (q (q (q (q (w 0xb4029809b0252 0x2282029c7c9018a 0x75447c88e303d2 0xb4c13d898b058a) (w 0xcbc3c3409b81da 0x174c51a41298f36 0x4de09b87d4829f 0x184191809b0252)) (q (w 0x4a609b87888137 0x21c450681510181 0x11c35386af1056 0x99c430835d0096) (w 0x1f543e785230926 0xb4c3c4875b0e7e 0x53c04d812904f6 0x10c4311806101da))) (q (q (w 0x314029802d0f92 0x175a016c0c5085a 0x14e29982d7185a 0x25c2030c2670b29) (w 0x16742ad409b81ba 0x294453384e5044e 0x4a63e1898700fe 0x29f209bc5731319)) (q (w 0xcd4307414f84ce 0x58631688d282b3 0x5ee3fe86331029 0x76a0c1c27b0591) (w 0x62628585090086 0x165a0c9c5c90fd1 0x10c16641978e06 0x2eec02e81fe834f)))) (q (q (q (w 0x137c52c851080bb 0x6fe5c587888373 0x76e24b85690c1d 0x142202dc46d00b5) (w 0x4720f2c57d06f6 0x5440fdc121001e 0x1aac41685ed13a2 0x2b9c33042198d4e)) (q (w 0xa6014802b1512 0x1b64090807d098d 0xae0798b450cb6 0xacc0fd80cf0241) (w 0x1b8c4a7866513a2 0xac248838b07a6 0xc0c12d86830d12 0x2b0c1ac835d0616))) (q (q (w 0x306a015c13301e6 0x176431c407d894e 0x1422067c6030c02 0x2c92099c4df0a56) (w 0x23d2113cc2b0086 0xe2a11fc1ad12d2 0x8cc156424188ae 0x1ed401f87b28467)) (q (w 0x1a243788544848b 0x96e29584ee8493 0x75435282531761 0x26408b4261840e) (w 0x38405483ae84cb 0x2c4214ec1210246 0x23ca158c2d70a66 0xe742c442db8032))))) (q (q (q (q (w 0x16400542e5871a 0xb540e781fd1742 0x843ec405986de 0x157c2d342d5807e) (w 0xbe6311858485cf 0x13c2193c5471551 0x18944a8433f8aa6 0xeec1c243478bb2)) (q (w 0x187c568863a86ab 0xcde19b860a86eb 0x13ea1bcc56314f9 0x280a1bbc4fd06ee) (w 0x177c531437f84ce 0xe2665f8382870b 0x1434284824f0b0d 0x115c248889a849f))) (q (q (w 0x113c1c9439988c2 0xec626f837b0b72 0x27ac27785291601 0x2cac1b481ad0262) (w 0x195427843b389be 0xfa417b43b5852e 0x171440c43b9967e 0x177c03843bd807e)) (q (w 0x842dd874e80e3 0x2fe60a80be8783 0xf4e2f487171391 0x131c11a83250731) (w 0x8d61af83590992 0x60008ca717bd 0x13221a8c35103e1 0xdec09b439988c2)))) (q (q (q (w 0xf662a484ea826f 0x27c0a543e38a6a 0xedc5ec43fb8132 0x15045e683d6880f) (w 0x1b1c2b785950b32 0x306435b86b50dee 0x10340dd81e3076e 0x2d0c5068ba30476)) (q (w 0x12c02380f30006 0x8ee26f825a83c7 0x1a1a12dc4b11515 0x1c6a1ebc2591492) (w 0xe12204c8690b22 0x95403c43858722 0x10364a7866080f3 0x103e5a286d91619))) (q (q (w 0x10be4e487030b29 0x106c13089331761 0xfbe19a83ee887b 0x13b427783a705b5) (w 0x10c1c442db834a 0x14ac26f81330a16 0x142c02189348267 0x152461840438a12)) (q (w 0x208426443899516 0x11ce089841e88db 0x132203cc3c900f1 0x89c1c140f581ea) (w 0x12640ac42279856 0x16dc160841e82b3 0x15dc25a86808583 0x4de2948136890f)))))) (q (q (q (q (q (w 0xb22028c05100dd 0x2732037c283021a 0x4d405342838932 0x17445778710814f) (w 0x126e1b489f8826b 0xd741af833117d5 0x1894538449f93fe 0x2d2412988ee8947)) (q (w 0x1894256c5d90c3a 0x13261978a308963 0x234048818500d9 0x61612985868123) (w 0x25fc06181a91201 0x87c42044cb85a2 0x2d444ad44e985d6 0x6840e782cf0a66))) (q (q (w 0x1d0c05a875e89f3 0xeec17345198f46 0x9bc51d885d071a 0x108c03485b514f2) (w 0x3282137c2dd0a76 0x1902173c0e301d2 0xbca071c0e301d2 0x3a613d82a1057a)) (q (w 0xbce26f81a918ed 0x24ec290c2530599 0x2dac286452383aa 0x14961f6800909be) (w 0x9ec17582b90541 0x208c14b8c768a7b 0x16bc00384df014a 0x28605083ed07d2)))) (q (q (q (w 0x28429e85250a15 0xe0a050c4df013a 0xb341e180a5821a 0xbd4004850d0a16) (w 0x137c13d80a10b72 0x208c14d89588a4b 0x149407480cb0132 0x16e417b82ef05ea)) (q (w 0x28613d84df0142 0x8ac15280cb05e5 0x75410681a909da 0x284003827b09be) (w 0x13b42a5818481d3 0x16e4106829b0c2e 0x27429182cd0592 0xf0c050827b0132))) (q (q (w 0x137c074850b0a1a 0x13b411582a4813b 0x17143f042f38352 0x148a292c5bb05ef) (w 0x274179820d014a 0x3a4286850b0786 0x9ec26f80090142 0x6b44ac8970813b)) (q (w 0x6a44ac82f28143 0x10da052c27b09be 0x143449682d305a2 0x2c13d84df03b2) (w 0xb4c21b40e9813a 0x137c07480d10142 0xf641c940a184f6 0xbd42dc83e71516))))) (q (q (q (q (w 0x141c1c18041059a 0x285c552820d04f6 0x3a62b980a109be 0x7641ecc1ad0015) (w 0x150647a800a8a7b 0x143429ec1d90a7a 0x28426f809d01d2 0x2c0d6854081d3)) (q (w 0x137c29e850a8a83 0x13ba29ec0a1013a 0x16e40d482f307f2 0xb3449986170686) (w 0x76428680410a46 0x27413d84df0a82 0x14f4074853d0142 0x137c04e85408143))) (q (q (w 0xbce1c08c2881d3 0xe4c18985730ab9 0x27f41b382a509da 0xfe626f800b0046) (w 0x112c1fc83d909dd 0x14240ea80a5041a 0x3a404e827b0a1a 0xfe626f80a105e6)) (q (w 0x75463285f10ab9 0x112c1f5820d0b72 0x25641b382a50726 0x2c0d684ef09da) (w 0x3a404e827b014a 0xfe41bd84df05e6 0x16ec40a409d8142 0x154c1a185e48143)))) (q (q (q (w 0x2961c782f50aae 0xcfa074c3eb1245 0xbd60d6839306ce 0xcfe04e852b18e1) (w 0x27221b3c9c90f11 0xcfc3e243f98c7a 0x148e29587d0867f 0x10433c453d813a)) (q (w 0x6b40d48341059a 0x84050454184f6 0x14a42958813067e 0x27429487ed013a) (w 0x842dd87988a8b 0x14ac13387970aaf 0x151419f809d0a5a 0x157e03682468a8b))) (q (q (w 0x1744383882b05d9 0x1ac458a809d0a26 0x144c13d85d10e22 0x1f442a2809d0a06) (w 0xbb63e3809d0a56 0x4c422283ab0725 0x150409d44458936 0x29420184f108fe)) (q (w 0xb341d8844f06c6 0x2c0868b3f0772 0xf9446785b9088a 0xcfc176838106f6) (w 0x27413d84df0a06 0x179425c813a814b 0xd8c201847d08fe 0x33a176c44f07ca))))))) (q (q (q (q (q (q (w 0x4ec18e85550902 0x12d425b81b90bca 0x10841768393078e 0x2cfc1dc841f089e) (w 0x2742958529021a 0x9ec1f285b9014a 0xeac58042ed89be 0x6b409882a50bde)) (q (w 0x18540c2433f8936 0x107c28882cd078e 0xcfa1d5c11503b2 0x32c176433f81ba) (w 0x16e41d5833f0016 0x14a413d84df07ca 0xa92176c0a5013a 0x148219fc1a90632))) (q (q (w 0x9ec10681b903aa 0xd3c4ef43ab814a 0x1b3439943b18fa2 0x1c4435883b10f2a) (w 0x17441d88812888b 0x136c04983b1888a 0x12ec30f863b09ae 0x4ec545834b0afa)) (q (w 0x87c114805f09e2 0x179417e822b062e 0x7cc19f82a505a2 0xee422783ab0352) (w 0x14a4289827b167e 0x1c04e852d0a56 0x137c47d80cb0012 0xee62e887d08277)))) (q (q (q (w 0x6e21e0c3c10e85 0x1116177820d12e6 0x29413d889f03e6 0x113e26f88fb0196) (w 0x2f8c1e68b030f9d 0x18d42248439030e 0x1bf417783210bca 0x3641c941878e1a)) (q (w 0x1e6a224c5db079b 0x61c3c6810102e6 0xbbc106800704f6 0x11241dc8707109e) (w 0x1584106891b0b02 0xec405282bd0a22 0x14b4176813b01fe 0x27428985290a56))) (q (q (w 0xa5c26f88fb05de 0x135461e4101889e 0xd8c54183bf0316 0x8a41da808d0112) (w 0x4041038317043e 0x17c04f88fb07d2 0xaf42888079000e 0x2405284df089e)) (q (w 0x4ec07f81090762 0x144c294852b0a5a 0x133c2af409f813a 0x10e4269847108ea) (w 0xa9427381a90806 0x144c13d83b1013e 0xfa4176852b0a52 0x14b409d80ff00be))))) (q (q (q (q (w 0x32c003809d0012 0x1cfc0df8120813f 0x1c440368665048e 0x134c2388475099e) (w 0x148c20184390ba2 0xbf415284e70352 0x14a4289827b013e 0x3841f482ed0a56)) (q (w 0x14b409d80ff00be 0x32c003809d0012 0x27e2f0891a80db 0x3fe2f283910b0d) (w 0x144407f85df0a09 0xed4098800b03b2 0x6a415283170456 0x9ec26f82070412))) (q (q (w 0x1b4052809d0a52 0x213c25e87c681ff 0x2c2e8810f0e0e 0xeac2f2838f0766) (w 0x16e403682ed0a26 0x27429584df04f6 0x2a544c883b08203 0x100c21c84d308ea)) (q (w 0xa941c683c909ce 0xbbc13b85871506 0x144404f81010416 0x14a4296852b0a26) (w 0x16e417680a5013a 0xa9204fc4df04f6 0x7640dc82ef07b2 0x27407f809f0a02)))) (q (q (q (w 0x9ec2dc806d014a 0x100a04fc2d109be 0x1604545839308fa 0x177419f81b9041a) (w 0x16e4052809f0bb6 0x27429184df04f6 0x7cc22282a0813f 0x9ec26f85b9013e)) (q (w 0x5fc5f1409f814a 0x19c1d840ff82da 0xe8421c80ff1522 0x18d45808af708fe) (w 0x13c41e682fd0642 0x19e1f38a8b052e 0x1d3a07fc47d0c01 0x4062dd87f116a6))) (q (q (w 0xe4c29180ff0ee2 0x13943ea800b021e 0xb4403382a5035a 0x8342bf89730b02) (w 0x9ec26f81b90756 0x14a4296852b0a26 0x1b417680a5013a 0x19e04f83e70b5e)) (q (w 0x1dd401085bb0f01 0x1ac41b387ce813f 0xa9417e85d10e22 0xc2c3e940ff831e) (w 0x1f1c0238021038e 0x27241ae81f103d6 0x155c3c6413b84ce 0x1ac433e87cf0276)))))) (q (q (q (q (q (w 0x3fc1e085d10e22 0x14b4289827b09ea 0x27c176809d0a52 0x3fe04e852305da) (w 0x8409dc5bb0fa5 0x1e3449c87ec82db 0x11416681b502da 0x14b40d683ad004e)) (q (w 0x1744388867d05da 0x9ec059800b0262 0xd8c26f852900da 0x2d2a0b6c09d0a26) (w 0x41407f41738352 0x161c1a182cd0166 0x14a413d81d90a22 0x82c1c680a5013a))) (q (q (w 0x137c1b1817300ce 0x1ce4030874a82ff 0x158433286fd0242 0x174428887110e1a) (w 0x5b402280e1057a 0xeb429e8341004e 0x4c44b880ff0a7e 0x5fc00580d1035a)) (q (w 0x14a4296851304f6 0x5cc03680a5013a 0x2132013c4df06c6 0xd0c16280b30532) (w 0x9ec10585870bc2 0x4043a840ff83b2 0x206a080cb550e6e 0x1fbc3a6877f16a6)))) (q (q (q (w 0x25cc14d80d90202 0xeac10680e1021e 0x76428880ff1236 0x37406a80db0016) (w 0x144c13d80270152 0x29404e85290a56 0xe3c1c6806d05da 0x9e26f836302e6)) (q (w 0x3561c980710309 0x1c1c427860b0fa9 0x99c06640d98ba2 0x3643cb88131036) (w 0x9ec19180d50afa 0x9c294852d0a26 0x137c0ec85110ac2 0x33604e852b014a))) (q (q (w 0x99c19a84a10e35 0x1e5c409881b0efe 0xcd404f40d58fde 0x158406a87d501b2) (w 0x144429685290a26 0x14ac17680a509be 0x76406680b3013a 0x1c41c9409f84f6)) (q (w 0x764288809f0afa 0x137c13d8027014a 0x27e082896c80e3 0xa942aa831300cd) (w 0x3440d681310766 0x9c038800b01ba 0x274295827b09be 0x16fc3ef402780da))))) (q (q (q (q (w 0xb4404f800a80cf 0x2612036c27b01a2 0x1c613d81f30e26 0x1b204fc027127d) (w 0x16fc3c540b38186 0x63c14d81ec819b 0x35c00540d584f6 0x2cc4c240c7818e)) (q (w 0x1b6168806d0996 0x274295809f0fa1 0x75415e814c813f 0x1554441820c8167) (w 0x8c15d813909e2 0x23e4152829f018e 0xbd405985110b02 0x454089800b035a))) (q (q (w 0x29413d84df01d2 0xfc3a14023813e 0xfc3e340b38e82 0x1e3206cc7c501af) (w 0x36207fc78b007e 0x8e04f80270046 0x9c011810d01b1 0x1b60368023813e)) (q (w 0xe4c18c8b9502e5 0x177426684a50756 0xfb42dc841f0876 0x8c036843701d2) (w 0x27429580a5004e 0x40626f827b013e 0x76428881850599 0x10dc07482f50016)))) (q (q (q (w 0x294013802300da 0x27c04e85290a56 0x43608084df04f6 0x1863058061102d) (w 0x43e2fe84d10c01 0x43c29f80610199 0x160416688f90646 0x16bc13d85610a02)) (q (w 0x1bf4383884f083e 0x43425285d10e1a 0x27c011806d086e 0x294294852b004e) (w 0x14f404e852d0a26 0x2e2c4be81ee80c3 0x1d41ee808c819b 0x1d4066878880eb))) (q (q (w 0x6c00a82fb0272 0xae41d58277018e 0x6b44d68555054a 0x76447c800b021e) (w 0x18428881b503aa 0x16bc2e887110cfa 0x10dc07484a5083e 0x9c29e802300da)) (q (w 0x14a4295852d014a 0x9ec04f809d0a26 0x10ec086810109be 0x274295802700da) (w 0xbd406f833e8037 0x12a431388bf0686 0x6c2ec843b00fa 0x1b421b80e90202))))))))) (q (q (q (q (q (q (q (q (w 0x2742958027013e 0x1f4a00dc4df04f6 0xea455840238b8e 0x82c2f24027875a) (w 0x2d3c32040619266 0x2e64193406d88f6 0x331203ac5471862 0xef203ec5ad0bc2)) (q (w 0xa14053409d8b7e 0x29606e823e813f 0xb92053c6230251 0xe5c36a40cd874e) (w 0x43619d82328203 0x622087c40d0da5 0x4a62d3850b0486 0x137c39481a318e9))) (q (q (w 0x4e600d879e8263 0x81c4b7414d8f62 0x1fa401f87da82db 0x5fe0798a9882e7) (w 0x2b8a0c3c5c50f89 0x4a20dcc32f143a 0x137c0d681a30d86 0x4a62948c311552)) (q (w 0x3cc56284070815 0x71e2e187b8837f 0x76601f80210fb9 0x24da0f5ca5d100d) (w 0x147437541ed8afe 0x7c628e897a83df 0x196c33286e30ae1 0xe340028c928413)))) (q (q (q (w 0x87e26f824f14be 0x1872114c38314bd 0x2d52115c5df0966 0x29bc32389dd01ca) (w 0x1c44332847b0d62 0x76c09642338ba2 0x1a2c4f8804904d6 0x2374322864713ba)) (q (w 0x21c448889bf021a 0x394358894f109e 0x1c3c180830901de 0x55c09a87110e0e) (w 0x3bc119832f0ba2 0x12045034049826a 0x474233812281cb 0xe2c4e0839881df))) (q (q (w 0x43660084910916 0x4b62b381b709f9 0x43209ac3030d91 0x1abc0de88710432) (w 0x3cc12e835d0556 0x6de07982be82af 0x15c20dec3350505 0x76e35386af10e2)) (q (w 0x8665e9895314bd 0x89a119c32f06b1 0x106c59d4227912a 0x24dc2d0405380a6) (w 0x141c310423f841a 0xcac3224247883e 0x77e01b81de84bb 0x3042141c3c51075))))) (q (q (q (q (w 0xce45a384c70426 0x2dec0ac89e9137e 0x1c3c358884f10e2 0xcd44f187110e0e) (w 0xa162e5879e82b3 0xa6626f85291549 0xa9a155c5df0c39 0x1f8a15cc965165a)) (q (w 0x16fc3ed42bb88be 0x16ec40342bf8042 0x10c43a342d1857e 0x1fa401f8a3c85cb) (w 0xbbe25a89d685db 0xe1217ac7050f3d 0x2ac63c42fb895e 0xcf424c86d68603))) (q (q (w 0x12dc239432181d6 0xdc01a82ca8673 0xcf62df87dc8677 0xd9e22e84650eb9) (w 0x1f9a0ecc1d90fd5 0xafc3f442d585aa 0xdae1b587c0857f 0x16aa03ac0750c9d)) (q (w 0xe1626c80438086 0xdb427681ad1669 0xe0c1c688f10aba 0x142c284820703ae) (w 0x4c20c4c4df0312 0x65c1af41ad8a56 0x75e0b08074832f 0x9c612c8c4104e1)))) (q (q (q (w 0x5521ccc8550e81 0x174c15541558d9e 0xaae1a5886b0966 0x104c16385d30c39) (w 0x24dc1a185b7082e 0x14ac26f8cf1047e 0xb1e011879e847f 0xfac12343a18036)) (q (w 0x6040b184350556 0xd2c25980930bbe 0x1e409e83930b0e 0x137c03484c10792) (w 0xf7a03cc0050a56 0x1e4046413d877e 0x14ac26f8069027a 0x14c21e40798982))) (q (q (w 0xb5c0e78b3b02aa 0x10f2029c52b09be 0x1dc2cb41639536 0xc8c1ae86ad0dfa) (w 0x1e420b834f0d4a 0x17ac13b8247958e 0x7c27680a30a7e 0x1a42b089fd0032)) (q (w 0x130421a82f31576 0x14c00d8ce9000e 0x1e26f852b0742 0xd5c00b8983048d) (w 0x8ec29f85550bd6 0x33a416080071562 0x93c0ea838d078e 0x2aec21a81630a1a)))))) (q (q (q (q (q (w 0x137c03485610982 0x6c02983a10a56 0xbf460985fe800f 0x165c3808871032e) (w 0x1de03c834f00ee 0x14fc1ab80171306 0x1a42b08ab10476 0xe84029801b19d2)) (q (w 0x1da00bc4df0a56 0x13b4051853f04ee 0x5c4fe8019003e 0x33a42e985af07da) (w 0xaf41c683c7083e 0x1584286824f03aa 0x6c02983a100d2 0x14ac26f82f3000e))) (q (q (w 0x2434223849c802f 0x53c3b8407782f2 0x106403b87890faa 0xe4c07482b70ba6) (w 0x81c12a8b350aa6 0xdec54d8933030a 0x137c0348561002e 0x6c02983a10a56)) (q (w 0x88c5284007800e 0x1c11f80a30aaa 0x3b429584df0f8e 0x24ba003c01b0742) (w 0x1ec400387df0036 0x161c0d58a32800f 0x40c66f82610146 0x1fcc1338a7d0eea)))) (q (q (q (w 0x14c07f803f0fda 0xb642158855116a 0x1a42b0801b000e 0x1ec41d0852b09be) (w 0x5e07687c6800f 0x10c4211801b0742 0x75a003c7b1000e 0xe84003862d1736)) (q (w 0x6c0fa40078f62 0x2f92029c7b1000e 0xe843d840698786 0x1f9c21687ac80ef) (w 0x215401f87e680f3 0x3b403c414f8866 0x1e7c0298077029e 0x1e3d880070036))) (q (q (w 0x6e2f18443158d 0x16d4437841b02a9 0x326430982c500a7 0x14cc5c881cf05ae) (w 0xb1402982ca80ef 0x14e29981cf05ae 0x2f607080bd0ca1 0x2f43f28a7d0ee5)) (q (w 0x1e7c12b87c90e7e 0x1c7449284f91776 0x73c2158423084e 0x6141e385610646) (w 0x24cc43785b5163e 0x14cc03b805304a6 0x5c31b40bd85ae 0xff410e82b4802f))))) (q (q (q (q (w 0x18dc00b84dd053e 0x2d4c3bc4017886a 0x217c2e187e91012 0x173c14f821d0682) (w 0x5c31787d30982 0x16b42da80bd09d2 0x6141c6893310de 0xb5c029807704a6)) (q (w 0x53e29980071722 0x14cc5c8862f0045 0x5c0a781558f3e 0xe345c882d709d2) (w 0x21bc2da85ad030a 0x1dc02982531266 0x5e05e8533000e 0x8340d982eb1111))) (q (q (w 0x2c0848099121e 0x2eec0fc81ff006a 0x16d458f81cf002e 0x14c129893310de) (w 0xb5c299800700ee 0x9e400e8054802f 0x49c08281ff0016 0x1641b78103024a)) (q (w 0x21bc2da8b1f002e 0x6144998a830792 0x73c16b807704a6 0x9e200bc0530a66) (w 0x326c0ff801d0116 0xdbc0818125024e 0x194200ec1cf00b2 0x18dc07687430a32)))) (q (q (q (w 0x14c191805582aa 0xfec2998b9104ae 0x6cc1588087010a 0x9e448780991652) (w 0x13a40708917022e 0x52c02a407780a6 0x326c00a801303e6 0x5ac0b288970682)) (q (w 0x95c27480770212 0x7407083231722 0x106c1c183bb078a 0x14cc16b80530082) (w 0x1562e287d68027 0x29843e389810fa9 0x192c0a487d3174a 0x1de16b8a95011e))) (q (q (w 0x136c0c5864b0c6d 0x243c0d982a100ee 0x17400581090132 0x740098bbb03f2) (w 0x14c5c881cf05ae 0xeec1c680e10b66 0x14cc20d8383078a 0x67402c40138082)) (q (w 0x7cc163401d922e 0xd2c00e800b0132 0x16b40098bcf116a 0x20dc20e80410836) (w 0x5c457850b1762 0x1c16b81cf00a6 0x72c5d340138a66 0x7600381c6802f))))))) (q (q (q (q (q (q (w 0x192c18d88250015 0x29043da405385ba 0x4e00987b080b3 0x1ed202eca0d00d9) (w 0x743e08423005a 0x296a036c013000e 0xb8a036c06d000e 0xfc63d40778512)) (q (w 0x21e2e28398810b 0x1d8a045c30b0d11 0x10b40c340bd8b86 0xa1421387e88207) (w 0x1c219810581da 0x1d7a092c1030fa6 0x109c237875d007e 0x4c003812505a6))) (q (q (w 0x40c3e9862f00da 0x19ec331829c824b 0x24c1a98b8b01aa 0x262406f894d0132) (w 0x267410e84d3099e 0x7a44db82a1146e 0x144c13d81411296 0x2cc07f862f0f86)) (q (w 0x26621982d3084e 0x1bfc48b88871541 0x109c04c88f912ee 0x10cc169827b14ee) (w 0x172c3f440998282 0x49404c810481ab 0x1b42198013000e 0x1b621681030fa6)))) (q (q (q (w 0x8c04cc0ed01a9 0x3bc08640d58f3e 0x3be0038a7a81bf 0x46406a4103880a) (w 0x35600382890206 0x41601f802d0731 0x3541cc85cb05c9 0x172c17640d5800e)) (q (w 0x356003810301aa 0x29ec0168a4f0f95 0x21540828c7a824b 0x49421a8a7b0232) (w 0x1b400980070206 0x1b600389748027 0x1f0c59085c302f5 0x1fd4036879f05a6))) (q (q (w 0x14bc2c580070f6e 0x171436f406d8026 0x4162e687c48207 0x18cc3e1879f085a) (w 0x296c009852f00da 0x1b6003806d085a 0x3b2092c57504dd 0x914016843105ba)) (q (w 0x14bc58d8007080a 0x16400e87c10026 0x41200ec0070f72 0x1f0c3cf80598846) (w 0x3b600e80130a5e 0x1f0c3cf80070131 0x4c55382d90a5e 0xa144034099803a))))) (q (q (q (q (w 0x14bc3e18099000e 0x171c00e801301da 0x14bc00e87c30f3e 0x1bfc48b40998026) (w 0x36c53c80711542 0x18b43e940ed84f6 0x49e0098099020b 0x492043c431010d)) (q (w 0x3b459e8a790336 0x1b42608007086a 0xb4c13d80990c5a 0x21a076c013003a) (w 0x20a043c1270232 0x27341918a9901c2 0x21c07680bd08ca 0x124c09380d50f3e))) (q (q (w 0x1b400380ef080a 0x31c3ae401d803a 0x20740038a5680db 0x264314801d0b16) (w 0x641d140078026 0x22dc0988729160e 0xa92009c52b09be 0x102a00ec27f0196)) (q (w 0x25a463940878916 0x316a04cc0db1912 0x72c00b819904da 0x36c0cd8c8900fa) (w 0x5e16e85330132 0x46414480330fa5 0x2ea4135407d8b8e 0x1a2411a868b021a)))) (q (q (q (w 0xcac33286e30c8a 0x198c3578359064a 0x47431f81e1000e 0xa1a04cc00701e6) (w 0x55a05ec119080a 0x31e08686890656 0x322415085b518e5 0x1d9a06ac2dd01b6)) (q (w 0xc0c05e80d5018e 0x2e0404c82fd061a 0x47433286e305ba 0x1d9a04cc00701e6) (w 0x1df43998147002e 0x18fc13182150fbe 0x21404c830b151a 0x198c33386c10d5e))) (q (q (w 0x101408e865d0cb6 0xb745c0800701e6 0xb745c087ce802f 0x40a840998f3e) (w 0x21c42f4810d08c2 0x3c416882b106a 0x1a9c35486af036e 0x98c2a1835f0d96)) (q (w 0x78427a830b0132 0x4d2000c00701e6 0x3dc027400f864a 0x48460481fb0056) (w 0x31c371894f0cca 0x30e2015c0f3001e 0x3024015832b0cde 0x253c332812103f6)))))) (q (q (q (q (q (w 0x3cc00780c70dc6 0x13d400381e10002 0xb745c080170f9e 0x1e7c64387d30f3e) (w 0x63ea853300fa 0x14cc26f82db0359 0xae1348874802f 0x64a027c5c50629)) (q (w 0x14cc497803f18fe 0xc5402787d305c2 0x1f4059890480fb 0x241a03ec31507e6) (w 0x1f421583f30026 0xbc44a0407d862a 0x24ba04cc4af01d2 0x4ca03ec31500fa))) (q (q (w 0x1c1548043099e 0x10e55d852b09be 0x1f9c059c0850fb1 0x35642d873e817b) (w 0x8ea028c18100a1 0x121454740e98f42 0x1d2a076c0070552 0x154c1d240ef8856)) (q (w 0x22d416f8ce91866 0x1f4c00285d90c46 0x137c295843101da 0x1f6a076c04f00fa) (w 0x201c3f4803f005a 0x13c03e842b01da 0x9f400d839281db 0x23e443f820d14ce)))) (q (q (q (w 0x22d42bf82e316b6 0x2ae444a85d90c46 0x1d1c3a784df0a56 0x1f400382a901da) (w 0x180200dc04f01aa 0x11ac1f38ac70526 0x124c45640ed8bb6 0xcbc2e782670e36)) (q (w 0x35400d87d5000e 0x1f43c485610e7e 0x24411280a281ef 0x24612b897d011a) (w 0x1c6c249842b0fd9 0x297c01b80050122 0x200c26f852b122a 0xefc07b88150f2a))) (q (q (w 0x15842b983c90786 0xcbc027807d0552 0x35400d87d5000e 0x5ca01bc38d0e7e) (w 0x28e403842b0862 0x35402780371572 0x13c05140378e7e 0x10ac39f40a38e7e)) (q (w 0x144264872e81ef 0x1c941ce87730d62 0x154c0b48ab10da2 0x13c3e987d701fe) (w 0x1cfc00d87d5065e 0x8a406a8ab90ac2 0xdc03e84df0a56 0x10c401380070552))))) (q (q (q (q (w 0xdc39f80f70726 0x35c3e940378146 0x3dc01b804f00a3 0x24443b871a806f) (w 0x151c127813d007a 0x1f4c07f836d1562 0x8a410c80050862 0x13c03e84c10552)) (q (w 0x1c00d87d5065e 0xdc1c783910e7e 0x2ae42b0852b09be 0x1cfc21580d50146) (w 0xde31184ac8037 0x2df2048c5c90035 0x3f43e940a38b92 0x28c027843101ab))) (q (q (w 0x2443a040a38036 0xb45d640918146 0x173c051874f0122 0x6c271804f00fa) (w 0x118441581be8037 0x150c4e483d30d4e 0x2b0c00780c70616 0x2e8a03ec04701e6)) (q (w 0x47400181e303ce 0x19f441586fd10a2 0x1b74358894f0cca 0x13403e86e30db2) (w 0x99c079804b008e 0xc2c37180c6809b 0x13409083f90cca 0xc340dc404d801e)))) (q (q (q (w 0x2460e2864c80fb 0x1d7a051c4931085 0xe04287407d80fa 0x35e64687d8818f) (w 0x324a07eca870ee1 0x3fe26f818919c6 0x2eda086cb770f8d 0x274411c855913c2)) (q (w 0x20b42f68871092e 0x1a9c35586af0e36 0x2ae44e7835d0ac2 0x1f143e4832f04ce) (w 0x1c00d87890f9e 0xd7412f83d6824b 0x213c35783370c1e 0x49e197865b0cc6))) (q (q (w 0x2b12099c0eb0241 0x253c47382b31982 0xcbc57187250e42 0x4d6003801b01e6) (w 0x4d403e405580aa 0x1f542b0805480fb 0x10a02ac4df16de 0x137c00382a9070a)) (q (w 0x1f4c02a86330a56 0x239431982dd00ea 0x6c08c84350f3e 0x14ac26f80e88087) (w 0x7b4030821e80ab 0x1540d48291158e 0x2407f838f07e2 0x14ac26f82dd090a)))))))) (q (q (q (q (q (w 0x180a03ac0070552 0x244c2a98477052e 0x16042ed839281d3 0x327a09ac8470bfe) (w 0xa5c09a84690bde 0xdb411d8ab10522 0x1403a8b5b01d2 0x1c15484850012)) (q (w 0x1616e852b09be 0x174c00280d90311 0x1e7c00382a905ba 0x6c08c84350a56) (w 0xa5441f807c800b 0x5dc03083f1158e 0xe3c01380550012 0xf0c01e8561030a))) (q (q (w 0x62407f80690082 0x1f543e98017043e 0x18bc26d84d1099a 0x10c0028abb0c56) (w 0x46400382a9086a 0x16295879f0036 0x1600284270f91 0x26002842701ad)) (q (w 0x5e01f81030fa5 0x14013c5c90fd2 0x1649587c50012 0x2651a85d31591) (w 0x14cc00581d1018d 0x196c2448a2c807b 0x11401a812314aa 0x10e0e8838103fe)))) (q (q (q (w 0x11624584591531 0x1a9c32d8c350239 0x1c211810c80ab 0x1f543e280050036) (w 0x1863cf82dd1702 0x232a034c1610059 0x2ddc3e987d5044e 0x1f1421187c700d2)) (q (w 0x18400d8005000e 0x15d445340618f9e 0x137c55c8299023e 0x14bc590862d14f6) (w 0x143cf803f0f9e 0x1860308c7b00c2 0x13d42e2804d0f15 0x6c079800500c2))) (q (q (w 0x1343c44069800e 0x18427a806907e6 0x1c00d80f3000a 0x1c00d800516ee) (w 0x22dc1468000809b 0x1e7c00d804d0a66 0x1842f3858b0982 0x2bc4dc404d800a)) (q (w 0x197a034c5590472 0x29ea026c04d0b8a 0x2641c940758a56 0x15fc47c820d14ce) (w 0x2d6c09287d5112a 0x1e7c53d84df1572 0x1842c580050982 0xfcc3e9803f00ea))))) (q (q (q (q (w 0x22c409f4075809a 0x4c321407d8152 0x1f1c1f9879f00ea 0x4e02687d3007e) (w 0x23e443f8a6711ed 0x1dc40168caf112a 0x1e7c08c85d9086a 0x2b3c3ea84050982)) (q (w 0x4c32f80050002 0x1f5431180070036 0x197c048804d0fa6 0x1400d80070026) (w 0x123403484548003 0x99c093871b092e 0x116c55c8561065e 0x5c432f8a7b0f12))) (q (q (w 0x184000801b000e 0x640984013800a 0x11e2016cb2f0e52 0x66c021855b071a) (w 0x16d44b2860100fa 0x20945e5803d0b5a 0xcbc18d864b00a6 0x46400384350eb6)) (q (w 0x114c2c584c10036 0x197c22f80610c0a 0xfdc0168001000a 0x1e7c009853305ba) (w 0x20942b0803c805b 0x1d6c016831b0c96 0xfdc32f845f086a 0x14260801b0232)))) (q (q (q (w 0x1e7c00982dd0002 0x1400d800702e2 0x101425f400780c2 0x15fc55c8a7b0dea) (w 0x1764256887f195e 0x1f4c00387d50c46 0x162c026800108a6 0x1e7c00284c100c2)) (q (w 0x176431184408003 0xcc2e6865e800b 0x400d81190512 0x1e7a000c0010046) (w 0xe5c2b2400785ba 0x972009c5950b36 0x26b43cf401b864a 0xce24c8158805b))) (w 0x30c201ec0db0f3d 0x186a021c5471516 0x1e7a026c57915ea 0x538106))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,25389360799403214108672004),(2,9408979025201760682172),(3,136901614182452),(4,1139547609218064541),(7,68723436609558),(9,61146779985817827149733313980473409580),(11,125358553358421),(13,213859239911468),(14,959370086870974611),(16,139102516093015),(17,2064437),(19,125358688600149),(20,28412966742127634680979463),(21,4169401061504629309457),(22,846777896961876020),(24,53175408071654344298181965372488622102),(25,207266465456159),(27,1148557009912316124),(28,3800452665380647936007),(30,117108525670452),(31,16979255381),(33,76473450461726245939486926),(34,436899197472710678),(36,38387859353258005260115993),(38,77380661420846272885686447),(39,16711131160),(40,14362312789),(41,1121500773102043188),(42,15200535985588822810646),(44,16711868469),(45,1148538315798208669),(46,983027764680769056538171252761),(51,131955623403632),(53,1020100979935327172497670217757),(54,7822234720708013490204),(55,968375087236694163),(56,828762948898046100),(59,833265997897203765),(60,1121513961402581045),(63,1121499673590669476),(64,2287643984011888607240),(66,712789),(67,1540284404982276118),(69,1842040971165384750),(75,3468235600881009205267),(77,8449568153646822473861),(78,16643711061),(79,968376734893375635),(80,138554572218480),(81,4685909891716514758676),(82,8560320691626237665413),(83,9408979025199143248053),(88,15100477464),(89,123159530176599),(91,14906410425564174598173),(93,129359232068292832569778205),(94,123159665344608),(95,1612464595439247407),(96,15054128493344745832477),(98,139104865656919),(100,14093884491596093415511),(102,628946386297930151885222052014),(103,76473708756679523212951740),(104,1031424932129742981),(105,1842001386330562566),(106,14228095063),(111,7140101464690489066198191392890900),(113,1787946096174227460),(114,9335020892328060952733),(118,626468995025186888999564124325),(119,1121528263039909912),(122,544992736026787920),(123,16711868440),(125,12618036868861837647879),(126,170434905956377),(128,37480131907821365780660252),(130,141303956250748),(135,1544782504635187231),(148,596759038729724023150413791413),(149,5172640921854877449831331848855574),(150,13208377720715449065513),(151,96718234938697844852711453),(153,1261038134314082312),(155,1085494519158989007),(156,127008962437172),(157,2064505),(161,391847256133074969),(166,127008961380404),(169,175924880678941),(174,572004985458843673),(182,138551150108828),(185,1139536064413335652),(186,1720444884026613847),(191,3579091739247999639577),(193,828762948898177174),(195,1736829),(200,1387137825308483604),(211,7342659925882862485639),(219,1445703312832929799),(222,69825498677279),(236,1139537163924217958),(237,176480139878479),(239,1035927981531652233),(242,9408884439714182652111),(245,138553767657596),(247,572019281995685929),(248,111225861386506744732450857),(249,828761849185280148),(253,153933305790469),(257,1585329197751574557),(258,38083487868852574695555102),(260,154489907322959),(264,1441321209106374676),(267,13577312605488242360365),(277,1153061707037786271),(278,37480131907821365579317276),(281,175930383761463),(288,15053106167432971141196),(290,1139528367697477686),(292,37480722248663321169739820),(296,31435871731111196889522201),(300,175930383654953),(301,69219231389185426411004063),(306,7895918115861831000198),(312,1819630179841384489),(321,15436669071),(325,130870057134768111030018056),(332,1085494519158710445),(348,70126147105804338180038820),(349,9298113844446847803421),(351,1139536064412590180),(360,125352446558295),(362,1139533865389334624),(371,2324487928715115945988),(375,140202699579596),(378,9408969982263881269300),(379,136353669947512),(380,77078356174462170967818414),(381,9445881515601102069975),(383,14905541230838709461045),(384,1967628966458616865710637108477956),(391,37478951172067865758367772),(392,103915996954781),(394,16710795288),(400,572010482681241625),(403,1139543212379906212),(412,7933045821429597528223),(413,855785096552194183),(414,126458065264742),(415,9335083925129450070164),(416,105015642783903),(417,140200551833772),(418,2515249074903823188994761794166790),(419,1148557009375502524),(424,31433842382078812268707848),(426,126457864577158),(429,4685981958109129048112),(435,954848891298914397),(437,138552693669942),(442,77078171666487937311948990),(443,108210888628098510292172878),(444,4685981958111477760031),(446,8191322758109539254407),(447,34155991511547983381561352),(451,66528037273641),(452,72846304058987637320040653),(453,224306412503116),(460,136903425425432),(471,6789226077373397647508),(489,4612194984565083177001),(496,131956429430928),(497,9187564042126802657476),(503,572019281995628575),(506,11843246591219194896409),(507,16711852118),(516,38387564232378824537129022),(519,29319845718411576177057817),(520,423386198426705951),(522,7563570437072225681452),(535,34156213174255428674388009),(549,1017933926738911410),(550,108313439338637),(566,3579082725447514112020),(569,8191322758108935544991),(573,1261030437598470149),(577,9445872513899338244253),(579,1148557009375387855),(591,96718677660555613881892895),(593,1148557009375371469),(597,224857711657009),(598,1153061709319749852),(600,1148557009375445212),(607,1008928926440464542),(628,12819341489),(639,1612398074985766950),(650,38387564200851427920691238),(651,126459139006569),(658,16644735101),(679,1261037035473543173),(680,4685936918815998140441),(706,77380661434356521609183406),(758,3449113),(761,257509664014224383754369138696),(789,1148554809748234424),(799,270242367599198228),(800,218254266122244),(801,1867861),(803,222652312633348),(804,3514711),(811,77380661434350473959612575),(815,16710811732),(817,3514649),(818,3547417),(821,3547423),(825,3350823),(833,217707194990636),(836,224854020571180),(838,2271751207637107473949635981131780),(839,2213847999418284015624),(842,1153061709319880894),(846,9445872508950931685533),(856,3547457),(859,3318087),(861,222657145061452),(862,217709342736460),(863,125352446599209),(864,227054990057503),(866,9445881522747390484639),(868,34088887443478),(880,1153061709319733421),(882,3383655),(884,1022421581367271574),(894,3481969),(905,9408668240540568223894),(906,66527433310268),(908,3468379728163981434902),(909,572017632124321840),(915,77078356138423477673042079),(922,69824827326495),(925,9445872513898264248477),(940,9408979025202968649887),(948,9150287705672744869909),(969,3468379729265103708185),(993,1153058409375260853),(1038,1157562001888608368),(1039,32989040074774),(1043,3468379737509561810964),(1045,3383639),(1046,3383607),(1047,1265545583842869270),(1048,154485544902678),(1049,279253415144636436),(1052,1261055728110739476),(1060,1396163717401862175),(1063,3383679),(1065,1148557009912430812),(1067,10268639316),(1068,8053751832),(1073,1148557009912299708),(1078,9408668240540568117398),(1080,3514721),(1081,436900847075950640),(1085,1153061709319864508),(1090,2629943),(1093,9445872508951536099516),(1100,226505905651792),(1101,3320765255823988736044),(1102,391843406231576596),(1103,959370087072440467),(1109,3416373),(1110,10268639318),(1114,1148557009912398008),(1118,139103053660317),(1119,9445872513899069612189),(1123,4169428084752130891798),(1124,20871364668),(1125,1867901),(1127,117110136283270),(1128,86867257270295),(1130,1720444884228038750),(1131,21476286524),(1132,9187433413538822389784),(1133,1121498015665127448),(1136,572013781551865897),(1139,3449175),(1142,227055460081734),(1143,1153061709319880926),(1146,8560320698775009263749),(1147,1139532216055480524),(1148,139100905971886),(1149,1126024165952250003),(1152,828762948898160788),(1156,959367336615452819),(1164,66497856833787026402869393),(1166,139100905914525),(1167,7010591510958058078358),(1168,131956831363177),(1170,118209782145156),(1171,436900847075967036),(1172,16711852056),(1173,16711852128),(1176,16710893652),(1182,126451958226985),(1183,16913170553),(1184,1148557009912316094),(1185,131956831232041),(1187,1860056471602651158),(1188,15302557817),(1189,846777897297813668),(1191,3547447),(1195,8449437548707872874653),(1196,8560320698774942154901),(1197,1121496924677243028),(1198,34156213156237184156172336),(1199,34156139369260889183748144),(1200,1157565308677881968),(1201,8053850196),(1202,1022420481855627428),(1203,11843318661460032880688),(1204,1022418282630906004),(1211,828762948898250902),(1212,76473819184913246393303190),(1220,954848893111279751),(1221,1121500773102297223),(1223,9445881516150320775340),(1224,16912711741),(1225,131949516365865),(1227,1130533264211607716),(1232,131956697145449),(1233,16913301625),(1234,12215107647),(1237,9445872506201682968733),(1240,9445872497403912134830),(1241,1153061709319749822),(1246,423386195406520339),(1248,1837530776884428881),(1250,1585320401323122719),(1251,9408654724793481027741),(1252,175929444237353),(1253,968373436358566035),(1254,572010485298987070),(1257,9445881522749269713084),(1261,139103053717710),(1262,1823973793681547270),(1266,138553767657556),(1267,136354743689336),(1270,1148557009375445182),(1276,990910129817288852),(1279,175930249535519),(1280,1867897),(1283,8117535783463230546077),(1284,7932955736241568268447),(1285,1396146123605008409),(1288,1148557009375428796),(1290,222105241526313),(1292,1148557009375109293),(1293,9408979020803646873781),(1295,136353669906533),(1296,999917329072046230),(1297,69825297104956),(1300,3800308532600855928854),(1301,1867991),(1303,15827729787694709129230),(1306,1139527816062607517),(1308,9445872508951535780027),(1314,9445881516149313994911),(1317,76473745600599484609200182),(1318,122609975935006),(1319,2064485),(1321,1585335794821480477),(1330,77380661434356521609445582),(1333,125358553669732),(1334,77078356174462170833584300),(1337,62870636662092569238446220),(1338,9445881521099398045855),(1340,7859141737249454276765),(1341,1867862),(1347,170427993546777),(1349,1031444175731146949),(1355,9445872513900143747292),(1356,436900847076171798),(1358,14093884491596093440062),(1361,9335178527112722612397),(1362,8892375604550803300525),(1365,227055460081686),(1366,1139547611097505976),(1367,1148554810352246968),(1369,824246153117843588),(1371,1139540463332327612),(1374,8265136760400524206236),(1375,77380661294714143680905388),(1377,563003285842878486),(1379,1126026915805282482),(1380,1153060607123431581),(1381,175925551824927),(1387,9445881516149314142367),(1388,9335178530960543547549),(1390,1148557009375060127),(1392,111225344864159680141066285),(1393,210015244632119),(1394,1080994217999245484),(1397,8523395679382683246727),(1398,9335137996365948010660),(1407,1396185709312139289),(1408,1135039063399170237),(1409,13577312605488242360361),(1410,170434436251703),(1420,1148557009375502556),(1421,1139547611097530552),(1426,1148550411634647206),(1438,9187437916045448609949),(1442,1860034479021023257),(1443,193520556818509),(1447,1261055727171215367),(1449,69824827088921),(1450,544992731194376212),(1451,2140043011473245519876),(1454,1116994424628510761),(1457,1139548160517701693),(1458,7464798320405253631385951831597073),(1460,1148554810352271544),(1464,131957302001805),(1465,12618144956902162227225),(1467,572010484828921881),(1471,1139547610493157502),(1473,9335174030110769184956),(1486,9445872508950931742893),(1487,139103322218702),(1493,1148557009912447198),(1503,954848886466486293),(1507,103915929854108),(1509,8560329705974398263431),(1512,8117526774614708363397),(1517,37783101318059662709833774),(1518,1860034478551121945),(1524,4686017987458655248425),(1528,1860056472676524094),(1530,391847256468676633),(1531,210015244632123),(1533,14942047361034562379782),(1538,13429788191944442781740),(1542,222109872152620),(1543,1860056472676524126),(1547,116561924366473),(1550,123625283092460842499850244),(1553,1783457341564633129),(1562,1441203012210237461),(1567,140200551743647),(1569,1031427681043259561),(1570,140202699489439),(1580,1544804498760589406),(1583,6382978816356022435886),(1586,8892375605650314879142),(1597,2064469),(1598,9408979020801432281245),(1602,138550679609398),(1605,138553498271829),(1610,391847256132886548),(1617,6752310067929776644246),(1628,4169459613798484394001),(1633,1153061709319626942),(1643,77380144848956864553672879),(1650,77380587633869427754893521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5a030c27f0f3d 0xd2c11540698c52 0x1f618b879e80eb 0x1e7a041c19b0f3d) (w 0xa843cf40918546 0x2be169879e8133 0x1e7a063c2a50f3d 0x30c3cf40d7854e)) (q (w 0x32e065879e8187 0x1e7a06cc0dd0f3d 0x6843cf40db8536 0x3a6167879e81bb) (w 0xc7a07fc27b0f3d 0x9f43cf41038512 0x47e189879e821b 0x1e7a092c1a30f3d))) (q (q (w 0xa240d741278352 0x4d614b879e8263 0x1e7a09ec31b0f3d 0x252c3cf413f8632) (w 0x1fe03f879e828f 0x1e7a0a4c3af0f3d 0x256c3cf414b8622 0x5463e1879e829f)) (q (w 0x1e7a0aac1f30f3d 0x25dc3cf415791f2 0x5864b2879e82b3 0x1e7a0b1c9690f3d) (w 0x286c3cf41699396 0x5c650c879e82d7 0x1e7a0bcca070f3d 0x233c3cf417b94f2)))) (q (q (q (w 0x61645f879e8303 0x1e7a0c4c98b0f3d 0x24043cf418b92ae 0x65e59e879e8327) (w 0x1e7a0cccb9d0f3d 0x2f443cf419b9592 0x346068879e833b 0x1e7a0d0c289178d)) (q (w 0x1c9c3cf41a392f2 0x6ae4e3879e8353 0x1e7a0d6cc430f3d 0x195c3cf41af946a) (w 0x296052879e8367 0x1e7a053c0a70f3d 0x1c43cf41b9913e 0x6fe552879e80e3))) (q (q (w 0x1e7a0e2c33f0f3d 0x4a43cf409b8136 0x60e0c1879e8253 0x1e7a072c0e50f3d) (w 0x743cf41c78572 0x1b6036879e803b 0x1e7a0e8c2990f3d 0x243cf40ed81da)) (q (w 0x1f8400087dc8013 0x75e1338a2883ab 0x7560ea803f0fd5 0x78e2f0810d0b71) (w 0x79e0a589190355 0x13ba0f4c8851415 0xc0c04541ed82c6 0x20ac2f6805c8117))))) (q (q (q (q (w 0x303202ec6a70d56 0x1af402e835902a6 0x118c22c84930d76 0x19044ee89bc80bb) (w 0xca46068683169e 0xd640a9825908f6 0x124c02e81db0412 0x2ae05589bc80bb)) (q (w 0x76e2ef84af0c31 0x29ea0f9c03f0fa5 0xc1c36441f58272 0x1a5427485a483ff) (w 0x8562dd87fc8413 0x1040d3421985aa 0x17dc66b81568083 0x12441b988ec834f))) (q (q (w 0x12c0ca837e843b 0x1c8c0ba822c843f 0x2a6436c8649168e 0x124c2b18aab0816) (w 0x2bc0534175918e 0x88e09380c6814f 0x8ca076c0ed064d 0x2af401b422587ea)) (q (w 0x431182fb14ca 0x16140d085fe844f 0x2f2c3c441a18bb2 0x153c32382708453) (w 0x4540e98ca2845b 0x6b60d6878883a7 0x8d61b382bb0ed5 0x8e605c804b0d1d)))) (q (q (q (w 0x4d65c181351559 0x40a112c3610449 0x82c00283930906 0x330c4a0822b040e) (w 0x188c2ec800105f2 0x2c0848264800b 0x1e22081c18900a6 0x4943c442018402)) (q (w 0x30c0308090824b 0x1f6424a87728187 0x7f60fe87888417 0x212407c8a2f0d35) (w 0x2fc438340f9892a 0x7d620281f48477 0x274a11fc5bf0f89 0x158457042478bb2))) (q (q (w 0x122424786211136 0xf4443886fd098a 0x3d4387870d079e 0x16fc3df424f8ba2) (w 0x9564cb860084a7 0x752036c18100d9 0xe341c441d583b2 0x4b628e812c83b3)) (q (w 0xdd20d9c6270365 0xf5401542578002 0x79e0be81e68057 0x69a104c6250411) (w 0x14ec3c441a78bf2 0x97e139878884bb 0x1e22130c2750f11 0x14e43c440838106)))))) (q (q (q (q (q (w 0x99629b878884c7 0x1e22134c52d0f11 0xb5c3c4426b8a62 0x9b6136878884df) (w 0x1e2202bc0570f11 0x3a43c440dd81ba 0x7260e4878881d3 0x1e220e5c1cb0f11)) (q (w 0x67c3c441cf839e 0x6960d28788833f 0x1e220e6c1cd0f11 0x7e43c44007800e) (w 0x7de0fb878883f3 0x6c20eec1e103b9 0x78409841b183c2 0x17e0f0805e8263))) (q (q (w 0x5d203bc1e100ed 0x115c4e2417583e6 0x99409284ee83c3 0x97c02b809284e3) (w 0x15fc12b409380c6 0x9b45394273869a 0x9de468873e84eb 0x23d213cc0210f89)) (q (w 0x69613484df034a 0x832059c4310165 0xd0c14082cb0392 0x9745b4427b8e26) (w 0x64e092819284fb 0x2cc3fd84050431 0x86612e8b1a8167 0x9fe16284e903f1)))) (q (q (q (w 0xa0602581950be5 0xa161338c0d06b5 0x22ac33186a90459 0x191c14281910d22) (w 0x646133851d0502 0x17ec0ab839f0099 0x1362ec854d048e 0x8b613581cb18c9)) (q (w 0x4c2123c88b15d9 0x4942794025804a 0x2a2c2a4813184ca 0x19412f822e84d7) (w 0x67c2764065833e 0x20c0a3422f8aaa 0xa1606e80908503 0x3a40e681150305))) (q (q (w 0x3a409f8280822b 0x2ce05987e6827f 0x127c140c4ab0715 0x226c1db84fa850f) (w 0x15842c982170736 0xc8c192832b0c42 0x19210bc43f0912 0x7240ab40658aaa)) (q (w 0xd0c49282c5005a 0x3fc074813f0e26 0x6162ec8184805b 0x7de16184e903ed) (w 0xe4a059c0b30e89 0x121c312804d03b6 0x76e12681dc809b 0x1bb45818c050b29))))) (q (q (q (q (w 0xc8c00d86210ac2 0x6e133835d02a6 0xc3a0f1c1e30419 0x15842ca821b017e) (w 0xd7419182e90c42 0x2fe13385271392 0xc8c1748331049d 0x174438886b106ba)) (q (w 0x1f603e82228437 0x112a0b0c16112b1 0x189c0c2410d821a 0x86c0a28b54830b) (w 0x1c44358835d05ce 0x99c56541458ba2 0xee01d81da8437 0xd1c026857902ad))) (q (q (w 0x76e212823e809b 0xe4a088c11106f9 0x16c56c83a70b06 0x39401e813d03ce) (w 0x3d2072c4810bb2 0x1c1c37284c7042e 0x1c3437e870f10e2 0xf3c1bb41e78ba2)) (q (w 0x1d6c05b86b703ce 0xcac310856101ca 0x1c1c37284050646 0x21c42ec8b650e5a) (w 0x2a1c3b8823f0e1e 0x253c38686fd0f9e 0x2de2e887110d62 0x188461f8aa31401)))) (q (q (q (w 0x33c29f85930ac2 0x17642e780f508a6 0x1f3c2e8870d0dfa 0x163c27d40e58ee2) (w 0x38420f837101ca 0x1c541ae82fd055e 0x1f3439f8a87016e 0x170411f83e50f9e)) (q (w 0x1ac42e7863b0f62 0x1c1c3728711129e 0x39649081db0ba2 0x3945268a870e7d) (w 0x1c444a787b10c0a 0x1f2449081db0ba2 0xf0c5828a2081cb 0x8fc53288ef016e))) (q (q (w 0x1ec45438a4d0f9a 0x24842e88711129e 0x1cfc2e0813b0c0a 0x2de3e481db01ca) (w 0x3964ff81e1050d 0x2dc016c5c10059 0x2afc0c0815481eb 0x170407f80e9022a)) (q (w 0x173c07a863b047e 0x3943e940f5816e 0x131c5a383cf149a 0x3d401680a10912) (w 0x21c438886b10c0a 0x248405b85d10e1e 0x2dc01682148143 0x23dc258402d8142))))))) (q (q (q (q (q (q (w 0x8fc050c4a3090e 0x2de2dd802d0fa6 0x249407f80e90509 0x8fc210802c81cb) (w 0x8fc212873e81eb 0x253c07e87b08303 0x3f60c085d10e22 0x27c00e80830419)) (q (w 0x57c046409f8196 0x2d9439640938126 0x1c3437e870f10e2 0x24c3e787c90ba2) (w 0xe4c1ef822108a2 0xd9400f801915ca 0x27c00581a5033a 0x9cc5758157019e))) (q (q (w 0x3d41f285cf01fa 0x8fc4ed85d90b82 0x97c04440198276 0x2c1f0805700c6) (w 0x5bc61f810b0796 0x107c2be811102ca 0x15f412b80fd06f6 0x8fc1f280f50032)) (q (w 0x2c06c80e48033 0x3a408a806f0306 0x8a4005401f839e 0x2a2c2ef8ac700c2) (w 0x49426f81e509de 0x6428989a1034a 0x3d42e0801f0842 0x78a00cc23f07ca)))) (q (q (q (w 0x2c9426f81d10396 0xf9405b85c11346 0x108411f80190142 0x1bf400d4019847e) (w 0x1c343ad84e30d62 0x17440d78a7b0e22 0x264c3e7842516ba 0x1ec43e985d90142)) (q (w 0x6411f84050b9e 0x514102401b8b82 0x2fc174847b02a6 0x1b9437e835d025a) (w 0x1c1c38686b10cca 0x17441c382670e22 0x7d44c987cf0f9a 0x1f4c39f85d902d6))) (q (q (w 0x181400d82a9084a 0x16ec2e08019047e 0x6611f84210f92 0x1c5200dca8b13f1) (w 0x27e44d083a716c6 0x20c408e80a90036 0x128c2ec80eb065a 0x12d4257839308fa)) (q (w 0xb202bc23f0032 0x64253823f003e 0x24f40ec86be803f 0x1ec402b813a805b) (w 0xb6016899280af 0x6042e0801f00ad 0x7e00c8605149a 0x128c2e0826b1345))))) (q (q (q (q (w 0x12d42578393003e 0x1f3a00fc23f0032 0x1f4c35e84a3079e 0x294c23d845901c6) (w 0x5e4054875b16aa 0x131426384530036 0x1c44387866510e2 0xe4c1ca84890ba2)) (q (w 0x29ec5458605149a 0x6042e08405003e 0x6425a823f095e 0xe4c11f801f005a) (w 0x1f2400c84b5095e 0x1cda00cc019094e 0x2adc576401b8226 0x144c28b87d30a8e))) (q (q (w 0x6e083801a803f 0xbba016c82f0239 0x1f4202bc4b10946 0x3ac40f405980b2) (w 0x1be13484ec80c7 0x247a044c2630bad 0x12dc12d40938682 0x2bb401284ea813f)) (q (w 0x14d42a38a970b5a 0xc7403240258c5a 0x28638f88d480cb 0xb2c11781c90125) (w 0x69400540b78dd2 0x20ca05fc3e515d6 0x276c02b40cf81d6 0xec1664057890e)))) (q (q (q (w 0xee14184730b6e 0x172c12440e382ee 0x3d61a080b681cb 0x30fa071c11301c5) (w 0x33460b40fd8aaa 0x152c0cf820109e6 0x802066c20704c2 0x1ba083c1f903be)) (q (w 0xf3c44c406f89be 0x259c1af410b843a 0x4b663e8a108223 0x4b20a2c32916ad) (w 0x4460e412d8902 0x1b6414781230182 0x316460788ab0cb6 0x39c05a83070142))) (q (q (w 0x1f343e784930e32 0x1f1c3ad873f0002 0x1f243ea87d100b2 0x22b401f88568023) (w 0x276a008c0110046 0x2861a581a11986 0xc8c4a084890f25 0x2d605a80f31066)) (q (w 0x122424a86c50ee1 0x1c64050827681cf 0x1f1405a87b101ce 0x188c000873f0eb6) (w 0x1643e3803f0022 0x1f1c01f88570fa2 0x4601187c900b2 0x8e201fc0590f8d)))))) (q (q (q (q (q (w 0x7cc42c40a1832a 0x21cc0788144816b 0x87c3234123924e 0x26f4078819105fe) (w 0x28e249851d0146 0x1e20a2c8ad0e85 0x1e626087d100b2 0x1f440f9842d0f89)) (q (w 0x4600885c700f2 0x1f3203cc0850fbd 0x38407a41538002 0x1945a981750ee2) (w 0x158c0a08cb90e5a 0x1962a887b10926 0x1dc405b80e102e9 0x1942048323066a))) (q (q (w 0x1ec424985630282 0x172c3e582630aa2 0x1f242a887b104de 0x24744d8406582a6) (w 0x339404740b784da 0x5f405b807316e2 0x1dc43968323000a 0x1224031802b0d92)) (q (w 0x214c079873b05fa 0x17643118863006e 0x19424087d50f62 0x1643e887c70022) (w 0x59c13a872c800b 0x9ec672802b097e 0x39c17e8b710ab6 0x214c370873b0112)))) (q (q (q (w 0x17643118863006e 0x1204002826f0faa 0x4402c87c700ca 0x163e987c90fa2) (w 0x16400280b50f8d 0x7c418280e4800b 0xf4419983291392 0x257438d86a70df6)) (q (w 0x99c2b18493128e 0x20ac043402b8a3a 0x21cc08886a70202 0xbf4244853f1392) (w 0x1f54431803710a6 0x231c015826703e6 0x54c28e84810282 0x270439280c88057))) (q (q (w 0x28c08d80d30516 0x124c2b1895d01e2 0x10ba01bc2670a3a 0x1a5417e853f0ac2) (w 0x188c43188530696 0x99c3ea82770f62 0x147401580f3006e 0x1f1c008848102a6)) (q (w 0x46400287d100b2 0x1f1c05a87c90fa6 0x3543e3400580b2 0x1f3c00280590023) (w 0x1f42002c7d1085a 0x143e2402b885a 0x1602c87c703e6 0x1201bc0850fc9))))) (q (q (q (q (w 0x9bc2eb40058b8e 0x19245b987c880cb 0x1ce01f8aff0d36 0xcb44f68c450ef5) (w 0x1204508408f8646 0x2fd43b280a385fa 0x2044251808f03fe 0x402c880f03aa)) (q (w 0xfc07980050fa2 0x177c20a839280b3 0x263c30e8577041e 0x122424584910c3e) (w 0x209c19183250656 0xfc0798005192a 0x2a5c2d68aec811f 0x269462289ec816b))) (q (q (w 0x28c3ad40b78646 0x128c05b81ff17ea 0x3cc00287d50fa6 0x2d1c44d40a3807e) (w 0x27b404382110912 0x22ac41586af0dc6 0xdcc19183250656 0x197432d86630cca)) (q (w 0x1408e808f192a 0x1a72043c03f01e6 0x23e3ac8add117a 0x8dc346807b0241) (w 0x196c1828411005e 0x1b0403180f90286 0x23c3b9820b065a 0x21c05c80ad177e)))) (q (q (q (w 0x28c3f187d90fca 0x3cc002858b00b2 0xbe3e8803f00e6 0x12242488c5f131d) (w 0xbe2e3802e80b3 0x2eac256857711ed 0xbc3d840638946 0xbc01587c4805f)) (q (w 0x1f44002825d00ca 0x196042803e805f 0x1f440028105005e 0x54c3e8402f8b8e) (w 0x1ee2a887b080e7 0x24c2039c073007e 0xfc03985c703e6 0x2a2c1f140738fa2))) (q (q (w 0x2abc3e540858726 0x1cc2e580878faa 0xbc3e8800500ee 0x9141b540738232) (w 0x26ac18e802480ef 0x151c3e8862d0902 0x2840914025800a 0xc1c38c80ab00ba)) (q (w 0x943ad408f8926 0x23c2e5802f0f96 0x96011803f005e 0x94017c3f312c5) (w 0x963ea85cd0f8a 0x1a41c984a30045 0x9431480750696 0x1d600287d100e6)))))))) (q (q (q (q (q (q (q (w 0x1c643ad812d0045 0x1d43b88277092a 0x9401f80730232 0x1f1401787c5000a) (w 0x1704032885900ca 0x8e1098ae0800b 0x1ffa012c1c90589 0x91a017c7e70032)) (q (w 0x4dc021403f84ca 0x1961a08a088087 0x1f1a039c4210f89 0x643ea407584f2) (w 0x1184120408f8f8e 0x28e27b8ae28143 0x1f4c056c3f300e9 0x2b6205cc425016f))) (q (q (w 0x215a064c005027a 0x43205cc0b907e6 0x9c4545820d000a 0x137c0e88137045a) (w 0xcbc11d40d3800a 0x39e05c873e81cb 0x1400f8401018d 0x213c05182ac803f)) (q (w 0xbf411986a7105a 0x1d6c1978049003e 0x1f342d685b50192 0x34c57687c90262) (w 0x494210854704ca 0x1f4c010808f01ce 0x17c4563401f800a 0x27c05f8061003a)))) (q (q (q (w 0x248426f806f09de 0x1dc43ad80490a26 0x1f2431c83210336 0x641f281250b9e) (w 0x760028021011e 0x72037c0e50ba1 0x39c3e9801f0842 0x26c065800a803b)) (q (w 0x3fc07481150326 0x2b400e87b1000a 0x3b4021401d8fa6 0x1d6a00fc0050a8e) (w 0x173c0248b5d035e 0x24f4021c0050552 0x10843ea87c9003e 0x10c047401f8032))) (q (q (w 0x7e00f89930042 0x39c00f84210f91 0x7e00e87d30172 0x90c226808d0319) (w 0x2c02f81dd02d2 0x38c01d804106aa 0xf941b4809f08e6 0x3fc03283410226)) (q (w 0x13fc19c403b800a 0x6d401d89f913b6 0x3fc1f281c500ca 0x24f42e887070dca) (w 0x36c0d1403b800a 0xff412a8601024e 0x2c0e9815707fe 0x44c01d80cb01b2))))) (q (q (q (q (w 0x23c2a380330ee2 0x3fc3e687c90042 0xfcc03985d10f62 0x7c05c814d127a) (w 0xce00287d3003a 0x7c41e880230491 0x2fdc5818259070e 0x213c38886b104ce)) (q (w 0x174438686fd0e0e 0x1f3401987cf0ac6 0x1cc0a687c9127a 0xfcc271801f011e) (w 0x1400e87d30042 0x108c3e8401d816e 0x3f443d401f803a 0x743e840239366))) (q (q (w 0x18c413280b48067 0x2ea01dc005024a 0x20e4236866308c6 0xfcc42c404181e6) (w 0xf1c4ed401d803a 0xd1c58c80630412 0x10e31185470a6a 0x40c0ab824b04fd)) (q (w 0x49407f81ad0326 0x1260028263000e 0x17e3e6807b0f91 0x98c05280490002) (w 0x1f1c00e80b9000e 0x1f4c019842d003e 0x47c51c4049800a 0x54402f4063800a)))) (q (q (q (w 0x10b4000862d0a6a 0x303c0354065800a 0x6bc3ad87cf0216 0x154424987b1015e) (w 0x1f2400087cd000a 0x740248065085a 0x1f4c019801f0f8e 0x10e02187d48093)) (q (w 0x14003826316fd 0x276c2a9885280cb 0x26944a08cc3188a 0x188c15481d70646) (w 0x10c07987d50f9e 0x29c3d8404380ca 0x1f32032c0050faa 0x10e00080650086))) (q (q (w 0x19600280070111 0x1f4c00e80490085 0x7600f80330f8e 0x32c048401f8b76) (w 0x16d40df403380c2 0x7e00f87d08087 0x37a019c0050065 0x80c23d8b4f0602)) (q (w 0x13a419d404994a6 0x73407481f903fa 0xf403e4061800a 0x3ac0eb406b800a) (w 0x13b2039c9a50ee2 0x7b40b183631602 0x1ee002801d0bce 0x7c29a804300d5)))))) (q (q (q (q (q (w 0x16b40424043800a 0x10c0d58a4514ea 0x1400f862900b6 0x16e1fb801e8087) (w 0x21a035c929003d 0x1400f800709c6 0x41c35788d680fb 0xf408e816d0cc6)) (q (w 0x57403e807b0152 0x400e85e701e6 0x71c03582fd00b6 0x7c0038263024a) (w 0xaca03dc7b1000a 0x3cc0dd89911192 0x1ac216805e80fb 0x21602d801f0002))) (q (q (w 0x285404b804717f5 0x28a40168081092a 0x6ec07989a50ee2 0xe5402c817e805b) (w 0x1194034822b0726 0x1f43ad83230656 0x2b0c007802d0086 0x3cc00e85e71256)) (q (w 0x21403587d50c52 0x54c00f805b00f6 0xc2c009402d803e 0x1b6437d89c9098a) (w 0x99c0dd8bdd0d4e 0x231c0eb832b17b6 0x22c088401381e6 0x2702021c4c30142)))) (q (q (q (w 0x10c1e9895f0116 0x2b0c1958bdb0026 0x99c1b9800f03ae 0x250c3e787c904a2) (w 0x7c000801d085a 0x16c03580f300f6 0x7c00087cd005a 0x184005400f8f62)) (q (w 0x26c09281ad0066 0x1400f80af01fe 0x1dc44848ab28027 0x1c404c82fd0e6a) (w 0xb600280ff007a 0xc8c54c80e100a5 0x26443ad8a2308ca 0x138c0438493005a))) (q (q (w 0x26c21187c70bce 0x7c00780af01fe 0x4a019c005003a 0x2a009c01f04c6) (w 0x21c402440438312 0x272435586af0bda 0x1cfc3e789910eb6 0x42402140498bce)) (q (w 0x2bc07f834b10da 0x2540014043800a 0x624023804b022e 0x10c1a1863f06a2) (w 0x2643ea80e105fa 0x62c016818f00e2 0x99c0a08197007a 0xfcc42c87cf0092))))) (q (q (q (q (w 0x4c4a180ff0136 0xcc02d84050002 0x7c2e78431015e 0x24ac002801d001e) (w 0x4e11f800f803e 0x3c292401d8fa2 0xb6007893e803f 0x1fba019c00f0f89)) (q (w 0x1f840f98819009a 0x14201ec005001e 0x2ab43a587df0856 0x143e9800f000e) (w 0x1f7c46c8aac8087 0x11e00287d3001e 0xbf43a488e10ea1 0x3c5c1804d0856))) (q (q (w 0x1f4c07780050002 0x11c0f981450086 0x292a021c01d0b9e 0x743e9804311b6) (w 0x13c00e4043800a 0x171401940438086 0x1260b080d6808f 0x1f54025c2250eb5)) (q (w 0x13417e813d09e6 0x1f4c5c18547026a 0x7cc3e38535001e 0x10c3d88033000a) (w 0x10e3e78047003a 0x126002800f0091 0x173c0f980f70289 0xcc2e2801d0066)))) (q (q (q (w 0x1c1318048809b 0x142024c005024a 0x12c279404f8b8a 0x181431b85f5027a) (w 0x1417e858b0982 0x1f5445a8c7a8097 0x1242eb80330096 0x74092800704c6)) (q (w 0x126002804d0086 0x8a025c1ef0fa9 0x1cc311813d0972 0x1f14028804b0fa6) (w 0x1340078049003a 0x89a011c0050086 0x14401187d30972 0x1f143ea80730b8a))) (q (q (w 0x74260804903de 0x3c02680430b16 0x1ec400e80010f9a 0x10e28f8be88047) (w 0x262024c0050121 0x1406b404b800a 0x16600280ca809b 0x3fa02dc00501b1)) (q (w 0x140a34069800a 0x1ce002807e80d7 0x522029c00500a5 0x140a5407b800a) (w 0x1fe002814e80fb 0x552040c00502a1 0x140ab4085800a 0x2260028158810f))))))) (q (q (q (q (q (q (w 0x5c2045c00505e9 0x14001408d800a 0x246002817a8007 0x62a04ac0050311) (w 0x140cc4099800a 0x27e002819a8137 0x6a2050c00501a1 0x140d940a3800a)) (q (w 0x29e00280a6814b 0x6e2004c0050011 0x1403840ad800a 0x2d6002813880e3) (w 0x60a05bc0050251 0x1403640b9800a 0x2ee00281d080db 0x2ba05fc005035d))) (q (q (w 0x140d340af800a 0x1e0028006818f 0x40a064c0050249 0x1406e40cb800a) (w 0x34e00280e881a3 0x30a041c0050105 0x140d640c3800a 0x366002819281af)) (q (w 0x45206dc005027d 0x140c240dd800a 0x37e2138812800b 0x2ec05b85750419) (w 0x8c3e440b7801e 0x2e7c1ed80c68177 0x324318803b007e 0xb440c403b84ca)))) (q (q (q (w 0xb605d84270076 0xb405d8427003d 0x109c02187d0805b 0x18c403180b68077) (w 0x4c40688190a8e 0x206a009c4270076 0x1014009808f007a 0xb42dd8013884e)) (q (w 0x109c00782f70176 0x4e05d802d0026 0x192008c00f0021 0x11c008402d8c66) (w 0x19c009c0130023 0x4c05d80df001e 0x1fb400780788077 0x94a009c0130076))) (q (q (w 0x8c3db803b884e 0xf600780130f66 0x1ecc01e82451909 0x1d32009c013001e) (w 0x1bc009403d8852 0xcf4009858b1242 0x2ec21387d1001e 0xfc000801c807f)) (q (w 0x1f8201fc033009e 0xbc3fd4043847e 0x3c2df8042805f 0x8c01e802e808f) (w 0xf601f80470fde 0x206c002801f0fa5 0x8c023803f005e 0xc8c067877e800b))))) (q (q (q (q (w 0x31ec31389b3014a 0xfc02187691036 0xf40028119001e 0x11c3f7881b094e) (w 0x27401f8023005e 0x322a002c00f0086 0x3c3ec87ff116a 0x1400382630046)) (q (w 0xdc3f9401f807e 0x7c213862b005f 0x3c0028263000e 0x7a410d401f807e) (w 0x1421380ba806f 0x8c05880b2807b 0x11e01e80050b9e 0xf4011800f0179))) (q (q (w 0xfc007802e809f 0xdc3b8402f807a 0x1f4a01bc7cd0376 0x11c01b80a5030e) (w 0x3c009801f0002 0x16002804f005e 0x1edc007803b0f65 0xfba009c023000a)) (q (w 0x4c03b401f84ce 0x9fa002c005001e 0x4e13280870392 0x1a400787df0fc6) (w 0x1406b80d30192 0x204c00988188047 0x35c06980c900d2 0x6f43b84013800a)))) (q (q (q (w 0x83417580530226 0x20543fe80cd046a 0x20740e4808700fa 0x98c040827f12c2) (w 0x3c2df8013084e 0x34c06480b500d2 0x144011800501ae 0x30c00540138046)) (q (w 0x1406980c90142 0x1dcc08980928047 0x3343f28367037a 0x1f842138aaf0fb2) (w 0x5b405a800f0b76 0x994030806d0282 0x35c06980d90192 0x14a017c5e7000a))) (q (q (w 0x27341918a9901c2 0x1f643f283670926 0x16ec3f0802d155e 0x1b40a0802f0fae) (w 0x3c3ef826500c2 0x35c06980d90192 0x4c2e28013000a 0x38404480868027)) (q (w 0x146c2dd8b550fc6 0x34c06c80a901ae 0x8c3a080b50fba 0x4c007800501ba) (w 0x4c32f87e08027 0x7da009c405001e 0x2241628925002a 0x16fc40c80870392)))))) (q (q (q (q (q (w 0x36406b80c900d2 0x4c2e2800501a6 0x72404387d2802b 0x1a406980c904fe) (w 0x1400a826301ae 0xcc02880130b8a 0xd02009c0330b8a 0x3c39b89890132)) (q (w 0x2240ee842b000a 0x6c02980710172 0x2bc55687d2802b 0x17143e7801d000a) (w 0x2644c4401b8066 0x2e4044834103ba 0x3c089807b00a6 0x140578013016a))) (q (q (w 0x2d41bc87cc801f 0x4c00d8267000a 0x7c3ff40238faa 0x1405a80230fee) (w 0x31ea00dc0130036 0x74019801b014e 0x54009401b800a 0x1400e80af016a)) (q (w 0x3c3b840058036 0x7400d80050232 0x16008801d084e 0x279a007c5bd0fc1) (w 0x1f2a008c0050b76 0x1453d4013800a 0x16402d800a802b 0x16c06880488037)))) (q (q (q (w 0x16c068804c803b 0x7aa00fc0ad0016 0xb444024023800a 0x31400a402d800a) (w 0xb43e981f3001e 0x5401685c3002a 0x734043801e801f 0x1f4a00fc0d30392)) (q (w 0x3c3e780070432 0xbe5bb8014805b 0xb4019c5c30025 0x21cc1948c22805b) (w 0x21c02e8231124e 0x3a01bc49305fa 0xaa402f403b9252 0x190401b403d802a))) (q (q (w 0x1f343ad80390156 0x12c0d8800d0926 0x1a4000807f010a 0x1ca006c005015e) (w 0xc8c0d88a2305fa 0x6c1fe80950136 0x27c3d8800d00b6 0x1f3c00284930c5a)) (q (w 0x5401d803d0fa6 0xcc0078001005a 0xb40c380d4805b 0x20c026402d802a) (w 0x201415f8806806f 0x239c07d4039800a 0x145454e81c30e42 0xbe017803a807b))))) (q (q (q (q (w 0xf4335823d02b5 0x2a743b886730e4a 0xd0407080c10a2a 0xb1416486d90646) (w 0x1a400f80db181e 0x4c0a987b10eb6 0x1f4c0048493000e 0xb4007802f1252)) (q (w 0xc8c38d4013802a 0x1f3402d85630196 0x4c13387b1001a 0x24a408c87d30012) (w 0x542498405005e 0xcc0078001005a 0x3406a8014801b 0x4c00681868027))) (q (q (w 0x109c402400d8f92 0x3421087e88027 0x4c0028949000a 0x4e002800d0fd2) (w 0x101401c842d02e5 0x1400688070026 0x3200ac5bb0027 0x544028a6b085a)) (q (w 0x16f4009c0050026 0x109c2108a1e802b 0x1f1c00680150026 0x54015800c8027) (w 0x61c06a8012801b 0x15c40d400d801a 0x4e00681451026 0x276c1c984b30145)))) (q (q (q (w 0x128c312808d148a 0x22743538c34802b 0x7e196840f0d82 0x196c04b81fb0005) (w 0x125400f86c1113a 0x43c07d400381e6 0x7e00184950382 0x2e005808b11f5)) (q (w 0x34c03483490049 0x2e00d800a804b 0xd0c04181f700d5 0x73416482c5006a) (w 0x1a400e80910016 0x2802005c02501a6 0xa4099401b800a 0x125400186c10cb6))) (q (q (w 0x3cc5a280548007 0x253c3328030803b 0x9607986e30d62 0x18fc014c1b70689) (w 0x1a24140812f0612 0x9426380c1079e 0x11400e832b064a 0x10200ec46301e6)) (q (w 0x130c248812f0052 0x3cc0228463003a 0x941958b44803b 0x512012c4c50db2) (w 0xa600785cf0856 0xb600784310731 0xa2017c431001d 0x14017802d002e))))))))) (q (q (q (q (w 0x9f401b8a6c802f 0x1cfa014c005000e 0x343ea4017802e 0xff40438028805b) (w 0x12244a084ad069a 0x7400180250ee2 0x188c3e4875b07ee 0x1f3c3e9842d017e)) (q (w 0x1c13e80170f62 0x232c3e2800f005a 0xe0028643000a 0xb4053800b13c9) (w 0xc007800109c2 0x20242e48007800a 0x8a005c005001a 0xfcc00580a70b8a))) (q (q (w 0xe0078003000e 0x1f9421885bd1035 0x3400288090ea2 0x101400c8012800f) (w 0x1f1c01088588017 0xc5400387d30016 0x2e1cc8042800f 0xc540058011000d)) (q (w 0x5400f8770800f 0x1ec4527800514f6 0x54c3e480070f96 0x1f3c016801b0fa2) (w 0x29c5274007800a 0x1f2c00d87d1000e 0x4ea003c005005a 0xb4015801900ea)))) (q (q (w 0x2162003c7c5000e 0x74012400b8036 0x24095875b0912 0x1f2c53d80f30fa6) (w 0x1400180010f9a 0x405387b08003 0x1c3e487d10fa6 0x232c00d802d0016)) (q (w 0x108403a4001800a 0x421687d30fa2 0x63e280051196 0x14515400387e6) (w 0x140018001004e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h100 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,Z2161,(R Z3209 u122 122)⟩,⟨Z387,(R u121 Z1274 121),Z2374,Z3519⟩,⟨Z543,(R u32 Z1503 32),Z2627,Z3831⟩,⟨Z808,Z1811,Z2851,Z3979⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u108 Z2250 108),(R Z3263 u123 123)⟩,⟨(R u65 Z447 65),(R Z1337 u122 122),Z2401,Z3608⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1550 u96 96),Z2658,Z3883⟩,⟨Z923,(R u101 Z1934 101),Z2900,Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),(R u101 Z2304 101),Z3321⟩,⟨Z486,Z1381,Z2435,Z3668⟩,⟨Z671,Z1591,Z2767,Z3929⟩,⟨Z956,(R u101 Z1995 101),(R u58 (R u57 Z2950 57) 58),Z4063⟩⟩,⟨⟨Z284,(R u32 Z1196 32),Z2343,Z3436⟩,⟨Z512,Z1440,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3763⟩,⟨Z753,Z1712,Z2806,Z3952⟩,⟨Z989,(R Z2062 u100 100),(R u121 Z3144 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z400,Z1288,Z2382,Z3525⟩,⟨Z550,(R u32 Z1514 32),(R Z2641 u123 123),Z3860⟩,⟨(R Z824 u96 96),(R u37 Z1873 37),(R Z2858 u117 117),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1110 85),(R u108 Z2256 108),Z3295⟩,⟨Z459,Z1341,Z2416,Z3615⟩,⟨Z612,(R u32 Z1557 32),Z2674,Z3897⟩,⟨Z927,(R u101 Z1938 101),Z2909,Z4043⟩⟩,⟨⟨Z152,(R u85 Z1159 85),(R u101 Z2316 101),Z3327⟩,⟨Z492,(R Z1391 u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3708⟩,⟨Z717,Z1597,Z2791,Z3933⟩,⟨Z967,(R u101 Z2000 101),(R u58 (R u57 Z2954 57) 58),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z289,(R u32 Z1202 32),Z2358,Z3465⟩,⟨Z517,(R u21 Z1449 21),Z2586,Z3789⟩,⟨Z758,Z1758,Z2814,Z3958⟩,⟨(R Z1010 u28 28),(R u121 Z2100 121),(R (R Z3182 u61 61) u64 64),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R (R Z2196 u41 41) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨Z404,Z1316,Z2387,Z3569⟩,⟨Z556,Z1532,(R Z2646 u123 123),Z3864⟩,⟨Z894,(R u101 Z1895 101),Z2878,Z4026⟩⟩,⟨⟨(R u1 Z103 1),Z1129,(R u108 Z2265 108),Z3304⟩,⟨Z466,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2421,Z3619⟩,⟨Z648,(R u32 Z1561 32),Z2680,Z3910⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),(R u121 Z2941 121),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨Z172,(R u85 Z1169 85),Z2325,Z3337⟩,⟨Z499,Z1423,(R u108 Z2473 108),Z3722⟩,⟨Z721,(R Z1601 u96 96),Z2795,Z3939⟩,⟨Z972,Z2025,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z333,Z1218,Z2366,Z3505⟩,⟨Z521,(R u85 Z1484 85),(R Z2592 u122 122),Z3817⟩,⟨Z771,Z1765,Z2837,(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z1015 u28 28),(R Z2112 u97 97),Z3193,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4165,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u108 Z2201 108),(R Z3258 u123 123)⟩,⟨(R u65 Z434 65),Z1326,Z2392,Z3577⟩,⟨Z565,Z1544,Z2651,Z3875⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),(R Z2884 u64 64),Z4032⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R u108 (R Z2274 u100 100) 108),(R Z3315 u96 96)⟩,⟨Z473,Z1372,Z2427,Z3651⟩,⟨(R Z666 u69 69),Z1569,Z2688,Z3922⟩,⟨Z944,(R u37 Z1970 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4057⟩⟩,⟨⟨Z181,(R u32 Z1187 32),Z2333,Z3417⟩,⟨Z503,Z1430,(R u108 Z2479 108),Z3758⟩,⟨(R Z747 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2799,Z3945⟩,⟨Z982,(R Z2034 u36 36),(R u121 Z3132 121),Z4115⟩⟩,⟨⟨(R Z352 u69 69),(R Z1232 u96 96),Z2370,Z3512⟩,⟨Z531,(R u85 Z1493 85),Z2613,Z3825⟩,⟨Z776,(R (R Z1788 u33 33) u36 36),Z2841,Z3973⟩,⟨Z1037,Z2152,Z3204,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4144,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1044 21),(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨Z389,(R u121 Z1277 121),Z2375,Z3521⟩,⟨Z544,(R u32 Z1504 32),Z2630,Z3832⟩,⟨Z812,(R (R Z1813 u97 97) u100 100),Z2852,Z3980⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u108 Z2252 108),Z3291⟩,⟨(R u65 Z449 65),(R Z1338 u122 122),Z2411,Z3610⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1553,Z2660,Z3885⟩,⟨Z924,(R u101 Z1935 101),Z2906,Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),(R u101 Z2307 101),Z3322⟩,⟨Z488,Z1384,Z2437,Z3670⟩,⟨Z677,Z1592,Z2768,Z3930⟩,⟨(R Z957 u17 17),(R u101 Z1996 101),(R u58 (R u57 Z2951 57) 58),Z4064⟩⟩,⟨⟨Z285,(R u32 Z1197 32),Z2344,Z3437⟩,⟨Z513,(R Z1441 u96 96),Z2541,Z3764⟩,⟨Z755,Z1755,Z2811,Z3953⟩,⟨Z995,(R Z2063 u100 100),(R u121 Z3150 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4150,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1066 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z401,Z1305,Z2383,Z3545⟩,⟨Z551,(R u32 Z1515 32),(R Z2642 u123 123),Z3861⟩,⟨(R Z826 u96 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,Z4023⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1111 85),(R u108 Z2259 108),Z3296⟩,⟨Z460,(R (R Z1362 u25 25) u28 28),Z2417,Z3616⟩,⟨Z621,(R u32 Z1558 32),Z2675,Z3900⟩,⟨Z928,(R u101 Z1939 101),Z2910,Z4046⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R u101 Z2317 101),Z3328⟩,⟨Z495,(R Z1392 u123 123),(R u108 Z2462 108),Z3716⟩,⟨Z718,Z1598,Z2792,Z3936⟩,⟨Z969,Z2009,(R u58 (R u57 Z2955 57) 58),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R Z296 u69 69),Z1205,Z2361,Z3467⟩,⟨Z518,(R u85 Z1475 85),(R Z2588 u122 122),Z3792⟩,⟨Z762,(R (R Z1759 u97 97) u100 100),Z2815,Z3959⟩,⟨(R Z1011 u28 28),(R u121 Z2102 121),Z3186,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4162,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u108 Z2197 108),Z3246⟩,⟨Z405,Z1319,Z2388,Z3570⟩,⟨Z557,Z1533,Z2647,Z3866⟩,⟨Z896,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2880 u64 64),Z4027⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),(R u108 Z2268 108),Z3307⟩,⟨Z470,(R (R Z1366 u28 28) u59 59),Z2424,Z3620⟩,⟨Z651,(R u32 Z1562 32),Z2682,Z3914⟩,⟨(R Z934 u81 81),(R u37 Z1960 37),(R u121 Z2942 121),Z4054⟩⟩,⟨⟨Z175,(R u85 Z1170 85),Z2329,Z3339⟩,⟨Z500,Z1424,(R u108 Z2474 108),Z3724⟩,⟨Z722,(R Z1603 u96 96),Z2796,Z3940⟩,⟨Z979,Z2026,(R u108 Z3097 108),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z334,Z1220,Z2367,Z3506⟩,⟨Z522,(R u85 Z1487 85),(R Z2593 u122 122),Z3821⟩,⟨Z772,Z1782,Z2838,Z3970⟩,⟨Z1017,Z2117,Z3198,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4166,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u108 Z2205 108),(R Z3259 u123 123)⟩,⟨(R u65 Z437 65),Z1328,Z2394,Z3578⟩,⟨Z567,Z1545,Z2652,Z3880⟩,⟨Z920,(R u37 Z1913 37),(R Z2885 u64 64),Z4033⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u108 (R Z2275 u100 100) 108),(R Z3316 u96 96)⟩,⟨Z474,Z1373,Z2428,Z3661⟩,⟨(R Z668 u69 69),Z1571,Z2691,Z3923⟩,⟨Z945,(R u101 Z1985 101),(R u58 (R u57 Z2947 57) 58),Z4058⟩⟩,⟨⟨Z184,(R u32 Z1190 32),Z2340,Z3432⟩,⟨Z504,Z1434,(R u108 Z2480 108),Z3760⟩,⟨(R Z749 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2802 u117 117),(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z983 u81 81),Z2045,(R u121 Z3137 121),Z4116⟩⟩,⟨⟨Z359,(R u121 Z1265 121),Z2371,Z3514⟩,⟨Z532,Z1496,(R (R Z2615 u49 49) u59 59),Z3826⟩,⟨Z804,Z1808,Z2842,Z3974⟩,⟨Z1038,(R u108 Z2154 108),(R Z3205 u122 122),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4145,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3211⟩,⟨Z391,(R u121 Z1280 121),Z2377,Z3522⟩,⟨Z546,(R u32 Z1511 32),Z2636,Z3854⟩,⟨Z814,(R (R Z1814 u97 97) u100 100),(R Z2855 u117 117),Z4017⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),(R u108 Z2253 108),Z3292⟩,⟨(R u65 Z450 65),(R Z1339 u122 122),Z2413,Z3613⟩,⟨(R u108 Z598 108),(R u32 Z1554 32),Z2662,Z3886⟩,⟨Z925,(R u101 Z1936 101),Z2907,Z4041⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R u101 Z2310 101),Z3323⟩,⟨Z489,(R Z1389 u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3689⟩,⟨Z690,Z1595,(R Z2778 u53 53),Z3931⟩,⟨(R Z959 u17 17),(R u101 Z1997 101),(R u58 (R u57 Z2952 57) 58),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z287,(R u32 Z1199 32),Z2345,Z3439⟩,⟨Z515,(R Z1445 u96 96),Z2580,Z3784⟩,⟨Z756,Z1756,Z2812,Z3954⟩,⟨Z996,(R u121 Z2093 121),(R Z3155 u117 117),Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z402,(R u58 Z1307 58),Z2385,Z3547⟩,⟨Z554,(R u32 Z1516 32),(R Z2644 u123 123),Z3862⟩,⟨(R Z829 u96 96),(R u101 Z1889 101),Z2862,Z4024⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R u108 Z2261 108),Z3301⟩,⟨Z462,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2418,Z3617⟩,⟨Z645,(R u32 Z1559 32),Z2677,(R (R Z3906 u36 36) u100 100)⟩,⟨Z929,(R u101 Z1941 101),(R u121 Z2939 121),Z4048⟩⟩,⟨⟨Z158,(R u85 Z1167 85),(R u101 Z2320 101),Z3333⟩,⟨Z497,(R Z1393 u123 123),(R u108 Z2467 108),Z3719⟩,⟨Z719,Z1599,Z2793,Z3937⟩,⟨Z970,Z2011,(R u58 (R u57 Z2956 57) 58),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R Z298 u69 69),Z1214,Z2362,Z3491⟩,⟨Z519,(R u85 Z1481 85),(R Z2589 u122 122),Z3810⟩,⟨Z763,(R (R Z1760 u97 97) u100 100),(R Z2829 u53 53),Z3960⟩,⟨(R Z1013 u28 28),(R u121 Z2106 121),Z3188,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1079 21),(R u108 Z2198 108),Z3251⟩,⟨Z406,Z1322,Z2389,Z3572⟩,⟨Z558,Z1536,Z2648,Z3868⟩,⟨Z897,Z1905,(R Z2881 u64 64),Z4030⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u108 (R Z2271 u100 100) 108),(R Z3312 u96 96)⟩,⟨Z471,Z1369,Z2425,Z3645⟩,⟨Z656,(R u32 Z1563 32),Z2684,Z3915⟩,⟨Z936,(R u37 Z1961 37),(R u121 Z2943 121),Z4055⟩⟩,⟨⟨Z178,(R u85 Z1171 85),Z2330,Z3341⟩,⟨Z501,Z1428,Z2476,Z3746⟩,⟨Z723,(R u32 Z1608 32),Z2797,Z3943⟩,⟨Z980,Z2031,(R u108 Z3098 108),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨Z335,Z1221,Z2368,Z3509⟩,⟨Z525,(R u85 Z1488 85),Z2594,Z3823⟩,⟨Z773,Z1785,Z2839,Z3971⟩,⟨Z1020,(R (R Z2139 u41 41) u44 44),Z3199,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z2214,(R Z3260 u123 123)⟩,⟨(R u65 Z441 65),Z1331,Z2395,Z3579⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1546,Z2654,Z3881⟩,⟨Z921,(R u101 Z1932 101),Z2886,Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),Z2276,Z3317⟩,⟨Z475,Z1375,Z2429,Z3665⟩,⟨(R Z669 u69 69),Z1572,(R Z2696 u100 100),Z3924⟩,⟨Z953,(R u101 Z1986 101),(R u58 (R u57 Z2948 57) 58),Z4061⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1191 32),Z2341,Z3433⟩,⟨Z505,Z1435,Z2485,Z3761⟩,⟨Z751,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2803 u117 117),Z3950⟩,⟨(R Z985 u81 81),Z2046,(R u121 Z3138 121),Z4117⟩⟩,⟨⟨Z372,(R u121 Z1268 121),Z2372,Z3515⟩,⟨Z539,Z1500,(R (R Z2616 u49 49) u59 59),Z3829⟩,⟨Z805,Z1809,Z2849,Z3977⟩,⟨Z1039,(R u108 Z2156 108),(R Z3206 u122 122),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2188,Z3231⟩,⟨Z396,(R Z1282 u81 81),Z2379,Z3524⟩,⟨Z548,(R u32 Z1512 32),Z2639,Z3858⟩,⟨Z818,(R (R Z1815 u97 97) u100 100),(R Z2856 u117 117),Z4018⟩⟩,⟨⟨Z87,(R u85 Z1109 85),(R u108 Z2255 108),Z3293⟩,⟨Z455,(R Z1340 u122 122),Z2414,Z3614⟩,⟨(R u108 Z600 108),(R u32 Z1556 32),Z2665,Z3896⟩,⟨Z926,(R u101 Z1937 101),Z2908,Z4042⟩⟩,⟨⟨Z149,(R u85 Z1158 85),(R u101 Z2311 101),Z3325⟩,⟨Z491,(R Z1390 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3691⟩,⟨(R Z697 u16 16),Z1596,Z2790,Z3932⟩,⟨(R Z962 u17 17),(R u101 Z1998 101),(R u58 (R u57 Z2953 57) 58),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z288,(R u32 Z1200 32),Z2354,Z3452⟩,⟨Z516,(R Z1446 u96 96),Z2583,Z3787⟩,⟨Z757,Z1757,Z2813,Z3957⟩,⟨Z999,(R u121 Z2096 121),Z3158,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨Z403,(R (R Z1309 u25 25) u28 28),Z2386,Z3564⟩,⟨Z555,Z1525,(R Z2645 u123 123),Z3863⟩,⟨Z883,(R u101 Z1891 101),Z2869,Z4025⟩⟩,⟨⟨(R u1 Z101 1),Z1128,(R u108 Z2262 108),Z3302⟩,⟨Z463,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2420,Z3618⟩,⟨Z647,(R u32 Z1560 32),Z2678,Z3907⟩,⟨(R Z930 u81 81),Z1957,(R u121 Z2940 121),Z4049⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1168 85),(R u101 Z2322 101),Z3335⟩,⟨Z498,Z1422,(R u108 Z2472 108),Z3721⟩,⟨Z720,(R Z1600 u96 96),Z2794,Z3938⟩,⟨Z971,Z2019,Z3052,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z331,Z1215,Z2365,Z3501⟩,⟨Z520,(R u85 Z1482 85),(R Z2591 u122 122),Z3816⟩,⟨Z767,(R (R Z1761 u97 97) u100 100),(R Z2832 u53 53),Z3963⟩,⟨(R Z1014 u28 28),(R u121 Z2109 121),Z3192,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u108 Z2200 108),Z3252⟩,⟨(R u1 Z411 1),Z1325,Z2390,Z3575⟩,⟨Z560,Z1543,Z2649,Z3874⟩,⟨Z898,(R u37 Z1907 37),(R Z2883 u64 64),Z4031⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1132 21),(R u108 (R Z2273 u100 100) 108),(R Z3314 u96 96)⟩,⟨Z472,Z1370,Z2426,Z3649⟩,⟨(R Z665 u69 69),Z1566,Z2686,Z3919⟩,⟨Z943,(R u37 Z1969 37),(R u121 Z2944 121),Z4056⟩⟩,⟨⟨Z179,Z1182,Z2332,Z3351⟩,⟨Z502,Z1429,(R u108 Z2478 108),Z3756⟩,⟨Z724,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2798,Z3944⟩,⟨Z981,(R Z2033 u36 36),(R (R Z3100 u122 122) u123 123),Z4114⟩⟩,⟨⟨(R Z349 u69 69),(R Z1230 u96 96),Z2369,Z3510⟩,⟨Z528,(R u85 Z1490 85),Z2601,Z3824⟩,⟨Z775,(R (R Z1787 u33 33) u36 36),Z2840,Z3972⟩,⟨Z1036,(R u108 Z2144 108),Z3200,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1104 85),(R Z2222 u123 123),(R Z3262 u123 123)⟩,⟨(R u65 Z443 65),(R Z1336 u122 122),Z2399,Z3602⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1547 u96 96),Z2656,Z3882⟩,⟨Z922,(R u101 Z1933 101),Z2896,(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R u37 Z2278 37),Z3318⟩,⟨Z484,Z1378,Z2430,Z3666⟩,⟨(R Z670 u69 69),Z1579,Z2753,(R (R Z3928 u36 36) u100 100)⟩,⟨Z954,(R u101 Z1987 101),(R u58 (R u57 Z2949 57) 58),Z4062⟩⟩,⟨⟨(R Z191 u100 100),(R u32 Z1193 32),Z2342,Z3434⟩,⟨Z507,Z1436,(R u121 Z2516 121),Z3762⟩,⟨Z752,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2804 u117 117),Z3951⟩,⟨(R Z988 u81 81),(R Z2058 u100 100),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨Z384,(R u121 Z1271 121),Z2373,Z3517⟩,⟨Z541,(R u32 Z1501 32),(R (R Z2618 u49 49) u59 59),Z3830⟩,⟨Z807,Z1810,Z2850,Z3978⟩,⟨Z1040,(R u108 Z2158 108),(R Z3207 u122 122),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
