import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1855536 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136901614182553) (lf 53332690001951) (lf 442373)) (node (lf 46732801155093) (lf 11806208975238779568160) (lf 1071986469458690218) (lf 10201251864)) (node (lf 53330676293657) (lf 5167996997) (lf 16712007896) (lf 128655746220096)) (node (lf 12685025453) (lf 53332287332425) (lf 3506497) (lf 12685025453))) (node (node (lf 1613957) (lf 855786745484361882) (lf 12986944727638820388896) (lf 16912523388)) (node (lf 1253401) (lf 14161633475) (lf 139104127639725) (lf 123156577386536)) (node (lf 1351717) (lf 14027448523) (lf 139104060407996) (lf 14227898452)) (node (lf 16040452263) (lf 1558297154291458074) (lf 3391835) (lf 16040452263))) (node (node (lf 918828892453732484) (lf 139101174472891) (lf 1603338648727093284) (lf 1106006)) (node (lf 120409073868947) (lf 1630279) (lf 16175194287) (lf 131953475846196)) (node (lf 11745419427) (lf 62128917192777) (lf 3178765) (lf 131956025983066)) (node (lf 12148170899) (lf 68725718605901) (lf 3391851) (lf 12148170899))) (node (node (lf 1712273) (lf 1564735) (lf 16712016073) (lf 1187894)) (node (lf 6375858207) (lf 128107132035269) (lf 132507192107185) (lf 105565599039546)) (node (lf 129205167038635) (lf 119311307415701) (lf 3424553) (lf 139653681234026)) (node (lf 35737953558581) (lf 139103053766813) (lf 3416479) (lf 35737953558581)))) (node (node (node (lf 1335443) (lf 1414164371881812010) (lf 123710025195679) (lf 13422862408)) (node (lf 117108257235091) (lf 106115557171377) (lf 1941613) (lf 128653061865496)) (node (lf 8264866511433774596240) (lf 14027432139) (lf 136904768684216) (lf 116561655005256)) (node (lf 15906349229) (lf 53332287234073) (lf 3227975) (lf 15906349229))) (node (node (lf 581639) (lf 68723839311931) (lf 1013431976714764448) (lf 10201653272)) (node (lf 101715631349909) (lf 46734143692867) (lf 1135039063399415980) (lf 138549740404776)) (node (lf 29140078370853) (lf 13893198023) (lf 17114710206) (lf 138552693194836)) (node (lf 35737416605737) (lf 999920078253867210) (lf 3408225) (lf 35737416605737))) (node (node (lf 1695879) (lf 139100906021037) (lf 130857454813382) (lf 1106020)) (node (lf 6241624093) (lf 13490512067) (lf 16040943823) (lf 12885426230)) (node (lf 89464347826477860678565896) (lf 14698586323) (lf 3293453) (lf 128657893703776)) (node (lf 1482805) (lf 53332555767837) (lf 3375473) (lf 1482805))) (node (node (lf 10134659219) (lf 69823350956087) (lf 136905372803241) (lf 1187926)) (node (lf 14966595743) (lf 1663051) (lf 1085498367650955440) (lf 123157785346106)) (node (lf 129205167022243) (lf 972894631594852500) (lf 3211569) (lf 138555109113976)) (node (lf 35737953558553) (lf 139103053717709) (lf 3539325) (lf 35737953558553)))) (node (node (node (lf 1089541) (lf 105015911276715) (lf 140202699612319) (lf 14630469637)) (node (lf 117110136348821) (lf 869299194305052832) (lf 68726792478821) (lf 98967321215016)) (node (lf 11476967587) (lf 14027432133) (lf 208915598770236) (lf 13422592072)) (node (lf 11879702699) (lf 136904298930377) (lf 3162443) (lf 11879702699))) (node (node (lf 1630343) (lf 35738221977629) (lf 1925347) (lf 442375)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 1957999) (lf 105565196386356)) (node (lf 99517413499043) (lf 16040714439) (lf 3162371) (lf 15704342614)) (node (lf 91880723694654925561987088) (lf 999919527894007962) (lf 3514795) (lf 91880723694654925561987088))) (node (node (lf 927837191354318982) (lf 139101174472861) (lf 130857051930790) (lf 16912539772)) (node (lf 14832345243) (lf 1646665) (lf 17114718415) (lf 14630469686)) (node (lf 58826892337187) (lf 14698569875) (lf 3260687) (lf 139653010145376)) (node (lf 101716973740181) (lf 123709890978005) (lf 3482023) (lf 101716973740181))) (node (node (lf 12013756563) (lf 140200686117023) (lf 1630363545496281130) (lf 16912449553)) (node (lf 14966579351) (lf 12175256455500821782594) (lf 1728691) (lf 138550948364346)) (node (lf 3020251173) (lf 53332287348821) (lf 3506485) (lf 3020251173)) (node (lf 31339638497305) (lf 9298167940976811344028) (lf 1187845) (lf 31339638497305)))) (node (node (node (lf 565253) (lf 855787295844221098) (lf 53332690051161) (lf 15704563818)) (node (lf 30238650343447) (lf 13356277955) (lf 68726792429645) (lf 109962437656616)) (node (lf 12013854883) (lf 15906480325) (lf 139104127525053) (lf 139651399532616)) (node (lf 11745452199) (lf 1794139) (lf 3473749) (lf 11745452199))) (node (node (lf 9887797121271134814212) (lf 68723570810909) (lf 15772442787) (lf 13422362631)) (node (lf 102814874558611) (lf 918844288368394372) (lf 16175194347) (lf 119858847760436)) (node (lf 1368103) (lf 62128917192783) (lf 3449251) (lf 17046683734)) (node (lf 8855234388183685070992) (lf 68725987057755) (lf 3457381) (lf 8855234388183685070992))) (node (node (lf 663569) (lf 9298023808194401697964) (lf 57731139051561) (lf 11274616849)) (node (lf 12684861589) (lf 99135754527527676485877768) (lf 13577312605488510992432) (lf 16107044918)) (node (lf 10994520702001000833058) (lf 1531274456747122708) (lf 3424537) (lf 17046683748)) (node (lf 846776247694688404) (lf 121510733455565) (lf 3449251) (lf 846776247694688404))) (node (node (lf 46730922074131) (lf 1144019871287591070) (lf 131407546245291) (lf 10200989720)) (node (lf 53330676293663) (lf 129207314800843) (lf 1040471) (lf 12885606464)) (node (lf 11879686315) (lf 53332287348809) (lf 3522875) (lf 11879686315)) (node (lf 136901614280873) (lf 69825498701915) (lf 11274616837) (lf 136901614280873))))) (node (node (node (node (lf 1204359) (lf 864792845361676440) (lf 69825364451415) (lf 1089590)) (node (lf 46732801187861) (lf 11806208975238511067168) (lf 1071986469458493610) (lf 119856968712216)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 16712007864) (lf 131954281152576)) (node (lf 15906250925) (lf 66526963769429) (lf 3522881) (lf 15906250925))) (node (node (lf 1105927) (lf 1548349) (lf 123710025179345) (lf 17046683653)) (node (lf 84628054252196339615170568) (lf 15235375299) (lf 139104396091597) (lf 11275108392)) (node (lf 29139809902627) (lf 14027448519) (lf 2089087) (lf 128657088397396)) (node (lf 16040583343) (lf 122610379350219) (lf 3277149) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 103916399665325) (lf 13134568226422339960868) (lf 15033171975)) (node (lf 837756402579759250) (lf 47833655337027) (lf 140203907735759) (lf 138550545711156)) (node (lf 783718705347707014) (lf 8265082710607389065360) (lf 3195149) (lf 138553095848026)) (node (lf 12550824099) (lf 68725718605853) (lf 3441003) (lf 12550824099))) (node (node (lf 1204243) (lf 35738356244535) (lf 16712016041) (lf 12885426193)) (node (lf 10805829787) (lf 128107668906181) (lf 1085498367919587536) (lf 109963645616186)) (node (lf 102816082649251) (lf 121510330671253) (lf 3522857) (lf 136355548954736)) (node (lf 31339772813353) (lf 139103322218709) (lf 3441021) (lf 31339772813353)))) (node (node (node (lf 1597587) (lf 1414164371881811994) (lf 140202833862863) (lf 14228168788)) (node (lf 117108525670547) (lf 106115557171361) (lf 62129722712165) (lf 131951596797976)) (node (lf 8265006124671624773776) (lf 13758980293) (lf 136904768684216) (lf 13422477384)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 3408201) (lf 8707709976289488486564))) (node (node (lf 1122439) (lf 33539064504365) (lf 1013431976714698912) (lf 11275395112)) (node (lf 6789122479188201341064) (lf 55530236715075) (lf 1080994218401956012) (lf 139649252048936)) (node (lf 55528357437477) (lf 14966972619) (lf 17114579134) (lf 14630469718)) (node (lf 62125695672361) (lf 999920078253867162) (lf 3440993) (lf 62125695672361))) (node (node (lf 1433759) (lf 139100906021021) (lf 130857454813350) (lf 15704580202)) (node (lf 10805813403) (lf 13893181639) (lf 16040943791) (lf 13422362678)) (node (lf 101716705222823) (lf 14295916739) (lf 3162383) (lf 131956428636256)) (node (lf 1387141674337476644) (lf 68725987057741) (lf 3408241) (lf 1387141674337476644))) (node (node (lf 10403094675) (lf 69823216705591) (lf 136904835670185) (lf 14630469649)) (node (lf 12819095707) (lf 58829979623499) (lf 1085497268139327664) (lf 12483067962)) (node (lf 837765199746654370) (lf 990909030104334484) (lf 3391797) (lf 139654620758136)) (node (lf 31339772715033) (lf 139103053717661) (lf 3383707) (lf 31339772715033)))) (node (node (node (lf 73733) (lf 105015911276699) (lf 1008928926708908190) (lf 15033171973)) (node (lf 6641530511650192507012) (lf 869298094524989600) (lf 59930565189709) (lf 11274731560)) (node (lf 12013838499) (lf 14832771277) (lf 208915598639164) (lf 128656283091016)) (node (lf 11879702695) (lf 136904298930329) (lf 3375445) (lf 11879702695))) (node (node (lf 40134926082057) (lf 68723839311925) (lf 1859779) (lf 1105974)) (node (lf 1269787) (lf 55531042086981) (lf 69826572574827) (lf 109963242962996)) (node (lf 774711505958748292) (lf 16040845519) (lf 3187075) (lf 16107044950)) (node (lf 132503030849705) (lf 1810525) (lf 3539297) (lf 132503030849705))) (node (node (lf 139273) (lf 139100905971885) (lf 1908841) (lf 17046683655)) (node (lf 10805813397) (lf 48933703852101) (lf 17114718383) (lf 15033172022)) (node (lf 58827831877675) (lf 981901281160872082) (lf 3178773) (lf 15704342628)) (node (lf 846777897163571364) (lf 123709890977997) (lf 3506545) (lf 846777897163571364))) (node (node (lf 7748434236364146507923) (lf 140200551866543) (lf 13355938164705535279146) (lf 17046683665)) (node (lf 14966841503) (lf 120410282221763) (lf 15168323762) (lf 139650460008506)) (node (lf 3288703013) (lf 48934106603593) (lf 3522869) (lf 3288703013)) (node (lf 35737953443865) (lf 9298167940976408625308) (lf 1089553) (lf 35737953443865)))) (node (node (node (lf 1122437) (lf 855787295844221082) (lf 12986944728738600517712) (lf 16107217008)) (node (lf 47832447000599) (lf 13624713411) (lf 68726792429613) (lf 116559507521576)) (node (lf 12013887651) (lf 15906611405) (lf 16980476124) (lf 14227783764)) (node (lf 12819226795) (lf 52233044189211) (lf 3490133) (lf 12819226795))) (node (node (lf 1417373) (lf 106115557187765) (lf 59930162274341) (lf 13422878792)) (node (lf 120407060603027) (lf 954873085387358340) (lf 140203907735787) (lf 123157382692916)) (node (lf 10846928735012479320070) (lf 53331750395977) (lf 3482023) (lf 123159932829786)) (node (lf 8855301943827497287824) (lf 53332555816989) (lf 3506533) (lf 8855301943827497287824))) (node (node (lf 1187977) (lf 9298023808194401697948) (lf 62129453998121) (lf 12080021521)) (node (lf 14832345237) (lf 99135754527527676485861384) (lf 13577312605488242360368) (lf 16643981366)) (node (lf 129204361732267) (lf 1531272257522401300) (lf 3490073) (lf 131957099724906)) (node (lf 846777897163456660) (lf 139103053766869) (lf 3187075) (lf 846777897163456660))) (node (node (lf 46732801122323) (lf 1144019321196232862) (lf 130307900334251) (lf 105563317338136)) (node (lf 35736342732825) (lf 129207314768067) (lf 1040439) (lf 119859653066816)) (node (lf 11611234469) (lf 66526963769431) (lf 3408193) (lf 11611234469)) (node (lf 136901614280857) (lf 53332690034719) (lf 11275378728) (lf 136901614280857))))) (node (node (node (node (lf 1335431) (lf 1531963) (lf 123710025195727) (lf 12885991488)) (node (lf 83417800140907063963435012) (lf 11806208974138999439392) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 123708011454617) (lf 6241755205) (lf 16711876792) (lf 138551351017536)) (node (lf 12684992677) (lf 53332287332377) (lf 3547567) (lf 12684992677))) (node (node (lf 73735) (lf 35738222026805) (lf 123709890961617) (lf 17046741118)) (node (lf 84628054252200188107210760) (lf 8338874188302428700867) (lf 139104396091565) (lf 128654135607336)) (node (lf 55528088969251) (lf 14966989007) (lf 140203773386943) (lf 131955623329876)) (node (lf 8781505959783715651750) (lf 122610379350171) (lf 3318163) (lf 8781505959783715651750))) (node (node (lf 1302663) (lf 103916399665309) (lf 16040927459) (lf 15033491552)) (node (lf 981871590655615122) (lf 47834058006599) (lf 140203907735727) (lf 139650057355316)) (node (lf 1384489) (lf 8855378520966094717072) (lf 3244301) (lf 139652607492186)) (node (lf 12550824083) (lf 53332555767885) (lf 3457387) (lf 12550824083))) (node (node (lf 1543675923) (lf 69823350956091) (lf 15638012073) (lf 13422362641)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 1085498367919587504) (lf 116560715481146)) (node (lf 129204361715875) (lf 990910679573217476) (lf 3309867) (lf 138554572243056)) (node (lf 31339772813337) (lf 139103322218701) (lf 3473789) (lf 31339772813337)))) (node (node (node (lf 1597603) (lf 105016045559979) (lf 140202833862815) (lf 704517)) (node (lf 117110136283283) (lf 869299194305118384) (lf 68727060930667) (lf 138548666662936)) (node (lf 2617548835) (lf 14832738507) (lf 2072701) (lf 119860189937736)) (node (lf 1433647) (lf 136903762026697) (lf 3424585) (lf 1433647))) (node (node (lf 1237127) (lf 33539064504349) (lf 1013431976446263456) (lf 12080021511)) (node (lf 7969822186296669536392) (lf 55531042021443) (lf 1135037413930401964) (lf 12080037940)) (node (lf 55528894308389) (lf 16040714443) (lf 140203706269886) (lf 15033172054)) (node (lf 62126769446957) (lf 999920078253801626) (lf 3473761) (lf 62126769446957))) (node (node (lf 1695903) (lf 139101174472885) (lf 127558517047462) (lf 16107233392)) (node (lf 10537361557) (lf 13893165251) (lf 140203773485263) (lf 14227767350)) (node (lf 101716168335497) (lf 14295916691) (lf 3211535) (lf 136354475212896)) (node (lf 1387141674337476628) (lf 68725987057693) (lf 3441009) (lf 1387141674337476628))) (node (node (lf 12013707411) (lf 140200686117051) (lf 1925227) (lf 15033171985)) (node (lf 14966579355) (lf 58829979639883) (lf 1859795) (lf 128655343566906)) (node (lf 1053937981860438178) (lf 990910679573102740) (lf 3424565) (lf 139654889193596)) (node (lf 35737953542185) (lf 9298167940976811344076) (lf 1105925) (lf 35737953542185)))) (node (node (node (lf 172037) (lf 105015911211163) (lf 1144037465621381278) (lf 15033475168)) (node (lf 7822122132367603810436) (lf 4765294659) (lf 59930565189677) (lf 102265856147496)) (node (lf 15235063971) (lf 15906513101) (lf 1711436585126035516) (lf 131954818023496)) (node (lf 12819243183) (lf 136903761928345) (lf 3391829) (lf 12819243183))) (node (node (lf 6198790635083801870468) (lf 68723839311917) (lf 1859747) (lf 12885426183)) (node (lf 50031738724379) (lf 97926681079912863791333380) (lf 62129856929871) (lf 116560312827956)) (node (lf 810740302977712260) (lf 1712209) (lf 3219847) (lf 16643981398)) (node (lf 106114751766697) (lf 53332555817045) (lf 3391845) (lf 106114751766697))) (node (node (lf 270353) (lf 139100905971869) (lf 62129454227529) (lf 17046757502)) (node (lf 12684894365) (lf 99135754527527676485877828) (lf 1974385) (lf 819254)) (node (lf 58827831894059) (lf 1744981) (lf 3227925) (lf 16107044964)) (node (lf 846777897163571348) (lf 139103322218715) (lf 3539313) (lf 846777897163571348))) (node (node (lf 1220629) (lf 140200551866527) (lf 1630362445917274154) (lf 92369177608216)) (node (lf 35736342749209) (lf 129207314784459) (lf 991319) (lf 109964048269376)) (node (lf 4094042157) (lf 66526426882133) (lf 3424567) (lf 4094042157)) (node (lf 106115288703129) (lf 1826911) (lf 10200743941) (lf 106115288703129)))) (node (node (node (lf 1220741) (lf 855787295844155546) (lf 12986944728738600517664) (lf 16644087928)) (node (lf 86871620378758) (lf 15235326147) (lf 139104396091627) (lf 11274993704)) (node (lf 15235113123) (lf 1695823) (lf 16980476092) (lf 119860995244116)) (node (lf 16040452267) (lf 52232909840411) (lf 3539285) (lf 16040452267))) (node (node (lf 1679517) (lf 106115557187757) (lf 1603340847951945796) (lf 14228185172)) (node (lf 120409073885339) (lf 954875284410613892) (lf 17114734831) (lf 12080414772)) (node (lf 11342766243) (lf 62127843418185) (lf 3514795) (lf 14630551642)) (node (lf 12550840499) (lf 51133398294605) (lf 3539301) (lf 12550840499))) (node (node (lf 1319057) (lf 9298023808194401632412) (lf 16712081641) (lf 12080783412)) (node (lf 14832607389) (lf 128106595147973) (lf 13577312604388730732592) (lf 16912449590)) (node (lf 102815948431523) (lf 12544200349672429617172) (lf 3277089) (lf 136355146301546)) (node (lf 11437260579666835849238) (lf 121510733455517) (lf 3375485) (lf 11437260579666835849238))) (node (node (lf 29139004497941) (lf 1581121) (lf 129207851638955) (lf 109961363914776)) (node (lf 53328528777241) (lf 981897982156300482) (lf 712759) (lf 123158187999296)) (node (lf 12684992683) (lf 53332287348761) (lf 3440961) (lf 12684992683)) (node (lf 136902151184553) (lf 53332690001999) (lf 12080021509) (lf 136902151184553))))) (node (node (node (node (lf 1597575) (lf 34638710399003) (lf 140202833862875) (lf 13422362629)) (node (lf 83418980840616371454885892) (lf 106115691389105) (lf 1071985919098699946) (lf 10201366552)) (node (lf 7084274890716363292816) (lf 7315497029) (lf 136904768684216) (lf 139650862661696)) (node (lf 15906218149) (lf 48933972287513) (lf 3178821) (lf 15906218149))) (node (node (lf 319495) (lf 35738222026797) (lf 1013431976714764496) (lf 1105937)) (node (lf 84628054252200188107194376) (lf 1613893) (lf 1135039063399416012) (lf 131952670539816)) (node (lf 55528894275619) (lf 16040730831) (lf 17114710238) (lf 136353669906516)) (node (lf 62126769446959) (lf 122610245066907) (lf 3375457) (lf 62126769446959))) (node (node (lf 1433735) (lf 139100906021045) (lf 16040927399) (lf 819207)) (node (lf 2214830101) (lf 12027664488512300269574) (lf 17114718443) (lf 12482723894)) (node (lf 89464347826477860678582280) (lf 8855446076609906966672) (lf 3260685) (lf 15033204832)) (node (lf 837768498751226002) (lf 68725987057749) (lf 3285391) (lf 837768498751226002))) (node (node (lf 1812111379) (lf 35738356211743) (lf 136905372803273) (lf 704529)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 1085498367919390896) (lf 12482953274)) (node (lf 129205167055019) (lf 990910679573217428) (lf 3457325) (lf 139654083887216)) (node (lf 35737953558569) (lf 139103322218653) (lf 3506557) (lf 35737953558569)))) (node (node (node (lf 873787397950718084) (lf 103916399648923) (lf 140202699612367) (lf 1089622)) (node (lf 117110136316053) (lf 869299194305118368) (lf 62129722712109) (lf 139648178307096)) (node (lf 2885984291) (lf 15906480331) (lf 208915598770268) (lf 123158724870216)) (node (lf 7449485359) (lf 136903762026649) (lf 3490121) (lf 7449485359))) (node (node (lf 1368199) (lf 68723570860085) (lf 1013430876934635680) (lf 12080701492)) (node (lf 7969822190145161576584) (lf 55530505183301) (lf 1135039063399170220) (lf 102266661453876)) (node (lf 55528894341157) (lf 14966972615) (lf 140203706269886) (lf 819286)) (node (lf 62126769446953) (lf 990912328639266970) (lf 3490145) (lf 62126769446953))) (node (node (lf 1695919) (lf 139101174472877) (lf 130857454583974) (lf 16644104312)) (node (lf 12684861595) (lf 927851487757353094) (lf 140203773485231) (lf 704566)) (node (lf 1400875) (lf 14698569923) (lf 3244303) (lf 138553498501216)) (node (lf 1387139475112755220) (lf 105180088500219139439820828) (lf 3457393) (lf 1387139475112755220))) (node (node (lf 14161191059) (lf 140200686117039) (lf 1630363545496281162) (lf 15033573472)) (node (lf 12819095703) (lf 58829979607107) (lf 1859763) (lf 131953878499386)) (node (lf 1417261) (lf 1777753) (lf 3473717) (lf 1417261)) (node (lf 35737953542169) (lf 8265136760400524181660) (lf 1089543) (lf 35737953542169)))) (node (node (node (lf 303109) (lf 102816351084699) (lf 1843297) (lf 1089636)) (node (lf 7822230220957885309060) (lf 5033730115) (lf 68727060930661) (lf 105564391079976)) (node (lf 11476983971) (lf 14832738501) (lf 1711436585126035516) (lf 138551887888456)) (node (lf 16040468655) (lf 1008925627771322520) (lf 3424597) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 68723839311901) (lf 15772442819) (lf 12886007872)) (node (lf 50031738707987) (lf 117111478853827) (lf 62129856929839) (lf 12080300084)) (node (lf 810742502202318980) (lf 53331750412361) (lf 3416479) (lf 16912449622)) (node (lf 7084346957107568115856) (lf 53332555817037) (lf 3424613) (lf 7084346957107568115856))) (node (node (lf 401425) (lf 7084401006900703232156) (lf 62129454227497) (lf 10201735192)) (node (lf 14832378013) (lf 99135754527523827993837576) (lf 13577312605488510992464) (lf 15704342582)) (node (lf 58827831861283) (lf 1531274456747122756) (lf 3277077) (lf 16912449636)) (node (lf 828761849185206420) (lf 123709890977949) (lf 3252619) (lf 828761849185206420))) (node (node (lf 29138736029715) (lf 864796144299262110) (lf 131407546245323) (lf 98966247473176)) (node (lf 53328528793625) (lf 129206509461699) (lf 991287) (lf 116561118134336)) (node (lf 90673421238059478307651620) (lf 48934106603545) (lf 3391803) (lf 90673421238059478307651620)) (node (lf 136902151184565) (lf 53332690034775) (lf 10201636888) (lf 136902151184565)))) (node (node (node (lf 1351813) (lf 846779546229620890) (lf 12986944728738332016672) (lf 16912449541)) (node (lf 86871553228934) (lf 13624729795) (lf 139104127639757) (lf 119858042454056)) (node (lf 8338730055520019054755) (lf 6375989319) (lf 16980345020) (lf 123159530176596)) (node (lf 12819226791) (lf 1558297154291458122) (lf 3359067) (lf 12819226791))) (node (node (lf 1679533) (lf 106115557187741) (lf 1603340847951945764) (lf 704519)) (node (lf 120409073901723) (lf 954875284611965060) (lf 16175194319) (lf 128654940913716)) (node (lf 11745435815) (lf 62128917192781) (lf 3547567) (lf 128657491050586)) (node (lf 12148170915) (lf 68725718605909) (lf 3359083) (lf 12148170915))) (node (node (lf 1450129) (lf 9298023808193998979228) (lf 16175145161) (lf 442385)) (node (lf 1302559) (lf 119311039013063) (lf 132507192107217) (lf 17046683702)) (node (lf 129204227498147) (lf 121510599237829) (lf 3162407) (lf 138554169589866)) (node (lf 1515577) (lf 139103053766861) (lf 3391869) (lf 1515577))) (node (node (lf 46731190542357) (lf 11806208975238779568176) (lf 1071986469458690250) (lf 116558433779736)) (node (lf 53330676293661) (lf 1053955576194228418) (lf 136904835801273) (lf 12885721152)) (node (lf 15906218155) (lf 48934106505241) (lf 3473729) (lf 15906218155)) (node (lf 136902151184537) (lf 69825498701911) (lf 12080685108) (lf 136902151184537))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9c39a83710e99 0xe0c1ba872c8edf 0x1c6c1bd871e86eb 0xda21bac76f06ea) (w 0x4f4226437b811e 0xa7414d847e8707 0x14e629c85e28edf 0x153402147718a1e)) (q (w 0x1dd6158870e8ee7 0x125c3bbc2330a21 0x6f411d821a8ef3 0xbe420783a88ef7) (w 0x128424f80408efb 0x1dfe2ed8540893f 0x43c0c0390a62 0x14c629880008f07))) (q (q (w 0xe429ac5350a85 0x1022a6c54d0a87 0x12042438189061e 0x1e1e125849e8f0b) (w 0x1e023c4c3df0081 0x13ca000c001025e 0x14ec2dc412f8862 0x1e2e06083aa8f03)) (q (w 0xeaa261c4c30a4d 0x146a3c6c4f1041e 0x68c028478f861e 0x16fe2f585be8f23) (w 0x124423747938bba 0x4f4231844c8f2b 0x1e6624584708f2f 0x1423cdc169090d)))) (q (q (q (w 0x1e423cec4d30662 0x176c2c347918662 0xc0417882b50b22 0xc343c742f1852e) (w 0x16461c985048603 0x72a3c7c2b10881 0x1174280479f845e 0x16262eb85888f43)) (q (w 0x7dc281454f8a9e 0x163e29e858e8f47 0x1e9600b8015039d 0x17323d3c3b90a25) (w 0x1e042b747a98bb2 0x1eb60fc85068f57 0x166c2b8c5b10ae1 0x17442cc47af839e))) (q (q (w 0x1ece1ad87b18b72 0x1023dac53d0b35 0x14fc2b9424f849e 0x1dee136877a8ae7) (w 0x146a3dbc5e10bbd 0xf1c1ae47b987d2 0x1eee0fe850286bb 0x8a428947bd88c6)) (q (w 0x1f0626885268f7f 0x1eb23e1c1bd0435 0x119c28047c588d6 0x156e2d8855a8f8f) (w 0x16d23e4c4a50081 0x162e2c585b58bc2 0x14122b5c5e10ad5 0x15ac2bd47cb83ee))))) (q (q (q (q (w 0x1f360cf80508ad7 0x165a3d3c22f0f4d 0x14e42b647cf8a72 0x1f2625187c88fa3) (w 0x158a2b0c5d90ac1 0x93428f45638a7e 0x1f5623085008fa7 0x16562ca85e10b51)) (q (w 0x18023ebc341083d 0x74a3ecc60d0136 0xd723edc1bd0476 0x149a1aec019002a) (w 0x6bc0a447dd897a 0x1f860fd85048fbf 0x16e429d856f039d 0x15be23085068a77))) (q (q (w 0x140a2dcc4bb0a4d 0x134402847e383f6 0x17c62f885ed09a6 0x1e223f2c2cb0891) (w 0x1164353478987c2 0x94428f47e78e2a 0x1f9e3f387548fd3 0x1a8a260c4c109d1)) (q (w 0x1c423f5c45b08aa 0x1f9c3f5869908ae 0x1fae18b82bc8fcf 0xc6c02083e70959) (w 0x14ac1388790895b 0x94412747ed8a4e 0x1fbe1a483aa849f 0x96612d803b04b1)))) (q (q (q (w 0x96e14d830b0579 0x20409681f1039d 0x1fc63d5843e839f 0x2dc17782eb0f05) (w 0x55c1d0839f016a 0x1ec41ab415782a6 0x16da3fac43d0fe7 0x144a3b8c43d0ee2)) (q (w 0x124428747f78466 0x14c629985308ff3 0x204299c7b30879 0x10f23fdc2b108aa) (w 0x2041ac47fd8562 0x15062a080388fff 0x732400c2250501 0x1dfc2af480380fa))) (q (q (w 0x1534021455f8072 0x198427e86688a9b 0x1dfe3d485588cd3 0x140a3d4c4910a21) (w 0xacc21e480588ba 0xa9c1b544938926 0xb0c16b48078766 0xabc21e42ab8556)) (q (w 0xb5e1a084dc8587 0x16da404c34109ad 0x14fc2c145398a72 0x160e17f83b08a7f) (w 0x147a3ebc1010fad 0x3dc20f480b87aa 0x203e0fc8502901b 0x106a408c3510185)))))) (q (q (q (q (q (w 0xac41ab481387ee 0x205e0d784d8902b 0x174a40cc1010839 0x11fa29ec2d70a7a) (w 0x1eac3c7481b8862 0x15d240ec12d0396 0xd0420d45758bb2 0x20861c28818903f)) (q (w 0x14a22a7c54f0085 0x14f42d748238962 0x209605983a08a7b 0x144c413c7b70b51) (w 0x20ae1198829883a 0x14de29b85df0a1d 0x10fa2efc22f0a25 0x15b40e6482d8916))) (q (q (w 0x2c0608582905f 0x20ce246850e9063 0xd4a2d7c5b10b5d 0x7321a9c009001a) (w 0xb522b8c59b0ae2 0x17442e742d58682 0x16c61bc881e8b37 0x15fa0abc15708e1)) (q (w 0x91c13b481f8b36 0x20de0e384f2906b 0x30a41cc4c70a4d 0x17642c6483b80e2) (w 0x178c2ec882e8b1b 0x15662ec8558905f 0x10fa2dbc5d90b6d 0x20f622a850f0a72)))) (q (q (q (w 0x14de26b85370b95 0xd5a2cbc5d90b2d 0xac441fc50f0f9e 0x6bc26e4841892e) (w 0xd5c3d884409087 0x74010836a8883 0x211614d82fe8f63 0x4b421e87ab0395)) (q (w 0x152e2ed854a908f 0xbfa2edc0cf075d 0xa861d583ad0542 0x4b41c082b10881) (w 0x6cc26284e88883 0x212613985288367 0xbc3e6484b898a 0x1fd61c087f48f9b))) (q (q (w 0x20d2426c469101d 0xc541a14835849a 0x1bb41148700909f 0xf401f825690a3) (w 0xfac1f4804090a7 0x33c180804090ab 0x1fbc42bc3a90312 0x21661a483db0a3e)) (q (w 0x216e01e803b0955 0x13d627a84f70d9d 0x217636384fd0dcd 0x1b3c42fc4f90dbd) (w 0x218e27e873890c3 0x2186430886589f6 0x12a2433c457102d 0x1e12253c4a7007e))))) (q (q (q (q (w 0x12a61108219019e 0x1444434c7b70b95 0x422436c4d910d7 0x1c8a065c0e30196) (w 0x5ec10c486f891a 0x21c627e86cc82f7 0x862439c3b90a1d 0x142243ac119022e)) (q (w 0x147243bc46b072a 0x14d42b448798482 0x135a0d8c1b10072 0x13f438d453590d6) (w 0x173c2e885ac8ad3 0x21ae1dc871c8b9f 0x152243dc48d0a21 0x7322a4c0390b4a))) (q (q (w 0x5b203ec07d0472 0x152c021423982fe 0x16962f085c08a97 0x17122b6c5d90ad9) (w 0x132423f45c18ba2 0x13aa2e2c2f90862 0x13a2193c4e5064e 0x12122ecc333064a)) (q (w 0x7bc140487d85f2 0x8412d487f8202 0x2116185884484b7 0x4d2065c05d0195) (w 0x7c0994135803e 0xafe01082be8267 0xaf215cc0210571 0x17408542bd8042)))) (q (q (q (w 0x7e00f81368217 0x27a04bc01d012d 0xbc0a1409f805a 0xb6016809c826f) (w 0x42204ec0310f21 0xac01a410980ba 0x17602e8106806b 0x6da083c05f0375)) (q (w 0x17c0dc414380be 0x25600e809480bf 0xd1200ec01d0125 0x1841a3409380c2) (w 0x6e60308342836f 0xaea01bc02b006d 0xc416741bb8042 0x8601087ea8577))) (q (q (w 0x212030c061109d 0x10d43cb4085802a 0xbc600c82f0859f 0xb1a15ac0190569) (w 0x9c09d42c78052 0x21e00a8086804f 0x1e72081c0550205 0x80443b413b8062)) (q (w 0xd1601887ec8687 0x20f21a3c3511061 0x116440e4791892e 0x1e6e21c879a8f2f) (w 0xe22a3c5470071 0x154402140398a8a 0x17442b381768087 0x15162c2857882ef))))))) (q (q (q (q (q (q (w 0x15da2a8c5eb0b3d 0x17842d045678bc2 0x15562eb85548aef 0x10a2a3c5c70a8d) (w 0x12400740438b8e 0x15e62f6800e8093 0x3a011c023001d 0xbc007402b8056)) (q (w 0xc6018800e805f 0x3a022c045001d 0x189c0074047808e 0x167e315800e8b0b) (w 0x3a2d0c649001d 0x18bc00745c78c52 0x175e31d800e8ba3 0x3a2f0c64b001d))) (q (q (w 0x193c00745eb8caa 0x189e322800e8bdb 0x3a314c651001d 0x18dc007462b8c66) (w 0x18ce31e800e8c5f 0x3a31bc641001d 0xc028400f8c9a 0x1600280508007)) (q (w 0xd2003c00700a1 0x6c01b40358036 0x460088578806f 0xaa011c5ef0045) (w 0x17cc2c2401b8036 0x1462fd859e8057 0x171a2bcc6170b41 0x17fc2e845858bee)))) (q (q (q (w 0x168630485d68b3f 0x17aa2e3c6190bc1 0x18742f645d18c4a 0x178630a86268baf) (w 0x18aa2f5c6210c51 0x181431745ed8c06 0x17ce30586328bdf 0x3a2fbc60f0c6d)) (q (w 0x7cc142400f8c36 0x5fc24345fb8202 0xbec15245ff88fe 0x98c0f3827e8c0b) (w 0x7b409681ca8c13 0x18561c6856e8c17 0x75c0ea81850265 0x10230bc08d030b))) (q (q (w 0x18661d183dd0bfe 0x114230dc12d0f3d 0x30a30ec031005e 0x1f442884621807a) (w 0x8bc24b861b0c4b 0x240e086168c4f 0x19a41ec86188c2f 0x7041a684f28c33)) (q (w 0xda406d83648383 0x123424b87528c53 0x7cc0f386788c57 0x1a4c0f486748c5f) (w 0x16c01b462f8c5e 0x16e2198448806f 0x18ce1a5843709e5 0x6fe21c81bf09e5))))) (q (q (q (q (w 0x18de1a0803305b1 0x18ac3ad84910ea9 0x18ee21e85788c57 0x30a31ec4910879) (w 0x9ac364464181da 0xee439f426584ca 0x3c4016426b8e92 0x121c2ff816a805b)) (q (w 0x1142078c04f0656 0x3a408446458282 0x1b5c24886d48c93 0x175c27b85ec8c97) (w 0xcfc19c854c89ef 0x12a60b484a88c9b 0x193e131822904fd 0x1d120adc15b0905))) (q (q (w 0x19463a8873907ee 0x19561fc83ff0e55 0x195439d84030e59 0x89430544038ca2) (w 0x195626387308ca3 0x1e7635c83f70d6d 0xa9418c83170a35 0x94424f42a58602)) (q (w 0x5da3f5c51b0a3e 0x16fc0ab4177892a 0x7fc28241578aa2 0x1cbc1fb873c892b) (w 0x93c28e47ed8e8e 0x1fac1f583e9093e 0x20761a082d88fd7 0x12522aac5550071)))) (q (q (q (w 0x2dc3c14495871e 0x6a40a98176816f 0xb5a0bbc12b044e 0xcc415d41a9835e) (w 0xcc60ff850a844f 0x142e1b883790e11 0x142c38f83730e1d 0x20c606e83ee8a17)) (q (w 0x1c4a41ec59506ad 0x17ea427c75b0682 0x43401345fb835e 0x72a013c149028e) (w 0x9fa086c22b0252 0xcec20d4147835e 0xd0425984d68457 0x21de14a82c68677))) (q (q (w 0x106a440c3850ffd 0x1e3a441c3410712 0x1ebc440478f88b2 0xa6c2ed47af8102) (w 0xe3418c82b90082 0xf6c3d8836706d6 0x19022edc1890692 0x10418083af00d6)) (q (w 0x1ec442c85db01b2 0x147c28d81890692 0xcac42245db87b6 0x216624f851c8f63) (w 0x147c28d88570755 0x2216096844290af 0xba443c03305b5 0x732444c0070006)))))) (q (q (q (q (q (w 0x222e040887f0ad6 0x1fa2446c3950fa9 0x7fc33c47e987c2 0x1ccc2598730911f) (w 0x110e15884429123 0x1b7a2b8c57106b1 0x222a449c70704c6 0x45c0b5488b844a)) (q (w 0x1d2c2598748912b 0x4c3ec80a2912f 0xe3c3404013802a 0xcde19b841e8fb3) (w 0x1072115c3cb0455 0x175a44cc5e70b5e 0x1402845d7800a 0xf3c2a385a29137))) (q (q (w 0x168e1e3886a879f 0xc00380050b3d 0x404140465d8cba 0x8b4401486b8452) (w 0x9440e8638845b 0x21dc16d40258052 0x15ea401c03305b2 0x1ac00e481d8ace)) (q (w 0x10c2ae4877819a 0x3b41d740438206 0x157605a83a08207 0x157244ec43909e5) (w 0x40c1d4455d8776 0x3de07b854c8207 0x15ba2d3c5510b4d 0x7bc445456f872a)))) (q (q (q (w 0x193602c864c913f 0x22862ef88270835 0x1a62451c7d10bbd 0x125c3a348a58682) (w 0xcfc18384d6914f 0xcfe43b836a860f 0xa6c454c30b0571 0x7cc08082829157)) (q (w 0x6ae0d584dc915b 0x8ac20f83cd01ed 0x3de1a083891106 0x141a115c3891005) (w 0x16dc21f480388ba 0x115c096882c915f 0xd241e88366905b 0x22ce0c482569163))) (q (q (w 0xc4428082e10125 0xdb42178429064a 0x15142f448b587c6 0x17742a8839e8a8b) (w 0x14c16d8664916f 0xa9c1b2405380b2 0x1996158875685b7 0x1dca03bc0770399)) (q (w 0x171a070c31f01c2 0x1f6a18fc433086a 0xefc2b841f583ea 0x150c07047db845e) (w 0x49c00040298052 0x1400185e08003 0x36445a40e18cde 0x3a402e40d981aa))))) (q (q (q (q (w 0xc54213842f0516 0x147c0c480d90082 0xa1206cc3e30a36 0x172a07dc23701f6) (w 0xa1643382378b6a 0xa2e22b84b3087a 0xb6e27682db0879 0x8e2337c12d115d)) (q (w 0x1f0e3e1821f0336 0x22d610d817d0441 0x220245cc3770ffd 0xc6402048bb876a) (w 0x147c28d82490496 0x146a45ec5db07b6 0x215402088bf8632 0x102460c2490496))) (q (q (w 0x752461c25304aa 0x13f430748c5811e 0x3a6074810a8c1f 0x9da301c60f0c05) (w 0xcac1d7460f81d6 0x2326136852a918f 0x4043ff85950839 0x42a3ffc3710b2b)) (q (w 0x232e05880ad01ca 0x9fa466c3910fa9 0x115c0d788af0afa 0x6bc30448cf825a) (w 0x23462f185108c13 0x1412312c6250399 0x3f421048d38402 0x235e0b3848091ab)))) (q (q (q (w 0x14aa46cc3f70b61 0x2043ed48db880e 0x2376206852a8fb7 0x114246fc34906d5) (w 0x4b43c748e1826e 0x119e23385088f1f 0xcda284c12d0f21 0xe142b8433787fa)) (q (w 0xff61198081078e 0x27a2b8c4630a0d 0x98c40040e581ca 0x9cc110480183c2) (w 0x68c13c48e382ce 0x15ec3db87f691cb 0x6bc1a084da91cf 0x23a61df835889b7))) (q (q (w 0x15ea475c40b0a4d 0x9fc28888ed8f6e 0x23c627c85f691df 0x1e3a479c38b0a09) (w 0x10aa3c7c2b10f66 0x8d428844df89be 0x131c294449b8936 0x10c426588d68f67)) (q (w 0x228e451879e91af 0x1e0a3c7c0810f1d 0x2092c12b024a 0x145a000c2b3055a) (w 0x23c42e842b38466 0x7640fc81328a2f 0x131c228478383aa 0xbc01888f18862)))))))) (q (q (q (q (q (q (q (w 0x34406248f58c06 0x23e606b810891ef 0x23ee12680d70a3d 0xae247ec38d0fa9) (w 0x34410e48ff8632 0x180c3c3490181ba 0x127e301849e8f0f 0x1023c2c6030f09)) (q (w 0x180c3c440418c06 0x93e301824e8f13 0x12b23e4c6030f91 0x180c42a44ad8c06) (w 0x1876301861c90ab 0xba018c6030061 0x180c024402f8c06 0x11630180448093))) (q (q (w 0x11a30cc6030c31 0x180c25440478c06 0x222630188888953 0x36242bc60310ad) (w 0x180c3f540d98c06 0x216630188588fd7 0x2302461c6031185 0x180c45e48c18c06)) (q (w 0x6b60d6854c8c07 0x22f607f83c90839 0x1400380030b09 0x231c3f746578cae) (w 0x1c2f648c78692 0x198633080050006 0x240e269826f0a51 0xb0a482c2710a55)))) (q (q (q (w 0x4fc22542c38932 0x127c12a851e8933 0x146c12587c8920f 0x122c3fe49098a3e) (w 0x1eb623187ac8ffb 0x242e12182450081 0x1212486c1bd03a6 0x1dbc454490f82d2)) (q (w 0x2446245846e9153 0x116409687f10ca1 0x244e04783668fe3 0x27a48ac3b30b61) (w 0x1a605880af00d2 0x14a204fc29d11fd 0xa7415c4917888a 0x135c11b843c9233))) (q (q (w 0xeba48dc3410562 0x11543fe491d8182 0x247e14e82bc8ffb 0x1dc241fc48d107d) (w 0x8cc0e64771892e 0x2486248843e839b 0x14ca491c0c1043d 0xea2492c2b108aa)) (q (w 0x2540ec492785f6 0x24ae11485109253 0x116c01981f30fbd 0x1e2e1a8878a8fbf) (w 0xff20d3c1a70359 0xe3c40141ad83de 0x221c21d82d687fb 0x15842c6859b0292))))) (q (q (q (q (w 0xd0420f85ab0b5a 0xcc0f98101035e 0xf1c3b8414988b2 0x118c281443b8562) (w 0x24be1368528925b 0x2346119866f11a1 0x211a498c2470a41 0x166c421484783c6)) (q (w 0x24d6100892c9267 0x197249bc119026d 0x8bc28849398466 0xe0e15d83829277) (w 0x189249ec2290c11 0xd4c2794625845e 0xcee22d833a927f 0x250611981e10395))) (q (q (w 0x2222120c2410a3d 0x19a43e64889800a 0x1c002861c8f9b 0x1f944a1c6690006) (w 0xc00385ee8fcb 0x1b2a4a2c669000a 0x7b43cb49479082 0xc7e218831e8f2f)) (q (w 0x243a44ac1991129 0x10d4322490f8872 0x3c619980f08c8b 0x10a19bc379066d) (w 0x5c000404380aa 0x5e00b81248003 0x233a092c4550875 0x115448d443b83da)))) (q (q (q (w 0xfb401e83f0919f 0xa2e245828a87db 0x22221f8c5a30a1d 0x246e0d088898cd2) (w 0x1400380030bd5 0x133c29449498cd2 0x16561c285949297 0xc261908309036d)) (q (w 0x1cea4a6c1630431 0x168e2d1871f077e 0x1154158838105a9 0x7a4131886a85ab) (w 0x1ab433b86af129f 0xec1f949518d62 0xea406880c292a7 0xdc440949558762))) (q (q (w 0x255e18682fe9027 0x109a4acc2fb0575 0xdcc420495b8126 0x2576269852e86e7) (w 0x257e194829f05f9 0x241e33489070a35 0x120c21c819b02d5 0x6740b5496188fe)) (q (w 0x4da0b5c48508fe 0x13bc226805b0342 0x19a4003889a8343 0x19a424f84809137) (w 0xb941ca803492c7 0xd6334846105ce 0xb96219843500a1 0x24aa4b2c3c70ff1)))))) (q (q (q (q (q (w 0x61c0ed48ed91da 0x37412e49678312 0x242e334890a84bb 0x10a421683130125) (w 0xc6418d836a8127 0x1c2eb442989da 0x61c0ec442d8cd2 0x175e33488c30a3a)) (q (w 0x35c46284f106cd 0x102462c08f01aa 0x25a633483dd07b2 0x1c0028031089d) (w 0x25ae33488890006 0x23da4b6c2cb089d 0x23de10f821901d6 0x127a3c3c6690f0d))) (q (q (w 0x19a43c2449f8cd2 0x10633480408f0b 0x4ea04ec6690139 0x19a43c4413b8cd2) (w 0x93e334824e8f13 0x1f221a2c6690689 0x19a425647c98cd2 0x21563348854895b)) (q (w 0xa003c669000d 0x19a400240038cd2 0x12a633484a8800b 0x215a2edc6690bb5) (w 0x19a406c48578cd2 0x1fae33487ea81b3 0x230a42cc66910b1 0x19a446048c38cd2)))) (q (q (q (w 0x180e33486029183 0x2432484c6691211 0x57410c46698cd2 0x1536175854c82bb) (w 0x243612582490081 0x8f611f823d0081 0x147211fc4d30a51 0x5940024187830e)) (q (w 0x144424b872e82cb 0x9c446e496f8452 0x112c113844c91bb 0x146c25188c2844f) (w 0x6bc45644a38a3e 0x25c62308502915b 0x25ce41687ab0c35 0xed4158883d1025))) (q (q (w 0x146c1f488c29027 0xe343e3483d8a3a 0x25d61f1851e8f8f 0x15ae13f856b0395) (w 0xea405e82f50081 0x14a217ac3490fde 0x35c020497784e2 0x7f4146828f036a)) (q (w 0x17c24e816c836b 0x240410d81910386 0xc6c0c1804101a2 0x7141ea80c49203) (w 0x87410c80cb01c6 0x35c0ff804102fe 0xc6c4808291051a 0x240626885288523))))) (q (q (q (q (w 0x149a4bcc43309e5 0xc8c15d497b865e 0x23fe47f836a8647 0x17da4bec7b710e5) (w 0x25fe0038003000a 0x50a436c1af10d9 0x260627484e30306 0x25b201cc5890071)) (q (w 0x10d4279458989a2 0x260e232858892db 0x26161b486290039 0x82a4c3c4c50a51) (w 0x8bc49d85458a8a 0x1d9431b874e9313 0xa1231bc6a90d1a 0x17b2142c82d0916))) (q (q (w 0xb9a2f6c4350866 0x67c09b498b84b6 0x2d605a80b6931b 0x20fa021c0c70085) (w 0x131c29740b7877e 0x231c42283ae818f 0xd3c493498f8692 0x26460cf8278924f)) (q (w 0xcf40648175079d 0x136426b85110a1e 0x1b6c27e87348193 0x103c3e0417589ea) (w 0xf3e1e3883e867b 0x1a0239ac53f0b79 0xe16396871b070a 0xdde1b883770d09)))) (q (q (q (w 0xddc33f837d0e3d 0x11840dd4377870a 0x19fe1e38746870b 0x1a1a41fc33d10c1) (w 0xf3c3a641ad835a 0xf3e3b1875d0e4e 0x1d9c39983ff0e95 0x1d3627a876a8e4f)) (q (w 0x1c823aec40f0759 0x464279467f8cfe 0x8bc423476388a2 0x1d9435386d90922) (w 0x1d9e3ad86ef0eaa 0x30a3b5c2e306cd 0x3ac1d640cd819a 0x340dd484781e6))) (q (q (w 0x265629f88ac9327 0x211c00281a30c89 0x20fc4c982dd04b6 0x68c0cd84809327) (w 0x1d7c2458764932f 0x9cc13a80049333 0x47e0b1811e9337 0x1b6a4cec439132d)) (q (w 0x13ee3a684f509f6 0x1b6e31589990ead 0xae401e80c3131d 0x12c4c9800d0012) (w 0x266416e86449333 0x6bc37f49998346 0x26664ce8998933f 0x267607980eb0fdd))))))) (q (q (q (q (q (q (w 0x1b644d0c4fd0e65 0x26744cc80049347 0x25b241fc83f1326 0x264c1a489998386) (w 0xa640dd483f907e 0xc4415f499385ba 0x2c31049a585c2 0x14424d3c1bb057e)) (q (w 0xd4402349a98c56 0xf3c3b449ab869e 0x1da62308174879f 0x11424d3c04b134e) (w 0x269c1d749ad853a 0x3324d3c25b1356 0x20fc4d340cd80d6 0xc31082bc934f))) (q (q (w 0x1fcc31e4621800e 0x15e41b883c70c7b 0x17cc2fb80e10b8e 0x1c0018949080e) (w 0x1223aec75d075a 0xea43f9c34f06a2 0x18843ae49af881e 0x9ec12d89af054e)) (q (w 0x146c12d884708a6 0x11423aec83f134e 0x304023829d1326 0x68c0cf89ab075e) (w 0x1d763ae825b107e 0x198633084fd12fd 0x96c42389a7935e 0x10b627a842c9357)))) (q (q (q (w 0xe0439649af8006 0x238623188e09363 0x1d7441f89ab10c1 0x26ae3b582b88ebb) (w 0xd241d4830b0536 0x1d744c780eb019a 0xb8418881b89367 0x262631589888623)) (q (w 0x1aec35881490ced 0x1b0435e86b30d22 0x1b84119843a936b 0x18ac4c486eb0d2a) (w 0x1c5c24587f08c57 0x1d5c3af87050d52 0x26d43b3862b0de2 0xe3c27f8463030a))) (q (q (w 0x5d41b3836f05c6 0xa9c229804700e2 0xa644d640718166 0x9bc27380710c57) (w 0x3ac0668261032a 0x30c01e89aa80e3 0xc4403880070006 0x103c29284070f9a)) (q (w 0x3ac06689b307ea 0x1d741a4883f131e 0xc4614c82ba80e3 0xc42273c7f10d55) (w 0x162c44342dd85ba 0x146c03888608b17 0x211414d804880e3 0x1d9e27c897e8d57))))) (q (q (q (q (w 0x11a3f8c273134d 0x9e447289910c56 0x304355899d0fe2 0x1d74038883f131e) (w 0x1d7613688608c57 0x9da038c0710c56 0x13d41e7462b809e 0x82e112820a879f)) (q (w 0x17d227ac6370e2d 0xd4448e40138026 0x18de001832b0beb 0x1aae3c586ab0751) (w 0x56e0d1815b12c1 0xaf4276803f02d5 0x96c3108007075e 0x1fc601f89608c43))) (q (q (w 0xea40788333123e 0x211c0ad86210fe6 0x10c44cb462184b6 0x3343b547f380e2) (w 0xd241d483ab1156 0x22a43f882b8923b 0xc01888f08fe3 0xd243be87cd000e)) (q (w 0x20fc0388621133a 0x24640b5477d8fe6 0xebc061803d0076 0x1d9c2e8416b9156) (w 0xd240b582b70092 0x1c4310899d0efa 0x1fc20b5c7f3107e 0x231c19980cd0ed6)))) (q (q (q (w 0x24740b5800b0006 0x1c4310899d0692 0x12120b5c7f3107e 0xea41d684ed042a) (w 0x68c3b780468c43 0x13b410a83ae8ecf 0x10b223fc47f0906 0x1c0dd804908c2)) (q (w 0x18843b3847f0666 0x20fc12d88470bea 0x23d2216c16b00e2 0x1c40b5878b124e) (w 0x13e42e8447f907e 0x249c3c585f708fe 0x11fe0b58071107e 0x103c16e87cd11e1))) (q (q (w 0x10b44ce847f00e2 0x85421884848c43 0x1d9e1a488ab075e 0x20fc3b382b70a2d) (w 0x11fc3f9863700e2 0x1884216899d02d6 0x5ae48581d880e3 0xade06880eb0185)) (q (w 0x149420787cd08a1 0xadc1a783b101e6 0xafc23084fb0016 0x96c4c98021123e) (w 0x149a216c071062e 0x21141d8447f8346 0xec228bc04d01d6 0x211400182b7856e)))))) (q (q (q (q (q (w 0x1c423f87c10a2e 0xae223fc42d0692 0x5d44d6862188c2 0x149420782dd0f9a) (w 0x1c418b847f01e6 0xada31bc4fb08ff 0xd2445582b90016 0x1c418b842d0ecf)) (q (w 0x9ea31bc63708c2 0x18dc0798415009e 0x1c421683d108fe 0xc5c3b382be84f7) (w 0x1bac3df86fe857f 0x3c3b88578885b 0x1ac223fc9490006 0xafa31bc22f0452))) (q (q (w 0x21f215fc0710ed2 0x57e0af80050872 0x247c00680f1000d 0x11fa078c3170042) (w 0xf6c07983b3081e 0x11fc2e2841488ff 0xa9c22982b908be 0x25a40af83d1062e)) (q (w 0xe8c0ad80f301e2 0x3c613d8071057e 0x1dbc0afc333000d 0x3cc1d1815b01e2) (w 0x3c6038827b057e 0x56e06d80dd03b1 0x9ee36088330d7d 0x10215fc047135d)))) (q (q (q (w 0xbec15b43a387ae 0x1b6215bc34f0016 0x5aa1ebc6d7091a 0x13f436e416b837a) (w 0x145a3b3c73708ff 0x84c279451781e6 0x103c00347698762 0x3cc0af476b84e6)) (q (w 0x265c3b782150762 0xa7414d834f090a 0x66c0ca818a82bf 0xc5c31081748edf) (w 0x7dc0ea407180e2 0xd3c3b5876883ab 0x145c14e829b10c2 0x3c4038815f069e))) (q (q (w 0x3c64a886ba80e3 0x10b428987f910a1 0xa7600180c282bf 0x22ac15c83170751) (w 0xb8c1708426885b 0x185c07280ac85c3 0x3b406640ad8162 0x188627c873081cb)) (q (w 0x3961d480e5075d 0x9a637082690d8d 0x21121e7c375079d 0x1da629783a9065a) (w 0x1df603887b309f5 0x1fc64a186450c39 0xafa3f9c99f0d45 0x8cc37042bf881e))))) (q (q (q (q (w 0xeb4071842a907f 0xf1c37240e38812 0x1bca422c6f10dd2 0x163c2e9487d9126) (w 0x18dc41f86ae9127 0xebc081883a907f 0x7ec04a483b89e2 0x1d2a04ac1d903a6)) (q (w 0x1c6a0e9c765078e 0x766285870b1362 0xd2441d891709e5 0xae40dd803d062e) (w 0x5d403884611156 0x20ee1c987ca8a17 0x24a2285c50b10c1 0x7d60de823b03ea))) (q (q (w 0xeb208fc11f0009 0x109a204c0bf0812 0xe9c2794427880e 0x10d400281630442) (w 0xa2c2f743a7837a 0x171c2bc800f0517 0xb8420283a700a2 0x119422f82a70e9a)) (q (w 0x17d408881f485c3 0x7d60de823b0432 0x8640fa804702d9 0x1df421382e10476) (w 0x96c2fa81bd0812 0xf428589a500e2 0x7d60dd82bd007e 0x1c415387b3079d)))) (q (q (q (w 0x117c285893103ea 0x1c8a0fac4fb0376 0x11840fa42e1878e 0xb8c0dd41f58376) (w 0x25b20fac02103ea 0x23427b83a7837a 0x7d41a483670a16 0x13dc1a483a6880b)) (q (w 0x101417188ab0bea 0x17421d3c50b03ea 0xc7c2bc800f0516 0x13cc4b687cb00a2) (w 0x236c046845d08c6 0x1c4153838b1162 0x7d41a483a7037a 0x162c31d428b8a16))) (q (q (w 0x161424b83410712 0x16842bc85eb0bc2 0x118c4b6800f00a2 0x244c046846108ba) (w 0x6f4153845306ce 0x7d41a483a71262 0x4ca145c28b0a16 0x13cc01f811508c6)) (q (w 0xd8427f82b903ae 0x6f41d3828b05c6 0x4560fa83490a16 0x25a4485817b02d5) (w 0x7d408a831706c6 0x4562858071037a 0x1c920b5c23310f5 0x236c1e7417b83a6))))))))) (q (q (q (q (q (q (q (q (w 0x117c03882a70f66 0x74e27d83490376 0x171c2f784b10509 0x74a0fac00f00a2) (w 0x74e1a483850a36 0xa2e27981c3057d 0x10d408f84470fe1 0x13bc145411f89ee)) (q (w 0x7c27d840f023e 0x11942fa81030752 0x6ec12d8993007e 0x74c2858115057a) (w 0x1426987f0803f 0x103c16e84f7086a 0xccc228411f8ed2 0x47c27d41bb865e))) (q (q (w 0x7c4c780bf0182 0x7e0e9850b00e2 0x74c27b81c509e5 0x47e00f850b0862) (w 0x1412dc0bf0441 0x235c08f81c302d2 0x142c038801f0b8a 0xc2c05e8040803f)) (q (w 0x22aa08fc3a90756 0x85c279428b88c2 0xa2c1d78431090a 0x85e285801f03a6) (w 0x17942e5833b0191 0x16d42d0805106aa 0x118423183850f02 0x1744259848d0c76)))) (q (q (q (w 0x4401585eb001e 0xa9c22983990b8e 0x12028c7b10bea 0x8640b1811d0376) (w 0x117402881c310ea 0xa3a028c7b10206 0x74065836709fe 0x17cc3bb85ef092a)) (q (w 0x1dc43c083c70bca 0x3c24685790c76 0x167c2f585e108ba 0x1200ec4530b8e) (w 0x103c00e81c3129a 0x40c05e805111b6 0xa9c3d885f5075e 0x47c0e1815c803b))) (q (q (w 0x1c4290801d0d56 0x7c0e9850b022a 0x14e431d401d842e 0x117400789a9091a) (w 0xa9c22985c70bd6 0x1cc2028c7b10bea 0x32636b80bd89fa 0x88c00f896d00a1)) (q (w 0x85c3d883af041e 0x146c285801d03a6 0x1aac3c6896c803f 0x142c10b801d003e) (w 0x4dc0dd401d83a6 0x6640ce8450803f 0x32e170874880a3 0x103c08ac23f000d))))) (q (q (q (q (w 0xd3c081807110c2 0x452081c01d0536 0xea208ac40f0822 0x741a7829b0206) (w 0x40e2d785b0803b 0x1b5208ec66f0bc5 0x576397811f89fa 0xc5c23081150571)) (q (w 0x21840388175003a 0x1c7c1a08708803b 0x6ee132887c82c7 0xd3c00380bf0761) (w 0x74e4498886817f 0x74038852b10c1 0x1c601f8952803b 0xe8a107c8b512d1))) (q (q (w 0xc341f9421787a6 0xec44b4821701ba 0x3043c588b50436 0xecc17483a8842f) (w 0xa2e4b4836a84cb 0x130a14dc1c51245 0x8bc10442b9881e 0xd24048828a8413)) (q (w 0xafe1a4837a8517 0x135a16ec22910d9 0xb863ad8749109e 0x1e52171c59b08de) (w 0x16943db87f904ca 0xc5e096892084cb 0x226a19dc4370c09 0x15c14143618006)))) (q (q (q (w 0x25a417a405780aa 0x85e0e2821685eb 0xd8e21c81c30951 0x15602c80550841) (w 0x38202cc34906c9 0x20441d640e1800e 0x66c10d437b8752 0xe160e1821e8437)) (q (w 0xbd21d1c96712d1 0xbec02342f58bfe 0xf3e0608048874f 0x237a1e9c7870a3d) (w 0x230c18c830f01ca 0xd2428f851b048e 0x1ec000431987b6 0x1bf43df86e88003))) (q (q (w 0xcee1a7833a80f7 0x1442145c03b0515 0xd8c02343f38c6e 0x259437e436384e6) (w 0x32c248892b0dee 0x32e0af88450cfe 0x101637f892b0dd5 0x102614e80070b05)) (q (w 0x6140eb813112d1 0xe94107418591be 0x140038578841f 0xbd617c82f4884f) (w 0x111e3f780cd11bd 0x1fbc46f80eb0199 0x117e18683b0819b 0xdea10bc351042d)))))) (q (q (q (q (q (w 0x2ba232c03d0636 0x9da057c0e701de 0x220433c44a98ede 0x13de36986cd0d5a) (w 0x1b8227dc04d0c55 0x142e3778695102e 0x8a449582630a89 0x15162df85c88a43)) (q (w 0x215a000c0830001 0x1ada041c34907b6 0x160e34e86f90f2e 0x23c0fd838f0159) (w 0x109e0018426815b 0x162e34d82dd0ded 0xd241e8838b06c9 0x124023840887a3))) (q (q (w 0x7b445145c5808a 0x5ec3608703025a 0x1a4a2e8c6ef0d4e 0x21bc2c5460589fa) (w 0x78c0f886788b17 0xc54071846483c7 0x202c28d88c3061e 0x38c1bd446587aa)) (q (w 0x1fa41278301062a 0x10aa071c80b07aa 0x35415083ad0642 0x230c0c340cf819e) (w 0x1ac20c3c3df0f12 0x93e35e869110ce 0xa8635e848b0d7d 0x1be434e82850e61)))) (q (q (q (w 0x1a02190c72f0d6e 0x1c6c39686f9113e 0xc4c275437b8dce 0x80428343ad8636) (w 0x10ae200877287bf 0x19ea0d6c1ad0d79 0xcc2315c1e103ca 0x21c438d463b8726)) (q (w 0x19fe27d852e8cdf 0x19da3a6c2010a05 0x22e20f4c62b03d2 0x19e22efc5df0f9e) (w 0x1b3435686d31116 0xdee1bd86b68ed3 0xc9e27583270371 0x95a3b7c48b119d))) (q (q (w 0x6240718853019e 0xf54232880b0a36 0x1c043b786f4819f 0xc3c25540e38dfa) (w 0x119619782ba87ab 0x7a202cc3db00b1 0x8140dd41e984fa 0x12ae079876a8377)) (q (w 0xd8a15bc2b7124d 0x340d04363899e 0x1dae1c3878e8343 0x175a3bec1bd0f85) (w 0x146414845d7807e 0x146621a87628523 0x257a06cc38b01b1 0x66c2438997061e))))) (q (q (q (q (w 0x3cc3e684511286 0x101c218840b0a52 0x21e23b1c4c70a4e 0xe240a442918522) (w 0x1e361b888128293 0x1d323c7c3950a01 0x8942c1474d88d2 0x142f945838e16)) (q (w 0x1c00285a08f2f 0x1c3cb47b18006 0x13f436f47978006 0x7fc1ca84668f87) (w 0x1f3e137894a88cf 0x186274806109c9 0x22623f4c4fd0d59 0x11ac28147ef8202))) (q (q (w 0x13f436b47f183f2 0x10dc17d84869017 0x59e267816706c6 0xf7a05fc2fb017d) (w 0x9d44a242fb88d6 0x304471436384e6 0x10720b3c167038a 0xf2c0d340fd81fa)) (q (w 0x9d429543df879a 0x22d40b648118822 0x1e24098809482db 0xe5a098c00907c2) (w 0xa421f0c50103fe 0x20bc28941b5836a 0x97e0c4825e8523 0x1b5436b848b0db1)))) (q (q (q (w 0xa8615086c09027 0x38e38180e30dfd 0x1b2436c82850d25 0x1a42422c6ad0dae) (w 0x219a436c1e103ce 0x524352486f8916 0x1d243ad87130d12 0xac40e984da90e3)) (q (w 0x1c4c34486a5109e 0xa1435441d38eb6 0x1d7c36187050eca 0xec44ab83aa909f) (w 0x1c3c3fe874890eb 0x227243dc7470e96 0x65c0a148818386 0x87a445c4eb09c6))) (q (q (w 0x1fe437f421b8436 0x1d9446787169127 0x11a428148998eae 0xec257446983fa) (w 0x78414844af807a 0xa463e1873883c3 0x1b2244dc4fd0e6d 0x228e37c889d89fa)) (q (w 0x22a613a82730cc1 0x1a922c8c1fb0b21 0x17342f188171066 0xaec017844c9163) (w 0x22d623182bb059e 0x231e226891b0891 0xc400d830905cd 0xea63c583a90d56))))))) (q (q (q (q (q (q (w 0x50408b825b12d5 0x225c3a8425b8896 0x233e2598722912f 0x13ca221c4430e25) (w 0xc422648df837a 0x27422548e3805e 0xd1a04ec8c70f9a 0x13413c434788be)) (q (w 0xd1c3c54279809e 0x248422140c18182 0x110e27c8890868f 0x1cca22fc8cf0e49) (w 0x213c3ab43218642 0x6640ce844a8f17 0x108e2118500833b 0x64e0cb81930895))) (q (q (w 0x11220b6c16d0441 0x5b20cbc32f0666 0x8860258045038a 0x22a23e6c48b0875) (w 0x218446d84070f82 0x13441668448909f 0x2744ae8006859b 0x6da448c8e3059a)) (q (w 0xea401082e70626 0x113c258876f0b42 0x17cc0238049084e 0x1784018802f0036) (w 0x10cc218831f001e 0x213c430889109da 0x6de3e08860805f 0x210a017c02f000a)))) (q (q (q (w 0x9cc4ae43a990d2 0x17cc3e080028be7 0x1dbc2e348cf90c2 0x1ec400784b1098e) (w 0x3844a18797084e 0x21842f981b7000e 0x149a0dbc84f119e 0x118443081b7088a)) (q (w 0x6dc3e08004836f 0x21842f988cf005e 0x11c164805a805f 0xbc207866109a6) (w 0x1dbc18f405b90c2 0x1ec400788e30962 0x3843cb896b084e 0x134c42441b7800e))) (q (q (w 0x16c20781b7088b 0x16e4278861005e 0x144cd84d304b5 0x15ba0dbc4350386) (w 0x1114001425b83f6 0x103c0db805b119f 0x210a02dc861005e 0x122c3fe81b7846e)) (q (w 0xd0447885c711c7 0x1ec41b0800f0062 0x22243cb8945084e 0x213c222800701c2) (w 0x11842318453081e 0xc6430802f00b6 0x1415d84d30c89 0x5243464645801a))))) (q (q (q (q (w 0x1c1435487170e9e 0x19144678030909f 0xbc207805b08c2 0x103c330402f90c2) (w 0x9b4464823f0063 0x25aa017c02f10c2 0x212c15c805b897a 0x2044430802f08ba)) (q (w 0xdcc389402f90c2 0x12621b9c4b30e62 0x104448244998996 0x16e22e805a8967) (w 0xd04416823709ad 0x2416253801c91eb 0xcf448184b30cc1 0x246e2bd894e922f))) (q (q (w 0x11ae1c6846b0a01 0x20da48ec4fd0e5d 0x21d4005800d0546 0x9dc29280eb0762) (w 0x20de1c788d28547 0x27e455809f090d 0x15b429f81cd01e1 0x1f12078c5e30bd2)) (q (w 0x13f436941cd871a 0x141a48fc72d0f8b 0xe3c0fd82bf003a 0x244c04781fb0746) (w 0x18ca15fc38f0692 0xe8e005800d038e 0xf7a489c4570ee1 0x107c21082d70802)))) (q (q (q (w 0xd042d485cb066e 0xf7e41782b2866f 0x42c06980d706cd 0xc003801a81a7) (w 0xec421b83ce8037 0x103c26682f905ea 0xb6c1d987f88217 0x42a16dc5b50f6e)) (q (w 0xa64216410b8692 0x1b0411981e08533 0x104400341e18db2 0x47434a42f5881e) (w 0x47631282b30dd6 0x4b417cc2250ad5 0x1a742d8869886cf 0x7b408e43cf8d42))) (q (q (w 0x20b445286a0823b 0x135c26c824f0fe6 0x3a127c7e705c2 0x34c03444018292) (w 0x1edc159827a81a7 0x22c42db824f0b96 0x142434b424f8fce 0x9ee37f86f50d62)) (q (w 0x78438142b3849e 0x12c43c582b303c3 0x1d406980af0a5e 0xda436d80370766) (w 0x200c2b8805906ca 0x245c1a4838f057e 0x8cc1ef40af91e6 0xcdc16d86bc81a7)))))) (q (q (q (q (q (w 0x1acc35f81010712 0x18b42fe865b0cee 0x18bc06986bb0d6e 0x1cd4416427b84f6) (w 0x1d5c34686c3115a 0x1c143a786a90ebe 0x7843b2427b84f6 0x85c279826104f6)) (q (w 0x245c36d8985038a 0xd941d987e700b2 0x9ee1a4836900ea 0x16842f587910af1) (w 0x10cc21a8121001e 0x9ec46f86690c2e 0x1641b283b307b2 0x23cc1a488030ae2))) (q (q (w 0xa14007427b815e 0xd8432e84b10b8e 0x3042138007128a 0x204429585271336) (w 0x17cc48b8349067a 0xdc0748068850b 0x2bc2b886290822 0x23cc48b8349071e)) (q (w 0x13743bf80a2815f 0xd04019809b0916 0x15e40d781e700ea 0x16842fb85850bde) (w 0x17b40c285e1001e 0x6f4219831f05ca 0x1f9c14288df0c2e 0xd244cc88f3122e)))) (q (q (q (w 0x2bc13d892d06de 0x10cc232409b8fba 0x10043d840a3889e 0x195c4a280e106c2) (w 0x103c1fa82f5084e 0x9ee22281858822 0x233c1a48999122e 0x24b44798411081e)) (q (w 0x16a159c0af0136 0x103c20882b31096 0x25e4023409b8136 0x1aba159c185038e) (w 0x21c407883f302d6 0x1b6c317815d109e 0x79431240f19346 0x1b84364867b0d62))) (q (q (w 0x25a41b5807501e2 0x1b6c25384a90ece 0xc2ed823f04b2 0x245c1a481350566) (w 0x103c208864507ea 0x3e407f864c81e3 0x4c012841d0836 0x179c2ac858d0b5e)) (q (w 0x4e0af891f0bc6 0x4c09ac84f0ead 0x228c3f389a30c5e 0xebc1d9896902de) (w 0x8fc0cf8451053e 0x6341b789170692 0x11c18c843309a6 0xa2c30b8641030a))))) (q (q (q (q (w 0xfd404d88f301e2 0x103c208892d0c8a 0x1b8a009c917015e 0x6bc16b86cb127a) (w 0x166c2d7853f079e 0x247c2f285e70bd2 0x40c37a40f182be 0x3c42f386fd0df2)) (q (w 0x268c078c13502be 0x1641b286db0766 0x23cc1a487e70026 0x2bc49683f50136) (w 0x10cc15d4013922e 0x40e2698526815f 0x134433f41358812 0xf741ec813483cb))) (q (q (w 0x245c0f28349088e 0xb843ca86a2826b 0x17942cd85c1102e 0x2442145c7e702be) (w 0x1d7c3ab88170a8a 0xec4174828b0d52 0x14ac29380eb0962 0xf6c36d89a31146)) (q (w 0x245c47983490766 0x201400981350fce 0x33429541358136 0x4c04d8135019b) (w 0x253c3714013900a 0x1a1a04dc6cb0cfa 0x135c21084550202 0x26e48f809b0682)))) (q (q (q (w 0x1bfc37a84551011 0x16bc29f809b0dfa 0x17942f385e90b36 0x13f4385409b82be) (w 0x24b400941358d96 0xd7c2fa827a8027 0xd244cc88ab122e 0x23cc4cc86ab125a)) (q (w 0x2014282835f071e 0x241213dc3490026 0x201413d85030bb6 0x21244b540138026) (w 0x5b40fc833e84f7 0x231c2778185041e 0x134c292813b0006 0x245c1c784ff04f6))) (q (q (w 0x103c1a4899907a2 0x86c0c2420f8822 0x80c0e8808d0486 0x90e23185008437) (w 0x26641e889170436 0xd941d2896906d2 0x34c2cf421b8692 0xa2e20784ab06c6)) (q (w 0x14a42bc81f50b3d 0xa2c2f54115822a 0x80404481150956 0xecc03a821b057e) (w 0x1641b283690db6 0x4c0ef8917041e 0xcda08ac3491332 0x8c080826508aa)))))))) (q (q (q (q (q (q (q (w 0x17c418f800f0056 0x195c36d89490962 0x25fc4a280e10f62 0x3044488427000e) (w 0xcf440880830a4e 0x245c1b7838f09fe 0x17cc1a489990026 0xdf43db83368107)) (q (w 0x17dc2f587f90202 0x8c2f785e10b42 0x15e4007802b0022 0x234219831f0b0a) (w 0x266410187e711be 0x8e06986b28023 0xa02015c0d30d7d 0x1594111854901fe))) (q (q (w 0x53c08781590536 0xabc2e0805708ea 0x1e442f2857b0032 0x8143fc82db0ee2) (w 0x661a08537096e 0x1aea02bc0d30d79 0x115400c40c181a6 0x8c01580570182)) (q (w 0xba43b381e11146 0x85c1d884f304c2 0x7e44c28877038a 0x1b6c00981df0022) (w 0x1d41d9891700b2 0xd944b4816f06d2 0xd241e881150106 0xafc10082848023)))) (q (q (q (w 0x4600981150022 0x117425e881104f5 0x1d9a008c0110572 0x28c04e40198136) (w 0x14a42088277033e 0x332011c33d0a4e 0x641d986610822 0x268c01184b109a6)) (q (w 0x13fc19e85db0db6 0x4c48b836f071e 0x3c200cc01107a2 0x90c4d186db0fce) (w 0x441e8891707ea 0x641b283b300b2 0x10cc2e2402b8692 0x74404684f312da))) (q (q (w 0x2c43a40578692 0x79402b898510ee 0x4400989170056 0xd941ec83690c52) (w 0x167a015c3490032 0xb942f785eb023a 0x15e0e384f30866 0x41c027804b0c89)) (q (w 0x25b408d81130316 0x22412c87e700ae 0x1d401582bf0402 0x1b6c25383b312d2) (w 0x6402c836506d2 0x4400989170692 0x117425e80228033 0x245c00880190057))))) (q (q (q (q (w 0x14d40fc89388023 0x1b6c007834108aa 0x3843d88949030a 0x12f42198427128a) (w 0x9ec46384b109a6 0x180c2fa86ab0622 0x13fc1af833d1022 0x4c48b838f0716)) (q (w 0xd244cc80111156 0x129c00e88c68033 0x15e1ec83db1232 0x7600e8603094d) (w 0x4400e80190a01 0x8a00cc0190f42 0x263c01e829d09a6 0xc4446380571232))) (q (q (w 0x6448b840f0822 0x71a011c011003a 0x10cc27981a103f2 0xa64216800b001a) (w 0x4c1a4801d0046 0x6401580190022 0xbd405f400b922e 0x59c0e2810b0c3a)) (q (w 0x4bc26384311102 0x1b41d340118692 0x19144a1836b01ca 0x10c420784110c32) (w 0x441a4812f098e 0x67c47040138016 0xaec47884490a32 0x10c406381e5056e)))) (q (q (q (w 0x27c2404019898e 0x4c4a1831100a2 0x4400c840f0822 0xd240058431098e) (w 0x1eac416400b922e 0x23f400540118ca2 0x4e21982cc8017 0x4fc22580af089d)) (q (w 0x24443ab401989a6 0x101200ec7650ebe 0x744d488510f2a 0x7636d87b70b4a) (w 0x1d9435488170e09 0x10cc21a80448047 0xac1c180448057 0x1462a284d68057))) (q (q (w 0xf5202bc8c10a3d 0x216c45940598312 0x20e07c81a680db 0x11a044c0370155) (w 0x106a04dc433086a 0x8fa04fc3050606 0x2c0ba40a384c2 0x1b0411786ee8017)) (q (w 0x1e4c4d440ab8eca 0x11406140af88de 0x21d205fc03d05e6 0x3061d88329053e) (w 0x146a061c87b0e3d 0x1c92036c51f00da 0xab400b40c782c6 0xb5c041841e819b)))))) (q (q (q (q (q (w 0x332041c341058a 0x124c21f843d117a 0x662318018819b 0x19ba069c25b06ed) (w 0xd0447140e58016 0xf2404182d481e3 0x14c31886d3078a 0x172c00a84fd102a)) (q (w 0x14cc3da858f0b5e 0x1ff415885bb0b6a 0x5644e811f0916 0x54029c4fd0d95) (w 0x1cbc2c186e6802b 0x6400a86b70df2 0x19e4130889e802b 0x1b4c3568343047e))) (q (q (w 0x98c27e837a8107 0x20e45183430106 0x1b5435680110d25 0x1a7411287cc81f3) (w 0x98c27e86b70e5e 0x217404188a301f2 0x561fa801501ff 0x41e37483710dcd)) (q (w 0x10ea085c3710f89 0x1b3c112848b04c6 0x1adc37c872f0d3a 0xddc17d81070216) (w 0x5600a836f03b2 0x1a4c3fe8341036d 0x122c27e86cb0da6 0xb5a083c89d023e)))) (q (q (q (w 0x3c434e410b846e 0x1cb437c872f0e16 0x5d2078c019020e 0x16bc06641078fe2) (w 0x15f42c080630b6e 0x98404e88ad0136 0x19e4031c23f0916 0x197c31886d30d26)) (q (w 0x26e44e811f09fa 0x1cbc34e80630d01 0x199c31f872d0df2 0x118412d81070136) (w 0x39400a83f501e2 0x2c2078411005e 0x34c0ec406382ea 0xbc207801500c6))) (q (q (w 0x56072800b02ea 0x4b40f680a30ad5 0x1a92031c1af044a 0x1c0435f80630106) (w 0x5406440638dda 0x643f340159346 0x6407f866e8033 0x20c03187528107)) (q (w 0x203a00cc0190cde 0x54207801908a6 0x660058175005e 0x18e3028457023d) (w 0x18c39784570d39 0x564d180150032 0x113c03082df0981 0x11740cf81950f42))))) (q (q (q (q (w 0x542628175130e 0x5c4904015881e 0x5200cc2ad08ae 0x11844ac40159206) (w 0x66c04e88f1090e 0x133c208840f033e 0x118c24c40638862 0x18c3d940838862)) (q (w 0xc200ac01502ea 0x262a00ac0150822 0x1ff437540318612 0x1ff437f40638dc6) (w 0x13f437c409b8dea 0x33600a81028147 0x109c2e3876f001d 0x38400380050f62))) (q (q (w 0x1dd43a3400f8f2e 0xc00740d38e3e 0x3c6080867c81c3 0x152a04dc09b0e01) (w 0xbc42c3847302aa 0xc1c19c8341056a 0x4da07fc48d0a6e 0x219c34a4107822e)) (q (w 0x44e27e8680821f 0x456433881f1159 0xdec24587f10d3a 0x268425884fd0caa) (w 0x45e089891d0146 0x1ab43f881150d25 0x1b544098679113e 0x211a08ac6c90db2)))) (q (q (q (w 0x16628d851f00b2 0x217448f81170229 0x19bc13084b10fba 0x1f041a782bb111a) (w 0x131c09d80eb0182 0x541a2852b0a4e 0x46e0058175005e 0xc422684ed12a9)) (q (w 0x1400d800f08c2 0xbc06680031112 0x131c25887c10fba 0x2c0ba80150a4e) (w 0x144488400f8236 0x1c84063870908aa 0xb8a00dc7230e4a 0xd642c985990b7e))) (q (q (w 0x76c229807503b2 0x4d2018c1fb0fc6 0x11bc2e18597102a 0x114c231815d03a6) (w 0x247c01883970a02 0xc60ec801b01c6 0x122401887f10069 0xba418482530a3a)) (q (w 0xec41d98789030e 0x33442b85170546 0x12c43e087dd005e 0x46c0058527098e) (w 0x14ac00780eb0966 0x211201ac01502ea 0xc8408f832109fa 0xd3c022811b059e))))))) (q (q (q (q (q (q (w 0x12c4259803506a2 0x149c263800f0fba 0x4c2028c175002a 0x164028878904a6) (w 0x13c41a78351008a 0x131c29587dd006a 0x2c0ba80150a4e 0x54295400f801e)) (q (w 0x1bc442086e2806b 0xbfa028c6ef0dd6 0x21d44aa8003017e 0x115429b40038006) (w 0x13b4230809c80b3 0x14258800301c2 0x1f04293805b000e 0x2c01780cd002a))) (q (q (w 0x2ba001c03502ea 0x172c01182e10452 0x1607186db003a 0x1c8406380590e11) (w 0x1e2a003c7290e4a 0x25201ac6db049e 0x13f4190405982b6 0x2562c5872880b7)) (q (w 0x8c40b83c70d41 0x2fe231880e8047 0x33415180310266 0x149c25e86db0962) (w 0xba40268875001a 0x12cc038825d0762 0x14ac07583ab001e 0x5d40178003002a)))) (q (q (q (w 0x17443aa40318016 0x226201ac0350f16 0xaa407f40c78db6 0x1543aa86470e22) (w 0x16bc1a3835705c2 0x16dc2cb859b0b82 0x32c2f185e50bce 0xd402c8121018e)) (q (w 0xba4423807104ba 0xd4445a87e7000a 0xc427684f1069e 0xe640038051123e) (w 0x12cc45180df009a 0x14ac25881d9005e 0x12f400786db0006 0x2c0ba80150a4e))) (q (q (w 0x172c3f38022800b 0xd4400e801b116a 0xeac17484ed069e 0x141d9817b108e) (w 0x228c25880eb009a 0x14ac29384bd0db6 0x3c00184b3002a 0x160058175005e)) (q (w 0x203c42e81170ed1 0x77c451888d123e 0x1e25e84610a06 0x44a00dc10f0dd5) (w 0x14fc00d811510d6 0x32c2f285e90b36 0x12c433780070ece 0x228c446891f1346))))) (q (q (q (q (w 0x140c0ef84bd0db6 0x149c130800508c2 0x2c01780150a56 0x5d400184b3001e) (w 0x762001c0151072 0x1aba002c36f0faa 0x33c3b340078c6e 0x101c005802f0ec6)) (q (w 0x18a007c00302ea 0x118c230850b046e 0x1a00ac6ef08a6 0x6c057880f0466) (w 0x9941d885cb05d2 0x1bbc24680150dc2 0x12c437287630dda 0x101c29386eb0fba))) (q (q (w 0x2c0ba802f0006 0x11542e5850a800f 0x18c371802b0b6a 0xd3c1a885010722) (w 0x5419e86eb000e 0x1d8c37686ef091a 0x1f7429384b10dca 0x2c0178003080e)) (q (w 0x254392400782ea 0x1a642db87fc802b 0xb742f186a50d46 0x1184451801b9256) (w 0x114c23180150db6 0x9dc307800f000e 0x149c25888db0206 0xbc20380cf0fba)))) (q (q (q (w 0x2c00181750ec6 0xc20387dd1346 0x4dc40782a2802b 0x3040068433089a) (w 0x183c293833d10ea 0x1d8c00a88db0206 0x2c0ba802f080e 0x6c4d1401d8006)) (q (w 0xe4401587e71146 0x741a783510a02 0x33c3ee86db01ca 0x149c258833d0ec6) (w 0x9dc307800f000e 0x2c01784070206 0x54001817511b6 0x239c13f4003922e))) (q (q (w 0x230a003c233035e 0x147428d800b87ca 0x56126851c801f 0x50c0c881950431) (w 0xe3c46280b08037 0x10ba00ec09103f6 0x14b2011c51b062a 0xfba015c0030826)) (q (w 0xc20a40318636 0xed439440358826 0x1462d187430e9e 0x22ba031c3bb01f9) (w 0x1c60968457092e 0x130202bc3e300ad 0x206437c40918326 0x260204ac6810e5a)))))) (q (q (q (q (q (w 0x12f443040b1897e 0xd6c33287168183 0x192c36e40c791d2 0x21f40dd82688197) (w 0x10d40608448819b 0x67c13b40c188ba 0x149c294844f081a 0x11743d18861097a)) (q (w 0x212c09b844e819f 0x33c430845d097a 0x30622e880f0182 0xaec191804f0161) (w 0x1e8c28083910182 0x14b2058c45d101e 0x4dc0cf80910846 0x218422e84bd0896))) (q (q (w 0x203c058800d0866 0x41c240409188ba 0x10c425c88d70896 0x143c3fc84890e92) (w 0x13f4395407b80f6 0x3061dc80b18da2 0x302067c4fd0e59 0xc9401a40c18006)) (q (w 0x37e293898104ea 0x21843b380c1123d 0x3861d980910946 0x1cb439b83b90e55) (w 0x396017840281c7 0x14a207ec52310c1 0x1b1c25e884b01be 0x1edc3df84fd0dbe)))) (q (q (q (w 0x1e8c080841d0b52 0x7e4070809108ba 0x22741be80fd100a 0x19e206fc45d0f46) (w 0x7ec06f80ff89fa 0x16bc04a40df900a 0x43e280836f0bce 0x6f410f81790035)) (q (w 0xba4059881b02be 0x144c111839f0742 0xcd420d85a90aee 0x21cc24484e509c6) (w 0x14041b784bd03f2 0x20140fd80df021e 0x11743d1809101c2 0x218406f80030e56))) (q (q (w 0x6e401f81428037 0xfd43ee88608167 0x13f404a401b8036 0x179c1b783f50b5e) (w 0x1b4c03d85010fba 0x3f400d87470ea2 0x384048845d0f46 0x6e40281fb03f2)) (q (w 0x1ee28785391109 0x1b4206fc7fd0da9 0xfdc070c6df0006 0xc339410f87fe) (w 0x23b432741138cd6 0x45e24781aa822b 0x5408dc85b0061 0x2cc4c0411d8fa6))))) (q (q (q (q (w 0xed43d7406180c2 0x4c6129851c8167 0x4ce08083890841 0x1b5a09dc49710e5) (w 0x3fc34040df81be 0x36c0888782827f 0x5fc42a804100b2 0x147c18d81bd11ee)) (q (w 0x1e0a02cc2470a3a 0x175a06dc03b01b6 0x2164020877d00d6 0xc6c0de800901b6) (w 0x1ae123851d0a3e 0x16406dc00310c1 0x13ec480405980d6 0x147c1f3885880d7))) (q (q (w 0xd041dc85368223 0x56e44a848682b3 0x57e38380030df5 0xfdc08083b91055) (w 0x1a2c3a5876506fa 0x59e3a087330d82 0x1c2c38d876b0e5d 0x11220b7c6810d3a)) (q (w 0x11c330417988ee 0x1b4a022c0450092 0x112023c6d1076a 0x5e2024c351069e) (w 0x5e6218830f12be 0x10c4263815b11e1 0x7e00f866082b7 0x5040b284cb0349)))) (q (q (q (w 0x22dc43941418cc2 0x5a41c241658772 0x22e045804482f7 0x220a0bfc23d0369) (w 0xd0409941858b5e 0x9d426886608267 0x61e293852b0346 0x69a072c3f501ca)) (q (w 0x106a04cc0990462 0x8041cb41898b9e 0x62e231892d0a02 0x10c43d980f30fc9) (w 0x118c26388390106 0x53401082e68107 0x1f0419783250026 0x9d413986611306))) (q (q (w 0x64642d851c8043 0x13c415283ef121a 0x8840b684330592 0xd4c4b6416d87da) (w 0x3b40b681c30337 0x14ac11f84d1006a 0x219404180210a52 0x24b42808201072e)) (q (w 0x1be2010c02f08c6 0x20e27e86b70b2a 0x1b2435687ff0d9d 0xecc0c583430cf2) (w 0x1ef401783ed00b2 0x1b4c010866f01ca 0x165433c40218042 0x1d34010416d8d5a)))))))))) (q (q (q (q (w 0x1adc2ca86808317 0x164451819f89fa 0x5b41d9802f07da 0x1ef4072818b1146) (w 0xbc1d983ed00b2 0x1982072c91f0cde 0x149c294884b01e6 0x121c18782fc82db)) (q (w 0xcb4242418b8902 0x87a0d0c4ed0902 0x19404341a3837a 0x2362032c0a5014e) (w 0x89a043c873104e 0x112052c00d086a 0x103433041a5838a 0xa4c0ca805e834f))) (q (q (w 0xccc01a405f851e 0x6d622d84da8357 0x69a0dbc39b0265 0x20c428e41a78816) (w 0x7dc4b841b98a36 0x3c607886f48377 0x1b1208cc1190335 0x1adc3ce83ff0006)) (q (w 0x241c00581108337 0x44612a81908017 0xc628f80310a39 0x19820c8c53d0265) (w 0x71e29581c584e2 0x24c01e80d712b5 0xac41c380b683a3 0x1a6c34f86a90d4a)))) (q (q (w 0x1a9c34c86a30cea 0x3944268256816f 0xfa418982891116 0x37401f83ad07ca) (w 0x36c0dc403f8a06 0x13ac2128327071a 0x140401f80410302 0xfe28d851d01ba)) (q (w 0x130a020c089072d 0x131429340898bb2 0x149a0c0c661006a 0x12f40e9c52901e6) (w 0x12b404481db8302 0x218401f849d094a 0x113 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,250089580155203019694128889862),(1,2089179),(2,136904231780441),(3,309519165370242859625922076713),(5,139103993340085),(7,139104060448949),(8,34156102462244348481675305),(9,140203303493827),(10,139104060186805),(11,2048711556803578913924463196241926),(12,32519805381012908415419984993208384177039665659910),(13,136905372377213),(14,9187437914944326279304),(15,8338932719702408183966),(16,75264487717093873504706729),(17,9335065932173967728800),(18,99139296414993015154343943),(19,6004321182858131837627412322263048),(20,1927017100693637863179502787624964),(21,9408911457462313795742),(22,14966522007),(23,136903896236219),(24,9335061427474560155804),(26,123160269275294),(27,13423149193),(28,12064512921968861904900),(31,1139547611097563368),(32,4543797081275471995963021739606164),(33,193137990638882247014325854214),(34,13020446866),(35,1008926169540239414),(36,14698569890),(40,1135030266031145053),(41,13422485576),(42,1585320401323098129),(43,1139534415078662331),(44,139104932552885),(45,72544183117894342329352247),(46,864779649745649816),(47,72542670466868098928804000),(48,4888650044064715020027140842569896),(49,106389051217826065684865049),(50,46528578015425499835378633176240037896),(52,7969822190145497145480),(53,140201625649338),(54,76473413581743947855118516),(56,15532721522146049171497),(59,11363464596172608577555),(61,309517654655852345188547993641),(62,11363757330148387692569),(65,475423380326560423121990901785),(66,10182836931263069331474),(67,309519165960682801667727089737),(68,9335174030110970585264),(69,959373384130732181),(72,136905372737717),(73,72543851211628798138712224),(74,871577494587040455893816377430),(75,954862087519273109),(76,10322725146168885312910264605552897310758545702916),(77,107603031922753978793369664),(78,1044959372189884574),(79,12986944728738331992133),(81,12885426231),(82,127556771954851),(85,9298239979326844829757),(86,9187437914945064476808),(87,594281945629611461525507751996),(88,1785946),(89,29319808815912930834153497),(90,15121510078609214046209153087049875460),(91,5111761502069282112111686429376552),(94,15704342583),(95,16711590057),(96,140196121944157),(97,107603253436822849469349984),(99,102767992727026588623478804),(100,1917034),(101,138554169466934),(102,139650863153215),(103,15033172023),(105,1008922878186094661),(108,76473745650161622579617944),(109,219),(111,13135135684922117267510),(112,8456454198),(113,1135030266030170198),(114,9187487476534151176361),(116,1008928924963709084),(120,7379562404181669642273),(123,32154429971678521008880133346533593942607945318404),(124,54407860497632665398632502),(125,96718677547953526690521113),(126,127),(127,10201260056),(129,17114579119),(131,95668988608679),(132,1008894837821505688),(133,107900798851212253072007216),(134,11363460092572981370921),(135,53332690001974),(136,1139542662825025693),(137,8456454161),(138,37782916652443498103365680),(139,111225344850648882533998633),(140,119860995874979),(141,72544293987534161749688532),(142,626470204061664449523036463285),(143,819287),(146,4612194980717128228937),(151,15772303538),(152,139104060088493),(153,106389641527147772022104089),(154,1638472),(155,95668787273890),(157,14020088508101866299483),(159,1245208),(160,8670897560632144715934),(161,864788446912544936),(163,96718234826099057001693225),(164,279804977834532940315026071577),(171,562164749229097569010686127702842412154884),(172,309519166034519324155938824265),(173,9408897934568266875052),(174,100),(175,105561572720704),(177,8265096218101628436561),(178,4612172460519766843466),(179,623994323614131765006534836289),(181,14020088508102268690485),(182,1148550412104220859),(183,7822320299547501969461),(186,248),(187,128452316392185424108691497),(188,1067482319874113739),(189,1058449279075770522),(191,76473745564581683445350587),(192,1148550411164696734),(194,129661463554730484421959705),(195,17114579131),(196,13614134027244725272656),(197,71939757254718455763452074),(200,2292179711696774792747378056495129),(201,127558516875439),(203,127558517252303),(205,98962556837940),(206,127558516859051),(207,445704356902973994120189059127),(208,1062978718837366954),(209,846779546430947482),(210,106665178718370),(211,140202833862830),(212,911158025053409143213663985705),(213,131406673731742),(214,54407270255861656078426177),(216,1541621601013594069809542570573828),(217,9408924972659376513193),(218,111225344864155832655814697),(219,7139687984254222902068024583610393),(220,9335115473969026334924),(221,136902688121013),(223,129206710608035),(224,124259109609619),(226,1148531167630713006),(227,1148539964596166830),(230,1121513418693976233),(231,11363649259700249501721),(232,72543851211628798138712221),(233,17114710175),(234,9187347846801680384148),(236,123159531028569),(237,140203907612878),(241,83566709350441),(244,810731500172943415),(260,11585118262331840045098),(261,11584848046354197815322),(277,54504960150233189029299359746003116057),(278,11363460092572981239833),(284,1067481766225600674),(287,17114316975),(288,139102986444987),(301,136902688022681),(303,9298226471827102138524),(309,8634085152667758051421),(316,139651869835455),(328,2080894),(336,1080992565509857332),(341,812120101569158108182561185800),(350,116561924366530),(353,13134644787616005333065),(355,1468220762757849154),(363,111225344855152483302449200),(380,19647332230746031970975780),(384,16980222155),(395,107599010113662765448470569),(400,72544183117894342329352278),(408,1121523865061171353),(411,311299575980064445014509315929850713220237959570178052),(413,1058466322244468931),(417,136902687924377),(430,12544348973408136634373),(435,250083535267877561561594069033),(441,4746579061658211999064307702399061),(442,136354475966553),(443,123159530635353),(445,554661217752677431302473564222),(465,1058463023508177076),(468,115154353768900026979328041),(489,1139541013625012411),(491,1080992561818869814),(496,75264192569183745544298681),(504,14020507397294648033377),(510,1121528812662096025),(513,139653010899039),(529,1121523865665396945),(532,1067477920552427668),(533,970574310756137020334836678662),(544,257522057127387094765193830441),(545,131957099847791),(546,17114292399),(559,8855491114250145751124),(563,1121528811856863385),(564,136905372475561),(565,136903493492905),(575,16912449623),(586,136903493427353),(589,1711436584656052269),(591,139104127639708),(593,139104395952309),(598,1067481769648562348),(599,138554573168797),(623,72846599242925462586622112),(627,5152148025265872444939407100174389),(634,446492340950471451380434478338919046512710),(635,102766959763450588979494966),(637,113812339941562),(644,37783101282031964866912297),(656,4612172442925231693850),(664,14351864145614343290884),(665,32644834507274265884655636),(669,1607815856853909524),(671,3547457),(672,14315015698961427202052),(673,14499483139698522718212),(675,14794631044877875544068),(678,145655974592827369775372087065332959723524),(679,12064521930267762491398),(680,3383643),(682,10219838514597906743300),(684,3449113),(685,3514649),(686,12765583799854018551837),(687,10883921301251450601476),(688,3449129),(689,3547433),(691,3416379),(692,14227767351),(694,3449141),(695,136902688047257),(697,3547445),(698,3449143),(699,3416411),(708,1148545462221480102),(710,3449161),(711,3514697),(712,136904298635417),(714,29319919527918514207105049),(715,3449173),(717,3481969),(721,1008926177526521949),(722,3416427),(723,2892123),(727,3514721),(728,106389641527148872808980553),(730,3416421),(731,3449189),(732,140203907703006),(736,3481963),(743,3023201),(751,37782326455726625052336153),(765,96718234970215894344867865),(767,1071985919098699949),(770,11275001896),(772,96718234826097957422948393),(773,11363649248705603084329),(778,136903493492920),(781,93091900251240875556249641),(784,15704514666),(787,37783101282013821784203305),(789,864774695164502069),(791,92369177813049),(793,129206912049330),(797,1121523865665151129),(798,309517352424397441532596756548),(804,1008928922883293336),(806,2292152470062705267505270049783812),(816,13825851550),(823,1736788),(877,138554573144173),(915,1144046261780742239),(942,12953575611),(945,17114685665),(947,2064508),(949,3726625148993387438105),(951,34156213169750182262906953),(952,4612194982366664163396),(953,14462598659850004201478),(955,1711436585125814325),(956,14020088508101866037301),(957,1148524020402397338),(960,3481957),(961,75262569062031781549850772),(962,8781708649255677542556),(963,1139541013624758459),(964,139103053766828),(966,30528956023495086865776713),(967,136904768561305),(968,4612194980716792586276),(972,13355951676603929239594),(973,1071985917487964323),(975,11363757331797856657444),(976,16712081624),(977,136904768495797),(978,169328549208069),(979,14020088499305101877301),(980,1711436585059000380),(982,136903694655657),(985,17114685630),(986,3514709),(987,3416445),(988,139104060350669),(989,136904768495785),(990,16711688361),(992,17114579151),(993,17046683735),(994,15033172055),(995,136905372639433),(996,139104396091548),(997,136903694753973),(999,140203504705711),(1000,3121461),(1001,139102986444981),(1002,16711876809),(1003,871543943390403563851205845017),(1004,1121515618521759768),(1005,309512516130751096919064748057),(1006,17114734814),(1007,89464679944441726964629529),(1008,136903694655641),(1010,8781695138457600770206),(1011,131954818482281),(1012,12080308276),(1013,139103993241793),(1014,123159932862559),(1015,115153763410032676957593625),(1018,267426484283631322373177286724),(1019,1711436584052072501),(1020,1711436585059000412),(1021,279807093602264203505600733209),(1022,13134590746069744394313),(1023,240188780772717486579781115929),(1024,11806208973589176557600),(1026,16712081592),(1027,959382179283705925),(1028,111225344864161882050404425),(1029,15704342615),(1030,106389051217824415880568857),(1031,136904768397481),(1033,131957099700278),(1035,111225344864161882050142249),(1037,130857723322570),(1038,2629947),(1040,106389051217826615239647257),(1041,17114316911),(1042,1558330689530331227),(1044,37782510954696409776357408),(1046,13134590746069744132137),(1049,1711436585461702748),(1050,9334912792741857837214),(1051,136903493230745),(1052,17114685662),(1053,1121520015226871961),(1054,139104060350645),(1055,864793395117137981),(1056,37783101282031965873807433),(1057,111225344855152482161532969),(1061,140203907309743),(1062,136905372377257),(1063,41875225622210118322929122830229217374),(1065,923343489412317364),(1066,139103053717676),(1068,139103993036956),(1069,131957302050973),(1070,1523770),(1071,17046364214),(1072,254),(1073,17046683703),(1075,111225344864161881848815657),(1076,3121521),(1078,810740296265965623),(1079,111225344864161332093001769),(1081,1711436585126076507),(1084,139104060186811),(1087,96717644530288698296016921),(1088,129206710657187),(1089,106389641527148872808865817),(1091,812120101089506725772176728089),(1094,16711753881),(1095,1121502422502916120),(1097,14020390255874372501568),(1099,9372026982012914884704),(1101,16912449591),(1102,12885614656),(1104,309514329740872988889262284853),(1105,1572928),(1107,1008875043591921760),(1108,140201558532283),(1110,96718234970215894479085593),(1116,12544200349122673680409),(1117,12544222869319833788441),(1118,106389051217824416216391709),(1119,139102986543301),(1123,1044959372189941918),(1124,140202632290491),(1125,554662426678488025538321612936),(1126,16711950537),(1128,37782916828106973918961705),(1129,136903694557337),(1130,106389051208817216625811481),(1132,106389641527147773230243913),(1134,140202833617055),(1135,124258908332213),(1138,1144045709878091934),(1141,140203706294479),(1143,37782916652445147639250992),(1145,136904298897592),(1146,18777576772945729477207423857900036137),(1148,1008927823371681944),(1149,1139516820744839325),(1150,16711852233),(1151,71636972338941393578246292),(1153,17114341551),(1155,139103993299125),(1156,139104395952315),(1157,112162871140533),(1158,139101912670395),(1159,1062978718233223331),(1161,4612194980716792545321),(1162,106393626095928037511716937),(1165,125732897362824763500060697),(1167,1835104),(1168,13134644789265474297892),(1170,34156139355745142029492244),(1173,1711436585125814331),(1175,140203706032315),(1177,128452537784660947901095977),(1178,16711491737),(1179,98417969004711),(1181,1711436585125765173),(1183,1017933376781697187),(1184,11363757335096324431908),(1187,495213798815434141925523497014),(1201,9335124487216131555484),(1207,14020088508100859404347),(1209,309519165923807309774526521385),(1210,139103322153148),(1211,140203706032287),(1213,140203706147015),(1214,1878069771338784859),(1216,72846562326909969168187560),(1222,105014636109986),(1226,130870389374329168664535065),(1229,1148531167496462499),(1232,16107044919),(1233,1966192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1855536,get4 s1855536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1855536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd40a180e500d5 0x74c2818287032a 0x138443085290a4e 0x127425688550112) (w 0x76a044c03f094a 0x69c295414380d6 0x69c21181b2832b 0x6cc26f85268367)) (q (w 0x76e27e86b68367 0x35412881b30285 0x242401f87c90a3e 0x11206ac8610112) (w 0x139c38c407380e6 0x1b143ac86f30e0e 0x3f410183930286 0x94425189090912))) (q (q (w 0xfc3e480890a3e 0x3f6280850301aa 0x140407e83950405 0xfc3e4851f04a2) (w 0x35404484a30a06 0x2260b786b6807f 0x1b2a06ac7e90d6d 0x1a4c36686790ed6)) (q (w 0x117401f40fd8d5a 0x147442981b8807f 0xe2c06c85048287 0x1ac01a40d9807e) (w 0x5be3d9883901e6 0x1a0439681490d39 0xbb42a641b38e66 0x7a431586b083c3)))) (q (q (q (w 0x1334267866083cb 0x1d3c099871683d3 0x7d63b287050d1a 0x17208dc11b00d9) (w 0x24a02ec09303a2 0x17602e809381ce 0x178a03dc49700f5 0x1ea038c77900e2)) (q (w 0x1b5203dc45b0562 0xe0442041d180e2 0x9b418d817e840b 0x20b20bfc24110f2) (w 0x116c0d7848b0216 0x83e31087608217 0x23e207ec0fd0da9 0x85e149828d01ce))) (q (q (w 0x43e369810f0d9d 0x19e435681ef0d91 0x23c46541e583ca 0xac422c87f4811f) (w 0x1f4430541ef876a 0x86e079809c8433 0x118c46e803700d1 0x7fc31d810508c2)) (q (w 0xcac3cd40698726 0x74c139801f006a 0x1ecc3b1883902de 0x216200fc431098e) (w 0x146a082c51f07d6 0x414124878710aa 0x88601b80ac820b 0x56a113c0030e81))))) (q (q (q (q (w 0x1c9a0adc4310bfe 0x89e20b83f7044e 0x8c633084c90fc9 0x1120d2c1c30349) (w 0x18cc02240bb8176 0x6bc08a41c18382 0x1a5c0f586c88387 0x17a11bc62f0cf6)) (q (w 0x59c381423d83ee 0x1c14080868c82cf 0x21a416b42418e9e 0x14ac26681c48487) (w 0x1b2a0e2c7cf0a4e 0x9020d4c6930352 0xd0446c841f0772 0x24062424187ee))) (q (q (w 0x3161a680448013 0x112037c06f0089 0x23402240b98172 0x2361a580c4808b) (w 0xdd2062c4c71035 0x131c0ad4005800a 0x1e0f6800682b7 0xcda057c46d015d)) (q (w 0x23cc01a41ed86f2 0x9261c78506848f 0x210a127c38f0661 0x6fc022425188b6) (w 0x99c07a8282808b 0x20dc12d8220837f 0x9561c587a084a7 0x1db212cc4bd125d)))) (q (q (q (w 0x1244397425d8006 0x13f406542658e62 0x5b2065c50d04ca 0x1e82132c187064a) (w 0x23443594269871e 0x9b638886990dea 0x1a4c356845911a1 0x7fc10081fb0d92)) (q (w 0x1b5406586cb07fa 0x1a4c46886ac84ef 0x1dda13dc20103f6 0x1a4c35682330432) (w 0x1b241fe820103f6 0x32c36a827708ce 0x16bc087841c8433 0x4041dc88730bce))) (q (q (w 0x36c36986d10712 0x32c3e386cb04aa 0x86636482190cf2 0x186c42e825910bd) (w 0x116418b85bd0ae6 0x77c36586ad0d9e 0x201447e87a30d26 0x1b5c10c845d0f7a)) (q (w 0x11140d342198daa 0x24435b4255830e 0x1ff428a8733045e 0x16642cb87810bc6) (w 0x32c39782b106ae 0xe44385836f077e 0xe2c38d80030e56 0x8be12a885d0e62)))))) (q (q (q (q (q (w 0x1ab20cac23f0329 0x1b3434987db101e 0x8fe36e86790da2 0x145213bc2b10c79) (w 0x165c05f85e30156 0xac413b83570fce 0x1c543ad80cb0eaa 0x2ae3a083bf0a1a)) (q (w 0x1ab204dc09b0ded 0x78e0f1867703d6 0x1edc2da892b0135 0x1ab43fd86d48137) (w 0x13f436686cb1026 0xe4c09f427f9346 0x9fe1b7827e8503 0x1cbc040848b1249))) (q (q (w 0x1c2c38d87310d6e 0xdbc4d1828104fe 0x9fe3b1838b0722 0x1d8c44d84fd045d) (w 0x1b52117c27f007e 0x1b2c356823f0ed6 0xdbc001822f0d9a 0x21741c583910726)) (q (w 0x77c22e803f04aa 0xe4c09f827f100a 0x8be3e08660827f 0x26c05b857b028d) (w 0x19bc3b382290156 0x8dc45186db10ba 0x1d8c09f8091017e 0xe440ca826104aa)))) (q (q (q (w 0xc1b7838b0726 0x69c138822e8137 0x26e0ca809b04de 0x5c3e987df1145) (w 0xd5c15583b3077a 0x1e43da858f0ac6 0x14cc2dd85bd00fe 0x1a4c15880df0066)) (q (w 0x1b4432f86310db2 0x1f9c00184fd0d96 0x88c30488a2802f 0xd5c1d9851f0fa6) (w 0x16ec2de87b50a7e 0x1a7439982b10ffa 0x5c38587310d9e 0xe441b7828100f3))) (q (q (w 0x19bc00784890122 0x1d8c09f80bf0136 0x5741c5825510ba 0x8e054802280ff) (w 0x4433089030df1 0x1cc439988eb03a6 0x21743b1807f0f42 0x57427e86b704aa)) (q (w 0x26e27e869c8023 0x4403f850108c6 0x140423186928023 0x36407e40a980fe) (w 0x25cc36486dd00d2 0x1ab436b86d901f2 0x51412a885d0ec6 0x23343d0815d0152))))) (q (q (q (q (w 0x1fc008850503be 0x149c13981a68023 0x13ec02e40698a52 0x125c495405d8a5a) (w 0x2ae03f87d48153 0x13f434e81c30e65 0x2443b1885d0196 0x4428281f903be)) (q (w 0x1e205bc07f00d2 0x364245866f070e 0x1a0439987370e62 0x217405b84fd0e16) (w 0x7e405587630122 0x1fc00885910a0a 0x1f2c051815d00d2 0x1b3203cc01100fe))) (q (q (w 0x3640058489002e 0x7e40ae803f001e 0x2ac365837f0a0a 0x1e436785910cf2) (w 0x1b5a005c07f0022 0x1b441df82770ec6 0x19e4365837f0006 0x3ec2af400f8d9e)) (q (w 0x5dc29f82c3004e 0x17942f485b70ac2 0x6bc054818d0bc6 0x86402e86d9034e) (w 0x3c36687630dae 0x19e4019800b0dba 0x197c30086930d92 0x21740ae80790d96)))) (q (q (q (w 0x114c2c887cb00d2 0x14140fc81df0a02 0x2e055801100fe 0x69c330804d0125) (w 0x12f426984d1032a 0x2e055800b00fe 0x3e1fb83ff02bd 0x13740b9818f0361)) (q (w 0xcac243401189ae 0x150c21580f6802f 0x16d42d785cb022e 0xf2c1e683410b76) (w 0xe3c00e808e804f 0x45442e401d83f6 0x75c0d481bd03ce 0x4840ec80c700ea))) (q (q (w 0x58c38687111242 0x165c2cd884305ae 0xfc42f185e50b6e 0x6bc01b81fb003a) (w 0xd044348250809b 0x1a1c341867d0276 0x193413381a880bb 0x210c45680fb0256)) (q (w 0x16dc2cd853f1242 0x4ec2f185e50bd2 0x18e438686070e22 0x13402e81f30322) (w 0xfec2a7404d835e 0x2364441822b00bb 0x742c685af0cf6 0xd0437b85e30bce))))))) (q (q (q (q (q (q (w 0x198c31a81ef0276 0x13437f86fb0dea 0x1554032404d806e 0x172c2ac87b70936) (w 0x40401983890b9a 0x1a0c1a0825103e6 0x184437d870d0e7a 0xf2c1e3801d0cd6)) (q (w 0x1342d183b9079a 0x13d2026c1c9006e 0x4ac1dd83b70052 0x1f7c0fa88ad0832) (w 0x16bc29f884f0d1a 0x175400e85610b1a 0x94439485cd0ba6 0x1c5c38281ef0682))) (q (q (w 0x187c33887430eae 0xa636d8037009a 0x742d781330ce9 0x49409d869b0bce) (w 0x1a6435186970772 0xdc01486a90d3e 0x1dcc07a80648053 0xb4c2a385430aae)) (q (w 0x210c07d804d8256 0x15642cd853f1242 0x178c2f285e90b6e 0x244c3fc82af0562) (w 0x1a601981f3035e 0x248421e804d1085 0x17942db85590b36 0x13601981f30bc6)))) (q (q (q (w 0x156421e82d300c9 0x6fc36940658b6e 0x1e623186a103e6 0x15f42bf80651265) (w 0x155c3b980f500f2 0x1ea411a85470a86 0xefc1e183c1009a 0x114c0f9803300d2)) (q (w 0x190c309866d0392 0x1a840d787470e76 0x34c489404d88c6 0x134342801d00a2) (w 0x1a8438787470dfa 0x12d425b80290e9e 0x1184231803708a6 0x89c399401d8db6))) (q (q (w 0x9b412188328053 0x1c5c08586c2809b 0x6bc02680658eae 0x1bd428486b0809b) (w 0x13602686ff0e0a 0x1a637d83b90e09 0xee439e810b0d71 0x134034806504da)) (q (w 0x16bc46c869c809b 0x1a641dc88730bce 0x13602686a90d3e 0x1d1c37e80710d75) (w 0x74026874f0d42 0x118c23084531346 0xd041d4401d8db6 0x1cfc38087490276))))) (q (q (q (q (w 0x1d7c3a987130d4a 0x1184229801d0eb6 0x218200ec6db08c6 0x7600e804d8016) (w 0xb1a032c38b0f95 0x220c02a829500ba 0xb64443802511b2 0x178c2f3858d0b5e)) (q (w 0xcc1a083b91066 0x1560f88972804b 0x94396800b0f89 0x1aea02ec00b08a6) (w 0x1f2c02ac74700aa 0x174005836f0712 0x1b4202ec92f10ba 0x174058407989fa))) (q (q (w 0x12c44d184b5096e 0x49424a871c80bb 0x2c39d873d0d06 0x1f643e5867680ff) (w 0x16bc46c871b092a 0x7bc3c885e7025a 0x10a047c3b90276 0x106c21080c707f6)) (q (w 0x179c1c085970b5e 0x12541f887210bc6 0xee404786470d0e 0x10e03f827d0682) (w 0x1ed41ab836f0a09 0x1c7c06980c30b76 0x1a1424a81ff00a2 0x268c25a84b70086)))) (q (q (q (w 0x2c36d846100ba 0x118409a801d10c2 0x441c488d480bb 0x16bc24a82af0cea) (w 0x1a6c3c887710b36 0xd041dc85e50bce 0x1a8c350813b024a 0x1964353869f0d32)) (q (w 0x2184005805d0bf2 0x1b6c231846108a6 0xe2008c01d04fa 0x1d9a01cc22d055e) (w 0x236439840118022 0x17628785e70b5e 0x1cfc005826b0e92 0xfe40c285e680ff))) (q (q (w 0xdca047c3b90a1e 0x1f2c1c5845f077e 0x1fc3b0808f0e92 0x1fe3ad873f0e26) (w 0x189c42e892f041d 0x12c403f86bf03e2 0x1ea03fc75b0ea6 0x20ec22f86bf077e)) (q (w 0x1d4c3528713092a 0x9ac02e407b8eb6 0x1c4c3b0807b112e 0x1c8a02ec75b0e7e) (w 0x12541358749040a 0x1fc344805d0016 0x1d7c3a987130d4a 0x118400e80110eb6)))))) (q (q (q (q (q (w 0x4606d86db08c6 0x125435b810b0df1 0x1cb4397869d015a 0x43401c401d8016) (w 0x163c2b988870456 0xd0441685bb0b7a 0x60c10b40398712 0x20d40fb885500bb)) (q (w 0xe435b87d3107a 0x7ac37c817f10ba 0x1c6c00e86810366 0x1cb4367848b03de) (w 0x1cc434e872b0e5e 0x36c333860d0e16 0x17200ec0370016 0x147c28e823d03ee))) (q (q (w 0x44441a806b0c92 0xde027800b00b2 0x72c11189150a3d 0x16ec2de85730b5e) (w 0xfd43f4812d105a 0x18140f184b10a4e 0x1f1401cc0c902ba 0x13c18e801d006e)) (q (w 0x118c230800b006a 0x14a40e9852707ea 0x114c00888610962 0xc7427e801c806f) (w 0x11840058035009e 0x74c29383f508c6 0x4443084b10a52 0x1254364405d88a6)))) (q (q (q (w 0x1ab40f7810b0d9a 0x1b5c40986930daa 0x743e2803700ba 0x118401a804f063a) (w 0x14a40e9852707ea 0x218400584630962 0x36c03c84530022 0xd4027831d003a)) (q (w 0xfd423184610016 0x12c429481d30a4e 0x176229801110c2 0x164110811d00d5) (w 0x118c06d803700ba 0x74c293803508c2 0x218400584b10022 0x4623081351346))) (q (q (w 0x3641b680231219 0x14141f1805712ea 0x5ac13540238716 0x9402a40378fee) (w 0x20b40138790804b 0x188c39c84b7096a 0x217449787610ca6 0x4b40f884b10c4e)) (q (w 0x9c12e8742804f 0xee43c840278226 0x268c22180270ece 0x72013c12d0fce) (w 0x1cc41fa8977096a 0xe429389030a52 0x763f389a30962 0x72448f802710c2))))) (q (q (q (q (w 0x21740128756804f 0xe2425b84b50e7a 0x1d4c001892f003a 0x72401387590e8e) (w 0x1f9c4d184430962 0x943d180d4804b 0x181434e40258022 0x1a32012c135004a)) (q (w 0x12dc25a848b0086 0x19d400187a3003a 0x1a3c34286890d0e 0x268c2218011004a) (w 0x1eec008824f026a 0xf84281401d8022 0xa4200ec011003a 0x1d440340258886))) (q (q (w 0x16bc05388870266 0xe241a0855b0b1e 0x7cc019845b0202 0x15dc412821e804f) (w 0x147c2d482390766 0xd04111841f0a3a 0x1b24365810110fe 0x1b2a01cc53f09fa)) (q (w 0x16cc27e86c90fae 0x3fc03c87e90072 0xabc04c403986de 0x10f40ee84dd10fe) (w 0x16dc2ba859b0a7e 0x107c2d585ad0b66 0x122c1a084550202 0x1a0436786b70df2)))) (q (q (q (w 0x199c306863f0e16 0xdbc01c87310e5e 0x1f5c37c4039923e 0xe2021c70b0d02) (w 0x16409c8137126a 0x1ac22784ef086a 0x13c18e832f032e 0x3cc281803503be)) (q (w 0x140429483f504c2 0x1a0201cc0030a4e 0x944099869d106e 0x17942f3859b0b5e) (w 0x1be41a0848d1066 0x1c2c396873701c6 0x21a401b40558e62 0x88434f86b904a2))) (q (q (w 0x1cec3868341106e 0x90202bc73f091a 0x16bc03c87c506f2 0x202a02ec0030bce) (w 0x1743e283b91066 0x74012803900a6 0x1e425880111346 0xe423f80250006)) (q (w 0x7401284b10022 0x1edc449405d9346 0x1c1403488d90b52 0x1c0437d86fd0dea) (w 0x1c74420873c80d3 0x21ca02bc05700a2 0x16a427e87b707ae 0xde402b83b911b2)))))))) (q (q (q (q (q (q (q (w 0x4401c806900ba 0x268c00e80250006 0x11fc48f80530962 0x444d180250072) (w 0x1cba029c01d0962 0x76402bc71b1082 0x1cdc38581fb0492 0x21043f6405d81c6)) (q (w 0x16bc0ec871b0836 0x1cdc01b85e700aa 0x1c2c1a086f901c6 0x4ec39740378e5a) (w 0x1a0409985a90f6e 0x1be401b86b700ba 0x1c2c396873701c6 0xe400180530e56))) (q (q (w 0x12c400889a3004a 0x15c39b401d803a 0x86c29440378e16 0x22fc15e40398a4e) (w 0x53403582e70042 0xc9421a81370f7a 0xcbc0cb85890026 0x3cc2818035009e)) (q (w 0x149c2808529071a 0x4400e847f004a 0x1fbc41940138962 0x8636b810f0cf2) (w 0x82029c37709fa 0x13f433c802186fa 0x1564d180130f8a 0x1f1402a83b900f1)))) (q (q (q (w 0x9601280030026 0x115c2b784fd04f5 0x7400989a3023e 0x4c28686db004a) (w 0x177c34140258c0a 0x223435c85a30e3a 0x24bc3d1885d11fa 0x223a02ac7450df6)) (q (w 0x140c35686cd0bbe 0x24bc3d1885d11fa 0xee427e86df0d92 0x110c00884b100aa) (w 0x36c0098025003a 0x1c7c3ed868480ab 0x1444686bb03c6 0x1e8c39d885d11fa))) (q (q (w 0x1bf43508003125e 0x12c40128055112e 0x96009801d0022 0x18542d1834300a5) (w 0x1ef444e40538006 0x4c4d18053004a 0x14e00e80250f8a 0x1b4433c83b90041)) (q (w 0x14c10084fd0d92 0x4c4d180030f7a 0x1f0a009c7c5004a 0x20a009c0130886) (w 0x10d409b87bd101e 0x13c0cb8589076a 0x1b3c34080350e36 0x22341fa81d3071a))))) (q (q (q (q (w 0xc39585270a02 0x7400987390e5a 0x4622180110962 0x110c008800b10c5) (w 0x110c008800b0dbe 0x39c47d81088023 0x7dc126828d0526 0x121419682fc8027)) (q (w 0x1e140bd401d8902 0x860de81c102d2 0x2012004c0eb0011 0x33417c402583ee) (w 0x4b42dd843e80a7 0x6942794055892e 0x3421c801c80af 0x1a61e9851a80bb))) (q (q (w 0xae027804b0055 0x1ae3a587a70e81 0x1ecc0e281970435 0x120c195818080eb) (w 0x9840798209029e 0x2c2dc84bb0a52 0x1d1c3d3873c80f3 0x122403c806b092e)) (q (w 0x32c06d800b0ace 0x5d443087b71276 0x197c27e866680d7 0x11244bd803880f3) (w 0x118c01cc431098e 0x1fe4a386d480f7 0x1b72041c4fd0d9a 0x66c35d407f80fe)))) (q (q (q (w 0x18fc27e8630811f 0xa4c0c1805e8123 0x17e126805f0262 0x62a049c0030239) (w 0x6aa04cc4870656 0xc3402e40a781da 0x32c287405d921e 0x1bf400786f88153)) (q (w 0x2ae03c8540801f 0x14c2056c0790a8d 0x1e40ab40b78122 0x1e405a40c38122) (w 0x24400040b58122 0x2440f6400180f2 0x24400c40c780f2 0x2440f0401980f2))) (q (q (w 0x2dc055407980f2 0x29609e80a48123 0x2ae01a81030cc1 0x1a4c08781490d95) (w 0x1b5436486d90cf2 0xd040c488088193 0x36606486d281a7 0x4c3e9818310a9)) (q (w 0x30c2e44013892a 0x37e2e788088187 0x149c03083251301 0x5540a9807880c3) (w 0x15742d3806280f3 0xcac197815a80c7 0x13c025803481c7 0x5f41d1801c806b)))))) (q (q (q (q (q (w 0x37442982570372 0x23fa025c51b0a3a 0x11ac1d1808d0116 0x22e24f84a110aa) (w 0x37622d848b11e9 0x17c48380d70061 0x17e01f81f7049a 0x23ba06bc43100ad)) (q (w 0x24ba073c497035e 0x2c3bd88c9014e 0x9c40718246814f 0x7140fb80a70f66) (w 0x4c02f809281c7 0xc2049c00b002a 0x312018c51d10b6 0x100a062c1b90602))) (q (q (w 0xc05840ed830e 0x3d61fb80f390c2 0xa601484970e5e 0xa601488a70e95) (w 0x3de3a480f50e61 0x36c076c3f501d9 0xfd441c886081f3 0xe7405740f781ee)) (q (w 0x3c08782290a42 0x4407c885d0052 0xc05880f708da 0x1a8407a869c801f) (w 0x3e00788608053 0xfd400787dd0805 0x1344055400f81b6 0x100c295852704e2)))) (q (q (q (w 0x3e00783f501b6 0x12f43ee803500c1 0x234097400b8016 0x62c0cc810680c3) (w 0x112c22482cb0592 0x2ae0018431098e 0x1a74096853b1059 0x2aa057c7310e66)) (q (w 0x116422040ab80f6 0x22f4033808481ef 0x16bc1ac83a11042 0x17742f385970aa2) (w 0x13f401b40858bc6 0x1434002807f006f 0x268c44683c706aa 0x7fc0054005923e))) (q (q (w 0x2184002845d100a 0x2632002c935111a 0x24dc49f400b8232 0xc015844b026e) (w 0x19dc00089408057 0xd641ab84f71042 0x179c2cb856d0b5e 0x228c0d680a90bc6)) (q (w 0x3c48f83c70f7a 0x1ec002835506ee 0x544056400190c2 0x154c2ab8799016e) (w 0x214033880b023e 0x22f44d1809f052e 0xd5c45183a1012a 0x15442d7835d06b2))))) (q (q (q (q (w 0x17742f385970b82 0x2a40b285e30bca 0x72442687a30022 0x247c1e380cb0002) (w 0xddc00780030162 0x1ec231800506aa 0x2c225400190c2 0xc26384310056)) (q (w 0x47c00c86748017 0x268c033809f1016 0xe8404a8821117a 0x16bc1ac83571146) (w 0x179c2db85970aa2 0x2c05485e30bba 0xc058891f078e 0xd541bb800f10c2))) (q (q (w 0x2e00d8001000a 0x118406480371345 0xf1c286800b08ba 0x141aa8377123e) (w 0x11841cb400b8002 0x2c00cc7a30f96 0x222005c00506aa 0x117423089a30106)) (q (w 0xd541bb891f078e 0x60058001000a 0xd54015c3970a01 0x1ada01bc001000a) (w 0x13dc27e86811176 0xf1c1f885e30b2e 0xd5400180b1123e 0x2ac065800b000a)))) (q (q (q (w 0x13401b800110c2 0xbac1de839e8003 0x19e43ec88d2800b 0x94409988d90d26) (w 0x17942f3859b0b5e 0x436683b90276 0x2e1a084970d92 0x88434980710d59)) (q (w 0xde00086cd106e 0xd0401385d31085 0x1b3c3db80c6804f 0x1a4c05f86ad0eee) (w 0xdc33c8101004e 0x180400580b10692 0x125c36480010d9a 0x1b52005c6cb08aa))) (q (q (w 0xbc36380cd06ce 0x7ec35681df0006 0x1b641008693035e 0x1b3400086dd007e) (w 0x1b1a013c1ff0d92 0xde36486ad00a6 0x1b2c1a0878d0d9d 0xfc36c86d3111a)) (q (w 0x1b7401386d1009a 0x9e36a86cd0002 0xd04367878d01e5 0xfc36c804d0da6) (w 0x14e36680010dba 0x1b5428283950d96 0x7444d14027804e 0x1254364850108ba))))))) (q (q (q (q (q (q (w 0x1f8435688370d26 0xda033c027071e 0x42c36b810502de 0x1b640d786d5025a) (w 0x1b2403386dd007e 0x20dc349850503be 0x12541c787e10d5a 0x9e02686d3004e)) (q (w 0x9e013888d0d95 0xde000846b0d99 0x1b5401b87bd0015 0x202201bc04d0da6) (w 0x166c26a80111026 0x1b24080841f0b5a 0x1b3c1be83410f7a 0x43c01386790da6))) (q (q (w 0x19e36a8455009a 0x10c4082808b0095 0x13405f80db00ce 0x29401b86dd0f7a) (w 0xb44015846305a2 0xae026802708c6 0x19e43ff80db008d 0x13408786d3004e)) (q (w 0x1b343de86c90d9e 0xdc05f86ac806f 0xae01586cb08d6 0xee4058800310bd) (w 0x1b2411981011052 0x213423486dd0d5a 0xdf401586d9007e 0x134369810f0d9e)))) (q (q (q (w 0x2012015c0270cf2 0xde01580270406 0x1174218807510c1 0x86400d80370097) (w 0xfc36e80010d9a 0x1b5447e800a806f 0x436686d30db2 0x16bc08788208017)) (q (w 0x204c02388170ba6 0x9c33c80db0022 0x1a4c36a84570da6 0xeaa033c6d90056) (w 0x5e43c480490176 0x120416480350076 0x231c0a08963090e 0x132c0c9819d013a))) (q (q (w 0x19c2188231009e 0x9c06c803708c2 0x2c36e86c90056 0x9c06c4035806e) (w 0x1b3447e80370056 0x38201ac04d006a 0x116c00884f902b2 0x1b5424b802b0d26)) (q (w 0x38c42f403b8db2 0x1b3c03286d30076 0x217a024c037006a 0x12436e80db0126) (w 0xd401b802b0d9e 0x4406e86d48093 0x1343f586d30dae 0xac34986cb0dba))))) (q (q (q (q (w 0x15a027c6ad0db2 0x10c405883490676 0x1b3c441803b0772 0xb6415382c1021e) (w 0x1542c785af110e 0xcc20b83890682 0x189c42e845b0cf2 0x78c35686d90daa)) (q (w 0x13c0158693004e 0xdc01a86cb0092 0xcc02686d28067 0x73c36a403391fa) (w 0x1a4c45c859d0ae6 0x19e406d80470056 0xcc366804d004e 0x64356403b8d9e))) (q (q (w 0x13401a80270076 0xdc36c40198066 0x1434049804e8067 0xd647e80030056) (w 0x1b741dc83d701a5 0x23f4365845b006a 0xc368802b0d26 0x6413888230f66)) (q (w 0x14c36a403589aa 0xcc43080350d96 0x9c33c86cf06fa 0x2d201bc6d3021e) (w 0xe7c1d0800505de 0x2cc2a881290246 0x1ab40f184f70b26 0x5fc36380370376)))) (q (q (q (w 0x1b3400080470dba 0x9c43d986d7006a 0x6401586930c02 0x1b3c369837d021e) (w 0x1b4401980270cf2 0x17ea002c8610006 0x1b1c1d088ad040e 0x16cc02c85770a7e)) (q (w 0x165441086ad0b52 0x1a4c0138679008e 0x6636886d30056 0x6436688fd01b1) (w 0x14364800b0dba 0xcc26a88610006 0x1340158027021e 0x240c3e081c6800b))) (q (q (w 0xbbc17580908017 0x200440e820a8033 0x2e410f402784c6 0x1bf2015c43708f6) (w 0x21cc28886bb0466 0x1c2c0da87328067 0xc2c1b540358d3a 0x11f40d1890b061a)) (q (w 0xee0f488e4806f 0x68c24184291215 0x5841068782808f 0x3bc01b803b008e) (w 0x220446f804500e6 0x218201bc1bd0c66 0x84023c03b04ea 0x13b4046817b048a)))))) (q (q (q (q (q (w 0x1bc0224021806e 0x8411d81d502f6 0x35a010c1bd0c66 0x22a44304037811a) (w 0x121a022c03705ee 0x10dc3ae8045008e 0xde01b86330422 0x133404c85b9095d)) (q (w 0x36c12f88611336 0x5a421c800d0042 0x1d7401b817b0f0e 0x6844cd8860801b) (w 0xdc4408169001a 0x16e408284ae801b 0xec0c5809904f2 0x2401e801d01d6))) (q (q (w 0xd2410986330872 0x1d7400682151102 0x26006821300c2 0x26004852910c1) (w 0x2600484c710c1 0xbc0b4805d0a35 0x344034400d8012 0x343c3849f02f6)) (q (w 0x76277802a801b 0x149c10880171151 0x1e1c00e88610a52 0x22a2006c49f001a) (w 0x11e410e8861099a 0x127c03480d10f0e 0x24bc00f400d801a 0x3410f847910c2)))) (q (q (q (w 0x3943c3849f01a2 0x2182006c00900d2 0x34004802f018a 0x5e2b48004801b) (w 0x343b380010012 0x52c2274009809a 0x260440284e9065e 0x1f74425816d04ca)) (q (w 0x102006c45d097a 0x25c281850508c2 0x760748203005a 0x1adc39780f70d39) (w 0x247c010c3b509fa 0x92c00e888d026a 0xbc05880050062 0x5fc004803f00b2))) (q (q (w 0x43b38187009a 0x67a00ec861002e 0x1445180b1076a 0x43b38059005e) (w 0xfd400e8935019e 0x134430817f030e 0x1400b80010ece 0x760678004802f)) (q (w 0x37a015c4fd0009 0x1c2c021848b08aa 0x13f439887330e5e 0x14041b7801d01da) (w 0x20dc231800511fa 0xfc00880170046 0x62011c00901b6 0x1f403b8171024e))))) (q (q (q (q (w 0x11bc3cc82331282 0x1cc439786f90d02 0x59c0ed87a509fa 0x794430800d0022) (w 0x17942e085e30ada 0x1d9c05880cb0066 0x20dc0118009000a 0x6602680db002e)) (q (w 0x106c20e834101e1 0x663de80188047 0xee44d185a90045 0x29c06780b112fa) (w 0x32c06d800f10c2 0x21343b3836f0716 0x6402c87ad039a 0x5c0048005106e))) (q (q (w 0x28c43389a28033 0x25f42e5815d0136 0x1d9c00c80050196 0x2400880030162) (w 0x218400e8059001a 0x8c05388608047 0x56448f4023809a 0xc05881351346)) (q (w 0x13400c87e710c2 0x23f43b380090022 0x5fc02d402d802e 0x14008802d10c2) (w 0x6601180190012 0x6443082590019 0x5c3dc890c801b 0x3406587670912)))) (q (q (q (w 0x14743b340178012 0x3424480090196 0x1340a18009802e 0x5e026801c801b) (w 0x6601f801b0ecd 0x6e3b380010cdd 0x401588fd0e35 0x1edc4b7401d8ece)) (q (w 0x1ccc1c480430b52 0x3c12980190d02 0x74385871b0df2 0x2442e87670002) (w 0x3e0158017009a 0x66238807908dd 0x15fc2cd886f0e5d 0x1a040028263115a))) (q (q (w 0x1be400b873310ba 0x4439880bf0d3a 0x3c01f800902de 0x76430802b009a) (w 0x96c385876f0e5d 0x5c399871b003a 0x5bc008802b0e62 0xfc430804d0012)) (q (w 0x98c4ca401d801e 0x1a0401a80050baa 0x4400e825311fa 0x2fc34e886102de) (w 0x2442e86f90e66 0xfc0158017009a 0xdf433e400f801e 0x8e1c4870a803b))))))))) (q (q (q (q (q (w 0x1be200dc03f0035 0x13f403586811236 0x2442e800501aa 0xfc3b3800f002e) (w 0x7200dc01b04d2 0x8c340401d86f2 0x30c437401d803a 0x1ac435e86bf0542)) (q (w 0x1ad4003869a8047 0x5c00083b90e4a 0x2174131801b001e 0x39a003c0050012) (w 0x2174131800f107e 0x1bda016c0050012 0x46a003c001000e 0x134004800d003e))) (q (q (w 0x2184001801b001e 0xc00380b0801b 0x343b3400790c2 0x16c409a4007800e) (w 0xc8403680f50766 0x1d9c00f88fd0022 0x15ec2c0806b0b5e 0x3c4d18007002e)) (q (w 0x1e004885d0036 0x89400386090135 0x2442e89a3000a 0xecc01140078036) (w 0x1d9c00f801100da 0x23c35e8691005a 0x1443680070bfa 0x13400189a30162)))) (q (q (q (w 0x6c007800910ba 0x1e43080050146 0x36002800f03b5 0x7e00389350d01) (w 0x7438581b70085 0x160401385af08d6 0x1a041bd887f0202 0x8940028263000e)) (q (w 0xc4d180b1001a 0x2442e804d10c2 0xac00b801b001e 0x1c050801e800f) (w 0x1e00280a30056 0x23f4006c02b0e15 0x6e0008568801f 0x7e00387a303b5))) (q (q (w 0x1cbc3408081015d 0x7f401c856909fa 0x1d9c01f850303be 0x1e3c00f80070036) (w 0x14007886108c2 0x17c018400d801a 0xee42d488d8801f 0x218400180b112fa)) (q (w 0x125c35b804d0d76 0x2442e87670c4e 0x1200dc15d001a 0x37405e401f83b6) (w 0x4448f8005003e 0x57400d87eb009a 0x1a7200dc00d000e 0x228200dc01b0056))))) (q (q (q (q (w 0x21743b388610182 0x203400c401f8012 0x172c2e985a50b5e 0x1a9424580631012) (w 0x36c3f580b10022 0xa433a8341003e 0x17e434886a30d42 0x1f9c003800910ba)) (q (w 0xe2c1b7800d05a2 0x125428281e3071e 0x268c00d81df000e 0x574096809a8033) (w 0x24ec2f1856d0f3e 0x20140ef800910ba 0x1c02580cb000a 0x76c00c803f0ece))) (q (q (w 0x2600387bd000a 0x2c448f80210ad1 0x240068003000a 0x13443080070f7a) (w 0x2c402880868013 0x125c38d88610006 0x1d9c000871f0e42 0x64d1804d001a)) (q (w 0x93406d804d001d 0x118c00380090002 0x201400380090f46 0x6003800903ee) (w 0xe00380250011 0xfd4003800b10c1 0x19400980148017 0x3e0048001000e)))) (q (q (w 0x1b6c1dc80d31341 0x2c3f3800f0ece 0xc00880db0162 0x341688017003a) (w 0x14004800104a6 0x2182001c009017e 0x24000800301c6 0x175000e)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h91 h107 h114 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1855536 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1421,Z2389,(R Z3909 u91 91)⟩,⟨Z437,(R Z1610 u64 64),(R Z2748 u125 125),(R Z4022 u107 107)⟩,⟨Z758,(R u6 Z1912 6),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4097⟩,⟨(R u70 Z1097 70),Z2234,Z3618,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1480 u125 125),(R Z2461 u64 64),Z3936⟩,⟨Z527,(R u65 Z1684 65),Z2788,Z4040⟩,⟨Z845,(R u71 Z1988 71),(R (R Z3209 u122 122) u125 125),(R Z4116 u114 114)⟩,⟨(R u71 Z1155 71),(R (R Z2299 u41 41) u61 61),Z3735,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1511,(R (R Z2565 u49 49) u58 58),(R Z3960 u107 107)⟩,⟨Z625,Z1746,(R u115 Z2839 115),Z4059⟩,⟨(R u115 Z937 115),Z2028,Z3372,Z4136⟩,⟨(R u121 Z1252 121),Z2337,Z3803,(R u121 Z1252 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1534,(R u115 Z2681 115),(R Z3986 u91 91)⟩,⟨(R u7 Z706 7),Z1837,Z2889,Z4077⟩,⟨Z1039,Z2158,Z3510,Z4161⟩,⟨Z1376,Z2365,Z3875,Z1376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1450 u25 25) u61 61),Z2412,Z3916⟩,⟨Z451,Z1624,Z2753,Z4027⟩,⟨Z787,(R u70 Z1935 70),(R (R Z3103 u123 123) u128 128),Z4102⟩,⟨(R u70 Z1103 70),Z2241,Z3645,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1485,(R Z2484 u128 128),Z3944⟩,⟨Z565,Z1695,(R Z2801 u114 114),Z4046⟩,⟨Z856,(R u71 Z1997 71),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4121⟩,⟨Z1174,(R Z2323 u125 125),Z3759,Z1174⟩⟩,⟨⟨(R u71 Z310 71),Z1516,(R (R u115 Z2641 115) u123 123),(R Z3966 u114 114)⟩,⟨(R u6 Z653 6),(R u115 Z1775 115),(R u115 Z2844 115),(R Z4064 u91 91)⟩,⟨Z977,(R u121 Z2096 121),Z3378,Z4142⟩,⟨Z1269,Z2342,Z3826,Z1269⟩⟩,⟨⟨(R u65 Z396 65),Z1541,Z2691,(R Z3996 u107 107)⟩,⟨(R u71 Z721 71),Z1852,(R Z2910 u128 128),Z4082⟩,⟨Z1048,(R Z2167 u122 122),Z3546,Z4165⟩,⟨Z1381,Z2372,Z3879,Z1381⟩⟩⟩,⟨⟨⟨Z35,Z1465,Z2424,Z3921⟩,⟨Z466,(R Z1637 u128 128),Z2758,Z4032⟩,⟨(R u65 Z824 65),(R u70 Z1944 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4106 u114 114)⟩,⟨(R u71 Z1139 71),Z2266,Z3661,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1493,(R u121 (R u115 Z2525 115) 121),(R Z3949 u91 91)⟩,⟨Z579,Z1707,Z2806,Z4050⟩,⟨Z876,(R u71 Z2003 71),Z3317,(R Z4127 u107 107)⟩,⟨Z1184,(R Z2328 u125 125),Z3763,Z1184⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1523,(R (R u115 Z2646 115) u123 123),Z3976⟩,⟨(R u70 Z668 70),Z1799,(R u115 Z2849 115),(R Z4068 u91 91)⟩,⟨Z1011,(R u121 Z2109 121),Z3386,Z4146⟩,⟨Z1298,Z2356,Z3830,Z1298⟩⟩,⟨⟨(R u65 Z411 65),Z1570,(R (R Z2722 u49 49) u61 61),Z4011⟩,⟨(R u71 Z730 71),(R Z1874 u5 5),(R u121 Z2944 121),Z4088⟩,⟨(R u6 Z1063 6),Z2224,Z3569,(R u6 Z1063 6)⟩,⟨Z1389,Z2378,Z3900,Z1389⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1476 u125 125),Z2436,Z3930⟩,⟨Z480,(R u65 Z1670 65),Z2770,Z4036⟩,⟨(R u65 Z832 65),(R u70 Z1950 70),Z3204,Z4112⟩,⟨(R u71 Z1148 71),Z2276,Z3712,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1500,(R u121 Z2532 121),Z3955⟩,⟨Z612,(R Z1742 u114 114),(R u115 Z2833 115),Z4054⟩,⟨Z898,Z2019,Z3333,(R Z4131 u107 107)⟩,⟨Z1212,Z2332,Z3780,Z1212⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1529,Z2663,Z3981⟩,⟨(R u70 Z676 70),Z1824,(R Z2881 u64 64),(R Z4073 u91 91)⟩,⟨(R Z1025 u5 5),(R (R Z2140 u41 41) u58 58),Z3434,(R Z4152 u114 114)⟩,⟨(R Z1320 u122 122),Z2360,Z3861,(R Z1320 u122 122)⟩⟩,⟨⟨Z425,(R Z1585 u91 91),Z2730,(R Z4017 u91 91)⟩,⟨Z749,Z1892,(R u59 (R u57 Z3011 57) 59),(R Z4092 u107 107)⟩,⟨(R u70 Z1086 70),Z2228,Z3596,(R u70 Z1086 70)⟩,⟨Z1416,Z2385,Z3905,Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1422 u91 91),Z2394,(R Z3910 u91 91)⟩,⟨Z440,(R Z1612 u64 64),(R Z2750 u125 125),Z4023⟩,⟨Z760,(R u6 Z1918 6),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4098⟩,⟨(R u70 Z1099 70),Z2235,Z3619,(R u70 Z1099 70)⟩⟩,⟨⟨Z88,Z1481,Z2466,Z3937⟩,⟨Z551,(R u65 Z1685 65),Z2793,(R Z4041 u114 114)⟩,⟨Z847,(R u71 Z1991 71),Z3211,Z4118⟩,⟨(R u71 Z1156 71),Z2304,Z3746,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1512,(R Z2567 u58 58),Z3963⟩,⟨(R Z627 u69 69),Z1748,Z2840,Z4061⟩,⟨(R Z945 u91 91),Z2059,Z3373,Z4138⟩,⟨(R u121 Z1260 121),Z2339,Z3805,(R u121 Z1260 121)⟩⟩,⟨⟨Z368,Z1535,(R u115 Z2682 115),Z3989⟩,⟨(R u71 Z714 71),Z1839,(R Z2906 u128 128),Z4078⟩,⟨Z1041,Z2161,Z3515,Z4162⟩,⟨Z1377,Z2367,Z3876,Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1451 u25 25) u61 61),Z2416,Z3918⟩,⟨Z454,Z1625,Z2754,Z4028⟩,⟨Z789,(R u70 Z1938 70),(R (R Z3104 u122 122) u128 128),(R Z4103 u107 107)⟩,⟨Z1105,Z2261,Z3653,Z1105⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1486,(R Z2485 u128 128),Z3946⟩,⟨Z574,Z1696,(R Z2802 u114 114),Z4047⟩,⟨Z858,(R u71 Z1999 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4123 u107 107)⟩,⟨Z1176,(R Z2325 u125 125),Z3760,Z1176⟩⟩,⟨⟨(R u71 Z311 71),Z1517,(R (R u115 Z2642 115) u123 123),Z3970⟩,⟨(R u70 Z661 70),(R u115 Z1778 115),(R u115 Z2845 115),(R Z4065 u91 91)⟩,⟨Z982,(R u121 Z2098 121),Z3382,Z4143⟩,⟨(R (R Z1291 u25 25) u58 58),Z2343,Z3827,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),Z1547,Z2693,Z3997⟩,⟨(R u71 Z726 71),Z1860,(R Z2911 u128 128),(R Z4083 u114 114)⟩,⟨(R Z1051 u69 69),(R Z2168 u122 122),Z3564,Z4166⟩,⟨Z1383,Z2374,Z3881,Z1383⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1466,(R Z2430 u107 107),Z3923⟩,⟨Z468,(R Z1639 u128 128),Z2759,(R Z4033 u91 91)⟩,⟨(R u65 Z826 65),(R u70 Z1946 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4108⟩,⟨(R u71 Z1142 71),Z2268,Z3707,(R u71 Z1142 71)⟩⟩,⟨⟨Z161,Z1494,(R u121 (R u115 Z2528 115) 121),(R Z3950 u91 91)⟩,⟨Z580,Z1710,Z2808,Z4051⟩,⟨(R Z894 u114 114),(R u71 Z2004 71),Z3318,(R Z4128 u107 107)⟩,⟨Z1196,Z2329,Z3764,Z1196⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1525,Z2647,Z3977⟩,⟨(R u70 Z670 70),Z1810,(R u115 Z2850 115),(R Z4069 u91 91)⟩,⟨Z1013,(R Z2112 u107 107),Z3412,(R Z4148 u114 114)⟩,⟨(R Z1317 u122 122),Z2357,Z3831,(R Z1317 u122 122)⟩⟩,⟨⟨Z417,Z1575,(R Z2724 u61 61),Z4013⟩,⟨(R u71 Z732 71),Z1883,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4089⟩,⟨(R u6 Z1069 6),Z2225,Z3570,(R u6 Z1069 6)⟩,⟨Z1392,Z2381,Z3901,Z1392⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1477 u125 125),(R Z2456 u64 64),Z3932⟩,⟨Z484,(R u65 Z1673 65),Z2771,Z4037⟩,⟨(R u65 Z835 65),(R u70 Z1951 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4113 u107 107)⟩,⟨(R u71 Z1150 71),Z2280,Z3713,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1508,Z2560,Z3956⟩,⟨Z613,(R Z1743 u114 114),Z2834,Z4055⟩,⟨(R Z924 u51 51),Z2022,Z3335,Z4132⟩,⟨Z1214,Z2333,Z3782,Z1214⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1530,Z2666,Z3983⟩,⟨(R u70 Z677 70),Z1825,(R Z2884 u64 64),(R Z4074 u91 91)⟩,⟨Z1034,(R (R Z2141 u41 41) u58 58),Z3437,Z4158⟩,⟨(R Z1321 u122 122),Z2361,Z3866,(R Z1321 u122 122)⟩⟩,⟨⟨Z431,(R Z1586 u91 91),Z2733,Z4019⟩,⟨Z751,Z1895,(R u59 (R u57 Z3012 57) 59),Z4093⟩,⟨(R u70 Z1089 70),Z2229,Z3615,(R u70 Z1089 70)⟩,⟨Z1417,Z2386,Z3906,Z1417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1428,Z2410,Z3914⟩,⟨Z442,(R Z1613 u64 64),(R Z2751 u125 125),Z4024⟩,⟨Z784,(R u6 Z1923 6),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4100⟩,⟨(R u70 Z1100 70),Z2236,Z3620,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1482,Z2472,Z3938⟩,⟨Z552,Z1687,Z2794,Z4043⟩,⟨Z849,(R u71 Z1993 71),Z3257,Z4119⟩,⟨Z1158,Z2306,Z3756,Z1158⟩⟩,⟨⟨(R u71 Z308 71),Z1513,(R u115 Z2621 115),Z3964⟩,⟨(R Z628 u69 69),Z1751,Z2841,Z4062⟩,⟨Z951,Z2060,Z3375,Z4139⟩,⟨(R u121 Z1261 121),Z2340,Z3806,(R u121 Z1261 121)⟩⟩,⟨⟨(R u1 Z370 1),Z1538,(R u115 Z2683 115),Z3991⟩,⟨(R u71 Z717 71),Z1846,(R Z2907 u128 128),Z4079⟩,⟨Z1043,(R Z2164 u122 122),Z3524,Z4163⟩,⟨Z1378,Z2369,Z3877,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1456,Z2418,(R Z3919 u107 107)⟩,⟨Z457,(R Z1635 u128 128),Z2755,Z4030⟩,⟨(R u1 Z795 1),(R u70 Z1940 70),Z3158,Z4104⟩,⟨Z1110,Z2263,Z3654,Z1110⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1487,(R Z2486 u128 128),Z3947⟩,⟨Z577,Z1701,(R Z2804 u114 114),(R Z4048 u91 91)⟩,⟨Z860,(R u71 Z2000 71),(R (R Z3262 u123 123) u128 128),(R Z4124 u107 107)⟩,⟨Z1178,(R Z2326 u125 125),Z3761,Z1178⟩⟩,⟨⟨(R u71 Z312 71),Z1520,(R (R u115 Z2644 115) u123 123),Z3972⟩,⟨(R u70 Z664 70),(R u115 Z1784 115),Z2846,(R Z4066 u91 91)⟩,⟨Z985,(R u121 Z2100 121),Z3384,Z4144⟩,⟨(R (R Z1292 u25 25) u58 58),Z2345,Z3828,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z402 65),Z1564,Z2700,Z3999⟩,⟨(R u71 Z727 71),Z1866,(R u121 Z2942 121),Z4085⟩,⟨(R Z1053 u69 69),(R Z2169 u122 122),Z3566,Z4167⟩,⟨Z1386,Z2376,Z3896,Z1386⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1468,(R Z2433 u107 107),Z3924⟩,⟨Z469,(R u1 Z1644 1),Z2760,Z4034⟩,⟨(R u65 Z828 65),(R u70 Z1947 70),(R (R Z3183 u58 58) u61 61),Z4109⟩,⟨(R u71 Z1144 71),Z2269,Z3708,(R u71 Z1144 71)⟩⟩,⟨⟨Z188,Z1496,(R u121 (R u115 Z2529 115) 121),Z3953⟩,⟨Z590,Z1716,Z2809,Z4052⟩,⟨(R Z895 u114 114),Z2011,Z3320,(R Z4129 u107 107)⟩,⟨Z1200,Z2330,Z3776,Z1200⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1526,Z2659,Z3978⟩,⟨(R u70 Z673 70),Z1820,Z2859,(R (R Z4070 u91 91) u114 114)⟩,⟨Z1019,Z2117,Z3415,(R Z4149 u114 114)⟩,⟨(R Z1318 u122 122),Z2358,Z3832,(R Z1318 u122 122)⟩⟩,⟨⟨Z421,Z1576,(R (R Z2725 u49 49) u61 61),Z4015⟩,⟨Z745,Z1886,(R u59 (R u57 Z3002 57) 59),Z4090⟩,⟨(R u6 Z1071 6),Z2226,Z3575,(R u6 Z1071 6)⟩,⟨Z1413,Z2382,Z3903,Z1413⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1478 u125 125),(R Z2458 u64 64),Z3934⟩,⟨(R (R Z525 u91 91) u107 107),(R u65 Z1676 65),Z2781,(R Z4038 u107 107)⟩,⟨(R u65 Z837 65),Z1958,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4114⟩,⟨(R u71 Z1152 71),Z2291,Z3715,(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1509,(R (R Z2562 u49 49) u58 58),Z3958⟩,⟨Z616,(R Z1744 u114 114),(R u115 Z2837 115),(R Z4056 u114 114)⟩,⟨(R u115 Z928 115),Z2023,Z3337,(R Z4133 u114 114)⟩,⟨(R u121 Z1249 121),Z2334,Z3783,(R u121 Z1249 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1531,(R u115 Z2678 115),Z3984⟩,⟨(R u70 Z679 70),Z1828,(R Z2885 u64 64),(R Z4075 u91 91)⟩,⟨Z1035,(R Z2143 u58 58),Z3472,Z4159⟩,⟨(R Z1343 u25 25),Z2362,Z3873,(R Z1343 u25 25)⟩⟩,⟨⟨Z433,Z1587,Z2745,Z4020⟩,⟨Z752,(R Z1900 u69 69),(R u59 (R u57 Z3015 57) 59),Z4094⟩,⟨(R u70 Z1091 70),Z2230,Z3616,(R u70 Z1091 70)⟩,⟨Z1419,Z2387,Z3907,Z1419⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1431,Z2411,Z3915⟩,⟨Z446,Z1618,(R Z2752 u125 125),(R Z4025 u114 114)⟩,⟨Z786,(R u6 Z1924 6),(R (R Z3102 u122 122) u123 123),Z4101⟩,⟨(R u70 Z1102 70),Z2238,Z3632,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1483,(R Z2482 u128 128),Z3941⟩,⟨Z553,Z1693,(R Z2800 u114 114),Z4044⟩,⟨Z854,(R u71 Z1994 71),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4120⟩,⟨Z1172,Z2315,Z3758,Z1172⟩⟩,⟨⟨(R u71 Z309 71),Z1514,(R u115 Z2627 115),(R Z3965 u114 114)⟩,⟨(R u6 Z644 6),(R Z1772 u51 51),(R u115 Z2843 115),(R Z4063 u91 91)⟩,⟨Z976,Z2061,Z3376,(R Z4140 u114 114)⟩,⟨(R Z1263 u91 91),Z2341,Z3823,(R Z1263 u91 91)⟩⟩,⟨⟨(R u1 Z373 1),Z1540,Z2690,(R Z3995 u107 107)⟩,⟨(R u71 Z720 71),Z1848,(R Z2909 u128 128),(R Z4080 u107 107)⟩,⟨Z1045,(R Z2166 u122 122),Z3531,Z4164⟩,⟨Z1380,Z2371,Z3878,Z1380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1460,Z2422,(R Z3920 u107 107)⟩,⟨Z463,(R Z1636 u128 128),Z2757,Z4031⟩,⟨(R u1 Z798 1),(R u70 Z1941 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4105⟩,⟨(R u7 Z1120 7),Z2265,Z3658,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1488,(R Z2487 u128 128),Z3948⟩,⟨Z578,Z1705,(R Z2805 u114 114),Z4049⟩,⟨Z863,(R u71 Z2002 71),(R (R Z3263 u123 123) u125 125),(R (R Z4125 u107 107) u114 114)⟩,⟨Z1181,(R Z2327 u125 125),Z3762,Z1181⟩⟩,⟨⟨(R u71 Z313 71),Z1522,(R (R u115 Z2645 115) u123 123),Z3974⟩,⟨(R u70 Z667 70),(R Z1794 u107 107),Z2847,(R (R Z4067 u91 91) u107 107)⟩,⟨Z1004,(R u121 Z2107 121),Z3385,Z4145⟩,⟨(R (R Z1293 u25 25) u58 58),Z2351,Z3829,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u65 Z403 65),Z1569,(R (R Z2721 u49 49) u61 61),Z4000⟩,⟨(R u71 Z729 71),Z1869,(R u121 Z2943 121),Z4086⟩,⟨Z1057,Z2223,Z3568,Z1057⟩,⟨Z1387,Z2377,Z3897,Z1387⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1471,Z2435,(R Z3926 u114 114)⟩,⟨Z473,(R u1 Z1647 1),Z2764,Z4035⟩,⟨(R u65 Z830 65),(R u70 Z1949 70),(R (R Z3184 u58 58) u64 64),Z4111⟩,⟨(R u71 Z1146 71),(R Z2271 u107 107),Z3710,(R u71 Z1146 71)⟩⟩,⟨⟨Z190,Z1497,(R u121 Z2531 121),Z3954⟩,⟨Z599,Z1721,Z2810,(R Z4053 u107 107)⟩,⟨(R Z897 u114 114),Z2016,Z3331,(R Z4130 u107 107)⟩,⟨Z1210,Z2331,Z3778,Z1210⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1528,Z2660,Z3980⟩,⟨(R u70 Z674 70),Z1823,(R Z2880 u64 64),(R Z4072 u91 91)⟩,⟨Z1022,(R (R Z2138 u41 41) u58 58),Z3417,(R Z4151 u114 114)⟩,⟨(R Z1319 u122 122),Z2359,Z3854,(R Z1319 u122 122)⟩⟩,⟨⟨Z424,(R Z1581 u91 91),Z2729,Z4016⟩,⟨Z746,Z1890,(R u59 (R u57 Z3003 57) 59),Z4091⟩,⟨Z1079,Z2227,Z3591,Z1079⟩,⟨Z1414,Z2383,Z3904,Z1414⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1479 u125 125),(R Z2460 u64 64),Z3935⟩,⟨(R (R Z526 u91 91) u107 107),(R u65 Z1679 65),Z2787,Z4039⟩,⟨Z840,(R u7 Z1976 7),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4115⟩,⟨(R u71 Z1153 71),(R (R Z2297 u41 41) u61 61),Z3733,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1510,(R (R Z2563 u49 49) u58 58),(R Z3959 u107 107)⟩,⟨Z622,(R Z1745 u114 114),(R u115 Z2838 115),Z4058⟩,⟨(R u115 Z931 115),Z2025,Z3339,Z4135⟩,⟨(R u121 Z1251 121),Z2335,Z3801,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1533,(R u115 Z2679 115),(R Z3985 u91 91)⟩,⟨Z686,Z1830,Z2888,(R Z4076 u91 91)⟩,⟨Z1037,Z2154,Z3498,Z4160⟩,⟨Z1375,Z2363,Z3874,Z1375⟩⟩,⟨⟨Z434,(R Z1609 u64 64),(R Z2747 u125 125),Z4021⟩,⟨Z755,(R Z1901 u69 69),Z3098,(R Z4095 u114 114)⟩,⟨(R u70 Z1093 70),Z2232,Z3617,(R u70 Z1093 70)⟩,⟨Z1420,Z2388,Z3908,Z1420⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
